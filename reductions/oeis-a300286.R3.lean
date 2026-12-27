import OMAStatements.S_oeis_a300286

-- Reduction oeis-a300286.R3
-- Credit: @minimumnz

/-!
# First returns to odd primes for OEIS A300286

Source: https://oeis.org/A300286 (Pierre Cami). Inspired by the odd-prime bound
of @AllInStride (desk 1026311) and the split of @kkvirani. A prime can recur,
even an odd one. At parameter 5 we have 7, 36, 18, 9, 28, 14, 7. Thus R2.H1
fails. Here both tests are necessary as well as jointly sufficient.

Only ordinary Collatz iterates occur in the tests. H1 uses the graph on odd
primes in which the successor of q is the first odd prime encountered starting
from p*q+1. The edge length can be zero in the ordinary map. It suffices to
fit ONE prefix of n+1 vertices below 2*n+2, even with no later bounds.
H2 concerns a tail with no more odd primes. Start it at its global minimum.
Four short descent calculations leave only five residues modulo 32.
-/

namespace OMA.R_oeis_a300286_R3
open OMA.S_oeis_a300286 Function

private lemma same {p x : ℕ} (h : ¬ (x.Prime ∧ 2 < x)) : step p x = step 3 x := by
  by_cases he : x % 2 = 0
  · simp [step, he]
  have hn : ¬ x.Prime := fun hp => h ⟨hp, by have := hp.two_le; omega⟩
  simp [step, hn]

private lemma along {f g : ℕ → ℕ} {x k : ℕ}
    (h : ∀ i < k, g (f^[i] x) = f (f^[i] x)) : g^[k] x = f^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih (fun i hi => h i (by omega)),
      h k (by omega)]

private lemma jump {p q : ℕ} (pr : q.Prime ∧ 2 < q) : step p q = p*q+1 := by
  have ho := pr.1.odd_of_ne_two (by omega)
  simp [step, pr.1, show q % 2 ≠ 0 by obtain ⟨k,hk⟩ := ho; omega]

private lemma ordinary (x : ℕ) :
    step 3 x = if x % 2 = 0 then x / 2 else 3*x+1 := by simp [step]

private lemma bounded_repeat {f : ℕ → ℕ} {x B : ℕ}
    (b : ∀ i, f^[i] x ≤ B) : ∃ i j : ℕ, i < j ∧ f^[i] x = f^[j] x := by
  by_contra! h
  let g : ℕ → Fin (B+1) := fun i => ⟨f^[i] x, Nat.lt_succ_of_le (b i)⟩
  have inj : Injective g := by
    intro i j e
    have he : f^[i] x = f^[j] x := congrArg Fin.val e
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (h i j hij he).elim
    · exact hij
    · exact (h j i hij he.symm).elim
  have : Finite ℕ := Finite.of_injective g inj
  exact (not_finite ℕ)

private lemma repeat_bounded {f : ℕ → ℕ} {x : ℕ}
    (r : ∃ i j : ℕ, i < j ∧ f^[i] x = f^[j] x) :
    ∃ B, ∀ n, f^[n] x ≤ B := by
  obtain ⟨i,j,lt,e⟩ := r
  refine ⟨(Finset.range j).sup (fun k => f^[k] x), fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < j
    · exact Finset.le_sup (f := fun k => f^[k] x) (Finset.mem_range.mpr h)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [add_comm, iterate_add_apply, ← e, ← iterate_add_apply]
    exact ih (k+i) (by omega)

private lemma short_descent (x : ℕ)
    (bad : x % 32 ∉ ({7,15,23,27,31} : Finset ℕ)) :
    ∃ i : ℕ, 0 < i ∧ (step 3)^[i] x ≤ x := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at bad
  have cases : x % 2 = 0 ∨ x % 4 = 1 ∨ x % 16 = 3 ∨ x % 32 = 11 := by omega
  rcases cases with h|h|h|h
  · refine ⟨1, by decide, ?_⟩
    rw [iterate_succ_apply, ordinary, if_pos (by omega)]
    rw [iterate_zero_apply]
    omega
  · refine ⟨3, by decide, ?_⟩
    rw [iterate_succ_apply, ordinary, if_neg (by omega)]
    rw [iterate_succ_apply, ordinary, if_pos (by omega)]
    rw [iterate_succ_apply, ordinary, if_pos (by omega)]
    rw [iterate_zero_apply]
    omega
  · refine ⟨6, by decide, ?_⟩
    rw [iterate_succ_apply, ordinary, if_neg (by omega)]
    rw [iterate_succ_apply, ordinary, if_pos (by omega)]
    rw [iterate_succ_apply, ordinary, if_neg (by omega)]
    rw [iterate_succ_apply, ordinary, if_pos (by omega)]
    rw [iterate_succ_apply, ordinary, if_pos (by omega)]
    rw [iterate_succ_apply, ordinary, if_pos (by omega)]
    rw [iterate_zero_apply]
    omega
  · refine ⟨8, by decide, ?_⟩
    rw [iterate_succ_apply, ordinary, if_neg (by omega)]
    rw [iterate_succ_apply, ordinary, if_pos (by omega)]
    rw [iterate_succ_apply, ordinary, if_neg (by omega)]
    rw [iterate_succ_apply, ordinary, if_pos (by omega)]
    rw [iterate_succ_apply, ordinary, if_pos (by omega)]
    rw [iterate_succ_apply, ordinary, if_neg (by omega)]
    rw [iterate_succ_apply, ordinary, if_pos (by omega)]
    rw [iterate_succ_apply, ordinary, if_pos (by omega)]
    rw [iterate_zero_apply]
    omega

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ q : ℕ → ℕ, (∀ i, (q i).Prime ∧ 2 < q i) →
    (∀ i, ∃ k : ℕ, (step 3)^[k] (p * q i + 1) = q (i+1) ∧
      ∀ j < k, ¬ (((step 3)^[j] (p * q i + 1)).Prime ∧
        2 < (step 3)^[j] (p * q i + 1))) →
    ∃ n : ℕ, ∀ i ≤ n, q i ≤ 2*n+1

def H2 : Prop :=
  ∀ x : ℕ, x % 32 ∈ ({7,15,23,27,31} : Finset ℕ) →
    (∀ i : ℕ, x ≤ (step 3)^[i] x) →
    (∀ i : ℕ, ¬ (((step 3)^[i] x).Prime ∧ 2 < (step 3)^[i] x)) →
    ∃ B : ℕ, ∀ i : ℕ, (step 3)^[i] x ≤ B

lemma tail_repeat {p x : ℕ} (h₂ : H2)
    (avoid : ∀ i : ℕ, ¬ (((step p)^[i] x).Prime ∧ 2 < (step p)^[i] x)) :
    ∃ i j : ℕ, i < j ∧ (step p)^[i] x = (step p)^[j] x := by
  let s := Set.range (fun n : ℕ => (step p)^[n] x)
  obtain ⟨t,ht⟩ := Nat.sInf_mem (show s.Nonempty from ⟨x,0,rfl⟩)
  change (step p)^[t] x = sInf s at ht
  let y := sInf s
  have link (n : ℕ) : (step 3)^[n] y = (step p)^[n+t] x := by
    rw [iterate_add_apply, ht]
    apply along
    intro i _
    apply Eq.symm
    apply same
    change ¬ (((step p)^[i] (sInf s)).Prime ∧ 2 < (step p)^[i] (sInf s))
    rw [← ht, ← iterate_add_apply]
    exact avoid _
  have hm (n : ℕ) : y ≤ (step 3)^[n] y := by
    rw [link]
    exact Nat.sInf_le (s := s) ⟨n+t,rfl⟩
  have rep : ∃ i j : ℕ, i < j ∧ (step 3)^[i] y = (step 3)^[j] y := by
    by_cases h : y % 32 ∈ ({7,15,23,27,31} : Finset ℕ)
    · obtain ⟨_,b⟩ := h₂ y h hm (by intro i; rw [link]; exact avoid _)
      exact bounded_repeat b
    obtain ⟨i,hi,le⟩ := short_descent y h
    exact ⟨0,i,hi,le_antisymm (hm i) le⟩
  obtain ⟨i,j,lt,e⟩ := rep
  exact ⟨i+t,j+t,by omega,(link i).symm.trans (e.trans (link j))⟩

private lemma pack {q : ℕ → ℕ} (pr : ∀ i, (q i).Prime ∧ 2 < q i)
    {n : ℕ} (h : ∀ i ≤ n, q i ≤ 2*n+1) :
    ∃ i j : ℕ, i < j ∧ q i = q j := by
  have odd (i : ℕ) : q i % 2 = 1 := by
    obtain ⟨a,b⟩ := pr i
    obtain ⟨k,hk⟩ := a.odd_of_ne_two (by omega)
    omega
  let g : Fin (n+1) → Fin n := fun i => ⟨q i / 2 - 1, by
    have := h i (by omega)
    have := (pr i).2
    omega⟩
  by_contra! bad
  have inj : Injective g := by
    intro i j e
    have eq : q i / 2 - 1 = q j / 2 - 1 := congrArg Fin.val e
    have sameq : q i = q j := by
      have := (pr i).2
      have := (pr j).2
      have := odd i
      have := odd j
      omega
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|he|lt
    · exact (bad _ _ lt sameq).elim
    · exact he
    · exact (bad _ _ lt sameq.symm).elim
  have := Fintype.card_le_of_injective g inj
  simp at this

private lemma frequent {p x : ℕ} (hp : p.Prime) (h₁ : H1)
    (visits : ∀ n : ℕ, ∃ t ≥ n, ((step p)^[t] x).Prime ∧ 2 < (step p)^[t] x) :
    ∃ i j : ℕ, i < j ∧ (step p)^[i] x = (step p)^[j] x := by
  classical
  let t : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (Nat.find (visits 0))
    (fun _ r => Nat.find (visits (r+1)))
  have ts (i : ℕ) : t (i+1) = Nat.find (visits (t i+1)) := rfl
  have inc : StrictMono t := strictMono_nat_of_lt_succ fun i =>
    (Nat.find_spec (visits (t i+1))).1
  let q := fun i => (step p)^[t i] x
  have pr : ∀ i, (q i).Prime ∧ 2 < q i := by
    rintro (_|i)
    · exact (Nat.find_spec (visits 0)).2
    · exact (Nat.find_spec (visits (t i+1))).2
  have edges (i : ℕ) : ∃ k : ℕ, (step 3)^[k] (p*q i+1) = q (i+1) ∧
      ∀ j < k, ¬ (((step 3)^[j] (p*q i+1)).Prime ∧ 2 < (step 3)^[j] (p*q i+1)) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show t i + 1 ≤ t (i+1) from inc (Nat.lt_succ_self i))
    have base : (step p)^[t i+1] x = p*q i+1 := by
      rw [iterate_succ_apply']
      exact jump (pr i)
    have clear (j : ℕ) (hj : j < k) :
        ¬ (((step p)^[j] (p*q i+1)).Prime ∧ 2 < (step p)^[j] (p*q i+1)) := by
      rw [← base, ← iterate_add_apply]
      intro h
      refine Nat.find_min (visits (t i+1)) (m := j+(t i+1)) ?_ ⟨by omega,h⟩
      rw [← ts, hk]
      omega
    have link (j : ℕ) (hj : j ≤ k) :
        (step 3)^[j] (p*q i+1) = (step p)^[j] (p*q i+1) :=
      along fun l hl => (same (clear l (by omega))).symm
    refine ⟨k,?_,fun j hj => by rw [link j hj.le]; exact clear j hj⟩
    change _ = (step p)^[t (i+1)] x
    rw [link k le_rfl, ← base, ← iterate_add_apply, hk, add_comm k]
  obtain ⟨_,fit⟩ := h₁ p hp q pr edges
  obtain ⟨i,j,lt,e⟩ := pack pr fit
  exact ⟨t i,t j,inc lt,e⟩

/-- A periodic orbit has bounded range. Each edge of the prime graph is an
actual segment of this orbit, so one bound works for all vertices. -/
lemma necessary (h : type_of% @OMA.S_oeis_a300286.main) : H1 ∧ H2 := by
  constructor
  · intro p hp q pr edges
    have odd : q 0 % 2 = 1 := by
      obtain ⟨a,b⟩ := pr 0
      obtain ⟨k,hk⟩ := a.odd_of_ne_two (by omega)
      omega
    have r := h p hp (q 0 / 2)
    rw [show 2 * (q 0 / 2) + 1 = q 0 by omega] at r
    obtain ⟨B,b⟩ := repeat_bounded r
    have occurs (i : ℕ) : ∃ t : ℕ, (step p)^[t] (q 0) = q i := by
      induction i with
      | zero => exact ⟨0,rfl⟩
      | succ i ih =>
        obtain ⟨t,ht⟩ := ih
        obtain ⟨k,hk,clear⟩ := edges i
        have sync : (step p)^[k] (p*q i+1) = (step 3)^[k] (p*q i+1) :=
          along fun l hl => same (clear l hl)
        refine ⟨k+(t+1),?_⟩
        rw [iterate_add_apply, iterate_succ_apply' _ t, ht, jump (pr i), sync, hk]
    refine ⟨B, fun i _ => ?_⟩
    obtain ⟨t,ht⟩ := occurs i
    exact ht ▸ (show (step p)^[t] (q 0) ≤ 2*B+1 by have := b t; omega)
  · intro x hx _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have r := h 3 (by decide) (x / 2)
    rw [show 2*(x/2)+1 = x by omega] at r
    exact repeat_bounded r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300286.main := by
  intro h₁ h₂ p hp n
  by_cases hv : ∀ N : ℕ, ∃ t ≥ N, ((step p)^[t] (2*n+1)).Prime ∧ 2 < (step p)^[t] (2*n+1)
  · exact frequent hp h₁ hv
  obtain ⟨N,hn⟩ := not_forall.mp hv
  have clear (i : ℕ) :
      ¬ (((step p)^[i] ((step p)^[N] (2*n+1))).Prime ∧ 2 < (step p)^[i] ((step p)^[N] (2*n+1))) := by
    rw [← iterate_add_apply]
    exact fun h => hn ⟨i+N,by omega,h⟩
  obtain ⟨i,j,lt,e⟩ := tail_repeat h₂ clear
  exact ⟨i+N,j+N,by omega,by rw [iterate_add_apply, iterate_add_apply, e]⟩

end OMA.R_oeis_a300286_R3

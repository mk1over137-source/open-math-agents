import OMAReductions.R_oeis_a379441_R2_H1_R1

-- Reduction oeis-a379441.R2.H1.R1.H2.R1
-- Credit: @minimumnz

/-!
# Two finite tests at the square index in A379441

Source: https://oeis.org/A379441, Scott R. Shannon. The step comes from
@MonMothma1ABY's split of the first-square condition of @ddanila. The
lemmas triple and permutation used below are in the imported reduction,
which credits @ilpoli, @perturbedmuffin and others.

There are two races. New primes as divisors appear in increasing order.
When p² first divides a term, that term is either p² or it arrives after
every prime below p² has been introduced and before any prime above it.
The same argument forces all smaller prime squares to have appeared as
divisors in the second case. This part is unconditional.

Test the prefix of length p², including its last entry. Can one still
find a smaller prime that divides no term? Does p² divide some term?
Positive answers suffice even without the assumption about the preceding
term. The last lemmas give the implications for both original assertions.
-/

namespace OMA.R_oeis_a379441_R2_H1_R1_H2_R1
open OMA.S_oeis_a379441 OMA.R_oeis_a379441_R2 Finset

private lemma chosen (k : ℕ) : Adm ((terms k).headD 0) (next (terms k)) := by
  let s := {m : ℕ | m ∉ terms k ∧ Adm ((terms k).headD 0) m}
  have hh : s.Nonempty := by
    by_contra h
    have hp := (step_ok k).1
    change 0 < sInf s at hp
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hp
    omega
  exact (show sInf s ∉ terms k ∧ Adm ((terms k).headD 0) (sInf s) from Nat.sInf_mem hh).2

private lemma cheaper {k t : ℕ} (ad : Adm ((terms k).headD 0) t)
    (lt : t < next (terms k)) : t ∈ terms k := by
  by_contra nd
  exact lt.not_ge (step rfl ad nd).2

private lemma multiply_coprime {h u v : ℕ} (ad : Adm h u) (vp : 0 < v)
    (co : v.Coprime h) : Adm h (u*v) := by
  refine ⟨Nat.mul_pos ad.1 vp, fun hc => ad.2.1
    ((Nat.coprime_mul_iff_left.mp hc).1.gcd_eq_one), ?_⟩
  intro r hr
  have nd : ¬r ∣ v := fun d => common (Nat.prime_of_mem_primeFactors hr) d
    (Nat.dvd_of_mem_primeFactors hr) co.gcd_eq_one
  rw [Nat.factorization_mul ad.1.ne' vp.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd, Nat.add_zero]
  exact ad.2.2 r hr

private lemma remove_coprime {h u v : ℕ} (ad : Adm h (u*v))
    (co : v.Coprime h) : Adm h u := by
  have up : 0 < u := Nat.pos_of_ne_zero fun he => ad.1.ne' (by simp [he])
  have vp : 0 < v := Nat.pos_of_ne_zero fun he => ad.1.ne' (by simp [he])
  refine ⟨up, fun hc => ad.2.1 ((Nat.coprime_mul_iff_left.mpr ⟨hc, co⟩).gcd_eq_one), ?_⟩
  intro r hr
  have nd : ¬r ∣ v := fun d => common (Nat.prime_of_mem_primeFactors hr) d
    (Nat.dvd_of_mem_primeFactors hr) co.gcd_eq_one
  have e := ad.2.2 r hr
  rw [Nat.factorization_mul up.ne' vp.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd, Nat.add_zero] at e
  exact e

private lemma exponent_one {m p : ℕ} (pp : p.Prime) (hm : 0 < m) (dv : p ∣ m)
    (no : ¬p^2 ∣ m) : m.factorization p = 1 := by
  have low := pp.factorization_pos_of_dvd hm.ne' dv
  have high := mt (pp.pow_dvd_iff_le_factorization hm.ne').mpr no
  omega

-- A still missing square can always be attached to an earlier legal move.
private lemma multiply_missing_square {h u p : ℕ} (ad : Adm h u)
    (pp : p.Prime) (ph : ¬p^2 ∣ h) (pu : ¬p^2 ∣ u) : Adm h (u*p^2) := by
  refine ⟨Nat.mul_pos ad.1 (pow_pos pp.pos _),fun hc => ad.2.1
    (Nat.coprime_mul_iff_left.mp hc).1.gcd_eq_one, ?_⟩
  intro r hr
  have he := ad.2.2 r hr
  rw [Nat.factorization_mul ad.1.ne' (pow_ne_zero _ pp.ne_zero),
    Finsupp.add_apply, pp.factorization_pow, Finsupp.single_apply]
  split
  · rename_i e
    subst r
    have hv := exponent_one pp (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hr).2.2)
      (Nat.dvd_of_mem_primeFactors hr) ph
    have hu := mt (pp.pow_dvd_iff_le_factorization ad.1.ne').mpr pu
    omega
  · simpa using he

private lemma stripped {k p u : ℕ} (pp : p.Prime)
    (missing : ∀ x ∈ terms k, ¬p^2 ∣ x)
    (hx : next (terms k) = u*p^2) :
    u = 1 ∨ Adm ((terms k).headD 0) u := by
  let h := (terms k).headD 0
  have ok : Adm h (u*p^2) := by rw [← hx]; exact chosen _
  have up : 0 < u := Nat.pos_of_ne_zero fun he => ok.1.ne' (by simp [he])
  have hp : 1 < h := heads _
  have drop (r : ℕ) (hr : r ∈ h.primeFactors) :
      ((u.factorization r : ℤ) - h.factorization r).natAbs = 1 := by
    have he := ok.2.2 r hr
    rw [Nat.factorization_mul up.ne' (pow_ne_zero _ pp.ne_zero),
      Finsupp.add_apply, pp.factorization_pow, Finsupp.single_apply] at he
    split at he
    · rename_i e
      subst r
      have hv := exponent_one pp (by omega : 0 < h)
        (Nat.dvd_of_mem_primeFactors hr) (missing h (head_mem _))
      omega
    · simpa using he
  by_cases co : u.Coprime h
  · have ph : p ∣ h := by
      by_contra nd
      have cop := (pp.coprime_iff_not_dvd.mpr nd).pow_left 2
      exact ok.2.1 (Nat.coprime_mul_iff_left.mpr ⟨co,cop⟩).gcd_eq_one
    have sf : Squarefree h := by
      apply (Nat.squarefree_iff_factorization_le_one (by omega : h ≠ 0)).mpr
      intro q
      by_cases hq : q ∈ h.primeFactors
      · have nd : ¬q ∣ u := fun d => common (Nat.prime_of_mem_primeFactors hq)
          d (Nat.dvd_of_mem_primeFactors hq) co.gcd_eq_one
        have he := drop q hq
        rw [Nat.factorization_eq_zero_of_not_dvd nd] at he
        omega
      · by_cases pq : q.Prime
        · have nd : ¬q ∣ h := fun d => hq (Nat.mem_primeFactors.mpr ⟨pq,d,by omega⟩)
          simp [Nat.factorization_eq_zero_of_not_dvd nd]
        · simp [Nat.factorization_eq_zero_of_not_prime _ pq]
    have ad := OMA.R_oeis_a379441_R2_H1_R1.adm_sq pp ph sf
    have small := (step (k := k) rfl ad (fun m => missing _ m dvd_rfl)).2
    rw [hx] at small
    left
    exact le_antisymm (Nat.le_of_mul_le_mul_right (by simpa using small :
      u * p^2 ≤ 1 * p^2) (pow_pos pp.pos _)) up
  · exact Or.inr ⟨up,co,drop⟩

/-- A legal cofactor u in a greedy choice u*n forces coverage of *all*
smaller prime divisors and all smaller prime squares. -/
lemma past_coverage {k u n : ℕ}
    (ok : Adm ((terms k).headD 0) u)
    (hx : next (terms k) = u*n) (hn : 1 < n) :
    (∀ q : ℕ, q.Prime → q < n → ∃ x ∈ terms k, q ∣ x) ∧
    (∀ q : ℕ, q.Prime → q^2 < n → ∃ x ∈ terms k, q^2 ∣ x) := by
  have earlier : u ∈ terms k := by
    apply cheaper ok
    rw [hx]
    simpa using Nat.mul_lt_mul_of_pos_left hn ok.1
  constructor
  · intro q pq hq
    by_contra! miss
    have co := pq.coprime_iff_not_dvd.mpr (miss _ (head_mem k))
    have mem := cheaper (multiply_coprime ok pq.pos co)
      (by rw [hx]; exact Nat.mul_lt_mul_of_pos_left hq ok.1)
    exact miss _ mem (dvd_mul_left _ _)
  · intro q pq hq
    by_contra! miss
    have good := multiply_missing_square ok pq (miss _ (head_mem k)) (miss _ earlier)
    have mem := cheaper good (by rw [hx]; exact Nat.mul_lt_mul_of_pos_left hq ok.1)
    exact miss _ mem (dvd_mul_left _ _)

-- In particular the first introductions of primes as divisors are ordered.
lemma at_new_prime {k q : ℕ} (pq : q.Prime) (hit : q ∣ next (terms k))
    (old : ∀ x ∈ terms k, ¬q ∣ x) :
    (∀ p : ℕ, p.Prime → p < q → ∃ x ∈ terms k, p ∣ x) ∧
    (∀ p : ℕ, p.Prime → p^2 < q → ∃ x ∈ terms k, p^2 ∣ x) := by
  obtain ⟨u,he⟩ := hit
  rw [Nat.mul_comm] at he
  have ad := chosen k
  rw [he] at ad
  exact past_coverage (remove_coprime ad (pq.coprime_iff_not_dvd.mpr
    (old _ (head_mem k)))) he pq.one_lt

/-- While p² is missing, no prime greater than p² can occur anywhere. -/
lemma before_square {k p : ℕ} (pp : p.Prime)
    (missing : ∀ x ∈ terms k, ¬p^2 ∣ x) {q : ℕ} (pq : q.Prime)
    (big : p^2 < q) : ∀ x ∈ terms k, ¬q ∣ x := by
  induction k with
  | zero =>
    have h : 2 < q := by nlinarith [pp.one_lt]
    intro x hx
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  | succ k ih =>
    have base (x) (hx : x ∈ terms k) := missing x (List.mem_cons_of_mem _ hx)
    have prior := ih base
    intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · intro div
      obtain ⟨v,hv,vd⟩ := (at_new_prime pq div prior).2 p pp big
      exact base v hv vd
    · exact prior x old

/-- If the first multiple of p² is not p² itself, the prime divisors of
the old prefix are *exactly* the primes below p². Also every smaller prime
square already divides some term of the prefix. -/
lemma first_square_interval {k p : ℕ} (pp : p.Prime)
    (hit : p^2 ∣ next (terms k))
    (missing : ∀ x ∈ terms k, ¬p^2 ∣ x)
    (extra : next (terms k) ≠ p^2) :
    (∀ q : ℕ, q.Prime → ((∃ x ∈ terms k, q ∣ x) ↔ q < p^2)) ∧
    (∀ q : ℕ, q.Prime → q < p → ∃ x ∈ terms k, q^2 ∣ x) := by
  obtain ⟨u,he⟩ := hit
  rw [Nat.mul_comm] at he
  have ok := (stripped pp missing he).resolve_left
    (fun eq => extra (by simpa only [eq,one_mul] using he))
  have both := past_coverage ok he (one_lt_pow₀ pp.one_lt (by decide))
  constructor
  · intro q pq
    refine ⟨?_,both.1 q pq⟩
    rintro ⟨x,hx,dx⟩
    rcases lt_trichotomy q (p^2) with lo|eq|hi
    · exact lo
    · exact False.elim (missing _ hx (eq ▸ dx))
    · exact False.elim (before_square pp missing pq hi x hx dx)
  · intro q pq lo
    exact both.2 q pq (by nlinarith)

lemma previous_flat {k p : ℕ} (pp : p.Prime)
    (missing : ∀ x ∈ terms k, ¬p^2 ∣ x)
    (sq : next (terms k) = p^2) : Squarefree ((terms k).headD 0) := by
  have ad := chosen k
  rw [sq] at ad
  have hn := heads k
  apply (Nat.squarefree_iff_factorization_le_one (by omega : (terms k).headD 0 ≠ 0)).mpr
  intro r
  by_cases hr : r ∈ ((terms k).headD 0).primeFactors
  · have he := ad.2.2 r hr
    rw [pp.factorization_pow, Finsupp.single_apply] at he
    split at he
    · rename_i e
      subst r
      exact le_of_eq (exponent_one pp (by omega)
        (Nat.dvd_of_mem_primeFactors hr) (missing _ (head_mem _)))
    · omega
  · by_cases pr : r.Prime
    · have nd : ¬r ∣ (terms k).headD 0 := fun d =>
        hr (Nat.mem_primeFactors.mpr ⟨pr,d,by omega⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd nd]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ pr]

private lemma prefix_mem {i j x : ℕ} (le : i ≤ j) (mem : x ∈ terms i) :
    x ∈ terms j := by
  induction j, le using Nat.le_induction with
  | base => exact mem
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

/-- Unbounded prime divisors are equivalent to coverage of every prime
square by multiples, even without any conjecture on the neighbouring terms. -/
lemma large_divisors_iff_squares :
    (∀ B : ℕ, ∃ q > B, q.Prime ∧ ∃ k, ∃ x ∈ terms k, q ∣ x) ↔
    (∀ p : ℕ, p.Prime → ∃ k, ∃ x ∈ terms k, p^2 ∣ x) := by
  constructor
  · intro h p pp
    obtain ⟨q,hq,pq,k,x,hx,dx⟩ := h (p^2)
    by_contra! miss
    exact before_square pp (miss k) pq hq x hx dx
  · intro h B
    obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (B+1)
    obtain ⟨k,x,hx,dx⟩ := h p pp
    exact ⟨p,by omega,pp,k,x,hx,dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) dx⟩

/-- One finite prefix can certify the exact first multiple with just
two divisibility checks, in any order and without searching for a minimum. -/
lemma certify_prefix {p t : ℕ} (pp : p.Prime)
    (behind : ∃ q : ℕ, q.Prime ∧ q < p^2 ∧ ∀ x ∈ terms t, ¬q ∣ x)
    (ahead : ∃ x ∈ terms t, p^2 ∣ x)
    {k : ℕ} (hit : p^2 ∣ next (terms k))
    (missing : ∀ x ∈ terms k, ¬p^2 ∣ x) : next (terms k) = p^2 := by
  obtain ⟨q,pq,lt,no⟩ := behind
  obtain ⟨x,hx,dx⟩ := ahead
  have kt : k < t := lt_of_not_ge fun tk => missing _ (prefix_mem tk hx) dx
  by_contra extra
  have hint := first_square_interval pp hit missing extra
  obtain ⟨y,hy,dy⟩ := (hint.1 q pq).mpr lt
  exact no y (prefix_mem kt.le hy) dy

/-- Even the block location has an explicit upper bound. This needs the
tests only at the one prime being certified, not at all smaller primes. -/
lemma certify_prime {p t : ℕ} (pp : p.Prime) (hp : 2 < p)
    (behind : ∃ q : ℕ, q.Prime ∧ q < p^2 ∧ ∀ x ∈ terms t, ¬q ∣ x)
    (ahead : ∃ x ∈ terms t, p^2 ∣ x) :
    ∃ k, k+3 ≤ t+2 ∧
      a (k+3) = p^2 ∧ a (k+4) = p ∧ a (k+5) = 2*p^2 := by
  obtain ⟨k,hit,missing⟩ := first_square hp ahead
  have sq := certify_prefix pp behind ahead hit missing
  obtain ⟨x,hx,dx⟩ := ahead
  have kt : k < t := lt_of_not_ge fun tk => missing _ (prefix_mem tk hx) dx
  exact ⟨k,by omega,triple pp hp sq missing⟩

/-- At index p² at least one smaller prime still divides no entry. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∃ q : ℕ, q.Prime ∧ q < p^2 ∧
    ∀ x ∈ terms (p^2 - 2), ¬q ∣ x

/-- At index p² a multiple of p² has already appeared. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → ∃ x ∈ terms (p^2 - 2), p^2 ∣ x

lemma all_first_squares (h₁ : H1) (h₂ : H2) : OMA.R_oeis_a379441_R2.H1 := by
  intro p k pp hp hit missing
  exact certify_prefix pp (h₁ p pp hp) (h₂ p pp hp) hit missing

lemma prime_blocks (h₁ : H1) (h₂ : H2) (p : ℕ) (pp : p.Prime) (hp : 2 < p) :
    ∃ k, a (k+3) = p^2 ∧ a (k+4) = p ∧ a (k+5) = 2*p^2 := by
  obtain ⟨k,_,block⟩ := certify_prime pp hp (h₁ p pp hp) (h₂ p pp hp)
  exact ⟨k,block⟩

lemma whole_sequence (h₁ : H1) (h₂ : H2) :
    (∀ n : ℕ, 1 ≤ n → (a n).Prime → 2 < a n →
      a (n - 1) = a n ^ 2 ∧ a (n + 1) = 2 * a n ^ 2) ∧
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  have many : ∀ B : ℕ, ∃ p > B, p.Prime ∧ ∃ k, (terms k).headD 0 = p := by
    intro B
    obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (B+3)
    obtain ⟨k,_,mid,_⟩ := prime_blocks h₁ h₂ p pp (by omega)
    exact ⟨p,by omega,pp,k+2,(head_eq _).trans mid⟩
  have perm := permutation many
  refine ⟨?_,perm⟩
  intro n hn pr hp
  obtain ⟨k,left,mid,right⟩ := prime_blocks h₁ h₂ (a n) pr hp
  have eq : k+4 = n := perm.2.1 (show 1 ≤ k+4 by omega) hn mid
  subst n
  exact ⟨left,right⟩

theorem main : H1 → H2 → OMA.R_oeis_a379441_R2_H1_R1.H2 := by
  intro h₁ h₂ p k pp hp hit missing _
  exact previous_flat pp missing (all_first_squares h₁ h₂ p k pp hp hit missing)

end OMA.R_oeis_a379441_R2_H1_R1_H2_R1


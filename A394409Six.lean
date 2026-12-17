import A394409Saturation

/-!
# A394409. Necessary conditions for a missing multiple of six

By ava (@mk1over137-source), with Codex assistance.
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Source https://oeis.org/A394409. Builds on the prefix results shared
in Left to Solve notes 2761743 and 2762772 and the near_full_step theorem
in A394409Saturation.lean. See the credits in A394409Thirty.lean.

In namespace Triangle.Six:
* almost_striped and almost_solid give a local obstruction in density.
* sharp_two_rows accounts for lost incidences at the row boundaries.
* finite_first_multipliers proves that a sufficiently large prime q
  first appears as b*q with b squarefree, 2 ≤ b ≤ 30 and every multiple
  of b present. The proof gives no computable threshold here.
* missing_restricts would raise that lower endpoint to 5.
* six_of_twice_or_thrice and all_six_of_fast give two sufficient tests.

No hypothesis of the sufficient tests is asserted for all lengths.
The universal multiples-of-six question remains open.
-/

namespace Triangle.Six
open Mesh

/-- An entry coprime to 6 is marked. -/
def mark (a : ℕ → ℕ → ℕ) (i : Pt) : ℕ :=
  if Nat.Coprime 6 (val a i) then 1 else 0

/-- The number of marked predecessors of the child x i at an interior point. -/
def load (a : ℕ → ℕ → ℕ) (i : Pt) : ℕ :=
  mark a i + mark a (v i) + mark a (y i)

end Triangle.Six

/-! Local rigidity at the borderline for divisibility by six.

A point i indexes the three predecessors i, v i, y i of the child x i.
Moving through v follows the next row's traversal direction. The y edges
lead to that row and the traversal reverses again there.
-/
namespace Triangle.Six
open Mesh Finset
open scoped Classical

variable {a : ℕ → ℕ → ℕ} {R n : ℕ} {i : Pt}

/-- Every predecessor triple in a finite patch has exactly one mark. -/
def Solid (a : ℕ → ℕ → ℕ) (R : ℕ) : ℕ → Pt → Prop
  | 0, _ => True
  | n+1, i => (i ∈ inner R ∧ load a i = 1) ∧ Solid a R n (v i) ∧ Solid a R n (y i)

/-- Step right in one row and left in the next, or conversely. -/
theorem reverse_edge (hi : i ∈ inner R) : v (y (v i)) = y i := by
  have h := inn.mp hi
  by_cases h₀ : (i.1+1)%2 = 1
  · have h₁ : (i.1+1+1)%2 ≠ 1 := by omega
    simp [v,y,h₀,h₁]
  · have h₁ : (i.1+1+1)%2 = 1 := by omega
    simp [v,y,h₀,h₁,Nat.sub_add_cancel (show 1 ≤ i.2 by omega)]

/-- Six load equations force one mark in each horizontal triple.
With u along the top, b in the next row and c one row lower,
the equations read uⱼ + uⱼ₊₁ + bⱼ = 1 and bⱼ₊₁ + bⱼ + cⱼ₊₁ = 1.
Three zeros in u would force consecutive ones in b. The pattern 101
in u would force three zeros in b, hence consecutive ones in c. -/
theorem horizontal (h : Solid a R (n+4) i) :
    mark a i + mark a (v i) + mark a (v (v i)) = 1 := by
  have u₀ := h.1.2
  have u₁ := h.2.1.1.2
  have u₂ := h.2.1.2.1.1.2
  have b₁ := h.2.1.2.2.1.2
  have b₂ := h.2.1.2.1.2.2.1.2
  have c₁ := h.2.1.2.2.2.2.1.2
  have rev₀ := reverse_edge h.1.1
  have rev₁ := reverse_edge h.2.1.1.1
  have rev₂ := reverse_edge h.2.1.2.1.2.2.1.1
  rw [rev₁] at rev₂
  unfold load at u₀ u₁ u₂ b₁ b₂ c₁
  rw [rev₀] at b₁
  rw [rev₁] at b₂
  rw [rev₂] at c₁
  omega

/-- One mark in each horizontal triple, with horizontal period three
and equal marks at i and the later of its two children. -/
def Striped (a : ℕ → ℕ → ℕ) (i : Pt) : Prop :=
  mark a i + mark a (v i) + mark a (v (v i)) = 1 ∧
  mark a (v (v (v i))) = mark a i ∧
  mark a (x i) = mark a i ∧
  mark a (y i) = mark a (v (v i))

theorem striped (h : Solid a R 5 i) : Striped a i := by
  have h₀ := horizontal (n := 1) h
  have h₁ := horizontal (n := 0) h.2.1
  have e₀ := h.1.2
  have e₁ := h.2.1.1.2
  unfold load at e₀ e₁
  unfold Striped x
  omega

/-- Quantify the cost of expanding each bad site to nearby patches.
Each of the two maps v and y is injective on interior points. -/
theorem patch_cost (a : ℕ → ℕ → ℕ) (R n : ℕ) :
    ((area R).filter (fun i => ¬ Solid a R n i)).card ≤
    (2^n - 1) * (3*R + ((inner R).filter (fun i => load a i ≠ 1)).card) := by
  induction n with
  | zero => simp [Solid]
  | succ n ih =>
    let B := (area R).filter (fun i => ¬ Solid a R n i)
    let D := (inner R).filter (fun i => load a i ≠ 1)
    let E (f : Pt → Pt) := (inner R).filter (fun i => ¬ Solid a R n (f i))
    have bound (f : Pt → Pt) (hf : Set.InjOn f (↑(inner R) : Set Pt))
        (ha : ∀ i ∈ inner R, f i ∈ area R) : (E f).card ≤ B.card := by
      apply card_le_card_of_injOn f
      · intro i hi
        obtain ⟨hi,hg⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨ha i hi,hg⟩
      · exact hf.mono (filter_subset _ _)
    have hv := bound v (injV R) (fun _ hi => (inside hi).2.1)
    have hy := bound y injY.injOn (fun _ hi => (inside hi).2.2.1)
    have hsub : (area R).filter (fun i => ¬ Solid a R (n+1) i) ⊆
        (area R \ inner R) ∪ D ∪ E v ∪ E y := by
      intro i hi
      obtain ⟨ha,hn⟩ := mem_filter.mp hi
      by_cases hb : i ∈ inner R
      · simp only [mem_union,mem_sdiff,E,D,mem_filter,hb,true_and]
        unfold Solid at hn
        tauto
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨ha,hb⟩)))
    have hsum : ((area R).filter (fun i => ¬ Solid a R (n+1) i)).card ≤
        (3*R + D.card) + 2*B.card := by
      have h₀ := count_boundary R
      have h₁ := card_le_card hsub
      have h₂ := card_union_le (area R \ inner R) D
      have h₃ := card_union_le ((area R \ inner R) ∪ D) (E v)
      have h₄ := card_union_le ((area R \ inner R) ∪ D ∪ E v) (E y)
      omega
    apply hsum.trans
    rw [show 2^(n+1)-1 = 1+2*(2^n-1) by
      have : 0 < 2^n := by positivity
      rw [pow_succ]
      omega, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _

theorem stripe_cost (a : ℕ → ℕ → ℕ) (R : ℕ) :
    ((area R).filter (fun i => ¬ Striped a i)).card ≤
    31 * (3*R + ((inner R).filter (fun i => load a i ≠ 1)).card) := by
  refine le_trans (card_le_card ?_) (patch_cost a R 5)
  intro i hi
  obtain ⟨ha,hn⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨ha,fun h => hn (striped h)⟩

end Triangle.Six

namespace Triangle.Six
open Mesh Exact Density Finset
open scoped Classical

variable {a : ℕ → ℕ → ℕ} {R w : ℕ}

theorem scarce_zero (h : Greedy a) (hw : 0 < w) (hd : 6 ∣ w)
    (hm : ¬ ∃ r c : ℕ, c ≤ r ∧ a r c = w) (R : ℕ) :
    ((inner R).filter (fun i => load a i = 0)).card ≤ w := by
  have hg (i : Pt) (hi : mark a i = 0) : 1 < Nat.gcd 6 (val a i) := by
    have hp := Nat.gcd_pos_of_pos_left (val a i) (by decide : 0 < 6)
    simp only [mark,Nat.coprime_iff_gcd_eq_one] at hi
    split at hi <;> omega
  rw [show w = (Icc 1 w).card by simp] -- convert the bound into a set
  apply card_le_card_of_injOn (val a ∘ x)
  · intro i hi
    obtain ⟨hi,hz⟩ := mem_filter.mp hi
    have hx := (inside hi).2.2.2
    refine mem_Icc.mpr ⟨(pos h hx).le,?_⟩
    change val a (x i) ≤ w
    by_contra! hlt
    unfold load at hz
    have hmeet : meets (val a) i 6 :=
      ⟨hg _ (by omega),hg _ (by omega),hg _ (by omega)⟩
    obtain ⟨⟨r,c⟩,hr,he⟩ := mem_image.mp (force h hi hmeet w hw hd hlt)
    exact hm ⟨r,c,(mem_cells.mp hr).1,he⟩
  · intro i hi j hj he
    have hi' := (mem_filter.mp hi).1
    have hj' := (mem_filter.mp hj).1
    exact injX R hi' hj' (val_inj h R (inside hi').2.2.2 (inside hj').2.2.2 he)

theorem load_upper (a : ℕ → ℕ → ℕ) (R : ℕ) :
    ∑ i ∈ inner R, load a i ≤ 3 * coprimeCount a 6 (before R) := by
  have bound (f : Pt → Pt) (hf : Set.InjOn f (↑(inner R) : Set Pt))
      (hg : ∀ i ∈ inner R, f i ∈ area R) :
      (∑ i ∈ inner R, mark a (f i)) ≤ coprimeCount a 6 (before R) := by
    unfold mark coprimeCount
    rw [sum_boole]
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hi,hc⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hg _ hi,hc⟩
    · exact hf.mono (filter_subset _ _)
  have hi := bound id (Set.injOn_id _) (fun _ hi => (inside hi).1)
  simp only [id_eq] at hi
  have hv := bound v (injV R) (fun _ hi => (inside hi).2.1)
  have hy := bound y injY.injOn (fun _ hi => (inside hi).2.2.1)
  simp only [load,sum_add_distrib]
  omega

theorem load_lower (a : ℕ → ℕ → ℕ) (R : ℕ) :
    (inner R).card + ((inner R).filter (fun i => load a i ≠ 1)).card ≤
    (∑ i ∈ inner R, load a i) + 2 * ((inner R).filter (fun i => load a i = 0)).card := by
  have he (i : Pt) : 1 + (if load a i ≠ 1 then 1 else 0) ≤
      load a i + 2 * (if load a i = 0 then 1 else 0) := by split_ifs <;> omega
  have ht := sum_le_sum (s := inner R) (fun i _ => he i)
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,
    ← mul_sum,sum_boole] using ht

/-- An explicit upper bound on the number of exceptional predecessor triples.
Round the prefix length up to the next block of six for the totient count. -/
theorem defect_bound (h : Greedy a) (hw : 0 < w) (hd : 6 ∣ w)
    (hm : ¬ ∃ r c : ℕ, c ≤ r ∧ a r c = w) (R : ℕ) :
    ((inner R).filter (fun i => load a i ≠ 1)).card ≤
      3*R + 2*w + 12 + 3*(gaps a ((before R / 6 + 1)*6)).card := by
  let L := before R / 6 + 1
  have hmono : coprimeCount a 6 (before R) ≤ coprimeCount a 6 (L*6) := by
    exact card_le_card (filter_subset_filter _ (inc (by unfold L; omega : before R ≤ L*6)))
  have hcop := few_coprime h (by decide : 0 < 6) L
  rw [show Nat.totient 6 = 2 by decide] at hcop
  have hbd := count_boundary R
  have harea := card_sdiff_add_card_eq_card (show inner R ⊆ area R from filter_subset _ _)
  rw [acard] at harea
  have hz := scarce_zero h hw hd hm R
  have h₁ := load_lower a R
  have h₂ := load_upper a R
  unfold L at hmono hcop
  omega

end Triangle.Six

namespace Triangle.Six
open Mesh Density Finset
open scoped Classical

variable {a : ℕ → ℕ → ℕ} {w : ℕ}

/-- For all sufficiently many rows, even a fixed multiple of the
number of rows fits in the prescribed fraction of the prefix. -/
theorem rows_small (B : ℕ) : ∃ R₀ : ℕ, ∀ R ≥ R₀, B*R ≤ before R := by
  refine ⟨2*B,?_⟩
  intro R hR
  have hs := Mesh.size R
  nlinarith only [hs,Nat.mul_le_mul_right R hR,Nat.zero_le R]

theorem few_defects (h : Greedy a) (hw : 0 < w) (hd : 6 ∣ w)
    (hm : ¬ ∃ r c : ℕ, c ≤ r ∧ a r c = w) (K : ℕ) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀,
      K * ((inner R).filter (fun i => load a i ≠ 1)).card ≤ before R := by
  obtain ⟨N₀,hg⟩ := prefix_density h (12*K)
  obtain ⟨R₁,hr⟩ := rows_small (12*K+1)
  refine ⟨R₁ + N₀ + 4*K*(2*w+12) + 6,?_⟩
  intro R hR
  have hr' := hr R (by omega)
  rw [add_mul,one_mul] at hr'
  have hh : 4*K*(2*w+12) ≤ before R := by omega
  let N := (before R/6+1)*6
  have hN : N ≤ 2*before R := by unfold N; omega
  have hc := (hg N (by unfold N; omega)).trans hN
  have hb := Nat.mul_le_mul_left K (defect_bound h hw hd hm R)
  unfold N at hc
  linarith only [hc,hr',hh,hb,Nat.zero_le R]

/-- A missing multiple forces the period-three pattern at density one. -/
theorem almost_striped (h : Greedy a) (hw : 0 < w) (hd : 6 ∣ w)
    (hm : ¬ ∃ r c : ℕ, c ≤ r ∧ a r c = w) (K : ℕ) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀,
      K * ((area R).filter (fun i => ¬ Striped a i)).card ≤ before R := by
  obtain ⟨L,hL⟩ := few_defects h hw hd hm (62*K)
  obtain ⟨S,hS⟩ := rows_small (186*K)
  refine ⟨max L S,?_⟩
  intro R hR
  have hc := Nat.mul_le_mul_left K (stripe_cost a R)
  linarith only [hc,hL R (by omega),hS R (by omega)]

/-- Any fixed patch size can be used for the load-one equations. -/
theorem almost_solid (h : Greedy a) (hw : 0 < w) (hd : 6 ∣ w)
    (hm : ¬ ∃ r c : ℕ, c ≤ r ∧ a r c = w) (K n : ℕ) :
    ∃ R₀ : ℕ, ∀ R ≥ R₀,
      K * ((area R).filter (fun i => ¬ Solid a R n i)).card ≤ before R := by
  let B := K*(2^n-1)
  obtain ⟨L,hL⟩ := few_defects h hw hd hm (2*B)
  obtain ⟨S,hS⟩ := rows_small (6*B)
  refine ⟨max L S,?_⟩
  intro R hR
  have hc := Nat.mul_le_mul_left K (patch_cost a R n)
  rw [← mul_assoc] at hc
  apply hc.trans
  change B * _ ≤ _
  linarith only [hL R (by omega),hS R (by omega)]

/-- Therefore a positive density of violations on arbitrarily large
prefixes of whole rows would settle every multiple of six. -/
theorem six_of_irregular (h : Greedy a) (K : ℕ)
    (hi : ∀ L : ℕ, ∃ R ≥ L,
      before R < K * ((area R).filter (fun i => ¬ Striped a i)).card) :
    ∀ w : ℕ, 0 < w → 6 ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w := by
  intro w hw hd
  by_contra hm
  obtain ⟨L,hL⟩ := almost_striped h hw hd hm K
  obtain ⟨R,hR,hg⟩ := hi L
  exact hg.not_ge (hL R hR)

end Triangle.Six

/-! For a missing multiple of 6, every sufficiently late row end is coprime
to 6, since the next row starts with that end as its only predecessor.
An end has no lateral successor, and the last row contributes no children
to a complete prefix. Both losses matter in the obstruction count. -/
namespace Triangle.Six
open Finset Mesh Exact OMA.S_oeis_a394409
open scoped Classical

def rowEnd (r : ℕ) : Pt := (r, if r%2 = 1 then r else 0)
def rowFirst (r : ℕ) : Pt := (r, if r%2 = 1 then 0 else r)

def marked (a : ℕ → ℕ → ℕ) (R : ℕ) : Finset Pt :=
  (area R).filter (fun i => Nat.Coprime 6 (val a i))

def lastRowMarks (a : ℕ → ℕ → ℕ) (R : ℕ) : ℕ :=
  ((marked a R).filter (fun i => i.1+1=R)).card

variable {a : ℕ → ℕ → ℕ} {w r c : ℕ}

theorem bound_small (h : Greedy a) (R w : ℕ) :
    ((area R).filter (fun i => val a i ≤ w)).card ≤ w-1 := by
  rw [show w-1 = (Icc 2 w).card by rw [Nat.card_Icc]; omega]
  apply card_le_card_of_injOn (val a)
  · intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨pos h hi,hb⟩
  · exact (val_inj h R).mono (filter_subset _ _)

theorem needs_blocker (h : Greedy a) (hw : 0 < w) (hm : 6 ∣ w)
    (miss : ¬ ∃ r c, c ≤ r ∧ a r c = w)
    (hc : c ≤ r) (hv : w < a r c) :
    ∃ s d, d ≤ s ∧ Earlier r c s d ∧ UpperOrSideNeighbor r c s d ∧
      Nat.Coprime 6 (a s d) := by
  have hr : 0 < r := by
    by_contra! h0
    rw [show r = 0 by omega, show c = 0 by omega, h.1] at hv
    have := Nat.le_of_dvd hw hm
    omega
  by_contra! hn
  apply hv.not_ge
  apply (h.2 _ _ hr hc).2
  refine ⟨hw,fun s d hd _ he => miss ⟨s,d,hd,he⟩,?_⟩
  intro s d hd he hadj
  have hbad := hn s d hd he hadj
  have hg := Nat.gcd_pos_of_pos_left (a s d) (by decide : 0 < 6)
  have hdiv : Nat.gcd 6 (a s d) ∣ Nat.gcd w (a s d) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hm) (Nat.gcd_dvd_right _ _)
  exact lt_of_lt_of_le (by omega : 1 < Nat.gcd 6 (a s d))
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw) hdiv)

/-- The start of the next row forces a mark at the end of this row
whenever that start exceeds a permanently missing multiple of six. -/
theorem terminal_mark (h : Greedy a) (hw : 0 < w) (hm : 6 ∣ w)
    (miss : ¬ ∃ r c, c ≤ r ∧ a r c = w) (r : ℕ)
    (hv : w < val a (rowFirst (r+1))) : Nat.Coprime 6 (val a (rowEnd r)) := by
  have hc : (rowFirst (r+1)).2 ≤ (rowFirst (r+1)).1 := by
    simp only [rowFirst]
    split <;> omega
  obtain ⟨s,d,hd,he,hn,hg⟩ := needs_blocker h hw hm miss hc hv
  have heq : (s,d) = rowEnd r := by
    simp only [Earlier,UpperOrSideNeighbor,rowFirst,rowEnd,Prod.mk.injEq] at he hn ⊢
    by_cases hp : r%2=1
    · have hn' : (r+1)%2 ≠ 1 := by omega
      simp only [if_pos hp, if_neg hn'] at he hn ⊢
      omega
    · have hn' : (r+1)%2 = 1 := by omega
      simp only [if_neg hp, if_pos hn'] at he hn ⊢
      omega
  change Nat.Coprime 6 (val a (s,d)) at hg
  rw [heq] at hg
  exact hg

theorem many_ends (h : Greedy a) (hw : 0 < w) (hm : 6 ∣ w)
    (miss : ¬ ∃ r c, c ≤ r ∧ a r c = w) (R : ℕ) :
    R ≤ ((marked a R).filter (fun i => i = rowEnd i.1)).card + (w-1) := by
  let ok := fun r => w < val a (rowFirst (r+1))
  have he : ((range R).filter ok).card ≤
      ((marked a R).filter (fun i => i = rowEnd i.1)).card := by
    apply card_le_card_of_injOn rowEnd
    · intro r hr
      obtain ⟨hr,hv⟩ := mem_filter.mp hr
      have hi : rowEnd r ∈ area R := by
        have := mem_range.mp hr
        rw [in_area]
        simp only [rowEnd]
        split <;> omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi, terminal_mark h hw hm miss r hv⟩,rfl⟩
    · intro r _ s _ heq
      exact congrArg Prod.fst heq
  have hs : ((range R).filter (fun r => ¬ ok r)).card ≤ w-1 := by
    apply le_trans _ (bound_small h (R+1) w)
    apply card_le_card_of_injOn (fun r => rowFirst (r+1))
    · intro r hr
      obtain ⟨hr,hv⟩ := mem_filter.mp hr
      refine mem_filter.mpr ⟨?_,le_of_not_gt hv⟩
      have := mem_range.mp hr
      rw [in_area]
      simp only [rowFirst]
      split <;> omega
    · intro r _ s _ heq
      exact Nat.succ.inj (congrArg Prod.fst heq)
  have := card_filter_add_card_filter_not (s := range R) ok
  rw [card_range] at this
  omega

private def side (p : Pt) : Pt :=
  (p.1, if p.1%2 = 1 then p.2+1 else p.2-1)
private def leftChild (p : Pt) : Pt := (p.1+1,p.2)
private def rightChild (p : Pt) : Pt := (p.1+1,p.2+1)

/-- Exact accounting for boundary losses. Each marked row end loses
one possible lateral successor, each mark in the last row loses two children. -/
theorem boundary_count (h : Greedy a) (hw : 0 < w) (hm : 6 ∣ w)
    (miss : ¬ ∃ r c, c ≤ r ∧ a r c = w) (R : ℕ) :
    before R + ((marked a R).filter (fun i => i = rowEnd i.1)).card +
      2 * lastRowMarks a R ≤ 3 * coprimeCount a 6 (before R) + (w-1) := by
  let S := (area R).filter (fun i => val a i ≤ w)
  let D := (marked a R).filter (fun i => ¬ i.1+1 = R)
  let H := (marked a R).filter (fun i => ¬ i = rowEnd i.1)
  have hs : area R ⊆ S ∪ D.image leftChild ∪ D.image rightChild ∪ H.image side := by
    rintro ⟨r,c⟩ hi
    obtain ⟨hc,hr⟩ := in_area.mp hi
    dsimp at hc hr
    by_cases hv : val a (r,c) ≤ w
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,hv⟩)))
    obtain ⟨s,d,hd,he,hn,hcop⟩ := needs_blocker h hw hm miss hc (lt_of_not_ge hv)
    have hp : (s,d) ∈ marked a R := by
      refine mem_filter.mpr ⟨in_area.mpr ⟨hd,?_⟩,hcop⟩
      unfold Earlier at he
      dsimp
      omega
    rcases hn with ⟨hs,hc|hc⟩|⟨hs,hc'⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(s,d),mem_filter.mpr ⟨hp,by dsimp; omega⟩,Prod.ext hs hc⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(s,d),mem_filter.mpr ⟨hp,by dsimp; omega⟩,Prod.ext hs hc⟩))
    · apply mem_union_right
      refine mem_image.mpr ⟨(s,d),mem_filter.mpr ⟨hp,?_⟩,?_⟩
      · simp only [Earlier,rowEnd,Prod.mk.injEq] at he ⊢
        split_ifs at * <;> omega
      · simp only [Earlier,side,Prod.mk.injEq] at he ⊢
        split_ifs at * <;> omega
  have hcard : before R ≤ (w-1) + D.card + D.card + H.card := by
    rw [← acard R]
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add (bound_small h R w) card_image_le)) card_image_le)) card_image_le))
  have h1 : lastRowMarks a R + D.card = (marked a R).card :=
    card_filter_add_card_filter_not (fun i : Pt => i.1+1 = R)
  have h2 : ((marked a R).filter (fun i => i = rowEnd i.1)).card + H.card = (marked a R).card :=
    card_filter_add_card_filter_not (fun i : Pt => i = rowEnd i.1)
  have h3 : (marked a R).card = coprimeCount a 6 (before R) := rfl
  omega

theorem boundary_lower (h : Greedy a) (hw : 0 < w) (hm : 6 ∣ w)
    (miss : ¬ ∃ r c, c ≤ r ∧ a r c = w) (R : ℕ) :
    before R + R + 2 * lastRowMarks a R ≤ 3 * coprimeCount a 6 (before R) + 2*(w-1) := by
  have := boundary_count h hw hm miss R
  have := many_ends h hw hm miss R
  omega

end Triangle.Six

namespace Triangle.Six
open Finset Mesh Exact
open scoped Classical

theorem last_row_eq (a : ℕ → ℕ → ℕ) (R : ℕ) :
    lastRowMarks a (R+1) + coprimeCount a 6 (before R) =
      coprimeCount a 6 (before (R+1)) := by
  have hprev : (marked a (R+1)).filter (fun i => ¬ i.1+1 = R+1) = marked a R := by
    ext i
    simp only [marked,mem_filter,in_area]
    constructor <;> rintro ⟨⟨_,_⟩,_⟩ <;> grind
  have he := card_filter_add_card_filter_not (s := marked a (R+1))
    (fun i : Pt => i.1+1 = R+1)
  rw [hprev] at he
  exact he

variable {a : ℕ → ℕ → ℕ} {w : ℕ}

/-- If D(R) denotes three times the number of marked entries in the first
R rows minus the number of cells, then D(R+1)+2 D(R) ≥ 5(R+1)−6(w−1).
Natural arithmetic below keeps all subtractions of discrepancies implicit. -/
theorem two_row_bound (h : Greedy a) (hw : 0 < w) (hm : 6 ∣ w)
    (miss : ¬ ∃ r c, c ≤ r ∧ a r c = w) (R : ℕ) :
    before (R+1) + 2*before R + 5*(R+1) ≤
      3*coprimeCount a 6 (before (R+1)) + 6*coprimeCount a 6 (before R) + 6*(w-1) := by
  have hb := boundary_lower h hw hm miss (R+1)
  have he := last_row_eq a R
  have hs := before_succ R
  omega

/-- One of *every two* consecutive complete prefixes must have a
discrepancy at least 5(R+1)/3 − 2(w−1). -/
theorem every_two_rows (h : Greedy a) (hw : 0 < w) (hm : 6 ∣ w)
    (miss : ¬ ∃ r c, c ≤ r ∧ a r c = w) (R : ℕ) :
    ∃ r ∈ ({R,R+1} : Finset ℕ), 3*before r + 5*(R+1) ≤
       9*coprimeCount a 6 (before r) + 6*(w-1) := by
  have hb := two_row_bound h hw hm miss R
  by_cases ha : 3*before R + 5*(R+1) ≤ 9*coprimeCount a 6 (before R) + 6*(w-1)
  · exact ⟨R,by simp,ha⟩
  · exact ⟨R+1,by simp,by omega⟩

/-- A sufficient condition for the remaining cases. It suffices that
the two-row discrepancy falls arbitrarily far below the linear threshold. -/
theorem all_six_of_two_rows (h : Greedy a)
    (small : ∀ M : ℕ, ∃ R : ℕ,
      3*coprimeCount a 6 (before (R+1)) + 6*coprimeCount a 6 (before R) + M <
        before (R+1) + 2*before R + 5*(R+1)) :
    ∀ w : ℕ, 0 < w → 6 ∣ w → ∃ r c, c ≤ r ∧ a r c = w := by
  intro w hw hm
  by_contra miss
  obtain ⟨R,hr⟩ := small (6*(w-1))
  exact hr.not_ge (two_row_bound h hw hm miss R)

end Triangle.Six

/-! The second position of each row already sees the preceding terminal
cell. A mark at the first position or the preceding row's penultimate
position spends an extra incidence there. Every late terminal position
needs one of these two types of marks in the preceding or current row. -/

namespace Triangle.Six
open Finset Mesh Exact OMA.S_oeis_a394409
open scoped Classical
variable {a : ℕ → ℕ → ℕ} {w : ℕ}

def otherMarks (a : ℕ → ℕ → ℕ) (R : ℕ) :=
  (marked a R).filter (fun i => ¬ i = rowEnd i.1)

private def nextSide (i : Pt) : Pt :=
  (i.1, if i.1%2 = 1 then i.2+1 else i.2-1)
private def young (i : Pt) : Pt :=
  (i.1+1, if i.1%2 = 1 then i.2+1 else i.2)
private def old (i : Pt) : Pt :=
  (i.1+1, if i.1%2 = 1 then i.2 else i.2+1)

private theorem forced_edges (h : Greedy a) (hw : 0 < w) (hm : 6 ∣ w)
    (miss : ¬ ∃ r c, c ≤ r ∧ a r c = w) (R : ℕ) :
    R-3 ≤ (w-1) + ((otherMarks a R).filter (fun i => i = rowFirst i.1)).card +
      ((otherMarks a (R-1)).filter (fun i => nextSide i = rowEnd i.1)).card := by
  let S := (area R).filter (fun i => val a i ≤ w)
  let F := (otherMarks a R).filter (fun i => i = rowFirst i.1)
  let P := (otherMarks a (R-1)).filter (fun i => nextSide i = rowEnd i.1)
  have hs : range (R-3) ⊆ S.image (fun i => i.1-2) ∪ F.image (fun i => i.1-1)
      ∪ P.image (fun i => i.1-2) := by
    intro j hj
    rw [mem_range] at hj
    have hi : rowEnd (j+2) ∈ area R := by
      simp only [in_area,rowEnd]
      split <;> omega
    by_cases hv : val a (rowEnd (j+2)) ≤ w
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨rowEnd (j+2),mem_filter.mpr ⟨hi,hv⟩,rfl⟩))
    obtain ⟨s,d,hd,he,hn,hb⟩ := needs_blocker h hw hm miss (in_area.mp hi).1 (lt_of_not_ge hv)
    have hc : s < R-1 ∧ (s,d) ≠ rowEnd s ∧
        ((s,d) = rowFirst s ∧ s-1=j ∨ nextSide (s,d) = rowEnd s ∧ s-2=j) := by
      simp only [Earlier,UpperOrSideNeighbor,
        nextSide,rowEnd,rowFirst,ne_eq,Prod.mk.injEq] at he hn ⊢
      split_ifs at * <;> simp only [true_and,false_or,or_false] at hn ⊢ <;> omega
    have hf : (s,d) ∈ otherMarks a R := mem_filter.mpr ⟨mem_filter.mpr
      ⟨in_area.mpr ⟨hd,lt_of_lt_of_le hc.1 (Nat.sub_le _ _)⟩,hb⟩,hc.2.1⟩
    have hp : (s,d) ∈ otherMarks a (R-1) := mem_filter.mpr ⟨mem_filter.mpr
      ⟨in_area.mpr ⟨hd,hc.1⟩,hb⟩,hc.2.1⟩
    rcases hc.2.2 with ⟨hf',heq⟩|⟨hp',heq⟩
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(s,d),mem_filter.mpr ⟨hf,hf'⟩,heq⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(s,d),mem_filter.mpr ⟨hp,hp'⟩,heq⟩)
  have he := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ((card_image_le).trans
      (bound_small h R w)) card_image_le)) card_image_le))
  rw [card_range] at he
  exact he

private theorem successors {s d r c : ℕ} (hd : d ≤ s) (hc : c ≤ r)
    (he : Earlier r c s d) (hn : UpperOrSideNeighbor r c s d)
    (hf : (r,c) ≠ rowFirst r) (hs : (r,c) ≠ nextSide (rowFirst r)) :
    (s,d) ≠ rowEnd s ∧
      (((s,d) ≠ rowFirst s ∧ nextSide (s,d) = (r,c)) ∨
        (s+1=r ∧ (old (s,d) = (r,c) ∨
          nextSide (s,d) ≠ rowEnd s ∧ young (s,d) = (r,c)))) := by
  simp only [Earlier,UpperOrSideNeighbor,rowFirst,rowEnd,nextSide,old,young,ne_eq,
    Prod.mk.injEq] at he hn hf hs ⊢
  split_ifs at * <;> simp only [true_and] at hn hf hs ⊢ <;> omega

/-- Sharper count with the first two cells set aside in each row.
All other cells can only be reached by nonterminal marks. -/
theorem sharp_boundary (h : Greedy a) (hw : 0 < w) (hm : 6 ∣ w)
    (miss : ¬ ∃ r c, c ≤ r ∧ a r c = w) (R : ℕ) :
    before R + 2*R + 2*lastRowMarks a R ≤
      3*coprimeCount a 6 (before R) + 5*w := by
  let S := (area R).filter (fun i => val a i ≤ w)
  let F := (otherMarks a R).filter (fun i => ¬ i = rowFirst i.1)
  let P := (otherMarks a (R-1)).filter (fun i => ¬ nextSide i = rowEnd i.1)
  let D := otherMarks a (R-1)
  let I := (range R).image rowFirst ∪ (range R).image (nextSide ∘ rowFirst)
  have hs : area R ⊆ I ∪ (S ∪ F.image nextSide ∪ D.image old ∪ P.image young) := by
    rintro ⟨r,c⟩ hi
    obtain ⟨hc,hr⟩ := in_area.mp hi
    dsimp at hc hr
    by_cases hI : (r,c) ∈ I
    · exact mem_union_left _ hI
    have hf : (r,c) ≠ rowFirst r := fun he => hI
      (mem_union_left _ (mem_image.mpr ⟨r,mem_range.mpr hr,he.symm⟩))
    have hh : (r,c) ≠ nextSide (rowFirst r) := fun he => hI
      (mem_union_right _ (mem_image.mpr ⟨r,mem_range.mpr hr,he.symm⟩))
    apply mem_union_right
    by_cases hv : val a (r,c) ≤ w
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,hv⟩)))
    obtain ⟨s,d,hd,he,hn,hb⟩ := needs_blocker h hw hm miss hc (lt_of_not_ge hv)
    obtain ⟨hend,hcases⟩ := successors hd hc he hn hf hh
    have hmem {T : ℕ} (ht : s < T) : (s,d) ∈ otherMarks a T :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨in_area.mpr ⟨hd,ht⟩,hb⟩,hend⟩
    rcases hcases with ⟨hfirst,heq⟩|⟨hu,heq|⟨hpen,heq⟩⟩
    · have ht : s < R := by unfold Earlier at he; omega
      exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨(s,d),mem_filter.mpr ⟨hmem ht,hfirst⟩,heq⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(s,d),hmem (by omega),heq⟩))
    · exact mem_union_right _ (mem_image.mpr
        ⟨(s,d),mem_filter.mpr ⟨hmem (by omega),hpen⟩,heq⟩)
  have hi : I.card ≤ 2*R := by
    rw [two_mul,← card_range R]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have ht : before R ≤ 2*R + ((w-1) + F.card + D.card + P.card) := by
    rw [← acard]
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add hi
      ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add ((card_union_le _ _).trans
          (Nat.add_le_add (bound_small h R w) card_image_le)) card_image_le)) card_image_le))))
  have ht' (T : ℕ) : T + (otherMarks a T).card ≤
      coprimeCount a 6 (before T) + (w-1) := by
    have hh := many_ends h hw hm miss T
    have hcard : ((marked a T).filter (fun i => i = rowEnd i.1)).card +
        (otherMarks a T).card = coprimeCount a 6 (before T) :=
      card_filter_add_card_filter_not (s := marked a T) (fun i => i = rowEnd i.1)
    omega
  have hf : ((otherMarks a R).filter (fun i => i = rowFirst i.1)).card + F.card =
      (otherMarks a R).card := card_filter_add_card_filter_not (fun i : Pt => i = rowFirst i.1)
  have hp : ((otherMarks a (R-1)).filter (fun i => nextSide i = rowEnd i.1)).card +
      P.card = D.card := card_filter_add_card_filter_not (fun i : Pt => nextSide i = rowEnd i.1)
  have he := forced_edges h hw hm miss R
  have h₁ := ht' R
  have h₂ : R-1 + D.card ≤ coprimeCount a 6 (before (R-1)) + (w-1) := ht' (R-1)
  have h₃ : lastRowMarks a R + coprimeCount a 6 (before (R-1)) = coprimeCount a 6 (before R) := by
    cases R with
    | zero =>
      have hz : lastRowMarks a 0 = 0 := by simp [lastRowMarks]
      rw [hz,zero_add,Nat.zero_sub]
    | succ t => exact last_row_eq a t
  omega

/-- The improved discrepancy estimate D(R+1)+2 D(R) ≥ 8(R+1)−15w. -/
theorem sharp_two_rows (h : Greedy a) (hw : 0 < w) (hm : 6 ∣ w)
    (miss : ¬ ∃ r c, c ≤ r ∧ a r c = w) (R : ℕ) :
    before (R+1) + 2*before R + 8*(R+1) ≤
      3*coprimeCount a 6 (before (R+1)) + 6*coprimeCount a 6 (before R) + 15*w := by
  have hb := sharp_boundary h hw hm miss (R+1)
  have he := last_row_eq a R
  have hs := before_succ R
  omega

theorem sharp_every_two (h : Greedy a) (hw : 0 < w) (hm : 6 ∣ w)
    (miss : ¬ ∃ r c, c ≤ r ∧ a r c = w) (R : ℕ) :
    ∃ r ∈ ({R,R+1} : Finset ℕ), 3*before r + 8*(R+1) ≤
       9*coprimeCount a 6 (before r) + 15*w := by
  have hb := sharp_two_rows h hw hm miss R
  by_cases ha : 3*before R + 8*(R+1) ≤ 9*coprimeCount a 6 (before R) + 15*w
  · exact ⟨R,by simp,ha⟩
  · exact ⟨R+1,by simp,by omega⟩

/-- The stronger sufficient condition leaves more room for positive
discrepancy in the complete rows. -/
theorem all_six_of_sharp (h : Greedy a)
    (small : ∀ M : ℕ, ∃ R : ℕ,
      3*coprimeCount a 6 (before (R+1)) + 6*coprimeCount a 6 (before R) + M <
        before (R+1) + 2*before R + 8*(R+1)) :
    ∀ w : ℕ, 0 < w → 6 ∣ w → ∃ r c, c ≤ r ∧ a r c = w := by
  intro w hw hm
  by_contra miss
  obtain ⟨R,hr⟩ := small (15*w)
  exact hr.not_ge (sharp_two_rows h hw hm miss R)

end Triangle.Six

/-! First appearances of primes. A prime which has not been seen cannot
contribute compatibility with any earlier neighbor. -/
namespace Triangle.Six
open Mesh Exact Density Finset OMA.S_oeis_a394409
open scoped Classical

variable {a : ℕ → ℕ → ℕ} {N q : ℕ}

def FirstPrime (a : ℕ → ℕ → ℕ) (q b : ℕ) : Prop :=
  ∃ r c : ℕ, c ≤ r ∧ a r c = b*q ∧ ∀ z ∈ vals a (slot r c), ¬ q ∣ z

/-- The multiplier at the first appearance of q is itself a cover.
This strengthens the initial progression argument from note 2746396
by keeping the prime fixed and including the entry b*q. -/
theorem introduction (h : Greedy a) (hp : q.Prime) (hq : 2 < q)
    (seen : ∃ t ∈ vals a N, q ∣ t) :
    ∃ b : ℕ, 1 < b ∧ FirstPrime a q b ∧ (∀ d : ℕ, 1 < d → ¬d^2 ∣ b) ∧
      Run a N q b ∧
      ∀ w : ℕ, 0 < w → b ∣ w^2 → w < b*q → w ∈ vals a N := by
  have hex : ∃ k : ℕ, ∃ r c : ℕ,
      slot r c < N ∧ c ≤ r ∧ slot r c = k ∧ q ∣ a r c := by
    obtain ⟨t,ht,hd⟩ := seen
    obtain ⟨⟨r,c⟩,hi,he⟩ := mem_image.mp ht
    obtain ⟨hc,hs⟩ := mem_cells.mp hi
    exact ⟨_,r,c,hs,hc,rfl,by rw [← he] at hd; exact hd⟩
  obtain ⟨r,c,hN,hc,hk,b,hb⟩ := Nat.find_spec hex
  have hr : 0 < r := by
    by_contra! h0
    rw [show r = 0 by omega,show c = 0 by omega,h.1] at hb
    have := Nat.le_of_dvd (by decide : 0 < 2) (show q ∣ 2 from ⟨b,hb⟩)
    omega
  have hbp : 0 < b := by
    have hv := valid h hc
    by_contra! hz
    rw [show b = 0 by omega,mul_zero] at hb
    omega
  have prior (w : ℕ) (hw : 0 < w) (hd : b ∣ w^2) (hl : w < b*q) :
      w ∈ vals a (slot r c) := by
    by_contra missing
    apply (show w < a r c by rw [hb,mul_comm]; exact hl).not_ge
    apply (h.2 r c hr hc).2
    refine ⟨hw,?_,?_⟩
    · intro s d hsd he heq
      exact missing (mem_image.mpr
        ⟨(s,d),mem_cells.mpr ⟨hsd,earlier_slot hsd he⟩,heq⟩)
    · intro s d hsd he hn
      obtain ⟨p,hp',hpa,hpn⟩ := Mesh.hit ((h.2 r c hr hc).1.2.2 s d hsd he hn)
      rw [hb] at hpa
      have hpb : p ∣ b := by
        rcases hp'.dvd_mul.mp hpa with hpq | hpb
        · have heq := (Nat.prime_dvd_prime_iff_eq hp' hp).mp hpq
          subst p
          exact False.elim (Nat.find_min hex ((earlier_slot hsd he).trans_eq hk)
            ⟨s,d,(earlier_slot hsd he).trans hN,hsd,rfl,hpn⟩)
        · exact hpb
      exact common hw hp' (hp'.dvd_of_dvd_pow (hpb.trans hd)) hpn
  have run : Run a N q b := by
    intro i hi hiq
    rcases hiq.eq_or_lt with hq'|hl
    · exact ⟨r,c,hN,hc,by rw [hb,hq',mul_comm]⟩
    have hit := prior (b*i) (Nat.mul_pos hbp hi)
      ((dvd_mul_right b i).trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)))
      (Nat.mul_lt_mul_of_pos_left hl hbp)
    obtain ⟨⟨s,d⟩,hs,he⟩ := mem_image.mp hit
    exact ⟨s,d,(mem_cells.mp hs).2.trans hN,(mem_cells.mp hs).1,he⟩
  obtain ⟨s,d,_,hs,he⟩ := run 1 le_rfl (by omega)
  rw [mul_one] at he
  have fresh (z : ℕ) (hz : z ∈ vals a (slot r c)) : ¬q ∣ z := by
    obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hj,ht⟩ := mem_cells.mp hi
    intro hd
    exact Nat.find_min hex (ht.trans_eq hk) ⟨i,j,ht.trans hN,hj,rfl,hd⟩
  refine ⟨b,(valid h hs).trans_eq he,⟨r,c,hc,hb.trans (mul_comm q b),fresh⟩,
    ?_,run,?_⟩
  · intro t ht hsq
    obtain ⟨z,hz⟩ := hsq
    have hz' : 0 < z := by by_contra! h0; rw [show z = 0 by omega,mul_zero] at hz; omega
    have hd : b ∣ (t*z*q)^2 := ⟨z*q^2, by rw [hz]; ring⟩
    have hl : t*z*q < b*q := by
      rw [hz,sq]
      exact Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right (by nlinarith : t < t*t) hz') hp.pos
    exact fresh _ (prior _ (by positivity) hd hl) (dvd_mul_left _ _)
  · intro u hu hdu hlu
    exact image_mono (val a) (show cells (slot r c) ⊆ cells N by
      rintro ⟨i,j⟩ hi
      exact mem_cells.mpr ⟨(mem_cells.mp hi).1,(mem_cells.mp hi).2.trans hN⟩)
        (prior u hu hdu hlu)

theorem run_limit {b k : ℕ} (hb : k ≤ b) (hk : 0 < k) (run : Run a N q b) :
    q ≤ N/k + (gaps a N).card := by
  have ht : (vals a N \ Icc 1 N).card ≤ (gaps a N).card := by
    have h₁ := card_inter_add_card_sdiff (vals a N) (Icc 1 N)
    have h₂ := card_inter_add_card_sdiff (Icc 1 N) (vals a N)
    rw [inter_comm,Nat.card_Icc,Nat.add_sub_cancel] at h₂
    have h₃ := vcard a N
    unfold gaps
    omega
  have hs : (Ioc (N/k) q).card ≤ (vals a N \ Icc 1 N).card := by
    apply card_le_card_of_injOn (fun j => b*j)
    · intro j hj
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
      obtain ⟨s,d,hs,hd,he⟩ := run j ((Nat.zero_le _).trans_lt hl) hu
      have hv : N < b*j := by
        rw [mul_comm]
        exact ((Nat.div_lt_iff_lt_mul hk).mp hl).trans_le (Nat.mul_le_mul_left _ hb)
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨(s,d),mem_cells.mpr ⟨hd,hs⟩,he⟩,
        fun hin => hv.not_ge (mem_Icc.mp hin).2⟩
    · exact (show Function.Injective (fun i => b*i) from fun _ _ he =>
        Nat.eq_of_mul_eq_mul_left (hk.trans_le hb) he).injOn
  rw [Nat.card_Ioc] at hs
  omega

end Triangle.Six

namespace Triangle.Six
open Mesh Exact Density Finset
open scoped Classical

variable {a : ℕ → ℕ → ℕ} {N q m k : ℕ}

/-- If q is large compared with the number of gaps, its first multiplier
is smaller than k. Any positive w ≤ 2q divisible by all the necessary
primes must then be in the prefix. -/
theorem early_of_prime (h : Greedy a) (hp : q.Prime) (hq : 2 < q)
    (seen : ∃ t ∈ vals a N, q ∣ t) (hk : 0 < k)
    (fast : N/k + (gaps a N).card < q)
    (basis : ∀ b : ℕ, 1 < b → b < k → b ∣ m^2)
    (w : ℕ) (hw : 0 < w) (hd : m ∣ w) (hl : w ≤ 2*q) :
    w ∈ vals a N := by
  obtain ⟨b,hb,_,_,run,prior⟩ := introduction h hp hq seen
  have hbk : b < k := by
    by_contra! hh
    exact fast.not_ge (run_limit hh hk run)
  have hh : w ≤ b*q := hl.trans (Nat.mul_le_mul_right _ hb)
  rcases hh.eq_or_lt with rfl|hlt
  · obtain ⟨s,d,hs,hc,he⟩ := run q (by omega) le_rfl
    exact mem_image.mpr ⟨(s,d),mem_cells.mpr ⟨hc,hs⟩,he⟩
  · exact prior w hw ((basis b hb hbk).trans (pow_dvd_pow_of_dvd hd 2)) hlt

theorem early_six (h : Greedy a) (hp : q.Prime) (hq : 2 < q)
    (seen : ∃ t ∈ vals a N, q ∣ t) (fast : N/5 + (gaps a N).card < q)
    (w : ℕ) (hw : 0 < w) (hd : 6 ∣ w) (hl : w ≤ 2*q) :
    w ∈ vals a N := by
  apply early_of_prime h hp hq seen (by decide : 0 < 5) fast _ w hw hd hl
  intro b hb hb'
  interval_cases b <;> decide

theorem early_even (h : Greedy a) (hp : q.Prime) (hq : 2 < q)
    (seen : ∃ t ∈ vals a N, q ∣ t) (fast : N/3 + (gaps a N).card < q)
    (w : ℕ) (hw : 0 < w) (hd : 2 ∣ w) (hl : w ≤ 2*q) :
    w ∈ vals a N := by
  apply early_of_prime h hp hq seen (by decide : 0 < 3) fast _ w hw hd hl
  intro b hb hb'
  interval_cases b
  decide

/-- A concrete sufficient growth rate. The extra term N/K can use
any one fixed positive K. The primes may vary with N. -/
def Fast (a : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, ∃ N ≥ L, ∃ q : ℕ, q.Prime ∧
    (∃ t ∈ vals a N, q ∣ t) ∧ N/k + N/K < q

theorem all_of_fast (h : Greedy a) (hk : 0 < k)
    (fast : Fast a k) (basis : ∀ b : ℕ, 1 < b → b < k → b ∣ m^2) :
    ∀ w : ℕ, 0 < w → m ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w := by
  obtain ⟨K,hK,hf⟩ := fast
  obtain ⟨N₀,hg⟩ := prefix_density h K
  intro w hw hd
  obtain ⟨N,hN,q,hp,seen,hq⟩ := hf (N₀ + (w+2)*k)
  have h1 : w+2 ≤ N/k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have h2 : (gaps a N).card ≤ N/K := by
    rw [Nat.le_div_iff_mul_le hK, mul_comm]
    exact hg _ (by omega)
  have h3 := (Nat.le_add_right (N/k) (N/K)).trans_lt hq
  have h4 : N/k + (gaps a N).card < q :=
    (Nat.add_le_add_left h2 _).trans_lt hq
  have hv := early_of_prime h hp (by omega) seen hk h4 basis w hw hd (by omega)
  obtain ⟨⟨r,c⟩,hi,he⟩ := mem_image.mp hv
  exact ⟨r,c,(mem_cells.mp hi).1,he⟩

/-- It suffices that limsup of the largest prime factor seen by slot N
divided by N exceeds one fifth. -/
theorem all_six_of_fast (h : Greedy a) (fast : Fast a 5) :
    ∀ w : ℕ, 0 < w → 6 ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w := by
  apply all_of_fast h (by decide) fast
  intro b hb hb'
  interval_cases b <;> decide

/-- The stronger threshold one third would give all even numbers. -/
theorem all_even_of_fast (h : Greedy a) (fast : Fast a 3) :
    ∀ w : ℕ, 0 < w → 2 ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w := by
  apply all_of_fast h (by decide) fast
  intro b hb hb'
  interval_cases b
  decide

end Triangle.Six

namespace Triangle.Six
open Mesh Exact Density Finset
open scoped Classical

variable {a : ℕ → ℕ → ℕ}

def Complete (a : ℕ → ℕ → ℕ) (b : ℕ) :=
  ∀ w : ℕ, 0 < w → b ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w

/-- For a fixed finite menu, long runs eventually certify a complete step.
The bound is not effective. -/
theorem menu (a : ℕ → ℕ → ℕ) (B : ℕ) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ b ≤ B, 0 < b → ∀ N, Run a N q b → Complete a b := by
  have pick (b : ℕ) : ∃ z : ℕ, ¬ Complete a b →
      0 < z ∧ b ∣ z ∧ ¬ ∃ r c : ℕ, c ≤ r ∧ a r c = z := by
    by_cases ht : Complete a b
    · exact ⟨0,fun hn => False.elim (hn ht)⟩
    unfold Complete at ht
    push Not at ht
    obtain ⟨z,zh,zd,zm⟩ := ht
    exact ⟨z,fun _ => ⟨zh,zd,by push Not; exact zm⟩⟩
  choose z hz using pick
  refine ⟨(range (B+1)).sup z,?_⟩
  intro q hq b hb hpos N hr
  by_contra hbad
  obtain ⟨ht,⟨j,hj⟩,hm⟩ := hz b hbad
  have hle := (le_sup (f := z) (mem_range.mpr (Nat.lt_succ_of_le hb))).trans hq
  have hjp : 1 ≤ j := by by_contra! ht'; rw [show j = 0 by omega,mul_zero] at hj; omega
  have hjq : j ≤ q := (Nat.le_mul_of_pos_left _ hpos).trans (hj ▸ hle)
  obtain ⟨r,c,_,hc,he⟩ := hr _ hjp hjq
  exact hm ⟨r,c,hc,he.trans hj.symm⟩

/-- Every sufficiently large prime q first appears at b*q with b squarefree
and at most 30. Every multiple of that b appears in the triangle. -/
theorem finite_first_multipliers (h : Greedy a) :
    ∃ Q : ℕ, ∀ q ≥ Q, q.Prime → ∃ b : ℕ, 1 < b ∧ b ≤ 30 ∧
      FirstPrime a q b ∧ (∀ d : ℕ, 1 < d → ¬ d^2 ∣ b) ∧ Complete a b := by
  obtain ⟨A,ha⟩ := near_full_step h (by decide : 0 < 30)
    (by decide : 3*Nat.totient 30 < 30) 100 (by decide)
  obtain ⟨B,hb⟩ := prefix_density h 3000
  obtain ⟨C,hc⟩ := menu a 30
  refine ⟨A+B+C+10,?_⟩
  intro q hq hp
  let N := 30*q + q/2
  obtain ⟨r,c,hs,hr,he⟩ := ha N (by unfold N; omega) (30*q) (by omega)
    (dvd_mul_right _ _) (by unfold N; omega)
  have seen : ∃ t ∈ vals a N, q ∣ t :=
    ⟨30*q,mem_image.mpr ⟨(r,c),mem_cells.mpr ⟨hr,hs⟩,he⟩,dvd_mul_left _ _⟩
  obtain ⟨b,hb₁,hfirst,hsq,run,_⟩ := introduction h hp (by omega) seen
  have hsmall : b ≤ 30 := by
    by_contra! hlarge
    have hi : q ≤ N/31 + (gaps a N).card := run_limit (show 31 ≤ b from hlarge) (by decide : 0 < 31) run
    have hj := hb N (by unfold N; omega)
    unfold N at hi hj
    omega
  exact ⟨b,hb₁,hsmall,hfirst,hsq,hc q (by omega) b hsmall (by omega) N run⟩

/-- A single missing multiple of six would eventually preclude *all*
introductions with multiplier two or three. -/
theorem missing_restricts (h : Greedy a) (hm : ¬ Complete a 6) :
    ∃ Q : ℕ, ∀ q ≥ Q, q.Prime → ∃ b : ℕ, 5 ≤ b ∧ b ≤ 30 ∧
      FirstPrime a q b ∧ (∀ d : ℕ, 1 < d → ¬ d^2 ∣ b) ∧ Complete a b := by
  obtain ⟨Q,hQ⟩ := finite_first_multipliers h
  refine ⟨Q,?_⟩
  intro q hq hp
  obtain ⟨b,hb,hsmall,hfirst,hsq,hall⟩ := hQ q hq hp
  refine ⟨b,?_,hsmall,hfirst,hsq,hall⟩
  by_contra! hh
  have hfour := hsq 2 (by decide)
  have hd : b ∣ 6 := by interval_cases b <;> first | decide | exact False.elim (hfour (by decide))
  exact hm (fun w hw hdiv => hall w hw (hd.trans hdiv))

end Triangle.Six

namespace Triangle.Six
open Mesh Exact Density Finset OMA.S_oeis_a394409
open scoped Classical

variable {a : ℕ → ℕ → ℕ} {q b : ℕ}

/-- The first occurrence of a prime divisor determines one multiplier. -/
theorem first_unique {b' : ℕ} (hq : 0 < q)
    (hb : FirstPrime a q b) (hc : FirstPrime a q b') : b = b' := by
  obtain ⟨r,c,hr,he,ha⟩ := hb
  obtain ⟨s,d,hs,hf,hb'⟩ := hc
  have h₁ : ¬Earlier r c s d := by
    intro h
    exact ha (b'*q) (mem_image.mpr ⟨(s,d),mem_cells.mpr ⟨hs,earlier_slot hs h⟩,hf⟩)
      (dvd_mul_left _ _)
  have h₂ : ¬Earlier s d r c := by
    intro h
    exact hb' (b*q) (mem_image.mpr ⟨(r,c),mem_cells.mpr ⟨hr,earlier_slot hr h⟩,he⟩)
      (dvd_mul_left _ _)
  obtain ⟨rfl,rfl⟩ := OMA.R_oeis_a394409_R1.earlier_antisymm h₁ h₂
  exact Nat.eq_of_mul_eq_mul_right hq (he.symm.trans hf)

/-- For each fixed multiplier b, infinitely many prime introductions at
b*q force every positive multiple of b to occur. -/
theorem complete_of_repeated (h : Greedy a)
    (hi : ∀ L : ℕ, ∃ q ≥ L, q.Prime ∧ FirstPrime a q b) : Complete a b := by
  obtain ⟨Q,hQ⟩ := finite_first_multipliers h
  obtain ⟨q,hq,hp,ht⟩ := hi Q
  obtain ⟨c,_,_,hc,_,hall⟩ := hQ q hq hp
  exact (first_unique hp.pos hc ht) ▸ hall

/-- It suffices that arbitrarily large primes enter at twice the prime. -/
theorem even_of_twice (h : Greedy a)
    (hi : ∀ L : ℕ, ∃ q ≥ L, q.Prime ∧ FirstPrime a q 2) :
    ∀ w : ℕ, 0 < w → 2 ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w :=
  complete_of_repeated h hi

/-- The choice between twice and three times the prime can vary with q. -/
theorem six_of_twice_or_thrice (h : Greedy a)
    (hi : ∀ L : ℕ, ∃ q ≥ L, q.Prime ∧ (FirstPrime a q 2 ∨ FirstPrime a q 3)) :
    ∀ w : ℕ, 0 < w → 6 ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w := by
  change Complete a 6
  by_contra hn
  obtain ⟨Q,hQ⟩ := missing_restricts h hn
  obtain ⟨q,hq,hp,ht⟩ := hi Q
  obtain ⟨c,hc,_,hf,_⟩ := hQ q hq hp
  rcases ht with h₂|h₃
  · have := first_unique hp.pos hf h₂
    omega
  · have := first_unique hp.pos hf h₃
    omega

/-- Only these fifteen multipliers could survive if any multiple of six
were missing. Multiplier six itself is excluded by completeness. -/
theorem fifteen_candidates (h : Greedy a) (hn : ¬ Complete a 6) :
    ∃ Q : ℕ, ∀ q ≥ Q, q.Prime → ∀ b, FirstPrime a q b →
      b ∈ ({5,7,10,11,13,14,15,17,19,21,22,23,26,29,30} : Finset ℕ) := by
  obtain ⟨Q,hQ⟩ := missing_restricts h hn
  refine ⟨Q,?_⟩
  intro q hq hp b hf
  obtain ⟨d,hl,hu,hd,hs,hc⟩ := hQ q hq hp
  have he := first_unique hp.pos hf hd
  subst d
  have hn6 : b ≠ 6 := by intro heq; subst b; exact hn hc
  have hn4 := hs 2 (by decide)
  have hn9 := hs 3 (by decide)
  have hn25 := hs 5 (by decide)
  norm_num at hn4 hn9 hn25
  simp only [mem_insert,mem_singleton]
  omega

end Triangle.Six

import OMAStatements.S_santa_claus_config_lp_gap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Separate the search for indivisible bundles from the search for values.
The integer c i C is a multiplicity, with a common denominator d. Each
integral allocation must have a losing bundle B. Against every supported
bundle C we record the row 1_C - 2*1_B. A nonempty list of rows with
nonpositive sum is a checkable obstruction, independently of item prices.
H1 bounds the length that needs testing. H2 asks for finite discrete data.
Its denominator bound comes from applying H1 separately to item loads
and to both signs of the differences between player totals. The converse
is not needed for this implication.

Source of the CLP and allocation conventions: Boehmer and Huang,
arXiv:2611.15392, section 1. The certificate uses the theorem of alternatives
for a finite system of strict inequalities, with nonnegative prices.
-/

namespace OMA.R_santa_claus_config_lp_gap_R1

open Finset OMA.S_santa_claus_config_lp_gap

/-- Bounded integer alternative. Repetitions in a list are allowed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Finset (Fin n → ℤ)),
    (∀ a ∈ D, ∀ j, -2 ≤ a j ∧ a j ≤ 1) →
    (∀ L : List (Fin n → ℤ), L ≠ [] → L.length ≤ 3 ^ (2 ^ n - 1) →
      (∀ a ∈ L, a ∈ D) → ∃ j, 0 < L.sum j) →
    ∃ w : Fin n → ℝ, (∀ j, 0 ≤ w j) ∧ ∀ a ∈ D, 0 < ∑ j, (a j : ℝ) * w j

/-- Discrete obstruction. The search is finite once m and n are fixed. -/
def H2 : Prop :=
  ∃ (m n d : ℕ) (W : Fin m → Finset (Fin n))
    (c : Fin m → Finset (Fin n) → ℕ) (D : Finset (Fin n → ℤ)),
    0 < m ∧ 0 < d ∧ d ≤ 3 ^ (2 ^ (n + (m + m)) - 1) ∧
    (∀ i C, 0 < c i C → C ⊆ W i) ∧
    (∀ i, ∑ C, c i C = d) ∧
    (∀ j, ∑ i, ∑ C ∈ univ.filter (fun C => j ∈ C), c i C ≤ d) ∧
    (∀ a ∈ D, ∀ j, -2 ≤ a j ∧ a j ≤ 1) ∧
    (∀ A : Fin m → Finset (Fin n), (∀ i, A i ⊆ W i) →
      (∀ i k, i ≠ k → Disjoint (A i) (A k)) →
      ∃ i, ∀ k C, 0 < c k C →
        (fun j => (if j ∈ C then 1 else 0) - (if j ∈ A i then 2 else 0)) ∈ D) ∧
    (∀ L : List (Fin n → ℤ), L ≠ [] → L.length ≤ 3 ^ (2 ^ n - 1) →
      (∀ a ∈ L, a ∈ D) → ∃ j, 0 < L.sum j)

theorem score {n : ℕ} (C B : Finset (Fin n)) (w : Fin n → ℝ) :
    (∑ j, (((if j ∈ C then 1 else 0 : ℤ) - (if j ∈ B then 2 else 0) : ℤ) : ℝ) * w j)
      = (∑ j ∈ C, w j) - 2 * ∑ j ∈ B, w j := by
  simp only [Int.cast_sub, sub_mul, sum_sub_distrib]
  simp [ite_mul, sum_ite_mem, mul_sum]

theorem main : H1 → H2 → type_of% @OMA.S_santa_claus_config_lp_gap.main := by
  rintro sep ⟨m,n,d,W,c,D,hm,hd,_,hw,hc,hcap,hD,hlose,htrade⟩
  obtain ⟨w,hn,hpos⟩ := sep n D hD htrade
  let I : SC := ⟨m,n,w,W⟩
  have loss (A : Fin m → Finset (Fin n)) (ha : ∀ i, A i ⊆ W i)
      (hb : ∀ i k, i ≠ k → Disjoint (A i) (A k)) :
      ∃ i, ∀ k C, 0 < c k C → 2 * I.val (A i) < I.val C := by
    obtain ⟨i,hi⟩ := hlose A ha hb
    refine ⟨i, fun k C h => ?_⟩
    have z := hpos _ (hi k C h)
    rw [score] at z
    exact sub_pos.mp z
  let S := univ.filter fun C => ∃ k, 0 < c k C
  have hS : S.Nonempty := by
    let i : Fin m := ⟨0,hm⟩
    by_contra he
    have hz : ∀ C, c i C = 0 := by
      intro C
      by_contra h
      exact he ⟨C,mem_filter.mpr ⟨mem_univ _,i,Nat.pos_of_ne_zero h⟩⟩
    have a := hc i
    simp [hz] at a
    omega
  obtain ⟨C,hC,hmin⟩ := exists_min_image S (fun B => I.val B) hS
  obtain ⟨k,hk⟩ := (mem_filter.mp hC).2
  obtain ⟨i,hi⟩ := loss (fun _ => ∅) (by simp) (by simp)
  have ht := hi k C hk
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨I, I.val C, hm, ?_, ?_, ?_⟩
  · simpa [SC.val] using ht
  · refine ⟨hn, fun j B => (c j B : ℝ) * (d : ℝ)⁻¹, ?_, ?_, ?_, ?_⟩
    · intro j B
      positivity
    · intro j B hp
      have h : 0 < c j B := Nat.pos_of_ne_zero fun he => by simp [he] at hp
      exact ⟨hw j B h, hmin B (mem_filter.mpr ⟨mem_univ _,j,h⟩)⟩
    · intro j
      change ∑ B : Finset (Fin n), (c j B : ℝ) * (d : ℝ)⁻¹ = 1
      rw [← sum_mul, ← Nat.cast_sum, hc, mul_inv_cancel₀ hd'.ne']
    · intro j
      change ∑ i, ∑ B ∈ univ.filter (fun B => j ∈ B), (c i B : ℝ) * (d : ℝ)⁻¹ ≤ 1
      simp only [← sum_mul, ← Nat.cast_sum]
      rw [← div_eq_mul_inv, div_le_one hd']
      exact_mod_cast hcap j
  · intro A h
    obtain ⟨j,hj⟩ := loss A h.1 h.2
    exact ⟨j,hj k C hk⟩

end OMA.R_santa_claus_config_lp_gap_R1

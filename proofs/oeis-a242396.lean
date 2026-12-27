import OMAStatements.S_oeis_a242396
import Mathlib

namespace OMA.A242396Proof

open OMA.S_oeis_a242396 PowerSeries

lemma rows_iff (n M : ℕ) (h1 : 3 * M ^ 2 ≤ 4 * n ^ 2) (h2 : 4 * n ^ 2 < 3 * (M + 1) ^ 2) (k : ℤ) :
    RowMeetsCircle n k ↔ -(M : ℤ) - 1 ≤ k ∧ k ≤ M := by
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1r : (3 : ℝ) * (M : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast h1
  have h2r : (4 : ℝ) * (n : ℝ) ^ 2 < 3 * ((M : ℝ) + 1) ^ 2 := by exact_mod_cast h2
  have sq : ∀ t : ℝ, (t * (Real.sqrt 3 / 2)) ^ 2 = 3 * t ^ 2 / 4 := by
    intro t; rw [mul_pow, div_pow, s3]; ring
  let d := Real.sqrt 3 / 2
  have hd : 0 < d := by unfold d; positivity
  constructor
  · rintro ⟨x,y,e,l,u⟩
    have lt : y^2 < (((M:ℝ)+1)*d)^2 := by
      rw [sq]
      nlinarith [sq_nonneg x]
    rw [sq_lt_sq, abs_of_pos (by positivity : 0 < ((M:ℝ)+1)*d), abs_lt] at lt
    have lo : -((M:ℝ)+1) < k + 1 := by
      apply lt_of_mul_lt_mul_right _ hd.le
      rw [neg_mul]
      exact lt.1.trans_le u
    have hi : (k:ℝ) < (M:ℝ)+1 :=
      lt_of_mul_lt_mul_right (l.trans_lt lt.2) hd.le
    norm_cast at lo hi
    omega
  · rintro ⟨l,u⟩
    have hl : -(M:ℝ)-1 ≤ k := by exact_mod_cast l
    have hu : (k:ℝ) ≤ M := by exact_mod_cast u
    -- Pick the higher of the lower row edge and the bottom of the inner strip.
    let t := max (k:ℝ) (-(M:ℝ))
    have ht : |t| ≤ M := abs_le.mpr ⟨le_max_right _ _, max_le hu (by linarith)⟩
    have bound : 0 ≤ (n:ℝ)^2 - (t*d)^2 := by
      rw [sq]
      nlinarith [sq_le_sq.mpr (ht.trans (le_abs_self _))]
    refine ⟨√((n:ℝ)^2 - (t*d)^2), t*d, ?_, mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le, ?_⟩
    · rw [Real.sq_sqrt bound]; ring
    · exact mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) hd.le

lemma a_eq (n M : ℕ) (h1 : 3 * M ^ 2 ≤ 4 * n ^ 2) (h2 : 4 * n ^ 2 < 3 * (M + 1) ^ 2) :
    a n = 2 * M + 2 := by
  unfold a
  have : Nat.card {k : ℤ // RowMeetsCircle n k} = Nat.card (Finset.Icc (-(M : ℤ) - 1) M) := by
    apply Nat.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl ℤ) (fun k => by simpa using rows_iff n M h1 h2 k)
  rw [this, Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
  omega

lemma a83 : a 83 = 192 := a_eq 83 95 (by decide) (by decide)
lemma a84 : a 84 = 194 := a_eq 84 96 (by decide) (by decide)
lemma a96 : a 96 = 222 := a_eq 96 110 (by decide) (by decide)
lemma a97 : a 97 = 226 := a_eq 97 112 (by decide) (by decide)

end OMA.A242396Proof

open OMA.A242396Proof OMA.S_oeis_a242396 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a242396.main) := by
  intro h
  have h97 := congrArg (coeff 97) h
  simp [mul_sub, mul_add, coeff_mul_X_pow', mul_comm _ X, coeff_X, ← map_ofNat C] at h97
  norm_num [a83, a84, a96, a97] at h97

import OMAReductions.R_oeis_a358617_R1_H2_R1

-- Credit: @yi908478-oss
-- The binary submask formulation is due to @TheBeems in the parent.
-- See also the related binomial transform for A358616 by @micmor624.
namespace BinaryRow

open Finset

-- Lucas at the last bit, followed by recursion on the remaining bits.
lemma digit (k t : ℕ) :
    k.choose t % 2 = if t &&& k = t then 1 else 0 := by
  induction k using Nat.strong_induction_on generalizing t with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      cases t <;> simp
    have tail := ih (k / 2) (by omega) (t / 2)
    have mask : t &&& k = t ↔ t / 2 &&& k / 2 = t / 2 ∧ t % 2 ≤ k % 2 := by
      have hi : (t &&& k) / 2 = t / 2 &&& k / 2 := Nat.and_div_two
      have lo : (t &&& k) % 2 = 1 ↔ t % 2 = 1 ∧ k % 2 = 1 := Nat.and_mod_two_eq_one
      omega
    have luc : k.choose t % 2 = ((k % 2).choose (t % 2) * (k / 2).choose (t / 2)) % 2 :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [luc, Nat.mul_mod, tail]
    simp only [mask]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h|h <;>
      rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with e|e <;>
      by_cases b : t / 2 &&& k / 2 = t / 2 <;> simp [h, e, b]

def row (f : ℕ → ℕ) (k j : ℕ) : ℕ :=
  ∑ t ∈ range (k+1), k.choose t * f (j+t)

lemma row_step (f : ℕ → ℕ) (k j : ℕ) :
    row f (k+1) j = row f k j + row f k (j+1) := by
  unfold row
  rw [sum_range_succ' (fun t => (k+1).choose t * f (j+t)),
      sum_range_succ' (fun t => k.choose t * f (j+t)) k]
  have ex (t : ℕ) : f (j+1+t) = f (j+(t+1)) := by rw [show j+1+t = j+(t+1) by omega]
  have pascal (t : ℕ) : (k+1).choose (t+1) = k.choose t + k.choose (t+1) := rfl
  simp only [pascal, add_mul, sum_add_distrib, Nat.choose_zero_right,
    one_mul, zero_add, add_zero, ex]
  rw [sum_range_succ (fun t => k.choose (t+1) * f (j+(t+1))) k]
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), zero_mul, add_zero]
  omega

lemma iterate (u : ℕ → ℕ → ℕ)
    (step : ∀ k j : ℕ, 0 < j → u (k+1) j % 2 = (u k j + u k (j+1)) % 2)
    (k j : ℕ) (hj : 0 < j) : u k j ≡ row (u 0) k j [MOD 2] := by
  induction k generalizing j with
  | zero => simp [row, Nat.ModEq.refl]
  | succ k ih =>
    rw [row_step]
    have h : u (k+1) j ≡ u k j + u k (j+1) [MOD 2] := step k j hj
    exact h.trans ((ih j hj).add (ih (j+1) (by omega)))

end BinaryRow

open BinaryRow Finset

theorem OMA.solution : OMA.R_oeis_a358617_R1_H2_R1.H1 := by
  intro u step k j hj
  rw [sum_filter]
  apply (iterate u step k j hj).trans
  apply Nat.ModEq.sum
  intro t _
  have h : k.choose t ≡ (if t &&& k = t then 1 else 0) [MOD 2] := by
    unfold Nat.ModEq
    rw [digit]
    split <;> rfl
  simpa only [ite_mul, one_mul, zero_mul] using h.mul_right (u 0 (j+t))

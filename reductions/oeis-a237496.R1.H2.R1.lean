import OMAReductions.R_oeis_a237496_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- Reduction oeis-a237496.R1.H2.R1 of step oeis-a237496.R1.H2
-- Credit: @sbkoth

/-
# Reduction of the Dusart-type upper bound to prime arguments

For all real `x ≥ 5393`, we have `log x ≥ 12 * log 2 > 1 + 139/125`.
Using `log (b / a) ≤ b / a - 1`, it follows without calculus that
`x ↦ x / (log x - 139/125)` is nondecreasing on `[5393, ∞)`.
Since `5393` is prime and `primeCounting` only jumps at primes, for any
real `x > 5393` we take the largest prime `p ∈ [5393, ⌊x⌋₊]` and obtain
`primeCounting ⌊x⌋₊ = primeCounting p ≤ p / (log p - 139/125) ≤ x / (log x - 139/125)`.

We then split the prime-only problem at Dusart's 1998 threshold `60184`:
- `H1`: finite check on primes `p ∈ [5393, 60184]`.
- `H2`: asymptotic tail on primes `p > 60184` (strictly implied by Dusart's
  1998 Theorem 1.10 bound `π(x) < x / (log x - 1.1)` for `x ≥ 60184`).
-/

namespace OMA.R_oeis_a237496_R1_H2_R1

private lemma log_ge_add_one {a : ℝ} (ha : 5393 ≤ a) : 139 / 125 + 1 ≤ Real.log a := by
  have h1 : (2 : ℝ) ^ (12 : ℕ) ≤ a := by norm_num; linarith
  have h2 : (12 : ℝ) * Real.log 2 ≤ Real.log a := by
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at this
  linarith [Real.log_two_gt_d9]

private lemma rhs_mono {a b : ℝ} (ha : 5393 ≤ a) (hab : a ≤ b) :
    a / (Real.log a - 139 / 125) ≤ b / (Real.log b - 139 / 125) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hda : 0 < Real.log a - 139 / 125 := by linarith [log_ge_add_one ha]
  have hdb : 0 < Real.log b - 139 / 125 := by linarith [log_ge_add_one (ha.trans hab)]
  rw [div_le_div_iff₀ hda hdb]
  have hlog : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb_pos.ne' ha_pos.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have heq : b / a - 1 = (b - a) / a := by field_simp
    linarith
  have hmul : a * (Real.log b - Real.log a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left hlog ha_pos.le
    have heq : a * ((b - a) / a) = b - a := by field_simp
    linarith
  have hge1 : b - a ≤ (b - a) * (Real.log a - 139 / 125) := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ Real.log a - 139 / 125 by linarith [log_ge_add_one ha])
      (sub_nonneg.mpr hab)
    linarith
  linarith

private lemma primeCounting_eq_of_no_prime {p n : ℕ} (hpn : p ≤ n)
    (hno : ∀ k, p < k → k ≤ n → ¬ k.Prime) :
    Nat.primeCounting n = Nat.primeCounting p := by
  induction n with
  | zero =>
    have : p = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases h : p = n + 1
    · subst h; rfl
    · have hle : p ≤ n := by omega
      have hnp : ¬ (n + 1).Prime := hno (n + 1) (by omega) le_rfl
      have hstep : Nat.primeCounting (n + 1) = Nat.primeCounting n := by
        simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hnp]
      rw [hstep, ih hle fun k h1 h2 => hno k h1 (by omega)]

private lemma exists_largest_prime_le {n : ℕ} (hn : 5393 ≤ n) :
    ∃ p : ℕ, 5393 ≤ p ∧ p ≤ n ∧ p.Prime ∧ Nat.primeCounting n = Nat.primeCounting p := by
  let S := (Finset.Icc 5393 n).filter Nat.Prime
  have h5393 : Nat.Prime 5393 := by norm_num
  have hne : S.Nonempty := ⟨5393, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, h5393⟩⟩
  let p := S.max' hne
  have hp_mem : p ∈ S := Finset.max'_mem S hne
  rcases Finset.mem_filter.mp hp_mem with ⟨hp_Icc, hp_prime⟩
  rcases Finset.mem_Icc.mp hp_Icc with ⟨hp_lo, hp_hi⟩
  refine ⟨p, hp_lo, hp_hi, hp_prime, primeCounting_eq_of_no_prime hp_hi ?_⟩
  intro k hpk hkn hk_prime
  have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkn⟩, hk_prime⟩
  exact absurd (Finset.le_max' S k hk_mem) (by omega)

/-- Finite check on primes `p ∈ [5393, 60184]`. -/
def H1 : Prop :=
  ∀ p : ℕ, 5393 ≤ p → p ≤ 60184 → p.Prime →
    (Nat.primeCounting p : ℝ) ≤ (p : ℝ) / (Real.log (p : ℝ) - 139 / 125)

/-- Asymptotic tail on primes `p > 60184` (implied by Dusart's 1998 bound `π(x) < x/(log x - 1.1)`). -/
def H2 : Prop :=
  ∀ p : ℕ, 60184 < p → p.Prime →
    (Nat.primeCounting p : ℝ) ≤ (p : ℝ) / (Real.log (p : ℝ) - 139 / 125)

theorem main : H1 → H2 → OMA.R_oeis_a237496_R1.H2 := by
  intro h1 h2 x hx
  have hfloor : 5393 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  obtain ⟨p, hp_lo, hp_hi, hp_prime, hpc⟩ := exists_largest_prime_le hfloor
  have hpx : (p : ℝ) ≤ x := (Nat.cast_le.mpr hp_hi).trans (Nat.floor_le (by linarith))
  have hp_r : (5393 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_lo
  rw [hpc]
  have hbound : (Nat.primeCounting p : ℝ) ≤ (p : ℝ) / (Real.log (p : ℝ) - 139 / 125) := by
    by_cases hle : p ≤ 60184
    · exact h1 p hp_lo hle hp_prime
    · exact h2 p (by omega) hp_prime
  exact hbound.trans (rhs_mono hp_r hpx)

end OMA.R_oeis_a237496_R1_H2_R1

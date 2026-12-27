import OMAStatements.S_oeis_a390394
/-
证明思路（Erdős 301）
选取 N/3 < x ≤ N 的分母。若 1/a 等于 k ≥ 2 项不同单位分数之和，则 k a < N，
所以只要排除二项等式。下半段新增的分母是奇数，等式的两个尾项
只能来自上半段。repairedCarrier 从新增分母中删去所有这样的首项。

E1.An.RoughThirdBudgets 给出三项计数。令 ρ = roughDensity L。
上半段损失至多 ρN/48，下半段提供至少 ρN/12，冲突首项至多 ρN/48。
roughThirdSet_card_lower_bound 因此给出 N/2 + ρN/24。
E7.An 中的矩估计和筛法按二进区间控制冲突数，最后由
exists_eventualRoughThirdBudgets 固定 L，使 ρ 与 N 无关。
exceedsHalf 将集合上的等式转为由 Fin 索引的等式，再应用此下界。

Erdős 301. Adapted from Donald Della Pietra's positive-density construction
and its analytic estimates, with the unrelated results removed and names
shortened for the single-file limit.
https://github.com/donalddellapietra/erdos-301-proof
https://github.com/donalddellapietra/erdos-327-proof

The Mertens section adapts Mathlib/NumberTheory/Mertens.lean from
teorth/mathlib4 at da1f94df976c7cd38117281c57d6ee3046c8d104.
Copyright (c) 2026 Terence Tao. All rights reserved.
Apache 2.0, https://www.apache.org/licenses/LICENSE-2.0
Authors: Alastair Irving, Pietro Monticone, Robby Sneiderman, Guiseppe Sorge,
Terence Tao, Yan Yablonovskiy, Yi Yuan.
-/
namespace Mertens
open Nat hiding log log_pos
open Finset Filter Real Chebyshev intervalIntegral Asymptotics MeasureTheory Topology
open ArithmeticFunction hiding log
open scoped Nat.Prime
theorem sum_log_eq_log_factorial (N : ℕ) : ∑ n ∈ Ioc 0 N, log n = log N.factorial := by
  rw [← prod_Ico_id_eq_factorial, ← log_prod (by intros; simp; grind), prod_natCast]
  rfl
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have (n : ℕ) : log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← floor_div_natCast]
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) : ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * log x - x + log x + 1
    := by
  have h1 := floor_le (by linarith : 0 ≤ x)
  have h2 : 1 ≤ ⌊x⌋₊ := by simpa
  calc
    _ ≤ (∫ t in (1:ℕ)..⌊x⌋₊, log t) + log x := by
      rw [← Icc_add_one_left_eq_Ioc, ← sum_Ico_add_eq_sum_Icc (by simpa)]
      gcongr
      exact (strictMonoOn_log.monotoneOn.mono (by grind)).sum_le_integral_Ico h2
    _ ≤ (∫ t in 1..x, log t) + log x := by
      norm_cast; gcongr
      apply integral_mono_interval (by rfl) (mod_cast h2) h1 _ intervalIntegrable_log'
      exact ae_restrict_of_forall_mem (by measurability) (fun _ _ ↦ (log_pos (by grind)).le)
    _ = _ := by simp; ring
theorem sum_log_le' {x : ℝ} (hx : 1 ≤ x) : ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * log x := by
  linarith [sum_log_le hx, log_le_sub_one_of_pos (by linarith)]
theorem le_sum_log {x : ℝ} (hx : 1 ≤ x) :
    x * log x - x - log x + 1 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n := by
  have : 1 ≤ ⌊x⌋₊ := by simpa
  calc
    _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
      rw [← Icc_add_one_left_eq_Ioc, zero_add, ← add_sum_Ioc_eq_sum_Icc this, cast_one,
      log_one, ← Ico_add_one_add_one_eq_Ioc, zero_add, ← sum_Ico_add']
      exact_mod_cast ((strictMonoOn_log.mono (by grind)).monotoneOn.integral_le_sum_Ico this).ge
    _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
      nth_rw 3 [integral_symm]
      rw [sub_neg_eq_add, integral_add_adjacent_intervals] <;> simp
    _ ≥ (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log x := by
      gcongr
      apply integral_mono_on (floor_le (by linarith)) (by simp) (by simp)
      intro _ _; rify at this; gcongr <;> grind
    _ ≥ _ := by
      have : 0 ≤ log x := log_nonneg hx
      have : x - ⌊x⌋₊ ≤ 1 := by linarith [lt_floor_add_one x]
      grw [integral_log, log_one, intervalIntegral.integral_const, smul_eq_mul, this]
      linarith
theorem le_sum_log' {x : ℝ} (hx : 1 ≤ x) : x * log x - 2 * x ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n := by
  linarith [le_sum_log hx, log_le_self (by linarith)]
theorem le_sum_log_nat {N : ℕ} : N * log N - N ≤ ∑ n ∈ Ioc 0 N, log n := by
  by_cases! hN : N = 0
  · simp [hN]
  have : 0 ≤ log N := by positivity
  have : 0 ≤ log (2 * Real.pi) := log_nonneg (by linarith [two_le_pi])
  grw [sum_log_eq_log_factorial, ← Stirling.le_log_factorial_stirling hN]
  linarith
private lemma inv_div_log_sq_nonneg {x t : ℝ} (ht : t ∈ Set.Ioi x) (hx : 1 < x)
    : 0 ≤ t⁻¹ / (log t)^2 := by
  have : 0 < t := by grind
  positivity
private lemma integrable_const_div_mul_log_sq {x : ℝ} (C : ℝ) (hx : 2 ≤ x) :
    IntegrableOn (fun t ↦ (t⁻¹ / (log t)^2) * C) (.Ioi x) volume :=
  (integrableOn_inv_div_log_sq_Ioi (by linarith)).mul_const _
private lemma integ_div_mul_log_sq {x : ℝ} (C : ℝ) (hx : 2 ≤ x) :
    ∫ (t : ℝ) in .Ioi x, (t⁻¹ / (log t)^2) * C = C / log x := by
  rw [MeasureTheory.integral_mul_const, integral_inv_div_log_sq_Ioi (by linarith)]
  field
class Weight where
  toFun : ℕ → ℝ
  map_zero' : toFun 0 = 0
  map_one' : toFun 1 = 0
  lowerBound : ℝ
  upperBound : ℝ
  le_first' : ∀ x ≥ 1, lowerBound ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, toFun n - log x
  first_le' : ∀ x ≥ 1, ∑ n ∈ Ioc 0 ⌊x⌋₊, toFun n - log x ≤ upperBound
  C₀ : ℝ
  toFun_bound (n : ℕ) : |toFun n| ≤ C₀ * log n / n
namespace Weight
noncomputable instance instCoefn : CoeFun Weight (fun _ ↦ ℕ → ℝ) where
  coe f := f.toFun
open intervalIntegral
variable [f : Weight] (x : ℝ) (N : ℕ)
@[simp] lemma map_zero : f 0 = 0 := f.map_zero'
@[simp] theorem map_one : f 1 = 0 := f.map_one'
noncomputable def E₁ := ∑ n ∈ Ioc 0 ⌊x⌋₊, f n - log x
lemma sum_eq : ∑ n ∈ Ioc 0 ⌊x⌋₊, f n = log x + E₁ x := by grind [E₁]
lemma sum_eq' : ∑ n ∈ Icc 0 ⌊x⌋₊, f n = log x + E₁ x := by
  simpa [← add_sum_Ioc_eq_sum_Icc] using sum_eq x
lemma sum_eq_nat : ∑ n ∈ Ioc 0 N, f n = log N + E₁ N := by simpa using sum_eq N
lemma le_first {t : ℝ} (ht : t ≥ 1) : lowerBound ≤ E₁ t := le_first' t ht
lemma first_le {t : ℝ} (ht : t ≥ 1) : E₁ t ≤ upperBound := first_le' t ht
lemma apply_bound (n : ℕ) : |f n| ≤ C₀ * log n / n := f.toFun_bound n
lemma hi_nonneg : 0 ≤ upperBound := by
  simpa [(by rfl : Icc 0 1 = {0, 1})] using first_le' 1 (by rfl)
lemma lo_nonpos : lowerBound ≤ 0 := by
  simpa [(by rfl : Icc 0 1 = {0, 1})] using le_first' 1 (by rfl)
lemma C₀_nonneg : 0 ≤ C₀ := by
  refine le_of_mul_le_mul_of_pos_right ?_ (by positivity : 0 < log (2 : ℕ) / (2 : ℕ))
  grw [← mul_div_assoc C₀, ← apply_bound 2]
  simp
noncomputable def C₁ := max (-lowerBound) upperBound
noncomputable def C₂ := upperBound - lowerBound
lemma C₁_nonneg : 0 ≤ C₁ := by simp [C₁, hi_nonneg, lo_nonpos]
lemma C₂_nonneg : 0 ≤ C₂ := by grind [C₂, hi_nonneg, lo_nonpos]
theorem E₁_bound {x : ℝ} (hx : 1 ≤ x) : |E₁ x| ≤ C₁ := by
  grw [abs_le, ← le_first hx, first_le hx]; grind [C₁]
theorem sum_sub_log_bound {x : ℝ} (hx : 1 ≤ x) : |∑ n ∈ Ioc 0 ⌊x⌋₊, f n - log x| ≤ C₁ := by
  simpa [sum_eq x] using E₁_bound hx
theorem sum_sub_log_bound_nat : |∑ n ∈ Ioc 0 N, f n - log N| ≤ C₁ := by
  by_cases! hN : N = 0
  · simp [hN, C₁_nonneg]
  simpa using sum_sub_log_bound (mod_cast (by omega) : 1 ≤ (N : ℝ))
theorem sum_sub_log_bounded : (fun x ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, f n - log x)
    =O[atTop] fun _ ↦ (1 : ℝ) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one, eventually_atTop]
  exact ⟨C₁, 1, fun _ ↦ sum_sub_log_bound⟩
theorem sum_sub_log_bounded_nat : (fun N ↦ ∑ n ∈ Ioc 0 N, f n - log N)
    =O[atTop] fun _ ↦ (1 : ℝ) := by
  convert! sum_sub_log_bounded.comp_tendsto tendsto_natCast_atTop_atTop
  simp
theorem sum_asymp : (∑ n ∈ Ioc 0 ⌊·⌋₊, f n) ~[atTop] log :=
  sum_sub_log_bounded.trans_isLittleO (isLittleO_const_log_atTop)|>.isEquivalent
theorem sum_asymp_nat : (∑ n ∈ Ioc 0 ·, f n) ~[atTop] (log ↑·) := by
  convert! sum_asymp.comp_tendsto tendsto_natCast_atTop_atTop
  simp
noncomputable def M := (∫ t in .Ioi 2, (t⁻¹ / (log t)^2) * E₁ t) + 1 - log (log 2)
noncomputable def E₂ := ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * f n - log (log x) - M
lemma sum_div_log_eq' : ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * f n = log (log x) + M + E₂ x := by
  grind [E₂]
lemma sum_div_log_eq : ∑ n ∈ Ioc 0 ⌊x⌋₊, (log n)⁻¹ * f n = log (log x) + M + E₂ x := by
  simpa [← add_sum_Ioc_eq_sum_Icc, map_zero] using sum_div_log_eq' x
lemma integrable_mul_E₁ {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t ↦ (t⁻¹ / (log t)^2) * E₁ t) (.Ioi x) volume := by
  apply Integrable.mono (integrable_const_div_mul_log_sq C₁ hx)
  · exact Measurable.aestronglyMeasurable (by unfold E₁; fun_prop)
  filter_upwards [ae_restrict_mem (by measurability)] with t ht
  simp only [Set.mem_Ioi, norm_mul, norm_eq_abs] at ht ⊢
  have : 0 < log t := log_pos (by linarith)
  grw [f.E₁_bound (by linarith), le_abs_self f.C₁]
theorem M_bounds :
    M ≤ upperBound / log 2 + 1 - log (log 2) ∧ lowerBound / log 2 + 1 - log (log 2) ≤ M := by
  unfold M
  rw [← integ_div_mul_log_sq _ (by rfl), ← integ_div_mul_log_sq _ (by rfl)]
  have := integrable_mul_E₁ (by rfl)
  have : NullMeasurableSet (.Ioi (2 : ℝ)) volume := by measurability
  constructor <;> gcongr with t ht
  exacts [integrable_const_div_mul_log_sq _ (by rfl),
          inv_div_log_sq_nonneg ht (by norm_num), first_le (by grind),
          integrable_const_div_mul_log_sq _ (by rfl),
          inv_div_log_sq_nonneg ht (by norm_num), le_first (by grind)]
theorem E₂_eq {x : ℝ} (hx : 2 ≤ x) :
    E₂ x = (log x)⁻¹ * E₁ x - ∫ t in .Ioi x, (t⁻¹ / (log t)^2) * E₁ t := by
  have hcont : ContinuousOn (fun t ↦  -t⁻¹ / log t ^ 2) (.Icc 2 x) := by
    fun_prop (disch := grind [log_ne_zero])
  have : 0 < log x := log_pos (by linarith)
  suffices ∫ t in 2..x, (t⁻¹ / (log t)^2) * E₁ t = ∑ n ∈ Icc 0 ⌊x⌋₊, (log n)⁻¹ * f n -
    (log x)⁻¹ * (∑ n ∈ Icc 0 ⌊x⌋₊, f n) - log (log x) + log (log 2) by
    have := integral_interval_add_Ioi (integrable_mul_E₁ (by rfl)) (integrable_mul_E₁ hx)
    have : (log x)⁻¹ * E₁ x = (log x)⁻¹ * (∑ n ∈ Icc 0 ⌊x⌋₊, f n) - 1 := by
      rw [sum_eq']; field_simp; abel
    unfold E₂ M; linarith
  have : ∫ (t : ℝ) in 2..x, (t⁻¹ / (log t)^2) * ∑ n ∈ Icc 0 ⌊t⌋₊, f n =
      (∫ (t : ℝ) in 2..x, (t⁻¹ / (log t)^2) * log t)
      + ∫ (t : ℝ) in 2..x, (t⁻¹ / (log t)^2) * E₁ t := by
    simp only [sum_eq', mul_add]
    apply intervalIntegral.integral_add
    <;> rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    · apply (ContinuousOn.integrableOn_Icc _).mono_set Set.Ioc_subset_Icc_self
      fun_prop (disch := grind [log_ne_zero])
    · apply Integrable.mono (g := fun t ↦ t⁻¹ / (log 2 ^ 2) * C₁)
      · apply (ContinuousOn.integrableOn_Icc _).mono_set Set.Ioc_subset_Icc_self
        fun_prop (disch := grind)
      · exact Measurable.aestronglyMeasurable (by unfold E₁; fun_prop)
      · filter_upwards [ae_restrict_mem (by measurability)] with t ht
        simp only [norm_mul, norm_eq_abs, Set.mem_Ioc] at ht ⊢
        grw [f.E₁_bound (by linarith), le_abs_self f.C₁]
        have : 0 < t := by linarith
        gcongr; order
  have : ∫ (t : ℝ) in 2..x, (t⁻¹ / (log t)^2) * log t = log (log x) - log (log 2) := by
    rw [← integral_inv_div_log (by norm_num) (by linarith)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by grind [Set.uIcc_of_le, log_pos]
  rw [sum_mul_eq_sub_integral_mul₁ _ map_zero map_one x (f := fun t ↦ (log t)⁻¹)]
  · suffices ∫ t in .Ioc 2 x, deriv (fun t ↦ (log t)⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, f k =
        - ∫ t in 2..x, (t⁻¹ / (log t)^2) * ∑ n ∈ Icc 0 ⌊t⌋₊, f n by linarith
    rw [← intervalIntegral.integral_neg, integral_of_le hx]
    exact setIntegral_congr_fun (by measurability) (fun _ _ ↦ by simp [field])
  · intro t _
    have : log t ≠ 0 := log_ne_zero.mpr (by grind)
    fun_prop (disch := grind)
  · exact ContinuousOn.integrableOn_Icc (by simpa using hcont)
theorem E₂_bound {x : ℝ} (hx : 2 ≤ x) : |f.E₂ x| ≤ C₂ / log x := by
  have hx' : 1 < x := by linarith
  have := log_pos hx'
  have := f.integrable_mul_E₁ hx
  have : NullMeasurableSet (.Ioi x) volume := by measurability
  rw [f.E₂_eq hx, abs_le, C₂]
  constructor
  · calc
      _ ≥ (log x)⁻¹ * lowerBound - ∫ t in .Ioi x, (t⁻¹ / (log t)^2) * upperBound := by
        gcongr with t ht
        exacts [le_first hx'.le, integrable_const_div_mul_log_sq _ hx,
          inv_div_log_sq_nonneg ht hx', first_le (by grind)]
      _ = _ := by rw [integ_div_mul_log_sq _ hx]; simp [field]
  · calc
      _ ≤ (log x)⁻¹ * upperBound - ∫ t in .Ioi x, (t⁻¹ / (log t)^2) * lowerBound := by
        gcongr with t ht
        exacts [first_le hx'.le, integrable_const_div_mul_log_sq _ hx,
          inv_div_log_sq_nonneg ht hx', le_first (by grind)]
      _ = _ := by rw [integ_div_mul_log_sq _ hx]; simp [field]
theorem sum_div_log_sub_sub_bound {x : ℝ} (hx : 2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, (log n)⁻¹ * f n - log (log x) - M| ≤ C₂ / log x := by
  grw [← E₂_bound hx, sum_div_log_eq x]; ring_nf; simp
end Weight
section ConstructWeights
variable (x : ℝ) (N : ℕ)
noncomputable def vonMangoldtFun : ℕ → ℝ := fun n ↦ Λ n / n
noncomputable def primeFun : ℕ → ℝ := fun n ↦ if n.Prime then log n / n else 0
private lemma sum_prime_eq' : ∑ n ∈ Ioc 0 N, primeFun n = ∑ p ∈ primesLE N, log p / p := by
  simp [primeFun, primesLE_eq_filter_Ioc_zero, sum_filter]
private lemma le_mul_sum_vonMangoldt {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldtFun n := calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by simp [mul_sum, vonMangoldtFun]; ring_nf
  _ ≥ _ := by
    rw [sum_log_eq_sum_mangoldt]
    gcongr
    exact floor_le <| div_nonneg (by linarith) (by linarith)
private lemma mul_sum_prime_le :
    x * ∑ n ∈ Ioc 0 ⌊x⌋₊, primeFun n ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n + θ x := calc
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p * (x / p) := by rw [sum_prime_eq', mul_sum]; ring_nf
  _ ≤ ∑ p ∈ primesLE ⌊x⌋₊, log p * (⌊x / p⌋₊ + 1) := by gcongr; exact lt_floor_add_one _|>.le
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p * ⌊x / p⌋₊ + θ x := by
    simp [mul_add, sum_add_distrib, theta, primesLE_eq_filter_Ioc_zero]
  _ ≤ _ := by
    rw [sum_log_eq_sum_mangoldt, primesLE_eq_filter_Ioc_zero, sum_filter]
    gcongr
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    positivity
private lemma sum_prime_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, primeFun n ≤ log x + log 4 := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
  grw [mul_sum_prime_le, theta_le_log4_mul_x (by linarith), sum_log_le' hx]
  simp [field]
noncomputable def e₁ : ℕ → ℝ := fun p ↦ if p.Prime then log p / (p * (p - 1)) else 0
noncomputable def E₁ : ℝ := ∑' p : ℕ, e₁ p
theorem e₁_nonneg (p : ℕ) : 0 ≤ e₁ p := by
  unfold e₁
  split_ifs with h
  · have : 1 ≤ (p : ℝ) := mod_cast h.one_le
    positivity
  simp
theorem e₁_summable : Summable e₁ := by
  refine (summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3 : ℝ) / 2) |>.const_div
    4).of_nonneg_of_le e₁_nonneg fun p ↦ ?_
  unfold e₁
  split_ifs with h
  · have : 2 ≤ (p : ℝ) := mod_cast h.two_le
    have denom : p * ((p : ℝ) - 1) ≥ p ^ 2 / 2 := by nlinarith
    grw [log_le_rpow_div (cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2), denom]
    · field_simp
      rw [mul_assoc, ← rpow_add (by positivity)]
      ring_nf; norm_cast
    grind
  · positivity
theorem E₁_nonneg : 0 ≤ E₁ := tsum_nonneg e₁_nonneg
theorem E₁_le : E₁ ≤ 1 := by
  refine e₁_summable.tsum_le_of_sum_range_le (fun N ↦ ?_)
  have : ∑ n ∈ range N, _ ≤ ∑ n ∈ range (2 * N + 5), _ :=
    sum_le_sum_of_subset_of_nonneg (by grind) (fun n _ _ ↦ e₁_nonneg n)
  have : ∑ n ∈ range (2 * N + 5), e₁ n = log 2 / 2 + log 3 / 6 + ∑ n ∈ .Ico 5 (2 * N + 5), e₁ n
      := by
    convert sum_union (s₁ := {0,1,2,3,4}) (s₂ := .Ico 5 (2 * N + 5)) (by grind [disjoint_left])
    · ext; simp; omega
    norm_num [e₁]
  have : ∑ n ∈ .Ico 5 (2 * N + 5), e₁ n = ∑ n ∈ .range N, e₁ (2 * n + 5) := by
    apply (sum_of_injOn (2 * · + 5) (by intro; grind) (by intro; grind) _ (by simp)).symm
    simp only [mem_Ico, coe_range, Set.mem_image, Set.mem_Iio, not_exists, e₁, ite_eq_right_iff]
    intro p _ h hp
    obtain ⟨ m, rfl ⟩ := hp.odd_of_ne_two (by omega)
    specialize h (m - 2)
    omega
  let g : ℝ → ℝ := fun t ↦ log (2 * t + 3) / (2 * t + 3) ^ 2
  have : ∑ n ∈ .range N, e₁ (2 * n + 5) ≤ (5 / 4) * ∑ n ∈ .range N, g (n + 1) := by
    simp only [e₁, g, cast_add, cast_mul, cast_ofNat, mul_sum]
    gcongr with i _
    ring_nf
    have : 0 ≤ log (5 + (i : ℝ) * 2) := log_nonneg (by norm_cast; omega)
    split_ifs
    · field_simp; ring_nf; gcongr <;> norm_num
    positivity
  have : ∑ n ∈ .range N, g (n + 1) ≤ ∫ x in 0..N, g x := by
    convert (antitoneOn_of_deriv_nonpos (convex_Icc 0 _) ..).sum_le_integral (a := N) (f := g)
        using 1
    · simp
    · simp
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      simp only [Set.mem_Icc, g] at ht ⊢
      have : (2 * t + 3) ≠ 0 := by linarith
      fun_prop (disch := grind)
    · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
      rw [interior_Icc, Set.mem_Ioo] at ht
      have : (2 * t + 3) ^ 2 ≠ 0 := by simp; linarith
      fun_prop (disch := grind)
    · intro t ht
      simp at ht
      rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind),
        deriv_comp_mul_left 2 (fun t ↦ log (t + 3)), deriv_comp_add_const,
        deriv_comp_mul_left 2 (fun t ↦ (t + 3) ^ 2)]
      simp
      field_simp
      have : 0 ≤ 2 * t + 3 := by linarith
      have : 1 ≤ 2 * log (2 * t + 3) := by grw [← ht.1]; simp; linarith [log_three_gt_d9]
      grw [this]; simp
  have : ∫ x in 0..N, g x ≤ (log 3 + 1) / 6 := by
    let f : ℝ → ℝ := fun t ↦ (-log (2 * t + 3) - 1) / (2 * (2 * t + 3))
    have {x : ℝ} (hx : 0 ≤ x) : HasDerivAt f (g x) x := by
      have : HasDerivAt (2 * · + 3) 2 x := HasDerivAt.add_const _ (hasDerivAt_const_mul 2)
      convert! HasDerivAt.comp x ?_ this (h₂ := fun t ↦ (-log t - 1) / (2 * t))
        (h₂' := log (2 * x + 3) / (2 * (2 * x + 3)^2)) using 1
      · grind
      convert! HasDerivAt.fun_div (c' := -1 / (2 * x + 3)) _ (hasDerivAt_const_mul 2) _ using 1
      · field
      · convert! hasDerivAt_log (by linarith : 2 * x + 3 ≠ 0)|>.neg.sub_const _ using 1
        grind
      linarith
    have hN : 0 ≤ (N : ℝ) := cast_nonneg' N
    rw [integral_eq_sub_of_hasDerivAt (f := f)]
    · simp [f]; field_simp; grind [log_nonneg]
    · simp; grind
    · exact ContinuousOn.log (f := (2 * · + 3)) (by fun_prop) (by simp; grind)|>.div₀
        (by fun_prop) (by simp; grind)|>.intervalIntegrable
  linarith [log_two_lt_d9, log_three_lt_d9]
theorem sum_vonMangoldt_le_sum_prime_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ primesLE ⌊x⌋₊, log p / p + E₁ := by
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, sum_PrimePow_eq_sum_sum _
    (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ primesLE ⌊x ^ (1 / (k : ℝ))⌋₊, log p / (p ^ k : ℕ) := by
    simp only [primesLE_eq_filter_Ioc_zero]
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Prime.pow_minFac (by simp_all) (by grind)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ primesLE ⌊x⌋₊, log p / (p ^ k : ℕ) := by
    simp only [primesLE_eq_filter_Ioc_zero]
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    rw [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ primesLE ⌊x⌋₊, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg _ fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
    grw [← le_max_right]
  _ = ∑ p ∈ primesLE ⌊x⌋₊, log p / p +
      ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ primesLE ⌊x⌋₊, log p / (p ^ k : ℕ) := by
    simp [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
  _ ≤ _ := by
    gcongr
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊, e₁ p := by
      unfold e₁
      rw [← sum_filter, ← primesLE_eq_filter_Ioc_zero, sum_comm]
      gcongr with p hp
      simp_rw [← mul_one_div (log p), cast_pow, ← one_div_pow, ← mul_sum]
      rw [primesLE_eq_filter_Ioc_zero, mem_filter, mem_Ioc] at hp
      gcongr
      grw [← Ico_add_one_add_one_eq_Ioc, geom_sum_Ico_le_of_lt_one (by simp)]
      · have : 0 < (p : ℝ) := mod_cast hp.1.1.pos
        norm_num; field_simp; simp
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := e₁_summable.sum_le_tsum _ fun p _ ↦ e₁_nonneg p
noncomputable abbrev Weight.vonMangoldt : Weight := {
  toFun := vonMangoldtFun
  map_zero' := by simp [vonMangoldtFun]
  map_one' := by simp [vonMangoldtFun]
  lowerBound := -2
  upperBound := log 4 + 1
  le_first' x hx := by
    suffices x * (log x - 2) ≤ x * ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldtFun n by
      linarith [le_of_mul_le_mul_left this (by linarith)]
    grw [← le_mul_sum_vonMangoldt (by linarith), ← le_sum_log' hx]
    grind [Real.log_le_self]
  first_le' x hx := by
    unfold vonMangoldtFun
    linarith [sum_prime_le hx, E₁_le, sum_vonMangoldt_le_sum_prime_add_E₁ hx, sum_prime_eq' ⌊x⌋₊]
  C₀ := 1
  toFun_bound n := by
    unfold vonMangoldtFun
    grw [abs_of_nonneg (by positivity), one_mul, vonMangoldt_le_log]
}
noncomputable abbrev Weight.prime : Weight := {
  toFun := primeFun
  map_zero' := by simp [primeFun]
  map_one' := by simp [primeFun]
  lowerBound := -3
  upperBound := log 4
  le_first' x hx := by
    have : -2 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n - log x := Weight.vonMangoldt.le_first' x hx
    linarith [E₁_le, sum_vonMangoldt_le_sum_prime_add_E₁ hx, sum_prime_eq' ⌊x⌋₊]
  first_le' x hx := by linarith [sum_prime_le hx]
  C₀ := 1
  toFun_bound n := by
    unfold primeFun
    split_ifs
    · rw [abs_of_nonneg, one_mul]; positivity
    · rw [abs_zero]; positivity
}
lemma sum_prime_eq : ∑ n ∈ Ioc 0 N, Weight.prime n = ∑ p ∈ primesLE N, log p / p :=
  sum_prime_eq' N
@[simp] lemma Weight.prime_apply : prime N = if N.Prime then log N / N else 0 := rfl
@[simp] lemma Weight.prime_lowerBound_eq : prime.lowerBound = -3 := rfl
@[simp] lemma Weight.prime_upperBound_eq : prime.upperBound = log 4 := rfl
@[simp] lemma Weight.prime_C₁_eq : prime.C₁ = 3 := by simp [C₁]; linarith [log_four_eq, log_two_lt_d9]
@[simp] lemma Weight.prime_C₂_eq : prime.C₂ = log 4 + 3 := by simp [C₂]
end ConstructWeights
open Weight
variable {x : ℝ} {N : ℕ}
private lemma Weight.prime_sum_inv_log_mul_eq :
    ∑ n ∈ Ioc 0 N, (log n)⁻¹ * Weight.prime n = ∑ p ∈ primesLE N, 1 / (p : ℝ) := by
  simp only [prime_apply, mul_ite, mul_zero, primesLE_eq_filter_Ioc_zero, sum_filter]
  congr! 2 with p _ hp
  have := hp.log_pos
  field_simp (disch := positivity)
theorem sum_prime_inv_sub_sub_bound (hx : 2 ≤ x) :
    |∑ p ∈ primesLE ⌊x⌋₊, 1 / (p : ℝ) - log (log x) - prime.M| ≤ (log 4 + 3) / log x := by
  simpa only [prime_sum_inv_log_mul_eq, prime_C₂_eq] using prime.sum_div_log_sub_sub_bound hx
theorem sum_prime_inv_sub_sub_bound_nat (hN : 2 ≤ N) :
    |∑ p ∈ primesLE N, 1 / (p : ℝ) - log (log N) - prime.M| ≤ (log 4 + 3) / log N := by
  simpa using sum_prime_inv_sub_sub_bound (x := N) (mod_cast hN)
end Mertens

-- EulerProductBounds
namespace E7.An
open Filter Real Finset
open scoped BigOperators
noncomputable def daS (N:ℕ):ℝ :=
  ∑ p ∈ Nat.primesLE N,1 / (p:ℝ)
theorem tci (N:ℕ) :
    0 ≤ daS N := by
  unfold daS
  positivity
theorem tcj {N:ℕ} (hN:2 ≤ N) :
    daS N ≤
      log (log N) +
        Mertens.Weight.M (f:=Mertens.Weight.prime) +
        (log 4 + 3) / log N := by
  have h:=Mertens.sum_prime_inv_sub_sub_bound_nat hN
  rw [abs_le] at h
  unfold daS
  linarith
theorem tck {N:ℕ} (hN:2 ≤ N) :
    log (log N) +
        Mertens.Weight.M (f:=Mertens.Weight.prime) -
        (log 4 + 3) / log N ≤
      daS N := by
  have h:=Mertens.sum_prime_inv_sub_sub_bound_nat hN
  rw [abs_le] at h
  unfold daS
  linarith
theorem tcl {L X:ℕ} (hLX:L ≤ X) :
    Nat.primesLE L ⊆ Nat.primesLE X := by
  intro p hp
  rw [Nat.mem_primesLE] at hp ⊢
  exact ⟨hp.1.trans hLX,hp.2⟩
noncomputable def daT (L X:ℕ):ℝ :=
  ∑ p ∈ Nat.primesLE X \ Nat.primesLE L,1 / (p:ℝ)
theorem tcm {L X:ℕ} (hLX:L ≤ X) :
    daT L X = daS X - daS L := by
  unfold daT daS
  exact Finset.sum_sdiff_eq_sub (tcl hLX)
theorem tcn {L X:ℕ} (hL:2 ≤ L) (hLX:L ≤ X) :
    daT L X ≤
      log (log X) - log (log L) +
        (log 4 + 3) / log X + (log 4 + 3) / log L := by
  rw [tcm hLX]
  have hX:2 ≤ X:=hL.trans hLX
  linarith [tcj hX,tck hL]
theorem tco (s:Finset ℕ)
    (hs:∀ p ∈ s,p.Prime) :
    (∑ p ∈ s,((p:ℝ) ^ 2)⁻¹) ≤ 1 := by
  by_cases hs0:s = ∅
  · simp [hs0]
  let X:=s.max' (nonempty_iff_ne_empty.mpr hs0)
  have hnk:s ⊆ Ioc 1 X := by
    intro p hp
    have hjf:=hs p hp
    exact mem_Ioc.mpr ⟨hjf.one_lt,le_max' s p hp⟩
  calc
    (∑ p ∈ s,((p:ℝ) ^ 2)⁻¹)
        ≤ ∑ n ∈ Ioc 1 X,((n:ℝ) ^ 2)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg hnk
          intro i _ _
          positivity
    _ ≤ (1:ℝ)⁻¹ - (X:ℝ)⁻¹ :=
      by
        simpa using
          (sum_Ioc_inv_sq_le_sub (α:=ℝ) one_ne_zero
            (Nat.one_le_iff_ne_zero.mpr (by
              intro hX
              have hhF:=max'_mem s (nonempty_iff_ne_empty.mpr hs0)
              have hkl:=hs X hhF
              exact hkl.ne_zero hX)))
    _ ≤ 1 := by
      simp only [inv_one]
      exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg X))
theorem tcp
    (s:Finset ℕ) (a b:ℝ) (ha:0 ≤ a) (hb:0 ≤ b) :
    (∏ p ∈ s,(1 + a / p + b / (p:ℝ) ^ 2)) ≤
      exp (a * (∑ p ∈ s,1 / (p:ℝ)) +
        b * (∑ p ∈ s,1 / (p:ℝ) ^ 2)) := by
  calc
    (∏ p ∈ s,(1 + a / p + b / (p:ℝ) ^ 2))
        ≤ ∏ p ∈ s,exp (a / p + b / (p:ℝ) ^ 2) := by
          apply Finset.prod_le_prod
          · intro p hp
            positivity
          · intro p hp
            linarith [add_one_le_exp (a / p + b / (p:ℝ) ^ 2)]
    _ = exp (a * (∑ p ∈ s,1 / (p:ℝ)) +
        b * (∑ p ∈ s,1 / (p:ℝ) ^ 2)) := by
      rw [← exp_sum]
      congr 1
      rw [sum_add_distrib,mul_sum,mul_sum]
      ring_nf
theorem tcq
    (s:Finset ℕ) (a b:ℝ)
    (ha:0 ≤ a) (hb:0 ≤ b)
    (hs:∀ p ∈ s,p.Prime) :
    (∏ p ∈ s,(1 + a / p + b / (p:ℝ) ^ 2)) ≤
      exp (a * (∑ p ∈ s,1 / (p:ℝ)) + b) := by
  refine (tcp s a b ha hb).trans ?_
  apply exp_le_exp.mpr
  have hs2:(∑ p ∈ s,1 / (p:ℝ) ^ 2) ≤ 1 := by
    simpa [one_div] using tco s hs
  exact add_le_add_right (mul_le_of_le_one_right hb hs2) _
theorem tcr {r:ℝ} (hr0:0 ≤ r) (hr1:r < 1)
    (n:ℕ) :
    (∑ k ∈ range n,r ^ k) ≤ (1 - r)⁻¹ := by
  rw [inv_eq_one_div,le_div_iff₀ (sub_pos.mpr hr1)]
  rw [geom_sum_mul_neg]
  exact sub_le_self 1 (pow_nonneg hr0 n)
theorem tcs
    {w p:ℝ} (hw:0 ≤ w) (hp:w < p) (n:ℕ) :
    (∑ k ∈ range n,(w / p) ^ k) ≤
      1 + w / p + w ^ 2 / (p * (p - w)) := by
  have hp0:0 < p:=hw.trans_lt hp
  have hr0:0 ≤ w / p:=div_nonneg hw hp0.le
  have hr1:w / p < 1:=(div_lt_one hp0).mpr hp
  calc
    (∑ k ∈ range n,(w / p) ^ k) ≤ (1 - w / p)⁻¹ :=
      tcr hr0 hr1 n
    _ = 1 + w / p + w ^ 2 / (p * (p - w)) := by
      have hjH:p ≠ 0:=ne_of_gt hp0
      have hkz:p - w ≠ 0:=ne_of_gt (sub_pos.mpr hp)
      field_simp [hjH,hkz]
      ring
theorem tct
    {w p:ℝ} (hw0:0 ≤ w) (hw1:w ≤ 5 / 2) (hp:3 ≤ p)
    (n:ℕ) :
    (∑ k ∈ range n,(w / p) ^ k) ≤
      1 + w / p + 38 / p ^ 2 := by
  have hp0:0 < p := by linarith
  have hwp:w < p := by linarith
  refine (tcs hw0 hwp n).trans ?_
  have hdm:0 < p * (p - w):=mul_pos hp0 (sub_pos.mpr hwp)
  have hjk:0 < p ^ 2:=sq_pos_of_pos hp0
  have hkY :
      w ^ 2 / (p * (p - w)) ≤ 38 / p ^ 2 := by
    rw [div_le_div_iff₀ hdm hjk]
    have hww:0 ≤ w * (5 / 2 - w) :=
      mul_nonneg hw0 (sub_nonneg.mpr hw1)
    have hoP:w ^ 2 ≤ 25 / 4 := by nlinarith
    have hgh:w ^ 2 * p ≤ 38 * (p - w) := by
      calc
        w ^ 2 * p ≤ (25 / 4) * p :=
          mul_le_mul_of_nonneg_right hoP hp0.le
        _ ≤ 38 * (p - w) := by nlinarith
    have:=mul_le_mul_of_nonneg_left hgh hp0.le
    ring_nf at this ⊢
    exact this
  linarith
end E7.An
namespace E7.An
open Real Finset
noncomputable def mertensLowerConstant:ℝ :=
  exp (-(Mertens.Weight.M (f:=Mertens.Weight.prime) + (log 4 + 3) / log 2 + 2))
theorem mertensLowerConstant_pos:0 < mertensLowerConstant:=exp_pos _
theorem mertensLowerConstant_div_log_le_primeProduct {N:ℕ} (hN:2 ≤ N) :
    mertensLowerConstant / log N ≤ ∏ p ∈ Nat.primesLE N,(1 - (1:ℝ) / p) := by
  have hgn:0 < log (N:ℝ):=log_pos (by exact_mod_cast (by omega:1 < N))
  have hl:(log 4 + 3) / log (N:ℝ) ≤ (log 4 + 3) / log 2 :=
    div_le_div_of_nonneg_left (by positivity) (log_pos (by norm_num))
      (log_le_log (by norm_num) (by exact_mod_cast hN))
  have hu:=tcq
    (Nat.primesLE N) 1 2 (by norm_num) (by norm_num) fun _ h => (Nat.mem_primesLE.mp h).2
  have hp (p:ℕ) (h:p ∈ Nat.primesLE N):2 ≤ (p:ℝ) := by
    exact_mod_cast (Nat.mem_primesLE.mp h).2.two_le
  have hjO (p:ℕ) (h:p ∈ Nat.primesLE N):0 < 1 - 1 / (p:ℝ) :=
    sub_pos.mpr ((div_lt_one (by linarith [hp p h]:0 < (p:ℝ))).mpr (by linarith [hp p h]))
  rw [← inv_le_inv₀ (prod_pos hjO) (div_pos mertensLowerConstant_pos hgn),
      ← prod_inv_distrib]
  refine le_trans ?_ (hu.trans ?_)
  · apply prod_le_prod
    · exact fun p h => (inv_pos.mpr (hjO p h)).le
    intro p h
    have h2:=hp p h
    have h0:0 < (p:ℝ) := by linarith
    rw [inv_le_iff_one_le_mul₀ (hjO p h)]
    field_simp
    linarith
  · unfold mertensLowerConstant
    rw [inv_div,← exp_log hgn,← Real.exp_sub]
    apply exp_le_exp.mpr
    have ht:=tcj hN
    unfold daS at ht
    linarith
end E7.An

-- Defs
namespace E1
def upto (N:ℕ):Finset ℕ:=Finset.Icc 1 N
@[simp] theorem mem_upto {N n:ℕ} :
    n ∈ upto N ↔ 1 ≤ n ∧ n ≤ N := by
  simp [upto]
def reciprocal (n:ℕ):ℚ:=((n:ℚ))⁻¹
structure Relation (k:ℕ) where
  head:ℕ
  tail:Fin k → ℕ
  head_pos:0 < head
  tail_pos:∀ i,0 < tail i
  head_ne_tail:∀ i,head ≠ tail i
  tail_injective:Function.Injective tail
  at_least_two:2 ≤ k
  equation:reciprocal head = ∑ i,reciprocal (tail i)
def Relation.Inside {k:ℕ} (r:Relation k) (A:Finset ℕ):Prop :=
  r.head ∈ A ∧ ∀ i,r.tail i ∈ A
def Admissible (A:Finset ℕ):Prop :=
  ∀ k (r:Relation k),¬ r.Inside A
def Erdos301Conclusion:Prop :=
  ∃ ε:ℝ,0 < ε ∧
    ∃ N₀:ℕ,∀ N ≥ N₀,
      ∃ A:Finset ℕ,
        A ⊆ upto N ∧
        Admissible A ∧
        (1 / 2 + ε) * (N:ℝ) ≤ (A.card:ℝ)
end E1

-- HeadBound
namespace E1
open scoped BigOperators
theorem Relation.head_mul_length_lt {N k:ℕ} (r:Relation k)
    (heK:r.head ≤ N) (hnP:∀ i,r.tail i ≤ N) :
    r.head * k < N := by
  have hk2:2 ≤ k:=r.at_least_two
  let i0:Fin k:=⟨0,by omega⟩
  let i1:Fin k:=⟨1,by omega⟩
  have heX:i0 ≠ i1 := by
    intro h
    have:(0:ℕ) = 1:=congrArg Fin.val h
    omega
  have hoe:r.tail i0 ≠ r.tail i1 :=
    fun h => heX (r.tail_injective h)
  obtain ⟨i,hiN⟩:∃ i:Fin k,r.tail i < N := by
    by_cases h0:r.tail i0 = N
    · refine ⟨i1,lt_of_le_of_ne (hnP i1) ?_⟩
      intro h1
      exact hoe (h0.trans h1.symm)
    · exact ⟨i0,lt_of_le_of_ne (hnP i0) h0⟩
  have hN:0 < N:=lt_of_lt_of_le r.head_pos heK
  have hNq:(0:ℚ) < (N:ℚ) := by exact_mod_cast hN
  have heR:(0:ℚ) < (r.head:ℚ) := by exact_mod_cast r.head_pos
  have hoi:∀ j:Fin k,
      (1:ℚ) / (N:ℚ) ≤ (1:ℚ) / (r.tail j:ℚ) := by
    intro j
    apply one_div_le_one_div_of_le
    · exact_mod_cast r.tail_pos j
    · exact_mod_cast hnP j
  have hnj:(1:ℚ) / (N:ℚ) < (1:ℚ) / (r.tail i:ℚ) := by
    apply one_div_lt_one_div_of_lt
    · exact_mod_cast r.tail_pos i
    · exact_mod_cast hiN
  have hnp:(k:ℚ) / (N:ℚ) < (1:ℚ) / (r.head:ℚ) := by
    calc
      (k:ℚ) / (N:ℚ) = ∑ _j:Fin k,(1:ℚ) / (N:ℚ) := by
        simp [div_eq_mul_inv,nsmul_eq_mul]
      _ < ∑ j:Fin k,(1:ℚ) / (r.tail j:ℚ) := by
        refine Finset.sum_lt_sum (fun j _hj => hoi j) ?_
        exact ⟨i,Finset.mem_univ i,hnj⟩
      _ = (1:ℚ) / (r.head:ℚ) := by
        simpa [reciprocal,one_div] using r.equation.symm
  rw [div_lt_div_iff₀ hNq heR,one_mul] at hnp
  have hif:k * r.head < N := by
    exact_mod_cast hnp
  simpa [Nat.mul_comm] using hif
theorem Relation.head_mul_length_lt_of_inside {N k:ℕ} {A:Finset ℕ}
    (hA:A ⊆ upto N) (r:Relation k) (hrA:r.Inside A) :
    r.head * k < N := by
  apply r.head_mul_length_lt
  · exact (mem_upto.mp (hA hrA.1)).2
  · intro i
    exact (mem_upto.mp (hA (hrA.2 i))).2
end E1

-- UpperThird
namespace E1
def SupportedAboveThird (N:ℕ) (A:Finset ℕ):Prop :=
  ∀ n ∈ A,N < 3 * n
theorem Relation.length_eq_two_of_supportedAboveThird {N k:ℕ}
    {A:Finset ℕ} (hA:A ⊆ upto N) (hoo:SupportedAboveThird N A)
    (r:Relation k) (hrA:r.Inside A) :
    k = 2 := by
  have hch:r.head * k < N :=
    r.head_mul_length_lt_of_inside hA hrA
  have haV:N < 3 * r.head:=hoo r.head hrA.1
  have hfL:k ≤ 2 := by
    by_contra hk
    have hop:3 ≤ k := by omega
    have hhX:3 * r.head ≤ r.head * k := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left r.head hop
    have:3 * r.head < N:=hhX.trans_lt hch
    exact (Nat.not_lt_of_ge (Nat.le_of_lt haV)) this
  exact Nat.le_antisymm hfL r.at_least_two
theorem Relation.equation_two (r:Relation 2) :
    (1:ℚ) / (r.head:ℚ) =
      (1:ℚ) / (r.tail 0:ℚ) + (1:ℚ) / (r.tail 1:ℚ) := by
  simpa [reciprocal,Fin.sum_univ_two] using r.equation
theorem Relation.two_term_nat_equation (r:Relation 2) :
    r.tail 0 * r.tail 1 = r.head * (r.tail 0 + r.tail 1) := by
  have ha:(r.head:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r.head_pos)
  have hb:(r.tail 0:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (r.tail_pos 0))
  have hc:(r.tail 1:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (r.tail_pos 1))
  have h:=r.equation_two
  field_simp [ha,hb,hc] at h
  have hq:(r.tail 0:ℚ) * (r.tail 1:ℚ) =
      (r.head:ℚ) * ((r.tail 0:ℚ) + (r.tail 1:ℚ)) := by
    nlinarith
  exact_mod_cast hq
end E1

-- TwoTerm
namespace E1
theorem Relation.two_term_even_tails (r:Relation 2) (hiF:Odd r.head) :
    Even (r.tail 0) ∧ Even (r.tail 1) := by
  have heq:=r.two_term_nat_equation
  have het:Even (r.tail 0) := by
    by_contra hiv
    have hev:Odd (r.tail 0):=(Nat.not_even_iff_odd.mp hiv)
    rcases Nat.even_or_odd (r.tail 1) with hmH | hmI
    · have hgc:Even (r.tail 0 * r.tail 1) :=
        hmH.mul_left (r.tail 0)
      have hnp:Odd (r.tail 0 + r.tail 1) :=
        hev.add_even hmH
      have hlY:Odd (r.head * (r.tail 0 + r.tail 1)) :=
        hiF.mul hnp
      have hlX:Even (r.head * (r.tail 0 + r.tail 1)) := by
        simpa [heq] using hgc
      exact (Nat.not_even_iff_odd.mpr hlY) hlX
    · have hge:Odd (r.tail 0 * r.tail 1) :=
        hev.mul hmI
      have hny:Even (r.tail 0 + r.tail 1) :=
        hev.add_odd hmI
      have hlX:Even (r.head * (r.tail 0 + r.tail 1)) :=
        hny.mul_left r.head
      have hgd:Even (r.tail 0 * r.tail 1) := by
        simpa [heq] using hlX
      exact (Nat.not_even_iff_odd.mpr hge) hgd
  have hmG:Even (r.tail 1) := by
    by_contra hiv
    have hmI:Odd (r.tail 1):=(Nat.not_even_iff_odd.mp hiv)
    have hgc:Even (r.tail 0 * r.tail 1) :=
      het.mul_right (r.tail 1)
    have hnp:Odd (r.tail 0 + r.tail 1) :=
      het.add_odd hmI
    have hlY:Odd (r.head * (r.tail 0 + r.tail 1)) :=
      hiF.mul hnp
    have hlX:Even (r.head * (r.tail 0 + r.tail 1)) := by
      simpa [heq] using hgc
    exact (Nat.not_even_iff_odd.mpr hlY) hlX
  exact ⟨het,hmG⟩
end E1

-- Localization
namespace E1
def LowBand (N n:ℕ):Prop :=
  N < 3 * n ∧ 2 * n < N ∧ Odd n
def TopBand (N n:ℕ):Prop :=
  N ≤ 2 * n
def UpperThirdDecomposition (N:ℕ) (A:Finset ℕ):Prop :=
  ∀ n ∈ A,LowBand N n ∨ TopBand N n
theorem Relation.two_term_localization {N:ℕ} {A:Finset ℕ}
    (hA:A ⊆ upto N) (hdl:UpperThirdDecomposition N A)
    (r:Relation 2) (hrA:r.Inside A) :
    LowBand N r.head ∧ TopBand N (r.tail 0) ∧ TopBand N (r.tail 1) := by
  have heL:r.head * 2 < N :=
    r.head_mul_length_lt_of_inside hA hrA
  have heP:¬ TopBand N r.head := by
    intro hor
    exact (Nat.not_lt_of_ge (by simpa [TopBand,Nat.mul_comm] using hor)) heL
  have heO:LowBand N r.head :=
    (hdl r.head hrA.1).resolve_right heP
  have heb:=r.two_term_even_tails heO.2.2
  have hod (i:Fin 2) (hec:Even (r.tail i)) :
      TopBand N (r.tail i) := by
    rcases hdl (r.tail i) (hrA.2 i) with hhk | hor
    · exact False.elim ((Nat.not_even_iff_odd.mpr hhk.2.2) hec)
    · exact hor
  exact ⟨heO,hod 0 heb.1,hod 1 heb.2⟩
theorem Relation.exists_two_term_localization {N k:ℕ} {A:Finset ℕ}
    (hA:A ⊆ upto N) (hoo:SupportedAboveThird N A)
    (hdl:UpperThirdDecomposition N A)
    (r:Relation k) (hrA:r.Inside A) :
    ∃ r₂:Relation 2,
      r₂.head = r.head ∧ r₂.Inside A ∧
        LowBand N r₂.head ∧ TopBand N (r₂.tail 0) ∧ TopBand N (r₂.tail 1) := by
  have hk:k = 2:=r.length_eq_two_of_supportedAboveThird hA hoo hrA
  subst k
  refine ⟨r,rfl,hrA,?_⟩
  exact r.two_term_localization hA hdl hrA
end E1

-- Coordinates
namespace E1
structure TwoCoordinates (a b c:ℕ) where
  t:ℕ
  r:ℕ
  s:ℕ
  t_pos:0 < t
  r_pos:0 < r
  s_pos:0 < s
  coprime:Nat.Coprime r s
  head_eq:a = t * r * s
  first_eq:b = t * r * (r + s)
  second_eq:c = t * s * (r + s)
theorem exists_twoCoordinates {a b c:ℕ}
    (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (hbc:b < c) (heq:b * c = a * (b + c)) :
    ∃ q:TwoCoordinates a b c,q.r < q.s := by
  have heF:0 < Nat.gcd b c:=Nat.gcd_pos_of_pos_left c hb
  obtain ⟨g,r,s,hg,hrs,hb',hc'⟩:=Nat.exists_coprime' heF
  have hr:0 < r := by
    apply Nat.pos_of_ne_zero
    intro hr0
    rw [hr0,Nat.zero_mul] at hb'
    omega
  have hs:0 < s := by
    apply Nat.pos_of_ne_zero
    intro hs0
    rw [hs0,Nat.zero_mul] at hc'
    omega
  have hcA:(r * s * g) * g = (a * (r + s)) * g := by
    calc
      (r * s * g) * g = (r * g) * (s * g) := by ring
      _ = b * c := by rw [← hb',← hc']
      _ = a * (b + c):=heq
      _ = (a * (r + s)) * g := by rw [hb',hc']; ring
  have hcz:r * s * g = a * (r + s) :=
    Nat.mul_right_cancel hg hcA
  have hnt:Nat.Coprime (r + s) r := by
    rw [Nat.coprime_self_add_left]
    exact hrs.symm
  have hnu:Nat.Coprime (r + s) s := by
    rw [Nat.coprime_add_self_left]
    exact hrs
  have hns:Nat.Coprime (r + s) (r * s) :=
    Nat.coprime_mul_iff_right.mpr ⟨hnt,hnu⟩
  have hnw:r + s ∣ g * (r * s) := by
    have hds:r + s ∣ a * (r + s) := by
      exact ⟨a,by ring⟩
    rw [← hcz] at hds
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hds
  have hnv:r + s ∣ g :=
    hns.dvd_of_dvd_mul_right hnw
  let t:ℕ:=g / (r + s)
  have hg':g = t * (r + s) := by
    dsimp [t]
    exact (Nat.div_mul_cancel hnv).symm
  have ht:0 < t := by
    apply Nat.pos_of_ne_zero
    intro ht0
    rw [ht0,Nat.zero_mul] at hg'
    omega
  have hnA:0 < r + s:=Nat.add_pos_left hr s
  have ha':a = t * r * s := by
    apply Eq.symm
    apply Nat.mul_right_cancel hnA
    calc
      (t * r * s) * (r + s) = r * s * g := by rw [hg']; ring
      _ = a * (r + s):=hcz
  have hbI:b = t * r * (r + s) := by
    rw [hb',hg']
    ring
  have hcx:c = t * s * (r + s) := by
    rw [hc',hg']
    ring
  have hmi:r < s := by
    rw [hb',hc'] at hbc
    exact (Nat.mul_lt_mul_right hg).mp (by
      simpa [Nat.mul_comm] using hbc)
  exact ⟨{
    t:=t
    r:=r
    s:=s
    t_pos:=ht
    r_pos:=hr
    s_pos:=hs
    coprime:=hrs
    head_eq:=ha'
    first_eq:=hbI
    second_eq:=hcx
  },hmi⟩
theorem Relation.exists_twoCoordinates
    (r:Relation 2) (hiI:r.tail 0 < r.tail 1) :
    ∃ q:TwoCoordinates r.head (r.tail 0) (r.tail 1),q.r < q.s :=
  _root_.E1.exists_twoCoordinates r.head_pos (r.tail_pos 0) (r.tail_pos 1)
    hiI r.two_term_nat_equation
theorem TwoCoordinates.s_lt_two_mul_r_of_upper_third
    {N a b c:ℕ} (q:TwoCoordinates a b c)
    (hcN:c ≤ N) (hNa:N < 3 * a) :
    q.s < 2 * q.r := by
  obtain ⟨t,r,s,ht,hr,hs,-,rfl,rfl,rfl⟩:=q
  show s < 2 * r
  have hca:t * s * (r + s) < 3 * (t * r * s):=hcN.trans_lt hNa
  have hts:0 < t * s:=Nat.mul_pos ht hs
  have hmh:r + s < 3 * r := by
    refine Nat.lt_of_mul_lt_mul_left (a:=t * s) ?_
    calc t * s * (r + s) < 3 * (t * r * s):=hca
      _ = t * s * (3 * r) := by ring
  omega
end E1

-- Construction
namespace E1
noncomputable def twoBadHeads (H T:Finset ℕ):Finset ℕ := by
  classical
  exact H.filter fun a =>
    ∃ b ∈ T,∃ c ∈ T,
      b ≠ c ∧ reciprocal a = reciprocal b + reciprocal c
noncomputable def repairedCarrier (H T:Finset ℕ):Finset ℕ :=
  T ∪ (H \ twoBadHeads H T)
theorem repairedCarrier_subset_upto {N:ℕ} {H T:Finset ℕ}
    (hH:H ⊆ upto N) (hT:T ⊆ upto N) :
    repairedCarrier H T ⊆ upto N := by
  classical
  intro n hn
  rcases Finset.mem_union.mp hn with hnT | hnH
  · exact hT hnT
  · exact hH (Finset.mem_sdiff.mp hnH).1
theorem repairedCarrier_supportedAboveThird {N:ℕ} {H T:Finset ℕ}
    (haB:H ⊆ upto N) (hbh:T ⊆ upto N)
    (hay:∀ n ∈ H,LowBand N n)
    (hbg:∀ n ∈ T,TopBand N n) :
    SupportedAboveThird N (repairedCarrier H T) := by
  classical
  intro n hn
  rcases Finset.mem_union.mp hn with hnT | hnH
  · have hor:=hbg n hnT
    have hjO:1 ≤ n:=(mem_upto.mp (hbh hnT)).1
    dsimp [TopBand] at hor
    omega
  · exact (hay n (Finset.mem_sdiff.mp hnH).1).1
theorem repairedCarrier_decomposition {N:ℕ} {H T:Finset ℕ}
    (hay:∀ n ∈ H,LowBand N n)
    (hbg:∀ n ∈ T,TopBand N n) :
    UpperThirdDecomposition N (repairedCarrier H T) := by
  classical
  intro n hn
  rcases Finset.mem_union.mp hn with hnT | hnH
  · exact Or.inr (hbg n hnT)
  · exact Or.inl (hay n (Finset.mem_sdiff.mp hnH).1)
theorem repairedCarrier_admissible {N:ℕ} {H T:Finset ℕ}
    (haB:H ⊆ upto N) (hbh:T ⊆ upto N)
    (hay:∀ n ∈ H,LowBand N n)
    (hbg:∀ n ∈ T,TopBand N n) :
    Admissible (repairedCarrier H T) := by
  classical
  intro k r hr
  have hnk:repairedCarrier H T ⊆ upto N :=
    repairedCarrier_subset_upto haB hbh
  have hoo:SupportedAboveThird N (repairedCarrier H T) :=
    repairedCarrier_supportedAboveThird haB hbh hay hbg
  have hdl:UpperThirdDecomposition N (repairedCarrier H T) :=
    repairedCarrier_decomposition hay hbg
  rcases r.exists_two_term_localization hnk hoo hdl hr with
    ⟨r₂,_hhead,hr₂,hhk,hos,hot⟩
  have heM:r₂.head ∈ H \ twoBadHeads H T := by
    rcases Finset.mem_union.mp hr₂.1 with heQ | heM
    · have hor:=hbg r₂.head heQ
      exact False.elim (by
        dsimp [LowBand,TopBand] at hhk hor
        omega)
    · exact heM
  have hoc (i:Fin 2) (hor:TopBand N (r₂.tail i)) :
      r₂.tail i ∈ T := by
    rcases Finset.mem_union.mp (hr₂.2 i) with hiT | hiH
    · exact hiT
    · have hhp:=hay (r₂.tail i) (Finset.mem_sdiff.mp hiH).1
      exact False.elim (by
        dsimp [LowBand,TopBand] at hhp hor
        omega)
  have hnQ:r₂.tail 0 ∈ T:=hoc 0 hos
  have hnW:r₂.tail 1 ∈ T:=hoc 1 hot
  have h01:(0:Fin 2) ≠ 1 := by decide
  have hne:r₂.tail 0 ≠ r₂.tail 1 :=
    fun h => h01 (r₂.tail_injective h)
  have heq:reciprocal r₂.head =
      reciprocal (r₂.tail 0) + reciprocal (r₂.tail 1) := by
    simpa [Fin.sum_univ_two] using r₂.equation
  have hbO:r₂.head ∈ twoBadHeads H T := by
    rw [twoBadHeads,Finset.mem_filter]
    exact ⟨(Finset.mem_sdiff.mp heM).1,
      ⟨r₂.tail 0,hnQ,r₂.tail 1,hnW,hne,heq⟩⟩
  exact (Finset.mem_sdiff.mp heM).2 hbO
end E1

-- MeanValue
namespace E7.An
open Finset Real
noncomputable def dah (g:ℕ → ℝ) (Y:ℕ):ℝ :=
  ∑ n ∈ Icc 1 Y,g n
noncomputable def dai (g:ℕ → ℝ) (Y:ℕ):ℝ :=
  ∑ n ∈ Icc 1 Y,g n / n
noncomputable def daj (g:ℕ → ℝ) :
    ArithmeticFunction ℝ where
  toFun n:=if n = 0 then 0 else g n / n
  map_zero' := by simp
@[simp] theorem tar (g:ℕ → ℝ) :
    daj g 0 = 0 := by
  simp [daj]
theorem tas {g:ℕ → ℝ}
    {n:ℕ} (hn:n ≠ 0) :
    daj g n = g n / n := by
  simp [daj,hn]
theorem tat
    {g:ℕ → ℝ} (hg1:g 1 = 1)
    (heB:∀ {a b:ℕ},Nat.Coprime a b →
      g (a * b) = g a * g b) :
    (daj g).IsMultiplicative := by
  refine ⟨by simp [daj,hg1],?_⟩
  intro a b hab
  by_cases ha:a = 0
  · subst a
    simp [daj]
  by_cases hb:b = 0
  · subst b
    simp [daj]
  have hbw:a * b ≠ 0:=Nat.mul_ne_zero ha hb
  simp only [tas hbw,
    tas ha,tas hb,
    heB hab]
  push_cast
  field_simp
def dak (Y:ℕ):Finset (ℕ × ℕ) :=
  ((Icc 1 Y) ×ˢ (Icc 1 Y)).filter fun x ↦ x.1 * x.2 ≤ Y
@[simp] theorem tau {Y:ℕ} {x:ℕ × ℕ} :
    x ∈ dak Y ↔
      1 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 * x.2 ≤ Y := by
  simp only [dak,mem_filter,mem_product,mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx1,_hxY1⟩,⟨hx2,_hxY2⟩⟩,hhX⟩
    exact ⟨hx1,hx2,hhX⟩
  · rintro ⟨hx1,hx2,hhX⟩
    exact ⟨⟨⟨hx1,le_trans (Nat.le_mul_of_pos_right _ hx2) hhX⟩,
      ⟨hx2,le_trans (Nat.le_mul_of_pos_left _ hx1) hhX⟩⟩,hhX⟩
theorem tav
    (f:ℕ × ℕ → ℝ) (Y:ℕ) :
    (∑ n ∈ Icc 1 Y,∑ x ∈ n.divisorsAntidiagonal,f x) =
      ∑ x ∈ dak Y,f x := by
  rw [Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ ↦ x.2)
  · intro x hx
    rw [mem_sigma] at hx
    rw [tau]
    have hjs:=Nat.mem_divisorsAntidiagonal.mp hx.2
    have hn:=mem_Icc.mp hx.1
    have hks:x.2.1 * x.2.2 ≠ 0 := by
      intro hph
      apply hjs.2
      rw [← hjs.1,hph]
    exact ⟨Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero_iff.mp hks).1,
      Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero_iff.mp hks).2,
      by simpa [hjs.1] using hn.2⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [mem_sigma] at hx₁ hx₂
    have h₁:=(Nat.mem_divisorsAntidiagonal.mp hx₁.2).1
    have h₂:=(Nat.mem_divisorsAntidiagonal.mp hx₂.2).1
    apply Sigma.ext
    · exact h₁.symm.trans
        ((congrArg (fun z:ℕ × ℕ ↦ z.1 * z.2) heq).trans h₂)
    · exact heq_of_eq heq
  · intro x hx
    have hx':=tau.mp hx
    refine ⟨⟨x.1 * x.2,x⟩,?_,rfl⟩
    rw [mem_sigma]
    have hhY:=Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.mp hx'.1)
      (Nat.one_le_iff_ne_zero.mp hx'.2.1)
    exact ⟨mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr hhY,hx'.2.2⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hhY⟩⟩
  · intro x hx
    rfl
theorem taw
    (f:ℕ → ℕ → ℝ) (Y:ℕ) :
    (∑ x ∈ dak Y,f x.1 x.2) =
      ∑ m ∈ Icc 1 Y,∑ d ∈ Icc 1 (Y / m),f d m := by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ ↦ (x.2,x.1))
  · intro x hx
    rw [mem_sigma] at hx
    have hm:=mem_Icc.mp hx.1
    have hd:=mem_Icc.mp hx.2
    rw [tau]
    exact ⟨hd.1,hm.1,(Nat.le_div_iff_mul_le hm.1).mp hd.2⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    cases x₁
    cases x₂
    simp_all
  · intro x hx
    have hx':=tau.mp hx
    refine ⟨⟨x.2,x.1⟩,?_,by simp⟩
    rw [mem_sigma]
    exact ⟨mem_Icc.mpr ⟨hx'.2.1,
      le_trans (Nat.le_mul_of_pos_left _ hx'.1) hx'.2.2⟩,
      mem_Icc.mpr ⟨hx'.1,
        (Nat.le_div_iff_mul_le hx'.2.1).mpr hx'.2.2⟩⟩
  · intro x hx
    rfl
theorem tax
    {g:ℕ → ℝ} (hg:∀ n,0 ≤ g n) (Y:ℕ) :
    dai g Y ≤
      ∑ d ∈ Y.factorial.divisors,daj g d := by
  unfold dai
  calc
    (∑ n ∈ Icc 1 Y,g n / n)
        = ∑ n ∈ Icc 1 Y,daj g n := by
          apply sum_congr rfl
          intro n hn
          exact (tas
            (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)).symm
    _ ≤ ∑ d ∈ Y.factorial.divisors,daj g d := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [Nat.mem_divisors]
        exact ⟨Nat.dvd_factorial (mem_Icc.mp hn).1 (mem_Icc.mp hn).2,
          Nat.factorial_ne_zero Y⟩
      · intro n hik _
        have hiA:0 < n:=Nat.pos_of_dvd_of_pos
          (Nat.dvd_of_mem_divisors hik) (Nat.factorial_pos Y)
        rw [tas hiA.ne']
        exact div_nonneg (hg n) (by positivity)
theorem tay
    {f:ArithmeticFunction ℝ} (hf:f.IsMultiplicative)
    (Y:ℕ) :
    (∑ d ∈ Y.factorial.divisors,f d) =
      Y.factorial.factorization.prod fun p e ↦
        ∑ k ∈ range (e + 1),f (p ^ k) := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply,
    (hf.mul ArithmeticFunction.isMultiplicative_zeta.natCast).multiplicative_factorization
      (f * (ArithmeticFunction.zeta:ArithmeticFunction ℝ))
      (Nat.factorial_ne_zero Y)]
  apply Finsupp.prod_congr
  intro p hp
  rw [ArithmeticFunction.coe_mul_zeta_apply,
    Nat.sum_divisors_prime_pow
      (Nat.prime_of_mem_primeFactors
        (by simpa [Nat.support_factorization] using hp))]
theorem taz
    {g:ℕ → ℝ} (hg:∀ n,0 ≤ g n)
    (hg1:g 1 = 1)
    (heB:∀ {a b:ℕ},Nat.Coprime a b →
      g (a * b) = g a * g b)
    (Y:ℕ) :
    dai g Y ≤
      Y.factorial.factorization.prod fun p e ↦
        ∑ k ∈ range (e + 1),daj g (p ^ k) := by
  calc
    dai g Y
        ≤ ∑ d ∈ Y.factorial.divisors,daj g d :=
      tax hg Y
    _ = _:=tay
      (tat hg1 heB) Y
theorem taA
    {g:ℕ → ℝ} (heB:∀ a b,g (a * b) ≤ g a * g b)
    {n:ℕ} (_hn:n ≠ 0) :
    g n * log n ≤
      ∑ x ∈ n.divisorsAntidiagonal,
        g x.1 * g x.2 * ArithmeticFunction.vonMangoldt x.1 := by
  rw [← ArithmeticFunction.vonMangoldt_sum,mul_sum,
    Nat.sum_divisorsAntidiagonal
      (fun d m ↦ g d * g m * ArithmeticFunction.vonMangoldt d)]
  apply sum_le_sum
  intro d hd
  have hdx:d ∣ n:=Nat.dvd_of_mem_divisors hd
  have hem:d * (n / d) = n:=Nat.mul_div_cancel' hdx
  have hhX:=heB d (n / d)
  rw [hem] at hhX
  exact mul_le_mul_of_nonneg_right hhX
    ArithmeticFunction.vonMangoldt_nonneg
theorem taB
    {g:ℕ → ℝ} {C:ℝ}
    (hg:∀ n,0 ≤ g n)
    (heB:∀ a b,g (a * b) ≤ g a * g b)
    (hC:0 ≤ C)
    (haR :
      ∀ X:ℕ,
        (∑ d ∈ Icc 1 X,
          g d * ArithmeticFunction.vonMangoldt d) ≤ C * X)
    (Y:ℕ) :
    (∑ n ∈ Icc 1 Y,g n * log n)
      ≤ C * Y * dai g Y := by
  calc
    (∑ n ∈ Icc 1 Y,g n * log n)
        ≤ ∑ n ∈ Icc 1 Y,
            ∑ x ∈ n.divisorsAntidiagonal,
              g x.1 * g x.2 *
                ArithmeticFunction.vonMangoldt x.1 := by
          apply sum_le_sum
          intro n hn
          exact taA heB
            (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)
    _ = ∑ x ∈ dak Y,
          g x.1 * g x.2 *
            ArithmeticFunction.vonMangoldt x.1 :=
      tav _ _
    _ = ∑ m ∈ Icc 1 Y,
          ∑ d ∈ Icc 1 (Y / m),
            g d * g m * ArithmeticFunction.vonMangoldt d := by
      simpa [mul_assoc,mul_left_comm,mul_comm] using
        taw
          (fun d m ↦
            g d * g m * ArithmeticFunction.vonMangoldt d) Y
    _ = ∑ m ∈ Icc 1 Y,
          g m * (∑ d ∈ Icc 1 (Y / m),
            g d * ArithmeticFunction.vonMangoldt d) := by
      apply sum_congr rfl
      intro m _
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring
    _ ≤ ∑ m ∈ Icc 1 Y,g m * (C * (Y / m:ℕ)) := by
      apply sum_le_sum
      intro m _
      exact mul_le_mul_of_nonneg_left (haR (Y / m)) (hg m)
    _ ≤ ∑ m ∈ Icc 1 Y,C * Y * (g m / m) := by
      apply sum_le_sum
      intro m _
      calc
        g m * (C * (Y / m:ℕ))
            ≤ g m * (C * ((Y:ℝ) / m)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (Nat.cast_div_le (α:=ℝ) (m:=Y) (n:=m)) hC)
                (hg m)
        _ = C * Y * (g m / m) := by ring
    _ = C * Y * dai g Y := by
      unfold dai
      rw [mul_sum]
theorem taC
    {g:ℕ → ℝ} {C:ℝ} (hg:∀ n,0 ≤ g n)
    {Y:ℕ} (hY:2 ≤ Y)
    (hgn :
      (∑ n ∈ Icc 1 Y,g n * log n)
        ≤ C * Y * dai g Y) :
    dah g Y
      ≤ ((C + 1) * Y / log Y) * dai g Y := by
  have hgR:0 < log (Y:ℝ):=log_pos (by norm_num; omega)
  have hnP :
      (∑ n ∈ Icc 1 Y,g n * (log Y - log n))
        ≤ (Y:ℝ) * dai g Y := by
    unfold dai
    calc
      (∑ n ∈ Icc 1 Y,g n * (log Y - log n))
          ≤ ∑ n ∈ Icc 1 Y,g n * ((Y:ℝ) / n) := by
            apply sum_le_sum
            intro n hn
            have hn':=mem_Icc.mp hn
            have hiA:(0:ℝ) < n := by
              exact_mod_cast hn'.1
            have hbr:(0:ℝ) < Y := by
              exact_mod_cast (lt_of_lt_of_le (by omega:0 < 2) hY)
            have hlv:0 < (Y:ℝ) / n:=div_pos hbr hiA
            have hgS :
                log (Y:ℝ) - log (n:ℝ) =
                  log ((Y:ℝ) / n) := by
              rw [log_div hbr.ne' hiA.ne']
            rw [hgS]
            exact mul_le_mul_of_nonneg_left
              ((log_le_sub_one_of_pos hlv).trans
                (sub_le_self _ zero_le_one))
              (hg n)
      _ = (Y:ℝ) * ∑ n ∈ Icc 1 Y,g n / n := by
            rw [mul_sum]
            apply sum_congr rfl
            intro n _
            ring
  have hdl :
      dah g Y * log Y =
        (∑ n ∈ Icc 1 Y,g n * log n) +
        ∑ n ∈ Icc 1 Y,g n * (log Y - log n) := by
    unfold dah
    rw [sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    ring
  have hhQ :
      dah g Y * log Y
        ≤ (C + 1) * (Y:ℝ) * dai g Y := by
    rw [hdl]
    calc
      _ ≤ C * Y * dai g Y +
          Y * dai g Y:=add_le_add hgn hnP
      _ = (C + 1) * Y * dai g Y := by ring
  calc
    dah g Y
        ≤ ((C + 1) * Y * dai g Y) / log Y :=
      (le_div_iff₀ hgR).2 hhQ
    _ = ((C + 1) * Y / log Y) * dai g Y := by ring
theorem taD
    {g:ℕ → ℝ} {C:ℝ}
    (hg:∀ n,0 ≤ g n)
    (heB:∀ a b,g (a * b) ≤ g a * g b)
    (hC:0 ≤ C)
    (haR :
      ∀ X:ℕ,
        (∑ d ∈ Icc 1 X,
          g d * ArithmeticFunction.vonMangoldt d) ≤ C * X)
    {Y:ℕ} (hY:2 ≤ Y) :
    dah g Y
      ≤ ((C + 1) * Y / log Y) * dai g Y :=
  taC hg hY
    (taB hg heB hC haR Y)
theorem taE
    {g:ℕ → ℝ} {C:ℝ}
    (hg:∀ n,0 ≤ g n)
    (hg1:g 1 = 1)
    (heA:∀ {a b:ℕ},Nat.Coprime a b →
      g (a * b) = g a * g b)
    (heB:∀ a b,g (a * b) ≤ g a * g b)
    (hC:0 ≤ C)
    (haR :
      ∀ X:ℕ,
        (∑ d ∈ Icc 1 X,
          g d * ArithmeticFunction.vonMangoldt d) ≤ C * X)
    {Y:ℕ} (hY:2 ≤ Y) :
    dah g Y ≤
      ((C + 1) * Y / log Y) *
        Y.factorial.factorization.prod (fun p e ↦
          ∑ k ∈ range (e + 1),daj g (p ^ k)) := by
  calc
    dah g Y
        ≤ ((C + 1) * Y / log Y) * dai g Y :=
      taD hg heB hC haR hY
    _ ≤ _ := by
      gcongr
      exact taz hg hg1 heA Y
end E7.An

-- PrimeWeight
namespace E7.An
open Finset Real
noncomputable def dal (w:ℕ → ℝ) :
    ArithmeticFunction ℝ where
  toFun n :=
    if n = 0 then 0 else (n.primeFactorsList.map w).prod
  map_zero' := by simp
@[simp] theorem taF (w:ℕ → ℝ) :
    dal w 0 = 0 := by
  simp [dal]
theorem taG {w:ℕ → ℝ} {n:ℕ} (hn:n ≠ 0) :
    dal w n = (n.primeFactorsList.map w).prod := by
  simp [dal,hn]
@[simp] theorem taH (w:ℕ → ℝ) :
    dal w 1 = 1 := by
  simp [dal]
theorem taI {w:ℕ → ℝ} {a b:ℕ}
    (ha:a ≠ 0) (hb:b ≠ 0) :
    dal w (a * b) =
      dal w a * dal w b := by
  rw [taG (Nat.mul_ne_zero ha hb),
    taG ha,taG hb]
  simpa [List.map_append,List.prod_append] using
    ((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq
theorem taJ (w:ℕ → ℝ) :
    (dal w).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨taH w,?_⟩
  intro a b ha hb _
  exact taI ha hb
theorem taK {w:ℕ → ℝ}
    (hw:∀ p,0 ≤ w p) (n:ℕ) :
    0 ≤ dal w n := by
  by_cases hn:n = 0
  · subst n
    simp
  rw [taG hn]
  apply List.prod_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨p,_hp,rfl⟩
  exact hw p
theorem taL {w:ℕ → ℝ}
    (hw0:∀ p,0 ≤ w p) (hw1:∀ p,w p ≤ 1)
    (n:ℕ) :
    dal w n ≤ 1 := by
  by_cases hn:n = 0
  · subst n
    simp
  rw [taG hn]
  induction n.primeFactorsList with
  | nil => simp
  | cons p l ih =>
      simp only [List.map_cons,List.prod_cons]
      have hp0:0 ≤ w p:=hw0 p
      have hl0:0 ≤ (l.map w).prod := by
        apply List.prod_nonneg
        intro x hx
        rcases List.mem_map.mp hx with ⟨q,_hq,rfl⟩
        exact hw0 q
      nlinarith [hw1 p]
theorem taM {w:ℕ → ℝ} (a b:ℕ) :
    dal w (a * b) =
      dal w a * dal w b := by
  by_cases ha:a = 0
  · subst a
    simp
  by_cases hb:b = 0
  · subst b
    simp
  exact taI ha hb
theorem taN {w:ℕ → ℝ} (a b:ℕ) :
    dal w (a * b) ≤
      dal w a * dal w b :=
  (taM a b).le
theorem taO {w:ℕ → ℝ}
    {p k:ℕ} (hp:p.Prime) :
    dal w (p ^ k) = (w p) ^ k := by
  rw [taG (pow_ne_zero k hp.ne_zero),
    hp.primeFactorsList_pow,List.map_replicate,List.prod_replicate]
theorem taP {w:ℕ → ℝ}
    {p:ℕ} (hp:p.Prime) :
    dal w p = w p := by
  simpa using taO (w:=w) hp (k:=1)
theorem taQ
    {w:ℕ → ℝ} {p k:ℕ} (hp:p.Prime) :
    daj (dal w) (p ^ k) =
      ((w p) / p) ^ k := by
  rw [tas (pow_ne_zero k hp.ne_zero),
    taO hp]
  push_cast
  rw [div_pow]
theorem taR (w:ℕ → ℝ) (Y:ℕ) :
    Y.factorial.factorization.prod (fun p e ↦
      ∑ k ∈ range (e + 1),
        daj (dal w) (p ^ k)) =
    Y.factorial.factorization.prod (fun p e ↦
      ∑ k ∈ range (e + 1),((w p) / p) ^ k) := by
  apply Finsupp.prod_congr
  intro p hp
  apply sum_congr rfl
  intro k _
  exact taQ
    (Nat.prime_of_mem_primeFactors
      (by simpa [Nat.support_factorization] using hp))
theorem taS
    {w:ℕ → ℝ}
    (hw0:∀ p,0 ≤ w p) (hw1:∀ p,w p ≤ 1)
    (X:ℕ) :
    (∑ d ∈ Icc 1 X,
      dal w d * ArithmeticFunction.vonMangoldt d)
      ≤ (log 4 + 4) * X := by
  calc
    (∑ d ∈ Icc 1 X,
        dal w d * ArithmeticFunction.vonMangoldt d)
        ≤ ∑ d ∈ Icc 1 X,
            ArithmeticFunction.vonMangoldt d := by
          apply sum_le_sum
          intro d _
          simpa using mul_le_of_le_one_left
            ArithmeticFunction.vonMangoldt_nonneg
            (taL hw0 hw1 d)
    _ = Chebyshev.psi X := by
      simp [Chebyshev.psi,← Icc_succ_left_eq_Ioc]
    _ ≤ (log 4 + 4) * X :=
      Chebyshev.psi_le_const_mul_self (by positivity)
theorem taT
    {w:ℕ → ℝ}
    (hw0:∀ p,0 ≤ w p) (hw1:∀ p,w p ≤ 1)
    {Y:ℕ} (hY:2 ≤ Y) :
    dah (dal w) Y ≤
      ((log 4 + 5) * Y / log Y) *
        Y.factorial.factorization.prod (fun p e ↦
          ∑ k ∈ range (e + 1),((w p) / p) ^ k) := by
  have h:=taE
    (g:=dal w) (C:=log 4 + 4)
    (taK hw0)
    (taH w)
    (taJ w).2
    taN
    (by positivity)
    (taS hw0 hw1)
    hY
  rw [taR] at h
  have hc:(log 4 + 4) + 1 = log 4 + 5 := by ring
  simpa only [hc] using h
end E7.An

-- PrimeRangeWeight
namespace E7.An
open Finset
def dam (L X n:ℕ):ℕ :=
  (n.primeFactorsList.filter fun p ↦ L ≤ p ∧ p ≤ X).length
private theorem taU
    {α:Type*} (l:List α) (P Q:α → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ:∀ a ∈ l,P a → Q a) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
      have ih':(l.filter P).length ≤ (l.filter Q).length :=
        ih (fun a ha ↦ hPQ a (by simp [ha]))
      by_cases hp:P p
      · have hq:Q p:=hPQ p (by simp) hp
        simp [hp,hq,ih']
      · by_cases hq:Q p
        · have hnn:=Nat.le_succ_of_le ih'
          simpa [hp,hq,Nat.succ_eq_add_one] using hnn
        · simp [hp,hq,ih']
private theorem taV
    (l:List ℕ) (L X X':ℕ) (hbi:X ≤ X') :
    (l.filter fun p ↦ L ≤ p ∧ p ≤ X).length ≤
      (l.filter fun p ↦ L ≤ p ∧ p ≤ X').length := by
  apply taU
  intro p hp hjg
  exact ⟨hjg.1,hjg.2.trans hbi⟩
theorem taW
    (L n:ℕ) {X X':ℕ} (hbi:X ≤ X') :
    dam L X n ≤
      dam L X' n := by
  unfold dam
  exact taV n.primeFactorsList L X X' hbi
theorem taX
    {L X a b:ℕ} (ha:a ≠ 0) (hb:b ≠ 0) :
    dam L X (a * b) =
      dam L X a +
        dam L X b := by
  unfold dam
  have hjy :=
    (Nat.perm_primeFactorsList_mul ha hb).filter
      (fun p ↦ L ≤ p ∧ p ≤ X)
  simpa using hjy.length_eq
def dan (L X:ℕ) (q:ℝ) (p:ℕ):ℝ :=
  if L ≤ p ∧ p ≤ X then q else 1
private theorem taY
    (L X:ℕ) (q:ℝ) (l:List ℕ) :
    (l.map (dan L X q)).prod =
      q ^ (l.filter fun p ↦ L ≤ p ∧ p ≤ X).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
      by_cases hp:L ≤ p ∧ p ≤ X
      · simp [dan,hp,ih,pow_succ']
      · simp [dan,hp,ih]
theorem taZ
    {L X n:ℕ} {q:ℝ} (hn:n ≠ 0) :
    dal (dan L X q) n =
      q ^ dam L X n := by
  rw [taG hn]
  exact taY L X q n.primeFactorsList
def dao (L X:ℕ) (q:ℝ) (p:ℕ):ℝ :=
  if 2 < p ∧ p < L then 0
  else if L ≤ p ∧ p ≤ X then q
  else 1
theorem tba
    {L X:ℕ} {q:ℝ} (hq:0 ≤ q) (p:ℕ) :
    0 ≤ dao L X q p := by
  simp only [dao]
  split_ifs <;> positivity
theorem tbb
    {L X:ℕ} {q C:ℝ} (hq:q ≤ C) (hC:1 ≤ C) (p:ℕ) :
    dao L X q p ≤ C := by
  simp only [dao]
  split_ifs <;> linarith
@[simp] theorem tbc
    {L X:ℕ} {q:ℝ} (hL:2 < L) :
    dao L X q 2 = 1 := by
  simp [dao,Nat.not_le.mpr hL]
theorem tbd
    {L X p:ℕ} {q:ℝ} (hp2:2 < p) (hpL:p < L) :
    dao L X q p = 0 := by
  simp [dao,hp2,hpL]
def OddRough (L n:ℕ):Prop :=
  ∀ p,p.Prime → 2 < p → p < L → ¬p ∣ n
noncomputable instance dap (L n:ℕ) :
    Decidable (OddRough L n) :=
  Classical.propDecidable _
private theorem tbe
    {L X:ℕ} {q:ℝ} (l:List ℕ)
    (hfP:∀ p ∈ l,p.Prime) :
    (l.map (dao L X q)).prod =
      if ∃ p ∈ l,2 < p ∧ p < L then 0
      else q ^ (l.filter fun p ↦ L ≤ p ∧ p ≤ X).length := by
  induction l with
  | nil => simp
  | cons p l ih =>
      have hjf:p.Prime:=hfP p (by simp)
      have hfQ:∀ r ∈ l,r.Prime := by
        intro r hr
        exact hfP r (by simp [hr])
      simp only [List.map_cons,List.prod_cons]
      rw [ih hfQ]
      by_cases hjj:2 < p ∧ p < L
      · simp [dao,hjj]
      · by_cases hfR:∃ r ∈ l,2 < r ∧ r < L
        · simp [hfR]
        · by_cases hjg:L ≤ p ∧ p ≤ X
          · simp [dao,hjj,hjg,hfR,pow_succ']
          · simp [dao,hjj,hjg,hfR]
theorem tbf
    {L X n:ℕ} {q:ℝ} (hn:n ≠ 0) :
    dal (dao L X q) n =
      if OddRough L n then q ^ dam L X n else 0 := by
  rw [taG hn]
  have hkl :
      ∀ p ∈ n.primeFactorsList,p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactorsList hp
  rw [tbe n.primeFactorsList hkl]
  by_cases hmc:OddRough L n
  · rw [if_pos hmc]
    rw [if_neg]
    · simp [dam]
    · rintro ⟨p,hiZ,hp2,hpL⟩
      exact hmc p
        (Nat.prime_of_mem_primeFactorsList hiZ) hp2 hpL
        (Nat.dvd_of_mem_primeFactorsList hiZ)
  · rw [if_neg hmc]
    simp only [OddRough] at hmc
    push Not at hmc
    rcases hmc with ⟨p,hjf,hp2,hpL,hju⟩
    have hex :
        ∃ p ∈ n.primeFactorsList,2 < p ∧ p < L :=
      ⟨p,(Nat.mem_primeFactorsList hn).mpr ⟨hjf,hju⟩,hp2,hpL⟩
    rw [if_pos hex]
end E7.An

-- RoughCount
namespace E7.An
open Finset
def daq (L:ℕ):Finset ℕ :=
  Nat.primesLE (L - 1)
theorem tbg {L p:ℕ} :
    p ∈ daq L ↔ p.Prime ∧ p < L := by
  simp only [daq,Nat.mem_primesLE]
  constructor
  · rintro ⟨hpL,hjf⟩
    exact ⟨hjf,by
      have hje:=hjf.pos
      omega⟩
  · rintro ⟨hjf,hpL⟩
    exact ⟨by omega,hjf⟩
def Rough (L n:ℕ):Prop :=
  ∀ p,p.Prime → p < L → ¬p ∣ n
theorem Rough.of_dvd
    {L n d:ℕ} (hn:Rough L n) (hd:d ∣ n) :
    Rough L d := by
  intro p hp hpL hpd
  exact hn p hp hpL (hpd.trans hd)
noncomputable instance dar (L n:ℕ):Decidable (Rough L n) :=
  Classical.propDecidable _
def das (L:ℕ):ℕ :=
  ∏ p ∈ daq L,p
theorem tbh (L:ℕ) :
    0 < das L := by
  unfold das
  apply Finset.prod_pos
  intro p hp
  exact (tbg.mp hp).1.pos
theorem tbi {L n:ℕ} :
    Rough L n ↔ (das L).Coprime n := by
  unfold das
  rw [Nat.coprime_prod_left_iff]
  constructor
  · intro h p hjb
    have hp:=tbg.mp hjb
    exact hp.1.coprime_iff_not_dvd.mpr (h p hp.1 hp.2)
  · intro h p hjf hpL
    exact hjf.coprime_iff_not_dvd.mp
      (h p (tbg.mpr ⟨hjf,hpL⟩))
theorem tbj {L n:ℕ} (hL:2 < L) (hn:Rough L n) :
    Odd n := by
  rw [← Nat.not_even_iff_odd]
  intro heb
  exact hn 2 Nat.prime_two hL (even_iff_two_dvd.mp heb)
theorem tbk
    (P:Finset ℕ) (hkl:∀ p ∈ P,p.Prime) :
    (∏ p ∈ P,p).totient = ∏ p ∈ P,(p - 1) := by
  induction P using Finset.induction with
  | empty => simp
  | @insert p P hpP ih =>
      have hjf:p.Prime:=hkl p (by simp)
      have hkm:∀ q ∈ P,q.Prime := by
        intro q hq
        exact hkl q (by simp [hq])
      have hcY:p.Coprime (∏ q ∈ P,q) := by
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        exact (Nat.coprime_primes hjf (hkm q hq)).2
          (by
            intro hpq
            subst q
            exact hpP hq)
      rw [prod_insert hpP,Nat.totient_mul hcY,
        Nat.totient_prime hjf,ih hkm,prod_insert hpP]
theorem tbl
    (P:Finset ℕ) (hkl:∀ p ∈ P,p.Prime) :
    (((∏ p ∈ P,p).totient:ℕ):ℝ) / (∏ p ∈ P,p) =
      ∏ p ∈ P,(1 - (1:ℝ) / p) := by
  rw [tbk P hkl]
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hjf:=hkl p hp
  have hp0:(p:ℝ) ≠ 0 := by
    exact_mod_cast hjf.ne_zero
  rw [Nat.cast_sub hjf.one_le]
  field_simp
  ring
theorem tbm
    (a k q:ℕ) :
    ((Ico k (k + a * q)).filter fun n ↦ a.Coprime n).card =
      q * a.totient := by
  induction q with
  | zero => simp
  | succ q ih =>
      have h₁:k ≤ k + a * q := by omega
      have h₂:k + a * q ≤ k + a * q + a := by omega
      have hdD:k + a * (q + 1) = k + a * q + a := by
        simp [Nat.mul_succ,add_assoc]
      have hmW :
          Ico k (k + a * (q + 1)) =
            Ico k (k + a * q) ∪
              Ico (k + a * q) (k + a * q + a) := by
        rw [hdD]
        exact (Finset.Ico_union_Ico_eq_Ico h₁ h₂).symm
      rw [hmW,filter_union]
      rw [card_union_of_disjoint]
      · rw [ih,Nat.filter_coprime_Ico_eq_totient]
        simp [Nat.succ_mul]
      · exact (Finset.Ico_disjoint_Ico_consecutive k
          (k + a * q) (k + a * q + a)).mono
            (filter_subset _ _) (filter_subset _ _)
theorem tbn
    (a k n:ℕ) :
    (n / a) * a.totient ≤
      ((Ico k (k + n)).filter fun x ↦ a.Coprime x).card := by
  let q:=n / a
  have hfX:a * q ≤ n := by
    dsimp [q]
    exact Nat.mul_div_le n a
  have hnk :
      (Ico k (k + a * q)).filter (fun x ↦ a.Coprime x) ⊆
        (Ico k (k + n)).filter (fun x ↦ a.Coprime x) := by
    intro x hx
    rw [mem_filter,mem_Ico] at hx ⊢
    exact ⟨⟨hx.1.1,hx.1.2.trans_le (by omega)⟩,hx.2⟩
  calc
    (n / a) * a.totient =
        ((Ico k (k + a * q)).filter fun x ↦ a.Coprime x).card := by
          symm
          simpa [q] using tbm a k q
    _ ≤ ((Ico k (k + n)).filter fun x ↦ a.Coprime x).card :=
      card_le_card hnk
theorem tbo
    {a:ℕ} (ha:0 < a) (k n:ℕ) :
    (n:ℝ) * (a.totient:ℝ) / a - a.totient ≤
      (((Ico k (k + n)).filter fun x ↦ a.Coprime x).card:ℝ) := by
  have hif:=tbn a k n
  have hcD :
      (((n / a) * a.totient:ℕ):ℝ) ≤
        (((Ico k (k + n)).filter fun x ↦ a.Coprime x).card:ℝ) := by
    exact_mod_cast hif
  refine le_trans ?_ hcD
  push_cast
  have hds:(n:ℝ) / a - 1 ≤ ((n / a:ℕ):ℝ) := by
    have hhL:n % a < a:=Nat.mod_lt n ha
    have hip:n < a * (n / a + 1) := by
      calc
        n = n % a + a * (n / a):=(Nat.mod_add_div n a).symm
        _ < a + a * (n / a):=Nat.add_lt_add_right hhL _
        _ = a * (n / a + 1) := by ring
    have hbu:(0:ℝ) < a := by exact_mod_cast ha
    have hiq :
        (n:ℝ) < (a:ℝ) * (((n / a:ℕ):ℝ) + 1) := by
      exact_mod_cast hip
    have hlv :
        (n:ℝ) / a < ((n / a:ℕ):ℝ) + 1 :=
      (div_lt_iff₀ hbu).2 (by
        simpa [mul_comm] using hiq)
    linarith
  have hox:(0:ℝ) ≤ a.totient := by positivity
  calc
    (n:ℝ) * (a.totient:ℝ) / a - a.totient =
        ((n:ℝ) / a - 1) * a.totient := by ring
    _ ≤ (n / a:ℕ) * a.totient :=
      mul_le_mul_of_nonneg_right hds hox
theorem tbq (L:ℕ) :
    ((das L).totient:ℝ) / das L =
      ∏ p ∈ daq L,(1 - (1:ℝ) / p) := by
  unfold das
  exact tbl _ fun p hp ↦
    (tbg.mp hp).1
theorem tbr
    {L:ℕ} (hL:3 ≤ L) :
    mertensLowerConstant / Real.log L ≤
      ((das L).totient:ℝ) / das L := by
  have haG:2 ≤ L - 1 := by omega
  have hkn :=
    mertensLowerConstant_div_log_le_primeProduct haG
  rw [tbq]
  change mertensLowerConstant / Real.log (L:ℝ) ≤
    ∏ p ∈ Nat.primesLE (L - 1),(1 - (1:ℝ) / p)
  refine le_trans ?_ hkn
  have hgB:0 < Real.log ((L - 1:ℕ):ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega:1 < L - 1))
  have hgD :
      Real.log ((L - 1:ℕ):ℝ) ≤ Real.log (L:ℝ) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast Nat.sub_le L 1
  have hfj :
      1 / Real.log (L:ℝ) ≤
        1 / Real.log ((L - 1:ℕ):ℝ) :=
    one_div_le_one_div_of_le hgB hgD
  have hc:0 ≤ mertensLowerConstant :=
    mertensLowerConstant_pos.le
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hfj hc
end E7.An

-- Defs
namespace E7
def upto (N:ℕ):Finset ℕ:=Finset.Icc 1 N
@[simp] theorem mem_upto {N n:ℕ} :
    n ∈ upto N ↔ 1 ≤ n ∧ n ≤ N := by
  simp [upto]
end E7

-- Regularity
namespace E7.An
open Finset Real
def daw (L:ℕ) (A K:ℝ) (n:ℕ):Prop :=
  ∀ x:ℕ,L ≤ x →
    (dam L x n:ℝ) ≤
      A * log (log x / log L) + K
noncomputable instance dax
    (L:ℕ) (A K:ℝ) (n:ℕ) :
    Decidable (daw L A K n) :=
  Classical.propDecidable _
theorem tbs {L n:ℕ} {A K:ℝ} :
    ¬daw L A K n ↔
      ∃ x:ℕ,L ≤ x ∧
        A * log (log x / log L) + K <
          (dam L x n:ℝ) := by
  unfold daw
  push Not
  rfl
def day:ℕ ↪ ℕ where
  toFun k:=k + k + 1
  inj' := by
    intro a b h
    have hnp:a + a = b + b:=Nat.add_right_cancel h
    exact Nat.mul_left_cancel (by omega:0 < 2)
      (by simpa [two_mul] using hnp)
@[simp] theorem tbt (k:ℕ) :
    day k = k + k + 1:=rfl
def oddHost (N:ℕ):Finset ℕ :=
  (range N).map day
@[simp] theorem tbu {N a:ℕ} :
    a ∈ oddHost N ↔ ∃ k < N,2 * k + 1 = a := by
  constructor
  · intro ha
    rcases Finset.mem_map.mp ha with ⟨k,hk,hka⟩
    refine ⟨k,mem_range.mp hk,?_⟩
    rw [tbt] at hka
    simpa [two_mul] using hka
  · rintro ⟨k,hk,rfl⟩
    apply Finset.mem_map.mpr
    refine ⟨k,mem_range.mpr hk,?_⟩
    rw [tbt]
    simp [two_mul]
@[simp] theorem tbv (N:ℕ) :
    (oddHost N).card = N := by
  simp [oddHost]
end E7.An

-- Defs
namespace E1.An
open scoped BigOperators
abbrev IsRough (L n:ℕ):Prop :=
  E7.An.Rough L n
abbrev daB (L x n:ℕ):ℕ :=
  E7.An.dam L x n
abbrev Regular (L:ℕ) (A K:ℝ) (n:ℕ):Prop :=
  E7.An.daw L A K n
noncomputable def roughDensity (L:ℕ):ℝ :=
  (((E7.An.das L).totient:ℕ):ℝ) /
    E7.An.das L
noncomputable def headSource (N L:ℕ) (A K:ℝ):Finset ℕ := by
  classical
  exact (upto N).filter fun n =>
    LowBand N n ∧ IsRough L n ∧ Regular L A K n
noncomputable def topSource (N L:ℕ) (A K:ℝ):Finset ℕ := by
  classical
  exact (upto N).filter fun n =>
    TopBand N n ∧ Regular L A K n
@[simp] theorem tby {N L n:ℕ} {A K:ℝ} :
    n ∈ headSource N L A K ↔
      n ∈ upto N ∧ LowBand N n ∧ IsRough L n ∧ Regular L A K n := by
  classical
  simp [headSource,and_assoc]
@[simp] theorem tbz {N L n:ℕ} {A K:ℝ} :
    n ∈ topSource N L A K ↔
      n ∈ upto N ∧ TopBand N n ∧ Regular L A K n := by
  classical
  simp [topSource,and_assoc]
theorem tbA {N L:ℕ} {A K:ℝ} :
    headSource N L A K ⊆ upto N := by
  intro n hn
  exact (tby.mp hn).1
theorem tbB {N L:ℕ} {A K:ℝ} :
    topSource N L A K ⊆ upto N := by
  intro n hn
  exact (tbz.mp hn).1
theorem tbC {N L:ℕ} {A K:ℝ} :
    ∀ n ∈ headSource N L A K,LowBand N n := by
  intro n hn
  exact (tby.mp hn).2.1
theorem tbD {N L:ℕ} {A K:ℝ} :
    ∀ n ∈ topSource N L A K,TopBand N n := by
  intro n hn
  exact (tbz.mp hn).2.1
noncomputable def roughThirdSet
    (N L:ℕ) (Kh Kt Ah At:ℝ):Finset ℕ :=
  repairedCarrier (headSource N L Ah Kh) (topSource N L At Kt)
theorem roughThirdSet_admissible
    (N L:ℕ) (Kh Kt Ah At:ℝ) :
    Admissible (roughThirdSet N L Kh Kt Ah At) := by
  apply repairedCarrier_admissible
  · exact tbA
  · exact tbB
  · exact tbC
  · exact tbD
theorem roughThirdSet_subset_upto
    (N L:ℕ) (Kh Kt Ah At:ℝ) :
    roughThirdSet N L Kh Kt Ah At ⊆ upto N := by
  apply repairedCarrier_subset_upto
  · exact tbA
  · exact tbB
end E1.An

-- Assembly
namespace E1.An
theorem tbG (H T:Finset ℕ) :
    twoBadHeads H T ⊆ H := by
  classical
  intro a ha
  exact (Finset.mem_filter.mp ha).1
theorem tbH
    (N L:ℕ) (Kh Kt Ah At:ℝ) :
    Disjoint (headSource N L Ah Kh) (topSource N L At Kt) := by
  classical
  apply Finset.disjoint_left.mpr
  intro n hnH hnT
  have hhk:LowBand N n:=(tby.mp hnH).2.1
  have hor:TopBand N n:=(tbz.mp hnT).2.1
  dsimp [LowBand,TopBand] at hhk hor
  omega
theorem tbI
    (N L:ℕ) (Kh Kt Ah At:ℝ) :
    (roughThirdSet N L Kh Kt Ah At).card =
      (topSource N L At Kt).card +
        ((headSource N L Ah Kh).card -
          (twoBadHeads (headSource N L Ah Kh)
            (topSource N L At Kt)).card) := by
  classical
  let H:=headSource N L Ah Kh
  let T:=topSource N L At Kt
  let B:=twoBadHeads H T
  have hHT:Disjoint H T := by
    simpa [H,T] using tbH N L Kh Kt Ah At
  have hTB:Disjoint T (H \ B) := by
    apply Finset.disjoint_left.mpr
    intro n hnT hhZ
    have hnH:n ∈ H:=(Finset.mem_sdiff.mp hhZ).1
    exact (Finset.disjoint_left.mp hHT) hnH hnT
  have hBH:B ⊆ H := by
    simpa [B] using tbG H T
  change (T ∪ (H \ B)).card = T.card + (H.card - B.card)
  rw [Finset.card_union_of_disjoint hTB]
  rw [Finset.card_sdiff_of_subset hBH]
theorem roughThirdSet_card_real
    (N L:ℕ) (Kh Kt Ah At:ℝ) :
    ((roughThirdSet N L Kh Kt Ah At).card:ℝ) =
      ((topSource N L At Kt).card:ℝ) +
        ((headSource N L Ah Kh).card:ℝ) -
          ((twoBadHeads (headSource N L Ah Kh)
            (topSource N L At Kt)).card:ℝ) := by
  have hnk :
      (twoBadHeads (headSource N L Ah Kh) (topSource N L At Kt)).card ≤
        (headSource N L Ah Kh).card :=
    Finset.card_le_card (tbG _ _)
  rw [tbI]
  push_cast [Nat.cast_sub hnk]
  ring
structure RoughThirdBudgets
    (N L:ℕ) (Kh Kt Ah At:ℝ):Prop where
  top :
    (N:ℝ) / 2 - (N:ℝ) * roughDensity L / 48 ≤
      ((topSource N L At Kt).card:ℝ)
  head :
    (N:ℝ) * roughDensity L / 12 ≤
      ((headSource N L Ah Kh).card:ℝ)
  bad :
    ((twoBadHeads (headSource N L Ah Kh)
      (topSource N L At Kt)).card:ℝ) ≤
        (N:ℝ) * roughDensity L / 48
theorem roughThirdSet_card_lower_bound
    {N L:ℕ} {Kh Kt Ah At:ℝ}
    (h:RoughThirdBudgets N L Kh Kt Ah At) :
    (N:ℝ) / 2 + (N:ℝ) * roughDensity L / 24 ≤
      ((roughThirdSet N L Kh Kt Ah At).card:ℝ) := by
  rw [roughThirdSet_card_real]
  linarith [h.top,h.head,h.bad]
end E1.An

-- Conclusion
namespace E1.An
theorem roughDensity_pos (L:ℕ):0 < roughDensity L := by
  have hm:0 < E7.An.das L :=
    E7.An.tbh L
  have ht:0 < (E7.An.das L).totient :=
    Nat.totient_pos.mpr hm
  unfold roughDensity
  exact div_pos (by exact_mod_cast ht) (by exact_mod_cast hm)
def EventualRoughThirdBudgets
    (L:ℕ) (Kh Kt Ah At:ℝ):Prop :=
  ∃ N₀:ℕ,∀ N ≥ N₀,RoughThirdBudgets N L Kh Kt Ah At
theorem erdos301Conclusion_of_eventual_budgets
    {L:ℕ} {Kh Kt Ah At:ℝ}
    (h:EventualRoughThirdBudgets L Kh Kt Ah At) :
    Erdos301Conclusion := by
  rcases h with ⟨N₀,hN₀⟩
  refine ⟨roughDensity L / 24,?_,N₀,?_⟩
  · exact div_pos (roughDensity_pos L) (by norm_num)
  · intro N hN
    let A:=roughThirdSet N L Kh Kt Ah At
    refine ⟨A,?_,?_,?_⟩
    · simpa [A] using roughThirdSet_subset_upto N L Kh Kt Ah At
    · simpa [A] using roughThirdSet_admissible N L Kh Kt Ah At
    · have hcB:=roughThirdSet_card_lower_bound (hN₀ N hN)
      change (1 / 2 + roughDensity L / 24) * (N:ℝ) ≤ (A.card:ℝ)
      dsimp [A]
      convert hcB using 1 <;> ring
end E1.An

-- CanonicalReduction
namespace E7
open Finset Real
noncomputable def roughDensity (L:ℕ):ℝ :=
  ((An.das L).totient:ℝ) /
    An.das L
theorem roughDensity_pos {L:ℕ} (hL:3 ≤ L) :
    0 < roughDensity L := by
  have hhq :=
    An.tbr hL
  have hgn:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hc:0 < An.mertensLowerConstant / log L :=
    div_pos An.mertensLowerConstant_pos hgn
  unfold roughDensity
  exact hc.trans_le hhq
end E7

-- WeightedMangoldt
namespace E7.An
open Finset Real
open scoped ArithmeticFunction
noncomputable def daM
    (w:ℕ → ℝ) (n:ℕ):ℝ :=
  (if n.Prime then 0 else
    dal w n * ArithmeticFunction.vonMangoldt n) / n
noncomputable def daN
    (w:ℕ → ℝ) (pk:Nat.Primes × ℕ):ℝ :=
  daM w (pk.1 ^ (pk.2 + 2))
noncomputable def daO
    (w:ℕ → ℝ) (pk:Nat.Primes × ℕ):ℝ :=
  daM w (pk.1 ^ (pk.2 + 1))
theorem tbU
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p) (n:ℕ) :
    0 ≤ daM w n := by
  unfold daM
  split_ifs
  · positivity
  · exact div_nonneg
      (mul_nonneg (taK hw0 n)
        ArithmeticFunction.vonMangoldt_nonneg)
      (Nat.cast_nonneg n)
theorem tbV
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2) (hw2:w 2 ≤ 1)
    (p:Nat.Primes) :
    0 ≤ w p / (p:ℝ) ∧ w p / (p:ℝ) ≤ 5 / 6 := by
  have hjt:(0:ℝ) < p := by
    exact_mod_cast p.prop.pos
  refine ⟨div_nonneg (hw0 p) hjt.le,?_⟩
  by_cases hp2:(p:ℕ) = 2
  · rw [hp2]
    norm_num
    linarith
  · have hp3:3 ≤ (p:ℕ) := by
      have:=p.prop.two_le
      omega
    have hiR:(3:ℝ) ≤ p := by exact_mod_cast hp3
    apply (div_le_div_iff₀ hjt (by norm_num:(0:ℝ) < 6)).2
    nlinarith [hw p]
noncomputable def daP
    (pk:Nat.Primes × ℕ):ℝ :=
  (25 / 4) *
    (log (pk.1:ℝ) / (pk.1:ℝ) ^ 2) *
      (5 / 6:ℝ) ^ pk.2
theorem tbW
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2) (hw2:w 2 ≤ 1)
    (pk:Nat.Primes × ℕ) :
    daN w pk ≤ daP pk := by
  rcases pk with ⟨p,k⟩
  have hp0:(0:ℝ) < p := by exact_mod_cast p.prop.pos
  have hgo:0 ≤ log (p:ℝ) :=
    log_nonneg (by exact_mod_cast p.prop.one_le)
  have hlv:=tbV hw0 hw hw2 p
  have hwB:w p ≤ 5 / 2:=hw p
  have hoL:0 ≤ w p:=hw0 p
  have hly :
      w p / (p:ℝ) ≤ (5 / 2:ℝ) / p :=
    div_le_div_of_nonneg_right hwB hp0.le
  change daM w (p ^ (k + 2)) ≤ _
  calc
    daM w (p ^ (k + 2)) =
        log (p:ℝ) * (w p / (p:ℝ)) ^ (k + 2) := by
      simp only [daM,
        Nat.Prime.not_prime_pow (by omega:2 ≤ k + 2),
        ↓reduceIte,taO p.prop,
        ArithmeticFunction.vonMangoldt_apply_pow (by omega:k + 2 ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime p.prop,Nat.cast_pow,
        div_pow]
      ring
    _ = log (p:ℝ) *
        ((w p / (p:ℝ)) ^ k * (w p / (p:ℝ)) ^ 2) := by
      rw [pow_add]
    _ ≤ log (p:ℝ) *
        ((5 / 6:ℝ) ^ k * (((5 / 2:ℝ) / p) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hgo
      exact mul_le_mul
        (pow_le_pow_left₀ hlv.1 hlv.2 k)
        (pow_le_pow_left₀ hlv.1 hly 2)
        (pow_nonneg hlv.1 2)
        (pow_nonneg (by norm_num:(0:ℝ) ≤ 5 / 6) k)
    _ = daP (p,k) := by
      unfold daP
      field_simp
      ring
theorem tbX
    (pk:Nat.Primes × ℕ) :
    0 ≤ daP pk := by
  unfold daP
  positivity [log_nonneg (by
    exact_mod_cast pk.1.prop.one_le :
      (1:ℝ) ≤ (pk.1:ℝ))]
theorem tbY :
    Summable (fun p:Nat.Primes ↦ log (p:ℝ) / (p:ℝ) ^ 2) := by
  have hky :
      Summable (fun p:Nat.Primes ↦
        (p:ℝ) ^ (-3 / 2:ℝ)) :=
    Nat.Primes.summable_rpow.mpr (by norm_num)
  apply Summable.of_nonneg_of_le
    (fun (p:Nat.Primes) ↦ div_nonneg
      (log_nonneg (by
        exact_mod_cast p.prop.one_le :
          (1:ℝ) ≤ (p:ℝ)))
      (sq_nonneg (p:ℝ)))
    (fun (p:Nat.Primes) ↦ ?_)
    (hky.mul_left 2)
  have hp0:(0:ℝ) < p := by exact_mod_cast p.prop.pos
  calc
    log (p:ℝ) / (p:ℝ) ^ 2 =
        log (p:ℝ) * (p:ℝ)⁻¹ ^ 2 := by
      field_simp
    _ ≤ ((p:ℝ) ^ (1 / 2:ℝ) / (1 / 2)) *
        (p:ℝ)⁻¹ ^ 2 := by
      gcongr
      exact Real.log_le_rpow_div hp0.le (by norm_num)
    _ = 2 * (p:ℝ) ^ (-3 / 2:ℝ) := by
      rw [div_eq_mul_inv,← Real.rpow_natCast,
        Real.inv_rpow hp0.le,← Real.rpow_neg hp0.le]
      rw [show (1 / 2:ℝ)⁻¹ = 2 by norm_num]
      ring_nf
      rw [← Real.rpow_add hp0]
      norm_num
theorem tbZ :
    Summable daP := by
  have hk :
      Summable (fun k:ℕ ↦ (5 / 6:ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [summable_prod_of_nonneg tbX]
  refine ⟨?_,?_⟩
  · intro p
    exact hk.mul_left
      ((25 / 4) * (log (p:ℝ) / (p:ℝ) ^ 2))
  · have hp:=tbY
    have heG :
        ∑' k:ℕ,(5 / 6:ℝ) ^ k = 6 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have heq :
        (fun p:Nat.Primes ↦
          ∑' k:ℕ,daP (p,k)) =
        fun p:Nat.Primes ↦
          (75 / 2:ℝ) * (log (p:ℝ) / (p:ℝ) ^ 2) := by
      funext p
      simp only [daP,tsum_mul_left,heG]
      ring
    rw [heq]
    exact hp.mul_left (75 / 2:ℝ)
theorem tca
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2) (hw2:w 2 ≤ 1) :
    Summable (daN w) :=
  tbZ.of_nonneg_of_le
    (fun _pk ↦ tbU hw0 _)
    (tbW hw0 hw hw2)
theorem tcb
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2) (hw2:w 2 ≤ 1) :
    Summable (daM w) := by
  have hkl (p:Nat.Primes) :
      daM w p = 0 := by
    simp [daM,p.prop]
  refine (summable_subtype_iff_indicator
    (s:={n:ℕ | IsPrimePow n}).mp ?_).congr
      fun n ↦ Set.indicator_apply_eq_self.mpr
        fun (hn:¬ IsPrimePow n) ↦ ?_
  swap
  · simp [daM,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
  have hdH :
      daM w ∘
          Subtype.val (p:=fun n:ℕ ↦ n ∈ {n | IsPrimePow n}) =
        daO w ∘ ⇑Nat.Primes.prodNatEquiv.symm := by
    refine (Equiv.eq_comp_symm Nat.Primes.prodNatEquiv
      (daM w ∘ Subtype.val)
      (daO w)).mpr ?_
    ext n
    simp only [Function.comp_apply,daO]
    congr
  rw [hdH]
  refine (Nat.Primes.prodNatEquiv.symm.summable_iff
    (f:=daO w)).mpr ?_
  have hph (p:Nat.Primes) :
      daO w (p,0) = 0 := by
    simpa [daO] using hkl p
  have hmL :
      daN w =
        daO w ∘
          (Prod.map _root_.id (· + 1)) := by
    ext pk
    simp [daN,daO]
  refine (Function.Injective.summable_iff ?_ fun u hu ↦ ?_).mp <|
    hmL ▸ tca hw0 hw hw2
  · exact Function.Injective.prodMap
      (fun ⦃a₁ a₂⦄ h ↦ h) (add_left_injective 1)
  · simp only [Set.range_prodMap,Set.range_id,Set.mem_prod,
      Set.mem_univ,Set.mem_range,Nat.exists_add_one_eq,
      true_and,not_lt,nonpos_iff_eq_zero] at hu
    rw [← hph u.1,← hu]
noncomputable def daQ
    (w:ℕ → ℝ):ℝ :=
  ∑' n:ℕ,daM w n
theorem tcc
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p) :
    0 ≤ daQ w := by
  unfold daQ
  exact tsum_nonneg fun n ↦
    tbU hw0 n
theorem tcd
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2) (hw2:w 2 ≤ 1)
    (s:Finset ℕ) :
    (∑ n ∈ s,daM w n) ≤
      daQ w := by
  exact (tcb hw0 hw hw2).sum_le_tsum
    s (fun n _ ↦ tbU hw0 n)
theorem tce
    {w:ℕ → ℝ} (hw:∀ p,w p ≤ 5 / 2) (X:ℕ) :
    (∑ d ∈ (Icc 1 X).filter Nat.Prime,
      dal w d * ArithmeticFunction.vonMangoldt d) ≤
        (5 / 2) * (log 4 + 4) * X := by
  calc
    (∑ d ∈ (Icc 1 X).filter Nat.Prime,
        dal w d * ArithmeticFunction.vonMangoldt d) ≤
        ∑ d ∈ (Icc 1 X).filter Nat.Prime,
          (5 / 2) * ArithmeticFunction.vonMangoldt d := by
      apply sum_le_sum
      intro d hd
      have hdw:d.Prime:=(mem_filter.mp hd).2
      rw [taP hdw]
      exact mul_le_mul_of_nonneg_right (hw d)
        ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ d ∈ Icc 1 X,
          (5 / 2) * ArithmeticFunction.vonMangoldt d := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro d _ _
      exact mul_nonneg (by norm_num)
        (@ArithmeticFunction.vonMangoldt_nonneg d)
    _ = (5 / 2) * Chebyshev.psi X := by
      rw [← mul_sum]
      congr 1
      simp [Chebyshev.psi,← Icc_succ_left_eq_Ioc]
    _ ≤ (5 / 2) * ((log 4 + 4) * X) := by
      gcongr
      exact Chebyshev.psi_le_const_mul_self (by positivity)
    _ = (5 / 2) * (log 4 + 4) * X := by ring
theorem tcf
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2) (hw2:w 2 ≤ 1)
    (X:ℕ) :
    (∑ d ∈ (Icc 1 X).filter (fun d ↦ ¬d.Prime),
      dal w d * ArithmeticFunction.vonMangoldt d) ≤
        daQ w * X := by
  calc
    (∑ d ∈ (Icc 1 X).filter (fun d ↦ ¬d.Prime),
        dal w d * ArithmeticFunction.vonMangoldt d) ≤
        ∑ d ∈ (Icc 1 X).filter (fun d ↦ ¬d.Prime),
          X * daM w d := by
      apply sum_le_sum
      intro d hd
      have hdj:=(mem_filter.mp hd).1
      have hdt:=(mem_filter.mp hd).2
      have hdv:(0:ℝ) < d := by
        exact_mod_cast (mem_Icc.mp hdj).1
      have hoi :
          dal w d * ArithmeticFunction.vonMangoldt d =
            d * daM w d := by
        rw [daM,if_neg hdt]
        field_simp
      rw [hoi]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (mem_Icc.mp hdj).2)
        (tbU hw0 d)
    _ = X * ∑ d ∈ (Icc 1 X).filter (fun d ↦ ¬d.Prime),
          daM w d := by
      rw [mul_sum]
    _ ≤ X * daQ w := by
      exact mul_le_mul_of_nonneg_left
        (tcd
          hw0 hw hw2 _) (Nat.cast_nonneg X)
    _ = daQ w * X := by ring
noncomputable def daR
    (w:ℕ → ℝ):ℝ :=
  (5 / 2) * (log 4 + 4) + daQ w
theorem tcg
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p) :
    0 ≤ daR w := by
  unfold daR
  positivity [tcc hw0]
theorem tch
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2) (hw2:w 2 ≤ 1)
    (X:ℕ) :
    (∑ d ∈ Icc 1 X,
      dal w d * ArithmeticFunction.vonMangoldt d) ≤
        daR w * X := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 X)
    Nat.Prime (fun d ↦
      dal w d * ArithmeticFunction.vonMangoldt d)]
  calc
    (∑ d ∈ (Icc 1 X).filter Nat.Prime,
        dal w d * ArithmeticFunction.vonMangoldt d) +
      ∑ d ∈ (Icc 1 X).filter (fun d ↦ ¬d.Prime),
        dal w d * ArithmeticFunction.vonMangoldt d ≤
        ((5 / 2) * (log 4 + 4)) * X +
          daQ w * X :=
      add_le_add (tce hw X)
        (tcf hw0 hw hw2 X)
    _ = daR w * X := by
      unfold daR
      ring
end E7.An

-- ResidualMean
namespace E7.An
open Finset Real
noncomputable def daU
    (w:ℕ → ℝ) (Y:ℕ):ℝ :=
  Y.factorial.factorization.prod (fun p e ↦
    ∑ k ∈ range (e + 1),(w p / p) ^ k)
theorem tcu (Y:ℕ) :
    Y.factorial.primeFactors = Nat.primesLE Y := by
  ext p
  rw [Nat.mem_primeFactors,Nat.mem_primesLE]
  constructor
  · rintro ⟨hp,hju,_⟩
    exact ⟨hp.dvd_factorial.mp hju,hp⟩
  · rintro ⟨hpY,hp⟩
    exact ⟨hp,hp.dvd_factorial.mpr hpY,Nat.factorial_ne_zero Y⟩
noncomputable def daV
    (w:ℕ → ℝ) (Y:ℕ):ℝ :=
  ∑ p ∈ (Nat.primesLE Y).erase 2,w p / p
private theorem tcv
    {w:ℕ → ℝ} (hw0:0 ≤ w 2) (hw2:w 2 ≤ 1)
    (e:ℕ) :
    (∑ k ∈ range (e + 1),(w 2 / (2:ℝ)) ^ k) ≤ 2 := by
  have hr0:0 ≤ w 2 / (2:ℝ) := by positivity
  have hr1:w 2 / (2:ℝ) < 1 := by linarith
  calc
    (∑ k ∈ range (e + 1),(w 2 / (2:ℝ)) ^ k)
        ≤ (1 - w 2 / (2:ℝ))⁻¹ :=
      tcr hr0 hr1 (e + 1)
    _ ≤ 2 := by
      have hdm:(1 / 2:ℝ) ≤ 1 - w 2 / 2 := by linarith
      calc
        (1 - w 2 / 2)⁻¹ ≤ (1 / 2:ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) hdm
        _ = 2 := by norm_num
private theorem tcw
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2)
    {p e:ℕ} (hp:p.Prime) (hp2:p ≠ 2) :
    (∑ k ∈ range (e + 1),(w p / p) ^ k) ≤
      exp (w p / p + 38 / (p:ℝ) ^ 2) := by
  have hp3:3 ≤ p := by
    have hiO:=hp.two_le
    omega
  calc
    (∑ k ∈ range (e + 1),(w p / p) ^ k)
        ≤ 1 + w p / p + 38 / (p:ℝ) ^ 2 :=
      tct
        (hw0 p) (hw p) (by exact_mod_cast hp3) (e + 1)
    _ ≤ exp (w p / p + 38 / (p:ℝ) ^ 2) := by
      linarith [add_one_le_exp (w p / p + 38 / (p:ℝ) ^ 2)]
theorem tcx
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2) (hw2:w 2 ≤ 1)
    (Y:ℕ) :
    daU w Y ≤
      2 * exp (daV w Y + 38) := by
  classical
  let s:=(Nat.primesLE Y).erase 2
  have hms:∀ p ∈ s,p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)
  have hmu :
      (∑ p ∈ s,1 / (p:ℝ) ^ 2) ≤ 1 := by
    simpa [one_div] using tco s hms
  have hmp :
      (∏ p ∈ s,exp (w p / p + 38 / (p:ℝ) ^ 2)) ≤
        exp (daV w Y + 38) := by
    rw [← exp_sum]
    apply exp_le_exp.mpr
    have hnp :
        (∑ p ∈ s,(w p / p + 38 / (p:ℝ) ^ 2)) =
          (∑ p ∈ s,w p / p) +
            38 * (∑ p ∈ s,1 / (p:ℝ) ^ 2) := by
      rw [sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro p _
      ring
    rw [hnp]
    change
      (∑ p ∈ s,w p / p) +
          38 * (∑ p ∈ s,1 / (p:ℝ) ^ 2) ≤
        daV w Y + 38
    unfold daV
    change
      (∑ p ∈ s,w p / p) +
          38 * (∑ p ∈ s,1 / (p:ℝ) ^ 2) ≤
        (∑ p ∈ s,w p / p) + 38
    have h38 :
        38 * (∑ p ∈ s,1 / (p:ℝ) ^ 2) ≤ 38 :=
      mul_le_of_le_one_right (by norm_num:(0:ℝ) ≤ 38) hmu
    linarith
  unfold daU
  change
    (∏ p ∈ Y.factorial.primeFactors,
      ∑ k ∈ range (Y.factorial.factorization p + 1),
        (w p / p) ^ k) ≤ _
  rw [tcu]
  by_cases h2:2 ∈ Nat.primesLE Y
  · rw [← mul_prod_erase _ _ h2]
    have hko :
        0 ≤ ∏ p ∈ s,
            ∑ k ∈ range (Y.factorial.factorization p + 1),
              (w p / p) ^ k := by
      apply prod_nonneg
      intro p hp
      exact sum_nonneg fun k _ ↦
        pow_nonneg (div_nonneg (hw0 p) (by positivity)) k
    have hkr :
        (∏ p ∈ s,
            ∑ k ∈ range (Y.factorial.factorization p + 1),
              (w p / p) ^ k) ≤
          ∏ p ∈ s,exp (w p / p + 38 / (p:ℝ) ^ 2) := by
      apply prod_le_prod
      · intro p hp
        exact sum_nonneg fun k _ ↦
          pow_nonneg (div_nonneg (hw0 p) (by positivity)) k
      · intro p hp
        exact tcw hw0 hw
          (hms p hp) (ne_of_mem_erase hp)
    calc
      (∑ k ∈ range (Y.factorial.factorization 2 + 1),
          (w 2 / (2:ℝ)) ^ k) *
          (∏ p ∈ s,
            ∑ k ∈ range (Y.factorial.factorization p + 1),
              (w p / p) ^ k)
          ≤ 2 * (∏ p ∈ s,
              ∑ k ∈ range (Y.factorial.factorization p + 1),
                (w p / p) ^ k) :=
            mul_le_mul_of_nonneg_right
              (tcv (hw0 2) hw2 _) hko
      _ ≤ 2 * (∏ p ∈ s,
              exp (w p / p + 38 / (p:ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hkr (by norm_num)
      _ ≤ 2 * exp (daV w Y + 38) := by
        gcongr
  · have hmo:s = Nat.primesLE Y := by
      simp [s,h2]
    rw [show Nat.primesLE Y = s by exact hmo.symm]
    calc
      (∏ p ∈ s,
          ∑ k ∈ range (Y.factorial.factorization p + 1),
            (w p / p) ^ k)
          ≤ ∏ p ∈ s,
              exp (w p / p + 38 / (p:ℝ) ^ 2) := by
            apply prod_le_prod
            · intro p hp
              exact sum_nonneg fun k _ ↦
                pow_nonneg (div_nonneg (hw0 p) (by positivity)) k
            · intro p hp
              exact tcw hw0 hw
                (hms p hp) (ne_of_mem_erase hp)
      _ ≤ 2 * exp (daV w Y + 38) := by
        have heg :
            0 ≤ exp (daV w Y + 38) :=
          (exp_pos _).le
        exact hmp.trans (by linarith)
noncomputable def daW
    (L X:ℕ) (q:ℝ) (Y:ℕ):ℝ :=
  q * daT (L - 1) (min X Y) +
    daT (min X Y) Y
theorem tcy
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y) :
    daV (dao L X q) Y =
      daW L X q Y := by
  classical
  let T:=min X Y
  let s:=(Nat.primesLE Y).erase 2
  let A:=Nat.primesLE T \ Nat.primesLE (L - 1)
  let B:=Nat.primesLE Y \ Nat.primesLE T
  have hTY:T ≤ Y:=min_le_right _ _
  have hTX:T ≤ X:=min_le_left _ _
  have hLT:L ≤ T:=le_min hLX hLY
  have haG:2 ≤ L - 1 := by omega
  have hal:A ⊆ s := by
    intro p hp
    have hpT:p ∈ Nat.primesLE T:=(mem_sdiff.mp hp).1
    have hjf:=Nat.prime_of_mem_primesLE hpT
    have hpY:p ∈ Nat.primesLE Y :=
      (Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primesLE hpT).trans hTY,hjf⟩)
    have hp2:p ≠ 2 := by
      intro hiV
      subst p
      exact (mem_sdiff.mp hp).2
        (Nat.mem_primesLE.mpr ⟨haG,Nat.prime_two⟩)
    exact mem_erase.mpr ⟨hp2,hpY⟩
  have hap:B ⊆ s := by
    intro p hp
    have hpY:p ∈ Nat.primesLE Y:=(mem_sdiff.mp hp).1
    have hjf:=Nat.prime_of_mem_primesLE hpY
    have hjm:p ∉ Nat.primesLE T:=(mem_sdiff.mp hp).2
    have hjl:T < p := by
      rw [Nat.mem_primesLE] at hjm
      simp only [hjf,and_true,not_le] at hjm
      exact hjm
    have hp2:p ≠ 2 := by
      intro hiV
      subst p
      omega
    exact mem_erase.mpr ⟨hp2,hpY⟩
  have hsA:s.filter (fun p ↦ p ∈ A) = A := by
    ext p
    simp only [mem_filter]
    constructor
    · exact And.right
    · intro hp
      exact ⟨hal hp,hp⟩
  have hsB:s.filter (fun p ↦ p ∈ B) = B := by
    ext p
    simp only [mem_filter]
    constructor
    · exact And.right
    · intro hp
      exact ⟨hap hp,hp⟩
  have hjK (p:ℕ) (hp:p ∈ s) :
      dao L X q p / p =
        (if p ∈ A then q / p else 0) +
          (if p ∈ B then 1 / (p:ℝ) else 0) := by
    have hjp:p ∈ Nat.primesLE Y:=mem_of_mem_erase hp
    have hpY:p ≤ Y:=Nat.le_of_mem_primesLE hjp
    have hjf:=Nat.prime_of_mem_primesLE hjp
    have hiQ:p ≠ 2:=ne_of_mem_erase hp
    have hiP:2 < p := by
      have hiO:=hjf.two_le
      omega
    have hpA:p ∈ A ↔ L ≤ p ∧ p ≤ T := by
      simp only [A,mem_sdiff,Nat.mem_primesLE,hjf,and_true]
      omega
    have hpB:p ∈ B ↔ T < p ∧ p ≤ Y := by
      simp only [B,mem_sdiff,Nat.mem_primesLE,hjf,and_true]
      omega
    simp only [hpA,hpB]
    by_cases hpL:L ≤ p
    · by_cases hpT:p ≤ T
      · have hpX:p ≤ X:=hpT.trans hTX
        simp [dao,hpL,hpX,hpT,
          not_lt_of_ge hpL]
      · have hTp:T < p:=Nat.lt_of_not_ge hpT
        have hXp:X < p := by
          by_contra h
          have hpX:p ≤ X:=Nat.le_of_not_gt h
          exact hpT (le_min hpX hpY)
        simp [dao,hpL,hTp,hpT,hpY,
          Nat.not_le.mpr hXp,not_lt_of_ge hpL]
    · have hja:p < L:=Nat.lt_of_not_ge hpL
      have hpT:p ≤ T:=(Nat.le_of_lt hja).trans hLT
      simp [dao,hiP,hja,hpL,hpT,
        not_lt_of_ge hpT]
  unfold daV daW daT
  change
    (∑ p ∈ s,dao L X q p / p) =
      q * (∑ p ∈ A,1 / (p:ℝ)) +
        ∑ p ∈ B,1 / (p:ℝ)
  calc
    (∑ p ∈ s,dao L X q p / p) =
        ∑ p ∈ s,
          ((if p ∈ A then q / p else 0) +
            (if p ∈ B then 1 / (p:ℝ) else 0)) :=
      sum_congr rfl hjK
    _ = (∑ p ∈ A,q / p) +
        ∑ p ∈ B,1 / (p:ℝ) := by
      rw [sum_add_distrib,Finset.sum_ite,Finset.sum_ite,
        sum_const_zero,sum_const_zero,add_zero,add_zero,hsA,hsB]
    _ = q * (∑ p ∈ A,1 / (p:ℝ)) +
        ∑ p ∈ B,1 / (p:ℝ) := by
      rw [mul_sum]
      congr 1
      · apply sum_congr rfl
        intro p _
        ring
theorem tcz
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hq0:0 ≤ q) (hq1:q ≤ 1) :
    daU (dao L X q) Y ≤
      2 * exp (daW L X q Y + 38) := by
  have hw0 :
      ∀ p,0 ≤ dao L X q p :=
    fun p ↦ tba hq0 p
  have hw :
      ∀ p,dao L X q p ≤ 5 / 2 :=
    fun p ↦ tbb
      (hq1.trans (by norm_num:(1:ℝ) ≤ 5 / 2))
      (by norm_num) p
  have hw2 :
      dao L X q 2 ≤ 1 := by
    rw [tbc (by omega:2 < L)]
  calc
    daU (dao L X q) Y
        ≤ 2 * exp
            (daV (dao L X q) Y + 38) :=
      tcx hw0 hw hw2 Y
    _ = 2 * exp (daW L X q Y + 38) := by
      rw [tcy hL hLX hLY]
theorem tcA
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hY:2 ≤ Y) (hq0:0 ≤ q) (hq1:q ≤ 1) :
    dah (dal (dao L X q)) Y ≤
      2 * ((log 4 + 5) * Y / log Y) *
        exp (daW L X q Y + 38) := by
  have hw0 :
      ∀ p,0 ≤ dao L X q p :=
    fun p ↦ tba hq0 p
  have hw1 :
      ∀ p,dao L X q p ≤ 1 :=
    fun p ↦ tbb hq1 le_rfl p
  have hbR :=
    taT hw0 hw1 hY
  have hkn :=
    tcz
      hL hLX hLY hq0 hq1
  have hgR:0 < log (Y:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hcL:0 ≤ (log 4 + 5) * (Y:ℝ) / log Y := by
    positivity
  unfold daU at hkn
  calc
    dah (dal (dao L X q)) Y
        ≤ ((log 4 + 5) * Y / log Y) *
            Y.factorial.factorization.prod (fun p e ↦
              ∑ k ∈ range (e + 1),
                (dao L X q p / p) ^ k) :=
      hbR
    _ ≤ ((log 4 + 5) * Y / log Y) *
          (2 * exp (daW L X q Y + 38)) :=
      mul_le_mul_of_nonneg_left hkn hcL
    _ = 2 * ((log 4 + 5) * Y / log Y) *
          exp (daW L X q Y + 38) := by ring
theorem tcB
    {L X Y:ℕ} {q:ℝ} :
    dah (dal (dao L X q)) Y =
      ∑ n ∈ Icc 1 Y,
        if OddRough L n then q ^ dam L X n else 0 := by
  unfold dah
  apply sum_congr rfl
  intro n hn
  exact tbf
    (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)
theorem tcC
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hY:2 ≤ Y) (hq0:0 ≤ q) (hq1:q ≤ 1) :
    (∑ n ∈ Icc 1 Y,
        if OddRough L n then q ^ dam L X n else 0) ≤
      2 * ((log 4 + 5) * Y / log Y) *
        exp (daW L X q Y + 38) := by
  rw [← tcB]
  exact tcA
    hL hLX hLY hY hq0 hq1
noncomputable def daX (L X:ℕ):ℝ :=
  log (log X) - log (log L) +
    (log 4 + 3) / log X + (log 4 + 3) / log L
theorem tcD
    {L X:ℕ} (hL:2 ≤ L) (hLX:L ≤ X) :
    daT L X ≤ daX L X := by
  exact tcn hL hLX
theorem tcE
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hq0:0 ≤ q) :
    daW L X q Y ≤
      q * daX (L - 1) (min X Y) +
        daX (min X Y) Y := by
  have haG:2 ≤ L - 1 := by omega
  have hLT:L - 1 ≤ min X Y := by
    omega
  have hTY:min X Y ≤ Y:=min_le_right _ _
  have hT2:2 ≤ min X Y := by omega
  unfold daW
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (tcD haG hLT) hq0)
    (tcD hT2 hTY)
theorem tcF
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hY:2 ≤ Y) (hq0:0 ≤ q) (hq1:q ≤ 1) :
    (∑ n ∈ Icc 1 Y,
        if OddRough L n then q ^ dam L X n else 0) ≤
      2 * ((log 4 + 5) * Y / log Y) *
        exp
          (q * daX (L - 1) (min X Y) +
            daX (min X Y) Y + 38) := by
  have hbR:=tcC
    hL hLX hLY hY hq0 hq1
  have hej :
      daW L X q Y + 38 ≤
        q * daX (L - 1) (min X Y) +
          daX (min X Y) Y + 38 := by
    linarith [tcE hL hLX hLY hq0]
  have hef:=exp_le_exp.mpr hej
  have hgR:0 < log (Y:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hcL :
      0 ≤ 2 * ((log 4 + 5) * (Y:ℝ) / log Y) := by
    positivity
  exact hbR.trans (mul_le_mul_of_nonneg_left hef hcL)
theorem tcG
    {L X Y:ℕ} {q:ℝ} (hYL:Y < L) :
    daV (dao L X q) Y = 0 := by
  classical
  unfold daV
  apply sum_eq_zero
  intro p hp
  have hjp:p ∈ Nat.primesLE Y:=mem_of_mem_erase hp
  have hjf:=Nat.prime_of_mem_primesLE hjp
  have hpY:=Nat.le_of_mem_primesLE hjp
  have hiQ:p ≠ 2:=ne_of_mem_erase hp
  have hiP:2 < p := by
    have hiO:=hjf.two_le
    omega
  rw [tbd hiP
    (hpY.trans_lt hYL)]
  simp
theorem tcH
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hYL:Y < L) (hY:2 ≤ Y)
    (hq0:0 ≤ q) (hq1:q ≤ 1) :
    (∑ n ∈ Icc 1 Y,
        if OddRough L n then q ^ dam L X n else 0) ≤
      2 * ((log 4 + 5) * Y / log Y) * exp 38 := by
  have hw0 :
      ∀ p,0 ≤ dao L X q p :=
    fun p ↦ tba hq0 p
  have hw1 :
      ∀ p,dao L X q p ≤ 1 :=
    fun p ↦ tbb hq1 le_rfl p
  have hoM :
      ∀ p,dao L X q p ≤ 5 / 2 :=
    fun p ↦ (hw1 p).trans (by norm_num)
  have hw2 :
      dao L X q 2 ≤ 1 := by
    rw [tbc (by omega:2 < L)]
  have hbR :=
    taT hw0 hw1 hY
  have hkn :=
    tcx hw0 hoM hw2 Y
  rw [tcG hYL] at hkn
  have hgR:0 < log (Y:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hcL:0 ≤ (log 4 + 5) * (Y:ℝ) / log Y := by
    positivity
  rw [← tcB]
  unfold daU at hkn
  calc
    dah (dal (dao L X q)) Y
        ≤ ((log 4 + 5) * Y / log Y) *
            Y.factorial.factorization.prod (fun p e ↦
              ∑ k ∈ range (e + 1),
                (dao L X q p / p) ^ k) :=
      hbR
    _ ≤ ((log 4 + 5) * Y / log Y) * (2 * exp (0 + 38)) :=
      mul_le_mul_of_nonneg_left hkn hcL
    _ = 2 * ((log 4 + 5) * Y / log Y) * exp 38 := by ring_nf
theorem tcI
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hY:2 ≤ Y)
    (hq0:0 ≤ q) (hq1:q ≤ 1) :
    (∑ n ∈ Icc 1 Y,
        if OddRough L n then q ^ dam L X n else 0) ≤
      if L ≤ Y then
        2 * ((log 4 + 5) * Y / log Y) *
          exp
            (q * daX (L - 1) (min X Y) +
              daX (min X Y) Y + 38)
      else
        2 * ((log 4 + 5) * Y / log Y) * exp 38 := by
  by_cases hLY:L ≤ Y
  · rw [if_pos hLY]
    exact tcF
      hL hLX hLY hY hq0 hq1
  · rw [if_neg hLY]
    exact tcH
      hL (Nat.lt_of_not_ge hLY) hY hq0 hq1
end E7.An

-- WeightedMangoldtUniform
namespace E7.An
open Finset Real
noncomputable def daY (p:ℕ):ℝ :=
  if p = 2 then 1 else 5 / 2
theorem tcJ (p:ℕ) :
    0 ≤ daY p := by
  unfold daY
  split <;> norm_num
theorem tcK (p:ℕ) :
    daY p ≤ 5 / 2 := by
  unfold daY
  split <;> norm_num
@[simp] theorem tcL :
    daY 2 = 1 := by
  simp [daY]
theorem tcM
    {w v:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hwv:∀ p,w p ≤ v p) (n:ℕ) :
    dal w n ≤ dal v n := by
  by_cases hn:n = 0
  · subst n
    simp
  rw [taG hn,taG hn]
  induction n.primeFactorsList with
  | nil => simp
  | cons p l ih =>
      simp only [List.map_cons,List.prod_cons]
      have hoO:0 ≤ (l.map w).prod := by
        apply List.prod_nonneg
        intro x hx
        rcases List.mem_map.mp hx with ⟨r,_hr,rfl⟩
        exact hw0 r
      have hoK:0 ≤ v p:=(hw0 p).trans (hwv p)
      exact mul_le_mul (hwv p) ih hoO hoK
theorem tcN
    {w v:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hwv:∀ p,w p ≤ v p) (n:ℕ) :
    daM w n ≤
      daM v n := by
  unfold daM
  split_ifs
  · exact le_rfl
  · have hΛ0:0 ≤ ArithmeticFunction.vonMangoldt n :=
      ArithmeticFunction.vonMangoldt_nonneg
    have hn0:0 ≤ (n:ℝ):=Nat.cast_nonneg n
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (tcM hw0 hwv n) hΛ0) hn0
theorem tcO
    {w:ℕ → ℝ} (hw:∀ p,w p ≤ 5 / 2)
    (hw2:w 2 ≤ 1) (p:ℕ) :
    w p ≤ daY p := by
  by_cases hp:p = 2
  · subst p
    simpa using hw2
  · simp [daY,hp,hw p]
theorem tcP
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2) (hw2:w 2 ≤ 1) :
    daQ w ≤
      daQ daY := by
  unfold daQ
  exact (tcb hw0 hw hw2).tsum_le_tsum
    (fun n ↦ tcN hw0
      (tcO hw hw2) n)
    (tcb
      tcJ tcK
      (by simp))
noncomputable def daZ:ℝ :=
  daR daY
theorem tcQ :
    0 ≤ daZ := by
  unfold daZ
  exact tcg tcJ
theorem tcR
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2) (hw2:w 2 ≤ 1) :
    daR w ≤ daZ := by
  unfold daZ
  unfold daR
  linarith [tcP hw0 hw hw2]
theorem tcS
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2) (hw2:w 2 ≤ 1)
    (X:ℕ) :
    (∑ d ∈ Icc 1 X,
      dal w d * ArithmeticFunction.vonMangoldt d) ≤
        daZ * X := by
  calc
    (∑ d ∈ Icc 1 X,
        dal w d * ArithmeticFunction.vonMangoldt d) ≤
      daR w * X :=
        tch hw0 hw hw2 X
    _ ≤ daZ * X := by
      exact mul_le_mul_of_nonneg_right
        (tcR hw0 hw hw2)
        (Nat.cast_nonneg X)
theorem tcT
    {w:ℕ → ℝ} (hw0:∀ p,0 ≤ w p)
    (hw:∀ p,w p ≤ 5 / 2) (hw2:w 2 ≤ 1)
    {Y:ℕ} (hY:2 ≤ Y) :
    dah (dal w) Y ≤
      ((daZ + 1) * Y / log Y) *
        Y.factorial.factorization.prod (fun p e ↦
          ∑ k ∈ range (e + 1),((w p) / p) ^ k) := by
  have h:=taE
    (g:=dal w) (C:=daZ)
    (taK hw0)
    (taH w)
    (taJ w).2
    taN
    tcQ
    (tcS hw0 hw hw2)
    hY
  rw [taR] at h
  exact h
end E7.An

-- CutoffMoment
namespace E7.An
open Finset Real
theorem tcU
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hq0:0 ≤ q) (hkA:q ≤ 5 / 2) :
    daU (dao L X q) Y ≤
      2 * exp (daW L X q Y + 38) := by
  have hw0 :
      ∀ p,0 ≤ dao L X q p :=
    fun p ↦ tba hq0 p
  have hw :
      ∀ p,dao L X q p ≤ 5 / 2 :=
    fun p ↦ tbb hkA (by norm_num) p
  have hw2 :
      dao L X q 2 ≤ 1 := by
    rw [tbc (by omega:2 < L)]
  calc
    daU (dao L X q) Y
        ≤ 2 * exp
            (daV (dao L X q) Y + 38) :=
      tcx hw0 hw hw2 Y
    _ = 2 * exp (daW L X q Y + 38) := by
      rw [tcy hL hLX hLY]
theorem tcV
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hY:2 ≤ Y) (hq0:0 ≤ q) (hkA:q ≤ 5 / 2) :
    (∑ n ∈ Icc 1 Y,
        if OddRough L n then q ^ dam L X n else 0) ≤
      2 * ((daZ + 1) * Y / log Y) *
        exp (daW L X q Y + 38) := by
  have hw0 :
      ∀ p,0 ≤ dao L X q p :=
    fun p ↦ tba hq0 p
  have hw :
      ∀ p,dao L X q p ≤ 5 / 2 :=
    fun p ↦ tbb hkA (by norm_num) p
  have hw2 :
      dao L X q 2 ≤ 1 := by
    rw [tbc (by omega:2 < L)]
  have hbR :=
    tcT hw0 hw hw2 hY
  have hkn :=
    tcU
      hL hLX hLY hq0 hkA
  have hgR:0 < log (Y:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hcL :
      0 ≤ (daZ + 1) * (Y:ℝ) / log Y := by
    positivity [tcQ]
  rw [← tcB]
  unfold daU at hkn
  calc
    dah (dal (dao L X q)) Y
        ≤ ((daZ + 1) * Y / log Y) *
            Y.factorial.factorization.prod (fun p e ↦
              ∑ k ∈ range (e + 1),
                (dao L X q p / p) ^ k) :=
      hbR
    _ ≤ ((daZ + 1) * Y / log Y) *
          (2 * exp (daW L X q Y + 38)) :=
      mul_le_mul_of_nonneg_left hkn hcL
    _ = 2 * ((daZ + 1) * Y / log Y) *
          exp (daW L X q Y + 38) := by ring
theorem tcW
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hY:2 ≤ Y) (hq0:0 ≤ q) (hkA:q ≤ 5 / 2) :
    (∑ n ∈ Icc 1 Y,
        if OddRough L n then q ^ dam L X n else 0) ≤
      2 * ((daZ + 1) * Y / log Y) *
        exp
          (q * daX (L - 1) (min X Y) +
            daX (min X Y) Y + 38) := by
  have hbR :=
    tcV hL hLX hLY hY hq0 hkA
  have hej :
      daW L X q Y + 38 ≤
        q * daX (L - 1) (min X Y) +
          daX (min X Y) Y + 38 := by
    linarith [tcE hL hLX hLY hq0]
  have hef:=exp_le_exp.mpr hej
  have hgR:0 < log (Y:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hcL :
      0 ≤ 2 *
        ((daZ + 1) * (Y:ℝ) / log Y) := by
    positivity [tcQ]
  exact hbR.trans (mul_le_mul_of_nonneg_left hef hcL)
theorem tcX
    {L n:ℕ} (hn:Rough L n) :
    OddRough L n := by
  intro p hjf hp2 hpL
  exact hn p hjf hpL
theorem tcY
    {L X Y:ℕ} {q:ℝ} (hq0:0 ≤ q) :
    (∑ n ∈ Icc 1 Y,
        if Rough L n then q ^ dam L X n else 0) ≤
      ∑ n ∈ Icc 1 Y,
        if OddRough L n then q ^ dam L X n else 0 := by
  apply sum_le_sum
  intro n hn
  by_cases hr:Rough L n
  · rw [if_pos hr,if_pos (tcX hr)]
  · rw [if_neg hr]
    positivity
theorem tcZ
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hY:2 ≤ Y) (hq0:0 ≤ q) (hkA:q ≤ 5 / 2) :
    (∑ n ∈ Icc 1 Y,
        if Rough L n then q ^ dam L X n else 0) ≤
      2 * ((daZ + 1) * Y / log Y) *
        exp
          (q * daX (L - 1) (min X Y) +
            daX (min X Y) Y + 38) :=
  (tcY hq0).trans
    (tcW
      hL hLX hLY hY hq0 hkA)
noncomputable def dba (Y:ℕ):ℝ :=
  ∑ p ∈ (Nat.primesLE Y).erase 2,1 / (p:ℝ)
noncomputable def dbb
    (L X:ℕ) (q:ℝ) (Y:ℕ):ℝ :=
  dba Y +
    (q - 1) * daT (L - 1) (min X Y)
theorem tda
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y) :
    daV (dan L X q) Y =
      dbb L X q Y := by
  classical
  let T:=min X Y
  let s:=(Nat.primesLE Y).erase 2
  let A:=Nat.primesLE T \ Nat.primesLE (L - 1)
  have hTY:T ≤ Y:=min_le_right _ _
  have hTX:T ≤ X:=min_le_left _ _
  have hLT:L ≤ T:=le_min hLX hLY
  have haG:2 ≤ L - 1 := by omega
  have hal:A ⊆ s := by
    intro p hp
    have hpT:p ∈ Nat.primesLE T:=(mem_sdiff.mp hp).1
    have hjf:=Nat.prime_of_mem_primesLE hpT
    have hpY:p ∈ Nat.primesLE Y :=
      Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primesLE hpT).trans hTY,hjf⟩
    have hp2:p ≠ 2 := by
      intro hiV
      subst p
      exact (mem_sdiff.mp hp).2
        (Nat.mem_primesLE.mpr ⟨haG,Nat.prime_two⟩)
    exact mem_erase.mpr ⟨hp2,hpY⟩
  have hsA:s.filter (fun p ↦ p ∈ A) = A := by
    ext p
    simp only [mem_filter]
    constructor
    · exact And.right
    · intro hp
      exact ⟨hal hp,hp⟩
  have hjK (p:ℕ) (hp:p ∈ s) :
      dan L X q p / p =
        1 / (p:ℝ) +
          (if p ∈ A then (q - 1) / p else 0) := by
    have hjp:p ∈ Nat.primesLE Y:=mem_of_mem_erase hp
    have hpY:p ≤ Y:=Nat.le_of_mem_primesLE hjp
    have hjf:=Nat.prime_of_mem_primesLE hjp
    have hpA:p ∈ A ↔ L ≤ p ∧ p ≤ T := by
      simp only [A,mem_sdiff,Nat.mem_primesLE,hjf,and_true]
      omega
    simp only [hpA]
    by_cases hpL:L ≤ p
    · by_cases hpT:p ≤ T
      · have hpX:p ≤ X:=hpT.trans hTX
        simp [dan,hpL,hpX,hpT]
        ring
      · have hTp:T < p:=Nat.lt_of_not_ge hpT
        have hXp:X < p := by
          by_contra h
          have hpX:p ≤ X:=Nat.le_of_not_gt h
          exact hpT (le_min hpX hpY)
        simp [dan,hpL,hpT,Nat.not_le.mpr hXp]
    · have hja:p < L:=Nat.lt_of_not_ge hpL
      have hpT:p ≤ T:=(Nat.le_of_lt hja).trans hLT
      simp [dan,hpL,hpT]
  unfold daV dbb
  change
    (∑ p ∈ s,dan L X q p / p) =
      dba Y +
        (q - 1) * (∑ p ∈ A,1 / (p:ℝ))
  unfold dba
  change
    (∑ p ∈ s,dan L X q p / p) =
      (∑ p ∈ s,1 / (p:ℝ)) +
        (q - 1) * (∑ p ∈ A,1 / (p:ℝ))
  calc
    (∑ p ∈ s,dan L X q p / p) =
        ∑ p ∈ s,
          (1 / (p:ℝ) +
            (if p ∈ A then (q - 1) / p else 0)) :=
      sum_congr rfl hjK
    _ = (∑ p ∈ s,1 / (p:ℝ)) +
        ∑ p ∈ A,(q - 1) / p := by
      rw [sum_add_distrib,Finset.sum_ite,sum_const_zero,
        add_zero,hsA]
    _ = (∑ p ∈ s,1 / (p:ℝ)) +
        (q - 1) * (∑ p ∈ A,1 / (p:ℝ)) := by
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro p _
      ring
theorem tdb
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hq0:0 ≤ q) (hkA:q ≤ 5 / 2) :
    daU (dan L X q) Y ≤
      2 * exp (dbb L X q Y + 38) := by
  have hw0:∀ p,0 ≤ dan L X q p := by
    intro p
    simp only [dan]
    split_ifs <;> positivity
  have hw:∀ p,dan L X q p ≤ 5 / 2 := by
    intro p
    simp only [dan]
    split_ifs <;> linarith
  have hw2:dan L X q 2 ≤ 1 := by
    simp [dan,show ¬L ≤ 2 by omega]
  calc
    daU (dan L X q) Y
        ≤ 2 * exp
            (daV (dan L X q) Y + 38) :=
      tcx hw0 hw hw2 Y
    _ = 2 * exp (dbb L X q Y + 38) := by
      rw [tda hL hLX hLY]
theorem tdc
    {L X Y:ℕ} {q:ℝ} :
    dah (dal (dan L X q)) Y =
      ∑ n ∈ Icc 1 Y,q ^ dam L X n := by
  unfold dah
  apply sum_congr rfl
  intro n hn
  exact taZ
    (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hn).1)
theorem tdd
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hY:2 ≤ Y) (hq0:0 ≤ q) (hkA:q ≤ 5 / 2) :
    (∑ n ∈ Icc 1 Y,q ^ dam L X n) ≤
      2 * ((daZ + 1) * Y / log Y) *
        exp (dbb L X q Y + 38) := by
  have hw0:∀ p,0 ≤ dan L X q p := by
    intro p
    simp only [dan]
    split_ifs <;> positivity
  have hw:∀ p,dan L X q p ≤ 5 / 2 := by
    intro p
    simp only [dan]
    split_ifs <;> linarith
  have hw2:dan L X q 2 ≤ 1 := by
    simp [dan,show ¬L ≤ 2 by omega]
  have hbR :=
    tcT hw0 hw hw2 hY
  have hkn :=
    tdb
      hL hLX hLY hq0 hkA
  have hgR:0 < log (Y:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hcL :
      0 ≤ (daZ + 1) * (Y:ℝ) / log Y := by
    positivity [tcQ]
  rw [← tdc]
  unfold daU at hkn
  calc
    dah (dal (dan L X q)) Y
        ≤ ((daZ + 1) * Y / log Y) *
            Y.factorial.factorization.prod (fun p e ↦
              ∑ k ∈ range (e + 1),
                (dan L X q p / p) ^ k) :=
      hbR
    _ ≤ ((daZ + 1) * Y / log Y) *
          (2 * exp (dbb L X q Y + 38)) :=
      mul_le_mul_of_nonneg_left hkn hcL
    _ = 2 * ((daZ + 1) * Y / log Y) *
          exp (dbb L X q Y + 38) := by ring
noncomputable def dbc (Y:ℕ):ℝ :=
  log (log Y) +
    Mertens.Weight.M (f:=Mertens.Weight.prime) +
    (log 4 + 3) / log Y
theorem tde
    {Y:ℕ} (hY:2 ≤ Y) :
    daS Y ≤ dbc Y :=
  tcj hY
theorem tdf (Y:ℕ) :
    dba Y ≤ daS Y := by
  unfold dba daS
  apply sum_le_sum_of_subset_of_nonneg (erase_subset 2 (Nat.primesLE Y))
  intro p hpY hiW
  positivity
theorem tdg
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hY:2 ≤ Y) (hq1:1 ≤ q) :
    dbb L X q Y ≤
      dbc Y +
        (q - 1) * daX (L - 1) (min X Y) := by
  have haG:2 ≤ L - 1 := by omega
  have hLT:L - 1 ≤ min X Y := by omega
  unfold dbb
  exact add_le_add
    ((tdf Y).trans
      (tde hY))
    (mul_le_mul_of_nonneg_left
      (tcD haG hLT)
      (sub_nonneg.mpr hq1))
theorem tdh
    {L X Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hY:2 ≤ Y) (hq1:1 ≤ q) (hkA:q ≤ 5 / 2) :
    (∑ n ∈ Icc 1 Y,q ^ dam L X n) ≤
      2 * ((daZ + 1) * Y / log Y) *
        exp
          (dbc Y +
            (q - 1) * daX (L - 1) (min X Y) + 38) := by
  have hq0:0 ≤ q:=le_trans (by norm_num) hq1
  have hbR :=
    tdd
      hL hLX hLY hY hq0 hkA
  have hej :
      dbb L X q Y + 38 ≤
        dbc Y +
          (q - 1) * daX (L - 1) (min X Y) + 38 := by
    linarith [tdg
      hL hLX hLY hY hq1]
  have hef:=exp_le_exp.mpr hej
  have hgR:0 < log (Y:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hcL :
      0 ≤ 2 *
        ((daZ + 1) * (Y:ℝ) / log Y) := by
    positivity [tcQ]
  exact hbR.trans (mul_le_mul_of_nonneg_left hef hcL)
theorem tdi
    {L X Y:ℕ} {z:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hY:2 ≤ Y) (hz1:1 ≤ z) (hpg:z ≤ 5 / 2) :
    (∑ n ∈ Icc 1 Y,z ^ dam L X n) ≤
      2 * ((daZ + 1) * Y / log Y) *
        exp
          (dbc Y +
            (z - 1) * daX (L - 1) (min X Y) + 38) :=
  tdh
    hL hLX hLY hY hz1 hpg
theorem tdj
    {L X Y:ℕ} {z:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hY:2 ≤ Y) (hz1:1 ≤ z) (hpg:z ≤ 5 / 2) :
    (∑ n ∈ Icc 1 Y,
        if Rough L n then z ^ dam L X n else 0) ≤
      2 * ((daZ + 1) * Y / log Y) *
        exp
          (z * daX (L - 1) (min X Y) +
            daX (min X Y) Y + 38) :=
  tcZ
    hL hLX hLY hY (le_trans (by norm_num) hz1) hpg
end E7.An

-- CenteredTail
namespace E7.An
open Finset Real
theorem tdk
    {s:Finset ℕ} {f:ℕ → ℕ} {B z:ℝ}
    (hz:1 ≤ z) :
    (((s.filter fun n ↦ B < (f n:ℝ)).card:ℕ):ℝ) * z ^ B ≤
      ∑ n ∈ s,z ^ f n := by
  let t:=s.filter fun n ↦ B < (f n:ℝ)
  have hoi (n:ℕ) (hn:n ∈ t) :
      z ^ B ≤ z ^ f n := by
    have hnB:B ≤ (f n:ℝ) :=
      (mem_filter.mp hn).2.le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hz hnB
  calc
    (((t.card:ℕ):ℝ) * z ^ B)
        = ∑ n ∈ t,z ^ B := by simp
    _ ≤ ∑ n ∈ t,z ^ f n :=
      sum_le_sum fun n hn ↦ hoi n hn
    _ ≤ ∑ n ∈ s,z ^ f n := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro n hnS hnT
      positivity
theorem tdl
    {s:Finset ℕ} {f:ℕ → ℕ} {B z:ℝ}
    (hz:1 ≤ z) :
    (((s.filter fun n ↦ B < (f n:ℝ)).card:ℕ):ℝ) ≤
      (∑ n ∈ s,z ^ f n) / z ^ B := by
  have hpl:0 < z:=zero_lt_one.trans_le hz
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hpl B)).2
    (tdk hz)
noncomputable def dbd (L X:ℕ):ℝ :=
  log (log X / log L)
theorem tdm
    {L X:ℕ} (hL:3 ≤ L) (hLX:L ≤ X) :
    0 ≤ dbd L X := by
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hgD:log (L:ℝ) ≤ log (X:ℝ) := by
    exact log_le_log (by positivity) (by exact_mod_cast hLX)
  unfold dbd
  exact log_nonneg ((le_div_iff₀ hgz).2 (by simpa using hgD))
theorem tdn
    {L X X':ℕ} (hL:3 ≤ L)
    (hLX:L ≤ X) (hbi:X ≤ X') :
    dbd L X ≤ dbd L X' := by
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hgO:0 < log (X:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < X by omega))
  have hgD:log (X:ℝ) ≤ log (X':ℝ) :=
    log_le_log (by exact_mod_cast (show 0 < X by omega))
      (by exact_mod_cast hbi)
  have hlv :
      log (X:ℝ) / log L ≤ log (X':ℝ) / log L :=
    div_le_div_of_nonneg_right hgD hgz.le
  unfold dbd
  exact log_le_log (div_pos hgO hgz) hlv
private theorem tdo
    {α:Type*} (l:List α) (P Q:α → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ:∀ a ∈ l,(P a ↔ Q a)) :
    l.filter P = l.filter Q := by
  induction l with
  | nil => simp
  | cons p l ih =>
      have ih':l.filter P = l.filter Q :=
        ih (fun a ha ↦ hPQ a (by simp [ha]))
      have hpq:=hPQ p (by simp)
      by_cases hp:P p
      · have hq:Q p:=hpq.mp hp
        simp [hp,hq,ih']
      · have hq:¬Q p:=fun h ↦ hp (hpq.mpr h)
        simp [hp,hq,ih']
private theorem tdp
    (l:List ℕ) (n L X X':ℕ)
    (hl:∀ p ∈ l,p ≤ n) (hnX:n ≤ X) (hie:n ≤ X') :
    (l.filter fun p ↦ L ≤ p ∧ p ≤ X).length =
      (l.filter fun p ↦ L ≤ p ∧ p ≤ X').length := by
  congr 1
  apply tdo
  intro p hp
  have hpN:p ≤ n:=hl p hp
  have hpX:p ≤ X:=hpN.trans hnX
  have hjo:p ≤ X':=hpN.trans hie
  simp [hpX,hjo]
theorem tdq
    (L n:ℕ) {X X':ℕ} (hnX:n ≤ X) (hie:n ≤ X') :
    dam L X n =
      dam L X' n := by
  unfold dam
  exact tdp
    n.primeFactorsList n L X X'
    (fun p hp ↦ Nat.le_of_mem_primeFactorsList hp) hnX hie
noncomputable def dbe
    (L Y j:ℕ):Finset ℕ :=
  (Icc L Y).filter fun X ↦ dbd L X ≤ j
noncomputable def dbf
    (L Y j:ℕ):ℕ :=
  if h:(dbe L Y j).Nonempty then
    (dbe L Y j).max' h
  else L
theorem tdr
    {L Y j:ℕ} (hL:3 ≤ L) (hLY:L ≤ Y) :
    (dbe L Y j).Nonempty := by
  refine ⟨L,?_⟩
  have hgC:log (L:ℝ) ≠ 0 :=
    ne_of_gt (log_pos (by exact_mod_cast (show 1 < L by omega)))
  unfold dbe
  rw [mem_filter,mem_Icc]
  refine ⟨⟨le_rfl,hLY⟩,?_⟩
  unfold dbd
  rw [div_self hgC,log_one]
  positivity
theorem tds
    {L Y j:ℕ} (hL:3 ≤ L) (hLY:L ≤ Y) :
    dbf L Y j ∈ dbe L Y j := by
  unfold dbf
  rw [dif_pos (tdr hL hLY)]
  exact max'_mem _ _
theorem tdt
    {L Y j:ℕ} (hL:3 ≤ L) (hLY:L ≤ Y) :
    L ≤ dbf L Y j ∧ dbf L Y j ≤ Y := by
  have hhF:=tds (j:=j) hL hLY
  exact (mem_Icc.mp (mem_filter.mp hhF).1)
theorem tdu
    {L Y j:ℕ} (hL:3 ≤ L) (hLY:L ≤ Y) :
    dbd L (dbf L Y j) ≤ j := by
  exact (mem_filter.mp (tds (j:=j) hL hLY)).2
theorem tdv
    {L Y X j:ℕ} (hL:3 ≤ L) (hLY:L ≤ Y)
    (hX:X ∈ Icc L Y) (hmz:dbd L X ≤ j) :
    X ≤ dbf L Y j := by
  have hhF:X ∈ dbe L Y j :=
    mem_filter.mpr ⟨hX,hmz⟩
  unfold dbf
  rw [dif_pos (tdr hL hLY)]
  exact le_max' _ _ hhF
noncomputable def dBg0 (L Y:ℕ):ℕ :=
  ⌈dbd L Y⌉₊
noncomputable def dbh (L Y:ℕ):Finset ℕ :=
  range (dBg0 L Y + 1)
noncomputable def dbi
    (A K:ℝ) (j:ℕ):ℝ :=
  A * (j - 1:ℕ) + K
theorem tdw
    {L Y n:ℕ} {A K:ℝ}
    (hL:3 ≤ L) (hLY:L ≤ Y) (hn:n ∈ Icc 1 Y)
    (hA:0 ≤ A) (hlJ:¬daw L A K n) :
    ∃ X ∈ Icc L Y,
      A * dbd L X + K <
        (dam L X n:ℝ) := by
  rcases tbs.mp hlJ with ⟨x,hLx,hx⟩
  by_cases hxY:x ≤ Y
  · exact ⟨x,mem_Icc.mpr ⟨hLx,hxY⟩,by
      simpa [dbd] using hx⟩
  · have hYx:Y ≤ x:=Nat.le_of_lt (Nat.lt_of_not_ge hxY)
    have hnY:n ≤ Y:=(mem_Icc.mp hn).2
    have hcZ :
        dam L Y n =
          dam L x n :=
      tdq L n hnY (hnY.trans hYx)
    have hmz :
        dbd L Y ≤ dbd L x :=
      tdn hL hLY hYx
    refine ⟨Y,mem_Icc.mpr ⟨hLY,le_rfl⟩,?_⟩
    have hoq :
        A * dbd L Y + K ≤
          A * dbd L x + K := by
      linarith [mul_le_mul_of_nonneg_left hmz hA]
    rw [hcZ]
    exact hoq.trans_lt (by
      simpa [dbd] using hx)
theorem tdx
    {L Y n:ℕ} {A K:ℝ}
    (hL:3 ≤ L) (hLY:L ≤ Y) (hn:n ∈ Icc 1 Y)
    (hA:0 ≤ A) (hlJ:¬daw L A K n) :
    ∃ j ∈ dbh L Y,
      dbi A K j <
        (dam L (dbf L Y j) n:ℝ) := by
  rcases tdw hL hLY hn hA hlJ with
    ⟨x,hoW,hoV⟩
  let t:=dbd L x
  let j:ℕ:=⌈t⌉₊
  have ht0:0 ≤ t :=
    tdm hL (mem_Icc.mp hoW).1
  have htY:t ≤ dbd L Y :=
    tdn hL (mem_Icc.mp hoW).1 (mem_Icc.mp hoW).2
  have hfz:j ≤ dBg0 L Y := by
    unfold j dBg0
    exact Nat.ceil_mono htY
  have hfB:j ∈ dbh L Y := by
    rw [dbh,mem_range]
    omega
  have htj:t ≤ (j:ℝ) := by
    unfold j
    exact Nat.le_ceil t
  have hoU :
      x ≤ dbf L Y j :=
    tdv hL hLY hoW htj
  have hda :
      dam L x n ≤
        dam L (dbf L Y j) n :=
    taW L n hoU
  have hfA:((j - 1:ℕ):ℝ) ≤ t := by
    by_cases hj0:j = 0
    · rw [hj0]
      norm_num
      exact ht0
    · have hfv:⌈t⌉₊ = j := by rfl
      have hcF:=(Nat.ceil_eq_iff hj0).mp hfv
      exact hcF.1.le
  refine ⟨j,hfB,?_⟩
  unfold dbi
  have hoq :
      A * (j - 1:ℕ) + K ≤ A * t + K :=
    by linarith [mul_le_mul_of_nonneg_left hfA hA]
  have hdb :
      (dam L x n:ℝ) ≤
        dam L (dbf L Y j) n := by
    exact_mod_cast hda
  exact (hoq.trans_lt hoV).trans_le hdb
noncomputable def dbj
    (L Y:ℕ) (A K:ℝ) (j:ℕ):Finset ℕ :=
  (Icc 1 Y).filter fun n ↦
    dbi A K j <
      (dam L (dbf L Y j) n:ℝ)
noncomputable def dbk
    (L Y:ℕ) (A K:ℝ) (j:ℕ):Finset ℕ :=
  (Icc 1 Y).filter fun n ↦
    Rough L n ∧ dbi A K j <
      (dam L (dbf L Y j) n:ℝ)
noncomputable def dbl
    (L Y:ℕ) (A K:ℝ):Finset ℕ :=
  (dbh L Y).biUnion
    (dbj L Y A K)
noncomputable def dbm
    (L Y:ℕ) (A K:ℝ):Finset ℕ :=
  (dbh L Y).biUnion
    (dbk L Y A K)
theorem tdy
    {L Y:ℕ} {A K:ℝ}
    (hL:3 ≤ L) (hLY:L ≤ Y) (hA:0 ≤ A) :
    (Icc 1 Y).filter (fun n ↦ ¬daw L A K n) ⊆
      dbl L Y A K := by
  intro n hn
  have hia:=(mem_filter.mp hn).1
  have hiC:=(mem_filter.mp hn).2
  rcases tdx hL hLY hia hA hiC with
    ⟨j,hj,hfw⟩
  unfold dbl
  rw [mem_biUnion]
  exact ⟨j,hj,mem_filter.mpr ⟨hia,hfw⟩⟩
theorem tdz
    {L Y:ℕ} {A K:ℝ}
    (hL:3 ≤ L) (hLY:L ≤ Y) (hA:0 ≤ A) :
    (Icc 1 Y).filter
        (fun n ↦ Rough L n ∧ ¬daw L A K n) ⊆
      dbm L Y A K := by
  intro n hn
  have hia:=(mem_filter.mp hn).1
  have hiD:=(mem_filter.mp hn).2.1
  have hiC:=(mem_filter.mp hn).2.2
  rcases tdx hL hLY hia hA hiC with
    ⟨j,hj,hfw⟩
  unfold dbm
  rw [mem_biUnion]
  exact ⟨j,hj,mem_filter.mpr ⟨hia,hiD,hfw⟩⟩
theorem tdA
    (L Y:ℕ) (A K:ℝ) :
    (dbl L Y A K).card ≤
      ∑ j ∈ dbh L Y,
        (dbj L Y A K j).card := by
  unfold dbl
  exact card_biUnion_le
theorem tdB
    (L Y:ℕ) (A K:ℝ) :
    (dbm L Y A K).card ≤
      ∑ j ∈ dbh L Y,
        (dbk L Y A K j).card := by
  unfold dbm
  exact card_biUnion_le
end E7.An

-- CenteredTailBounds
namespace E7.An
open Finset Real
noncomputable def dbn:ℝ :=
  (log 4 + 3) / log 2
noncomputable def dbo:ℝ :=
  log 2 + 2 * dbn
theorem tdC
    {N:ℕ} (hN:2 ≤ N) :
    (log 4 + 3) / log N ≤ dbn := by
  have hgr:0 < log (2:ℝ):=log_pos (by norm_num)
  have hgD:log (2:ℝ) ≤ log (N:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast hN)
  have hfj :
      1 / log (N:ℝ) ≤ 1 / log (2:ℝ) :=
    one_div_le_one_div_of_le hgr hgD
  unfold dbn
  simpa [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hfj (by positivity:0 ≤ log 4 + 3)
theorem tdD
    {L:ℕ} (hL:3 ≤ L) :
    log (log (L:ℝ)) -
      log (log ((L - 1:ℕ):ℝ)) ≤ log 2 := by
  have haG:2 ≤ L - 1 := by omega
  have hgB:0 < log ((L - 1:ℕ):ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L - 1 by omega))
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hif:L ≤ 2 * (L - 1) := by omega
  have hgF :
      log (L:ℝ) ≤ log ((2 * (L - 1):ℕ):ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast hif)
  have hhX :
      log ((2 * (L - 1):ℕ):ℝ) =
        log 2 + log ((L - 1:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact log_mul (by norm_num:(2:ℝ) ≠ 0)
      (by positivity:((L - 1:ℕ):ℝ) ≠ 0)
  have hgu :
      log (2:ℝ) ≤ log ((L - 1:ℕ):ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast haG)
  have hgH :
      log (L:ℝ) / log ((L - 1:ℕ):ℝ) ≤ 2 := by
    rw [div_le_iff₀ hgB]
    rw [hhX] at hgF
    linarith
  have hlA :
      0 < log (L:ℝ) / log ((L - 1:ℕ):ℝ) :=
    div_pos hgz hgB
  have hgI :
      log (log (L:ℝ) / log ((L - 1:ℕ):ℝ)) ≤ log 2 :=
    log_le_log hlA hgH
  rw [log_div hgz.ne' hgB.ne'] at hgI
  exact hgI
theorem tdE
    {L T:ℕ} (hL:3 ≤ L) (hLT:L ≤ T) :
    daX (L - 1) T ≤
      dbd L T + dbo := by
  have haG:2 ≤ L - 1 := by omega
  have hT2:2 ≤ T := by omega
  have hgL:0 < log (T:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < T by omega))
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hht:=tdD hL
  have hdO:=tdC hT2
  have hdL:=tdC haG
  unfold daX dbd dbo
  rw [log_div hgL.ne' hgz.ne']
  linarith
theorem tdF
    {P Q:ℕ} (hP:2 ≤ P) (hPQ:P ≤ Q) :
    daX P Q ≤
      log (log Q) - log (log P) +
        2 * dbn := by
  have hQ:2 ≤ Q:=hP.trans hPQ
  have hdM:=tdC hP
  have hdN:=tdC hQ
  unfold daX
  linarith
theorem tdG
    {Y:ℕ} (hY:2 ≤ Y) :
    dbc Y ≤
      log (log Y) +
        Mertens.Weight.M (f:=Mertens.Weight.prime) +
        dbn := by
  have hdK:=tdC hY
  unfold dbc
  linarith
noncomputable def dbp (z:ℝ):ℝ :=
  2 * (daZ + 1) *
    exp
      (Mertens.Weight.M (f:=Mertens.Weight.prime) +
        dbn +
        (z - 1) * dbo + 38)
noncomputable def dbq (z:ℝ):ℝ :=
  (2 * (daZ + 1) /
      mertensLowerConstant) *
    exp
      (z * dbo +
        2 * dbn + 38)
theorem tdH (z:ℝ) :
    0 ≤ dbp z := by
  unfold dbp
  positivity [tcQ]
theorem tdI (z:ℝ) :
    0 ≤ dbq z := by
  unfold dbq
  positivity [tcQ,
    mertensLowerConstant_pos]
theorem tdJ
    {L X Y:ℕ} {z:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hXY:X ≤ Y)
    (hY:2 ≤ Y) (hz1:1 ≤ z) (hpg:z ≤ 5 / 2) :
    (∑ n ∈ Icc 1 Y,z ^ dam L X n) ≤
      dbp z * Y *
        exp ((z - 1) * dbd L X) := by
  have hLY:L ≤ Y:=hLX.trans hXY
  have hbR :=
    tdi
      hL hLX hLY hY hz1 hpg
  have hnp:=tdG hY
  have hnP :=
    tdE hL hLX
  have hpp:0 ≤ z - 1:=sub_nonneg.mpr hz1
  have hej :
      dbc Y +
          (z - 1) * daX (L - 1) X + 38 ≤
        log (log Y) +
          (Mertens.Weight.M (f:=Mertens.Weight.prime) +
            dbn +
            (z - 1) * dbo + 38) +
          (z - 1) * dbd L X := by
    have hoa :=
      mul_le_mul_of_nonneg_left hnP hpp
    linarith
  have hef:=exp_le_exp.mpr hej
  have hgR:0 < log (Y:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hey :
      0 ≤ 2 *
        ((daZ + 1) * (Y:ℝ) / log Y) := by
    positivity [tcQ]
  have hbS :
      (∑ n ∈ Icc 1 Y,z ^ dam L X n) ≤
        2 * ((daZ + 1) * Y / log Y) *
          exp
            (dbc Y +
              (z - 1) * daX (L - 1) X + 38) := by
    simpa [min_eq_left hXY] using hbR
  calc
    (∑ n ∈ Icc 1 Y,z ^ dam L X n)
        ≤ 2 * ((daZ + 1) * Y / log Y) *
          exp
            (dbc Y +
              (z - 1) * daX (L - 1) X + 38) :=
      hbS
    _ ≤ 2 * ((daZ + 1) * Y / log Y) *
          exp
            (log (log Y) +
              (Mertens.Weight.M (f:=Mertens.Weight.prime) +
                dbn +
                (z - 1) * dbo + 38) +
              (z - 1) * dbd L X) :=
      mul_le_mul_of_nonneg_left hef hey
    _ = dbp z * Y *
          exp ((z - 1) * dbd L X) := by
      unfold dbp
      rw [show
          log (log (Y:ℝ)) +
              (Mertens.Weight.M (f:=Mertens.Weight.prime) +
                dbn +
                (z - 1) * dbo + 38) +
              (z - 1) * dbd L X =
            log (log (Y:ℝ)) +
              ((Mertens.Weight.M (f:=Mertens.Weight.prime) +
                dbn +
                (z - 1) * dbo + 38) +
              (z - 1) * dbd L X) by ring,
        exp_add,exp_log hgR,
        exp_add]
      field_simp [hgR.ne']
theorem tdK
    {L X Y:ℕ} {z:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hXY:X ≤ Y)
    (hY:2 ≤ Y) (hz1:1 ≤ z) (hpg:z ≤ 5 / 2) :
    (∑ n ∈ Icc 1 Y,
        if Rough L n then
          z ^ dam L X n else 0) ≤
      dbq z * Y *
        (((das L).totient:ℕ):ℝ) /
          das L *
        exp ((z - 1) * dbd L X) := by
  have hLY:L ≤ Y:=hLX.trans hXY
  have hbR :=
    tdj
      hL hLX hLY hY hz1 hpg
  have hnR :=
    tdE hL hLX
  have hnZ :=
    tdF
      (show 2 ≤ X by omega) hXY
  have hz0:0 ≤ z:=le_trans (by norm_num) hz1
  have hpp:0 ≤ z - 1:=sub_nonneg.mpr hz1
  have hgO:0 < log (X:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < X by omega))
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hej :
      z * daX (L - 1) X +
          daX X Y + 38 ≤
        log (log Y) - log (log L) +
          (z - 1) * dbd L X +
          (z * dbo +
            2 * dbn + 38) := by
    have hnV:=mul_le_mul_of_nonneg_left hnR hz0
    unfold dbd at *
    rw [log_div hgO.ne' hgz.ne'] at hnV ⊢
    linarith
  have hef:=exp_le_exp.mpr hej
  have hgR:0 < log (Y:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hey :
      0 ≤ 2 *
        ((daZ + 1) * (Y:ℝ) / log Y) := by
    positivity [tcQ]
  have hbS :
      (∑ n ∈ Icc 1 Y,
          if Rough L n then
            z ^ dam L X n else 0) ≤
        2 * ((daZ + 1) * Y / log Y) *
          exp
            (z * daX (L - 1) X +
              daX X Y + 38) := by
    simpa [min_eq_left hXY] using hbR
  let rawC:ℝ :=
    2 * (daZ + 1) *
      exp
        (z * dbo +
          2 * dbn + 38)
  have hlF:0 ≤ rawC := by
    dsimp [rawC]
    positivity [tcQ]
  have hlE :
      (∑ n ∈ Icc 1 Y,
          if Rough L n then
            z ^ dam L X n else 0) ≤
        rawC * ((Y:ℝ) / log L) *
          exp ((z - 1) * dbd L X) := by
    calc
      _ ≤ 2 * ((daZ + 1) * Y / log Y) *
            exp
              (z * daX (L - 1) X +
                daX X Y + 38) :=
        hbS
      _ ≤ 2 * ((daZ + 1) * Y / log Y) *
            exp
              (log (log Y) - log (log L) +
                (z - 1) * dbd L X +
                (z * dbo +
                  2 * dbn + 38)) :=
        mul_le_mul_of_nonneg_left hef hey
      _ = rawC * ((Y:ℝ) / log L) *
            exp ((z - 1) * dbd L X) := by
        dsimp [rawC]
        rw [show
            log (log (Y:ℝ)) - log (log (L:ℝ)) +
                (z - 1) * dbd L X +
                (z * dbo +
                  2 * dbn + 38) =
              log (log (Y:ℝ)) - log (log (L:ℝ)) +
                ((z * dbo +
                  2 * dbn + 38) +
                (z - 1) * dbd L X) by ring,
          ← log_div hgR.ne' hgz.ne',
          exp_add,exp_log (div_pos hgR hgz),
          exp_add]
        field_simp [hgR.ne',hgz.ne']
  let ρ:ℝ :=
    (((das L).totient:ℕ):ℝ) /
      das L
  have hρ :
      mertensLowerConstant / log L ≤ ρ := by
    dsimp [ρ]
    exact tbr hL
  have hc:0 < mertensLowerConstant :=
    mertensLowerConstant_pos
  have hfj :
      1 / log (L:ℝ) ≤ ρ / mertensLowerConstant := by
    rw [le_div_iff₀ hc]
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hρ
  have hbo :
      (Y:ℝ) / log L ≤
        (Y:ℝ) * (ρ / mertensLowerConstant) := by
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left hfj (Nat.cast_nonneg Y)
  calc
    (∑ n ∈ Icc 1 Y,
        if Rough L n then
          z ^ dam L X n else 0)
        ≤ rawC * ((Y:ℝ) / log L) *
            exp ((z - 1) * dbd L X) :=
      hlE
    _ ≤ rawC * ((Y:ℝ) * (ρ / mertensLowerConstant)) *
          exp ((z - 1) * dbd L X) := by
      gcongr
    _ = dbq z * Y * ρ *
          exp ((z - 1) * dbd L X) := by
      unfold dbq
      dsimp [rawC]
      field_simp [hc.ne']
    _ = dbq z * Y *
          (((das L).totient:ℕ):ℝ) /
            das L *
          exp ((z - 1) * dbd L X) := by
      dsimp [ρ]
      ring
theorem tdL
    {L Y j:ℕ} {A K z:ℝ}
    (hL:3 ≤ L) (hLY:L ≤ Y) (hY:2 ≤ Y)
    (hz1:1 ≤ z) (hpg:z ≤ 5 / 2) :
    ((dbj L Y A K j).card:ℝ) ≤
      (dbp z * Y *
          exp ((z - 1) * j)) /
        z ^ dbi A K j := by
  have hcl:=tdt (j:=j) hL hLY
  have hmz :=
    tdu (j:=j) hL hLY
  have hhQ :=
    tdJ
      hL hcl.1 hcl.2 hY hz1 hpg
  have hpp:0 ≤ z - 1:=sub_nonneg.mpr hz1
  have hef :
      exp ((z - 1) *
          dbd L (dbf L Y j)) ≤
        exp ((z - 1) * j) := by
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmz hpp)
  have hhR :
      (∑ n ∈ Icc 1 Y,
          z ^ dam L (dbf L Y j) n) ≤
        dbp z * Y *
          exp ((z - 1) * j) := by
    exact hhQ.trans
      (mul_le_mul_of_nonneg_left hef
        (mul_nonneg
          (tdH z)
          (Nat.cast_nonneg Y)))
  unfold dbj
  refine (tdl
    (s:=Icc 1 Y)
    (f:=dam L (dbf L Y j))
    (B:=dbi A K j) hz1).trans ?_
  exact div_le_div_of_nonneg_right hhR
    (Real.rpow_nonneg (le_trans (by norm_num) hz1) _)
theorem tdM
    {L Y j:ℕ} {A K z:ℝ}
    (hL:3 ≤ L) (hLY:L ≤ Y) (hY:2 ≤ Y)
    (hz1:1 ≤ z) (hpg:z ≤ 5 / 2) :
    ((dbk L Y A K j).card:ℝ) ≤
      (dbq z * Y *
          ((((das L).totient:ℕ):ℝ) /
            das L) *
          exp ((z - 1) * j)) /
        z ^ dbi A K j := by
  have hcl:=tdt (j:=j) hL hLY
  have hmz :=
    tdu (j:=j) hL hLY
  have hhQ :=
    tdK
      hL hcl.1 hcl.2 hY hz1 hpg
  have hpp:0 ≤ z - 1:=sub_nonneg.mpr hz1
  have hef :
      exp ((z - 1) *
          dbd L (dbf L Y j)) ≤
        exp ((z - 1) * j) := by
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmz hpp)
  have hdp :
      0 ≤ ((((das L).totient:ℕ):ℝ) /
        das L) := by positivity
  have hhR :
      (∑ n ∈ Icc 1 Y,
          if Rough L n then
            z ^ dam L (dbf L Y j) n
          else 0) ≤
        dbq z * Y *
          ((((das L).totient:ℕ):ℝ) /
            das L) *
          exp ((z - 1) * j) := by
    have hhT :
        (∑ n ∈ Icc 1 Y,
            if Rough L n then
              z ^ dam L (dbf L Y j) n
            else 0) ≤
          (dbq z * Y *
            ((((das L).totient:ℕ):ℝ) /
              das L)) *
            exp ((z - 1) *
              dbd L (dbf L Y j)) := by
      simpa [div_eq_mul_inv,mul_assoc] using hhQ
    exact hhT.trans
      (mul_le_mul_of_nonneg_left hef
        (mul_nonneg
          (mul_nonneg
            (tdI z)
            (Nat.cast_nonneg Y))
          hdp))
  let s:=(Icc 1 Y).filter (Rough L)
  have hs :
      dbk L Y A K j =
        s.filter fun n ↦
          dbi A K j <
            (dam L (dbf L Y j) n:ℝ) := by
    ext n
    simp [dbk,s,and_left_comm,and_assoc]
  rw [hs]
  refine (tdl
    (s:=s)
    (f:=dam L (dbf L Y j))
    (B:=dbi A K j) hz1).trans ?_
  have hnp :
      (∑ n ∈ s,
          z ^ dam L (dbf L Y j) n) =
        ∑ n ∈ Icc 1 Y,
          if Rough L n then
            z ^ dam L (dbf L Y j) n
          else 0 := by
    rw [sum_filter]
  rw [hnp]
  exact div_le_div_of_nonneg_right hhR
    (Real.rpow_nonneg (le_trans (by norm_num) hz1) _)
noncomputable def dbr (A z:ℝ):ℝ :=
  exp ((z - 1) - A * log z)
theorem tdN (A z:ℝ) :
    0 ≤ dbr A z := by
  unfold dbr
  positivity
theorem tdO
    {A z:ℝ} (heE:z - 1 < A * log z) :
    dbr A z < 1 := by
  unfold dbr
  rw [exp_lt_one_iff]
  linarith
theorem tdP
    {A K z:ℝ} {j:ℕ}
    (hA:0 ≤ A) (hz:1 < z) :
    exp ((z - 1) * j) / z ^ dbi A K j ≤
      z ^ (-K) * exp (A * log z) *
        dbr A z ^ j := by
  have hz0:0 < z:=zero_lt_one.trans hz
  have hhd:0 ≤ log z:=(log_pos hz).le
  have hke :
      (j:ℝ) - 1 ≤ ((j - 1:ℕ):ℝ) := by
    by_cases hj:j = 0
    · subst j
      norm_num
    · have hj1:1 ≤ j:=Nat.one_le_iff_ne_zero.mpr hj
      rw [Nat.cast_sub hj1]
      norm_num
  rw [Real.rpow_def_of_pos hz0,Real.rpow_def_of_pos hz0]
  unfold dbi dbr
  rw [← exp_sub,← Real.exp_nat_mul]
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  have hhX :
      A * ((j:ℝ) - 1) ≤ A * ((j - 1:ℕ):ℝ) :=
    mul_le_mul_of_nonneg_left hke hA
  nlinarith
noncomputable def dbs (A z:ℝ):ℝ :=
  dbp z * exp (A * log z) *
    (1 - dbr A z)⁻¹
noncomputable def dbt (A z:ℝ):ℝ :=
  dbq z * exp (A * log z) *
    (1 - dbr A z)⁻¹
theorem tdQ
    {A z:ℝ} (heE:z - 1 < A * log z) :
    0 ≤ dbs A z := by
  unfold dbs
  have hr:=tdO heE
  exact mul_nonneg
    (mul_nonneg (tdH z)
      (exp_pos _).le)
    (inv_nonneg.mpr (sub_nonneg.mpr hr.le))
theorem tdR
    {L Y j:ℕ} {A K z:ℝ}
    (hL:3 ≤ L) (hLY:L ≤ Y) (hY:2 ≤ Y)
    (hA:0 ≤ A) (hz:1 < z) (hpg:z ≤ 5 / 2) :
    ((dbj L Y A K j).card:ℝ) ≤
      dbp z * Y * z ^ (-K) *
        exp (A * log z) * dbr A z ^ j := by
  have hgb :=
    tdL
      (j:=j) (A:=A) (K:=K) hL hLY hY hz.le hpg
  have hdk :=
    tdP (A:=A) (K:=K) (j:=j) hA hz
  have hey :
      0 ≤ dbp z * (Y:ℝ) :=
    mul_nonneg (tdH z)
      (Nat.cast_nonneg Y)
  calc
    ((dbj L Y A K j).card:ℝ)
        ≤ (dbp z * Y *
            exp ((z - 1) * j)) /
          z ^ dbi A K j :=
      hgb
    _ = (dbp z * Y) *
          (exp ((z - 1) * j) /
            z ^ dbi A K j) := by ring
    _ ≤ (dbp z * Y) *
          (z ^ (-K) * exp (A * log z) *
            dbr A z ^ j) :=
      mul_le_mul_of_nonneg_left hdk hey
    _ = dbp z * Y * z ^ (-K) *
          exp (A * log z) * dbr A z ^ j := by ring
theorem tdS
    {L Y j:ℕ} {A K z:ℝ}
    (hL:3 ≤ L) (hLY:L ≤ Y) (hY:2 ≤ Y)
    (hA:0 ≤ A) (hz:1 < z) (hpg:z ≤ 5 / 2) :
    ((dbk L Y A K j).card:ℝ) ≤
      dbq z * Y *
        ((((das L).totient:ℕ):ℝ) /
          das L) *
        z ^ (-K) * exp (A * log z) *
          dbr A z ^ j := by
  have hgb :=
    tdM
      (j:=j) (A:=A) (K:=K) hL hLY hY hz.le hpg
  have hdk :=
    tdP (A:=A) (K:=K) (j:=j) hA hz
  have hdp :
      0 ≤ ((((das L).totient:ℕ):ℝ) /
        das L) := by positivity
  have hey :
      0 ≤ dbq z * (Y:ℝ) *
        ((((das L).totient:ℕ):ℝ) /
          das L) :=
    mul_nonneg
      (mul_nonneg (tdI z)
        (Nat.cast_nonneg Y))
      hdp
  calc
    ((dbk L Y A K j).card:ℝ)
        ≤ (dbq z * Y *
            ((((das L).totient:ℕ):ℝ) /
              das L) *
            exp ((z - 1) * j)) /
          z ^ dbi A K j :=
      hgb
    _ = (dbq z * Y *
          ((((das L).totient:ℕ):ℝ) /
            das L)) *
          (exp ((z - 1) * j) /
            z ^ dbi A K j) := by ring
    _ ≤ (dbq z * Y *
          ((((das L).totient:ℕ):ℝ) /
            das L)) *
          (z ^ (-K) * exp (A * log z) *
            dbr A z ^ j) :=
      mul_le_mul_of_nonneg_left hdk hey
    _ = dbq z * Y *
          ((((das L).totient:ℕ):ℝ) /
            das L) *
          z ^ (-K) * exp (A * log z) *
            dbr A z ^ j := by ring
theorem tdT
    {L Y:ℕ} {A K z:ℝ}
    (hL:3 ≤ L) (hLY:L ≤ Y) (hY:2 ≤ Y)
    (hA:0 ≤ A) (hz:1 < z) (hpg:z ≤ 5 / 2)
    (heE:z - 1 < A * log z) :
    ((dbl L Y A K).card:ℝ) ≤
      dbs A z * Y * z ^ (-K) := by
  let r:=dbr A z
  let C:=dbp z * (Y:ℝ) *
    z ^ (-K) * exp (A * log z)
  have hr0:0 ≤ r:=tdN A z
  have hr1:r < 1:=tdO heE
  have hC:0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (tdH z)
          (Nat.cast_nonneg Y))
        (Real.rpow_nonneg (zero_le_one.trans hz.le) _))
      (exp_pos _).le
  have hcC :=
    tdA L Y A K
  have hcB :
      ((dbl L Y A K).card:ℝ) ≤
        ∑ j ∈ dbh L Y,
          ((dbj L Y A K j).card:ℝ) := by
    exact_mod_cast hcC
  calc
    ((dbl L Y A K).card:ℝ)
        ≤ ∑ j ∈ dbh L Y,
            ((dbj L Y A K j).card:ℝ) :=
      hcB
    _ ≤ ∑ j ∈ dbh L Y,C * r ^ j := by
      gcongr with j hj
      dsimp [C,r]
      exact tdR
        hL hLY hY hA hz hpg
    _ = C * ∑ j ∈ dbh L Y,r ^ j := by
      rw [mul_sum]
    _ ≤ C * (1 - r)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ hC
      unfold dbh
      exact tcr hr0 hr1 _
    _ = dbs A z * Y * z ^ (-K) := by
      dsimp [C,r]
      unfold dbs
      ring
theorem tdU
    {L Y:ℕ} {A K z:ℝ}
    (hL:3 ≤ L) (hLY:L ≤ Y) (hY:2 ≤ Y)
    (hA:0 ≤ A) (hz:1 < z) (hpg:z ≤ 5 / 2)
    (heE:z - 1 < A * log z) :
    ((dbm L Y A K).card:ℝ) ≤
      dbt A z * Y *
        ((((das L).totient:ℕ):ℝ) /
          das L) *
        z ^ (-K) := by
  let r:=dbr A z
  let ρ:ℝ :=
    ((((das L).totient:ℕ):ℝ) /
      das L)
  let C:=dbq z * (Y:ℝ) * ρ *
    z ^ (-K) * exp (A * log z)
  have hr0:0 ≤ r:=tdN A z
  have hr1:r < 1:=tdO heE
  have hρ:0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hC:0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (tdI z)
            (Nat.cast_nonneg Y))
          hρ)
        (Real.rpow_nonneg (zero_le_one.trans hz.le) _))
      (exp_pos _).le
  have hcC :=
    tdB L Y A K
  have hcB :
      ((dbm L Y A K).card:ℝ) ≤
        ∑ j ∈ dbh L Y,
          ((dbk L Y A K j).card:ℝ) := by
    exact_mod_cast hcC
  calc
    ((dbm L Y A K).card:ℝ)
        ≤ ∑ j ∈ dbh L Y,
            ((dbk L Y A K j).card:ℝ) :=
      hcB
    _ ≤ ∑ j ∈ dbh L Y,C * r ^ j := by
      gcongr with j hj
      dsimp [C,r,ρ]
      exact tdS
        hL hLY hY hA hz hpg
    _ = C * ∑ j ∈ dbh L Y,r ^ j := by
      rw [mul_sum]
    _ ≤ C * (1 - r)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ hC
      unfold dbh
      exact tcr hr0 hr1 _
    _ = dbt A z * Y *
          ((((das L).totient:ℕ):ℝ) /
            das L) *
          z ^ (-K) := by
      dsimp [C,r,ρ]
      unfold dbt
      ring
end E7.An

-- Parameters
namespace E7
theorem tdV :
    (0.29494314:ℝ) < Real.log (1.34305:ℝ) := by
  have h:=Real.sum_range_le_log_div
    (x:=(34305 / 234305:ℝ)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h ⊢
  nlinarith
theorem tdW :
    Real.log (1.34288:ℝ) < (0.29481657:ℝ) := by
  have h:=Real.log_div_le_sum_range_add
    (x:=(34288 / 234288:ℝ)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h ⊢
  nlinarith
theorem tdX :
    Real.log (2.48933:ℝ) < (0.912014:ℝ) := by
  have h:=Real.log_div_le_sum_range_add
    (x:=(148933 / 348933:ℝ)) (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h ⊢
  nlinarith
theorem tdY :
    (1.34305:ℝ) - 1 <
      (1.16312:ℝ) * Real.log (1.34305:ℝ) := by
  nlinarith [tdV]
theorem tdZ :
    1 < (3.3912:ℝ) * Real.log (1.34305:ℝ) := by
  nlinarith [tdV]
theorem tea₀ :
    (1.000001:ℝ) * Real.log (2.48933:ℝ)
      + (1.16312:ℝ) * Real.log (1.34288:ℝ)
      + (2.48933:ℝ)⁻¹
      + (1.34288:ℝ)⁻¹
      + 2 * ((2.48933:ℝ) * (1.34288:ℝ))⁻¹
      - 4 < -1 := by
  norm_num at ⊢
  nlinarith [tdX,tdW]
end E7

-- TailInstantiation
namespace E7.An
open Real Filter
noncomputable section
def dbu:ℝ:=1.000001
def dbv:ℝ:=1.000001
def dbw:ℝ:=1.16312
def dbx:ℝ:=1.34305
theorem teb :
    0 ≤ dbu := by norm_num [dbu]
theorem tec :
    0 ≤ dbw := by norm_num [dbw]
theorem ted :
    1 < dbv := by norm_num [dbv]
theorem tee :
    dbv ≤ 5 / 2 := by
  norm_num [dbv]
theorem tef :
    1 < dbx := by norm_num [dbx]
theorem teg :
    dbx ≤ 5 / 2 := by
  norm_num [dbx]
theorem teh :
    dbv - 1 <
      dbu * log dbv := by
  have hgn :=
    Real.lt_log_one_add_of_pos
      (x:=(1 / 1000000:ℝ)) (by norm_num)
  norm_num [dbv,dbu] at hgn ⊢
  nlinarith
theorem tei :
    dbx - 1 <
      dbw * log dbx := by
  simpa [dbx,dbw] using
    E7.tdY
theorem tej
    {z C ε:ℝ} (hz:1 < z) (hε:0 < ε) :
    ∃ K:ℝ,C * z ^ (-K) ≤ ε := by
  have hpj:0 < z⁻¹:=inv_pos.mpr (by linarith)
  have hpi:-1 < z⁻¹ := by linarith
  have hpk:z⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hz
  have ht :
      Tendsto (fun K:ℝ ↦ C * z⁻¹ ^ K) atTop (nhds 0) :=
    by
      simpa using
        ((tendsto_const_nhds :
            Tendsto (fun _:ℝ ↦ C) atTop (nhds C)).mul
          (tendsto_rpow_atTop_of_base_lt_one
            z⁻¹ hpi hpk))
  obtain ⟨K,hK⟩ :=
    ((tendsto_order.1 ht).2 ε hε).exists
  refine ⟨K,?_⟩
  rw [Real.rpow_neg_eq_inv_rpow]
  exact hK.le
end
end E7.An

-- Tails
namespace E1.An
open Finset Real
noncomputable section
abbrev dby:ℝ:=E7.An.dbu
abbrev dbz:ℝ:=E7.An.dbv
abbrev topSlope:ℝ:=E7.An.dbw
abbrev dbA:ℝ:=E7.An.dbx
noncomputable def dbB (N L:ℕ):Finset ℕ :=
  (Ico (N / 3 + 1) ((N - 1) / 2 + 1)).filter (IsRough L)
@[simp] theorem tek
    {N L n:ℕ} (hL:3 ≤ L) :
    n ∈ dbB N L ↔
      n ∈ upto N ∧ LowBand N n ∧ IsRough L n := by
  constructor
  · intro hn
    have hhF:=mem_filter.mp hn
    have hlu:=mem_Ico.mp hhF.1
    have hmc:=hhF.2
    have hiF:Odd n :=
      E7.An.tbj (by omega) hmc
    have hjO:1 ≤ n := by omega
    have hnN:n ≤ N := by omega
    exact ⟨mem_upto.mpr ⟨hjO,hnN⟩,
      ⟨by omega,by omega,hiF⟩,hmc⟩
  · rintro ⟨hid,hhk,hmc⟩
    obtain ⟨hhm,hhl,-⟩:=hhk
    apply mem_filter.mpr
    exact ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hmc⟩
noncomputable def dbC
    (N L:ℕ) (A K:ℝ):Finset ℕ :=
  (dbB N L).filter (fun n ↦ ¬Regular L A K n)
theorem tel
    {N L:ℕ} (hL:3 ≤ L) (A K:ℝ) :
    headSource N L A K =
      dbB N L \ dbC N L A K := by
  classical
  ext n
  simp only [tby,Finset.mem_sdiff,dbC,
    mem_filter]
  rw [tek hL]
  tauto
theorem tem
    (N L:ℕ) (A K:ℝ) :
    dbC N L A K ⊆ dbB N L := by
  intro n hn
  exact (mem_filter.mp hn).1
noncomputable def dbD (N:ℕ):Finset ℕ := by
  classical
  exact (upto N).filter fun n => TopBand N n
@[simp] theorem ten {N n:ℕ} :
    n ∈ dbD N ↔ n ∈ upto N ∧ TopBand N n := by
  classical
  simp [dbD]
noncomputable def dbE
    (N L:ℕ) (A K:ℝ):Finset ℕ :=
  (dbD N).filter (fun n ↦ ¬Regular L A K n)
theorem teo
    (N L:ℕ) (A K:ℝ) :
    topSource N L A K = dbD N \ dbE N L A K := by
  classical
  ext n
  constructor
  · intro hn
    obtain ⟨hup,hor,hlJ⟩:=tbz.mp hn
    refine Finset.mem_sdiff.mpr ⟨ten.mpr ⟨hup,hor⟩,?_⟩
    intro hcR
    exact (mem_filter.mp hcR).2 hlJ
  · intro hn
    obtain ⟨hin,hiv⟩:=Finset.mem_sdiff.mp hn
    obtain ⟨hup,hor⟩:=ten.mp hin
    refine tbz.mpr ⟨hup,hor,?_⟩
    by_contra hlJ
    exact hiv (mem_filter.mpr ⟨hin,hlJ⟩)
theorem tep
    (N L:ℕ) (A K:ℝ) :
    dbE N L A K ⊆ dbD N := by
  intro n hn
  exact (mem_filter.mp hn).1
theorem teq (N:ℕ) :
    (N:ℝ) / 2 ≤ ((dbD N).card:ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | haX
  · simp
  have heq:dbD N = Icc ((N + 1) / 2) N := by
    ext n
    simp only [ten,mem_upto,mem_Icc,TopBand]
    omega
  have hif:N ≤ 2 * (dbD N).card := by
    rw [heq,Nat.card_Icc]
    omega
  have hlG:(N:ℝ) ≤ 2 * ((dbD N).card:ℝ) := by
    exact_mod_cast hif
  linarith
theorem ter
    {N L:ℕ}
    (haS:42 ≤ N)
    (hjv:168 * E7.An.das L ≤ N) :
    (N:ℝ) * roughDensity L / 8 ≤
      ((dbB N L).card:ℝ) := by
  let D:=E7.An.das L
  let lo:=N / 3 + 1
  let hi:=(N - 1) / 2 + 1
  let len:=hi - lo
  have hD:0 < D:=E7.An.tbh L
  have hhh:lo ≤ hi := by
    dsimp [lo,hi]
    omega
  have hdD:lo + len = hi := by
    dsimp [len]
    omega
  have hmK :
      dbB N L =
        (Ico lo (lo + len)).filter (fun n ↦ D.Coprime n) := by
    ext n
    simp only [dbB,mem_filter,mem_Ico]
    rw [hdD]
    change (_ ∧ E7.An.Rough L n) ↔ (_ ∧ D.Coprime n)
    rw [E7.An.tbi]
  have hhq :=
    E7.An.tbo hD lo len
  rw [← hmK] at hhq
  let ρ:ℝ:=((D.totient:ℕ):ℝ) / D
  have hρ0:0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hD0:(D:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
  have hjA:((D.totient:ℕ):ℝ) = (D:ℝ) * ρ := by
    dsimp [ρ]
    field_simp [hD0]
  have hga:N ≤ 7 * len := by
    dsimp [len,hi,lo]
    omega
  have hfX:(N:ℝ) / 7 ≤ (len:ℝ) := by
    have hfY:(N:ℝ) ≤ 7 * (len:ℝ) := by exact_mod_cast hga
    linarith
  have hjw:(168:ℝ) * (D:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast hjv
  have hjB:((D.totient:ℕ):ℝ) ≤ (N:ℝ) * ρ / 168 := by
    have hhX:=mul_le_mul_of_nonneg_right hjw hρ0
    rw [hjA]
    linarith
  have hfZ:(N:ℝ) * ρ / 7 ≤ (len:ℝ) * ρ := by
    linarith [mul_le_mul_of_nonneg_right hfX hρ0]
  have hlE:(len:ℝ) * ρ - (D.totient:ℝ) ≤
      ((dbB N L).card:ℝ) := by
    simpa [ρ,div_eq_mul_inv,mul_assoc] using hhq
  have hdp:roughDensity L = ρ := by
    rfl
  rw [hdp]
  linarith
theorem tes
    {N L:ℕ} {A K z:ℝ}
    (hL:3 ≤ L) (hLN:L ≤ N) (hN:2 ≤ N)
    (hA:0 ≤ A) (hz:1 < z) (hpg:z ≤ 5 / 2)
    (heE:z - 1 < A * log z) :
    ((dbC N L A K).card:ℝ) ≤
      E7.An.dbt A z * N *
        roughDensity L * z ^ (-K) := by
  have hnm :
      dbC N L A K ⊆
        (Icc 1 N).filter
          (fun n ↦ E7.An.Rough L n ∧
            ¬E7.An.daw L A K n) := by
    intro n hn
    have hn':=mem_filter.mp hn
    have hib:=(mem_filter.mp hn'.1)
    have hlu:=mem_Ico.mp hib.1
    exact mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hib.2,hn'.2⟩
  have heI :=
    E7.An.tdz
      (A:=A) (K:=K) hL hLN hA
  have hcB :
      ((dbC N L A K).card:ℝ) ≤
        ((E7.An.dbm L N A K).card:ℝ) := by
    exact_mod_cast card_le_card (hnm.trans heI)
  exact hcB.trans (by
    simpa [roughDensity,mul_assoc] using
      (E7.An.tdU
        (A:=A) (K:=K) hL hLN hN hA hz hpg heE))
theorem tet
    {N L:ℕ} {A K z:ℝ}
    (hL:3 ≤ L) (hLN:L ≤ N) (hN:2 ≤ N)
    (hA:0 ≤ A) (hz:1 < z) (hpg:z ≤ 5 / 2)
    (heE:z - 1 < A * log z) :
    ((dbE N L A K).card:ℝ) ≤
      E7.An.dbs A z * N * z ^ (-K) := by
  have hnm :
      dbE N L A K ⊆
        (Icc 1 N).filter
          (fun n ↦ ¬E7.An.daw L A K n) := by
    intro n hn
    have hn':=mem_filter.mp hn
    have hic:=ten.mp hn'.1
    exact mem_filter.mpr
      ⟨mem_Icc.mpr (mem_upto.mp hic.1),hn'.2⟩
  have heI :=
    E7.An.tdy
      (A:=A) (K:=K) hL hLN hA
  have hcB :
      ((dbE N L A K).card:ℝ) ≤
        ((E7.An.dbl L N A K).card:ℝ) := by
    exact_mod_cast card_le_card (hnm.trans heI)
  exact hcB.trans
    (E7.An.tdT
      (A:=A) (K:=K) hL hLN hN hA hz hpg heE)
def dbF (Kh:ℝ):Prop :=
  E7.An.dbt dby dbz *
    dbz ^ (-Kh) ≤ 1 / 24
def dbG (L:ℕ) (Kt:ℝ):Prop :=
  E7.An.dbs topSlope dbA *
    dbA ^ (-Kt) ≤ roughDensity L / 48
theorem teu:∃ Kh:ℝ,dbF Kh := by
  exact E7.An.tej
    E7.An.ted (by norm_num)
theorem headSource_card_lower
    {N L:ℕ} {Kh:ℝ}
    (hL:3 ≤ L) (hLN:L ≤ N) (haS:42 ≤ N)
    (hjv:168 * E7.An.das L ≤ N)
    (hKh:dbF Kh) :
    (N:ℝ) * roughDensity L / 12 ≤
      ((headSource N L dby Kh).card:ℝ) := by
  have hmc:=ter haS hjv
  have hft:=tes
    (A:=dby) (K:=Kh) (z:=dbz)
    hL hLN (by omega) E7.An.teb
    E7.An.ted
    E7.An.tee
    E7.An.teh
  have hρ0:0 ≤ roughDensity L:=(roughDensity_pos L).le
  have hfs :
      ((dbC N L dby Kh).card:ℝ) ≤
        (N:ℝ) * roughDensity L / 24 := by
    calc
      _ ≤ E7.An.dbt dby dbz *
          N * roughDensity L * dbz ^ (-Kh):=hft
      _ = ((N:ℝ) * roughDensity L) *
          (E7.An.dbt dby dbz *
            dbz ^ (-Kh)) := by ring
      _ ≤ ((N:ℝ) * roughDensity L) * (1 / 24) :=
        mul_le_mul_of_nonneg_left hKh (mul_nonneg (Nat.cast_nonneg N) hρ0)
      _ = (N:ℝ) * roughDensity L / 24 := by ring
  have hnk:=tem N L dby Kh
  rw [tel hL]
  rw [card_sdiff_of_subset hnk]
  have hcB:=card_le_card hnk
  push_cast [Nat.cast_sub hcB]
  linarith
theorem topSource_card_lower
    {N L:ℕ} {Kt:ℝ}
    (hL:3 ≤ L) (hLN:L ≤ N) (hN:2 ≤ N)
    (hKt:dbG L Kt) :
    (N:ℝ) / 2 - (N:ℝ) * roughDensity L / 48 ≤
      ((topSource N L topSlope Kt).card:ℝ) := by
  have hor:=teq N
  have hft:=tet
    (A:=topSlope) (K:=Kt) (z:=dbA)
    hL hLN hN E7.An.tec
    E7.An.tef
    E7.An.teg
    E7.An.tei
  have hfs :
      ((dbE N L topSlope Kt).card:ℝ) ≤
        (N:ℝ) * roughDensity L / 48 := by
    calc
      _ ≤ E7.An.dbs topSlope dbA *
          N * dbA ^ (-Kt):=hft
      _ = (N:ℝ) *
          (E7.An.dbs topSlope dbA *
            dbA ^ (-Kt)) := by ring
      _ ≤ (N:ℝ) * (roughDensity L / 48) :=
        mul_le_mul_of_nonneg_left hKt (Nat.cast_nonneg N)
      _ = (N:ℝ) * roughDensity L / 48 := by ring
  have hnk:=tep N L topSlope Kt
  rw [teo]
  rw [card_sdiff_of_subset hnk]
  have hcB:=card_le_card hnk
  push_cast [Nat.cast_sub hcB]
  linarith
end
end E1.An

-- Conflicts
namespace E1.An
open Finset
noncomputable section
abbrev dbH:=(ℕ × ℕ) × ℕ
@[simp] def dbI (q:dbH):ℕ:=q.1.1
@[simp] def dbJ (q:dbH):ℕ:=q.1.2
@[simp] def dbK (q:dbH):ℕ:=q.2
@[simp] def dbL (q:dbH):ℕ :=
  dbI q * dbJ q * dbK q
@[simp] def dbM (q:dbH):ℕ :=
  dbI q * dbJ q * (dbJ q + dbK q)
@[simp] def dbN (q:dbH):ℕ :=
  dbI q * dbK q * (dbJ q + dbK q)
noncomputable def conflictCoordinateSet
    (N:ℕ) (H T:Finset ℕ):Finset dbH :=
  ((Icc 1 N ×ˢ Icc 1 N) ×ˢ Icc 1 N).filter fun q =>
    Nat.Coprime (dbJ q) (dbK q) ∧
      dbJ q < dbK q ∧
      dbK q < 2 * dbJ q ∧
      dbL q ∈ H ∧
      dbM q ∈ T ∧
      dbN q ∈ T
@[simp] theorem tex
    {N:ℕ} {H T:Finset ℕ} {q:dbH} :
    q ∈ conflictCoordinateSet N H T ↔
      1 ≤ dbI q ∧ dbI q ≤ N ∧
      1 ≤ dbJ q ∧ dbJ q ≤ N ∧
      1 ≤ dbK q ∧ dbK q ≤ N ∧
      Nat.Coprime (dbJ q) (dbK q) ∧
      dbJ q < dbK q ∧
      dbK q < 2 * dbJ q ∧
      dbL q ∈ H ∧
      dbM q ∈ T ∧
      dbN q ∈ T := by
  unfold conflictCoordinateSet
  rw [Finset.mem_filter,Finset.mem_product,Finset.mem_product,
    Finset.mem_Icc,Finset.mem_Icc,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨ht1,ht2⟩,hr1,hr2⟩,hs1,hs2⟩,hlV⟩
    exact ⟨ht1,ht2,hr1,hr2,hs1,hs2,hlV⟩
  · rintro ⟨ht1,ht2,hr1,hr2,hs1,hs2,hlV⟩
    exact ⟨⟨⟨⟨ht1,ht2⟩,hr1,hr2⟩,hs1,hs2⟩,hlV⟩
theorem tey
    {a b c:ℕ} (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (h:reciprocal a = reciprocal b + reciprocal c) :
    b * c = a * (b + c) := by
  have haq:(a:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
  have hbq:(b:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hb)
  have hcq:(c:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
  simp only [reciprocal] at h
  field_simp [haq,hbq,hcq] at h
  have hq:(b:ℚ) * (c:ℚ) =
      (a:ℚ) * ((b:ℚ) + (c:ℚ)) := by
    nlinarith
  exact_mod_cast hq
private theorem tez
    {N a t r s:ℕ} (ha:0 < a) (haN:a ≤ N)
    (ht:0 < t) (hr:0 < r) (hs:0 < s)
    (heq:a = t * r * s) :
    t ≤ N ∧ r ≤ N ∧ s ≤ N := by
  have hnJ:t ∣ a := by
    refine ⟨r * s,?_⟩
    rw [heq]
    ring
  have hli:r ∣ a := by
    refine ⟨t * s,?_⟩
    rw [heq]
    ring
  have hmn:s ∣ a := by
    refine ⟨t * r,?_⟩
    rw [heq]
    ring
  exact ⟨(Nat.le_of_dvd ha hnJ).trans haN,
    (Nat.le_of_dvd ha hli).trans haN,
    (Nat.le_of_dvd ha hmn).trans haN⟩
theorem teA
    {N:ℕ} {H T:Finset ℕ}
    (haB:H ⊆ upto N) (hbh:T ⊆ upto N)
    (hay:∀ a ∈ H,LowBand N a) :
    twoBadHeads H T ⊆ (conflictCoordinateSet N H T).image dbL := by
  classical
  intro a hbs
  rw [twoBadHeads,mem_filter] at hbs
  rcases hbs with ⟨haH,b,hbT,c,hcT,hbc,hlH⟩
  have haU:=haB haH
  have hbU:=hbh hbT
  have hcU:=hbh hcT
  have hbt:0 < a:=(mem_upto.mp haU).1
  have hbK:0 < b:=(mem_upto.mp hbU).1
  have hcy:0 < c:=(mem_upto.mp hcU).1
  have haN:a ≤ N:=(mem_upto.mp haU).2
  have hbN:b ≤ N:=(mem_upto.mp hbU).2
  have hcN:c ≤ N:=(mem_upto.mp hcU).2
  have hNa:N < 3 * a:=(hay a haH).1
  have heq:b * c = a * (b + c) :=
    tey hbt hbK hcy hlH
  rcases lt_or_gt_of_ne hbc with hlt | hgt
  · obtain ⟨q,hrs⟩:=exists_twoCoordinates hbt hbK hcy hlt heq
    have hel:=tez hbt haN
      q.t_pos q.r_pos q.s_pos q.head_eq
    have hmk:=q.s_lt_two_mul_r_of_upper_third hcN hNa
    let x:dbH:=((q.t,q.r),q.s)
    apply mem_image.mpr
    refine ⟨x,?_,?_⟩
    · rw [tex]
      refine ⟨q.t_pos,hel.1,q.r_pos,hel.2.1,
        q.s_pos,hel.2.2,q.coprime,hrs,hmk,?_,?_,?_⟩
      · simpa [x,dbL,← q.head_eq] using haH
      · simpa [x,dbM,q.first_eq] using hbT
      · simpa [x,dbN,q.second_eq] using hcT
    · simpa [x,dbL,q.head_eq]
  · have hdF:c * b = a * (c + b) := by
      simpa [Nat.add_comm,Nat.mul_comm] using heq
    obtain ⟨q,hrs⟩:=exists_twoCoordinates hbt hcy hbK hgt hdF
    have hel:=tez hbt haN
      q.t_pos q.r_pos q.s_pos q.head_eq
    have hmk:=q.s_lt_two_mul_r_of_upper_third hbN hNa
    let x:dbH:=((q.t,q.r),q.s)
    apply mem_image.mpr
    refine ⟨x,?_,?_⟩
    · rw [tex]
      refine ⟨q.t_pos,hel.1,q.r_pos,hel.2.1,
        q.s_pos,hel.2.2,q.coprime,hrs,hmk,?_,?_,?_⟩
      · simpa [x,dbL,← q.head_eq] using haH
      · simpa [x,dbM,q.first_eq] using hcT
      · simpa [x,dbN,q.second_eq] using hbT
    · simpa [x,dbL,q.head_eq]
theorem teB
    {N:ℕ} {H T:Finset ℕ}
    (haB:H ⊆ upto N) (hbh:T ⊆ upto N)
    (hay:∀ a ∈ H,LowBand N a) :
    (twoBadHeads H T).card ≤ (conflictCoordinateSet N H T).card := by
  calc
    (twoBadHeads H T).card ≤
        ((conflictCoordinateSet N H T).image dbL).card :=
      card_le_card (teA haB hbh hay)
    _ ≤ (conflictCoordinateSet N H T).card:=card_image_le
theorem teC
    (N L:ℕ) (Kh Kt Ah At:ℝ) :
    (twoBadHeads (headSource N L Ah Kh)
      (topSource N L At Kt)).card ≤
      (conflictCoordinateSet N (headSource N L Ah Kh)
        (topSource N L At Kt)).card :=
  teB
    tbA tbB tbC
end
end E1.An

-- Bonferroni
namespace E7.An
open scoped BigOperators
open Finset
variable {ι:Type*}
noncomputable def dbP
    (s:Finset ι) (x:ι → ℝ) (k:ℕ):ℝ :=
  ∑ t ∈ s.powersetCard k,∏ i ∈ t,x i
noncomputable def dbQ
    (s:Finset ι) (x:ι → ℝ) (m:ℕ):ℝ :=
  ∑ k ∈ range m,(-1:ℝ) ^ k * dbP s x k
noncomputable def dbR
    (s:Finset ι) (x:ι → ℝ) (m:ℕ):ℝ :=
  (-1:ℝ) ^ m *
    ((∏ i ∈ s,(1 - x i)) - dbQ s x m)
@[simp] theorem teD (s:Finset ι) (x:ι → ℝ) :
    dbP s x 0 = 1 := by
  simp [dbP]
@[simp] theorem teE (x:ι → ℝ) (k:ℕ) :
    dbP ∅ x (k + 1) = 0 := by
  rw [dbP]
  have hdC :
      (∅:Finset ι).powersetCard (k + 1) = ∅ :=
    powersetCard_eq_empty.mpr (by simp)
  simp [hdC]
@[simp] theorem teF (x:ι → ℝ) (k:ℕ) :
    dbP ∅ x k = if k = 0 then 1 else 0 := by
  cases k <;> simp
theorem teG
    [DecidableEq ι] {a:ι} {s:Finset ι}
    (ha:a ∉ s) (x:ι → ℝ) (k:ℕ) :
    dbP (insert a s) x (k + 1) =
      dbP s x (k + 1) +
        x a * dbP s x k := by
  classical
  rw [dbP,dbP,
    powersetCard_succ_insert ha,sum_union]
  · rw [sum_image]
    · simp only [Nat.succ_eq_add_one]
      rw [dbP,mul_sum]
      congr 1
      apply sum_congr rfl
      intro u hu
      have hau:a ∉ u :=
        fun h ↦ ha ((mem_powersetCard.mp hu).1 h)
      rw [prod_insert hau]
    · intro u hu v hv huv
      have hau:a ∉ u :=
        fun h ↦ ha ((mem_powersetCard.mp hu).1 h)
      have hav:a ∉ v :=
        fun h ↦ ha ((mem_powersetCard.mp hv).1 h)
      have hdI :=
        congrArg (fun q:Finset ι ↦ q.erase a) huv
      simpa [hau,hav] using hdI
  · rw [disjoint_left]
    intro u hu hu'
    have hau:a ∉ u :=
      fun h ↦ ha ((mem_powersetCard.mp hu).1 h)
    rcases mem_image.mp hu' with ⟨v,_hv,rfl⟩
    exact hau (mem_insert_self _ _)
@[simp] theorem teH
    (s:Finset ι) (x:ι → ℝ) :
    dbQ s x 0 = 0 := by
  simp [dbQ]
theorem teI
    (s:Finset ι) (x:ι → ℝ) (m:ℕ) :
    dbQ s x (m + 1) =
      dbQ s x m +
        (-1:ℝ) ^ m * dbP s x m := by
  simp [dbQ,sum_range_succ]
theorem teJ
    [DecidableEq ι] {a:ι} {s:Finset ι}
    (ha:a ∉ s) (x:ι → ℝ) (m:ℕ) :
    dbQ (insert a s) x (m + 1) =
      dbQ s x (m + 1) -
        x a * dbQ s x m := by
  induction m with
  | zero =>
      simp [teI]
  | succ m ih =>
      rw [teI (insert a s) x (m + 1),
        teI s x (m + 1),ih,
        teG ha,
        teI s x m]
      ring
@[simp] theorem teK
    (x:ι → ℝ) (m:ℕ) :
    dbQ ∅ x (m + 1) = 1 := by
  induction m with
  | zero =>
      simp [teI]
  | succ m ih =>
      rw [teI]
      simp [ih]
@[simp] theorem teL
    (s:Finset ι) (x:ι → ℝ) :
    dbR s x 0 = ∏ i ∈ s,(1 - x i) := by
  simp [dbR]
theorem teM
    [DecidableEq ι] {a:ι} {s:Finset ι}
    (ha:a ∉ s) (x:ι → ℝ) (m:ℕ) :
    dbR (insert a s) x (m + 1) =
      dbR s x (m + 1) +
        x a * dbR s x m := by
  classical
  rw [dbR,dbR,
    dbR,prod_insert ha,
    teJ ha]
  simp only [pow_succ]
  ring
theorem teN
    (s:Finset ι) (x:ι → ℝ)
    (hx0:∀ i ∈ s,0 ≤ x i)
    (hx1:∀ i ∈ s,x i ≤ 1) (m:ℕ) :
    0 ≤ dbR s x m ∧
      dbR s x m ≤ dbP s x m := by
  classical
  induction s using Finset.induction generalizing m with
  | empty =>
      cases m with
      | zero => simp [dbR]
      | succ m =>
          simp [dbR]
  | @insert a s ha ih =>
      have hpb:0 ≤ x a:=hx0 a (mem_insert_self _ _)
      have hpc:x a ≤ 1:=hx1 a (mem_insert_self _ _)
      have hpe:∀ i ∈ s,0 ≤ x i :=
        fun i hi ↦ hx0 i (mem_insert_of_mem hi)
      have hpf:∀ i ∈ s,x i ≤ 1 :=
        fun i hi ↦ hx1 i (mem_insert_of_mem hi)
      cases m with
      | zero =>
          simp only [teL,
            teD]
          constructor
          · exact prod_nonneg fun i hi ↦ sub_nonneg.mpr
              (hx1 i hi)
          · exact prod_le_one
              (fun i hi ↦ sub_nonneg.mpr
                (hx1 i hi))
              (fun i hi ↦ sub_le_self _ (hx0 i hi))
      | succ m =>
          rw [teM ha,
            teG ha]
          have hm:=ih hpe hpf (m + 1)
          have hm':=ih hpe hpf m
          constructor
          · exact add_nonneg hm.1 (mul_nonneg hpb hm'.1)
          · exact add_le_add hm.2 (mul_le_mul_of_nonneg_left hm'.2 hpb)
theorem teO
    (s:Finset ι) (x:ι → ℝ)
    (hx0:∀ i ∈ s,0 ≤ x i) (m:ℕ) :
    (m.factorial:ℝ) * dbP s x m ≤
      (∑ i ∈ s,x i) ^ m := by
  classical
  induction s using Finset.induction generalizing m with
  | empty =>
      cases m <;> simp
  | @insert a s ha ih =>
      have hpb:0 ≤ x a:=hx0 a (mem_insert_self _ _)
      have hpe:∀ i ∈ s,0 ≤ x i :=
        fun i hi ↦ hx0 i (mem_insert_of_mem hi)
      have hnq:0 ≤ ∑ i ∈ s,x i :=
        sum_nonneg fun i hi ↦ hpe i hi
      cases m with
      | zero => simp
      | succ m =>
          rw [teG ha,sum_insert ha]
          calc
            ((m + 1).factorial:ℝ) *
                  (dbP s x (m + 1) +
                    x a * dbP s x m) =
                ((m + 1).factorial:ℝ) *
                    dbP s x (m + 1) +
                  (m + 1:ℝ) * x a *
                    ((m.factorial:ℝ) *
                      dbP s x m) := by
                simp only [Nat.factorial_succ,Nat.cast_mul,
                  Nat.cast_add,Nat.cast_one]
                ring
            _ ≤ (∑ i ∈ s,x i) ^ (m + 1) +
                  (m + 1:ℝ) * x a *
                    (∑ i ∈ s,x i) ^ m := by
                gcongr
                · exact ih hpe (m + 1)
                · exact ih hpe m
            _ ≤ (x a + ∑ i ∈ s,x i) ^ (m + 1) := by
                have hcc :=
                  pow_add_mul_le_add_pow
                    (a:=∑ i ∈ s,x i) (b:=x a)
                    hnq (by positivity) (m + 1)
                simpa [Nat.succ_sub_one,add_comm,mul_comm,
                  mul_left_comm,mul_assoc] using hcc
theorem teP
    (s:Finset ι) (x:ι → ℝ)
    (hx0:∀ i ∈ s,0 ≤ x i) (m:ℕ) :
    dbP s x m ≤
      (∑ i ∈ s,x i) ^ m / (m.factorial:ℝ) := by
  rw [le_div_iff₀]
  · simpa [mul_comm] using
      teO s x hx0 m
  · positivity
theorem teQ
    (s:Finset ι) (x:ι → ℝ)
    (hx0:∀ i ∈ s,0 ≤ x i)
    (hx1:∀ i ∈ s,x i ≤ 1) (R:ℕ) :
    (∏ i ∈ s,(1 - x i)) ≤
      dbQ s x (2 * R + 1) := by
  have h :=
    (teN s x hx0 hx1 (2 * R + 1)).1
  have hmO:(-1:ℝ) ^ (2 * R + 1) = -1 := by
    rw [pow_add,pow_mul]
    norm_num
  rw [dbR,hmO] at h
  linarith
theorem teR
    (s:Finset ι) (x:ι → ℝ)
    (hx0:∀ i ∈ s,0 ≤ x i)
    (hx1:∀ i ∈ s,x i ≤ 1) (R:ℕ) :
    dbQ s x (2 * R + 1) -
        (∏ i ∈ s,(1 - x i)) ≤
      dbP s x (2 * R + 1) := by
  have h :=
    (teN s x hx0 hx1 (2 * R + 1)).2
  have hmO:(-1:ℝ) ^ (2 * R + 1) = -1 := by
    rw [pow_add,pow_mul]
    norm_num
  rw [dbR,hmO] at h
  linarith
theorem teS
    (s:Finset ι) (x:ι → ℝ)
    (hx0:∀ i ∈ s,0 ≤ x i)
    (hx1:∀ i ∈ s,x i ≤ 1) (R:ℕ) :
    dbQ s x (2 * R + 1) -
        (∏ i ∈ s,(1 - x i)) ≤
      (∑ i ∈ s,x i) ^ (2 * R + 1) /
        ((2 * R + 1).factorial:ℝ) :=
  (teR s x hx0 hx1 R).trans
    (teP
      s x hx0 (2 * R + 1))
end E7.An

-- PeriodicLattice
namespace E7.An
open Finset
def dbS (d a X r:ℕ):Finset ℕ :=
  (Ico a (a + X)).filter fun n ↦ n % d = r % d
@[simp] theorem teT {d a X r n:ℕ} :
    n ∈ dbS d a X r ↔
      a ≤ n ∧ n < a + X ∧ n % d = r % d := by
  simp only [dbS,mem_filter,mem_Ico]
  tauto
theorem teU
    {d:ℕ} (_hd:0 < d) (a X r:ℕ) :
    (dbS d a X r).card ≤ X / d + 1 := by
  let q:ℕ → ℕ:=fun n ↦ (n - a) / d
  have hcB :
      (dbS d a X r).card ≤ (range (X / d + 1)).card := by
    refine Finset.card_le_card_of_injOn q ?_ ?_
    · intro n hn
      have hn':=teT.mp hn
      simp only [Finset.mem_coe,mem_range,q]
      have hnk:n - a < X := by omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hnk.le)
    · intro n hn m hm hq
      have hn':=teT.mp hn
      have hm':=teT.mp hm
      change (n - a) / d = (m - a) / d at hq
      have hhN:n % d = m % d:=hn'.2.2.trans hm'.2.2.symm
      have hhO:(n - a) % d = (m - a) % d := by
        have hcS:n ≡ m [MOD d]:=hhN
        have hcV:a + (n - a) ≡ a + (m - a) [MOD d] := by
          simpa [Nat.add_sub_of_le hn'.1,Nat.add_sub_of_le hm'.1] using hcS
        exact Nat.ModEq.add_left_cancel' a hcV
      have hnl:n - a = m - a := by
        calc
          n - a = (n - a) % d + d * ((n - a) / d) :=
            (Nat.mod_add_div (n - a) d).symm
          _ = (m - a) % d + d * ((m - a) / d) := by
            rw [hhO,hq]
          _ = m - a:=Nat.mod_add_div (m - a) d
      omega
  simpa using hcB
def dbT (d a X:ℕ) (r:ZMod d):Finset ℕ :=
  (Ico a (a + X)).filter fun n ↦ (n:ZMod d) = r
@[simp] theorem teV {d a X n:ℕ} {r:ZMod d} :
    n ∈ dbT d a X r ↔
      a ≤ n ∧ n < a + X ∧ (n:ZMod d) = r := by
  simp only [dbT,mem_filter,mem_Ico]
  tauto
theorem teW
    {d:ℕ} (hd:0 < d) (a X:ℕ) (r:ZMod d) :
    (dbT d a X r).card ≤ X / d + 1 := by
  letI:NeZero d:=⟨hd.ne'⟩
  have hmK :
      dbT d a X r = dbS d a X r.val := by
    ext n
    simp only [teV,teT]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    calc
      (n:ZMod d) = r ↔
          (n:ZMod d) = (r.val:ZMod d) := by
            rw [ZMod.natCast_zmod_val]
      _ ↔ n % d = r.val % d:=ZMod.natCast_eq_natCast_iff' n r.val d
  rw [hmK]
  exact teU hd a X r.val
def dbU (d au Xu av Xv:ℕ) (r:ZMod d × ZMod d) :
    Finset (ℕ × ℕ) :=
  dbT d au Xu r.1 ×ˢ dbT d av Xv r.2
@[simp] theorem teX
    {d au Xu av Xv:ℕ} {r:ZMod d × ZMod d} {x:ℕ × ℕ} :
    x ∈ dbU d au Xu av Xv r ↔
      au ≤ x.1 ∧ x.1 < au + Xu ∧
      av ≤ x.2 ∧ x.2 < av + Xv ∧
      ((x.1:ZMod d),(x.2:ZMod d)) = r := by
  simp only [dbU,mem_product,teV]
  aesop
@[simp] theorem teY
    (d au Xu av Xv:ℕ) (r:ZMod d × ZMod d) :
    (dbU d au Xu av Xv r).card =
      (dbT d au Xu r.1).card *
        (dbT d av Xv r.2).card := by
  simp [dbU]
noncomputable def dbW
    (d au Xu av Xv:ℕ) (h:ZMod d × ZMod d → ℝ):ℝ :=
  ∑ x ∈ Ico au (au + Xu) ×ˢ Ico av (av + Xv),
    h ((x.1:ZMod d),(x.2:ZMod d))
theorem tfa
    (d au Xu av Xv:ℕ) [NeZero d]
    (h:ZMod d × ZMod d → ℝ) :
    dbW d au Xu av Xv h =
      ∑ r:ZMod d × ZMod d,
        (dbU d au Xu av Xv r).card * h r := by
  classical
  let box:Finset (ℕ × ℕ) :=
    Ico au (au + Xu) ×ˢ Ico av (av + Xv)
  let residue:ℕ × ℕ → ZMod d × ZMod d :=
    fun x ↦ ((x.1:ZMod d),(x.2:ZMod d))
  have her (r:ZMod d × ZMod d) :
      box.filter (fun x ↦ residue x = r) =
        dbU d au Xu av Xv r := by
    ext x
    simp only [box,residue,mem_filter,mem_product,mem_Ico,
      teX]
    aesop
  have hdl:=Finset.sum_fiberwise_of_maps_to
    (s:=box) (t:=(univ:Finset (ZMod d × ZMod d)))
    (g:=residue) (fun _ _ ↦ mem_univ _) (fun x ↦ h (residue x))
  unfold dbW
  change (∑ x ∈ box,h (residue x)) =
    ∑ r,(dbU d au Xu av Xv r).card * h r
  rw [← hdl]
  apply sum_congr rfl
  intro r _
  rw [← her]
  calc
    (∑ x ∈ box with residue x = r,h (residue x)) =
        ∑ _x ∈ box.filter (fun x ↦ residue x = r),h r := by
          apply sum_congr rfl
          intro x hx
          rw [(mem_filter.mp hx).2]
    _ = (box.filter (fun x ↦ residue x = r)).card * h r := by
          simp
noncomputable def dbX
    (d:ℕ) [NeZero d] (h:ZMod d × ZMod d → ℝ) :
    Finset (ZMod d × ZMod d) :=
  univ.filter fun r ↦ h r ≠ 0
@[simp] theorem tfb
    {d:ℕ} [NeZero d]
    {h:ZMod d × ZMod d → ℝ} {r:ZMod d × ZMod d} :
    r ∈ dbX d h ↔ h r ≠ 0 := by
  simp [dbX]
theorem tfc
    {d:ℕ} [NeZero d] {h:ZMod d × ZMod d → ℝ}
    (hle:∀ r,h r ≤ 1) :
    (∑ r,h r) ≤ (dbX d h).card := by
  classical
  have hnp :
      (∑ r ∈ dbX d h,h r) = ∑ r,h r := by
    apply sum_subset (by simp [dbX])
    intro r _ hr
    simpa [tfb] using hr
  rw [← hnp]
  calc
    (∑ r ∈ dbX d h,h r) ≤
        ∑ _r ∈ dbX d h,(1:ℝ) :=
      sum_le_sum fun r _ ↦ hle r
    _ = (dbX d h).card := by simp
end E7.An

-- WeightedLinearSieveLocal
namespace E7.An
open scoped BigOperators
def dbY (p:ℕ) [NeZero p]:Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun x => x.1 = 0
def dbZ (p:ℕ) [NeZero p]:Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun x => x.2 = 0
def dca (p:ℕ) [NeZero p]:Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun x => x.1 + x.2 = 0
def dcb (p:ℕ) [NeZero p]:Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun x => x.1 = 0
def dcc (p:ℕ) [NeZero p]:Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun x => x.2 = 0
def dcd (p:ℕ) [NeZero p]:Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun x => 2 * x.1 + x.2 = 0
@[simp] theorem tfd {p:ℕ} [NeZero p] {x:ZMod p × ZMod p} :
    x ∈ dbY p ↔ x.1 = 0 := by
  simp [dbY]
@[simp] theorem tfe {p:ℕ} [NeZero p] {x:ZMod p × ZMod p} :
    x ∈ dbZ p ↔ x.2 = 0 := by
  simp [dbZ]
@[simp] theorem tff {p:ℕ} [NeZero p] {x:ZMod p × ZMod p} :
    x ∈ dca p ↔ x.1 + x.2 = 0 := by
  simp [dca]
@[simp] theorem tfg {p:ℕ} [NeZero p] {x:ZMod p × ZMod p} :
    x ∈ dcb p ↔ x.1 = 0 := by
  simp [dcb]
@[simp] theorem tfh {p:ℕ} [NeZero p] {x:ZMod p × ZMod p} :
    x ∈ dcc p ↔ x.2 = 0 := by
  simp [dcc]
@[simp] theorem tfi {p:ℕ} [NeZero p] {x:ZMod p × ZMod p} :
    x ∈ dcd p ↔ 2 * x.1 + x.2 = 0 := by
  simp [dcd]
private theorem tfj (p:ℕ) [NeZero p] (f:ZMod p → ZMod p) :
    (Finset.univ.filter fun x:ZMod p × ZMod p => x.2 = f x.1).card = p := by
  calc
    (Finset.univ.filter fun x:ZMod p × ZMod p => x.2 = f x.1).card =
        (Finset.univ:Finset (ZMod p)).card := by
      refine Finset.card_bij (fun x _ => x.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb hab
        have ha':a.2 = f a.1:=(Finset.mem_filter.mp ha).2
        have hb':b.2 = f b.1:=(Finset.mem_filter.mp hb).2
        apply Prod.ext hab
        simp [ha',hb',hab]
      · intro u hu
        exact ⟨(u,f u),by simp,rfl⟩
    _ = p := by simp [ZMod.card]
private theorem tfk (p:ℕ) [NeZero p] (f:ZMod p → ZMod p) :
    (Finset.univ.filter fun x:ZMod p × ZMod p => x.1 = f x.2).card = p := by
  calc
    (Finset.univ.filter fun x:ZMod p × ZMod p => x.1 = f x.2).card =
        (Finset.univ:Finset (ZMod p)).card := by
      refine Finset.card_bij (fun x _ => x.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb hab
        have ha':a.1 = f a.2:=(Finset.mem_filter.mp ha).2
        have hb':b.1 = f b.2:=(Finset.mem_filter.mp hb).2
        apply Prod.ext
        · simp [ha',hb',hab]
        · exact hab
      · intro v hv
        exact ⟨(f v,v),by simp,rfl⟩
    _ = p := by simp [ZMod.card]
@[simp] theorem tfl (p:ℕ) [NeZero p] :
    (dbY p).card = p := by
  simpa [dbY] using tfk p (fun _ => 0)
@[simp] theorem tfm (p:ℕ) [NeZero p] :
    (dbZ p).card = p := by
  simpa [dbZ] using tfj p (fun _ => 0)
@[simp] theorem tfn (p:ℕ) [NeZero p] :
    (dca p).card = p := by
  simpa [dca,eq_neg_iff_add_eq_zero,add_comm] using
    tfj p (fun u => -u)
@[simp] theorem tfo (p:ℕ) [NeZero p] :
    (dcb p).card = p := by
  simpa [dcb] using tfk p (fun _ => 0)
@[simp] theorem tfp (p:ℕ) [NeZero p] :
    (dcc p).card = p := by
  simpa [dcc] using tfj p (fun _ => 0)
@[simp] theorem tfq (p:ℕ) [NeZero p] :
    (dcd p).card = p := by
  simpa [dcd,eq_neg_iff_add_eq_zero,add_comm] using
    tfj p (fun u => -(2 * u))
theorem tfr {p:ℕ} (x:ZMod p × ZMod p) :
    ((x.1 = 0 ∧ x.2 = 0) ∨
      (x.1 = 0 ∧ x.1 + x.2 = 0) ∨
      (x.2 = 0 ∧ x.1 + x.2 = 0)) ↔ x = (0,0) := by
  rcases x with ⟨u,v⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro (h | h | h)
    · exact h
    · exact ⟨h.1,by simpa [h.1] using h.2⟩
    · exact ⟨by simpa [h.1] using h.2,h.1⟩
  · rintro ⟨rfl,rfl⟩
    simp
theorem tfs {p:ℕ} (hp:p.Prime)
    (hjI:p ≠ 2) (x:ZMod p × ZMod p) :
    ((x.1 = 0 ∧ x.2 = 0) ∨
      (x.1 = 0 ∧ 2 * x.1 + x.2 = 0) ∨
      (x.2 = 0 ∧ 2 * x.1 + x.2 = 0)) ↔ x = (0,0) := by
  letI:Fact p.Prime:=⟨hp⟩
  have hoB:(2:ZMod p) ≠ 0 := by
    intro hph
    change ((2:ℕ):ZMod p) = 0 at hph
    have hds:p ∣ 2:=(ZMod.natCast_eq_zero_iff 2 p).mp hph
    have hp2:2 ≤ p:=hp.two_le
    have hjq:p ≤ 2:=Nat.le_of_dvd (by omega) hds
    omega
  rcases x with ⟨u,w⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro (h | h | h)
    · exact h
    · exact ⟨h.1,by simpa [h.1] using h.2⟩
    · refine ⟨?_,h.1⟩
      have:(2:ZMod p) * u = 0 := by simpa [h.1] using h.2
      exact (mul_eq_zero.mp this).resolve_left hoB
  · rintro ⟨rfl,rfl⟩
    simp
def dce (p:ℕ) [NeZero p]:Finset (ZMod p × ZMod p) :=
  dbY p ∪ dbZ p ∪ dca p
def dcf (p:ℕ) [NeZero p]:Finset (ZMod p × ZMod p) :=
  dcb p ∪ dcc p ∪ dcd p
theorem tft (p:ℕ) [NeZero p] :
    dbY p ∩ dbZ p = {(0,0)} := by
  ext x
  constructor
  · intro hx
    have hph:=(tfr x).mp
      (Or.inl ⟨tfd.mp (Finset.mem_inter.mp hx).1,
        tfe.mp (Finset.mem_inter.mp hx).2⟩)
    simpa using hph
  · intro hx
    have:x = (0,0) := by simpa using hx
    subst x
    simp
theorem tfu (p:ℕ) [NeZero p] :
    dbY p ∩ dca p = {(0,0)} := by
  ext x
  constructor
  · intro hx
    have hph:=(tfr x).mp
      (Or.inr (Or.inl ⟨tfd.mp (Finset.mem_inter.mp hx).1,
        tff.mp (Finset.mem_inter.mp hx).2⟩))
    simpa using hph
  · intro hx
    have:x = (0,0) := by simpa using hx
    subst x
    simp
theorem tfv (p:ℕ) [NeZero p] :
    dbZ p ∩ dca p = {(0,0)} := by
  ext x
  constructor
  · intro hx
    have hph:=(tfr x).mp
      (Or.inr (Or.inr ⟨tfe.mp (Finset.mem_inter.mp hx).1,
        tff.mp (Finset.mem_inter.mp hx).2⟩))
    simpa using hph
  · intro hx
    have:x = (0,0) := by simpa using hx
    subst x
    simp
theorem tfw (p:ℕ) [NeZero p]
    (hp:p.Prime) (hjI:p ≠ 2) :
    dcb p ∩ dcc p = {(0,0)} := by
  ext x
  constructor
  · intro hx
    have hph:=(tfs hp hjI x).mp
      (Or.inl ⟨tfg.mp (Finset.mem_inter.mp hx).1,
        tfh.mp (Finset.mem_inter.mp hx).2⟩)
    simpa using hph
  · intro hx
    have:x = (0,0) := by simpa using hx
    subst x
    simp
theorem tfx (p:ℕ) [NeZero p]
    (hp:p.Prime) (hjI:p ≠ 2) :
    dcb p ∩ dcd p = {(0,0)} := by
  ext x
  constructor
  · intro hx
    have hph:=(tfs hp hjI x).mp
      (Or.inr (Or.inl ⟨tfg.mp (Finset.mem_inter.mp hx).1,
        tfi.mp (Finset.mem_inter.mp hx).2⟩))
    simpa using hph
  · intro hx
    have:x = (0,0) := by simpa using hx
    subst x
    simp
theorem tfy (p:ℕ) [NeZero p]
    (hp:p.Prime) (hjI:p ≠ 2) :
    dcc p ∩ dcd p = {(0,0)} := by
  ext x
  constructor
  · intro hx
    have hph:=(tfs hp hjI x).mp
      (Or.inr (Or.inr ⟨tfh.mp (Finset.mem_inter.mp hx).1,
        tfi.mp (Finset.mem_inter.mp hx).2⟩))
    simpa using hph
  · intro hx
    have:x = (0,0) := by simpa using hx
    subst x
    simp
theorem tfz (p:ℕ) [NeZero p] :
    (dce p).card = 3 * p - 2 := by
  have hab:=Finset.card_union_add_card_inter (dbY p) (dbZ p)
  rw [tft] at hab
  simp only [tfl,tfm,Finset.card_singleton] at hab
  have hbx :
      (dbY p ∪ dbZ p) ∩ dca p = {(0,0)} := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_singleton]
    constructor
    · rintro ⟨h | h,hc⟩
      · have hx:x ∈ dbY p ∩ dca p :=
          Finset.mem_inter.mpr ⟨h,hc⟩
        simpa [tfu] using hx
      · have hx:x ∈ dbZ p ∩ dca p :=
          Finset.mem_inter.mpr ⟨h,hc⟩
        simpa [tfv] using hx
    · intro hx
      subst x
      simp
  have hby:=Finset.card_union_add_card_inter
    (dbY p ∪ dbZ p) (dca p)
  rw [hbx] at hby
  simp only [tfn,Finset.card_singleton] at hby
  change (dbY p ∪ dbZ p ∪ dca p).card = 3 * p - 2
  omega
theorem tfA (p:ℕ) [NeZero p]
    (hp:p.Prime) (hjI:p ≠ 2) :
    (dcf p).card = 3 * p - 2 := by
  have hab:=Finset.card_union_add_card_inter (dcb p) (dcc p)
  rw [tfw p hp hjI] at hab
  simp only [tfo,tfp,Finset.card_singleton] at hab
  have hbx :
      (dcb p ∪ dcc p) ∩ dcd p = {(0,0)} := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_singleton]
    constructor
    · rintro ⟨h | h,hc⟩
      · have hx:x ∈ dcb p ∩ dcd p :=
          Finset.mem_inter.mpr ⟨h,hc⟩
        simpa [tfx p hp hjI] using hx
      · have hx:x ∈ dcc p ∩ dcd p :=
          Finset.mem_inter.mpr ⟨h,hc⟩
        simpa [tfy p hp hjI] using hx
    · intro hx
      subst x
      simp
  have hby:=Finset.card_union_add_card_inter
    (dcb p ∪ dcc p) (dcd p)
  rw [hbx] at hby
  simp only [tfq,Finset.card_singleton] at hby
  change (dcb p ∪ dcc p ∪ dcd p).card = 3 * p - 2
  omega
def dcg {p:ℕ} {R:Type*} [One R] [Mul R]
    (qU qV qSum:R) (x:ZMod p × ZMod p):R :=
  (if x.1 = 0 then qU else 1) *
    (if x.2 = 0 then qV else 1) *
    (if x.1 + x.2 = 0 then qSum else 1)
def dch {p:ℕ} {R:Type*} [One R] [Mul R]
    (qU qW qLinear:R) (x:ZMod p × ZMod p):R :=
  (if x.1 = 0 then qU else 1) *
    (if x.2 = 0 then qW else 1) *
    (if 2 * x.1 + x.2 = 0 then qLinear else 1)
private theorem tfB
    {X R:Type*} [Fintype X] [CommRing R]
    (P:X → Prop) [DecidablePred P] (c:R) :
    (∑ x:X,if P x then c else 0) =
      ((Finset.univ.filter P).card:R) * c := by
  rw [Finset.sum_ite]
  simp
private theorem tfC
    {X R:Type*} [Fintype X] [CommRing R]
    (P₁ P₂ P₃:X → Prop)
    [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (q₁ q₂ q₃:R) (n₁ n₂ n₃:ℕ)
    (h₁:(Finset.univ.filter P₁).card = n₁)
    (h₂:(Finset.univ.filter P₂).card = n₂)
    (h₃:(Finset.univ.filter P₃).card = n₃)
    (h₁₂:(Finset.univ.filter fun x => P₁ x ∧ P₂ x).card = 1)
    (h₁₃:(Finset.univ.filter fun x => P₁ x ∧ P₃ x).card = 1)
    (h₂₃:(Finset.univ.filter fun x => P₂ x ∧ P₃ x).card = 1)
    (hpx:(Finset.univ.filter fun x => P₁ x ∧ P₂ x ∧ P₃ x).card = 1) :
    (∑ x:X,
        (if P₁ x then q₁ else 1) *
          (if P₂ x then q₂ else 1) *
          (if P₃ x then q₃ else 1)) =
      (Fintype.card X:R) +
        (n₁:R) * (q₁ - 1) +
        (n₂:R) * (q₂ - 1) +
        (n₃:R) * (q₃ - 1) +
        (q₁ - 1) * (q₂ - 1) +
        (q₁ - 1) * (q₃ - 1) +
        (q₂ - 1) * (q₃ - 1) +
        (q₁ - 1) * (q₂ - 1) * (q₃ - 1) := by
  classical
  have hjK (x:X) :
      (if P₁ x then q₁ else 1) *
          (if P₂ x then q₂ else 1) *
          (if P₃ x then q₃ else 1) =
        1 +
          (if P₁ x then q₁ - 1 else 0) +
          (if P₂ x then q₂ - 1 else 0) +
          (if P₃ x then q₃ - 1 else 0) +
          (if P₁ x ∧ P₂ x then (q₁ - 1) * (q₂ - 1) else 0) +
          (if P₁ x ∧ P₃ x then (q₁ - 1) * (q₃ - 1) else 0) +
          (if P₂ x ∧ P₃ x then (q₂ - 1) * (q₃ - 1) else 0) +
          (if P₁ x ∧ P₂ x ∧ P₃ x then
            (q₁ - 1) * (q₂ - 1) * (q₃ - 1) else 0) := by
    by_cases h₁x:P₁ x <;> by_cases h₂x:P₂ x <;> by_cases h₃x:P₃ x <;>
      simp [h₁x,h₂x,h₃x] <;> ring
  calc
    _ = ∑ x:X,
        (1 +
          (if P₁ x then q₁ - 1 else 0) +
          (if P₂ x then q₂ - 1 else 0) +
          (if P₃ x then q₃ - 1 else 0) +
          (if P₁ x ∧ P₂ x then (q₁ - 1) * (q₂ - 1) else 0) +
          (if P₁ x ∧ P₃ x then (q₁ - 1) * (q₃ - 1) else 0) +
          (if P₂ x ∧ P₃ x then (q₂ - 1) * (q₃ - 1) else 0) +
          (if P₁ x ∧ P₂ x ∧ P₃ x then
            (q₁ - 1) * (q₂ - 1) * (q₃ - 1) else 0)) := by
          exact Finset.sum_congr rfl fun x _ => hjK x
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      rw [tfB,tfB,tfB,
        tfB,tfB,tfB,
        tfB]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,h₁,h₂,h₃,
        h₁₂,h₁₃,h₂₃,hpx,Nat.cast_one,one_mul,mul_one]
@[simp] theorem tfD
    {p:ℕ} {R:Type*} [Monoid R] (qU qV qSum:R) :
    dcg qU qV qSum ((0,0):ZMod p × ZMod p) =
      qU * qV * qSum := by
  simp [dcg]
@[simp] theorem tfE
    {p:ℕ} {R:Type*} [Monoid R] (qU qW qLinear:R) :
    dch qU qW qLinear ((0,0):ZMod p × ZMod p) =
      qU * qW * qLinear := by
  simp [dch]
theorem tfF
    {R:Type*} [CommRing R] (p:ℕ) [NeZero p] (qU qV qSum:R) :
    (∑ x:ZMod p × ZMod p,dcg qU qV qSum x) =
      (p:R) ^ 2 - 3 * (p:R) + 2 +
        ((p:R) - 1) * (qU + qV + qSum) + qU * qV * qSum := by
  classical
  have h12 :
      (Finset.univ.filter fun x:ZMod p × ZMod p =>
        x.1 = 0 ∧ x.2 = 0).card = 1 := by
    have heq :
        (Finset.univ.filter fun x:ZMod p × ZMod p => x.1 = 0 ∧ x.2 = 0) =
          dbY p ∩ dbZ p := by
      ext x
      simp
    rw [heq,tft]
    simp
  have h13 :
      (Finset.univ.filter fun x:ZMod p × ZMod p =>
        x.1 = 0 ∧ x.1 + x.2 = 0).card = 1 := by
    have heq :
        (Finset.univ.filter fun x:ZMod p × ZMod p =>
          x.1 = 0 ∧ x.1 + x.2 = 0) =
          dbY p ∩ dca p := by
      ext x
      simp
    rw [heq,tfu]
    simp
  have h23 :
      (Finset.univ.filter fun x:ZMod p × ZMod p =>
        x.2 = 0 ∧ x.1 + x.2 = 0).card = 1 := by
    have heq :
        (Finset.univ.filter fun x:ZMod p × ZMod p =>
          x.2 = 0 ∧ x.1 + x.2 = 0) =
          dbZ p ∩ dca p := by
      ext x
      simp
    rw [heq,tfv]
    simp
  have haa :
      (Finset.univ.filter fun x:ZMod p × ZMod p =>
        x.1 = 0 ∧ x.2 = 0 ∧ x.1 + x.2 = 0).card = 1 := by
    have heq :
        (Finset.univ.filter fun x:ZMod p × ZMod p =>
          x.1 = 0 ∧ x.2 = 0 ∧ x.1 + x.2 = 0) = {(0,0)} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨hU,hV,_⟩
        exact Prod.ext hU hV
      · rintro rfl
        simp
    rw [heq]
    simp
  have hnp:=tfC
    (X:=ZMod p × ZMod p) (R:=R)
    (fun x => x.1 = 0) (fun x => x.2 = 0) (fun x => x.1 + x.2 = 0)
    qU qV qSum p p p
    (by simpa [dbY] using tfl p)
    (by simpa [dbZ] using tfm p)
    (by simpa [dca] using tfn p)
    h12 h13 h23 haa
  rw [show (∑ x:ZMod p × ZMod p,dcg qU qV qSum x) =
      ∑ x:ZMod p × ZMod p,
        (if x.1 = 0 then qU else 1) *
          (if x.2 = 0 then qV else 1) *
          (if x.1 + x.2 = 0 then qSum else 1) by
      rfl]
  rw [hnp]
  simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul]
  ring
theorem tfG
    {R:Type*} [CommRing R] (p:ℕ) [NeZero p]
    (hp:p.Prime) (hjI:p ≠ 2) (qU qW qLinear:R) :
    (∑ x:ZMod p × ZMod p,dch qU qW qLinear x) =
      (p:R) ^ 2 - 3 * (p:R) + 2 +
        ((p:R) - 1) * (qU + qW + qLinear) + qU * qW * qLinear := by
  classical
  have h12 :
      (Finset.univ.filter fun x:ZMod p × ZMod p =>
        x.1 = 0 ∧ x.2 = 0).card = 1 := by
    have heq :
        (Finset.univ.filter fun x:ZMod p × ZMod p => x.1 = 0 ∧ x.2 = 0) =
          dcb p ∩ dcc p := by
      ext x
      simp
    rw [heq,tfw p hp hjI]
    simp
  have h13 :
      (Finset.univ.filter fun x:ZMod p × ZMod p =>
        x.1 = 0 ∧ 2 * x.1 + x.2 = 0).card = 1 := by
    have heq :
        (Finset.univ.filter fun x:ZMod p × ZMod p =>
          x.1 = 0 ∧ 2 * x.1 + x.2 = 0) =
          dcb p ∩ dcd p := by
      ext x
      simp
    rw [heq,tfx p hp hjI]
    simp
  have h23 :
      (Finset.univ.filter fun x:ZMod p × ZMod p =>
        x.2 = 0 ∧ 2 * x.1 + x.2 = 0).card = 1 := by
    have heq :
        (Finset.univ.filter fun x:ZMod p × ZMod p =>
          x.2 = 0 ∧ 2 * x.1 + x.2 = 0) =
          dcc p ∩ dcd p := by
      ext x
      simp
    rw [heq,tfy p hp hjI]
    simp
  have haa :
      (Finset.univ.filter fun x:ZMod p × ZMod p =>
        x.1 = 0 ∧ x.2 = 0 ∧ 2 * x.1 + x.2 = 0).card = 1 := by
    have heq :
        (Finset.univ.filter fun x:ZMod p × ZMod p =>
          x.1 = 0 ∧ x.2 = 0 ∧ 2 * x.1 + x.2 = 0) = {(0,0)} := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨hU,hW,_⟩
        exact Prod.ext hU hW
      · rintro rfl
        simp
    rw [heq]
    simp
  have hnp:=tfC
    (X:=ZMod p × ZMod p) (R:=R)
    (fun x => x.1 = 0) (fun x => x.2 = 0) (fun x => 2 * x.1 + x.2 = 0)
    qU qW qLinear p p p
    (by simpa [dcb] using tfo p)
    (by simpa [dcc] using tfp p)
    (by simpa [dcd] using tfq p)
    h12 h13 h23 haa
  rw [show (∑ x:ZMod p × ZMod p,dch qU qW qLinear x) =
      ∑ x:ZMod p × ZMod p,
        (if x.1 = 0 then qU else 1) *
          (if x.2 = 0 then qW else 1) *
          (if 2 * x.1 + x.2 = 0 then qLinear else 1) by
      rfl]
  rw [hnp]
  simp only [Fintype.card_prod,ZMod.card,Nat.cast_mul]
  ring
end E7.An

-- WeightedLinearSieveFinite
namespace E7.An
open scoped BigOperators
open Finset
variable {ι:Type*}
def dcj {κ:Type*} (A B:κ → Type*) :
    ((∀ i,A i) × (∀ i,B i)) ≃ (∀ i,A i × B i) where
  toFun z i:=(z.1 i,z.2 i)
  invFun z:=(fun i ↦ (z i).1,fun i ↦ (z i).2)
  left_inv z := by
    apply Prod.ext <;> funext i <;> rfl
  right_inv z := by
    funext i
    exact Prod.ext rfl rfl
private theorem tfK
    (P₁ P₂ P₃:Prop) [Decidable P₁] [Decidable P₂] [Decidable P₃]
    (q₁ q₂ q₃:ℝ)
    (hkZ:0 ≤ q₁) (hla:q₁ ≤ 1)
    (hlb:0 ≤ q₂) (hlc:q₂ ≤ 1)
    (hld:0 ≤ q₃) (hlf:q₃ ≤ 1) :
    0 ≤ (if P₁ then q₁ else 1) *
        (if P₂ then q₂ else 1) *
        (if P₃ then q₃ else 1) ∧
      (if P₁ then q₁ else 1) *
        (if P₂ then q₂ else 1) *
        (if P₃ then q₃ else 1) ≤ 1 := by
  let a:ℝ:=if P₁ then q₁ else 1
  let b:ℝ:=if P₂ then q₂ else 1
  let c:ℝ:=if P₃ then q₃ else 1
  have ha0:0 ≤ a := by
    dsimp [a]
    split <;> simp_all
  have ha1:a ≤ 1 := by
    dsimp [a]
    split <;> simp_all
  have hb0:0 ≤ b := by
    dsimp [b]
    split <;> simp_all
  have hb1:b ≤ 1 := by
    dsimp [b]
    split <;> simp_all
  have hc0:0 ≤ c := by
    dsimp [c]
    split <;> simp_all
  have hc1:c ≤ 1 := by
    dsimp [c]
    split <;> simp_all
  change 0 ≤ a * b * c ∧ a * b * c ≤ 1
  exact ⟨mul_nonneg (mul_nonneg ha0 hb0) hc0,
    mul_le_one₀ (mul_le_one₀ ha1 hb0 hb1) hc0 hc1⟩
theorem tfL
    {p:ℕ} (qU qV qSum:ℝ)
    (hkK:0 ≤ qU) (hkL:qU ≤ 1)
    (hkN:0 ≤ qV) (hkO:qV ≤ 1)
    (hkI:0 ≤ qSum) (hkJ:qSum ≤ 1)
    (r:ZMod p × ZMod p) :
    0 ≤ dcg qU qV qSum r ∧
      dcg qU qV qSum r ≤ 1 := by
  exact tfK
    (r.1 = 0) (r.2 = 0) (r.1 + r.2 = 0)
    qU qV qSum hkK hkL hkN hkO hkI hkJ
theorem tfM
    {p:ℕ} (qU qW qLinear:ℝ)
    (hkK:0 ≤ qU) (hkL:qU ≤ 1)
    (hkP:0 ≤ qW) (hkQ:qW ≤ 1)
    (hkF:0 ≤ qLinear) (hkG:qLinear ≤ 1)
    (r:ZMod p × ZMod p) :
    0 ≤ dch qU qW qLinear r ∧
      dch qU qW qLinear r ≤ 1 := by
  exact tfK
    (r.1 = 0) (r.2 = 0) (2 * r.1 + r.2 = 0)
    qU qW qLinear hkK hkL hkP hkQ
    hkF hkG
theorem tfN
    {d:ℕ} (hd:0 < d) (a q r:ℕ) :
    (dbS d a (q * d) r).card = q := by
  let pred:ℕ → Prop:=fun n ↦ n % d = r % d
  have hjx:Function.Periodic pred d := by
    intro n
    simp [pred,Nat.add_mod_right]
  have hcZ:(q * d).count pred = q := by
    rw [Nat.count_eq_card_filter_range]
    calc
      ((range (q * d)).filter pred).card = (range q).card := by
        refine Finset.card_bij (fun n _ ↦ n / d) ?_ ?_ ?_
        · intro n hn
          have hiB:=(mem_filter.mp hn).1
          rw [mem_range] at hiB ⊢
          exact (Nat.div_lt_iff_lt_mul hd).2 hiB
        · intro n hn m hm hds
          have hir:=(mem_filter.mp hn).2
          have hhK:=(mem_filter.mp hm).2
          calc
            n = n % d + d * (n / d):=(Nat.mod_add_div n d).symm
            _ = m % d + d * (m / d) := by rw [hir,hhK,hds]
            _ = m:=Nat.mod_add_div m d
        · intro k hk
          let n:=d * k + r % d
          have hma:r % d < d:=Nat.mod_lt r hd
          have hip:n < q * d := by
            calc
              n = d * k + r % d:=rfl
              _ < d * k + d:=Nat.add_lt_add_left hma _
              _ = (k + 1) * d := by ring
              _ ≤ q * d :=
                Nat.mul_le_mul_right d (Nat.succ_le_iff.mpr (mem_range.mp hk))
          refine ⟨n,?_,?_⟩
          · rw [mem_filter]
            constructor
            · exact mem_range.mpr hip
            · simp [pred,n]
          · simp [n,Nat.mul_add_div hd,Nat.div_eq_of_lt hma]
      _ = q := by simp
  change ((Ico a (a + q * d)).filter pred).card = q
  rw [Nat.filter_Ico_card_eq_of_periodic]
  · exact hcZ
  · simpa [nsmul_eq_mul] using hjx.nsmul q
theorem tfO
    {d:ℕ} (hd:0 < d) (a X r:ℕ) :
    X / d ≤ (dbS d a X r).card := by
  have hnm :
      dbS d a ((X / d) * d) r ⊆
        dbS d a X r := by
    intro n hn
    rw [teT] at hn ⊢
    exact ⟨hn.1,lt_of_lt_of_le hn.2.1
      (Nat.add_le_add_left (Nat.div_mul_le_self X d) a),hn.2.2⟩
  calc
    X / d = (dbS d a ((X / d) * d) r).card :=
      (tfN hd a (X / d) r).symm
    _ ≤ (dbS d a X r).card:=card_le_card hnm
theorem tfP
    {d:ℕ} (hd:0 < d) (a X:ℕ) (r:ZMod d) :
    (X:ℝ) / d - 1 ≤ (dbT d a X r).card := by
  letI:NeZero d:=⟨hd.ne'⟩
  have hmK :
      dbT d a X r = dbS d a X r.val := by
    ext n
    simp only [teV,teT]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    calc
      (n:ZMod d) = r ↔
          (n:ZMod d) = (r.val:ZMod d) := by
            rw [ZMod.natCast_zmod_val]
      _ ↔ n % d = r.val % d :=
        ZMod.natCast_eq_natCast_iff' n r.val d
  have hif :
      X / d ≤ (dbT d a X r).card := by
    rw [hmK]
    exact tfO hd a X r.val
  have hhr:X < (X / d + 1) * d := by
    calc
      X = X % d + d * (X / d):=(Nat.mod_add_div X d).symm
      _ < d + d * (X / d) :=
        Nat.add_lt_add_right (Nat.mod_lt X hd) _
      _ = (X / d + 1) * d := by ring
  have hew :
      (X:ℝ) / d - 1 ≤ (X / d:ℕ) := by
    rw [sub_le_iff_le_add,div_le_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast hhr.le
  exact hew.trans (by exact_mod_cast hif)
theorem tfQ
    {d:ℕ} (hd:0 < d) (a X:ℕ) (r:ZMod d) :
    ((dbT d a X r).card:ℝ) ≤ (X:ℝ) / d + 1 := by
  have hif:=teW hd a X r
  calc
    ((dbT d a X r).card:ℝ) ≤
        ((X / d + 1:ℕ):ℝ) := by exact_mod_cast hif
    _ = ((X / d:ℕ):ℝ) + 1 := by push_cast; rfl
    _ ≤ (X:ℝ) / d + 1 := by
      gcongr
      exact Nat.cast_div_le
theorem tfR
    {d:ℕ} (hd:0 < d) (au Xu av Xv:ℕ)
    (r:ZMod d × ZMod d) :
    |((dbU d au Xu av Xv r).card:ℝ) -
        ((Xu:ℝ) / d) * ((Xv:ℝ) / d)| ≤
      (Xu:ℝ) / d + (Xv:ℝ) / d + 1 := by
  let A:ℝ:=(dbT d au Xu r.1).card
  let B:ℝ:=(dbT d av Xv r.2).card
  let a:ℝ:=(Xu:ℝ) / d
  let b:ℝ:=(Xv:ℝ) / d
  have ha0:0 ≤ a := by positivity
  have hb0:0 ≤ b := by positivity
  have hA0:0 ≤ A := by positivity
  have hB0:0 ≤ B := by positivity
  have ham:A ≤ a + 1 :=
    tfQ hd au Xu r.1
  have har:B ≤ b + 1 :=
    tfQ hd av Xv r.2
  have hak:a - 1 ≤ A :=
    tfP hd au Xu r.1
  have hao:b - 1 ≤ B :=
    tfP hd av Xv r.2
  have haj:|A - a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have han:|B - b| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [teY]
  push_cast
  change |A * B - a * b| ≤ a + b + 1
  calc
    |A * B - a * b| = |(A - a) * B + a * (B - b)| := by ring_nf
    _ ≤ |(A - a) * B| + |a * (B - b)|:=abs_add_le _ _
    _ = |A - a| * |B| + |a| * |B - b| := by
      rw [abs_mul,abs_mul]
    _ ≤ 1 * (b + 1) + a * 1 := by
      apply add_le_add
      · exact mul_le_mul haj
          (by simpa [abs_of_nonneg hB0] using har)
          (abs_nonneg B) zero_le_one
      · simpa [abs_of_nonneg ha0] using
          mul_le_mul_of_nonneg_left han ha0
    _ = a + b + 1 := by ring
theorem tfS
    {d:ℕ} [NeZero d] (hd:0 < d) (au Xu av Xv:ℕ)
    (h:ZMod d × ZMod d → ℝ)
    (hit:∀ r,0 ≤ h r) (hle:∀ r,h r ≤ 1) :
    |dbW d au Xu av Xv h -
        ((Xu:ℝ) / d) * ((Xv:ℝ) / d) * (∑ r,h r)| ≤
      ((Xu:ℝ) / d + (Xv:ℝ) / d + 1) *
        (dbX d h).card := by
  rw [tfa]
  let E:ℝ:=(Xu:ℝ) / d + (Xv:ℝ) / d + 1
  have hE0:0 ≤ E := by positivity
  have hjK (r:ZMod d × ZMod d) :
      |((dbU d au Xu av Xv r).card:ℝ) -
          ((Xu:ℝ) / d) * ((Xv:ℝ) / d)| * h r ≤
        E * if h r = 0 then 0 else 1 := by
    by_cases hr:h r = 0
    · simp [hr]
    · simp only [if_neg hr]
      exact mul_le_mul
        (tfR hd au Xu av Xv r)
        (hle r) (hit r) hE0
  calc
    |(∑ r,((dbU d au Xu av Xv r).card:ℝ) * h r) -
        ((Xu:ℝ) / d) * ((Xv:ℝ) / d) * (∑ r,h r)| =
      |∑ r,((((dbU d au Xu av Xv r).card:ℝ) -
          ((Xu:ℝ) / d) * ((Xv:ℝ) / d)) * h r)| := by
        congr 1
        rw [mul_sum,← sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro r _
        ring
    _ ≤ ∑ r,|(((dbU d au Xu av Xv r).card:ℝ) -
          ((Xu:ℝ) / d) * ((Xv:ℝ) / d)) * h r| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ r,|((dbU d au Xu av Xv r).card:ℝ) -
          ((Xu:ℝ) / d) * ((Xv:ℝ) / d)| * h r := by
        apply Finset.sum_congr rfl
        intro r _
        rw [abs_mul,abs_of_nonneg (hit r)]
    _ ≤ ∑ r,E * if h r = 0 then 0 else 1 :=
      sum_le_sum fun r _ ↦ hjK r
    _ = E * (dbX d h).card := by
      rw [← mul_sum]
      congr 1
      simpa [dbX] using
        (Finset.sum_boole (R:=ℝ) (fun r => h r ≠ 0)
          (univ:Finset (ZMod d × ZMod d)))
def dcl {P:Finset ℕ} (T:Finset P):ℕ :=
  ∏ p:T,((p:P):ℕ)
theorem tfT
    {P:Finset ℕ} (T:Finset P) (p:T) :
    (((p:T):P):ℕ) ∣ dcl T := by
  exact Finset.dvd_prod_of_mem
    (fun q:T ↦ (((q:T):P):ℕ)) (mem_univ p)
theorem tfU
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    (T:Finset P) :
    0 < dcl T := by
  unfold dcl
  exact Finset.prod_pos fun p _ ↦
    (hkl p.val.val p.val.property).pos
theorem tfV
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    (T:Finset P) :
    Pairwise (Function.onFun Nat.Coprime
      fun p:T ↦ (((p:T):P):ℕ)) := by
  intro p q hpq
  apply (Nat.coprime_primes
    (hkl p.val.val p.val.property)
    (hkl q.val.val q.val.property)).2
  intro hkd
  exact hpq (Subtype.ext (Subtype.ext hkd))
noncomputable def dcm
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    (T:Finset P) :
    (ZMod (dcl T) × ZMod (dcl T)) ≃
      (∀ p:T,ZMod (((p:T):P):ℕ) ×
        ZMod (((p:T):P):ℕ)) :=
  (Equiv.prodCongr
      (ZMod.prodEquivPi
        (fun p:T ↦ (((p:T):P):ℕ))
        (tfV hkl T)).toEquiv
      (ZMod.prodEquivPi
        (fun p:T ↦ (((p:T):P):ℕ))
        (tfV hkl T)).toEquiv).trans
    (dcj
      (fun p:T ↦ ZMod (((p:T):P):ℕ))
      (fun p:T ↦ ZMod (((p:T):P):ℕ)))
@[simp] theorem tfW
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    (T:Finset P)
    (r:ZMod (dcl T) × ZMod (dcl T))
    (p:T) :
    dcm hkl T r p =
      (ZMod.castHom (tfT T p)
          (ZMod (((p:T):P):ℕ)) r.1,
        ZMod.castHom (tfT T p)
          (ZMod (((p:T):P):ℕ)) r.2) := by
  unfold dcm dcj
  apply Prod.ext
  · exact ZMod.prodEquivPi_apply
      (fun q:T ↦ (((q:T):P):ℕ))
      (tfV hkl T) r.1 p
  · exact ZMod.prodEquivPi_apply
      (fun q:T ↦ (((q:T):P):ℕ))
      (tfV hkl T) r.2 p
noncomputable def dcn
    {P:Finset ℕ}
    (T:Finset P)
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (r:ZMod (dcl T) × ZMod (dcl T)):ℝ :=
  ∏ p:T,
    ell p
      (ZMod.castHom (tfT T p)
          (ZMod (((p:T):P):ℕ)) r.1,
        ZMod.castHom (tfT T p)
          (ZMod (((p:T):P):ℕ)) r.2)
theorem tfX
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    (T:Finset P)
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (r:ZMod (dcl T) × ZMod (dcl T)) :
    dcn T ell r =
      ∏ p:T,ell p (dcm hkl T r p) := by
  classical
  apply Finset.prod_congr rfl
  intro p _
  rw [tfW]
theorem tfY
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    (T:Finset P)
    [NeZero (dcl T)]
    [∀ p:T,NeZero ((((p:T):P):ℕ))]
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ) :
    (∑ r:ZMod (dcl T) × ZMod (dcl T),
        dcn T ell r) =
      ∏ p:T,
        ∑ z:ZMod (((p:T):P):ℕ) ×
            ZMod (((p:T):P):ℕ),ell p z := by
  classical
  calc
    (∑ r:ZMod (dcl T) × ZMod (dcl T),
        dcn T ell r) =
      ∑ r:ZMod (dcl T) × ZMod (dcl T),
        ∏ p:T,ell p (dcm hkl T r p) := by
          apply Finset.sum_congr rfl
          intro r _
          exact tfX hkl T ell r
    _ = ∑ z:(∀ p:T,
          ZMod (((p:T):P):ℕ) ×
            ZMod (((p:T):P):ℕ)),
        ∏ p:T,ell p (z p) :=
      (dcm hkl T).sum_comp
        (fun z ↦ ∏ p:T,ell p (z p))
    _ = _:=(Fintype.prod_sum (fun p:T ↦ ell p)).symm
theorem tfZ
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    (T:Finset P)
    [NeZero (dcl T)]
    [∀ p:T,NeZero ((((p:T):P):ℕ))]
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ) :
    (dbX (dcl T)
      (dcn T ell)).card ≤
        ∏ p:T,
          (dbX (((p:T):P):ℕ)
            (ell p)).card := by
  classical
  let targets:∀ p:T,
      Finset (ZMod (((p:T):P):ℕ) ×
        ZMod (((p:T):P):ℕ)) :=
    fun p ↦ dbX (((p:T):P):ℕ) (ell p)
  have hcB :
      (dbX (dcl T)
        (dcn T ell)).card ≤
          (Fintype.piFinset targets).card := by
    refine Finset.card_le_card_of_injOn
      (dcm hkl T) ?_ ?_
    · intro r hr
      change dcm hkl T r ∈ Fintype.piFinset targets
      rw [Fintype.mem_piFinset]
      intro p
      rw [tfb]
      have hkn :
          (∏ q:T,ell q (dcm hkl T r q)) ≠ 0 := by
        rw [← tfX hkl T ell r]
        exact tfb.mp hr
      exact (Finset.prod_ne_zero_iff.mp hkn) p (mem_univ p)
    · intro r _ s _ hrs
      exact (dcm hkl T).injective hrs
  simpa [targets] using hcB
noncomputable def dco
    {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (p:P):ℝ :=
  (∑ z:ZMod (p:ℕ) × ZMod (p:ℕ),ell p z) /
    (p:ℝ) ^ 2
noncomputable def dcp
    {P:Finset ℕ} (T:Finset P)
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (x:ℕ × ℕ):ℝ :=
  ∏ p:T,ell p
    ((x.1:ZMod ((p:P):ℕ)),
      (x.2:ZMod ((p:P):ℕ)))
noncomputable def dcq
    {P:Finset ℕ} (T:Finset P)
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (X:ℕ):ℝ :=
  ∑ x ∈ Ico X (2 * X) ×ˢ Icc 1 (8 * X),
    dcp T ell x
theorem tga
    {P:Finset ℕ} (T:Finset P)
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (u v:ℕ) :
    dcn T ell
        ((u:ZMod (dcl T)),
          (v:ZMod (dcl T))) =
      dcp T ell (u,v) := by
  classical
  unfold dcn dcp
  apply Finset.prod_congr rfl
  intro p _
  simp
theorem tgb
    {P:Finset ℕ} (T:Finset P)
    [NeZero (dcl T)]
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (X:ℕ) :
    dcq T ell X =
      dbW (dcl T) X X 1 (8 * X)
        (dcn T ell) := by
  unfold dcq dbW
  apply Finset.sum_congr
  · ext x
    simp only [mem_product,mem_Ico,mem_Icc]
    omega
  · intro x _
    exact (tga T ell x.1 x.2).symm
theorem tgc
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    [∀ p:P,NeZero (p:ℕ)]
    (T:Finset P)
    [NeZero (dcl T)]
    [∀ p:T,NeZero ((((p:T):P):ℕ))]
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (hnD:∀ p:P,
      (dbX (p:ℕ) (ell p)).card ≤ 3 * (p:ℕ)) :
    (dbX (dcl T)
      (dcn T ell)).card ≤
        3 ^ T.card * dcl T := by
  calc
    (dbX (dcl T)
        (dcn T ell)).card ≤
      ∏ p:T,
        (dbX (((p:T):P):ℕ)
          (ell p)).card :=
      tfZ hkl T ell
    _ ≤ ∏ p:T,3 * (((p:T):P):ℕ) := by
      exact Finset.prod_le_prod' fun p _ ↦ hnD p
    _ = 3 ^ T.card * dcl T := by
      rw [Finset.prod_mul_distrib]
      simp [dcl]
theorem tgd
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    [∀ p:P,NeZero (p:ℕ)]
    (T:Finset P)
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (X:ℕ) :
    ((X:ℝ) / dcl T) *
        ((8 * X:ℕ):ℝ) / dcl T *
        (∏ p:T,
          ∑ z:ZMod (((p:T):P):ℕ) ×
              ZMod (((p:T):P):ℕ),ell p z) =
      8 * (X:ℝ) ^ 2 *
        ∏ p:T,dco ell p := by
  have hhP:(dcl T:ℝ) ≠ 0 := by
    exact_mod_cast (tfU hkl T).ne'
  unfold dco
  rw [Finset.prod_div_distrib,Finset.prod_pow]
  have hcD :
      (∏ p:T,(((p:T):P):ℝ)) =
        (dcl T:ℝ) := by
    simp [dcl]
  rw [hcD]
  push_cast
  field_simp
theorem tge
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    [∀ p:P,NeZero (p:ℕ)]
    (T:Finset P)
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (hdA:∀ (p:P) z,0 ≤ ell p z)
    (hdB:∀ (p:P) z,ell p z ≤ 1)
    (hnD:∀ p:P,
      (dbX (p:ℕ) (ell p)).card ≤ 3 * (p:ℕ))
    (X:ℕ) :
    |dcq T ell X -
        8 * (X:ℝ) ^ 2 *
          ∏ p:T,dco ell p| ≤
      (3:ℝ) ^ T.card *
        (9 * (X:ℝ) + dcl T) := by
  letI:NeZero (dcl T) :=
    ⟨(tfU hkl T).ne'⟩
  letI:∀ p:T,NeZero ((((p:T):P):ℕ)) :=
    fun p ↦ inferInstance
  have hku :
      ∀ r:ZMod (dcl T) × ZMod (dcl T),
        0 ≤ dcn T ell r := by
    intro r
    unfold dcn
    exact Finset.prod_nonneg fun p _ ↦ hdA p _
  have hkv :
      ∀ r:ZMod (dcl T) × ZMod (dcl T),
        dcn T ell r ≤ 1 := by
    intro r
    unfold dcn
    exact Finset.prod_le_one
      (fun p _ ↦ hdA p _) (fun p _ ↦ hdB p _)
  have hjx :=
    tfS
      (tfU hkl T) X X 1 (8 * X)
      (dcn T ell) hku hkv
  rw [← tgb T ell X,
    tfY hkl T ell] at hjx
  have hht :
      ((X:ℝ) / dcl T) *
          (((8 * X:ℕ):ℝ) / dcl T) *
          (∏ p:T,
            ∑ z:ZMod (((p:T):P):ℕ) ×
                ZMod (((p:T):P):ℕ),ell p z) =
        8 * (X:ℝ) ^ 2 *
          ∏ p:T,dco ell p := by
    calc
      ((X:ℝ) / dcl T) *
          (((8 * X:ℕ):ℝ) / dcl T) *
          (∏ p:T,
            ∑ z:ZMod (((p:T):P):ℕ) ×
                ZMod (((p:T):P):ℕ),ell p z) =
        ((X:ℝ) / dcl T) *
          ((8 * X:ℕ):ℝ) / dcl T *
          (∏ p:T,
            ∑ z:ZMod (((p:T):P):ℕ) ×
                ZMod (((p:T):P):ℕ),ell p z) := by ring
      _ = _:=tgd hkl T ell X
  rw [hht] at hjx
  have hnE :=
    tgc
      hkl T ell hnD
  have hnF :
      ((dbX (dcl T)
        (dcn T ell)).card:ℝ) ≤
          (3:ℝ) ^ T.card * dcl T := by
    exact_mod_cast hnE
  have hcJ:0 ≤
      (X:ℝ) / dcl T +
        ((8 * X:ℕ):ℝ) / dcl T + 1 := by
    positivity
  calc
    |dcq T ell X -
        8 * (X:ℝ) ^ 2 *
          ∏ p:T,dco ell p| ≤
      ((X:ℝ) / dcl T +
        ((8 * X:ℕ):ℝ) / dcl T + 1) *
          (dbX (dcl T)
            (dcn T ell)).card:=hjx
    _ ≤ ((X:ℝ) / dcl T +
        ((8 * X:ℕ):ℝ) / dcl T + 1) *
          ((3:ℝ) ^ T.card * dcl T) :=
      mul_le_mul_of_nonneg_left hnF hcJ
    _ = (3:ℝ) ^ T.card *
        (9 * (X:ℝ) + dcl T) := by
      have hhP:(dcl T:ℝ) ≠ 0 := by
        exact_mod_cast (tfU hkl T).ne'
      push_cast
      field_simp
      ring
noncomputable def dcr
    {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
    (w:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (p:P):ℝ :=
  (∑ z:ZMod (p:ℕ) × ZMod (p:ℕ),w p z) /
    (p:ℝ) ^ 2
noncomputable def dcs
    {P:Finset ℕ}
    (f:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (x:ℕ × ℕ) (p:P):ℝ :=
  f p ((x.1:ZMod (p:ℕ)),(x.2:ZMod (p:ℕ)))
noncomputable def dct
    {P:Finset ℕ}
    (w:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (X:ℕ):ℝ :=
  ∑ x ∈ Ico X (2 * X) ×ˢ Icc 1 (8 * X),
    ∏ p:P,dcs w x p
theorem tgf
    {P:Finset ℕ}
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (X m:ℕ) :
    (∑ x ∈ Ico X (2 * X) ×ˢ Icc 1 (8 * X),
        dbQ univ (dcs ell x) m) =
      ∑ k ∈ range m,
        ∑ T ∈ (univ:Finset P).powersetCard k,
          (-1:ℝ) ^ k * dcq T ell X := by
  unfold dbQ dbP
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_sum]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [← mul_sum]
  congr 1
  unfold dcq dcp dcs
  apply Finset.sum_congr rfl
  intro x _
  exact (Finset.prod_attach T
    (fun p ↦ ell p
      ((x.1:ZMod (p:ℕ)),(x.2:ZMod (p:ℕ))))).symm
theorem tgg
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    [∀ p:P,NeZero (p:ℕ)]
    (w ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (hcQ:∀ (p:P) z,w p z + ell p z = 1)
    (p:P) :
    dcr w p + dco ell p = 1 := by
  have hjh:0 < (p:ℝ) := by
    exact_mod_cast (hkl p p.property).pos
  have hp0:(p:ℝ) ^ 2 ≠ 0 := by
    positivity
  unfold dcr dco
  rw [← add_div]
  have hnp :
      (∑ z:ZMod (p:ℕ) × ZMod (p:ℕ),w p z) +
          ∑ z:ZMod (p:ℕ) × ZMod (p:ℕ),ell p z =
        (p:ℝ) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ z:ZMod (p:ℕ) × ZMod (p:ℕ),
          (w p z + ell p z)) = ∑ _z,(1:ℝ) := by
            apply Finset.sum_congr rfl
            intro z _
            exact hcQ p z
      _ = (p:ℝ) ^ 2 := by
        simp [ZMod.card,pow_two]
  rw [hnp,div_self hp0]
theorem tgh
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    [∀ p:P,NeZero (p:ℕ)]
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (hdA:∀ (p:P) z,0 ≤ ell p z)
    (hdB:∀ (p:P) z,ell p z ≤ 1)
    (p:P) :
    0 ≤ dco ell p ∧ dco ell p ≤ 1 := by
  have hjh:0 < (p:ℝ) := by
    exact_mod_cast (hkl p p.property).pos
  have hp2:0 < (p:ℝ) ^ 2 := by positivity
  unfold dco
  constructor
  · exact div_nonneg (sum_nonneg fun z _ ↦ hdA p z) hp2.le
  · rw [div_le_one hp2]
    calc
      (∑ z:ZMod (p:ℕ) × ZMod (p:ℕ),ell p z) ≤
          ∑ _z,(1:ℝ) :=
        sum_le_sum fun z _ ↦ hdB p z
      _ = (p:ℝ) ^ 2 := by simp [ZMod.card,pow_two]
theorem tgi
    {P:Finset ℕ}
    (w ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (hcQ:∀ (p:P) z,w p z + ell p z = 1)
    (hdA:∀ (p:P) z,0 ≤ ell p z)
    (hdB:∀ (p:P) z,ell p z ≤ 1)
    (x:ℕ × ℕ) (R:ℕ) :
    (∏ p:P,dcs w x p) ≤
      dbQ univ (dcs ell x) (2 * R + 1) := by
  have hkn :
      (∏ p:P,dcs w x p) =
        ∏ p ∈ (univ:Finset P),(1 - dcs ell x p) := by
    apply Finset.prod_congr rfl
    intro p _
    unfold dcs
    linarith [hcQ p
      ((x.1:ZMod (p:ℕ)),(x.2:ZMod (p:ℕ)))]
  rw [hkn]
  exact teQ (univ:Finset P)
    (dcs ell x)
    (fun p _ ↦ hdA p _)
    (fun p _ ↦ hdB p _) R
theorem tgj
    {P:Finset ℕ} (mu:P → ℝ) (k:ℕ) :
    (∑ T ∈ (univ:Finset P).powersetCard k,
        ∏ p:T,mu p) =
      dbP (univ:Finset P) mu k := by
  unfold dbP
  apply Finset.sum_congr rfl
  intro T _
  exact Finset.prod_attach T mu
theorem tgk
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    [∀ p:P,NeZero (p:ℕ)]
    (w ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (hcQ:∀ (p:P) z,w p z + ell p z = 1)
    (hdA:∀ (p:P) z,0 ≤ ell p z)
    (hdB:∀ (p:P) z,ell p z ≤ 1)
    (hnD:∀ p:P,
      (dbX (p:ℕ) (ell p)).card ≤ 3 * (p:ℕ))
    (X R:ℕ) :
    dct w X ≤
      8 * (X:ℝ) ^ 2 * (∏ p:P,dcr w p) +
        8 * (X:ℝ) ^ 2 *
          ((∑ p:P,dco ell p) ^ (2 * R + 1) /
            ((2 * R + 1).factorial:ℝ)) +
        ∑ k ∈ range (2 * R + 1),
          ∑ T ∈ (univ:Finset P).powersetCard k,
            (3:ℝ) ^ T.card *
              (9 * (X:ℝ) + dcl T) := by
  let mu:P → ℝ:=fun p ↦ dco ell p
  let box:Finset (ℕ × ℕ) :=
    Ico X (2 * X) ×ˢ Icc 1 (8 * X)
  have hco :
      dct w X ≤
        ∑ x ∈ box,
          dbQ univ (dcs ell x)
            (2 * R + 1) := by
    unfold dct
    exact sum_le_sum fun x _ ↦
      tgi
        w ell hcQ hdA hdB x R
  have hdr (T:Finset P) :
      |dcq T ell X -
          8 * (X:ℝ) ^ 2 * ∏ p:T,mu p| ≤
        (3:ℝ) ^ T.card *
          (9 * (X:ℝ) + dcl T) := by
    exact tge
      hkl T ell hdA hdB hnD X
  have hmP (k:ℕ) (T:Finset P) :
      (-1:ℝ) ^ k * dcq T ell X ≤
        (-1:ℝ) ^ k *
            (8 * (X:ℝ) ^ 2 * ∏ p:T,mu p) +
          (3:ℝ) ^ T.card *
            (9 * (X:ℝ) + dcl T) := by
    have hdq :
        (-1:ℝ) ^ k *
            (dcq T ell X -
              8 * (X:ℝ) ^ 2 * ∏ p:T,mu p) ≤
          (3:ℝ) ^ T.card *
            (9 * (X:ℝ) + dcl T) := by
      calc
        (-1:ℝ) ^ k *
            (dcq T ell X -
              8 * (X:ℝ) ^ 2 * ∏ p:T,mu p) ≤
          |(-1:ℝ) ^ k *
            (dcq T ell X -
              8 * (X:ℝ) ^ 2 * ∏ p:T,mu p)| :=
            le_abs_self _
        _ = |dcq T ell X -
              8 * (X:ℝ) ^ 2 * ∏ p:T,mu p| := by
            rw [abs_mul]
            simp
        _ ≤ _:=hdr T
    calc
      (-1:ℝ) ^ k * dcq T ell X =
          (-1:ℝ) ^ k *
              (8 * (X:ℝ) ^ 2 * ∏ p:T,mu p) +
            (-1:ℝ) ^ k *
              (dcq T ell X -
                8 * (X:ℝ) ^ 2 * ∏ p:T,mu p) := by ring
      _ ≤ _:=add_le_add_right hdq _
  have hoz :
      (∑ x ∈ box,
          dbQ univ (dcs ell x)
            (2 * R + 1)) ≤
        8 * (X:ℝ) ^ 2 *
            dbQ univ mu (2 * R + 1) +
          ∑ k ∈ range (2 * R + 1),
            ∑ T ∈ (univ:Finset P).powersetCard k,
              (3:ℝ) ^ T.card *
                (9 * (X:ℝ) + dcl T) := by
    rw [show (∑ x ∈ box,
        dbQ univ (dcs ell x)
          (2 * R + 1)) =
      ∑ k ∈ range (2 * R + 1),
        ∑ T ∈ (univ:Finset P).powersetCard k,
          (-1:ℝ) ^ k * dcq T ell X by
      exact tgf
        ell X (2 * R + 1)]
    calc
      (∑ k ∈ range (2 * R + 1),
          ∑ T ∈ (univ:Finset P).powersetCard k,
            (-1:ℝ) ^ k * dcq T ell X) ≤
        ∑ k ∈ range (2 * R + 1),
          ∑ T ∈ (univ:Finset P).powersetCard k,
            ((-1:ℝ) ^ k *
                (8 * (X:ℝ) ^ 2 * ∏ p:T,mu p) +
              (3:ℝ) ^ T.card *
                (9 * (X:ℝ) + dcl T)) :=
          sum_le_sum fun k _ ↦ sum_le_sum fun T _ ↦ hmP k T
      _ = 8 * (X:ℝ) ^ 2 *
            dbQ univ mu (2 * R + 1) +
          ∑ k ∈ range (2 * R + 1),
            ∑ T ∈ (univ:Finset P).powersetCard k,
              (3:ℝ) ^ T.card *
                (9 * (X:ℝ) + dcl T) := by
          simp_rw [sum_add_distrib]
          congr 1
          unfold dbQ
          rw [mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          calc
            (∑ T ∈ (univ:Finset P).powersetCard k,
                (-1:ℝ) ^ k *
                  (8 * (X:ℝ) ^ 2 * ∏ p:T,mu p)) =
              (8 * (X:ℝ) ^ 2 * (-1:ℝ) ^ k) *
                ∑ T ∈ (univ:Finset P).powersetCard k,
                  ∏ p:T,mu p := by
                    rw [mul_sum]
                    apply Finset.sum_congr rfl
                    intro T _
                    ring
            _ = 8 * (X:ℝ) ^ 2 *
                ((-1:ℝ) ^ k *
                  dbP univ mu k) := by
                    rw [tgj]
                    ring
  have hhV:∀ p ∈ (univ:Finset P),0 ≤ mu p :=
    fun p _ ↦ (tgh
      hkl ell hdA hdB p).1
  have hhW:∀ p ∈ (univ:Finset P),mu p ≤ 1 :=
    fun p _ ↦ (tgh
      hkl ell hdA hdB p).2
  have hmy :=
    teS
      (univ:Finset P) mu hhV hhW R
  have hhE :
      (∏ p ∈ (univ:Finset P),(1 - mu p)) =
        ∏ p:P,dcr w p := by
    apply Finset.prod_congr rfl
    intro p _
    dsimp [mu]
    linarith [tgg
      hkl w ell hcQ p]
  have hmx :
      dbQ univ mu (2 * R + 1) ≤
        (∏ p:P,dcr w p) +
          (∑ p:P,dco ell p) ^ (2 * R + 1) /
            ((2 * R + 1).factorial:ℝ) := by
    rw [← hhE]
    dsimp [mu] at hmy ⊢
    linarith
  calc
    dct w X ≤
        ∑ x ∈ box,
          dbQ univ (dcs ell x)
            (2 * R + 1):=hco
    _ ≤ 8 * (X:ℝ) ^ 2 *
            dbQ univ mu (2 * R + 1) +
          ∑ k ∈ range (2 * R + 1),
            ∑ T ∈ (univ:Finset P).powersetCard k,
              (3:ℝ) ^ T.card *
                (9 * (X:ℝ) + dcl T):=hoz
    _ ≤ 8 * (X:ℝ) ^ 2 *
            ((∏ p:P,dcr w p) +
              (∑ p:P,dco ell p) ^ (2 * R + 1) /
                ((2 * R + 1).factorial:ℝ)) +
          ∑ k ∈ range (2 * R + 1),
            ∑ T ∈ (univ:Finset P).powersetCard k,
              (3:ℝ) ^ T.card *
                (9 * (X:ℝ) + dcl T) := by
          gcongr
    _ = _ := by ring
noncomputable def dcu
    {P:Finset ℕ} (qU qV qSum:ℕ → ℝ)
    (p:P) (z:ZMod (p:ℕ) × ZMod (p:ℕ)):ℝ :=
  dcg (qU p) (qV p) (qSum p) z
noncomputable def dcv
    {P:Finset ℕ} (qU qV qSum:ℕ → ℝ)
    (p:P) (z:ZMod (p:ℕ) × ZMod (p:ℕ)):ℝ :=
  1 - dcu qU qV qSum p z
noncomputable def dcw
    {P:Finset ℕ} (qU qW qLinear:ℕ → ℝ)
    (p:P) (z:ZMod (p:ℕ) × ZMod (p:ℕ)):ℝ :=
  dch (qU p) (qW p) (qLinear p) z
noncomputable def dcx
    {P:Finset ℕ} (qU qW qLinear:ℕ → ℝ)
    (p:P) (z:ZMod (p:ℕ) × ZMod (p:ℕ)):ℝ :=
  1 - dcw qU qW qLinear p z
theorem tgl
    {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
    (qU qV qSum:ℕ → ℝ) (p:P) :
    dbX (p:ℕ)
        (dcv qU qV qSum p) ⊆
      dce (p:ℕ) := by
  intro z hz
  rw [tfb] at hz
  by_contra hbO
  have hU:z.1 ≠ 0 := by
    intro h
    exact hbO (by simp [dce,dbY,h])
  have hV:z.2 ≠ 0 := by
    intro h
    exact hbO (by simp [dce,dbZ,h])
  have hbf:z.1 + z.2 ≠ 0 := by
    intro h
    exact hbO (by simp [dce,dca,h])
  apply hz
  simp [dcv,dcu,
    dcg,hU,hV,hbf]
theorem tgm
    {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
    (qU qV qSum:ℕ → ℝ) (p:P) :
    (dbX (p:ℕ)
      (dcv qU qV qSum p)).card ≤ 3 * (p:ℕ) := by
  calc
    (dbX (p:ℕ)
        (dcv qU qV qSum p)).card ≤
      (dce (p:ℕ)).card :=
        card_le_card
          (tgl qU qV qSum p)
    _ = 3 * (p:ℕ) - 2:=tfz (p:ℕ)
    _ ≤ 3 * (p:ℕ):=Nat.sub_le _ _
theorem tgn
    {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
    (qU qW qLinear:ℕ → ℝ) (p:P) :
    dbX (p:ℕ)
        (dcx qU qW qLinear p) ⊆
      dcf (p:ℕ) := by
  intro z hz
  rw [tfb] at hz
  by_contra hbO
  have hU:z.1 ≠ 0 := by
    intro h
    exact hbO (by simp [dcf,dcb,h])
  have hW:z.2 ≠ 0 := by
    intro h
    exact hbO (by simp [dcf,dcc,h])
  have haF:2 * z.1 + z.2 ≠ 0 := by
    intro h
    exact hbO (by simp [dcf,dcd,h])
  apply hz
  simp [dcx,dcw,
    dch,hU,hW,haF]
theorem tgo
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    (hiF:∀ p ∈ P,p ≠ 2)
    [∀ p:P,NeZero (p:ℕ)]
    (qU qW qLinear:ℕ → ℝ) (p:P) :
    (dbX (p:ℕ)
      (dcx qU qW qLinear p)).card ≤ 3 * (p:ℕ) := by
  calc
    (dbX (p:ℕ)
        (dcx qU qW qLinear p)).card ≤
      (dcf (p:ℕ)).card :=
        card_le_card
          (tgn qU qW qLinear p)
    _ = 3 * (p:ℕ) - 2 :=
      tfA (p:ℕ)
        (hkl p p.property) (hiF p p.property)
    _ ≤ 3 * (p:ℕ):=Nat.sub_le _ _
theorem tgp
    {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
    (qU qV qSum:ℕ → ℝ) (p:P) :
    dcr
        (dcu (P:=P) qU qV qSum) p =
      ((p:ℝ) ^ 2 - 3 * (p:ℝ) + 2 +
        ((p:ℝ) - 1) * (qU p + qV p + qSum p) +
        qU p * qV p * qSum p) / (p:ℝ) ^ 2 := by
  unfold dcr dcu
  rw [tfF]
theorem tgq
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    (hiF:∀ p ∈ P,p ≠ 2)
    [∀ p:P,NeZero (p:ℕ)]
    (qU qW qLinear:ℕ → ℝ) (p:P) :
    dcr
        (dcw (P:=P) qU qW qLinear) p =
      ((p:ℝ) ^ 2 - 3 * (p:ℝ) + 2 +
        ((p:ℝ) - 1) * (qU p + qW p + qLinear p) +
        qU p * qW p * qLinear p) / (p:ℝ) ^ 2 := by
  unfold dcr dcw
  rw [tfG (p:ℕ)
    (hkl p p.property) (hiF p p.property)]
end E7.An

-- WeightedLinearSieveCutoff
namespace E7.An
open scoped BigOperators
open Finset
theorem tgr
    {P:Finset ℕ} {z:ℕ}
    (hpz:∀ p ∈ P,p ≤ z) (T:Finset P) :
    dcl T ≤ z ^ T.card := by
  unfold dcl
  calc
    (∏ p:T,(((p:T):P):ℕ)) ≤
        ∏ _p:T,z := by
      exact Finset.prod_le_prod' fun p _ ↦
        hpz p.val.val p.val.property
    _ = z ^ T.card := by simp
theorem tgs
    {P:Finset ℕ} {z X m:ℕ}
    (hpz:∀ p ∈ P,p ≤ z) :
    (∑ k ∈ range m,
        ∑ T ∈ (univ:Finset P).powersetCard k,
          (3:ℝ) ^ T.card *
            (9 * (X:ℝ) + dcl T)) ≤
      ∑ k ∈ range m,
        (Nat.choose P.card k:ℝ) *
          ((3:ℝ) ^ k * (9 * (X:ℝ) + (z:ℝ) ^ k)) := by
  apply sum_le_sum
  intro k _
  calc
    (∑ T ∈ (univ:Finset P).powersetCard k,
        (3:ℝ) ^ T.card *
          (9 * (X:ℝ) + dcl T)) ≤
      ∑ _T ∈ (univ:Finset P).powersetCard k,
        (3:ℝ) ^ k *
          (9 * (X:ℝ) + (z:ℝ) ^ k) := by
      apply sum_le_sum
      intro T hT
      have hcB:T.card = k:=(mem_powersetCard.mp hT).2
      have hhM:=tgr hpz T
      have hhL :
          (dcl T:ℝ) ≤ (z:ℝ) ^ k := by
        rw [← hcB]
        exact_mod_cast hhM
      rw [hcB]
      gcongr
    _ = (Nat.choose P.card k:ℝ) *
        ((3:ℝ) ^ k * (9 * (X:ℝ) + (z:ℝ) ^ k)) := by
      rw [sum_const]
      simp [card_powersetCard]
theorem tgt
    {P:Finset ℕ} {z:ℕ}
    [∀ p:P,NeZero (p:ℕ)]
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (hPz:P ⊆ Nat.primesLE z)
    (hhC:∀ p:P,
      dco ell p ≤ 3 / (p:ℝ)) :
    (∑ p:P,dco ell p) ≤
      3 * daS z := by
  calc
    (∑ p:P,dco ell p) ≤
        ∑ p:P,3 / (p:ℝ) :=
      sum_le_sum fun p _ ↦ hhC p
    _ = ∑ p ∈ P,3 / (p:ℝ) := by
      simpa using
        (sum_coe_sort P (fun p:ℕ ↦ 3 / (p:ℝ)))
    _ = 3 * ∑ p ∈ P,1 / (p:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ 3 * ∑ p ∈ Nat.primesLE z,1 / (p:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg hPz
        (fun _ _ _ ↦ by positivity)
    _ = 3 * daS z := by
      rfl
theorem tgu
    {P:Finset ℕ} {z R:ℕ}
    [∀ p:P,NeZero (p:ℕ)]
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (hhD:∀ p:P,0 ≤ dco ell p)
    (hPz:P ⊆ Nat.primesLE z)
    (hhC:∀ p:P,
      dco ell p ≤ 3 / (p:ℝ)) :
    (∑ p:P,dco ell p) ^ (2 * R + 1) /
          ((2 * R + 1).factorial:ℝ) ≤
      (3 * daS z) ^ (2 * R + 1) /
          ((2 * R + 1).factorial:ℝ) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀
  · exact sum_nonneg fun p _ ↦ hhD p
  · exact tgt ell hPz hhC
end E7.An

-- FactorCounts
namespace E7.An
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega
theorem tgv
    {L X n:ℕ} (hn:0 < n) (hnX:n ≤ X)
    (hmc:Rough L n) :
    dam L X n =
      ArithmeticFunction.cardFactors n := by
  unfold dam
  rw [ArithmeticFunction.cardFactors_apply]
  congr 1
  apply List.filter_eq_self.mpr
  intro p hiZ
  have hjf:=Nat.prime_of_mem_primeFactorsList hiZ
  have hiU:=Nat.dvd_of_mem_primeFactorsList hiZ
  have hpL:L ≤ p := by
    by_contra hjc
    exact hmc p hjf (Nat.lt_of_not_ge hjc) hiU
  have hpN:p ≤ n:=Nat.le_of_dvd hn hiU
  simpa using (show L ≤ p ∧ p ≤ X from ⟨hpL,hpN.trans hnX⟩)
theorem tgw
    (L X n:ℕ) :
    dam L X n ≤
      ArithmeticFunction.cardFactors n := by
  unfold dam
  rw [ArithmeticFunction.cardFactors_apply]
  exact List.length_filter_le _ _
theorem tgx
    {q:ℝ} (hq0:0 ≤ q) (hq1:q ≤ 1)
    (L X n:ℕ) :
    q ^ ArithmeticFunction.cardFactors n ≤
      q ^ dam L X n :=
  pow_le_pow_of_le_one hq0 hq1
    (tgw L X n)
end E7.An

-- WeightedLinearSieveBridge
namespace E7.An
open Finset
open scoped BigOperators
def dcy (L X:ℕ):Finset ℕ :=
  (Nat.primesLE X).filter fun p ↦ L ≤ p
@[simp] theorem tgy {L X p:ℕ} :
    p ∈ dcy L X ↔ L ≤ p ∧ p ≤ X ∧ p.Prime := by
  simp only [dcy,mem_filter,Nat.mem_primesLE]
  aesop
def dcz (L X n:ℕ):ℕ :=
  (n.primeFactors.filter fun p ↦ L ≤ p ∧ p ≤ X).card
theorem tgz
    (L X n:ℕ) :
    dcz L X n ≤
      dam L X n := by
  unfold dcz dam
  have heq :
      n.primeFactors.filter (fun p ↦ L ≤ p ∧ p ≤ X) =
        (n.primeFactorsList.filter
          (fun p ↦ decide (L ≤ p ∧ p ≤ X))).toFinset := by
    ext p
    simp only [Nat.primeFactors,mem_filter,List.mem_toFinset,
      List.mem_filter,decide_eq_true_eq]
  rw [heq]
  exact (n.primeFactorsList.filter
    (fun p ↦ decide (L ≤ p ∧ p ≤ X))).toFinset_card_le
theorem tgA
    {q:ℝ} (hq0:0 ≤ q) (hq1:q ≤ 1) (L X n:ℕ) :
    q ^ dam L X n ≤
      q ^ dcz L X n :=
  pow_le_pow_of_le_one hq0 hq1
    (tgz L X n)
theorem tgB
    {L X n:ℕ} (hn:n ≠ 0) :
    dcz L X n =
      ((dcy L X).filter fun p ↦ p ∣ n).card := by
  unfold dcz
  congr 1
  ext p
  simp only [mem_filter,tgy]
  simp only [Nat.mem_primeFactors]
  aesop
theorem tgC
    (P:Finset ℕ) (q:ℝ) (n:ℕ) :
    (∏ p ∈ P,if p ∣ n then q else 1) =
      q ^ (P.filter fun p ↦ p ∣ n).card := by
  rw [← Finset.prod_filter]
  simp
noncomputable def dcA
    (P:Finset ℕ) (qU qV qSum:ℕ → ℝ) (u v:ℕ):ℝ :=
  ∏ p ∈ P,
    (if p ∣ u then qU p else 1) *
      (if p ∣ v then qV p else 1) *
      (if p ∣ u + v then qSum p else 1)
noncomputable def dcB
    (P:Finset ℕ) (qU qW qLinear:ℕ → ℝ) (u w:ℕ):ℝ :=
  ∏ p ∈ P,
    (if p ∣ u then qU p else 1) *
      (if p ∣ w then qW p else 1) *
      (if p ∣ 2 * u + w then qLinear p else 1)
theorem tgD
    (P:Finset ℕ) (qU qV qSum:ℝ) (u v:ℕ) :
    dcA P (fun _ ↦ qU) (fun _ ↦ qV)
        (fun _ ↦ qSum) u v =
      qU ^ (P.filter fun p ↦ p ∣ u).card *
        qV ^ (P.filter fun p ↦ p ∣ v).card *
        qSum ^ (P.filter fun p ↦ p ∣ u + v).card := by
  unfold dcA
  simp_rw [Finset.prod_mul_distrib]
  rw [tgC,tgC,
    tgC]
theorem tgE
    {L X u v:ℕ} (hu:u ≠ 0) (hv:v ≠ 0) (huv:u + v ≠ 0)
    (qU qV qSum:ℝ) :
    dcA (dcy L X)
        (fun _ ↦ qU) (fun _ ↦ qV) (fun _ ↦ qSum) u v =
      qU ^ dcz L X u *
        qV ^ dcz L X v *
        qSum ^ dcz L X (u + v) := by
  rw [tgD,
    ← tgB hu,
    ← tgB hv,
    ← tgB huv]
theorem tgF
    {L X u v:ℕ} (hu:u ≠ 0) (hv:v ≠ 0) (huv:u + v ≠ 0)
    {qU qV qSum:ℝ}
    (hkK:0 ≤ qU) (hkL:qU ≤ 1)
    (hkN:0 ≤ qV) (hkO:qV ≤ 1)
    (hkI:0 ≤ qSum) (hkJ:qSum ≤ 1) :
    qU ^ dam L X u *
        qV ^ dam L X v *
        qSum ^ dam L X (u + v) ≤
      dcA (dcy L X)
        (fun _ ↦ qU) (fun _ ↦ qV) (fun _ ↦ qSum) u v := by
  rw [tgE hu hv huv]
  have hU :=
    tgA
      hkK hkL L X u
  have hV :=
    tgA
      hkN hkO L X v
  have hbf :=
    tgA
      hkI hkJ L X (u + v)
  exact mul_le_mul
    (mul_le_mul hU hV (pow_nonneg hkN _) (pow_nonneg hkK _))
    hbf (pow_nonneg hkI _)
    (mul_nonneg (pow_nonneg hkK _) (pow_nonneg hkN _))
theorem tgG
    (P:Finset ℕ) (qU qV qSum:ℕ → ℝ) (X:ℕ) :
    dct
        (dcu (P:=P) qU qV qSum) X =
      ∑ x ∈ Ico X (2 * X) ×ˢ Icc 1 (8 * X),
        dcA P qU qV qSum x.1 x.2 := by
  classical
  unfold dct dcs dcu
  apply Finset.sum_congr rfl
  intro x _
  unfold dcA
  calc
    (∏ p:P,
        dcg (qU p) (qV p) (qSum p)
          ((x.1:ZMod (p:ℕ)),(x.2:ZMod (p:ℕ)))) =
      ∏ p:P,
        (if (p:ℕ) ∣ x.1 then qU p else 1) *
          (if (p:ℕ) ∣ x.2 then qV p else 1) *
          (if (p:ℕ) ∣ x.1 + x.2 then qSum p else 1) := by
            apply Fintype.prod_congr
            intro p
            unfold dcg
            simp only [← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    _ = _ := by
      simpa using
        (Finset.prod_coe_sort P
          (fun p:ℕ ↦
            (if p ∣ x.1 then qU p else 1) *
              (if p ∣ x.2 then qV p else 1) *
              (if p ∣ x.1 + x.2 then qSum p else 1)))
theorem tgH
    (P:Finset ℕ) (qU qW qLinear:ℝ) (u w:ℕ) :
    dcB P (fun _ ↦ qU) (fun _ ↦ qW)
        (fun _ ↦ qLinear) u w =
      qU ^ (P.filter fun p ↦ p ∣ u).card *
        qW ^ (P.filter fun p ↦ p ∣ w).card *
        qLinear ^ (P.filter fun p ↦ p ∣ 2 * u + w).card := by
  unfold dcB
  simp_rw [Finset.prod_mul_distrib]
  rw [tgC,tgC,
    tgC]
theorem tgI
    {L X u w:ℕ} (hu:u ≠ 0) (hw:w ≠ 0)
    (hgf:2 * u + w ≠ 0) (qU qW qLinear:ℝ) :
    dcB (dcy L X)
        (fun _ ↦ qU) (fun _ ↦ qW) (fun _ ↦ qLinear) u w =
      qU ^ dcz L X u *
        qW ^ dcz L X w *
        qLinear ^ dcz L X (2 * u + w) := by
  rw [tgH,
    ← tgB hu,
    ← tgB hw,
    ← tgB hgf]
theorem tgJ
    {L X u w:ℕ} (hu:u ≠ 0) (hw:w ≠ 0)
    (hgf:2 * u + w ≠ 0)
    {qU qW qLinear:ℝ}
    (hkK:0 ≤ qU) (hkL:qU ≤ 1)
    (hkP:0 ≤ qW) (hkQ:qW ≤ 1)
    (hkF:0 ≤ qLinear) (hkG:qLinear ≤ 1) :
    qU ^ dam L X u *
        qW ^ dam L X w *
        qLinear ^ dam L X (2 * u + w) ≤
      dcB (dcy L X)
        (fun _ ↦ qU) (fun _ ↦ qW) (fun _ ↦ qLinear) u w := by
  rw [tgI hu hw hgf]
  have hU :=
    tgA
      hkK hkL L X u
  have hW :=
    tgA
      hkP hkQ L X w
  have haF :=
    tgA
      hkF hkG L X (2 * u + w)
  exact mul_le_mul
    (mul_le_mul hU hW (pow_nonneg hkP _) (pow_nonneg hkK _))
    haF (pow_nonneg hkF _)
    (mul_nonneg (pow_nonneg hkK _) (pow_nonneg hkP _))
theorem tgK
    (P:Finset ℕ) (qU qW qLinear:ℕ → ℝ) (X:ℕ) :
    dct
        (dcw (P:=P) qU qW qLinear) X =
      ∑ x ∈ Ico X (2 * X) ×ˢ Icc 1 (8 * X),
        dcB P qU qW qLinear x.1 x.2 := by
  classical
  unfold dct dcs dcw
  apply Finset.sum_congr rfl
  intro x _
  unfold dcB
  calc
    (∏ p:P,
        dch (qU p) (qW p) (qLinear p)
          ((x.1:ZMod (p:ℕ)),(x.2:ZMod (p:ℕ)))) =
      ∏ p:P,
        (if (p:ℕ) ∣ x.1 then qU p else 1) *
          (if (p:ℕ) ∣ x.2 then qW p else 1) *
          (if (p:ℕ) ∣ 2 * x.1 + x.2 then qLinear p else 1) := by
            apply Fintype.prod_congr
            intro p
            unfold dch
            have hcD :
                (2:ZMod (p:ℕ)) * (x.1:ZMod (p:ℕ)) +
                    (x.2:ZMod (p:ℕ)) =
                  ((2 * x.1 + x.2:ℕ):ZMod (p:ℕ)) := by
              push_cast
              rfl
            rw [hcD]
            simp only [ZMod.natCast_eq_zero_iff]
    _ = _ := by
      simpa using
        (Finset.prod_coe_sort P
          (fun p:ℕ ↦
            (if p ∣ x.1 then qU p else 1) *
              (if p ∣ x.2 then qW p else 1) *
              (if p ∣ 2 * x.1 + x.2 then qLinear p else 1)))
end E7.An

-- ThreeFormProductBounds
namespace E7.An
open Real Finset
open scoped BigOperators
noncomputable section
def dcC (X:ℕ):Finset ℕ :=
  (Nat.primesLE X).erase 2
@[simp] theorem tgL {X p:ℕ} :
    p ∈ dcC X ↔ p.Prime ∧ p ≤ X ∧ p ≠ 2 := by
  simp only [dcC,mem_erase,Nat.mem_primesLE]
  aesop
instance dcD (X:ℕ) (p:dcC X) :
    NeZero (p:ℕ) :=
  ⟨(tgL.mp p.property).1.ne_zero⟩
def mixedQU (L:ℕ) (alpha:ℝ) (p:ℕ):ℝ :=
  if p < L then 0 else alpha
def mixedQW (L:ℕ) (beta:ℝ) (p:ℕ):ℝ :=
  if p < L then 1 else beta
def dcE (L:ℕ) (s:ℝ) (p:ℕ):ℝ :=
  if p < L then 0 else s
theorem tgM
    {alpha:ℝ} (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (L p:ℕ) :
    0 ≤ mixedQU L alpha p ∧ mixedQU L alpha p ≤ 1 := by
  unfold mixedQU
  split_ifs <;> simp_all
theorem tgN
    {beta:ℝ} (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (L p:ℕ) :
    0 ≤ mixedQW L beta p ∧ mixedQW L beta p ≤ 1 := by
  unfold mixedQW
  split_ifs <;> simp_all
theorem tgO
    {s:ℝ} (hs0:0 ≤ s) (hs1:s ≤ 1)
    (L p:ℕ) :
    0 ≤ dcE L s p ∧ dcE L s p ≤ 1 := by
  unfold dcE
  split_ifs <;> simp_all
theorem tgP
    {L X:ℕ} {alpha beta s:ℝ}
    (p:dcC X) (hpL:(p:ℕ) < L) :
    dcr
        (dcw (P:=dcC X)
          (mixedQU L alpha) (mixedQW L beta)
          (dcE L s)) p =
      1 - 2 / (p:ℝ) + 1 / (p:ℝ) ^ 2 := by
  rw [tgq
    (fun q hq ↦ (tgL.mp hq).1)
    (fun q hq ↦ (tgL.mp hq).2.2)]
  simp only [mixedQU,mixedQW,dcE,if_pos hpL]
  have hp0:(p:ℝ) ≠ 0 := by
    exact_mod_cast (tgL.mp p.property).1.ne_zero
  field_simp [hp0]
  ring
theorem tgQ
    {L X:ℕ} {alpha beta s:ℝ}
    (p:dcC X) (hpL:L ≤ (p:ℕ)) :
    dcr
        (dcw (P:=dcC X)
          (mixedQU L alpha) (mixedQW L beta)
          (dcE L s)) p =
      1 + (alpha + beta + s - 3) / (p:ℝ) +
        (2 - alpha - beta - s + alpha * beta * s) /
          (p:ℝ) ^ 2 := by
  rw [tgq
    (fun q hq ↦ (tgL.mp hq).1)
    (fun q hq ↦ (tgL.mp hq).2.2)]
  simp only [mixedQU,mixedQW,dcE,
    if_neg (not_lt_of_ge hpL)]
  have hp0:(p:ℝ) ≠ 0 := by
    exact_mod_cast (tgL.mp p.property).1.ne_zero
  field_simp [hp0]
  ring
noncomputable def dcF (X:ℕ):ℝ :=
  ∑ p ∈ dcC X,1 / (p:ℝ)
noncomputable def dcG (L X:ℕ):ℝ :=
  ∑ p ∈ (dcC X).filter (fun p ↦ p < L),
    1 / (p:ℝ)
noncomputable def dcH (X:ℕ):ℝ :=
  ∑ p ∈ dcC X,1 / (p:ℝ) ^ 2
theorem tgR
    {X:ℕ} (hX:2 ≤ X) :
    dcF X = daS X - 1 / 2 := by
  have h2:2 ∈ Nat.primesLE X :=
    Nat.mem_primesLE.mpr ⟨hX,Nat.prime_two⟩
  have hdI:=sum_erase_add (Nat.primesLE X)
    (fun p:ℕ ↦ 1 / (p:ℝ)) h2
  unfold dcF dcC daS
  norm_num at hdI ⊢
  linarith
theorem tgS
    {L X:ℕ} :
    dcG L X ≤ dcF L := by
  unfold dcG dcF
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [mem_filter] at hp
    rw [tgL] at hp ⊢
    exact ⟨hp.1.1,hp.2.le,hp.1.2.2⟩
  · intro p _ _
    positivity
theorem tgT
    {L X:ℕ} (hLX:L ≤ X) :
    dcF L - 1 / (L:ℝ) ≤
      dcG L X := by
  let sL:=dcC L
  let low:=(dcC X).filter (fun p ↦ p < L)
  have hnk:sL.erase L ⊆ low := by
    intro p hp
    have hji:p ∈ dcC L:=mem_of_mem_erase hp
    have hjH:p ≠ L:=ne_of_mem_erase hp
    rw [mem_filter,tgL]
    rw [tgL] at hji
    exact ⟨⟨hji.1,hji.2.1.trans hLX,hji.2.2⟩,
      lt_of_le_of_ne hji.2.1 hjH⟩
  have hdJ :
      (∑ p ∈ sL.erase L,1 / (p:ℝ)) ≤
        ∑ p ∈ low,1 / (p:ℝ) :=
    sum_le_sum_of_subset_of_nonneg hnk
      (fun _ _ _ ↦ by positivity)
  have hmW :
      (∑ p ∈ sL,1 / (p:ℝ)) ≤
        1 / (L:ℝ) +
          ∑ p ∈ sL.erase L,1 / (p:ℝ) := by
    by_cases hhF:L ∈ sL
    · have hnp:=sum_erase_add sL
        (fun p:ℕ ↦ 1 / (p:ℝ)) hhF
      linarith
    · simp only [Finset.erase_eq_self.mpr hhF]
      exact le_add_of_nonneg_left (by positivity)
  change (∑ p ∈ sL,1 / (p:ℝ)) - 1 / (L:ℝ) ≤
    ∑ p ∈ low,1 / (p:ℝ)
  linarith
theorem tgU
    {L X:ℕ} (hL:2 ≤ L) (hLX:L ≤ X) :
    daS L - 1 / 2 - 1 / (L:ℝ) ≤
      dcG L X := by
  rw [← tgR hL]
  exact tgT hLX
theorem tgV (X:ℕ) :
    dcH X ≤ 1 := by
  unfold dcH
  simpa using tco (dcC X)
    (fun p hp ↦ (tgL.mp hp).1)
theorem tgW
    {P:Finset ℕ} [∀ p:P,NeZero (p:ℕ)]
    (w:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (hw0:∀ (p:P) u,0 ≤ w p u) (p:P) :
    0 ≤ dcr w p := by
  unfold dcr
  exact div_nonneg (sum_nonneg fun u _ ↦ hw0 p u) (sq_nonneg _)
theorem tgX
    {P:Finset ℕ} (hkl:∀ p ∈ P,p.Prime)
    [∀ p:P,NeZero (p:ℕ)]
    (ell:∀ p:P,ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (hdB:∀ (p:P) u,ell p u ≤ 1)
    (hnD:∀ p:P,
      (dbX (p:ℕ) (ell p)).card ≤
        3 * (p:ℕ))
    (p:P) :
    dco ell p ≤ 3 / (p:ℝ) := by
  have hp0:0 < (p:ℝ) := by
    exact_mod_cast (hkl p p.property).pos
  unfold dco
  calc
    (∑ u:ZMod (p:ℕ) × ZMod (p:ℕ),ell p u) /
          (p:ℝ) ^ 2 ≤
        ((dbX (p:ℕ) (ell p)).card:ℝ) /
          (p:ℝ) ^ 2 := by
      exact div_le_div_of_nonneg_right
        (tfc (hdB p)) (by positivity)
    _ ≤ (3 * (p:ℕ):ℕ) / (p:ℝ) ^ 2 := by
      gcongr
      exact_mod_cast hnD p
    _ = 3 / (p:ℝ) := by
      push_cast
      field_simp
noncomputable def dcI (N:ℕ):ℝ :=
  log (log N) + Mertens.Weight.M (f:=Mertens.Weight.prime)
noncomputable def dcJ (N:ℕ):ℝ :=
  (log 4 + 3) / log N
theorem tgY
    {N:ℕ} (hN:2 ≤ N) (c:ℝ) :
    c * daS N ≤
      c * dcI N +
        |c| * dcJ N := by
  by_cases hc:0 ≤ c
  · have h:=mul_le_mul_of_nonneg_left (tcj hN) hc
    rw [abs_of_nonneg hc]
    unfold dcI dcJ
    calc
      c * daS N ≤
          c * (log (log N) +
            Mertens.Weight.M (f:=Mertens.Weight.prime) +
            (log 4 + 3) / log N):=h
      _ = _ := by ring
  · have hc':c ≤ 0:=le_of_lt (lt_of_not_ge hc)
    have h:=mul_le_mul_of_nonpos_left (tck hN) hc'
    rw [abs_of_nonpos hc']
    unfold dcI dcJ
    calc
      c * daS N ≤
          c * (log (log N) +
            Mertens.Weight.M (f:=Mertens.Weight.prime) -
            (log 4 + 3) / log N):=h
      _ = _ := by ring
end
end E7.An

-- ThreeFormBoxBounds
namespace E7.An
open Real Finset
open scoped BigOperators
noncomputable section
theorem tgZ
    {x center err c:ℝ}
    (hlo:center - err ≤ x) (hhi:x ≤ center)
    (hdK:0 ≤ err) :
    c * x ≤ c * center + |c| * err := by
  by_cases hc:0 ≤ c
  · rw [abs_of_nonneg hc]
    have h:=mul_le_mul_of_nonneg_left hhi hc
    nlinarith [mul_nonneg hc hdK]
  · have hc':c ≤ 0:=le_of_lt (lt_of_not_ge hc)
    rw [abs_of_nonpos hc']
    have h:=mul_le_mul_of_nonpos_left hlo hc'
    nlinarith [mul_nonneg (neg_nonneg.mpr hc') hdK]
theorem tha
    {alpha beta s:ℝ}
    (ha0:0 ≤ alpha)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (hs0:0 ≤ s) (hs1:s ≤ 1) :
    2 - alpha - beta - s + alpha * beta * s ≤ 2 := by
  have hcr:beta * s ≤ 1:=mul_le_one₀ hb1 hs0 hs1
  have hkn:alpha * beta * s ≤ alpha := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right ha0 hcr
  linarith
noncomputable def dcK
    (L X:ℕ) (alpha beta s:ℝ):ℝ :=
  (alpha + beta + s - 3) * dcF X +
    (1 - alpha - beta - s) * dcG L X +
    2 * dcH X
theorem thb
    {L X:ℕ} {alpha beta s:ℝ}
    (ha0:0 ≤ alpha)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (hs0:0 ≤ s) (hs1:s ≤ 1)
    (p:dcC X) :
    dcr
        (dcw (P:=dcC X)
          (mixedQU L alpha) (mixedQW L beta)
          (dcE L s)) p ≤
      exp ((alpha + beta + s - 3) / (p:ℝ) +
        (if (p:ℕ) < L then
          (1 - alpha - beta - s) / (p:ℝ) else 0) +
        2 / (p:ℝ) ^ 2) := by
  by_cases hpL:(p:ℕ) < L
  · rw [tgP p hpL]
    simp only [if_pos hpL]
    let t:ℝ :=
      (alpha + beta + s - 3) / (p:ℝ) +
        (1 - alpha - beta - s) / (p:ℝ) +
        2 / (p:ℝ) ^ 2
    have hkY :
        1 / (p:ℝ) ^ 2 ≤ 2 / (p:ℝ) ^ 2 := by
      have hsq:0 ≤ 1 / (p:ℝ) ^ 2 := by positivity
      calc
        1 / (p:ℝ) ^ 2 ≤
            1 / (p:ℝ) ^ 2 + 1 / (p:ℝ) ^ 2 :=
          le_add_of_nonneg_right hsq
        _ = 2 / (p:ℝ) ^ 2 := by ring
    calc
      1 - 2 / (p:ℝ) + 1 / (p:ℝ) ^ 2 ≤
          1 - 2 / (p:ℝ) + 2 / (p:ℝ) ^ 2 := by
        linarith
      _ = 1 + t := by
        dsimp [t]
        ring
      _ ≤ exp t := by
        simpa [add_comm] using add_one_le_exp t
  · have hLp:L ≤ (p:ℕ):=Nat.le_of_not_gt hpL
    rw [tgQ p hLp]
    simp only [if_neg hpL,add_zero]
    let c:ℝ :=
      2 - alpha - beta - s + alpha * beta * s
    let t:ℝ :=
      (alpha + beta + s - 3) / (p:ℝ) +
        2 / (p:ℝ) ^ 2
    have hc:c ≤ 2 := by
      dsimp [c]
      exact tha
        ha0 hb0 hb1 hs0 hs1
    have hsq:0 ≤ 1 / (p:ℝ) ^ 2 := by positivity
    have hkY :
        c / (p:ℝ) ^ 2 ≤ 2 / (p:ℝ) ^ 2 := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right hc hsq
    calc
      1 + (alpha + beta + s - 3) / (p:ℝ) +
          (2 - alpha - beta - s + alpha * beta * s) /
            (p:ℝ) ^ 2 ≤
        1 + (alpha + beta + s - 3) / (p:ℝ) +
          2 / (p:ℝ) ^ 2 := by
            dsimp [c] at hkY
            linarith
      _ = 1 + t := by
        dsimp [t]
        ring
      _ ≤ exp t := by
        simpa [add_comm] using add_one_le_exp t
theorem thc
    {alpha beta s:ℝ}
    (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (hs0:0 ≤ s) (hs1:s ≤ 1)
    (L X:ℕ) :
    (∏ p:dcC X,
        dcr
          (dcw (P:=dcC X)
            (mixedQU L alpha) (mixedQW L beta)
            (dcE L s)) p) ≤
      exp (dcK L X alpha beta s) := by
  let w:=dcw (P:=dcC X)
    (mixedQU L alpha) (mixedQW L beta) (dcE L s)
  have hkl:∀ p ∈ dcC X,p.Prime :=
    fun p hp ↦ (tgL.mp hp).1
  have hiF:∀ p ∈ dcC X,p ≠ 2 :=
    fun p hp ↦ (tgL.mp hp).2.2
  have hw0:∀ (p:dcC X) u,0 ≤ w p u := by
    intro p u
    exact (tfM
      (mixedQU L alpha p) (mixedQW L beta p)
      (dcE L s p)
      (tgM ha0 ha1 L p).1
      (tgM ha0 ha1 L p).2
      (tgN hb0 hb1 L p).1
      (tgN hb0 hb1 L p).2
      (tgO hs0 hs1 L p).1
      (tgO hs0 hs1 L p).2 u).1
  calc
    (∏ p:dcC X,dcr w p) ≤
      ∏ p:dcC X,
        exp ((alpha + beta + s - 3) / (p:ℝ) +
          (if (p:ℕ) < L then
            (1 - alpha - beta - s) / (p:ℝ) else 0) +
          2 / (p:ℝ) ^ 2) := by
      apply prod_le_prod
      · intro p _
        exact tgW w hw0 p
      · intro p _
        exact thb
          ha0 hb0 hb1 hs0 hs1 p
    _ = exp (∑ p:dcC X,
        ((alpha + beta + s - 3) / (p:ℝ) +
          (if (p:ℕ) < L then
            (1 - alpha - beta - s) / (p:ℝ) else 0) +
          2 / (p:ℝ) ^ 2)) := by
      rw [exp_sum]
    _ = exp (dcK L X alpha beta s) := by
      congr 1
      rw [show
        (∑ p:dcC X,
          ((alpha + beta + s - 3) / (p:ℝ) +
            (if (p:ℕ) < L then
              (1 - alpha - beta - s) / (p:ℝ) else 0) +
            2 / (p:ℝ) ^ 2)) =
          ∑ p ∈ dcC X,
            ((alpha + beta + s - 3) / (p:ℝ) +
              (if p < L then
                (1 - alpha - beta - s) / (p:ℝ) else 0) +
              2 / (p:ℝ) ^ 2) by
        simpa using sum_coe_sort (dcC X)
          (fun p:ℕ ↦
            ((alpha + beta + s - 3) / (p:ℝ) +
              (if p < L then
                (1 - alpha - beta - s) / (p:ℝ) else 0) +
              2 / (p:ℝ) ^ 2))]
      unfold dcK dcF dcG
        dcH
      rw [sum_add_distrib,sum_add_distrib,← sum_filter]
      simp_rw [div_eq_mul_inv]
      rw [← mul_sum,← mul_sum,← mul_sum]
      ring_nf
theorem thd
    {L X:ℕ} {alpha beta s:ℝ}
    (hL:2 ≤ L) (hLX:L ≤ X) :
    dcK L X alpha beta s ≤
      (alpha + beta + s - 3) * daS X +
        (1 - alpha - beta - s) * daS L +
        3 + |1 - alpha - beta - s| / (L:ℝ) := by
  have hX:2 ≤ X:=hL.trans hLX
  have hbC:=tgR hX
  have hho :=
    tgU hL hLX
  have hhn:=tgS
    (L:=L) (X:=X)
  rw [tgR hL] at hhn
  have hbQ:=tgZ
    hho hhn (show 0 ≤ 1 / (L:ℝ) by positivity)
    (c:=1 - alpha - beta - s)
  have hsq:=tgV X
  unfold dcK
  rw [hbC]
  ring_nf at hbQ ⊢
  nlinarith
theorem the₀
    {L X:ℕ} {alpha beta s:ℝ}
    (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (hs0:0 ≤ s) (hs1:s ≤ 1)
    (hL:2 ≤ L) (hLX:L ≤ X) :
    (∏ p:dcC X,
        dcr
          (dcw (P:=dcC X)
            (mixedQU L alpha) (mixedQW L beta)
            (dcE L s)) p) ≤
      exp ((alpha + beta + s - 3) * daS X +
        (1 - alpha - beta - s) * daS L +
        3 + |1 - alpha - beta - s| / (L:ℝ)) := by
  exact (thc
    ha0 ha1 hb0 hb1 hs0 hs1 L X).trans
      (exp_le_exp.mpr (thd hL hLX))
noncomputable def dcL
    (L X:ℕ) (alpha beta s:ℝ):ℝ :=
  (alpha + beta + s - 3) * dcI X +
    |alpha + beta + s - 3| * dcJ X +
    (1 - alpha - beta - s) * dcI L +
    |1 - alpha - beta - s| * dcJ L +
    3 + |1 - alpha - beta - s| / (L:ℝ)
theorem thf
    {L X:ℕ} {alpha beta s:ℝ}
    (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (hs0:0 ≤ s) (hs1:s ≤ 1)
    (hL:2 ≤ L) (hLX:L ≤ X) :
    (∏ p:dcC X,
        dcr
          (dcw (P:=dcC X)
            (mixedQU L alpha) (mixedQW L beta)
            (dcE L s)) p) ≤
      exp (dcL L X alpha beta s) := by
  have hX:2 ≤ X:=hL.trans hLX
  have hMX:=tgY hX
    (alpha + beta + s - 3)
  have hML:=tgY hL
    (1 - alpha - beta - s)
  refine (the₀
    ha0 ha1 hb0 hb1 hs0 hs1 hL hLX).trans ?_
  apply exp_le_exp.mpr
  unfold dcL
  linarith
end
end E7.An

-- ThreeFormWeights
namespace E1.An
open Finset Real
open scoped BigOperators
noncomputable section
def thirdQR (L:ℕ) (gamma:ℝ) (p:ℕ):ℝ :=
  if p < L then 0 else gamma
def thirdQS (L:ℕ) (alpha:ℝ) (p:ℕ):ℝ :=
  if p < L then 0 else alpha
def dcM (L:ℕ) (beta:ℝ) (p:ℕ):ℝ :=
  if p < L then 1 else beta
 theorem thirdQR_nonneg_le_one
    {gamma:ℝ} (hg0:0 ≤ gamma) (hg1:gamma ≤ 1)
    (L p:ℕ) :
    0 ≤ thirdQR L gamma p ∧ thirdQR L gamma p ≤ 1 := by
  unfold thirdQR
  split_ifs <;> simp_all
 theorem thirdQS_nonneg_le_one
    {alpha:ℝ} (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (L p:ℕ) :
    0 ≤ thirdQS L alpha p ∧ thirdQS L alpha p ≤ 1 := by
  unfold thirdQS
  split_ifs <;> simp_all
 theorem thirdQSum_nonneg_le_one
    {beta:ℝ} (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (L p:ℕ) :
    0 ≤ dcM L beta p ∧ dcM L beta p ≤ 1 := by
  unfold dcM
  split_ifs <;> simp_all
end
end E1.An

-- ConflictIndicator
namespace E1.An
open Finset Real
open scoped BigOperators ArithmeticFunction.Omega
noncomputable section
@[simp] def dcN (q:dbH):ℕ :=
  dbJ q + dbK q
theorem thg (q:dbH) :
    dbI q ∣ dbL q := by
  refine ⟨dbJ q * dbK q,?_⟩
  simp only [dbL]
  ring
theorem thh (q:dbH) :
    dbJ q ∣ dbL q := by
  refine ⟨dbI q * dbK q,?_⟩
  simp only [dbL]
  ring
theorem thi (q:dbH) :
    dbK q ∣ dbL q := by
  refine ⟨dbI q * dbJ q,?_⟩
  simp only [dbL]
  ring
theorem thj
    {N L:ℕ} {Kh Kt Ah At:ℝ} {q:dbH}
    (hq:q ∈ conflictCoordinateSet N (headSource N L Ah Kh)
      (topSource N L At Kt)) :
    IsRough L (dbI q) ∧
      IsRough L (dbJ q) ∧
      IsRough L (dbK q) := by
  have hhF:=tex.mp hq
  have heK:=tby.mp hhF.2.2.2.2.2.2.2.2.2.1
  have hmc:IsRough L (dbL q):=heK.2.2.1
  exact ⟨hmc.of_dvd (thg q),
    hmc.of_dvd (thh q),
    hmc.of_dvd (thi q)⟩
theorem thk
    {N L:ℕ} {Kh Kt Ah At:ℝ} {q:dbH}
    (hq:q ∈ conflictCoordinateSet N (headSource N L Ah Kh)
      (topSource N L At Kt)) :
    L ≤ dbJ q := by
  have hhF:=tex.mp hq
  have hln:0 < dbJ q:=hhF.2.2.1
  have hrs:dbJ q < dbK q :=
    hhF.2.2.2.2.2.2.2.1
  have hmY:dbK q < 2 * dbJ q :=
    hhF.2.2.2.2.2.2.2.2.1
  have hmb:dbJ q ≠ 1 := by omega
  obtain ⟨p,hjf,hju⟩ :=
    Nat.ne_one_iff_exists_prime_dvd.mp hmb
  have hiY:p ≤ dbJ q:=Nat.le_of_dvd hln hju
  have hlp:=(thj hq).2.1
  by_contra hiv
  have hrL:dbJ q < L:=Nat.lt_of_not_ge hiv
  exact hlp p hjf (hiY.trans_lt hrL) hju
theorem thl
    {N L:ℕ} {Kh Kt Ah At:ℝ} {q:dbH}
    (hq:q ∈ conflictCoordinateSet N (headSource N L Ah Kh)
      (topSource N L At Kt)) :
    L ≤ dcN q := by
  exact (thk hq).trans
    (Nat.le_add_right _ _)
theorem thm
    {N L:ℕ} {Kh Kt Ah At:ℝ} {q:dbH}
    (hq:q ∈ conflictCoordinateSet N (headSource N L Ah Kh)
      (topSource N L At Kt)) :
    Regular L Ah Kh (dbL q) := by
  have hhF:=tex.mp hq
  exact (tby.mp hhF.2.2.2.2.2.2.2.2.2.1).2.2.2
theorem thn
    {N L:ℕ} {Kh Kt Ah At:ℝ} {q:dbH}
    (hq:q ∈ conflictCoordinateSet N (headSource N L Ah Kh)
      (topSource N L At Kt)) :
    Regular L At Kt (dbM q) := by
  have hhF:=tex.mp hq
  exact (tbz.mp hhF.2.2.2.2.2.2.2.2.2.2.1).2.2
theorem tho
    {N L:ℕ} {Kh Kt Ah At:ℝ} {q:dbH}
    (hq:q ∈ conflictCoordinateSet N (headSource N L Ah Kh)
      (topSource N L At Kt)) :
    daB L (dcN q) (dbL q) =
      daB L (dcN q) (dbI q) +
        ArithmeticFunction.cardFactors (dbJ q) +
        ArithmeticFunction.cardFactors (dbK q) := by
  have hhF:=tex.mp hq
  have hnL:0 < dbI q:=hhF.1
  have hln:0 < dbJ q:=hhF.2.2.1
  have hmr:0 < dbK q:=hhF.2.2.2.2.1
  have hmc:=thj hq
  have hlj:dbJ q ≤ dcN q:=Nat.le_add_right _ _
  have hmq:dbK q ≤ dcN q:=Nat.le_add_left _ _
  have hlh :=
    E7.An.tgv
      hln hlj hmc.2.1
  have hmm :=
    E7.An.tgv
      hmr hmq hmc.2.2
  simp only [daB,dbL]
  rw [E7.An.taX
      (Nat.mul_ne_zero hnL.ne' hln.ne') hmr.ne',
    E7.An.taX hnL.ne' hln.ne',
    hlh,hmm]
theorem thp
    {N L:ℕ} {Kh Kt Ah At:ℝ} {q:dbH}
    (hq:q ∈ conflictCoordinateSet N (headSource N L Ah Kh)
      (topSource N L At Kt)) :
    daB L (dcN q) (dbM q) =
      daB L (dcN q) (dbI q) +
        ArithmeticFunction.cardFactors (dbJ q) +
        daB L (dcN q) (dcN q) := by
  have hhF:=tex.mp hq
  have hnL:0 < dbI q:=hhF.1
  have hln:0 < dbJ q:=hhF.2.2.1
  have hoY:0 < dcN q := by
    unfold dcN
    omega
  have hmc:=thj hq
  have hlj:dbJ q ≤ dcN q:=Nat.le_add_right _ _
  have hlh :=
    E7.An.tgv
      hln hlj hmc.2.1
  have heu :
      dbM q = dbI q * dbJ q * dcN q :=
    rfl
  simp only [daB]
  rw [heu,E7.An.taX
      (Nat.mul_ne_zero hnL.ne' hln.ne') hoY.ne',
    E7.An.taX hnL.ne' hln.ne',
    hlh]
def dcO (qh:ℝ):ℝ:=qh⁻¹
def dcP (qt:ℝ):ℝ:=qt⁻¹
def dcQ (qh qt:ℝ):ℝ:=dcO qh * dcP qt
noncomputable def dcR
    (L:ℕ) (Kh Kt Ah At qh qt:ℝ) (q:dbH):ℝ :=
  exp ((Ah * log qh + At * log qt) *
        log (log (dcN q) / log L) +
      Kh * log qh + Kt * log qt) *
    dcQ qh qt ^
      daB L (dcN q) (dbI q) *
    dcQ qh qt ^
      ArithmeticFunction.cardFactors (dbJ q) *
    dcO qh ^
      ArithmeticFunction.cardFactors (dbK q) *
    dcP qt ^
      daB L (dcN q) (dcN q)
theorem thq
    (ct cr cs cx:ℕ) (B qh qt:ℝ) (hqh:1 < qh) (hqt:1 < qt)
    (hcs:((ct + cr + cs:ℕ):ℝ) * log qh +
        ((ct + cr + cx:ℕ):ℝ) * log qt ≤ B) :
    (1:ℝ) ≤ exp B * dcQ qh qt ^ ct * dcQ qh qt ^ cr *
      dcO qh ^ cs * dcP qt ^ cx := by
  have hkU:(0:ℝ) < qh := by linarith
  have hkX:(0:ℝ) < qt := by linarith
  have hfp:qh⁻¹ = exp (-log qh) := by rw [exp_neg,exp_log hkU]
  have hfq:qt⁻¹ = exp (-log qt) := by rw [exp_neg,exp_log hkX]
  have hg:dcQ qh qt = exp (-log qh + -log qt) := by
    unfold dcQ dcO dcP
    rw [hfp,hfq,← exp_add]
  have key :
      exp B * dcQ qh qt ^ ct * dcQ qh qt ^ cr *
          dcO qh ^ cs * dcP qt ^ cx
        = exp (B - (((ct + cr + cs:ℕ):ℝ) * log qh +
            ((ct + cr + cx:ℕ):ℝ) * log qt)) := by
    unfold dcO dcP
    rw [hg,hfp,hfq,← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,
      ← exp_nat_mul,← exp_add,← exp_add,← exp_add,← exp_add]
    congr 1
    push_cast
    ring
  rw [key]
  exact one_le_exp (by linarith)
theorem thr
    {N L:ℕ} {Kh Kt Ah At qh qt:ℝ} {q:dbH}
    (hqh:1 < qh) (hqt:1 < qt)
    (hq:q ∈ conflictCoordinateSet N (headSource N L Ah Kh)
      (topSource N L At Kt)) :
    (1:ℝ) ≤ dcR L Kh Kt Ah At qh qt q := by
  have heK:=thm hq
    (dcN q) (thl hq)
  have hor:=thn hq
    (dcN q) (thl hq)
  have heN:=tho hq
  have hov:=thp hq
  simp only [daB] at heN hov
  rw [heN] at heK
  rw [hov] at hor
  unfold dcR
  refine thq _ _ _ _ _ qh qt hqh hqt ?_
  simp only [daB]
  push_cast at heK hor ⊢
  have hgT:(0:ℝ) < log qh:=log_pos hqh
  have hhb:(0:ℝ) < log qt:=log_pos hqt
  nlinarith [mul_le_mul_of_nonneg_right heK hgT.le,
    mul_le_mul_of_nonneg_right hor hhb.le]
end
end E1.An

-- ThreeFormWeightBridge
namespace E7.An
open Finset
open scoped ArithmeticFunction.Omega BigOperators
noncomputable section
theorem ths
    {L z:ℕ} (hL:3 ≤ L) :
    dcy L z ⊆ dcC z := by
  intro p hp
  have hiS:=tgy.mp hp
  exact tgL.mpr
    ⟨hiS.2.2,hiS.2.1,by omega⟩
theorem tht
    {L z u w:ℕ} {alpha beta s:ℝ}
    (hL:3 ≤ L)
    (hu:Rough L u) (hgf:Rough L (2 * u + w)) :
    dcB (dcC z)
        (mixedQU L alpha) (mixedQW L beta)
        (dcE L s) u w =
      dcB (dcy L z)
        (fun _ ↦ alpha) (fun _ ↦ beta) (fun _ ↦ s) u w := by
  let f:ℕ → ℝ:=fun p ↦
    (if p ∣ u then mixedQU L alpha p else 1) *
      (if p ∣ w then mixedQW L beta p else 1) *
      (if p ∣ 2 * u + w then dcE L s p else 1)
  let g:ℕ → ℝ:=fun p ↦
    (if p ∣ u then alpha else 1) *
      (if p ∣ w then beta else 1) *
      (if p ∣ 2 * u + w then s else 1)
  have hnm :
      dcy L z ⊆ dcC z :=
    ths hL
  have hek :
      ∀ p ∈ dcC z,p ∉ dcy L z → f p = 1 := by
    intro p hjd hjc
    have hiS:=tgL.mp hjd
    have hpL:p < L := by
      by_contra hiv
      exact hjc (tgy.mpr
        ⟨Nat.le_of_not_gt hiv,hiS.2.1,hiS.1⟩)
    have hpu:¬p ∣ u:=hu p hiS.1 hpL
    have hjE:¬p ∣ 2 * u + w:=hgf p hiS.1 hpL
    simp [f,mixedQU,mixedQW,dcE,hpL,hpu,hjE]
  have hon :
      ∀ p ∈ dcy L z,f p = g p := by
    intro p hp
    have hpL:=(tgy.mp hp).1
    simp [f,g,mixedQU,mixedQW,dcE,
      Nat.not_lt_of_ge hpL]
  unfold dcB
  change (∏ p ∈ dcC z,f p) =
    ∏ p ∈ dcy L z,g p
  rw [← prod_subset hnm hek]
  exact prod_congr rfl hon
theorem thu
    {L z u w:ℕ} {alpha beta s:ℝ}
    (hL:3 ≤ L)
    (hu0:u ≠ 0) (hw0:w ≠ 0) (hgg:2 * u + w ≠ 0)
    (hu:Rough L u) (hgf:Rough L (2 * u + w))
    (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (hs0:0 ≤ s) (hs1:s ≤ 1) :
    alpha ^ dam L z u *
        beta ^ dam L z w *
        s ^ dam L z (2 * u + w) ≤
      dcB (dcC z)
        (mixedQU L alpha) (mixedQW L beta)
        (dcE L s) u w := by
  have hbR :=
    tgJ
      (L:=L) (X:=z) hu0 hw0 hgg
      ha0 ha1 hb0 hb1 hs0 hs1
  calc
    alpha ^ dam L z u *
          beta ^ dam L z w *
          s ^ dam L z (2 * u + w) ≤
        dcB (dcy L z)
          (fun _ ↦ alpha) (fun _ ↦ beta) (fun _ ↦ s) u w :=
      hbR
    _ = dcB (dcC z)
          (mixedQU L alpha) (mixedQW L beta)
          (dcE L s) u w :=
      (tht hL hu hgf).symm
end
end E7.An

-- ThreeFormBridge
namespace E1.An
open Finset
open scoped ArithmeticFunction.Omega BigOperators
noncomputable section
theorem thv
    {L z r s:ℕ} {gamma alpha beta:ℝ}
    (hL:3 ≤ L) (hr:IsRough L r) (hs:IsRough L s) :
    E7.An.dcA
        (E7.An.dcC z)
        (thirdQR L gamma) (thirdQS L alpha) (dcM L beta) r s =
      E7.An.dcA
        (E7.An.dcy L z)
        (fun _ ↦ gamma) (fun _ ↦ alpha) (fun _ ↦ beta) r s := by
  let f:ℕ → ℝ:=fun p ↦
    (if p ∣ r then thirdQR L gamma p else 1) *
      (if p ∣ s then thirdQS L alpha p else 1) *
      (if p ∣ r + s then dcM L beta p else 1)
  let g:ℕ → ℝ:=fun p ↦
    (if p ∣ r then gamma else 1) *
      (if p ∣ s then alpha else 1) *
      (if p ∣ r + s then beta else 1)
  have hnm :
      E7.An.dcy L z ⊆
        E7.An.dcC z :=
    E7.An.ths hL
  have hek :
      ∀ p ∈ E7.An.dcC z,
        p ∉ E7.An.dcy L z → f p = 1 := by
    intro p hjd hjc
    have hiS:=E7.An.tgL.mp hjd
    have hpL:p < L := by
      by_contra hiv
      exact hjc (E7.An.tgy.mpr
        ⟨Nat.le_of_not_gt hiv,hiS.2.1,hiS.1⟩)
    have hpr:¬p ∣ r:=hr p hiS.1 hpL
    have hps:¬p ∣ s:=hs p hiS.1 hpL
    simp [f,thirdQR,thirdQS,dcM,hpL,hpr,hps]
  have hon :
      ∀ p ∈ E7.An.dcy L z,f p = g p := by
    intro p hp
    have hpL:=(E7.An.tgy.mp hp).1
    simp [f,g,thirdQR,thirdQS,dcM,
      Nat.not_lt_of_ge hpL]
  unfold E7.An.dcA
  change (∏ p ∈ E7.An.dcC z,f p) =
    ∏ p ∈ E7.An.dcy L z,g p
  rw [← prod_subset hnm hek]
  exact prod_congr rfl hon
theorem thw
    {L z r s:ℕ} {gamma alpha beta:ℝ}
    (hL:3 ≤ L)
    (hr0:r ≠ 0) (hs0:s ≠ 0) (hmj:r + s ≠ 0)
    (hr:IsRough L r) (hs:IsRough L s)
    (hg0:0 ≤ gamma) (hg1:gamma ≤ 1)
    (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1) :
    gamma ^ daB L z r *
        alpha ^ daB L z s *
        beta ^ daB L z (r + s) ≤
      E7.An.dcA
        (E7.An.dcC z)
        (thirdQR L gamma) (thirdQS L alpha) (dcM L beta) r s := by
  have hbR :=
    E7.An.tgF
      (L:=L) (X:=z) hr0 hs0 hmj
      (qU:=gamma) (qV:=alpha) (qSum:=beta)
      hg0 hg1 ha0 ha1 hb0 hb1
  calc
    gamma ^ daB L z r *
          alpha ^ daB L z s *
          beta ^ daB L z (r + s) ≤
        E7.An.dcA
          (E7.An.dcy L z)
          (fun _ ↦ gamma) (fun _ ↦ alpha) (fun _ ↦ beta) r s:=hbR
    _ = E7.An.dcA
          (E7.An.dcC z)
          (thirdQR L gamma) (thirdQS L alpha) (dcM L beta) r s :=
      (thv hL hr hs).symm
theorem thx
    {L z r s:ℕ} {gamma alpha beta:ℝ}
    (hL:3 ≤ L)
    (hln:0 < r) (hmr:0 < s)
    (hr:IsRough L r) (hs:IsRough L s)
    (hg0:0 ≤ gamma) (hg1:gamma ≤ 1)
    (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1) :
    gamma ^ ArithmeticFunction.cardFactors r *
        alpha ^ ArithmeticFunction.cardFactors s *
        beta ^ daB L (r + s) (r + s) ≤
      E7.An.dcA
        (E7.An.dcC z)
        (thirdQR L gamma) (thirdQS L alpha) (dcM L beta) r s := by
  have hlr :=
    E7.An.tgx
      hg0 hg1 L z r
  have hmw :=
    E7.An.tgx
      ha0 ha1 L z s
  have hnA:0 < r + s:=Nat.add_pos_left hln s
  have hnC :
      beta ^ daB L (r + s) (r + s) ≤
        beta ^ daB L z (r + s) := by
    by_cases hz:z ≤ r + s
    · exact pow_le_pow_of_le_one hb0 hb1
        (E7.An.taW
          L (r + s) hz)
    · have hxz:r + s ≤ z:=Nat.le_of_not_ge hz
      have heq:daB L z (r + s) =
          daB L (r + s) (r + s) := by
        unfold daB E7.An.dam
        apply congrArg List.length
        apply List.filter_congr
        intro p hp
        have hiU:=Nat.dvd_of_mem_primeFactorsList hp
        have hiX:p ≤ r + s:=Nat.le_of_dvd hnA hiU
        simp only [decide_eq_decide]
        constructor
        · rintro ⟨hpL,_⟩
          exact ⟨hpL,hiX⟩
        · rintro ⟨hpL,_⟩
          exact ⟨hpL,hiX.trans hxz⟩
      rw [heq]
  have hgm:=thw
    (L:=L) (z:=z) (r:=r) (s:=s)
    hL hln.ne' hmr.ne' hnA.ne' hr hs
    hg0 hg1 ha0 ha1 hb0 hb1
  calc
    gamma ^ ArithmeticFunction.cardFactors r *
          alpha ^ ArithmeticFunction.cardFactors s *
          beta ^ daB L (r + s) (r + s) ≤
        gamma ^ daB L z r *
          alpha ^ daB L z s *
          beta ^ daB L z (r + s) := by
      exact mul_le_mul
        (mul_le_mul hlr hmw (by positivity) (by positivity))
        hnC (by positivity) (by positivity)
    _ ≤ E7.An.dcA
        (E7.An.dcC z)
        (thirdQR L gamma) (thirdQS L alpha) (dcM L beta) r s :=
      hgm
end
end E1.An

-- ResidualMeanBridge
namespace E7.An
open Finset
theorem Rough.oddRough {L n:ℕ} (h:Rough L n) :
    OddRough L n := by
  intro p hp hp2 hpL
  exact h p hp hpL
theorem thy
    {L X a Y:ℕ} {q:ℝ} (ha:1 ≤ a) (hq:0 ≤ q) :
    (∑ n ∈ Icc a Y,
        if Rough L n then
          q ^ dam L X n else 0) ≤
      ∑ n ∈ Icc 1 Y,
        if OddRough L n then
          q ^ dam L X n else 0 := by
  let f:ℕ → ℝ:=fun n ↦
    if Rough L n then q ^ dam L X n else 0
  let g:ℕ → ℝ:=fun n ↦
    if OddRough L n then q ^ dam L X n else 0
  have hjK (n:ℕ):f n ≤ g n := by
    dsimp [f,g]
    by_cases hr:Rough L n
    · rw [if_pos hr,if_pos hr.oddRough]
    · rw [if_neg hr]
      positivity
  have hnm:Icc a Y ⊆ Icc 1 Y := by
    intro n hn
    rw [mem_Icc] at hn ⊢
    exact ⟨ha.trans hn.1,hn.2⟩
  calc
    (∑ n ∈ Icc a Y,
        if Rough L n then
          q ^ dam L X n else 0) =
        ∑ n ∈ Icc a Y,f n:=rfl
    _ ≤ ∑ n ∈ Icc a Y,g n :=
      sum_le_sum fun n _ ↦ hjK n
    _ ≤ ∑ n ∈ Icc 1 Y,g n := by
      apply sum_le_sum_of_subset_of_nonneg hnm
      intro n _ _
      dsimp [g]
      split_ifs <;> positivity
    _ = _:=rfl
theorem thz
    {L X a Y:ℕ} {q:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hLY:L ≤ Y)
    (hY:2 ≤ Y) (ha:1 ≤ a)
    (hq0:0 ≤ q) (hq1:q ≤ 1) :
    (∑ n ∈ Icc a Y,
        if Rough L n then
          q ^ dam L X n else 0) ≤
      2 * ((Real.log 4 + 5) * Y / Real.log Y) *
        Real.exp
          (q * daX (L - 1) (min X Y) +
            daX (min X Y) Y + 38) := by
  exact (thy ha hq0).trans
    (tcF
      hL hLX hLY hY hq0 hq1)
end E7.An

-- ConflictDyadic
namespace E1.An
open Finset Real
open scoped ArithmeticFunction.Omega BigOperators
noncomputable section
noncomputable def dcS
    (N L:ℕ) (Kh Kt Ah At:ℝ) (X:ℕ):Finset dbH :=
  (conflictCoordinateSet N (headSource N L Ah Kh)
    (topSource N L At Kt)).filter fun q ↦
      X ≤ dbJ q ∧ dbJ q < 2 * X
def dcT:dbH ≃ (ℕ × ℕ) × ℕ where
  toFun q:=((dbJ q,dbK q),dbI q)
  invFun q:=((q.2,q.1.1),q.1.2)
  left_inv q := by rcases q with ⟨⟨t,r⟩,s⟩; rfl
  right_inv q := by rcases q with ⟨⟨r,s⟩,t⟩; rfl
@[simp] theorem thA (q:dbH) :
    dcT q =
      ((dbJ q,dbK q),dbI q):=rfl
@[simp] theorem thB (q:(ℕ × ℕ) × ℕ) :
    dcT.symm q = ((q.2,q.1.1),q.1.2):=rfl
noncomputable def dcU
    (N L:ℕ) (Kh Kt Ah At:ℝ) (X:ℕ):Finset ((ℕ × ℕ) × ℕ) :=
  (dcS N L Kh Kt Ah At X).map
    dcT.toEmbedding
@[simp] theorem thC
    (N L:ℕ) (Kh Kt Ah At:ℝ) (X:ℕ) :
    (dcU N L Kh Kt Ah At X).card =
      (dcS N L Kh Kt Ah At X).card := by
  simp [dcU]
noncomputable def dcV
    (L X:ℕ) (Kh Kt Ah At qh qt:ℝ):ℝ :=
  qh ^ Kh * qt ^ Kt *
    (log (16 * X) / log L) ^ (Ah * log qh + At * log qt)
theorem thD
    {L X:ℕ} (Kh Kt Ah At qh qt:ℝ)
    (hL:3 ≤ L) (hX:0 < X) (hqh:1 < qh) (hqt:1 < qt) :
    0 ≤ dcV L X Kh Kt Ah At qh qt := by
  unfold dcV
  have h1:(0:ℝ) ≤ qh ^ Kh:=Real.rpow_nonneg (by linarith) Kh
  have h2:(0:ℝ) ≤ qt ^ Kt:=Real.rpow_nonneg (by linarith) Kt
  have hLR:(1:ℝ) < (L:ℝ) := by exact_mod_cast (by omega:1 < L)
  have hgz:(0:ℝ) < log (L:ℝ):=Real.log_pos hLR
  have hXR:(1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hgO:(0:ℝ) ≤ log (16 * (X:ℝ)):=Real.log_nonneg (by linarith)
  exact mul_nonneg (mul_nonneg h1 h2)
    (Real.rpow_nonneg (div_nonneg hgO hgz.le) _)
noncomputable def dcW
    (L X Y:ℕ) (gamma:ℝ):ℝ :=
  ∑ t ∈ Icc 1 Y,
    if IsRough L t then gamma ^ daB L X t else 0
theorem thE
    {N L X:ℕ} {Kh Kt Ah At:ℝ} {q:dbH}
    (hX:0 < X)
    (hq:q ∈ dcS N L Kh Kt Ah At X) :
    dbI q ≤ N / X ^ 2 := by
  rw [dcS,mem_filter] at hq
  rcases hq with ⟨hkB,hXr,_hr2X⟩
  have hhF:=tex.mp hkB
  have hbJ:=hhF.2.2.2.2.2.2.2.2.2.2.1
  have hbN:=(tbz.mp hbJ).1
  have hbM:dbM q ≤ N:=(mem_upto.mp hbN).2
  have hbl:X ≤ dcN q :=
    hXr.trans (Nat.le_add_right _ _)
  have hsq:X ^ 2 ≤ dbJ q * dcN q := by
    simpa [pow_two] using Nat.mul_le_mul hXr hbl
  have hhX:dbI q * X ^ 2 ≤ N := by
    calc
      dbI q * X ^ 2 ≤
          dbI q * (dbJ q * dcN q) :=
        Nat.mul_le_mul_left _ hsq
      _ = dbM q := by
        simp [dbM,dcN]
        ring
      _ ≤ N:=hbM
  exact (Nat.le_div_iff_mul_le (by positivity:0 < X ^ 2)).2 hhX
theorem thF
    {N L X:ℕ} {Kh Kt Ah At:ℝ} (hX:0 < X) :
    dcU N L Kh Kt Ah At X ⊆
      (Ico X (2 * X) ×ˢ Icc 1 (8 * X)) ×ˢ Icc 1 (N / X ^ 2) := by
  intro z hz
  rw [dcU,mem_map] at hz
  rcases hz with ⟨q,hq,rfl⟩
  rw [dcS,mem_filter] at hq
  rcases hq with ⟨hkB,hXr,hlg⟩
  have hhF:=tex.mp hkB
  have hnL:1 ≤ dbI q:=hhF.1
  have hln:1 ≤ dbJ q:=hhF.2.2.1
  have hmr:1 ≤ dbK q:=hhF.2.2.2.2.1
  have hmY:dbK q < 2 * dbJ q :=
    hhF.2.2.2.2.2.2.2.2.1
  have hml:dbK q ≤ 8 * X := by omega
  exact mem_product.mpr
    ⟨mem_product.mpr
      ⟨mem_Ico.mpr ⟨hXr,hlg⟩,
        mem_Icc.mpr ⟨hmr,hml⟩⟩,
      mem_Icc.mpr ⟨hnL,thE hX
        (mem_filter.mpr ⟨hkB,hXr,hlg⟩)⟩⟩
theorem thG
    {N L X:ℕ} {Kh Kt Ah At qh qt:ℝ} {q:dbH}
    (hL:3 ≤ L) (hih:L ≤ 16 * X)
    (hAh:0 ≤ Ah) (hAt:0 ≤ At)
    (hqh:1 < qh) (hqt:1 < qt)
    (hq:q ∈ dcS N L Kh Kt Ah At X) :
    exp ((Ah * log qh + At * log qt) *
          log (log (dcN q) / log L) +
        Kh * log qh + Kt * log qt) ≤
      dcV L X Kh Kt Ah At qh qt := by
  rw [dcS,mem_filter] at hq
  rcases hq with ⟨hkB,_hXr,hlg⟩
  have hhF:=tex.mp hkB
  have hmg:dbK q < 2 * dbJ q :=
    hhF.2.2.2.2.2.2.2.2.1
  have hpa:dcN q ≤ 16 * X := by
    unfold dcN
    omega
  have haL:=thl hkB
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hmB:(0:ℝ) < dcN q := by
    exact_mod_cast (lt_of_lt_of_le (by omega:0 < L) haL)
  have hbk:0 < X := by omega
  have hae:(0:ℝ) < 16 * X := by positivity
  have hha :
      log (dcN q:ℝ) ≤ log (16 * X:ℝ) :=
    Real.strictMonoOn_log.monotoneOn hmB hae
      (by exact_mod_cast hpa)
  have hlD :
      log (dcN q:ℝ) / log L ≤
        log (16 * X:ℝ) / log L :=
    (div_le_div_iff_of_pos_right hgz).2 hha
  have hgJ:0 < log (dcN q:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < dcN q by omega))
  have hgq:0 < log (16 * X:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < 16 * X by omega))
  have hlC:0 < log (dcN q:ℝ) / log L :=
    div_pos hgJ hgz
  have hlx:0 < log (16 * X:ℝ) / log L :=
    div_pos hgq hgz
  have hM:0 ≤ Ah * log qh + At * log qt := by
    exact add_nonneg (mul_nonneg hAh (log_pos hqh).le)
      (mul_nonneg hAt (log_pos hqt).le)
  have hme :
      (log (dcN q:ℝ) / log L) ^
          (Ah * log qh + At * log qt) ≤
        (log (16 * X:ℝ) / log L) ^
          (Ah * log qh + At * log qt) :=
    Real.rpow_le_rpow hlC.le hlD hM
  have hlW :
      exp ((Ah * log qh + At * log qt) *
            log (log (dcN q) / log L) +
          Kh * log qh + Kt * log qt) =
        qh ^ Kh * qt ^ Kt *
          (log (dcN q:ℝ) / log L) ^
            (Ah * log qh + At * log qt) := by
    rw [Real.rpow_def_of_pos (by linarith:0 < qh),
      Real.rpow_def_of_pos (by linarith:0 < qt),
      Real.rpow_def_of_pos hlC]
    rw [← exp_add,← exp_add]
    congr 1
    ring
  rw [hlW]
  unfold dcV
  exact mul_le_mul_of_nonneg_left hme
    (mul_nonneg (Real.rpow_nonneg (by linarith:0 ≤ qh) Kh)
      (Real.rpow_nonneg (by linarith:0 ≤ qt) Kt))
theorem thH
    {L z:ℕ} {gamma alpha beta:ℝ}
    (hg0:0 ≤ gamma) (hg1:gamma ≤ 1)
    (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (r s:ℕ) :
    0 ≤ E7.An.dcA
      (E7.An.dcC z)
      (thirdQR L gamma) (thirdQS L alpha) (dcM L beta) r s := by
  unfold E7.An.dcA
  apply prod_nonneg
  intro p hp
  have hR:0 ≤ if p ∣ r then thirdQR L gamma p else (1:ℝ) := by
    split_ifs
    · exact (thirdQR_nonneg_le_one hg0 hg1 L p).1
    · norm_num
  have hS:0 ≤ if p ∣ s then thirdQS L alpha p else (1:ℝ) := by
    split_ifs
    · exact (thirdQS_nonneg_le_one ha0 ha1 L p).1
    · norm_num
  have hbf:0 ≤ if p ∣ r + s then dcM L beta p else (1:ℝ) := by
    split_ifs
    · exact (thirdQSum_nonneg_le_one hb0 hb1 L p).1
    · norm_num
  positivity
theorem thI
    {N L X z:ℕ} {Kh Kt Ah At qh qt:ℝ} {q:dbH}
    (hL:3 ≤ L) (hih:L ≤ 16 * X)
    (hAh:0 ≤ Ah) (hAt:0 ≤ At)
    (hqh:1 < qh) (hqt:1 < qt)
    (hq:q ∈ dcS N L Kh Kt Ah At X) :
    dcR L Kh Kt Ah At qh qt q ≤
      dcV L X Kh Kt Ah At qh qt *
        E7.An.dcA
          (E7.An.dcC z)
          (thirdQR L (dcQ qh qt))
          (thirdQS L (dcO qh))
          (dcM L (dcP qt))
          (dbJ q) (dbK q) *
        (if IsRough L (dbI q) then
          dcQ qh qt ^
            daB L X (dbI q) else 0) := by
  rw [dcS,mem_filter] at hq
  rcases hq with ⟨hkB,hXr,hlg⟩
  have hhF:=tex.mp hkB
  have hnL:0 < dbI q:=hhF.1
  have hln:0 < dbJ q:=hhF.2.2.1
  have hmr:0 < dbK q:=hhF.2.2.2.2.1
  have hmg:dbK q < 2 * dbJ q :=
    hhF.2.2.2.2.2.2.2.2.1
  have hpa:dcN q ≤ 8 * X := by
    unfold dcN
    omega
  have hlq:dbJ q ≤ 8 * X := by omega
  have hmv:dbK q ≤ 8 * X := by omega
  have hmc:=thj hkB
  have hbD:0 ≤ dcO qh := by
    unfold dcO
    positivity
  have hbE:dcO qh ≤ 1 := by
    unfold dcO
    exact inv_le_one_of_one_le₀ (by linarith)
  have hcd:0 ≤ dcP qt := by
    unfold dcP
    positivity
  have hce:dcP qt ≤ 1 := by
    unfold dcP
    exact inv_le_one_of_one_le₀ (by linarith)
  have heC:0 ≤ dcQ qh qt :=
    mul_nonneg hbD hcd
  have heD:dcQ qh qt ≤ 1 :=
    mul_le_one₀ hbE hcd hce
  have hcZ :
      daB L X (dbI q) ≤
        daB L (dcN q) (dbI q) :=
    E7.An.taW L
      (dbI q) (hXr.trans (Nat.le_add_right _ _))
  have hlR :
      dcQ qh qt ^
          daB L (dcN q) (dbI q) ≤
        dcQ qh qt ^ daB L X (dbI q) :=
    pow_le_pow_of_le_one heC heD hcZ
  have hiL:=thx
    (L:=L) (z:=z)
    hL hln hmr hmc.2.1 hmc.2.2
    heC heD hbD hbE hcd hce
  have hcs:=thG
    hL hih hAh hAt hqh hqt
    (mem_filter.mpr ⟨hkB,hXr,hlg⟩)
  rw [if_pos hmc.1]
  unfold dcR
  have hiM :
      0 ≤ dcQ qh qt ^ ArithmeticFunction.cardFactors (dbJ q) *
        dcO qh ^ ArithmeticFunction.cardFactors (dbK q) *
        dcP qt ^ daB L (dcN q) (dcN q) := by
    positivity
  have hoQ :
      0 ≤ E7.An.dcA
        (E7.An.dcC z)
        (thirdQR L (dcQ qh qt))
        (thirdQS L (dcO qh))
        (dcM L (dcP qt))
        (dbJ q) (dbK q) :=
    thH heC heD hbD hbE
      hcd hce _ _
  have hct:0 ≤ dcV L X Kh Kt Ah At qh qt :=
    thD Kh Kt Ah At qh qt hL (by omega) hqh hqt
  have het :
      exp ((Ah * log qh + At * log qt) *
            log (log (dcN q) / log L) +
          Kh * log qh + Kt * log qt) *
        (dcQ qh qt ^ ArithmeticFunction.cardFactors (dbJ q) *
          dcO qh ^ ArithmeticFunction.cardFactors (dbK q) *
          dcP qt ^ daB L (dcN q) (dcN q)) ≤
      dcV L X Kh Kt Ah At qh qt *
        E7.An.dcA
          (E7.An.dcC z)
          (thirdQR L (dcQ qh qt))
          (thirdQS L (dcO qh))
          (dcM L (dcP qt))
          (dbJ q) (dbK q) :=
    mul_le_mul hcs hiL hiM hct
  calc
    exp ((Ah * log qh + At * log qt) *
          log (log (dcN q) / log L) +
        Kh * log qh + Kt * log qt) *
      dcQ qh qt ^ daB L (dcN q) (dbI q) *
      dcQ qh qt ^ ArithmeticFunction.cardFactors (dbJ q) *
      dcO qh ^ ArithmeticFunction.cardFactors (dbK q) *
      dcP qt ^ daB L (dcN q) (dcN q) =
        (exp ((Ah * log qh + At * log qt) *
          log (log (dcN q) / log L) +
          Kh * log qh + Kt * log qt) *
          (dcQ qh qt ^ ArithmeticFunction.cardFactors (dbJ q) *
            dcO qh ^ ArithmeticFunction.cardFactors (dbK q) *
            dcP qt ^ daB L (dcN q) (dcN q))) *
          dcQ qh qt ^ daB L (dcN q) (dbI q) := by
            ring
    _ ≤ (dcV L X Kh Kt Ah At qh qt *
          E7.An.dcA
            (E7.An.dcC z)
            (thirdQR L (dcQ qh qt))
            (thirdQS L (dcO qh))
            (dcM L (dcP qt))
            (dbJ q) (dbK q)) *
          dcQ qh qt ^ daB L X (dbI q) :=
      mul_le_mul het hlR (by positivity)
        (mul_nonneg hct hoQ)
    _ = _ := by ring
theorem thJ
    {N L z X:ℕ} {Kh Kt Ah At qh qt:ℝ}
    (hL:3 ≤ L) (hih:L ≤ 16 * X)
    (hAh:0 ≤ Ah) (hAt:0 ≤ At)
    (hqh:1 < qh) (hqt:1 < qt) :
    ((dcS N L Kh Kt Ah At X).card:ℝ) ≤
      dcV L X Kh Kt Ah At qh qt *
        E7.An.dct
          (E7.An.dcu
            (P:=E7.An.dcC z)
            (thirdQR L (dcQ qh qt))
            (thirdQS L (dcO qh))
            (dcM L (dcP qt))) X *
        dcW L X (N / X ^ 2)
          (dcQ qh qt) := by
  classical
  let S:=dcU N L Kh Kt Ah At X
  let pairBox:=Ico X (2 * X) ×ˢ Icc 1 (8 * X)
  let residualBox:=Icc 1 (N / X ^ 2)
  let W:ℕ × ℕ → ℝ:=fun y ↦
    E7.An.dcA
      (E7.An.dcC z)
      (thirdQR L (dcQ qh qt))
      (thirdQS L (dcO qh))
      (dcM L (dcP qt)) y.1 y.2
  let res:ℕ → ℝ:=fun t ↦
    if IsRough L t then
      dcQ qh qt ^ daB L X t else 0
  let B:=dcV L X Kh Kt Ah At qh qt
  have hbk:0 < X := by omega
  have hnm:S ⊆ pairBox ×ˢ residualBox :=
    thF hbk
  have hcB :
      ((dcS N L Kh Kt Ah At X).card:ℝ) ≤
        ∑ z ∈ S,
          dcR L Kh Kt Ah At qh qt
            (dcT.symm z) := by
    rw [← thC]
    calc
      (S.card:ℝ) = ∑ _z ∈ S,(1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro z hz
        have hzS:z ∈ dcU N L Kh Kt Ah At X:=hz
        rw [dcU,mem_map] at hzS
        rcases hzS with ⟨q,hq,rfl⟩
        simp only [Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
        rw [dcS,mem_filter] at hq
        exact thr hqh hqt hq.1
  have hjK :
      ∀ z ∈ S,
        dcR L Kh Kt Ah At qh qt
            (dcT.symm z) ≤ B * W z.1 * res z.2 := by
    intro z hz
    have hzS:z ∈ dcU N L Kh Kt Ah At X:=hz
    rw [dcU,mem_map] at hzS
    rcases hzS with ⟨q,hq,rfl⟩
    simp only [Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
    exact thI
      hL hih hAh hAt hqh hqt hq
  have hbD:0 ≤ dcO qh := by unfold dcO; positivity
  have hbE:dcO qh ≤ 1 := by
    unfold dcO
    exact inv_le_one_of_one_le₀ (by linarith)
  have hcd:0 ≤ dcP qt := by unfold dcP; positivity
  have hce:dcP qt ≤ 1 := by
    unfold dcP
    exact inv_le_one_of_one_le₀ (by linarith)
  have heC:0 ≤ dcQ qh qt :=
    mul_nonneg hbD hcd
  have heD:dcQ qh qt ≤ 1 :=
    mul_le_one₀ hbE hcd hce
  have hit:∀ z ∈ pairBox ×ˢ residualBox,
      0 ≤ B * W z.1 * res z.2 := by
    intro z _hz
    have hB:0 ≤ B :=
      thD Kh Kt Ah At qh qt hL hbk hqh hqt
    have hW:0 ≤ W z.1 :=
      thH heC heD
        hbD hbE hcd hce _ _
    have hr:0 ≤ res z.2 := by
      dsimp only [res]
      split_ifs
      · exact pow_nonneg heC _
      · exact le_refl 0
    exact mul_nonneg (mul_nonneg hB hW) hr
  have hnp :
      (∑ z ∈ S,
          dcR L Kh Kt Ah At qh qt
            (dcT.symm z)) ≤
        ∑ z ∈ pairBox ×ˢ residualBox,B * W z.1 * res z.2 := by
    calc
      _ ≤ ∑ z ∈ S,B * W z.1 * res z.2:=sum_le_sum hjK
      _ ≤ ∑ z ∈ pairBox ×ˢ residualBox,B * W z.1 * res z.2 :=
        sum_le_sum_of_subset_of_nonneg hnm
          (fun z hz _ ↦ hit z hz)
  calc
    ((dcS N L Kh Kt Ah At X).card:ℝ) ≤
        ∑ z ∈ pairBox ×ˢ residualBox,B * W z.1 * res z.2 :=
      hcB.trans hnp
    _ = ∑ y ∈ pairBox,∑ t ∈ residualBox,B * W y * res t := by
      rw [sum_product]
    _ = ∑ y ∈ pairBox,(B * W y) * (∑ t ∈ residualBox,res t) := by
      apply sum_congr rfl
      intro y hy
      rw [mul_sum]
    _ = (B * (∑ y ∈ pairBox,W y)) *
        (∑ t ∈ residualBox,res t) := by
      rw [← sum_mul,← mul_sum]
    _ = dcV L X Kh Kt Ah At qh qt *
        E7.An.dct
          (E7.An.dcu
            (P:=E7.An.dcC z)
            (thirdQR L (dcQ qh qt))
            (thirdQS L (dcO qh))
            (dcM L (dcP qt))) X *
        dcW L X (N / X ^ 2)
          (dcQ qh qt) := by
      dsimp [B,pairBox,residualBox,W,res,
        dcW]
      rw [← E7.An.tgG]
end
end E1.An

-- ConflictWeights
namespace E1.An
open Finset Real
open scoped BigOperators
noncomputable section
def dcX:ℝ:=2.48933
def dcY:ℝ:=1.34288
def dcZ:ℝ:=dcX⁻¹
def dda:ℝ:=dcY⁻¹
def ddb:ℝ:=(dcX * dcY)⁻¹
def ddc (L p:ℕ):ℝ :=
  if p < L then 0 else ddb
def ddd (L p:ℕ):ℝ :=
  if p < L then 0 else dcZ
def dde (L p:ℕ):ℝ :=
  if p < L then 1 else dda
lemma thK:1 < dcX := by
  norm_num [dcX]
lemma thL:1 < dcY := by
  norm_num [dcY]
lemma thM :
    0 ≤ dcZ ∧ dcZ ≤ 1 := by
  norm_num [dcZ,dcX]
lemma thN :
    0 ≤ dda ∧ dda ≤ 1 := by
  norm_num [dda,dcY]
lemma thO :
    0 ≤ ddb ∧ ddb ≤ 1 := by
  norm_num [ddb,dcX,dcY]
lemma thP :
    ddb = dcZ * dda := by
  norm_num [ddb,dcZ,dda,dcX,
    dcY]
lemma thQ (L p:ℕ) :
    0 ≤ ddc L p ∧ ddc L p ≤ 1 := by
  unfold ddc
  split_ifs <;> simp_all [thO]
lemma thR (L p:ℕ) :
    0 ≤ ddd L p ∧ ddd L p ≤ 1 := by
  unfold ddd
  split_ifs <;> simp_all [thM]
lemma thS (L p:ℕ) :
    0 ≤ dde L p ∧ dde L p ≤ 1 := by
  unfold dde
  split_ifs <;> simp_all [thN]
theorem thT
    {L X:ℕ} (p:E7.An.dcC X)
    (hpL:(p:ℕ) < L) :
    E7.An.dcr
        (E7.An.dcu
          (P:=E7.An.dcC X)
          (ddc L) (ddd L) (dde L)) p =
      1 - 2 / (p:ℝ) + 1 / (p:ℝ) ^ 2 := by
  rw [E7.An.tgp]
  simp only [ddc,ddd,dde,if_pos hpL]
  have hp0:(p:ℝ) ≠ 0 := by
    exact_mod_cast
      (E7.An.tgL.mp p.property).1.ne_zero
  field_simp [hp0]
  ring
theorem thU
    {L X:ℕ} (p:E7.An.dcC X)
    (hpL:L ≤ (p:ℕ)) :
    E7.An.dcr
        (E7.An.dcu
          (P:=E7.An.dcC X)
          (ddc L) (ddd L) (dde L)) p =
      1 + (ddb + dcZ + dda - 3) / (p:ℝ) +
        (2 - ddb - dcZ - dda +
          ddb * dcZ * dda) /
            (p:ℝ) ^ 2 := by
  rw [E7.An.tgp]
  simp only [ddc,ddd,dde,
    if_neg (not_lt_of_ge hpL)]
  have hp0:(p:ℝ) ≠ 0 := by
    exact_mod_cast
      (E7.An.tgL.mp p.property).1.ne_zero
  field_simp [hp0]
  ring
theorem thV
    {L X:ℕ} (p:E7.An.dcC X) :
    E7.An.dcr
        (E7.An.dcu
          (P:=E7.An.dcC X)
          (ddc L) (ddd L) (dde L)) p =
      E7.An.dcr
        (E7.An.dcw
          (P:=E7.An.dcC X)
          (E7.An.mixedQU L ddb)
          (E7.An.mixedQW L dcZ)
          (E7.An.dcE L dda)) p := by
  by_cases hpL:(p:ℕ) < L
  · rw [thT p hpL,
      E7.An.tgP p hpL]
  · have hLp:L ≤ (p:ℕ):=Nat.le_of_not_gt hpL
    rw [thU p hLp,
      E7.An.tgQ p hLp]
theorem thW
    {L X:ℕ} (hL:2 ≤ L) (hLX:L ≤ X) :
    (∏ p:E7.An.dcC X,
      E7.An.dcr
        (E7.An.dcu
          (P:=E7.An.dcC X)
          (ddc L) (ddd L) (dde L)) p) ≤
      exp (E7.An.dcL L X
        ddb dcZ dda) := by
  calc
    _ = ∏ p:E7.An.dcC X,
        E7.An.dcr
          (E7.An.dcw
            (P:=E7.An.dcC X)
            (E7.An.mixedQU L ddb)
            (E7.An.mixedQW L dcZ)
            (E7.An.dcE L dda)) p := by
          apply Finset.prod_congr rfl
          intro p _hp
          exact thV p
    _ ≤ exp (E7.An.dcL L X
          ddb dcZ dda) :=
      E7.An.thf
        thO.1 thO.2
        thM.1 thM.2
        thN.1 thN.2
        hL hLX
end
end E1.An

-- ThreeFormSmallCutoff
namespace E7.An
open Real Finset
open scoped BigOperators
noncomputable section
theorem thX
    {L X:ℕ} (hXL:X < L) :
    dcG L X = dcF X := by
  unfold dcG dcF
  rw [filter_eq_self.mpr]
  intro p hp
  exact (tgL.mp hp).2.1.trans_lt hXL
theorem thY
    {L X:ℕ} {alpha beta s:ℝ} (hXL:X < L) :
    dcK L X alpha beta s =
      -2 * dcF X +
        2 * dcH X := by
  unfold dcK
  rw [thX hXL]
  ring
theorem thZ
    {L X:ℕ} {alpha beta s:ℝ}
    (hX:2 ≤ X) (hXL:X < L) :
    dcK L X alpha beta s ≤
      -2 * daS X + 3 := by
  rw [thY hXL,
    tgR hX]
  have hsq:=tgV X
  nlinarith
noncomputable def ddf (X:ℕ):ℝ :=
  -2 * dcI X +
    2 * dcJ X + 3
theorem tia
    {L X:ℕ} {alpha beta s:ℝ}
    (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (hs0:0 ≤ s) (hs1:s ≤ 1)
    (hX:2 ≤ X) (hXL:X < L) :
    (∏ p:dcC X,
        dcr
          (dcw (P:=dcC X)
            (mixedQU L alpha) (mixedQW L beta)
            (dcE L s)) p) ≤
      exp (ddf X) := by
  have hbR :=
    (thc
      ha0 ha1 hb0 hb1 hs0 hs1 L X).trans
        (exp_le_exp.mpr
          (thZ
            (alpha:=alpha) (beta:=beta) (s:=s) hX hXL))
  have hMX :=
    tgY hX (-2)
  refine hbR.trans ?_
  apply exp_le_exp.mpr
  unfold ddf
  norm_num at hMX ⊢
  linarith
end
end E7.An

-- WeightedLinearSieveBoundarySharp
namespace E7.An
open Finset
open scoped BigOperators
theorem tib
    {P:Finset ℕ} {z:ℕ} (hPz:P ⊆ Nat.primesLE z) :
    P.card ≤ z := by
  have hba:P ⊆ Icc 1 z := by
    intro p hp
    have hiS:=Nat.mem_primesLE.mp (hPz hp)
    exact mem_Icc.mpr ⟨hiS.2.one_le,hiS.1⟩
  have hcB:=card_le_card hba
  simpa using hcB
theorem tic
    {P:Finset ℕ} {z k:ℕ} (hPz:P ⊆ Nat.primesLE z) :
    Nat.choose P.card k ≤ z ^ k := by
  exact (Nat.choose_le_pow P.card k).trans
    (Nat.pow_le_pow_left
      (tib hPz) k)
theorem tid₀
    {P:Finset ℕ} {z X R:ℕ}
    (hz:1 ≤ z) (hPz:P ⊆ Nat.primesLE z) :
    (∑ k ∈ range (2 * R + 1),
        ∑ T ∈ (univ:Finset P).powersetCard k,
          (3:ℝ) ^ T.card *
            (9 * (X:ℝ) + dcl T)) ≤
      ((2 * R + 1:ℕ):ℝ) *
        (z:ℝ) ^ (2 * R) * (3:ℝ) ^ (2 * R) *
        (9 * (X:ℝ) + (z:ℝ) ^ (2 * R)) := by
  have hpz:∀ p ∈ P,p ≤ z:=fun p hp ↦
    (Nat.mem_primesLE.mp (hPz hp)).1
  have hcG :=
    tgs
      (P:=P) (z:=z) (X:=X) (m:=2 * R + 1) hpz
  have hoi (k:ℕ) (hk:k ∈ range (2 * R + 1)) :
      (Nat.choose P.card k:ℝ) *
          ((3:ℝ) ^ k *
            (9 * (X:ℝ) + (z:ℝ) ^ k)) ≤
        (z:ℝ) ^ (2 * R) *
          ((3:ℝ) ^ (2 * R) *
            (9 * (X:ℝ) + (z:ℝ) ^ (2 * R))) := by
    have hkR:k ≤ 2 * R := by
      rw [mem_range] at hk
      omega
    have hcH:=tic
      (P:=P) (z:=z) (k:=k) hPz
    have hpn:z ^ k ≤ z ^ (2 * R) :=
      Nat.pow_le_pow_right (by omega) hkR
    have hcI :
        (Nat.choose P.card k:ℝ) ≤ (z:ℝ) ^ (2 * R) := by
      exact_mod_cast hcH.trans hpn
    have hag :
        (3:ℝ) ^ k ≤ (3:ℝ) ^ (2 * R) :=
      pow_le_pow_right₀ (by norm_num) hkR
    have hpm :
        (z:ℝ) ^ k ≤ (z:ℝ) ^ (2 * R) :=
      pow_le_pow_right₀ (by exact_mod_cast hz) hkR
    have hfg :
        (3:ℝ) ^ k *
            (9 * (X:ℝ) + (z:ℝ) ^ k) ≤
          (3:ℝ) ^ (2 * R) *
            (9 * (X:ℝ) + (z:ℝ) ^ (2 * R)) := by
      exact mul_le_mul hag (add_le_add le_rfl hpm)
        (by positivity) (by positivity)
    exact mul_le_mul hcI hfg
      (by positivity) (by positivity)
  calc
    (∑ k ∈ range (2 * R + 1),
        ∑ T ∈ (univ:Finset P).powersetCard k,
          (3:ℝ) ^ T.card *
            (9 * (X:ℝ) + dcl T)) ≤
      ∑ k ∈ range (2 * R + 1),
        (Nat.choose P.card k:ℝ) *
          ((3:ℝ) ^ k *
            (9 * (X:ℝ) + (z:ℝ) ^ k)):=hcG
    _ ≤ ∑ _k ∈ range (2 * R + 1),
        (z:ℝ) ^ (2 * R) *
          ((3:ℝ) ^ (2 * R) *
            (9 * (X:ℝ) + (z:ℝ) ^ (2 * R))) :=
      sum_le_sum fun k hk ↦ hoi k hk
    _ = _ := by
      simp
      ring
theorem tie
    {P:Finset ℕ} {z:ℕ}
    (hkl:∀ p ∈ P,p.Prime)
    [∀ p:P,NeZero (p:ℕ)]
    (w ell:∀ p:P,
      ZMod (p:ℕ) × ZMod (p:ℕ) → ℝ)
    (hcQ:∀ (p:P) u,w p u + ell p u = 1)
    (hdA:∀ (p:P) u,0 ≤ ell p u)
    (hdB:∀ (p:P) u,ell p u ≤ 1)
    (hnD:∀ p:P,
      (dbX (p:ℕ) (ell p)).card ≤
        3 * (p:ℕ))
    (hPz:P ⊆ Nat.primesLE z)
    (hhC:∀ p:P,
      dco ell p ≤ 3 / (p:ℝ))
    (hz:1 ≤ z) (X R:ℕ) :
    dct w X ≤
      8 * (X:ℝ) ^ 2 * (∏ p:P,dcr w p) +
        8 * (X:ℝ) ^ 2 *
          ((3 * daS z) ^ (2 * R + 1) /
            ((2 * R + 1).factorial:ℝ)) +
        ((2 * R + 1:ℕ):ℝ) *
          (z:ℝ) ^ (2 * R) * (3:ℝ) ^ (2 * R) *
          (9 * (X:ℝ) + (z:ℝ) ^ (2 * R)) := by
  have hhD:∀ p:P,0 ≤ dco ell p:=fun p ↦
    (tgh
      hkl ell hdA hdB p).1
  have hnP :=
    tgu
      ell hhD hPz hhC (R:=R)
  have hob :
      8 * (X:ℝ) ^ 2 *
          ((∑ p:P,dco ell p) ^ (2 * R + 1) /
            ((2 * R + 1).factorial:ℝ)) ≤
        8 * (X:ℝ) ^ 2 *
          ((3 * daS z) ^ (2 * R + 1) /
            ((2 * R + 1).factorial:ℝ)) :=
    mul_le_mul_of_nonneg_left hnP (by positivity)
  have hci :=
    tid₀
      (P:=P) (X:=X) (R:=R) hz hPz
  calc
    dct w X ≤
        8 * (X:ℝ) ^ 2 * (∏ p:P,dcr w p) +
          8 * (X:ℝ) ^ 2 *
            ((∑ p:P,dco ell p) ^ (2 * R + 1) /
              ((2 * R + 1).factorial:ℝ)) +
          ∑ k ∈ range (2 * R + 1),
            ∑ T ∈ (univ:Finset P).powersetCard k,
              (3:ℝ) ^ T.card *
                (9 * (X:ℝ) + dcl T) :=
      tgk
        hkl w ell hcQ hdA hdB hnD X R
    _ ≤ _ :=
      add_le_add (add_le_add le_rfl hob) hci
end E7.An

-- ConflictBox
namespace E1.An
open Finset Real
open scoped BigOperators
noncomputable section
def ddg (L z:ℕ):ℝ :=
  if L ≤ z then
    E7.An.dcL L z
      ddb dcZ dda
  else E7.An.ddf z
theorem tif
    {L z:ℕ} (hL:2 ≤ L) (hz:2 ≤ z) :
    (∏ p:E7.An.dcC z,
      E7.An.dcr
        (E7.An.dcu
          (P:=E7.An.dcC z)
          (ddc L) (ddd L) (dde L)) p) ≤
      exp (ddg L z) := by
  by_cases hLz:L ≤ z
  · simpa [ddg,hLz] using
      (thW hL hLz)
  · have hzL:z < L:=Nat.lt_of_not_ge hLz
    calc
      _ = ∏ p:E7.An.dcC z,
          E7.An.dcr
            (E7.An.dcw
              (P:=E7.An.dcC z)
              (E7.An.mixedQU L ddb)
              (E7.An.mixedQW L dcZ)
              (E7.An.dcE L dda)) p := by
            apply Finset.prod_congr rfl
            intro p _hp
            exact thV p
      _ ≤ exp (E7.An.ddf z) :=
        E7.An.tia
          thO.1 thO.2
          thM.1 thM.2
          thN.1 thN.2
          hz hzL
      _ = exp (ddg L z) := by
        rw [ddg,if_neg hLz]
theorem tig
    {L z X R:ℕ} (hL:2 ≤ L) (hz:2 ≤ z) :
    E7.An.dct
        (E7.An.dcu
          (P:=E7.An.dcC z)
          (ddc L) (ddd L) (dde L)) X ≤
      8 * (X:ℝ) ^ 2 * exp (ddg L z) +
        8 * (X:ℝ) ^ 2 *
          ((3 * E7.An.daS z) ^ (2 * R + 1) /
            ((2 * R + 1).factorial:ℝ)) +
        ((2 * R + 1:ℕ):ℝ) *
          (z:ℝ) ^ (2 * R) * (3:ℝ) ^ (2 * R) *
          (9 * (X:ℝ) + (z:ℝ) ^ (2 * R)) := by
  let P:=E7.An.dcC z
  let w:=E7.An.dcu
    (P:=P) (ddc L) (ddd L) (dde L)
  let ell:=E7.An.dcv
    (P:=P) (ddc L) (ddd L) (dde L)
  have hkl:∀ p ∈ P,p.Prime :=
    fun p hp ↦ (E7.An.tgL.mp hp).1
  have hPz:P ⊆ Nat.primesLE z :=
    fun _p hp ↦ Finset.mem_of_mem_erase hp
  have hz1:1 ≤ z := by omega
  have hgl (p:P) (u:ZMod (p:ℕ) × ZMod (p:ℕ)) :
      0 ≤ w p u ∧ w p u ≤ 1 := by
    dsimp [w]
    exact E7.An.tfL
      (ddc L p) (ddd L p) (dde L p)
      (thQ L p).1
      (thQ L p).2
      (thR L p).1
      (thR L p).2
      (thS L p).1
      (thS L p).2 u
  have hcQ:∀ (p:P) u,w p u + ell p u = 1 := by
    intro p u
    simp [w,ell,E7.An.dcv]
  have hdA:∀ (p:P) u,0 ≤ ell p u :=
    fun p u ↦ sub_nonneg.mpr (hgl p u).2
  have hdB:∀ (p:P) u,ell p u ≤ 1 :=
    fun p u ↦ sub_le_self _ (hgl p u).1
  have hnD:∀ p:P,
      (E7.An.dbX (p:ℕ) (ell p)).card ≤
        3 * (p:ℕ) := by
    intro p
    dsimp [ell]
    exact E7.An.tgm
      (ddc L) (ddd L) (dde L) p
  have hhC:∀ p:P,
      E7.An.dco ell p ≤ 3 / (p:ℝ) :=
    E7.An.tgX
      hkl ell hdB hnD
  have hbR :=
    E7.An.tie
      (P:=P) (z:=z) hkl w ell hcQ hdA hdB hnD
      hPz hhC hz1 X R
  have hkt :
      (∏ p:P,E7.An.dcr w p) ≤
        exp (ddg L z) := by
    dsimp [P,w]
    exact tif hL hz
  have hkw :
      8 * (X:ℝ) ^ 2 *
          (∏ p:P,E7.An.dcr w p) ≤
        8 * (X:ℝ) ^ 2 *
          exp (ddg L z) :=
    mul_le_mul_of_nonneg_left hkt (by positivity)
  change E7.An.dct w X ≤ _
  exact hbR.trans
    (add_le_add (add_le_add hkw le_rfl) le_rfl)
end
end E1.An

-- ConflictExplicit
namespace E1.An
open Finset Real
open scoped BigOperators
noncomputable section
@[simp] theorem tih :
    dcO dcX = dcZ:=rfl
@[simp] theorem tii :
    dcP dcY = dda:=rfl
@[simp] theorem tij :
    dcQ dcX dcY = ddb := by
  rw [dcQ,tih,tii,
    ← thP]
@[simp] theorem tik (L:ℕ) :
    thirdQR L ddb = ddc L:=rfl
@[simp] theorem til (L:ℕ) :
    thirdQS L dcZ = ddd L:=rfl
@[simp] theorem tim (L:ℕ) :
    dcM L dda = dde L:=rfl
noncomputable def ddh
    (L X Y:ℕ):ℝ :=
  if 2 ≤ Y then
    if L ≤ Y then
      2 * ((log 4 + 5) * Y / log Y) *
        exp
          (ddb *
              E7.An.daX (L - 1) (min X Y) +
            E7.An.daX (min X Y) Y + 38)
    else
      2 * ((log 4 + 5) * Y / log Y) * exp 38
  else 1
theorem tin₀
    {L X Y:ℕ} (hL:3 ≤ L) (hLX:L ≤ X) :
    dcW L X Y ddb ≤
      ddh L X Y := by
  by_cases hY:2 ≤ Y
  · rw [ddh,if_pos hY]
    have hnk:=E7.An.thy
      (L:=L) (X:=X) (a:=1) (Y:=Y) (q:=ddb)
      (by omega:1 ≤ (1:ℕ)) thO.1
    have hjC:=E7.An.tcI
      hL hLX hY thO.1
        thO.2
    unfold dcW
    exact hnk.trans hjC
  · have hbp:Y ≤ 1 := by omega
    rw [ddh,if_neg hY]
    interval_cases Y
    · simp [dcW]
    · simp only [dcW,Finset.Icc_self,
        Finset.sum_singleton]
      have h1:daB L X 1 = 0 := by
        simp [daB,E7.An.dam]
      rw [h1,pow_zero]
      split_ifs <;> norm_num
noncomputable def ddi
    (L z X R:ℕ):ℝ :=
  8 * (X:ℝ) ^ 2 * exp (ddg L z) +
    8 * (X:ℝ) ^ 2 *
      ((3 * E7.An.daS z) ^ (2 * R + 1) /
        ((2 * R + 1).factorial:ℝ)) +
    ((2 * R + 1:ℕ):ℝ) *
      (z:ℝ) ^ (2 * R) * (3:ℝ) ^ (2 * R) *
      (9 * (X:ℝ) + (z:ℝ) ^ (2 * R))
theorem tio
    {L z X R:ℕ} (hL:2 ≤ L) (hz:2 ≤ z) :
    E7.An.dct
        (E7.An.dcu
          (P:=E7.An.dcC z)
          (ddc L) (ddd L) (dde L)) X ≤
      ddi L z X R := by
  simpa [ddi] using
    (tig (L:=L) (z:=z) (X:=X) (R:=R)
      hL hz)
theorem card_conflictDyadicCoordinateSet_le_explicit
    {N L z X R:ℕ} {Kh Kt:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hz:2 ≤ z) :
    ((dcS N L Kh Kt dby topSlope X).card:ℝ) ≤
      dcV L X Kh Kt dby topSlope
          dcX dcY *
        ddi L z X R *
        ddh L X (N / X ^ 2) := by
  have hbR:=thJ
    (N:=N) (L:=L) (z:=z) (X:=X)
    (Kh:=Kh) (Kt:=Kt) (Ah:=dby) (At:=topSlope)
    (qh:=dcX) (qt:=dcY)
    hL (by omega:L ≤ 16 * X)
      E7.An.teb
      E7.An.tec
      thK thL
  have hbS :
      ((dcS N L Kh Kt dby topSlope X).card:ℝ) ≤
        dcV L X Kh Kt dby topSlope
            dcX dcY *
          E7.An.dct
            (E7.An.dcu
              (P:=E7.An.dcC z)
              (ddc L) (ddd L) (dde L)) X *
          dcW L X (N / X ^ 2) ddb := by
    simpa only [tij,tih,
      tii,tik,til,
      tim] using hbR
  have hmM:=tio
    (L:=L) (z:=z) (X:=X) (R:=R) (by omega) hz
  have hlR:=tin₀
    (L:=L) (X:=X) (Y:=N / X ^ 2) hL hLX
  have hct :
      0 ≤ dcV L X Kh Kt dby topSlope
        dcX dcY :=
    thD Kh Kt dby topSlope
      dcX dcY hL (by omega)
      thK thL
  have hmN:0 ≤ ddi L z X R := by
    unfold ddi
    have hkl:0 ≤ E7.An.daS z := by
      unfold E7.An.daS
      positivity
    positivity
  have hhS :
      0 ≤ dcW L X (N / X ^ 2) ddb := by
    unfold dcW
    refine Finset.sum_nonneg ?_
    intro t _ht
    split_ifs
    · exact pow_nonneg thO.1 _
    · exact le_refl 0
  exact hbS.trans
    (mul_le_mul
      (mul_le_mul_of_nonneg_left hmM hct)
      hlR hhS (mul_nonneg hct hmN))
end
end E1.An

-- CoordinateCounting
namespace E7.An
open Finset
abbrev ddj:=(ℕ × ℕ) × ℕ
def mixedT (q:ddj):ℕ:=q.1.1
def mixedU (q:ddj):ℕ:=q.1.2
def mixedW (q:ddj):ℕ:=q.2
def ddk (q:ddj):ℕ:=2 * mixedU q + mixedW q
def ddl (q:ddj):ℕ :=
  mixedT q * mixedW q * ddk q
def ddm (q:ddj):ℕ :=
  mixedT q * mixedU q * ddk q
noncomputable def ddn
    (L N:ℕ) (Ab Kb Ao Ko:ℝ):Finset ddj :=
  (((Icc 1 N) ×ˢ (Icc 1 N)) ×ˢ (Icc 1 (6 * N))).filter fun q ↦
    Nat.Coprime (mixedU q) (mixedW q) ∧
      mixedW q ≤ 6 * mixedU q ∧
      ddk q ≤ 8 * mixedU q ∧
      ddl q ∈ oddHost N ∧
      N / 2 ≤ ddm q ∧ ddm q ≤ N ∧
      Rough L (mixedT q) ∧ Rough L (mixedU q) ∧
      Rough L (ddk q) ∧
      Odd (mixedT q) ∧ Odd (mixedU q) ∧ Odd (mixedW q) ∧
      Odd (ddk q) ∧
      daw L Ab Kb (ddm q) ∧
      daw L Ao Ko (ddl q)
end E7.An

-- FactorialTailBound
namespace E7.An
open Real
theorem tiq (R:ℕ) :
    R ^ R ≤ (2 * R).factorial := by
  have h :=
    Nat.factorial_mul_pow_sub_le_factorial
      (n:=R) (m:=2 * R) (by omega)
  have hel:1 ≤ R.factorial:=Nat.factorial_pos R
  have hjP :
      R ^ R ≤ R.factorial * R ^ R :=
    Nat.le_mul_of_pos_left _ hel
  calc
    R ^ R ≤ R.factorial * R ^ R:=hjP
    _ = R.factorial * R ^ (2 * R - R) := by
      congr 2
      omega
    _ ≤ (2 * R).factorial:=h
theorem tir (R:ℕ) :
    (R:ℝ) ^ R ≤ ((2 * R).factorial:ℝ) := by
  exact_mod_cast tiq R
theorem tis
    {μ:ℝ} {R:ℕ}
    (hμ0:0 ≤ μ) (hR:1 ≤ R)
    (hμR:μ ≤ R) (hpv:μ ^ 2 ≤ (R:ℝ) / 4) :
    μ ^ (2 * R + 1) / ((2 * R + 1).factorial:ℝ) ≤
      (1 / 4:ℝ) ^ R := by
  have hR0:(0:ℝ) < R := by exact_mod_cast hR
  have hoC:(0:ℝ) < ((2 * R).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_pos (2 * R)
  have hno:(0:ℝ) < ((2 * R + 1:ℕ):ℝ) := by
    exact_mod_cast (show 0 < 2 * R + 1 by omega)
  have hpw:μ / (2 * R + 1:ℕ) ≤ 1 := by
    apply (div_le_one₀ hno).mpr
    exact hμR.trans (by exact_mod_cast (show R ≤ 2 * R + 1 by omega))
  have hjS :
      μ ^ (2 * R) = (μ ^ 2) ^ R := by
    rw [← pow_mul]
  have hiE :
      μ ^ (2 * R) ≤ ((R:ℝ) / 4) ^ R := by
    rw [hjS]
    exact pow_le_pow_left₀ (sq_nonneg μ) hpv R
  have heo :
      (R:ℝ) ^ R ≤ ((2 * R).factorial:ℝ) :=
    tir R
  have hbe:0 < (R:ℝ) ^ R:=pow_pos hR0 R
  have heb :
      μ ^ (2 * R) / ((2 * R).factorial:ℝ) ≤
        (1 / 4:ℝ) ^ R := by
    calc
      μ ^ (2 * R) / ((2 * R).factorial:ℝ) ≤
          ((R:ℝ) / 4) ^ R /
            ((2 * R).factorial:ℝ) :=
        div_le_div_of_nonneg_right hiE hoC.le
      _ ≤ ((R:ℝ) / 4) ^ R / (R:ℝ) ^ R := by
        exact div_le_div_of_nonneg_left
          (by positivity) hbe heo
      _ = (1 / 4:ℝ) ^ R := by
        rw [← div_pow]
        congr 1
        field_simp [hR0.ne']
  have hlW :
      μ ^ (2 * R + 1) / ((2 * R + 1).factorial:ℝ) =
        (μ / (2 * R + 1:ℕ)) *
          (μ ^ (2 * R) / ((2 * R).factorial:ℝ)) := by
    rw [pow_succ,Nat.factorial_succ]
    push_cast
    field_simp
  rw [hlW]
  exact (mul_le_mul hpw heb
    (by positivity) (by norm_num)).trans (by simp)
end E7.An

-- ThreeFormBoxSharp
namespace E7.An
open Real Finset
open scoped BigOperators
noncomputable section
theorem tit
    {L z X R:ℕ} {alpha beta s:ℝ}
    (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (hs0:0 ≤ s) (hs1:s ≤ 1)
    (hL:2 ≤ L) (hLz:L ≤ z) :
    dct
        (dcw (P:=dcC z)
          (mixedQU L alpha) (mixedQW L beta)
          (dcE L s)) X ≤
      8 * (X:ℝ) ^ 2 *
          exp (dcL L z alpha beta s) +
        8 * (X:ℝ) ^ 2 *
          ((3 * daS z) ^ (2 * R + 1) /
            ((2 * R + 1).factorial:ℝ)) +
        ((2 * R + 1:ℕ):ℝ) *
          (z:ℝ) ^ (2 * R) * (3:ℝ) ^ (2 * R) *
          (9 * (X:ℝ) + (z:ℝ) ^ (2 * R)) := by
  let w:=dcw (P:=dcC z)
    (mixedQU L alpha) (mixedQW L beta) (dcE L s)
  let ell:=dcx (P:=dcC z)
    (mixedQU L alpha) (mixedQW L beta) (dcE L s)
  have hkl:∀ p ∈ dcC z,p.Prime :=
    fun p hp ↦ (tgL.mp hp).1
  have hiF:∀ p ∈ dcC z,p ≠ 2 :=
    fun p hp ↦ (tgL.mp hp).2.2
  have hPz:dcC z ⊆ Nat.primesLE z :=
    fun _ hp ↦ mem_of_mem_erase hp
  have hz:1 ≤ z := by omega
  have hgl (p:dcC z)
      (u:ZMod (p:ℕ) × ZMod (p:ℕ)) :
      0 ≤ w p u ∧ w p u ≤ 1 := by
    dsimp [w]
    exact tfM
      (mixedQU L alpha p) (mixedQW L beta p)
      (dcE L s p)
      (tgM ha0 ha1 L p).1
      (tgM ha0 ha1 L p).2
      (tgN hb0 hb1 L p).1
      (tgN hb0 hb1 L p).2
      (tgO hs0 hs1 L p).1
      (tgO hs0 hs1 L p).2 u
  have hcQ:∀ (p:dcC z) u,
      w p u + ell p u = 1 := by
    intro p u
    simp [w,ell,dcx]
  have hdA:∀ (p:dcC z) u,0 ≤ ell p u :=
    fun p u ↦ sub_nonneg.mpr (hgl p u).2
  have hdB:∀ (p:dcC z) u,ell p u ≤ 1 :=
    fun p u ↦ sub_le_self _ (hgl p u).1
  have hnD:∀ p:dcC z,
      (dbX (p:ℕ) (ell p)).card ≤
        3 * (p:ℕ) := by
    intro p
    dsimp [ell]
    exact tgo hkl hiF
      (mixedQU L alpha) (mixedQW L beta)
      (dcE L s) p
  have hhC:∀ p:dcC z,
      dco ell p ≤ 3 / (p:ℝ) :=
    tgX hkl ell hdB hnD
  have hbR :=
    tie
      (P:=dcC z) (z:=z)
      hkl w ell hcQ hdA hdB hnD
      hPz hhC hz X R
  have hkt :
      (∏ p:dcC z,dcr w p) ≤
        exp (dcL L z alpha beta s) := by
    dsimp [w]
    exact thf
      ha0 ha1 hb0 hb1 hs0 hs1 hL hLz
  have hkw :
      8 * (X:ℝ) ^ 2 *
          (∏ p:dcC z,dcr w p) ≤
        8 * (X:ℝ) ^ 2 *
          exp (dcL L z alpha beta s) :=
    mul_le_mul_of_nonneg_left hkt (by positivity)
  change dct w X ≤ _
  exact hbR.trans
    (add_le_add (add_le_add hkw le_rfl) le_rfl)
end
end E7.An

-- DyadicCover
namespace E7.An
open Finset
def ddp {α:Type*} [DecidableEq α]
    (S:Finset α) (coord:α → ℕ) (j:ℕ):Finset α :=
  S.filter fun x ↦
    2 ^ j ≤ coord x ∧ coord x < 2 * 2 ^ j
theorem tiu
    {α:Type*} [DecidableEq α]
    {S:Finset α} {coord:α → ℕ} {N:ℕ}
    (hjO:∀ x ∈ S,1 ≤ coord x)
    (hoI:∀ x ∈ S,coord x ≤ N) :
    (range (Nat.log 2 N + 1)).biUnion
        (ddp S coord) = S := by
  ext x
  constructor
  · intro hx
    rcases mem_biUnion.mp hx with ⟨j,_hj,hxj⟩
    exact (mem_filter.mp hxj).1
  · intro hx
    let j:=Nat.log 2 (coord x)
    have hcX:coord x ≠ 0 :=
      Nat.one_le_iff_ne_zero.mp (hjO x hx)
    have hfG:j ≤ Nat.log 2 N :=
      Nat.log_mono_right (hoI x hx)
    have hhq:2 ^ j ≤ coord x := by
      exact Nat.pow_log_le_self 2 hcX
    have hoJ:coord x < 2 * 2 ^ j := by
      have h :=
        Nat.lt_pow_succ_log_self Nat.one_lt_two (coord x)
      simpa [j,pow_succ,Nat.mul_comm] using h
    apply mem_biUnion.mpr
    exact ⟨j,mem_range.mpr (by omega),
      mem_filter.mpr ⟨hx,hhq,hoJ⟩⟩
theorem tiv
    {α:Type*} [DecidableEq α]
    {S:Finset α} {coord:α → ℕ} {N:ℕ}
    (hjO:∀ x ∈ S,1 ≤ coord x)
    (hoI:∀ x ∈ S,coord x ≤ N) :
    S.card ≤
      ∑ j ∈ range (Nat.log 2 N + 1),
        (ddp S coord j).card := by
  calc
    S.card =
        ((range (Nat.log 2 N + 1)).biUnion
          (ddp S coord)).card := by
      rw [tiu hjO hoI]
    _ ≤ ∑ j ∈ range (Nat.log 2 N + 1),
          (ddp S coord j).card :=
      card_biUnion_le
theorem tiw
    {α:Type*} [DecidableEq α]
    {S:Finset α} {coord:α → ℕ} {N:ℕ}
    (hjO:∀ x ∈ S,1 ≤ coord x)
    (hoI:∀ x ∈ S,coord x ≤ N) :
    (S.card:ℝ) ≤
      ∑ j ∈ range (Nat.log 2 N + 1),
        ((ddp S coord j).card:ℝ) := by
  exact_mod_cast tiv hjO hoI
end E7.An

-- MixedIndicator
namespace E7.An
open Finset Real
open scoped ArithmeticFunction.Omega
noncomputable section
theorem tix
    {L n:ℕ} (hn:2 ≤ n) (hmc:Rough L n) :
    L ≤ n := by
  obtain ⟨p,hjf,hiU⟩ :=
    Nat.exists_prime_and_dvd (by omega:n ≠ 1)
  have hpL:L ≤ p := by
    by_contra hiv
    exact hmc p hjf (Nat.lt_of_not_ge hiv) hiU
  exact hpL.trans (Nat.le_of_dvd (by omega) hiU)
theorem tiy
    {L N:ℕ} {Ab Kb Ao Ko:ℝ} {q:ddj}
    (hq:q ∈ ddn L N Ab Kb Ao Ko) :
    dam L (ddk q) (mixedT q) +
          ArithmeticFunction.cardFactors (mixedU q) +
          ArithmeticFunction.cardFactors (ddk q) =
      dam L (ddk q)
        (ddm q) := by
  have hkE:=hq
  rw [ddn,mem_filter] at hkE
  rcases hkE with
    ⟨hkC,_hcop,_hw6u,_hx8u,_haHost,_hbLower,
      _hbUpper,hnO,hoG,hoZ,_htOdd,
      _huOdd,_hwOdd,_hxOdd,_hbRegular,_haRegular⟩
  rcases mem_product.mp hkC with ⟨hoA,hoN⟩
  rcases mem_product.mp hoA with ⟨hnG,hoD⟩
  have ht0:0 < mixedT q:=(mem_Icc.mp hnG).1
  have hu0:0 < mixedU q:=(mem_Icc.mp hoD).1
  have hw0:0 < mixedW q:=(mem_Icc.mp hoN).1
  have hx0:0 < ddk q := by
    simp only [ddk]
    omega
  have hoF:mixedU q ≤ ddk q := by
    simp only [ddk]
    omega
  have hoE :
      dam L (ddk q) (mixedU q) =
        ArithmeticFunction.cardFactors (mixedU q) :=
    tgv
      hu0 hoF hoG
  have hoT :
      dam L (ddk q) (ddk q) =
        ArithmeticFunction.cardFactors (ddk q) :=
    tgv
      hx0 le_rfl hoZ
  rw [← hoE,← hoT]
  unfold ddm
  rw [taX
    (Nat.mul_ne_zero ht0.ne' hu0.ne') hx0.ne',
    taX ht0.ne' hu0.ne']
theorem tiz
    {L N:ℕ} {Ab Kb Ao Ko:ℝ} {q:ddj}
    (hq:q ∈ ddn L N Ab Kb Ao Ko) :
    dam L (ddk q) (mixedT q) +
          dam L (ddk q) (mixedW q) +
          ArithmeticFunction.cardFactors (ddk q) =
      dam L (ddk q)
        (ddl q) := by
  have hkE:=hq
  rw [ddn,mem_filter] at hkE
  rcases hkE with
    ⟨hkC,_hcop,_hw6u,_hx8u,_haHost,_hbLower,
      _hbUpper,_htRough,_huRough,hoZ,_htOdd,
      _huOdd,_hwOdd,_hxOdd,_hbRegular,_haRegular⟩
  rcases mem_product.mp hkC with ⟨hoA,hoN⟩
  rcases mem_product.mp hoA with ⟨hnG,_huBox⟩
  have ht0:0 < mixedT q:=(mem_Icc.mp hnG).1
  have hw0:0 < mixedW q:=(mem_Icc.mp hoN).1
  have hx0:0 < ddk q := by
    simp only [ddk]
    have hu0:0 < mixedU q:=(mem_Icc.mp _huBox).1
    omega
  have hoT :
      dam L (ddk q) (ddk q) =
        ArithmeticFunction.cardFactors (ddk q) :=
    tgv
      hx0 le_rfl hoZ
  rw [← hoT]
  unfold ddl
  rw [taX
    (Nat.mul_ne_zero ht0.ne' hw0.ne') hx0.ne',
    taX ht0.ne' hw0.ne']
theorem tiA
    {L N:ℕ} {Ab Kb Ao Ko:ℝ} {q:ddj}
    (hq:q ∈ ddn L N Ab Kb Ao Ko) :
    ((dam L (ddk q) (mixedT q) +
        ArithmeticFunction.cardFactors (mixedU q) +
        ArithmeticFunction.cardFactors (ddk q):ℕ):ℝ) ≤
      Ab * log (log (ddk q) / log L) + Kb := by
  have hkE:=hq
  rw [ddn,mem_filter] at hkE
  rcases hkE.2 with
    ⟨_hcop,_hw6u,_hx8u,_haHost,_hbLower,_hbUpper,
      _htRough,_huRough,hoZ,_htOdd,_huOdd,_hwOdd,
      _hxOdd,hbL,_haRegular⟩
  have hu0:0 < mixedU q := by
    rcases mem_product.mp hkE.1 with ⟨hoA,_hwBox⟩
    exact (mem_Icc.mp (mem_product.mp hoA).2).1
  have hw0:0 < mixedW q := by
    rcases mem_product.mp hkE.1 with ⟨_htuBox,hoN⟩
    exact (mem_Icc.mp hoN).1
  have hx2:2 ≤ ddk q := by
    simp only [ddk]
    omega
  have hLx:L ≤ ddk q :=
    tix hx2 hoZ
  have hlK :=
    hbL (ddk q) hLx
  rw [tiy hq]
  exact hlK
theorem tiB
    {L N:ℕ} {Ab Kb Ao Ko:ℝ} {q:ddj}
    (hq:q ∈ ddn L N Ab Kb Ao Ko) :
    ((dam L (ddk q) (mixedT q) +
        dam L (ddk q) (mixedW q) +
        ArithmeticFunction.cardFactors (ddk q):ℕ):ℝ) ≤
      Ao * log (log (ddk q) / log L) + Ko := by
  have hkE:=hq
  rw [ddn,mem_filter] at hkE
  rcases hkE.2 with
    ⟨_hcop,_hw6u,_hx8u,_haHost,_hbLower,_hbUpper,
      _htRough,_huRough,hoZ,_htOdd,_huOdd,_hwOdd,
      _hxOdd,_hbRegular,hbv⟩
  have hu0:0 < mixedU q := by
    rcases mem_product.mp hkE.1 with ⟨hoA,_hwBox⟩
    exact (mem_Icc.mp (mem_product.mp hoA).2).1
  have hw0:0 < mixedW q := by
    rcases mem_product.mp hkE.1 with ⟨_htuBox,hoN⟩
    exact (mem_Icc.mp hoN).1
  have hx2:2 ≤ ddk q := by
    simp only [ddk]
    omega
  have hLx:L ≤ ddk q :=
    tix hx2 hoZ
  have hlK :=
    hbv (ddk q) hLx
  rw [tiz hq]
  exact hlK
theorem tiC
    {L N:ℕ} {Ab Kb Ao Ko qb qo:ℝ} {q:ddj}
    (hqb:1 < qb) (hqo:1 < qo)
    (hq:q ∈ ddn L N Ab Kb Ao Ko) :
    (1:ℝ) ≤
      exp (
        log qb *
          (Ab * log (log (ddk q) / log L) + Kb -
            ((dam L (ddk q) (mixedT q) +
              ArithmeticFunction.cardFactors (mixedU q) +
              ArithmeticFunction.cardFactors
                (ddk q):ℕ):ℝ)) +
        log qo *
          (Ao * log (log (ddk q) / log L) + Ko -
            ((dam L (ddk q) (mixedT q) +
              dam L (ddk q) (mixedW q) +
              ArithmeticFunction.cardFactors
                (ddk q):ℕ):ℝ))) := by
  apply one_le_exp
  exact add_nonneg
    (mul_nonneg (log_pos hqb).le
      (sub_nonneg.mpr
        (tiA hq)))
    (mul_nonneg (log_pos hqo).le
      (sub_nonneg.mpr
        (tiB hq)))
noncomputable def ddq
    (L:ℕ) (Ab Kb Ao Ko qb qo:ℝ) (q:ddj):ℝ :=
  qb ^ Kb * qo ^ Ko *
    (log (ddk q) / log L) ^
      (Ab * log qb + Ao * log qo) *
    (1 / qb) ^ ArithmeticFunction.cardFactors (mixedU q) *
    (1 / qo) ^
      dam L (ddk q) (mixedW q) *
    (1 / (qb * qo)) ^
      ArithmeticFunction.cardFactors (ddk q) *
    (1 / (qb * qo)) ^
      dam L (ddk q) (mixedT q)
theorem tiD
    {L N:ℕ} {Ab Kb Ao Ko qb qo:ℝ} {q:ddj}
    (hL:3 ≤ L) (hqb:1 < qb) (hqo:1 < qo)
    (hq:q ∈ ddn L N Ab Kb Ao Ko) :
    (1:ℝ) ≤
      ddq L Ab Kb Ao Ko qb qo q := by
  let x:=ddk q
  let countT:=dam L x (mixedT q)
  let countU:=ArithmeticFunction.cardFactors (mixedU q)
  let countW:=dam L x (mixedW q)
  let countX:=ArithmeticFunction.cardFactors x
  let ratio:ℝ:=log x / log L
  have hkE:=hq
  rw [ddn,mem_filter] at hkE
  have hu0:0 < mixedU q := by
    rcases mem_product.mp hkE.1 with ⟨hoA,_hwBox⟩
    exact (mem_Icc.mp (mem_product.mp hoA).2).1
  have hw0:0 < mixedW q := by
    rcases mem_product.mp hkE.1 with ⟨_htuBox,hoN⟩
    exact (mem_Icc.mp hoN).1
  have hx2:2 ≤ x := by
    dsimp [x,ddk]
    omega
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hgO:0 < log (x:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < x by omega))
  have hlv:0 < ratio:=div_pos hgO hgz
  have hkS:0 < qb:=zero_lt_one.trans hqb
  have hkV:0 < qo:=zero_lt_one.trans hqo
  have hkT:0 < qb * qo:=mul_pos hkS hkV
  have hjT (r:ℝ) (hr:0 < r) (n:ℕ) :
      (1 / r) ^ n = exp (-(n:ℝ) * log r) := by
    have hbR:exp (-log r) = (1 / r:ℝ) := by
      rw [exp_neg,exp_log hr]
      exact (one_div r).symm
    calc
      (1 / r) ^ n = exp (-log r) ^ n := by rw [hbR]
      _ = exp ((n:ℝ) * (-log r)) :=
        (exp_nat_mul (-log r) n).symm
      _ = exp (-(n:ℝ) * log r) := by ring_nf
  have hhB :
      ddq L Ab Kb Ao Ko qb qo q =
        exp (
          log qb *
            (Ab * log ratio + Kb -
              (((countT + countU + countX:ℕ):ℝ))) +
          log qo *
            (Ao * log ratio + Ko -
              (((countT + countW + countX:ℕ):ℝ)))) := by
    unfold ddq
    dsimp [x,countT,countU,countW,countX,ratio]
    rw [Real.rpow_def_of_pos hkS,
      Real.rpow_def_of_pos hkV,
      Real.rpow_def_of_pos hlv,
      hjT qb hkS,hjT qo hkV,
      hjT (qb * qo) hkT,
      hjT (qb * qo) hkT,
      log_mul hkS.ne' hkV.ne']
    repeat' rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [hhB]
  simpa [x,ratio,countT,countU,countW,countX] using
    (tiC hqb hqo hq)
end
end E7.An

-- MixedOuterWeight
namespace E7.An
open Finset
open scoped ArithmeticFunction.Omega
noncomputable section
theorem tiE
    {L N:ℕ} {Ab Kb Ao Ko qb qo:ℝ} {q:ddj} {z:ℕ}
    (hL:3 ≤ L) (hqb:1 < qb) (hqo:1 < qo)
    (hzx:z ≤ ddk q)
    (hq:q ∈ ddn L N Ab Kb Ao Ko) :
    (1 / qb) ^ ArithmeticFunction.cardFactors (mixedU q) *
          (1 / qo) ^
            dam L (ddk q) (mixedW q) *
          (1 / (qb * qo)) ^
            ArithmeticFunction.cardFactors (ddk q) ≤
      dcB (dcC z)
        (mixedQU L (1 / qb)) (mixedQW L (1 / qo))
        (dcE L (1 / (qb * qo)))
        (mixedU q) (mixedW q) := by
  have hkE:=hq
  rw [ddn,mem_filter] at hkE
  rcases hkE with
    ⟨hkC,_hcop,_hw6u,_hx8u,_haHost,_hbLower,
      _hbUpper,_htRough,hoG,hoZ,_htOdd,
      _huOdd,_hwOdd,_hxOdd,_hbRegular,_haRegular⟩
  rcases mem_product.mp hkC with ⟨hoA,hoN⟩
  rcases mem_product.mp hoA with ⟨_htBox,hoD⟩
  have hu0:mixedU q ≠ 0 :=
    Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hoD).1
  have hw0:mixedW q ≠ 0 :=
    Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hoN).1
  have hx0:ddk q ≠ 0 := by
    simp only [ddk]
    omega
  have hkS:0 < qb:=zero_lt_one.trans hqb
  have hkV:0 < qo:=zero_lt_one.trans hqo
  have hkT:0 < qb * qo:=mul_pos hkS hkV
  have ha0:0 ≤ (1 / qb:ℝ) := by positivity
  have ha1:(1 / qb:ℝ) ≤ 1 :=
    (div_le_one₀ hkS).mpr hqb.le
  have hb0:0 ≤ (1 / qo:ℝ) := by positivity
  have hb1:(1 / qo:ℝ) ≤ 1 :=
    (div_le_one₀ hkV).mpr hqo.le
  have hs0:0 ≤ (1 / (qb * qo):ℝ) := by positivity
  have hkp:1 ≤ qb * qo := by
    nlinarith [mul_pos (sub_pos.mpr hqb) (sub_pos.mpr hqo)]
  have hs1:(1 / (qb * qo):ℝ) ≤ 1 :=
    (div_le_one₀ hkT).mpr hkp
  have hU :
      (1 / qb) ^ ArithmeticFunction.cardFactors (mixedU q) ≤
        (1 / qb) ^
          dam L z (mixedU q) :=
    tgx
      ha0 ha1 L z (mixedU q)
  have hW :
      (1 / qo) ^
          dam L (ddk q) (mixedW q) ≤
        (1 / qo) ^
          dam L z (mixedW q) :=
    pow_le_pow_of_le_one hb0 hb1
      (taW L (mixedW q) hzx)
  have hX :
      (1 / (qb * qo)) ^
          ArithmeticFunction.cardFactors (ddk q) ≤
        (1 / (qb * qo)) ^
          dam L z (ddk q) :=
    tgx
      hs0 hs1 L z (ddk q)
  have hgm :=
    thu
      hL hu0 hw0 hx0 hoG hoZ
      ha0 ha1 hb0 hb1 hs0 hs1
      (z:=z)
  calc
    (1 / qb) ^ ArithmeticFunction.cardFactors (mixedU q) *
          (1 / qo) ^
            dam L (ddk q) (mixedW q) *
          (1 / (qb * qo)) ^
            ArithmeticFunction.cardFactors (ddk q)
        ≤ (1 / qb) ^
              dam L z (mixedU q) *
            (1 / qo) ^
              dam L z (mixedW q) *
            (1 / (qb * qo)) ^
              dam L z (ddk q) := by
      exact mul_le_mul
        (mul_le_mul hU hW (by positivity) (by positivity))
        hX (by positivity) (by positivity)
    _ ≤ dcB (dcC z)
          (mixedQU L (1 / qb)) (mixedQW L (1 / qo))
          (dcE L (1 / (qb * qo)))
          (mixedU q) (mixedW q) :=
      hgm
end
end E7.An

-- MixedBoxAssembly
namespace E7.An
open Finset Real
open scoped ArithmeticFunction.Omega BigOperators
noncomputable section
noncomputable def ddr
    (L N:ℕ) (Ab Kb Ao Ko:ℝ) (X:ℕ):Finset ddj :=
  (ddn L N Ab Kb Ao Ko).filter fun q ↦
    mixedU q ∈ Ico X (2 * X) ∧ mixedW q ∈ Icc 1 (8 * X)
@[simp] theorem tiF
    {L N X:ℕ} {Ab Kb Ao Ko:ℝ} {q:ddj} :
    q ∈ ddr L N Ab Kb Ao Ko X ↔
      q ∈ ddn L N Ab Kb Ao Ko ∧
        mixedU q ∈ Ico X (2 * X) ∧
        mixedW q ∈ Icc 1 (8 * X) := by
  simp [ddr]
theorem tiG
    {L N X:ℕ} {Ab Kb Ao Ko:ℝ} {q:ddj}
    (hq:q ∈ ddr L N Ab Kb Ao Ko X) :
    X ≤ ddk q ∧ ddk q ≤ 16 * X := by
  have hhF:=tiF.mp hq
  have hoD:=mem_Ico.mp hhF.2.1
  have hkE:=hhF.1
  rw [ddn,mem_filter] at hkE
  have hoR:=hkE.2.2.2.1
  constructor
  · dsimp [ddk]
    omega
  · omega
theorem tiH
    {L N X:ℕ} {Ab Kb Ao Ko:ℝ} {q:ddj}
    (hq:q ∈ ddr L N Ab Kb Ao Ko X) :
    mixedT q ≤ N / (X * X) := by
  have hhF:=tiF.mp hq
  have hoD:=mem_Ico.mp hhF.2.1
  have hX0:0 < X := by omega
  have hoX:=(tiG hq).1
  have hkE:=hhF.1
  rw [ddn,mem_filter] at hkE
  rcases hkE.2 with
    ⟨_hcop,_hw6u,_hx8u,_haHost,_hbLower,hbM,
      _htRough,_huRough,_hxRough,_htOdd,_huOdd,_hwOdd,
      _hxOdd,_hbRegular,_haRegular⟩
  change mixedT q * mixedU q * ddk q ≤ N at hbM
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hX0 hX0)).2
  calc
    mixedT q * (X * X) ≤
        mixedT q * (mixedU q * ddk q) := by
      exact Nat.mul_le_mul_left _
        (Nat.mul_le_mul hoD.1 hoX)
    _ = mixedT q * mixedU q * ddk q := by ring
    _ ≤ N:=hbM
noncomputable def dds
    (L X:ℕ) (Ab Kb Ao Ko qb qo:ℝ):ℝ :=
  qb ^ Kb * qo ^ Ko *
    (log (16 * X) / log L) ^ (Ab * log qb + Ao * log qo)
noncomputable def ddt
    (L z X:ℕ) (qb qo:ℝ) (q:ddj):ℝ :=
  (if Rough L (mixedT q) then
      (1 / (qb * qo)) ^
        dam L X (mixedT q)
    else 0) *
    dcB (dcC z)
      (mixedQU L (1 / qb)) (mixedQW L (1 / qo))
      (dcE L (1 / (qb * qo)))
      (mixedU q) (mixedW q)
theorem tiI
    {L z u w:ℕ} {qb qo:ℝ}
    (hqb:1 < qb) (hqo:1 < qo) :
    0 ≤ dcB (dcC z)
      (mixedQU L (1 / qb)) (mixedQW L (1 / qo))
      (dcE L (1 / (qb * qo))) u w := by
  have hkS:0 < qb:=zero_lt_one.trans hqb
  have hkV:0 < qo:=zero_lt_one.trans hqo
  unfold dcB
  apply prod_nonneg
  intro p hp
  by_cases hpL:p < L
  · simp only [mixedQU,mixedQW,dcE,if_pos hpL]
    split_ifs <;> norm_num
  · simp only [mixedQU,mixedQW,dcE,if_neg hpL]
    split_ifs <;> positivity
theorem tiJ
    {L z X:ℕ} {qb qo:ℝ} (hqb:1 < qb) (hqo:1 < qo)
    (q:ddj) :
    0 ≤ ddt L z X qb qo q := by
  unfold ddt
  split_ifs
  · exact mul_nonneg (by positivity)
      (tiI hqb hqo)
  · simp
theorem tiK
    {L N z X:ℕ} {Ab Kb Ao Ko qb qo:ℝ} {q:ddj}
    (hL:3 ≤ L) (hX:1 ≤ X) (hzX:z ≤ X)
    (hqb:1 < qb) (hqo:1 < qo)
    (hM:0 ≤ Ab * log qb + Ao * log qo)
    (hq:q ∈ ddr L N Ab Kb Ao Ko X) :
    ddq L Ab Kb Ao Ko qb qo q ≤
      dds L X Ab Kb Ao Ko qb qo *
        ddt L z X qb qo q := by
  have hhF:=tiF.mp hq
  have hkD:=hhF.1
  have hoS:=tiG hq
  have hkE:=hkD
  rw [ddn,mem_filter] at hkE
  rcases hkE.2 with
    ⟨_hcop,_hw6u,_hx8u,_haHost,_hbLower,_hbUpper,
      hnO,_huRough,_hxRough,_htOdd,_huOdd,_hwOdd,
      _hxOdd,_hbRegular,_haRegular⟩
  have hkS:0 < qb:=zero_lt_one.trans hqb
  have hkV:0 < qo:=zero_lt_one.trans hqo
  have hko:0 < qb * qo:=mul_pos hkS hkV
  have hs0:0 ≤ (1 / (qb * qo):ℝ) := by positivity
  have hkp:1 ≤ qb * qo := by
    nlinarith [mul_pos (sub_pos.mpr hqb) (sub_pos.mpr hqo)]
  have hs1:(1 / (qb * qo):ℝ) ≤ 1 :=
    (div_le_one₀ hko).mpr hkp
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hx0:0 < ddk q := by omega
  have had:0 < 16 * X := by omega
  have hu1:1 ≤ mixedU q :=
    hX.trans (mem_Ico.mp hhF.2.1).1
  have hw1:1 ≤ mixedW q :=
    (mem_Icc.mp hhF.2.2).1
  have hgD :
      log (ddk q:ℝ) ≤ log (16 * X:ℕ) :=
    Real.strictMonoOn_log.monotoneOn
      (by simpa only [Set.mem_Ioi] using
        (show (0:ℝ) < ddk q by exact_mod_cast hx0))
      (by simpa only [Set.mem_Ioi] using
        (show (0:ℝ) < (16 * X:ℕ) by exact_mod_cast had))
      (by exact_mod_cast hoS.2)
  have hlw :
      0 ≤ log (ddk q) / log L := by
    have:0 < log (ddk q:ℝ) :=
      log_pos (by
        exact_mod_cast (show 1 < ddk q by
          dsimp [ddk]
          omega))
    positivity
  have hlz :
      log (ddk q) / log L ≤
        log (16 * X) / log L :=
    (div_le_div_iff_of_pos_right hgz).2
      (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hgD)
  have hlB :
      (log (ddk q) / log L) ^
          (Ab * log qb + Ao * log qo) ≤
        (log (16 * X) / log L) ^
          (Ab * log qb + Ao * log qo) :=
    Real.rpow_le_rpow hlw hlz hM
  have hiL :=
    tiE
      hL hqb hqo (hzX.trans hoS.1) hkD
  have hlR :
      (1 / (qb * qo)) ^
          dam L (ddk q) (mixedT q) ≤
        (1 / (qb * qo)) ^
          dam L X (mixedT q) :=
    pow_le_pow_of_le_one hs0 hs1
      (taW L (mixedT q) hoS.1)
  have hbZ :
      0 ≤ qb ^ Kb * qo ^ Ko := by
    exact mul_nonneg
      (Real.rpow_nonneg hkS.le Kb)
      (Real.rpow_nonneg hkV.le Ko)
  have hcg :
      0 ≤ (log (16 * X) / log L) ^
        (Ab * log qb + Ao * log qo) :=
    Real.rpow_nonneg (hlw.trans hlz) _
  have hiM :
      0 ≤
        (1 / qb) ^ ArithmeticFunction.cardFactors (mixedU q) *
          (1 / qo) ^
            dam L (ddk q) (mixedW q) *
          (1 / (qb * qo)) ^
            ArithmeticFunction.cardFactors (ddk q) := by
    positivity
  have hdd :
      0 ≤ dcB (dcC z)
        (mixedQU L (1 / qb)) (mixedQW L (1 / qo))
        (dcE L (1 / (qb * qo)))
        (mixedU q) (mixedW q) :=
    tiI hqb hqo
  have hlT :
      0 ≤ (1 / (qb * qo)) ^
        dam L (ddk q) (mixedT q) := by
    positivity
  have hoh :
      0 ≤
        (qb ^ Kb * qo ^ Ko *
            (log (16 * X) / log L) ^
              (Ab * log qb + Ao * log qo)) *
          dcB (dcC z)
            (mixedQU L (1 / qb)) (mixedQW L (1 / qo))
            (dcE L (1 / (qb * qo)))
            (mixedU q) (mixedW q) := by
    positivity
  have hcb :
      (qb ^ Kb * qo ^ Ko *
          (log (ddk q) / log L) ^
            (Ab * log qb + Ao * log qo)) *
        ((1 / qb) ^ ArithmeticFunction.cardFactors (mixedU q) *
          (1 / qo) ^
            dam L (ddk q) (mixedW q) *
          (1 / (qb * qo)) ^
            ArithmeticFunction.cardFactors (ddk q)) ≤
      (qb ^ Kb * qo ^ Ko *
          (log (16 * X) / log L) ^
            (Ab * log qb + Ao * log qo)) *
        dcB (dcC z)
          (mixedQU L (1 / qb)) (mixedQW L (1 / qo))
          (dcE L (1 / (qb * qo)))
          (mixedU q) (mixedW q) :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left hlB hbZ)
      hiL hiM
      (mul_nonneg hbZ hcg)
  unfold ddq dds
  unfold ddt
  rw [if_pos hnO]
  calc
    qb ^ Kb * qo ^ Ko *
            (log (ddk q) / log L) ^
              (Ab * log qb + Ao * log qo) *
          (1 / qb) ^
            ArithmeticFunction.cardFactors (mixedU q) *
          (1 / qo) ^
            dam L (ddk q) (mixedW q) *
          (1 / (qb * qo)) ^
            ArithmeticFunction.cardFactors (ddk q) *
          (1 / (qb * qo)) ^
            dam L (ddk q) (mixedT q)
        =
          ((qb ^ Kb * qo ^ Ko *
              (log (ddk q) / log L) ^
                (Ab * log qb + Ao * log qo)) *
            ((1 / qb) ^
                ArithmeticFunction.cardFactors (mixedU q) *
              (1 / qo) ^
                dam L
                  (ddk q) (mixedW q) *
              (1 / (qb * qo)) ^
                ArithmeticFunction.cardFactors (ddk q))) *
            (1 / (qb * qo)) ^
              dam L
                (ddk q) (mixedT q) := by ring
    _ ≤
          (qb ^ Kb * qo ^ Ko *
              (log (16 * X) / log L) ^
                (Ab * log qb + Ao * log qo) *
            dcB (dcC z)
              (mixedQU L (1 / qb)) (mixedQW L (1 / qo))
              (dcE L (1 / (qb * qo)))
              (mixedU q) (mixedW q)) *
            (1 / (qb * qo)) ^
              dam L X (mixedT q) := by
          exact mul_le_mul hcb hlR
            hlT hoh
    _ = qb ^ Kb * qo ^ Ko *
          (log (16 * X) / log L) ^
            (Ab * log qb + Ao * log qo) *
          ((1 / (qb * qo)) ^
              dam L X (mixedT q) *
            dcB (dcC z)
              (mixedQU L (1 / qb)) (mixedQW L (1 / qo))
              (dcE L (1 / (qb * qo)))
              (mixedU q) (mixedW q)) := by ring
def ddu (N X:ℕ):Finset ddj :=
  ((Icc 1 (N / (X * X))) ×ˢ Ico X (2 * X)) ×ˢ
    Icc 1 (8 * X)
theorem tiL
    {L N X:ℕ} {Ab Kb Ao Ko:ℝ} :
    ddr L N Ab Kb Ao Ko X ⊆
      ddu N X := by
  intro q hq
  have hhF:=tiF.mp hq
  rw [ddu,mem_product]
  refine ⟨?_,hhF.2.2⟩
  rw [mem_product]
  have hkE:=hhF.1
  rw [ddn,mem_filter] at hkE
  rcases mem_product.mp hkE.1 with ⟨hoA,_hwBox⟩
  have hnK:=(mem_Icc.mp (mem_product.mp hoA).1).1
  exact ⟨mem_Icc.mpr
    ⟨hnK,tiH hq⟩,hhF.2.1⟩
theorem tiM
    (L N z X:ℕ) (qb qo:ℝ) :
    (∑ q ∈ ddu N X,
        ddt L z X qb qo q) =
      (∑ t ∈ Icc 1 (N / (X * X)),
          if Rough L t then
            (1 / (qb * qo)) ^
              dam L X t
          else 0) *
        dct
          (dcw (P:=dcC z)
            (mixedQU L (1 / qb)) (mixedQW L (1 / qo))
            (dcE L (1 / (qb * qo)))) X := by
  rw [tgK]
  unfold ddu ddt
  simp only [sum_product]
  rw [sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rfl
theorem tiN
    {L N z X:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
    (hL:3 ≤ L) (hX:1 ≤ X) (hzX:z ≤ X)
    (hqb:1 < qb) (hqo:1 < qo)
    (hM:0 ≤ Ab * log qb + Ao * log qo) :
    ((ddr
        L N Ab Kb Ao Ko X).card:ℝ) ≤
      dds L X Ab Kb Ao Ko qb qo *
        dct
          (dcw (P:=dcC z)
            (mixedQU L (1 / qb)) (mixedQW L (1 / qo))
            (dcE L (1 / (qb * qo)))) X *
        (∑ t ∈ Icc 1 (N / (X * X)),
          if Rough L t then
            (1 / (qb * qo)) ^
              dam L X t
          else 0) := by
  let B:=ddr L N Ab Kb Ao Ko X
  let C:=dds L X Ab Kb Ao Ko qb qo
  have hcB :
      (B.card:ℝ) ≤
        ∑ q ∈ B,
          ddq L Ab Kb Ao Ko qb qo q := by
    calc
      (B.card:ℝ) = ∑ q ∈ B,(1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro q hq
        exact tiD hL hqb hqo
          (tiF.mp (by simpa [B] using hq)).1
  have hhB :
      (∑ q ∈ B,
          ddq L Ab Kb Ao Ko qb qo q) ≤
        C * ∑ q ∈ B,ddt L z X qb qo q := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    exact tiK
      hL hX hzX hqb hqo hM hq
  have hnm :
      B ⊆ ddu N X :=
    tiL
  have hmJ :
      (∑ q ∈ B,ddt L z X qb qo q) ≤
        ∑ q ∈ ddu N X,
          ddt L z X qb qo q :=
    sum_le_sum_of_subset_of_nonneg hnm
      (fun q _ _ ↦ tiJ hqb hqo q)
  have hC0:0 ≤ C := by
    dsimp [C,dds]
    have hkS:0 < qb:=zero_lt_one.trans hqb
    have hkV:0 < qo:=zero_lt_one.trans hqo
    have hgz:0 < log (L:ℝ) :=
      log_pos (by exact_mod_cast (show 1 < L by omega))
    have hac:1 < 16 * X := by omega
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hkS.le _)
        (Real.rpow_nonneg hkV.le _))
      (Real.rpow_nonneg
        (div_nonneg
          (log_nonneg (by exact_mod_cast hac.le)) hgz.le) _)
  calc
    ((ddr
        L N Ab Kb Ao Ko X).card:ℝ) =
        (B.card:ℝ):=rfl
    _ ≤ ∑ q ∈ B,
          ddq L Ab Kb Ao Ko qb qo q :=
      hcB
    _ ≤ C * ∑ q ∈ B,ddt L z X qb qo q :=
      hhB
    _ ≤ C * ∑ q ∈ ddu N X,
          ddt L z X qb qo q :=
      mul_le_mul_of_nonneg_left hmJ hC0
    _ = _ := by
      rw [tiM]
      dsimp [C]
      ring
noncomputable def ddv
    (L N X:ℕ) (qb qo:ℝ):ℝ :=
  let Y:=N / (X * X)
  2 * ((log 4 + 5) * Y / log Y) *
    exp
      ((1 / (qb * qo)) *
          daX (L - 1) (min X Y) +
        daX (min X Y) Y + 38)
theorem tiO
    {L X:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
    (hL:3 ≤ L) (hX:1 ≤ X)
    (hqb:1 < qb) (hqo:1 < qo) :
    0 ≤ dds L X Ab Kb Ao Ko qb qo := by
  unfold dds
  have hkS:0 < qb:=zero_lt_one.trans hqb
  have hkV:0 < qo:=zero_lt_one.trans hqo
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hac:1 < 16 * X := by omega
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hkS.le _)
      (Real.rpow_nonneg hkV.le _))
    (Real.rpow_nonneg
      (div_nonneg
        (log_nonneg (by exact_mod_cast hac.le)) hgz.le) _)
end
end E7.An

-- ThreeFormBoxAllCutoffs
namespace E7.An
open Real Finset
open scoped BigOperators
noncomputable section
theorem tiT
    {L z X R:ℕ} {alpha beta s:ℝ}
    (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (hs0:0 ≤ s) (hs1:s ≤ 1)
    (hz:2 ≤ z) (hzL:z < L) :
    dct
        (dcw (P:=dcC z)
          (mixedQU L alpha) (mixedQW L beta)
          (dcE L s)) X ≤
      8 * (X:ℝ) ^ 2 *
          exp (ddf z) +
        8 * (X:ℝ) ^ 2 *
          ((3 * daS z) ^ (2 * R + 1) /
            ((2 * R + 1).factorial:ℝ)) +
        ((2 * R + 1:ℕ):ℝ) *
          (z:ℝ) ^ (2 * R) * (3:ℝ) ^ (2 * R) *
          (9 * (X:ℝ) + (z:ℝ) ^ (2 * R)) := by
  let w:=dcw (P:=dcC z)
    (mixedQU L alpha) (mixedQW L beta) (dcE L s)
  let ell:=dcx (P:=dcC z)
    (mixedQU L alpha) (mixedQW L beta) (dcE L s)
  have hkl:∀ p ∈ dcC z,p.Prime :=
    fun p hp ↦ (tgL.mp hp).1
  have hiF:∀ p ∈ dcC z,p ≠ 2 :=
    fun p hp ↦ (tgL.mp hp).2.2
  have hPz:dcC z ⊆ Nat.primesLE z :=
    fun _ hp ↦ mem_of_mem_erase hp
  have hz1:1 ≤ z := by omega
  have hgl (p:dcC z)
      (u:ZMod (p:ℕ) × ZMod (p:ℕ)) :
      0 ≤ w p u ∧ w p u ≤ 1 := by
    dsimp [w]
    exact tfM
      (mixedQU L alpha p) (mixedQW L beta p)
      (dcE L s p)
      (tgM ha0 ha1 L p).1
      (tgM ha0 ha1 L p).2
      (tgN hb0 hb1 L p).1
      (tgN hb0 hb1 L p).2
      (tgO hs0 hs1 L p).1
      (tgO hs0 hs1 L p).2 u
  have hcQ:∀ (p:dcC z) u,
      w p u + ell p u = 1 := by
    intro p u
    simp [w,ell,dcx]
  have hdA:∀ (p:dcC z) u,0 ≤ ell p u :=
    fun p u ↦ sub_nonneg.mpr (hgl p u).2
  have hdB:∀ (p:dcC z) u,ell p u ≤ 1 :=
    fun p u ↦ sub_le_self _ (hgl p u).1
  have hnD:∀ p:dcC z,
      (dbX (p:ℕ) (ell p)).card ≤
        3 * (p:ℕ) := by
    intro p
    dsimp [ell]
    exact tgo hkl hiF
      (mixedQU L alpha) (mixedQW L beta)
      (dcE L s) p
  have hhC:∀ p:dcC z,
      dco ell p ≤ 3 / (p:ℝ) :=
    tgX hkl ell hdB hnD
  have hbR :=
    tie
      (P:=dcC z) (z:=z)
      hkl w ell hcQ hdA hdB hnD
      hPz hhC hz1 X R
  have hkt :
      (∏ p:dcC z,dcr w p) ≤
        exp (ddf z) := by
    dsimp [w]
    exact tia
      ha0 ha1 hb0 hb1 hs0 hs1 hz hzL
  have hkw :
      8 * (X:ℝ) ^ 2 *
          (∏ p:dcC z,dcr w p) ≤
        8 * (X:ℝ) ^ 2 *
          exp (ddf z) :=
    mul_le_mul_of_nonneg_left hkt (by positivity)
  change dct w X ≤ _
  exact hbR.trans
    (add_le_add (add_le_add hkw le_rfl) le_rfl)
noncomputable def ddA
    (L z:ℕ) (alpha beta s:ℝ):ℝ :=
  if L ≤ z then dcL L z alpha beta s
  else ddf z
theorem tiU
    {L z X R:ℕ} {alpha beta s:ℝ}
    (ha0:0 ≤ alpha) (ha1:alpha ≤ 1)
    (hb0:0 ≤ beta) (hb1:beta ≤ 1)
    (hs0:0 ≤ s) (hs1:s ≤ 1)
    (hL:2 ≤ L) (hz:2 ≤ z) :
    dct
        (dcw (P:=dcC z)
          (mixedQU L alpha) (mixedQW L beta)
          (dcE L s)) X ≤
      8 * (X:ℝ) ^ 2 *
          exp (ddA L z alpha beta s) +
        8 * (X:ℝ) ^ 2 *
          ((3 * daS z) ^ (2 * R + 1) /
            ((2 * R + 1).factorial:ℝ)) +
        ((2 * R + 1:ℕ):ℝ) *
          (z:ℝ) ^ (2 * R) * (3:ℝ) ^ (2 * R) *
          (9 * (X:ℝ) + (z:ℝ) ^ (2 * R)) := by
  by_cases hLz:L ≤ z
  · simpa [ddA,hLz] using
      (tit
        (L:=L) (z:=z) (X:=X) (R:=R)
        ha0 ha1 hb0 hb1 hs0 hs1 hL hLz)
  · have hzL:z < L:=Nat.lt_of_not_ge hLz
    simpa [ddA,hLz] using
      (tiT
        (L:=L) (z:=z) (X:=X) (R:=R)
        ha0 ha1 hb0 hb1 hs0 hs1 hz hzL)
end
end E7.An

-- MixedBoxAllCutoffs
namespace E7.An
open Finset Real
noncomputable section
def ddB
    (L z X R:ℕ) (qb qo:ℝ):ℝ :=
  8 * (X:ℝ) ^ 2 *
      exp (ddA L z
        (1 / qb) (1 / qo) (1 / (qb * qo))) +
    8 * (X:ℝ) ^ 2 *
      ((3 * daS z) ^ (2 * R + 1) /
        ((2 * R + 1).factorial:ℝ)) +
    ((2 * R + 1:ℕ):ℝ) *
      (z:ℝ) ^ (2 * R) * (3:ℝ) ^ (2 * R) *
      (9 * (X:ℝ) + (z:ℝ) ^ (2 * R))
theorem tiV
    {L N z X R:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
    (hL:3 ≤ L) (hLX:L ≤ X) (hz:2 ≤ z) (hzX:z ≤ X)
    (hY:L ≤ N / (X * X))
    (hqb:1 < qb) (hqo:1 < qo)
    (hM:0 ≤ Ab * log qb + Ao * log qo) :
    ((ddr
        L N Ab Kb Ao Ko X).card:ℝ) ≤
      dds L X Ab Kb Ao Ko qb qo *
        ddB L z X R qb qo *
        ddv L N X qb qo := by
  let alpha:ℝ:=1 / qb
  let beta:ℝ:=1 / qo
  let s:ℝ:=1 / (qb * qo)
  let Y:ℕ:=N / (X * X)
  have hkS:0 < qb:=zero_lt_one.trans hqb
  have hkV:0 < qo:=zero_lt_one.trans hqo
  have hko:0 < qb * qo:=mul_pos hkS hkV
  have hkp:1 ≤ qb * qo := by
    nlinarith [mul_pos (sub_pos.mpr hqb) (sub_pos.mpr hqo)]
  have ha0:0 ≤ alpha := by
    dsimp [alpha]
    positivity
  have ha1:alpha ≤ 1 := by
    dsimp [alpha]
    exact (div_le_one₀ hkS).mpr hqb.le
  have hb0:0 ≤ beta := by
    dsimp [beta]
    positivity
  have hb1:beta ≤ 1 := by
    dsimp [beta]
    exact (div_le_one₀ hkV).mpr hqo.le
  have hs0:0 ≤ s := by
    dsimp [s]
    positivity
  have hs1:s ≤ 1 := by
    dsimp [s]
    exact (div_le_one₀ hko).mpr hkp
  have hY2:2 ≤ Y := by
    dsimp [Y]
    omega
  have hbR :=
    tiN
      (N:=N) (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko)
      hL (by omega) hzX hqb hqo hM
  have hcm :
      dct
          (dcw (P:=dcC z)
            (mixedQU L alpha) (mixedQW L beta)
            (dcE L s)) X ≤
        ddB L z X R qb qo := by
    dsimp [ddB,alpha,beta,s]
    exact tiU
      ha0 ha1 hb0 hb1 hs0 hs1 (by omega) hz
  have hlR :
      (∑ t ∈ Icc 1 Y,
          if Rough L t then
            s ^ dam L X t
          else 0) ≤
        ddv L N X qb qo := by
    dsimp [ddv,Y,s]
    exact thz
      hL hLX hY hY2 (by norm_num) hs0 hs1
  have hcn :
      0 ≤ dct
        (dcw (P:=dcC z)
          (mixedQU L alpha) (mixedQW L beta)
          (dcE L s)) X := by
    rw [tgK]
    apply sum_nonneg
    intro p hp
    dsimp [alpha,beta,s]
    exact tiI hqb hqo
  have hlT :
      0 ≤ ∑ t ∈ Icc 1 Y,
        if Rough L t then
          s ^ dam L X t
        else 0 := by
    apply sum_nonneg
    intro t ht
    split_ifs <;> positivity
  have hkj :=
    tiO
      (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko)
      hL ((show 1 ≤ L by omega).trans hLX) hqb hqo
  have hmD :
      dds L X Ab Kb Ao Ko qb qo *
          dct
            (dcw (P:=dcC z)
              (mixedQU L alpha) (mixedQW L beta)
              (dcE L s)) X ≤
        dds L X Ab Kb Ao Ko qb qo *
          ddB L z X R qb qo :=
    mul_le_mul_of_nonneg_left hcm hkj
  have hmE :
      0 ≤ dds L X Ab Kb Ao Ko qb qo *
        ddB L z X R qb qo :=
    mul_nonneg hkj (hcn.trans hcm)
  dsimp [alpha,beta,s,Y] at hbR hlT hlR
  exact hbR.trans <|
    (mul_le_mul_of_nonneg_right hmD hlT).trans
      (mul_le_mul_of_nonneg_left hlR hmE)
end
end E7.An

-- SieveSchedule
namespace E7.An
def ddC (j:ℕ):ℕ :=
  Nat.log 2 (j + 1) + 1
def ddD (j:ℕ):ℕ :=
  128 * ddC j ^ 2
def ddE (j:ℕ):ℕ :=
  j / (16 * ddD j)
def ddF (j:ℕ):ℕ :=
  2 ^ ddE j
def ddG (j:ℕ):ℕ :=
  2 ^ j
theorem tiW (j:ℕ) :
    0 < ddC j := by
  unfold ddC
  omega
theorem tiX (j:ℕ) :
    0 < ddD j := by
  have hh:=tiW j
  simp only [ddD]
  exact Nat.mul_pos (by norm_num) (Nat.pow_pos hh)
theorem tiY (j:ℕ) :
    j + 1 < 2 ^ ddC j := by
  have h :=
    Nat.lt_pow_succ_log_self Nat.one_lt_two (j + 1)
  simpa [ddC] using h
theorem tiZ (j:ℕ) :
    ddC j ≤ j + 1 := by
  have h :=
    Nat.log_lt_self 2 (show j + 1 ≠ 0 by omega)
  unfold ddC
  omega
theorem tja
    {j:ℕ} (hdu:32 * ddD j ≤ j) :
    2 ≤ ddE j := by
  unfold ddE
  have hR:=tiX j
  apply (Nat.le_div_iff_mul_le
    (Nat.mul_pos (by norm_num) hR)).2
  omega
theorem tjb (j:ℕ) :
    16 * ddD j * ddE j ≤ j := by
  unfold ddE
  have h :=
    Nat.div_mul_le_self j (16 * ddD j)
  nlinarith
theorem tjc
    {j:ℕ} (hdu:32 * ddD j ≤ j) :
    j < 32 * ddD j * ddE j := by
  let d:=16 * ddD j
  let k:=ddE j
  have hd:0 < d := by
    dsimp [d]
    exact Nat.mul_pos (by norm_num) (tiX j)
  have hk2:2 ≤ k :=
    tja hdu
  have hdl:j % d + d * (j / d) = j :=
    Nat.mod_add_div j d
  have hhL:j % d < d:=Nat.mod_lt j hd
  have hfH:j < d * (k + 1) := by
    have hk:j / d = k := by
      rfl
    rw [hk] at hdl
    calc
      j = j % d + d * k:=hdl.symm
      _ < d + d * k:=Nat.add_lt_add_right hhL (d * k)
      _ = d * (k + 1) := by ring
  have hnn:k + 1 ≤ 2 * k := by omega
  calc
    j < d * (k + 1):=hfH
    _ ≤ d * (2 * k):=Nat.mul_le_mul_left d hnn
    _ = 32 * ddD j * ddE j := by
      dsimp [d,k]
      ring
theorem tjd (j:ℕ) :
    (ddF j ^ (2 * ddD j)) ^ 8 ≤
      ddG j := by
  have hef :=
    tjb j
  unfold ddF ddG
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  nlinarith
theorem tje
    {j:ℕ} (hdu:32 * ddD j ≤ j) :
    ((3:ℕ) ^ (2 * ddD j)) ^ 8 ≤
      ddG j := by
  unfold ddG
  rw [← pow_mul]
  calc
    3 ^ (2 * ddD j * 8) ≤
        4 ^ (2 * ddD j * 8) :=
      Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ (32 * ddD j) := by
      rw [show (4:ℕ) = 2 ^ 2 by norm_num,← pow_mul]
      ring_nf
    _ ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by norm_num) hdu
end E7.An

-- MixedGlobalAssembly
namespace E7.An
open Finset Real
noncomputable section
def ddH (j:ℕ):ℕ :=
  max 2 (ddF j)
theorem tjf (j:ℕ) :
    2 ≤ ddH j := by
  simp [ddH]
theorem tjg
    {j:ℕ} (hj:2 ≤ ddF j) :
    ddH j = ddF j := by
  exact max_eq_right hj
theorem tjh (j:ℕ) :
    ddF j ≤ ddG j := by
  have hdm:0 < 16 * ddD j :=
    Nat.mul_pos (by norm_num) (tiX j)
  have hej :
      ddE j ≤ j := by
    unfold ddE
    exact Nat.div_le_self j _
  unfold ddF ddG
  exact Nat.pow_le_pow_right (by norm_num) hej
def ddI
    (L N X:ℕ) (qb qo:ℝ):ℝ :=
  ∑ t ∈ Icc 1 (N / (X * X)),
    if Rough L t then
      (1 / (qb * qo)) ^ dam L X t
    else 0
theorem tji
    (L N X:ℕ) {qb qo:ℝ}
    (hqb:0 ≤ qb) (hqo:0 ≤ qo) :
    0 ≤ ddI L N X qb qo := by
  unfold ddI
  apply sum_nonneg
  intro t ht
  split_ifs <;> positivity
theorem tjj
    {L N z X R:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
    (hL:3 ≤ L) (hX:1 ≤ X)
    (hz:2 ≤ z) (hzX:z ≤ X)
    (hqb:1 < qb) (hqo:1 < qo)
    (hM:0 ≤ Ab * log qb + Ao * log qo) :
    ((ddr
        L N Ab Kb Ao Ko X).card:ℝ) ≤
      dds L X Ab Kb Ao Ko qb qo *
        ddB L z X R qb qo *
        ddI L N X qb qo := by
  let alpha:ℝ:=1 / qb
  let beta:ℝ:=1 / qo
  let s:ℝ:=1 / (qb * qo)
  have hkS:0 < qb:=zero_lt_one.trans hqb
  have hkV:0 < qo:=zero_lt_one.trans hqo
  have hko:0 < qb * qo:=mul_pos hkS hkV
  have hkp:1 ≤ qb * qo := by
    nlinarith [mul_pos (sub_pos.mpr hqb) (sub_pos.mpr hqo)]
  have ha0:0 ≤ alpha := by
    dsimp [alpha]
    positivity
  have ha1:alpha ≤ 1 := by
    dsimp [alpha]
    exact (div_le_one₀ hkS).mpr hqb.le
  have hb0:0 ≤ beta := by
    dsimp [beta]
    positivity
  have hb1:beta ≤ 1 := by
    dsimp [beta]
    exact (div_le_one₀ hkV).mpr hqo.le
  have hs0:0 ≤ s := by
    dsimp [s]
    positivity
  have hs1:s ≤ 1 := by
    dsimp [s]
    exact (div_le_one₀ hko).mpr hkp
  have hbR :=
    tiN
      (N:=N) (z:=z) (X:=X)
      (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko)
      hL hX hzX hqb hqo hM
  have hcm :
      dct
          (dcw (P:=dcC z)
            (mixedQU L alpha) (mixedQW L beta)
            (dcE L s)) X ≤
        ddB L z X R qb qo := by
    dsimp [ddB,alpha,beta,s]
    exact tiU
      ha0 ha1 hb0 hb1 hs0 hs1 (by omega) hz
  have hkj :=
    tiO
      (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko)
      hL hX hqb hqo
  have hlT :
      0 ≤ ∑ t ∈ Icc 1 (N / (X * X)),
        if Rough L t then
          (1 / (qb * qo)) ^ dam L X t
        else 0 := by
    apply sum_nonneg
    intro t ht
    split_ifs <;> positivity
  have hmD :
      dds L X Ab Kb Ao Ko qb qo *
          dct
            (dcw (P:=dcC z)
              (mixedQU L alpha) (mixedQW L beta)
              (dcE L s)) X ≤
        dds L X Ab Kb Ao Ko qb qo *
          ddB L z X R qb qo :=
    mul_le_mul_of_nonneg_left hcm hkj
  dsimp [alpha,beta,s] at hbR hmD
  exact hbR.trans <|
    mul_le_mul_of_nonneg_right hmD hlT
def ddJ (L N j:ℕ):Prop :=
  2 ≤ ddF j ∧
    L ≤ ddG j ∧
    ddF j ≤ ddG j ∧
    L ≤ N / (ddG j * ddG j)
instance ddK (L N j:ℕ) :
    Decidable (ddJ L N j) :=
  Classical.propDecidable _
def ddL (L j:ℕ):Prop :=
  ddH j ≤ ddG j
instance ddM (L j:ℕ) :
    Decidable (ddL L j) :=
  Classical.propDecidable _
def ddN
    (L N:ℕ) (Ab Kb Ao Ko qb qo:ℝ) (j:ℕ):ℝ :=
  dds L (ddG j) Ab Kb Ao Ko qb qo *
    ddB
      L (ddF j) (ddG j) (ddD j) qb qo *
    ddv L N (ddG j) qb qo
def ddO
    (L N:ℕ) (Ab Kb Ao Ko qb qo:ℝ) (j:ℕ):ℝ :=
  dds L (ddG j) Ab Kb Ao Ko qb qo *
    ddB
      L (ddH j)
        (ddG j) (ddD j) qb qo *
    ddI L N (ddG j) qb qo
def ddP
    (L N:ℕ) (Ab Kb Ao Ko:ℝ) (j:ℕ):ℝ :=
  ((ddr L N Ab Kb Ao Ko
    (ddG j)).card:ℝ)
def ddQ
    (L N:ℕ) (Ab Kb Ao Ko qb qo:ℝ) (j:ℕ):ℝ :=
  if ddL L j then
    ddO
      L N Ab Kb Ao Ko qb qo j
  else
    ddP L N Ab Kb Ao Ko j
def ddR
    (L N:ℕ) (Ab Kb Ao Ko qb qo:ℝ) (j:ℕ):ℝ :=
  if ddJ L N j then
    ddN L N Ab Kb Ao Ko qb qo j
  else
    ddQ L N Ab Kb Ao Ko qb qo j
theorem tjk
    {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
    (hL:3 ≤ L) (hqb:1 < qb) (hqo:1 < qo)
    (hM:0 ≤ Ab * log qb + Ao * log qo)
    (hj:ddJ L N j) :
    ((ddr L N Ab Kb Ao Ko
      (ddG j)).card:ℝ) ≤
      ddN
        L N Ab Kb Ao Ko qb qo j := by
  rcases hj with ⟨hz,hLX,hzX,hY⟩
  exact tiV
    (L:=L) (N:=N) (z:=ddF j)
    (X:=ddG j) (R:=ddD j)
    (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko)
    (qb:=qb) (qo:=qo)
    hL hLX hz hzX hY hqb hqo hM
theorem tjl
    {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
    (hL:3 ≤ L) (hqb:1 < qb) (hqo:1 < qo)
    (hM:0 ≤ Ab * log qb + Ao * log qo)
    (hj:ddL L j) :
    ((ddr L N Ab Kb Ao Ko
      (ddG j)).card:ℝ) ≤
      ddO
        L N Ab Kb Ao Ko qb qo j := by
  exact tjj
    (L:=L) (N:=N) (z:=ddH j)
    (X:=ddG j) (R:=ddD j)
    (Ab:=Ab) (Kb:=Kb) (Ao:=Ao) (Ko:=Ko)
    (qb:=qb) (qo:=qo)
    hL (by
      unfold ddG
      exact Nat.one_le_pow j 2 (by omega))
    (tjf j) hj
    hqb hqo hM
theorem tjm
    {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
    (hL:3 ≤ L) (hqb:1 < qb) (hqo:1 < qo)
    (hM:0 ≤ Ab * log qb + Ao * log qo) :
    ((ddr L N Ab Kb Ao Ko
      (ddG j)).card:ℝ) ≤
      ddQ
        L N Ab Kb Ao Ko qb qo j := by
  by_cases hj:ddL L j
  · rw [ddQ,if_pos hj]
    exact tjl
      hL hqb hqo hM hj
  · rw [ddQ,if_neg hj]
    exact le_rfl
theorem tjn
    {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
    (hL:3 ≤ L) (hqb:1 < qb) (hqo:1 < qo)
    (hM:0 ≤ Ab * log qb + Ao * log qo) :
    ((ddr L N Ab Kb Ao Ko
      (ddG j)).card:ℝ) ≤
      ddR L N Ab Kb Ao Ko qb qo j := by
  by_cases hj:ddJ L N j
  · rw [ddR,if_pos hj]
    exact tjk
      hL hqb hqo hM hj
  · rw [ddR,if_neg hj]
    exact tjm
      hL hqb hqo hM
end
end E7.An

-- MixedSmallBlocks
namespace E7.An
open Finset
noncomputable section
theorem tjo
    {L N X:ℕ} {Ab Kb Ao Ko:ℝ} (hXL:16 * X < L) :
    ddr L N Ab Kb Ao Ko X = ∅ := by
  ext q
  constructor
  · intro hq
    have hcf:=tiF.mp hq
    have hgi:=(tiG hq).2
    have hcW:=hcf.1
    rw [ddn,mem_filter] at hcW
    have hu0:0 < mixedU q :=
      (mem_Icc.mp
        (mem_product.mp (mem_product.mp hcW.1).1).2).1
    rcases hcW.2 with
      ⟨_hcop,_hw6u,_hx8u,_haHost,_hbLower,_hbUpper,
        _htRough,_huRough,hoZ,_htOdd,_huOdd,_hwOdd,
        _hxOdd,_hbRegular,_haRegular⟩
    have hw0:0 < mixedW q :=
      (mem_Icc.mp hcf.2.2).1
    have hx2:2 ≤ ddk q := by
      simp only [ddk]
      omega
    have hLx:L ≤ ddk q :=
      tix hx2 hoZ
    omega
  · simp
theorem tjp
    {L j:ℕ} (hj:1 ≤ j) :
    ddL L j := by
  unfold ddL ddH
  apply max_le
  · unfold ddG
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j:=Nat.pow_le_pow_right (by omega) hj
  · exact tjh j
theorem tjq
    {L j:ℕ} (hj:¬ddL L j) :
    j = 0 := by
  by_contra hj0
  exact hj
    (tjp
      (Nat.one_le_iff_ne_zero.mpr hj0))
theorem tjr
    {L N j:ℕ} {Ab Kb Ao Ko:ℝ}
    (hL:17 ≤ L)
    (hj:¬ddL L j) :
    ddr L N Ab Kb Ao Ko (ddG j) = ∅ := by
  have hj0:=tjq hj
  subst j
  apply tjo
  simp [ddG]
  omega
def ddS
    (L N:ℕ) (Ab Kb Ao Ko qb qo:ℝ) (j:ℕ):ℝ :=
  if 16 * ddG j < L then 0
  else ddR L N Ab Kb Ao Ko qb qo j
theorem tjs
    {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
    (hL:3 ≤ L) (hqb:1 < qb) (hqo:1 < qo)
    (hM:0 ≤ Ab * Real.log qb + Ao * Real.log qo) :
    ((ddr L N Ab Kb Ao Ko
      (ddG j)).card:ℝ) ≤
      ddS
        L N Ab Kb Ao Ko qb qo j := by
  by_cases hep:16 * ddG j < L
  · rw [ddS,if_pos hep,
      tjo hep]
    simp
  · rw [ddS,if_neg hep]
    exact tjn
      hL hqb hqo hM
end
end E7.An

-- SourceGlobalAssembly
namespace E7.An
open Finset
noncomputable section
theorem tjt (j:ℕ) :
    0 < ddG j := by
  unfold ddG
  positivity
theorem tju
    {j:ℕ} (hdu:32 * ddD j ≤ j) :
    2 ≤ ddF j := by
  have hk:2 ≤ ddE j :=
    tja hdu
  unfold ddF
  calc
    2 ≤ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ ddE j :=
      Nat.pow_le_pow_right (by norm_num) hk
end
end E7.An

-- ScheduledReduction
namespace E7.An
open Finset Real
noncomputable section
def ddV:ℝ:=2.48933
def ddW:ℝ:=1.34288
theorem tjv :
    1 < ddV := by
  norm_num [ddV]
theorem tjw :
    1 < ddW := by
  norm_num [ddW]
theorem tjx :
    0 ≤ dbu * log ddV +
      dbw * log ddW := by
  have hqb:0 < log ddV :=
    log_pos tjv
  have hqo:0 < log ddW :=
    log_pos tjw
  exact add_nonneg
    (mul_nonneg teb hqb.le)
    (mul_nonneg tec hqo.le)
end
end E7.An

-- LogPowerAsymptotics
namespace E7.An
open Filter Real Topology Asymptotics
noncomputable section
theorem tjy
    {η:ℝ} (hη:0 < η) (m:ℝ) :
    Tendsto (fun x:ℝ ↦ x ^ (-η) * log x ^ m)
      atTop (𝓝 0) := by
  have h :=
    (isLittleO_log_rpow_rpow_atTop m hη).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Real.rpow_neg hx.le]
  ring
theorem tjz
    {η:ℝ} (hη:0 < η) (m:ℝ) :
    Tendsto
      (fun x:ℝ ↦
        log x ^ (-η) * log (log x) ^ m)
      atTop (𝓝 0) := by
  exact
    (tjy hη m).comp
      Real.tendsto_log_atTop
theorem tjA
    {b c x:ℝ} (hb:0 < b) (hx:1 < x) :
    b ^ (c * log (log x)) =
      log x ^ (c * log b) := by
  have hhc:0 < log x:=log_pos hx
  rw [Real.rpow_def_of_pos hb,Real.rpow_def_of_pos hhc]
  congr 1
  ring
theorem tjB
    {b c x:ℝ} (hb:0 < b) (hx:1 < x) :
    b ^ (-(c * log (log x))) =
      log x ^ (-(c * log b)) := by
  simpa only [neg_mul] using
    (tjA (b:=b) (c:=-c) hb hx)
end
end E7.An

-- AsymptoticParameterSelection
namespace E7.An
open Filter Real Topology
noncomputable section
def ddX:ℝ:=3.3912
def ddY (L:ℕ):ℝ :=
  ddX * log (log L)
theorem tjC
    {C D η m:ℝ} (hC:0 ≤ C) (hD:0 < D) (hη:1 < η) :
    ∀ᶠ L:ℕ in atTop,
      C * log (L:ℝ) ^ (-η) * log (log (L:ℝ)) ^ m ≤
        E7.roughDensity L / D := by
  have heE:0 < η - 1:=sub_pos.mpr hη
  have hnM :=
    (tjz heE m).const_mul
      (D * C)
  have hcD :
      Tendsto (fun L:ℕ ↦ (L:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hnI:=hnM.comp hcD
  have hmR :
      ∀ᶠ L:ℕ in atTop,
        ((fun x:ℝ ↦
          (D * C) * (log x ^ (-(η - 1)) *
            log (log x) ^ m)) ∘
          (fun L:ℕ ↦ (L:ℝ))) L <
            mertensLowerConstant :=
    (tendsto_order.1 hnI).2 _
      (by simpa using mertensLowerConstant_pos)
  have hmQ :
      ∀ᶠ L:ℕ in atTop,
        (D * C) * (log (L:ℝ) ^ (1 - η) *
          log (log (L:ℝ)) ^ m) <
            mertensLowerConstant := by
    simpa only [Function.comp_apply,neg_sub] using hmR
  filter_upwards [hmQ,eventually_ge_atTop 3] with L hmS hL
  have hgn:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hhH :=
    tbr hL
  have hkb :
      log (L:ℝ) ^ (-η) * log (L:ℝ) =
        log (L:ℝ) ^ (1 - η) := by
    rw [← Real.rpow_add_one hgn.ne' (-η)]
    congr 1
    ring
  have het :
      C * log (L:ℝ) ^ (-η) *
          log (log (L:ℝ)) ^ m ≤
        (mertensLowerConstant / log (L:ℝ)) / D := by
    rw [div_div]
    apply (le_div_iff₀ (mul_pos hgn hD)).2
    calc
      C * log (L:ℝ) ^ (-η) *
            log (log (L:ℝ)) ^ m *
            (log (L:ℝ) * D) =
          (D * C) *
            (log (L:ℝ) ^ (1 - η) *
              log (log (L:ℝ)) ^ m) := by
        rw [← hkb]
        ring
      _ ≤ mertensLowerConstant:=hmS.le
  exact het.trans
    (div_le_div_of_nonneg_right hhH hD.le)
theorem tjD :
    1 < ddX * log dbx := by
  simpa [ddX,dbx] using
    E7.tdZ
theorem tjE :
    ∀ᶠ L:ℕ in atTop,
      2 * dbs
          dbw dbx *
          dbx ^ (-ddY L) ≤
        E7.roughDensity L / 64 := by
  have hbR :=
    tjC
      (C:=2 * dbs
        dbw dbx)
      (D:=64)
      (η:=ddX * log dbx)
      (m:=0)
      (by
        have:=tdQ tei
        positivity)
      (by norm_num)
      tjD
  filter_upwards [hbR,eventually_ge_atTop 3] with L hch hL
  have haK:(1:ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  rw [ddY,tjB
    (by linarith [tef]) haK]
  simpa using hch
end
end E7.An

-- ConflictSchedule
namespace E1.An
open Finset Real
open scoped BigOperators
noncomputable section
@[simp] theorem tjF :
    dcX = E7.An.ddV:=rfl
@[simp] theorem tjG :
    dcY = E7.An.ddW:=rfl
@[simp] theorem tjH :
    dcZ = 1 / E7.An.ddV := by
  simp [dcZ,dcX,
    E7.An.ddV,one_div]
@[simp] theorem tjI :
    dda = 1 / E7.An.ddW := by
  simp [dda,dcY,
    E7.An.ddW,one_div]
@[simp] theorem tjJ :
    ddb =
      1 / (E7.An.ddV *
        E7.An.ddW) := by
  simp [ddb,dcX,dcY,
    E7.An.ddV,
    E7.An.ddW,one_div]
theorem tjK
    (L z:ℕ) :
    ddg L z =
      E7.An.ddA L z
        (1 / E7.An.ddV)
        (1 / E7.An.ddW)
        (1 / (E7.An.ddV *
          E7.An.ddW)) := by
  unfold ddg
    E7.An.ddA
  by_cases hLz:L ≤ z
  · simp only [if_pos hLz]
    unfold E7.An.dcL
    rw [tjH,tjI,
      tjJ]
    have hjF :
        1 / (E7.An.ddV *
              E7.An.ddW) +
            1 / E7.An.ddV +
            1 / E7.An.ddW =
          1 / E7.An.ddV +
            1 / E7.An.ddW +
            1 / (E7.An.ddV *
              E7.An.ddW) := by
      ring
    have hhJ :
        1 - 1 / (E7.An.ddV *
              E7.An.ddW) -
            1 / E7.An.ddV -
            1 / E7.An.ddW =
          1 - 1 / E7.An.ddV -
            1 / E7.An.ddW -
            1 / (E7.An.ddV *
              E7.An.ddW) := by
      ring
    rw [hjF,hhJ]
  · simp [hLz]
theorem tjL
    (L z X R:ℕ) :
    ddi L z X R =
      E7.An.ddB
        L z X R E7.An.ddV
          E7.An.ddW := by
  unfold ddi
    E7.An.ddB
  rw [tjK]
theorem tjM
    (L X:ℕ) (Kh Kt:ℝ) :
    dcV L X Kh Kt dby topSlope
        dcX dcY =
      E7.An.dds L X
        E7.An.dbu Kh
        E7.An.dbw Kt
        E7.An.ddV
        E7.An.ddW:=rfl
theorem tjN
    (L N X:ℕ) :
    dcW L X (N / X ^ 2) ddb =
      E7.An.ddI L N X
        E7.An.ddV
        E7.An.ddW := by
  simp [dcW,
    E7.An.ddI,
    tjJ,pow_two]
theorem tjO
    {L N X:ℕ}
    (hY2:2 ≤ N / X ^ 2) (hLY:L ≤ N / X ^ 2) :
    ddh L X (N / X ^ 2) =
      E7.An.ddv L N X
        E7.An.ddV
        E7.An.ddW := by
  unfold ddh
    E7.An.ddv
  simp only [if_pos hY2,if_pos hLY]
  rw [tjJ]
  simp [pow_two]
theorem tjP
    {N L X:ℕ} {Kh Kt:ℝ}
    (hXL:16 * X < L) :
    dcS N L Kh Kt dby topSlope X = ∅ := by
  ext q
  constructor
  · intro hq
    have hhF := by
      rw [dcS,mem_filter] at hq
      exact hq
    have hLr:=thk hhF.1
    omega
  · simp
theorem tjQ
    {L N j:ℕ} {Kh:ℝ}
    (hL:3 ≤ L)
    (hj:E7.An.ddJ L N j) :
    ((dcS N L Kh
      (E7.An.ddY L)
      dby topSlope (E7.An.ddG j)).card:ℝ) ≤
      E7.An.ddN
        L N E7.An.dbu Kh
          E7.An.dbw
          (E7.An.ddY L)
          E7.An.ddV
          E7.An.ddW j := by
  rcases hj with ⟨hz,hLX,_hzX,hY⟩
  have hY2:2 ≤ N /
      (E7.An.ddG j *
        E7.An.ddG j) := by omega
  have hbR:=card_conflictDyadicCoordinateSet_le_explicit
    (N:=N) (L:=L) (z:=E7.An.ddF j)
    (X:=E7.An.ddG j)
    (R:=E7.An.ddD j)
    (Kh:=Kh) (Kt:=E7.An.ddY L)
    hL hLX hz
  rw [tjM,
    tjL,
    tjO
      (by simpa [pow_two] using hY2)
      (by simpa [pow_two] using hY)] at hbR
  simpa [E7.An.ddN] using hbR
theorem tjR
    {L N j:ℕ} {Kh:ℝ}
    (hL:3 ≤ L)
    (hih:¬16 * E7.An.ddG j < L)
    (hj:E7.An.ddL L j) :
    ((dcS N L Kh
      (E7.An.ddY L)
      dby topSlope (E7.An.ddG j)).card:ℝ) ≤
      E7.An.ddO
        L N E7.An.dbu Kh
          E7.An.dbw
          (E7.An.ddY L)
          E7.An.ddV
          E7.An.ddW j := by
  let X:=E7.An.ddG j
  let z:=E7.An.ddH j
  let R:=E7.An.ddD j
  have hii:L ≤ 16 * X:=Nat.le_of_not_gt hih
  have hbR:=thJ
    (N:=N) (L:=L) (z:=z) (X:=X)
    (Kh:=Kh) (Kt:=E7.An.ddY L)
    (Ah:=dby) (At:=topSlope)
    (qh:=dcX) (qt:=dcY)
    hL hii
      E7.An.teb
      E7.An.tec
      thK thL
  have hbS :
      ((dcS N L Kh
        (E7.An.ddY L)
        dby topSlope X).card:ℝ) ≤
        dcV L X Kh
            (E7.An.ddY L) dby topSlope
            dcX dcY *
          E7.An.dct
            (E7.An.dcu
              (P:=E7.An.dcC z)
              (ddc L) (ddd L) (dde L)) X *
          dcW L X (N / X ^ 2)
            ddb := by
    simpa only [tij,tih,
      tii,tik,til,
      tim] using hbR
  have hcm:=tio
    (L:=L) (z:=z) (X:=X) (R:=R)
    (by omega) (E7.An.tjf j)
  have hct :
      0 ≤ dcV L X Kh
        (E7.An.ddY L) dby topSlope
        dcX dcY :=
    thD Kh (E7.An.ddY L)
      dby topSlope dcX dcY (by omega) (by omega)
      thK thL
  have hlT :
      0 ≤ dcW L X (N / X ^ 2) ddb := by
    unfold dcW
    refine Finset.sum_nonneg ?_
    intro t _ht
    split_ifs
    · exact pow_nonneg thO.1 _
    · exact le_refl 0
  have hmC:=hbS.trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcm hct) hlT
  rw [tjM,
    tjL,
    tjN] at hmC
  simpa [X,z,R,
    E7.An.ddO] using hmC
theorem card_conflictDyadicCoordinateSet_le_refinedScheduledBlock
    {L N j:ℕ} {Kh:ℝ}
    (hL:17 ≤ L) :
    ((dcS N L Kh
      (E7.An.ddY L)
      dby topSlope (E7.An.ddG j)).card:ℝ) ≤
      E7.An.ddS
        L N E7.An.dbu Kh
          E7.An.dbw
          (E7.An.ddY L)
          E7.An.ddV
          E7.An.ddW j := by
  by_cases hep:16 * E7.An.ddG j < L
  · rw [E7.An.ddS,if_pos hep,
      tjP hep]
    simp
  · rw [E7.An.ddS,if_neg hep]
    by_cases heH:E7.An.ddJ L N j
    · rw [E7.An.ddR,if_pos heH]
      exact tjQ
        (by omega) heH
    · rw [E7.An.ddR,if_neg heH]
      have hbG :
          E7.An.ddL L j := by
        by_contra hiv
        have hj0 :=
          E7.An.tjq
            hiv
        subst j
        exact hep (by
          simp [E7.An.ddG]
          omega)
      rw [E7.An.ddQ,
        if_pos hbG]
      exact tjR
        (by omega) hep hbG
end
end E1.An

-- SieveScheduleAsymptotic
namespace E7.An
open Filter Real Asymptotics
noncomputable section
def ddZ:ℝ :=
  32768 / log 2 ^ 2
theorem tjT :
    0 < ddZ := by
  unfold ddZ
  positivity [Real.log_pos (by norm_num:(1:ℝ) < 2)]
theorem tjU
    {j:ℕ} (hj:1 ≤ j) :
    (ddC j:ℝ) ≤
      2 * (log (j + 1:ℕ) / log 2) := by
  have hn:2 ≤ j + 1 := by omega
  have hig :
      (Nat.log 2 (j + 1):ℝ) ≤
        log (j + 1:ℕ) / log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb (j + 1) 2
  have hgr:0 < log (2:ℝ) :=
    Real.log_pos (by norm_num)
  have hgX :
      log (2:ℝ) ≤ log (j + 1:ℕ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (by norm_num:(2:ℝ) ∈ Set.Ioi 0)
      (by
        simpa only [Set.mem_Ioi]
          using (show (0:ℝ) < (j + 1:ℕ) by positivity))
      (by exact_mod_cast hn)
  have hiG :
      (1:ℝ) ≤ log (j + 1:ℕ) / log 2 := by
    exact (le_div_iff₀ hgr).2 (by simpa using hgX)
  unfold ddC
  push_cast
  norm_num [Nat.cast_add] at hig hiG ⊢
  linarith
theorem tjV
    {j:ℕ} (hj:1 ≤ j) :
    (ddC j:ℝ) ^ 2 ≤
      4 * log (j + 1:ℕ) ^ 2 / log 2 ^ 2 := by
  have heS:=tjU hj
  have heU:0 ≤ (ddC j:ℝ) := by positivity
  have hgr:0 < log (2:ℝ) :=
    Real.log_pos (by norm_num)
  have hgo:0 ≤ log (j + 1:ℕ) :=
    Real.log_natCast_nonneg _
  have hlw :
      0 ≤ log (j + 1:ℕ) / log 2 := by positivity
  have hmX :=
    (sq_le_sq₀ heU
      (mul_nonneg (by norm_num) hlw)).2 heS
  calc
    (ddC j:ℝ) ^ 2
        ≤ (2 * (log (j + 1:ℕ) / log 2)) ^ 2:=hmX
    _ = 4 * log (j + 1:ℕ) ^ 2 / log 2 ^ 2 := by ring
theorem tjW :
    ∀ᶠ j:ℕ in atTop,32 * ddD j ≤ j := by
  have hlo :
      (fun x:ℝ ↦ ddZ * log x ^ 2)
          =o[atTop] (fun x:ℝ ↦ x) :=
    Real.isLittleO_pow_log_id_atTop.const_mul_left
      ddZ
  have hmQ :
      ∀ᶠ x:ℝ in atTop,
        ‖ddZ * log x ^ 2‖ ≤ ‖x‖ :=
    hlo.eventuallyLE
  have hcD :
      Tendsto (fun j:ℕ ↦ ((j + 1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hmT :
      ∀ᶠ j:ℕ in atTop,
        ‖ddZ *
            log ((j + 1:ℕ):ℝ) ^ 2‖ ≤
          ‖((j + 1:ℕ):ℝ)‖ :=
    hmQ.filter_mono hcD
  filter_upwards [hmT,eventually_ge_atTop 1] with j hmU hj
  have hgY :
      0 < log ((j + 1:ℕ):ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < j + 1 by omega))
  have hcM:=tjT
  have hmV :
      ddZ *
          log ((j + 1:ℕ):ℝ) ^ 2 ≤
        ((j + 1:ℕ):ℝ) := by
    simpa only [Real.norm_eq_abs,abs_mul,abs_pow,
      abs_of_pos hcM,abs_of_pos hgY,
      abs_of_pos (show (0:ℝ) < (j + 1:ℕ) by positivity)]
      using hmU
  have heS:=tjV hj
  have hnj :
      (32 * ddD j:ℕ) < j + 1 := by
    have heJ :
        (4096:ℝ) * (ddC j:ℝ) ^ 2 <
          ddZ *
            log ((j + 1:ℕ):ℝ) ^ 2 := by
      unfold ddZ
      have hgw :
          0 < log (2:ℝ) ^ 2:=sq_pos_of_pos
            (Real.log_pos (by norm_num))
      calc
        (4096:ℝ) * (ddC j:ℝ) ^ 2
            ≤ 4096 *
                (4 * log ((j + 1:ℕ):ℝ) ^ 2 /
                  log 2 ^ 2) :=
              mul_le_mul_of_nonneg_left heS (by norm_num)
        _ = 16384 * log ((j + 1:ℕ):ℝ) ^ 2 /
                log 2 ^ 2 := by ring
        _ < 32768 / log 2 ^ 2 *
              log ((j + 1:ℕ):ℝ) ^ 2 := by
              field_simp
              nlinarith [sq_pos_of_pos hgY]
    have hcE :
        ((32 * ddD j:ℕ):ℝ) <
          ((j + 1:ℕ):ℝ) := by
      have hch:=heJ.trans_le hmV
      norm_num [ddD,Nat.cast_add] at hch ⊢
      nlinarith
    exact_mod_cast hcE
  omega
end
end E7.An

-- SieveScheduleErrors
namespace E7.An
open Filter Real Asymptotics
open scoped BigOperators
noncomputable section
def dea:ℝ :=
  |Mertens.Weight.M (f:=Mertens.Weight.prime)| +
    (log 4 + 3) / log 4
theorem tjX
    {j:ℕ} (hdu:32 * ddD j ≤ j) :
    daS (ddF j) ≤
      (ddC j:ℝ) + dea := by
  have hk:2 ≤ ddE j :=
    tja hdu
  have hz4:4 ≤ ddF j := by
    unfold ddF
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ ddE j :=
        Nat.pow_le_pow_right (by norm_num) hk
  have hpl:(0:ℝ) < ddF j := by positivity
  have hfI:(0:ℝ) < j := by
    have hR:=tiX j
    exact_mod_cast (show 0 < j by omega)
  have hhg:0 < log (ddF j:ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < ddF j by omega))
  have hgx:0 < log (4:ℝ) :=
    Real.log_pos (by norm_num)
  have hhe :
      log (4:ℝ) ≤ log (ddF j:ℝ) :=
    Real.strictMonoOn_log.monotoneOn
      (by norm_num)
      (by simpa only [Set.mem_Ioi] using hpl)
      (by exact_mod_cast hz4)
  have hgv:log (2:ℝ) < 1 := by
    linarith [Real.log_two_lt_d9]
  have hhf :
      log (ddF j:ℝ) ≤ (j:ℝ) := by
    have hpo:=tjh j
    have hmB:(0:ℝ) < ddG j := by
      simp [ddG]
    have hhU :
        log (ddF j:ℝ) ≤ log (ddG j:ℝ) :=
      Real.strictMonoOn_log.monotoneOn
        (by simpa only [Set.mem_Ioi] using hpl)
        (by simpa only [Set.mem_Ioi] using hmB)
        (by exact_mod_cast hpo)
    have hmA :
        log (ddG j:ℝ) = (j:ℝ) * log 2 := by
      simp [ddG,Real.log_pow]
    rw [hmA] at hhU
    nlinarith [Real.log_pos (by norm_num:(1:ℝ) < 2)]
  have hgW :
      log (log (ddF j:ℝ)) ≤ log (j:ℝ) :=
    Real.strictMonoOn_log.monotoneOn
      (by simpa only [Set.mem_Ioi] using hhg)
      (by simpa only [Set.mem_Ioi] using hfI)
      hhf
  have hfE :
      (j:ℝ) < ((2 ^ ddC j:ℕ):ℝ) := by
    exact_mod_cast
      (show j < 2 ^ ddC j by
        exact (Nat.lt_succ_self j).trans (tiY j))
  have hgV :
      log (j:ℝ) < (ddC j:ℝ) * log 2 := by
    have hkc:(0:ℝ) < ((2 ^ ddC j:ℕ):ℝ) := by
      positivity
    have h :=
      Real.strictMonoOn_log
        (by simpa only [Set.mem_Ioi] using hfI)
        (by simpa only [Set.mem_Ioi] using hkc)
        hfE
    simpa [Real.log_pow] using h
  have hgU :
      log (j:ℝ) ≤ (ddC j:ℝ) := by
    have hh:(0:ℝ) < ddC j := by
      exact_mod_cast tiW j
    nlinarith
  have hdK :
      (log 4 + 3) / log (ddF j:ℝ) ≤
        (log 4 + 3) / log 4 := by
    exact div_le_div_of_nonneg_left
      (by positivity [Real.log_pos (by norm_num:(1:ℝ) < 4)])
      hgx hhe
  have hm :
      Mertens.Weight.M (f:=Mertens.Weight.prime) ≤
        |Mertens.Weight.M (f:=Mertens.Weight.prime)| :=
    le_abs_self _
  have hbR:=tcj (show 2 ≤ ddF j by omega)
  unfold dea
  linarith
theorem tjY :
    Tendsto ddC atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro C
  filter_upwards [eventually_ge_atTop (2 ^ C)] with j hj
  have hjP:2 ^ C ≤ j + 1:=hj.trans (Nat.le_succ j)
  have hgn :
      C ≤ Nat.log 2 (j + 1) :=
    (Nat.le_log_of_pow_le (by norm_num) hjP)
  unfold ddC
  omega
theorem tjZ :
    ∀ᶠ j:ℕ in atTop,
      2 * dea ≤ (ddC j:ℝ) := by
  obtain ⟨C,hC⟩ :=
    exists_nat_ge (2 * dea)
  have hed :
      ∀ᶠ j:ℕ in atTop,C ≤ ddC j :=
    (tjY.eventually (eventually_ge_atTop C))
  filter_upwards [hed] with j hj
  exact hC.trans (by exact_mod_cast hj)
theorem tka :
    ∀ᶠ j:ℕ in atTop,
      3 * daS (ddF j) ≤
        (9 / 2:ℝ) * ddC j := by
  filter_upwards
    [tjW,
      tjZ] with j hdu hlQ
  have hkl :=
    tjX hdu
  linarith
def deb (j:ℕ):ℝ :=
  (3 * daS (ddF j)) ^ (2 * ddD j + 1) /
    ((2 * ddD j + 1).factorial:ℝ)
theorem tkb
    {j:ℕ}
    (hμ :
      3 * daS (ddF j) ≤
        (9 / 2:ℝ) * ddC j) :
    deb j ≤
      (1 / 4:ℝ) ^ ddD j := by
  let μ:ℝ:=3 * daS (ddF j)
  let R:ℕ:=ddD j
  have hμ0:0 ≤ μ := by
    dsimp [μ]
    exact mul_nonneg (by norm_num) (tci _)
  have hh:(1:ℝ) ≤ ddC j := by
    exact_mod_cast tiW j
  have hR:1 ≤ R := by
    dsimp [R]
    exact tiX j
  have hbd :
      (R:ℝ) = 128 * (ddC j:ℝ) ^ 2 := by
    simp [R,ddD]
  have hμR:μ ≤ (R:ℝ) := by
    dsimp [μ] at hμ ⊢
    rw [hbd]
    nlinarith [sq_nonneg ((ddC j:ℝ) - 1)]
  have hpv:μ ^ 2 ≤ (R:ℝ) / 4 := by
    have hμ':μ ≤ (9 / 2:ℝ) * ddC j := by
      simpa [μ] using hμ
    have hmX :
        μ ^ 2 ≤ ((9 / 2:ℝ) * ddC j) ^ 2 :=
      (sq_le_sq₀ hμ0
        (mul_nonneg (by norm_num)
          (by positivity:0 ≤ (ddC j:ℝ)))).2 hμ'
    rw [hbd]
    nlinarith [sq_nonneg (ddC j:ℝ)]
  have hnP :=
    tis
      hμ0 hR hμR hpv
  change
    (3 * daS (ddF j)) ^
          (2 * ddD j + 1) /
        ((2 * ddD j + 1).factorial:ℝ) ≤
      (1 / 4:ℝ) ^ ddD j at hnP
  exact hnP
theorem tkc :
    ∀ᶠ j:ℕ in atTop,
      deb j ≤
        (1 / 4:ℝ) ^ ddD j := by
  filter_upwards
    [tka] with j hj
  exact tkb hj
theorem tkd (j:ℕ) :
    (1 / 4:ℝ) ^ ddD j ≤
      1 / ((j + 1:ℕ):ℝ) ^ 8 := by
  have heW:=tiW j
  have hef :
      8 * ddC j ≤ 2 * ddD j := by
    simp only [ddD]
    nlinarith [show 1 ≤ ddC j by omega]
  have hif :
      (j + 1) ^ 8 ≤ 4 ^ ddD j := by
    calc
      (j + 1) ^ 8 ≤ (2 ^ ddC j) ^ 8 :=
        Nat.pow_le_pow_left (Nat.le_of_lt (tiY j)) _
      _ = 2 ^ (8 * ddC j) := by
        rw [← pow_mul]
        congr 1
        omega
      _ ≤ 2 ^ (2 * ddD j) :=
        Nat.pow_le_pow_right (by norm_num) hef
      _ = 4 ^ ddD j := by
        rw [show (4:ℕ) = 2 ^ 2 by norm_num,← pow_mul]
  have hfU:(0:ℝ) < (4:ℝ) ^ ddD j :=
    pow_pos (by norm_num) _
  have hlZ:(0:ℝ) < (((j + 1:ℕ):ℝ) ^ 8) :=
    pow_pos (by exact_mod_cast (Nat.zero_lt_succ j)) _
  rw [div_pow]
  norm_num only [one_pow]
  apply (div_le_div_iff₀ hfU hlZ).2
  norm_num only [one_mul]
  exact_mod_cast hif
theorem tke :
    ∀ᶠ j:ℕ in atTop,
      deb j ≤
        1 / ((j + 1:ℕ):ℝ) ^ 8 := by
  filter_upwards
    [tkc] with j hj
  exact hj.trans (tkd j)
theorem tkf (j:ℕ) :
    ((ddF j ^ (2 * ddD j):ℕ):ℝ) ≤
      (ddG j:ℝ) ^ (1 / 8:ℝ) := by
  rw [show (1 / 8:ℝ) = (8:ℝ)⁻¹ by norm_num]
  apply (Real.le_rpow_inv_iff_of_pos
    (by positivity:0 ≤
      ((ddF j ^ (2 * ddD j):ℕ):ℝ))
    (by positivity:0 ≤ (ddG j:ℝ))
    (by norm_num:(0:ℝ) < 8)).2
  exact_mod_cast tjd j
theorem tkg
    {j:ℕ} (hdu:32 * ddD j ≤ j) :
    (((3:ℕ) ^ (2 * ddD j):ℕ):ℝ) ≤
      (ddG j:ℝ) ^ (1 / 8:ℝ) := by
  rw [show (1 / 8:ℝ) = (8:ℝ)⁻¹ by norm_num]
  apply (Real.le_rpow_inv_iff_of_pos
    (by positivity:0 ≤
      (((3:ℕ) ^ (2 * ddD j):ℕ):ℝ))
    (by positivity:0 ≤ (ddG j:ℝ))
    (by norm_num:(0:ℝ) < 8)).2
  exact_mod_cast tje hdu
theorem tkh (j:ℕ) :
    ddF j ^ (2 * ddD j) ≤ ddG j := by
  have hjP:=tjd j
  have hiG :
      1 ≤ ddF j ^ (2 * ddD j) := by
    have hjO :
        0 < ddF j ^ (2 * ddD j) :=
      Nat.pow_pos (by simp [ddF])
    omega
  exact (le_self_pow hiG (by norm_num:(8:ℕ) ≠ 0)).trans hjP
def dec₀ (j:ℕ):ℝ :=
  ((2 * ddD j + 1:ℕ):ℝ) *
    ((ddF j:ℝ) ^ (2 * ddD j)) *
    ((3:ℝ) ^ (2 * ddD j)) *
    (9 * (ddG j:ℝ) +
      (ddF j:ℝ) ^ (2 * ddD j))
theorem tki :
    ∀ᶠ j:ℕ in atTop,
      2570 * (((j + 1:ℕ):ℝ) ^ 10) ≤
        (ddG j:ℝ) ^ (3 / 4:ℝ) := by
  have hb:0 < log (2:ℝ) / 2 := by
    positivity [Real.log_pos (by norm_num:(1:ℝ) < 2)]
  have hlo :
      (fun x:ℝ ↦ 2570 * x ^ 10)
          =o[atTop]
        (fun x:ℝ ↦ exp ((log 2 / 2) * x)) :=
    (isLittleO_pow_exp_pos_mul_atTop 10 hb).const_mul_left 2570
  have hmQ :
      ∀ᶠ x:ℝ in atTop,
        ‖2570 * x ^ 10‖ ≤
          ‖exp ((log 2 / 2) * x)‖ :=
    hlo.eventuallyLE
  have hcD :
      Tendsto (fun j:ℕ ↦ ((j + 1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hmT :
      ∀ᶠ j:ℕ in atTop,
        ‖2570 * (((j + 1:ℕ):ℝ) ^ 10)‖ ≤
          ‖exp ((log 2 / 2) * ((j + 1:ℕ):ℝ))‖ :=
    hmQ.filter_mono hcD
  filter_upwards [hmT,eventually_ge_atTop 2] with j hmU hj
  have hjN :
      0 ≤ 2570 * (((j + 1:ℕ):ℝ) ^ 10) := by positivity
  have heg :
      0 < exp ((log 2 / 2) * ((j + 1:ℕ):ℝ)) :=
    exp_pos _
  have hmV :
      2570 * (((j + 1:ℕ):ℝ) ^ 10) ≤
        exp ((log 2 / 2) * ((j + 1:ℕ):ℝ)) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hjN,
      abs_of_pos heg] using hmU
  have hgr:0 < log (2:ℝ) :=
    Real.log_pos (by norm_num)
  have hjr:(2:ℝ) ≤ j := by exact_mod_cast hj
  have hkt :
      0 ≤ ((j:ℝ) - 2) * log 2 :=
    mul_nonneg (sub_nonneg.mpr hjr) hgr.le
  have hej :
      (log 2 / 2) * ((j + 1:ℕ):ℝ) ≤
        (3 / 4:ℝ) * ((j:ℝ) * log 2) := by
    push_cast
    nlinarith
  have hmB:(0:ℝ) < (ddG j:ℝ) := by
    simp [ddG]
  have hme :
      (ddG j:ℝ) ^ (3 / 4:ℝ) =
        exp ((3 / 4:ℝ) * ((j:ℝ) * log 2)) := by
    rw [Real.rpow_def_of_pos hmB]
    congr 1
    simp [ddG,Real.log_pow]
    ring
  rw [hme]
  exact hmV.trans (Real.exp_le_exp.mpr hej)
theorem tkj
    {j:ℕ}
    (hdu:32 * ddD j ≤ j)
    (hjL :
      2570 * (((j + 1:ℕ):ℝ) ^ 10) ≤
        (ddG j:ℝ) ^ (3 / 4:ℝ)) :
    dec₀ j ≤
      (ddG j:ℝ) ^ 2 /
        (((j + 1:ℕ):ℝ) ^ 8) := by
  have hbk:(0:ℝ) < (ddG j:ℝ) := by
    simp [ddG]
  have hfI:(0:ℝ) < ((j + 1:ℕ):ℝ) := by
    exact_mod_cast Nat.zero_lt_succ j
  have has₀ :
      (ddF j:ℝ) ^ (2 * ddD j) ≤
        (ddG j:ℝ) ^ (1 / 8:ℝ) := by
    simpa only [Nat.cast_pow] using
      tkf j
  have hbb :
      (3:ℝ) ^ (2 * ddD j) ≤
        (ddG j:ℝ) ^ (1 / 8:ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      tkg hdu
  have hat :
      (ddF j:ℝ) ^ (2 * ddD j) ≤
        (ddG j:ℝ) := by
    exact_mod_cast tkh j
  have hhs :
      2 * ddD j + 1 ≤ 257 * (j + 1) ^ 2 := by
    have hh:=tiZ j
    have hsq :
        ddC j ^ 2 ≤ (j + 1) ^ 2 :=
      Nat.pow_le_pow_left hh 2
    have heV :
        1 ≤ ddC j ^ 2 := by
      have:=tiW j
      nlinarith
    calc
      2 * ddD j + 1 =
          256 * ddC j ^ 2 + 1 := by
            simp [ddD]
            ring
      _ ≤ 257 * ddC j ^ 2 := by
        omega
      _ ≤ 257 * (j + 1) ^ 2 :=
        Nat.mul_le_mul_left 257 hsq
  have hm :
      (((2 * ddD j + 1:ℕ):ℝ)) ≤
        257 * (((j + 1:ℕ):ℝ) ^ 2) := by
    exact_mod_cast hhs
  have hcp :
      9 * (ddG j:ℝ) +
          (ddF j:ℝ) ^ (2 * ddD j) ≤
        10 * (ddG j:ℝ) := by
    linarith
  have hmf :
      (ddG j:ℝ) ^ (1 / 8:ℝ) *
          (ddG j:ℝ) ^ (1 / 8:ℝ) *
          (ddG j:ℝ) =
        (ddG j:ℝ) ^ (5 / 4:ℝ) := by
    calc
      (ddG j:ℝ) ^ (1 / 8:ℝ) *
            (ddG j:ℝ) ^ (1 / 8:ℝ) *
            (ddG j:ℝ)
          =
        (ddG j:ℝ) ^ ((1 / 8:ℝ) + 1 / 8) *
            (ddG j:ℝ) ^ (1:ℝ) := by
              rw [Real.rpow_add hbk,Real.rpow_one]
      _ = (ddG j:ℝ) ^
            (((1 / 8:ℝ) + 1 / 8) + 1) := by
              rw [← Real.rpow_add hbk]
      _ = (ddG j:ℝ) ^ (5 / 4:ℝ) := by
              congr 1
              norm_num
  have hhB :
      dec₀ j ≤
        2570 * (((j + 1:ℕ):ℝ) ^ 2) *
          (ddG j:ℝ) ^ (5 / 4:ℝ) := by
    unfold dec₀
    calc
      (((2 * ddD j + 1:ℕ):ℝ)) *
            (ddF j:ℝ) ^ (2 * ddD j) *
            (3:ℝ) ^ (2 * ddD j) *
            (9 * (ddG j:ℝ) +
              (ddF j:ℝ) ^ (2 * ddD j))
          ≤
        (257 * (((j + 1:ℕ):ℝ) ^ 2)) *
            (ddF j:ℝ) ^ (2 * ddD j) *
            (3:ℝ) ^ (2 * ddD j) *
            (9 * (ddG j:ℝ) +
              (ddF j:ℝ) ^ (2 * ddD j)) := by
              gcongr
      _ ≤
        (257 * (((j + 1:ℕ):ℝ) ^ 2)) *
            (ddG j:ℝ) ^ (1 / 8:ℝ) *
            (ddG j:ℝ) ^ (1 / 8:ℝ) *
            (10 * (ddG j:ℝ)) := by
              gcongr
      _ =
        2570 * (((j + 1:ℕ):ℝ) ^ 2) *
          (ddG j:ℝ) ^ (5 / 4:ℝ) := by
            rw [← hmf]
            ring
  apply (le_div_iff₀ (pow_pos hfI 8)).2
  calc
    dec₀ j *
          (((j + 1:ℕ):ℝ) ^ 8)
        ≤
      (2570 * (((j + 1:ℕ):ℝ) ^ 2) *
          (ddG j:ℝ) ^ (5 / 4:ℝ)) *
        (((j + 1:ℕ):ℝ) ^ 8) :=
      mul_le_mul_of_nonneg_right hhB (by positivity)
    _ =
      (2570 * (((j + 1:ℕ):ℝ) ^ 10)) *
        (ddG j:ℝ) ^ (5 / 4:ℝ) := by ring
    _ ≤
      (ddG j:ℝ) ^ (3 / 4:ℝ) *
        (ddG j:ℝ) ^ (5 / 4:ℝ) :=
      mul_le_mul_of_nonneg_right hjL (Real.rpow_nonneg (by positivity) _)
    _ = (ddG j:ℝ) ^ 2 := by
      rw [← Real.rpow_add hbk]
      norm_num [Real.rpow_natCast]
theorem tkk :
    ∀ᶠ j:ℕ in atTop,
      dec₀ j ≤
        (ddG j:ℝ) ^ 2 /
          (((j + 1:ℕ):ℝ) ^ 8) := by
  filter_upwards
    [tjW,
      tki]
      with j hdu hjL
  exact
    tkj
      hdu hjL
end
end E7.An

-- ProductEnvelopePowers
namespace E7.An
open Real
noncomputable section
private theorem tkl
    {n:ℕ} (hn:2 ≤ n) :
    1 / log (n:ℝ) ≤ 1 / log 2 := by
  have hgr:0 < log (2:ℝ):=log_pos (by norm_num)
  have hhU:log (2:ℝ) ≤ log (n:ℝ) := by
    exact Real.strictMonoOn_log.monotoneOn
      (by norm_num)
      (by
        simpa only [Set.mem_Ioi]
          using (show (0:ℝ) < (n:ℕ) by positivity))
      (by exact_mod_cast hn)
  exact one_div_le_one_div_of_le hgr hhU
def ded (alpha beta s:ℝ):ℝ :=
  let a:=alpha + beta + s - 3
  let b:=1 - alpha - beta - s
  exp ((a + b) * Mertens.Weight.M (f:=Mertens.Weight.prime) +
    (|a| + |b|) * ((log 4 + 3) / log 2) +
    3 + |b| / 2)
def dee:ℝ :=
  exp (-2 * Mertens.Weight.M (f:=Mertens.Weight.prime) +
    2 * ((log 4 + 3) / log 2) + 3)
theorem tkm (alpha beta s:ℝ) :
    0 < ded alpha beta s := by
  unfold ded
  positivity
theorem tkn :
    0 < dee := by
  unfold dee
  positivity
theorem tko
    {L z:ℕ} {alpha beta s:ℝ}
    (hL:2 ≤ L) (hz:2 ≤ z) :
    exp (dcL L z alpha beta s) ≤
      ded alpha beta s *
        log (z:ℝ) ^ (alpha + beta + s - 3) *
        log (L:ℝ) ^ (1 - alpha - beta - s) := by
  let a:=alpha + beta + s - 3
  let b:=1 - alpha - beta - s
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hhd:0 < log (z:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < z by omega))
  have hfk:=tkl hL
  have hfr:=tkl hz
  have hej :
      dcL L z alpha beta s ≤
        a * log (log (z:ℝ)) +
          b * log (log (L:ℝ)) +
          ((a + b) * Mertens.Weight.M (f:=Mertens.Weight.prime) +
            (|a| + |b|) * ((log 4 + 3) / log 2) +
            3 + |b| / 2) := by
    unfold dcL dcI
      dcJ
    dsimp [a,b]
    have hcJ:0 ≤ log (4:ℝ) + 3 := by positivity
    have hdY :
        (log 4 + 3) / log (z:ℝ) ≤
          (log 4 + 3) / log 2 := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left hfr hcJ
    have hdL :
        (log 4 + 3) / log (L:ℝ) ≤
          (log 4 + 3) / log 2 := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left hfk hcJ
    have hfT :
        |1 - alpha - beta - s| / (L:ℝ) ≤
          |1 - alpha - beta - s| / 2 := by
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
        (by exact_mod_cast hL)
    nlinarith [mul_le_mul_of_nonneg_left hdY
      (abs_nonneg (alpha + beta + s - 3)),
      mul_le_mul_of_nonneg_left hdL
        (abs_nonneg (1 - alpha - beta - s))]
  refine (exp_le_exp.mpr hej).trans_eq ?_
  unfold ded
  dsimp [a,b]
  rw [Real.rpow_def_of_pos hhd,Real.rpow_def_of_pos hgz]
  rw [← exp_add,← exp_add]
  congr 1
  ring
theorem tkp
    {z:ℕ} (hz:2 ≤ z) :
    exp (ddf z) ≤
      dee *
        log (z:ℝ) ^ (-2:ℝ) := by
  have hhd:0 < log (z:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < z by omega))
  have hfr:=tkl hz
  have hej :
      ddf z ≤
        -2 * log (log (z:ℝ)) +
          (-2 * Mertens.Weight.M (f:=Mertens.Weight.prime) +
            2 * ((log 4 + 3) / log 2) + 3) := by
    unfold ddf dcI
      dcJ
    have hcJ:0 ≤ log (4:ℝ) + 3 := by positivity
    have hdY :
        (log 4 + 3) / log (z:ℝ) ≤
          (log 4 + 3) / log 2 := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left hfr hcJ
    nlinarith
  refine (exp_le_exp.mpr hej).trans_eq ?_
  unfold dee
  rw [Real.rpow_def_of_pos hhd,← exp_add]
  congr 1
  ring
end
end E7.An

-- SieveScheduleLog
namespace E7.An
open Real
noncomputable section
theorem tkq (j:ℕ) :
    log (ddG j:ℝ) = (j:ℝ) * log 2 := by
  simp [ddG,Real.log_pow]
theorem tkr (j:ℕ) :
    log (ddF j:ℝ) =
      (ddE j:ℝ) * log 2 := by
  simp [ddF,Real.log_pow]
theorem tks
    {j:ℕ} (hdu:32 * ddD j ≤ j) :
    0 < log (ddF j:ℝ) := by
  have hk:=tja hdu
  rw [tkr]
  positivity [Real.log_pos (by norm_num:(1:ℝ) < 2)]
theorem tkt
    {j:ℕ} (hdu:32 * ddD j ≤ j) :
    log (ddG j:ℝ) <
      (4096:ℝ) * (ddC j:ℝ) ^ 2 *
        log (ddF j:ℝ) := by
  have hif :=
    tjc hdu
  have hlG :
      (j:ℝ) <
        32 * (ddD j:ℝ) *
          (ddE j:ℝ) := by
    exact_mod_cast hif
  have hgr:0 < log (2:ℝ) :=
    Real.log_pos (by norm_num)
  rw [tkq,tkr]
  have hls :
      (ddD j:ℝ) =
        128 * (ddC j:ℝ) ^ 2 := by
    simp [ddD]
  rw [hls] at hlG
  nlinarith
theorem tku
    {j:ℕ} (hdu:32 * ddD j ≤ j) :
    log (ddG j:ℝ) /
        log (ddF j:ℝ) ≤
      (4096:ℝ) * (ddC j:ℝ) ^ 2 := by
  exact (div_le_iff₀ (tks hdu)).2
    (tkt hdu).le
theorem tkv
    {x z H r:ℝ}
    (hx:0 < x) (hz:0 < z) (hH:1 ≤ H) (hr:0 ≤ r)
    (hlv:x / z ≤ H) :
    z ^ (-r) ≤ H ^ r * x ^ (-r) := by
  have haz:0 < H:=zero_lt_one.trans_le hH
  have hhX:x ≤ H * z :=
    (div_le_iff₀ hz).1 hlv
  have hbR:x / H ≤ z := by
    exact (div_le_iff₀ haz).2 (by simpa [mul_comm] using hhX)
  have hjP :=
    Real.rpow_le_rpow_of_nonpos (div_pos hx haz)
      hbR (neg_nonpos.mpr hr)
  rw [Real.div_rpow hx.le haz.le,Real.rpow_neg haz.le] at hjP
  simpa [div_inv_eq_mul,mul_comm] using hjP
end
end E7.An

-- ScheduledProductBounds
namespace E7.An
open Real
noncomputable section
def deg (j:ℕ):ℝ :=
  4096 * (ddC j:ℝ) ^ 2
theorem tkw (j:ℕ) :
    1 ≤ deg j := by
  unfold deg
  have hh:(1:ℝ) ≤ ddC j := by
    exact_mod_cast tiW j
  nlinarith [sq_nonneg ((ddC j:ℝ) - 1)]
theorem tkx
    {L X:ℕ} (hX:2 ≤ X) (hLX:L ≤ 16 * X) :
    log (L:ℝ) / log (X:ℝ) ≤ 5 := by
  by_cases hL0:L = 0
  · simp [hL0]
  have hgO:0 < log (X:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < X by omega))
  have haI:(0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL0
  have haf:(0:ℝ) < ((16 * X:ℕ):ℝ) := by positivity
  have hhU :
      log (L:ℝ) ≤ log ((16 * X:ℕ):ℝ) :=
    Real.strictMonoOn_log.monotoneOn
      (by simpa only [Set.mem_Ioi] using haI)
      (by simpa only [Set.mem_Ioi] using haf)
      (by exact_mod_cast hLX)
  have hgs :
      log (2:ℝ) ≤ log (X:ℝ) :=
    Real.strictMonoOn_log.monotoneOn
      (by norm_num)
      (by simpa only [Set.mem_Ioi] using (show (0:ℝ) < X by positivity))
      (by exact_mod_cast hX)
  have hgp :
      log (16:ℝ) = 4 * log 2 := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num,Real.log_pow]
    norm_num
  have hch :
      log (L:ℝ) ≤ 5 * log (X:ℝ) := by
    norm_num at hhU
    rw [Real.log_mul (by norm_num:(16:ℝ) ≠ 0)
      (by positivity:(X:ℝ) ≠ 0),hgp] at hhU
    nlinarith
  exact (div_le_iff₀ hgO).2 (by nlinarith)
end
end E7.An

-- PowerLogSummability
namespace E7.An
open Filter Finset Real Asymptotics
noncomputable section
theorem tky
    {p m:ℝ} (hp:p < -1) (hm:0 ≤ m) :
    Summable (fun n:ℕ ↦
      (((n + 1:ℕ):ℝ) ^ p) *
        log (((n + 1:ℕ):ℝ)) ^ m) := by
  let δ:ℝ:=(-1 - p) / 2
  have hδ:0 < δ := by
    dsimp [δ]
    linarith
  have hjz:p + δ < -1 := by
    dsimp [δ]
    linarith
  have hg0 :
      Summable (fun n:ℕ ↦ ((n:ℝ) ^ (p + δ))) :=
    Real.summable_nat_rpow.2 hjz
  have hg :
      Summable (fun n:ℕ ↦
        (((n + 1:ℕ):ℝ) ^ (p + δ))) := by
    simpa [Nat.cast_add,Nat.cast_one,add_comm] using
      ((summable_nat_add_iff 1).2 hg0)
  have hgj :=
    (isLittleO_log_rpow_rpow_atTop m hδ).bound
      (show (0:ℝ) < 1 by norm_num)
  have hcD :
      Tendsto (fun n:ℕ ↦ (((n + 1:ℕ):ℝ)))
        atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hgk :
      ∀ᶠ n:ℕ in atTop,
        ‖log (((n + 1:ℕ):ℝ)) ^ m‖ ≤
          ‖(((n + 1:ℕ):ℝ) ^ δ)‖ :=
    by simpa using hcD.eventually hgj
  apply hg.of_norm_bounded_eventually_nat
  filter_upwards [hgk] with n hn
  have hx:(0:ℝ) < ((n + 1:ℕ):ℝ) := by positivity
  have hgo :
      0 ≤ log (((n + 1:ℕ):ℝ)) := by
    exact log_nonneg
      (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))
  have hfV :
      0 ≤ (((n + 1:ℕ):ℝ) ^ p):=Real.rpow_nonneg hx.le _
  have hgZ :
      0 ≤ log (((n + 1:ℕ):ℝ)) ^ m :=
    Real.rpow_nonneg hgo _
  have hpt :
      0 ≤ (((n + 1:ℕ):ℝ) ^ δ) :=
    Real.rpow_nonneg hx.le _
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg hfV,
    abs_of_nonneg hgZ,abs_of_nonneg hpt] at hn ⊢
  calc
    ((n + 1:ℕ):ℝ) ^ p *
          log (((n + 1:ℕ):ℝ)) ^ m
        ≤ ((n + 1:ℕ):ℝ) ^ p *
            ((n + 1:ℕ):ℝ) ^ δ :=
      mul_le_mul_of_nonneg_left hn hfV
    _ = ((n + 1:ℕ):ℝ) ^ (p + δ) := by
      rw [← Real.rpow_add hx]
theorem tkz
    (m:ℝ) {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ n:ℕ in atTop,
      log (((n + 1:ℕ):ℝ)) ^ m ≤
        (((n + 1:ℕ):ℝ) ^ δ) := by
  have hgj :=
    (isLittleO_log_rpow_rpow_atTop m hδ).bound
      (show (0:ℝ) < 1 by norm_num)
  have hcD :
      Tendsto (fun n:ℕ ↦ (((n + 1:ℕ):ℝ)))
        atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hch:=hcD.eventually hgj
  filter_upwards [hch] with n hn
  have hx:(0:ℝ) < ((n + 1:ℕ):ℝ) := by positivity
  have hgo :
      0 ≤ log (((n + 1:ℕ):ℝ)) :=
    log_nonneg
      (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))
  simpa only [one_mul,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hgo _),
    abs_of_nonneg (Real.rpow_nonneg hx.le _)] using hn
theorem tkA
    {p m ε:ℝ} (hp:p < -1) (hm:0 ≤ m) (hε:0 < ε) :
    ∃ J:ℕ,∀ J' ≥ J,∀ M:ℕ,
      (∑ j ∈ Ico J' M,
        (((j + 1:ℕ):ℝ) ^ p) *
          log (((j + 1:ℕ):ℝ)) ^ m) < ε := by
  let f:ℕ → ℝ:=fun j ↦
    (((j + 1:ℕ):ℝ) ^ p) *
      log (((j + 1:ℕ):ℝ)) ^ m
  have hf:Summable f :=
    tky hp hm
  have hnP :
      ∀ᶠ J:ℕ in atTop,(∑' k:ℕ,f (k + J)) < ε :=
    (tendsto_order.1 (tendsto_sum_nat_add f)).2 ε hε
  rcases (eventually_atTop.1 hnP) with ⟨J,hJ⟩
  refine ⟨J,fun J' hJJ M ↦ ?_⟩
  have hmL:Summable (fun k:ℕ ↦ f (k + J')) :=
    (summable_nat_add_iff J').2 hf
  have hes :
      (∑ k ∈ range (M - J'),f (k + J')) ≤
        ∑' k:ℕ,f (k + J') := by
    exact hmL.sum_le_tsum (range (M - J'))
      (fun k hk ↦ by
        dsimp [f]
        positivity)
  calc
    (∑ j ∈ Ico J' M,
        (((j + 1:ℕ):ℝ) ^ p) *
          log (((j + 1:ℕ):ℝ)) ^ m) =
        ∑ k ∈ range (M - J'),f (k + J') := by
      rw [Finset.sum_Ico_eq_sum_range]
      apply sum_congr rfl
      intro k hk
      dsimp [f]
      rw [show J' + k + 1 = k + J' + 1 by omega]
    _ ≤ ∑' k:ℕ,f (k + J'):=hes
    _ < ε:=hJ J' hJJ
end
end E7.An

-- ScheduledInitialVanishing
namespace E7.An
open Filter Finset
noncomputable section
theorem tkB {i j:ℕ} (hij:i ≤ j) :
    ddG i ≤ ddG j := by
  unfold ddG
  exact Nat.pow_le_pow_right (by norm_num) hij
end
end E7.An

-- MixedScheduledSummation
namespace E7.An
open Filter Finset Real
open scoped BigOperators
noncomputable section
def deh:ℝ :=
  dbu * log ddV +
    dbw * log ddW +
    ddV⁻¹ +
    ddW⁻¹ +
    2 * (ddV * ddW)⁻¹ - 4
def dei:ℝ:=ddV⁻¹
def dej:ℝ:=ddW⁻¹
def dek:ℝ :=
  (ddV * ddW)⁻¹
def del:ℝ :=
  dei + dej + dek - 3
def dem:ℝ :=
  1 - dei - dej - dek
def den:ℝ :=
  dbu * log ddV +
    dbw * log ddW
def deo:ℝ :=
  dek - 1
def dep:ℝ :=
  den +
    del
theorem tkC :
    deh < -1 := by
  simpa [deh,dbu,
    dbw,ddV,ddW] using
    E7.tea₀
theorem tkD:0 < dek := by
  norm_num [dek,ddV,
    ddW]
theorem tkE:dek < 1 := by
  norm_num [dek,ddV,
    ddW]
theorem tkF :
    del < 0 := by
  norm_num [del,dei,
    dej,dek,ddV,
    ddW]
theorem tkG :
    -2 < del := by
  norm_num [del,dei,
    dej,dek,ddV,
    ddW]
theorem tkH :
    dem < 0 := by
  norm_num [dem,dei,
    dej,dek,ddV,
    ddW]
theorem tkI :
    0 ≤ den := by
  simpa [den] using
    tjx
theorem tkJ :
    1 < dei + dej +
      2 * dek := by
  norm_num [dei,dej,
    dek,ddV,ddW]
theorem tkK :
    del +
        dem = -2 := by
  unfold del dem
  ring
theorem tkL :
    deo < 0 := by
  unfold deo
  linarith [tkE]
theorem tkM :
    -1 < deo := by
  unfold deo
  linarith [tkD]
theorem tkN :
    dep +
        deo =
      deh := by
  unfold dep deo
    den del
    dei
    dej dek deh
  ring
theorem tkO :
    dep < 0 := by
  have hnp:=tkC
  have hlL:=tkM
  rw [← tkN] at hnp
  linarith
theorem tkP :
    den < 2 := by
  have hdc:=tkC
  have hnp:=tkJ
  have hfa :
      deh =
        den +
          dei + dej +
          2 * dek - 4 := by
    unfold deh
      den dei
      dej dek
    ring
  rw [hfa] at hdc
  linarith
def deq:ℝ :=
  -den +
    dem - dek
def der:ℝ :=
  -den - 1
theorem tkQ :
    deq +
        (dep +
          deo + 1) =
      -2 := by
  unfold deq dep
    deo del
    dem
  ring
theorem tkR
    {L N X:ℕ} {qb qo:ℝ}
    (hqb:1 < qb) (hqo:1 < qo) :
    ddI L N X qb qo ≤
      (N / (X * X):ℕ) := by
  have hkS:0 < qb:=zero_lt_one.trans hqb
  have hkV:0 < qo:=zero_lt_one.trans hqo
  have hko:0 < qb * qo:=mul_pos hkS hkV
  have hkp:1 ≤ qb * qo := by
    nlinarith [mul_pos (sub_pos.mpr hqb) (sub_pos.mpr hqo)]
  have hs0:0 ≤ (1 / (qb * qo):ℝ) := by positivity
  have hs1:(1 / (qb * qo):ℝ) ≤ 1 :=
    (div_le_one₀ hko).mpr hkp
  unfold ddI
  calc
    (∑ t ∈ Icc 1 (N / (X * X)),
        if Rough L t then
          (1 / (qb * qo)) ^ dam L X t
        else 0)
        ≤ ∑ _t ∈ Icc 1 (N / (X * X)),(1:ℝ) := by
          apply sum_le_sum
          intro t ht
          split_ifs
          · exact pow_le_one₀ hs0 hs1
          · norm_num
    _ = (N / (X * X):ℕ) := by simp
def des:ℝ :=
  ded
      dei dej dek +
    dee *
      (5:ℝ) ^ (-dem)
theorem tkS :
    0 < des := by
  unfold des
  exact add_pos_of_pos_of_nonneg
    (tkm _ _ _)
    (mul_nonneg tkn.le
      (Real.rpow_nonneg (by norm_num) _))
theorem tkT
    {L j:ℕ} (hL:3 ≤ L)
    (hdu:32 * ddD j ≤ j)
    (hih:L ≤ 16 * ddG j) :
    exp (ddA L (ddF j)
      dei dej dek) ≤
      des *
        log (ddG j:ℝ) ^ del *
        log (L:ℝ) ^ dem *
        deg j ^ (2:ℝ) := by
  have hz:2 ≤ ddF j :=
    tju hdu
  have hX:2 ≤ ddG j :=
    hz.trans (tjh j)
  have hgO:0 < log (ddG j:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < ddG j by omega))
  have hhd:0 < log (ddF j:ℝ) :=
    tks hdu
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hH:1 ≤ deg j :=
    tkw j
  have hlv :
      log (ddG j:ℝ) /
          log (ddF j:ℝ) ≤
        deg j := by
    simpa [deg] using
      tku hdu
  by_cases hLz:L ≤ ddF j
  · rw [ddA,if_pos hLz]
    have hbR :=
      tko
        (alpha:=dei)
        (beta:=dej) (s:=dek)
        (show 2 ≤ L by omega) hz
    have hdh :=
      tkv hgO hhd hH
        (by linarith [tkF] :
          0 ≤ -del)
        hlv
    have hdf :
        log (ddF j:ℝ) ^ del ≤
          deg j ^ (-del) *
            log (ddG j:ℝ) ^
              del := by
      simpa using hdh
    have haA :
        deg j ^ (-del) ≤
          deg j ^ (2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hH
        (by linarith [tkG])
    have hdg :
        log (ddF j:ℝ) ^ del ≤
          deg j ^ (2:ℝ) *
            log (ddG j:ℝ) ^
              del :=
      hdf.trans
        (mul_le_mul_of_nonneg_right haA
          (Real.rpow_nonneg hgO.le _))
    have hfS :
        ded
            dei dej dek ≤
          des := by
      unfold des
      exact le_add_of_nonneg_right
        (mul_nonneg tkn.le
          (Real.rpow_nonneg (by norm_num) _))
    calc
      exp (dcL L (ddF j)
          dei dej dek)
          ≤
        ded
            dei dej dek *
          log (ddF j:ℝ) ^
            del *
          log (L:ℝ) ^ dem := by
            simpa [del,
              dem] using hbR
      _ ≤
        ded
            dei dej dek *
          (deg j ^ (2:ℝ) *
            log (ddG j:ℝ) ^
              del) *
          log (L:ℝ) ^ dem := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdg
                (tkm _ _ _).le)
              (Real.rpow_nonneg hgz.le _)
      _ ≤
        des *
          log (ddG j:ℝ) ^
            del *
          log (L:ℝ) ^ dem *
          deg j ^ (2:ℝ) := by
            have hcP :
                0 ≤ log (ddG j:ℝ) ^
                    del *
                  log (L:ℝ) ^ dem *
                  deg j ^ (2:ℝ) := by positivity
            calc
              ded
                    dei dej
                      dek *
                  (deg j ^ (2:ℝ) *
                    log (ddG j:ℝ) ^
                      del) *
                  log (L:ℝ) ^
                    dem =
                ded
                    dei dej
                      dek *
                  (log (ddG j:ℝ) ^
                      del *
                    log (L:ℝ) ^
                      dem *
                    deg j ^ (2:ℝ)) := by ring
              _ ≤ des *
                  (log (ddG j:ℝ) ^
                      del *
                    log (L:ℝ) ^
                      dem *
                    deg j ^ (2:ℝ)) :=
                mul_le_mul_of_nonneg_right hfS hcP
              _ = _ := by ring
  · rw [ddA,if_neg hLz]
    have hbR :=
      tkp hz
    have hdf :=
      tkv hgO hhd hH
        (by norm_num:(0:ℝ) ≤ 2) hlv
    have haJ :
        log (L:ℝ) / log (ddG j:ℝ) ≤ 5 :=
      tkx hX hih
    have hmd :=
      tkv hgz hgO
        (by norm_num:(1:ℝ) ≤ 5)
        (by
          linarith [tkH] :
          0 ≤ -dem)
        haJ
    have hmc :
        log (ddG j:ℝ) ^
            dem ≤
          (5:ℝ) ^ (-dem) *
            log (L:ℝ) ^ dem := by
      simpa using hmd
    have hmW :
        log (ddG j:ℝ) ^ (-2:ℝ) =
          log (ddG j:ℝ) ^
              del *
            log (ddG j:ℝ) ^
              dem := by
      rw [← Real.rpow_add hgO]
      congr 1
      exact tkK.symm
    have hof :
        log (ddF j:ℝ) ^ (-2:ℝ) ≤
          deg j ^ (2:ℝ) *
            ((5:ℝ) ^ (-dem) *
              log (ddG j:ℝ) ^
                del *
              log (L:ℝ) ^
                dem) := by
      calc
        log (ddF j:ℝ) ^ (-2:ℝ)
            ≤ deg j ^ (2:ℝ) *
                log (ddG j:ℝ) ^ (-2:ℝ):=hdf
        _ = deg j ^ (2:ℝ) *
              (log (ddG j:ℝ) ^
                  del *
                log (ddG j:ℝ) ^
                  dem) := by rw [hmW]
        _ ≤ deg j ^ (2:ℝ) *
              (log (ddG j:ℝ) ^
                  del *
                ((5:ℝ) ^ (-dem) *
                  log (L:ℝ) ^
                    dem)) := by
              gcongr
        _ = _ := by ring
    calc
      exp (ddf (ddF j))
          ≤ dee *
              log (ddF j:ℝ) ^ (-2:ℝ):=hbR
      _ ≤ dee *
          (deg j ^ (2:ℝ) *
            ((5:ℝ) ^ (-dem) *
              log (ddG j:ℝ) ^
                del *
              log (L:ℝ) ^
                dem)) :=
        mul_le_mul_of_nonneg_left hof
          tkn.le
      _ ≤ des *
          log (ddG j:ℝ) ^
            del *
          log (L:ℝ) ^ dem *
          deg j ^ (2:ℝ) := by
        have hcJ :
            dee *
                (5:ℝ) ^ (-dem) ≤
              des := by
          unfold des
          exact le_add_of_nonneg_left
            (tkm _ _ _).le
        have hcP :
            0 ≤ log (ddG j:ℝ) ^
                del *
              log (L:ℝ) ^ dem *
              deg j ^ (2:ℝ) := by positivity
        calc
          dee *
              (deg j ^ (2:ℝ) *
                ((5:ℝ) ^ (-dem) *
                  log (ddG j:ℝ) ^
                    del *
                  log (L:ℝ) ^
                    dem)) =
            (dee *
                (5:ℝ) ^ (-dem)) *
              (log (ddG j:ℝ) ^
                  del *
                log (L:ℝ) ^
                  dem *
                deg j ^ (2:ℝ)) := by ring
          _ ≤ des *
              (log (ddG j:ℝ) ^
                  del *
                log (L:ℝ) ^
                  dem *
                deg j ^ (2:ℝ)) :=
            mul_le_mul_of_nonneg_right hcJ hcP
          _ = _ := by ring
def det₀ (Kb Ko:ℝ):ℝ :=
  ddV ^ Kb * ddW ^ Ko *
    (5:ℝ) ^ den
theorem tkU (Kb Ko:ℝ) :
    0 < det₀ Kb Ko := by
  unfold det₀
  positivity [tjv,
    tjw]
theorem tkV
    {L X:ℕ} {Kb Ko:ℝ} (hL:3 ≤ L) (hX:2 ≤ X) :
    dds L X
        dbu Kb dbw Ko
        ddV ddW ≤
      det₀ Kb Ko *
        log (X:ℝ) ^ den *
        log (L:ℝ) ^ (-den) := by
  have hgO:0 < log (X:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < X by omega))
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hgN :
      log (2:ℝ) ≤ log (X:ℝ) :=
    Real.strictMonoOn_log.monotoneOn
      (by norm_num)
      (by
        simpa only [Set.mem_Ioi] using
          (show (0:ℝ) < (X:ℕ) by positivity))
      (by exact_mod_cast hX)
  have hgp :
      log (16:ℝ) = 4 * log 2 := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num,Real.log_pow]
    norm_num
  have hgq :
      log (16 * (X:ℝ)) ≤ 5 * log (X:ℝ) := by
    rw [log_mul (by norm_num:(16:ℝ) ≠ 0)
      (by positivity:(X:ℝ) ≠ 0),hgp]
    linarith
  have hlv :
      log (16 * (X:ℝ)) / log (L:ℝ) ≤
        (5 * log (X:ℝ)) / log (L:ℝ) :=
    div_le_div_of_nonneg_right hgq hgz.le
  have hlw :
      0 ≤ log (16 * (X:ℝ)) / log (L:ℝ) := by
    positivity [Real.log_pos (by
      have:(1:ℝ) < 16 * X := by
        exact_mod_cast (show 1 < 16 * X by omega)
      exact this)]
  have hjP :
      (log (16 * (X:ℝ)) / log (L:ℝ)) ^
          den ≤
        ((5 * log (X:ℝ)) / log (L:ℝ)) ^
          den :=
    Real.rpow_le_rpow hlw hlv
      tkI
  have hiu :
      ((5 * log (X:ℝ)) / log (L:ℝ)) ^
          den =
        (5:ℝ) ^ den *
          log (X:ℝ) ^ den *
          log (L:ℝ) ^ (-den) := by
    rw [Real.div_rpow (mul_nonneg (by norm_num) hgO.le)
        hgz.le,
      Real.mul_rpow (by norm_num) hgO.le,
      Real.rpow_neg hgz.le]
    ring
  unfold dds
  change
    ddV ^ Kb * ddW ^ Ko *
        (log (16 * (X:ℝ)) / log (L:ℝ)) ^
          den ≤ _
  calc
    ddV ^ Kb * ddW ^ Ko *
          (log (16 * (X:ℝ)) / log (L:ℝ)) ^
            den
        ≤
      ddV ^ Kb * ddW ^ Ko *
          (((5 * log (X:ℝ)) / log (L:ℝ)) ^
            den) :=
      mul_le_mul_of_nonneg_left hjP
        (mul_nonneg
          (Real.rpow_nonneg
            (by linarith [tjv]) _)
          (Real.rpow_nonneg
            (by linarith [tjw]) _))
    _ = det₀ Kb Ko *
          log (X:ℝ) ^ den *
          log (L:ℝ) ^ (-den) := by
      rw [hiu]
      unfold det₀
      ring
def deu
    (L:ℕ) (qb qo:ℝ) (j:ℕ):ℝ :=
  8 * (ddG j:ℝ) ^ 2 *
    exp (ddA L (ddF j)
      (1 / qb) (1 / qo) (1 / (qb * qo)))
theorem tkW
    {L j:ℕ} (hL:3 ≤ L)
    (hdu:32 * ddD j ≤ j)
    (hih:L ≤ 16 * ddG j) :
    deu L
        ddV ddW j ≤
      8 * des *
        (ddG j:ℝ) ^ 2 *
        log (ddG j:ℝ) ^
          del *
        log (L:ℝ) ^ dem *
        deg j ^ (2:ℝ) := by
  have hkt :=
    tkT
      hL hdu hih
  unfold deu
  rw [show (1 / ddV:ℝ) =
      dei by simp [dei,one_div],
    show (1 / ddW:ℝ) =
      dej by simp [dej,one_div],
    show (1 / (ddV * ddW):ℝ) =
      dek by simp [dek,one_div]]
  calc
    8 * (ddG j:ℝ) ^ 2 *
          exp (ddA L (ddF j)
            dei dej dek)
        ≤
      8 * (ddG j:ℝ) ^ 2 *
        (des *
          log (ddG j:ℝ) ^
            del *
          log (L:ℝ) ^ dem *
          deg j ^ (2:ℝ)) :=
      mul_le_mul_of_nonneg_left hkt (by positivity)
    _ = _ := by ring
def dev (j:ℕ):ℝ :=
  9 * (ddG j:ℝ) ^ 2 /
    (((j + 1:ℕ):ℝ) ^ 8)
theorem tkX
    {L j:ℕ} {qb qo:ℝ}
    (hnP :
      deb j ≤
        1 / (((j + 1:ℕ):ℝ) ^ 8))
    (hci :
      dec₀ j ≤
        (ddG j:ℝ) ^ 2 /
          (((j + 1:ℕ):ℝ) ^ 8)) :
    ddB
        L (ddF j) (ddG j) (ddD j) qb qo ≤
      deu L qb qo j +
        dev j := by
  have hob :
      8 * (ddG j:ℝ) ^ 2 * deb j ≤
        8 * (ddG j:ℝ) ^ 2 *
          (1 / (((j + 1:ℕ):ℝ) ^ 8)) :=
    mul_le_mul_of_nonneg_left hnP (by positivity)
  change
    deu L qb qo j +
        8 * (ddG j:ℝ) ^ 2 * deb j +
        dec₀ j ≤
      deu L qb qo j +
        dev j
  calc
    deu L qb qo j +
          8 * (ddG j:ℝ) ^ 2 * deb j +
          dec₀ j
        ≤
      deu L qb qo j +
          (8 * (ddG j:ℝ) ^ 2 *
            (1 / (((j + 1:ℕ):ℝ) ^ 8))) +
          ((ddG j:ℝ) ^ 2 /
            (((j + 1:ℕ):ℝ) ^ 8)) :=
      add_le_add (add_le_add le_rfl hob) hci
    _ =
      deu L qb qo j +
        dev j := by
          unfold dev
          ring
def dew:ℝ :=
  2 * (log 4 + 5) *
    exp (dek * dbo +
      2 * dbn + 38)
theorem tkY :
    0 < dew := by
  unfold dew
  positivity [Real.log_pos (by norm_num:(1:ℝ) < 4)]
theorem tkZ
    {L N X:ℕ} (hL:3 ≤ L) (hLX:L ≤ X)
    (hLY:L ≤ N / (X * X)) :
    ddv L N X
        ddV ddW ≤
      dew *
        (N / (X * X):ℕ) *
        log ((min X (N / (X * X)):ℕ):ℝ) ^
          deo *
        log (L:ℝ) ^ (-dek) := by
  let Y:ℕ:=N / (X * X)
  let T:ℕ:=min X Y
  have hLT:L ≤ T := by
    dsimp [T,Y]
    exact le_min hLX hLY
  have hTY:T ≤ Y := by
    dsimp [T]
    exact min_le_right _ _
  have hT2:2 ≤ T := by omega
  have hY2:2 ≤ Y:=hT2.trans hTY
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hgL:0 < log (T:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < T by omega))
  have hgR:0 < log (Y:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hnR :=
    tdE hL hLT
  have hnU :
      daX (L - 1) T ≤
        log (log (T:ℝ)) - log (log (L:ℝ)) +
          dbo := by
    unfold dbd at hnR
    rw [log_div hgL.ne' hgz.ne'] at hnR
    exact hnR
  have hnZ :=
    tdF hT2 hTY
  have hs0:0 ≤ dek:=tkD.le
  have hnV :=
    mul_le_mul_of_nonneg_left hnU hs0
  have hej :
      dek * daX (L - 1) T +
          daX T Y + 38 ≤
        log (log (Y:ℝ)) +
          deo * log (log (T:ℝ)) +
          (-dek) * log (log (L:ℝ)) +
          (dek * dbo +
            2 * dbn + 38) := by
    unfold deo
    linarith
  have hef:=exp_le_exp.mpr hej
  have hey :
      0 ≤ 2 * ((log 4 + 5) * (Y:ℝ) / log Y) := by
    positivity [Real.log_pos (by norm_num:(1:ℝ) < 4)]
  have heh :
      exp
          (log (log (Y:ℝ)) +
            deo * log (log (T:ℝ)) +
            (-dek) * log (log (L:ℝ)) +
            (dek * dbo +
              2 * dbn + 38)) =
        log (Y:ℝ) *
          exp (dek * dbo +
            2 * dbn + 38) *
          exp (deo *
            log (log (T:ℝ))) *
          exp ((-dek) *
            log (log (L:ℝ))) := by
    rw [show
      log (log (Y:ℝ)) +
          deo * log (log (T:ℝ)) +
          (-dek) * log (log (L:ℝ)) +
          (dek * dbo +
            2 * dbn + 38) =
        log (log (Y:ℝ)) +
          (dek * dbo +
            2 * dbn + 38) +
          deo * log (log (T:ℝ)) +
          (-dek) * log (log (L:ℝ)) by ring,
      exp_add,exp_add,exp_add,exp_log hgR]
  unfold ddv
  dsimp only
  rw [show
    (1 / (ddV * ddW):ℝ) =
      dek by
        simp [dek,one_div]]
  change
    2 * ((log 4 + 5) * (Y:ℝ) / log Y) *
        exp
          (dek * daX (L - 1) T +
            daX T Y + 38) ≤ _
  calc
    2 * ((log 4 + 5) * (Y:ℝ) / log Y) *
          exp
            (dek * daX (L - 1) T +
              daX T Y + 38)
        ≤
      2 * ((log 4 + 5) * (Y:ℝ) / log Y) *
        exp
          (log (log (Y:ℝ)) +
            deo * log (log (T:ℝ)) +
            (-dek) * log (log (L:ℝ)) +
            (dek * dbo +
              2 * dbn + 38)) :=
      mul_le_mul_of_nonneg_left hef hey
    _ = dew * (Y:ℝ) *
          log (T:ℝ) ^ deo *
          log (L:ℝ) ^ (-dek) := by
      rw [heh]
      unfold dew
      rw [Real.rpow_def_of_pos hgL,
        Real.rpow_def_of_pos hgz]
      field_simp [hgR.ne']
theorem tla
    (N j:ℕ) :
    (ddG j * ddG j) *
        (N / (ddG j * ddG j)) ≤ N := by
  simpa [Nat.mul_comm] using
    Nat.div_mul_le_self N (ddG j * ddG j)
def dex (Kb:ℝ):ℝ :=
  8 *
    (ddV ^ Kb *
      (5:ℝ) ^ den) *
    des *
    dew
theorem tlb (Kb:ℝ) :
    0 < dex Kb := by
  unfold dex
  positivity [tjv,
    tkS,
    tkY]
theorem tlc
    {L N j:ℕ} {Kb Ko:ℝ}
    (hL:3 ≤ L) (hdu:32 * ddD j ≤ j)
    (hih:L ≤ 16 * ddG j)
    (heH:ddJ L N j) :
    dds L (ddG j)
          dbu Kb dbw Ko
          ddV ddW *
        deu L
          ddV ddW j *
        ddv L N (ddG j)
          ddV ddW ≤
      dex Kb *
        ddW ^ Ko * (N:ℝ) *
        log (ddG j:ℝ) ^ dep *
        log ((min (ddG j)
          (N / (ddG j * ddG j)):ℕ):ℝ) ^
            deo *
        log (L:ℝ) ^ deq *
        deg j ^ (2:ℝ) := by
  have hX2:2 ≤ ddG j := by
    exact heH.1.trans heH.2.2.1
  have hLX:L ≤ ddG j:=heH.2.1
  have hLY :
      L ≤ N / (ddG j * ddG j) :=
    heH.2.2.2
  have hgO:0 < log (ddG j:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < ddG j by omega))
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hkf :=
    tkV
      (Kb:=Kb) (Ko:=Ko) hL hX2
  have hht :=
    tkW
      hL hdu hih
  have hlL :=
    tkZ
      hL hLX hLY
  have hkg :
      0 ≤ dds L (ddG j)
        dbu Kb dbw Ko
        ddV ddW :=
    tiO hL
      (by omega) tjv
      tjw
  have hkh :
      0 ≤ det₀ Kb Ko *
        log (ddG j:ℝ) ^
          den *
        log (L:ℝ) ^ (-den) := by
    exact mul_nonneg
      (mul_nonneg (tkU Kb Ko).le
        (Real.rpow_nonneg hgO.le _))
      (Real.rpow_nonneg hgz.le _)
  have hhu :
      0 ≤ deu L
        ddV ddW j := by
    unfold deu
    positivity
  have hhx :
      0 ≤ 8 * des *
        (ddG j:ℝ) ^ 2 *
        log (ddG j:ℝ) ^
          del *
        log (L:ℝ) ^ dem *
        deg j ^ (2:ℝ) := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg (by norm_num)
              tkS.le)
            (sq_nonneg (ddG j:ℝ)))
          (Real.rpow_nonneg hgO.le _))
        (Real.rpow_nonneg hgz.le _))
      (Real.rpow_nonneg
        (by linarith [tkw j]) _)
  have hlM :
      0 ≤ ddv L N (ddG j)
        ddV ddW := by
    have hY3 :
        3 ≤ N / (ddG j * ddG j) :=
      hL.trans hLY
    have hgR :
        0 < log (N / (ddG j * ddG j):ℕ) :=
      log_pos (by exact_mod_cast (show
        1 < N / (ddG j * ddG j) by omega))
    unfold ddv
    dsimp only
    positivity
  have hlP :
      0 ≤ dew *
        (N / (ddG j * ddG j):ℕ) *
        log ((min (ddG j)
          (N / (ddG j * ddG j)):ℕ):ℝ) ^
            deo *
        log (L:ℝ) ^ (-dek) := by
    positivity [tkY]
  have hmC :
      dds L (ddG j)
            dbu Kb dbw Ko
            ddV ddW *
          deu L
            ddV ddW j *
          ddv L N (ddG j)
            ddV ddW ≤
        (det₀ Kb Ko *
            log (ddG j:ℝ) ^
              den *
            log (L:ℝ) ^
              (-den)) *
          (8 * des *
            (ddG j:ℝ) ^ 2 *
            log (ddG j:ℝ) ^
              del *
            log (L:ℝ) ^ dem *
            deg j ^ (2:ℝ)) *
          (dew *
            (N / (ddG j * ddG j):ℕ) *
            log ((min (ddG j)
              (N / (ddG j * ddG j)):ℕ):ℝ) ^
                deo *
            log (L:ℝ) ^ (-dek)) := by
    calc
      _ ≤
        (det₀ Kb Ko *
            log (ddG j:ℝ) ^
              den *
            log (L:ℝ) ^
              (-den)) *
          deu L
            ddV ddW j *
          ddv L N (ddG j)
            ddV ddW :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hkf hhu) hlM
      _ ≤
        (det₀ Kb Ko *
            log (ddG j:ℝ) ^
              den *
            log (L:ℝ) ^
              (-den)) *
          (8 * des *
            (ddG j:ℝ) ^ 2 *
            log (ddG j:ℝ) ^
              del *
            log (L:ℝ) ^ dem *
            deg j ^ (2:ℝ)) *
          ddv L N (ddG j)
            ddV ddW :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hht hkh) hlM
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hlL
          (mul_nonneg hkh hhx)
  have hbj:=tla N j
  have hXY :
      (ddG j:ℝ) ^ 2 *
          (N / (ddG j * ddG j):ℕ) ≤
        (N:ℝ) := by
    have hcD :
        (((ddG j * ddG j) *
          (N / (ddG j * ddG j)):ℕ):ℝ) ≤
            (N:ℝ) := by
      exact_mod_cast hbj
    simpa [pow_two] using hcD
  have hjZ :
      log (ddG j:ℝ) ^ dep =
        log (ddG j:ℝ) ^
            den *
          log (ddG j:ℝ) ^
            del := by
    unfold dep
    exact Real.rpow_add hgO _ _
  have hjU :
      log (L:ℝ) ^ deq =
        log (L:ℝ) ^ (-den) *
          log (L:ℝ) ^ dem *
          log (L:ℝ) ^ (-dek) := by
    rw [show deq =
        (-den +
          dem) + (-dek) by
      unfold deq
      ring,
      Real.rpow_add hgz,Real.rpow_add hgz]
  calc
    _ ≤
      (det₀ Kb Ko *
          log (ddG j:ℝ) ^
            den *
          log (L:ℝ) ^
            (-den)) *
        (8 * des *
          (ddG j:ℝ) ^ 2 *
          log (ddG j:ℝ) ^
            del *
          log (L:ℝ) ^ dem *
          deg j ^ (2:ℝ)) *
        (dew *
          (N / (ddG j * ddG j):ℕ) *
          log ((min (ddG j)
            (N / (ddG j * ddG j)):ℕ):ℝ) ^
              deo *
          log (L:ℝ) ^ (-dek)):=hmC
    _ =
      dex Kb *
        ddW ^ Ko *
        ((ddG j:ℝ) ^ 2 *
          (N / (ddG j * ddG j):ℕ)) *
        log (ddG j:ℝ) ^ dep *
        log ((min (ddG j)
          (N / (ddG j * ddG j)):ℕ):ℝ) ^
            deo *
        log (L:ℝ) ^ deq *
        deg j ^ (2:ℝ) := by
      rw [hjZ,hjU]
      unfold det₀ dex
      ring
    _ ≤
      dex Kb *
        ddW ^ Ko * (N:ℝ) *
        log (ddG j:ℝ) ^ dep *
        log ((min (ddG j)
          (N / (ddG j * ddG j)):ℕ):ℝ) ^
            deo *
        log (L:ℝ) ^ deq *
        deg j ^ (2:ℝ) := by
      gcongr
      · exact Real.rpow_nonneg
          (by linarith [tkw j]) _
      · exact mul_nonneg
          (tlb Kb).le
          (Real.rpow_nonneg
            (by linarith [tjw]) _)
def dey:ℝ :=
  (4096:ℝ) ^ 2 * (4 / log (2:ℝ) ^ 2) ^ 2
theorem tld :
    0 < dey := by
  unfold dey
  positivity [Real.log_pos (by norm_num:(1:ℝ) < 2)]
theorem tle
    {j:ℕ} (hj:1 ≤ j) :
    deg j ^ (2:ℝ) ≤
      dey *
        log (((j + 1:ℕ):ℝ)) ^ (4:ℝ) := by
  have heS:=tjV hj
  have hgo :
      0 ≤ log (((j + 1:ℕ):ℝ)) :=
    Real.log_natCast_nonneg _
  have hgr:0 < log (2:ℝ) :=
    Real.log_pos (by norm_num)
  have hen:0 ≤ 4 / log (2:ℝ) ^ 2 := by positivity
  have heT :
      (ddC j:ℝ) ^ 2 ≤
        (4 / log (2:ℝ) ^ 2) *
          log (((j + 1:ℕ):ℝ)) ^ 2 := by
    calc
      (ddC j:ℝ) ^ 2
          ≤ 4 * log (((j + 1:ℕ):ℝ)) ^ 2 /
              log (2:ℝ) ^ 2:=heS
      _ = (4 / log (2:ℝ) ^ 2) *
            log (((j + 1:ℕ):ℝ)) ^ 2 := by ring
  have hmX :=
    (sq_le_sq₀ (sq_nonneg (ddC j:ℝ))
      (mul_nonneg hen (sq_nonneg
        (log (((j + 1:ℕ):ℝ)))))).2 heT
  rw [show deg j ^ (2:ℝ) =
      deg j ^ (2:ℕ) by
        norm_num [Real.rpow_natCast],
    show log (((j + 1:ℕ):ℝ)) ^ (4:ℝ) =
      log (((j + 1:ℕ):ℝ)) ^ (4:ℕ) by
        norm_num [Real.rpow_natCast]]
  unfold deg dey
  calc
    (4096 * (ddC j:ℝ) ^ 2) ^ 2
        = (4096:ℝ) ^ 2 *
            ((ddC j:ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (4096:ℝ) ^ 2 *
          ((4 / log (2:ℝ) ^ 2) *
            log (((j + 1:ℕ):ℝ)) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hmX (sq_nonneg (4096:ℝ))
    _ = (4096:ℝ) ^ 2 *
          (4 / log (2:ℝ) ^ 2) ^ 2 *
          log (((j + 1:ℕ):ℝ)) ^ 4 := by
      push_cast
      ring
def dez:ℝ :=
  (2 / log (2:ℝ)) ^ (-deh)
theorem tlf :
    0 < dez := by
  unfold dez
  positivity [Real.log_pos (by norm_num:(1:ℝ) < 2)]
theorem tlg
    {j:ℕ} (hj:1 ≤ j) :
    log (ddG j:ℝ) ^ deh ≤
      dez *
        (((j + 1:ℕ):ℝ) ^ deh) := by
  have hgr:0 < log (2:ℝ) :=
    Real.log_pos (by norm_num)
  have hgO:0 < log (ddG j:ℝ) := by
    rw [tkq]
    positivity
  have hH :
      (1:ℝ) ≤ 2 / log (2:ℝ) := by
    apply (le_div_iff₀ hgr).2
    linarith [Real.log_two_lt_d9]
  have hlv :
      (((j + 1:ℕ):ℝ)) /
          log (ddG j:ℝ) ≤
        2 / log (2:ℝ) := by
    rw [div_le_div_iff₀ hgO hgr,tkq]
    push_cast
    have hjr:(1:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have hlE :=
    tkv
      (by positivity:(0:ℝ) < ((j + 1:ℕ):ℝ))
      hgO hH
      (by linarith [tkC] :
        0 ≤ -deh)
      hlv
  unfold dez
  simpa using hlE
def deA:ℝ :=
  dez * dey
theorem tlh :
    0 < deA := by
  unfold deA
  exact mul_pos tlf tld
theorem tli
    {L N j:ℕ} {Kb Ko:ℝ}
    (hL:3 ≤ L) (hdu:32 * ddD j ≤ j)
    (hih:L ≤ 16 * ddG j)
    (heH:ddJ L N j)
    (hcv :
      ddG j ≤
        N / (ddG j * ddG j)) :
    dds L (ddG j)
          dbu Kb dbw Ko
          ddV ddW *
        deu L
          ddV ddW j *
        ddv L N (ddG j)
          ddV ddW ≤
      dex Kb *
        ddW ^ Ko * (N:ℝ) *
        log (L:ℝ) ^ deq *
        deA *
        ((((j + 1:ℕ):ℝ) ^ deh) *
          log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) := by
  have hbR :=
    tlc
      (Kb:=Kb) (Ko:=Ko) hL hdu hih heH
  have hj:1 ≤ j := by
    have hz:=heH.1
    by_contra hj0
    have:j = 0:=Nat.eq_zero_of_not_pos hj0
    subst j
    simp [ddF,ddE,ddD,
      ddC] at hz
  have hfd:=tlg hj
  have hhj:=tle hj
  have hgO :
      0 < log (ddG j:ℝ) :=
    log_pos (by
      exact_mod_cast (show 1 < ddG j by
        exact heH.1.trans heH.2.2.1))
  have hhG :
      log (ddG j:ℝ) ^ dep *
          log ((min (ddG j)
            (N / (ddG j * ddG j)):ℕ):ℝ) ^
              deo =
        log (ddG j:ℝ) ^
          deh := by
    rw [min_eq_left hcv,← Real.rpow_add hgO,
      tkN]
  have hkx :
      log (ddG j:ℝ) ^ deh *
          deg j ^ (2:ℝ) ≤
        deA *
          ((((j + 1:ℕ):ℝ) ^ deh) *
            log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) := by
    calc
      log (ddG j:ℝ) ^ deh *
            deg j ^ (2:ℝ)
          ≤
        (dez *
            (((j + 1:ℕ):ℝ) ^ deh)) *
          (dey *
            log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) :=
        mul_le_mul hfd hhj
          (Real.rpow_nonneg
            (by linarith [tkw j]) _)
          (mul_nonneg tlf.le
            (Real.rpow_nonneg (by positivity) _))
      _ = _ := by
        unfold deA
        ring
  have hcK :
      0 ≤ dex Kb *
          ddW ^ Ko * (N:ℝ) *
          log (L:ℝ) ^ deq := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (tlb Kb).le
          (Real.rpow_nonneg
            (by linarith [tjw]) _))
        (Nat.cast_nonneg N))
      (Real.rpow_nonneg
        (log_pos (by exact_mod_cast (show 1 < L by omega))).le _)
  exact hbR.trans
    (by
      calc
        dex Kb *
              ddW ^ Ko * (N:ℝ) *
              log (ddG j:ℝ) ^
                dep *
              log ((min (ddG j)
                (N / (ddG j * ddG j)):ℕ):ℝ) ^
                  deo *
              log (L:ℝ) ^ deq *
              deg j ^ (2:ℝ)
            =
          (dex Kb *
              ddW ^ Ko * (N:ℝ) *
              log (L:ℝ) ^ deq) *
            ((log (ddG j:ℝ) ^
                dep *
              log ((min (ddG j)
                (N / (ddG j * ddG j)):ℕ):ℝ) ^
                  deo) *
              deg j ^ (2:ℝ)) := by ring
        _ =
          (dex Kb *
              ddW ^ Ko * (N:ℝ) *
              log (L:ℝ) ^ deq) *
            (log (ddG j:ℝ) ^
                deh *
              deg j ^ (2:ℝ)) := by rw [hhG]
        _ ≤
          (dex Kb *
              ddW ^ Ko * (N:ℝ) *
              log (L:ℝ) ^ deq) *
            (deA *
              ((((j + 1:ℕ):ℝ) ^
                  deh) *
                log (((j + 1:ℕ):ℝ)) ^ (4:ℝ))) :=
          mul_le_mul_of_nonneg_left hkx hcK
        _ = _ := by ring)
def deB
    (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ :=
  if 32 * ddD j ≤ j ∧
      L ≤ 16 * ddG j ∧
      ddJ L N j ∧
      ddG j ≤ N / (ddG j * ddG j) then
    dds L (ddG j)
        dbu Kb dbw Ko
        ddV ddW *
      deu L
        ddV ddW j *
      ddv L N (ddG j)
        ddV ddW
  else 0
def deC (Kb:ℝ):ℝ :=
  9 *
    (ddV ^ Kb *
      (5:ℝ) ^ den) *
    dew
theorem tlj (Kb:ℝ) :
    0 < deC Kb := by
  unfold deC
  positivity [tjv,
    tkY]
theorem tlk
    {j:ℕ} (hj:1 ≤ j) :
    log (ddG j:ℝ) ^
        den ≤
      (((j + 1:ℕ):ℝ) ^ 2) := by
  have hgO:0 < log (ddG j:ℝ) := by
    rw [tkq]
    positivity
  have hgQ :
      log (ddG j:ℝ) ≤ ((j + 1:ℕ):ℝ) := by
    rw [tkq]
    push_cast
    have hjr:(1:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [Real.log_two_lt_d9,
      Real.log_pos (by norm_num:(1:ℝ) < 2)]
  have hbR :=
    Real.rpow_le_rpow hgO.le hgQ
      tkI
  have hiG:(1:ℝ) ≤ ((j + 1:ℕ):ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  have hej :
      (((j + 1:ℕ):ℝ) ^
          den) ≤
        (((j + 1:ℕ):ℝ) ^ (2:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hiG
      tkP.le
  exact hbR.trans
    (by simpa [Real.rpow_natCast] using hej)
theorem tll
    {L N j:ℕ} {Kb Ko:ℝ}
    (hL:3 ≤ L) (heH:ddJ L N j) :
    dds L (ddG j)
          dbu Kb dbw Ko
          ddV ddW *
        dev j *
        ddv L N (ddG j)
          ddV ddW ≤
      deC Kb *
        ddW ^ Ko * (N:ℝ) *
        log (L:ℝ) ^ der *
        ((((j + 1:ℕ):ℝ) ^ 2) /
          (((j + 1:ℕ):ℝ) ^ 8)) := by
  have hX2:2 ≤ ddG j :=
    heH.1.trans heH.2.2.1
  have hLX:=heH.2.1
  have hLY:=heH.2.2.2
  have hj:1 ≤ j := by
    by_contra hj0
    have:j = 0:=Nat.eq_zero_of_not_pos hj0
    subst j
    have hz:=heH.1
    norm_num [ddF,ddE,ddD,
      ddC] at hz
  have hkf :=
    tkV
      (Kb:=Kb) (Ko:=Ko) hL hX2
  have hlL :=
    tkZ hL hLX hLY
  have hfd :=
    tlk hj
  have hgz :
      0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hT :
      L ≤ min (ddG j)
        (N / (ddG j * ddG j)) :=
    le_min hLX hLY
  have hgL :
      0 < log ((min (ddG j)
        (N / (ddG j * ddG j)):ℕ):ℝ) :=
    log_pos (by exact_mod_cast (show
      1 < min (ddG j)
        (N / (ddG j * ddG j)) by omega))
  have hgA :
      log (L:ℝ) ≤
        log ((min (ddG j)
          (N / (ddG j * ddG j)):ℕ):ℝ) :=
    Real.strictMonoOn_log.monotoneOn
      (by simpa only [Set.mem_Ioi] using (show (0:ℝ) < L by positivity))
      (by simpa only [Set.mem_Ioi] using
        (show (0:ℝ) < min (ddG j)
          (N / (ddG j * ddG j)) by
            exact_mod_cast (show 0 < min (ddG j)
              (N / (ddG j * ddG j)) by omega)))
      (by exact_mod_cast hT)
  have hoy :
      log ((min (ddG j)
          (N / (ddG j * ddG j)):ℕ):ℝ) ^
            deo ≤
        log (L:ℝ) ^ deo :=
    Real.rpow_le_rpow_of_nonpos hgz hgA
      tkL.le
  have hkh :
      0 ≤ det₀ Kb Ko *
        log (ddG j:ℝ) ^
          den *
        log (L:ℝ) ^ (-den) := by
    exact mul_nonneg
      (mul_nonneg (tkU Kb Ko).le
        (Real.rpow_nonneg
          (log_pos (by exact_mod_cast (show
            1 < ddG j by omega))).le _))
      (Real.rpow_nonneg hgz.le _)
  have hdQ:0 ≤ dev j := by
    unfold dev
    positivity
  have hlM :
      0 ≤ ddv L N (ddG j)
        ddV ddW := by
    have hY3 :
        3 ≤ N / (ddG j * ddG j) :=
      hL.trans hLY
    have hgR :
        0 < log (N / (ddG j * ddG j):ℕ) :=
      log_pos (by exact_mod_cast (show
        1 < N / (ddG j * ddG j) by omega))
    unfold ddv
    dsimp only
    positivity
  have hmC :
      dds L (ddG j)
            dbu Kb dbw Ko
            ddV ddW *
          dev j *
          ddv L N (ddG j)
            ddV ddW ≤
        (det₀ Kb Ko *
            log (ddG j:ℝ) ^
              den *
            log (L:ℝ) ^
              (-den)) *
          dev j *
          (dew *
            (N / (ddG j * ddG j):ℕ) *
            log ((min (ddG j)
              (N / (ddG j * ddG j)):ℕ):ℝ) ^
                deo *
            log (L:ℝ) ^ (-dek)) := by
    calc
      _ ≤
        (det₀ Kb Ko *
            log (ddG j:ℝ) ^
              den *
            log (L:ℝ) ^
              (-den)) *
          dev j *
          ddv L N (ddG j)
            ddV ddW :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hkf hdQ) hlM
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hlL
          (mul_nonneg hkh hdQ)
  have hbj:=tla N j
  have hXY :
      (ddG j:ℝ) ^ 2 *
          (N / (ddG j * ddG j):ℕ) ≤
        (N:ℝ) := by
    have hcD :
        (((ddG j * ddG j) *
          (N / (ddG j * ddG j)):ℕ):ℝ) ≤
            (N:ℝ) := by exact_mod_cast hbj
    simpa [pow_two] using hcD
  have hjU :
      log (L:ℝ) ^ der =
        log (L:ℝ) ^ (-den) *
          log (L:ℝ) ^ (-dek) *
          log (L:ℝ) ^ deo := by
    rw [show der =
        ((-den) + (-dek)) +
          deo by
      unfold der
        deo
      ring,
      Real.rpow_add hgz,Real.rpow_add hgz]
  calc
    _ ≤
      (det₀ Kb Ko *
          log (ddG j:ℝ) ^
            den *
          log (L:ℝ) ^
            (-den)) *
        dev j *
        (dew *
          (N / (ddG j * ddG j):ℕ) *
          log ((min (ddG j)
            (N / (ddG j * ddG j)):ℕ):ℝ) ^
              deo *
          log (L:ℝ) ^ (-dek)):=hmC
    _ ≤
      deC Kb *
        ddW ^ Ko * (N:ℝ) *
        log (L:ℝ) ^ der *
        ((((j + 1:ℕ):ℝ) ^ 2) /
          (((j + 1:ℕ):ℝ) ^ 8)) := by
      unfold dev
      rw [hjU]
      unfold det₀
        deC
      let A:ℝ :=
        ddV ^ Kb *
          (5:ℝ) ^ den
      let B:ℝ:=ddW ^ Ko
      let C:ℝ:=dew
      let Q:ℝ :=
        log (L:ℝ) ^ (-den) *
          log (L:ℝ) ^ (-dek)
      have hA0:0 ≤ A := by
        dsimp [A]
        exact mul_nonneg
          (Real.rpow_nonneg
            (by linarith [tjv]) _)
          (Real.rpow_nonneg (by norm_num) _)
      have hB0:0 ≤ B := by
        dsimp [B]
        exact Real.rpow_nonneg
          (by linarith [tjw]) _
      have hC0:0 ≤ C := by
        exact tkY.le
      have hQ0:0 ≤ Q := by
        dsimp [Q]
        exact mul_nonneg
          (Real.rpow_nonneg hgz.le _)
          (Real.rpow_nonneg hgz.le _)
      have hdn :
          0 ≤ (((j + 1:ℕ):ℝ) ^ 8) := by positivity
      have hgP :
          0 ≤ log (ddG j:ℝ) ^
            den :=
        Real.rpow_nonneg
          (log_pos (by exact_mod_cast (show
            1 < ddG j by omega))).le _
      have hgM :
          0 ≤ log ((min (ddG j)
            (N / (ddG j * ddG j)):ℕ):ℝ) ^
              deo :=
        Real.rpow_nonneg hgL.le _
      calc
        _ =
          (9 * A * B * C) *
            ((ddG j:ℝ) ^ 2 *
              (N / (ddG j * ddG j):ℕ)) *
            log (ddG j:ℝ) ^
              den *
            log ((min (ddG j)
              (N / (ddG j * ddG j)):ℕ):ℝ) ^
                deo *
            Q /
            (((j + 1:ℕ):ℝ) ^ 8) := by
              dsimp [Q]
              ring
        _ ≤
          (9 * A * B * C) * (N:ℝ) *
            log (ddG j:ℝ) ^
              den *
            log ((min (ddG j)
              (N / (ddG j * ddG j)):ℕ):ℝ) ^
                deo *
            Q /
            (((j + 1:ℕ):ℝ) ^ 8) := by
              gcongr
        _ ≤
          (9 * A * B * C) * (N:ℝ) *
            (((j + 1:ℕ):ℝ) ^ 2) *
            log ((min (ddG j)
              (N / (ddG j * ddG j)):ℕ):ℝ) ^
                deo *
            Q /
            (((j + 1:ℕ):ℝ) ^ 8) := by
              gcongr
        _ ≤
          (9 * A * B * C) * (N:ℝ) *
            (((j + 1:ℕ):ℝ) ^ 2) *
            log (L:ℝ) ^ deo *
            Q /
            (((j + 1:ℕ):ℝ) ^ 8) := by
              gcongr
        _ =
          (9 * A * C) * B * (N:ℝ) *
            (log (L:ℝ) ^ (-den) *
              log (L:ℝ) ^ (-dek) *
              log (L:ℝ) ^ deo) *
            (((j + 1:ℕ):ℝ) ^ 2 /
              (((j + 1:ℕ):ℝ) ^ 8)) := by
              dsimp [Q]
              ring
theorem tlm (j:ℕ) :
    (((j + 1:ℕ):ℝ) ^ (-6:ℝ)) *
        log (((j + 1:ℕ):ℝ)) ^ (0:ℝ) =
      (((j + 1:ℕ):ℝ) ^ 2) /
        (((j + 1:ℕ):ℝ) ^ 8) := by
  have hx:(0:ℝ) < ((j + 1:ℕ):ℝ) := by positivity
  rw [Real.rpow_zero,mul_one,Real.rpow_neg hx.le]
  field_simp
  simp
theorem tln
    {ε:ℝ} (hε:0 < ε) :
    ∃ J:ℕ,∀ J' ≥ J,∀ M:ℕ,
      (∑ j ∈ Ico J' M,
        (((j + 1:ℕ):ℝ) ^ 2) /
          (((j + 1:ℕ):ℝ) ^ 8)) < ε := by
  obtain ⟨J,hJ⟩ :=
    tkA
      (p:=-6) (m:=0) (by norm_num) (by norm_num) hε
  refine ⟨J,?_⟩
  intro J' hJJ M
  simpa only [tlm] using hJ J' hJJ M
def deD
    (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ :=
  if ddJ L N j then
    dds L (ddG j)
        dbu Kb dbw Ko
        ddV ddW *
      dev j *
      ddv L N (ddG j)
        ddV ddW
  else 0
theorem tlo
    (Kb:ℝ) {ε:ℝ} (hε:0 < ε) :
    ∃ J:ℕ,∀ J' ≥ J,∀ L N M:ℕ,3 ≤ L →
      (∑ j ∈ Ico J' M,
        deD
          L N Kb (ddY L) j) ≤
        ε *
          (deC Kb *
            ddW ^ ddY L * (N:ℝ) *
            log (L:ℝ) ^ der) := by
  obtain ⟨J,hJ⟩ :=
    tln hε
  refine ⟨J,?_⟩
  intro J' hJJ L N M hL
  let C:ℝ :=
    deC Kb *
      ddW ^ ddY L * (N:ℝ) *
      log (L:ℝ) ^ der
  have hgz :
      0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hC0:0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (tlj Kb).le
          (Real.rpow_nonneg
            (by linarith [tjw]) _))
        (Nat.cast_nonneg N))
      (Real.rpow_nonneg hgz.le _)
  have hjK :
      ∀ j:ℕ,
        deD
            L N Kb (ddY L) j ≤
          C * ((((j + 1:ℕ):ℝ) ^ 2) /
            (((j + 1:ℕ):ℝ) ^ 8)) := by
    intro j
    unfold deD
    split_ifs with heH
    · simpa [C,mul_assoc] using
        (tll
          (Kb:=Kb) (Ko:=ddY L) hL heH)
    · exact mul_nonneg hC0 (div_nonneg (by positivity) (by positivity))
  have hnP :
      (∑ j ∈ Ico J' M,
        (((j + 1:ℕ):ℝ) ^ 2) /
          (((j + 1:ℕ):ℝ) ^ 8)) ≤ ε :=
    (hJ J' hJJ M).le
  calc
    (∑ j ∈ Ico J' M,
        deD
          L N Kb (ddY L) j)
        ≤
      ∑ j ∈ Ico J' M,
        C * ((((j + 1:ℕ):ℝ) ^ 2) /
          (((j + 1:ℕ):ℝ) ^ 8)) := by
            apply sum_le_sum
            intro j hj
            exact hjK j
    _ =
      C * (∑ j ∈ Ico J' M,
        (((j + 1:ℕ):ℝ) ^ 2) /
          (((j + 1:ℕ):ℝ) ^ 8)) := by
            rw [mul_sum]
    _ ≤ C * ε:=mul_le_mul_of_nonneg_left hnP hC0
    _ = ε *
          (deC Kb *
            ddW ^ ddY L * (N:ℝ) *
            log (L:ℝ) ^ der) := by
      dsimp [C]
      ring
def deE
    (L N:ℕ) (qb qo:ℝ) (j:ℕ):ℝ :=
  if ddJ L N j then
    ddv L N (ddG j) qb qo
  else
    (N / (ddG j * ddG j):ℕ)
theorem tlp
    (L j:ℕ) (qb qo:ℝ) :
    0 ≤ deu L qb qo j +
      dev j := by
  unfold deu dev
  positivity
theorem tlq
    {L N j:ℕ} {qb qo:ℝ}
    (hL:3 ≤ L) (hj:ddJ L N j) :
    0 ≤ ddv L N (ddG j) qb qo := by
  have hY3 :
      3 ≤ N / (ddG j * ddG j) :=
    hL.trans hj.2.2.2
  have hgR :
      0 < log (N / (ddG j * ddG j):ℕ) :=
    log_pos (by exact_mod_cast (show
      1 < N / (ddG j * ddG j) by omega))
  unfold ddv
  dsimp only
  positivity
theorem tlr
    {L N j:ℕ} {qb qo:ℝ} (hL:3 ≤ L) :
    0 ≤ deE L N qb qo j := by
  unfold deE
  split_ifs with hj
  · exact tlq hL hj
  · positivity
theorem tls
    {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
    (hL:3 ≤ L) (hqb:1 < qb) (hqo:1 < qo)
    (hdi:2 ≤ ddF j)
    (hbH:ddL L j)
    (hcm :
      ddB
          L (ddF j) (ddG j) (ddD j) qb qo ≤
        deu L qb qo j +
          dev j) :
    ddR L N Ab Kb Ao Ko qb qo j ≤
      dds L (ddG j)
          Ab Kb Ao Ko qb qo *
        (deu L qb qo j +
          dev j) *
        deE L N qb qo j := by
  have hki :
      0 ≤ dds L (ddG j)
        Ab Kb Ao Ko qb qo :=
    tiO hL
      (by simpa [ddG] using Nat.one_le_pow j 2 (by norm_num))
      hqb hqo
  have hht :
      0 ≤ deu L qb qo j +
        dev j :=
    tlp L j qb qo
  by_cases heH:ddJ L N j
  · rw [ddR,if_pos heH,
      deE,if_pos heH]
    unfold ddN
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcm hki)
      (tlq hL heH)
  · rw [ddR,if_neg heH,
      ddQ,if_pos hbH,
      deE,if_neg heH,
      ddO,
      tjg hdi]
    have hee :
        0 ≤ ddI L N (ddG j) qb qo :=
      tji _ _ _
        (le_trans (by norm_num) hqb.le)
        (le_trans (by norm_num) hqo.le)
    calc
      dds L (ddG j) Ab Kb Ao Ko qb qo *
            ddB L (ddF j)
              (ddG j) (ddD j) qb qo *
            ddI L N (ddG j) qb qo
          ≤
        dds L (ddG j) Ab Kb Ao Ko qb qo *
            (deu L qb qo j +
              dev j) *
            ddI L N (ddG j) qb qo :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcm hki) hee
      _ ≤
        dds L (ddG j) Ab Kb Ao Ko qb qo *
            (deu L qb qo j +
              dev j) *
            (N / (ddG j * ddG j):ℕ) :=
        mul_le_mul_of_nonneg_left
          (tkR hqb hqo)
          (mul_nonneg hki hht)
theorem tlt
    {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
    (hL:3 ≤ L) (hqb:1 < qb) (hqo:1 < qo)
    (hdi:2 ≤ ddF j)
    (hbH:ddL L j)
    (hcm :
      ddB
          L (ddF j) (ddG j) (ddD j) qb qo ≤
        deu L qb qo j +
          dev j) :
    ddS L N Ab Kb Ao Ko qb qo j ≤
      dds L (ddG j)
          Ab Kb Ao Ko qb qo *
        (deu L qb qo j +
          dev j) *
        deE L N qb qo j := by
  by_cases hdC:16 * ddG j < L
  · rw [ddS,if_pos hdC]
    exact mul_nonneg
      (mul_nonneg
        (tiO hL
          (by simpa [ddG] using
            Nat.one_le_pow j 2 (by norm_num))
          hqb hqo)
        (tlp L j qb qo))
      (tlr hL)
  · rw [ddS,if_neg hdC]
    exact tls
      hL hqb hqo hdi hbH hcm
def deF (j:ℕ):Prop :=
  deb j ≤
      1 / (((j + 1:ℕ):ℝ) ^ 8) ∧
    dec₀ j ≤
      (ddG j:ℝ) ^ 2 /
        (((j + 1:ℕ):ℝ) ^ 8)
instance deG (j:ℕ) :
    Decidable (deF j) :=
  Classical.propDecidable _
def deH
    (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ :=
  if deF j ∧
      32 * ddD j ≤ j ∧
      L ≤ 16 * ddG j ∧
      ddJ L N j then
    if ddG j ≤
        N / (ddG j * ddG j) then
      0
    else
      dds L (ddG j)
          dbu Kb dbw Ko
          ddV ddW *
        deu L
          ddV ddW j *
        ddv L N (ddG j)
          ddV ddW
  else
    ddS
      L N dbu Kb dbw Ko
        ddV ddW j
theorem tlu
    {L N j:ℕ} {Kb Ko:ℝ} (hL:3 ≤ L) :
    0 ≤ deB L N Kb Ko j := by
  unfold deB
  split_ifs with hj
  · rcases hj with ⟨_hdom,_hnear,heH,_hbulk⟩
    exact mul_nonneg
      (mul_nonneg
        (tiO hL
          (by simpa [ddG] using
            Nat.one_le_pow j 2 (by norm_num))
          tjv
          tjw)
        (by unfold deu; positivity))
      (tlq hL heH)
  · norm_num
theorem tlv
    {L N j:ℕ} {Kb Ko:ℝ} (hL:3 ≤ L) :
    0 ≤ deD L N Kb Ko j := by
  unfold deD
  split_ifs with heH
  · exact mul_nonneg
      (mul_nonneg
        (tiO hL
          (by simpa [ddG] using
            Nat.one_le_pow j 2 (by norm_num))
          tjv
          tjw)
        (by unfold dev; positivity))
      (tlq hL heH)
  · norm_num
theorem tlw
    {L N j:ℕ} {Kb Ko:ℝ} (hL:3 ≤ L) :
    ddS
        L N dbu Kb dbw Ko
          ddV ddW j ≤
      deB L N Kb Ko j +
        deD L N Kb Ko j +
        deH L N Kb Ko j := by
  have hcw :=
    tlu
      (L:=L) (N:=N) (j:=j) (Kb:=Kb) (Ko:=Ko) hL
  have hdQ :=
    tlv
      (L:=L) (N:=N) (j:=j) (Kb:=Kb) (Ko:=Ko) hL
  by_cases hmF :
      deF j ∧
        32 * ddD j ≤ j ∧
        L ≤ 16 * ddG j ∧
        ddJ L N j
  · rcases hmF with
      ⟨hdX,hdu,hih,heH⟩
    have hiy:¬16 * ddG j < L := by omega
    have hcm :
        ddB L (ddF j)
            (ddG j) (ddD j)
            ddV ddW ≤
          deu L
              ddV ddW j +
            dev j :=
      tkX
        hdX.1 hdX.2
    have hkg :
        0 ≤ dds L (ddG j)
          dbu Kb dbw Ko
          ddV ddW :=
      tiO hL
        (by simpa [ddG] using
          Nat.one_le_pow j 2 (by norm_num))
        tjv tjw
    have hlM :
        0 ≤ ddv L N (ddG j)
          ddV ddW :=
      tlq hL heH
    have hlI :
        ddS
            L N dbu Kb dbw Ko
              ddV ddW j ≤
          dds L (ddG j)
              dbu Kb dbw Ko
              ddV ddW *
            deu L
              ddV ddW j *
            ddv L N (ddG j)
              ddV ddW +
          dds L (ddG j)
              dbu Kb dbw Ko
              ddV ddW *
            dev j *
            ddv L N (ddG j)
              ddV ddW := by
      rw [ddS,if_neg hiy,
        ddR,if_pos heH]
      unfold ddN
      calc
        _ ≤
          dds L (ddG j)
              dbu Kb dbw Ko
              ddV ddW *
            (deu L
                ddV ddW j +
              dev j) *
            ddv L N (ddG j)
              ddV ddW :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcm hkg) hlM
        _ = _ := by ring
    by_cases hcv :
        ddG j ≤
          N / (ddG j * ddG j)
    · unfold deB
        deD
        deH
      rw [if_pos ⟨hdu,hih,heH,hcv⟩,
        if_pos heH,if_pos
          ⟨hdX,hdu,hih,heH⟩,if_pos hcv]
      linarith
    · unfold deB
        deD
        deH
      rw [if_neg (by
          intro h
          exact hcv h.2.2.2),
        if_pos heH,if_pos
          ⟨hdX,hdu,hih,heH⟩,if_neg hcv]
      linarith
  · unfold deH
    rw [if_neg hmF]
    linarith
theorem tlx
    {L N M:ℕ} {Kb Ko:ℝ} (hL:3 ≤ L) :
    (∑ j ∈ range M,
      ddS
        L N dbu Kb dbw Ko
          ddV ddW j) ≤
      (∑ j ∈ range M,
        deB L N Kb Ko j) +
      (∑ j ∈ range M,
        deD L N Kb Ko j) +
      ∑ j ∈ range M,
        deH L N Kb Ko j := by
  calc
    _ ≤ ∑ j ∈ range M,
        (deB L N Kb Ko j +
          deD L N Kb Ko j +
          deH L N Kb Ko j) := by
      apply sum_le_sum
      intro j hj
      exact tlw hL
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib]
theorem tly
    (J:ℕ) (Kb:ℝ) :
    ∀ᶠ L:ℕ in atTop,∀ N:ℕ,
      (∑ j ∈ range J,
        deH
          L N Kb (ddY L) j) = 0 := by
  filter_upwards
    [eventually_gt_atTop (16 * ddG J)] with L hep
  intro N
  apply sum_eq_zero
  intro j hj
  have hjJ:j ≤ J :=
    Nat.le_of_lt (mem_range.mp hj)
  have hmz :
      16 * ddG j < L :=
    (Nat.mul_le_mul_left 16 (tkB hjJ)).trans_lt hep
  have hih:¬L ≤ 16 * ddG j := by omega
  unfold deH
  rw [if_neg (by
      intro h
      exact hih h.2.2.1)]
  rw [ddS,if_pos hmz]
end
end E7.An

-- PowerConvolution
namespace E7.An
open Filter Finset Real Set Topology
open scoped BigOperators
noncomputable section
def deI (r:ℝ):ℝ:=(r + 1)⁻¹
theorem tlz
    {r:ℝ} (hlk:-1 < r) (hlq:r ≤ 0) (n:ℕ) :
    (∑ j ∈ range (n + 1),((j + 1:ℕ):ℝ) ^ r) ≤
      deI r * (((n + 1:ℕ):ℝ) ^ (r + 1)) := by
  have hll:0 < r + 1 := by linarith
  have hlm:r + 1 ≤ 1 := by linarith
  have hbF :
      AntitoneOn (fun x:ℝ ↦ x ^ r)
        (Icc 1 (1 + (n:ℝ))) := by
    exact
      (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hlq).mono
        (by
          intro x hx
          exact lt_of_lt_of_le zero_lt_one hx.1)
  have hfh :=
    AntitoneOn.sum_le_integral
      (x₀:=(1:ℝ)) (a:=n) (f:=fun x:ℝ ↦ x ^ r) hbF
  have hfi :
      (∑ j ∈ range n,(((j + 2:ℕ):ℝ) ^ r)) ≤
        ((((n + 1:ℕ):ℝ) ^ (r + 1) - 1) / (r + 1)) := by
    rw [integral_rpow (Or.inl hlk)] at hfh
    convert hfh using 1 <;>
      norm_num [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm]
  have hbR:1 ≤ (((n + 1:ℕ):ℝ) ^ (r + 1)) := by
    have h :=
      Real.rpow_le_rpow (x:=(1:ℝ)) (y:=((n + 1:ℕ):ℝ))
        (z:=r + 1) (by norm_num)
        (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)) hll.le
    simpa only [Real.one_rpow] using h
  rw [sum_range_succ']
  change
    (∑ j ∈ range n,(((j + 2:ℕ):ℝ) ^ r)) +
        (((1:ℕ):ℝ) ^ r) ≤ _
  simp only [Nat.cast_one,Real.one_rpow]
  unfold deI
  rw [inv_mul_eq_div]
  calc
    ∑ j ∈ range n,((j + 2:ℕ):ℝ) ^ r + 1
        ≤ 1 + ((((n + 1:ℕ):ℝ) ^ (r + 1) - 1) / (r + 1)) :=
          by linarith
    _ ≤ (((n + 1:ℕ):ℝ) ^ (r + 1)) / (r + 1) := by
      have hds :
          ((((n + 1:ℕ):ℝ) ^ (r + 1) - 1) / (r + 1)) ≤
            ((((n + 1:ℕ):ℝ) ^ (r + 1) - (r + 1)) / (r + 1)) := by
        exact (div_le_div_iff_of_pos_right hll).2 (by linarith)
      calc
        1 + ((((n + 1:ℕ):ℝ) ^ (r + 1) - 1) / (r + 1))
            ≤ 1 + ((((n + 1:ℕ):ℝ) ^ (r + 1) - (r + 1)) / (r + 1)) :=
              by linarith
        _ = (((n + 1:ℕ):ℝ) ^ (r + 1)) / (r + 1) := by
          field_simp
          ring
end
end E7.An

-- PowerTail
namespace E7.An
open Finset Real Set
noncomputable section
def deJ (r:ℝ):ℝ:=(-(r + 1))⁻¹
theorem tlA
    {r:ℝ} (hr:r < -1) :
    0 < deJ r := by
  unfold deJ
  exact inv_pos.mpr (by linarith)
theorem tlB
    {r:ℝ} (hr:r < -1)
    {J M:ℕ} (hJ:1 ≤ J) :
    (∑ j ∈ Ico J M,(((j + 1:ℕ):ℝ) ^ r)) ≤
      deJ r * (J:ℝ) ^ (r + 1) := by
  let f:ℝ → ℝ:=fun x ↦ x ^ r
  have hr0:r ≤ 0 := by linarith
  have haC:(0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hbF :
      AntitoneOn f (Icc (J:ℝ) (M:ℝ)) := by
    exact
      (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hr0).mono
        (by
          intro x hx
          exact haC.trans_le hx.1)
  have hfh :=
    hbF.sum_Ico_le_integral
      (integrableOn_Ioi_rpow_of_lt hr haC)
      (by
        intro x hx
        exact Real.rpow_nonneg
          (haC.le.trans (mem_Ioi.mp hx).le) _)
  rw [integral_Ioi_rpow_of_lt hr haC] at hfh
  calc
    (∑ j ∈ Ico J M,(((j + 1:ℕ):ℝ) ^ r))
        ≤ -(J:ℝ) ^ (r + 1) / (r + 1) := by
          simpa [f] using hfh
    _ = deJ r * (J:ℝ) ^ (r + 1) := by
      unfold deJ
      have hne:r + 1 ≠ 0 := by linarith
      field_simp
end
end E7.An

-- MixedMainSummation
namespace E7.An
open Filter Finset Real
open scoped BigOperators
noncomputable section
def deK:ℝ:=1 / 10000
theorem tlC :
    0 < deK := by
  norm_num [deK]
theorem tlD :
    deh + deK < -1 := by
  unfold deh deK
    dbu dbw
    ddV ddW
  norm_num at ⊢
  nlinarith [E7.tdX,E7.tdW]
theorem tlE :
    ddX * log ddW +
        deK < 1 := by
  unfold ddX ddW deK
  norm_num at ⊢
  nlinarith [E7.tdW]
def deL (L:ℕ):ℕ:=Nat.log 2 L - 4
theorem tlF
    {L j:ℕ} (hih:L ≤ 16 * ddG j) :
    deL L ≤ j := by
  have hgn :=
    Nat.log_mono_right (b:=2) hih
  have hjP :
      16 * ddG j = 2 ^ (j + 4) := by
    simp [ddG,pow_add,mul_comm]
  rw [hjP,Nat.log_pow (by norm_num:1 < 2)] at hgn
  unfold deL
  omega
theorem tlG (H:ℕ) :
    ∀ᶠ L:ℕ in atTop,H ≤ deL L := by
  filter_upwards [eventually_ge_atTop (2 ^ (H + 4))] with L hL
  have hgn :
      H + 4 ≤ Nat.log 2 L := by
    simpa [Nat.log_pow (by norm_num:1 < 2)] using
      (Nat.log_mono_right (b:=2) hL)
  unfold deL
  omega
theorem tlH
    {L:ℕ} (hL:3 ≤ L)
    (hil:9 ≤ Nat.log 2 L) :
    log (L:ℝ) / (2 * log 2) ≤
      (deL L:ℝ) := by
  let n:ℕ:=Nat.log 2 L
  have hgr:0 < log (2:ℝ):=log_pos (by norm_num)
  have hjW :
      L < 2 ^ (n + 1) := by
    dsimp [n]
    exact Nat.lt_pow_succ_log_self (by norm_num) L
  have hjY :
      (L:ℝ) < ((2 ^ (n + 1):ℕ):ℝ) := by
    exact_mod_cast hjW
  have hgz :
      log (L:ℝ) <
        log (((2 ^ (n + 1):ℕ):ℝ)) :=
    Real.strictMonoOn_log
      (by
        simpa only [Set.mem_Ioi] using
          (show (0:ℝ) < (L:ℝ) by positivity))
      (by
        simpa only [Set.mem_Ioi] using
          (show (0:ℝ) < ((2 ^ (n + 1):ℕ):ℝ) by
            positivity))
      hjY
  have hgG :
      log (((2 ^ (n + 1):ℕ):ℝ)) =
        ((n + 1:ℕ):ℝ) * log 2 := by
    norm_cast at hgz ⊢
    simp [Real.log_pow]
  rw [hgG] at hgz
  have him:9 ≤ n := by simpa [n] using hil
  have hio:(9:ℝ) ≤ (n:ℝ) := by
    exact_mod_cast him
  have hnk :
      ((n - 4:ℕ):ℝ) = (n:ℝ) - 4 := by
    rw [Nat.cast_sub (by omega:4 ≤ n)]
    norm_num
  change log (L:ℝ) / (2 * log 2) ≤ ((n - 4:ℕ):ℝ)
  rw [hnk]
  apply (div_le_iff₀ (mul_pos (by norm_num) hgr)).2
  push_cast at hgz
  nlinarith
theorem tlI :
    ∀ᶠ j:ℕ in atTop,
      (((j + 1:ℕ):ℝ) ^ deh) *
          log (((j + 1:ℕ):ℝ)) ^ (4:ℝ) ≤
        (((j + 1:ℕ):ℝ) ^
          (deh + deK)) := by
  filter_upwards
    [tkz
      (4:ℝ) tlC] with j hj
  have hx:(0:ℝ) < ((j + 1:ℕ):ℝ) := by positivity
  calc
    (((j + 1:ℕ):ℝ) ^ deh) *
          log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)
        ≤
      (((j + 1:ℕ):ℝ) ^ deh) *
        (((j + 1:ℕ):ℝ) ^ deK) :=
      mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hx.le _)
    _ = (((j + 1:ℕ):ℝ) ^
          (deh + deK)) := by
      rw [← Real.rpow_add hx]
def deM:ℝ :=
  deA *
    deJ
      (deh + deK) *
    (1 / (2 * log 2)) ^
      (deh + deK + 1)
theorem tlJ :
    0 < deM := by
  unfold deM
  exact mul_pos
    (mul_pos tlh
      (tlA
        tlD))
    (Real.rpow_pos_of_pos
      (by positivity [log_pos (by norm_num:(1:ℝ) < 2)]) _)
theorem tlK
    (Kb:ℝ) :
    ∀ᶠ L:ℕ in atTop,∀ N M:ℕ,
      (∑ j ∈ range M,
        deB
          L N Kb (ddY L) j) ≤
        dex Kb *
          ddW ^ ddY L * (N:ℝ) *
          deM *
          log (L:ℝ) ^ (-2 + deK) := by
  rcases eventually_atTop.1
      tlI with ⟨H,hH⟩
  filter_upwards
    [eventually_ge_atTop 3,
      tlG (max H 1),
      eventually_ge_atTop (2 ^ 9)] with L hL hmZ haE
  intro N M
  have hgF :
      9 ≤ Nat.log 2 L := by
    have h :=
      Nat.log_mono_right (b:=2) haE
    rw [Nat.log_pow (by norm_num:1 < 2)] at h
    exact h
  have hnb:H ≤ deL L :=
    (le_max_left H 1).trans hmZ
  have hna:1 ≤ deL L :=
    (le_max_right H 1).trans hmZ
  let C:ℝ :=
    dex Kb *
      ddW ^ ddY L * (N:ℝ) *
      log (L:ℝ) ^ deq
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hC0:0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (tlb Kb).le
          (Real.rpow_nonneg
            (by linarith [tjw]) _))
        (Nat.cast_nonneg N))
      (Real.rpow_nonneg hgz.le _)
  have hjK :
      ∀ j:ℕ,
        deB
            L N Kb (ddY L) j ≤
          if L ≤ 16 * ddG j then
            C * deA *
              ((((j + 1:ℕ):ℝ) ^
                  deh) *
                log (((j + 1:ℕ):ℝ)) ^ (4:ℝ))
          else 0 := by
    intro j
    by_cases hih:L ≤ 16 * ddG j
    · rw [if_pos hih]
      unfold deB
      split_ifs with hj
      · rcases hj with ⟨hdu,_hnear,heH,hcv⟩
        simpa [C,mul_assoc] using
          (tli
            (Kb:=Kb) (Ko:=ddY L)
            hL hdu hih heH hcv)
      · exact mul_nonneg
          (mul_nonneg hC0 tlh.le)
          (mul_nonneg
            (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))
    · rw [if_neg hih]
      unfold deB
      rw [if_neg (by
        intro hj
        exact hih hj.2.1)]
  have hkx :
      (∑ j ∈ range M,
          if L ≤ 16 * ddG j then
            (((j + 1:ℕ):ℝ) ^ deh) *
              log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)
          else 0) ≤
        ∑ j ∈ Ico (deL L) M,
          (((j + 1:ℕ):ℝ) ^
            (deh + deK)) := by
    calc
      _ =
          ∑ j ∈ (range M).filter
              (fun j ↦ L ≤ 16 * ddG j),
            (((j + 1:ℕ):ℝ) ^ deh) *
              log (((j + 1:ℕ):ℝ)) ^ (4:ℝ) := by
          rw [sum_filter]
      _ ≤
          ∑ j ∈ (range M).filter
              (fun j ↦ L ≤ 16 * ddG j),
            (((j + 1:ℕ):ℝ) ^
              (deh + deK)) := by
          apply sum_le_sum
          intro j hj
          exact hH j
            (hnb.trans
              (tlF
                (mem_filter.mp hj).2))
      _ ≤
          ∑ j ∈ Ico (deL L) M,
            (((j + 1:ℕ):ℝ) ^
              (deh + deK)) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro j hj
            rw [mem_filter] at hj
            exact mem_Ico.mpr
              ⟨tlF hj.2,
                mem_range.mp hj.1⟩
          · intro j hfy hfC
            exact Real.rpow_nonneg (by positivity) _
  have hnP :=
    tlB
      tlD hna
      (M:=M)
  have hgK :=
    tlH hL hgF
  have hei :
      deh +
          deK + 1 < 0 := by
    linarith [tlD]
  have hgH :
      0 < log (L:ℝ) / (2 * log 2) := by
    positivity [log_pos (by norm_num:(1:ℝ) < 2)]
  have hfm :
      0 < (1 / (2 * log 2):ℝ) := by
    positivity [log_pos (by norm_num:(1:ℝ) < 2)]
  have hng :
      (deL L:ℝ) ^
          (deh +
            deK + 1) ≤
        (1 / (2 * log 2)) ^
            (deh +
              deK + 1) *
          log (L:ℝ) ^
            (deh +
              deK + 1) := by
    have hbF :=
      Real.rpow_le_rpow_of_nonpos
        hgH hgK hei.le
    calc
      (deL L:ℝ) ^
            (deh +
              deK + 1)
          ≤
        (log (L:ℝ) / (2 * log 2)) ^
            (deh +
              deK + 1):=hbF
      _ =
        (1 / (2 * log 2)) ^
            (deh +
              deK + 1) *
          log (L:ℝ) ^
            (deh +
              deK + 1) := by
        rw [show log (L:ℝ) / (2 * log 2) =
            (1 / (2 * log 2)) * log (L:ℝ) by ring,
          Real.mul_rpow hfm.le hgz.le]
  have hiK :
      deq +
          (deh +
            deK + 1) =
        -2 + deK := by
    calc
      deq +
            (deh +
              deK + 1) =
          (deq +
            (dep +
              deo + 1)) +
            deK := by
              rw [← tkN]
              ring
      _ = -2 + deK := by
        rw [tkQ]
  calc
    (∑ j ∈ range M,
        deB
          L N Kb (ddY L) j)
        ≤
      ∑ j ∈ range M,
        if L ≤ 16 * ddG j then
          C * deA *
            ((((j + 1:ℕ):ℝ) ^
                deh) *
              log (((j + 1:ℕ):ℝ)) ^ (4:ℝ))
        else 0 := by
          apply sum_le_sum
          intro j hj
          exact hjK j
    _ =
      (C * deA) *
        (∑ j ∈ range M,
          if L ≤ 16 * ddG j then
            (((j + 1:ℕ):ℝ) ^ deh) *
              log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)
          else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        split_ifs <;> ring
    _ ≤
      (C * deA) *
        (∑ j ∈ Ico (deL L) M,
          (((j + 1:ℕ):ℝ) ^
            (deh + deK))) :=
      mul_le_mul_of_nonneg_left hkx
        (mul_nonneg hC0 tlh.le)
    _ ≤
      (C * deA) *
        (deJ
            (deh + deK) *
          (deL L:ℝ) ^
            (deh +
              deK + 1)) :=
      mul_le_mul_of_nonneg_left hnP
        (mul_nonneg hC0 tlh.le)
    _ ≤
      (C * deA) *
        (deJ
            (deh + deK) *
          ((1 / (2 * log 2)) ^
              (deh +
                deK + 1) *
            log (L:ℝ) ^
              (deh +
                deK + 1))) := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg hC0 tlh.le)
      exact mul_le_mul_of_nonneg_left hng
        (tlA
          tlD).le
    _ =
      dex Kb *
          ddW ^ ddY L * (N:ℝ) *
          deM *
          log (L:ℝ) ^ (-2 + deK) := by
      unfold C deM
      have hgy :
          log (L:ℝ) ^ deq *
              log (L:ℝ) ^
                (deh +
                  deK + 1) =
            log (L:ℝ) ^ (-2 + deK) := by
        rw [← Real.rpow_add hgz,hiK]
      rw [show
        dex Kb *
              ddW ^ ddY L * (N:ℝ) *
              log (L:ℝ) ^ deq *
              deA *
              (deJ
                  (deh +
                    deK) *
                ((1 / (2 * log 2)) ^
                    (deh +
                      deK + 1) *
                  log (L:ℝ) ^
                    (deh +
                      deK + 1))) =
            (dex Kb *
              ddW ^ ddY L * (N:ℝ) *
              deA *
              deJ
                (deh +
                  deK) *
              (1 / (2 * log 2)) ^
                (deh +
                  deK + 1)) *
              (log (L:ℝ) ^ deq *
                log (L:ℝ) ^
                  (deh +
                    deK + 1)) by ring,
        hgy]
      ring
theorem tlL :
    ddX * log ddW <
      den := by
  have hqb :
      log (2:ℝ) < log ddV :=
    Real.strictMonoOn_log
      (by norm_num)
      (by
        simpa only [Set.mem_Ioi] using
          (show (0:ℝ) < ddV by
            linarith [tjv]))
      (by norm_num [ddV])
  norm_num [ddV] at hqb
  change
    (3.3912:ℝ) * log (1.34288:ℝ) <
      (1.000001:ℝ) * log (2.48933:ℝ) +
        (1.16312:ℝ) * log (1.34288:ℝ)
  norm_num at ⊢
  nlinarith [Real.log_two_gt_d9,E7.tdW]
theorem tlM
    {L N J:ℕ} {Kb:ℝ}
    (hep:ddG J < L) :
    (∑ j ∈ range J,
      deD
        L N Kb (ddY L) j) = 0 := by
  apply sum_eq_zero
  intro j hj
  unfold deD
  rw [if_neg]
  intro heH
  have hjJ:j ≤ J:=Nat.le_of_lt (mem_range.mp hj)
  have hmz:ddG j ≤ ddG J :=
    tkB hjJ
  exact (Nat.not_le_of_gt (hmz.trans_lt hep)) heH.2.1
end
end E7.An

-- DyadicTerminalArithmetic
namespace E7.An
open Finset Real
noncomputable section
def deN (Q j:ℕ):ℕ :=
  Nat.log 2 Q - 2 * j
theorem tlN (j:ℕ) :
    ddG j ^ 2 = 2 ^ (2 * j) := by
  unfold ddG
  rw [← pow_mul]
  congr 1
  omega
theorem tlO
    {Q j:ℕ}
    (hY:2 ≤ Q / ddG j ^ 2) :
    2 * j < Nat.log 2 Q := by
  have hbk:0 < ddG j ^ 2 := by
    exact pow_pos (Nat.pow_pos (by norm_num)) _
  have hjX :
      2 * ddG j ^ 2 ≤ Q :=
    (Nat.le_div_iff_mul_le hbk).mp hY
  have hjP :
      2 ^ (2 * j + 1) ≤ Q := by
    calc
      2 ^ (2 * j + 1) = 2 * 2 ^ (2 * j) := by
        rw [pow_add]
        norm_num
        ring
      _ = 2 * ddG j ^ 2 := by
        rw [tlN]
      _ ≤ Q:=hjX
  exact lt_of_lt_of_le
    (show 2 * j < 2 * j + 1 by omega)
    (Nat.le_log_of_pow_le (by norm_num) hjP)
theorem tlP
    {Q j:ℕ}
    (hY:2 ≤ Q / ddG j ^ 2) :
    0 < deN Q j := by
  have ht :=
    tlO hY
  unfold deN
  omega
theorem tlQ
    {Q j:ℕ}
    (hY:2 ≤ Q / ddG j ^ 2) :
    2 ^ deN Q j ≤
      Q / ddG j ^ 2 := by
  let n:=Nat.log 2 Q
  have hjn:2 * j ≤ n := by
    dsimp [n]
    exact (tlO hY).le
  have hQ0:Q ≠ 0 := by
    have hbk:0 < ddG j ^ 2 := by
      exact pow_pos (Nat.pow_pos (by norm_num)) _
    have:=(Nat.le_div_iff_mul_le hbk).mp hY
    omega
  have hjX:2 ^ n ≤ Q := by
    dsimp [n]
    exact Nat.pow_log_le_self 2 hQ0
  have hdo:0 < ddG j ^ 2 := by
    exact pow_pos (Nat.pow_pos (by norm_num)) _
  apply (Nat.le_div_iff_mul_le hdo).2
  rw [deN,tlN,
    Nat.pow_sub_mul_pow 2 hjn]
  exact hjX
theorem tlR
    {Q j:ℕ}
    (hY:2 ≤ Q / ddG j ^ 2) :
    (deN Q j:ℝ) * log 2 ≤
      log (Q / ddG j ^ 2:ℕ) := by
  have hfN:=tlP hY
  have hjP :=
    tlQ hY
  have hfW:(0:ℝ) < (2 ^ deN Q j:ℕ) := by
    positivity
  have hlO :
      0 < Q / ddG j ^ 2 := by omega
  have hgn :=
    Real.strictMonoOn_log.monotoneOn
      (by
        simpa only [Set.mem_Ioi] using hfW)
      (by
        simpa only [Set.mem_Ioi] using
          (show (0:ℝ) <
              (Q / ddG j ^ 2:ℕ) by
                exact_mod_cast hlO))
      (by exact_mod_cast hjP)
  simpa [Real.log_pow] using hgn
theorem tlS
    {Q j:ℕ}
    (hbr:1 ≤ Q / ddG j ^ 2)
    (hok:Q / ddG j ^ 2 < ddG j) :
    Nat.log 2 Q < 3 * j := by
  let X:=ddG j
  let Y:=Q / X ^ 2
  have hbk:0 < X ^ 2 := by
    dsimp [X]
    exact pow_pos (Nat.pow_pos (by norm_num)) _
  have hds :
      Q < X ^ 2 * (Y + 1) := by
    dsimp [Y]
    exact Nat.lt_mul_div_succ Q hbk
  have hnn:Y + 1 ≤ X := by
    dsimp [Y,X] at hok ⊢
    omega
  have hde:Q < X ^ 3 := by
    calc
      Q < X ^ 2 * (Y + 1):=hds
      _ ≤ X ^ 2 * X :=
        Nat.mul_le_mul_left _ hnn
      _ = X ^ 3 := by ring
  have hjP:Q < 2 ^ (3 * j) := by
    have hjQ:Q < 2 ^ (j * 3) := by
      simpa [X,ddG,← pow_mul] using hde
    simpa [mul_comm] using hjQ
  have hQ0:Q ≠ 0 := by
    intro hQ
    subst Q
    simp at hbr
  exact Nat.log_lt_of_lt_pow hQ0 hjP
theorem tlT
    {Q:ℕ} {s:Finset ℕ}
    (hs:∀ j ∈ s,2 * j ≤ Nat.log 2 Q) :
    Set.InjOn (deN Q) s := by
  intro i hi j hj hij
  unfold deN at hij
  have hi':=hs i hi
  have hj':=hs j hj
  omega
theorem tlU
    {Q j:ℕ} (hj:2 * j ≤ Nat.log 2 Q) :
    deN Q j ∈ range (Nat.log 2 Q + 1) := by
  rw [mem_range]
  unfold deN
  omega
theorem tlV
    {Q:ℕ} {s:Finset ℕ} {q:ℝ}
    (hs:∀ j ∈ s,2 * j ≤ Nat.log 2 Q)
    (hkH:-1 < q) (hkM:q ≤ 0) :
    (∑ j ∈ s,
      (((deN Q j + 1:ℕ):ℝ) ^ q)) ≤
      deI q *
        (((Nat.log 2 Q + 1:ℕ):ℝ) ^ (q + 1)) := by
  let g:ℕ → ℕ:=deN Q
  let f:ℕ → ℝ:=fun k ↦ (((k + 1:ℕ):ℝ) ^ q)
  have hff:Set.InjOn g s :=
    tlT hs
  have hnm:image g s ⊆ range (Nat.log 2 Q + 1) := by
    intro k hk
    rw [mem_image] at hk
    rcases hk with ⟨j,hj,rfl⟩
    exact tlU (hs j hj)
  have hfc :
      (∑ k ∈ image g s,f k) =
        ∑ j ∈ s,f (g j) :=
    sum_image hff
  calc
    (∑ j ∈ s,
        (((deN Q j + 1:ℕ):ℝ) ^ q)) =
        ∑ k ∈ image g s,f k := by
      rw [hfc]
    _ ≤ ∑ k ∈ range (Nat.log 2 Q + 1),f k := by
      refine sum_le_sum_of_subset_of_nonneg hnm ?_
      intro k hk hiv
      dsimp [f]
      exact Real.rpow_nonneg (by positivity) _
    _ ≤ deI q *
          (((Nat.log 2 Q + 1:ℕ):ℝ) ^ (q + 1)) := by
      simpa [f] using
        (tlz
          hkH hkM (Nat.log 2 Q))
end
end E7.An

-- MixedTerminalSummation
namespace E7.An
open Filter Finset Real Topology
open scoped BigOperators
noncomputable section
def deO
    (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ :=
  if 32 * ddD j ≤ j ∧
      L ≤ 16 * ddG j ∧
      ddJ L N j ∧
      N / (ddG j * ddG j) < ddG j then
    dds L (ddG j)
        dbu Kb dbw Ko
        ddV ddW *
      deu L
        ddV ddW j *
      ddv L N (ddG j)
        ddV ddW
  else 0
theorem tlW
    {L N j:ℕ} {Kb Ko:ℝ} (hL:3 ≤ L) :
    0 ≤ deO L N Kb Ko j := by
  unfold deO
  split_ifs with hj
  · exact mul_nonneg
      (mul_nonneg
        (tiO hL
          (by
            simpa [ddG] using
              Nat.one_le_pow j 2 (by norm_num))
          tjv tjw)
        (by
          unfold deu
          positivity))
      (tlq hL hj.2.2.1)
  · norm_num
def deP:ℝ :=
  (2 / log (2:ℝ)) ^ (-dep)
theorem tlX :
    0 < deP := by
  unfold deP
  positivity [Real.log_pos (by norm_num:(1:ℝ) < 2)]
theorem tlY
    {j:ℕ} (hj:1 ≤ j) :
    log (ddG j:ℝ) ^ dep ≤
      deP *
        (((j + 1:ℕ):ℝ) ^ dep) := by
  have hgr:0 < log (2:ℝ):=Real.log_pos (by norm_num)
  have hgO:0 < log (ddG j:ℝ) := by
    rw [tkq]
    positivity
  have hH:(1:ℝ) ≤ 2 / log (2:ℝ) := by
    apply (le_div_iff₀ hgr).2
    linarith [Real.log_two_lt_d9]
  have hlv :
      (((j + 1:ℕ):ℝ)) / log (ddG j:ℝ) ≤
        2 / log (2:ℝ) := by
    rw [div_le_div_iff₀ hgO hgr,tkq]
    push_cast
    have hjr:(1:ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have hlE :=
    tkv
      (by positivity:(0:ℝ) < ((j + 1:ℕ):ℝ))
      hgO hH
      (by
        linarith [tkO] :
          0 ≤ -dep)
      hlv
  unfold deP
  simpa using hlE
def deQ:ℝ :=
  (1 / 2:ℝ) ^ deo *
    log (2:ℝ) ^ deo
theorem tlZ :
    0 < deQ := by
  unfold deQ
  exact mul_pos
    (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos
      (Real.log_pos (by norm_num:(1:ℝ) < 2)) _)
theorem tma
    {Q j:ℕ}
    (hY:2 ≤ Q / ddG j ^ 2) :
    log (Q / ddG j ^ 2:ℕ) ^
          deo ≤
      deQ *
        (((deN Q j + 1:ℕ):ℝ) ^
          deo) := by
  let k:ℕ:=deN Q j
  have hk:1 ≤ k := by
    dsimp [k]
    exact tlP hY
  have hgr:0 < log (2:ℝ):=Real.log_pos (by norm_num)
  have hfN:(0:ℝ) < (k:ℝ) := by exact_mod_cast hk
  have hlU :
      (k:ℝ) * log 2 ≤ log (Q / ddG j ^ 2:ℕ) := by
    simpa [k] using tlR hY
  have hbF :
      log (Q / ddG j ^ 2:ℕ) ^
          deo ≤
        ((k:ℝ) * log 2) ^ deo :=
    Real.rpow_le_rpow_of_nonpos
      (mul_pos hfN hgr) hlU
      tkL.le
  have hfM :
      (((k + 1:ℕ):ℝ) / 2) ≤ (k:ℝ) := by
    apply (div_le_iff₀ (by norm_num:(0:ℝ) < 2)).2
    exact_mod_cast (show k + 1 ≤ k * 2 by omega)
  have hfO :
      (k:ℝ) ^ deo ≤
        (((k + 1:ℕ):ℝ) / 2) ^
          deo :=
    Real.rpow_le_rpow_of_nonpos
      (by positivity) hfM tkL.le
  calc
    log (Q / ddG j ^ 2:ℕ) ^
          deo
        ≤ ((k:ℝ) * log 2) ^
            deo:=hbF
    _ =
        log 2 ^ deo *
          (k:ℝ) ^ deo := by
      rw [Real.mul_rpow hfN.le hgr.le]
      ring
    _ ≤
        log 2 ^ deo *
          ((((k + 1:ℕ):ℝ) / 2) ^
            deo) :=
      mul_le_mul_of_nonneg_left hfO
        (Real.rpow_nonneg hgr.le _)
    _ =
        deQ *
          (((k + 1:ℕ):ℝ) ^
            deo) := by
      unfold deQ
      rw [show (((k + 1:ℕ):ℝ) / 2) =
          (1 / 2:ℝ) * (((k + 1:ℕ):ℝ)) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
      ring
def deR:ℝ :=
  deP *
    deQ *
    dey
theorem tmb :
    0 < deR := by
  unfold deR
  positivity [tlX,
    tlZ,
    tld]
theorem tmc
    {L N j:ℕ} {Kb Ko:ℝ} (hL:3 ≤ L) :
    deO L N Kb Ko j ≤
      dex Kb *
        ddW ^ Ko * (N:ℝ) *
        log (L:ℝ) ^ deq *
        deR *
        ((((j + 1:ℕ):ℝ) ^ dep) *
          (((deN N j + 1:ℕ):ℝ) ^
            deo) *
          log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) := by
  unfold deO
  split_ifs with hj
  · rcases hj with ⟨hdu,hih,heH,hok⟩
    have hbR :=
      tlc
        (Kb:=Kb) (Ko:=Ko) hL hdu hih heH
    have hj1:1 ≤ j := by
      have hz:=heH.1
      by_contra hj0
      have:j = 0:=Nat.eq_zero_of_not_pos hj0
      subst j
      simp [ddF,ddE,ddD,
        ddC] at hz
    have hY2 :
        2 ≤ N / ddG j ^ 2 := by
      have:=heH.2.2.2
      simpa [pow_two] using (show
        2 ≤ N / (ddG j * ddG j) by omega)
    have hbm :
        2 ≤ N / (ddG j * ddG j) := by
      simpa [pow_two] using hY2
    have hhI :
        min (ddG j)
            (N / (ddG j * ddG j)) =
          N / (ddG j * ddG j) :=
      min_eq_right hok.le
    have hdy:=tlY hj1
    have hlR :=
      tma
        (Q:=N) (j:=j) hY2
    have hhj:=tle hj1
    have hcK :
        0 ≤ dex Kb *
            ddW ^ Ko * (N:ℝ) *
            log (L:ℝ) ^ deq := by
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (tlb Kb).le
            (Real.rpow_nonneg
              (by linarith [tjw]) _))
          (Nat.cast_nonneg N))
        (Real.rpow_nonneg
          (log_pos (by exact_mod_cast (show 1 < L by omega))).le _)
    rw [hhI] at hbR
    have hlS :
        log (N / (ddG j * ddG j):ℕ) ^
              deo ≤
          deQ *
            (((deN N j + 1:ℕ):ℝ) ^
              deo) := by
      simpa [pow_two] using hlR
    have hkx :
        log (ddG j:ℝ) ^ dep *
            log (N / (ddG j * ddG j):ℕ) ^
              deo *
            deg j ^ (2:ℝ) ≤
          deR *
            ((((j + 1:ℕ):ℝ) ^
                dep) *
              (((deN N j + 1:ℕ):ℝ) ^
                deo) *
              log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) := by
      calc
        _ ≤
            (deP *
                (((j + 1:ℕ):ℝ) ^
                  dep)) *
              (deQ *
                (((deN N j + 1:ℕ):ℝ) ^
                  deo)) *
              (dey *
                log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) := by
          have hgR :
              0 < log
                  (N / (ddG j * ddG j):ℕ) :=
            log_pos (by
              exact_mod_cast
                (show 1 < N /
                    (ddG j * ddG j) by
                  exact lt_of_lt_of_le (by norm_num) hbm))
          have hAB :=
            mul_le_mul hdy hlS
              (Real.rpow_nonneg hgR.le _)
              (mul_nonneg
                tlX.le
                (Real.rpow_nonneg (by positivity) _))
          exact mul_le_mul hAB hhj
            (Real.rpow_nonneg
              (zero_le_one.trans (tkw j)) _)
            (mul_nonneg
              (mul_nonneg
                tlX.le
                (Real.rpow_nonneg (by positivity) _))
              (mul_nonneg
                tlZ.le
                (Real.rpow_nonneg (by positivity) _)))
      _ = _ := by
        unfold deR
        ring
    exact hbR.trans
      (by
        calc
          _ =
              (dex Kb *
                  ddW ^ Ko * (N:ℝ) *
                  log (L:ℝ) ^ deq) *
                (log (ddG j:ℝ) ^
                    dep *
                  log (N /
                    (ddG j * ddG j):ℕ) ^
                      deo *
                  deg j ^ (2:ℝ)) := by ring
          _ ≤
              (dex Kb *
                  ddW ^ Ko * (N:ℝ) *
                  log (L:ℝ) ^ deq) *
                (deR *
                  ((((j + 1:ℕ):ℝ) ^
                      dep) *
                    (((deN N j + 1:ℕ):ℝ) ^
                      deo) *
                    log (((j + 1:ℕ):ℝ)) ^ (4:ℝ))) :=
            mul_le_mul_of_nonneg_left hkx hcK
          _ = _ := by ring)
  · have hcK :
        0 ≤ dex Kb *
            ddW ^ Ko * (N:ℝ) *
            log (L:ℝ) ^ deq *
            deR := by
      have hgz :
          0 < log (L:ℝ) :=
        log_pos (by exact_mod_cast (show 1 < L by omega))
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg (tlb Kb).le
              (Real.rpow_nonneg
                (by linarith [tjw]) _))
            (Nat.cast_nonneg N))
          (Real.rpow_nonneg hgz.le _))
        tmb.le
    exact mul_nonneg hcK
      (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))
def deS:ℝ :=
  -(deh + 1) / 2
theorem tmd :
    0 < deS := by
  unfold deS
  linarith [tkC]
def deT:ℝ :=
  dep + deS
theorem tme :
    deT < 0 := by
  have hlN :
      0 < deo + 1 := by
    linarith [tkM]
  have hdz:=tkO
  have hnp :
      dep +
          deo =
        deh :=
    tkN
  unfold deT
    deS
  rw [← hnp]
  linarith
theorem tmf :
    deT +
        deo + 1 < 0 := by
  unfold deT
    deS
  have hnp:=tkN
  linarith [tkC]
def deU
    (L N M:ℕ):Finset ℕ :=
  (range M).filter (fun j ↦
    32 * ddD j ≤ j ∧
      L ≤ 16 * ddG j ∧
      ddJ L N j ∧
      N / (ddG j * ddG j) < ddG j)
theorem tmg :
    ∀ᶠ j:ℕ in atTop,
      (((j + 1:ℕ):ℝ) ^ dep) *
          log (((j + 1:ℕ):ℝ)) ^ (4:ℝ) ≤
        (((j + 1:ℕ):ℝ) ^
          deT) := by
  filter_upwards
    [tkz
      (4:ℝ) tmd] with j hj
  have hx:(0:ℝ) < ((j + 1:ℕ):ℝ) := by positivity
  calc
    (((j + 1:ℕ):ℝ) ^ dep) *
          log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)
        ≤
      (((j + 1:ℕ):ℝ) ^ dep) *
        (((j + 1:ℕ):ℝ) ^ deS) :=
      mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hx.le _)
    _ =
      (((j + 1:ℕ):ℝ) ^
        deT) := by
      rw [← Real.rpow_add hx]
      rfl
def deV:ℝ :=
  (1 / 3:ℝ) ^ deT *
    deI deo
theorem tmh
    {L N M H:ℕ}
    (hL:3 ≤ L)
    (hmZ:H ≤ deL L)
    (hbB:∀ j ≥ H,
      (((j + 1:ℕ):ℝ) ^ dep) *
          log (((j + 1:ℕ):ℝ)) ^ (4:ℝ) ≤
        (((j + 1:ℕ):ℝ) ^
          deT)) :
    (∑ j ∈ deU L N M,
        (((j + 1:ℕ):ℝ) ^ dep) *
          (((deN N j + 1:ℕ):ℝ) ^
            deo) *
          log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) ≤
      deV *
        (((Nat.log 2 N + 1:ℕ):ℝ) ^
          (deT +
            deo + 1)) := by
  let s:Finset ℕ:=deU L N M
  let n:ℕ:=Nat.log 2 N
  have hmt :
      ∀ j ∈ s,2 * j ≤ Nat.log 2 N := by
    intro j hj
    have hj':=(mem_filter.mp hj).2
    have hY2 :
        2 ≤ N / ddG j ^ 2 := by
      have hLY:=hj'.2.2.1.2.2.2
      simpa [pow_two] using
        (show 2 ≤ N / (ddG j * ddG j) by omega)
    exact (tlO hY2).le
  have hkW :=
    tlV
      hmt tkM
      tkL.le
  have hjK :
      ∀ j ∈ s,
        (((j + 1:ℕ):ℝ) ^ dep) *
            (((deN N j + 1:ℕ):ℝ) ^
              deo) *
            log (((j + 1:ℕ):ℝ)) ^ (4:ℝ) ≤
          (1 / 3:ℝ) ^ deT *
            (((n + 1:ℕ):ℝ) ^
              deT) *
            (((deN N j + 1:ℕ):ℝ) ^
              deo) := by
    intro j hj
    have hj':=(mem_filter.mp hj).2
    rcases hj' with ⟨_hdom,hih,heH,hok⟩
    have hJ:H ≤ j :=
      hmZ.trans (tlF hih)
    have hbz:=hbB j hJ
    have hbr :
        1 ≤ N / ddG j ^ 2 := by
      have hLY:=heH.2.2.2
      simpa [pow_two] using
        (show 1 ≤ N / (ddG j * ddG j) by omega)
    have hip :
        n < 3 * j := by
      dsimp [n]
      exact tlS
        hbr (by simpa [pow_two] using hok)
    have hoo :
        (((n + 1:ℕ):ℝ) / 3) ≤
          ((j + 1:ℕ):ℝ) := by
      apply (div_le_iff₀ (by norm_num:(0:ℝ) < 3)).2
      exact_mod_cast (show n + 1 ≤ (j + 1) * 3 by omega)
    have hfJ :
        (((j + 1:ℕ):ℝ) ^
            deT) ≤
          (1 / 3:ℝ) ^ deT *
            (((n + 1:ℕ):ℝ) ^
              deT) := by
      calc
        _ ≤
            ((((n + 1:ℕ):ℝ) / 3) ^
              deT) :=
          Real.rpow_le_rpow_of_nonpos
            (by positivity) hoo
            tme.le
        _ = _ := by
          rw [show (((n + 1:ℕ):ℝ) / 3) =
              (1 / 3:ℝ) * (((n + 1:ℕ):ℝ)) by ring,
            Real.mul_rpow (by norm_num) (by positivity)]
    have hk0 :
        0 ≤ (((deN N j + 1:ℕ):ℝ) ^
          deo) :=
      Real.rpow_nonneg (by positivity) _
    calc
      _ =
          ((((j + 1:ℕ):ℝ) ^ dep) *
              log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) *
            (((deN N j + 1:ℕ):ℝ) ^
              deo) := by ring
      _ ≤
          (((j + 1:ℕ):ℝ) ^
              deT) *
            (((deN N j + 1:ℕ):ℝ) ^
              deo) :=
        mul_le_mul_of_nonneg_right hbz hk0
      _ ≤ _:=mul_le_mul_of_nonneg_right hfJ hk0
  have hnz :
      (∑ j ∈ s,
          (((j + 1:ℕ):ℝ) ^ dep) *
            (((deN N j + 1:ℕ):ℝ) ^
              deo) *
            log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) ≤
        ((1 / 3:ℝ) ^ deT *
          (((n + 1:ℕ):ℝ) ^
            deT)) *
          (∑ j ∈ s,
            (((deN N j + 1:ℕ):ℝ) ^
              deo)) := by
    calc
      _ ≤ ∑ j ∈ s,
          (1 / 3:ℝ) ^ deT *
            (((n + 1:ℕ):ℝ) ^
              deT) *
            (((deN N j + 1:ℕ):ℝ) ^
              deo) := by
        apply sum_le_sum
        intro j hj
        exact hjK j hj
      _ = _ := by rw [mul_sum]
  have hez :
      0 ≤ (1 / 3:ℝ) ^ deT *
        (((n + 1:ℕ):ℝ) ^
          deT) := by positivity
  calc
    _ ≤
        ((1 / 3:ℝ) ^ deT *
          (((n + 1:ℕ):ℝ) ^
            deT)) *
          (∑ j ∈ s,
            (((deN N j + 1:ℕ):ℝ) ^
              deo)):=hnz
    _ ≤
        ((1 / 3:ℝ) ^ deT *
          (((n + 1:ℕ):ℝ) ^
            deT)) *
          (deI deo *
            (((Nat.log 2 N + 1:ℕ):ℝ) ^
              (deo + 1))) :=
      mul_le_mul_of_nonneg_left hkW hez
    _ =
      deV *
        (((Nat.log 2 N + 1:ℕ):ℝ) ^
          (deT +
            deo + 1)) := by
      dsimp [n]
      unfold deV
      have hx:(0:ℝ) < ((Nat.log 2 N + 1:ℕ):ℝ) := by
        positivity
      have hjP :
          (((Nat.log 2 N + 1:ℕ):ℝ) ^
              deT) *
            (((Nat.log 2 N + 1:ℕ):ℝ) ^
              (deo + 1)) =
            (((Nat.log 2 N + 1:ℕ):ℝ) ^
              (deT +
                (deo + 1))) := by
        rw [← Real.rpow_add hx]
      calc
        _ =
            ((1 / 3:ℝ) ^
                deT *
              deI deo) *
              ((((Nat.log 2 N + 1:ℕ):ℝ) ^
                  deT) *
                (((Nat.log 2 N + 1:ℕ):ℝ) ^
                  (deo + 1))) := by ring
        _ = _ := by rw [hjP]; ring_nf
theorem tmi :
    Tendsto (fun N:ℕ ↦
      ((Nat.log 2 N + 1:ℕ):ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨m:ℕ,hm:b ≤ m⟩:=exists_nat_ge b
  filter_upwards [eventually_ge_atTop (2 ^ m)] with N hN
  have hgn :
      m ≤ Nat.log 2 N := by
    have :=
      Nat.log_mono_right (b:=2) hN
    simpa [Nat.log_pow (by norm_num:1 < 2)] using this
  exact hm.trans (by
    exact_mod_cast (show m ≤ Nat.log 2 N + 1 by omega))
theorem tmj :
    Tendsto
      (fun N:ℕ ↦
        (((Nat.log 2 N + 1:ℕ):ℝ) ^
          (deT +
            deo + 1)))
      atTop (𝓝 0) := by
  let a:ℝ :=
    -(deT +
      deo + 1)
  have ha:0 < a := by
    dsimp [a]
    linarith [tmf]
  have h :=
    (tendsto_rpow_neg_atTop ha).comp
      tmi
  change Tendsto
    (fun N:ℕ ↦
      (((Nat.log 2 N + 1:ℕ):ℝ) ^ (-a)))
    atTop (𝓝 0) at h
  simpa [a] using h
theorem tmk
    {L N j:ℕ}
    (hdu:32 * ddD j ≤ j)
    (hiz:¬ddJ L N j) :
    ddG j < L ∨
      N / (ddG j * ddG j) < L := by
  have hz:2 ≤ ddF j :=
    tju hdu
  have hX:2 ≤ ddG j :=
    hz.trans (tjh j)
  by_contra hci
  push Not at hci
  apply hiz
  exact ⟨hz,hci.1,
    tjh j,hci.2⟩
def deW
    (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ :=
  if L ≤ 16 * ddG j ∧
      (ddG j < L ∨
        N / (ddG j * ddG j) < L) then
    ddS
      L N dbu Kb dbw Ko
        ddV ddW j
  else 0
theorem tml :
    ∃ J:ℕ,∀ L N j:ℕ,J ≤ j → ∀ Kb Ko:ℝ,
      deH L N Kb Ko j =
        deO L N Kb Ko j +
          deW L N Kb Ko j := by
  have hmF :
      ∀ᶠ j:ℕ in atTop,
        deF j := by
    filter_upwards
      [tke,
        tkk] with j ht hp
    exact ⟨ht,hp⟩
  have hbC :
      ∀ᶠ j:ℕ in atTop,
        deF j ∧
          32 * ddD j ≤ j:=hmF.and
            tjW
  rcases eventually_atTop.1 hbC with ⟨J,hJ⟩
  refine ⟨J,?_⟩
  intro L N j hj Kb Ko
  rcases hJ j hj with ⟨hdX,hdu⟩
  by_cases hih:L ≤ 16 * ddG j
  · by_cases heH:ddJ L N j
    · by_cases hok :
          N / (ddG j * ddG j) < ddG j
      · have hix :
            ¬ddG j ≤
              N / (ddG j * ddG j) := by omega
        have his :
            ¬(L ≤ 16 * ddG j ∧
              (ddG j < L ∨
                N / (ddG j * ddG j) < L)) := by
          intro hb
          rcases hb.2 with hbX | hbY
          · exact (Nat.not_lt_of_ge heH.2.1) hbX
          · exact (Nat.not_lt_of_ge heH.2.2.2) hbY
        unfold deH
          deO
          deW
        rw [if_pos ⟨hdX,hdu,hih,heH⟩,
          if_neg hix,
          if_pos ⟨hdu,hih,heH,hok⟩,
          if_neg his]
        simp
      · have hcv :
            ddG j ≤
              N / (ddG j * ddG j) := by omega
        have his :
            ¬(L ≤ 16 * ddG j ∧
              (ddG j < L ∨
                N / (ddG j * ddG j) < L)) := by
          intro hb
          rcases hb.2 with hbX | hbY
          · exact (Nat.not_lt_of_ge heH.2.1) hbX
          · exact (Nat.not_lt_of_ge heH.2.2.2) hbY
        unfold deH
          deO
          deW
        rw [if_pos ⟨hdX,hdu,hih,heH⟩,
          if_pos hcv,
          if_neg (by
            intro ht
            exact hok ht.2.2.2),
          if_neg his]
        simp
    · have hci :=
        tmk hdu heH
      unfold deH
        deO
        deW
      rw [if_neg (by
          intro h
          exact heH h.2.2.2),
        if_neg (by
          intro h
          exact heH h.2.2.1),
        if_pos ⟨hih,hci⟩]
      simp
  · have hdC:16 * ddG j < L := by omega
    unfold deH
      deO
      deW
    rw [if_neg (by
        intro h
        exact hih h.2.2.1),
      if_neg (by
        intro h
        exact hih h.2.1),
      if_neg (by
        intro h
        exact hih h.1),
      ddS,if_pos hdC]
    simp
theorem tmm :
    ∃ J:ℕ,∀ J' ≥ J,∀ L N M:ℕ,∀ Kb Ko:ℝ,
      (∑ j ∈ Ico J' M,
        deH L N Kb Ko j) =
        (∑ j ∈ Ico J' M,
          deO L N Kb Ko j) +
        ∑ j ∈ Ico J' M,
          deW L N Kb Ko j := by
  rcases tml with
    ⟨J,hJ⟩
  refine ⟨J,?_⟩
  intro J' hJJ L N M Kb Ko
  calc
    _ = ∑ j ∈ Ico J' M,
        (deO L N Kb Ko j +
          deW L N Kb Ko j) := by
      apply sum_congr rfl
      intro j hj
      exact hJ L N j (hJJ.trans (mem_Ico.mp hj).1) Kb Ko
    _ = _ := by rw [sum_add_distrib]
end
end E7.An

-- MixedBudgetSummation
namespace E7.An
open Filter Finset Real Topology
open scoped BigOperators
noncomputable section
theorem tmn
    (Kb D:ℝ) (hD:0 < D) :
    ∀ᶠ L:ℕ in atTop,
      dex Kb *
          deM *
          ddW ^ ddY L *
          log (L:ℝ) ^ (-2 + deK) ≤
        E7.roughDensity L / D := by
  let η:ℝ :=
    2 -
      ddX * log ddW -
      deK
  have hη:1 < η := by
    dsimp [η]
    linarith [tlE]
  have hC :
      0 ≤ dex Kb *
        deM :=
    mul_nonneg (tlb Kb).le
      tlJ.le
  have hbR :=
    tjC
      (C:=dex Kb *
        deM)
      (D:=D) (η:=η) (m:=0)
      hC hD hη
  filter_upwards [hbR,eventually_ge_atTop 3] with L hch hL
  have haK:(1:ℝ) < L := by
    exact_mod_cast (show 1 < L by omega)
  have hgz:0 < log (L:ℝ):=log_pos haK
  rw [ddY,tjA
    (by linarith [tjw]) haK]
  have hcO :
      log (L:ℝ) ^
            (ddX * log ddW) *
          log (L:ℝ) ^ (-2 + deK) =
        log (L:ℝ) ^ (-η) := by
    rw [← Real.rpow_add hgz]
    congr 1
    dsimp [η]
    ring
  calc
    dex Kb *
          deM *
          log (L:ℝ) ^
            (ddX * log ddW) *
          log (L:ℝ) ^ (-2 + deK) =
        (dex Kb *
          deM) *
          (log (L:ℝ) ^
              (ddX * log ddW) *
            log (L:ℝ) ^ (-2 + deK)) := by
      ring
    _ =
        (dex Kb *
          deM) *
          log (L:ℝ) ^ (-η) := by
      rw [hcO]
    _ =
        (dex Kb *
          deM) *
          log (L:ℝ) ^ (-η) *
          log (log (L:ℝ)) ^ (0:ℝ) := by
      rw [Real.rpow_zero,mul_one]
    _ ≤ E7.roughDensity L / D:=hch
theorem tmo
    (Kb D:ℝ) (hD:0 < D) :
    ∀ᶠ L:ℕ in atTop,∀ N M:ℕ,
      (∑ j ∈ range M,
        deB
          L N Kb (ddY L) j) ≤
        (N:ℝ) * E7.roughDensity L / D := by
  filter_upwards
    [tlK Kb,
      tmn
        Kb D hD] with L hnp hcJ
  intro N M
  have hN0:0 ≤ (N:ℝ):=Nat.cast_nonneg N
  calc
    (∑ j ∈ range M,
        deB
          L N Kb (ddY L) j)
        ≤
      dex Kb *
          ddW ^ ddY L * (N:ℝ) *
          deM *
          log (L:ℝ) ^ (-2 + deK):=hnp N M
    _ =
      (N:ℝ) *
        (dex Kb *
          deM *
          ddW ^ ddY L *
          log (L:ℝ) ^ (-2 + deK)) := by
      ring
    _ ≤ (N:ℝ) * (E7.roughDensity L / D) :=
      mul_le_mul_of_nonneg_left hcJ hN0
    _ = (N:ℝ) * E7.roughDensity L / D := by
      ring
theorem tmp
    (Kb D:ℝ) (hD:0 < D) :
    ∀ᶠ L:ℕ in atTop,
      deC Kb *
          ddW ^ ddY L *
          log (L:ℝ) ^ der ≤
        E7.roughDensity L / D := by
  let η:ℝ :=
    den + 1 -
      ddX * log ddW
  have hη:1 < η := by
    dsimp [η]
    linarith [tlL]
  have hC:0 ≤ deC Kb :=
    (tlj Kb).le
  have hbR :=
    tjC
      (C:=deC Kb)
      (D:=D) (η:=η) (m:=0)
      hC hD hη
  filter_upwards [hbR,eventually_ge_atTop 3] with L hch hL
  have haK:(1:ℝ) < L := by
    exact_mod_cast (show 1 < L by omega)
  have hgz:0 < log (L:ℝ):=log_pos haK
  rw [ddY,tjA
    (by linarith [tjw]) haK]
  have hcO :
      log (L:ℝ) ^
            (ddX * log ddW) *
          log (L:ℝ) ^ der =
        log (L:ℝ) ^ (-η) := by
    rw [← Real.rpow_add hgz]
    congr 1
    unfold der
    dsimp [η]
    ring
  calc
    deC Kb *
          log (L:ℝ) ^
            (ddX * log ddW) *
          log (L:ℝ) ^ der =
        deC Kb *
          (log (L:ℝ) ^
              (ddX * log ddW) *
            log (L:ℝ) ^ der) := by
      ring
    _ = deC Kb *
          log (L:ℝ) ^ (-η) := by
      rw [hcO]
    _ = deC Kb *
          log (L:ℝ) ^ (-η) *
          log (log (L:ℝ)) ^ (0:ℝ) := by
      rw [Real.rpow_zero,mul_one]
    _ ≤ E7.roughDensity L / D:=hch
theorem tmq
    (Kb D:ℝ) (hD:0 < D) :
    ∀ᶠ L:ℕ in atTop,∀ N M:ℕ,
      (∑ j ∈ range M,
        deD
          L N Kb (ddY L) j) ≤
        (N:ℝ) * E7.roughDensity L / D := by
  obtain ⟨J,hnP⟩ :=
    tlo
      Kb (ε:=1) (by norm_num)
  filter_upwards
    [eventually_gt_atTop (ddG J),
      eventually_ge_atTop 3,
      tmp Kb D hD]
      with L hep hL hcJ
  intro N M
  have hN0:0 ≤ (N:ℝ):=Nat.cast_nonneg N
  by_cases hJM:J ≤ M
  · have hkk :=
      tlM
        (N:=N) (Kb:=Kb) hep
    calc
      (∑ j ∈ range M,
          deD
            L N Kb (ddY L) j) =
        (∑ j ∈ range J,
          deD
            L N Kb (ddY L) j) +
        ∑ j ∈ Ico J M,
          deD
            L N Kb (ddY L) j :=
          (sum_range_add_sum_Ico _ hJM).symm
      _ =
        ∑ j ∈ Ico J M,
          deD
            L N Kb (ddY L) j := by
          rw [hkk,zero_add]
      _ ≤
        deC Kb *
          ddW ^ ddY L * (N:ℝ) *
          log (L:ℝ) ^ der := by
          simpa using hnP J le_rfl L N M hL
      _ =
        (N:ℝ) *
          (deC Kb *
            ddW ^ ddY L *
            log (L:ℝ) ^ der) := by
          ring
      _ ≤ (N:ℝ) * (E7.roughDensity L / D) :=
        mul_le_mul_of_nonneg_left hcJ hN0
      _ = (N:ℝ) * E7.roughDensity L / D := by
        ring
  · have hph :
        (∑ j ∈ range M,
          deD
            L N Kb (ddY L) j) = 0 := by
        apply sum_eq_zero
        intro j hj
        unfold deD
        rw [if_neg]
        intro heH
        have hjJ:j ≤ J := by
          have hjM:=mem_range.mp hj
          omega
        have hmz:ddG j ≤ ddG J :=
          tkB hjJ
        exact (Nat.not_le_of_gt (hmz.trans_lt hep)) heH.2.1
    rw [hph]
    exact div_nonneg
      (mul_nonneg hN0 (E7.roughDensity_pos hL).le)
      hD.le
theorem tmr
    (Kb D:ℝ) (hD:0 < D) :
    ∀ᶠ L:ℕ in atTop,∀ᶠ N:ℕ in atTop,∀ M:ℕ,
      (∑ j ∈ range M,
        deO
          L N Kb (ddY L) j) ≤
        (N:ℝ) * E7.roughDensity L / D := by
  rcases eventually_atTop.1
      tmg with ⟨H,hH⟩
  filter_upwards
    [eventually_ge_atTop 3,
      tlG H] with L hL hmZ
  let C₀:ℝ :=
    dex Kb *
      ddW ^ ddY L *
      log (L:ℝ) ^ deq *
      deR *
      deV
  have hkb:=tmj
  have hmC :
      Tendsto
        (fun N:ℕ ↦
          C₀ * (((Nat.log 2 N + 1:ℕ):ℝ) ^
            (deT +
              deo + 1)))
        atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hkb)
  have hof :
      0 < E7.roughDensity L / D :=
    div_pos (E7.roughDensity_pos hL) hD
  filter_upwards
    [(tendsto_order.1 hmC).2
      (E7.roughDensity L / D) hof] with N hN
  intro M
  let C:ℝ :=
    dex Kb *
      ddW ^ ddY L * (N:ℝ) *
      log (L:ℝ) ^ deq *
      deR
  have hC0:0 ≤ C := by
    dsimp [C]
    have hgz :
        0 < log (L:ℝ) :=
      log_pos (by exact_mod_cast (show 1 < L by omega))
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (tlb Kb).le
            (Real.rpow_nonneg
              (by linarith [tjw]) _))
          (Nat.cast_nonneg N))
        (Real.rpow_nonneg hgz.le _))
      tmb.le
  have hnx :
      (∑ j ∈ range M,
          deO
            L N Kb (ddY L) j) =
        ∑ j ∈ deU L N M,
          deO
            L N Kb (ddY L) j := by
    unfold deU
      deO
    rw [sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases hp :
        32 * ddD j ≤ j ∧
          L ≤ 16 * ddG j ∧
          ddJ L N j ∧
          N / (ddG j * ddG j) < ddG j
    · rw [if_pos hp,if_pos hp]
    · rw [if_neg hp,if_neg hp]
  have hjK :
      ∀ j:ℕ,
        deO
            L N Kb (ddY L) j ≤
          C *
            ((((j + 1:ℕ):ℝ) ^
                dep) *
              (((deN N j + 1:ℕ):ℝ) ^
                deo) *
              log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) := by
    intro j
    simpa [C,mul_assoc] using
      (tmc
        (L:=L) (N:=N) (j:=j)
        (Kb:=Kb) (Ko:=ddY L) hL)
  have hkx :=
    tmh
      (L:=L) (N:=N) (M:=M) hL hmZ hH
  have hN0:0 ≤ (N:ℝ):=Nat.cast_nonneg N
  calc
    (∑ j ∈ range M,
        deO
          L N Kb (ddY L) j) =
      ∑ j ∈ deU L N M,
        deO
          L N Kb (ddY L) j:=hnx
    _ ≤
      ∑ j ∈ deU L N M,
        C *
          ((((j + 1:ℕ):ℝ) ^
              dep) *
            (((deN N j + 1:ℕ):ℝ) ^
              deo) *
            log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) := by
      apply sum_le_sum
      intro j hj
      exact hjK j
    _ =
      C *
        (∑ j ∈ deU L N M,
          (((j + 1:ℕ):ℝ) ^
              dep) *
            (((deN N j + 1:ℕ):ℝ) ^
              deo) *
            log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) := by
      rw [mul_sum]
    _ ≤
      C * (deV *
        (((Nat.log 2 N + 1:ℕ):ℝ) ^
          (deT +
            deo + 1))) :=
      mul_le_mul_of_nonneg_left hkx hC0
    _ =
      (N:ℝ) *
        (C₀ * (((Nat.log 2 N + 1:ℕ):ℝ) ^
          (deT +
            deo + 1))) := by
      dsimp [C,C₀]
      ring
    _ ≤
      (N:ℝ) * (E7.roughDensity L / D) :=
      mul_le_mul_of_nonneg_left hN.le hN0
    _ = (N:ℝ) * E7.roughDensity L / D := by
      ring
end
end E7.An

-- ScheduledResidualBounds
namespace E7.An
open Finset
noncomputable section
theorem tmt
    {L N X:ℕ} {qb qo:ℝ}
    (hph:N / (X * X) = 0) :
    ddI L N X qb qo = 0 := by
  unfold ddI
  rw [hph]
  simp
end
end E7.An

-- ScheduledSupport
namespace E7.An
noncomputable section
theorem tmu
    {L N j:ℕ} {Ab Kb Ao Ko qb qo:ℝ}
    (hL:17 ≤ L)
    (hph:N / (ddG j * ddG j) = 0) :
    ddS
      L N Ab Kb Ao Ko qb qo j = 0 := by
  unfold ddS
  by_cases hep:16 * ddG j < L
  · rw [if_pos hep]
  · rw [if_neg hep]
    have hiw:¬ddJ L N j := by
      intro hj
      rcases hj with ⟨_hz,_hLX,_hzX,hY⟩
      omega
    rw [ddR,if_neg hiw]
    unfold ddQ
    by_cases hbH:ddL L j
    · rw [if_pos hbH]
      unfold ddO
      rw [tmt hph]
      ring
    · rw [if_neg hbH]
      unfold ddP
      rw [tjr
        hL hbH]
      simp
end
end E7.An

-- MixedBoundarySummation
namespace E7.An
open Filter Finset Real Topology
open scoped BigOperators
noncomputable section
def deX (Kb Ko:ℝ):ℝ :=
  8 * det₀ Kb Ko *
    des
theorem tmv (Kb Ko:ℝ) :
    0 < deX Kb Ko := by
  unfold deX
  exact mul_pos
    (mul_pos (by norm_num)
      (tkU Kb Ko))
    tkS
def deY (Kb Ko:ℝ):ℝ :=
  9 * det₀ Kb Ko
theorem tmw (Kb Ko:ℝ) :
    0 < deY Kb Ko := by
  unfold deY
  exact mul_pos (by norm_num)
    (tkU Kb Ko)
theorem tmx
    {L N j:ℕ} {Kb Ko:ℝ} (hL:3 ≤ L) :
    0 ≤ ddS
      L N dbu Kb dbw Ko
        ddV ddW j := by
  have hcB :=
    tjs
      (L:=L) (N:=N) (j:=j)
      (Ab:=dbu) (Kb:=Kb)
      (Ao:=dbw) (Ko:=Ko)
      (qb:=ddV) (qo:=ddW)
      hL tjv tjw
      tjx
  exact (Nat.cast_nonneg
    ((ddr L N dbu Kb
      dbw Ko (ddG j)).card)).trans hcB
theorem tmy
    {L N j:ℕ} {Kb Ko:ℝ} (hL:3 ≤ L) :
    0 ≤ deW L N Kb Ko j := by
  unfold deW
  split_ifs
  · exact tmx hL
  · norm_num
theorem tmz
    {L N j:ℕ}
    (hci :
      ddG j < L ∨
        N / (ddG j * ddG j) < L) :
    deE L N
        ddV ddW j =
      (N / (ddG j * ddG j):ℕ) := by
  unfold deE
  rw [if_neg]
  intro heH
  rcases hci with hX | hY
  · exact (Nat.not_lt_of_ge heH.2.1) hX
  · exact (Nat.not_lt_of_ge heH.2.2.2) hY
theorem tmA
    {L N j:ℕ} {Kb Ko:ℝ}
    (hL:3 ≤ L) (hj:1 ≤ j)
    (hdu:32 * ddD j ≤ j)
    (hdX:deF j) :
    deW L N Kb Ko j ≤
      deX Kb Ko * (N:ℝ) *
          log (L:ℝ) ^
            (-den +
              dem) *
          log (ddG j:ℝ) ^
            dep *
          deg j ^ (2:ℝ) +
        deY Kb Ko * (N:ℝ) *
          log (L:ℝ) ^
            (-den) *
          ((((j + 1:ℕ):ℝ) ^ 2) /
            (((j + 1:ℕ):ℝ) ^ 8)) := by
  unfold deW
  split_ifs with hb
  · rcases hb with ⟨hih,hci⟩
    have hX2:2 ≤ ddG j := by
      simpa [ddG] using
        Nat.pow_le_pow_right (by norm_num:0 < 2) hj
    have hkf :=
      tkV
        (Kb:=Kb) (Ko:=Ko) hL hX2
    have hht :=
      tkW
        hL hdu hih
    have hcm :
        ddB L (ddF j)
            (ddG j) (ddD j)
            ddV ddW ≤
          deu L
              ddV ddW j +
            dev j :=
      tkX
        hdX.1 hdX.2
    have hdE :=
      tlt
        (L:=L) (N:=N) (j:=j)
        (Ab:=dbu) (Kb:=Kb)
        (Ao:=dbw) (Ko:=Ko)
        (qb:=ddV) (qo:=ddW)
        hL tjv tjw
        (tju hdu)
        (tjp hj)
        hcm
    rw [tmz hci]
      at hdE
    have hkg :
        0 ≤ dds L (ddG j)
          dbu Kb dbw Ko
          ddV ddW :=
      tiO hL
        (by simpa [ddG] using Nat.one_le_pow j 2 (by norm_num))
        tjv tjw
    have hkh :
        0 ≤ det₀ Kb Ko *
          log (ddG j:ℝ) ^
            den *
          log (L:ℝ) ^
            (-den) := by
      exact mul_nonneg
        (mul_nonneg (tkU Kb Ko).le
          (Real.rpow_nonneg
            (log_pos (by exact_mod_cast
              (show 1 < ddG j by omega))).le _))
        (Real.rpow_nonneg
          (log_pos (by exact_mod_cast (show 1 < L by omega))).le _)
    have hhu :
        0 ≤ deu L
          ddV ddW j := by
      unfold deu
      positivity
    have hhx :
        0 ≤ 8 * des *
          (ddG j:ℝ) ^ 2 *
          log (ddG j:ℝ) ^
            del *
          log (L:ℝ) ^ dem *
          deg j ^ (2:ℝ) := by
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (by norm_num)
                tkS.le)
              (sq_nonneg (ddG j:ℝ)))
            (Real.rpow_nonneg
              (log_pos (by exact_mod_cast
                (show 1 < ddG j by omega))).le _))
          (Real.rpow_nonneg
            (log_pos (by exact_mod_cast (show 1 < L by omega))).le _))
        (Real.rpow_nonneg
          (zero_le_one.trans (tkw j)) _)
    have hdQ:0 ≤ dev j := by
      unfold dev
      positivity
    have hY0 :
        (0:ℝ) ≤
          (N / (ddG j * ddG j):ℕ) :=
      Nat.cast_nonneg _
    have hbj:=tla N j
    have hXY :
        (ddG j:ℝ) ^ 2 *
            (N / (ddG j * ddG j):ℕ) ≤
          (N:ℝ) := by
      simpa [pow_two] using
        (show
          ((ddG j * ddG j *
            (N / (ddG j * ddG j)):ℕ):ℝ) ≤
              (N:ℝ) by exact_mod_cast hbj)
    have hfd :=
      tlk hj
    have hhy :
        dds L (ddG j)
              dbu Kb dbw Ko
              ddV ddW *
            deu L
              ddV ddW j *
            (N / (ddG j * ddG j):ℕ) ≤
          deX Kb Ko * (N:ℝ) *
            log (L:ℝ) ^
              (-den +
                dem) *
            log (ddG j:ℝ) ^
              dep *
            deg j ^ (2:ℝ) := by
      have hmC :
          dds L (ddG j)
                dbu Kb dbw Ko
                ddV ddW *
              deu L
                ddV ddW j ≤
            (det₀ Kb Ko *
                log (ddG j:ℝ) ^
                  den *
                log (L:ℝ) ^
                  (-den)) *
              (8 * des *
                (ddG j:ℝ) ^ 2 *
                log (ddG j:ℝ) ^
                  del *
                log (L:ℝ) ^ dem *
                deg j ^ (2:ℝ)) := by
        calc
          _ ≤
              (det₀ Kb Ko *
                  log (ddG j:ℝ) ^
                    den *
                  log (L:ℝ) ^
                    (-den)) *
                deu L
                  ddV ddW j :=
            mul_le_mul_of_nonneg_right hkf hhu
          _ ≤ _:=mul_le_mul_of_nonneg_left hht hkh
      have hcK :
          0 ≤ 8 * det₀ Kb Ko *
            des *
            log (ddG j:ℝ) ^
              (den +
                del) *
            log (L:ℝ) ^
              (-den +
                dem) *
            deg j ^ (2:ℝ) := by
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg
                (mul_nonneg (by norm_num)
                  (tkU Kb Ko).le)
                tkS.le)
              (Real.rpow_nonneg
                (log_pos (by exact_mod_cast
                  (show 1 < ddG j by omega))).le _))
            (Real.rpow_nonneg
              (log_pos (by exact_mod_cast
                (show 1 < L by omega))).le _))
          (Real.rpow_nonneg
            (zero_le_one.trans (tkw j)) _)
      calc
        _ ≤
            ((det₀ Kb Ko *
                log (ddG j:ℝ) ^
                  den *
                log (L:ℝ) ^
                  (-den)) *
              (8 * des *
                (ddG j:ℝ) ^ 2 *
                log (ddG j:ℝ) ^
                  del *
                log (L:ℝ) ^ dem *
                deg j ^ (2:ℝ))) *
              (N / (ddG j * ddG j):ℕ) :=
          mul_le_mul_of_nonneg_right hmC hY0
        _ =
            (8 * det₀ Kb Ko *
              des *
              log (ddG j:ℝ) ^
                (den +
                  del) *
              log (L:ℝ) ^
                (-den +
                  dem) *
              deg j ^ (2:ℝ)) *
              ((ddG j:ℝ) ^ 2 *
                (N / (ddG j * ddG j):ℕ)) := by
          rw [Real.rpow_add
            (log_pos (by exact_mod_cast
              (show 1 < ddG j by omega)))]
          rw [Real.rpow_add
            (log_pos (by exact_mod_cast
              (show 1 < L by omega)))]
          ring
        _ ≤
            (8 * det₀ Kb Ko *
              des *
              log (ddG j:ℝ) ^
                (den +
                  del) *
              log (L:ℝ) ^
                (-den +
                  dem) *
              deg j ^ (2:ℝ)) * (N:ℝ) :=
          mul_le_mul_of_nonneg_left hXY hcK
        _ = _ := by
          unfold deX dep
          ring
    have hdU :
        dds L (ddG j)
              dbu Kb dbw Ko
              ddV ddW *
            dev j *
            (N / (ddG j * ddG j):ℕ) ≤
          deY Kb Ko * (N:ℝ) *
            log (L:ℝ) ^
              (-den) *
            ((((j + 1:ℕ):ℝ) ^ 2) /
              (((j + 1:ℕ):ℝ) ^ 8)) := by
      have hmC :
          dds L (ddG j)
                dbu Kb dbw Ko
                ddV ddW *
              dev j ≤
            (det₀ Kb Ko *
                log (ddG j:ℝ) ^
                  den *
                log (L:ℝ) ^
                  (-den)) *
              dev j :=
        mul_le_mul_of_nonneg_right hkf hdQ
      calc
        _ ≤
            ((det₀ Kb Ko *
                log (ddG j:ℝ) ^
                  den *
                log (L:ℝ) ^
                  (-den)) *
              dev j) *
              (N / (ddG j * ddG j):ℕ) :=
          mul_le_mul_of_nonneg_right hmC hY0
        _ =
            (9 * det₀ Kb Ko *
              log (L:ℝ) ^
                (-den) *
              log (ddG j:ℝ) ^
                den /
              (((j + 1:ℕ):ℝ) ^ 8)) *
              ((ddG j:ℝ) ^ 2 *
                (N / (ddG j * ddG j):ℕ)) := by
          unfold dev
          ring
        _ ≤
            (9 * det₀ Kb Ko *
              log (L:ℝ) ^
                (-den) *
              log (ddG j:ℝ) ^
                den /
              (((j + 1:ℕ):ℝ) ^ 8)) * (N:ℝ) := by
          apply mul_le_mul_of_nonneg_left hXY
          exact div_nonneg
            (mul_nonneg
              (mul_nonneg
                (mul_nonneg (by norm_num)
                  (tkU Kb Ko).le)
                (Real.rpow_nonneg
                  (log_pos (by exact_mod_cast
                    (show 1 < L by omega))).le _))
              (Real.rpow_nonneg
                (log_pos (by exact_mod_cast
                  (show 1 < ddG j by omega))).le _))
            (by positivity)
        _ ≤
            (9 * det₀ Kb Ko *
              log (L:ℝ) ^
                (-den) *
              (((j + 1:ℕ):ℝ) ^ 2 /
                (((j + 1:ℕ):ℝ) ^ 8))) * (N:ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
          let A:ℝ :=
            9 * det₀ Kb Ko *
              log (L:ℝ) ^ (-den)
          have hA0:0 ≤ A := by
            dsimp [A]
            exact mul_nonneg
              (mul_nonneg (by norm_num)
                (tkU Kb Ko).le)
              (Real.rpow_nonneg
                (log_pos (by exact_mod_cast
                  (show 1 < L by omega))).le _)
          have hds :=
            div_le_div_of_nonneg_right hfd
              (by positivity :
                (0:ℝ) ≤ (((j + 1:ℕ):ℝ) ^ 8))
          calc
            _ = A *
                (log (ddG j:ℝ) ^
                  den /
                  (((j + 1:ℕ):ℝ) ^ 8)) := by
              dsimp [A]
              ring
            _ ≤ A *
                ((((j + 1:ℕ):ℝ) ^ 2) /
                  (((j + 1:ℕ):ℝ) ^ 8)) :=
              mul_le_mul_of_nonneg_left hds hA0
            _ = _ := by
              dsimp [A]
        _ = _ := by
          unfold deY
          ring
    calc
      _ ≤
          dds L (ddG j)
              dbu Kb dbw Ko
              ddV ddW *
            (deu L
                ddV ddW j +
              dev j) *
            (N / (ddG j * ddG j):ℕ):=hdE
      _ =
          dds L (ddG j)
              dbu Kb dbw Ko
              ddV ddW *
            deu L
              ddV ddW j *
            (N / (ddG j * ddG j):ℕ) +
          dds L (ddG j)
              dbu Kb dbw Ko
              ddV ddW *
            dev j *
            (N / (ddG j * ddG j):ℕ) := by ring
      _ ≤ _:=add_le_add hhy hdU
  · have hhx :
        0 ≤ deX Kb Ko * (N:ℝ) *
          log (L:ℝ) ^
            (-den +
              dem) *
          log (ddG j:ℝ) ^
            dep *
          deg j ^ (2:ℝ) := by
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg (tmv Kb Ko).le
              (Nat.cast_nonneg N))
            (Real.rpow_nonneg
              (log_nonneg (by exact_mod_cast
                (show 1 ≤ L by omega))) _))
          (Real.rpow_nonneg
            (Real.log_natCast_nonneg _) _))
        (Real.rpow_nonneg
          (zero_le_one.trans (tkw j)) _)
    have hdT :
        0 ≤ deY Kb Ko * (N:ℝ) *
          log (L:ℝ) ^
            (-den) *
          ((((j + 1:ℕ):ℝ) ^ 2) /
            (((j + 1:ℕ):ℝ) ^ 8)) := by
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (tmw Kb Ko).le
            (Nat.cast_nonneg N))
          (Real.rpow_nonneg
            (log_nonneg (by exact_mod_cast
              (show 1 ≤ L by omega))) _))
        (div_nonneg (by positivity) (by positivity))
    linarith
def deZ (L M:ℕ):Finset ℕ :=
  (range M).filter fun j ↦
    ddG j < L ∧ L ≤ 16 * ddG j
def dfa
    (L N M:ℕ):Finset ℕ :=
  (range M).filter fun j ↦
    L ≤ ddG j ∧
      0 < N / (ddG j * ddG j) ∧
      N / (ddG j * ddG j) < L
theorem tmB
    {L i j:ℕ}
    (hi:ddG i < L)
    (hih:L ≤ 16 * ddG j) :
    i < j + 4 := by
  have hjP :
      2 ^ i < 2 ^ (j + 4) := by
    calc
      2 ^ i = ddG i := by rfl
      _ < L:=hi
      _ ≤ 16 * ddG j:=hih
      _ = 2 ^ (j + 4) := by
        simp [ddG,pow_add]
        ring
  exact (Nat.pow_lt_pow_iff_right (by norm_num:1 < 2)).mp hjP
theorem tmC
    (L M:ℕ) :
    (deZ L M).card ≤ 4 := by
  let s:=deZ L M
  by_cases hs:s.Nonempty
  · let i:=s.min' hs
    have hnm:s ⊆ Ico i (i + 4) := by
      intro j hj
      have heZ:i ∈ s:=Finset.min'_mem s hs
      have hij:i ≤ j:=Finset.min'_le s j hj
      dsimp [s] at heZ hj
      rw [deZ,mem_filter] at heZ hj
      exact mem_Ico.mpr
        ⟨hij,
          tmB
            hj.2.1 heZ.2.2⟩
    have hcB:=Finset.card_le_card hnm
    simpa [s] using hcB
  · have hs0:s = ∅:=not_nonempty_iff_eq_empty.mp hs
    simp [s,hs0]
theorem tmD
    {L N i J:ℕ}
    (hiJ:i ≤ J)
    (hN:L * ddG J ^ 2 ≤ N) :
    L ≤ N / (ddG i * ddG i) := by
  have hmz:ddG i ≤ ddG J :=
    tkB hiJ
  have hsq:ddG i ^ 2 ≤ ddG J ^ 2 :=
    Nat.pow_le_pow_left hmz 2
  have hhX :
      L * (ddG i * ddG i) ≤ N := by
    simpa [pow_two] using
      (show L * ddG i ^ 2 ≤ N by
        exact (Nat.mul_le_mul_left L hsq).trans hN)
  exact
    (Nat.le_div_iff_mul_le
      (Nat.mul_pos (tjt i) (tjt i))).2 hhX
theorem tmE
    {L N i J:ℕ}
    (hmQ:N / (ddG i * ddG i) < L)
    (hN:L * ddG J ^ 2 ≤ N) :
    J < i := by
  by_contra hiv
  exact (Nat.not_le_of_gt hmQ)
    (tmD
      (Nat.le_of_not_gt hiv) hN)
theorem tmF
    {N i j:ℕ}
    (hij:i < j)
    (hi:0 < N / (ddG i * ddG i)) :
    N / (ddG j * ddG j) <
      N / (ddG i * ddG i) := by
  have hnn:i + 1 ≤ j := by omega
  have hmz :
      2 * ddG i ≤ ddG j := by
    have hhU:=tkB hnn
    simpa [ddG,pow_succ,mul_comm,mul_left_comm,
      mul_assoc] using hhU
  have hdm :
      4 * (ddG i * ddG i) ≤
        ddG j * ddG j := by
    calc
      4 * (ddG i * ddG i) =
          (2 * ddG i) * (2 * ddG i) := by ring
      _ ≤ ddG j * ddG j :=
        Nat.mul_le_mul hmz hmz
  have hdo :
      0 < 4 * (ddG i * ddG i) :=
    Nat.mul_pos (by norm_num)
      (Nat.mul_pos (tjt i) (tjt i))
  have het :
      N / (ddG j * ddG j) ≤
        N / (4 * (ddG i * ddG i)) :=
    Nat.div_le_div_left hdm hdo
  have heq :
      N / (4 * (ddG i * ddG i)) =
        (N / (ddG i * ddG i)) / 4 := by
    rw [Nat.div_div_eq_div_mul]
    congr 1
    ring
  calc
    N / (ddG j * ddG j) ≤
        N / (4 * (ddG i * ddG i)):=het
    _ = (N / (ddG i * ddG i)) / 4:=heq
    _ < N / (ddG i * ddG i) :=
      Nat.div_lt_self hi (by norm_num)
theorem tmG
    (L N M:ℕ) :
    (dfa L N M).card ≤ L := by
  let s:=dfa L N M
  let f:ℕ → ℕ :=
    fun j ↦ N / (ddG j * ddG j)
  have hff:Set.InjOn f s := by
    intro i hi j hj heq
    by_contra hij
    rcases lt_or_gt_of_ne hij with hfb | hfF
    · have hi':0 < f i := by
        have heY:i ∈ s:=hi
        dsimp [s] at heY
        rw [dfa,mem_filter] at heY
        exact heY.2.2.1
      exact (Nat.ne_of_lt
        (tmF hfb hi')) heq.symm
    · have hj':0 < f j := by
        have hfx:j ∈ s:=hj
        dsimp [s] at hfx
        rw [dfa,mem_filter] at hfx
        exact hfx.2.2.1
      exact (Nat.ne_of_lt
        (tmF hfF hj')) heq
  have hnm:s.image f ⊆ Ico 1 L := by
    intro y hy
    rw [mem_image] at hy
    rcases hy with ⟨j,hj,rfl⟩
    dsimp [s] at hj
    rw [dfa,mem_filter] at hj
    exact mem_Ico.mpr ⟨hj.2.2.1,hj.2.2.2⟩
  calc
    s.card = (s.image f).card :=
      (Finset.card_image_of_injOn hff).symm
    _ ≤ (Ico 1 L).card:=Finset.card_le_card hnm
    _ ≤ L := by simp
theorem tmH
    {L N j:ℕ} {Kb Ko:ℝ} (hL:17 ≤ L) :
    deW L N Kb Ko j =
      (if ddG j < L then
        deW L N Kb Ko j else 0) +
      (if L ≤ ddG j ∧
          0 < N / (ddG j * ddG j) ∧
          N / (ddG j * ddG j) < L then
        deW L N Kb Ko j else 0) := by
  by_cases hX:ddG j < L
  · rw [if_pos hX,if_neg (by omega)]
    simp
  · have hLX:L ≤ ddG j:=Nat.le_of_not_gt hX
    rw [if_neg hX]
    by_cases hmQ :
        N / (ddG j * ddG j) < L
    · by_cases hjO :
          0 < N / (ddG j * ddG j)
      · rw [if_pos ⟨hLX,hjO,hmQ⟩]
        simp
      · have hph :
            N / (ddG j * ddG j) = 0 :=
          Nat.eq_zero_of_not_pos hjO
        have hlI :
            ddS
              L N dbu Kb dbw Ko
                ddV ddW j = 0 :=
          tmu
            hL hph
        rw [if_neg (by
          intro h
          exact hjO h.2.1)]
        unfold deW
        by_cases hih:L ≤ 16 * ddG j
        · rw [if_pos ⟨hih,Or.inr hmQ⟩,hlI]
          simp
        · rw [if_neg (by
            intro h
            exact hih h.1)]
          simp
    · rw [if_neg (by
        intro h
        exact hmQ h.2.2)]
      unfold deW
      rw [if_neg (by
        intro h
        rcases h.2 with hb | hb
        · exact hX hb
        · exact hmQ hb)]
      simp
theorem tmI
    {L N M:ℕ} {Kb Ko:ℝ} (hL:17 ≤ L) :
    (∑ j ∈ range M,
        deW L N Kb Ko j) =
      (∑ j ∈ deZ L M,
        deW L N Kb Ko j) +
      ∑ j ∈ dfa L N M,
        deW L N Kb Ko j := by
  calc
    _ = ∑ j ∈ range M,
        ((if ddG j < L then
            deW L N Kb Ko j else 0) +
          (if L ≤ ddG j ∧
              0 < N / (ddG j * ddG j) ∧
              N / (ddG j * ddG j) < L then
            deW L N Kb Ko j else 0)) := by
      apply sum_congr rfl
      intro j hj
      exact tmH hL
    _ = _ := by
      rw [sum_add_distrib]
      apply congrArg₂ (· + ·)
      · unfold deZ
        rw [sum_filter]
        apply sum_congr rfl
        intro j hj
        by_cases hX:ddG j < L
        · rw [if_pos hX]
          by_cases hih:L ≤ 16 * ddG j
          · rw [if_pos ⟨hX,hih⟩]
          · rw [if_neg (by
              intro h
              exact hih h.2)]
            unfold deW
            rw [if_neg (by
              intro h
              exact hih h.1)]
        · rw [if_neg hX,if_neg (by
            intro h
            exact hX h.1)]
      · unfold dfa
        rw [sum_filter]
def dfb
    (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ :=
  deX Kb Ko * (N:ℝ) *
    log (L:ℝ) ^
      (-den +
        dem) *
    log (ddG j:ℝ) ^ dep *
    deg j ^ (2:ℝ)
def dfc
    (L N:ℕ) (Kb Ko:ℝ) (j:ℕ):ℝ :=
  deY Kb Ko * (N:ℝ) *
    log (L:ℝ) ^ (-den) *
    ((((j + 1:ℕ):ℝ) ^ 2) /
      (((j + 1:ℕ):ℝ) ^ 8))
theorem tmJ
    {L N j:ℕ} {Kb Ko:ℝ}
    (hL:3 ≤ L) (hj:1 ≤ j)
    (hdu:32 * ddD j ≤ j)
    (hdX:deF j) :
    deW L N Kb Ko j ≤
      dfb L N Kb Ko j +
        dfc L N Kb Ko j := by
  simpa [dfb,dfc] using
    (tmA
      (L:=L) (N:=N) (j:=j)
      (Kb:=Kb) (Ko:=Ko) hL hj hdu hdX)
theorem tmK :
    ∃ H:ℕ,1 ≤ H ∧ ∀ j ≥ H,
      32 * ddD j ≤ j ∧
        deF j := by
  have hed :
      ∀ᶠ j:ℕ in atTop,
        32 * ddD j ≤ j ∧
          deF j := by
    filter_upwards
      [tjW,
        tke,
        tkk] with
        j hdu hnP hci
    exact ⟨hdu,hnP,hci⟩
  rcases eventually_atTop.1 hed with ⟨H₀,hH₀⟩
  refine ⟨max H₀ 1,le_max_right _ _,?_⟩
  intro j hj
  exact hH₀ j ((le_max_left H₀ 1).trans hj)
theorem tmL :
    dep + deK < 0 := by
  have hdc:=tlD
  have hlL:=tkM
  rw [← tkN] at hdc
  linarith
def dfd:ℝ :=
  deP * dey
theorem tmM :
    0 < dfd := by
  unfold dfd
  exact mul_pos tlX
    tld
theorem tmN :
    ∀ᶠ j:ℕ in atTop,
      log (ddG j:ℝ) ^ dep *
          deg j ^ (2:ℝ) ≤
        dfd *
          (((j + 1:ℕ):ℝ) ^
            (dep +
              deK)) := by
  filter_upwards
    [tkz
      (4:ℝ) tlC,
      eventually_ge_atTop 1] with j hbz hj
  have hdy :=
    tlY
      (j:=j) hj
  have hhj:=tle hj
  have hfe :
      0 ≤ (((j + 1:ℕ):ℝ) ^
        dep) :=
    Real.rpow_nonneg (by positivity) _
  have hgo :
      0 ≤ log (((j + 1:ℕ):ℝ)) ^ (4:ℝ) :=
    Real.rpow_nonneg (Real.log_natCast_nonneg _) _
  calc
    log (ddG j:ℝ) ^ dep *
          deg j ^ (2:ℝ)
        ≤
      (deP *
          (((j + 1:ℕ):ℝ) ^
            dep)) *
        (dey *
          log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) :=
      mul_le_mul hdy hhj
        (by
          exact Real.rpow_nonneg
            (zero_le_one.trans (tkw j)) _)
        (mul_nonneg tlX.le hfe)
    _ ≤
      (deP *
          dey) *
        ((((j + 1:ℕ):ℝ) ^
            dep) *
          (((j + 1:ℕ):ℝ) ^ deK)) := by
      have hbA :=
        mul_le_mul_of_nonneg_left hbz hfe
      calc
        _ =
            (deP *
              dey) *
            ((((j + 1:ℕ):ℝ) ^
                dep) *
              log (((j + 1:ℕ):ℝ)) ^ (4:ℝ)) := by ring
        _ ≤
            (deP *
              dey) *
            ((((j + 1:ℕ):ℝ) ^
                dep) *
              (((j + 1:ℕ):ℝ) ^ deK)) :=
          mul_le_mul_of_nonneg_left hbA
            (mul_nonneg tlX.le
              tld.le)
    _ = _ := by
      unfold dfd
      rw [← Real.rpow_add (by positivity :
        (0:ℝ) < ((j + 1:ℕ):ℝ))]
theorem tmO :
    Tendsto
      (fun j:ℕ ↦
        (((j + 1:ℕ):ℝ) ^
          (dep +
            deK)))
      atTop (𝓝 0) := by
  let η:ℝ :=
    -(dep + deK)
  have hη:0 < η := by
    dsimp [η]
    linarith [tmL]
  have ht:=tendsto_rpow_neg_atTop hη
  have hcD :
      Tendsto (fun j:ℕ ↦ (((j + 1:ℕ):ℝ)))
        atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have heq :
      -η =
        dep + deK := by
    dsimp [η]
    ring
  rw [← heq]
  exact ht.comp hcD
theorem tmP :
    Tendsto
      (fun j:ℕ ↦
        ((((j + 1:ℕ):ℝ) ^ 2) /
          (((j + 1:ℕ):ℝ) ^ 8)))
      atTop (𝓝 0) := by
  have ht:=tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 6)
  have hcD :
      Tendsto (fun j:ℕ ↦ (((j + 1:ℕ):ℝ)))
        atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  refine (ht.comp hcD).congr' ?_
  filter_upwards with j
  simpa using tlm j
theorem tmQ
    (L:ℕ) (Kb:ℝ) (hL:17 ≤ L)
    {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ N:ℕ in atTop,∀ M:ℕ,
      (∑ j ∈ dfa L N M,
        deW
          L N Kb (ddY L) j) ≤
        ε * (N:ℝ) := by
  let CM:ℝ :=
    deX Kb (ddY L) *
      log (L:ℝ) ^
        (-den +
          dem) *
      dfd
  let CE:ℝ :=
    deY Kb (ddY L) *
      log (L:ℝ) ^ (-den)
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hCM:0 < CM := by
    dsimp [CM]
    exact mul_pos
      (mul_pos (tmv _ _)
        (Real.rpow_pos_of_pos hgz _))
      tmM
  have hCE:0 < CE := by
    dsimp [CE]
    exact mul_pos (tmw _ _)
      (Real.rpow_pos_of_pos hgz _)
  have haI:(0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hhz :
      ∀ᶠ j:ℕ in atTop,
        (((j + 1:ℕ):ℝ) ^
          (dep +
            deK)) <
          ε / (2 * (L:ℝ) * CM) :=
    (tendsto_order.1 tmO).2
      _ (div_pos hε (mul_pos (mul_pos (by norm_num) haI) hCM))
  have hdV :
      ∀ᶠ j:ℕ in atTop,
        ((((j + 1:ℕ):ℝ) ^ 2) /
          (((j + 1:ℕ):ℝ) ^ 8)) <
          ε / (2 * (L:ℝ) * CE) :=
    (tendsto_order.1 tmP).2
      _ (div_pos hε (mul_pos (mul_pos (by norm_num) haI) hCE))
  have hkx:=tmN
  rcases tmK with ⟨HS,hax,hHS⟩
  rcases eventually_atTop.1 hhz with ⟨HM,hHM⟩
  rcases eventually_atTop.1 hdV with ⟨HE,hHE⟩
  rcases eventually_atTop.1 hkx with ⟨HP,hHP⟩
  let J:ℕ:=max HS (max HM (max HE HP))
  filter_upwards
    [eventually_ge_atTop (L * ddG J ^ 2)] with N hN
  intro M
  let s:=dfa L N M
  have hjK :
      ∀ j ∈ s,
        deW
            L N Kb (ddY L) j ≤
          (ε / (L:ℝ)) * (N:ℝ) := by
    intro j hj
    have hj':=hj
    dsimp [s] at hj'
    rw [dfa,mem_filter] at hj'
    have hJj :
        J < j :=
      tmE
        hj'.2.2.2 hN
    have hSj:HS ≤ j :=
      (le_max_left HS (max HM (max HE HP))).trans hJj.le
    have hMj:HM ≤ j :=
      (le_max_left HM (max HE HP)).trans
        ((le_max_right HS (max HM (max HE HP))).trans hJj.le)
    have hEj:HE ≤ j :=
      (le_max_left HE HP).trans
        ((le_max_right HM (max HE HP)).trans
          ((le_max_right HS (max HM (max HE HP))).trans hJj.le))
    have hPj:HP ≤ j :=
      (le_max_right HE HP).trans
        ((le_max_right HM (max HE HP)).trans
          ((le_max_right HS (max HM (max HE HP))).trans hJj.le))
    have hlE :=
      tmJ
        (L:=L) (N:=N) (j:=j)
        (Kb:=Kb) (Ko:=ddY L)
        (by omega) (hax.trans hSj) (hHS j hSj).1 (hHS j hSj).2
    have hhw:=hHP j hPj
    have hhA:=(hHM j hMj).le
    have hdW:=(hHE j hEj).le
    have hN0:0 ≤ (N:ℝ):=Nat.cast_nonneg N
    have hht :
        dfb L N Kb (ddY L) j ≤
          (ε / (2 * (L:ℝ))) * (N:ℝ) := by
      calc
        dfb L N Kb (ddY L) j
            =
          ((N:ℝ) *
            (deX Kb (ddY L) *
              log (L:ℝ) ^
                (-den +
                  dem))) *
            (log (ddG j:ℝ) ^
                dep *
              deg j ^ (2:ℝ)) := by
          unfold dfb
          ring
        _ ≤
          ((N:ℝ) *
            (deX Kb (ddY L) *
              log (L:ℝ) ^
                (-den +
                  dem))) *
            (dfd *
              (((j + 1:ℕ):ℝ) ^
                (dep +
                  deK))) := by
          apply mul_le_mul_of_nonneg_left hhw
          exact mul_nonneg hN0
            (mul_nonneg
              (tmv _ _).le
              (Real.rpow_nonneg hgz.le _))
        _ =
          (N:ℝ) * CM *
            (((j + 1:ℕ):ℝ) ^
              (dep +
                deK)) := by
          dsimp [CM]
          ring
        _ ≤
          (N:ℝ) * CM *
            (ε / (2 * (L:ℝ) * CM)) :=
          mul_le_mul_of_nonneg_left hhA
            (mul_nonneg hN0 hCM.le)
        _ = (ε / (2 * (L:ℝ))) * (N:ℝ) := by
          field_simp [hCM.ne',haI.ne']
    have hdP :
        dfc L N Kb (ddY L) j ≤
          (ε / (2 * (L:ℝ))) * (N:ℝ) := by
      calc
        dfc L N Kb (ddY L) j =
            (N:ℝ) * CE *
              ((((j + 1:ℕ):ℝ) ^ 2) /
                (((j + 1:ℕ):ℝ) ^ 8)) := by
          unfold dfc
          dsimp [CE]
          ring
        _ ≤
            (N:ℝ) * CE *
              (ε / (2 * (L:ℝ) * CE)) :=
          mul_le_mul_of_nonneg_left hdW
            (mul_nonneg hN0 hCE.le)
        _ = (ε / (2 * (L:ℝ))) * (N:ℝ) := by
          field_simp [hCE.ne',haI.ne']
    calc
      _ ≤ dfb L N Kb (ddY L) j +
          dfc L N Kb (ddY L) j:=hlE
      _ ≤
          (ε / (2 * (L:ℝ))) * (N:ℝ) +
            (ε / (2 * (L:ℝ))) * (N:ℝ) :=
        add_le_add hht hdP
      _ = (ε / (L:ℝ)) * (N:ℝ) := by ring
  have hnr :=
    Finset.sum_le_card_nsmul s _
      ((ε / (L:ℝ)) * (N:ℝ)) hjK
  have hcB:s.card ≤ L := by
    dsimp [s]
    exact tmG L N M
  have hog :
      0 ≤ (ε / (L:ℝ)) * (N:ℝ) :=
    mul_nonneg (div_nonneg hε.le haI.le) (Nat.cast_nonneg N)
  calc
    (∑ j ∈ dfa L N M,
        deW L N Kb (ddY L) j)
        ≤ s.card • ((ε / (L:ℝ)) * (N:ℝ)):=hnr
    _ = (s.card:ℝ) * ((ε / (L:ℝ)) * (N:ℝ)) := by simp
    _ ≤ (L:ℝ) * ((ε / (L:ℝ)) * (N:ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcB) hog
    _ = ε * (N:ℝ) := by
      field_simp [haI.ne']
def dfe (Kb:ℝ):ℝ :=
  8 *
    (ddV ^ Kb *
      (5:ℝ) ^ den) *
    des
theorem tmR (Kb:ℝ) :
    0 < dfe Kb := by
  unfold dfe
  positivity [tjv,
    tkS]
theorem tmS (Kb Ko:ℝ) :
    deX Kb Ko =
      dfe Kb *
        ddW ^ Ko := by
  unfold deX dfe
    det₀
  ring
def dff (Kb:ℝ):ℝ :=
  9 *
    (ddV ^ Kb *
      (5:ℝ) ^ den)
theorem tmT (Kb:ℝ) :
    0 < dff Kb := by
  unfold dff
  positivity [tjv]
theorem tmU (Kb Ko:ℝ) :
    deY Kb Ko =
      dff Kb *
        ddW ^ Ko := by
  unfold deY dff
    det₀
  ring
def dfg (Kb:ℝ):ℝ :=
  dfe Kb *
    dfd *
    (1 / (2 * log 2)) ^
      (dep + deK)
theorem tmV (Kb:ℝ) :
    0 < dfg Kb := by
  unfold dfg
  exact mul_pos
    (mul_pos (tmR Kb)
      tmM)
    (Real.rpow_pos_of_pos
      (by positivity [log_pos (by norm_num:(1:ℝ) < 2)]) _)
def dfh (Kb:ℝ):ℝ :=
  dff Kb *
    (1 / (2 * log 2)) ^ (-6:ℝ)
theorem tmW (Kb:ℝ) :
    0 < dfh Kb := by
  unfold dfh
  exact mul_pos (tmT Kb)
    (Real.rpow_pos_of_pos
      (by positivity [log_pos (by norm_num:(1:ℝ) < 2)]) _)
theorem tmX
    (Kb D:ℝ) (hD:0 < D) :
    ∀ᶠ L:ℕ in atTop,
      dfg Kb *
          ddW ^ ddY L *
          log (L:ℝ) ^ (-2 + deK) ≤
        E7.roughDensity L / (16 * D) := by
  let η:ℝ :=
    2 - ddX * log ddW -
      deK
  have hη:1 < η := by
    dsimp [η]
    linarith [tlE]
  have hbR :=
    tjC
      (C:=dfg Kb)
      (D:=16 * D) (η:=η) (m:=0)
      (tmV Kb).le
      (mul_pos (by norm_num) hD) hη
  filter_upwards [hbR,eventually_ge_atTop 3] with L hch hL
  have haK:(1:ℝ) < L := by
    exact_mod_cast (show 1 < L by omega)
  have hgz:0 < log (L:ℝ):=log_pos haK
  rw [ddY,tjA
    (by linarith [tjw]) haK]
  have hcO :
      log (L:ℝ) ^
            (ddX * log ddW) *
          log (L:ℝ) ^ (-2 + deK) =
        log (L:ℝ) ^ (-η) := by
    rw [← Real.rpow_add hgz]
    congr 1
    dsimp [η]
    ring
  calc
    _ =
      dfg Kb *
        (log (L:ℝ) ^
            (ddX * log ddW) *
          log (L:ℝ) ^ (-2 + deK)) := by ring
    _ =
      dfg Kb *
        log (L:ℝ) ^ (-η) := by rw [hcO]
    _ =
      dfg Kb *
        log (L:ℝ) ^ (-η) *
        log (log (L:ℝ)) ^ (0:ℝ) := by
      rw [Real.rpow_zero,mul_one]
    _ ≤ _:=hch
theorem tmY
    (Kb D:ℝ) (hD:0 < D) :
    ∀ᶠ L:ℕ in atTop,
      dfh Kb *
          ddW ^ ddY L *
          log (L:ℝ) ^
            (-den - 6) ≤
        E7.roughDensity L / (16 * D) := by
  let η:ℝ :=
    den + 6 -
      ddX * log ddW
  have hη:1 < η := by
    dsimp [η]
    linarith [tlL]
  have hbR :=
    tjC
      (C:=dfh Kb)
      (D:=16 * D) (η:=η) (m:=0)
      (tmW Kb).le
      (mul_pos (by norm_num) hD) hη
  filter_upwards [hbR,eventually_ge_atTop 3] with L hch hL
  have haK:(1:ℝ) < L := by
    exact_mod_cast (show 1 < L by omega)
  have hgz:0 < log (L:ℝ):=log_pos haK
  rw [ddY,tjA
    (by linarith [tjw]) haK]
  have hcO :
      log (L:ℝ) ^
            (ddX * log ddW) *
          log (L:ℝ) ^
            (-den - 6) =
        log (L:ℝ) ^ (-η) := by
    rw [← Real.rpow_add hgz]
    congr 1
    dsimp [η]
    ring
  calc
    _ =
      dfh Kb *
        (log (L:ℝ) ^
            (ddX * log ddW) *
          log (L:ℝ) ^
            (-den - 6)) := by ring
    _ =
      dfh Kb *
        log (L:ℝ) ^ (-η) := by rw [hcO]
    _ =
      dfh Kb *
        log (L:ℝ) ^ (-η) *
        log (log (L:ℝ)) ^ (0:ℝ) := by
      rw [Real.rpow_zero,mul_one]
    _ ≤ _:=hch
theorem tmZ
    (Kb D:ℝ) (hD:0 < D) :
    ∀ᶠ L:ℕ in atTop,∀ N M:ℕ,
      (∑ j ∈ deZ L M,
        deW
          L N Kb (ddY L) j) ≤
        (N:ℝ) * E7.roughDensity L / (2 * D) := by
  rcases tmK with ⟨HS,hax,hHS⟩
  rcases eventually_atTop.1
      tmN with ⟨HP,hHP⟩
  let H:ℕ:=max HS HP
  filter_upwards
    [tmX Kb D hD,
      tmY Kb D hD,
      eventually_ge_atTop (2 ^ 9),
      eventually_ge_atTop 17,
      tlG (max H 1)] with
      L hhv hdR haE haD hmZ
  intro N M
  have hL3:3 ≤ L := by omega
  have hgF:9 ≤ Nat.log 2 L := by
    have h :=
      Nat.log_mono_right (b:=2) haE
    rw [Nat.log_pow (by norm_num:1 < 2)] at h
    exact h
  have hnb:H ≤ deL L :=
    (le_max_left H 1).trans hmZ
  have hna:1 ≤ deL L :=
    (le_max_right H 1).trans hmZ
  have hgK :=
    tlH hL3 hgF
  have hgz:0 < log (L:ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  have hlA :
      0 < log (L:ℝ) / (2 * log 2) := by
    positivity [log_pos (by norm_num:(1:ℝ) < 2)]
  have hfo:0 < (1 / (2 * log 2):ℝ) := by
    positivity [log_pos (by norm_num:(1:ℝ) < 2)]
  let s:=deZ L M
  have hjK :
      ∀ j ∈ s,
        deW
            L N Kb (ddY L) j ≤
          (N:ℝ) *
              (E7.roughDensity L / (16 * D)) +
            (N:ℝ) *
              (E7.roughDensity L / (16 * D)) := by
    intro j hj
    have hj':=hj
    dsimp [s] at hj'
    rw [deZ,mem_filter] at hj'
    have hih:=hj'.2.2
    have hni :
        deL L ≤ j :=
      tlF hih
    have hHj:H ≤ j:=hnb.trans hni
    have hSj:HS ≤ j:=(le_max_left HS HP).trans hHj
    have hPj:HP ≤ j:=(le_max_right HS HP).trans hHj
    have hlE :=
      tmJ
        (L:=L) (N:=N) (j:=j)
        (Kb:=Kb) (Ko:=ddY L)
        hL3 (hax.trans hSj) (hHS j hSj).1 (hHS j hSj).2
    let r:ℝ :=
      dep + deK
    have hr:r < 0 := by
      dsimp [r]
      exact tmL
    have hnh :
        (0:ℝ) < deL L := by
      exact_mod_cast (show 0 < deL L by omega)
    have hnc :
        (deL L:ℝ) ≤
          (((j + 1:ℕ):ℝ)) := by
      exact_mod_cast (show deL L ≤ j + 1 by omega)
    have hfJ :
        (((j + 1:ℕ):ℝ) ^ r) ≤
          (deL L:ℝ) ^ r :=
      Real.rpow_le_rpow_of_nonpos hnh hnc hr.le
    have hnd :
        (deL L:ℝ) ^ r ≤
          (1 / (2 * log 2)) ^ r *
            log (L:ℝ) ^ r := by
      have hbF :=
        Real.rpow_le_rpow_of_nonpos
          hlA hgK hr.le
      calc
        _ ≤ (log (L:ℝ) / (2 * log 2)) ^ r:=hbF
        _ =
            (1 / (2 * log 2)) ^ r *
              log (L:ℝ) ^ r := by
          rw [show log (L:ℝ) / (2 * log 2) =
              (1 / (2 * log 2)) * log (L:ℝ) by ring,
            Real.mul_rpow hfo.le hgz.le]
    have hkx :
        log (ddG j:ℝ) ^ dep *
            deg j ^ (2:ℝ) ≤
          dfd *
            ((1 / (2 * log 2)) ^ r *
              log (L:ℝ) ^ r) := by
      calc
        _ ≤ dfd *
            (((j + 1:ℕ):ℝ) ^ r) := by
          simpa [r] using hHP j hPj
        _ ≤ dfd *
            ((deL L:ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hfJ
            tmM.le
        _ ≤ dfd *
            ((1 / (2 * log 2)) ^ r *
              log (L:ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hnd
            tmM.le
    have hdS :
        ((((j + 1:ℕ):ℝ) ^ 2) /
            (((j + 1:ℕ):ℝ) ^ 8)) ≤
          (1 / (2 * log 2)) ^ (-6:ℝ) *
            log (L:ℝ) ^ (-6:ℝ) := by
      have hfK :
          (((j + 1:ℕ):ℝ) ^ (-6:ℝ)) ≤
            (deL L:ℝ) ^ (-6:ℝ) :=
        Real.rpow_le_rpow_of_nonpos hnh hnc (by norm_num)
      have hnf :
          (deL L:ℝ) ^ (-6:ℝ) ≤
            (1 / (2 * log 2)) ^ (-6:ℝ) *
              log (L:ℝ) ^ (-6:ℝ) := by
        have hbF :=
          Real.rpow_le_rpow_of_nonpos
            hlA hgK (by norm_num:(-6:ℝ) ≤ 0)
        calc
          _ ≤ (log (L:ℝ) / (2 * log 2)) ^ (-6:ℝ):=hbF
          _ =
              (1 / (2 * log 2)) ^ (-6:ℝ) *
                log (L:ℝ) ^ (-6:ℝ) := by
            rw [show log (L:ℝ) / (2 * log 2) =
                (1 / (2 * log 2)) * log (L:ℝ) by ring,
              Real.mul_rpow hfo.le hgz.le]
      calc
        _ = (((j + 1:ℕ):ℝ) ^ (-6:ℝ)) := by
          simpa using (tlm j).symm
        _ ≤ _:=hfK.trans hnf
    have hht :
        dfb L N Kb (ddY L) j ≤
          (N:ℝ) *
            (dfg Kb *
              ddW ^ ddY L *
              log (L:ℝ) ^
                (-2 + deK)) := by
      calc
        _ =
          (deX Kb (ddY L) * (N:ℝ) *
            log (L:ℝ) ^
              (-den +
                dem)) *
            (log (ddG j:ℝ) ^
                dep *
              deg j ^ (2:ℝ)) := by
          unfold dfb
          ring
        _ ≤
          (deX Kb (ddY L) * (N:ℝ) *
            log (L:ℝ) ^
              (-den +
                dem)) *
            (dfd *
              ((1 / (2 * log 2)) ^ r *
                log (L:ℝ) ^ r)) := by
          apply mul_le_mul_of_nonneg_left hkx
          exact mul_nonneg
            (mul_nonneg
              (tmv _ _).le
              (Nat.cast_nonneg N))
            (Real.rpow_nonneg hgz.le _)
        _ =
          deX Kb (ddY L) * (N:ℝ) *
            log (L:ℝ) ^
              (-den +
                dem) *
            (dfd *
              ((1 / (2 * log 2)) ^ r *
                log (L:ℝ) ^ r)) := by
          ring
        _ = _ := by
          rw [tmS]
          unfold dfg
          dsimp [r]
          have hiK :
              -den +
                    dem +
                  (dep +
                    deK) =
                -2 + deK := by
            unfold dep
            calc
              _ =
                  del +
                    dem +
                    deK := by ring
              _ = -2 + deK := by
                rw [tkK]
          have hgy :
              log (L:ℝ) ^
                    (-den +
                      dem) *
                  log (L:ℝ) ^
                    (dep +
                      deK) =
                log (L:ℝ) ^
                  (-2 + deK) := by
            rw [← Real.rpow_add hgz,hiK]
          rw [show
            dfe Kb *
                  ddW ^ ddY L * (N:ℝ) *
                  log (L:ℝ) ^
                    (-den +
                      dem) *
                  (dfd *
                    ((1 / (2 * log 2)) ^
                        (dep +
                          deK) *
                      log (L:ℝ) ^
                        (dep +
                          deK))) =
                (dfe Kb *
                  ddW ^ ddY L * (N:ℝ) *
                  dfd *
                  (1 / (2 * log 2)) ^
                    (dep +
                      deK)) *
                  (log (L:ℝ) ^
                      (-den +
                        dem) *
                    log (L:ℝ) ^
                      (dep +
                        deK)) by ring,
            hgy]
          ring
    have hdP :
        dfc L N Kb (ddY L) j ≤
          (N:ℝ) *
            (dfh Kb *
              ddW ^ ddY L *
              log (L:ℝ) ^
                (-den - 6)) := by
      calc
        _ ≤
          deY Kb (ddY L) * (N:ℝ) *
            log (L:ℝ) ^ (-den) *
            ((1 / (2 * log 2)) ^ (-6:ℝ) *
              log (L:ℝ) ^ (-6:ℝ)) := by
          unfold dfc
          apply mul_le_mul_of_nonneg_left hdS
          exact mul_nonneg
            (mul_nonneg
              (tmw _ _).le
              (Nat.cast_nonneg N))
            (Real.rpow_nonneg hgz.le _)
        _ = _ := by
          rw [tmU]
          unfold dfh
          have hgy :
              log (L:ℝ) ^ (-den) *
                  log (L:ℝ) ^ (-6:ℝ) =
                log (L:ℝ) ^
                  (-den - 6) := by
            rw [← Real.rpow_add hgz]
            congr 1
          rw [show
            dff Kb *
                  ddW ^ ddY L * (N:ℝ) *
                  log (L:ℝ) ^
                    (-den) *
                  ((1 / (2 * log 2)) ^ (-6:ℝ) *
                    log (L:ℝ) ^ (-6:ℝ)) =
                (dff Kb *
                  ddW ^ ddY L * (N:ℝ) *
                  (1 / (2 * log 2)) ^ (-6:ℝ)) *
                  (log (L:ℝ) ^
                      (-den) *
                    log (L:ℝ) ^ (-6:ℝ)) by ring,
            hgy]
          ring
    have hN0:0 ≤ (N:ℝ):=Nat.cast_nonneg N
    calc
      _ ≤ dfb L N Kb (ddY L) j +
          dfc L N Kb (ddY L) j:=hlE
      _ ≤
          (N:ℝ) *
              (dfg Kb *
                ddW ^ ddY L *
                log (L:ℝ) ^
                  (-2 + deK)) +
            (N:ℝ) *
              (dfh Kb *
                ddW ^ ddY L *
                log (L:ℝ) ^
                  (-den - 6)) :=
        add_le_add hht hdP
      _ ≤
          (N:ℝ) *
              (E7.roughDensity L / (16 * D)) +
            (N:ℝ) *
              (E7.roughDensity L / (16 * D)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hhv hN0)
          (mul_le_mul_of_nonneg_left hdR hN0)
  have hnr :=
    Finset.sum_le_card_nsmul s _
      ((N:ℝ) * (E7.roughDensity L / (16 * D)) +
        (N:ℝ) * (E7.roughDensity L / (16 * D))) hjK
  have hcB:s.card ≤ 4 := by
    dsimp [s]
    exact tmC L M
  have hog :
      0 ≤
        (N:ℝ) * (E7.roughDensity L / (16 * D)) +
          (N:ℝ) * (E7.roughDensity L / (16 * D)) := by
    positivity [E7.roughDensity_pos hL3]
  calc
    (∑ j ∈ deZ L M,
        deW L N Kb (ddY L) j)
        ≤ s.card •
          ((N:ℝ) * (E7.roughDensity L / (16 * D)) +
            (N:ℝ) * (E7.roughDensity L / (16 * D))) :=
      hnr
    _ = (s.card:ℝ) *
          ((N:ℝ) * (E7.roughDensity L / (16 * D)) +
            (N:ℝ) * (E7.roughDensity L / (16 * D))) := by
      simp only [nsmul_eq_mul]
    _ ≤ (4:ℝ) *
          ((N:ℝ) * (E7.roughDensity L / (16 * D)) +
            (N:ℝ) * (E7.roughDensity L / (16 * D))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcB) hog
    _ = (N:ℝ) * E7.roughDensity L / (2 * D) := by
      field_simp [hD.ne']
      <;> ring
theorem tna
    (Kb D:ℝ) (hD:0 < D) :
    ∀ᶠ L:ℕ in atTop,∀ᶠ N:ℕ in atTop,∀ M:ℕ,
      (∑ j ∈ range M,
        deW
          L N Kb (ddY L) j) ≤
        (N:ℝ) * E7.roughDensity L / D := by
  filter_upwards
    [tmZ Kb D hD,
      eventually_ge_atTop 17] with L hoy hL
  have hL3:3 ≤ L := by omega
  have hε :
      0 < E7.roughDensity L / (2 * D) :=
    div_pos (E7.roughDensity_pos hL3)
      (mul_pos (by norm_num) hD)
  filter_upwards
    [tmQ
      L Kb hL hε] with N hlR
  intro M
  rw [tmI hL]
  calc
    (∑ j ∈ deZ L M,
        deW L N Kb (ddY L) j) +
        ∑ j ∈ dfa L N M,
          deW L N Kb (ddY L) j
        ≤
      (N:ℝ) * E7.roughDensity L / (2 * D) +
        (E7.roughDensity L / (2 * D)) * (N:ℝ) :=
      add_le_add (hoy N M) (hlR M)
    _ = (N:ℝ) * E7.roughDensity L / D := by
      field_simp [hD.ne']
      <;> ring
theorem tnb
    (Kb:ℝ) :
    ∀ᶠ L:ℕ in atTop,∀ᶠ N:ℕ in atTop,∀ M:ℕ,
      (∑ j ∈ range M,
        deW
          L N Kb (ddY L) j) ≤
        (N:ℝ) * E7.roughDensity L / 512 := by
  simpa using
    (tna
      Kb (512:ℝ) (by norm_num))
end
end E7.An

-- FinalThresholds
namespace E7.An
open Real
noncomputable section
theorem tnc
    {ρ C:ℝ} (hρ:0 < ρ) (hC:0 ≤ C) :
    ∃ N₀:ℕ,∀ N ≥ N₀,C ≤ (N:ℝ) * ρ := by
  obtain ⟨N₀,hN₀⟩:=exists_nat_ge (C / ρ)
  refine ⟨N₀,fun N hN ↦ ?_⟩
  have hcD:(N₀:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hlv:C / ρ ≤ (N:ℝ):=hN₀.trans hcD
  exact (div_le_iff₀ hρ).mp hlv
theorem tnd
    {L:ℕ} (hL:3 ≤ L) {D:ℝ} (hD:0 < D) :
    ∃ N₀:ℕ,∀ N ≥ N₀,
      (1:ℝ) ≤ (N:ℝ) * E7.roughDensity L / D := by
  have hρD:0 < E7.roughDensity L / D :=
    div_pos (E7.roughDensity_pos hL) hD
  obtain ⟨N₀,hN₀⟩ :=
    tnc hρD
      (by norm_num:(0:ℝ) ≤ 1)
  refine ⟨N₀,fun N hN ↦ ?_⟩
  simpa [div_eq_mul_inv,mul_assoc] using hN₀ N hN
end
end E7.An

-- MixedFinalSummation
namespace E7.An
open Filter Finset Real
open scoped BigOperators
noncomputable section
theorem eventually_exists_forall_sum_mixedRefined_add_one_le_roughDensity
    (Kb:ℝ) :
    ∀ᶠ L:ℕ in atTop,
      ∃ N₀:ℕ,∀ N ≥ N₀,
        (∑ j ∈ range (Nat.log 2 N + 1),
          ddS
            L N dbu Kb
              dbw (ddY L)
              ddV ddW j) + 1 ≤
          (N:ℝ) * E7.roughDensity L / 64 := by
  obtain ⟨J,hdl⟩ :=
    tmm
  filter_upwards
    [tmo
        Kb (512:ℝ) (by norm_num),
      tmq
        Kb (512:ℝ) (by norm_num),
      tmr
        Kb (512:ℝ) (by norm_num),
      tnb Kb,
      tly J Kb,
      eventually_ge_atTop 17] with
      L hcv hdP hok hci hkk hL
  have hL3:3 ≤ L := by omega
  rcases eventually_atTop.1 hok with ⟨Nt,hNt⟩
  rcases eventually_atTop.1 hci with ⟨Nb,hNb⟩
  obtain ⟨No,hNo⟩ :=
    tnd
      hL3 (D:=(512:ℝ)) (by norm_num)
  let N₀:ℕ:=max Nt (max Nb (max No (max (2 ^ J) 2)))
  refine ⟨N₀,?_⟩
  intro N hN
  have haZ:Nt ≤ N :=
    (le_max_left Nt (max Nb (max No (max (2 ^ J) 2)))).trans hN
  have haT:Nb ≤ N :=
    (le_trans (le_max_left Nb (max No (max (2 ^ J) 2)))
      (le_max_right Nt (max Nb (max No (max (2 ^ J) 2))))).trans hN
  have haW:No ≤ N :=
    (le_trans (le_max_left No (max (2 ^ J) 2))
      (le_trans (le_max_right Nb (max No (max (2 ^ J) 2)))
        (le_max_right Nt
          (max Nb (max No (max (2 ^ J) 2)))))).trans hN
  have hjV:2 ^ J ≤ N :=
    (le_trans (le_max_left (2 ^ J) 2)
      (le_trans (le_max_right No (max (2 ^ J) 2))
        (le_trans (le_max_right Nb (max No (max (2 ^ J) 2)))
          (le_max_right Nt
            (max Nb (max No (max (2 ^ J) 2))))))).trans hN
  let M:ℕ:=Nat.log 2 N + 1
  have hJM:J ≤ M := by
    dsimp [M]
    exact (Nat.le_log_of_pow_le (by norm_num) hjV).trans
      (Nat.le_add_right _ _)
  have hoH :
      (∑ j ∈ range M,
        deH
          L N Kb (ddY L) j) ≤
        (∑ j ∈ range M,
          deO
            L N Kb (ddY L) j) +
        ∑ j ∈ range M,
          deW
            L N Kb (ddY L) j := by
    have hmW :
        (∑ j ∈ range M,
          deH
            L N Kb (ddY L) j) =
          (∑ j ∈ range J,
            deH
              L N Kb (ddY L) j) +
          ∑ j ∈ Ico J M,
            deH
              L N Kb (ddY L) j :=
      (sum_range_add_sum_Ico _ hJM).symm
    have hnP :=
      hdl J le_rfl L N M Kb (ddY L)
    have hom :
        (∑ j ∈ Ico J M,
          deO
            L N Kb (ddY L) j) ≤
          ∑ j ∈ range M,
            deO
              L N Kb (ddY L) j := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact mem_range.mpr (mem_Ico.mp hj).2
      · intro j hfu hfD
        exact tlW hL3
    have hck :
        (∑ j ∈ Ico J M,
          deW
            L N Kb (ddY L) j) ≤
          ∑ j ∈ range M,
            deW
              L N Kb (ddY L) j := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact mem_range.mpr (mem_Ico.mp hj).2
      · intro j hfu hfD
        exact tmy hL3
    calc
      (∑ j ∈ range M,
          deH
            L N Kb (ddY L) j) =
        (∑ j ∈ range J,
          deH
            L N Kb (ddY L) j) +
        ∑ j ∈ Ico J M,
          deH
            L N Kb (ddY L) j:=hmW
      _ =
        ∑ j ∈ Ico J M,
          deH
            L N Kb (ddY L) j := by
          rw [hkk N,zero_add]
      _ =
        (∑ j ∈ Ico J M,
          deO
            L N Kb (ddY L) j) +
        ∑ j ∈ Ico J M,
          deW
            L N Kb (ddY L) j:=hnP
      _ ≤
        (∑ j ∈ range M,
          deO
            L N Kb (ddY L) j) +
        ∑ j ∈ range M,
          deW
            L N Kb (ddY L) j :=
        add_le_add hom hck
  have hlI :=
    tlx
      (L:=L) (N:=N) (M:=M)
      (Kb:=Kb) (Ko:=ddY L) hL3
  have hol:=hNt N haZ M
  have hcj:=hNb N haT M
  have hiG:=hNo N haW
  have hρ0:0 ≤ E7.roughDensity L :=
    (E7.roughDensity_pos hL3).le
  calc
    (∑ j ∈ range (Nat.log 2 N + 1),
        ddS
          L N dbu Kb
            dbw (ddY L)
            ddV ddW j) + 1 =
      (∑ j ∈ range M,
        ddS
          L N dbu Kb
            dbw (ddY L)
            ddV ddW j) + 1 := by
        rfl
    _ ≤
      ((∑ j ∈ range M,
          deB
            L N Kb (ddY L) j) +
        (∑ j ∈ range M,
          deD
            L N Kb (ddY L) j) +
        (∑ j ∈ range M,
          deO
            L N Kb (ddY L) j) +
        (∑ j ∈ range M,
          deW
            L N Kb (ddY L) j)) + 1 := by
      gcongr
      exact hlI.trans (by linarith [hoH])
    _ ≤
      ((N:ℝ) * E7.roughDensity L / 512 +
        (N:ℝ) * E7.roughDensity L / 512 +
        (N:ℝ) * E7.roughDensity L / 512 +
        (N:ℝ) * E7.roughDensity L / 512) +
        (N:ℝ) * E7.roughDensity L / 512 := by
      linarith [hcv N M,hdP N M,
        hol,hcj,hiG]
    _ ≤ (N:ℝ) * E7.roughDensity L / 64 := by
      have hx :
          0 ≤ (N:ℝ) * E7.roughDensity L :=
        mul_nonneg (Nat.cast_nonneg N) hρ0
      nlinarith
end
end E7.An

-- ConflictGlobal
namespace E1.An
open Filter Finset Real
open scoped BigOperators
noncomputable section
@[simp] theorem tnf (L:ℕ) :
    roughDensity L = E7.roughDensity L:=rfl
theorem tng
    (N L:ℕ) (Kh Kt Ah At:ℝ) (j:ℕ) :
    E7.An.ddp
        (conflictCoordinateSet N (headSource N L Ah Kh)
          (topSource N L At Kt)) dbJ j =
      dcS N L Kh Kt Ah At
        (E7.An.ddG j) := by
  ext q
  simp [E7.An.ddp,
    dcS,
    E7.An.ddG,Finset.mem_filter]
  tauto
theorem tnh
    (N L:ℕ) (Kh Kt Ah At:ℝ) :
    ((conflictCoordinateSet N (headSource N L Ah Kh)
      (topSource N L At Kt)).card:ℝ) ≤
      ∑ j ∈ range (Nat.log 2 N + 1),
        ((dcS N L Kh Kt Ah At
          (E7.An.ddG j)).card:ℝ) := by
  let S:=conflictCoordinateSet N (headSource N L Ah Kh)
    (topSource N L At Kt)
  have hjO:∀ q ∈ S,1 ≤ dbJ q := by
    intro q hq
    exact (tex.mp hq).2.2.1
  have hoI:∀ q ∈ S,dbJ q ≤ N := by
    intro q hq
    exact (tex.mp hq).2.2.2.1
  simpa only [S,tng] using
    (E7.An.tiw
      (S:=S) (coord:=dbJ) hjO hoI)
theorem card_badHeads_le_refinedScheduled_sum
    {L N:ℕ} {Kh:ℝ} (hL:17 ≤ L) :
    ((twoBadHeads (headSource N L dby Kh)
      (topSource N L topSlope (E7.An.ddY L))).card:ℝ) ≤
      ∑ j ∈ range (Nat.log 2 N + 1),
        E7.An.ddS
          L N E7.An.dbu Kh
            E7.An.dbw
            (E7.An.ddY L)
            E7.An.ddV
            E7.An.ddW j := by
  have hbP:=teC
    N L Kh (E7.An.ddY L) dby topSlope
  have hbO :
      ((twoBadHeads (headSource N L dby Kh)
        (topSource N L topSlope (E7.An.ddY L))).card:ℝ) ≤
        ((conflictCoordinateSet N (headSource N L dby Kh)
          (topSource N L topSlope (E7.An.ddY L))).card:ℝ) := by
    exact_mod_cast hbP
  refine hbO.trans ((tnh
    N L Kh (E7.An.ddY L) dby topSlope).trans ?_)
  apply sum_le_sum
  intro j hj
  exact card_conflictDyadicCoordinateSet_le_refinedScheduledBlock hL
theorem badHeads_budget_of_refined_sum
    {L N:ℕ} {Kh:ℝ} (hL:17 ≤ L)
    (hnp :
      (∑ j ∈ range (Nat.log 2 N + 1),
        E7.An.ddS
          L N E7.An.dbu Kh
            E7.An.dbw
            (E7.An.ddY L)
            E7.An.ddV
            E7.An.ddW j) + 1 ≤
        (N:ℝ) * E7.roughDensity L / 64) :
    ((twoBadHeads (headSource N L dby Kh)
      (topSource N L topSlope (E7.An.ddY L))).card:ℝ) ≤
      (N:ℝ) * roughDensity L / 48 := by
  have hcB:=card_badHeads_le_refinedScheduled_sum (L:=L) (N:=N)
    (Kh:=Kh) hL
  have hρ0:0 ≤ roughDensity L:=(roughDensity_pos L).le
  calc
    _ ≤ ∑ j ∈ range (Nat.log 2 N + 1),
        E7.An.ddS
          L N E7.An.dbu Kh
            E7.An.dbw
            (E7.An.ddY L)
            E7.An.ddV
            E7.An.ddW j:=hcB
    _ ≤ (∑ j ∈ range (Nat.log 2 N + 1),
        E7.An.ddS
          L N E7.An.dbu Kh
            E7.An.dbw
            (E7.An.ddY L)
            E7.An.ddV
            E7.An.ddW j) + 1 := by linarith
    _ ≤ (N:ℝ) * E7.roughDensity L / 64:=hnp
    _ ≤ (N:ℝ) * roughDensity L / 48 := by
      rw [tnf]
      have hNρ:0 ≤ (N:ℝ) * E7.roughDensity L := by
        rw [← tnf]
        positivity
      nlinarith
theorem exists_eventualRoughThirdBudgets :
    ∃ L:ℕ,∃ Kh:ℝ,
      EventualRoughThirdBudgets L Kh
        (E7.An.ddY L) dby topSlope := by
  obtain ⟨Kh,hKh⟩:=teu
  have hdZ :=
    E7.An.eventually_exists_forall_sum_mixedRefined_add_one_le_roughDensity
      Kh
  have hea:=E7.An.tjE
  rcases (eventually_atTop.1 hdZ) with ⟨Lsum,haM⟩
  rcases (eventually_atTop.1 hea) with ⟨Ltop,haP⟩
  let L:=max (max Lsum Ltop) 17
  have haO:Lsum ≤ L :=
    (le_max_left Lsum Ltop).trans (le_max_left _ 17)
  have haQ:Ltop ≤ L :=
    (le_max_right Lsum Ltop).trans (le_max_left _ 17)
  have haD:17 ≤ L:=le_max_right _ _
  rcases haM L haO with ⟨Nsum,hnp⟩
  have how:=haP L haQ
  have hou:dbG L (E7.An.ddY L) := by
    unfold dbG
    rw [tnf]
    have hC0 :
        0 ≤ E7.An.dbs
          topSlope dbA :=
      E7.An.tdQ
        E7.An.tei
    have hjR :
        0 ≤ dbA ^ (-E7.An.ddY L) := by
      refine Real.rpow_nonneg ?_ _
      show (0:ℝ) ≤ E7.An.dbx
      linarith [E7.An.tef]
    have hoj :
        0 ≤ E7.An.dbs
          topSlope dbA *
          dbA ^ (-E7.An.ddY L) :=
      mul_nonneg hC0 hjR
    have hρ0:0 ≤ E7.roughDensity L :=
      (E7.roughDensity_pos (by omega)).le
    nlinarith
  let N₀:=max Nsum
    (max L (max 42 (168 * E7.An.das L)))
  refine ⟨L,Kh,N₀,?_⟩
  intro N hN
  have haY:Nsum ≤ N :=
    (le_max_left Nsum _).trans hN
  have hLN:L ≤ N :=
    (le_trans (le_max_left L _)
      (le_max_right Nsum _)).trans hN
  have haS:42 ≤ N := by
    have hai:42 ≤ max 42
        (168 * E7.An.das L) :=
      le_max_left _ _
    have hah:42 ≤ max L
        (max 42 (168 * E7.An.das L)) :=
      hai.trans (le_max_right _ _)
    exact (hah.trans (le_max_right _ _)).trans hN
  have hjv :
      168 * E7.An.das L ≤ N := by
    have hjG:168 * E7.An.das L ≤
        max 42 (168 * E7.An.das L) :=
      le_max_right _ _
    have hjD:168 * E7.An.das L ≤
        max L (max 42 (168 * E7.An.das L)) :=
      hjG.trans (le_max_right _ _)
    exact (hjD.trans (le_max_right _ _)).trans hN
  refine ⟨?_,?_,?_⟩
  · exact topSource_card_lower (by omega) hLN (by omega) hou
  · exact headSource_card_lower (by omega) hLN haS hjv hKh
  · exact badHeads_budget_of_refined_sum haD (hnp N haY)
theorem erdos301Conclusion_unconditional:Erdos301Conclusion := by
  rcases exists_eventualRoughThirdBudgets with ⟨L,Kh,hcu⟩
  exact erdos301Conclusion_of_eventual_budgets hcu
end
end E1.An
open OMA.S_oeis_a390394 Finset Filter

private theorem exceedsHalf (h : E1.Erdos301Conclusion) :
    ¬ (type_of% @OMA.S_oeis_a390394.main) := by
  obtain ⟨ε, hε, N, hN⟩ := h
  intro ht
  obtain ⟨n, hn, hn0, hlt⟩ := ((eventually_ge_atTop N).and
    ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds
      (show (1:ℝ)/2 < 1/2 + ε by linarith))))).exists
  obtain ⟨A, hA, ha, hsize⟩ := hN n hn
  have hg : good A := by
    intro x hx S hS he
    have hs := mem_powerset.mp hS
    have hx0 := (mem_Icc.mp (hA hx)).1
    have hcard : 2 ≤ S.card := by
      by_contra! hsmall
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [card_eq_zero.mp h0, sum_empty] at he
        exact (by positivity : 0 < (1:ℚ)/x).ne' he
      obtain ⟨b, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
      have hb := (mem_erase.mp (hs (mem_singleton_self b))).1
      rw [sum_singleton, one_div, one_div, inv_inj] at he
      exact hb (by exact_mod_cast he.symm)
    let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    have hi (i) := mem_erase.mp (hs (e i).property)
    refine ha S.card ⟨x, fun i => (e i).val, hx0, fun i =>
      (mem_Icc.mp (hA (hi i).2)).1, fun i => (hi i).1.symm,
      fun _ _ hij => e.injective (Subtype.ext hij), hcard, ?_⟩ ⟨hx, fun i => (hi i).2⟩
    simp only [one_div] at he
    unfold E1.reciprocal
    rw [he, ← sum_coe_sort S (fun b => (b : ℚ)⁻¹)]
    exact (e.sum_comp (fun b : ↥S => (b.val : ℚ)⁻¹)).symm
  have hc : A.card ≤ a n := le_sup (f := Finset.card)
    (mem_filter.mpr ⟨mem_powerset.mpr hA, hg⟩)
  exact (not_lt_of_ge ((le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    (hsize.trans (Nat.cast_le.mpr hc)))) hlt

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a390394.main) :=
  exceedsHalf E1.An.erdos301Conclusion_unconditional

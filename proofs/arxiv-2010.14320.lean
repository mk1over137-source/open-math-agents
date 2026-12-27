import OMAStatements.S_arxiv_2010_14320
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Probability.Independence.InfinitePi
/- Portions adapted, combined and modified from ZeroEvolution by XTT.
Copyright (c) 2026 XTT. All rights reserved.
Released under the Apache License 2.0, see LICENSE.
https://github.com/xttglobal/polynomial-zero-evolution/tree/3bec93e41ef402f05514fe8cdcbd0b581faffbc9
-/

-- LogKernel
noncomputable section
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace ZeroEvolution

def truncatedLogKernel (δ : ℝ) (z b : ℂ) : ℝ :=
  Real.log (max δ ‖z-b‖) - Real.log (max 1 ‖b‖)

theorem continuous_truncatedLogKernel {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun p : ℂ × ℂ => truncatedLogKernel δ p.1 p.2) := by
  unfold truncatedLogKernel
  apply Continuous.sub
  · exact (continuous_const.max (continuous_fst.sub continuous_snd).norm).log
      (fun _ => (lt_of_lt_of_le hδ (le_max_left _ _)).ne')
  · exact (continuous_const.max continuous_snd.norm).log
      (fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')

theorem norm_truncatedLogKernel {δ R : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ R) (b : ℂ) :
    ‖truncatedLogKernel δ z b‖ ≤ Real.log ((1 + R) / δ) := by
  let A := max δ ‖z-b‖
  let D := max 1 ‖b‖
  have hA : δ ≤ A := le_max_left _ _
  have hD : 1 ≤ D := le_max_left _ _
  have ha := hδ.trans_le hA
  have hd := zero_lt_one.trans_le hD
  have hR := (norm_nonneg z).trans hz
  have hc : 0 < (1+R)/δ := by positivity
  have hupper : A ≤ D * ((1+R)/δ) := by
    have h₁ : A ≤ D * (1+R) := by
      apply max_le
      · nlinarith [mul_nonneg (sub_nonneg.mpr hD) hR]
      · have := norm_sub_le z b
        have hb : ‖b‖ ≤ D := le_max_right _ _
        nlinarith [mul_nonneg (sub_nonneg.mpr hD) hR]
    have : 1+R ≤ (1+R)/δ := by
      apply (le_div_iff₀ hδ).2
      nlinarith [mul_nonneg hR (sub_nonneg.mpr hδ₁)]
    exact h₁.trans (mul_le_mul_of_nonneg_left this hd.le)
  have hlower : D ≤ A * ((1+R)/δ) := by
    rw [← mul_div_assoc, le_div_iff₀ hδ]
    have hb : ‖b‖ ≤ ‖z-b‖ + ‖z‖ := by
      simpa [dist_eq_norm, norm_sub_rev b z] using dist_triangle b z (0 : ℂ)
    by_cases h : ‖b‖ ≤ 1
    · rw [show D = 1 from max_eq_left h]
      nlinarith [mul_nonneg ha.le hR]
    · rw [show D = ‖b‖ from max_eq_right (le_of_not_ge h)]
      have hn : ‖z-b‖ ≤ A := le_max_right _ _
      calc ‖b‖ * δ ≤ (A + R) * δ :=
              mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = A * δ + R * δ := add_mul _ _ _
        _ ≤ A * 1 + R * A := add_le_add
              (mul_le_mul_of_nonneg_left hδ₁ ha.le) (mul_le_mul_of_nonneg_left hA hR)
        _ = A * (1+R) := by ring
  change |Real.log A - Real.log D| ≤ _
  apply abs_le.mpr
  constructor
  · have h := Real.log_le_log hd hlower
    rw [Real.log_mul ha.ne' hc.ne'] at h
    linarith
  · have h := Real.log_le_log ha hupper
    rw [Real.log_mul hd.ne' hc.ne'] at h
    linarith

theorem truncated_potential_weak_limit {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {μs : ℕ → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ}
    (hμ : Tendsto μs atTop (𝓝 μ)) (z : ℂ) :
    Tendsto (fun n => ∫ b, truncatedLogKernel δ z b ∂(μs n : Measure ℂ))
      atTop (𝓝 (∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ))) := by
  let f : ℂ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _
    ((continuous_truncatedLogKernel hδ).comp (continuous_const.prodMk continuous_id))
    (Real.log ((1+‖z‖)/δ)) (norm_truncatedLogKernel hδ hδ₁ le_rfl)
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f

theorem truncated_potential_integrableOn {δ R : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (ν : FiniteMeasure ℂ) : IntegrableOn
      (fun z => ∫ b, truncatedLogKernel δ z b ∂(ν : Measure ℂ)) (Metric.closedBall (0 : ℂ) R) := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  apply (integrable_const (Real.log ((1+R)/δ) * (ν.mass : ℝ))).mono'
    ((continuous_truncatedLogKernel hδ).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall] with z hz
  apply norm_integral_le_of_norm_le_const
  apply ae_of_all
  exact norm_truncatedLogKernel hδ hδ₁ (by simpa [Metric.mem_closedBall] using hz)

theorem truncated_potential_local_L1 {δ R : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hR : 0 ≤ R) {μs : ℕ → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ}
    (hμ : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      ‖(∫ b, truncatedLogKernel δ z b ∂(μs n : Measure ℂ)) -
        ∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ)‖) atTop (𝓝 0) := by
  let P (ν : FiniteMeasure ℂ) (z : ℂ) := ∫ b, truncatedLogKernel δ z b ∂(ν : Measure ℂ)
  let C := Real.log ((1+R)/δ)
  have hC : 0 ≤ C := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have hmeas (ν : FiniteMeasure ℂ) : StronglyMeasurable (P ν) :=
    (continuous_truncatedLogKernel hδ).stronglyMeasurable.integral_prod_right'
  have hbound (ν : FiniteMeasure ℂ) {z : ℂ} (hz : ‖z‖ ≤ R) :
      ‖P ν z‖ ≤ C * (ν.mass : ℝ) :=
    norm_integral_le_of_norm_le_const (ae_of_all _ (norm_truncatedLogKernel hδ hδ₁ hz))
  have hm : ∀ᶠ n in atTop, (μs n).mass ≤ μ.mass + 1 :=
    hμ.mass.eventually_le_const (by simp)
  let σ := volume.restrict (Metric.closedBall (0 : ℂ) R)
  haveI : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall _ _).measure_lt_top.ne
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := σ)
    (F := fun n z => ‖P (μs n) z - P μ z‖) (f := fun _ => (0:ℝ))
    (fun _ => C * ((μ.mass : ℝ) + 1) + C * (μ.mass : ℝ))
    (Eventually.of_forall (fun n => ((hmeas _).sub (hmeas _)).norm.aestronglyMeasurable))
    (by
      filter_upwards [hm] with n hn
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall] with z hz
      have hz' : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hmass : ((μs n).mass : ℝ) ≤ (μ.mass : ℝ) + 1 := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans
        (add_le_add ((hbound _ hz').trans (mul_le_mul_of_nonneg_left hmass hC)) (hbound _ hz')))
    (integrable_const _)
    (ae_of_all _ fun z => by
      simpa [P] using ((truncated_potential_weak_limit hδ hδ₁ hμ z).sub_const
        (P μ z)).norm)
  simpa [P, σ] using lim

end ZeroEvolution
end

-- LogTruncation
noncomputable section
open Set MeasureTheory Real
namespace ZeroEvolution

private def radialError (δ r : ℝ) := |log (max δ r) - log r|

private def weightedError (δ r : ℝ) := r * log δ - r * log r

private theorem continuous_weightedError (δ : ℝ) : Continuous (weightedError δ) :=
  (continuous_id.mul continuous_const).sub continuous_mul_log

private theorem radialError_eqOn (δ : ℝ) :
    EqOn (fun r ↦ r * radialError δ r) ((Ioc 0 δ).indicator (weightedError δ)) (Ioi 0) := by
  intro r (hr : 0 < r)
  by_cases h : r ≤ δ
  · rw [indicator_of_mem (show r ∈ Ioc 0 δ from ⟨hr, h⟩)]
    simp only [radialError, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr (log_le_log hr h)),
      weightedError, mul_sub]
  · rw [indicator_of_notMem (show r ∉ Ioc 0 δ from fun hmem ↦ h hmem.2)]
    simp [radialError, max_eq_right (le_of_not_ge h)]

private theorem weightedError_integral {δ : ℝ} (hδ : 0 < δ) :
    ∫ r in (0 : ℝ)..δ, weightedError δ r = δ ^ 2 / 4 := by
  let F := fun r : ℝ ↦ r * weightedError δ r / 2 + r ^ 2 / 4
  have hcont : Continuous F :=
    ((continuous_id.mul (continuous_weightedError δ)).div_const 2).add
      ((continuous_id.pow 2).div_const 4)
  have hd (r : ℝ) (hr : r ∈ Ioo 0 δ) : HasDerivAt F (weightedError δ r) r := by
    have hw : HasDerivAt (weightedError δ) (log δ - (log r + 1)) r := by
      change HasDerivAt (fun x : ℝ ↦ x * log δ - x * log x) _ r
      simpa only [Pi.sub_def, id_eq, one_mul] using
        (((hasDerivAt_id r).mul_const (log δ)).sub (hasDerivAt_mul_log hr.1.ne'))
    convert! ((((hasDerivAt_id r).mul hw).div_const 2).add
        (((hasDerivAt_id r).pow 2).div_const 4)) using 1
    simp [weightedError]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ.le hcont.continuousOn hd
    ((continuous_weightedError δ).intervalIntegrable ..)]
  simp [F, weightedError]

theorem integrable_logTruncation {δ : ℝ} (hδ : 0 < δ) (b : ℂ) :
    Integrable (fun z : ℂ ↦ |log (max δ ‖z - b‖) - log ‖z - b‖|) := by
  have hi : IntegrableOn (weightedError δ) (Ioc 0 δ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp
      ((continuous_weightedError δ).intervalIntegrable ..)
  have h0 : Integrable (fun z : ℂ ↦ radialError δ ‖z‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure ℂ) (f := radialError δ)]
    simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul]
    exact (integrableOn_congr_fun (radialError_eqOn δ) measurableSet_Ioi).mpr
      ((integrable_indicator_iff measurableSet_Ioc).mpr hi).integrableOn
  exact h0.comp_sub_right b

theorem integral_logTruncation {δ : ℝ} (hδ : 0 < δ) (b : ℂ) :
    ∫ z : ℂ, |log (max δ ‖z - b‖) - log ‖z - b‖| = π * δ ^ 2 / 2 := by
  change (∫ z : ℂ, (fun w : ℂ ↦ radialError δ ‖w‖) (z - b)) = _
  rw [integral_sub_right_eq_self (fun w : ℂ ↦ radialError δ ‖w‖) b,
    integral_fun_norm_addHaar (volume : Measure ℂ) (radialError δ)]
  have hmass : (volume : Measure ℂ).real (Metric.ball 0 1) = π := by
    simp [Measure.real]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, smul_eq_mul, hmass, nsmul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (radialError_eqOn δ),
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (fun r hr ↦ hr.1),
    ← intervalIntegral.integral_of_le hδ.le, weightedError_integral hδ]
  ring

end ZeroEvolution
end

-- PotentialFubini
noncomputable section
open MeasureTheory Set

namespace ZeroEvolution

theorem potential_error_of_uniform_kernel_error
    {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
    (ν : Measure X) [SFinite ν] (μ : Measure B) [IsFiniteMeasure μ]
    (T K : X → B → ℝ) (C : ℝ)
    (hm : Measurable (fun p : X × B ↦ T p.1 p.2 - K p.1 p.2))
    (hT : ∀ z, Integrable (T z) μ)
    (hI : ∀ b, Integrable (fun z ↦ |T z b - K z b|) ν)
    (hC : ∀ b, ∫ z, |T z b - K z b| ∂ν ≤ C) :
    Integrable (fun z ↦ (∫ b, T z b ∂μ) - ∫ b, K z b ∂μ) ν ∧
    (∀ s : Set X, ∫ z in s, |(∫ b, T z b ∂μ) - ∫ b, K z b ∂μ| ∂ν ≤
      C * μ.real univ) := by
  let D : X × B → ℝ := fun p ↦ T p.1 p.2 - K p.1 p.2
  have hmD : Measurable D := hm
  have hD : Integrable D (ν.prod μ) := by
    apply (integrable_prod_iff' hmD.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun b ↦ ?_), ?_⟩
    · apply (integrable_norm_iff (hmD.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mp
      exact hI b
    · apply (integrable_const C).mono' hmD.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      filter_upwards with b
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
      exact hC b
  have hEq : (fun z ↦ (∫ b, T z b ∂μ) - ∫ b, K z b ∂μ) =ᵐ[ν]
      (fun z ↦ ∫ b, D (z,b) ∂μ) := by
    filter_upwards [hD.prod_right_ae] with z hz
    have hK : Integrable (K z) μ := by
      apply ((hT z).sub hz).congr
      exact ae_of_all _ (fun b ↦ sub_sub_cancel (T z b) (K z b))
    exact (integral_sub (hT z) hK).symm
  have hpot := hD.integral_prod_left.congr hEq.symm
  refine ⟨hpot, fun s ↦ ?_⟩
  calc
    _ ≤ ∫ z, |(∫ b, T z b ∂μ) - ∫ b, K z b ∂μ| ∂ν :=
      setIntegral_le_integral hpot.abs (ae_of_all _ (fun _ ↦ abs_nonneg _))
    _ = ∫ z, |∫ b, D (z,b) ∂μ| ∂ν := integral_congr_ae (hEq.fun_comp abs)
    _ ≤ ∫ z, ∫ b, ‖D (z,b)‖ ∂μ ∂ν := integral_mono hD.integral_prod_left.abs
      hD.integral_norm_prod_left (fun _ ↦ abs_integral_le_integral_abs)
    _ = ∫ b, ∫ z, ‖D (z,b)‖ ∂ν ∂μ := integral_integral_swap hD.norm
    _ ≤ ∫ _, C ∂μ := integral_mono hD.integral_norm_prod_right (integrable_const _) hC
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

theorem truncated_potential_error (μ : Measure ℂ) [IsFiniteMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (s : Set ℂ) :
    IntegrableOn (fun z ↦ |(∫ b, truncatedLogKernel δ z b ∂μ) -
      ∫ b, Real.log ‖z - b‖ - Real.log (max 1 ‖b‖) ∂μ|) s ∧
    (∫ z in s, |(∫ b, truncatedLogKernel δ z b ∂μ) -
      ∫ b, Real.log ‖z - b‖ - Real.log (max 1 ‖b‖) ∂μ|) ≤
      (Real.pi * δ ^ 2 / 2) * μ.real univ := by
  let K (z b : ℂ) := Real.log ‖z - b‖ - Real.log (max 1 ‖b‖)
  have h := potential_error_of_uniform_kernel_error (volume : Measure ℂ) μ
    (truncatedLogKernel δ) K (Real.pi * δ ^ 2 / 2) (by
      simp only [truncatedLogKernel, K, sub_sub_sub_cancel_right]
      fun_prop) (fun z ↦ by
        apply (integrable_const (Real.log ((1 + ‖z‖) / δ))).mono'
        · exact ((continuous_truncatedLogKernel hδ).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · exact ae_of_all _ (norm_truncatedLogKernel hδ hδ₁ le_rfl)) (fun b ↦ by
          simpa only [truncatedLogKernel, K, sub_sub_sub_cancel_right] using
            integrable_logTruncation hδ b) (fun b ↦ by
          simpa only [truncatedLogKernel, K, sub_sub_sub_cancel_right] using
            (integral_logTruncation hδ b).le)
  exact ⟨h.1.abs.integrableOn, h.2 s⟩
end ZeroEvolution
end

-- Measures
noncomputable section
open Polynomial MeasureTheory Filter
open scoped Topology NNReal

namespace ZeroEvolution

def point (z : ℂ) : FiniteMeasure ℂ := ⟨Measure.dirac z, inferInstance⟩

def counting (s : Multiset ℂ) : FiniteMeasure ℂ := (s.map point).sum

def zeroMeasure (N : ℕ) (P : ℂ[X]) : FiniteMeasure ℂ :=
  (N : ℝ≥0)⁻¹ • counting P.roots

def Prepares (P : ℕ → ℂ[X]) (μ : FiniteMeasure ℂ) : Prop :=
  (∀ N, P N ≠ 0 ∧ (P N).natDegree = N) ∧
  Tendsto (fun N => zeroMeasure N (P N)) atTop (𝓝 μ)

def macDerivative (k : ℕ) (P : ℂ[X]) : ℂ[X] :=
  C (k.factorial : ℂ)⁻¹ * derivative^[k] P

@[simp] theorem counting_mass (s : Multiset ℂ) : (counting s).mass = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [counting]
  | cons a s ih =>
    have hpoint : (point a) Set.univ = 1 := by
      change ((Measure.dirac a) Set.univ).toNNReal = 1
      simp
    simp only [counting, Multiset.map_cons, Multiset.sum_cons, FiniteMeasure.mass]
    change (point a + counting s) Set.univ = _
    rw [FiniteMeasure.coeFn_add, Pi.add_apply, hpoint, ← FiniteMeasure.mass, ih]
    simp [add_comm]

@[simp] theorem zeroMeasure_mass (N : ℕ) (P : ℂ[X]) :
    (zeroMeasure N P).mass = (P.natDegree : ℝ≥0) / N := by
  change ((N : ℝ≥0)⁻¹ • counting P.roots) Set.univ = _
  rw [FiniteMeasure.smul_apply, ← FiniteMeasure.mass, counting_mass,
    IsAlgClosed.card_roots_eq_natDegree]
  simp [smul_eq_mul, div_eq_inv_mul]

theorem surviving_coefficient (p : Polynomial ℂ) (i k : ℕ) :
    ((Polynomial.derivative^[k] p).coeff i) / (k.factorial : ℂ) =
      ((i+k).choose k : ℂ) * p.coeff (i+k) := by
  rw [Polynomial.coeff_iterate_derivative, Nat.descFactorial_eq_factorial_mul_choose,
    nsmul_eq_mul, Nat.cast_mul]
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

theorem macDerivative_coeff (P : ℂ[X]) (i k : ℕ) :
    (macDerivative k P).coeff i = ((i+k).choose k : ℂ) * P.coeff (i+k) := by
  simpa [macDerivative, coeff_C_mul, div_eq_inv_mul] using
    surviving_coefficient P i k

@[simp] theorem macDerivative_roots (P : ℂ[X]) (k : ℕ) :
    (macDerivative k P).roots = (derivative^[k] P).roots := by
  apply roots_C_mul
  exact inv_ne_zero (by exact_mod_cast k.factorial_ne_zero)

theorem macDerivative_natDegree (P : ℂ[X]) (k : ℕ) :
    (macDerivative k P).natDegree = P.natDegree - k := by
  rw [macDerivative, natDegree_C_mul (inv_ne_zero (by exact_mod_cast k.factorial_ne_zero))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', natDegree_derivative, ih]
    omega

theorem derivative_terminal (P : ℕ → ℂ[X]) (k : ℕ → ℕ)
    (hP : ∀ N, (P N).natDegree = N) (hk : ∀ N, k N ≤ N)
    (ht : Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 1)) :
    Tendsto (fun N => zeroMeasure N (macDerivative (k N) (P N))) atTop (𝓝 0) := by
  apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
  rw [← NNReal.tendsto_coe]
  have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub ht
  simp only [sub_self] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [zeroMeasure_mass, macDerivative_natDegree, hP, NNReal.coe_div, NNReal.coe_natCast]
  rw [Nat.cast_sub (hk N), sub_div, div_self (by exact_mod_cast hN.ne')]

end ZeroEvolution
end

-- PolynomialPotential
noncomputable section
open Polynomial MeasureTheory Real
namespace ZeroEvolution

theorem counting_integral_data (f : ℂ → ℝ) (s : Multiset ℂ) :
    Integrable f (counting s : Measure ℂ) ∧
      ∫ b, f b ∂(counting s) = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [counting]
  | cons a s ih =>
    have ha : Integrable f (point a : Measure ℂ) := integrable_dirac (by simp)
    simp only [counting, Multiset.map_cons, Multiset.sum_cons]
    change Integrable f ((point a + counting s : FiniteMeasure ℂ) : Measure ℂ) ∧
      (∫ b, f b ∂((point a + counting s : FiniteMeasure ℂ) : Measure ℂ)) = _
    rw [FiniteMeasure.toMeasure_add, integral_add_measure ha ih.1, ih.2]
    exact ⟨ha.add_measure ih.1, by simp [point]⟩

private theorem log_norm_root_product (s : Multiset ℂ) (z : ℂ)
    (h : (s.map (z - ·)).prod ≠ 0) :
    log ‖(s.map (z - ·)).prod‖ =
      (s.map (fun b ↦ log ‖z - b‖ - log (max 1 ‖b‖))).sum +
      (s.map (fun b ↦ log (max 1 ‖b‖))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons] at h
    obtain ⟨ha, hs⟩ := mul_ne_zero_iff.mp h
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul,
      log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hs), ih hs]
    ring

theorem polynomialPotential_of_notMem_roots (N : ℕ) (P : ℂ[X]) (hP : P ≠ 0)
    (z : ℂ) (hz : z ∉ P.roots) :
    ∫ b, (log ‖z - b‖ - log (max 1 ‖b‖)) ∂(zeroMeasure N P) =
      (N : ℝ)⁻¹ * (log ‖P.eval z‖ - log ‖P.leadingCoeff‖ -
        (P.roots.map (fun b ↦ log (max 1 ‖b‖))).sum) := by
  have he := (IsAlgClosed.splits P).eval_eq_prod_roots z
  have hv : P.eval z ≠ 0 := fun h ↦ hz ((mem_roots hP).mpr h)
  rw [he] at hv
  obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp hv
  rw [zeroMeasure, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
    (counting_integral_data _ _).2, he, norm_mul,
    log_mul (norm_ne_zero_iff.mpr hl) (norm_ne_zero_iff.mpr hr), log_norm_root_product _ _ hr]
  simp [NNReal.smul_def, smul_eq_mul]

theorem polynomialPotential_ae (N : ℕ) (P : ℂ[X]) (hP : P ≠ 0) :
    ∀ᵐ z : ℂ, (∫ b, (log ‖z - b‖ - log (max 1 ‖b‖)) ∂(zeroMeasure N P)) =
      (N : ℝ)⁻¹ * (log ‖P.eval z‖ - log ‖P.leadingCoeff‖ -
        (P.roots.map (fun b ↦ log (max 1 ‖b‖))).sum) := by
  classical
  have hroot : ∀ᵐ z : ℂ, z ∉ P.roots.toFinset := by
    simpa only [ae_iff, not_not, Finset.setOf_mem] using
      P.roots.toFinset.finite_toSet.measure_zero (μ := volume)
  filter_upwards [hroot] with z hz
  exact polynomialPotential_of_notMem_roots N P hP z (by simpa using hz)

end ZeroEvolution
end

-- NormalizedPotential
noncomputable section
open MeasureTheory Filter Set Polynomial
open scoped Topology

namespace ZeroEvolution

def normalizedPotential (ν : FiniteMeasure ℂ) (z : ℂ) : ℝ :=
  ∫ b, Real.log ‖z-b‖ - Real.log (max 1 ‖b‖) ∂(ν : Measure ℂ)

theorem three_potential_errors (ν μ : FiniteMeasure ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (R : ℝ) :
    (∫ z in Metric.closedBall (0 : ℂ) R, |normalizedPotential ν z - normalizedPotential μ z|) ≤
      (∫ z in Metric.closedBall (0 : ℂ) R, ‖(∫ b, truncatedLogKernel δ z b ∂(ν : Measure ℂ)) -
        ∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ)‖) +
      (Real.pi * δ^2 / 2) * ((ν.mass : ℝ) + (μ.mass : ℝ)) := by
  let D := Metric.closedBall (0 : ℂ) R
  let P (η : FiniteMeasure ℂ) (z : ℂ) := ∫ b, truncatedLogKernel δ z b ∂(η : Measure ℂ)
  let E (η : FiniteMeasure ℂ) (z : ℂ) := |P η z - normalizedPotential η z|
  have e₁ := truncated_potential_error (ν : Measure ℂ) hδ hδ₁ D
  have e₂ := truncated_potential_error (μ : Measure ℂ) hδ hδ₁ D
  change IntegrableOn (E ν) D ∧ (∫ z in D, E ν z) ≤ _ at e₁
  change IntegrableOn (E μ) D ∧ (∫ z in D, E μ z) ≤ _ at e₂
  have hmid : IntegrableOn (fun z => ‖P ν z - P μ z‖) D :=
    ((truncated_potential_integrableOn hδ hδ₁ ν).sub (truncated_potential_integrableOn hδ hδ₁ μ)).norm
  calc
    _ ≤ ∫ z in D, (E ν z + ‖P ν z - P μ z‖) + E μ z := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _))
        ((e₁.1.add hmid).add e₂.1)
      apply ae_of_all
      intro z
      have h := abs_sub_le (normalizedPotential ν z) (P ν z) (P μ z)
      have h' := abs_sub_le (normalizedPotential ν z) (P μ z) (normalizedPotential μ z)
      rw [abs_sub_comm (normalizedPotential ν z) (P ν z)] at h
      dsimp [E, Real.norm_eq_abs]
      linarith
    _ = ((∫ z in D, E ν z) + ∫ z in D, ‖P ν z - P μ z‖) + ∫ z in D, E μ z := by
      have hj : Integrable (fun z => E ν z + ‖P ν z - P μ z‖) (volume.restrict D) :=
        e₁.1.add hmid
      rw [integral_add hj e₂.1, integral_add e₁.1 hmid]
    _ ≤ _ := by
      have h₁ : (∫ z in D, E ν z) ≤ (Real.pi * δ^2 / 2) * (ν.mass : ℝ) := e₁.2
      have h₂ : (∫ z in D, E μ z) ≤ (Real.pi * δ^2 / 2) * (μ.mass : ℝ) := e₂.2
      change _ ≤ (∫ z in D, ‖P ν z - P μ z‖) + _
      linarith [show (Real.pi * δ^2 / 2) * ((ν.mass : ℝ) + (μ.mass : ℝ)) =
        _ by rw [mul_add]]

theorem normalized_potential_local_L1 {μs : ℕ → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ}
    (hμ : Tendsto μs atTop (𝓝 μ)) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      |normalizedPotential (μs n) z - normalizedPotential μ z|) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := 2 * (μ.mass : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hsmall : 0 < min 1 (ε / (Real.pi * M)) :=
    lt_min zero_lt_one (div_pos hε (mul_pos Real.pi_pos hM))
  obtain ⟨δ, hd, hs⟩ := exists_between hsmall
  have hd₁ : δ ≤ 1 := (hs.trans_le (min_le_left _ _)).le
  have herr : (Real.pi * δ^2 / 2) * M < ε / 2 := by
    have h₁ := (lt_div_iff₀ (mul_pos Real.pi_pos hM)).mp (hs.trans_le (min_le_right _ _))
    have h₂ : δ^2 ≤ δ := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (mul_pos Real.pi_pos hM).le]
  have hm : ∀ᶠ n in atTop, (μs n).mass ≤ μ.mass + 1 :=
    hμ.mass.eventually_le_const (by simp)
  have ht := (truncated_potential_local_L1 hd hd₁ hR hμ).eventually_lt_const (half_pos hε)
  filter_upwards [hm, ht] with n hn htn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  have hn' : ((μs n).mass : ℝ) ≤ (μ.mass : ℝ) + 1 := by exact_mod_cast hn
  have hnm : ((μs n).mass : ℝ) + (μ.mass : ℝ) ≤ M := by dsimp [M]; linarith
  have eb := mul_le_mul_of_nonneg_left hnm (show 0 ≤ Real.pi * δ^2 / 2 by positivity)
  linarith [three_potential_errors (μs n) μ hd hd₁ R]

theorem Prepares.normalized_potential_local_L1 {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ}
    (hP : Prepares P μ) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      |normalizedPotential (zeroMeasure n (P n)) z - normalizedPotential μ z|) atTop (𝓝 0) :=
  ZeroEvolution.normalized_potential_local_L1 hP.2 hR

end ZeroEvolution
end

-- CanonicalPotential
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology

namespace ZeroEvolution

def regularizedPotential (μ : FiniteMeasure ℂ) (δ : ℝ) (z : ℂ) : ℝ :=
  ∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ)

theorem regularizedPotential_continuous (μ : FiniteMeasure ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hd : δ ≤ 1) : Continuous (regularizedPotential μ δ) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall (fun z => ((continuous_truncatedLogKernel hδ).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · refine ⟨log ((1 + (‖w‖ + 1))/δ), ?_⟩
    have hev : ∀ᶠ z in 𝓝 w, ‖z‖ < ‖w‖+1 :=
      (continuous_norm.tendsto w).eventually_lt_const (by linarith)
    filter_upwards [hev] with z hz using ae_of_all _ (norm_truncatedLogKernel hδ hd hz.le)
  · exact ae_of_all _ (fun b => ((continuous_truncatedLogKernel hδ).comp
      (continuous_id.prodMk (continuous_const (y := b)))).tendsto w)

theorem regularizedPotential_mono (μ : FiniteMeasure ℂ) {δ ε : ℝ} (hd : 0 < δ)
    (hde : δ ≤ ε) (he : ε ≤ 1) (z : ℂ) :
    regularizedPotential μ δ z ≤ regularizedPotential μ ε z := by
  have hi {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : Integrable (truncatedLogKernel t z) (μ : Measure ℂ) :=
    (integrable_const (log ((1+‖z‖)/t))).mono'
      (((continuous_truncatedLogKernel ht).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel ht ht' le_rfl))
  apply integral_mono (hi hd (hde.trans he)) (hi (hd.trans_le hde) he)
  intro b
  exact sub_le_sub_right (Real.log_le_log (lt_max_of_lt_left hd) (max_le_max_right _ hde)) _

private def radius (n : ℕ) : ℝ := (1/2 : ℝ)^n
private theorem radius_pos (n : ℕ) : 0 < radius n := pow_pos (by norm_num) _
private theorem radius_le_one (n : ℕ) : radius n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

def canonicalPotential (μ : FiniteMeasure ℂ) (z : ℂ) : EReal :=
  ⨅ n : ℕ, (regularizedPotential μ (radius n) z : EReal)

theorem canonicalPotential_upperSemicontinuous (μ : FiniteMeasure ℂ) :
    UpperSemicontinuous (canonicalPotential μ) :=
  upperSemicontinuous_iInf (fun n => (continuous_coe_real_ereal.comp
    (regularizedPotential_continuous μ (radius_pos n) (radius_le_one n))).upperSemicontinuous)

theorem canonicalPotential_ne_top (μ : FiniteMeasure ℂ) (z : ℂ) :
    canonicalPotential μ z ≠ ⊤ := by
  unfold canonicalPotential
  exact (lt_of_le_of_lt (iInf_le (fun n => (regularizedPotential μ (radius n) z : EReal)) 0)
    (EReal.coe_lt_top _)).ne

theorem canonicalPotential_of_integrable (μ : FiniteMeasure ℂ) (z : ℂ)
    (ha : ∀ᵐ b ∂(μ : Measure ℂ), b ≠ z)
    (hi : Integrable (fun b : ℂ => log ‖z-b‖ - log (max 1 ‖b‖)) (μ : Measure ℂ)) :
    canonicalPotential μ z = (normalizedPotential μ z : EReal) := by
  let K (b : ℂ) := log ‖z-b‖ - log (max 1 ‖b‖)
  have hb : Integrable (truncatedLogKernel 1 z) (μ : Measure ℂ) :=
    (integrable_const _).mono'
      (((continuous_truncatedLogKernel zero_lt_one).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel zero_lt_one le_rfl le_rfl))
  have hr : Tendsto radius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n => regularizedPotential μ (radius n) z) atTop
      (𝓝 (normalizedPotential μ z)) := by
    apply tendsto_integral_of_dominated_convergence (fun b => ‖K b‖ + ‖truncatedLogKernel 1 z b‖)
    · intro n
      exact ((continuous_truncatedLogKernel (radius_pos n)).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact hi.norm.add hb.norm
    · intro n
      filter_upwards [ha] with b hbz
      have hp : 0 < ‖z-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hbz.symm)
      have hlo : K b ≤ truncatedLogKernel (radius n) z b :=
        sub_le_sub_right (log_le_log hp (le_max_right _ _)) _
      have hhi : truncatedLogKernel (radius n) z b ≤ truncatedLogKernel 1 z b :=
        sub_le_sub_right (log_le_log (lt_max_of_lt_left (radius_pos n))
          (max_le_max_right _ (radius_le_one n))) _
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_abs_le (K b), norm_nonneg (truncatedLogKernel 1 z b),
          Real.norm_eq_abs (K b)]
      · linarith [le_abs_self (truncatedLogKernel 1 z b), norm_nonneg (K b),
          Real.norm_eq_abs (truncatedLogKernel 1 z b)]
    · filter_upwards [ha] with b hbz
      have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hbz.symm)
      apply tendsto_const_nhds.congr'
      filter_upwards [hr.eventually_lt_const hp] with n hn
      simp [truncatedLogKernel, max_eq_right hn.le]
  have hanti : Antitone (fun n => (regularizedPotential μ (radius n) z : EReal)) := by
    intro i j hij
    exact EReal.coe_le_coe (regularizedPotential_mono μ (radius_pos j)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (radius_le_one i) z)
  exact tendsto_nhds_unique (tendsto_atTop_iInf hanti) ((continuous_coe_real_ereal.tendsto _).comp hlim)

theorem canonicalPotential_ae (μ : FiniteMeasure ℂ) :
    ∀ᵐ z : ℂ, canonicalPotential μ z = (normalizedPotential μ z : EReal) := by
  let P (n : ℕ) := regularizedPotential μ (radius n)
  let U := normalizedPotential μ
  have hmP (n : ℕ) : AEStronglyMeasurable (P n) volume :=
    (regularizedPotential_continuous μ (radius_pos n) (radius_le_one n)).aestronglyMeasurable
  have hmK : Measurable (fun p : ℂ × ℂ => log ‖p.1-p.2‖ - log (max 1 ‖p.2‖)) := by fun_prop
  have hmU : AEStronglyMeasurable U volume :=
    hmK.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hr : Tendsto radius atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun n => Real.pi * (radius n)^2 / 2 * (μ : Measure ℂ).real univ)
      atTop (𝓝 0) := by
    simpa using (((hr.pow 2).const_mul Real.pi).div_const 2).mul_const ((μ : Measure ℂ).real univ)
  have hnorm (n : ℕ) : eLpNorm (P n - U) 1 volume ≤
      ENNReal.ofReal (Real.pi * (radius n)^2 / 2 * (μ : Measure ℂ).real univ) := by
    obtain ⟨hi,h⟩ := truncated_potential_error (μ : Measure ℂ) (radius_pos n) (radius_le_one n) univ
    have hint : Integrable (P n - U) volume :=
      (integrable_norm_iff ((hmP n).sub hmU)).mp (by
        simpa [P, U, normalizedPotential, regularizedPotential, Real.norm_eq_abs] using hi)
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hint]
    exact ENNReal.ofReal_le_ofReal (by
      simpa [P, U, normalizedPotential, regularizedPotential, Real.norm_eq_abs] using h)
  have ht' : Tendsto (fun n => eLpNorm (P n - U) 1 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp ht)
      (fun _ => bot_le) hnorm
  obtain ⟨k,hk,ha⟩ := (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
    one_ne_zero ENNReal.one_ne_top hmP hmU ht').exists_seq_tendsto_ae
  filter_upwards [ha] with z hz
  have hanti : Antitone (fun n => (P n z : EReal)) := by
    intro i j hij
    apply EReal.coe_le_coe
    exact regularizedPotential_mono μ (radius_pos j)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (radius_le_one i) z
  exact tendsto_nhds_unique ((tendsto_atTop_iInf hanti).comp hk.tendsto_atTop)
    ((continuous_coe_real_ereal.tendsto _).comp hz)

end ZeroEvolution
end

-- HeatTransferLoop
noncomputable section
open Set Real Complex
namespace ZeroEvolution

structure EnclosingLoop (p : ℝ) where
  path : ℝ → ℂ
  smooth : ContDiff ℝ (⊤ : ℕ∞) path
  periodic : Function.Periodic path 1
  simple : InjOn path (Ico 0 1)
  angle : ℝ → ℝ
  angle_cont : Continuous angle
  wind : ∀ v, angle (v+1)=angle v+2*Real.pi
  avoids : ∀ v, path v ≠ p
  re_eq : ∀ v, (path v).re = p+‖path v-p‖*Real.cos (angle v)
  im_eq : ∀ v, (path v).im = ‖path v-p‖*Real.sin (angle v)

end ZeroEvolution
end

-- DerivativeBarrier
noncomputable section
open MeasureTheory Real
namespace ZeroEvolution

def derivativeBarrier (μ : FiniteMeasure ℂ) (w : ℂ) (t : ℝ) : EReal :=
  ⨅ γ : EnclosingLoop 0, ⨆ u : ℝ, canonicalPotential μ (w+γ.path u) - ((t*log ‖γ.path u‖:ℝ):EReal)

end ZeroEvolution
end

-- HeatDisk
noncomputable section
open Polynomial Finset Metric
namespace ZeroEvolution

theorem eval_iterated_derivative (P : ℂ[X]) (k : ℕ) :
    (fun z => (derivative^[k] P).eval z) = iteratedDeriv k (fun z => P.eval z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ← ih, Function.iterate_succ_apply']
    exact funext fun z => ((derivative^[k] P).hasDerivAt z).deriv.symm

end ZeroEvolution
end

-- TaylorRecovery
noncomputable section
open Polynomial Metric Finset
namespace ZeroEvolution

def taylorTail (P : ℂ[X]) (w : ℂ) (k : ℕ) : ℂ[X] := divX^[k] (taylor w P)

def taylorLow (P : ℂ[X]) (w : ℂ) (k : ℕ) : ℂ[X] := taylor w P - X^k * taylorTail P w k

theorem taylorTail_coeff (P : ℂ[X]) (w : ℂ) (k i : ℕ) :
    (taylorTail P w k).coeff i = (taylor w P).coeff (i+k) := by
  induction k generalizing i with
  | zero => simp [taylorTail]
  | succ k ih =>
    change (divX^[k+1] (taylor w P)).coeff i = _
    rw [Function.iterate_succ_apply', coeff_divX, ← taylorTail, ih]
    congr 1 <;> omega

theorem taylorLow_coeff (P : ℂ[X]) (w : ℂ) (k i : ℕ) :
    (taylorLow P w k).coeff i = if i < k then (taylor w P).coeff i else 0 := by
  simp only [taylorLow, coeff_sub, coeff_X_pow_mul', taylorTail_coeff]
  by_cases h : k ≤ i
  · simp [h, Nat.not_lt.mpr h, Nat.sub_add_cancel h]
  · simp [h, Nat.lt_of_not_ge h]

theorem taylor_split (P : ℂ[X]) (w z : ℂ) (k : ℕ) :
    P.eval z = (taylorLow P w k).eval (z-w) + (z-w)^k * (taylorTail P w k).eval (z-w) := by
  simp [taylorLow, taylor_eval_sub]

private theorem taylor_derivative (P : ℂ[X]) (w : ℂ) :
    taylor w P.derivative = (taylor w P).derivative := by simp [taylor_apply, derivative_comp]

theorem taylor_macDerivative (P : ℂ[X]) (w : ℂ) (k : ℕ) :
    taylor w (macDerivative k P) = macDerivative k (taylor w P) := by
  have he : taylor w (derivative^[k] P) = derivative^[k] (taylor w P) := by
    induction k with
    | zero => simp
    | succ k ih => simp only [Function.iterate_succ_apply', taylor_derivative, ih]
  simp [macDerivative, he]

theorem norm_taylor_coeff_le {P : ℂ[X]} {w : ℂ} {r M : ℝ} (hr : 0 < r)
    (hP : ∀ z ∈ sphere w r, ‖P.eval z‖ ≤ M) (j : ℕ) :
    ‖(taylor w P).coeff j‖ ≤ M / r^j := by
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    j hr P.differentiable.diffContOnCl hP
  rw [← eval_iterated_derivative] at he
  have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) (k := j)) P
  change j.factorial • hasseDeriv j P = derivative^[j] P at h
  rw [← h, nsmul_eq_mul] at he
  simp only [eval_mul, eval_natCast, norm_mul, Complex.norm_natCast] at he
  rw [taylor_coeff]
  rw [le_div_iff₀ (by positivity)] at he ⊢
  have hf : 0 < (j.factorial:ℝ) := by positivity
  nlinarith only [he, hf, mul_assoc (j.factorial:ℝ) ‖(hasseDeriv j P).eval w‖ (r^j)]

theorem taylorTail_half_disk {P : ℂ[X]} {w z : ℂ} {k : ℕ} {r M : ℝ} (hr : 0 < r)
    (hM : 0 ≤ M) (hz : ‖z-w‖ ≤ r/2)
    (hP : ∀ y ∈ sphere w r, ‖(macDerivative k P).eval y‖ ≤ M) :
    ‖(taylorTail P w k).eval (z-w)‖ ≤ 2*M := by
  have hcoeff (j : ℕ) : ‖(taylorTail P w k).coeff j‖ ≤ M/r^j := by
    have h := norm_taylor_coeff_le hr hP j
    rw [taylor_macDerivative, macDerivative_coeff, norm_mul, Complex.norm_natCast,
      ← taylorTail_coeff] at h
    have hc : 1 ≤ ((j+k).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (show k ≤ j+k by omega)
    exact (le_mul_of_one_le_left (norm_nonneg _) hc).trans h
  rw [eval_eq_sum_range]
  apply (norm_sum_le ..).trans
  apply le_trans (sum_le_sum (g := fun j => (1/(2:ℝ))^j*M) (fun j _ => ?_))
  · rw [← sum_mul]
    gcongr
    exact sum_geometric_two_le _
  · rw [norm_mul, norm_pow]
    calc
      _ ≤ (M/r^j)*(r/2)^j := by gcongr; exact hcoeff _
      _ = _ := by rw [div_pow, div_pow]; field_simp <;> simp

end ZeroEvolution
end

-- ContactContour
noncomputable section
open MeasureTheory Filter Set Polynomial Complex Finset
open scoped Topology
namespace ZeroEvolution

theorem contour_log_hasDerivAt {γ γ' L : ℝ → ℂ} (hL : Continuous L) (he : ∀ s, Complex.exp (L s) = γ s)
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (s : ℝ) : HasDerivAt L (γ' s/γ s) s := by
  have hn : γ s ≠ 0 := he s ▸ Complex.exp_ne_zero _
  have hsl : γ s/γ s ∈ Complex.slitPlane := by rw [div_self hn]; exact Complex.one_mem_slitPlane
  have hh := ((Complex.hasDerivAt_log hsl).scomp s ((hγ s).div_const (γ s))).add_const (L s)
  simp only [div_self hn, inv_one,smul_eq_mul,mul_one] at hh
  apply hh.congr_of_eventuallyEq
  have ht : Tendsto (fun t => ((L t-L s).im)) (𝓝 s) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_im.tendsto (L s-L s)).comp ((hL.tendsto s).sub_const (L s))
  filter_upwards [ht.eventually_const_lt (neg_lt_zero.mpr Real.pi_pos),
    ht.eventually_lt_const Real.pi_pos] with t ht₁ ht₂
  change L t = Complex.log (γ t/γ s)+L s
  rw [← he t,← he s,← Complex.exp_sub,Complex.log_exp ht₁ ht₂.le,sub_add_cancel]

private theorem laurent_loop_integral {γ γ' : ℝ → ℂ} (hγ : ∀ s, HasDerivAt γ (γ' s) s)
    (hd : Continuous γ') (hn : ∀ s, γ s ≠ 0) (hper : γ 1 = γ 0)
    (hwind : (∫ t in (0:ℝ)..1, γ' t/γ t) = (2*Real.pi:ℂ)*I) (j k : ℕ) :
    (∫ t in (0:ℝ)..1, γ' t * γ t^j / γ t^(k+1)) = if j=k then (2*Real.pi:ℂ)*I else 0 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr (fun s => (hγ s).continuousAt)
  by_cases hj : j=k
  · subst j
    rw [if_pos rfl,← hwind]
    apply intervalIntegral.integral_congr
    intro t _
    change γ' t * γ t ^ k / γ t ^ (k+1) = γ' t / γ t
    rw [pow_succ]
    field_simp [hn t]
  rw [if_neg hj]
  let m : ℤ := (j:ℤ)-k
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by dsimp [m]; omega)
  have hf (t : ℝ) : HasDerivAt (fun s => γ s^m/(m:ℂ)) (γ' t*γ t^j/γ t^(k+1)) t := by
    have h := ((hasDerivAt_zpow m (γ t) (Or.inl (hn t))).scomp t (hγ t)).div_const (m:ℂ)
    apply h.congr_deriv
    symm
    change _ = (γ' t*((m:ℂ)*γ t^(m-1)))/(m:ℂ)
    rw [show m-1 = (j:ℤ)-(k+1:ℕ) by dsimp [m]; omega, zpow_sub₀ (hn t),zpow_natCast,zpow_natCast]
    field_simp
  have hi : Continuous (fun t => γ' t*γ t^j/γ t^(k+1)) :=
    (hd.mul (hγc.pow _)).div (hγc.pow _) (fun s => pow_ne_zero _ (hn s))
  simpa [hper] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (hi.intervalIntegrable 0 1)

theorem polynomial_coefficient_contour (P : ℂ[X]) (k : ℕ) {γ γ' L : ℝ → ℂ}
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hd : Continuous γ') (hL : Continuous L)
    (he : ∀ s, Complex.exp (L s) = γ s) (hper : γ 1 = γ 0)
    (hlift : L 1-L 0 = (2*Real.pi:ℂ)*I) :
    (∫ t in (0:ℝ)..1, P.eval (γ t)*γ' t/γ t^(k+1)) = P.coeff k*((2*Real.pi:ℂ)*I) := by
  have hn (s : ℝ) : γ s ≠ 0 := he s ▸ Complex.exp_ne_zero _
  have hγc : Continuous γ := continuous_iff_continuousAt.mpr (fun s => (hγ s).continuousAt)
  have hw : (∫ t in (0:ℝ)..1, γ' t/γ t) = (2*Real.pi:ℂ)*I :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => contour_log_hasDerivAt hL he hγ t)
      ((hd.div hγc hn).intervalIntegrable 0 1)).trans hlift
  let n := max (P.natDegree+1) (k+1)
  have hP : P.natDegree < n := (Nat.lt_succ_self _).trans_le (le_max_left ..)
  have hk : k < n := (Nat.lt_succ_self _).trans_le (le_max_right ..)
  have hi (j : ℕ) : Continuous (fun t => P.coeff j * (γ' t*γ t^j/γ t^(k+1))) :=
    continuous_const.mul ((hd.mul (hγc.pow _)).div (hγc.pow _) (fun s => pow_ne_zero _ (hn s)))
  rw [show (fun t => P.eval (γ t)*γ' t/γ t^(k+1)) =
      fun t => ∑ j ∈ range n, P.coeff j*(γ' t*γ t^j/γ t^(k+1)) by
    funext t
    rw [eval_eq_sum_range' hP,Finset.sum_mul, Finset.sum_div]
    apply sum_congr rfl
    intro j _
    ring,intervalIntegral.integral_finsetSum (fun j _ => (hi j).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, laurent_loop_integral hγ hd hn hper hw,
    mul_ite,mul_zero]
  rw [Finset.sum_ite_eq' _ k]
  simp [hk]

theorem derivative_enclosing_contour_bound (P : ℂ[X]) (w : ℂ) (k : ℕ) {γ γ' L : ℝ → ℂ}
    (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hd : Continuous γ') (hL : Continuous L)
    (he : ∀ s, Complex.exp (L s) = γ s) (hper : γ 1 = γ 0)
    (hlift : L 1-L 0 = (2*Real.pi:ℂ)*I) {M K : ℝ} (hM : 0 ≤ M)
    (hP : ∀ s ∈ Icc (0:ℝ) 1, ‖P.eval (γ s+w)‖ ≤ M*‖γ s‖^k)
    (hK : ∀ s ∈ Icc (0:ℝ) 1, ‖γ' s‖ ≤ K*‖γ s‖) :
    ‖(macDerivative k P).eval w‖ ≤ M*K/(2*Real.pi) := by
  have hc := polynomial_coefficient_contour (taylor w P) k hγ hd hL he hper hlift
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun t => (taylor w P).eval (γ t)*γ' t/γ t^(k+1)) (C := M*K) (by
      intro s hs
      have hx : s ∈ Icc (0:ℝ) 1 := by have h := uIoc_subset_uIcc hs; simpa using h
      have hN : 0 < ‖γ s‖ := norm_pos_iff.mpr (he s ▸ Complex.exp_ne_zero _)
      rw [norm_div,norm_mul,norm_pow,taylor_eval,div_le_iff₀ (pow_pos hN _),pow_succ]
      calc _ ≤ (M*‖γ s‖^k) * (K*‖γ s‖) :=
            mul_le_mul (hP s hx) (hK s hx) (norm_nonneg _) (mul_nonneg hM (pow_nonneg hN.le _))
           _ = _ := by ring)
  have hcoef : (macDerivative k P).eval w = (taylor w P).coeff k := by
    rw [taylor_coeff,macDerivative, ← factorial_smul_hasseDeriv]
    simp [nsmul_eq_mul,C_eq_natCast,Nat.factorial_ne_zero]
  rw [hc,norm_mul,norm_mul,norm_mul, Complex.norm_I,mul_one, Complex.norm_two, Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos] at hh
  rw [hcoef,le_div_iff₀ Real.two_pi_pos]
  simpa using hh

theorem EnclosingLoop.exists_log_lift (γ : EnclosingLoop 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ (∀ s, Complex.exp (L s) = γ.path s) ∧ L 1-L 0 = (2*Real.pi:ℂ)*I := by
  let L (s : ℝ) : ℂ := (Real.log ‖γ.path s‖:ℝ)+(γ.angle s:ℂ)*I
  have hn (s : ℝ) : γ.path s ≠ 0 := by simpa using γ.avoids s
  have hc : Continuous L := by
    apply (Complex.continuous_ofReal.comp (γ.smooth.continuous.norm.log (fun s => norm_ne_zero_iff.mpr (hn s)))).add
      ((Complex.continuous_ofReal.comp γ.angle_cont).mul continuous_const)
  have he (s : ℝ) : Complex.exp (L s) = γ.path s := by
    dsimp [L]
    rw [Complex.exp_add_mul_I,← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr (hn s))]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simpa [Complex.mul_re,Complex.add_re,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re] using (γ.re_eq s).symm
    · simpa [Complex.mul_re,Complex.add_im,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re] using (γ.im_eq s).symm
  refine ⟨L,hc,he,?_⟩
  have hp : γ.path 1 = γ.path 0 := by simpa using γ.periodic 0
  have ha : γ.angle 1 = γ.angle 0+2*Real.pi := by simpa using γ.wind 0
  dsimp [L]
  rw [hp,ha]
  push_cast
  ring

theorem EnclosingLoop.derivative_bound (γ : EnclosingLoop 0) (P : ℂ[X]) (w : ℂ) (k : ℕ)
    {M K : ℝ} (hM : 0 ≤ M)
    (hP : ∀ s ∈ Icc (0:ℝ) 1, ‖P.eval (γ.path s+w)‖ ≤ M*‖γ.path s‖^k)
    (hK : ∀ s ∈ Icc (0:ℝ) 1, ‖deriv γ.path s‖ ≤ K*‖γ.path s‖) :
    ‖(macDerivative k P).eval w‖ ≤ M*K/(2*Real.pi) := by
  obtain ⟨L,hL,he,hw⟩ := γ.exists_log_lift
  refine derivative_enclosing_contour_bound P w k
    (fun s => (γ.smooth.differentiable (by simp) s).hasDerivAt) (γ.smooth.continuous_deriv (by simp))
    hL he (by simpa using γ.periodic 0) hw hM hP hK

end ZeroEvolution
end

-- HeatTransferRates
noncomputable section
open Complex Filter Real Polynomial Metric Set
open scoped Topology
namespace ZeroEvolution

def LocalExponentialRate (degree : ℕ → ℕ) (scale : ℕ → ℝ) (f : ℕ → ℂ → ℂ) (w : ℂ) (c : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ z ∈ closedBall w r, ‖f n z‖ ≤ scale n*Real.exp (degree n*c)

end ZeroEvolution
end

-- CircleMeans
noncomputable section
open Filter MeasureTheory Real Metric
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

def meanKernel (w : ℂ) (r : ℝ) (a : ℂ) :=
  Real.log (max r ‖w-a‖ / max 1 ‖a‖)

theorem continuous_meanKernel (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous (meanKernel w r) := by
  unfold meanKernel
  apply Continuous.log
  · exact (continuous_const.max (continuous_const.sub continuous_id).norm).div
      (continuous_const.max continuous_norm) (fun a => (lt_max_of_lt_left zero_lt_one).ne')
  · intro a
    exact (div_pos (lt_max_of_lt_left hr) (lt_max_of_lt_left zero_lt_one)).ne'

private theorem meanKernel_bounds (w a : ℂ) {r : ℝ} (hr : 0 < r) :
    -(log (1+(1+‖w‖)/r)) ≤ meanKernel w r a ∧ meanKernel w r a ≤ log (r+‖w‖+1) := by
  let A := max r ‖w-a‖
  let B := max 1 ‖a‖
  have hrA : r ≤ A := le_max_left ..
  have haA : ‖w-a‖ ≤ A := le_max_right ..
  have hB : 1 ≤ B := le_max_left ..
  have haB : ‖a‖ ≤ B := le_max_right ..
  have hA0 := hr.trans_le hrA
  have hB0 := zero_lt_one.trans_le hB
  have hu : A/B ≤ r+‖w‖+1 := by
    apply (div_le_iff₀ hB0).2
    apply max_le
    · exact (by linarith [norm_nonneg w] : r ≤ r+‖w‖+1).trans
        (le_mul_of_one_le_right (by positivity) hB)
    · nlinarith [norm_sub_le w a, mul_le_mul_of_nonneg_left hB (show 0 ≤ r+‖w‖ by positivity)]
  have hl : B/A ≤ 1+(1+‖w‖)/r := by
    apply (div_le_iff₀ hA0).2
    have h : 1+‖w‖ ≤ (1+‖w‖)/r*A := by
      calc
        _ = (1+‖w‖)/r*r := (div_mul_cancel₀ _ hr.ne').symm
        _ ≤ _ := by gcongr
    apply max_le
    · nlinarith [norm_nonneg w]
    · nlinarith [norm_sub_norm_le a w, norm_sub_rev a w]
  change -log _ ≤ log (A/B) ∧ log (A/B) ≤ _
  have hh := log_le_log (div_pos hB0 hA0) hl
  rw [log_div hB0.ne' hA0.ne'] at hh
  refine ⟨?_, log_le_log (div_pos hA0 hB0) hu⟩
  rw [log_div hA0.ne' hB0.ne']
  linarith

theorem weak_circle_means {ν : ℕ → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ}
    (hν : Tendsto ν atTop (𝓝 μ)) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => ∫ a, meanKernel w r a ∂(ν n)) atTop
      (𝓝 (∫ a, meanKernel w r a ∂μ)) := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (meanKernel w r)
    (continuous_meanKernel w hr) (max (log (1+(1+‖w‖)/r)) (log (r+‖w‖+1))) (fun a => by
      rw [Real.norm_eq_abs, abs_le]
      obtain ⟨h₁,h₂⟩ := meanKernel_bounds w a hr
      exact ⟨(neg_le_neg (le_max_left ..)).trans h₁, h₂.trans (le_max_right ..)⟩)
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hν f

private theorem relative_mean_bounds {r : ℝ} (hr : 1 < r) (a : ℂ) :
    ‖meanKernel 0 r a / log r‖ ≤ 1 := by
  have hB : 0 < max 1 ‖a‖ := lt_max_of_lt_left zero_lt_one
  have hl : 1 ≤ max r ‖a‖ / max 1 ‖a‖ :=
    (one_le_div hB).mpr (max_le_max hr.le le_rfl)
  have hu : max r ‖a‖ / max 1 ‖a‖ ≤ r := by
    apply (div_le_iff₀ hB).mpr
    apply max_le
    · exact le_mul_of_one_le_right (by linarith) (le_max_left ..)
    · exact (le_max_right ..).trans (le_mul_of_one_le_left hB.le hr.le)
  simp only [meanKernel, zero_sub, norm_neg, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg (log_nonneg hl) (log_pos hr).le)]
  exact (div_le_one (log_pos hr)).mpr (log_le_log (zero_lt_one.trans_le hl) hu)

theorem circle_mean_mass (μ : FiniteMeasure ℂ) :
    Tendsto (fun r : ℝ => (∫ a, meanKernel 0 r a ∂μ) / log r) atTop (𝓝 (μ.mass : ℝ)) := by
  have hpt (a : ℂ) : Tendsto (fun r => meanKernel 0 r a / log r) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := log (max 1 ‖a‖))).div_atTop tendsto_log_atTop)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop ‖a‖] with r hr ha
    simp only [meanKernel, zero_sub, norm_neg, max_eq_left ha]
    rw [log_div (by positivity) (lt_max_of_lt_left zero_lt_one).ne', sub_div, div_self (log_pos hr).ne']
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure ℂ))
    (F := fun r a => meanKernel 0 r a / log r) (f := fun _ => (1:ℝ)) (fun _ => (1:ℝ))
    (by filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
        exact ((continuous_meanKernel 0 hr).div_const _).aestronglyMeasurable)
    (by filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
        exact .of_forall (relative_mean_bounds hr))
    (integrable_const _) (.of_forall hpt)
  simp only [integral_div, integral_const, smul_eq_mul, mul_one,
    FiniteMeasure.measureReal_eq_coe_coeFn] at h
  exact h

end ZeroEvolution
end

-- GridMeasures
noncomputable section
open Filter MeasureTheory Polynomial Set
open scoped Topology NNReal BoundedContinuousFunction
namespace ZeroEvolution

theorem integral_counting (f : ℂ →ᵇ ℝ) (s : Multiset ℂ) :
    ∫ z, f z ∂(counting s) = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [counting]
  | cons a s ih =>
    simp only [counting, Multiset.map_cons, Multiset.sum_cons]
    change (∫ z, f z ∂((point a + counting s : FiniteMeasure ℂ) : Measure ℂ)) = _
    rw [FiniteMeasure.toMeasure_add, integral_add_measure (f.integrable _) (f.integrable _), ih]
    simp [point]

end ZeroEvolution
end

-- TightnessRadial
noncomputable section
open Polynomial MeasureTheory Real Filter Metric
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

def radialMahler (P : ℂ[X]) (r : ℝ) :=
  r ^ P.natDegree * (P.scaleRoots (r : ℂ)⁻¹).mahlerMeasure

theorem radialMahler_pos {P : ℂ[X]} (hp : P ≠ 0) {r : ℝ} (hr : 0 < r) :
    0 < radialMahler P r :=
  mul_pos (pow_pos hr _) (mahlerMeasure_pos_of_ne_zero (scaleRoots_ne_zero hp _))

theorem radialMahler_product (P : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    radialMahler P r = ‖P.leadingCoeff‖ * (P.roots.map (fun a => max r ‖a‖)).prod := by
  have hu : IsUnit (r : ℂ)⁻¹ := isUnit_iff_ne_zero.mpr (inv_ne_zero (by exact_mod_cast hr.ne'))
  unfold radialMahler
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, leadingCoeff_scaleRoots, roots_scaleRoots _ hu,
    Multiset.map_map, mul_left_comm, ← (IsAlgClosed.card_roots_eq_natDegree : P.roots.card = P.natDegree)]
  congr 1
  generalize P.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have fact : r * max 1 ‖(r:ℂ)⁻¹*a‖ = max r ‖a‖ := by
      rw [mul_max_of_nonneg _ _ hr.le, mul_one, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, Function.comp_apply,
      pow_succ]
    rw [← ih, ← fact]
    simp only [Function.comp_def]
    ring

private theorem scaled_coeff (P : ℂ[X]) {r : ℝ} (hr : 0 < r) {i : ℕ} (hi : i ≤ P.natDegree) :
    r ^ P.natDegree * ‖(P.scaleRoots (r : ℂ)⁻¹).coeff i‖ = ‖P.coeff i‖ * r^i := by
  rw [coeff_scaleRoots, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, inv_pow]
  nth_rw 1 [← Nat.sub_add_cancel hi, pow_add]
  field_simp

theorem coeff_mul_pow_le_radialMahler (P : ℂ[X]) {r : ℝ} (hr : 0 < r) (i : ℕ) :
    ‖P.coeff i‖ * r^i ≤ 2^P.natDegree * radialMahler P r := by
  by_cases hi : i ≤ P.natDegree
  · rw [← scaled_coeff _ hr hi, radialMahler, mul_left_comm]
    gcongr
    have he := (P.scaleRoots (r:ℂ)⁻¹).norm_coeff_le_choose_mul_mahlerMeasure i
    rw [natDegree_scaleRoots] at he
    exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow _ _)
      (mahlerMeasure_nonneg _))
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi), norm_zero, zero_mul, radialMahler]
    positivity [mahlerMeasure_nonneg (P.scaleRoots (r : ℂ)⁻¹)]

theorem radialMahler_le_sum_coeff (P : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    radialMahler P r ≤ ∑ i ∈ Finset.range (P.natDegree+1), ‖P.coeff i‖ * r^i := by
  unfold radialMahler
  grw [mahlerMeasure_le_sum_norm_coeff]
  rw [sum_over_range _ (fun _ => norm_zero), natDegree_scaleRoots, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => (scaled_coeff P hr (by simpa using hi)).le)

theorem eval_le_radialMahler (P : ℂ[X]) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖P.eval z‖ ≤ 2^P.natDegree * radialMahler P r := by
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots, norm_mul, radialMahler_product _ hr,
    mul_left_comm, ← (IsAlgClosed.card_roots_eq_natDegree : P.roots.card = P.natDegree)]
  gcongr
  generalize P.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have he : ‖z-a‖ ≤ 2*max r ‖a‖ := by
      have := norm_sub_le z a
      linarith [le_max_left r ‖a‖, le_max_right r ‖a‖]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, norm_mul]
    calc
      _ ≤ (2*max r ‖a‖) * (2^s.card*(s.map (fun a => max r ‖a‖)).prod) :=
        mul_le_mul he ih (norm_nonneg _) (by positivity)
      _ = _ := by ring

private theorem unit_mahler_le (P : ℂ[X]) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ 1) :
    P.mahlerMeasure ≤ 1 := by
  by_cases hp : P = 0
  · simp [hp]
  rw [mahlerMeasure, if_pos hp, ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  apply circleAverage_mono_on_of_le_circle
  · exact (analyticOnNhd_id.aeval_polynomial P).meromorphicOn.circleIntegrable_log_norm
  · intro z hz
    have he : ‖P.eval z‖ ≤ 1 := h z (by simpa [Metric.mem_sphere, dist_zero_right] using hz)
    exact Real.log_nonpos (norm_nonneg _) he

theorem radialMahler_le_of_sphere (P : ℂ[X]) {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖P.eval z‖ ≤ M) : radialMahler P r ≤ M := by
  let q := P.scaleRoots (r:ℂ)⁻¹
  let c := r^P.natDegree / M
  have hc : 0 < c := div_pos (pow_pos hr _) hM
  have hq := unit_mahler_le (C (c : ℂ) * q) (by
    intro z hz
    have he := scaleRoots_eval_mul P ((r:ℂ)*z) (r:ℂ)⁻¹
    rw [inv_mul_cancel_left₀ (by exact_mod_cast hr.ne')] at he
    have hn := h ((r:ℂ)*z) (by simp [hz, Complex.norm_real, abs_of_pos hr])
    simp only [eval_mul, eval_C, q, he, norm_mul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hc, inv_pow, c]
    field_simp
    nlinarith [pow_pos hr P.natDegree])
  rw [mahlerMeasure_mul, mahlerMeasure_const, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc] at hq
  change r^P.natDegree / M * q.mahlerMeasure ≤ 1 at hq
  rw [div_mul_eq_mul_div, div_le_one hM] at hq
  exact hq

end ZeroEvolution
end

-- TightnessMeans
noncomputable section
open MeasureTheory Filter Set Real Metric Polynomial
open scoped Topology BoundedContinuousFunction
namespace ZeroEvolution

def radialMean (μ : FiniteMeasure ℂ) (r : ℝ) := ∫ a, meanKernel 0 r a ∂μ

theorem radial_kernel_range {r : ℝ} (hr : 1 ≤ r) (a : ℂ) :
    0 ≤ meanKernel 0 r a ∧ meanKernel 0 r a ≤ log r := by
  have hp : 0 < max 1 ‖a‖ := lt_max_of_lt_left zero_lt_one
  have hl := (one_le_div hp).mpr (max_le_max hr (le_refl ‖a‖))
  have hu : max r ‖a‖ / max 1 ‖a‖ ≤ r := by
    rw [div_le_iff₀ hp]
    exact max_le (le_mul_of_one_le_right (zero_le_one.trans hr) (le_max_left ..))
      ((le_max_right ..).trans (le_mul_of_one_le_left hp.le hr))
  simpa [meanKernel] using And.intro (log_nonneg hl) (log_le_log (zero_lt_one.trans_le hl) hu)

private def meanTest (r : ℝ) (hr : 1 ≤ r) : ℂ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (meanKernel 0 r)
    (continuous_meanKernel 0 (zero_lt_one.trans_le hr)) (log r)
    (fun a => by simpa [Real.norm_eq_abs, abs_of_nonneg (radial_kernel_range hr a).1] using
      (radial_kernel_range hr a).2)

theorem radialMean_le_disk_mass (μ : FiniteMeasure ℂ) {r : ℝ} (hr : 1 ≤ r) :
    radialMean μ r ≤ (μ : Measure ℂ).real (closedBall 0 r) * log r := by
  let D : Set ℂ := closedBall 0 r
  have hD : MeasurableSet D := isClosed_closedBall.measurableSet
  have h : ∀ a : ℂ, meanKernel 0 r a ≤ D.indicator (fun _ => log r) a := by
    intro a
    by_cases ha : a ∈ D
    · simpa [ha] using (radial_kernel_range hr a).2
    · have he : r < ‖a‖ := by simpa [D, mem_closedBall] using ha
      simp [indicator_of_notMem ha, meanKernel, max_eq_right he.le,
        max_eq_right (hr.trans he.le), (zero_lt_one.trans (hr.trans_lt he)).ne']
  calc
    _ ≤ ∫ a, D.indicator (fun _ => log r) a ∂(μ : Measure ℂ) :=
      integral_mono ((meanTest r hr).integrable _) ((integrable_const _).indicator hD) h
    _ = _ := by rw [integral_indicator_const _ hD, smul_eq_mul]

theorem radialMean_le_mass (μ : FiniteMeasure ℂ) {r : ℝ} (hr : 1 ≤ r) :
    radialMean μ r ≤ μ.mass * log r := by
  apply (radialMean_le_disk_mass μ hr).trans
  exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (log_nonneg hr)

private theorem log_product_sum (s : Multiset ℂ) {r : ℝ} (hr : 0 < r) :
    log (s.map (fun a => max r ‖a‖)).prod - log (s.map (fun a => max 1 ‖a‖)).prod =
      (s.map (meanKernel 0 r)).sum := by
  have hpos (s : Multiset ℂ) {r : ℝ} (hr : 0 < r) : 0 < (s.map (fun a => max r ‖a‖)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact mul_pos (hr.trans_le (le_max_left ..)) ih
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, meanKernel, zero_sub, norm_neg,
      log_mul (lt_max_of_lt_left hr).ne' (hpos s hr).ne',
      log_mul (lt_max_of_lt_left zero_lt_one).ne' (hpos s zero_lt_one).ne',
      log_div (lt_max_of_lt_left hr).ne' (lt_max_of_lt_left zero_lt_one).ne']
    linarith

theorem radialMean_zeroMeasure (N : ℕ) {P : ℂ[X]} (hp : P ≠ 0) {r : ℝ} (hr : 1 ≤ r) :
    radialMean (zeroMeasure N P) r =
      (log (radialMahler P r) - log (radialMahler P 1)) / N := by
  let f := meanTest r hr
  have hr₀ := zero_lt_one.trans_le hr
  have hc : ‖P.leadingCoeff‖ ≠ 0 := norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have hprod (a : ℝ) (ha : 0 < a) : (P.roots.map (fun b => max a ‖b‖)).prod ≠ 0 := by
    intro h
    have hx := radialMahler_pos hp ha
    rw [radialMahler_product _ ha, h, mul_zero] at hx
    exact lt_irrefl _ hx
  rw [radialMahler_product _ hr₀, radialMahler_product _ zero_lt_one,
    log_mul hc (hprod r hr₀), log_mul hc (hprod 1 zero_lt_one), add_sub_add_left_eq_sub,
    log_product_sum _ hr₀]
  change (∫ a, f a ∂(zeroMeasure N P)) = _
  rw [zeroMeasure, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, integral_counting]
  simp [f, meanTest, NNReal.smul_def, smul_eq_mul, div_eq_inv_mul]

theorem Prepares.mass_eq_one {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ) :
    μ.mass = 1 := by
  apply tendsto_nhds_unique hp.2.mass
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [zeroMeasure_mass, (hp.1 n).2, hn.ne']

theorem tight_of_radialMean {ν : ℕ → FiniteMeasure ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 1 < r ∧
      ∀ᶠ n in atTop, (ν n).mass - ε ≤ radialMean (ν n) r / log r) :
    IsTightMeasureSet (range (fun n => (ν n : Measure ℂ))) := by
  apply isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt
  apply ENNReal.tendsto_nhds_zero.mpr
  intro e he
  by_cases het : e = ⊤
  · simp [het]
  have he₀ : 0 < e.toReal := ENNReal.toReal_pos he.ne' het
  obtain ⟨r, hr, hh⟩ := h e.toReal he₀
  filter_upwards [eventually_ge_atTop r] with R hR
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [hh] with n hn
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) het).mp
  have hi := radialMean_le_disk_mass (ν n) hr.le
  rw [le_div_iff₀ (log_pos hr)] at hn
  have hm := (mul_le_mul_iff_of_pos_right (log_pos hr)).mp (hn.trans hi)
  have hu := measureReal_compl (μ := (ν n : Measure ℂ)) (isClosed_closedBall (x := (0 : ℂ)) (ε := r)).measurableSet
  have ht : {x : ℂ | R < ‖x‖} ⊆ (closedBall 0 r)ᶜ := by
    intro x hx
    simpa [mem_closedBall] using hR.trans_lt hx
  have hmono := measureReal_mono (μ := (ν n : Measure ℂ)) ht
  change (ν n : Measure ℂ).real {x | R < ‖x‖} ≤ _
  rw [hu] at hmono
  have hmass : (ν n : Measure ℂ).real univ = ((ν n).mass : ℝ) := FiniteMeasure.measureReal_eq_coe_coeFn
  rw [hmass] at hmono
  linarith

end ZeroEvolution
end

-- TightnessDerivative
noncomputable section
open Polynomial MeasureTheory Filter Set Real Finset
open scoped Topology
namespace ZeroEvolution

theorem radialMahler_le_of_coeff_bound {P : ℂ[X]} {N : ℕ} (h : P.natDegree ≤ N) {r B : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (he : ∀ i ≤ P.natDegree, ‖P.coeff i‖ * r^i ≤ B) :
    radialMahler P r ≤ 2^N*B := by
  apply (radialMahler_le_sum_coeff _ hr).trans
  calc
    _ ≤ (range (P.natDegree+1)).card • B :=
      sum_le_card_nsmul _ _ B (fun i hi => he i (by simpa using hi))
    _ ≤ _ := by
      rw [card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_succ h).trans N.lt_two_pow_self) hB

theorem macDerivative_ne_zero_of_le {N k : ℕ} {P : ℂ[X]} (hp : P ≠ 0)
    (hN : P.natDegree = N) (hk : k ≤ N) : macDerivative k P ≠ 0 := by
  intro he
  have h := macDerivative_coeff P (N-k) k
  rw [he, coeff_zero, Nat.sub_add_cancel hk, ← hN, coeff_natDegree] at h
  exact (mul_ne_zero (by exact_mod_cast (Nat.choose_pos (by simpa [hN] using hk)).ne') (leadingCoeff_ne_zero.mpr hp)) h.symm

theorem radialMahler_derivative_one (P : ℂ[X]) {k : ℕ} (hk : k ≤ P.natDegree) :
    radialMahler (macDerivative k P) 1 ≤ 8^P.natDegree * radialMahler P 1 := by
  let N := P.natDegree
  have hm : 0 ≤ radialMahler P 1 := by simp [radialMahler, mahlerMeasure_nonneg]
  have h := radialMahler_le_of_coeff_bound (P := macDerivative k P) (N := N)
    (by simp [N, macDerivative_natDegree]) (r := 1) zero_lt_one
    (B := 2^N*(2^N * radialMahler P 1)) (by positivity) (by
      intro i hi
      rw [macDerivative_natDegree] at hi
      have hik : i+k ≤ N := by dsimp [N]; omega
      have hch : ((i+k).choose k : ℝ) ≤ 2^N := by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hik)
      have hcoeff := coeff_mul_pow_le_radialMahler P zero_lt_one (i+k)
      simp only [one_pow, mul_one] at hcoeff
      simpa only [one_pow, mul_one, macDerivative_coeff, norm_mul, Complex.norm_natCast] using
        mul_le_mul hch hcoeff (norm_nonneg _) (by positivity))
  calc _ ≤ _ := h
       _ = _ := by rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]; norm_num [N]

private theorem radialMahler_derivative_split (P : ℂ[X]) (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    radialMahler P r ≤ 4^P.natDegree * r^k *
      max (radialMahler P 1) (radialMahler (macDerivative k P) r) := by
  let Q := macDerivative k P
  let M := max (radialMahler P 1) (radialMahler Q r)
  have hr₀ := zero_lt_one.trans_le hr
  have hM₀ : 0 ≤ M :=
    (show 0 ≤ radialMahler P 1 by simp [radialMahler, mahlerMeasure_nonneg]).trans (le_max_left ..)
  have h := radialMahler_le_of_coeff_bound (P := P) le_rfl hr₀
    (B := 2^P.natDegree * M * r^k) (by positivity) (by
      intro i hi
      by_cases hik : i < k
      · have hc := coeff_mul_pow_le_radialMahler P zero_lt_one i
        simp only [one_pow, mul_one] at hc
        apply mul_le_mul _ (pow_le_pow_right₀ hr hik.le) (pow_nonneg hr₀.le _) (by positivity)
        exact hc.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity))
      · have hki : k ≤ i := le_of_not_gt hik
        have he : Q.coeff (i-k) = (i.choose k : ℂ)*P.coeff i := by
          simpa [Q, Nat.sub_add_cancel hki] using macDerivative_coeff P (i-k) k
        have hch : 1 ≤ (i.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hki
        have hder : ‖P.coeff i‖ ≤ ‖Q.coeff (i-k)‖ := by
          rw [he, norm_mul, Complex.norm_natCast]
          exact le_mul_of_one_le_left (norm_nonneg _) hch
        have hdeg : Q.natDegree ≤ P.natDegree := by simp [Q, macDerivative_natDegree]
        calc
          _ = ‖P.coeff i‖ * r^(i-k) * r^k := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hki]
          _ ≤ ‖Q.coeff (i-k)‖ * r^(i-k) * r^k := by gcongr
          _ ≤ (2^Q.natDegree * radialMahler Q r) * r^k := by
            exact mul_le_mul_of_nonneg_right (coeff_mul_pow_le_radialMahler Q hr₀ _) (pow_nonneg hr₀.le _)
          _ ≤ _ := by
            have hm : 0 ≤ radialMahler Q r := mul_nonneg (pow_nonneg hr₀.le _) (mahlerMeasure_nonneg _)
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr₀.le _)
            exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hdeg) (le_max_right ..) hm (by positivity))
  apply h.trans_eq
  rw [show (4:ℝ) = 2*2 by norm_num, mul_pow]
  ring

theorem radialMean_derivative_lower {N k : ℕ} (hN : 0 < N) {P : ℂ[X]} (hp : P.natDegree = N)
    (hk : k ≤ N) {r : ℝ} (hr : 1 ≤ r) :
    radialMean (zeroMeasure N P) r - (k : ℝ)/N*log r - (log 4+log 8) ≤
      radialMean (zeroMeasure N (macDerivative k P)) r := by
  let Q := macDerivative k P
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp₀ : P ≠ 0 := fun e => hN.ne' (by simpa [e] using hp.symm)
  have hq₀ : Q ≠ 0 := macDerivative_ne_zero_of_le hp₀ hp hk
  have hr₀ := zero_lt_one.trans_le hr
  have hm₁ := radialMahler_pos hp₀ zero_lt_one
  have hq₁ := radialMahler_pos hq₀ zero_lt_one
  have hqr := radialMahler_pos hq₀ hr₀
  have hbase := log_le_log hq₁ (radialMahler_derivative_one P (by simpa [hp] using hk))
  rw [log_mul (by positivity) hm₁.ne', log_pow, hp] at hbase
  have hg := log_le_log (radialMahler_pos hp₀ hr₀) (radialMahler_derivative_split P k hr)
  rw [log_mul (by positivity) (lt_max_of_lt_left hm₁).ne', log_mul (by positivity) (pow_ne_zero _ hr₀.ne'),
    log_pow, log_pow, hp] at hg
  have hpos : 0 ≤ radialMean (zeroMeasure N Q) r := integral_nonneg (fun a => (radial_kernel_range hr a).1)
  rw [radialMean_zeroMeasure _ hq₀ hr] at hpos
  have hcomp := (le_div_iff₀ hn).mp hpos
  simp only [zero_mul] at hcomp
  have h₈ : 0 ≤ (N : ℝ)*log 8 := by positivity
  change radialMean (zeroMeasure N P) r - _ - _ ≤ radialMean (zeroMeasure N Q) r
  rw [radialMean_zeroMeasure _ hp₀ hr, radialMean_zeroMeasure _ hq₀ hr]
  apply (le_div_iff₀ hn).mpr
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn.ne', mul_right_comm _ (log r), div_mul_cancel₀ _ hn.ne']
  change _ ≤ _ + log (max (radialMahler P 1) (radialMahler Q r)) at hg
  rcases le_total (radialMahler P 1) (radialMahler Q r) with he | he
  · rw [max_eq_right he] at hg
    linarith
  · rw [max_eq_left he] at hg
    linarith

theorem Prepares.derivative_tight {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    IsTightMeasureSet (Set.range (fun n => (zeroMeasure n (macDerivative (k n) (P n)) : Measure ℂ))) := by
  apply tight_of_radialMean
  intro ε hε
  let C := log 4+log 8
  have hsl := circle_mean_mass μ
  rw [hp.mass_eq_one, NNReal.coe_one] at hsl
  have hlarge := hsl.eventually_const_lt (show 1-ε/2 < 1 by linarith)
  have hlog := tendsto_log_atTop.eventually_ge_atTop ((C+1)/(ε/2))
  obtain ⟨r, h, hr, hl⟩ := (hlarge.and ((eventually_gt_atTop (1:ℝ)).and hlog)).exists
  have hl₁ : C+1 ≤ log r*(ε/2) := (div_le_iff₀ (by linarith)).mp hl
  change 1-ε/2 < radialMean μ r / log r at h
  rw [lt_div_iff₀ (log_pos hr)] at h
  refine ⟨r, hr, ?_⟩
  have hin := weak_circle_means hp.2 0 (zero_lt_one.trans hr)
  change Tendsto (fun n => radialMean (zeroMeasure n (P n)) r) atTop (𝓝 (radialMean μ r)) at hin
  filter_upwards [eventually_gt_atTop 0, hin.eventually_const_lt
    (show radialMean μ r -1 < radialMean μ r by linarith)] with n hn happrox
  have hf := radialMean_derivative_lower hn (hp.1 n).2 (hk n) hr.le
  change _ - _ - C ≤ _ at hf
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [zeroMeasure_mass, macDerivative_natDegree, (hp.1 n).2, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_natCast, Nat.cast_sub (hk n), sub_div, div_self hn', le_div_iff₀ (log_pos hr)]
  nlinarith

theorem derivative_large_value {N k : ℕ} (hN : 0 < N) {P : ℂ[X]} (hp : P.natDegree = N)
    (hk : k ≤ N) {r H : ℝ} (hr : 1 ≤ r) (hH : 0 ≤ H)
    (h : log 4 + H + (k:ℝ)/N * log r < radialMean (zeroMeasure N P) r) :
    ∃ z : ℂ, ‖z‖ = r ∧ exp (N*H) * radialMahler P 1 < ‖(macDerivative k P).eval z‖ := by
  let Q := macDerivative k P
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp₀ : P ≠ 0 := fun e => hN.ne' (by simpa [e] using hp.symm)
  have hq₀ : Q ≠ 0 := macDerivative_ne_zero_of_le hp₀ hp hk
  have hr₀ := zero_lt_one.trans_le hr
  have hM := radialMahler_pos hp₀ zero_lt_one
  have hg := log_le_log (radialMahler_pos hp₀ hr₀) (radialMahler_derivative_split P k hr)
  rw [log_mul (by positivity) (lt_max_of_lt_left hM).ne', log_mul (by positivity) (pow_ne_zero _ hr₀.ne'),
    log_pow, log_pow, hp] at hg
  rw [radialMean_zeroMeasure _ hp₀ hr, lt_div_iff₀ hn, add_mul,
    mul_right_comm _ (log r), div_mul_cancel₀ _ hn.ne'] at h
  change _ ≤ _ + log (max (radialMahler P 1) (radialMahler Q r)) at hg
  by_contra! bad
  have hb := radialMahler_le_of_sphere Q hr₀ (mul_pos (exp_pos _) hM) bad
  have hb' := log_le_log (radialMahler_pos hq₀ hr₀) hb
  rw [log_mul (exp_pos _).ne' hM.ne', log_exp] at hb'
  rcases le_total (radialMahler P 1) (radialMahler Q r) with he | he
  · rw [max_eq_right he] at hg
    linarith
  · rw [max_eq_left he] at hg
    nlinarith [mul_nonneg hn.le hH]

theorem Prepares.derivative_noncollapse {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : t < 1)
    (hk₀ : Tendsto (fun n => (k n : ℝ)/n) atTop (𝓝 t)) (H : ℝ) (hH : 0 ≤ H) :
    ∃ r : ℝ, 1 < r ∧ ∀ᶠ n : ℕ in atTop, ∃ z : ℂ, ‖z‖ = r ∧
      exp (n*H) * radialMahler (P n) 1 < ‖(macDerivative (k n) (P n)).eval z‖ := by
  have hsl := circle_mean_mass μ
  rw [hp.mass_eq_one, NNReal.coe_one] at hsl
  let δ := (1-t)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlarge := hsl.eventually_const_lt (show t+δ < 1 by dsimp [δ]; linarith)
  have hlog := tendsto_log_atTop.eventually_ge_atTop ((log 4+H+1)/δ)
  obtain ⟨r, h, hr, hl⟩ := (hlarge.and ((eventually_gt_atTop (1:ℝ)).and hlog)).exists
  have hl₁ := (div_le_iff₀ hδ).mp hl
  change t + δ < radialMean μ r / log r at h
  rw [lt_div_iff₀ (log_pos hr)] at h
  have hin := weak_circle_means hp.2 0 (zero_lt_one.trans hr)
  change Tendsto (fun n => radialMean (zeroMeasure n (P n)) r) atTop (𝓝 (radialMean μ r)) at hin
  have hg := (hin.sub (hk₀.mul_const (log r))).eventually_const_lt
    (show log 4+H < radialMean μ r-t*log r by nlinarith)
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hg] with n hn hmean
  apply derivative_large_value hn (hp.1 n).2 (hk n) hr.le hH
  linarith

end ZeroEvolution
end

-- Tightness
noncomputable section
open Polynomial MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal
namespace ZeroEvolution

theorem compact_closure_of_tight {ν : ℕ → FiniteMeasure ℂ} (hm : ∀ n, (ν n).mass ≤ 1)
    (ht : IsTightMeasureSet (range fun n => (ν n : Measure ℂ))) :
    IsCompact (closure (range ν)) := by
  obtain ⟨u, _, hu, hu₀⟩ :
      ∃ u : ℕ → ℝ≥0, StrictAnti u ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto 0
  have h (i : ℕ) : ∃ K : Set ℂ, IsCompact K ∧ ∀ n, ν n Kᶜ ≤ u i := by
    obtain ⟨K, hc, he⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht (u i)
      (by exact_mod_cast hu i)
    exact ⟨K, hc, fun n => ENNReal.coe_le_coe.mp (by rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]; exact he _ (mem_range_self n))⟩
  choose K hK hs using h
  apply (isCompact_setOf_finiteMeasure_mass_le_compl_isCompact_le 1 hu₀ hK
    (Or.inl inferInstance)).closure_of_subset
  rintro ν' ⟨n,rfl⟩
  exact ⟨hm n, fun i => hs i n⟩

theorem Prepares.derivative_compact_closure {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    IsCompact (closure (range (fun n => zeroMeasure n (macDerivative (k n) (P n))))) := by
  apply compact_closure_of_tight _ (hp.derivative_tight k hk)
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · rw [zeroMeasure_mass, macDerivative_natDegree, (hp.1 n).2, div_le_one (by positivity)]
    exact_mod_cast Nat.sub_le n (k n)

theorem finiteMeasure_sequence_of_cluster {E : Type*} [Nonempty E] [TopologicalSpace E]
    [PseudoMetrizableSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {ν : ℕ → FiniteMeasure E} {η : FiniteMeasure E}
    (h : MapClusterPt η atTop ν) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ν ∘ φ) atTop (𝓝 η) := by
  by_cases hη : η = 0
  · subst η
    have hh := h.continuousAt_comp FiniteMeasure.continuous_mass.continuousAt
    obtain ⟨φ, hφ, hlim⟩ := hh.tendsto_subseq
    exact ⟨φ, hφ, FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa only [Function.comp_def, FiniteMeasure.zero_mass] using hlim)⟩
  · let F := fun μ : FiniteMeasure E => (μ.normalize, μ.mass)
    have hc : ContinuousAt F η :=
      (FiniteMeasure.tendsto_normalize_of_tendsto (μs := id) tendsto_id hη).prodMk_nhds
        FiniteMeasure.continuous_mass.continuousAt
    obtain ⟨φ, hφ, hlim⟩ := (h.continuousAt_comp hc).tendsto_subseq
    have hc₁ := (continuous_fst.tendsto _).comp hlim
    have hc₂ := (continuous_snd.tendsto _).comp hlim
    exact ⟨φ, hφ, FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass hc₁ hc₂⟩

theorem finiteMeasure_subsequence {E : Type*} [Nonempty E] [TopologicalSpace E]
    [PseudoMetrizableSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {ν : ℕ → FiniteMeasure E} (hc : IsCompact (closure (range ν))) :
    ∃ η : FiniteMeasure E, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ν ∘ φ) atTop (𝓝 η) := by
  obtain ⟨η, _, hh⟩ := hc.exists_mapClusterPt_of_frequently (l := atTop)
    (Frequently.of_forall fun n : ℕ => subset_closure (mem_range_self (f := ν) n))
  exact ⟨η, finiteMeasure_sequence_of_cluster hh⟩

theorem Prepares.derivative_subsequence {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : Tendsto (fun n => (k n : ℝ)/n) atTop (𝓝 t)) :
    ∃ η : FiniteMeasure ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ (η.mass : ℝ) = 1-t ∧
      Tendsto (fun i => zeroMeasure (φ i) (macDerivative (k (φ i)) (P (φ i)))) atTop (𝓝 η) := by
  obtain ⟨η, φ, hφ, hl⟩ := finiteMeasure_subsequence (hp.derivative_compact_closure k hk)
  refine ⟨η, φ, hφ, tendsto_nhds_unique (NNReal.tendsto_coe.mpr hl.mass) ?_, hl⟩
  have hm := tendsto_const_nhds (x := (1:ℝ)) |>.sub (ht.comp hφ.tendsto_atTop)
  apply hm.congr'
  filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop 0] with i hi
  simp only [Function.comp_apply, zeroMeasure_mass, macDerivative_natDegree, (hp.1 (φ i)).2,
    NNReal.coe_div, NNReal.coe_natCast, Nat.cast_sub (hk _), sub_div,
    div_self (by exact_mod_cast hi.ne' : (φ i : ℝ) ≠ 0)]

end ZeroEvolution
end

-- TightnessSphere
noncomputable section
open Polynomial MeasureTheory Real Set Filter Metric
open scoped Topology BoundedContinuousFunction OnePoint
namespace ZeroEvolution

abbrev PoleSphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def poleSphereHomeo : OnePoint ℂ ≃ₜ PoleSphere :=
  onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])

def includePole (b : ℂ) : PoleSphere := poleSphereHomeo (b : OnePoint ℂ)

theorem includePole_openEmbedding : Topology.IsOpenEmbedding includePole :=
  poleSphereHomeo.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

def compactifyPoles (μ : FiniteMeasure ℂ) : FiniteMeasure PoleSphere := μ.map includePole
def finitePoles (σ : FiniteMeasure PoleSphere) : FiniteMeasure ℂ := σ.comap includePole

@[simp] theorem compactifyPoles_mass (μ : FiniteMeasure ℂ) : (compactifyPoles μ).mass = μ.mass := by
  exact μ.map_apply includePole_openEmbedding.continuous.measurable MeasurableSet.univ

theorem finitePoles_mass_le (σ : FiniteMeasure PoleSphere) : (finitePoles σ).mass ≤ σ.mass :=
  FiniteMeasure.mass_comap_le _ _

theorem truncatedLogKernel_at_infinity {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    Tendsto (truncatedLogKernel δ z) (cocompact ℂ) (𝓝 0) := by
  have hn := (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop (max 1 (δ+‖z‖+1))
  have hi : Tendsto (fun b : ℂ => b⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hrat : Tendsto (fun b : ℂ => ‖1-z*b⁻¹‖) (cocompact ℂ) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℂ)) |>.sub (hi.const_mul z)).norm
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
  rw [log_one] at hlog
  apply hlog.congr'
  filter_upwards [hn] with b hb
  have hb₁ : 1 ≤ ‖b‖ := (le_max_left ..).trans hb
  have hb₀ : 0 < ‖b‖ := zero_lt_one.trans_le hb₁
  have hdist := norm_sub_norm_le b z
  rw [norm_sub_rev b z] at hdist
  have hfar : δ < ‖z-b‖ := by linarith [le_max_right 1 (δ+‖z‖+1)]
  have hfar' : 0 < ‖z-b‖ := hδ.trans hfar
  have hb' : b ≠ 0 := norm_pos_iff.mp hb₀
  have he : 1-z*b⁻¹ = (b-z)/b := by field_simp
  simp only [Function.comp_apply, truncatedLogKernel, max_eq_right hfar.le, max_eq_right hb₁, he,
    norm_div, norm_sub_rev b z, log_div hfar'.ne' hb₀.ne']

private def sphereTest {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : PoleSphere →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ((OnePoint.continuousMapMk
    ⟨truncatedLogKernel δ z, (continuous_truncatedLogKernel hδ).comp
      (continuous_const.prodMk continuous_id)⟩ 0 (by
      rw [coclosedCompact_eq_cocompact]
      exact truncatedLogKernel_at_infinity hδ z)).comp ⟨poleSphereHomeo.symm, poleSphereHomeo.symm.continuous⟩)

private theorem sphereTest_apply {δ : ℝ} (hδ : 0 < δ) (z b : ℂ) :
    sphereTest hδ z (includePole b) = truncatedLogKernel δ z b := by
  simp [sphereTest, includePole, OnePoint.continuousMapMk]

theorem sphere_truncated_limit {ν : ℕ → FiniteMeasure ℂ} {σ : FiniteMeasure PoleSphere}
    (h : Tendsto (fun n => compactifyPoles (ν n)) atTop (𝓝 σ)) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    Tendsto (fun n => ∫ b, truncatedLogKernel δ z b ∂(ν n : Measure ℂ)) atTop
      (𝓝 (∫ b, truncatedLogKernel δ z b ∂(finitePoles σ : Measure ℂ))) := by
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h (sphereTest hδ z)
  have he (μ : FiniteMeasure ℂ) : (∫ a, sphereTest hδ z a ∂(compactifyPoles μ : Measure PoleSphere)) =
      ∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ) := by
    rw [compactifyPoles, FiniteMeasure.toMeasure_map, includePole_openEmbedding.measurableEmbedding.integral_map]
    simp [sphereTest_apply]
  simp_rw [he] at ht
  convert ht using 2
  let g := sphereTest hδ z
  change (∫ b, truncatedLogKernel δ z b ∂(finitePoles σ : Measure ℂ)) = ∫ b, g b ∂(σ : Measure PoleSphere)
  simp_rw [← sphereTest_apply hδ z]
  rw [finitePoles, FiniteMeasure.toMeasure_comap, ← includePole_openEmbedding.measurableEmbedding.integral_map,
    includePole_openEmbedding.measurableEmbedding.map_comap]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  obtain ⟨a,rfl⟩ := poleSphereHomeo.surjective x
  cases a using OnePoint.rec with
  | infty => simp [sphereTest, OnePoint.continuousMapMk]
  | coe b => exact (hx ⟨b,rfl⟩).elim

theorem sphere_measure_subsequence {ν : ℕ → FiniteMeasure ℂ} {C : NNReal}
    (hm : ∀ n, (ν n).mass ≤ C) : ∃ σ : FiniteMeasure PoleSphere, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun i => compactifyPoles (ν (φ i))) atTop (𝓝 σ) := by
  letI : Nonempty PoleSphere := ⟨includePole 0⟩
  apply finiteMeasure_subsequence (ν := fun n => compactifyPoles (ν n))
  apply (isCompact_setOf_finiteMeasure_le_of_compactSpace PoleSphere C).closure_of_subset
  rintro _ ⟨n, rfl⟩
  simpa using hm n

end ZeroEvolution
end

-- TightnessSphereL1
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace ZeroEvolution

theorem truncated_potential_local_L1_of_pointwise {δ R : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hR : 0 ≤ R) {μs : ℕ → FiniteMeasure ℂ} {μ : FiniteMeasure ℂ}
    {M : ℝ} (hm : ∀ᶠ n in atTop, ((μs n).mass : ℝ) ≤ M)
    (hpt : ∀ z, Tendsto (fun n => ∫ b, truncatedLogKernel δ z b ∂(μs n : Measure ℂ))
      atTop (𝓝 (∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ)))) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      ‖(∫ b, truncatedLogKernel δ z b ∂(μs n : Measure ℂ)) -
        ∫ b, truncatedLogKernel δ z b ∂(μ : Measure ℂ)‖) atTop (𝓝 0) := by
  let P (ν : FiniteMeasure ℂ) (z : ℂ) := ∫ b, truncatedLogKernel δ z b ∂(ν : Measure ℂ)
  let C := Real.log ((1+R)/δ)
  have hC : 0 ≤ C := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have hmeas (ν : FiniteMeasure ℂ) : StronglyMeasurable (P ν) :=
    (continuous_truncatedLogKernel hδ).stronglyMeasurable.integral_prod_right'
  have hbound (ν : FiniteMeasure ℂ) {z : ℂ} (hz : ‖z‖ ≤ R) :
      ‖P ν z‖ ≤ C * (ν.mass : ℝ) :=
    norm_integral_le_of_norm_le_const (ae_of_all _ (norm_truncatedLogKernel hδ hδ₁ hz))
  let σ := volume.restrict (Metric.closedBall (0 : ℂ) R)
  haveI : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall _ _).measure_lt_top.ne
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := σ)
    (F := fun n z => ‖P (μs n) z - P μ z‖) (f := fun _ => (0:ℝ))
    (fun _ => C * M + C * (μ.mass : ℝ))
    (Eventually.of_forall (fun n => ((hmeas _).sub (hmeas _)).norm.aestronglyMeasurable))
    (by
      filter_upwards [hm] with n hn
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_closedBall] with z hz
      have hz' : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans
        (add_le_add ((hbound _ hz').trans (mul_le_mul_of_nonneg_left hn hC)) (hbound _ hz')))
    (integrable_const _)
    (ae_of_all _ fun z => by
      simpa [P] using ((hpt z).sub_const
        (P μ z)).norm)
  simpa [P, σ] using lim

theorem compactified_potential_local_L1 {μs : ℕ → FiniteMeasure ℂ} {σ : FiniteMeasure PoleSphere}
    (hμ : Tendsto (fun n => compactifyPoles (μs n)) atTop (𝓝 σ)) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫ z in Metric.closedBall (0 : ℂ) R,
      |normalizedPotential (μs n) z - normalizedPotential (finitePoles σ) z|) atTop (𝓝 0) := by
  let μ := finitePoles σ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := (σ.mass : ℝ) + (μ.mass : ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hsmall : 0 < min 1 (ε / (Real.pi * M)) :=
    lt_min zero_lt_one (div_pos hε (mul_pos Real.pi_pos hM))
  obtain ⟨δ, hd, hs⟩ := exists_between hsmall
  have hd₁ : δ ≤ 1 := (hs.trans_le (min_le_left _ _)).le
  have herr : (Real.pi * δ^2 / 2) * M < ε / 2 := by
    have h₁ := (lt_div_iff₀ (mul_pos Real.pi_pos hM)).mp (hs.trans_le (min_le_right _ _))
    have h₂ : δ^2 ≤ δ := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (mul_pos Real.pi_pos hM).le]
  have hm : ∀ᶠ n in atTop, (μs n).mass ≤ σ.mass + 1 := by
    simpa only [compactifyPoles_mass] using hμ.mass.eventually_le_const (show σ.mass < σ.mass+1 by simp)
  have hm' : ∀ᶠ n in atTop, ((μs n).mass : ℝ) ≤ (σ.mass : ℝ)+1 := by
    filter_upwards [hm] with n hn
    exact_mod_cast hn
  have ht := (truncated_potential_local_L1_of_pointwise hd hd₁ hR hm' (sphere_truncated_limit hμ hd)).eventually_lt_const (half_pos hε)
  filter_upwards [hm, ht] with n hn htn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  have hn' : ((μs n).mass : ℝ) ≤ (σ.mass : ℝ) + 1 := by exact_mod_cast hn
  have hnm : ((μs n).mass : ℝ) + (μ.mass : ℝ) ≤ M := by dsimp [M]; linarith
  have eb := mul_le_mul_of_nonneg_left hnm (show 0 ≤ Real.pi * δ^2 / 2 by positivity)
  linarith [three_potential_errors (μs n) μ hd hd₁ R]

end ZeroEvolution
end

-- TightnessOffsets
noncomputable section
open MeasureTheory Filter Set Real Metric Polynomial
open scoped Topology NNReal
namespace ZeroEvolution

def logOffset (N : ℕ) (P Q : ℂ[X]) :=
  (log (radialMahler Q 1) - log (radialMahler P 1)) / N

theorem log_growth_le {N : ℕ} (hn : 0 < N) {Q : ℂ[X]} (hq : Q ≠ 0)
    (hd : Q.natDegree ≤ N) {r : ℝ} (hr : 1 ≤ r) :
    log (radialMahler Q r) - log (radialMahler Q 1) ≤ N * log r := by
  have h := radialMean_le_mass (zeroMeasure N Q) hr
  rw [radialMean_zeroMeasure _ hq hr, zeroMeasure_mass, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_natCast, div_le_iff₀ (by exact_mod_cast hn : 0 < (N : ℝ)), mul_right_comm,
    div_mul_cancel₀ _ (by exact_mod_cast hn.ne' : (N : ℝ) ≠ 0)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (log_nonneg hr))

theorem Prepares.derivative_offsets_bounded {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} (hp : Prepares P μ)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : t < 1)
    (hk₀ : Tendsto (fun n => (k n : ℝ)/n) atTop (𝓝 t)) :
    ∃ A B : ℝ, ∀ᶠ n in atTop, logOffset n (P n) (macDerivative (k n) (P n)) ∈ Icc A B := by
  obtain ⟨r, hr, hw⟩ := hp.derivative_noncollapse k hk ht hk₀ 0 le_rfl
  refine ⟨-(log 2+log r), log 8, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hw] with n hn hs
  obtain ⟨w, hnorm, hbig⟩ := hs
  simp only [mul_zero, exp_zero, one_mul] at hbig
  let Q := macDerivative (k n) (P n)
  have hq : Q ≠ 0 := by
    intro e
    change _ < ‖Q.eval w‖ at hbig
    rw [e, eval_zero, norm_zero] at hbig
    exact (radialMahler_pos (hp.1 n).1 zero_lt_one).asymm hbig
  have hd : Q.natDegree ≤ n := by simp [Q, macDerivative_natDegree, (hp.1 n).2]
  have hg := log_growth_le hn hq hd hr.le
  have hc := log_le_log (radialMahler_pos (hp.1 n).1 zero_lt_one)
    (hbig.le.trans (eval_le_radialMahler Q (zero_lt_one.trans hr) hnorm.le))
  rw [log_mul (by positivity) (radialMahler_pos hq (zero_lt_one.trans hr)).ne', log_pow] at hc
  have hu := log_le_log (radialMahler_pos hq zero_lt_one) (radialMahler_derivative_one (P n)
    (by simpa [(hp.1 n).2] using hk n))
  rw [log_mul (by positivity) (radialMahler_pos (hp.1 n).1 zero_lt_one).ne', log_pow, (hp.1 n).2] at hu
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  change -(log 2+log r) ≤ (log (radialMahler Q 1)-log (radialMahler (P n) 1))/n ∧
    (log (radialMahler Q 1)-log (radialMahler (P n) 1))/n ≤ log 8
  rw [le_div_iff₀ hn₀, div_le_iff₀ hn₀]
  have hd' : (Q.natDegree : ℝ) ≤ n := by exact_mod_cast hd
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hd' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · linarith

end ZeroEvolution
end

-- TightnessLogs
noncomputable section
open Polynomial MeasureTheory Set Filter Metric Real
open scoped Topology
namespace ZeroEvolution

def inputNormalizedLog (N : ℕ) (P Q : ℂ[X]) (z : ℂ) :=
  (log ‖Q.eval z‖ - log (radialMahler P 1)) / N

theorem inputNormalizedLog_eq_ae (N : ℕ) (P : ℂ[X]) {Q : ℂ[X]} (hq : Q ≠ 0) :
    ∀ᵐ z : ℂ, inputNormalizedLog N P Q z =
      normalizedPotential (zeroMeasure N Q) z + logOffset N P Q := by
  have hprod : ∀ x ∈ Q.roots.map (fun a => max 1 ‖a‖), x ≠ 0 := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact (lt_max_of_lt_left zero_lt_one).ne'
  have hh : log (radialMahler Q 1) = log ‖Q.leadingCoeff‖ +
      (Q.roots.map (fun a => log (max 1 ‖a‖))).sum := by
    rw [radialMahler_product _ zero_lt_one, log_mul (norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hq))
      (Multiset.prod_ne_zero (fun h => hprod 0 h rfl)), log_multiset_prod hprod, Multiset.map_map]
    rfl
  filter_upwards [polynomialPotential_ae N Q hq] with z hz
  rw [inputNormalizedLog, normalizedPotential, hz, logOffset, hh]
  ring

theorem normalizedPotential_integrableOn (ν : FiniteMeasure ℂ) (R : ℝ) :
    IntegrableOn (normalizedPotential ν) (closedBall 0 R) := by
  let D : Set ℂ := closedBall 0 R
  let T (z : ℂ) := ∫ b, truncatedLogKernel 1 z b ∂(ν : Measure ℂ)
  have ht : IntegrableOn T D := truncated_potential_integrableOn zero_lt_one le_rfl _
  have he := (truncated_potential_error (ν : Measure ℂ) zero_lt_one le_rfl D).1
  change IntegrableOn (fun z => |T z - normalizedPotential ν z|) D at he
  have hm : Measurable (fun p : ℂ × ℂ => log ‖p.1-p.2‖ - log (max 1 ‖p.2‖)) := by fun_prop
  apply (ht.abs.add he).mono' (hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
  filter_upwards with z
  change ‖normalizedPotential ν z‖ ≤ |T z| + |T z - normalizedPotential ν z|
  have hd := abs_sub_le (normalizedPotential ν z) (T z) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at hd
  simpa [Real.norm_eq_abs, add_comm] using hd

theorem inputNormalizedLog_local_L1_of_potentials {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {η : FiniteMeasure ℂ} {c : ℝ}
    (hq : ∀ n, Q n ≠ 0) (hpot : ∀ R ≥ 0, Tendsto (fun n => ∫ z in closedBall (0 : ℂ) R,
      |normalizedPotential (zeroMeasure (d n) (Q n)) z - normalizedPotential η z|) atTop (𝓝 0))
    (hscalar : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫ z in closedBall (0 : ℂ) R,
      |inputNormalizedLog (d n) (P n) (Q n) z - (normalizedPotential η z + c)|) atTop (𝓝 0) := by
  let D : Set ℂ := closedBall 0 R
  let U (n : ℕ) := normalizedPotential (zeroMeasure (d n) (Q n))
  let C (n : ℕ) := logOffset (d n) (P n) (Q n)
  haveI : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) R).measure_lt_top.ne
  have hlim := hpot R hR
  have hoff : Tendsto (fun n => volume.real D * |C n - c|) atTop (𝓝 0) := by
    simpa using (hscalar.sub_const c).abs.const_mul (volume.real D)
  have ht := hlim.add hoff
  simp only [add_zero] at ht
  apply squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) _ ht
  intro n
  have hI : IntegrableOn (fun z => |U n z - normalizedPotential η z|) D :=
    ((normalizedPotential_integrableOn _ R).sub (normalizedPotential_integrableOn _ R)).abs
  calc
    _ ≤ ∫ z in D, |U n z - normalizedPotential η z| + |C n - c| := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) (hI.add (integrable_const _))
      filter_upwards [ae_restrict_of_ae (inputNormalizedLog_eq_ae (d n) (P n) (hq n))] with z hz
      rw [hz]
      change |U n z + C n - (normalizedPotential η z+c)| ≤ _
      rw [show U n z + C n - (normalizedPotential η z+c) =
        (U n z - normalizedPotential η z)+(C n-c) by ring]
      exact abs_add_le ..
    _ = _ := by
      rw [integral_add hI (integrable_const _), setIntegral_const, smul_eq_mul]

theorem inputNormalizedLog_local_L1 {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {η : FiniteMeasure ℂ} {c : ℝ}
    (hq : ∀ n, Q n ≠ 0) (hmeas : Tendsto (fun n => zeroMeasure (d n) (Q n)) atTop (𝓝 η))
    (hscalar : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫ z in closedBall (0 : ℂ) R,
      |inputNormalizedLog (d n) (P n) (Q n) z - (normalizedPotential η z + c)|) atTop (𝓝 0) :=
  inputNormalizedLog_local_L1_of_potentials hq (fun _ hr => normalized_potential_local_L1 hmeas hr) hscalar hR

end ZeroEvolution
end

-- TightnessPolynomialCompactness
noncomputable section
open Polynomial MeasureTheory Filter Set Metric Real
open scoped Topology NNReal
namespace ZeroEvolution

def LocallyCollapses (d : ℕ → ℕ) (P Q : ℕ → ℂ[X]) : Prop :=
  ∀ R H : ℝ, ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
    ‖(Q n).eval z‖ ≤ exp (d n * H) * radialMahler (P n) 1

theorem offset_disk_upper {N : ℕ} (hn : 0 < N) {P Q : ℂ[X]} (hp : P ≠ 0)
    (hq : Q ≠ 0) (hd : Q.natDegree ≤ N) {r : ℝ} (hr : 1 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖Q.eval z‖ ≤ exp (N*(logOffset N P Q + log 2 + log r)) * radialMahler P 1 := by
  have hr₀ := zero_lt_one.trans_le hr
  apply (eval_le_radialMahler _ hr₀ hz).trans
  apply (log_le_log_iff (mul_pos (by positivity) (radialMahler_pos hq hr₀))
    (mul_pos (exp_pos _) (radialMahler_pos hp zero_lt_one))).mp
  rw [log_mul (by positivity) (radialMahler_pos hq hr₀).ne', log_pow,
    log_mul (exp_pos _).ne' (radialMahler_pos hp zero_lt_one).ne', log_exp]
  have hg := log_growth_le hn hq hd hr
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : N * logOffset N P Q = log (radialMahler Q 1)-log (radialMahler P 1) := by
    unfold logOffset
    field_simp
  have hd' : (Q.natDegree : ℝ) ≤ N := by exact_mod_cast hd
  nlinarith [mul_le_mul_of_nonneg_right hd' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem polynomial_compact_or_collapse {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hd : ∀ n, (Q n).natDegree ≤ d n) (hd₀ : ∀ᶠ n in atTop, 0 < d n)
    {B : ℝ} (hB : ∀ᶠ n in atTop, Q n ≠ 0 → logOffset (d n) (P n) (Q n) ≤ B) :
    LocallyCollapses d P Q ∨
    ∃ (σ : FiniteMeasure PoleSphere) (c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Q (φ i) ≠ 0) ∧
      Tendsto (fun i => logOffset (d (φ i)) (P (φ i)) (Q (φ i))) atTop (𝓝 c) ∧
      Tendsto (fun i => compactifyPoles (zeroMeasure (d (φ i)) (Q (φ i)))) atTop (𝓝 σ) ∧
      ∀ R ≥ 0, Tendsto (fun i => ∫ z in closedBall (0 : ℂ) R,
        |inputNormalizedLog (d (φ i)) (P (φ i)) (Q (φ i)) z - (normalizedPotential (finitePoles σ) z+c)|)
        atTop (𝓝 0) := by
  let a (n : ℕ) := logOffset (d n) (P n) (Q n)
  by_cases h : ∃ A : ℝ, ∃ᶠ n in atTop, Q n ≠ 0 ∧ A ≤ a n
  · right
    obtain ⟨A, hA⟩ := h
    obtain ⟨ψ, hψ, hgood⟩ := extraction_of_frequently_atTop hA
    let μ (n : ℕ) := zeroMeasure (d n) (Q n)
    have hm (n : ℕ) : (μ n).mass ≤ 1 := by
      by_cases hn : d n = 0
      · simp [μ, hn]
      · change (zeroMeasure (d n) (Q n)).mass ≤ 1
        rw [zeroMeasure_mass, div_le_one (by positivity)]
        exact_mod_cast hd n
    obtain ⟨σ, ξ, hξ, hmeas⟩ := sphere_measure_subsequence (ν := μ ∘ ψ) (fun n => hm (ψ n))
    have hsub := hψ.comp hξ
    have hAb : ∀ᶠ n in atTop, a ((ψ ∘ ξ) n) ∈ Icc A B := by
      filter_upwards [hsub.tendsto_atTop.eventually hB] with n hn
      exact ⟨(hgood (ξ n)).2, hn (hgood (ξ n)).1⟩
    obtain ⟨c, _, θ, hθ, hscalar⟩ := isCompact_Icc.tendsto_subseq' hAb.frequently
    let φ := (ψ ∘ ξ) ∘ θ
    have hφ : StrictMono φ := hsub.comp hθ
    have hw : Tendsto (fun i => compactifyPoles (μ (φ i))) atTop (𝓝 σ) := hmeas.comp hθ.tendsto_atTop
    refine ⟨σ,c,φ,hφ,fun i => (hgood (ξ (θ i))).1,hscalar,hw, fun R hr => ?_⟩
    apply inputNormalizedLog_local_L1_of_potentials (fun i => (hgood (ξ (θ i))).1) _ hscalar hr
    exact fun r hr' => compactified_potential_local_L1 hw hr'
  · left
    intro R H
    let r := max 1 R
    have hr : 1 ≤ r := le_max_left ..
    have he : ∀ᶠ n in atTop, ¬ (Q n ≠ 0 ∧ H-log 2-log r ≤ a n) :=
      not_frequently.mp (fun hf => h ⟨_,hf⟩)
    filter_upwards [he,hd₀] with n hn hN
    intro z hz
    by_cases hq : Q n = 0
    · rw [hq, eval_zero, norm_zero]
      exact mul_nonneg (exp_nonneg _) (radialMahler_pos (hp n) zero_lt_one).le
    have hc : a n < H-log 2-log r := lt_of_not_ge (fun e => hn ⟨hq,e⟩)
    apply (offset_disk_upper hN (hp n) hq (hd n) hr (hz.trans (le_max_right ..))).trans
    apply mul_le_mul_of_nonneg_right _ (radialMahler_pos (hp n) zero_lt_one).le
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change a n + log 2 + log r ≤ H
    linarith

def HasPolynomialLogLimit (d : ℕ → ℕ) (P Q : ℕ → ℂ[X]) : Prop :=
  ∃ (σ : FiniteMeasure PoleSphere) (c : ℝ), (∀ i, Q i ≠ 0) ∧
    Tendsto (fun i => logOffset (d i) (P i) (Q i)) atTop (𝓝 c) ∧
    Tendsto (fun i => compactifyPoles (zeroMeasure (d i) (Q i))) atTop (𝓝 σ) ∧
    ∀ R ≥ 0, Tendsto (fun i => ∫ z in closedBall (0 : ℂ) R,
      |inputNormalizedLog (d i) (P i) (Q i) z - (normalizedPotential (finitePoles σ) z + c)|)
      atTop (𝓝 0)

theorem polynomial_alternative_subsequence {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (h : LocallyCollapses d P Q ∨ HasPolynomialLogLimit d P Q) :
    LocallyCollapses (d ∘ φ) (P ∘ φ) (Q ∘ φ) ∨ HasPolynomialLogLimit (d ∘ φ) (P ∘ φ) (Q ∘ φ) := by
  rcases h with hl | ⟨σ,c,hq,ho,hm,hl⟩
  · exact Or.inl (fun R H => hφ.tendsto_atTop.eventually (hl R H))
  · exact Or.inr ⟨σ,c,fun i => hq (φ i),ho.comp hφ.tendsto_atTop,hm.comp hφ.tendsto_atTop,
      fun R hr => (hl R hr).comp hφ.tendsto_atTop⟩

theorem extract_polynomial_alternative {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hd : ∀ n, (Q n).natDegree ≤ d n) (hd₀ : ∀ᶠ n in atTop, 0 < d n)
    {B : ℝ} (hB : ∀ᶠ n in atTop, Q n ≠ 0 → logOffset (d n) (P n) (Q n) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (LocallyCollapses (d ∘ φ) (P ∘ φ) (Q ∘ φ) ∨
      HasPolynomialLogLimit (d ∘ φ) (P ∘ φ) (Q ∘ φ)) := by
  rcases polynomial_compact_or_collapse hp hd hd₀ hB with hc | ⟨σ,c,φ,hφ,hq,ho,hm,hl⟩
  · exact ⟨id,strictMono_id,Or.inl hc⟩
  · exact ⟨φ,hφ,Or.inr ⟨σ,c,hq,ho,hm,hl⟩⟩

end ZeroEvolution
end

-- TightnessAELimits
noncomputable section
open MeasureTheory Filter Set Metric Real Polynomial
open scoped Topology ENNReal
namespace ZeroEvolution

theorem local_L1_subsequence_ae {F : ℕ → ℂ → ℝ} {G : ℂ → ℝ}
    (hI : ∀ n r, IntegrableOn (fun z => F n z - G z) (closedBall 0 r))
    (hL : ∀ r ≥ 0, Tendsto (fun n => ∫ z in closedBall (0 : ℂ) r, |F n z-G z|) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z : ℂ, Tendsto (fun n => F (φ n) z) atTop (𝓝 (G z)) := by
  have h (n : ℕ) : ∃ᶠ j in atTop, (∫ z in closedBall (0 : ℂ) (n:ℝ), |F j z-G z|) ≤ 1/((n : ℝ)+1) :=
    ((hL (n:ℝ) (by positivity)).eventually_le_const (by positivity)).frequently
  obtain ⟨ψ, hψ, he⟩ := extraction_forall_of_frequently h
  let D (n : ℕ) := closedBall (0 : ℂ) (n : ℝ)
  let u (n : ℕ) := (D n).indicator (fun z => F (ψ n) z - G z)
  have hu (i : ℕ) : Integrable (u i) := (hI _ _).integrable_indicator measurableSet_closedBall
  have hnorm (i : ℕ) : (∫ z, ‖u i z‖) ≤ 1/((i:ℝ)+1) := by
    simpa only [u, norm_indicator_eq_indicator_norm, integral_indicator measurableSet_closedBall,
      D, Real.norm_eq_abs] using he i
  have h₀ := squeeze_zero (fun n => integral_nonneg (fun _ => norm_nonneg _)) hnorm
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n => eLpNorm (u n) 1 volume) atTop (𝓝 0) := by
    have heq n : eLpNorm (u n) 1 volume = ENNReal.ofReal (∫ z, ‖u n z‖) := by
      rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_norm_eq_lintegral_enorm (hu n)]
    simpa [heq] using! ENNReal.continuous_ofReal.continuousAt.tendsto.comp h₀
  have hm : TendstoInMeasure volume u atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero (fun n => (hu n).aestronglyMeasurable)
      aestronglyMeasurable_zero (by simpa using h1)
  obtain ⟨θ,hθ,hh⟩ := hm.exists_seq_tendsto_ae
  refine ⟨ψ ∘ θ,hψ.comp hθ, ?_⟩
  filter_upwards [hh] with z hz
  have hd : ∀ᶠ n in atTop, z ∈ D (θ n) := by
    simpa [D, mem_closedBall] using
      (tendsto_natCast_atTop_atTop.comp hθ.tendsto_atTop).eventually_ge_atTop ‖z‖
  have hh' : Tendsto (fun n => F (ψ (θ n)) z-G z) atTop (𝓝 0) := by
    apply hz.congr'
    filter_upwards [hd] with n hn
    exact indicator_of_mem hn _
  simpa using hh'.add_const (G z)

def normalizedModulus (N : ℕ) (P Q : ℂ[X]) (z : ℂ) : ℝ :=
  (‖Q.eval z‖ / radialMahler P 1) ^ ((N : ℝ)⁻¹)

theorem normalizedModulus_ae (N : ℕ) {P Q : ℂ[X]} (hp : P ≠ 0) (hq : Q ≠ 0) :
    ∀ᵐ z : ℂ, normalizedModulus N P Q z = exp (inputNormalizedLog N P Q z) := by
  classical
  have hz : ∀ᵐ z : ℂ, z ∉ Q.roots.toFinset := by
    simpa only [ae_iff, not_not, Finset.setOf_mem] using Q.roots.toFinset.finite_toSet.measure_zero (μ := volume)
  filter_upwards [hz] with z h
  have hv : Q.eval z ≠ 0 := fun e => h (by simpa using (mem_roots hq).mpr e)
  have h1 := radialMahler_pos hp zero_lt_one
  rw [normalizedModulus, Real.rpow_def_of_pos (div_pos (norm_pos_iff.mpr hv) h1), inputNormalizedLog,
    log_div (norm_pos_iff.mpr hv).ne' h1.ne', div_eq_mul_inv]

theorem LocallyCollapses.modulus_tendsto {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]}
    (h : LocallyCollapses d P Q) (hp : ∀ n, P n ≠ 0) (hd : ∀ᶠ n in atTop, 0 < d n) (z : ℂ) :
    Tendsto (fun n => normalizedModulus (d n) (P n) (Q n) z) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hs := h ‖z‖ (log (ε/2))
  filter_upwards [hs,hd] with n hn hN
  have hm := radialMahler_pos (hp n) zero_lt_one
  have hN' : 0 < (d n : ℝ) := by exact_mod_cast hN
  change dist ((‖(Q n).eval z‖/radialMahler (P n) 1)^((d n : ℝ)⁻¹)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hm.le) _)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  calc
    _ ≤ exp (d n * log (ε/2)) ^ ((d n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hm.le) ((div_le_iff₀ hm).mpr (hn z le_rfl)) (inv_pos.mpr hN').le
    _ = _ := by
      rw [← exp_mul, mul_right_comm, mul_inv_cancel₀ hN'.ne', one_mul, exp_log (half_pos hε)]

theorem polynomial_modulus_ae_of_local_L1 {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {η : FiniteMeasure ℂ}
    {c : ℝ} (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0)
    (hL : ∀ R ≥ 0, Tendsto (fun n => ∫ z in closedBall (0 : ℂ) R,
      |inputNormalizedLog (d n) (P n) (Q n) z - (normalizedPotential η z+c)|) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z : ℂ, Tendsto
      (fun i => normalizedModulus (d (φ i)) (P (φ i)) (Q (φ i)) z) atTop
        (𝓝 (exp (normalizedPotential η z+c))) := by
  let U := fun z => normalizedPotential η z+c
  have hI (n : ℕ) (r : ℝ) : IntegrableOn (fun z => inputNormalizedLog (d n) (P n) (Q n) z - U z)
      (closedBall 0 r) := by
    haveI : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) r)) := isFiniteMeasure_restrict.mpr
      (isCompact_closedBall _ _).measure_lt_top.ne
    have h1 := (normalizedPotential_integrableOn (zeroMeasure (d n) (Q n)) r).add (integrable_const (logOffset (d n) (P n) (Q n)))
    have h2 := (normalizedPotential_integrableOn η r).add (integrable_const c)
    apply (h1.sub h2).congr
    filter_upwards [ae_restrict_of_ae (inputNormalizedLog_eq_ae (d n) (P n) (hq n))] with z hz
    simp only [Pi.sub_apply, Pi.add_apply, U, hz]
  obtain ⟨φ,hφ,ha⟩ := local_L1_subsequence_ae hI hL
  refine ⟨φ,hφ, ?_⟩
  filter_upwards [ha, ae_all_iff.mpr (fun i => normalizedModulus_ae (d i) (hp i) (hq i))] with z hz he
  simpa only [he, U, Function.comp_def] using (Real.continuous_exp.tendsto _).comp hz

theorem HasPolynomialLogLimit.ae_subsequence {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]}
    (h : HasPolynomialLogLimit d P Q) (hp : ∀ n, P n ≠ 0) :
    ∃ (σ : FiniteMeasure PoleSphere) (c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i, Q i ≠ 0) ∧
      Tendsto (fun i => logOffset (d i) (P i) (Q i)) atTop (𝓝 c) ∧
      Tendsto (fun i => compactifyPoles (zeroMeasure (d i) (Q i))) atTop (𝓝 σ) ∧
      ∀ᵐ z : ℂ, Tendsto (fun i => normalizedModulus (d (φ i)) (P (φ i)) (Q (φ i)) z)
        atTop (𝓝 (exp (normalizedPotential (finitePoles σ) z+c))) := by
  obtain ⟨σ,c,hq,hs,hm,hL⟩ := h
  obtain ⟨φ,hφ,ha⟩ := polynomial_modulus_ae_of_local_L1 hp hq hL
  exact ⟨σ,c,φ,hφ,hq,hs,hm,ha⟩

def IsModulusProfile (d : ℕ → ℕ) (P Q : ℕ → ℂ[X]) (F : ℂ → ℝ) : Prop :=
  (F = 0 ∧ LocallyCollapses d P Q) ∨ ∃ (σ : FiniteMeasure PoleSphere) (c : ℝ),
    F = (fun z => exp (normalizedPotential (finitePoles σ) z+c)) ∧ (∀ i, Q i ≠ 0) ∧
    Tendsto (fun i => logOffset (d i) (P i) (Q i)) atTop (𝓝 c) ∧
    Tendsto (fun i => compactifyPoles (zeroMeasure (d i) (Q i))) atTop (𝓝 σ)

theorem IsModulusProfile.subsequence {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {F : ℂ → ℝ}
    (h : IsModulusProfile d P Q F) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsModulusProfile (d ∘ φ) (P ∘ φ) (Q ∘ φ) F := by
  rcases h with ⟨he,hc⟩ | ⟨σ,c,he,hq,hs,hm⟩
  · exact Or.inl ⟨he,fun r a => hφ.tendsto_atTop.eventually (hc r a)⟩
  · exact Or.inr ⟨σ,c,he,fun n => hq (φ n),hs.comp hφ.tendsto_atTop,hm.comp hφ.tendsto_atTop⟩

theorem extract_modulus_profile {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} (hp : ∀ i, P i ≠ 0)
    (hd : ∀ᶠ i in atTop, 0 < d i) (h : LocallyCollapses d P Q ∨ HasPolynomialLogLimit d P Q) :
    ∃ (φ : ℕ → ℕ) (F : ℂ → ℝ), StrictMono φ ∧ IsModulusProfile (d ∘ φ) (P ∘ φ) (Q ∘ φ) F ∧
    ∀ᵐ z : ℂ, Tendsto (fun i => normalizedModulus (d (φ i)) (P (φ i)) (Q (φ i)) z)
      atTop (𝓝 (F z)) := by
  rcases h with hc | hl
  · exact ⟨id,0,strictMono_id,Or.inl ⟨rfl,hc⟩,ae_of_all _ (hc.modulus_tendsto hp hd)⟩
  · obtain ⟨σ,c,φ,hφ,hq,hs,hm,ha⟩ := hl.ae_subsequence hp
    exact ⟨φ,_,hφ,Or.inr ⟨σ,c,rfl,fun i => hq (φ i),hs.comp hφ.tendsto_atTop,hm.comp hφ.tendsto_atTop⟩,ha⟩

theorem weak_input_modulus_ae {d : ℕ → ℕ} {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ}
    (hp : ∀ i, P i ≠ 0) (hw : Tendsto (fun i => zeroMeasure (d i) (P i)) atTop (𝓝 μ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z : ℂ,
      Tendsto (fun i => normalizedModulus (d (φ i)) (P (φ i)) (P (φ i)) z)
        atTop (𝓝 (exp (normalizedPotential μ z))) := by
  have hi n r : IntegrableOn (fun z => normalizedPotential (zeroMeasure (d n) (P n)) z -
      normalizedPotential μ z) (closedBall 0 r) :=
    (normalizedPotential_integrableOn _ r).sub (normalizedPotential_integrableOn _ r)
  obtain ⟨φ,hφ,ha⟩ := local_L1_subsequence_ae hi (fun r hr => normalized_potential_local_L1 hw hr)
  refine ⟨φ,hφ,?_⟩
  have he (n : ℕ) : ∀ᵐ z : ℂ, normalizedModulus (d n) (P n) (P n) z =
      exp (normalizedPotential (zeroMeasure (d n) (P n)) z) := by
    filter_upwards [normalizedModulus_ae (d n) (hp n) (hp n),inputNormalizedLog_eq_ae (d n) (P n) (hp n)]
      with z hz he
    simp [hz,he,logOffset]
  filter_upwards [ha, ae_all_iff.mpr he] with z hz h
  simpa only [h, Function.comp_def] using (Real.continuous_exp.tendsto _).comp hz

end ZeroEvolution
end

-- TightnessHartogs
noncomputable section
open Filter MeasureTheory Set Metric Polynomial Real
open scoped Topology ENNReal
namespace ZeroEvolution

theorem normalizedModulus_continuous (N : ℕ) (P Q : ℂ[X]) : Continuous (normalizedModulus N P Q) :=
  (Real.continuous_rpow_const (by positivity : 0 ≤ (N : ℝ)⁻¹)).comp
    (Q.continuous.norm.div_const _)

theorem normalizedModulus_le_regularized (N : ℕ) {P Q : ℂ[X]} (hp : P ≠ 0) (hq : Q ≠ 0)
    (m : ℕ) (z : ℂ) :
    normalizedModulus N P Q z ≤ exp (logOffset N P Q + regularizedPotential (zeroMeasure N Q) ((1/2:ℝ)^m) z) := by
  let μ := zeroMeasure N Q
  let r := (1/2:ℝ)^m
  have ha : ∀ᵐ x : ℂ, normalizedModulus N P Q x ≤ exp (logOffset N P Q + regularizedPotential μ r x) := by
    filter_upwards [normalizedModulus_ae N hp hq, inputNormalizedLog_eq_ae N P hq, canonicalPotential_ae μ]
      with x he hlog hrep
    have hu : canonicalPotential μ x ≤ (regularizedPotential μ r x : EReal) :=
      iInf_le (fun j : ℕ => (regularizedPotential μ ((1/2:ℝ)^j) x : EReal)) m
    rw [hrep] at hu
    rw [he,hlog,add_comm]
    exact exp_le_exp.mpr (add_le_add le_rfl (EReal.coe_le_coe_iff.mp hu))
  have hclosed : IsClosed {x : ℂ | normalizedModulus N P Q x ≤ exp (logOffset N P Q + regularizedPotential μ r x)} :=
    isClosed_le (normalizedModulus_continuous N P Q)
      (continuous_exp.comp (continuous_const.add
        (regularizedPotential_continuous μ (δ := r) (pow_pos (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num)))))
  have hz := Measure.dense_of_ae ha z
  rw [hclosed.closure_eq] at hz
  exact hz

private theorem regularized_move_le (μ : FiniteMeasure ℂ) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (x y : ℂ) : regularizedPotential μ r x ≤ regularizedPotential μ r y +
      (μ.mass : ℝ) * log (1+‖x-y‖/r) := by
  let C := 1+‖x-y‖/r
  have hC : 1 ≤ C := by dsimp [C]; linarith [div_nonneg (norm_nonneg (x-y)) hr.le]
  have hi (w : ℂ) : Integrable (truncatedLogKernel r w) (μ : Measure ℂ) :=
    (integrable_const (log ((1+‖w‖)/r))).mono'
      (((continuous_truncatedLogKernel hr).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel hr hr' le_rfl))
  have h : ∀ b, truncatedLogKernel r x b ≤ truncatedLogKernel r y b + log C := by
    intro b
    let A := max r ‖y-b‖
    have hA : r ≤ A := le_max_left _ _
    have hh : max r ‖x-b‖ ≤ A*C := by
      apply max_le
      · exact hA.trans (le_mul_of_one_le_right (hr.le.trans hA) hC)
      · calc
          ‖x-b‖ ≤ ‖y-b‖ + ‖x-y‖ := by
            simpa [add_comm] using norm_sub_le_norm_sub_add_norm_sub x y b
          _ ≤ A + r*(‖x-y‖/r) := by rw [mul_div_cancel₀ _ hr.ne']; exact add_le_add (le_max_right _ _) le_rfl
          _ ≤ A*C := by
            dsimp [C]
            rw [mul_add, mul_one]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (by positivity))
    have hl := log_le_log (lt_max_of_lt_left hr) hh
    rw [log_mul (hr.trans_le hA).ne' (zero_lt_one.trans_le hC).ne'] at hl
    unfold truncatedLogKernel
    dsimp [A] at hl
    linarith
  have hI := integral_mono (hi x) ((hi y).add (integrable_const (log C))) h
  simpa only [Pi.add_apply,regularizedPotential,integral_add (hi y) (integrable_const (log C)), integral_const,
    smul_eq_mul, FiniteMeasure.measureReal_eq_coe_coeFn,FiniteMeasure.mass,C] using hI

theorem polynomial_hartogs_limsup_of_truncations {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {c M : ℝ}
    {η : FiniteMeasure ℂ} (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0)
    (hmass : Tendsto (fun n => ((zeroMeasure (d n) (Q n)).mass : ℝ)) atTop (𝓝 M))
    (hscalar : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    (hpot : ∀ m z, Tendsto (fun n => regularizedPotential (zeroMeasure (d n) (Q n)) ((1/2:ℝ)^m) z)
      atTop (𝓝 (regularizedPotential η ((1/2:ℝ)^m) z)))
    {x : ℕ → ℂ} {z : ℂ} (hx : Tendsto x atTop (𝓝 z)) :
    limsup (fun n => ENNReal.ofReal (normalizedModulus (d n) (P n) (Q n) (x n))) atTop ≤
      EReal.exp (canonicalPotential η z + (c : EReal)) := by
  let r (m : ℕ) := (1/2:ℝ)^m
  have hr (m : ℕ) : 0 < r m := pow_pos (by norm_num) _
  have hr' (m : ℕ) : r m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let a (m : ℕ) := regularizedPotential η (r m) z
  have hanti : Antitone (fun m => (a m : EReal)) :=
    fun i j hij => EReal.coe_le_coe (regularizedPotential_mono η (hr j)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (hr' i) z)
  have hcap : Tendsto (fun m => (a m : EReal)) atTop (𝓝 (canonicalPotential η z)) :=
    tendsto_atTop_iInf hanti
  have hc : Tendsto (fun m => (a m : EReal) + (c : EReal)) atTop (𝓝 (canonicalPotential η z + (c : EReal))) :=
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).tendsto.comp
      (hcap.prodMk_nhds tendsto_const_nhds)
  apply ge_of_tendsto ((ENNReal.continuous_exp.tendsto _).comp hc)
  filter_upwards with m
  let ν := fun n => zeroMeasure (d n) (Q n)
  have hD : Tendsto (fun n => 1+‖x n-z‖/r m) atTop (𝓝 1) := by
    simpa using (((hx.sub_const z).norm.div_const (r m)).const_add 1)
  have hE : Tendsto (fun n => ((ν n).mass : ℝ)*log (1+‖x n-z‖/r m)) atTop (𝓝 0) := by
    change Tendsto (fun n => ((ν n).mass : ℝ)) _ _ at hmass
    simpa only [Function.comp_def,Real.log_one,mul_zero] using
      hmass.mul ((continuousAt_log one_ne_zero).tendsto.comp hD)
  have hB := hscalar.add ((hpot m z).add hE)
  simp only [add_zero] at hB
  have htop := (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_exp.tendsto _).comp hB)
  change _ ≤ EReal.exp ((a m : EReal) + c)
  rw [← EReal.coe_add,EReal.exp_coe,add_comm (a m) c,← htop.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards with n
  exact ENNReal.ofReal_le_ofReal ((normalizedModulus_le_regularized _ (hp n) (hq n) m (x n)).trans
    (exp_le_exp.mpr (add_le_add le_rfl (regularized_move_le (ν n) (hr m) (hr' m) (x n) z))))

theorem polynomial_hartogs_limsup {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {c : ℝ} {σ : FiniteMeasure PoleSphere}
    (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0)
    (hs : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (Q n))) atTop (𝓝 σ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    {x : ℕ → ℂ} {z : ℂ} (hx : Tendsto x atTop (𝓝 z)) :
    limsup (fun n => ENNReal.ofReal (normalizedModulus (d n) (P n) (Q n) (x n))) atTop ≤
      EReal.exp (canonicalPotential (finitePoles σ) z + (c : EReal)) :=
  polynomial_hartogs_limsup_of_truncations hp hq (by simpa using NNReal.tendsto_coe.mpr hs.mass)
    hc (fun _ z => sphere_truncated_limit hs (pow_pos (by norm_num) _) z) hx

theorem polynomial_hartogs_limsup_weak {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {c : ℝ} {η : FiniteMeasure ℂ}
    (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0)
    (hs : Tendsto (fun n => zeroMeasure (d n) (Q n)) atTop (𝓝 η))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    {x : ℕ → ℂ} {z : ℂ} (hx : Tendsto x atTop (𝓝 z)) :
    limsup (fun n => ENNReal.ofReal (normalizedModulus (d n) (P n) (Q n) (x n))) atTop ≤
      EReal.exp (canonicalPotential η z + (c : EReal)) :=
  polynomial_hartogs_limsup_of_truncations hp hq (NNReal.tendsto_coe.mpr hs.mass) hc
    (fun _ z => truncated_potential_weak_limit (pow_pos (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num)) hs z) hx

end ZeroEvolution
end

-- ContactJensen
noncomputable section
open Filter MeasureTheory Metric Real Set
open scoped Topology
namespace ZeroEvolution

private def rawKernel (z a : ℂ) := Real.log ‖z-a‖ - Real.log (max 1 ‖a‖)

private theorem rawKernel_upper (z a : ℂ) : rawKernel z a ≤ Real.log (1+‖z‖) := by
  have hd : 0 < max 1 ‖a‖ := lt_max_of_lt_left zero_lt_one
  have hz : 0 < 1+‖z‖ := by positivity
  by_cases he : z = a
  · simp only [he, rawKernel, sub_self, norm_zero, Real.log_zero, zero_sub]
    linarith [Real.log_nonneg (le_max_left 1 ‖a‖), Real.log_nonneg (show 1 ≤ 1+‖a‖ by simp)]
  · have hlt : 0 < ‖z-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hu : ‖z-a‖ ≤ (1+‖z‖)*max 1 ‖a‖ := by
      nlinarith [norm_sub_le z a, le_max_right 1 ‖a‖,
        mul_nonneg (norm_nonneg z) (sub_nonneg.mpr (le_max_left 1 ‖a‖))]
    have := Real.log_le_log hlt hu
    rw [log_mul hz.ne' hd.ne'] at this
    unfold rawKernel
    linarith

private theorem rawKernel_circleIntegrable (w a : ℂ) (r : ℝ) :
    CircleIntegrable (rawKernel · a) w r :=
  (circleIntegrable_log_norm_sub_const r).sub (circleIntegrable_const _ _ _)

private theorem single_pole_mean (w a : ℂ) {r : ℝ} (hr : 0 < r) :
    circleAverage (rawKernel · a) w r = meanKernel w r a := by
  unfold rawKernel
  rw [circleAverage_fun_sub (circleIntegrable_log_norm_sub_const r)
    (circleIntegrable_const _ _ _), circleAverage_const,
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne', meanKernel,
    Real.log_div (lt_max_of_lt_left hr).ne' (lt_max_of_lt_left zero_lt_one).ne',
    Real.posLog_eq_log_max_one (by positivity), ← Real.log_mul hr.ne' (by positivity),
    mul_max_of_nonneg _ _ hr.le]
  simp [hr.ne', ← mul_assoc]

theorem circle_logKernel_integrable (μ : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : ℝ × ℂ => Real.log ‖circleMap w r p.1 - p.2‖ - Real.log (max 1 ‖p.2‖))
      ((volume.restrict (Ioc 0 (2*π))).prod (μ : Measure ℂ)) := by
  let T := 2*Real.pi
  have hT : 0 < T := Real.two_pi_pos
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let F (θ : ℝ) (a : ℂ) := rawKernel (circleMap w r θ) a
  let C := Real.log (1+‖w‖+r)
  let B := Real.log ((1+‖w‖)/(min 1 r))
  have hmi : 0 < min 1 r := lt_min zero_lt_one hr
  have hC : 0 ≤ C := Real.log_nonneg (by linarith [norm_nonneg w])
  have hup (θ : ℝ) (a : ℂ) : F θ a ≤ C := by
    apply (rawKernel_upper _ _).trans
    apply Real.log_le_log (by positivity)
    have h := circleMap_mem_sphere w hr.le θ
    rw [mem_sphere_iff_norm] at h
    have h' := norm_sub_norm_le (circleMap w r θ) w
    linarith
  have hlo (a : ℂ) : -B ≤ meanKernel w r a := by
    have h := norm_truncatedLogKernel hmi (min_le_left 1 r) (le_refl ‖w‖) a
    have hd : 0 < max 1 ‖a‖ := lt_max_of_lt_left zero_lt_one
    rw [meanKernel, Real.log_div (lt_max_of_lt_left hr).ne' hd.ne']
    have h' := (abs_le.mp h).1
    unfold truncatedLogKernel at h'
    have he := Real.log_le_log (lt_max_of_lt_left hmi) (max_le_max_right ‖w-a‖ (min_le_right 1 r))
    linarith
  have hfi (a : ℂ) : Integrable (fun θ => F θ a) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (rawKernel_circleIntegrable w a r)
  have hmean (a : ℂ) : ∫ θ, F θ a ∂ν = T * meanKernel w r a := by
    have h := single_pole_mean w a hr
    rw [circleAverage, intervalIntegral.integral_of_le hT.le, smul_eq_mul] at h
    change T⁻¹ * (∫ θ, F θ a ∂ν) = _ at h
    field_simp at h
    linarith
  have hm : Measurable (Function.uncurry F) := by dsimp [F, rawKernel, Function.uncurry]; fun_prop
  have hprod : Integrable (Function.uncurry F) (ν.prod (μ : Measure ℂ)) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hfi, ?_⟩
    apply (integrable_const (2*C*T + T*B)).mono' hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    apply ae_of_all
    intro a
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    calc
      _ ≤ ∫ θ, 2*C - F θ a ∂ν := by
        apply integral_mono (hfi a).norm ((integrable_const _).sub (hfi a))
        intro θ
        change ‖F θ a‖ ≤ 2*C - F θ a
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hup θ a]
      _ = 2*C*T - T * meanKernel w r a := by
        rw [integral_sub (integrable_const _) (hfi a), integral_const, hmean, smul_eq_mul]
        rw [show ν.real univ = T by
          rw [show ν = volume.restrict (Ioc 0 T) from rfl, measureReal_restrict_apply_univ,
            Real.volume_real_Ioc_of_le hT.le, sub_zero]]
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hlo a) hT.le]
  exact hprod

theorem circleAverage_normalizedPotential (μ : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    CircleIntegrable (normalizedPotential μ) w r ∧
    circleAverage (normalizedPotential μ) w r = ∫ a, meanKernel w r a ∂μ := by
  let T := 2*Real.pi
  have hT : 0 < T := Real.two_pi_pos
  let ν := (volume : Measure ℝ).restrict (Ioc 0 T)
  let F (θ : ℝ) (a : ℂ) := rawKernel (circleMap w r θ) a
  have hmean (a : ℂ) : ∫ θ, F θ a ∂ν = T * meanKernel w r a := by
    have h := single_pole_mean w a hr
    rw [circleAverage, intervalIntegral.integral_of_le hT.le, smul_eq_mul] at h
    change T⁻¹ * (∫ θ, F θ a ∂ν) = _ at h
    field_simp at h
    linarith
  have hprod : Integrable (Function.uncurry F) (ν.prod (μ : Measure ℂ)) :=
    circle_logKernel_integrable μ w hr
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hprod.integral_prod_left, ?_⟩
  rw [circleAverage, intervalIntegral.integral_of_le hT.le, smul_eq_mul]
  change T⁻¹ * (∫ θ, ∫ a, F θ a ∂(μ : Measure ℂ) ∂ν) = _
  rw [integral_integral_swap hprod, show (fun a => ∫ θ, F θ a ∂ν) = _ from funext hmean,
    integral_const_mul, inv_mul_cancel_left₀ hT.ne']

end ZeroEvolution
end

-- ContactOrder
noncomputable section
open MeasureTheory Metric Filter Real Set
open scoped Topology
namespace ZeroEvolution

theorem measurable_normalizedPotential (μ : FiniteMeasure ℂ) :
    Measurable (normalizedPotential μ) := by
  let G (p : ℂ × ℂ) := Real.log ‖p.1-p.2‖ - Real.log (max 1 ‖p.2‖)
  have h : Measurable G := by dsimp [G]; fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem meanKernel_local_bound (w a : ℂ) (r : ℝ) (hr : 0 < r) (R : ℝ) (hw : ‖w‖ ≤ R) :
    ‖meanKernel w r a‖ ≤ Real.log (r/min 1 r) + Real.log ((1+R)/(min 1 r)) := by
  let d := min 1 r
  have hd : 0 < d := lt_min zero_lt_one hr
  have hdr : d ≤ r := min_le_right .. 
  have hδ := norm_truncatedLogKernel hd (min_le_left ..) hw a
  have hp : 0 < max d ‖w-a‖ := lt_max_of_lt_left hd
  have hq : 0 < max r ‖w-a‖ := lt_max_of_lt_left hr
  have hD : 0 < max 1 ‖a‖ := lt_max_of_lt_left zero_lt_one
  have hratio : max r ‖w-a‖ / max d ‖w-a‖ ≤ r/d := by
    apply (div_le_iff₀ hp).mpr
    apply max_le
    · calc r = (r/d)*d := (div_mul_cancel₀ _ hd.ne').symm
           _ ≤ _ := by gcongr; apply le_max_left
    · exact (le_max_right ..).trans (le_mul_of_one_le_left hp.le ((one_le_div hd).mpr hdr))
  have hg := log_le_log (div_pos hq hp) hratio
  rw [log_div hq.ne' hp.ne'] at hg
  have hh := Real.log_le_log hp (max_le_max_right ‖w-a‖ hdr)
  rw [meanKernel, Real.log_div hq.ne' hD.ne', Real.norm_eq_abs, abs_le]
  rw [truncatedLogKernel, Real.norm_eq_abs, abs_le] at hδ
  change - (log (r/d) + _) ≤ _ ∧ _ ≤ _
  constructor <;> linarith [Real.log_nonneg ((one_le_div hd).mpr hdr)]

theorem integrable_meanKernel (μ : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (meanKernel w r) (μ : Measure ℂ) :=
  (integrable_const _).mono' (continuous_meanKernel w hr).aestronglyMeasurable
    (ae_of_all _ fun a => meanKernel_local_bound w a r hr _ le_rfl)

theorem continuous_mean_potential (μ : FiniteMeasure ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous (fun w => ∫ a, meanKernel w r a ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro w
  apply continuousAt_of_dominated (bound := fun _ => log (r/min 1 r) + log ((1+(‖w‖+1))/min 1 r))
  · exact .of_forall fun z => (continuous_meanKernel z hr).aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt.eventually_lt_const (show ‖w‖ < ‖w‖+1 by linarith)]
      with z hz
    exact ae_of_all _ (fun a => meanKernel_local_bound z a r hr _ hz.le)
  · exact integrable_const _
  · apply ae_of_all
    intro a
    change ContinuousAt (fun z : ℂ => Real.log ((max r ‖z-a‖)/max 1 ‖a‖)) w
    exact (((continuous_const.max (continuous_id.sub continuous_const).norm).div_const _).log
      (fun z => (div_pos (lt_max_of_lt_left hr) (lt_max_of_lt_left zero_lt_one)).ne')).continuousAt

theorem ae_circles_of_ae {p : ℂ → Prop} (hm : MeasurableSet {z | p z})
    (hp : ∀ᵐ z ∂(volume : Measure ℂ), p z) (r : ℝ) :
    ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ t ∂(volume.restrict (Ioc 0 (2*π))), p (circleMap z r t) := by
  have hf : Measurable (fun q : ℝ × ℂ => circleMap q.2 r q.1) := by unfold circleMap; fun_prop
  apply (Measure.ae_ae_comm (p := fun t z => p (circleMap z r t)) (hf hm)).mp
  apply ae_of_all
  intro t
  simpa [circleMap] using (measurePreserving_add_right (volume : Measure ℂ)
    (circleMap 0 r t)).quasiMeasurePreserving.ae hp

theorem mean_comparison_of_ae {μ ν : FiniteMeasure ℂ} {c : ℝ}
    (h : ∀ᵐ z ∂(volume : Measure ℂ), normalizedPotential μ z ≤ normalizedPotential ν z + c)
    (w : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ a, meanKernel w r a ∂μ) ≤ (∫ a, meanKernel w r a ∂ν) + c := by
  let ang := (volume : Measure ℝ).restrict (Ioc 0 (2*π))
  have he := ae_circles_of_ae (measurableSet_le (measurable_normalizedPotential μ)
    ((measurable_normalizedPotential ν).add_const c)) h r
  have hi (η : FiniteMeasure ℂ) (z : ℂ) :
      Integrable (fun t => normalizedPotential η (circleMap z r t)) ang :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
      (circleAverage_normalizedPotential η z hr).1
  have hh : ∀ᵐ z ∂(volume : Measure ℂ),
      (∫ a, meanKernel z r a ∂μ) ≤ (∫ a, meanKernel z r a ∂ν) + c := by
    filter_upwards [he] with z hz
    rw [← (circleAverage_normalizedPotential μ z hr).2, ← (circleAverage_normalizedPotential ν z hr).2]
    have h₁ := integral_mono_ae (hi μ z) ((hi ν z).add (integrable_const c)) hz
    simp only [Pi.add_apply] at h₁
    rw [integral_add (hi ν z) (integrable_const c), integral_const, smul_eq_mul] at h₁
    have h₂ : ang.real univ = 2*π := by
      rw [show ang = volume.restrict (Ioc 0 (2*π)) from rfl, measureReal_restrict_apply_univ,
        Real.volume_real_Ioc_of_le two_pi_pos.le, sub_zero]
    rw [h₂] at h₁
    simp only [circleAverage, smul_eq_mul, intervalIntegral.integral_of_le two_pi_pos.le]
    change _ ≤ (2*π)⁻¹ * (∫ t, normalizedPotential ν (circleMap z r t) ∂ang) + c
    calc _ ≤ (2*π)⁻¹ * ((∫ t, normalizedPotential ν (circleMap z r t) ∂ang) + 2*π*c) :=
            mul_le_mul_of_nonneg_left h₁ (by positivity)
         _ = _ := by field_simp
  have hw := Measure.dense_of_ae (μ := volume) hh w
  rw [(isClosed_le (continuous_mean_potential μ hr) ((continuous_mean_potential ν hr).add_const c)).closure_eq] at hw
  exact hw

end ZeroEvolution
end

-- ContactRepresentative
noncomputable section
open Filter MeasureTheory Metric Real Set
open scoped Topology ENNReal
namespace ZeroEvolution

theorem canonicalPotential_le_mean (μ : FiniteMeasure ℂ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    canonicalPotential μ z ≤ ((∫ a, meanKernel z r a ∂μ) : ℝ) := by
  have hδ : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := (hδ.eventually_lt_const hr).exists
  let d := (1/2:ℝ)^n
  have hd : 0 < d := by dsimp [d]; positivity
  have hp : canonicalPotential μ z ≤ (regularizedPotential μ d z : EReal) :=
    iInf_le (fun j : ℕ => (regularizedPotential μ ((1/2:ℝ)^j) z : EReal)) n
  apply hp.trans
  apply EReal.coe_le_coe_iff.mpr
  have hEq : regularizedPotential μ d z = ∫ a, meanKernel z d a ∂μ := by
    unfold regularizedPotential meanKernel truncatedLogKernel
    congr 1
    funext a
    rw [Real.log_div (lt_max_of_lt_left hd).ne' (lt_max_of_lt_left zero_lt_one).ne']
  rw [hEq]
  apply integral_mono (integrable_meanKernel μ z hd) (integrable_meanKernel μ z hr)
  intro a
  apply log_le_log (div_pos (lt_max_of_lt_left hd) (lt_max_of_lt_left zero_lt_one))
  exact div_le_div_of_nonneg_right (max_le_max_right _ hn.le) (lt_max_of_lt_left zero_lt_one).le

private theorem mean_le_of_ae_ball {μ : FiniteMeasure ℂ} {w : ℂ} {r R c : ℝ}
    (hr : 0 < r) (hR : r < R)
    (h : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ ball w R → normalizedPotential μ z ≤ c) :
    (∫ a, meanKernel w r a ∂μ) ≤ c := by
  let D := ball w (R-r)
  have hm : MeasurableSet {z : ℂ | z ∈ ball w R → normalizedPotential μ z ≤ c} := by
    convert! (measurableSet_ball (x := w) (ε := R)).compl.union
      (measurableSet_le (measurable_normalizedPotential μ) (measurable_const (a := c))) using 1
    ext z
    simp [imp_iff_not_or]
  have he := ae_circles_of_ae hm h r
  let A := {x : ℂ | (∫ a, meanKernel x r a ∂μ) ≤ c}
  have hclosed : IsClosed (Dᶜ ∪ A) := isOpen_ball.isClosed_compl.union
    (isClosed_le (continuous_mean_potential μ hr) continuous_const)
  have hall : ∀ᵐ x ∂(volume : Measure ℂ), x ∈ Dᶜ ∪ A := by
    filter_upwards [he] with x hx
    by_cases hD : x ∈ D
    · right
      change (∫ a, meanKernel x r a ∂μ) ≤ c
      rw [← (circleAverage_normalizedPotential μ x hr).2, circleAverage, smul_eq_mul,
        intervalIntegral.integral_of_le two_pi_pos.le]
      have hpt : ∀ᵐ t ∂volume.restrict (Ioc 0 (2*π)), normalizedPotential μ (circleMap x r t) ≤ c := by
        filter_upwards [hx] with t ht
        apply ht
        change dist (circleMap x r t) w < R
        have hd : dist (circleMap x r t) x = r := circleMap_mem_sphere x hr.le t
        change dist x w < R-r at hD
        linarith [dist_triangle (circleMap x r t) x w]
      have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
        (circleAverage_normalizedPotential μ x hr).1
      have hc := integral_mono_ae hI (integrable_const c) hpt
      rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le
        two_pi_pos.le, sub_zero] at hc
      calc _ ≤ (2*π)⁻¹ * (2*π*c) := mul_le_mul_of_nonneg_left hc (by positivity)
           _ = _ := inv_mul_cancel_left₀ two_pi_pos.ne' _
    · exact Or.inl hD
  have hw := Measure.dense_of_ae hall w
  change w ∈ closure (Dᶜ ∪ A) at hw
  rw [hclosed.closure_eq] at hw
  exact hw.resolve_left (not_not.mpr (mem_ball_self (sub_pos.mpr hR)))

theorem canonicalPotential_le_of_uscAt_majorant {μ : FiniteMeasure ℂ} {F : ℂ → EReal}
    (w : ℂ) (hF : UpperSemicontinuousAt F w)
    (h : ∀ᵐ z ∂(volume : Measure ℂ), (normalizedPotential μ z : EReal) ≤ F z) :
    canonicalPotential μ w ≤ F w := by
  by_contra! hlt
  obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (hF c hc)
  have hlocal : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ ball w R → normalizedPotential μ z ≤ c :=
    h.mono fun z hz hD => EReal.coe_le_coe_iff.mp (hz.trans (hball hD).le)
  exact hc'.not_ge ((canonicalPotential_le_mean μ w (half_pos hR)).trans
    (EReal.coe_le_coe_iff.mpr (mean_le_of_ae_ball (half_pos hR) (half_lt_self hR) hlocal)))

theorem canonicalPotential_le_of_usc_majorant {μ : FiniteMeasure ℂ} {F : ℂ → EReal}
    (hF : UpperSemicontinuous F)
    (h : ∀ᵐ z ∂(volume : Measure ℂ), (normalizedPotential μ z : EReal) ≤ F z) (w : ℂ) :
    canonicalPotential μ w ≤ F w :=
  canonicalPotential_le_of_uscAt_majorant w (hF w) h

end ZeroEvolution
end

-- TightnessHartogsDisks
noncomputable section
open Filter MeasureTheory Set Metric Real Polynomial
open scoped Topology ENNReal
namespace ZeroEvolution

theorem disk_polynomial_growth (Q : ℂ[X]) (w : ℂ) {r M : ℝ} (hr : 0 < r)
    (hM : ∀ y ∈ closedBall w r, ‖Q.eval y‖ ≤ M) (x : ℂ) :
    ‖Q.eval x‖ ≤ M * (max 1 (‖x-w‖/r))^Q.natDegree := by
  let B := (taylor w Q).comp (C (r:ℂ)*X)
  have hB (v : ℂ) : B.eval v = Q.eval ((r:ℂ)*v+w) := by simp [B,eval_comp,taylor_eval]
  have hdeg : B.natDegree ≤ Q.natDegree := by
    apply natDegree_comp_le.trans
    simp [natDegree_C_mul_X _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  have hrev (v : ℂ) (hv : v ≠ 0) : B.reverse.eval v⁻¹ * v^B.natDegree = B.eval v := by
    letI := invertibleOfNonzero hv
    simpa only [invOf_eq_inv,eval₂_id] using eval₂_reverse_mul_pow (RingHom.id ℂ) v B
  have hP : 0 ≤ M := (norm_nonneg _).trans (hM w (mem_closedBall_self hr.le))
  by_cases hx : ‖x-w‖/r ≤ 1
  · simpa [max_eq_left hx] using hM x (by
      simpa [mem_closedBall,dist_eq_norm] using (div_le_one hr).mp hx)
  let v := (x-w)/(r:ℂ)
  have hv : ‖v‖ = ‖x-w‖/r := by simp [v,abs_of_pos hr]
  have hv₁ : 1 < ‖v‖ := by rw [hv]; exact lt_of_not_ge hx
  have hv₀ : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv₁)
  have hR : ‖B.reverse.eval v⁻¹‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 1) isBounded_ball B.reverse.differentiable.diffContOnCl
    · intro y hy
      rw [frontier_ball _ one_ne_zero] at hy
      have hy' : ‖y‖ = 1 := by simpa [mem_sphere] using hy
      have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy']; exact one_ne_zero)
      have he := congrArg norm (hrev y⁻¹ (inv_ne_zero hy₀))
      simp only [inv_inv,norm_mul,norm_pow,norm_inv,hy',inv_one,one_pow,mul_one,hB] at he
      apply he.trans_le (hM _ ?_)
      simp [mem_closedBall,dist_eq_norm,norm_mul,norm_inv,hy',abs_of_pos hr]
    · rw [closure_ball _ one_ne_zero]
      simp only [mem_closedBall,dist_zero_right,norm_inv]
      exact inv_le_one_of_one_le₀ hv₁.le
  have he : (r:ℂ)*v+w=x := by dsimp [v]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),sub_add_cancel]
  have hBx : B.eval v = Q.eval x := (hB v).trans (congrArg Q.eval he)
  rw [← hBx,← hrev v hv₀,norm_mul,norm_pow,max_eq_right (le_of_not_ge hx),← hv]
  exact mul_le_mul hR (pow_le_pow_right₀ hv₁.le hdeg) (by positivity) hP

def compactModulus (N : ℕ) (P Q : ℂ[X]) (K : Set ℂ) : ℝ≥0∞ :=
  ⨆ x : K, ENNReal.ofReal (normalizedModulus N P Q x)

theorem compactModulus_attained (N : ℕ) (P Q : ℂ[X]) {K : Set ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ x ∈ K, compactModulus N P Q K = ENNReal.ofReal (normalizedModulus N P Q x) := by
  obtain ⟨x,hx,hm⟩ := hK.exists_isMaxOn hne
    ((ENNReal.continuous_ofReal.comp (normalizedModulus_continuous N P Q)).continuousOn)
  exact ⟨x,hx,hm.iSup_eq hx⟩

theorem normalizedModulus_disk_growth {P Q : ℂ[X]} (hp : P ≠ 0) {N : ℕ} (hd : Q.natDegree ≤ N)
    (w : ℂ) {r : ℝ} (hr : 0 < r) (x : ℂ) :
    ENNReal.ofReal (normalizedModulus N P Q x) ≤ compactModulus N P Q (closedBall w r) *
      ENNReal.ofReal (max 1 (‖x-w‖/r)) := by
  let A := max 1 (‖x-w‖/r)
  have hA : 1 ≤ A := le_max_left _ _
  have hp' := radialMahler_pos hp zero_lt_one
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall w r).exists_isMaxOn
    ⟨w,mem_closedBall_self hr.le⟩ Q.continuous.norm.continuousOn
  have hg := disk_polynomial_growth Q w hr (fun y hy => isMaxOn_iff.mp hmax y hy) x
  have hg' : ‖Q.eval x‖/radialMahler P 1 ≤ (‖Q.eval y‖/radialMahler P 1)*A^N := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hd) (norm_nonneg _))) hp'.le
  have hreal : normalizedModulus N P Q x ≤ normalizedModulus N P Q y * A := by
    rcases N with _ | N
    · simpa [normalizedModulus] using hA
    apply (Real.rpow_le_rpow (by positivity) hg' (by positivity : 0 ≤ (((N+1 : ℕ):ℝ))⁻¹)).trans_eq
    unfold normalizedModulus
    rw [Real.mul_rpow (div_nonneg (norm_nonneg _) hp'.le) (pow_nonneg (zero_le_one.trans hA) _),
      Real.pow_rpow_inv_natCast (zero_le_one.trans hA) (Nat.succ_ne_zero _)]
  apply (ENNReal.ofReal_le_ofReal hreal).trans
  have hy₀ : 0 ≤ normalizedModulus N P Q y := Real.rpow_nonneg (div_nonneg (norm_nonneg _) hp'.le) _
  rw [ENNReal.ofReal_mul hy₀]
  apply mul_le_mul_left
  exact le_iSup (fun z : closedBall w r => ENNReal.ofReal (normalizedModulus N P Q z)) ⟨y,hy⟩

theorem compactModulus_limsup_le {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {F : ℂ → ℝ≥0∞}
    (hu : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ {x : ℕ → ℂ} {z : ℂ}, Tendsto x atTop (𝓝 z) →
      limsup (fun i => ENNReal.ofReal (normalizedModulus (d (φ i)) (P (φ i)) (Q (φ i)) (x i))) atTop ≤ F z)
    {K : Set ℂ} (hK : IsCompact K) (hK' : K.Nonempty) :
    limsup (fun n => compactModulus (d n) (P n) (Q n) K) atTop ≤ ⨆ x : K, F x := by
  obtain ⟨φ,hφ,ht⟩ := exists_seq_tendsto_limsup (u := fun n => compactModulus (d n) (P n) (Q n) K) (f := atTop)
  choose X hX hsup using fun i => compactModulus_attained (d (φ i)) (P (φ i)) (Q (φ i)) hK hK'
  obtain ⟨z,hz,ψ,hψ,hz'⟩ := hK.tendsto_subseq hX
  have hlim : Tendsto (fun i => ENNReal.ofReal (normalizedModulus (d (φ (ψ i))) (P (φ (ψ i))) (Q (φ (ψ i))) (X (ψ i))))
      atTop (𝓝 (limsup (fun n => compactModulus (d n) (P n) (Q n) K) atTop)) := by
    simpa only [Function.comp_def,hsup] using hφ.comp hψ.tendsto_atTop
  rw [← hlim.limsup_eq]
  exact (hu (φ ∘ ψ) (ht.comp hψ.tendsto_atTop) hz').trans (le_iSup (fun x : K => F x) ⟨z,hz⟩)

theorem canonical_modulus_le_continuous {η : FiniteMeasure ℂ} {c : ℝ} {G : ℂ → ℝ≥0∞}
    (hG : Continuous G)
    (h : ∀ᵐ z : ℂ, ENNReal.ofReal (exp (normalizedPotential η z+c)) ≤ G z) (z : ℂ) :
    EReal.exp (canonicalPotential η z + (c : EReal)) ≤ G z := by
  let F := fun x => ENNReal.log (G x) - (c : EReal)
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ha : ContinuousAt (fun y => ENNReal.log (G y) + ((-c:ℝ) : EReal)) x :=
      (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot (-c))) (Or.inr (EReal.coe_ne_top (-c)))).tendsto.comp
        (((ENNReal.continuous_log.comp hG).tendsto x).prodMk_nhds tendsto_const_nhds)
    simpa only [F,sub_eq_add_neg,EReal.coe_neg] using ha
  have hcap : canonicalPotential η z ≤ F z := by
    apply canonicalPotential_le_of_uscAt_majorant z hF.continuousAt.upperSemicontinuousAt
    filter_upwards [h] with x hx
    apply (EReal.addLECancellable_coe c).add_le_add_iff_right.mp
    change (normalizedPotential η x : EReal) + c ≤ ENNReal.log (G x) - c + c
    rw [EReal.sub_add_cancel,← EReal.coe_add]
    simpa only [ENNReal.log_ofReal_of_pos (exp_pos _),Real.log_exp] using ENNReal.log_le_log hx
  have hh := add_le_add hcap (le_refl (c : EReal))
  change _ ≤ ENNReal.log (G z) - c + c at hh
  rw [EReal.sub_add_cancel] at hh
  simpa using EReal.exp_le_exp_iff.mpr hh

theorem canonical_disk_le_liminf {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {η : FiniteMeasure ℂ} {c : ℝ}
    (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0) (hd : ∀ n, (Q n).natDegree ≤ d n)
    (hL : ∀ R ≥ 0, Tendsto (fun n => ∫ z in closedBall (0 : ℂ) R,
      |inputNormalizedLog (d n) (P n) (Q n) z - (normalizedPotential η z+c)|) atTop (𝓝 0))
    (w : ℂ) {r : ℝ} (hr : 0 < r) :
    (⨆ x : closedBall w r, EReal.exp (canonicalPotential η x + (c : EReal))) ≤
      liminf (fun i => compactModulus (d i) (P i) (Q i) (closedBall w r)) atTop := by
  let M := fun i => compactModulus (d i) (P i) (Q i) (closedBall w r)
  let B := liminf M atTop
  let A := fun z : ℂ => ENNReal.ofReal (max 1 (‖z-w‖/r))
  have hA : Continuous A := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hA₀ (z : ℂ) : A z ≠ 0 := (ENNReal.ofReal_pos.mpr (lt_max_of_lt_left zero_lt_one)).ne'
  have hA₁ (z : ℂ) : A z ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨φ,hφ,ht⟩ := exists_seq_tendsto_liminf (u := M) (f := atTop)
  obtain ⟨ψ,hψ,hlim⟩ := polynomial_modulus_ae_of_local_L1 (d := d ∘ φ) (P := P ∘ φ) (Q := Q ∘ φ)
    (fun i => hp _) (fun i => hq _) (fun R hR => (hL R hR).comp ht)
  have hb : ∀ᵐ z : ℂ, ENNReal.ofReal (exp (normalizedPotential η z+c)) ≤ B*A z := by
    filter_upwards [hlim] with z hz
    apply le_of_tendsto_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hz)
      (ENNReal.Tendsto.mul_const (hφ.comp hψ.tendsto_atTop) (Or.inr (hA₁ z)))
    exact Eventually.of_forall fun i => normalizedModulus_disk_growth (hp _) (hd (φ (ψ i))) w hr z
  apply iSup_le
  intro x
  have hh := canonical_modulus_le_continuous (G := fun z => B*A z)
    (continuous_const.ennreal_mul hA (fun z => Or.inr (hA₁ z)) (fun z => Or.inl (hA₀ z))) hb x
  have hx : ‖(x:ℂ)-w‖/r ≤ 1 := (div_le_one hr).mpr (by rw [← dist_eq_norm]; exact mem_closedBall.mp x.property)
  have hxA : A x = 1 := by unfold A; rw [max_eq_left hx,ENNReal.ofReal_one]
  simpa only [hxA,mul_one,B,M] using hh

theorem diskModulus_tendsto {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {c : ℝ} {σ : FiniteMeasure PoleSphere}
    (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0) (hd : ∀ n, (Q n).natDegree ≤ d n)
    (hs : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (Q n))) atTop (𝓝 σ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c)) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => compactModulus (d i) (P i) (Q i) (closedBall w r)) atTop
      (𝓝 (⨆ x : closedBall w r, EReal.exp (canonicalPotential (finitePoles σ) x + (c : EReal)))) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · exact canonical_disk_le_liminf hp hq hd (fun R hR => inputNormalizedLog_local_L1_of_potentials hq
      (fun _ h => compactified_potential_local_L1 hs h) hc hR) w hr
  · refine compactModulus_limsup_le (F := fun z => EReal.exp (canonicalPotential (finitePoles σ) z + (c:EReal))) ?_ (isCompact_closedBall _ _) ⟨w,mem_closedBall_self hr.le⟩
    intro φ hφ x z hx
    exact polynomial_hartogs_limsup (d := d ∘ φ) (P := P ∘ φ) (Q := Q ∘ φ) (fun _ => hp _) (fun _ => hq _)
      (hs.comp hφ) (hc.comp hφ) hx

theorem diskModulus_tendsto_weak {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {c : ℝ} {η : FiniteMeasure ℂ}
    (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0) (hd : ∀ n, (Q n).natDegree ≤ d n)
    (hs : Tendsto (fun n => zeroMeasure (d n) (Q n)) atTop (𝓝 η))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c)) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => compactModulus (d i) (P i) (Q i) (closedBall w r)) atTop
      (𝓝 (⨆ x : closedBall w r, EReal.exp (canonicalPotential η x + (c : EReal)))) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · exact canonical_disk_le_liminf hp hq hd (fun R hR => inputNormalizedLog_local_L1 hq hs hc hR) w hr
  · refine compactModulus_limsup_le (F := fun z => EReal.exp (canonicalPotential η z + (c:EReal))) ?_ (isCompact_closedBall _ _) ⟨w,mem_closedBall_self hr.le⟩
    intro φ hφ x z hx
    exact polynomial_hartogs_limsup_weak (d := d ∘ φ) (P := P ∘ φ) (Q := Q ∘ φ) (fun _ => hp _) (fun _ => hq _)
      (hs.comp hφ) (hc.comp hφ) hx

end ZeroEvolution
end

-- HeatTransferCanonicalRates
noncomputable section
open Filter Set MeasureTheory Metric Real Polynomial
open scoped Topology ENNReal
namespace ZeroEvolution

private theorem normalized_rate_iff {n : ℕ} (hn : 0 < n) {P Q : ℂ[X]} (hp : P ≠ 0) (z : ℂ) (c : ℝ) :
    ENNReal.ofReal (normalizedModulus n P Q z) ≤ EReal.exp (c:EReal) ↔
      ‖Q.eval z‖ ≤ radialMahler P 1*Real.exp (n*c) := by
  have hp' := radialMahler_pos hp zero_lt_one
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [EReal.exp_coe,ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, normalizedModulus,
    Real.rpow_inv_le_iff_of_pos (by positivity) (Real.exp_pos _).le hn',
    Real.rpow_def_of_pos (Real.exp_pos c),Real.log_exp,div_le_iff₀ hp',mul_comm c (n:ℝ),mul_comm (Real.exp _) _]

theorem rate_from_disk_limits {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {η : FiniteMeasure ℂ} {c s : ℝ}
    (hp : ∀ n, P n ≠ 0) (hd : Tendsto d atTop atTop) {w : ℂ}
    (hs : canonicalPotential η w + c < (s:EReal))
    (hlim : ∀ r : ℝ, 0 < r → Tendsto (fun i => compactModulus (d i) (P i) (Q i) (closedBall w r)) atTop
      (𝓝 (⨆ x : closedBall w r, EReal.exp (canonicalPotential η x+(c:EReal))))) :
    LocalExponentialRate d (fun n => radialMahler (P n) 1) (fun n z => (Q n).eval z) w s := by
  obtain ⟨a,h₁,h₂⟩ := EReal.exists_between_coe_real hs
  have hshift : canonicalPotential η w < ((a-c:ℝ):EReal) := by
    rw [EReal.coe_sub,EReal.lt_sub_iff_add_lt (by simp) (by simp)]
    exact h₁
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.eventually_iff.mp ((canonicalPotential_upperSemicontinuous η w) _ hshift)
  have hsup : (⨆ x : closedBall w r, EReal.exp (canonicalPotential η x + (c:EReal))) < EReal.exp (s:EReal) := by
    apply lt_of_le_of_lt _ (EReal.exp_lt_exp_iff.mpr h₂)
    apply iSup_le
    intro x
    apply EReal.exp_le_exp_iff.mpr
    apply le_of_lt
    apply (EReal.lt_sub_iff_add_lt (by simp) (by simp)).mp
    rw [← EReal.coe_sub]
    exact hu x.2
  refine ⟨r,hr,?_⟩
  filter_upwards [(hlim r hr).eventually_lt_const hsup,hd.eventually_gt_atTop 0] with n hn hdn
  intro z hz
  apply (normalized_rate_iff hdn (hp n) z s).mp
  exact (le_iSup (fun x : closedBall w r => ENNReal.ofReal (normalizedModulus (d n) (P n) (Q n) x)) ⟨z,hz⟩).trans hn.le

theorem canonical_exponential_rate {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {σ : FiniteMeasure PoleSphere}
    {w : ℂ} {c s : ℝ} (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0) (hd : Tendsto d atTop atTop)
    (hdeg : ∀ n, (Q n).natDegree ≤ d n)
    (hσ : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (Q n))) atTop (𝓝 σ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    (hs : canonicalPotential (finitePoles σ) w+c < (s:EReal)) :
    LocalExponentialRate d (fun n => radialMahler (P n) 1) (fun n z => (Q n).eval z) w s :=
  rate_from_disk_limits hp hd hs (fun _ hr => diskModulus_tendsto hp hq hdeg hσ hc w hr)

theorem canonical_le_rate_from_disk_limits {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {η : FiniteMeasure ℂ}
    {w : ℂ} {c s : ℝ} (hp : ∀ n, P n ≠ 0) (hd : Tendsto d atTop atTop)
    (hlim : ∀ r : ℝ, 0 < r → Tendsto (fun i => compactModulus (d i) (P i) (Q i) (closedBall w r)) atTop
      (𝓝 (⨆ x : closedBall w r, EReal.exp (canonicalPotential η x+(c:EReal)))))
    (hs : LocalExponentialRate d (fun n => radialMahler (P n) 1) (fun n z => (Q n).eval z) w s) :
    canonicalPotential η w+c ≤ (s:EReal) := by
  obtain ⟨r,hr,hbound⟩ := hs
  apply EReal.exp_le_exp_iff.mp
  apply (le_iSup (fun x : closedBall w r => EReal.exp (canonicalPotential η x+(c:EReal)))
    ⟨w,mem_closedBall_self hr.le⟩).trans
  apply le_of_tendsto (hlim r hr)
  filter_upwards [hbound,hd.eventually_gt_atTop 0] with n hn hdn
  exact iSup_le fun x => (normalized_rate_iff hdn (hp n) x s).mpr (hn x x.2)

theorem canonical_le_exponential_rate {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {σ : FiniteMeasure PoleSphere}
    {w : ℂ} {c s : ℝ} (hp : ∀ n, P n ≠ 0) (hq : ∀ n, Q n ≠ 0) (hd : Tendsto d atTop atTop)
    (hdeg : ∀ n, (Q n).natDegree ≤ d n)
    (hσ : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (Q n))) atTop (𝓝 σ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (Q n)) atTop (𝓝 c))
    (hs : LocalExponentialRate d (fun n => radialMahler (P n) 1) (fun n z => (Q n).eval z) w s) :
    canonicalPotential (finitePoles σ) w+c ≤ (s:EReal) :=
  canonical_le_rate_from_disk_limits hp hd (fun _ hr => diskModulus_tendsto hp hq hdeg hσ hc w hr) hs

end ZeroEvolution
end

-- ContactDerivativeBarrier
noncomputable section
open Filter Set Metric MeasureTheory Polynomial Real
open scoped Topology
namespace ZeroEvolution

private theorem weighted_loop_bound {P : ℕ → ℂ[X]} {d k : ℕ → ℕ} {μ : FiniteMeasure ℂ}
    {w : ℂ} {a t : ℝ} (γ : EnclosingLoop 0)
    (hp : ∀ n, P n ≠ 0) (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun i => (k i : ℝ)/d i) atTop (𝓝 t))
    (hu : ∀ (x : ℂ) (b : ℝ), canonicalPotential μ x < (b:EReal) →
      LocalExponentialRate d (fun n => radialMahler (P n) 1) (fun n z => (P n).eval z) x b)
    (ha : ∀ u, canonicalPotential μ (w+γ.path u) - ((t*log ‖γ.path u‖:ℝ):EReal) < (a:EReal)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ v ∈ closedBall w r, ∀ u ∈ Icc (0:ℝ) 1,
      ‖(P n).eval (γ.path u+v)‖ ≤ (radialMahler (P n) 1*exp (d n*a))*‖γ.path u‖^(k n) := by
  let S : Set (ℝ × (ℂ × ℕ)) := {p | ‖(P p.2.2).eval (γ.path p.1+p.2.1)‖ ≤
    (radialMahler (P p.2.2) 1*exp (d p.2.2*a))*‖γ.path p.1‖^(k p.2.2)}
  have hS : S ∈ (𝓝ˢ (Icc (0:ℝ) 1)) ×ˢ ((𝓝 w) ×ˢ atTop) := by
    apply isCompact_Icc.mem_nhdsSet_prod_of_forall
    intro u _
    have hu' : canonicalPotential μ (w+γ.path u) < ((a+t*log ‖γ.path u‖:ℝ):EReal) := by
      rw [EReal.coe_add]
      exact (EReal.sub_lt_iff (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).mp (ha u)
    obtain ⟨b,hux,hba⟩ := EReal.exists_between_coe_real hu'
    obtain ⟨r,hr,hbu⟩ := hu _ b hux
    let F := (𝓝 u) ×ˢ ((𝓝 w) ×ˢ (atTop : Filter ℕ))
    have h₁ : Tendsto (fun p : ℝ × (ℂ × ℕ) => p.1) F (𝓝 u) := tendsto_fst
    have h₂ : Tendsto (fun p : ℝ × (ℂ × ℕ) => p.2.1) F (𝓝 w) := tendsto_fst.comp tendsto_snd
    have h₃ : Tendsto (fun p : ℝ × (ℂ × ℕ) => p.2.2) F atTop := tendsto_snd.comp tendsto_snd
    have hg := (γ.smooth.continuous.tendsto u).comp h₁
    have hn (v : ℝ) : ‖γ.path v‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using γ.avoids v)
    have hx := (hg.add h₂).eventually (closedBall_mem_nhds (γ.path u+w) hr)
    have hl := ((ht.comp h₃).mul ((Real.continuousAt_log (hn u)).tendsto.comp hg.norm)).const_add a
    have hh := hl.eventually_const_lt (EReal.coe_lt_coe_iff.mp hba)
    change ∀ᶠ p in F, p ∈ S
    filter_upwards [hx,hh,h₃.eventually hbu,h₃.eventually (hd.eventually_gt_atTop 0)] with p hp₁ hp₂ hp₃ hp₄
    change b < a + ((k p.2.2:ℝ)/d p.2.2)*log ‖γ.path p.1‖ at hp₂
    change ‖(P p.2.2).eval _‖ ≤ _
    rw [add_comm (γ.path u)] at hp₁
    apply (hp₃ _ hp₁).trans
    have hdn : 0 < (d p.2.2 : ℝ) := by exact_mod_cast hp₄
    have he := mul_le_mul_of_nonneg_left hp₂.le hdn.le
    rw [mul_add,← mul_assoc,mul_div_cancel₀] at he
    · rw [mul_assoc,← Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hn p.1))),
        ← Real.exp_nat_mul,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (radialMahler_pos (hp _) zero_lt_one).le
    · exact hdn.ne'
  obtain ⟨U,hU,V,hV,hi⟩ := mem_prod_iff.mp hS
  obtain ⟨W,hW,N,hN,hi'⟩ := mem_prod_iff.mp hV
  obtain ⟨r,hr,hrW⟩ := nhds_basis_closedBall.mem_iff.mp hW
  refine ⟨r,hr,?_⟩
  filter_upwards [show ∀ᶠ n : ℕ in atTop, n ∈ N from hN] with n hn
  intro v hv u hu
  exact hi (a := (u,v,n)) ⟨subset_of_mem_nhdsSet hU hu,hi' (a := (v,n)) ⟨hrW hv,hn⟩⟩

theorem derivative_cluster_le_barrier {P : ℕ → ℂ[X]} {d k : ℕ → ℕ} {μ : FiniteMeasure ℂ}
    {σ : FiniteMeasure PoleSphere} {w : ℂ} {c t : ℝ}
    (hp : ∀ n, P n ≠ 0) (hdeg : ∀ n, (P n).natDegree ≤ d n) (hd : Tendsto d atTop atTop)
    (ht : Tendsto (fun i => (k i : ℝ)/d i) atTop (𝓝 t))
    (hin : Tendsto (fun i => zeroMeasure (d i) (P i)) atTop (𝓝 μ))
    (hq : ∀ n, macDerivative (k n) (P n) ≠ 0)
    (hσ : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (macDerivative (k n) (P n)))) atTop (𝓝 σ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (macDerivative (k n) (P n))) atTop (𝓝 c)) :
    canonicalPotential (finitePoles σ) w+(c:EReal) ≤ derivativeBarrier μ w t := by
  apply le_iInf
  intro γ
  by_contra! h
  obtain ⟨s,hgs,hsv⟩ := EReal.exists_between_coe_real h
  obtain ⟨a,hga,has⟩ := EReal.exists_between_coe_real hgs
  have hi (x : ℂ) (b : ℝ) (hb : canonicalPotential μ x < (b:EReal)) :
      LocalExponentialRate d (fun n => radialMahler (P n) 1) (fun n z => (P n).eval z) x b := by
    have hoff : Tendsto (fun n => logOffset (d n) (P n) (P n)) atTop (𝓝 0) := by simp [logOffset]
    apply rate_from_disk_limits (c := 0) hp hd (by simpa using hb)
    exact fun r hr => diskModulus_tendsto_weak hp hp hdeg hin hoff x hr
  obtain ⟨r,hr,hub⟩ := weighted_loop_bound γ hp hd ht hi (fun u => (le_iSup _ u).trans_lt hga)
  have hn (u : ℝ) : ‖γ.path u‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using γ.avoids u)
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image (((γ.smooth.continuous_deriv (by simp)).norm.div
    γ.smooth.continuous.norm hn).continuousOn : ContinuousOn _ (Icc (0:ℝ) 1))
  have htop := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd).atTop_mul_const
    (sub_pos.mpr (EReal.coe_lt_coe_iff.mp has))
  apply hsv.not_ge
  apply canonical_le_exponential_rate hp hq hd (fun n => by rw [macDerivative_natDegree]; exact (Nat.sub_le ..).trans (hdeg n)) hσ hc
  refine ⟨r,hr,?_⟩
  filter_upwards [hub,htop.eventually_ge_atTop (K/(2*π))] with n hu hk
  intro v hv
  have hM := radialMahler_pos (hp n) zero_lt_one
  have hco := γ.derivative_bound (P n) v (k n) (mul_nonneg hM.le (exp_nonneg _)) (hu v hv)
    (fun u hu => (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hn u)))).mp (hK (mem_image_of_mem _ hu)))
  change K/(2*π) ≤ (d n:ℝ)*(s-a) at hk
  have hK' : K/(2*π) ≤ exp ((d n:ℝ)*(s-a)) := hk.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  calc _ ≤ _ := hco
       _ = (radialMahler (P n) 1*exp (d n*a))*(K/(2*π)) := by ring
       _ ≤ (radialMahler (P n) 1*exp (d n*a))*exp (d n*(s-a)) :=
          mul_le_mul_of_nonneg_left hK' (mul_nonneg hM.le (exp_nonneg _))
       _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring

end ZeroEvolution
end

-- SeparatorWinding
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace ZeroEvolution

def PositiveLogLift (γ : ℝ → ℂ) (p : ℂ) : Prop := ∃ f : ℝ → ℂ, Continuous f ∧
  (∀ t, Complex.exp (f t) = γ t-p) ∧ ∀ t, f (t+1)-f t = (2*Real.pi:ℂ)*I

private theorem global_log {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace X] {g : X → ℂ} (hg : Continuous g) (hn : ∀ x, g x ≠ 0) (a : X) :
    ∃ f : X → ℂ, Continuous f ∧ ∀ x, Complex.exp (f x) = g x := by
  obtain ⟨f,⟨_,he⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨g,hg⟩ : C(X,ℂ)) (Complex.exp_log (hn a)) hn
  exact ⟨f,f.continuous,fun x => congr($he x)⟩

private theorem exp_one_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → ℂ}
    (hf : Continuous f) (he : ∀ t, Complex.exp (f t) = 1) (a b : X) : f a = f b :=
  Complex.isCoveringMap_exp.const_of_comp hf (fun x y => Subtype.ext ((he x).trans (he y).symm)) a b

theorem PositiveLogLift.move {γ p : ℝ → ℂ} (hγ : Continuous γ) (hp : Continuous p)
    (hper : Function.Periodic γ 1) (hn : ∀ s t, γ t ≠ p s) (h : PositiveLogLift γ (p 0)) :
    PositiveLogLift γ (p 1) := by
  obtain ⟨g,hg,he⟩ := global_log ((hγ.comp continuous_snd).sub (hp.comp continuous_fst))
    (fun (x : ℝ × ℝ) => sub_ne_zero.mpr (hn x.1 x.2)) (0,0)
  let D (x : ℝ × ℝ) := g (x.1,x.2+1)-g x
  have hd : Continuous D := (hg.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hg
  have hD (x : ℝ × ℝ) : Complex.exp (D x) = 1 := by simp only [D,Complex.exp_sub,he,Pi.sub_apply,Function.comp_apply,hper x.2,div_self (sub_ne_zero.mpr (hn x.1 x.2))]
  obtain ⟨f,hf,hfe,hf1⟩ := h
  let d (t : ℝ) := g (0,t)-f t
  have hd' : Continuous d := (hg.comp (continuous_const.prodMk continuous_id)).sub hf
  have hd1 (t : ℝ) : Complex.exp (d t) = 1 := by simp only [d,Complex.exp_sub,he,Pi.sub_apply,Function.comp_apply,hfe,div_self (sub_ne_zero.mpr (hn 0 t))]
  have e := exp_one_const hd' hd1 1 0
  have e' : D (0,0) = (2*Real.pi:ℂ)*I := by
    dsimp [d] at e
    dsimp [D]
    have h := hf1 0
    simp only [zero_add] at h ⊢
    linear_combination e + h
  exact ⟨fun t => g (1,t),hg.comp (continuous_const.prodMk continuous_id),fun t => he (1,t),
    fun t => (exp_one_const hd hD (1,t) (0,0)).trans e'⟩

theorem positiveLogLift_of_single_crossing (γ : ℝ → ℂ) (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hn : ∀ t, γ t ≠ 0) (h₀ : (γ 0).re < 0) (h₀' : (γ 0).im = 0)
    (hs : ∀ t ∈ Ioo (0:ℝ) 1, γ t ∈ slitPlane)
    (hr : ∀ᶠ t in 𝓝[>] (0:ℝ), (γ t).im < 0) (hl : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 ≤ (γ t).im) :
    PositiveLogLift γ 0 := by
  obtain ⟨g,hg,he⟩ := global_log hc hn 0
  let T := Ioo (0:ℝ) 1
  let a : T := ⟨1/2,by constructor <;> norm_num⟩
  let D (t : T) := g t-Complex.log (γ t)
  haveI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hcD : Continuous D := (hg.comp continuous_subtype_val).sub
    ((hc.comp continuous_subtype_val).clog (fun t => hs t t.property))
  have eD (t : T) : Complex.exp (D t) = 1 := by simp only [D,Complex.exp_sub,he,exp_log (hn _),div_self (hn _)]
  let c := (D a).im
  have heq {t : ℝ} (ht : t ∈ T) : (g t).im = (γ t).arg+c := by
    have h := congrArg Complex.im (exp_one_const hcD eD ⟨t,ht⟩ a)
    change (g t-Complex.log (γ t)).im=c at h
    simp only [sub_im,log_im] at h
    linarith
  have eg : γ 1 = γ 0 := by simpa using hp 0
  have har := (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero h₀ h₀').comp
    (tendsto_nhdsWithin_iff.mpr ⟨(hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),hr⟩)
  have hal := (tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := γ 1) (by rwa [eg]) (by rwa [eg])).comp
    (tendsto_nhdsWithin_iff.mpr ⟨(hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),hl⟩)
  have h0 : (g 0).im = -Real.pi+c := tendsto_nhds_unique
    (((continuous_im.comp hg).tendsto 0).mono_left nhdsWithin_le_nhds)
    ((har.add_const c).congr' ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).mono fun _ ht => (heq ht).symm))
  have h1 : (g 1).im = Real.pi+c := tendsto_nhds_unique
    (((continuous_im.comp hg).tendsto 1).mono_left nhdsWithin_le_nhds)
    ((hal.add_const c).congr' ((show ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).mono fun _ ht => (heq ht).symm))
  let d (t : ℝ) := g (t+1)-g t
  have hd : Continuous d := (hg.comp (continuous_id.add continuous_const)).sub hg
  have hd1 (t : ℝ) : Complex.exp (d t) = 1 := by simp only [d,Complex.exp_sub,he,hp t,div_self (hn _)]
  have e0 : d 0 = (2*Real.pi:ℂ)*I := by
    apply Complex.ext
    · have e := congrArg norm (hd1 0)
      simpa only [Complex.norm_exp,norm_one,Real.exp_eq_one_iff,Complex.mul_I_re,
        Complex.mul_im,Complex.im_ofNat,ofReal_im,mul_zero,zero_mul,zero_add,neg_zero] using e
    · simp only [d,zero_add,sub_im,h1,h0,Complex.mul_I_im,Complex.mul_re,Complex.re_ofNat,ofReal_re,Complex.im_ofNat,ofReal_im,mul_zero,sub_zero]
      ring
  exact ⟨g,hg,fun t => by simpa using he t,fun t => (exp_one_const hd hd1 t 0).trans e0⟩

theorem PositiveLogLift.enclosingLoop {γ : ℝ → ℂ} {p : ℂ} (h : PositiveLogLift γ p)
    (hc : ContDiff ℝ (⊤ : ℕ∞) γ) (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1)) :
    ∃ C : EnclosingLoop 0, ∀ t, C.path t = γ t-p := by
  obtain ⟨f,hf,he,hf1⟩ := h
  refine ⟨{ path := fun t => γ t-p
            smooth := hc.sub contDiff_const
            periodic := fun t => congrArg (· - p) (hp t)
            simple := fun x hx y hy hxy => hi hx hy (sub_left_inj.mp hxy)
            angle := fun t => (f t).im
            angle_cont := continuous_im.comp hf
            wind := fun t => by
              have H := congrArg Complex.im (hf1 t)
              simp only [Complex.sub_im,Complex.mul_I_im,Complex.mul_re,Complex.re_ofNat,ofReal_re,
                Complex.im_ofNat,ofReal_im,mul_zero,sub_zero] at H
              linarith
            avoids := fun t => by rw [← he]; simpa using Complex.exp_ne_zero (f t)
            re_eq := fun t => by simp [← he,exp_re,norm_exp]
            im_eq := fun t => by simp [← he,exp_im,norm_exp] },fun _ => rfl⟩

end ZeroEvolution
end

-- SeparatorPolygon
noncomputable section
open Filter Set Real Complex
open scoped Topology
namespace ZeroEvolution

theorem smoothTransition_strictMonoOn : StrictMonoOn Real.smoothTransition (Icc 0 1) := by
  intro x hx y hy h
  by_cases h0 : x=0
  · subst x; simpa using Real.smoothTransition.pos_of_pos h
  by_cases h1 : y=1
  · subst y; simpa using Real.smoothTransition.lt_one_of_lt_one h
  have hx' : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
  have hy' : 0 < 1-y := sub_pos.mpr (lt_of_le_of_ne hy.2 h1)
  have hneg : expNegInvGlue x < expNegInvGlue y := by
    simp only [expNegInvGlue,if_neg hx'.not_ge,if_neg (hx'.trans h).not_ge,Real.exp_lt_exp,neg_lt_neg_iff]
    exact (inv_lt_inv₀ (hx'.trans h) hx').2 h
  unfold Real.smoothTransition
  rw [div_lt_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)]
  have hmul := mul_lt_mul_of_pos_right hneg (expNegInvGlue.pos_of_pos hy')
  have hmul' := mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith : 1-y ≤ 1-x))
    (expNegInvGlue.nonneg y)
  nlinarith

def polygonPath (v : ℤ → ℂ) (s : ℝ) : ℂ :=
  v ⌊s⌋ + (Real.smoothTransition (s-⌊s⌋):ℂ)*(v (⌊s⌋+1)-v ⌊s⌋)

theorem polygonPath_on (v : ℤ → ℂ) (k : ℤ) {s : ℝ} (hs : s ∈ Icc (k:ℝ) (k+1)) :
    polygonPath v s = v k + (Real.smoothTransition (s-k):ℂ)*(v (k+1)-v k) := by
  rcases lt_or_eq_of_le hs.2 with h|h
  · simp [polygonPath,Int.floor_eq_iff.mpr ⟨hs.1,h⟩]
  · rw [h]
    simp [polygonPath,Int.floor_add_one]

theorem polygonPath_smooth (v : ℤ → ℂ) : ContDiff ℝ (⊤ : ℕ∞) (polygonPath v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let k := ⌊x⌋
  have hk : (k:ℝ) ≤ x := Int.floor_le x
  have hk' : x < (k:ℝ)+1 := Int.lt_floor_add_one x
  let f (s : ℝ) := v k+(Real.smoothTransition (s-k):ℂ)*(v (k+1)-v k)-
    (1-(Real.smoothTransition (s-(k-1:ℤ)):ℂ))*(v k-v (k-1))
  have hreal : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofReal : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hstep (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (Real.smoothTransition (s-a):ℂ)) :=
    hreal.comp (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hc : ContDiff ℝ (⊤ : ℕ∞) f := (contDiff_const.add ((hstep k).mul contDiff_const)).sub
    ((contDiff_const.sub (hstep (k-1:ℤ))).mul contDiff_const)
  apply hc.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by linarith : (k:ℝ)-1 < x) hk'] with s hs
  by_cases h : (k:ℝ) ≤ s
  · rw [polygonPath_on v k ⟨h,hs.2.le⟩]
    dsimp only [f]
    rw [Real.smoothTransition.one_of_one_le (by push_cast; linarith : 1 ≤ s-(k-1:ℤ))]
    simp
  · have hs' : s ∈ Icc ((k-1:ℤ):ℝ) ((k-1:ℤ)+1:ℝ) := by push_cast; constructor <;> linarith [hs.1]
    rw [polygonPath_on v (k-1) hs']
    simp only [f,sub_add_cancel,Real.smoothTransition.zero_of_nonpos (by linarith : s-k ≤ 0),ofReal_zero,zero_mul,add_zero]
    ring

theorem polygonPath_periodic {v : ℤ → ℂ} {m : ℤ} (h : Function.Periodic v m) :
    Function.Periodic (polygonPath v) (m:ℝ) := by
  intro s
  unfold polygonPath
  rw [Int.floor_add_intCast,h,show ⌊s⌋+m+1=⌊s⌋+1+m by omega,h,Int.cast_add]
  ring_nf

theorem polygonPath_simple (v : ℤ → ℂ) {m : ℕ} (hm : 0 < m)
    (h : ∀ i ∈ Ico (0:ℤ) m, ∀ j ∈ Ico (0:ℤ) m, ∀ a ∈ Ico (0:ℝ) 1, ∀ b ∈ Ico (0:ℝ) 1,
      v i+(a:ℂ)*(v (i+1)-v i) = v j+(b:ℂ)*(v (j+1)-v j) → i=j ∧ a=b) :
    InjOn (fun t : ℝ => polygonPath v (m*t)) (Ico 0 1) := by
  intro s hs t ht e
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hb (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : ⌊(m:ℝ)*x⌋ ∈ Ico (0:ℤ) m := by
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg hm'.le hx.1),Int.floor_lt.mpr ?_⟩
    push_cast
    nlinarith [mul_lt_mul_of_pos_left hx.2 hm']
  have hh (x : ℝ) : x-⌊x⌋ ∈ Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x),by linarith [Int.lt_floor_add_one x]⟩
  have hh' (x : ℝ) : Real.smoothTransition (x-⌊x⌋) ∈ Ico (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.lt_one_of_lt_one (hh x).2⟩
  obtain ⟨hi,ha⟩ := h _ (hb s hs) _ (hb t ht) _ (hh' _) _ (hh' _) e
  have eq := smoothTransition_strictMonoOn.injOn (Ico_subset_Icc_self (hh ((m:ℝ)*s)))
    (Ico_subset_Icc_self (hh ((m:ℝ)*t))) ha
  rw [hi] at eq
  exact mul_left_cancel₀ hm'.ne' (sub_left_inj.mp eq)

end ZeroEvolution
end

-- SeparatorGrid
noncomputable section
open Finset Set SimpleGraph
namespace ZeroEvolution.SeparatorGrid

abbrev Vertex := ℤ × ℤ
abbrev Dart := Vertex × Fin 4

def start (d : Dart) : Vertex := d.1 + ![(0,0),(1,0),(1,1),(0,1)] d.2
def stop (d : Dart) : Vertex := d.1 + ![(1,0),(1,1),(0,1),(0,0)] d.2
def flip (d : Dart) : Dart := (d.1 + ![(0,-1),(1,0),(0,1),(-1,0)] d.2, ![2,3,0,1] d.2)

@[simp] theorem flip_flip (d : Dart) : flip (flip d) = d := by
  rcases d with ⟨⟨x,y⟩,i⟩
  fin_cases i <;> simp [flip,Prod.mk_add_mk]
@[simp] theorem start_flip (d : Dart) : start (flip d) = stop d := by
  rcases d with ⟨⟨x,y⟩,i⟩
  fin_cases i <;> simp [start,stop,flip,Prod.mk_add_mk]
@[simp] theorem stop_flip (d : Dart) : stop (flip d) = start d := by rw [← start_flip,flip_flip]
theorem start_ne_stop (d : Dart) : start d ≠ stop d := by
  rcases d with ⟨⟨x,y⟩,i⟩
  fin_cases i <;> simp [start,stop,Prod.mk_add_mk]

def darts (S : Finset Vertex) : Finset Dart := S.product Finset.univ
def boundary (S : Finset Vertex) : Finset Dart := (darts S).filter fun d => (flip d).1 ∉ S
@[simp] theorem mem_boundary {S : Finset Vertex} {d : Dart} : d ∈ boundary S ↔ d.1 ∈ S ∧ (flip d).1 ∉ S := by
  simp [boundary,darts]

theorem sum_boundary_delta (S : Finset Vertex) (f : Vertex → ℤ) :
    ∑ d ∈ boundary S, (f (stop d)-f (start d)) = 0 := by
  let F (d : Dart) := f (stop d)-f (start d)
  have cell (a : Vertex) : ∑ i : Fin 4, F (a,i) = 0 := by
    rw [Fin.sum_univ_four]
    change (f (a+(1,0))-f (a+(0,0)))+(f (a+(1,1))-f (a+(1,0)))+
      (f (a+(0,1))-f (a+(1,1)))+(f (a+(0,0))-f (a+(0,1)))=0
    ring
  have all : ∑ d ∈ darts S, F d = 0 := by
    change ∑ d ∈ S.product (Finset.univ : Finset (Fin 4)), F d = 0
    exact (Finset.sum_product S (Finset.univ : Finset (Fin 4)) F).trans (by simp only [cell,sum_const_zero])
  let T := (darts S).filter fun d => ¬ (flip d).1 ∉ S
  have interior : ∑ d ∈ T, F d = 0 := by
    apply sum_involution (fun d _ => flip d)
    · intro d _; simp [F]
    · rintro d _ h eq
      have he := congrArg start eq
      rw [start_flip] at he
      simp [F,he] at h
    · intro d hd; simpa [T,darts,and_comm] using hd
    · intro d _; exact flip_flip d
  have h := sum_filter_add_sum_filter_not (darts S) (fun d => (flip d).1 ∉ S) F
  change (∑ d ∈ boundary S, F d)+(∑ d ∈ T, F d)=_ at h
  simpa only [interior,add_zero,all] using h

def remainderGraph (S : Finset Vertex) (e : Dart) : SimpleGraph Vertex where
  Adj x y := ∃ d ∈ boundary S, d ≠ e ∧ ((start d=x ∧ stop d=y) ∨ (start d=y ∧ stop d=x))
  symm := by
    constructor
    rintro x y ⟨d,hd,hn,h⟩
    exact ⟨d,hd,hn,h.symm⟩
  loopless := by
    constructor
    intro x
    rintro ⟨d,_,_,h|h⟩ <;> exact start_ne_stop d (h.1.trans h.2.symm)

theorem exists_boundary_return {S : Finset Vertex} {e : Dart} (he : e ∈ boundary S) :
    ∃ p : (remainderGraph S e).Walk (stop e) (start e), p.IsPath := by
  classical
  apply Reachable.exists_isPath
  by_contra hn
  let G := remainderGraph S e
  let f (x : Vertex) : ℤ := if G.Reachable (stop e) x then 1 else 0
  have hs : f (stop e)=1 := if_pos Reachable.rfl
  have ht : f (start e)=0 := if_neg hn
  have hdelta (d : Dart) (hd : d ∈ boundary S) (hne : d ≠ e) :
      f (stop d)-f (start d)=0 := by
    have adj : G.Adj (start d) (stop d) := ⟨d,hd,hne,Or.inl ⟨rfl,rfl⟩⟩
    have eq : G.Reachable (stop e) (stop d) ↔ G.Reachable (stop e) (start d) :=
      ⟨fun h => h.trans adj.symm.reachable,fun h => h.trans adj.reachable⟩
    simp only [f,eq,sub_self]
  have H := sum_boundary_delta S f
  rw [sum_eq_single_of_mem e he hdelta,hs,ht] at H
  norm_num at H

end ZeroEvolution.SeparatorGrid
end

-- SeparatorGridGeometry
noncomputable section
open Complex Set
namespace ZeroEvolution.SeparatorGrid

def pt (v : Vertex) : ℂ := ⟨v.1,v.2⟩
def line (v w : Vertex) (t : ℝ) : ℂ := pt v+(t:ℂ)*(pt w-pt v)
def UnitStep (v w : Vertex) : Prop :=
  w=(v.1+1,v.2) ∨ w=(v.1-1,v.2) ∨ w=(v.1,v.2+1) ∨ w=(v.1,v.2-1)

theorem UnitStep.symm {v w : Vertex} (h : UnitStep v w) : UnitStep w v := by
  rcases v with ⟨i,j⟩
  rcases h with rfl|rfl|rfl|rfl <;> simp [UnitStep]
theorem unitStep_dart (d : Dart) : UnitStep (start d) (stop d) := by
  rcases d with ⟨⟨x,y⟩,i⟩
  fin_cases i <;> simp [UnitStep,start,stop,Prod.mk_add_mk]

private def coordCode (x : ℝ) : ℤ := ⌊x⌋+⌈x⌉
private def edgeCode (x : ℂ) : Vertex := (coordCode x.re,coordCode x.im)
private theorem code_int (a : ℤ) : coordCode a = a+a := by simp [coordCode]

private theorem code_pos (a : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    coordCode (a+t) = a+(a+1) := by
  have h₁ : ⌊(a:ℝ)+t⌋=a := Int.floor_eq_iff.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h₂ : ⌈(a:ℝ)+t⌉=a+1 := Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [ht.1],by push_cast; linarith [ht.2]⟩
  simp [coordCode,h₁,h₂]

private theorem code_neg (a : ℤ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    coordCode (a-t) = a+(a-1) := by
  have h₁ : ⌊(a:ℝ)-t⌋=a-1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ht.2],by push_cast; linarith [ht.1]⟩
  have h₂ : ⌈(a:ℝ)-t⌉=a := Int.ceil_eq_iff.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  simp [coordCode,h₁,h₂,add_comm]

private theorem code_line {v w : Vertex} (h : UnitStep v w) {t : ℝ} (ht : t ∈ Ico 0 1) :
    edgeCode (line v w t) = if t=0 then v+v else v+w := by
  rcases v with ⟨i,j⟩
  by_cases h₀ : t=0
  · subst t; simp [line,pt,edgeCode,code_int,Prod.mk_add_mk]
  have h' : t ∈ Ioo 0 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm h₀),ht.2⟩
  rcases h with rfl|rfl|rfl|rfl <;>
    simp [line,pt,edgeCode,Prod.mk_add_mk,h₀,Complex.mul_re,Complex.mul_im,
      code_int,code_pos _ h',sub_eq_add_neg] <;> simpa only [← sub_eq_add_neg] using code_neg _ h'

private theorem step_midpoint_ne_vertex {v w : Vertex} (h : UnitStep v w) (z : Vertex) :
    v+w ≠ z+z := by
  rcases v with ⟨i,j⟩; rcases z with ⟨k,l⟩
  rcases h with rfl|rfl|rfl|rfl <;> simp [Prod.mk_add_mk] <;> omega

private theorem same_midpoint {v w u s : Vertex} (h₁ : UnitStep v w) (h₂ : UnitStep u s)
    (he : v+w=u+s) : (v=u ∧ w=s) ∨ (v=s ∧ w=u) := by
  rcases v with ⟨i,j⟩; rcases u with ⟨k,l⟩
  rcases h₁ with rfl|rfl|rfl|rfl <;> rcases h₂ with rfl|rfl|rfl|rfl <;>
    simp [Prod.mk_add_mk] at he ⊢ <;> omega

theorem dart_eq_of_ends {d e : Dart} (h : start d=start e) (h' : stop d=stop e) : d=e := by
  rcases d with ⟨⟨i,j⟩,a⟩; rcases e with ⟨⟨k,l⟩,b⟩
  fin_cases a <;> fin_cases b <;> simp [start,stop,Prod.mk_add_mk] at h h' ⊢ <;> omega

theorem boundary_ends_unique {S : Finset Vertex} {d e : Dart} (hd : d ∈ boundary S) (he : e ∈ boundary S)
    (h : (start d=start e ∧ stop d=stop e) ∨ (start d=stop e ∧ stop d=start e)) : d=e := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · exact dart_eq_of_ends h h'
  · have eq : d=flip e := dart_eq_of_ends (by simpa using h) (by simpa using h')
    exact ((mem_boundary.mp he).2 (eq ▸ (mem_boundary.mp hd).1)).elim

theorem pt_injective : Function.Injective pt := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have h₁ : (i:ℝ)=(k:ℝ) := congrArg Complex.re h
  have h₂ : (j:ℝ)=(l:ℝ) := congrArg Complex.im h
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

theorem line_collision {v w u s : Vertex} (h₁ : UnitStep v w) (h₂ : UnitStep u s)
    {a b : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ico 0 1) (he : line v w a = line u s b) :
    (v=u ∧ a=b) ∨ (v=s ∧ w=u) := by
  have h := congrArg edgeCode he
  rw [code_line h₁ ha,code_line h₂ hb] at h
  by_cases h₀ : a=0
  · by_cases h₀' : b=0
    · subst a; subst b
      exact Or.inl ⟨pt_injective (by simpa [line] using he),rfl⟩
    · exact ((step_midpoint_ne_vertex h₂ v) (by simpa [h₀,h₀'] using h.symm)).elim
  by_cases h₀' : b=0
  · exact ((step_midpoint_ne_vertex h₁ u) (by simpa [h₀,h₀'] using h)).elim
  rcases same_midpoint h₁ h₂ (by simpa [h₀,h₀'] using h) with ⟨rfl,rfl⟩|e
  · have hn : w ≠ v := by
      rcases v with ⟨i,j⟩; rcases h₁ with rfl|rfl|rfl|rfl <;> simp
    have he' : (a:ℂ)*(pt w-pt v)=(b:ℂ)*(pt w-pt v) := add_left_cancel he
    exact Or.inl ⟨rfl,Complex.ofReal_injective (mul_right_cancel₀ (sub_ne_zero.mpr (pt_injective.ne hn)) he')⟩
  · exact Or.inr e

end ZeroEvolution.SeparatorGrid
end

-- SeparatorCircuit
noncomputable section
open Filter Set Complex
open scoped Topology
namespace ZeroEvolution.SeparatorGrid

structure Circuit (S : Finset Vertex) (a : Vertex) where
  n : ℕ
  three : 3 ≤ n
  v : ℤ → Vertex
  periodic : Function.Periodic v n
  distinct : InjOn v (Ico (0:ℤ) n)
  edge : ∀ i ∈ Ico (0:ℤ) n, ∃ d ∈ boundary S,
    (start d=v i ∧ stop d=v (i+1)) ∨ (start d=v (i+1) ∧ stop d=v i)
  bottom : v 0=a
  top : v (n-1)= (a.1,a.2+1)
  other : ∀ i ∈ Ico (0:ℤ) ((n:ℤ)-1), ∃ d ∈ boundary S, d ≠ (a,3) ∧
    ((start d=v i ∧ stop d=v (i+1)) ∨ (start d=v (i+1) ∧ stop d=v i))

theorem exists_circuit {S : Finset Vertex} (a : Vertex) (he : (a,3) ∈ boundary S) : Nonempty (Circuit S a) := by
  let e : Dart := (a,3)
  obtain ⟨p,hp⟩ := exists_boundary_return he
  have hstop : stop e = a := by simp [e,stop]
  have hstart : start e = (a.1,a.2+1) := by cases a; simp [e,start,Prod.mk_add_mk]
  have hn : 2 ≤ p.length := by
    by_contra! h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h|h
    · have h0 : p.length=0 := by omega
      have eq := p.getVert_length
      rw [h0,p.getVert_zero] at eq
      exact start_ne_stop e eq.symm
    · have H := p.adj_getVert_succ (i := 0) (by omega)
      rw [p.getVert_zero,zero_add,← h,p.getVert_length] at H
      obtain ⟨d,hd,hne,hd'⟩ := H
      exact hne (boundary_ends_unique hd he hd'.symm)
  let m := p.length+1
  let v (i : ℤ) := p.getVert ((i%(m:ℤ)).toNat)
  have hvo {i : ℤ} (hi : i ∈ Ico (0:ℤ) m) : v i = p.getVert i.toNat := by
    simp [v,Int.emod_eq_of_lt hi.1 hi.2]
  have hper : Function.Periodic v (m:ℤ) := fun i => by simp [v]
  have h0 : v 0 = a := by simpa only [v,Int.zero_emod,Int.toNat_zero,p.getVert_zero] using hstop
  have htop : v ((m:ℤ)-1)=(a.1,a.2+1) := by
    have len : (p.length:ℤ) ∈ Ico (0:ℤ) m := ⟨by positivity,by dsimp only [m]; omega⟩
    rw [show (m:ℤ)-1=(p.length:ℤ) by dsimp [m]; omega,hvo len]
    simpa using (p.getVert_length.trans hstart)
  have hstep (i : ℤ) (hi : i ∈ Ico (0:ℤ) ((m:ℤ)-1)) : ∃ d ∈ boundary S, d ≠ (a,3) ∧
      ((start d=v i ∧ stop d=v (i+1)) ∨ (start d=v (i+1) ∧ stop d=v i)) := by
    obtain ⟨hi₀,hi₁⟩ := hi
    have hm : (m:ℤ)=(p.length:ℤ)+1 := by simp [m]
    have hI : i.toNat < p.length := by omega
    have h := p.adj_getVert_succ hI
    rw [hvo (by constructor <;> omega : i ∈ Ico (0:ℤ) m),hvo (by constructor <;> omega : i+1 ∈ Ico (0:ℤ) m),
      show (i+1).toNat = i.toNat+1 by omega]
    exact h
  refine ⟨⟨m,by dsimp [m]; omega,v,hper,?_,?_,h0,htop,hstep⟩⟩
  · intro i hi j hj hij
    rw [hvo hi,hvo hj] at hij
    obtain ⟨hi₀,hi₁⟩ := hi
    obtain ⟨hj₀,hj₁⟩ := hj
    have hm : (m:ℤ)=(p.length:ℤ)+1 := by simp [m]
    have eq := hp.getVert_injOn (by omega : i.toNat ≤ p.length)
      (by omega : j.toNat ≤ p.length) hij
    omega
  · intro i hi
    by_cases h : i < (m:ℤ)-1
    · obtain ⟨d,hd,_,H⟩ := hstep i ⟨hi.1,h⟩
      exact ⟨d,hd,H⟩
    · have eq : i=(m:ℤ)-1 := by have := hi.2; omega
      rw [eq,sub_add_cancel,show v (m:ℤ)=v 0 by simpa using hper 0,h0,htop]
      exact ⟨e,he,Or.inl ⟨hstart,hstop⟩⟩

def Circuit.path {S : Finset Vertex} {a : Vertex} (P : Circuit S a) (t : ℝ) :=
  polygonPath (fun i => pt (P.v i)) (P.n*t)

theorem Circuit.path_smooth {S : Finset Vertex} {a : Vertex} (P : Circuit S a) :
    ContDiff ℝ (⊤ : ℕ∞) P.path := (polygonPath_smooth _).comp (contDiff_const.mul contDiff_id)

theorem Circuit.path_periodic {S : Finset Vertex} {a : Vertex} (P : Circuit S a) :
    Function.Periodic P.path 1 := by
  intro t
  unfold path
  rw [mul_add,mul_one]
  exact_mod_cast polygonPath_periodic (m := (P.n:ℤ)) (P.periodic.comp pt) ((P.n:ℝ)*t)

theorem Circuit.path_simple {S : Finset Vertex} {a : Vertex} (P : Circuit S a) :
    InjOn P.path (Ico 0 1) := by
  have hm := P.three
  apply polygonPath_simple _ (by omega : 0 < P.n)
  intro i hi j hj t ht u hu e
  have hstep (k : ℤ) (hk : k ∈ Ico (0:ℤ) P.n) : UnitStep (P.v k) (P.v (k+1)) := by
    obtain ⟨d,_,h|h⟩ := P.edge k hk
    · rw [← h.1,← h.2]; exact unitStep_dart d
    · rw [← h.2,← h.1]; exact (unitStep_dart d).symm
  rcases line_collision (hstep i hi) (hstep j hj) ht hu e with ⟨h,h'⟩|⟨h,h'⟩
  · exact ⟨P.distinct hi hj h,h'⟩
  · let next (k : ℤ) := if k+1=P.n then 0 else k+1
    have hnext k (hk : k ∈ Ico (0:ℤ) P.n) :
        next k ∈ Ico (0:ℤ) P.n ∧ P.v (next k)=P.v (k+1) := by
      obtain ⟨hk₀,hk₁⟩ := hk
      dsimp [next]
      split_ifs with h
      · exact ⟨⟨le_rfl,by omega⟩,by rw [h]; simpa using (P.periodic 0).symm⟩
      · exact ⟨⟨by omega,by omega⟩,rfl⟩
    have he₁ := P.distinct hi (hnext j hj).1 (h.trans (hnext j hj).2.symm)
    have he₂ := P.distinct (hnext i hi).1 hj ((hnext i hi).2.trans h')
    obtain ⟨hi₀,hi₁⟩ := hi
    obtain ⟨hj₀,hj₁⟩ := hj
    have := P.three
    dsimp [next] at he₁ he₂
    split_ifs at he₁ he₂ <;> omega

theorem Circuit.range_on_edges {S : Finset Vertex} {a : Vertex} (P : Circuit S a) (t : ℝ) :
    ∃ d ∈ boundary S, ∃ u ∈ Icc (0:ℝ) 1, P.path t=line (start d) (stop d) u := by
  obtain ⟨s,hs,he⟩ := P.path_periodic.exists_mem_Ico₀ zero_lt_one t
  let x := (P.n:ℝ)*s
  let k := ⌊x⌋
  have hn := P.three
  have hm : (0:ℝ)<P.n := by exact_mod_cast (show 0 < P.n by omega)
  have hk : k ∈ Ico (0:ℤ) P.n := ⟨Int.floor_nonneg.mpr (mul_nonneg hm.le hs.1),
    Int.floor_lt.mpr (by dsimp [x]; push_cast; nlinarith [mul_lt_mul_of_pos_left hs.2 hm])⟩
  let b := Real.smoothTransition (x-k)
  have hb : b ∈ Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have e : P.path t = line (P.v k) (P.v (k+1)) b := he
  obtain ⟨d,hd,h|h⟩ := P.edge k hk
  · exact ⟨d,hd,b,hb,by rwa [h.1,h.2]⟩
  · refine ⟨d,hd,1-b,⟨by linarith [hb.2],by linarith [hb.1]⟩,?_⟩
    rw [e,h.1,h.2]
    unfold line; push_cast; ring

end ZeroEvolution.SeparatorGrid
end

-- SeparatorRay
noncomputable section
open Filter Set Complex Real
open scoped Topology
namespace ZeroEvolution.SeparatorGrid

def center (a : Vertex) : ℂ := ⟨(a.1:ℝ)+1/2,(a.2:ℝ)+1/2⟩

theorem integer_le_of_half {b a : ℤ} (h : (b:ℝ) ≤ (a:ℝ)+1/2) : b ≤ a := by
  by_contra! hn
  have h' : (a:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (show a+1 ≤ b by omega)
  linarith

private theorem integer_cell_at_half {b a : ℤ} (h : (b:ℝ) ≤ (a:ℝ)+1/2)
    (h' : (a:ℝ)+1/2 ≤ (b:ℝ)+1) : b=a := by
  have := integer_le_of_half h
  have := integer_le_of_half (b := a) (a := b) (by linarith)
  omega

private theorem integer_ne_half (b a : ℤ) : (b:ℝ) ≠ (a:ℝ)+1/2 := by
  intro h
  have := integer_cell_at_half h.le (by linarith)
  subst b
  linarith

theorem ray_forces_left_edge {S : Finset Vertex} {a : Vertex}
    (hmin : ∀ b ∈ S, a.1 ≤ b.1) {d : Dart} (hd : d ∈ boundary S) {u : ℝ} (hu : u ∈ Icc 0 1)
    (hr : (line (start d) (stop d) u).re ≤ (center a).re)
    (hi : (line (start d) (stop d) u).im = (center a).im) : d = (a,3) := by
  rcases d with ⟨⟨i,j⟩,k⟩; rcases a with ⟨x,y⟩
  have hI := hmin _ (mem_boundary.mp hd).1
  change x ≤ i at hI
  have hI' : (x:ℝ) ≤ i := by exact_mod_cast hI
  fin_cases k <;> simp [line,start,stop,pt,center,Prod.mk_add_mk,Complex.mul_re,Complex.mul_im] at hr hi ⊢
  · exact (integer_ne_half j y (by linarith)).elim
  · linarith
  · exact (integer_ne_half (j+1) y (by push_cast; linarith)).elim
  · exact ⟨le_antisymm (integer_le_of_half (by linarith)) hI,integer_cell_at_half
      (by linarith [hu.2]) (by linarith [hu.1])⟩

private theorem transition_half : Real.smoothTransition (1/2) = 1/2 := by
  unfold Real.smoothTransition
  rw [show (1:ℝ)-1/2=1/2 by norm_num]
  have hp := expNegInvGlue.pos_of_pos (show (0:ℝ)<1/2 by norm_num)
  field_simp
  ring

private def seam (n : ℕ) := ((n:ℝ)-1/2)/n

private theorem seam_spec {n : ℕ} (hn : 0 < n) :
    0 < seam n ∧ seam n < 1 ∧ (n:ℝ)*seam n=(n:ℝ)-1/2 := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hg : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold seam
  exact ⟨div_pos (by linarith) hp,(div_lt_one hp).mpr (by linarith),by field_simp⟩

private theorem last_edge {S : Finset Vertex} {a : Vertex} (P : Circuit S a) {t : ℝ}
    (ht : (P.n:ℝ)*t ∈ Icc ((P.n:ℝ)-1) P.n) :
    (P.path t - center a).re = -1/2 ∧ (P.path t-center a).im =
      1/2-Real.smoothTransition ((P.n:ℝ)*t-((P.n:ℝ)-1)) := by
  have H := polygonPath_on (fun i => pt (P.v i)) ((P.n:ℤ)-1) (s := P.n*t)
    (by push_cast; simpa using ht)
  change P.path t = _ at H
  rw [P.top,sub_add_cancel,show P.v (P.n:ℤ)=P.v 0 by simpa using P.periodic 0,P.bottom] at H
  rcases a with ⟨i,j⟩
  constructor <;> simp [H,center,pt,Complex.mul_re,Complex.mul_im] <;> ring

private theorem slit_except_at_seam {S : Finset Vertex} {a : Vertex} (P : Circuit S a)
    (hmin : ∀ b ∈ S, a.1 ≤ b.1) {s : ℝ} (hs : s ∈ Ico 0 1) (hseam : s ≠ seam P.n) :
    P.path s-center a ∈ slitPlane := by
  have hn := P.three
  have hn' : (0:ℝ)<P.n := by exact_mod_cast (show 0 < P.n by omega)
  by_contra h
  have hxr : (P.path s).re ≤ (center a).re := by
    by_contra! ho
    exact h (Or.inl (by simpa using sub_pos.mpr ho))
  have hxi : (P.path s).im = (center a).im := by
    by_contra ho
    exact h (Or.inr (by simpa using sub_ne_zero.mpr ho))
  let x := (P.n:ℝ)*s
  let i := ⌊x⌋
  have hI : i ∈ Ico (0:ℤ) P.n := ⟨Int.floor_nonneg.mpr (mul_nonneg hn'.le hs.1),
    Int.floor_lt.mpr (by dsimp [x]; push_cast; nlinarith [mul_lt_mul_of_pos_left hs.2 hn'])⟩
  by_cases hi : i < (P.n:ℤ)-1
  · let b := Real.smoothTransition (x-i)
    have hb : b ∈ Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    have he : P.path s=line (P.v i) (P.v (i+1)) b := rfl
    obtain ⟨d,hd,hne,hdir⟩ := P.other i ⟨hI.1,hi⟩
    apply hne
    rcases hdir with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ray_forces_left_edge hmin hd hb (by rwa [h₁,h₂,← he]) (by rwa [h₁,h₂,← he])
    · have hr : P.path s = line (start d) (stop d) (1-b) := by rw [he,h₁,h₂]; unfold line; push_cast; ring
      exact ray_forces_left_edge hmin hd ⟨by linarith [hb.2],by linarith [hb.1]⟩ (hr ▸ hxr) (hr ▸ hxi)
  · have ei : i=(P.n:ℤ)-1 := by have upper := hI.2; omega
    have hl := Int.floor_le x
    have hr := Int.lt_floor_add_one x
    change (i:ℝ) ≤ x at hl
    change x < (i:ℝ)+1 at hr
    rw [ei] at hl hr
    push_cast at hl hr
    have hi' := (last_edge P (t := s) ⟨hl,by dsimp [x] at hr; linarith⟩).2
    rw [sub_im,hxi,sub_self] at hi'
    have he := smoothTransition_strictMonoOn.injOn
      (show x-((P.n:ℝ)-1) ∈ Icc 0 1 by constructor <;> linarith)
      (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      (by rw [transition_half]; change Real.smoothTransition ((P.n:ℝ)*s-((P.n:ℝ)-1))=1/2; linarith)
    apply hseam
    rw [seam,eq_div_iff hn'.ne']
    dsimp [x] at he
    linarith [mul_comm (P.n:ℝ) s]

theorem Circuit.positive_center {S : Finset Vertex} {a : Vertex} (P : Circuit S a)
    (hmin : ∀ b ∈ S, a.1 ≤ b.1) : PositiveLogLift P.path (center a) := by
  have hn := P.three
  have hp : (0:ℝ)<P.n := by exact_mod_cast (show 0 < P.n by omega)
  let s := seam P.n
  obtain ⟨hs₀,hs₁,hs⟩ := seam_spec (by omega : 0 < P.n)
  let G (t : ℝ) := P.path (t+s)-center a
  have hper : Function.Periodic G 1 := fun t => by simp only [G,add_right_comm t 1 s,P.path_periodic (t+s)]
  have hslit (t : ℝ) (ht : t ∈ Ioo 0 1) : G t ∈ slitPlane := by
    by_cases h : t+s<1
    · exact slit_except_at_seam P hmin ⟨by linarith [ht.1],h⟩ (by linarith [ht.1])
    · have e : P.path (t+s)=P.path (t+s-1) := by simpa using P.path_periodic (t+s-1)
      dsimp [G]; rw [e]
      exact slit_except_at_seam P hmin ⟨by linarith,by linarith [ht.2]⟩ (by linarith [ht.2])
  have hcut := last_edge P (t := s) (by rw [hs]; constructor <;> linarith)
  have hzero : (G 0).re = -1/2 ∧ (G 0).im=0 := by
    have shift : (P.n:ℝ)*s-((P.n:ℝ)-1)=1/2 := by rw [hs]; ring
    rw [shift,transition_half,sub_self] at hcut
    simpa only [G,zero_add] using hcut
  have hnG (t : ℝ) : G t ≠ 0 := by
    obtain ⟨u,hu,e⟩ := hper.exists_mem_Ico₀ zero_lt_one t
    rw [e]
    rcases hu.1.eq_or_lt with h|h
    · rw [← h]; intro e
      have impossible := hzero.1
      rw [e] at impossible
      norm_num at impossible
    · exact slitPlane_ne_zero (hslit u ⟨h,hu.2⟩)
  have hc : Continuous G := (P.path_smooth.continuous.comp (continuous_id.add_const s)).sub continuous_const
  have lim (t : ℝ) : (P.n:ℝ)*(t+s)=(P.n:ℝ)*t+((P.n:ℝ)-1/2) := by rw [mul_add,hs]
  have hr : ∀ᶠ t in 𝓝[>] (0:ℝ), (G t).im<0 := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 1/(2*(P.n:ℝ)) by positivity)] with t ht
    have h := (lt_div_iff₀ (show 0<2*(P.n:ℝ) by positivity)).mp ht.2
    have ht' := mul_pos hp ht.1
    have hi := (last_edge P (t := t+s) (by rw [lim]; constructor <;> nlinarith)).2
    have hh := smoothTransition_strictMonoOn (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      (show (P.n:ℝ)*(t+s)-((P.n:ℝ)-1) ∈ Icc 0 1 by rw [lim]; constructor <;> nlinarith)
      (by rw [lim]; nlinarith)
    rw [transition_half] at hh
    change (P.path (t+s)-center a).im < 0
    linarith
  have hl : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 ≤ (G t).im := by
    have width : 0 < 1/(2*(P.n:ℝ)) := by positivity
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (1:ℝ) width)] with t ht
    have h := (lt_div_iff₀ (show 0<2*(P.n:ℝ) by positivity)).mp (show 1-t < 1/(2*(P.n:ℝ)) by linarith [ht.1])
    have ht' := mul_neg_of_pos_of_neg hp (sub_neg.mpr ht.2)
    have hi := (last_edge P (t := (t-1)+s) (by rw [lim]; constructor <;> nlinarith)).2
    have hh := Real.smoothTransition.monotone (show (P.n:ℝ)*((t-1)+s)-((P.n:ℝ)-1) ≤ 1/2 by rw [lim]; nlinarith)
    rw [transition_half] at hh
    change 0 ≤ (P.path (t+s)-center a).im
    rw [show P.path (t+s)=P.path ((t-1)+s) by simpa [sub_add_eq_add_sub,add_sub_cancel_right] using P.path_periodic ((t-1)+s),hi]
    linarith
  obtain ⟨f,hf,he,hw⟩ := positiveLogLift_of_single_crossing G hc hper hnG (by linarith [hzero.1]) hzero.2 hslit hr hl
  exact ⟨fun t => f (t-s),hf.comp (continuous_id.sub continuous_const),fun t => by simpa [G] using he (t-s),
    fun t => by simpa [sub_add_eq_add_sub] using hw (t-s)⟩

end ZeroEvolution.SeparatorGrid
end

-- SeparatorTiles
noncomputable section
open Set Filter Complex Real Metric
open scoped Topology
namespace ZeroEvolution.SeparatorGrid

def tile (u : Vertex) := {z : ℂ | z.re ∈ Icc (u.1:ℝ) ((u.1:ℝ)+1) ∧ z.im ∈ Icc (u.2:ℝ) ((u.2:ℝ)+1)}

theorem center_mem_tile (u : Vertex) : center u ∈ tile u := by
  simp only [center,tile,mem_setOf_eq,mem_Icc]; constructor <;> constructor <;> linarith

theorem boundary_line_mem (d : Dart) {t : ℝ} (ht : t ∈ Icc 0 1) :
    line (start d) (stop d) t ∈ tile d.1 ∧ line (start d) (stop d) t ∈ tile (flip d).1 := by
  rcases d with ⟨⟨i,j⟩,k⟩
  fin_cases k <;>
    simp [start,stop,flip,line,pt,tile,Complex.mul_re,Complex.mul_im,Prod.mk_add_mk] <;>
    constructor <;> first | exact ht.1 | exact ht.2

theorem tile_diameter (u : Vertex) {x y : ℂ} (hx : x ∈ tile u) (hy : y ∈ tile u) : dist x y ≤ 2 := by
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [sub_re,sub_im]
  have hb {a b i : ℝ} (h : a ∈ Icc i (i+1)) (h' : b ∈ Icc i (i+1)) : |a-b| ≤ 1 := by
    apply abs_le.mpr; constructor <;> linarith [h.1,h.2,h'.1,h'.2]
  linarith [hb hx.1 hy.1,hb hx.2 hy.2]

theorem finite_touched_tiles {K : Set ℂ} (hK : IsCompact K) :
    {u : Vertex | (tile u ∩ K).Nonempty}.Finite := by
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  obtain ⟨N,hN⟩ := exists_int_ge (M+2)
  let I := Finset.Icc (-N) N
  apply ((I ×ˢ I).finite_toSet).subset
  rintro ⟨i,j⟩ ⟨z,hz,hzK⟩
  have hm := hM z hzK
  have b {k : ℤ} {t : ℝ} (ht : t ∈ Icc (k:ℝ) ((k:ℝ)+1)) (bt : |t| ≤ ‖z‖) : k ∈ I := by
    apply Finset.mem_Icc.mpr
    have := abs_le.mp bt
    constructor
    · have h' : (-(N:ℝ)) ≤ k := by linarith [ht.2]
      exact_mod_cast h'
    · have h' : (k:ℝ) ≤ N := by linarith [ht.1]
      exact_mod_cast h'
  exact Finset.mem_product.mpr ⟨b hz.1 (abs_re_le_norm _),b hz.2 (abs_im_le_norm _)⟩

private def dualLine (u v : Vertex) (t : ℝ) := center u+(t:ℂ)*(center v-center u)

private theorem tile_of_dual_line {u v b : Vertex} (hadj : UnitStep u v) {t : ℝ} (ht : t ∈ Icc 0 1)
    (h : dualLine u v t ∈ tile b) : b=u ∨ b=v := by
  have between (i j k : ℤ) (lo : (i:ℝ)+1/2 ≤ (k:ℝ)+1) (hi : (k:ℝ) ≤ (j:ℝ)+1/2) :
      i ≤ k ∧ k ≤ j := ⟨integer_le_of_half (by linarith),integer_le_of_half hi⟩
  rcases u with ⟨i,j⟩; rcases b with ⟨k,l⟩
  rcases hadj with rfl|rfl|rfl|rfl <;>
    obtain ⟨hr,hi⟩ := h <;>
    simp [dualLine,center,Complex.mul_re,Complex.mul_im] at hr hi <;>
    obtain ⟨xlo,xhi⟩ := hr <;> obtain ⟨ylo,yhi⟩ := hi
  · obtain ⟨h₁,h₂⟩ := between i (i+1) k (by linarith [ht.1]) (by push_cast; linarith [ht.2])
    obtain ⟨h₃,h₄⟩ := between j j l (by linarith) (by linarith)
    simp <;> omega
  · obtain ⟨h₁,h₂⟩ := between (i-1) i k (by push_cast; linarith [ht.2]) (by linarith [ht.1])
    obtain ⟨h₃,h₄⟩ := between j j l (by linarith) (by linarith)
    simp <;> omega
  · obtain ⟨h₁,h₂⟩ := between i i k (by linarith) (by linarith)
    obtain ⟨h₃,h₄⟩ := between j (j+1) l (by linarith [ht.1]) (by push_cast; linarith [ht.2])
    simp <;> omega
  · obtain ⟨h₁,h₂⟩ := between i i k (by linarith) (by linarith)
    obtain ⟨h₃,h₄⟩ := between (j-1) j l (by push_cast; linarith [ht.2]) (by linarith [ht.1])
    simp <;> omega

theorem Circuit.lift_moves_between_cells {S : Finset Vertex} {a u v : Vertex} (P : Circuit S a)
    (hadj : UnitStep u v) (hu : u ∈ S) (hv : v ∈ S) (h : PositiveLogLift P.path (center u)) :
    PositiveLogLift P.path (center v) := by
  let b (s : ℝ) := max 0 (min 1 s)
  let q (s : ℝ) := dualLine u v (b s)
  have hq : Continuous q := by dsimp [q,dualLine,b]; fun_prop
  have h0 : q 0=center u := by simp [q,dualLine,b]
  have h1 : q 1=center v := by simp [q,dualLine,b]
  rw [← h1]
  apply PositiveLogLift.move P.path_smooth.continuous hq P.path_periodic _ (by simpa only [h0] using h)
  intro s t he
  obtain ⟨d,hd,l,hl,he'⟩ := P.range_on_edges t
  have hm := (boundary_line_mem d hl).2
  rw [← he',he] at hm
  have hmem : b s ∈ Icc (0:ℝ) 1 := ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  rcases tile_of_dual_line hadj hmem hm with e|e <;>
    exact (mem_boundary.mp hd).2 (by rwa [e])

theorem separate_unit_mesh {K F : Set ℂ} (hc : IsCompact K) (hk : center 0 ∈ K)
    (hsep : ∀ i : Vertex, (tile i ∩ K).Nonempty → Disjoint (tile i) F) :
    ∃ C : EnclosingLoop 0, ∀ t, center 0+C.path t ∉ K ∪ F := by
  classical
  let T := (finite_touched_tiles hc).toFinset
  let r (u v : Vertex) := UnitStep u v ∧ v ∈ T
  let S := T.filter fun v => Relation.ReflTransGen r (0:Vertex) v
  have hT0 : (0:Vertex) ∈ T := (finite_touched_tiles hc).mem_toFinset.mpr ⟨center 0,center_mem_tile _,hk⟩
  have h0 : (0:Vertex) ∈ S := Finset.mem_filter.mpr ⟨hT0,.refl⟩
  obtain ⟨a,ha,hmin⟩ := S.exists_min_image Prod.fst ⟨_,h0⟩
  have he : (a,3) ∈ boundary S := mem_boundary.mpr ⟨ha,fun h => by
    have hh := hmin _ h
    rcases a with ⟨i,j⟩
    simp [flip,Prod.mk_add_mk] at hh⟩
  obtain ⟨P⟩ := exists_circuit a he
  have hm : ∀ v, Relation.ReflTransGen r 0 v → PositiveLogLift P.path (center v) → PositiveLogLift P.path (center 0) := by
    intro v h
    induction h with
    | refl => exact id
    | @tail u v hprev hs ih =>
      have huT : u ∈ T := by
        rcases hprev.cases_tail with h|⟨_,_,hr⟩
        · simpa [h] using hT0
        · exact hr.2
      have hu : u ∈ S := Finset.mem_filter.mpr ⟨huT,hprev⟩
      have hv : v ∈ S := Finset.mem_filter.mpr ⟨hs.2,hprev.tail hs⟩
      exact fun hl => ih (P.lift_moves_between_cells hs.1.symm hv hu hl)
  have hl := hm a (Finset.mem_filter.mp ha).2 (P.positive_center hmin)
  obtain ⟨C,hC⟩ := hl.enclosingLoop P.path_smooth P.path_periodic P.path_simple
  refine ⟨C,fun t => ?_⟩
  rw [hC,show center 0+(P.path t-center 0)=P.path t by abel]
  obtain ⟨d,hd,u,hu,eq⟩ := P.range_on_edges t
  rw [eq]
  obtain ⟨hcell,hother⟩ := boundary_line_mem d hu
  obtain ⟨hS,ho⟩ := mem_boundary.mp hd
  obtain ⟨hT,hr⟩ := Finset.mem_filter.mp hS
  rintro (hK|hF)
  · have hnT : (flip d).1 ∈ T := (finite_touched_tiles hc).mem_toFinset.mpr ⟨_,hother,hK⟩
    apply ho (Finset.mem_filter.mpr ⟨hnT,hr.tail ⟨?_,hnT⟩⟩)
    rcases d with ⟨⟨i,j⟩,k⟩
    fin_cases k <;> simp [UnitStep,flip,Prod.mk_add_mk,sub_eq_add_neg]
  · exact (Set.disjoint_left.mp (hsep _ ((finite_touched_tiles hc).mem_toFinset.mp hT)) hcell hF)

end ZeroEvolution.SeparatorGrid
end

-- EnclosingSeparator
noncomputable section
open Set Filter Complex Real Metric
open scoped Topology
namespace ZeroEvolution

def EnclosingLoop.positiveDilate (C : EnclosingLoop 0) {r : ℝ} (hr : 0 < r) : EnclosingLoop 0 where
  path t := (r:ℂ)*C.path t
  smooth := contDiff_const.mul C.smooth
  periodic := fun t => congrArg (fun z : ℂ => (r:ℂ)*z) (C.periodic t)
  simple := fun x hx y hy h => C.simple hx hy (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h)
  angle := C.angle
  angle_cont := C.angle_cont
  wind := C.wind
  avoids t := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (by simpa using C.avoids t)
  re_eq t := by
    have H := C.re_eq t
    simp only [ofReal_zero,zero_add,sub_zero] at H ⊢
    rw [Complex.re_ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,H]
    ring
  im_eq t := by
    have H := C.im_eq t
    simp only [ofReal_zero,sub_zero] at H ⊢
    rw [Complex.im_ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,H]
    ring

theorem exists_enclosing_separator {K F : Set ℂ} (hK : IsCompact K) (hF : IsClosed F)
    (hsep : Disjoint K F) {w : ℂ} (hw : w ∈ K) :
    ∃ C : EnclosingLoop 0, ∀ t, w+C.path t ∉ K ∪ F := by
  obtain ⟨δ,hδ,havoid⟩ := hK.exists_thickening_subset_open hF.isOpen_compl (disjoint_left.mp hsep)
  let r := δ/4
  have hr : 0 < r := by dsimp [r]; positivity
  let p := SeparatorGrid.center (0 : SeparatorGrid.Vertex)
  let e : ℂ ≃ₜ ℂ := ((Homeomorph.addRight (-p)).trans
    (Homeomorph.mulLeft₀ (r:ℂ) (Complex.ofReal_ne_zero.mpr hr.ne'))).trans (Homeomorph.addRight w)
  have eq (z : ℂ) : e z = (r:ℂ)*(z-p)+w := rfl
  have sep (u : SeparatorGrid.Vertex) (h : (SeparatorGrid.tile u ∩ (e ⁻¹' K)).Nonempty) :
      Disjoint (SeparatorGrid.tile u) (e ⁻¹' F) := by
    obtain ⟨x,hx,hKx⟩ := h
    apply Set.disjoint_left.mpr
    intro y hy hFy
    apply havoid _ hFy
    apply mem_thickening_iff.mpr ⟨e x,hKx,?_⟩
    rw [eq,eq,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,sub_sub_sub_cancel_right,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    have H := mul_le_mul_of_nonneg_left (SeparatorGrid.tile_diameter u hy hx) hr.le
    rw [dist_eq_norm] at H
    dsimp [r] at H ⊢
    linarith
  obtain ⟨C,hC⟩ := SeparatorGrid.separate_unit_mesh (F := e ⁻¹' F) (e.isCompact_preimage.mpr hK)
    (show p ∈ e ⁻¹' K by change e p ∈ K; simpa [eq] using hw) sep
  refine ⟨C.positiveDilate hr,fun t => ?_⟩
  have h := hC t
  change ¬(e (p+C.path t) ∈ K ∨ e (p+C.path t) ∈ F) at h
  have he : e (p+C.path t) = w+(C.positiveDilate hr).path t := by
    change e (p+C.path t) = w+(r:ℂ)*C.path t
    rw [eq]; ring
  rwa [he] at h

end ZeroEvolution
end

-- SeparatorBarrier
noncomputable section
open Filter Set Metric Real MeasureTheory
open scoped Topology
namespace ZeroEvolution

theorem derivativeBarrier_le_of_contact_heights (μ : FiniteMeasure ℂ) (w : ℂ) (t C : ℝ)
    (l g : ℂ → EReal) (hl : ∀ z ≠ w, UpperSemicontinuousAt l z) (hg : UpperSemicontinuous g)
    (hw : g w ≤ (C:EReal)) (hmin : ∀ z ≠ w, min (l z) (g z) ≤ (C:EReal))
    (hfar : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → l z ≤ (C:EReal))
    (hphase : ∀ z ≠ w, canonicalPotential μ z-((t*log ‖z-w‖:ℝ):EReal) ≤ max (l z) (g z)) :
    derivativeBarrier μ w t ≤ (C:EReal) := by
  by_contra! hn
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hn
  let K := {z : ℂ | z=w ∨ (b:EReal) ≤ l z}
  let F := {z : ℂ | (b:EReal) ≤ g z}
  have hK : IsClosed K := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzw : z ≠ w := fun he => hz (Or.inl he)
    have hlt : l z < (b:EReal) := lt_of_not_ge (fun h => hz (Or.inr h))
    filter_upwards [isOpen_ne.mem_nhds hzw,(hl z hzw) _ hlt] with z' hn' hl'
    exact fun he => he.elim hn' hl'.not_ge
  obtain ⟨R,hR⟩ := hfar
  have hKb : Bornology.IsBounded K := isBounded_iff_forall_norm_le.mpr ⟨max R ‖w‖,fun z hz => by
    rcases hz with rfl|hz
    · exact le_max_right .. 
    · apply (le_max_left R ‖w‖).trans'
      by_contra! h
      exact (hb.not_ge (hz.trans (hR z h.le)))⟩
  have hF : IsClosed F := hg.isClosed_preimage _
  have hsep : Disjoint K F := Set.disjoint_left.mpr fun z hz hF => by
    rcases hz with rfl|hlz
    · exact hb.not_ge (hF.trans hw)
    · by_cases h : z=w
      · exact hb.not_ge (hF.trans (h ▸ hw))
      · exact hb.not_ge ((le_min hlz hF).trans (hmin z h))
  obtain ⟨γ,hγ⟩ := exists_enclosing_separator (isCompact_of_isClosed_isBounded hK hKb) hF hsep (Or.inl rfl : w ∈ K)
  apply hb'.not_ge
  apply iInf_le_of_le γ
  apply iSup_le
  intro u
  let z := w+γ.path u
  have hno := hγ u
  have hz : z ≠ w := fun h => hno (Or.inl (Or.inl h))
  have hh := hphase z hz
  rw [show z-w=γ.path u by dsimp [z]; abel] at hh
  apply hh.trans (max_le ?_ ?_)
  · exact (lt_of_not_ge fun h => hno (Or.inl (Or.inr h))).le
  · exact (lt_of_not_ge fun h => hno (Or.inr h)).le

theorem derivativeBarrier_le_of_contact_circle (μ : FiniteMeasure ℂ) (w : ℂ) (t C : ℝ)
    (l g : ℂ → EReal) (hl : ∀ z ≠ w, UpperSemicontinuousAt l z) (hg : UpperSemicontinuous g)
    (hw : g w ≤ (C:EReal)) (hmin : ∀ z ≠ w, min (l z) (g z) ≤ (C:EReal))
    {R : ℝ} (hR : 0 < R) (hcirc : ∀ z ∈ sphere w R, l z ≤ (C:EReal))
    (hphase : ∀ z ≠ w, canonicalPotential μ z-((t*log ‖z-w‖:ℝ):EReal) ≤ max (l z) (g z)) :
    derivativeBarrier μ w t ≤ (C:EReal) := by
  by_contra! hn
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hn
  let A := {z : ℂ | z=w ∨ (b:EReal) ≤ l z}
  let K := A ∩ closedBall w R
  let F := {z : ℂ | (b:EReal) ≤ g z} ∪ (ball w R)ᶜ
  have hA : IsClosed A := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzw : z ≠ w := fun he => hz (Or.inl he)
    have hlt : l z < (b:EReal) := lt_of_not_ge (fun h => hz (Or.inr h))
    filter_upwards [isOpen_ne.mem_nhds hzw,(hl z hzw) _ hlt] with z' hn' hl'
    exact fun he => he.elim hn' hl'.not_ge
  have hK : IsCompact K := (isCompact_closedBall w R).inter_left hA
  have hF : IsClosed F := (hg.isClosed_preimage _).union isOpen_ball.isClosed_compl
  have hball (z : ℂ) (hz : z ∈ K) : z ∈ ball w R := by
    by_contra h
    have hs : z ∈ sphere w R := le_antisymm hz.2 (le_of_not_gt h)
    rcases hz.1 with rfl|he
    · exact hR.ne (by simpa using hs)
    · exact hb.not_ge (he.trans (hcirc z hs))
  have hsep : Disjoint K F := Set.disjoint_left.mpr fun z hz hF => by
    rcases hF with hgz|h
    · by_cases h : z=w
      · subst z; exact hb.not_ge (hgz.trans hw)
      · exact hb.not_ge ((le_min (hz.1.resolve_left h) hgz).trans (hmin z h))
    · exact h (hball z hz)
  obtain ⟨γ,hγ⟩ := exists_enclosing_separator hK hF hsep
    (show w ∈ K from ⟨Or.inl rfl,mem_closedBall_self hR.le⟩)
  apply hb'.not_ge
  apply iInf_le_of_le γ
  apply iSup_le
  intro u
  let z := w+γ.path u
  have hno := hγ u
  have hballz : z ∈ ball w R := Classical.byContradiction fun h => hno (Or.inr (Or.inr h))
  have hnA : z ∉ A := fun h => hno (Or.inl ⟨h,ball_subset_closedBall hballz⟩)
  have hh := hphase z (fun h => hnA (Or.inl h))
  rw [show z-w=γ.path u by dsimp [z]; abel] at hh
  exact hh.trans (max_le (lt_of_not_ge (fun h => hnA (Or.inr h))).le
    (lt_of_not_ge (fun h => hno (Or.inr (Or.inl h)))).le)

end ZeroEvolution
end

-- ContactTranslation
noncomputable section
open MeasureTheory Filter Real Set
open scoped Topology
namespace ZeroEvolution

def translatedMeasure (μ : FiniteMeasure ℂ) (w : ℂ) := μ.map (fun b => b+w)

private def offsetKernel (w b : ℂ) := log (max 1 ‖b‖)-log (max 1 ‖b+w‖)

private theorem weight_add (a b : ℂ) : max 1 ‖a+b‖ ≤ (max 1 ‖a‖)*(1+‖b‖) := by
  have h := le_max_left 1 ‖a‖
  have he := le_max_right 1 ‖a‖
  apply max_le
  · nlinarith [mul_nonneg (le_trans zero_le_one h) (norm_nonneg b)]
  · apply (norm_add_le a b).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (norm_nonneg b)]

private theorem norm_offsetKernel (w b : ℂ) : ‖offsetKernel w b‖ ≤ log (1+‖w‖) := by
  have h := log_le_log (lt_max_of_lt_left zero_lt_one) (weight_add b w)
  have h' := log_le_log (lt_max_of_lt_left zero_lt_one) (weight_add (b+w) (-w))
  have p : 0 < 1+‖w‖ := by positivity
  simp only [add_neg_cancel_right, norm_neg] at h'
  rw [log_mul (lt_max_of_lt_left zero_lt_one).ne' p.ne'] at h h'
  rw [Real.norm_eq_abs,abs_le,offsetKernel]
  constructor <;> linarith

private theorem integral_offsetKernel (μ : FiniteMeasure ℂ) (w : ℂ) :
    Integrable (offsetKernel w) (μ : Measure ℂ) := by
  apply (integrable_const _).mono' _ (ae_of_all _ (norm_offsetKernel w))
  unfold offsetKernel; fun_prop

theorem canonicalPotential_translated (μ : FiniteMeasure ℂ) (w : ℂ) :
    ∃ c : ℝ, ∀ z, canonicalPotential (translatedMeasure μ w) (z+w) = canonicalPotential μ z+(c:EReal) := by
  let c := ∫ b, offsetKernel w b ∂μ
  refine ⟨c,fun z => ?_⟩
  let r (n : ℕ) := (1/2:ℝ)^n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hd (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hi (n : ℕ) : Integrable (truncatedLogKernel (r n) z) (μ : Measure ℂ) :=
    (integrable_const _).mono'
      (((continuous_truncatedLogKernel (hr n)).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel (hr n) (hd n) le_rfl))
  have he (n : ℕ) : regularizedPotential (translatedMeasure μ w) (r n) (z+w) = regularizedPotential μ (r n) z+c := by
    rw [regularizedPotential,translatedMeasure,FiniteMeasure.toMeasure_map,
      integral_map (f := truncatedLogKernel (r n) (z+w)) (by fun_prop : AEMeasurable (fun b : ℂ => b+w) (μ : Measure ℂ))
        (((continuous_truncatedLogKernel (hr n)).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)]
    change (∫ b, truncatedLogKernel (r n) (z+w) (b+w) ∂μ) = _
    rw [show (fun b => truncatedLogKernel (r n) (z+w) (b+w)) =
        fun b => truncatedLogKernel (r n) z b+offsetKernel w b by
      funext b; rw [truncatedLogKernel, truncatedLogKernel, offsetKernel, show z+w-(b+w)=z-b by abel]; ring,
      integral_add (hi n) (integral_offsetKernel μ w)]
    rfl
  have hlim (σ : FiniteMeasure ℂ) (y : ℂ) : Tendsto (fun n => (regularizedPotential σ (r n) y : EReal))
      atTop (𝓝 (canonicalPotential σ y)) := by
    apply tendsto_atTop_iInf
    intro n k h
    apply EReal.coe_le_coe_iff.mpr
    apply regularizedPotential_mono σ (hr k) _ (hd n)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  apply tendsto_nhds_unique (hlim _ _)
  have h := (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c)) (Or.inr (EReal.coe_ne_top c))).tendsto.comp
    ((hlim μ z).prodMk_nhds (tendsto_const_nhds (x := (c:EReal))))
  exact h.congr fun n => (EReal.coe_add ..).symm.trans (congrArg (fun x : ℝ => (x:EReal)) (he n).symm)

end ZeroEvolution
end

-- ContactRecovery
noncomputable section
open Filter MeasureTheory Metric Real Set
open scoped Topology ENNReal
namespace ZeroEvolution

private def meanIncrement (w : ℂ) (r ε : ℝ) (a : ℂ) :=
  (meanKernel w (r*exp ε) a - meanKernel w r a) / ε

private theorem meanIncrement_eq (w a : ℂ) {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    meanIncrement w r ε a =
    (log (max (r*exp ε) ‖w-a‖) - log (max r ‖w-a‖))/ε := by
  unfold meanIncrement meanKernel
  rw [log_div (lt_max_of_lt_left (mul_pos hr (exp_pos _))).ne' (lt_max_of_lt_left zero_lt_one).ne',
    log_div (lt_max_of_lt_left hr).ne' (lt_max_of_lt_left zero_lt_one).ne']
  ring

private theorem meanIncrement_bounds (w a : ℂ) {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    0 ≤ meanIncrement w r ε a ∧ meanIncrement w r ε a ≤ 1 := by
  rw [meanIncrement_eq w a hr]
  have hx : 1 ≤ exp ε := Real.one_le_exp he.le
  have hm : r ≤ r*exp ε := le_mul_of_one_le_right hr.le hx
  have hp : 0 < max r ‖w-a‖ := lt_max_of_lt_left hr
  have hu : max (r*exp ε) ‖w-a‖ ≤ max r ‖w-a‖ * exp ε := by
    apply max_le
    · gcongr; apply le_max_left
    · exact (le_max_right ..).trans (le_mul_of_one_le_right hp.le hx)
  have hlog := Real.log_le_log (lt_max_of_lt_left (mul_pos hr (exp_pos _))) hu
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp] at hlog
  exact ⟨div_nonneg (sub_nonneg.mpr (log_le_log hp (max_le_max_right _ hm))) he.le,
    (div_le_one he).mpr (by linarith)⟩

theorem closedBall_mass_from_means (μ : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε => ((∫ a, meanKernel w (r*exp ε) a ∂μ) - ∫ a, meanKernel w r a ∂μ) / ε)
      (𝓝[>] 0) (𝓝 ((μ : Measure ℂ).real (closedBall w r))) := by
  let D := closedBall w r
  let f := D.indicator (fun _ => (1:ℝ))
  have hepos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hp (a : ℂ) : Tendsto (fun ε => meanIncrement w r ε a) (𝓝[>] 0) (𝓝 (f a)) := by
    by_cases ha : a ∈ D
    · have hd : ‖w-a‖ ≤ r := by simpa [D, mem_closedBall, dist_eq_norm'] using ha
      apply tendsto_const_nhds.congr'
      filter_upwards [hepos] with ε he
      have hm := le_mul_of_one_le_right hr.le (Real.one_le_exp he.le)
      simp [f, ha, meanIncrement_eq w a hr, max_eq_left hd, max_eq_left (hd.trans hm),
        log_mul hr.ne' (exp_pos _).ne', he.ne']
    · have hd : r < ‖w-a‖ := by simpa [D, mem_closedBall, dist_eq_norm'] using ha
      have hl : Tendsto (fun ε : ℝ => r*exp ε) (𝓝[>] 0) (𝓝 r) := by
        simpa using ((Real.continuous_exp.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul r
      apply tendsto_const_nhds.congr'
      filter_upwards [hl.eventually_lt_const hd] with ε he
      simp [f, ha, meanIncrement_eq w a hr, max_eq_right hd.le, max_eq_right he.le]
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure ℂ))
    (F := fun ε a => meanIncrement w r ε a) (f := f) (fun _ => (1:ℝ))
    (.of_forall fun ε => (((continuous_meanKernel w (mul_pos hr (exp_pos ε))).sub
      (continuous_meanKernel w hr)).div_const _).aestronglyMeasurable)
    (hepos.mono fun ε he => ae_of_all _ fun a => by
      have h := meanIncrement_bounds w a hr he
      simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2)
    (integrable_const _) (ae_of_all _ hp)
  simpa only [meanIncrement, integral_div, integral_sub (integrable_meanKernel μ w (mul_pos hr (exp_pos _)))
    (integrable_meanKernel μ w hr), f, D, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one] using hlim

theorem measure_eq_of_normalizedPotential_ae {μ ν : FiniteMeasure ℂ} {c : ℝ}
    (h : ∀ᵐ z ∂(volume : Measure ℂ), normalizedPotential μ z = normalizedPotential ν z + c) :
    μ = ν := by
  have he (w : ℂ) {r : ℝ} (hr : 0 < r) :
      (∫ a, meanKernel w r a ∂μ) = (∫ a, meanKernel w r a ∂ν) + c := by
    apply le_antisymm (mean_comparison_of_ae (h.mono fun _ e => e.le) w hr)
    have h' := mean_comparison_of_ae (μ := ν) (ν := μ) (c := -c) (h.mono fun z e => by linarith) w hr
    linarith
  have hball (w : ℂ) {r : ℝ} (hr : 0 < r) : (μ : Measure ℂ) (closedBall w r) =
      (ν : Measure ℂ) (closedBall w r) := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    apply tendsto_nhds_unique (closedBall_mass_from_means μ w hr)
    apply (closedBall_mass_from_means ν w hr).congr
    intro ε
    rw [he w (mul_pos hr (exp_pos _)), he w hr]; ring
  let m := (μ : Measure ℂ) + (ν : Measure ℂ)
  have hd : (μ : Measure ℂ).rnDeriv m =ᵐ[m] (ν : Measure ℂ).rnDeriv m := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv (μ : Measure ℂ) m,
      Besicovitch.ae_tendsto_rnDeriv (ν : Measure ℂ) m] with w hm hn
    apply tendsto_nhds_unique hm (hn.congr' ?_)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with r hr
    rw [hball w hr]
  apply FiniteMeasure.toMeasure_injective
  calc
    _ = m.withDensity ((μ : Measure ℂ).rnDeriv m) :=
      (Measure.withDensity_rnDeriv_eq _ _ (Measure.AbsolutelyContinuous.rfl.add_right _)).symm
    _ = m.withDensity ((ν : Measure ℂ).rnDeriv m) := withDensity_congr_ae hd
    _ = _ := Measure.withDensity_rnDeriv_eq _ _ (Measure.AbsolutelyContinuous.rfl.add_right' _)

end ZeroEvolution
end

-- CircleWitness
noncomputable section
open Filter MeasureTheory Polynomial
open scoped Topology NNReal
namespace ZeroEvolution

@[simp] theorem counting_add (A B : Multiset ℂ) :
    counting (A+B) = counting A + counting B := by simp [counting]

@[simp] theorem counting_origin (a : ℕ) :
    counting (a • ({0} : Multiset ℂ)) = (a : ℝ≥0) • point 0 := by
  induction a with
  | zero => simp [counting]
  | succ a ih => rw [succ_nsmul, counting_add, ih, Nat.cast_succ, add_smul, one_smul]
                 simp [counting]

end ZeroEvolution
end

-- TightnessTaylor
noncomputable section
open MeasureTheory Filter Set Polynomial Real
open scoped Topology NNReal ENNReal
namespace ZeroEvolution

theorem taylor_piece_bounds (P : ℂ[X]) (w : ℂ) (k : ℕ) (Q : ℂ[X])
    (hQ : Q = taylorLow P w k ∨ Q = taylorTail P w k ∨ Q = X^k*taylorTail P w k) :
    Q.natDegree ≤ P.natDegree ∧ ∀ N : ℕ, 0 < N → P.natDegree ≤ N → P ≠ 0 → Q ≠ 0 →
    logOffset N P Q ≤ log 4 + log 2 + log (1+‖w‖) := by
  let T := taylor w P
  have hcoeff (i : ℕ) : Q.coeff i = 0 ∨ ∃ j ≥ i, Q.coeff i = T.coeff j := by
    rcases hQ with he | he | he
    · rw [he, taylorLow_coeff]
      split_ifs
      · exact Or.inr ⟨i,le_rfl,rfl⟩
      · exact Or.inl rfl
    · right
      exact ⟨i+k, by omega, by rw [he,taylorTail_coeff]⟩
    · rw [he,coeff_X_pow_mul',taylorTail_coeff]
      split_ifs with hi
      · right
        exact ⟨i,le_rfl,by rw [Nat.sub_add_cancel hi]⟩
      · exact Or.inl rfl
  have hdeg : Q.natDegree ≤ P.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases hcoeff i with he | ⟨j,hj,he⟩
    · exact he
    · rw [he,coeff_eq_zero_of_natDegree_lt (by simpa [T] using hi.trans_le hj)]
  refine ⟨hdeg, ?_⟩
  intro N hn hN hp hq
  have hT : T ≠ 0 := by
    intro e
    have hh := congrArg leadingCoeff e
    simpa [T,leadingCoeff_taylor, hp] using hh
  have hM := radialMahler_pos hT zero_lt_one
  have hb := radialMahler_le_of_coeff_bound (P := Q) (hdeg.trans hN) zero_lt_one
    (B := 2^N * radialMahler T 1) (by positivity) (by
      intro i hi
      simp only [one_pow,mul_one]
      rcases hcoeff i with he | ⟨j, _, he⟩
      · rw [he,norm_zero]; positivity
      · rw [he]
        have hh := coeff_mul_pow_le_radialMahler T zero_lt_one j
        simp only [one_pow, mul_one] at hh
        apply hh.trans
        have hTdeg : T.natDegree ≤ N := by simpa [T] using hN
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hTdeg) hM.le)
  have hk : radialMahler T 1 ≤ 2^P.natDegree * radialMahler P (1+‖w‖) := by
    have he := radialMahler_pos hp (show 0 < 1+‖w‖ by positivity)
    apply radialMahler_le_of_sphere _ zero_lt_one (by positivity)
    intro z hz
    rw [show T = taylor w P from rfl, taylor_eval]
    exact eval_le_radialMahler _ (by positivity) ((norm_add_le _ _).trans (by rw [hz]))
  have hr : 1 ≤ 1+‖w‖ := by linarith [norm_nonneg w]
  have h₁ := log_le_log (radialMahler_pos hq zero_lt_one) hb
  have h₂ := log_le_log hM hk
  rw [← mul_assoc, ← mul_pow, show (2:ℝ)*2 = 4 by norm_num, log_mul (by positivity) hM.ne',
    log_pow] at h₁
  rw [log_mul (by positivity) (radialMahler_pos hp (zero_lt_one.trans_le hr)).ne',log_pow] at h₂
  have h₃ := log_growth_le hn hp hN hr
  rw [logOffset, div_le_iff₀ (by exact_mod_cast hn : 0 < (N : ℝ))]
  have hN' : (P.natDegree : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [mul_le_mul_of_nonneg_right hN' (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem taylorLow_natDegree_le (P : ℂ[X]) (w : ℂ) (k : ℕ) : (taylorLow P w k).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [taylorLow_coeff, hi.not_gt]

theorem taylorLow_limit_mass {n k : ℕ → ℕ} {P : ℕ → ℂ[X]} (w : ℂ)
    {σ : FiniteMeasure PoleSphere} {t : ℝ} (ht : Tendsto (fun i => (k i : ℝ)/n i) atTop (𝓝 t))
    (hs : Tendsto (fun i => compactifyPoles (zeroMeasure (n i) (taylorLow (P i) w (k i)))) atTop (𝓝 σ)) :
    ((finitePoles σ).mass : ℝ) ≤ t := by
  have he := (NNReal.tendsto_coe.mpr hs.mass)
  apply (show ((finitePoles σ).mass : ℝ) ≤ σ.mass by exact_mod_cast finitePoles_mass_le σ).trans
  apply le_of_tendsto_of_tendsto he ht
  filter_upwards with i
  simp only [compactifyPoles_mass,zeroMeasure_mass,NNReal.coe_div,NNReal.coe_natCast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast taylorLow_natDegree_le (P i) w (k i)) (by positivity)

theorem zeroMeasure_X_pow_mul_atom (N k : ℕ) {Q : ℂ[X]} (hq : Q ≠ 0) :
    (k : ℝ≥0)/N ≤ zeroMeasure N (X^k*Q) {0} := by
  have hp : point 0 {0} = 1 := by
    change ((Measure.dirac (0:ℂ)) {0}).toNNReal = 1
    simp
  rw [zeroMeasure, FiniteMeasure.smul_apply, roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hq),
    roots_pow, roots_X, counting_add, FiniteMeasure.coeFn_add, Pi.add_apply, counting_origin,
    FiniteMeasure.smul_apply, hp]
  simp only [smul_eq_mul, mul_one, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right bot_le) bot_le

theorem taylorHigh_limit_atom {n k : ℕ → ℕ} {P : ℕ → ℂ[X]} (w : ℂ)
    {σ : FiniteMeasure PoleSphere} {t : ℝ≥0}
    (ht : Tendsto (fun i => (k i : ℝ≥0)/n i) atTop (𝓝 t))
    (hn : ∀ᶠ i in atTop, taylorTail (P i) w (k i) ≠ 0)
    (hs : Tendsto (fun i => compactifyPoles
      (zeroMeasure (n i) (X^(k i)*taylorTail (P i) w (k i)))) atTop (𝓝 σ)) :
    t ≤ finitePoles σ {0} := by
  apply ENNReal.coe_le_coe.mp
  rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, finitePoles, FiniteMeasure.toMeasure_comap,
    includePole_openEmbedding.measurableEmbedding.comap_apply, image_singleton]
  apply le_trans _ (FiniteMeasure.limsup_measure_closed_le_of_tendsto hs (isClosed_singleton (x := includePole 0)))
  have hlim := (ENNReal.continuous_coe.tendsto t).comp ht
  rw [← hlim.limsup_eq]
  apply limsup_le_limsup _ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hn] with i hi
  have hpre : includePole ⁻¹' {includePole 0} = ({0} : Set ℂ) := by
    ext x
    exact includePole_openEmbedding.injective.eq_iff
  rw [compactifyPoles, FiniteMeasure.map_apply' _ includePole_openEmbedding.continuous.measurable.aemeasurable
    (measurableSet_singleton _), hpre]
  exact ENNReal.coe_le_coe.mpr (zeroMeasure_X_pow_mul_atom (n i) (k i) hi) |>.trans_eq
    (FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ _)

theorem joint_taylor_compactness {d : ℕ → ℕ} {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hd : ∀ n, (P n).natDegree ≤ d n) (hd₀ : ∀ᶠ n in atTop, 0 < d n) (k : ℕ → ℕ) (w : ℂ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ Q : ℕ → ℂ[X], (Q = (fun n => taylorLow (P n) w (k n)) ∨
        Q = (fun n => taylorTail (P n) w (k n)) ∨ Q = (fun n => X^(k n)*taylorTail (P n) w (k n))) →
        LocallyCollapses (d ∘ φ) (P ∘ φ) (Q ∘ φ) ∨ HasPolynomialLogLimit (d ∘ φ) (P ∘ φ) (Q ∘ φ) := by
  let L := fun n => taylorLow (P n) w (k n)
  let T := fun n => taylorTail (P n) w (k n)
  let H := fun n => X^(k n)*taylorTail (P n) w (k n)
  let Alt (Q : ℕ → ℂ[X]) (φ : ℕ → ℕ) :=
    LocallyCollapses (d ∘ φ) (P ∘ φ) (Q ∘ φ) ∨ HasPolynomialLogLimit (d ∘ φ) (P ∘ φ) (Q ∘ φ)
  have step (Q : ℕ → ℂ[X]) (hk : ∀ n, Q n = L n ∨ Q n = T n ∨ Q n = H n) (ψ : ℕ → ℕ)
      (hs : StrictMono ψ) : ∃ θ : ℕ → ℕ, StrictMono θ ∧ Alt Q (ψ ∘ θ) := by
    have hb n := taylor_piece_bounds (P (ψ n)) w (k (ψ n)) (Q (ψ n)) (hk (ψ n))
    exact extract_polynomial_alternative (d := d ∘ ψ) (P := P ∘ ψ) (Q := Q ∘ ψ)
      (fun n => hp _) (fun n => (hb n).1.trans (hd _)) (hs.tendsto_atTop.eventually hd₀)
      ((hs.tendsto_atTop.eventually hd₀).mono fun n hn hq =>
        (hb n).2 _ hn (hd _) (hp _) hq)
  obtain ⟨a,ha,al⟩ := step L (fun _ => Or.inl rfl) id strictMono_id
  obtain ⟨b,hb,bt⟩ := step T (fun _ => Or.inr (Or.inl rfl)) a ha
  obtain ⟨c,hc,ch⟩ := step H (fun _ => Or.inr (Or.inr rfl)) (a ∘ b) (ha.comp hb)
  refine ⟨(a ∘ b) ∘ c,(ha.comp hb).comp hc, ?_⟩
  intro Q hh
  rcases hh with rfl | rfl | rfl
  · exact polynomial_alternative_subsequence (d := d ∘ a) (P := P ∘ a) (Q := L ∘ a) (hb.comp hc) al
  · exact polynomial_alternative_subsequence (d := d ∘ (a ∘ b)) (P := P ∘ (a ∘ b)) (Q := T ∘ (a ∘ b)) hc bt
  · exact ch

end ZeroEvolution
end

-- ContactMaxima
noncomputable section
open Filter Polynomial
open scoped Topology
namespace ZeroEvolution

theorem normalized_triangle {ι : Type*} {l : Filter ι} [l.NeBot] {α : ι → ℝ}
    {a b c : ι → ℂ} {A B C : ℝ} (hα : Tendsto α l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 ≤ α i)
    (ha : Tendsto (fun i => ‖a i‖ ^ α i) l (𝓝 A))
    (hb : Tendsto (fun i => ‖b i‖ ^ α i) l (𝓝 B))
    (hc : Tendsto (fun i => ‖c i‖ ^ α i) l (𝓝 C))
    (ht : ∀ᶠ i in l, ‖c i‖ ≤ ‖a i‖ + ‖b i‖) : C ≤ max A B := by
  have h₂ : Tendsto (fun i => (2:ℝ) ^ α i) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).rpow hα (Or.inl two_ne_zero)
  apply le_of_tendsto_of_tendsto hc (by simpa using h₂.mul (ha.max hb))
  filter_upwards [hpos, ht] with i hi h
  calc
    _ ≤ (2 * max ‖a i‖ ‖b i‖) ^ α i := by
      apply Real.rpow_le_rpow (norm_nonneg _) _ hi
      linarith [le_max_left ‖a i‖ ‖b i‖, le_max_right ‖a i‖ ‖b i‖]
    _ = _ := by rw [Real.mul_rpow zero_le_two (le_max_of_le_left (norm_nonneg _)),
      Real.rpow_max (norm_nonneg _) (norm_nonneg _) hi]

theorem split_contact_maxima {ι : Type*} {l : Filter ι} [l.NeBot] {α : ι → ℝ}
    {a b c : ι → ℂ} {A B C : ℝ} (hα : Tendsto α l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 ≤ α i)
    (ha : Tendsto (fun i => ‖a i‖ ^ α i) l (𝓝 A))
    (hb : Tendsto (fun i => ‖b i‖ ^ α i) l (𝓝 B))
    (hc : Tendsto (fun i => ‖c i‖ ^ α i) l (𝓝 C))
    (hs : ∀ᶠ i in l, c i = a i + b i) :
    max A B = max A C ∧ max A B = max B C := by
  have hC := normalized_triangle hα hpos ha hb hc (hs.mono fun i h => h ▸ norm_add_le ..)
  have hA := normalized_triangle hα hpos hb hc ha (hs.mono fun i h => by
    simpa [h, add_sub_cancel_right, add_comm] using norm_sub_le (c i) (b i))
  have hB := normalized_triangle hα hpos ha hc hb (hs.mono fun i h => by
    simpa [h, add_sub_cancel_left, add_comm] using norm_sub_le (c i) (a i))
  grind

end ZeroEvolution
end

-- TightnessTaylorLimits
noncomputable section
open Filter MeasureTheory Set Metric Real Polynomial
open scoped Topology
namespace ZeroEvolution

def HasModulusLimit (d : ℕ → ℕ) (P Q : ℕ → ℂ[X]) (F : ℂ → ℝ) : Prop :=
  IsModulusProfile d P Q F ∧ ∀ᵐ z : ℂ,
    Tendsto (fun i => normalizedModulus (d i) (P i) (Q i) z) atTop (𝓝 (F z))

theorem HasModulusLimit.subsequence {d : ℕ → ℕ} {P Q : ℕ → ℂ[X]} {F : ℂ → ℝ}
    (h : HasModulusLimit d P Q F) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    HasModulusLimit (d ∘ φ) (P ∘ φ) (Q ∘ φ) F :=
  ⟨h.1.subsequence hφ,h.2.mono fun _ hz => hz.comp hφ.tendsto_atTop⟩

theorem joint_taylor_modulus_limits {d : ℕ → ℕ} {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0)
    (hd : ∀ n, (P n).natDegree ≤ d n) (hd₀ : ∀ᶠ n in atTop, 0 < d n) (k : ℕ → ℕ) (w : ℂ) :
    ∃ (φ : ℕ → ℕ) (L T H : ℂ → ℝ), StrictMono φ ∧
      HasModulusLimit (d ∘ φ) (P ∘ φ) (fun i => taylorLow (P (φ i)) w (k (φ i))) L ∧
      HasModulusLimit (d ∘ φ) (P ∘ φ) (fun i => taylorTail (P (φ i)) w (k (φ i))) T ∧
      HasModulusLimit (d ∘ φ) (P ∘ φ) (fun i => X^(k (φ i))*taylorTail (P (φ i)) w (k (φ i))) H := by
  obtain ⟨α,hα,ha⟩ := joint_taylor_compactness hp hd hd₀ k w
  let low := fun n => taylorLow (P n) w (k n)
  let tail := fun n => taylorTail (P n) w (k n)
  let high := fun n => X^(k n)*taylorTail (P n) w (k n)
  have step (Q : ℕ → ℂ[X]) (hQ : Q = low ∨ Q = tail ∨ Q = high) (ψ : ℕ → ℕ)
      (hψ : StrictMono ψ) : ∃ (θ : ℕ → ℕ) (F : ℂ → ℝ), StrictMono θ ∧
        HasModulusLimit (d ∘ (α ∘ ψ) ∘ θ) (P ∘ (α ∘ ψ) ∘ θ) (Q ∘ (α ∘ ψ) ∘ θ) F := by
    have hsub := polynomial_alternative_subsequence (d := d ∘ α) (P := P ∘ α) (Q := Q ∘ α) hψ (ha Q hQ)
    exact extract_modulus_profile (d := d ∘ (α ∘ ψ)) (P := P ∘ (α ∘ ψ)) (Q := Q ∘ (α ∘ ψ))
      (fun i => hp _) ((hα.comp hψ).tendsto_atTop.eventually hd₀) hsub
  obtain ⟨a,L,ha,hL⟩ := step low (Or.inl rfl) id strictMono_id
  obtain ⟨b,T,hb,hT⟩ := step tail (Or.inr (Or.inl rfl)) a ha
  obtain ⟨c,H,hc,hH⟩ := step high (Or.inr (Or.inr rfl)) (a ∘ b) (ha.comp hb)
  exact ⟨(α ∘ a ∘ b) ∘ c,L,T,H,((hα.comp ha).comp hb).comp hc,hL.subsequence (hb.comp hc),
    hT.subsequence hc,hH⟩

end ZeroEvolution
end

-- ContactNoncollapse
noncomputable section
open MeasureTheory Filter Set Real Polynomial
open scoped Topology NNReal
namespace ZeroEvolution

theorem translated_input_ae (μ : FiniteMeasure ℂ) (w : ℂ) :
    ∃ c : ℝ, ∀ᵐ z : ℂ, normalizedPotential (translatedMeasure μ (-w)) z = normalizedPotential μ (z+w)+c := by
  obtain ⟨c,hc⟩ := canonicalPotential_translated μ (-w)
  refine ⟨c,?_⟩
  have htr := (measurePreserving_add_right (volume : Measure ℂ) w).quasiMeasurePreserving.ae (canonicalPotential_ae μ)
  filter_upwards [canonicalPotential_ae (translatedMeasure μ (-w)),htr] with z hz ht
  have he := hc (z+w)
  rw [add_neg_cancel_right,hz,ht,← EReal.coe_add,EReal.coe_eq_coe_iff] at he
  exact he

theorem translated_input_atom (μ : FiniteMeasure ℂ) (w : ℂ) :
    translatedMeasure μ (-w) {0} = μ {w} := by
  rw [translatedMeasure, FiniteMeasure.map_apply _ (by fun_prop) (measurableSet_singleton _)]
  congr 1
  ext z
  change z + (-w) = 0 ↔ z = w
  rw [← sub_eq_add_neg, sub_eq_zero]

theorem translated_input_mass (μ : FiniteMeasure ℂ) (w : ℂ) : (translatedMeasure μ w).mass = μ.mass := by
  rw [translatedMeasure,FiniteMeasure.mass,FiniteMeasure.map_apply _ (by fun_prop) MeasurableSet.univ]; rfl

theorem taylor_contact_noncollapse {d k : ℕ → ℕ} {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ} {w : ℂ}
    (hm : μ.mass = 1) (hw : μ {w} = 0) {t : ℝ≥0} (ht : 0 < t) (ht₁ : t < 1)
    (hk : Tendsto (fun i => (k i:ℝ≥0)/d i) atTop (𝓝 t))
    {L H : ℂ → ℝ} (hL : IsModulusProfile d P (fun i => taylorLow (P i) w (k i)) L)
    (hH : IsModulusProfile d P (fun i => X^(k i)*taylorTail (P i) w (k i)) H)
    (hcontact : ∀ᵐ z : ℂ, max (L z) (H z) = max (L z) (exp (normalizedPotential μ (z+w))) ∧
      max (L z) (H z) = max (H z) (exp (normalizedPotential μ (z+w)))) :
    L ≠ 0 ∧ H ≠ 0 := by
  let η := translatedMeasure μ (-w)
  obtain ⟨a,ha⟩ := translated_input_ae μ w
  have hsame (σ : FiniteMeasure PoleSphere) (c : ℝ)
      (he : ∀ᵐ z : ℂ, exp (normalizedPotential (finitePoles σ) z+c) = exp (normalizedPotential μ (z+w))) :
      finitePoles σ = η := by
    apply measure_eq_of_normalizedPotential_ae (c := -a-c)
    filter_upwards [ha,he] with z hz hh
    change normalizedPotential η z = _ at hz
    have := Real.exp_injective hh
    linarith
  have htr : Tendsto (fun i => (k i:ℝ)/d i) atTop (𝓝 (t:ℝ)) := by
    simpa only [NNReal.coe_div,NNReal.coe_natCast] using NNReal.tendsto_coe.mpr hk
  constructor
  · intro e
    have he : ∀ᵐ z : ℂ, H z = exp (normalizedPotential μ (z+w)) := by
      apply hcontact.mono
      intro z hz
      have h := hz.1
      rw [e,Pi.zero_apply,max_eq_right (exp_pos _).le] at h
      exact (max_cases (0:ℝ) (H z)).elim (fun h' => False.elim ((exp_pos _).ne (h'.1.symm.trans h))) (fun h' => h'.1.symm.trans h)
    rcases hH with ⟨e',_⟩ | ⟨σ,c,e',hn,_,hs⟩
    · obtain ⟨z,hz⟩ := he.exists
      rw [e',Pi.zero_apply] at hz
      exact (exp_pos _).ne' hz.symm
    · rw [e'] at he
      have ha₀ := taylorHigh_limit_atom w hk (.of_forall (fun i hzero => hn i (by simp [hzero]))) hs
      rw [hsame σ c he,show η {0} = 0 from (translated_input_atom μ w).trans hw] at ha₀
      exact ht.not_ge ha₀
  · intro e
    have he : ∀ᵐ z : ℂ, L z = exp (normalizedPotential μ (z+w)) := by
      apply hcontact.mono
      intro z hz
      have h := hz.2
      rw [e,Pi.zero_apply,max_eq_right (exp_pos _).le] at h
      exact (max_cases (L z) (0:ℝ)).elim (fun h' => h'.1.symm.trans h)
        (fun h' => False.elim ((exp_pos _).ne (h'.1.symm.trans h)))
    rcases hL with ⟨e',_⟩ | ⟨σ,c,e',_,_,hs⟩
    · obtain ⟨z,hz⟩ := he.exists
      rw [e',Pi.zero_apply] at hz
      exact (exp_pos _).ne' hz.symm
    · rw [e'] at he
      have hmass := taylorLow_limit_mass w htr hs
      rw [hsame σ c he,show η.mass = 1 from (translated_input_mass μ _).trans hm,NNReal.coe_one] at hmass
      exact (show (t:ℝ) < 1 by exact_mod_cast ht₁).not_ge hmass

theorem divided_taylor_modulus_relation {d k : ℕ → ℕ} {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0) (w : ℂ)
    {t : ℝ} (hk : Tendsto (fun n => (k n:ℝ)/d n) atTop (𝓝 t)) {H G : ℂ → ℝ}
    (hH : ∀ᵐ z : ℂ, Tendsto (fun n => normalizedModulus (d n) (P n) (X^(k n)*taylorTail (P n) w (k n)) z)
      atTop (𝓝 (H z)))
    (hG : ∀ᵐ z : ℂ, Tendsto (fun n => normalizedModulus (d n) (P n) (taylorTail (P n) w (k n)) z)
      atTop (𝓝 (G z))) : ∀ᵐ z : ℂ, H z = ‖z‖^t*G z := by
  filter_upwards [hH,hG,(Set.countable_singleton (0:ℂ)).ae_notMem (volume : Measure ℂ)] with z hh hg hz
  have hn : z ≠ 0 := hz
  have hc := ((Real.continuous_const_rpow (norm_ne_zero_iff.mpr hn)).tendsto t).comp hk
  apply tendsto_nhds_unique hh
  apply (hc.mul hg).congr
  intro n
  have hmass := radialMahler_pos (hp n) zero_lt_one
  simp only [normalizedModulus,eval_mul,eval_pow,eval_X,norm_mul,norm_pow]
  rw [mul_div_assoc,Real.mul_rpow (pow_nonneg (norm_nonneg _) _)
    (div_nonneg (norm_nonneg _) hmass.le),← Real.rpow_natCast_mul (norm_nonneg z),div_eq_mul_inv]
  simp only [Function.comp_apply,div_eq_mul_inv]

theorem divided_taylor_noncollapse {d k : ℕ → ℕ} {P : ℕ → ℂ[X]} (hp : ∀ n, P n ≠ 0) (w : ℂ)
    {t : ℝ} (hk : Tendsto (fun n => (k n:ℝ)/d n) atTop (𝓝 t)) {H G : ℂ → ℝ}
    (hH : HasModulusLimit d P (fun n => X^(k n)*taylorTail (P n) w (k n)) H)
    (hG : HasModulusLimit d P (fun n => taylorTail (P n) w (k n)) G) (hn : H ≠ 0) : G ≠ 0 := by
  intro he
  obtain ⟨σ,c,hpos,_,_,_⟩ := hH.1.resolve_left (fun h => hn h.1)
  obtain ⟨z,hz⟩ := (divided_taylor_modulus_relation hp w hk hH.2 hG.2).exists
  rw [he,Pi.zero_apply,mul_zero,hpos] at hz
  exact (exp_pos _).ne' hz

end ZeroEvolution
end

-- ContactTaylorExtraction
noncomputable section
open Filter MeasureTheory Set Real Polynomial Metric
open scoped Topology
namespace ZeroEvolution

theorem taylor_contact_on_subsequence {d : ℕ → ℕ} {P : ℕ → ℂ[X]} {μ : FiniteMeasure ℂ}
    (hp : ∀ i, P i ≠ 0) (hdeg : ∀ i, (P i).natDegree ≤ d i) (hd : Tendsto d atTop atTop)
    (hμ : Tendsto (fun i => zeroMeasure (d i) (P i)) atTop (𝓝 μ)) (k : ℕ → ℕ) (w : ℂ) :
    ∃ (φ : ℕ → ℕ) (L T H : ℂ → ℝ), StrictMono φ ∧
      HasModulusLimit (d ∘ φ) (P ∘ φ) (fun i => taylorLow (P (φ i)) w (k (φ i))) L ∧
      HasModulusLimit (d ∘ φ) (P ∘ φ) (fun i => taylorTail (P (φ i)) w (k (φ i))) T ∧
      HasModulusLimit (d ∘ φ) (P ∘ φ) (fun i => X^(k (φ i))*taylorTail (P (φ i)) w (k (φ i))) H ∧
      ∀ᵐ x : ℂ, max (L x) (H x) = max (L x) (exp (normalizedPotential μ (x+w))) ∧
        max (L x) (H x) = max (H x) (exp (normalizedPotential μ (x+w))) := by
  obtain ⟨α,hα,hI⟩ := weak_input_modulus_ae hp hμ
  obtain ⟨β,L,T,H,hβ,hL,hT,hH⟩ := joint_taylor_modulus_limits (P := P ∘ α) (d := d ∘ α)
    (fun i => hp _) (fun i => hdeg _) ((hd.comp hα.tendsto_atTop).eventually_gt_atTop 0) (k ∘ α) w
  let φ := α ∘ β
  have hφ : StrictMono φ := hα.comp hβ
  refine ⟨φ,L,T,H,hφ,hL,hT,hH,?_⟩
  have htran := (measurePreserving_add_right (volume : Measure ℂ) w).quasiMeasurePreserving.tendsto_ae.eventually hI
  filter_upwards [htran,hL.2,hH.2] with x hx hl hh
  have hi : Tendsto (fun i => normalizedModulus (d (φ i)) (P (φ i)) (P (φ i)) (x+w)) atTop
      (𝓝 (exp (normalizedPotential μ (x+w)))) := hx.comp hβ.tendsto_atTop
  let ev (Q : ℕ → ℂ[X]) (y : ℂ) (i : ℕ) : ℂ := (Q i).eval y / (radialMahler (P (φ i)) 1 : ℂ)
  have he (Q : ℕ → ℂ[X]) (y : ℂ) (i : ℕ) :
      ‖ev Q y i‖ ^ ((d (φ i) : ℝ)⁻¹) = normalizedModulus (d (φ i)) (P (φ i)) (Q i) y := by
    simp only [ev,normalizedModulus,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (radialMahler_pos (hp _) zero_lt_one).le]
  let lo := fun i => taylorLow (P (φ i)) w (k (φ i))
  let hiP := fun i => X^(k (φ i))*taylorTail (P (φ i)) w (k (φ i))
  have hpow : Tendsto (fun i => (d (φ i) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (hd.comp hφ.tendsto_atTop))
  apply split_contact_maxima (a := ev lo x) (b := ev hiP x) (c := ev (P ∘ φ) (x+w))
    hpow (Eventually.of_forall fun _ => by positivity)
  · exact hl.congr (fun i => (he lo x i).symm)
  · exact hh.congr (fun i => (he hiP x i).symm)
  · exact hi.congr (fun i => (he (P ∘ φ) (x+w) i).symm)
  · filter_upwards with i
    unfold ev
    rw [← add_div]
    congr 1
    simpa only [Function.comp_apply,lo,hiP,eval_mul,eval_pow,eval_X,add_sub_cancel_right]
      using taylor_split (P (φ i)) w (x+w) (k (φ i))

end ZeroEvolution
end

-- ContactDerivativeLimit
noncomputable section
open MeasureTheory Filter Metric Set Real Polynomial
open scoped Topology
namespace ZeroEvolution

theorem divided_tail_le_derivative_limit {d k : ℕ → ℕ} {P : ℕ → ℂ[X]} (w : ℂ)
    {σ τ : FiniteMeasure PoleSphere} {c b : ℝ}
    (hp : ∀ n, P n ≠ 0) (hdeg : ∀ n, (P n).natDegree ≤ d n) (hd : Tendsto d atTop atTop)
    (hQ : ∀ n, macDerivative (k n) (P n) ≠ 0) (hT : ∀ n, taylorTail (P n) w (k n) ≠ 0)
    (hσ : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (macDerivative (k n) (P n)))) atTop (𝓝 σ))
    (hτ : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (taylorTail (P n) w (k n)))) atTop (𝓝 τ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (macDerivative (k n) (P n))) atTop (𝓝 c))
    (hb : Tendsto (fun n => logOffset (d n) (P n) (taylorTail (P n) w (k n))) atTop (𝓝 b)) :
    canonicalPotential (finitePoles τ) 0 + (b:EReal) ≤ canonicalPotential (finitePoles σ) w+(c:EReal) := by
  by_contra! hh
  obtain ⟨s,hvs,hsg⟩ := EReal.exists_between_coe_real hh
  obtain ⟨a,hva,has⟩ := EReal.exists_between_coe_real hvs
  have has' : a < s := EReal.coe_lt_coe_iff.mp has
  have hQdeg (n : ℕ) : (macDerivative (k n) (P n)).natDegree ≤ d n := by
    rw [macDerivative_natDegree]
    exact (Nat.sub_le _ _).trans (hdeg n)
  have hTdeg (n : ℕ) : (taylorTail (P n) w (k n)).natDegree ≤ d n :=
    ((taylor_piece_bounds (P n) w (k n) _ (Or.inr (Or.inl rfl))).1).trans (hdeg n)
  obtain ⟨r,hr,hv⟩ := canonical_exponential_rate hp hQ hd hQdeg hσ hc hva
  apply hsg.not_ge
  apply canonical_le_exponential_rate hp hT hd hTdeg hτ hb
  refine ⟨r/2,half_pos hr,?_⟩
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd).atTop_mul_const (sub_pos.mpr has')
  filter_upwards [hv,ht.eventually_ge_atTop (log 2)] with n hn hlog
  intro z hz
  have hM := radialMahler_pos (hp n) zero_lt_one
  have hloc := taylorTail_half_disk (P := P n) (w := w) (k := k n) (z := z+w) hr
    (mul_nonneg hM.le (exp_nonneg ((d n:ℝ)*a))) (by simpa using hz)
    (fun y hy => hn y (sphere_subset_closedBall hy))
  rw [add_sub_cancel_right] at hloc
  have hscale : 2*exp ((d n:ℝ)*a) ≤ exp ((d n:ℝ)*s) := by
    change log 2 ≤ (d n:ℝ)*(s-a) at hlog
    rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,exp_le_exp]
    nlinarith only [hlog]
  calc _ ≤ 2*(radialMahler (P n) 1*exp ((d n:ℝ)*a)) := hloc
       _ = radialMahler (P n) 1*(2*exp ((d n:ℝ)*a)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hscale hM.le

end ZeroEvolution
end

-- HeatTransferRadial
noncomputable section
open MeasureTheory Set Filter Real Complex
open scoped Topology
namespace ZeroEvolution

def centeredRadialMean (μ : FiniteMeasure ℂ) (w : ℂ) (r : ℝ) := ∫ b, meanKernel w r b ∂μ

end ZeroEvolution
end

-- HeatTransferOrdinates
noncomputable section
open MeasureTheory Set Filter Real Complex
open scoped Topology
namespace ZeroEvolution

def ordinateLoss (t : ℝ) := max 0 (-Real.log |t|)

theorem integrable_ordinateLoss : Integrable ordinateLoss := by
  have he : ordinateLoss = (Icc (-1:ℝ) 1).indicator (fun t => -Real.log t) := by
    funext t
    by_cases h : t ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem h, ordinateLoss, Real.log_abs]
      have hsmall : |t| ≤ 1 := abs_le.mpr h
      exact max_eq_right (neg_nonneg.mpr (by
        rw [← Real.log_abs]; exact Real.log_nonpos (abs_nonneg _) hsmall))
    · rw [indicator_of_notMem h, ordinateLoss]
      exact max_eq_left (neg_nonpos.mpr (Real.log_nonneg (by
        simpa [abs_le] using (le_of_not_ge (show ¬|t|≤1 from fun h' => h (abs_le.mp h'))))))
  rw [he, integrable_indicator_iff measurableSet_Icc]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
    (intervalIntegral.intervalIntegrable_log'.neg)

end ZeroEvolution
end

-- HeatTransferRadialLower
noncomputable section
open MeasureTheory Set Filter Real Complex
open scoped Topology
namespace ZeroEvolution

private def annularLoss (t a : ℝ) := if a < 1/2 then 2*a else Real.log 4 + ordinateLoss (t-a)

private theorem annularLoss_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : 0 ≤ annularLoss t a := by
  unfold annularLoss
  split_ifs
  · positivity
  · exact add_nonneg (Real.log_nonneg (by norm_num)) (le_max_left ..)

private theorem annularLoss_dominates {a t : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc (1:ℝ) 2)
    (hne : t ≠ a) : Real.log (max t a)-Real.log |t-a| ≤ annularLoss t a := by
  have htpos := zero_lt_one.trans_le ht.1
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmax : 0 < max t a := lt_max_of_lt_left htpos
  unfold annularLoss
  split_ifs with h
  · have hat : a < t := by linarith [ht.1]
    rw [max_eq_left hat.le, abs_of_pos (sub_pos.mpr hat), ← Real.log_div htpos.ne' (sub_pos.mpr hat).ne']
    have h' := Real.log_le_sub_one_of_pos (div_pos htpos (sub_pos.mpr hat))
    have he : t/(t-a) ≤ 1+2*a := by
      apply (div_le_iff₀ (sub_pos.mpr hat)).mpr
      nlinarith [mul_nonneg ha (sub_nonneg.mpr ht.1),
        mul_nonneg ha (by linarith : 0 ≤ 1-2*a)]
    linarith
  · by_cases h4 : a ≤ 4
    · have h₁ := Real.log_le_log hmax (max_le (ht.2.trans (by norm_num : (2:ℝ)≤4)) h4)
      linarith [show -Real.log |t-a| ≤ ordinateLoss (t-a) from le_max_right ..]
    · have hat : t < a := by linarith [ht.2]
      rw [max_eq_right hat.le, abs_of_neg (sub_neg.mpr hat), ← Real.log_div (htpos.trans hat).ne' (neg_pos.mpr (sub_neg.mpr hat)).ne']
      apply (Real.log_le_log (div_pos (htpos.trans hat) (by linarith)) (show a/(-(t-a)) ≤ 4 from
        (div_le_iff₀ (by linarith)).mpr (by linarith [ht.2]))).trans
      linarith [show 0 ≤ ordinateLoss (t-a) from le_max_left ..]

private theorem diluted_error (μ : FiniteMeasure ℂ) (w : ℂ) :
    Tendsto (fun R : ℝ => ∫ b : ℂ, if ‖w-b‖/R < 1/2 then 2*(‖w-b‖/R)
      else Real.log 4 + (∫ u : ℝ, ordinateLoss u ∂volume) ∂(μ : Measure ℂ)) atTop (𝓝 0) := by
  let C := Real.log 4 + ∫ u : ℝ, ordinateLoss u
  have hC : 0 ≤ C := add_nonneg (Real.log_nonneg (by norm_num)) (integral_nonneg fun _ => le_max_left ..)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (μ:Measure ℂ))
    (F := fun R b => if ‖w-b‖/R < 1/2 then 2*(‖w-b‖/R) else C)
    (f := fun _ => (0:ℝ)) (fun _ => 1+C)
    (.of_forall fun R => by
      apply Measurable.aestronglyMeasurable
      apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) <;> fun_prop)
    (by filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
        apply ae_of_all
        intro b
        split_ifs with ha
        · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
          linarith
        · rw [Real.norm_eq_abs,abs_of_nonneg hC]; linarith)
    (integrable_const _) (.of_forall fun b => by
      have h₁ := (tendsto_const_nhds (x := ‖w-b‖)).div_atTop tendsto_id
      have h₂ := (tendsto_const_nhds (x := (2:ℝ))).mul h₁
      simp only [mul_zero] at h₂
      apply h₂.congr'
      filter_upwards [h₁.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with R hR
      change ‖w-b‖/R < 1/2 at hR
      exact (if_pos hR).symm)
  simpa only [integral_zero] using h

private def unitRadialInterval : Measure ℝ := volume.restrict (Icc 1 2)

private instance : IsProbabilityMeasure unitRadialInterval := ⟨by
  norm_num [unitRadialInterval, Real.volume_Icc]⟩

private theorem annularLoss_average {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun t => annularLoss t a) unitRadialInterval ∧
    (∫ t, annularLoss t a ∂unitRadialInterval) ≤
      if a < 1/2 then 2*a else Real.log 4 + ∫ u : ℝ, ordinateLoss u := by
  unfold annularLoss
  split_ifs
  · exact ⟨integrable_const _,by simp⟩
  · have hi := (integrable_ordinateLoss.comp_sub_right a)
    have hi' : Integrable (fun t => ordinateLoss (t-a)) unitRadialInterval := hi.integrableOn
    refine ⟨(integrable_const _).add hi', ?_⟩
    rw [integral_add (integrable_const (Real.log 4)) hi', integral_const, probReal_univ, one_smul]
    apply add_le_add_right
    apply (setIntegral_le_integral hi (.of_forall fun _ => le_max_left ..)).trans_eq
    exact integral_sub_right_eq_self ordinateLoss a

private theorem radius_with_small_loss (μ : FiniteMeasure ℂ) (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∃ t ∈ Icc (1:ℝ) 2,
      (∀ᵐ b ∂(μ : Measure ℂ), t ≠ ‖w-b‖/R) ∧
      Integrable (fun b : ℂ => annularLoss t (‖w-b‖/R)) (μ : Measure ℂ) ∧
      (∫ b : ℂ, annularLoss t (‖w-b‖/R) ∂μ) < ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ), (diluted_error μ w).eventually_lt_const hε] with R hR hsmall
  let a (b : ℂ) := ‖w-b‖/R
  let E (p : ℝ × ℂ) := annularLoss p.1 (a p.2)
  let T (b : ℂ) := if a b < 1/2 then 2*a b else Real.log 4 + ∫ t : ℝ, ordinateLoss t
  have hme : Measurable E := by
    dsimp [E,annularLoss,ordinateLoss,a]
    apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) <;> fun_prop
  have hT : Integrable T (μ:Measure ℂ) := by
    let C := Real.log 4 + ∫ t : ℝ, ordinateLoss t
    apply (integrable_const (1+|C|)).mono' (by
      apply Measurable.aestronglyMeasurable
      dsimp [T,a]
      apply Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) <;> fun_prop)
    apply ae_of_all
    intro b
    change ‖if a b<1/2 then 2*a b else C‖ ≤ _
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [a]; positivity)]
      linarith [abs_nonneg C]
    · rw [Real.norm_eq_abs]; linarith
  have hrow (b : ℂ) := annularLoss_average (a := a b) (by dsimp [a]; positivity)
  have hE : Integrable E (unitRadialInterval.prod (μ:Measure ℂ)) := by
    apply (integrable_prod_iff' hme.aestronglyMeasurable).mpr
    refine ⟨.of_forall (fun b => (hrow b).1),?_⟩
    apply hT.mono' hme.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    apply ae_of_all
    intro b
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [E,Real.norm_eq_abs,abs_of_nonneg (annularLoss_nonneg (show 0 ≤ a b by dsimp [a]; positivity) _)]
    exact (hrow b).2
  have hI : (∫ t, ∫ b, E (t,b) ∂(μ:Measure ℂ) ∂unitRadialInterval) < ε := by
    rw [integral_integral_swap hE]
    exact (integral_mono hE.integral_prod_right hT (fun b => (hrow b).2)).trans_lt hsmall
  letI : NullSingletonClass unitRadialInterval := by unfold unitRadialInterval; infer_instance
  have hne : ∀ᵐ t ∂unitRadialInterval, ∀ᵐ b ∂(μ:Measure ℂ), t ≠ a b := by
    apply (Measure.ae_ae_comm (p := fun t b => t ≠ a b) ?_).mpr
    · exact .of_forall fun b => (unitRadialInterval.ae_ne (a b))
    · exact (isClosed_eq continuous_fst (by dsimp [a]; fun_prop)).measurableSet.compl
  have hmem : ∀ᵐ t ∂unitRadialInterval, t ∈ Icc 1 2 := ae_restrict_mem measurableSet_Icc
  by_contra! hf
  have hb : ∀ᵐ t ∂unitRadialInterval, ε ≤ ∫ b, E (t,b) ∂(μ:Measure ℂ) := by
    filter_upwards [hmem,hne,hE.prod_right_ae] with t ht hneq hint
    exact hf t ht hneq hint
  have hl := integral_mono_ae (integrable_const ε) hE.integral_prod_left hb
  exact (not_lt_of_ge (by simpa using hl)) hI

private theorem radial_lower_point (w z b : ℂ) {R t δ : ℝ} (hR : 0 < R) (ht : t ∈ Icc (1:ℝ) 2)
    (hz : ‖z-w‖ = R*t) (hne : t ≠ ‖w-b‖/R) (hd : 0 < δ) :
    meanKernel w (R*t) b - annularLoss t (‖w-b‖/R) ≤ truncatedLogKernel δ z b := by
  let a := ‖w-b‖/R
  have ha : 0 ≤ a := div_nonneg (norm_nonneg _) hR.le
  have hab : R*a = ‖w-b‖ := by dsimp [a]; field_simp
  have htpos := zero_lt_one.trans_le ht.1
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlo : R*|t-a| ≤ max δ ‖z-b‖ := by
    have hh := abs_norm_sub_norm_le (z-w) (b-w)
    rw [show (z-w)-(b-w) = z-b by ring, hz, norm_sub_rev b w, ← hab, ← mul_sub,
      abs_mul, abs_of_pos hR] at hh
    exact hh.trans (le_max_right ..)
  have h₁ := Real.log_le_log (mul_pos hR hpos) hlo
  rw [Real.log_mul hR.ne' hpos.ne'] at h₁
  have he : max (R*t) ‖w-b‖ = R*max t a := by rw [← hab, mul_max_of_nonneg _ _ hR.le]
  have h₂ := annularLoss_dominates ha ht hne
  unfold meanKernel truncatedLogKernel
  rw [he, Real.log_div (mul_pos hR (lt_max_of_lt_left htpos)).ne' (lt_max_of_lt_left zero_lt_one).ne',
    Real.log_mul hR.ne' (lt_max_of_lt_left htpos).ne']
  change _ - annularLoss t a ≤ _
  linarith

theorem canonicalPotential_good_radii (μ : FiniteMeasure ℂ) (w : ℂ) {ε : ℝ} (hε : 0 < ε) (R₀ : ℝ) :
    ∃ r : ℝ, R₀ ≤ r ∧ 0 < r ∧ ∀ z : ℂ, ‖z-w‖ = r →
      ((centeredRadialMean μ w r-ε : ℝ):EReal) ≤ canonicalPotential μ z := by
  obtain ⟨R,hR,hR₀,t,ht,hne,hi,hE⟩ :=
    ((eventually_gt_atTop (0:ℝ)).and ((eventually_ge_atTop R₀).and (radius_with_small_loss μ w hε))).exists
  have hRt : R ≤ R*t := le_mul_of_one_le_right hR.le ht.1
  refine ⟨R*t,hR₀.trans hRt,hR.trans_le hRt,fun z hz => le_iInf (fun n => ?_)⟩
  let δ := (1/2:ℝ)^n
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd₁ : δ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hk : Integrable (truncatedLogKernel δ z) (μ:Measure ℂ) := by
    apply (integrable_const _).mono' (((continuous_truncatedLogKernel hd).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    exact .of_forall (norm_truncatedLogKernel hd hd₁ (le_refl ‖z‖))
  have hm := integrable_meanKernel μ w (hR.trans_le hRt)
  have hI := integral_mono_ae (hm.sub hi) hk (hne.mono fun b hb => radial_lower_point w z b hR ht hz hb hd)
  simp only [Pi.sub_apply] at hI
  rw [integral_sub hm hi] at hI
  apply EReal.coe_le_coe_iff.mpr
  exact (sub_le_sub_left hE.le _).trans hI

end ZeroEvolution
end

-- ContactExterior
noncomputable section
open MeasureTheory Filter Set Metric Real
open scoped Topology
namespace ZeroEvolution

theorem centeredRadialMean_origin_le {μ : FiniteMeasure ℂ} (w : ℂ) {r : ℝ} (hr : 0 < r) (hw : ‖w‖ ≤ r) :
    centeredRadialMean μ 0 r ≤ centeredRadialMean μ w r+(μ.mass:ℝ)*log 2 := by
  have hpoint (b : ℂ) : meanKernel 0 r b ≤ meanKernel w r b+log 2 := by
    let B := max r ‖w-b‖
    have hB : 0 < B := lt_max_of_lt_left hr
    have hbn : ‖b‖ ≤ ‖w‖+‖w-b‖ := by simpa using norm_sub_le w (w-b)
    have hx : max r ‖b‖ ≤ B*2 := max_le (by linarith [show r ≤ B from le_max_left ..])
      (by linarith [show r ≤ B from le_max_left ..,show ‖w-b‖ ≤ B from le_max_right ..])
    have hlog := log_le_log (lt_max_of_lt_left hr) hx
    rw [log_mul hB.ne' (by norm_num)] at hlog
    simp only [meanKernel,zero_sub,norm_neg,log_div (lt_max_of_lt_left hr).ne' (lt_max_of_lt_left zero_lt_one).ne']
    change log (max r ‖b‖)-_ ≤ log B-_+log 2
    linarith
  have h := integral_mono (integrable_meanKernel μ 0 hr)
    ((integrable_meanKernel μ w hr).add (integrable_const _)) hpoint
  simpa only [centeredRadialMean,Pi.add_apply,integral_add (integrable_meanKernel μ w hr) (integrable_const _),
    integral_const,smul_eq_mul,FiniteMeasure.measureReal_eq_coe_coeFn,FiniteMeasure.mass] using h

theorem canonicalPotential_good_superlog_circles (μ : FiniteMeasure ℂ) (w : ℂ) {t : ℝ}
    (ht : t < (μ.mass:ℝ)) (A R₀ : ℝ) :
    ∃ R : ℝ, R₀ ≤ R ∧ 0 < R ∧ ∀ z : ℂ, ‖z-w‖ = R → ((A+t*log R : ℝ):EReal) < canonicalPotential μ z := by
  let s := (t+(μ.mass:ℝ))/2
  have hs : t < s := by dsimp [s]; linarith
  have hs' : s < (μ.mass:ℝ) := by dsimp [s]; linarith
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((circle_mean_mass μ).eventually_const_lt hs')
  have hlarge : Tendsto (fun r : ℝ => (s-t)*log r) atTop atTop := tendsto_log_atTop.const_mul_atTop (sub_pos.mpr hs)
  obtain ⟨D,hD⟩ := eventually_atTop.mp (hlarge.eventually_gt_atTop (A+1+(μ.mass:ℝ)*log 2))
  obtain ⟨R,hR,hr,hcirc⟩ := canonicalPotential_good_radii μ w zero_lt_one (max (max (max ‖w‖ R₀) B) (max D 2))
  have h₀ : max ‖w‖ R₀ ≤ R := (le_max_left ..).trans ((le_max_left ..).trans hR)
  have h₁ : B ≤ R := (le_max_right ..).trans ((le_max_left ..).trans hR)
  have h₂ : max D 2 ≤ R := (le_max_right ..).trans hR
  have hlog : 0 < log R := log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ)<2) ((le_max_right ..).trans h₂))
  have hmean := (lt_div_iff₀ hlog).mp (hB R h₁)
  have htrans := centeredRadialMean_origin_le (μ := μ) w hr ((le_max_left ..).trans h₀)
  change s*log R < centeredRadialMean μ 0 R at hmean
  have hdiff := hD R ((le_max_left ..).trans h₂)
  refine ⟨R,(le_max_right ..).trans h₀,hr,fun z hz => lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) (hcirc z hz)⟩
  nlinarith only [hmean,htrans,hdiff]

theorem canonicalPotential_exterior_log_bound (ν : FiniteMeasure ℂ) {t : ℝ} (hm : (ν.mass:ℝ) ≤ t)
    (z : ℂ) (hz : 1 ≤ ‖z‖) : canonicalPotential ν z ≤ (((ν.mass:ℝ)*log 2+t*log ‖z‖:ℝ):EReal) := by
  have h := iInf_le (fun n : ℕ => (regularizedPotential ν ((1/2:ℝ)^n) z : EReal)) 0
  simp only [pow_zero] at h
  change canonicalPotential ν z ≤ (regularizedPotential ν 1 z : EReal) at h
  apply h.trans (EReal.coe_le_coe_iff.mpr ?_)
  have hi : Integrable (truncatedLogKernel 1 z) (ν : Measure ℂ) := by
    apply (integrable_const _).mono' (((continuous_truncatedLogKernel zero_lt_one).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    exact ae_of_all _ (norm_truncatedLogKernel (show (0:ℝ)<1 from zero_lt_one) le_rfl (le_refl ‖z‖))
  have hB (b : ℂ) : truncatedLogKernel 1 z b ≤ log (1+‖z‖) := by
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_truncatedLogKernel zero_lt_one le_rfl (le_refl ‖z‖) b)
  have hle := integral_mono hi (integrable_const (log (1+‖z‖))) hB
  simp only [integral_const,smul_eq_mul,FiniteMeasure.measureReal_eq_coe_coeFn] at hle
  change (∫ b, truncatedLogKernel 1 z b ∂ν) ≤ (ν.mass:ℝ)*log (1+‖z‖) at hle
  have he := log_le_log (by positivity : 0 < 1+‖z‖) (by linarith : 1+‖z‖ ≤ 2*‖z‖)
  rw [log_mul (by norm_num) (by linarith : ‖z‖ ≠ 0)] at he
  change (∫ b, truncatedLogKernel 1 z b ∂ν) ≤ _
  calc _ ≤ (ν.mass:ℝ)*log (1+‖z‖) := hle
       _ ≤ (ν.mass:ℝ)*(log 2+log ‖z‖) := mul_le_mul_of_nonneg_left he (show 0 ≤ (ν.mass:ℝ) from ν.mass.property)
       _ ≤ _ := by rw [mul_add]; exact add_le_add_right (mul_le_mul_of_nonneg_right hm (log_nonneg hz)) _

theorem taylor_contact_outer_circle (μ : FiniteMeasure ℂ) (w : ℂ) {t C A : ℝ} (ht : t < (μ.mass:ℝ))
    (l g : ℂ → EReal) (hl : ∀ z : ℂ, 1 ≤ ‖z-w‖ → l z ≤ (A:EReal))
    (hmin : ∀ z ≠ w, min (l z) (g z) ≤ (C:EReal))
    (hphase : ∀ z ≠ w, canonicalPotential μ z-((t*log ‖z-w‖:ℝ):EReal) ≤ max (l z) (g z)) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ sphere w R, l z ≤ (C:EReal) := by
  obtain ⟨R,hR,hr,hcirc⟩ := canonicalPotential_good_superlog_circles μ w ht A 1
  refine ⟨R,hr,fun z hz => ?_⟩
  have hnorm : ‖z-w‖ = R := by simpa only [mem_sphere,dist_eq_norm] using hz
  have hne : z ≠ w := fun h => hr.ne (by simpa [h] using hnorm)
  have hlarge := hcirc z hnorm
  have hlt : (A:EReal) < canonicalPotential μ z-((t*log ‖z-w‖:ℝ):EReal) := by
    rw [hnorm,EReal.lt_sub_iff_add_lt (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)),← EReal.coe_add]
    exact hlarge
  have hgap := (hl z (hnorm.symm ▸ hR)).trans_lt (hlt.trans_le (hphase z hne))
  have hlg : l z < g z := (lt_max_iff.mp hgap).resolve_left (lt_irrefl _)
  simpa only [min_eq_left hlg.le] using hmin z hne

end ZeroEvolution
end

-- ContactMinimum
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology NNReal ENNReal
namespace ZeroEvolution

private theorem dyadic_mean_limit (μ : FiniteMeasure ℂ) (w : ℂ) :
    Tendsto (fun n : ℕ => (regularizedPotential μ ((1/2:ℝ)^n) w : EReal))
    atTop (𝓝 (canonicalPotential μ w)) := by
  apply tendsto_atTop_iInf
  intro n k h
  apply EReal.coe_le_coe_iff.mpr
  apply regularizedPotential_mono μ (by positivity) _ (pow_le_one₀ (by norm_num) (by norm_num))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem regularized_add (μ ν : FiniteMeasure ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) (h₁ : r ≤ 1) :
    regularizedPotential (μ+ν) r w = regularizedPotential μ r w + regularizedPotential ν r w := by
  have hi (η : FiniteMeasure ℂ) : Integrable (truncatedLogKernel r w) (η : Measure ℂ) :=
    (integrable_const _).mono'
      (((continuous_truncatedLogKernel hr).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ (norm_truncatedLogKernel hr h₁ le_rfl))
  simp only [regularizedPotential, FiniteMeasure.toMeasure_add, integral_add_measure (hi μ) (hi ν)]

theorem canonicalPotential_add (μ ν : FiniteMeasure ℂ) (w : ℂ) :
    canonicalPotential (μ+ν) w = canonicalPotential μ w + canonicalPotential ν w := by
  apply tendsto_nhds_unique (dyadic_mean_limit (μ+ν) w)
  have h := (EReal.continuousAt_add (Or.inl (canonicalPotential_ne_top μ w))
    (Or.inr (canonicalPotential_ne_top ν w))).tendsto.comp
    ((dyadic_mean_limit μ w).prodMk_nhds (dyadic_mean_limit ν w))
  apply h.congr
  intro n
  change (_ : EReal) + _ = (regularizedPotential (μ+ν) ((1/2:ℝ)^n) w : EReal)
  rw [regularized_add μ ν w (show 0 < (1/2:ℝ)^n by positivity) (pow_le_one₀ (by norm_num) (by norm_num)),
    EReal.coe_add]

end ZeroEvolution
end

-- HeatTransferAtom
noncomputable section
open Filter MeasureTheory Set Real Complex
open scoped Topology NNReal
namespace ZeroEvolution

private theorem truncations_tendsto (μ : FiniteMeasure ℂ) (z : ℂ) :
    Tendsto (fun n : ℕ => (regularizedPotential μ ((1/2:ℝ)^n) z : EReal)) atTop (𝓝 (canonicalPotential μ z)) := by
  apply tendsto_atTop_iInf
  intro n m h
  apply EReal.coe_le_coe_iff.mpr
  apply regularizedPotential_mono μ (by positivity) _ (pow_le_one₀ (by norm_num) (by norm_num))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem canonicalPotential_smul_positive (μ : FiniteMeasure ℂ) (z : ℂ) {q : ℝ≥0} (hq : 0 < q) :
    canonicalPotential (q • μ) z = ((q:ℝ):EReal)*canonicalPotential μ z := by
  have hq' : ((q:ℝ):EReal) ≠ 0 := by exact_mod_cast hq.ne'
  apply tendsto_nhds_unique (truncations_tendsto (q • μ) z)
  have h := (EReal.continuousAt_mul (p := (((q:ℝ):EReal),canonicalPotential μ z)) (Or.inl hq')
    (Or.inl hq') (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (truncations_tendsto μ z))
  apply h.congr
  intro n
  change ((q:ℝ):EReal)*(regularizedPotential μ _ z : EReal) = (regularizedPotential (q • μ) _ z : EReal)
  rw [← EReal.coe_mul]
  simp [regularizedPotential,FiniteMeasure.toMeasure_smul,NNReal.smul_def,smul_eq_mul]

theorem canonicalPotential_point_value (A z : ℂ) : canonicalPotential (point A) z =
    if z=A then ⊥ else ((Real.log ‖z-A‖-Real.log (max 1 ‖A‖):ℝ):EReal) := by
  by_cases h : z=A
  · subst z
    rw [if_pos rfl]
    apply tendsto_nhds_unique (truncations_tendsto (point A) A)
    have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg
      (Real.log_neg (by norm_num : 0 < (1/2:ℝ)) (by norm_num))
    have h' := EReal.tendsto_coe_atBot.comp (tendsto_atBot_add_const_right _ (-Real.log (max 1 ‖A‖)) hn)
    apply h'.congr
    intro n
    simp [regularizedPotential,point,truncatedLogKernel,Real.log_pow,sub_eq_add_neg,le_of_lt (show 0 < (1/2:ℝ)^n by positivity)]
  · rw [if_neg h,canonicalPotential_of_integrable]
    · simp [normalizedPotential,point,Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr h)).ne'
        (lt_max_of_lt_left zero_lt_one).ne']
    · simpa [point] using Ne.symm h
    · exact integrable_dirac (by finiteness)

end ZeroEvolution
end

-- ContactCenterValue
noncomputable section
open Filter MeasureTheory Metric Real Set
open scoped Topology
namespace ZeroEvolution

private abbrev angle := (volume : Measure ℝ).restrict (Ioc 0 (2*π))

end ZeroEvolution
end

-- ContactFloor
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology NNReal
namespace ZeroEvolution

theorem normalizedPotential_add_ae (μ ν : FiniteMeasure ℂ) :
    ∀ᵐ z : ℂ, normalizedPotential (μ+ν) z = normalizedPotential μ z+normalizedPotential ν z := by
  filter_upwards [canonicalPotential_ae μ,canonicalPotential_ae ν,canonicalPotential_ae (μ+ν)]
    with z hu hv hs
  rw [canonicalPotential_add,hu,hv,← EReal.coe_add,EReal.coe_eq_coe_iff] at hs
  exact hs.symm

end ZeroEvolution
end

-- ContactTaylorHeights
noncomputable section
open Set MeasureTheory Filter Real Metric
open scoped Topology NNReal
namespace ZeroEvolution

theorem canonical_shift_upperSemicontinuous (μ : FiniteMeasure ℂ) (a : ℝ) :
    UpperSemicontinuous (fun z => canonicalPotential μ z+(a:EReal)) := fun z =>
  UpperSemicontinuousAt.add' (canonicalPotential_upperSemicontinuous μ z) upperSemicontinuousAt_const
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))

theorem canonical_shift_le_max {μ u v : FiniteMeasure ℂ} {c a b : ℝ}
    (h : ∀ᵐ z : ℂ, normalizedPotential μ z+c ≤ max (normalizedPotential u z+a) (normalizedPotential v z+b))
    (z : ℂ) : canonicalPotential μ z+(c:EReal) ≤
      max (canonicalPotential u z+(a:EReal)) (canonicalPotential v z+(b:EReal)) := by
  have husc := (canonical_shift_upperSemicontinuous u (a-c)).sup (canonical_shift_upperSemicontinuous v (b-c))
  have hle := canonicalPotential_le_of_usc_majorant (μ := μ) husc (by
    filter_upwards [h,canonicalPotential_ae u,canonicalPotential_ae v] with y hy hu hv
    rw [le_max_iff] at hy ⊢
    simp only [hu,hv,← EReal.coe_add,EReal.coe_le_coe_iff]
    rcases hy with hy|hy
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)) z
  change _ ≤ max _ _ at hle
  rw [le_max_iff] at hle ⊢
  rcases hle with h'|h'
  · exact Or.inl (by simpa only [add_assoc,← EReal.coe_add,sub_add_cancel] using add_le_add_left h' (c:EReal))
  · exact Or.inr (by simpa only [add_assoc,← EReal.coe_add,sub_add_cancel] using add_le_add_left h' (c:EReal))

theorem canonical_high_eq_tail {v τ : FiniteMeasure ℂ} {b g : ℝ} {t : ℝ≥0} (ht : 0 < t)
    (hH : ∀ᵐ z : ℂ, exp (normalizedPotential v z+b) = ‖z‖^(t:ℝ)*exp (normalizedPotential τ z+g)) :
    ∀ z ≠ (0:ℂ), canonicalPotential v z+(b:EReal) =
      (canonicalPotential τ z+(g:EReal))+(((t:ℝ)*log ‖z‖:ℝ):EReal) := by
  have hsum : ∀ᵐ z : ℂ, normalizedPotential (τ+t • point 0) z = normalizedPotential τ z+(t:ℝ)*log ‖z‖ := by
    filter_upwards [normalizedPotential_add_ae τ (t • point 0)] with z hz
    rw [hz]
    congr 1
    unfold normalizedPotential
    rw [FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure]
    simp [point, NNReal.smul_def]
  have hlogs : ∀ᵐ z : ℂ, normalizedPotential v z+b = normalizedPotential τ z+g+(t:ℝ)*log ‖z‖ := by
    filter_upwards [hH,(Set.countable_singleton (0:ℂ)).ae_notMem (volume : Measure ℂ)] with z hz hn
    have hp : 0 < ‖z‖ := norm_pos_iff.mpr (show z ≠ 0 from hn)
    rw [Real.rpow_def_of_pos hp,← Real.exp_add,Real.exp_eq_exp] at hz
    linarith
  have heq : v = τ+t • point 0 := by
    apply measure_eq_of_normalizedPotential_ae (c := g-b)
    filter_upwards [hlogs,hsum] with z hz hs
    rw [hs]; linarith
  obtain ⟨z,hz,hs⟩ := (hlogs.and hsum).exists
  rw [heq,hs] at hz
  have hbg : b=g := by linarith
  intro y hy
  rw [heq,hbg,canonicalPotential_add,canonicalPotential_smul_positive _ _ ht,canonicalPotential_point_value,if_neg hy]
  simp [← EReal.coe_mul,add_right_comm]

end ZeroEvolution
end

-- DerivativeSmallBarrier
noncomputable section
open Set Filter MeasureTheory Polynomial Real Complex Metric
open scoped Topology
namespace ZeroEvolution

@[simp] theorem finitePoles_compactify (μ : FiniteMeasure ℂ) : finitePoles (compactifyPoles μ)=μ := by
  apply FiniteMeasure.toMeasure_injective
  exact includePole_openEmbedding.measurableEmbedding.comap_map _

end ZeroEvolution
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/reductions/arxiv-2010.14320.R1.lean (via LTS Wiki)
section
namespace OMA.R_arxiv_2010_14320_R1
open OMA.S_arxiv_2010_14320
open Filter MeasureTheory Polynomial Finset
open scoped Topology Classical BoundedContinuousFunction

def H1 : Prop :=
  ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ] (g : ℂ →ᵇ ℝ) (δ : ℝ), 0 < δ →
    Tendsto (fun n : ℕ => (Measure.infinitePi (fun _ : ℕ => μ))
      {z | δ ≤ |(∑ i ∈ range n, g (z i)) / (n:ℝ) - ∫ w, g w ∂μ|}) atTop (𝓝 0)

def H2 : Prop :=
  ∀ (n k : ℕ) (w : ℂ),
    let Q := fun z : ℕ → ℂ => (∏ i ∈ range n, (X + C (w-z i))).coeff k
    ∃ c : ℕ → (ℕ → ℂ) → ℂ, (∀ i, Measurable (c i)) ∧
      ∀ (i : ℕ), i < n → ∀ z : ℕ → ℂ,
        ‖Q z‖ < (n+1:ℝ)⁻¹ *
          ‖Q (Function.update z i 0) - Q (Function.update z i 1)‖ →
        dist (z i) (c i (Function.update z i 0)) < (n+1:ℝ)⁻¹

def H3 : Prop :=
  ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (c : ℕ → ℕ → (ℕ → ℂ) → ℂ), (∀ n i, Measurable (c n i)) →
    ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n : ℕ => (Measure.infinitePi (fun _ : ℕ => μ))
      {z | δ*n ≤ (((range n).filter (fun i =>
        dist (z i) (c n i (Function.update z i 0)) < (n+1:ℝ)⁻¹)).image z).card})
      atTop (𝓝 0)

end OMA.R_arxiv_2010_14320_R1
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/proofs/arxiv-2010.14320.R1.H1.lean (via LTS Wiki)
section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

theorem contrib_R1_H1 : OMA.R_arxiv_2010_14320_R1.H1 := by
  intro μ hμ g δ hδ
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let Y := fun (i : ℕ) (z : ℕ → ℂ) => g (z i)
  have hg := g.continuous.measurable
  have mp (i : ℕ) : MeasurePreserving (fun z : ℕ → ℂ => z i) P μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
  have hind : iIndepFun Y P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => ⇑g) (fun _ => hg)
  have hid (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    ((mp i).hasLaw.identDistrib (mp 0).hasLaw).comp hg
  have hint : Integrable (Y 0) P := (mp 0).integrable_comp_of_integrable (g.integrable μ)
  have he : (∫ z, Y 0 z ∂P) = ∫ w, g w ∂μ := by
    exact (integral_map (mp 0).measurable.aemeasurable
      (hg.stronglyMeasurable.aestronglyMeasurable (μ := P.map (fun z => z 0)))).symm.trans
      (by rw [(mp 0).map_eq]; rfl)
  have hs := strong_law_ae_real Y hint (fun _ _ h => hind.indepFun h) hid
  rw [he] at hs
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun z => (∑ i ∈ range n, Y i z) / (n:ℝ)) P := by
    apply Measurable.aestronglyMeasurable
    unfold Y
    fun_prop
  have hv := tendstoInMeasure_of_tendsto_ae (g := fun _ => ∫ w, g w ∂μ) hm hs
  simpa only [Real.dist_eq] using tendstoInMeasure_iff_dist.mp hv δ hδ
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/proofs/arxiv-2010.14320.R1.H2.lean (via LTS Wiki)
section
open MeasureTheory Polynomial Finset

private theorem meas (w : ℂ) (s : Finset ℕ) (k : ℕ) :
    Measurable (fun z : ℕ → ℂ => (∏ i ∈ s, (X + C (w-z i))).coeff k) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp only [prod_empty]; exact measurable_const
  | @insert a s ha ih =>
    simp only [prod_insert ha, add_mul, coeff_add, coeff_C_mul]
    apply Measurable.add
    · cases k with
      | zero => simp only [coeff_X_mul_zero]; exact measurable_const
      | succ k => simp only [coeff_X_mul]; exact ih k
    · exact (measurable_const.sub (measurable_pi_apply a)).mul (ih k)

theorem contrib_R1_H2 : OMA.R_arxiv_2010_14320_R1.H2 := by
  intro n k w Q
  let A := fun i (z : ℕ → ℂ) => Q (Function.update z i 0)
  let B := fun i (z : ℕ → ℂ) => A i z - Q (Function.update z i 1)
  refine ⟨fun i z => A i z / B i z, ?_, ?_⟩
  · intro i
    exact ((meas w (range n) k).comp measurable_update_left).div
      (((meas w (range n) k).comp measurable_update_left).sub
        ((meas w (range n) k).comp measurable_update_left))
  intro i hi z h
  let p := ∏ j ∈ (range n).erase i, (X + C (w-z j))
  have upd (u : ℂ) : Q (Function.update z i u) =
      (X*p).coeff k + (w-u)*p.coeff k := by
    have eq : (∏ j ∈ (range n).erase i, (X + C (w-Function.update z i u j))) = p := by
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    unfold Q
    rw [← mul_prod_erase _ _ (mem_range.mpr hi), eq, Function.update_self,
      add_mul,coeff_add,coeff_C_mul]
  have lin : Q z = A i z - z i * B i z := by
    have hv := upd (z i)
    rw [Function.update_eq_self] at hv
    unfold B A
    rw [hv,upd,upd]
    ring
  change ‖Q z‖ < (n+1:ℝ)⁻¹ * ‖B i z‖ at h
  have ne : B i z ≠ 0 := by
    intro h0
    rw [h0,norm_zero,mul_zero] at h
    exact (norm_nonneg _).not_gt h
  change dist (z i) (A i (Function.update z i 0) / B i (Function.update z i 0)) < _
  have ea : A i (Function.update z i 0) = A i z := by simp [A]
  have eb : B i (Function.update z i 0) = B i z := by simp [A,B]
  rw [ea,eb,dist_comm,dist_eq_norm,div_sub' ne,mul_comm (B i z) (z i),← lin,norm_div]
  exact (div_lt_iff₀ (norm_pos_iff.mpr ne)).mpr h
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/proofs/arxiv-2010.14320.R1.H3.lean (via LTS Wiki)
section
section
open MeasureTheory Filter Finset Metric
open scoped ENNReal Topology

theorem contrib_R1_H3 : OMA.R_arxiv_2010_14320_R1.H3 := by
  classical
  intro μ hμ c mc δ hδ
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let T := fun n (z : ℕ → ℂ) =>
    (range n).filter fun i => dist (z i) (c n i (Function.update z i 0)) < (n+1:ℝ)⁻¹
  let A := fun n : ℕ => {z : ℕ → ℂ | δ*n ≤ ((T n z).image z).card}
  show Tendsto (fun n => P (A n)) _ _
  rw [← ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top P (A n)), Metric.tendsto_nhds]
  intro ε hε
  have h0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε*δ/4)).ne'
  obtain ⟨K, _, hk, hm⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top μ _) h0
  choose U hu ho _ hU using fun x : ℂ =>
    (measurableSet_singleton x).exists_isOpen_sdiff_lt (measure_ne_top μ _) h0
  obtain ⟨S, hS⟩ := hk.elim_finite_subcover U ho fun x _ => Set.mem_iUnion.2 ⟨x, hu x rfl⟩
  obtain ⟨d, hd, hb⟩ := lebesgue_number_lemma_of_metric hk (fun j : ↥S => ho j)
    fun x hx => by simpa using hS hx
  have hc (x : ℂ) : μ (ball x (d/2) \ S) ≤ ENNReal.ofReal (ε*δ/4) := by
    by_cases h : ∃ y ∈ K, dist x y < d/2
    · obtain ⟨y, hy, h⟩ := h
      obtain ⟨j, hj⟩ := hb y hy
      exact le_trans (measure_mono (Set.sdiff_subset_sdiff
        ((ball_subset_ball' (by linarith)).trans hj) (Set.singleton_subset_iff.2 j.2))) (hU j).le
    · refine le_trans (measure_mono fun u h' => ?_) hm.le
      exact ⟨trivial, fun hu => h ⟨u, hu, mem_ball'.1 h'.1⟩⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
    (half_pos hd), (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_gt_atTop
    (2*S.card)] with n hn hs
  rw [one_div] at hn
  have np : 0 < δ*n := lt_of_le_of_lt (by positivity) hs
  let E := fun i : ℕ => {z : ℕ → ℂ |
    dist (z i) (c n i (Function.update z i 0)) < (n+1:ℝ)⁻¹ ∧ z i ∉ S}
  let Y := fun z : ℕ → ℂ => ∑ i ∈ range n, (E i).indicator (1 : (ℕ → ℂ) → ℝ) z
  have sub : A n ⊆ {z | δ*n/2 ≤ Y z} := fun z hz => by
    let V := (range n).filter fun i => z ∈ E i
    have hu : (T n z).image z ⊆ S ∪ V.image z := image_subset_iff.2 fun i hi =>
      mem_union.2 (or_iff_not_imp_left.2 fun h =>
        mem_image_of_mem z (mem_filter.2 ((mem_filter.1 hi).imp_right (⟨·, h⟩))))
    have hh : (((T n z).image z).card : ℝ) ≤ S.card + V.card := by
      exact_mod_cast (card_le_card hu).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _))
    have he : Y z = V.card := by simp [Y, V, sum_indicator_eq_sum_filter]
    show δ*n/2 ≤ Y z
    linarith [hz.out]
  have me (i) : MeasurableSet (E i) :=
    (measurableSet_lt ((measurable_pi_apply i).dist ((mc n i).comp measurable_update_left))
      measurable_const).inter (S.measurableSet.compl.preimage (measurable_pi_apply i))
  have small (i : ℕ) : P.real (E i) ≤ ε*δ/4 := by
    have hp : MeasurePreserving (fun p : (ℕ → ℂ) × ℂ => Function.update p.1 i p.2)
        (P.prod μ) P := by
      refine ⟨by fun_prop, Measure.eq_infinitePi _ fun s t ht => ?_⟩
      rw [Measure.map_apply (by fun_prop) (.pi s.countable_toSet fun j _ => ht j),
        show _ ⁻¹' _ = Set.pi ↑(s.erase i) t ×ˢ (if i ∈ s then t i else .univ) from ?_,
        Measure.prod_prod, Measure.infinitePi_pi _ fun j _ => ht j]
      · split
        · exact prod_erase_mul _ _ ‹_›
        · simp [erase_eq_of_notMem ‹_›]
      refine Set.ext fun p => ⟨fun h => ⟨fun j hj => ?_, ?_⟩, fun h j hj => ?_⟩
      · simpa [Function.update_of_ne (mem_erase.1 hj).1] using h j (mem_erase.1 hj).2
      · split
        · simpa using h i ‹_›
        · trivial
      · obtain rfl | hne := eq_or_ne j i
        · simpa [mem_coe.1 hj] using h.2
        · simpa [Function.update_of_ne hne] using h.1 j (mem_erase.2 ⟨hne, hj⟩)
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← hp.measure_preimage (me i).nullMeasurableSet, Measure.prod_apply (hp.measurable (me i))]
    refine (lintegral_mono fun z => (measure_mono fun u hu => ?_).trans
      (hc (c n i (Function.update z i 0)))).trans (by simp [P])
    simp [E] at hu
    exact ⟨hu.1.trans hn, hu.2⟩
  have integ (i : ℕ) : Integrable ((E i).indicator (1 : (ℕ → ℂ) → ℝ)) P :=
    (integrable_const (1:ℝ)).indicator (me i)
  have hi : Integrable Y P := integrable_finsetSum _ fun i _ => integ i
  have key : ∫ z, Y z ∂P ≤ n * (ε*δ/4) := by
    simp only [Y, integral_finsetSum _ fun i _ => integ i, integral_indicator_one (me _)]
    simpa using sum_le_sum fun i (_ : i ∈ range n) => small i
  have hlim := mul_meas_ge_le_integral_of_nonneg (f := Y) (ae_of_all _ fun z =>
    sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hi (δ*n/2)
  rw [Real.dist_0_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (measureReal_mono sub).trans_lt (by nlinarith [mul_pos hε np])
end
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/reductions/arxiv-2010.14320.R1.H4.R1.lean (via LTS Wiki)
section
namespace OMA.R_arxiv_2010_14320_R1_H4_R1
open OMA.S_arxiv_2010_14320
open Filter MeasureTheory Polynomial Finset
open scoped Topology Classical BoundedContinuousFunction

def H1 : Prop :=
  ∀ (n k : ℕ) (u : ℂ) (z : ℕ → ℂ),
    let p := fun v : ℕ → ℂ => ∏ i ∈ range n, (X + C (u-v i))
    let B := divX^[k] (p z)
    B.coeff 0 = (p z).coeff k ∧
    ∀ i ∈ range n, B.eval (z i-u) =
      B.coeff 0 + (z i-u) * ((p (Function.update z i 0)).coeff k - (p (Function.update z i 1)).coeff k)

def H2 : Prop :=
  ∀ (n k : ℕ) (u : ℂ) (z : ℕ → ℂ),
    let p := ∏ i ∈ range n, (X + C (u-z i))
    let B := divX^[k] p
    ∀ w : ℂ, w ≠ 0 → (∀ i ∈ range n, w ≠ z i-u) →
      (derivative B).eval w + k * ((B.eval w - B.coeff 0) / w) =
        ∑ i ∈ range n, (B.eval w - B.eval (z i-u)) / (w - (z i-u))

end OMA.R_arxiv_2010_14320_R1_H4_R1
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/proofs/arxiv-2010.14320.R1.H4.R1.H1.lean (via LTS Wiki)
section
open Polynomial Finset

private theorem drop_coeff (k : ℕ) (p : ℂ[X]) (m : ℕ) :
    (divX^[k] p).coeff m = p.coeff (m+k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih, show m + 1 + k = m + (k+1) by omega]

private theorem split_factor (k : ℕ) (p : ℂ[X]) (b : ℂ) :
    divX^[k] ((X+C b)*p) =
      (X+C b)*divX^[k] p + C ((X*p).coeff k) := by
  ext m
  rw [drop_coeff,add_mul,coeff_add,coeff_C_mul,coeff_add,add_mul,coeff_add,
    coeff_C_mul,drop_coeff]
  cases m with
  | zero => simp [add_comm]
  | succ m =>
    rw [show m+1+k = m+k+1 by omega,coeff_X_mul,coeff_X_mul,drop_coeff]
    simp

theorem contrib_R1_H4_R1_H1 : OMA.R_arxiv_2010_14320_R1_H4_R1.H1 := by
  intro n k u z p B
  constructor
  · unfold B
    rw [drop_coeff,zero_add]
  intro i hi
  let R := ∏ j ∈ (range n).erase i, (X + C (u-z j))
  have upd (w : ℂ) : p (Function.update z i w) = (X+C (u-w))*R := by
    have eq : (∏ j ∈ (range n).erase i, (X + C (u-Function.update z i w j))) = R :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    unfold p
    rw [← mul_prod_erase _ _ hi,eq,Function.update_self]
  have hv := upd (z i)
  rw [Function.update_eq_self] at hv
  have h0 : B.coeff 0 = (p z).coeff k := by unfold B; rw [drop_coeff,zero_add]
  rw [h0]
  unfold B
  rw [hv,split_factor,eval_add,eval_mul,eval_add,eval_X,eval_C,eval_C,upd,upd]
  simp only [add_mul,coeff_add,coeff_C_mul]
  ring
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/proofs/arxiv-2010.14320.R1.H4.R1.H2.lean (via LTS Wiki)
section
open Polynomial Finset

private theorem commute_derivative (k : ℕ) (p : ℂ[X]) :
    derivative (divX^[k] p) + C (k:ℂ)*divX (divX^[k] p) = divX^[k] (derivative p) := by
  ext m
  rw [coeff_add,coeff_derivative,coeff_C_mul,coeff_divX,drop_coeff,drop_coeff,
    coeff_derivative,show m+1+k = m+k+1 by omega]
  push_cast
  ring

theorem contrib_R1_H4_R1_H2 : OMA.R_arxiv_2010_14320_R1_H4_R1.H2 := by
  intro n k u z p B w hw hn
  let R := fun i => ∏ j ∈ (range n).erase i, (X + C (u-z j))
  have der : derivative p = ∑ i ∈ range n, R i := by
    unfold p R
    rw [derivative_prod_finset]
    simp
  have eq : divX^[k] (derivative p) = ∑ i ∈ range n, divX^[k] (R i) := by
    rw [der]
    ext m
    simp only [drop_coeff,finsetSum_coeff]
  have drop : (B.eval w - B.coeff 0) / w = (divX B).eval w := by
    have h := congrArg (eval w) (divX_mul_X_add B)
    rw [eval_add,eval_mul,eval_X,eval_C] at h
    exact (div_eq_iff hw).mpr (by linear_combination -h)
  rw [drop, ← eval_C (x := w) (a := (k:ℂ)), ← eval_mul, ← eval_add]
  unfold B
  rw [commute_derivative,eq,eval_finsetSum]
  refine sum_congr rfl ?_
  intro i hi
  have fac : p = (X+C (u-z i))*R i := (mul_prod_erase _ _ hi).symm
  rw [fac,split_factor]
  simp only [eval_add,eval_mul,eval_X,eval_C]
  symm
  apply (div_eq_iff (sub_ne_zero.mpr (hn i hi))).mpr
  ring
end

noncomputable section
open Polynomial MeasureTheory Set Filter Metric Real
open scoped Topology NNReal ENNReal
namespace ZeroEvolution

/- The annular estimate. At a point where the smaller of two polynomials
is large, we need an entire circle on which both remain large, avoiding n
prescribed points. Average losses over log radius. The integral contributed
by each distance is uniformly bounded, even for poles far from the center. -/
private theorem scale_loss {ε : ℝ} (hε : 0 < ε) (s : ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hne : s ≠ log d) :
    max (exp s) d ≤ exp (ε + ordinateLoss ((s-log d) / ε⁻¹)) * |exp s - d| := by
  let v := |s-log d|
  let L := ordinateLoss ((s-log d) / ε⁻¹)
  have hv : 0 < v := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hL : 0 ≤ L := le_max_left ..
  have h₁ : 1 ≤ exp L := one_le_exp hL
  have hh : 1 ≤ exp L * (v*ε) := by
    rw [← div_le_iff₀ (by positivity), one_div]
    rw [← exp_log (by positivity : 0 < v*ε), ← exp_neg, exp_le_exp]
    have h : |(s-log d) / ε⁻¹| = v*ε := by rw [div_inv_eq_mul,abs_mul,abs_of_pos hε]
    exact (congrArg Neg.neg (congrArg log h)).symm.le.trans (le_max_right ..)
  have hb : 1+v ≤ exp (ε+L)*v := by
    rw [exp_add]
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp ε) (show 0 ≤ exp L*v by positivity)
    nlinarith only [hh,he,mul_le_mul_of_nonneg_right h₁ hv.le]
  have hmn : min (exp s) d * (1+v) ≤ max (exp s) d := by
    apply (mul_le_mul_of_nonneg_left (show 1+v ≤ exp v by linarith [add_one_le_exp v])
      (le_min (exp_pos s).le hd)).trans
    rcases hd.eq_or_lt with h|h
    · simp [← h,(exp_pos s).le]
    rcases le_total s (log d) with hs|hs
    · have he : exp s ≤ d := (exp_le_exp.mpr hs).trans_eq (exp_log h)
      rw [min_eq_left he,max_eq_right he,show v = log d-s by
        unfold v; rw [abs_of_nonpos (sub_nonpos.mpr hs),neg_sub],
        ← exp_add,add_sub_cancel,exp_log h]
    · have he : d ≤ exp s := (exp_log h).symm.le.trans (exp_le_exp.mpr hs)
      rw [min_eq_right he,max_eq_left he,show v = s-log d from abs_of_nonneg (sub_nonneg.mpr hs)]
      rw [exp_sub, exp_log h, mul_div_cancel₀ _ h.ne']
  have he : |exp s-d| = max (exp s) d - min (exp s) d := by
    rcases le_total (exp s) d with h|h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  have H := mul_le_mul_of_nonneg_right hb (abs_nonneg (exp s-d))
  apply le_of_mul_le_mul_right _ hv
  change _ ≤ exp (ε+L)*_ * v
  rw [mul_right_comm]
  apply le_trans _ H
  rw [he]
  nlinarith only [hmn]

private theorem chooseRadius {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ ∀ (n : ℕ), 0 < n → ∀ S : Multiset ℝ, S.card ≤ 8*n →
      ∃ u ∈ Icc a r, ∃ L : ℝ → ℝ, (∀ d, 0 ≤ L d) ∧
        (S.map L).sum ≤ n*ε ∧ ∀ d ∈ S, 0 ≤ d → max u d ≤ exp (L d) * |u-d| := by
  let e := ε/16
  have he : 0 < e := by unfold e; positivity
  let f (d s : ℝ) := ordinateLoss ((s-log d) / e⁻¹)
  let C := |e⁻¹| * (∫ t, ordinateLoss t)
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => le_max_left ..)
  have int (d : ℝ) : Integrable (f d) ∧ (∫ s, f d s) = C := by
    refine ⟨(integrable_ordinateLoss.comp_div (inv_ne_zero he.ne')).comp_sub_right _,?_⟩
    unfold f
    rw [integral_sub_right_eq_self (fun s => ordinateLoss (s / e⁻¹)) (log d), Measure.integral_comp_div]
    rfl
  let T := (16*C+1)/ε
  have ht : 0 < T := by unfold T; positivity
  let I := Icc (log r-T) (log r)
  refine ⟨exp (log r-T),exp_pos _,fun n hn S hs => ?_⟩
  let g (s : ℝ) := (S.map (fun d => f d s)).sum
  have hInt (M : Multiset ℝ) :
      Integrable (fun s => (M.map (fun d => f d s)).sum) ∧
      (∫ s, (M.map (fun d => f d s)).sum) = M.card*C := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons d M ih =>
      simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add_one]
      exact ⟨(int d).1.add ih.1,by rw [integral_add (int d).1 ih.1,(int d).2,ih.2];ring⟩
  have hI : Integrable g := (hInt S).1
  have hbound : (∫ s in I, g s) < ∫ _s in I, (n:ℝ)*ε/2 := by
    apply (setIntegral_le_integral hI (.of_forall fun s =>
      Multiset.sum_nonneg (fun x hx => by
        obtain ⟨d,_,rfl⟩ := Multiset.mem_map.mp hx
        exact le_max_left ..))).trans_lt
    dsimp [g,I]
    rw [(hInt S).2, setIntegral_const,Real.volume_real_Icc_of_le (by linarith : log r-T ≤ log r),
      smul_eq_mul, sub_sub_cancel]
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hh : (S.card:ℝ) ≤ 8*n := by exact_mod_cast hs
    have ht' : T*ε = 16*C+1 := div_mul_cancel₀ _ hε.ne'
    nlinarith only [mul_le_mul_of_nonneg_right hh hC,congrArg (fun x : ℝ => x*n) ht',hn']
  have hev : ∀ᵐ s ∂volume.restrict I, ∀ d ∈ S, s ≠ log d := by
    filter_upwards [ae_restrict_of_ae ((S.toFinset.finite_toSet.image log).countable.ae_notMem
      (volume : Measure ℝ))] with s h d hd hsd
    exact h ⟨d,by simpa using hd,hsd.symm⟩
  obtain ⟨s,hsi,hsd,hg⟩ : ∃ s ∈ I, (∀ d ∈ S, s ≠ log d) ∧ g s < (n:ℝ)*ε/2 := by
    by_contra! H
    haveI : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr
      isCompact_Icc.measure_lt_top.ne
    apply hbound.not_ge
    apply integral_mono_ae (integrable_const _) hI.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc,hev] with s h1 h2 using H s h1 h2
  refine ⟨exp s,⟨exp_le_exp.mpr hsi.1,(exp_le_exp.mpr hsi.2).trans_eq (exp_log hr)⟩,
    fun d => e + f d s,fun d => add_nonneg he.le (le_max_left ..),?_,
    fun d h1 h2 => scale_loss he s h2 (hsd d h1)⟩
  rw [Multiset.sum_map_add]
  have hconst (M : Multiset ℝ) : (M.map (fun _ => e)).sum = (M.card:ℝ)*e := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.card_cons,Nat.cast_add_one];ring
  rw [hconst]
  change (S.card:ℝ)*e+g s ≤ _
  have hh : (S.card:ℝ) ≤ 8*n := by exact_mod_cast hs
  unfold e
  nlinarith only [hg,mul_le_mul_of_nonneg_right hh hε.le]

private def radii (x : ℂ) (S : Multiset ℂ) := S.map (fun z => ‖x-z‖)

private theorem normProd (x : ℂ) (S : Multiset ℂ) :
    ‖(S.map (fun z => x-z)).prod‖ = (radii x S).prod := by
  induction S using Multiset.induction_on with
  | empty => simp [radii]
  | cons z S h =>
    simp only [radii,Multiset.map_cons,Multiset.prod_cons,norm_mul] at *
    rw [h]

private theorem compareProd (x y : ℂ) (S : Multiset ℂ) (L : ℝ → ℝ)
    (h : ∀ d ∈ radii x S, 0 ≤ d → max ‖y-x‖ d ≤ exp (L d) * |‖y-x‖-d|) :
    (radii x S).prod ≤ exp (((radii x S).map L).sum) * (radii y S).prod := by
  induction S using Multiset.induction_on with
  | empty => simp [radii]
  | cons z S ih =>
    have hl := h ‖x-z‖ (by simp [radii]) (norm_nonneg _)
    have hn := abs_norm_sub_norm_le (y-x) (z-x)
    rw [show y-x-(z-x) = y-z by ring,norm_sub_rev z x] at hn
    have he := (le_max_right _ _).trans (hl.trans (mul_le_mul_of_nonneg_left hn (exp_pos _).le))
    have hq := ih (fun d hd => h d (by simp only [radii,Multiset.map_cons,Multiset.mem_cons] at *;exact Or.inr hd))
    have hp : 0 ≤ (radii x S).prod := (normProd _ _).symm ▸ norm_nonneg _
    simpa only [radii,Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,exp_add,
      mul_assoc,mul_left_comm,mul_comm] using mul_le_mul he hq hp (by positivity)

private theorem chooseCircle {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, 0 < n → ∀ (A B : ℂ[X]) (x : ℂ) (p : ℕ → ℂ),
    A.natDegree ≤ 3*n → B.natDegree ≤ 3*n →
    ∃ u ∈ Icc a r, ∀ y ∈ sphere x u,
      ‖A.eval x‖ ≤ exp (n*ε)*‖A.eval y‖ ∧
      ‖B.eval x‖ ≤ exp (n*ε)*‖B.eval y‖ ∧
      ∀ i ∈ Finset.range n, a ≤ exp (n*ε)*‖y-p i‖ := by
  obtain ⟨a,ha,h⟩ := chooseRadius hε hr
  refine ⟨a,ha,fun n hn A B x p hA hB => ?_⟩
  let T := (Finset.range n).val.map p
  let S := radii x A.roots + radii x B.roots + radii x T
  have hc : S.card ≤ 8*n := by
    simp only [S,T,radii,Multiset.card_add,Multiset.card_map,IsAlgClosed.card_roots_eq_natDegree,
      Finset.card_val,Finset.card_range]
    omega
  obtain ⟨u,hu,L,hL,ht,hD⟩ := h n hn S hc
  refine ⟨u,hu,fun y hy => ?_⟩
  have hu' : ‖y-x‖ = u := by simpa [mem_sphere,dist_eq_norm] using hy
  have hdist (z : ℂ) (hz : ‖x-z‖ ∈ S) :
      u ≤ exp (L ‖x-z‖)*‖y-z‖ := by
    have h' := hD _ hz (norm_nonneg _)
    have hh := abs_norm_sub_norm_le (y-x) (z-x)
    rw [show y-x-(z-x) = y-z by ring,norm_sub_rev z x,hu'] at hh
    exact (le_max_left ..).trans (h'.trans (mul_le_mul_of_nonneg_left hh (exp_pos _).le))
  have hN (U : Multiset ℝ) : 0 ≤ (U.map L).sum := Multiset.sum_nonneg (by
    intro b hb;obtain ⟨c,_,rfl⟩ := Multiset.mem_map.mp hb;exact hL c)
  have hQ (Q : ℂ[X]) (hsub : ∀ d ∈ radii x Q.roots, d ∈ S)
      (hh : ((radii x Q.roots).map L).sum ≤ n*ε) : ‖Q.eval x‖ ≤ exp (n*ε)*‖Q.eval y‖ := by
    have eq (z : ℂ) : ‖Q.eval z‖ = ‖Q.leadingCoeff‖ * (radii z Q.roots).prod := by
      rw [(IsAlgClosed.splits Q).eval_eq_prod_roots z,norm_mul,normProd]
    rw [eq,eq,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hp : 0 ≤ (radii y Q.roots).prod := by rw [← normProd]; positivity
    apply (compareProd x y Q.roots L (fun d hd => hu' ▸ hD _ (hsub d hd))).trans
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hh) hp
  have he : ((radii x A.roots).map L).sum + ((radii x B.roots).map L).sum +
      ((radii x T).map L).sum ≤ n*ε := by simpa only [S,Multiset.map_add,Multiset.sum_add] using ht
  refine ⟨hQ A (fun d hd => by simp [S,hd]) (by linarith [hN (radii x B.roots), hN (radii x T)]),
    hQ B (fun d hd => by simp [S,hd]) (by linarith [hN (radii x A.roots),hN (radii x T)]),?_⟩
  intro i hi
  have hm : ‖x-p i‖ ∈ S := by
    apply Multiset.mem_add.mpr
    exact Or.inr (Multiset.mem_map.mpr ⟨p i,Multiset.mem_map.mpr ⟨i,hi,rfl⟩,rfl⟩)
  have hl : L ‖x-p i‖ ≤ (S.map L).sum := Multiset.single_le_sum (by
    intro b hb;obtain ⟨c,_,rfl⟩ := Multiset.mem_map.mp hb;exact hL c) _ (Multiset.mem_map.mpr ⟨_,hm,rfl⟩)
  exact hu.1.trans ((hdist _ hm).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hl.trans ht)) (norm_nonneg _)))

end ZeroEvolution
end

noncomputable section
open Polynomial MeasureTheory Set Filter Metric Real
open scoped Topology NNReal ENNReal ComplexConjugate
namespace ZeroEvolution

private def ld (P : ℂ[X]) (y : ℂ) := P.derivative.eval y / P.eval y

/- If logarithmic derivatives differ by at most one, the logarithm of the
modulus ratio changes by at most π on a circle of radius at most one. So we
can use a single holomorphic branch to estimate the minimum on the circle. -/
private theorem ratioSmall {A B : ℂ[X]} {x : ℂ} {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (h : ∀ y ∈ sphere x u, A.eval y ≠ 0 ∧ B.eval y ≠ 0 ∧ ‖ld A y - ld B y‖ ≤ 1)
    (h0 : ‖A.eval (circleMap x u 0)‖ ≤ ‖B.eval (circleMap x u 0)‖) :
    ∀ y ∈ sphere x u, ‖A.eval y‖ ≤ exp π * min ‖A.eval y‖ ‖B.eval y‖ := by
  let f (y : ℂ) := A.eval y / B.eval y
  let g (s : ℝ) := f (circleMap x u s)
  let l (s : ℝ) := log (‖g s‖^2)
  have hg (s : ℝ) : g s ≠ 0 ∧ DifferentiableAt ℝ l s ∧ ‖deriv l s‖ ≤ 2 := by
    let y := circleMap x u s
    have hy : y ∈ sphere x u := circleMap_mem_sphere _ hu.le _
    obtain ⟨ha,hb,hl⟩ := h _ hy
    have hne : g s ≠ 0 := div_ne_zero ha hb
    let d := (ld A y-ld B y)*g s
    have hD : HasDerivAt f d y := by
      have he : d = (A.derivative.eval y * B.eval y - A.eval y * B.derivative.eval y) / B.eval y ^ 2 := by
        change (A.derivative.eval y/A.eval y - B.derivative.eval y/B.eval y) *
          (A.eval y / B.eval y) = _
        field_simp
        <;> ring
      rw [he]
      exact (A.hasDerivAt y).div (B.hasDerivAt y) hb
    let b := d * (circleMap 0 u s * Complex.I)
    have h' : HasDerivAt g b s := hD.comp (h := circleMap x u) s (hasDerivAt_circleMap x u s)
    have hh := h'.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
    have hd : ‖b‖ ≤ ‖g s‖ := by
      simp only [b,d,norm_mul,norm_circleMap_zero,Complex.norm_I,mul_one,abs_of_pos hu]
      nlinarith only [mul_le_mul_of_nonneg_right hl (norm_nonneg (g s)),
        mul_le_mul_of_nonneg_left hu' (mul_nonneg (norm_nonneg (ld A y-ld B y)) (norm_nonneg (g s)))]
    refine ⟨hne,hh.differentiableAt,?_⟩
    unfold l
    rw [hh.deriv,norm_div,norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
      Real.norm_eq_abs (‖g s‖^2),abs_of_nonneg (sq_nonneg _),div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hne))]
    have hip := norm_inner_le_norm (𝕜 := ℝ) (g s) b
    nlinarith [mul_le_mul_of_nonneg_left hd (norm_nonneg (g s))]
  intro y hy
  let t := (y-x).arg
  have he : circleMap x u t = y := by
    have hu'' : ‖y-x‖ = u := by simpa [mem_sphere,dist_eq_norm] using hy
    rw [circleMap,← hu'',show t = _ from rfl, Complex.norm_mul_exp_arg_mul_I]
    abel
  have hl := Convex.norm_image_sub_le_of_norm_deriv_le (f := l)
    (fun v _ => (hg v).2.1) (fun v _ => (hg v).2.2) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ (0:ℝ)) (mem_univ t)
  rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hl
  have h0' : ‖g 0‖ ≤ 1 := by
    rw [show g 0 = A.eval (circleMap x u 0)/B.eval (circleMap x u 0) from rfl,norm_div]
    exact div_le_one_of_le₀ h0 (norm_nonneg _)
  have hlt : log ‖g t‖ ≤ π := by
    have hp : |t| ≤ π := Complex.abs_arg_le_pi _
    have hh := (le_abs_self _).trans hl
    unfold l at hh
    rw [log_pow,log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith [log_nonpos (norm_nonneg _) h0']
  have hle : ‖g t‖ ≤ exp π := by simpa [exp_log (norm_pos_iff.mpr (hg t).1)] using exp_le_exp.mpr hlt
  unfold g f at hle
  rw [he,norm_div] at hle
  rw [mul_min_of_nonneg _ _ (exp_pos _).le]
  exact le_min (le_mul_of_one_le_left (norm_nonneg _) (one_le_exp pi_pos.le))
    ((div_le_iff₀ (norm_pos_iff.mpr (h y hy).2.1)).mp hle)

private def weightRate (K : ℝ) (m : ℕ) (x : ℂ) := exp (K*‖x‖^2)/‖x‖^m

private def lowNorm (A B : ℂ[X]) (x : ℂ) := min ‖A.eval x‖ ‖B.eval x‖

/- Support K|y|² at x by an affine harmonic function. Its exponential
comes from a holomorphic multiplier, with a gain of exp(K u²) at the center
relative to the boundary. This exceeds the loss exp(π) in choosing a branch. -/
private theorem noMaxAux {A B : ℂ[X]} {x : ℂ} {u K : ℝ} {m : ℕ}
    (hu : 0 < u) (hx : u < ‖x‖) (hK : π < K*u^2)
    (hpos : 0 < lowNorm A B x)
    (hmax : ∀ y ∈ sphere x u, lowNorm A B y * weightRate K m y ≤ lowNorm A B x * weightRate K m x)
    (hsmall : ∀ y ∈ sphere x u, ‖A.eval y‖ ≤ exp π * lowNorm A B y) : False := by
  let E (y : ℂ) := Complex.exp (K * (2*conj x*y - ((‖x‖^2:ℝ):ℂ)))
  let F (y : ℂ) := A.eval y * E y / y^m
  have hE (y : ℂ) : ‖E y‖ = exp (K*(‖y‖^2 - ‖y-x‖^2)) := by
    unfold E
    rw [Complex.norm_exp]
    congr 1
    simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    <;> ring <;> simp
  have hF (y : ℂ) : ‖F y‖ = ‖A.eval y‖ * weightRate K m y * exp (-(K*‖y-x‖^2)) := by
    rw [show F y = _ from rfl,norm_div,norm_mul,hE,norm_pow,mul_sub,exp_sub,exp_neg,weightRate]
    ring
  have hne (y : ℂ) (hy : y ∈ closure (ball x u)) : y ≠ 0 := by
    rintro rfl
    rw [closure_ball _ hu.ne',mem_closedBall,dist_zero_left] at hy
    exact hx.not_ge hy
  have hdiff : DiffContOnCl ℂ F (ball x u) := by
    have hh : DifferentiableOn ℂ F (closure (ball x u)) := by
      intro y hy
      have h0 := hne y hy
      exact DifferentiableAt.differentiableWithinAt (by
        unfold F E
        exact ((A.differentiable y).mul (by fun_prop)).div (by fun_prop) (pow_ne_zero m h0))
    exact ⟨hh.mono subset_closure,hh.continuousOn⟩
  let H := lowNorm A B x * weightRate K m x
  have hh : ‖F x‖ ≤ exp (π - K*u^2)*H := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff _
      (subset_closure (mem_ball_self hu))
    intro y hy
    rw [frontier_ball _ hu.ne'] at hy
    have hnorm : ‖y-x‖ = u := by simpa [mem_sphere,dist_eq_norm] using hy
    rw [hF,hnorm,sub_eq_add_neg,exp_add]
    have hp : 0 ≤ weightRate K m y := by unfold weightRate; positivity
    calc _ ≤ exp π * lowNorm A B y * weightRate K m y * exp (-(K*u^2)) := by
              gcongr; exact hsmall y hy
         _ = exp π * exp (-(K*u^2)) * (lowNorm A B y * weightRate K m y) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (hmax _ hy) (by positivity)
  have hxp := hu.trans hx
  have hw : 0 < weightRate K m x := by unfold weightRate; positivity
  have hlt := mul_lt_of_lt_one_left (show 0 < H from mul_pos hpos hw)
    (exp_lt_one_iff.mpr (sub_neg.mpr hK))
  rw [hF,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,neg_zero,exp_zero,mul_one] at hh
  exact (hh.trans_lt hlt).not_ge (mul_le_mul_of_nonneg_right (min_le_left ..) hw.le)

private theorem noMax {A B : ℂ[X]} {x : ℂ} {u K : ℝ} {m : ℕ}
    (hu : 0 < u) (hu' : u ≤ 1) (hx : u < ‖x‖) (hK : π < K*u^2)
    (hpos : 0 < lowNorm A B x)
    (hmax : ∀ y ∈ sphere x u, lowNorm A B y * weightRate K m y ≤ lowNorm A B x * weightRate K m x)
    (h : ∀ y ∈ sphere x u, A.eval y ≠ 0 ∧ B.eval y ≠ 0 ∧ ‖ld A y-ld B y‖ ≤ 1) : False := by
  rcases le_total ‖A.eval (circleMap x u 0)‖ ‖B.eval (circleMap x u 0)‖ with h0|h0
  · exact noMaxAux hu hx hK hpos hmax (ratioSmall hu hu' h h0)
  have e : lowNorm B A = lowNorm A B := funext fun _ => min_comm ..
  apply noMaxAux (A := B) (B := A) (m := m) hu hx hK (e.symm ▸ hpos) (by rw [e];exact hmax)
  apply ratioSmall hu hu' _ h0
  intro y hy
  rw [norm_sub_rev]
  exact ⟨(h y hy).2.1,(h y hy).1,(h y hy).2.2⟩

end ZeroEvolution
end

noncomputable section
open Polynomial MeasureTheory Set Filter Metric Real
open scoped Topology
namespace ZeroEvolution

private def scaled (A B : ℂ[X]) (k : ℕ) (x : ℂ) := lowNorm A B x / ‖x‖^k

private theorem scaled_nonneg (A B : ℂ[X]) (k : ℕ) (x : ℂ) : 0 ≤ scaled A B k x := by
  unfold scaled lowNorm; positivity

private theorem weight_eq_scaled (A B : ℂ[X]) (K : ℝ) (k l : ℕ) (x : ℂ) :
    lowNorm A B x * weightRate K (k+l) x = scaled A B k x * exp (K*‖x‖^2) / ‖x‖^l := by
  unfold scaled weightRate
  rw [pow_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem circle_scaled {A B : ℂ[X]} {k : ℕ} {x y : ℂ} {E : ℝ}
    (he : 1 ≤ E) (hxy : ‖y‖^k ≤ E * ‖x‖^k) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖)
    (ha : ‖A.eval x‖ ≤ E * ‖A.eval y‖) (hb : ‖B.eval x‖ ≤ E * ‖B.eval y‖) :
    scaled A B k x ≤ E^2 * scaled A B k y := by
  have h : lowNorm A B x ≤ E * lowNorm A B y := by
    unfold lowNorm
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans he)]
    exact min_le_min ha hb
  unfold scaled
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h0 : 0 ≤ lowNorm A B x := by unfold lowNorm; positivity
  have h1 : 0 ≤ lowNorm A B y := by unfold lowNorm; positivity
  calc _ ≤ E * lowNorm A B y * (E * ‖x‖^k) := mul_le_mul h hxy (by positivity) (by positivity)
       _ = _ := by ring

/- Maximize the minimum with weight exp(K|y|²) / |y|^(k+l), where
l = floor(n δ). The extra inverse power controls the outer boundary while
costing little at the target z. A large interior maximum violates noMax. -/
private theorem annularTransfer {ρ ε H : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (z : ℂ) (hz : ρ ≤ ‖z‖) :
    ∃ R a : ℝ, 1 ≤ R ∧ 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (k : ℕ), k ≤ n → ∀ (M : ℝ), 0 < M →
      ∀ (A B : ℂ[X]) (p : ℕ → ℂ), A.natDegree ≤ 3*n → B.natDegree ≤ 3*n →
      (∀ x : ℂ, ρ ≤ ‖x‖ → ‖x‖ ≤ 2*ρ → scaled A B k x ≤ M*exp (n*ε)) →
      (∀ x : ℂ, R ≤ ‖x‖ → ‖x‖ ≤ 2*R → scaled A B k x ≤ M*exp (n*H)) →
      (∀ y : ℂ, ρ ≤ ‖y‖ → ‖y‖ ≤ 2*R → (∀ i ∈ Finset.range n, a ≤ exp (n*ε)*‖y-p i‖) →
        M * exp (n*ε)^20 ≤ scaled A B k y → ‖ld A y-ld B y‖ ≤ 1) →
      scaled A B k z ≤ M * exp (n*ε)^24 := by
  let δ := ε/(1+|log (‖z‖/ρ)|)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ * log (‖z‖/ρ) ≤ ε := by
    apply (mul_le_mul_of_nonneg_left (show log (‖z‖/ρ) ≤ 1+|log (‖z‖/ρ)| by
      linarith [le_abs_self (log (‖z‖/ρ))]) hδ.le).trans_eq
    exact div_mul_cancel₀ _ (by positivity)
  let R := max (max 1 ‖z‖) (ρ * exp (H/(δ/2)))
  have hR : 1 ≤ R := (le_max_left ..).trans (le_max_left ..)
  have hzR : ‖z‖ ≤ R := (le_max_right ..).trans (le_max_left ..)
  have hρR := hz.trans hzR
  have hR0 := zero_lt_one.trans_le hR
  have hR' : H ≤ δ/2 * log (R/ρ) := by
    rw [← div_le_iff₀' (by positivity),← exp_le_exp,exp_log (by positivity),le_div_iff₀' hρ]
    exact le_max_right ..
  let r := min (min 1 (ρ/2)) ((exp ε-1)*ρ)
  have h1 : 1 < exp ε := Real.one_lt_exp_iff.mpr hε
  have hr : 0 < r := by unfold r; have := sub_pos.mpr h1; positivity
  have hrρ : r ≤ ρ/2 := (min_le_left ..).trans (min_le_right ..)
  have hr1 : r ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have href : r ≤ (exp ε-1)*ρ := min_le_right ..
  obtain ⟨a,ha,good⟩ := chooseCircle hε hr
  let K := (π+1)/a^2
  have hK : 0 < K := by unfold K; positivity
  have hKa : π < K*a^2 := by
    unfold K; rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  refine ⟨R,a,hR,ha,?_⟩
  have dn : Tendsto (fun n : ℕ => (n:ℝ)*δ) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hδ
  have en : Tendsto (fun n : ℕ => (n:ℝ)*ε) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hε
  filter_upwards [eventually_gt_atTop 0,dn.eventually_ge_atTop 2,en.eventually_ge_atTop (K*(2*R)^2)]
    with n hn hnδ hnK
  intro k hk M hM A B p hA hB hinner houter hder
  let E := exp (n*ε)
  have he : 1 ≤ E := one_le_exp (by positivity)
  have he0 := zero_lt_one.trans_le he
  let l := ⌊(n:ℝ)*δ⌋₊
  have hl₁ : (n:ℝ)*(δ/2) ≤ l := by
    have h := Nat.lt_floor_add_one ((n:ℝ)*δ)
    dsimp [l];linarith
  have hl₂ : (l:ℝ) ≤ n*δ := Nat.floor_le (by positivity)
  have hratio : (‖z‖/ρ)^l ≤ E := by
    have hp := hρ.trans_le hz
    rw [← exp_log (by positivity : 0 < ‖z‖/ρ),← exp_nat_mul]
    apply exp_le_exp.mpr
    have h0 := log_nonneg ((one_le_div hρ).mpr hz)
    nlinarith only [mul_le_mul_of_nonneg_right hl₂ h0,mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg n)]
  have hlarge : exp (n*H) ≤ (R/ρ)^l := by
    rw [← exp_log (by positivity : 0 < R/ρ),← exp_nat_mul,exp_le_exp]
    have h0 := log_nonneg ((one_le_div hρ).mpr hρR)
    nlinarith only [mul_le_mul_of_nonneg_right hl₁ h0,mul_le_mul_of_nonneg_left hR' (Nat.cast_nonneg n)]
  let S := {x : ℂ | ρ ≤ ‖x‖} ∩ closedBall (0:ℂ) (2*R)
  let F (x : ℂ) := lowNorm A B x * weightRate K (k+l) x
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hcont : ContinuousOn F S := by
    intro x hx
    have hxp := hρ.trans_le (show ρ ≤ ‖x‖ from hx.1)
    apply ContinuousAt.continuousWithinAt
    exact ((A.continuous.norm.continuousAt.min B.continuous.norm.continuousAt).mul
      (ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero (k+l) hxp.ne')))
  have hzS : z ∈ S := ⟨hz,mem_closedBall_zero_iff.mpr (by linarith)⟩
  obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn ⟨z,hzS⟩ hcont
  have hxl : ρ ≤ ‖x‖ := hx.1
  have hxu : ‖x‖ ≤ 2*R := mem_closedBall_zero_iff.mp hx.2
  have hxp := hρ.trans_le hxl
  have hzp := hρ.trans_le hz
  have hxK : exp (K*‖x‖^2) ≤ E := exp_le_exp.mpr (le_trans (by gcongr) hnK)
  have hzK : 1 ≤ exp (K*‖z‖^2) := one_le_exp (by positivity)
  have hh := isMaxOn_iff.mp hmax z hzS
  unfold F at hh
  rw [weight_eq_scaled,weight_eq_scaled,div_le_div_iff₀ (by positivity) (by positivity)] at hh
  have hcmp : scaled A B k z ≤ scaled A B k x * E * (‖z‖/‖x‖)^l := by
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hx' := scaled_nonneg A B k x
    have hz' := scaled_nonneg A B k z
    apply (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hz' hzK) (by positivity : 0 ≤ ‖x‖^l)).trans
    apply hh.trans
    gcongr
  have hzrx : (‖z‖/‖x‖)^l ≤ E := le_trans (by gcongr) hratio
  have hcmp' : scaled A B k z ≤ scaled A B k x * E^2 := by
    have hh' := scaled_nonneg A B k x
    rw [sq,← mul_assoc]
    exact hcmp.trans (mul_le_mul_of_nonneg_left hzrx (by positivity))
  by_contra! hnz
  change M*E^24 < scaled A B k z at hnz
  have hxbig : M*E^22 < scaled A B k x := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ E^2)
    rw [mul_assoc, ← pow_add]
    exact hnz.trans_le hcmp'
  have hx₂ : 2*ρ < ‖x‖ := by
    by_contra! hh'
    apply hxbig.not_ge
    exact (hinner _ hxl hh').trans (mul_le_mul_of_nonneg_left (le_self_pow₀ he (by decide)) hM.le)
  have hxR : ‖x‖ < R := by
    by_contra! hh'
    have hb : (R/ρ)^l*(‖z‖/‖x‖)^l ≤ E := by
      rw [← mul_pow]
      apply le_trans _ hratio
      gcongr
      rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hh' (mul_nonneg (norm_nonneg z) hρ.le)]
    apply hnz.not_ge
    calc _ ≤ (M*(R/ρ)^l)*E*(‖z‖/‖x‖)^l := hcmp.trans (by
              gcongr; exact (houter x hh' hxu).trans (mul_le_mul_of_nonneg_left hlarge hM.le))
         _ = M*E*((R/ρ)^l*(‖z‖/‖x‖)^l) := by ring
         _ ≤ M*E*E := by gcongr
         _ ≤ M*E^24 := by rw [mul_assoc,← sq]; gcongr; norm_num
  obtain ⟨u,hu,hcircle⟩ := good n hn A B x p hA hB
  have hu0 := ha.trans_le hu.1
  have hball (y : ℂ) (hy : y ∈ sphere x u) : y ∈ S := by
    have hxy := abs_norm_sub_norm_le y x
    rw [show ‖y-x‖ = u by simpa [mem_sphere,dist_eq_norm] using hy] at hxy
    obtain ⟨h₂,h₃⟩ := abs_le.mp hxy
    exact ⟨by change ρ ≤ ‖y‖; linarith [hu.2],mem_closedBall_zero_iff.mpr (by linarith [hu.2])⟩
  have hp : 0 < lowNorm A B x := by have h0 : 0 < scaled A B k x := lt_trans (by positivity) hxbig; simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < ‖x‖^k)).mp h0
  apply noMax (m := k+l) hu0 (hu.2.trans hr1) (by linarith [hu.2])
    (hKa.trans_le (by gcongr;exact hu.1)) hp (fun y hy => isMaxOn_iff.mp hmax y (hball y hy))
  intro y hy
  obtain ⟨hya,hyb,hyp⟩ := hcircle y hy
  have hyl : ρ ≤ ‖y‖ := (hball y hy).1
  have hyu : ‖y‖ ≤ 2*R := mem_closedBall_zero_iff.mp (hball y hy).2
  have hxy : ‖y‖^k ≤ E * ‖x‖^k := by
    have hd := abs_norm_sub_norm_le y x
    rw [show ‖y-x‖ = u by simpa [mem_sphere,dist_eq_norm] using hy] at hd
    have hrel : ‖y‖ ≤ exp ε*‖x‖ := by
      nlinarith only [(le_abs_self _).trans hd,hu.2,href,mul_le_mul_of_nonneg_left hxl (sub_nonneg.mpr h1.le)]
    apply (pow_le_pow_left₀ (norm_nonneg _) hrel k).trans
    unfold E; rw [mul_pow,exp_nat_mul]
    gcongr; exact h1.le
  have hybig : M*E^20 ≤ scaled A B k y := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < E^2)
    rw [show E^2*(M*E^20) = M*E^22 by ring]
    exact hxbig.le.trans (circle_scaled he hxy hxp (hρ.trans_le hyl) hya hyb)
  have hyy : 0 < lowNorm A B y := by have h0 : 0 < scaled A B k y := lt_of_lt_of_le (by positivity) hybig; simpa only [zero_mul] using (lt_div_iff₀ (by exact pow_pos (hρ.trans_le hyl) k : 0 < ‖y‖^k)).mp h0
  exact ⟨norm_pos_iff.mp (lt_min_iff.mp hyy).1,norm_pos_iff.mp (lt_min_iff.mp hyy).2,
    hder y hyl hyu hyp hybig⟩

end ZeroEvolution
end

noncomputable section
open Polynomial MeasureTheory Filter Metric Real Finset
open scoped Topology Classical
namespace ZeroEvolution

/- Write P(w+y) = A(y) + H(y), with H(y) = y^k B(y). The exceptional
locations are those where a residue B(z_i-w) exceeds the leave-one-out
bound. Clear one factor per distinct location. Sums retain multiplicity. -/
private def sample (n : ℕ) (z : ℕ → ℂ) : ℂ[X] := ∏ i ∈ range n, (X - C (z i))

private theorem sample_ne (n : ℕ) (z : ℕ → ℂ) : sample n z ≠ 0 := (monic_prod_X_sub_C z _).ne_zero

private theorem sample_deg (n : ℕ) (z : ℕ → ℂ) : (sample n z).natDegree = n := by
  unfold sample
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp [-map_sub]

private theorem sample_tay (n : ℕ) (z : ℕ → ℂ) (w : ℂ) :
    taylor w (sample n z) = ∏ i ∈ range n, (X + C (w-z i)) := by
  simp only [sample,taylor_apply,Polynomial.prod_comp,sub_comp,X_comp,C_comp,map_sub,add_sub_assoc]

private def exceptSet (n : ℕ) (z : ℕ → ℂ) (w : ℂ) (B : ℂ[X]) : Finset ℂ :=
  ((range n).filter (fun i => (1+(n+1:ℝ)*‖z i-w‖)*‖B.coeff 0‖ < ‖B.eval (z i-w)‖)).image z

private def poleDen (w : ℂ) (s : Finset ℂ) : ℂ[X] := ∏ a ∈ s, (X - C (a-w))

private theorem den_deg (w : ℂ) (s : Finset ℂ) : (poleDen w s).natDegree = s.card := by
  unfold poleDen
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp [-map_sub]

private theorem den_ne (w : ℂ) (s : Finset ℂ) : poleDen w s ≠ 0 :=
  (monic_prod_X_sub_C (fun a => a-w) s).ne_zero

private def poleNum (n : ℕ) (z : ℕ → ℂ) (w : ℂ) (s : Finset ℂ) (B : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range n, if z i ∈ s then C (B.eval (z i-w)) * poleDen w (s.erase (z i)) else 0

private theorem num_deg (n : ℕ) (z : ℕ → ℂ) (w : ℂ) (s : Finset ℂ) (B : ℂ[X]) :
    (poleNum n z w s B).natDegree ≤ s.card := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  split
  · exact (natDegree_C_mul_le _ _).trans ((den_deg _ _).le.trans (card_le_card (erase_subset _ _)))
  · simp

private def remTerm (n k : ℕ) (z : ℕ → ℂ) (w : ℂ) (s : Finset ℂ) (B : ℂ[X]) (y : ℂ) : ℂ :=
  (∑ i ∈ range n, if z i ∈ s then 0 else B.eval (z i-w)/(y-(z i-w))) - k*B.coeff 0/y

private def fullTerm (n k : ℕ) (z : ℕ → ℂ) (w : ℂ) (B : ℂ[X]) (y : ℂ) : ℂ :=
  (∑ i ∈ range n, B.eval (z i-w)/(y-(z i-w))) - k*B.coeff 0/y

private def poleSum (n : ℕ) (z : ℕ → ℂ) (w y : ℂ) : ℂ :=
  ∑ i ∈ range n, (1:ℂ)/(y-(z i-w))

private theorem clearPoles (n k : ℕ) (z : ℕ → ℂ) (w : ℂ) (s : Finset ℂ) (B : ℂ[X]) (y : ℂ)
    (hy : ∀ i ∈ range n, y ≠ z i-w) :
    (poleDen w s).eval y * fullTerm n k z w B y =
      (poleNum n z w s B).eval y + (poleDen w s).eval y * remTerm n k z w s B y := by
  unfold fullTerm remTerm poleNum
  rw [mul_sub,mul_sub,← add_sub_assoc,eval_finsetSum,mul_sum,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  by_cases h : z i ∈ s
  · have hd : poleDen w s = (X-C (z i-w))*poleDen w (s.erase (z i)) :=
      (mul_prod_erase _ _ h).symm
    rw [if_pos h,if_pos h,mul_zero,add_zero,eval_mul,eval_C,hd,eval_mul,eval_sub,eval_X,eval_C]
    have hn := sub_ne_zero.mpr (hy i hi)
    field_simp
  · simp [h]

private theorem full_eq (n k : ℕ) (z : ℕ → ℂ) (w : ℂ) {y : ℂ}
    (hy : y ≠ 0) (hz : ∀ i ∈ range n, y ≠ z i-w) :
    let B := taylorTail (sample n z) w k
    fullTerm n k z w B y = B.eval y*poleSum n z w y - B.derivative.eval y - k*B.eval y/y := by
  intro B
  have he : B.derivative.eval y + k*((B.eval y-B.coeff 0)/y) =
      ∑ i ∈ range n, (B.eval y-B.eval (z i-w))/(y-(z i-w)) := by
    unfold B taylorTail
    rw [sample_tay]
    -- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/proofs/arxiv-2010.14320.R1.H4.R1.H2.lean (via LTS Wiki)
    exact contrib_R1_H4_R1_H2 n k w z y hy hz
  simp only [sub_div,sum_sub_distrib] at he
  unfold fullTerm poleSum
  simp only [mul_sum,← mul_div_assoc,mul_one]
  linear_combination he

private theorem sample_diff (n : ℕ) (z : ℕ → ℂ) (w : ℂ) {y : ℂ}
    (hz : ∀ i ∈ range n, y ≠ z i-w) :
    let T := taylor w (sample n z)
    T.derivative.eval y = T.eval y * poleSum n z w y := by
  rw [sample_tay]
  dsimp only [poleSum]
  rw [derivative_prod_finset,eval_finsetSum,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mul_prod_erase _ _ hi]
  simp only [map_add,derivative_X,derivative_C,add_zero,eval_one,one_mul,mul_one,eval_mul,eval_add,eval_X,eval_C]
  have h := sub_ne_zero.mpr (hz i hi)
  rw [show y+(w-z i) = y-(z i-w) by ring]
  field_simp

private theorem high_diff (B : ℂ[X]) (k : ℕ) {y : ℂ} (hy : y ≠ 0) :
    (X^k*B).derivative.eval y = y^k * (B.derivative.eval y + k*B.eval y/y) := by
  rw [derivative_mul,derivative_X_pow]
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
  cases k with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one,pow_succ]; field_simp; ring

private theorem diffAlgebra (A H D : ℂ[X]) (y S W : ℂ)
    (ha : A.derivative.eval y = A.eval y*S+W) (hh : H.derivative.eval y = H.eval y*S-W)
    (hA : (A*D).eval y ≠ 0) (hH : (H*D).eval y ≠ 0) :
    ld (A*D) y - ld (H*D) y = D.eval y * W / (A*D).eval y + D.eval y * W / (H*D).eval y := by
  rw [eval_mul] at hA hH
  obtain ⟨a,d⟩ := mul_ne_zero_iff.mp hA
  have b := (mul_ne_zero_iff.mp hH).1
  simp only [ld,derivative_mul,eval_add,eval_mul,ha,hh]
  field_simp
  <;> ring

/- For S = P′(w+y)/P(w+y) and W = fullTerm, the tail equation gives
A′ = A S + y^k W and H′ = H S - y^k W. Subtract the logarithmic derivatives
after multiplying both branches by the same denominator D. -/
private theorem diff_eq (n k : ℕ) (z : ℕ → ℂ) (w : ℂ) (D : ℂ[X]) {y : ℂ}
    (hy : y ≠ 0) (hz : ∀ i ∈ range n, y ≠ z i-w) :
    let A := taylorLow (sample n z) w k
    let B := taylorTail (sample n z) w k
    let H := X^k*B
    (A*D).eval y ≠ 0 → (H*D).eval y ≠ 0 →
    ld (A*D) y - ld (H*D) y =
    D.eval y * (y^k*fullTerm n k z w B y) / (A*D).eval y +
    D.eval y * (y^k*fullTerm n k z w B y) / (H*D).eval y := by
  intro A B H hA hH
  apply diffAlgebra A H D y (poleSum n z w y) _ _ _ hA hH
  · change (taylor w (sample n z)-X^k*B).derivative.eval y =
      (taylor w (sample n z)-X^k*B).eval y * _ + _
    rw [map_sub,eval_sub,sample_diff n z w hz,high_diff B k hy,eval_sub,eval_mul,eval_pow,eval_X,
      full_eq n k z w hy hz]
    unfold B
    ring
  · unfold H
    rw [high_diff B k hy,eval_mul,eval_pow,eval_X,full_eq n k z w hy hz]
    unfold B
    ring

end ZeroEvolution
end

noncomputable section
open Polynomial MeasureTheory Filter Metric Real Finset
open scoped Topology Classical
namespace ZeroEvolution

private theorem exp_large {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, max C ((n:ℝ)+1) ≤ exp (n*ε) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hε
  filter_upwards [eventually_gt_atTop 0, (Real.tendsto_exp_atTop.comp h).eventually_ge_atTop C,
    ((Real.tendsto_exp_div_pow_atTop 1).comp h).eventually_ge_atTop (2/ε)] with n hn hc hb
  refine max_le hc ?_
  change 2/ε ≤ exp (n*ε)/(n*ε)^1 at hb
  rw [pow_one,le_div_iff₀ (by positivity),mul_comm (n:ℝ),← mul_assoc,div_mul_cancel₀ _ hε.ne'] at hb
  rw [mul_comm ε] at hb
  exact le_trans (by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]) hb

private theorem gap_ne {n : ℕ} {z : ℕ → ℂ} {w y : ℂ} {E : ℝ}
    (h : ∀ i ∈ range n, 1 ≤ E^2*‖y-(z i-w)‖) :
    ∀ i ∈ range n, y ≠ z i-w := by
  intro i hi he
  have hu := h i hi
  norm_num [he] at hu

private theorem good_arith {u E : ℝ} (he : 4 ≤ E) (hu : 1 ≤ E^2*u) (hu0 : 0 ≤ u) :
    1 + E*(E+u) ≤ E^6*u := by
  have h1 : 1 ≤ E := by linarith
  have h2 : 1 ≤ E^2 := one_le_pow₀ h1
  have h4 : E ≤ E^4 := le_self_pow₀ h1 (by decide)
  calc _ ≤ 2*E^2*(E^2*u)+E^4*u := by
          nlinarith only [h2,mul_le_mul_of_nonneg_left hu (sq_nonneg E),mul_le_mul_of_nonneg_right h4 hu0]
       _ = 3*E^4*u := by ring
       _ ≤ E^2*E^4*u := by have := le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0); gcongr; linarith
       _ = _ := by ring

private theorem sum_bound {f : ℕ → ℂ} {n : ℕ} {M E : ℝ} (hn : (n:ℝ) ≤ E)
    (hm : 0 ≤ M) (h : ∀ i ∈ range n, ‖f i‖ ≤ M) :
    ‖∑ i ∈ range n, f i‖ ≤ E*M := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum h).trans
  simpa using mul_le_mul_of_nonneg_right hn hm

private theorem rem_bound {n k : ℕ} {z : ℕ → ℂ} {w y : ℂ} {B : ℂ[X]} {M E : ℝ}
    (hk : k ≤ n) (hn : (n:ℝ)+1 ≤ E) (he : 4 ≤ E) (hm : 0 < M)
    (hy : 1 ≤ E*‖y‖) (hy' : ‖y‖ ≤ E) (hz : ∀ i ∈ range n, 1 ≤ E^2*‖y-(z i-w)‖)
    (hb : ‖B.coeff 0‖ ≤ M) :
    ‖remTerm n k z w (exceptSet n z w B) B y‖ ≤ M*E^8 := by
  have h1 : 1 ≤ E := by linarith
  have he0 : 0 < E := by linarith
  have hn' : (n:ℝ) ≤ E := by linarith
  have hk' := (Nat.cast_le (α := ℝ) |>.mpr hk).trans hn'
  have hy0 : 0 < ‖y‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hy) he0.le
  have hd : ‖(k:ℂ)*B.coeff 0/y‖ ≤ M*E^2 := by
    rw [norm_div,norm_mul,Complex.norm_natCast,div_le_iff₀ hy0]
    calc _ ≤ E*M*1 := by rw [mul_one]; gcongr
         _ ≤ E*M*(E*‖y‖) := by gcongr
         _ = _ := by ring
  unfold remTerm
  apply (norm_sub_le _ _).trans
  have hd' : M*E^2 ≤ M*E^7 := by gcongr; norm_num
  calc _ ≤ E*(M*E^6)+M*E^7 := by
          refine add_le_add (sum_bound hn' (by positivity) ?_) (hd.trans hd')
          intro i hi
          split
          · rw [norm_zero]; positivity
          next h =>
            have hi' : ‖B.eval (z i-w)‖ ≤ (1+(n+1:ℝ)*‖z i-w‖)*‖B.coeff 0‖ := by
              exact le_of_not_gt fun h' => h (mem_image_of_mem z (mem_filter.mpr ⟨hi,h'⟩))
            have hu := norm_pos_iff.mpr (sub_ne_zero.mpr (gap_ne hz i hi))
            have hv : ‖z i-w‖ ≤ E + ‖y-(z i-w)‖ := by
              calc _ = ‖y-(y-(z i-w))‖ := by rw [sub_sub_cancel]
                   _ ≤ _ := (norm_sub_le _ _).trans (by gcongr)
            rw [norm_div,div_le_iff₀ hu]
            apply hi'.trans
            calc _ ≤ (1+E*(E+‖y-(z i-w)‖))*M := by gcongr
                 _ ≤ (E^6*‖y-(z i-w)‖)*M := by gcongr; exact good_arith he (hz i hi) hu.le
                 _ = _ := by ring
       _ = M*E^7*2 := by ring
       _ ≤ M*E^7*E := by gcongr; linarith
       _ = _ := by ring

private theorem full_bound {n k : ℕ} {z : ℕ → ℂ} {w y : ℂ} {M E : ℝ}
    (hk : k ≤ n) (hn : (n:ℝ)+1 ≤ E) (he : 4 ≤ E) (hm : 0 < M)
    (hy : 1 ≤ E*‖y‖) (hz : ∀ i ∈ range n, 1 ≤ E^2*‖y-(z i-w)‖)
    (hb : ‖(taylorTail (sample n z) w k).eval y‖ ≤ M)
    (hd : ‖(taylorTail (sample n z) w k).derivative.eval y‖ ≤ M*E) :
    ‖fullTerm n k z w (taylorTail (sample n z) w k) y‖ ≤ M*E^8 := by
  have h1 : 1 ≤ E := by linarith
  have he0 : 0 < E := by linarith
  have hn' : (n:ℝ) ≤ E := by linarith
  have hk' := (Nat.cast_le (α := ℝ) |>.mpr hk).trans hn'
  have hy0 : 0 < ‖y‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hy) he0.le
  let B := taylorTail (sample n z) w k
  have hu : ‖(k:ℂ)*B.eval y/y‖ ≤ M*E^2 := by
    rw [norm_div,norm_mul,Complex.norm_natCast,div_le_iff₀ hy0]
    calc _ ≤ E*M*1 := by rw [mul_one]; exact mul_le_mul hk' hb (norm_nonneg _) he0.le
         _ ≤ E*M*(E*‖y‖) := by gcongr
         _ = _ := by ring
  have hs : ‖poleSum n z w y‖ ≤ E*E^2 := by
    refine sum_bound hn' (sq_nonneg E) ?_
    intro i hi
    rw [norm_div,norm_one,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (gap_ne hz i hi)))]
    exact hz i hi
  rw [full_eq n k z w (norm_pos_iff.mp hy0) (gap_ne hz)]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) hu).trans
  rw [norm_mul]
  apply (add_le_add_left (add_le_add (mul_le_mul hb hs (norm_nonneg _) hm.le) hd) _).trans
  calc _ ≤ M*E^7 + M*E^7 + M*E^7 := by
          rw [← pow_succ' E 2]
          gcongr <;> first | exact le_self_pow₀ h1 (by decide) | norm_num
       _ = M*E^7*3 := by ring
       _ ≤ M*E^7*E := by gcongr; linarith
       _ = _ := by ring

end ZeroEvolution
end

noncomputable section
open Polynomial MeasureTheory Filter Metric Real Finset
open scoped Topology Classical
namespace ZeroEvolution

private theorem tiny_deg {d m : ℕ → ℕ} {ε : ℝ} (hd : Tendsto d atTop atTop)
    (hm : Tendsto (fun i => (m i : ℝ) / d i) atTop (𝓝 0)) (hε : 0 < ε)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ i in atTop, C^(m i) ≤ exp (d i*ε) := by
  have h := hm.mul_const (log C)
  rw [zero_mul] at h
  filter_upwards [h.eventually_lt_const hε,hd.eventually_gt_atTop 0] with i hi hdi
  change (m i:ℝ) / d i * log C < ε at hi
  rw [div_mul_eq_mul_div,div_lt_iff₀' (by positivity)] at hi
  rw [← exp_log hC,← exp_nat_mul,exp_le_exp]
  exact hi.le

private theorem den_est {D : ℂ[X]} (hd : D ≠ 0) {R E : ℝ} (hR : 1 ≤ R)
    (hg : (4*R)^D.natDegree ≤ E) {y : ℂ} (hy : ‖y‖ ≤ 2*R) :
    ‖D.eval y‖ ≤ radialMahler D 1 * E := by
  have hm := radialMahler_pos hd zero_lt_one
  have h : ∀ x ∈ closedBall (0:ℂ) 1, ‖D.eval x‖ ≤ 2^D.natDegree * radialMahler D 1 :=
    fun x hx => eval_le_radialMahler D zero_lt_one (mem_closedBall_zero_iff.mp hx)
  apply (disk_polynomial_growth D _ zero_lt_one h y).trans
  rw [sub_zero,div_one,mul_comm (2^_),mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hm.le
  exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith [max_le (show 1 ≤ 2*R by linarith) hy]) _) hg

private theorem extend_small (N : ℂ[X]) {R u a M E : ℝ} (hR : 1 ≤ R) (ha : 0 < a)
    (hu : a ≤ u) (hm : 0 ≤ M) (h : ∀ y ∈ sphere (0:ℂ) u, ‖N.eval y‖ ≤ M)
    (hg : (max 1 (2*R/a))^N.natDegree ≤ E) {y : ℂ} (hy : ‖y‖ ≤ 2*R) :
    ‖N.eval y‖ ≤ M*E := by
  have hu0 := ha.trans_le hu
  have hn : ∀ x ∈ closedBall (0:ℂ) u, ‖N.eval x‖ ≤ M := by
    intro x hx
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0:ℂ) u)
      isBounded_ball N.differentiable.diffContOnCl
    · rw [frontier_ball _ hu0.ne']; exact h
    · rwa [closure_ball _ hu0.ne']
  apply (disk_polynomial_growth N _ hu0 hn y).trans
  rw [sub_zero]
  apply mul_le_mul_of_nonneg_left _ hm
  exact le_trans (by gcongr) hg

private theorem gap_of {a E v : ℝ} (he : 0 ≤ E) (ha : 1 ≤ E*a) (h : a ≤ E*v) :
    1 ≤ E^2*v := by
  rw [sq,mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left h he)

private theorem local_deriv {B : ℂ[X]} {r E M : ℝ} (hr : 0 < r) (he : 1 ≤ E*r)
    (hm : 0 < M) (h : ∀ y : ℂ, ‖y‖ ≤ 2*r → ‖B.eval y‖ ≤ M) {x : ℂ} (hx : ‖x‖ ≤ r) :
    ‖B.derivative.eval x‖ ≤ M*E := by
  rw [← (B.hasDerivAt x).deriv]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := M) hr B.differentiable.diffContOnCl ?_).trans
    ((div_le_iff₀ hr).mpr ?_)
  · intro y hy
    apply h
    have hv := norm_le_norm_sub_add y x
    rw [show ‖y-x‖ = r by simpa [mem_sphere,dist_eq_norm] using hy] at hv
    linarith
  · rw [mul_assoc]
    exact le_mul_of_one_le_right hm.le he

private theorem num_est {n k : ℕ} {z : ℕ → ℂ} {w y : ℂ} {M E : ℝ}
    (hk : k ≤ n) (hn : (n:ℝ)+1 ≤ E) (he : 4 ≤ E) (hm : 0 < M)
    (hy : 1 ≤ E*‖y‖) (hy' : ‖y‖ ≤ E) (hz : ∀ i ∈ range n, 1 ≤ E^2*‖y-(z i-w)‖) :
    let B := taylorTail (sample n z) w k
    let s := exceptSet n z w B
    let D := poleDen w s
    ‖B.coeff 0‖ ≤ M → ‖B.eval y‖ ≤ M → ‖B.derivative.eval y‖ ≤ M*E →
    ‖D.eval y‖ ≤ radialMahler D 1 * E →
    ‖(poleNum n z w s B).eval y‖ ≤ M * radialMahler D 1 * E^10 := by
  intro B s D hb hby hbd hd
  have he0 : 0 < E := by linarith
  have hm' := radialMahler_pos (den_ne w s) zero_lt_one
  have hc := clearPoles n k z w s B y (gap_ne hz)
  rw [eq_sub_iff_add_eq.mpr hc.symm]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul]
  have hu := full_bound hk hn he hm hy hz hby hbd
  have hv := rem_bound hk hn he hm hy hy' hz hb
  apply (add_le_add (mul_le_mul hd hu (norm_nonneg _) (norm_nonneg _ |>.trans hd))
    (mul_le_mul hd hv (norm_nonneg _) (norm_nonneg _ |>.trans hd))).trans
  calc _ = M*radialMahler D 1*E^9*2 := by ring
       _ ≤ M*radialMahler D 1*E^9*E := by unfold D; gcongr; linarith
       _ = _ := by ring

private theorem diff_small {n k : ℕ} {z : ℕ → ℂ} {w y : ℂ} {M E : ℝ}
    (hk : k ≤ n) (hn : (n:ℝ)+1 ≤ E) (he : 4 ≤ E) (hm : 0 < M)
    (hy : 1 ≤ E*‖y‖) (hy' : ‖y‖ ≤ E) (hz : ∀ i ∈ range n, 1 ≤ E^2*‖y-(z i-w)‖) :
    let A := taylorLow (sample n z) w k
    let B := taylorTail (sample n z) w k
    let H := X^k*B
    let s := exceptSet n z w B
    let D := poleDen w s
    ‖B.coeff 0‖ ≤ M → ‖D.eval y‖ ≤ radialMahler D 1 * E →
    ‖(poleNum n z w s B).eval y‖ ≤ M * radialMahler D 1 * E^11 →
    M * radialMahler D 1 * E^20 ≤ scaled (A*D) (H*D) k y →
    ‖ld (A*D) y - ld (H*D) y‖ ≤ 1 := by
  intro A B H s D hb hd hnum hsc
  have he0 : 0 < E := by linarith
  have he1 : 1 ≤ E := by linarith
  have hm' : 0 < radialMahler D 1 := radialMahler_pos (den_ne w s) zero_lt_one
  have hy0 := pos_of_mul_pos_right (zero_lt_one.trans_le hy) he0.le
  let T := M * radialMahler D 1
  have ht : 0 < T := by unfold T; positivity
  have hF : ‖D.eval y * fullTerm n k z w B y‖ ≤ T*E^12 := by
    rw [show D = poleDen w s from rfl,clearPoles _ _ _ _ _ _ _ (gap_ne hz)]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    apply (add_le_add hnum (mul_le_mul hd (rem_bound hk hn he hm hy hy' hz hb)
      (norm_nonneg _) (norm_nonneg _ |>.trans hd))).trans
    calc _ = T*E^11 + T*E^9 := by unfold T; ring
         _ ≤ T*E^11 + T*E^11 := by gcongr; norm_num
         _ = T*E^11*2 := by ring
         _ ≤ T*E^11*E := by gcongr; linarith
         _ = _ := by ring
  change T*E^20 ≤ lowNorm (A*D) (H*D) y / ‖y‖^k at hsc
  rw [le_div_iff₀ (by positivity),lowNorm,le_min_iff] at hsc
  have hpos : 0 < T*E^20*‖y‖^k := by positivity
  have h1 := norm_pos_iff.mp (hpos.trans_le hsc.1)
  have h2 := norm_pos_iff.mp (hpos.trans_le hsc.2)
  rw [diff_eq n k z w D (norm_pos_iff.mp hy0) (gap_ne hz) h1 h2]
  apply (norm_add_le _ _).trans
  have hsmall (v : ℂ) (hv : T*E^20*‖y‖^k ≤ ‖v‖) :
      ‖D.eval y*(y^k*fullTerm n k z w B y)/v‖ ≤ 1/2 := by
    rw [norm_div,mul_left_comm,norm_mul,norm_pow,div_le_div_iff₀ (hpos.trans_le hv) (by norm_num),one_mul]
    apply le_trans _ hv
    calc _ ≤ ‖y‖^k * (T*E^12)*E := by gcongr; linarith
         _ = T*E^13*‖y‖^k := by ring
         _ ≤ _ := by gcongr; norm_num
  exact (add_le_add (hsmall _ hsc.1) (hsmall _ hsc.2)).trans (by norm_num)

end ZeroEvolution
end

noncomputable section
open Polynomial MeasureTheory Filter Metric Real Finset
open scoped Topology Classical
namespace ZeroEvolution

private def outerRate (w : ℂ) : ℝ := log 4 + log 2 + log (1+‖w‖) + log 2

private theorem outer_bound (n k : ℕ) (hn : 0 < n) (z : ℕ → ℂ) (w : ℂ) {x : ℂ} (hx : 1 ≤ ‖x‖) :
    ‖(taylorLow (sample n z) w k).eval x‖ ≤
      radialMahler (sample n z) 1 * exp (n*outerRate w) * ‖x‖^k := by
  let P := sample n z
  let A := taylorLow P w k
  have hp : P ≠ 0 := sample_ne n z
  have hM := radialMahler_pos hp zero_lt_one
  change ‖A.eval x‖ ≤ radialMahler P 1 * _ * _
  by_cases ha : A = 0
  · rw [ha,eval_zero,norm_zero]; positivity
  have ha' := radialMahler_pos ha zero_lt_one
  have hg := taylor_piece_bounds P w k A (Or.inl rfl)
  have hdeg : P.natDegree ≤ n := (sample_deg n z).le
  have h := hg.2 n hn hdeg hp ha
  rw [logOffset,div_le_iff₀' (by positivity)] at h
  have hrate : 2^A.natDegree * radialMahler A 1 ≤ radialMahler P 1 * exp (n*outerRate w) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) ha'.ne',log_pow,
      log_mul hM.ne' (by positivity),log_exp,outerRate]
    have h1 : (A.natDegree:ℝ) ≤ n := by exact_mod_cast hg.1.trans hdeg
    linarith only [h,mul_le_mul_of_nonneg_right h1 (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]
  have hg' := disk_polynomial_growth A (0:ℂ) zero_lt_one
    (fun y hy => eval_le_radialMahler A zero_lt_one (mem_closedBall_zero_iff.mp hy)) x
  rw [sub_zero,div_one,max_eq_right hx] at hg'
  exact hg'.trans (mul_le_mul hrate (pow_le_pow_right₀ hx (taylorLow_natDegree_le _ _ _))
    (by positivity) (by positivity))

/- Near the Taylor center, the tail equation and a Cauchy estimate
control the sum of all residues. Subtract the bounded ordinary terms after
clearing the exceptional poles to estimate the numerator on a small circle. -/
private theorem small_num {r ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n k : ℕ), 0 < n → k ≤ n →
      ∀ (z : ℕ → ℂ) (w : ℂ) (M : ℝ), 0 < M →
      let E := exp (n*ε)
      let B := taylorTail (sample n z) w k
      let s := exceptSet n z w B
      let D := poleDen w s
      let N := poleNum n z w s B
      (n:ℝ)+1 ≤ E → 4 ≤ E → 1 ≤ E*b → 1 ≤ E*r →
      (∀ y : ℂ, ‖y‖ ≤ 2*r → ‖B.eval y‖ ≤ M) →
      (∀ y : ℂ, ‖y‖ ≤ 1 → ‖D.eval y‖ ≤ radialMahler D 1 * E) →
      ∃ u : ℝ, b ≤ u ∧ ∀ y ∈ sphere (0:ℂ) u, ‖N.eval y‖ ≤ M * radialMahler D 1 * E^10 := by
  obtain ⟨b,hb,hcirc⟩ := chooseCircle hε hr
  refine ⟨b,hb,?_⟩
  intro n k hn hk z w M hm E B s D N hn' he heb her hB hD
  obtain ⟨u,hu,h⟩ := hcirc n hn 0 0 0 (fun i => z i-w) (by simp) (by simp)
  refine ⟨u,hu.1,?_⟩
  intro y hy
  have hnorm : ‖y‖ = u := by simpa [mem_sphere] using hy
  have hy' := hnorm.le.trans hu.2
  have he0 : 0 < E := by linarith
  apply num_est hk hn' he hm (heb.trans (by gcongr; exact hu.1.trans hnorm.ge))
    (hy'.trans (by linarith)) (fun i hi => gap_of he0.le heb ((h y hy).2.2 i hi))
  · simpa only [coeff_zero_eq_eval_zero] using hB 0 (by simp; linarith)
  · exact hB y (by linarith)
  · exact local_deriv hr her hm hB hy'
  · exact hD y (hy'.trans hr1)

end ZeroEvolution
end

noncomputable section
open Polynomial MeasureTheory Filter Metric Real Finset
open scoped Topology Classical
namespace ZeroEvolution

private def exceptional (n k : ℕ) (z : ℕ → ℂ) (w : ℂ) :=
  exceptSet n z w (taylorTail (sample n z) w k)

private theorem except_le (n k : ℕ) (z : ℕ → ℂ) (w : ℂ) : (exceptional n k z w).card ≤ n := by
  exact card_image_le.trans ((card_filter_le _ _).trans (card_range n).le)

/- The denominator and the exceptional numerator have degree o(n).
Their growth between fixed radii costs at most exp(n ε) for large n. Apply
the annular estimate to A D and H D with the Mahler factor of D included. -/
private theorem transfer_seq {d k : ℕ → ℕ} {Z : ℕ → ℕ → ℂ} {w : ℂ} {s ε r : ℝ}
    (hd : Tendsto d atTop atTop) (hk : ∀ i, k i ≤ d i)
    (hm : Tendsto (fun i => ((exceptional (d i) (k i) (Z i) w).card:ℝ) / d i) atTop (𝓝 0))
    (hε : 0 < ε) (hr : 0 < r) (hr1 : r ≤ 1)
    (hB : ∀ᶠ i in atTop, ∀ y : ℂ, ‖y‖ ≤ 2*r →
      ‖(taylorTail (sample (d i) (Z i)) w (k i)).eval y‖ ≤
        radialMahler (sample (d i) (Z i)) 1 * exp (d i*s)) (x : ℂ) (hx : x ≠ 0) :
    ∀ᶠ i in atTop,
      let n := d i
      let P := sample n (Z i)
      let D := poleDen w (exceptional n (k i) (Z i) w)
      scaled (taylorLow P w (k i)*D) (X^(k i)*taylorTail P w (k i)*D) (k i) x ≤
        radialMahler P 1 * exp (n*s) * radialMahler D 1 * exp (n*ε)^24 := by
  let ρ := min r ‖x‖
  have hρ : 0 < ρ := lt_min hr (norm_pos_iff.mpr hx)
  have hρr : ρ ≤ r := min_le_left _ _
  obtain ⟨R,a,hR,ha,hann⟩ := annularTransfer (H := outerRate w+ε-s) hρ hε x (min_le_right ..)
  have hR0 := zero_lt_one.trans_le hR
  obtain ⟨b,hb,hnum⟩ := small_num hr hr1 hε
  have hg := tiny_deg hd hm hε (show 0 < 4*R by positivity)
  have hg' := tiny_deg hd hm hε (show 0 < max 1 (2*R/b) by positivity)
  have hc (c : ℝ) (hc : 0 < c) : ∀ᶠ i in atTop, 1 ≤ exp (d i*ε)*c := by
    filter_upwards [hd.eventually (exp_large hε (1/c))] with i hi
    exact (div_le_iff₀ hc).mp ((le_max_left ..).trans hi)
  filter_upwards [hd.eventually hann,hd.eventually_gt_atTop 0,hB,hg,hg',hc a ha,hc b hb,hc ρ hρ,
    hd.eventually (exp_large hε (max 4 (2*R)))] with i htr hn hBi hgi hgi' hea heb heρ hel
  let n := d i
  let z := Z i
  let j := k i
  let P := sample n z
  let A := taylorLow P w j
  let B := taylorTail P w j
  let S := exceptional n j z w
  let D := poleDen w S
  let N := poleNum n z w S B
  let E := exp (n*ε)
  let M := radialMahler P 1 * exp (n*s)
  let L := radialMahler D 1
  have hp : 0 < radialMahler P 1 := radialMahler_pos (sample_ne _ _) zero_lt_one
  have hL : 0 < L := radialMahler_pos (den_ne _ _) zero_lt_one
  have hM : 0 < M := mul_pos hp (exp_pos _)
  have hE : 0 < E := exp_pos _
  have he : 4 ≤ E := (le_max_left ..).trans ((le_max_left ..).trans hel)
  have her : 2*R ≤ E := (le_max_right ..).trans ((le_max_left ..).trans hel)
  have hen : (n:ℝ)+1 ≤ E := (le_max_right ..).trans hel
  have hde : D.natDegree = S.card := den_deg _ _
  have hd' : D.natDegree ≤ n := hde.le.trans (except_le _ _ _ _)
  have hdisk (y : ℂ) (hy : ‖y‖ ≤ 2*R) : ‖D.eval y‖ ≤ L*E :=
    den_est (den_ne w S) hR (by rw [den_deg]; exact hgi) hy
  have he' : 1 ≤ E*r := heρ.trans (by gcongr)
  obtain ⟨u,hu,hh⟩ := hnum n j hn (hk i) z w M hM hen he heb he' hBi
    (fun y hy => hdisk y (by linarith))
  have hN (y : ℂ) (hy : ‖y‖ ≤ 2*R) : ‖N.eval y‖ ≤ M*L*E^11 := by
    rw [show M*L*E^11 = M*L*E^10*E by ring]
    apply extend_small N hR hb hu (by positivity) hh _ hy
    exact (pow_le_pow_right₀ (le_max_left ..) (num_deg _ _ _ _ _)).trans hgi'
  apply htr j (hk i) (M*L) (mul_pos hM hL) (A*D) (X^j*B*D) (fun l => z l-w)
  · have hA : A.natDegree ≤ n := (taylorLow_natDegree_le _ _ _).trans (hk i)
    exact natDegree_mul_le.trans (by omega)
  · have hH : (X^j*B).natDegree ≤ n :=
      (taylor_piece_bounds P w j _ (Or.inr (Or.inr rfl))).1.trans (sample_deg _ _).le
    exact natDegree_mul_le.trans (by omega)
  · intro y hy hy'
    have hy0 := hρ.trans_le hy
    rw [scaled,lowNorm,div_le_iff₀ (by positivity)]
    apply (min_le_right ..).trans
    simp only [eval_mul,eval_pow,eval_X,norm_mul,norm_pow]
    have hby : ‖B.eval y‖ ≤ M := hBi y (by linarith)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hby (by positivity)) (hdisk y (by linarith))
      (norm_nonneg _) (by positivity)).trans
    change ‖y‖^j*M*(L*E) ≤ M*L*E*‖y‖^j
    exact le_of_eq (by ring)
  · intro y hy hy'
    have hy0 := hR0.trans_le hy
    rw [scaled,lowNorm,div_le_iff₀ (by positivity)]
    apply (min_le_left ..).trans
    rw [eval_mul,norm_mul]
    apply (mul_le_mul (outer_bound n j hn z w (hR.trans hy)) (hdisk y hy')
      (norm_nonneg _) (by dsimp [P] at hp; positivity)).trans
    change radialMahler P 1*exp (n*outerRate w)*‖y‖^j*(L*E) ≤ M*L*exp (n*(outerRate w+ε-s))*‖y‖^j
    unfold M E
    rw [mul_sub,mul_add,exp_sub,exp_add]
    apply le_of_eq
    field_simp
  · intro y hy hy' hgap hsc
    apply diff_small (hk i) hen he hM (heρ.trans (by gcongr)) (hy'.trans her)
      (fun l hl => gap_of hE.le hea (hgap l hl)) _ (hdisk y hy') (hN y hy') hsc
    simpa only [coeff_zero_eq_eval_zero] using hBi 0 (by simp; linarith)

end ZeroEvolution
end

noncomputable section
open Polynomial MeasureTheory Filter Metric Real
open scoped Topology NNReal
namespace ZeroEvolution

private theorem nth_one {n k : ℕ} {P Q D : ℂ[X]} {s ε : ℝ} {x : ℂ}
    (hn : 0 < n) (hp : P ≠ 0) (hd : D ≠ 0)
    (h : ‖(Q*D).eval x‖ ≤ radialMahler P 1 * exp (n*s) * radialMahler D 1 * exp (n*ε)^24 * ‖x‖^k) :
    normalizedModulus n P Q x * normalizedModulus n D D x ≤
      exp (s+24*ε) * ‖x‖ ^ ((k:ℝ)/n) := by
  have hm := radialMahler_pos hp zero_lt_one
  have hM := radialMahler_pos hd zero_lt_one
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [eval_mul,norm_mul] at h
  have hq : ‖Q.eval x‖/radialMahler P 1 * (‖D.eval x‖/radialMahler D 1) ≤
      exp (n*(s+24*ε))*‖x‖^k := by
    rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
    apply h.trans_eq
    rw [← exp_nat_mul,show (n:ℝ)*(s+24*ε) = n*s+(24:ℕ)*(n*ε) by push_cast; ring,exp_add]
    ring
  unfold normalizedModulus
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply (Real.rpow_le_rpow (by positivity) hq (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
  rw [Real.mul_rpow (by positivity) (by positivity),← exp_mul,mul_right_comm,
    mul_inv_cancel₀ hn',one_mul,← Real.rpow_natCast_mul (norm_nonneg x),div_eq_mul_inv]

private theorem nth_bound {n k : ℕ} {P A H D : ℂ[X]} {s ε : ℝ} {x : ℂ}
    (hn : 0 < n) (hp : P ≠ 0) (hd : D ≠ 0) (hx : x ≠ 0)
    (h : scaled (A*D) (H*D) k x ≤ radialMahler P 1 * exp (n*s) * radialMahler D 1 * exp (n*ε)^24) :
    min (normalizedModulus n P A x) (normalizedModulus n P H x) * normalizedModulus n D D x ≤
      exp (s+24*ε) * ‖x‖ ^ ((k:ℝ)/n) := by
  have hm := radialMahler_pos hd zero_lt_one
  have hz : 0 ≤ normalizedModulus n D D x := by unfold normalizedModulus; positivity
  rw [scaled,lowNorm,div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) k),min_le_iff] at h
  rw [min_mul_of_nonneg _ _ hz,min_le_iff]
  exact h.imp (nth_one hn hp hd) (nth_one hn hp hd)

end ZeroEvolution
end

noncomputable section
open Polynomial MeasureTheory Filter Metric Real
open scoped Topology NNReal
namespace ZeroEvolution

/- The zero measure of D tends to zero. Along a further subsequence
its normalized modulus tends to one almost everywhere, so taking the n-th
root removes D from the minimum estimate. -/
private theorem min_limit {d k : ℕ → ℕ} {Z : ℕ → ℕ → ℂ} {w : ℂ} {s ε r t : ℝ}
    (hd : Tendsto d atTop atTop) (hk : ∀ i, k i ≤ d i)
    (ht : Tendsto (fun i => (k i:ℝ) / d i) atTop (𝓝 t))
    (hm : Tendsto (fun i => ((exceptional (d i) (k i) (Z i) w).card:ℝ) / d i) atTop (𝓝 0))
    (hε : 0 < ε) (hr : 0 < r) (hr1 : r ≤ 1)
    (hB : ∀ᶠ i in atTop, ∀ y : ℂ, ‖y‖ ≤ 2*r →
      ‖(taylorTail (sample (d i) (Z i)) w (k i)).eval y‖ ≤
        radialMahler (sample (d i) (Z i)) 1 * exp (d i*s))
    {L H : ℂ → ℝ}
    (hL : ∀ᵐ x : ℂ, Tendsto (fun i => normalizedModulus (d i) (sample (d i) (Z i))
      (taylorLow (sample (d i) (Z i)) w (k i)) x) atTop (𝓝 (L x)))
    (hH : ∀ᵐ x : ℂ, Tendsto (fun i => normalizedModulus (d i) (sample (d i) (Z i))
      (X^(k i)*taylorTail (sample (d i) (Z i)) w (k i)) x) atTop (𝓝 (H x))) :
    ∀ᵐ x : ℂ, min (L x) (H x) ≤ exp (s+24*ε) * ‖x‖ ^ t := by
  let D i := poleDen w (exceptional (d i) (k i) (Z i) w)
  have hd0 : Tendsto (fun i => zeroMeasure (d i) (D i)) atTop (𝓝 0) := by
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    rw [← NNReal.tendsto_coe]
    simpa only [D,zeroMeasure_mass,den_deg,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_zero] using hm
  obtain ⟨φ,hφ,hae⟩ := weak_input_modulus_ae (P := D) (fun i => den_ne _ _) hd0
  filter_upwards [hL,hH,hae,(Set.countable_singleton (0:ℂ)).ae_notMem (volume : Measure ℂ)]
    with x hl hh hD hx
  have hx0 : x ≠ 0 := hx
  have hc := ((Real.continuous_const_rpow (norm_ne_zero_iff.mpr hx0)).tendsto t).comp ht
  have h1 : exp (normalizedPotential 0 x) = 1 := by simp [normalizedPotential]
  rw [h1] at hD
  have hf := (((hl.min hh).comp hφ.tendsto_atTop).mul hD)
  rw [mul_one] at hf
  apply le_of_tendsto_of_tendsto hf ((hc.const_mul (exp (s+24*ε))).comp hφ.tendsto_atTop)
  filter_upwards [hφ.tendsto_atTop.eventually (transfer_seq hd hk hm hε hr hr1 hB x hx0),
    (hd.comp hφ.tendsto_atTop).eventually_gt_atTop 0] with i hi hn
  exact nth_bound hn (sample_ne _ _) (den_ne _ _) hx0 hi

private theorem tail_small {P : ℕ → ℂ[X]} {d k : ℕ → ℕ} {w : ℂ}
    {σ : FiniteMeasure PoleSphere} {c s : ℝ}
    (hp : ∀ n, P n ≠ 0) (hdeg : ∀ n, (P n).natDegree ≤ d n) (hd : Tendsto d atTop atTop)
    (hQ : ∀ n, macDerivative (k n) (P n) ≠ 0)
    (hσ : Tendsto (fun n => compactifyPoles (zeroMeasure (d n) (macDerivative (k n) (P n)))) atTop (𝓝 σ))
    (hc : Tendsto (fun n => logOffset (d n) (P n) (macDerivative (k n) (P n))) atTop (𝓝 c))
    (hs : canonicalPotential (finitePoles σ) w+(c:EReal) < (s:EReal)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ᶠ i in atTop, ∀ y : ℂ, ‖y‖ ≤ 2*r →
      ‖(taylorTail (P i) w (k i)).eval y‖ ≤ radialMahler (P i) 1 * exp (d i*s) := by
  obtain ⟨a,hva,has⟩ := EReal.exists_between_coe_real hs
  have has' : a < s := EReal.coe_lt_coe_iff.mp has
  have hQdeg (n : ℕ) : (macDerivative (k n) (P n)).natDegree ≤ d n := by
    rw [macDerivative_natDegree]
    exact (Nat.sub_le _ _).trans (hdeg n)
  obtain ⟨r,hr,hv⟩ := canonical_exponential_rate hp hQ hd hQdeg hσ hc hva
  refine ⟨min (r/4) 1,by positivity,min_le_right ..,?_⟩
  have ht := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd).atTop_mul_const (sub_pos.mpr has')
  filter_upwards [hv,ht.eventually_ge_atTop (log 2)] with n hn hlog
  intro z hz
  have hM := radialMahler_pos (hp n) zero_lt_one
  have hzr : ‖z‖ ≤ r/2 := by linarith [min_le_left (r/4) 1]
  have hloc := taylorTail_half_disk (P := P n) (w := w) (k := k n) (z := z+w) hr
    (mul_nonneg hM.le (exp_nonneg ((d n:ℝ)*a))) (by simpa using hzr)
    (fun y hy => hn y (sphere_subset_closedBall hy))
  rw [add_sub_cancel_right] at hloc
  have hscale : 2*exp ((d n:ℝ)*a) ≤ exp ((d n:ℝ)*s) := by
    change log 2 ≤ (d n:ℝ)*(s-a) at hlog
    rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,exp_le_exp]
    nlinarith only [hlog]
  calc _ ≤ 2*(radialMahler (P n) 1*exp ((d n:ℝ)*a)) := hloc
       _ = radialMahler (P n) 1*(2*exp ((d n:ℝ)*a)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hscale hM.le

end ZeroEvolution
end

noncomputable section
open Set Polynomial MeasureTheory Filter Metric Real
open scoped Topology NNReal
namespace ZeroEvolution

private theorem min_from_sum {p q : EReal} {a g C T : ℝ} (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (h : p+q+(↑(a+g):EReal) ≤ max (p+↑(a+C)) (q+↑g+↑T+↑C)) :
    min (p+↑a-↑T) (q+↑g) ≤ (C:EReal) := by
  by_cases hp' : p = ⊥
  · simp [hp']
  by_cases hq' : q = ⊥
  · simp [hq']
  lift p to ℝ using ⟨hp,hp'⟩
  lift q to ℝ using ⟨hq,hq'⟩
  rw [le_max_iff] at h
  rw [min_le_iff]
  simp only [← EReal.coe_add,← EReal.coe_sub,EReal.coe_le_coe_iff] at h ⊢
  rcases h with h|h
  · right; linarith
  · left; linarith

/- Extend an almost everywhere minimum bound to every nonzero point.
Add the maximum to both sides and use the identity min + max = sum. The
left side becomes the potential of the sum of the low and tail measures,
which admits the canonical upper semicontinuous comparison. -/
private theorem min_height {u v τ : FiniteMeasure ℂ} {a b g C : ℝ} {t : ℝ≥0}
    (ht : 0 < t)
    (hh : ∀ᵐ z : ℂ, exp (normalizedPotential v z+b) = ‖z‖^(t:ℝ)*exp (normalizedPotential τ z+g))
    (hm : ∀ᵐ z : ℂ, min (exp (normalizedPotential u z+a)) (exp (normalizedPotential v z+b)) ≤
      exp C * ‖z‖ ^ (t:ℝ)) (z : ℂ) (hz : z ≠ 0) :
    min (canonicalPotential u z+↑a-↑((t:ℝ)*log ‖z‖)) (canonicalPotential τ z+↑g) ≤ (C:EReal) := by
  have hsum : ∀ᵐ y : ℂ, normalizedPotential (u+τ) y+(a+g) ≤
      max (normalizedPotential u y+(a+C)) (normalizedPotential v y+(b+C)) := by
    filter_upwards [normalizedPotential_add_ae u τ,hh,hm,(countable_singleton (0:ℂ)).ae_notMem
      (volume : Measure ℂ)] with y hs hv hmin hy
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr (show y ≠ 0 from hy)
    rw [rpow_def_of_pos hn,← exp_add,exp_eq_exp] at hv
    rw [rpow_def_of_pos hn,← exp_add,min_le_iff,exp_le_exp,exp_le_exp] at hmin
    rw [hs,le_max_iff]
    rcases hmin with h|h
    · right; linarith
    · left; linarith
  have h := canonical_shift_le_max hsum z
  rw [canonicalPotential_add,EReal.coe_add b,← add_assoc (canonicalPotential v z),
    canonical_high_eq_tail ht hh z hz] at h
  exact min_from_sum (canonicalPotential_ne_top _ _) (canonicalPotential_ne_top _ _) h

private theorem translate_max {μ u v : FiniteMeasure ℂ} {w : ℂ} {a b : ℝ}
    (h : ∀ᵐ z : ℂ, max (exp (normalizedPotential u z+a)) (exp (normalizedPotential v z+b)) =
      max (exp (normalizedPotential u z+a)) (exp (normalizedPotential μ (z+w)))) (y : ℂ) :
    canonicalPotential μ (y+w) ≤ max (canonicalPotential u y+↑a) (canonicalPotential v y+↑b) := by
  obtain ⟨c,hc⟩ := canonicalPotential_translated μ (-w)
  have ht (z : ℂ) : canonicalPotential (translatedMeasure μ (-w)) z+↑(-c) =
      canonicalPotential μ (z+w) := by
    have he := hc (z+w)
    rw [add_neg_cancel_right] at he
    rw [he,add_assoc,← EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero]
  rw [← ht]
  apply canonical_shift_le_max
  have htr := (measurePreserving_add_right (volume : Measure ℂ) w).quasiMeasurePreserving.ae (canonicalPotential_ae μ)
  filter_upwards [canonicalPotential_ae (translatedMeasure μ (-w)),htr,h] with z hz hz' hh
  have he := ht z
  rw [hz,hz',← EReal.coe_add,EReal.coe_eq_coe_iff] at he
  rw [he,← exp_le_exp,Real.exp_monotone.map_max,hh]
  exact le_max_right ..

end ZeroEvolution
end

noncomputable section
open Set Real MeasureTheory Filter Metric
open scoped Topology NNReal
namespace ZeroEvolution

/- Adapted from XTT, ContactTaylorSeparator. An upper bound on the
minimum and the central tail value suffices for the circle separator. -/
private theorem max_sub_coe (x y : EReal) (v : ℝ) :
    max (x-(v:EReal)) (y-v) = max x y-v := by
  rcases le_total x y with h|h
  · simp only [max_eq_right h,max_eq_right (show x-v ≤ y-v from add_le_add_left h _)]
  · simp only [max_eq_left h,max_eq_left (show y-v ≤ x-v from add_le_add_left h _)]

private theorem barrier_by_separation (μ low high tail : FiniteMeasure ℂ) (w : ℂ) {t : ℝ≥0}
    (hm : μ.mass=1) (ht : 0 < t) (ht₁ : t < 1) {a b g C : ℝ}
    (hlmass : (low.mass:ℝ) ≤ t)
    (hinput : ∀ᵐ z : ℂ, max (exp (normalizedPotential low z+a)) (exp (normalizedPotential high z+b)) =
      max (exp (normalizedPotential low z+a)) (exp (normalizedPotential μ (z+w))))
    (htail : ∀ᵐ z : ℂ, exp (normalizedPotential high z+b) = ‖z‖^(t:ℝ)*exp (normalizedPotential tail z+g))
    (hsmall : ∀ᵐ z : ℂ, min (exp (normalizedPotential low z+a)) (exp (normalizedPotential high z+b)) ≤
      exp C * ‖z‖ ^ (t:ℝ))
    (hc : canonicalPotential tail 0+(g:EReal) ≤ (C:EReal)) :
    derivativeBarrier μ w t ≤ (C:EReal) := by
  let T (z : ℂ) := (t:ℝ)*log ‖z‖
  let L (z : ℂ) := canonicalPotential low z+(a:EReal)-(T z:EReal)
  let G (z : ℂ) := canonicalPotential tail z+(g:EReal)
  have hmin (z : ℂ) (hz : z ≠ 0) : min (L z) (G z) ≤ (C:EReal) :=
    min_height ht htail hsmall z hz
  have hhigh := canonical_high_eq_tail ht htail
  have hphase (y : ℂ) (hy : y ≠ 0) :
      canonicalPotential μ (y+w)-(T y:EReal) ≤ max (L y) (G y) := by
    have H := translate_max hinput y
    rw [hhigh y hy] at H
    have he := add_le_add_left H (-(T y:EReal))
    change _-(T y:EReal) ≤ max _ (G y+(T y:EReal))-(T y:EReal) at he
    rwa [← max_sub_coe,EReal.add_sub_cancel_right] at he
  have hmin' (z : ℂ) (hz : z ≠ w) := hmin (z-w) (sub_ne_zero.mpr hz)
  have hphase' (z : ℂ) (hz : z ≠ w) :
      canonicalPotential μ z-(((t:ℝ)*log ‖z-w‖:ℝ):EReal) ≤ max (L (z-w)) (G (z-w)) := by
    simpa only [sub_add_cancel,T] using hphase (z-w) (sub_ne_zero.mpr hz)
  obtain ⟨R,hR,hring⟩ := taylor_contact_outer_circle μ w
    (show (t:ℝ)<(μ.mass:ℝ) by rw [hm,NNReal.coe_one];exact_mod_cast ht₁)
    (fun z => L (z-w)) (fun z => G (z-w)) (A := (low.mass:ℝ)*log 2+a) (fun z hz => by
      have hh := canonicalPotential_exterior_log_bound low hlmass (z-w) hz
      change canonicalPotential low (z-w)+(a:EReal)-(T (z-w):EReal) ≤ _
      rw [EReal.sub_le_iff_le_add (by simp) (by simp),← EReal.coe_add]
      apply (add_le_add_left hh (a:EReal)).trans_eq
      rw [← EReal.coe_add]
      congr 1;dsimp [T];ring) hmin' hphase'
  apply derivativeBarrier_le_of_contact_circle μ w t C (fun z => L (z-w)) (fun z => G (z-w)) _ _ (by simpa [G] using hc) hmin' hR hring hphase'
  · intro z hz
    have hcont : ContinuousAt (fun z : ℂ => -((t:ℝ)*log ‖z-w‖)) z := by
      fun_prop (disch := exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
    have hf := continuous_coe_real_ereal.continuousAt.comp hcont
    have hlow : UpperSemicontinuousAt (fun y : ℂ => canonicalPotential low (y-w)+(a:EReal)) z :=
      (canonical_shift_upperSemicontinuous low a).comp (continuous_id.sub continuous_const) z
    simpa only [L,T,sub_eq_add_neg,EReal.coe_neg,Function.comp_def,Pi.add_apply] using
      UpperSemicontinuousAt.add' hlow
        hf.upperSemicontinuousAt (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))
  · exact (canonical_shift_upperSemicontinuous tail g).comp (continuous_id.sub continuous_const)

end ZeroEvolution

end

noncomputable section
open Polynomial MeasureTheory Filter Metric Real
open scoped Topology NNReal
namespace ZeroEvolution

/- Use the Taylor profiles and noncollapse argument from XTT,
ContactTaylorTheorem. Here the missing lower bound follows from the
exceptional count condition at the chosen nonatom. -/
private theorem lower_limit {d k : ℕ → ℕ} {Z : ℕ → ℕ → ℂ} {w : ℂ} {t c : ℝ}
    {μ : FiniteMeasure ℂ} {σ : FiniteMeasure PoleSphere}
    (hd : Tendsto d atTop atTop) (hk : ∀ i, k i ≤ d i) (ht : 0 < t) (ht₁ : t < 1)
    (hf : Tendsto (fun i => (k i:ℝ) / d i) atTop (𝓝 t))
    (hm : Tendsto (fun i => ((exceptional (d i) (k i) (Z i) w).card:ℝ) / d i) atTop (𝓝 0))
    (hμ : μ.mass = 1) (hw : μ {w} = 0)
    (hin : Tendsto (fun i => zeroMeasure (d i) (sample (d i) (Z i))) atTop (𝓝 μ))
    (hσ : Tendsto (fun i => compactifyPoles (zeroMeasure (d i)
      (macDerivative (k i) (sample (d i) (Z i))))) atTop (𝓝 σ))
    (hc : Tendsto (fun i => logOffset (d i) (sample (d i) (Z i))
      (macDerivative (k i) (sample (d i) (Z i)))) atTop (𝓝 c)) :
    derivativeBarrier μ w t ≤ canonicalPotential (finitePoles σ) w+(c:EReal) := by
  let P i := sample (d i) (Z i)
  obtain ⟨φ,L,G,V,hφ,hL,hG,hH,hcontact⟩ := taylor_contact_on_subsequence (P := P) (d := d)
    (fun i => sample_ne _ _) (fun i => (sample_deg _ _).le) hd hin k w
  let e := d ∘ φ
  let F := P ∘ φ
  let j := k ∘ φ
  have he : Tendsto e atTop atTop := hd.comp hφ.tendsto_atTop
  have hdeg (i : ℕ) : (F i).natDegree ≤ e i := (sample_deg _ _).le
  have hP (i : ℕ) : F i ≠ 0 := sample_ne _ _
  have hQ (i : ℕ) : macDerivative (j i) (F i) ≠ 0 :=
    macDerivative_ne_zero_of_le (hP i) (sample_deg _ _) (hk _)
  change HasModulusLimit e F (fun i => taylorLow (F i) w (j i)) L at hL
  change HasModulusLimit e F (fun i => taylorTail (F i) w (j i)) G at hG
  change HasModulusLimit e F (fun i => X^(j i)*taylorTail (F i) w (j i)) V at hH
  have ht' : Tendsto (fun i => (j i:ℝ)/e i) atTop (𝓝 t) := hf.comp hφ.tendsto_atTop
  let q : ℝ≥0 := ⟨t,ht.le⟩
  have hq : 0<q := ht
  have hq₁ : q<1 := ht₁
  have hj : Tendsto (fun i => (j i:ℝ≥0)/e i) atTop (𝓝 q) :=
    NNReal.tendsto_coe.mp (by
      rw [show (q:ℝ)=t from rfl]
      simpa only [NNReal.coe_div,NNReal.coe_natCast] using ht')
  obtain ⟨hL₀,hV₀⟩ := taylor_contact_noncollapse hμ hw hq hq₁ hj hL.1 hH.1 hcontact
  have hG₀ := divided_taylor_noncollapse hP w ht' hH hG hV₀
  obtain ⟨u,a,eu,hun,huo,huσ⟩ := hL.1.resolve_left (fun h => hL₀ h.1)
  obtain ⟨τ,g,et,htn,hto,htσ⟩ := hG.1.resolve_left (fun h => hG₀ h.1)
  obtain ⟨v,b,ev,hvn,hvo,hvσ⟩ := hH.1.resolve_left (fun h => hV₀ h.1)
  have htall := divided_taylor_modulus_relation hP w ht' hH.2 hG.2
  rw [eu] at hL hcontact
  rw [ev] at hH hcontact htall
  rw [et] at htall
  have hσ' := hσ.comp hφ.tendsto_atTop
  have hc' := hc.comp hφ.tendsto_atTop
  have hcenter := divided_tail_le_derivative_limit (P := F) (d := e) (k := j) w hP hdeg he
    hQ htn (σ := σ) hσ' htσ hc' hto
  by_contra! hn
  obtain ⟨C,hC,hC'⟩ := EReal.exists_between_coe_real hn
  obtain ⟨s,hs,hs'⟩ := EReal.exists_between_coe_real hC
  have hsc : s < C := EReal.coe_lt_coe_iff.mp hs'
  let ε := (C-s)/24
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨r,hr,hr1,hB⟩ := tail_small hP hdeg he hQ (σ := σ) hσ' hc' hs
  have hmin := min_limit (Z := Z ∘ φ) (w := w) he (fun i => hk (φ i)) ht'
    (hm.comp hφ.tendsto_atTop) hε hr hr1 hB hL.2 hH.2
  rw [show s+24*ε = C by unfold ε; ring] at hmin
  apply hC'.not_ge
  exact barrier_by_separation μ (finitePoles u) (finitePoles v) (finitePoles τ) w hμ hq hq₁
    (taylorLow_limit_mass w ht' huσ) (hcontact.mono fun _ h => h.1) htall hmin (hcenter.trans hC.le)

end ZeroEvolution
end

noncomputable section
open Set Polynomial MeasureTheory Filter Metric Real TopologicalSpace
open scoped Topology NNReal
namespace ZeroEvolution

private def Tests (S : Set ℂ) (μ : FiniteMeasure ℂ) (t : ℝ) : Prop :=
  ∀ F : ℂ → EReal, UpperSemicontinuous F →
    (∀ w ∈ S, μ {w} = 0 → derivativeBarrier μ w t ≤ F w) →
    ∀ᵐ w : ℂ, derivativeBarrier μ w t ≤ F w

/- Choose a countable dense subset of the graph over nonatoms.
The hypograph of each candidate potential is closed, so testing at these
centers suffices for all nonatoms, even if the barrier is discontinuous. -/
private theorem countable_tests (μ : FiniteMeasure ℂ) (t : ℝ) :
    ∃ S : Set ℂ, S.Countable ∧ Tests S μ t := by
  let A := {p : ℂ × EReal | μ {p.1} = 0 ∧ p.2 = derivativeBarrier μ p.1 t}
  obtain ⟨T,hT,hden⟩ := TopologicalSpace.exists_countable_dense A
  refine ⟨(fun p : A => p.val.1) '' T,hT.image _,?_⟩
  intro F hF hle
  have hclosed := hF.IsClosed_hypograph.preimage (show Continuous (fun p : A => p.val) from continuous_subtype_val)
  have hsub : T ⊆ (fun p : A => p.val) ⁻¹' {p : ℂ × EReal | p.2 ≤ F p.1} := by
    intro p hp
    change p.val.2 ≤ F p.val.1
    rw [p.property.2]
    exact hle _ ⟨p,hp,rfl⟩ p.property.1
  have hct : {w : ℂ | 0 < (μ:Measure ℂ) {w}}.Countable :=
    Measure.countable_meas_level_set_pos (μ := (μ:Measure ℂ)) measurable_id
  filter_upwards [hct.ae_notMem (volume : Measure ℂ)] with w hw
  have hz : μ {w} = 0 := (μ.null_iff_toMeasure_null _).mpr (not_lt.mp hw |>.antisymm bot_le)
  exact closure_minimal hsub hclosed (hden (⟨(w,derivativeBarrier μ w t),hz,rfl⟩ : A))

private theorem unique_limit {η ν : FiniteMeasure ℂ} {c b : ℝ} {V : ℂ → EReal}
    (h : ∀ᵐ w : ℂ, canonicalPotential η w+c=V w)
    (h' : ∀ᵐ w : ℂ, canonicalPotential ν w+b=V w) : η=ν := by
  apply measure_eq_of_normalizedPotential_ae (c := b-c)
  filter_upwards [h,h',canonicalPotential_ae η,canonicalPotential_ae ν] with w h₁ h₂ h₃ h₄
  have hh := h₁.trans h₂.symm
  simp only [h₃,h₄,← EReal.coe_add,EReal.coe_eq_coe_iff] at hh
  linarith

private def Typical (Z : ℕ → ℕ → ℂ) (μ : FiniteMeasure ℂ) (k : ℕ → ℕ) (S : Set ℂ) : Prop :=
  Prepares (fun n => sample n (Z n)) μ ∧
  ∀ w ∈ S, Tendsto (fun n => ((exceptional n (k n) (Z n) w).card:ℝ)/n) atTop (𝓝 0)

private theorem cluster_profile {Z : ℕ → ℕ → ℂ} {μ : FiniteMeasure ℂ} {k : ℕ → ℕ} {S : Set ℂ}
    {t : ℝ} (hS : Tests S μ t) (hp : Typical Z μ k S)
    (hk : ∀ n, k n ≤ n) (ht₀ : 0 < t) (ht₁ : t < 1)
    (ht : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t)) {d : ℕ → ℕ} (hd : StrictMono d)
    {η : FiniteMeasure ℂ} {c : ℝ}
    (hw : Tendsto (fun i => zeroMeasure (d i) (macDerivative (k (d i)) (sample (d i) (Z (d i))))) atTop (𝓝 η))
    (hc : Tendsto (fun i => logOffset (d i) (sample (d i) (Z (d i)))
      (macDerivative (k (d i)) (sample (d i) (Z (d i))))) atTop (𝓝 c)) :
    ∀ᵐ w : ℂ, canonicalPotential η w+c = derivativeBarrier μ w t := by
  have hσ := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw includePole_openEmbedding.continuous
  have hh := hd.tendsto_atTop
  have hlow : ∀ᵐ w : ℂ, derivativeBarrier μ w t ≤ canonicalPotential η w+c := by
    apply hS _ (canonical_shift_upperSemicontinuous η c)
    intro w hw' hzero
    have h := lower_limit (k := k ∘ d) (Z := Z ∘ d) (σ := compactifyPoles η) hh
      (fun i => hk _) ht₀ ht₁ (ht.comp hh) ((hp.2 w hw').comp hh) hp.1.mass_eq_one hzero
      (hp.1.2.comp hh) hσ hc
    rwa [finitePoles_compactify] at h
  filter_upwards [hlow] with w hl
  refine le_antisymm ?_ hl
  have h := derivative_cluster_le_barrier (P := fun i => sample (d i) (Z (d i))) (k := k ∘ d)
    (σ := compactifyPoles η) (w := w) (fun i => sample_ne _ _) (fun i => (sample_deg _ _).le) hh
    (ht.comp hh) (hp.1.2.comp hh) (fun i => macDerivative_ne_zero_of_le (sample_ne _ _) (sample_deg _ _) (hk _))
    hσ hc
  rwa [finitePoles_compactify] at h

end ZeroEvolution
end

noncomputable section
open Set Polynomial MeasureTheory Filter Metric Real
open scoped Topology NNReal
namespace ZeroEvolution

/- The subsequence argument follows XTT, DerivativeLaw. The potential
profile now identifies every cluster of a typical triangular array. -/
private theorem typical_law {Z : ℕ → ℕ → ℂ} {μ : FiniteMeasure ℂ} {k : ℕ → ℕ} {S : Set ℂ}
    {t : ℝ} (hS : Tests S μ t) (hp : Typical Z μ k S)
    (hk : ∀ n, k n ≤ n) (ht₀ : 0 < t) (ht₁ : t < 1)
    (ht : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t)) :
    ∃ (η : FiniteMeasure ℂ) (c : ℝ), (η.mass:ℝ)=1-t ∧
      Tendsto (fun n => zeroMeasure n (macDerivative (k n) (sample n (Z n)))) atTop (𝓝 η) ∧
      ∀ᵐ w : ℂ, canonicalPotential η w+c = derivativeBarrier μ w t := by
  let P n := sample n (Z n)
  let ν n := zeroMeasure n (macDerivative (k n) (P n))
  obtain ⟨A,B,hK⟩ := hp.1.derivative_offsets_bounded k hk ht₁ ht
  obtain ⟨η,d,hd,hm,hw⟩ := hp.1.derivative_subsequence k hk ht
  obtain ⟨c,_,g,hg,hc⟩ := isCompact_Icc.tendsto_subseq' (hd.tendsto_atTop.eventually hK).frequently
  have he := cluster_profile hS hp hk ht₀ ht₁ ht (hd.comp hg) (hw.comp hg.tendsto_atTop) hc
  refine ⟨η,c,hm,?_,he⟩
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨s,hs',hfs⟩ := strictMono_subseq_of_tendsto_atTop hf
  obtain ⟨ν',_,hν⟩ := (hp.1.derivative_compact_closure k hk).exists_mapClusterPt_of_frequently
    (l := (atTop : Filter ℕ))
    (Frequently.of_forall fun n => subset_closure (mem_range_self (f := ν) (f (s n))))
  obtain ⟨g,hg,hw'⟩ := finiteMeasure_sequence_of_cluster hν
  obtain ⟨b,_,j,hj,hb⟩ := isCompact_Icc.tendsto_subseq' ((hfs.comp hg).tendsto_atTop.eventually hK).frequently
  have he' := cluster_profile hS hp hk ht₀ ht₁ ht ((hfs.comp hg).comp hj) (hw'.comp hj.tendsto_atTop) hb
  obtain rfl := unique_limit he' he
  exact ⟨s ∘ g ∘ j,hw'.comp hj.tendsto_atTop⟩

end ZeroEvolution
end

noncomputable section
open MeasureTheory Filter Set TopologicalSpace Metric
open scoped Topology ENNReal
namespace ZeroEvolution

private theorem tendsto_small {f g : ℕ → ℝ≥0∞} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, f n ≤ g n) : Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => bot_le) h

/- An event in this filter has complement of outer probability tending
to zero. This lets us use the weak topology and countable products directly. -/
private def highProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) : Filter (ℕ × Ω) where
  sets := {s | Tendsto (fun n => P {z | (n,z) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_small hs (.of_forall fun n => measure_mono (fun z hz hh => hz (hst hh)))
  inter_sets := by
    intro s t hs ht
    change Tendsto (fun n => P {z | (n,z) ∉ s}) atTop (𝓝 0) at hs
    change Tendsto (fun n => P {z | (n,z) ∉ t}) atTop (𝓝 0) at ht
    have h := hs.add ht
    rw [zero_add] at h
    apply tendsto_small h
    filter_upwards with n
    apply le_trans _ (measure_union_le _ _)
    apply measure_mono
    intro z hz
    exact or_iff_not_imp_left.mpr (fun h' hn => hz ⟨not_not.mp h',hn⟩)

private theorem select_array {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [PseudoMetrizableSpace X] {P : Measure Ω} {F : ℕ × Ω → X} {x : X}
    (h : Tendsto F (highProb P) (𝓝 x)) {A : ℕ → Set Ω} {δ : ℝ≥0∞}
    (hδ : 0 < δ) (ha : ∀ n, δ ≤ P (A n)) :
    ∃ Z : ℕ → Ω, (∀ n, Z n ∈ A n) ∧ Tendsto (fun n => F (n,Z n)) atTop (𝓝 x) := by
  letI : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  let V (n : ℕ) := (fun z => dist (F (n,z)) x) '' A n
  have hv (n : ℕ) : (V n).Nonempty :=
    (nonempty_of_measure_ne_zero (hδ.trans_le (ha n)).ne').image _
  have hb (n : ℕ) : BddBelow (V n) := ⟨0,by rintro t ⟨z,hz,rfl⟩; exact dist_nonneg⟩
  have near (n : ℕ) : ∃ z ∈ A n, dist (F (n,z)) x < sInf (V n) + 1/((n:ℝ)+1) := by
    obtain ⟨v,⟨z,hz,rfl⟩,hl⟩ := exists_lt_of_csInf_lt (hv n)
      (show sInf (V n) < sInf (V n)+1/((n:ℝ)+1) by exact lt_add_of_pos_right _ (by positivity))
    exact ⟨z,hz,hl⟩
  choose Z hz hn using near
  refine ⟨Z,hz,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have ht : Tendsto (fun n => P {z | ¬dist (F (n,z)) x < ε/2}) atTop (𝓝 0) :=
    Metric.tendsto_nhds.mp h _ (half_pos hε)
  filter_upwards [ht.eventually_lt_const hδ,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos hε)] with n hpn hsmall
  have he : ∃ z ∈ A n, dist (F (n,z)) x < ε/2 := by
    by_contra! hbad
    exact hpn.not_ge ((ha n).trans (measure_mono fun z hz => not_lt.mpr (hbad z hz)))
  obtain ⟨z,hz',hd⟩ := he
  have hi : sInf (V n) ≤ dist (F (n,z)) x := csInf_le (hb n) ⟨z,hz',rfl⟩
  exact (hn n).trans (by linarith)

end ZeroEvolution
end

noncomputable section
open MeasureTheory Filter Finset Polynomial Metric
open OMA.S_arxiv_2010_14320
open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction
namespace ZeroEvolution

private theorem sample_roots (n : ℕ) (z : ℕ → ℂ) :
    (sample n z).roots = (range n).val.map z := by
  unfold sample
  rw [roots_prod _ _ (sample_ne n z)]
  simp only [roots_X_sub_C,Multiset.bind_singleton]

private theorem test_int (n : ℕ) (P : ℂ[X]) (f : ℂ →ᵇ ℝ) :
    ∫ w, f w ∂(zeroMeasure n P) = (P.roots.map f).sum / (n:ℝ) := by
  rw [zeroMeasure,FiniteMeasure.toMeasure_smul,integral_smul_nnreal_measure,integral_counting]
  simp [NNReal.smul_def,smul_eq_mul,div_eq_inv_mul]

private theorem sample_avg (n : ℕ) (z : ℕ → ℂ) (f : ℂ →ᵇ ℝ) :
    ((sample n z).roots.map f).sum / (n:ℝ) = (∑ i ∈ range n, f (z i)) / (n:ℝ) := by
  rw [sample_roots,Multiset.map_map]
  rfl

private theorem stat_int (n : ℕ) (t : ℝ) (z : ℕ → ℂ) (f : ℂ →ᵇ ℝ) :
    rootStatistic n t z f = ∫ w, f w ∂(zeroMeasure n (macDerivative ⌊t*(n:ℝ)⌋₊ (sample n z))) := by
  rw [test_int,macDerivative_roots]
  rfl

private theorem initial_law (μ : Measure ℂ) [IsProbabilityMeasure μ] (f : ℂ →ᵇ ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Measure.infinitePi (fun _ : ℕ => μ)
      {z | ε ≤ |rootStatistic n 0 z f - ∫ w, f w ∂μ|}) atTop (𝓝 0) := by
  simp only [stat_int,test_int,macDerivative_roots,zero_mul,Nat.floor_zero,Function.iterate_zero,
    id_eq,sample_avg]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/proofs/arxiv-2010.14320.R1.H1.lean (via LTS Wiki)
  exact contrib_R1_H1 μ f ε hε

private def baseLaw (μ : Measure ℂ) [IsProbabilityMeasure μ] : FiniteMeasure ℂ :=
  ⟨μ,inferInstance⟩

private theorem empirical_hp (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    Tendsto (fun p : ℕ × (ℕ → ℂ) => zeroMeasure p.1 (sample p.1 p.2))
      (highProb (Measure.infinitePi (fun _ : ℕ => μ))) (𝓝 (baseLaw μ)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change Tendsto (fun n : ℕ => Measure.infinitePi (fun _ : ℕ => μ)
    {z | ¬ dist (∫ w, f w ∂(zeroMeasure n (sample n z))) (∫ w, f w ∂μ) < ε}) atTop (𝓝 0)
  simp only [not_lt,Real.dist_eq,test_int,sample_avg]
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/proofs/arxiv-2010.14320.R1.H1.lean (via LTS Wiki)
  exact contrib_R1_H1 μ f ε hε

private theorem exceptional_hp (μ : Measure ℂ) [IsProbabilityMeasure μ] (k : ℕ → ℕ) (w : ℂ) :
    Tendsto (fun p : ℕ × (ℕ → ℂ) => ((exceptional p.1 (k p.1) p.2 w).card:ℝ)/p.1)
      (highProb (Measure.infinitePi (fun _ : ℕ => μ))) (𝓝 0) := by
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/proofs/arxiv-2010.14320.R1.H2.lean (via LTS Wiki)
  choose c mc hc using fun n => contrib_R1_H2 n (k n) w
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  change Tendsto (fun n : ℕ => Measure.infinitePi (fun _ : ℕ => μ)
    {z | ¬ dist (((exceptional n (k n) z w).card:ℝ)/n) 0 < δ}) atTop (𝓝 0)
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/proofs/arxiv-2010.14320.R1.H3.lean (via LTS Wiki)
  apply tendsto_small (contrib_R1_H3 μ c mc δ hδ)
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply measure_mono
  intro z hz
  change ¬dist (((exceptional n (k n) z w).card:ℝ)/n) 0 < δ at hz
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),not_lt,le_div_iff₀ (by positivity)] at hz
  apply hz.trans
  unfold exceptional taylorTail
  rw [sample_tay]
  apply Nat.cast_le.mpr
  apply card_le_card
  apply image_subset_image
  intro i hi
  obtain ⟨hin,hb⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hin,hc n i (mem_range.mp hin) z ?_⟩
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/reductions/arxiv-2010.14320.R1.H4.R1.lean (via LTS Wiki)
  let Q := fun v : ℕ → ℂ => (∏ l ∈ range n, (X + C (w-v l))).coeff (k n)
  let d := Q (Function.update z i 0) - Q (Function.update z i 1)
  let B := divX^[k n] (∏ i ∈ range n, (X + C (w-z i)))
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/c68976c257496fcef861c68cbc47f512433208ba/proofs/arxiv-2010.14320.R1.H4.R1.H1.lean (via LTS Wiki)
  obtain ⟨h0,hi⟩ := contrib_R1_H4_R1_H1 n (k n) w z
  change ‖Q z‖ < (n+1:ℝ)⁻¹ * ‖d‖
  have eq : B.eval (z i-w) = B.coeff 0 + (z i-w)*d := hi i hin
  have hh : B.coeff 0 = Q z := h0
  change (1+(n+1:ℝ)*‖z i-w‖)*‖B.coeff 0‖ < ‖B.eval (z i-w)‖ at hb
  rw [eq,hh] at hb
  have hs := hb.trans_le (norm_add_le _ _)
  rw [norm_mul] at hs
  rw [lt_inv_mul_iff₀ (by positivity : 0 < (n+1:ℝ))]
  by_contra! hle
  linarith only [hs,mul_le_mul_of_nonneg_left hle (norm_nonneg (z i-w))]

end ZeroEvolution
end

noncomputable section
open MeasureTheory Filter Set TopologicalSpace Metric
open scoped Topology ENNReal NNReal
namespace ZeroEvolution

private theorem select_typical (μ : Measure ℂ) [IsProbabilityMeasure μ] (k : ℕ → ℕ)
    {S : Set ℂ} (hS : S.Countable) {A : ℕ → Set (ℕ → ℂ)} {δ : ℝ≥0∞} (hδ : 0 < δ)
    (ha : ∀ n, δ ≤ (Measure.infinitePi (fun _ : ℕ => μ)) (A n)) :
    ∃ Z : ℕ → ℕ → ℂ, (∀ n, Z n ∈ A n) ∧ Typical Z (baseLaw μ) k S := by
  haveI : Countable S := hS.to_subtype
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let η (p : ℕ × (ℕ → ℂ)) := zeroMeasure p.1 (sample p.1 p.2)
  let G (p : ℕ × (ℕ → ℂ)) (w : S) := ((exceptional p.1 (k p.1) p.2 w).card:ℝ)/p.1
  have hne : baseLaw μ ≠ 0 := by
    intro h
    have he := congrArg FiniteMeasure.toMeasure h
    change μ = 0 at he
    exact (NeZero.ne μ) he
  have h := (FiniteMeasure.tendsto_normalize_iff_tendsto hne).mpr (empirical_hp μ)
  have hg : Tendsto G (highProb P) (𝓝 (0 : S → ℝ)) := tendsto_pi_nhds.mpr fun w => exceptional_hp μ k w
  obtain ⟨Z,hz,hfull⟩ := select_array ((h.1.prodMk_nhds h.2).prodMk_nhds hg) hδ ha
  have hweak := (continuous_fst.tendsto _).comp hfull
  have hrare := (continuous_snd.tendsto _).comp hfull
  refine ⟨Z,hz,⟨fun n => ⟨sample_ne _ _,sample_deg _ _⟩,?_⟩,?_⟩
  · exact (FiniteMeasure.tendsto_normalize_iff_tendsto hne).mp
      ⟨(continuous_fst.tendsto _).comp hweak,(continuous_snd.tendsto _).comp hweak⟩
  · intro w hw
    exact tendsto_pi_nhds.mp hrare ⟨w,hw⟩

end ZeroEvolution
end

noncomputable section
open OMA.S_arxiv_2010_14320
open Polynomial MeasureTheory Filter Metric Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction Classical
namespace ZeroEvolution

/- If test deviations had positive probability along a subsequence,
one could select a typical array with all those deviations. -/
private theorem from_typical (μ : Measure ℂ) [IsProbabilityMeasure μ] {S : Set ℂ} (hS : S.Countable)
    (k : ℕ → ℕ) {Y : ℕ → (ℕ → ℂ) → ℝ} {b : ℝ}
    (h : ∀ Z : ℕ → ℕ → ℂ, Typical Z (baseLaw μ) k S → Tendsto (fun n => Y n (Z n)) atTop (𝓝 b))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => Measure.infinitePi (fun _ : ℕ => μ)
      {z | ε ≤ |Y n z - b|}) atTop (𝓝 0) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let B (n : ℕ) := {z | ε ≤ |Y n z - b|}
  refine tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge bot_le ha).elim,?_⟩
  intro δ hδ
  let A (n : ℕ) := if δ ≤ P (B n) then B n else Set.univ
  have ha (n : ℕ) : min δ 1 ≤ P (A n) := by
    unfold A
    split
    · exact (min_le_left ..).trans ‹_›
    · rw [measure_univ]; exact min_le_right ..
  obtain ⟨Z,hz,hz'⟩ := select_typical μ k hS (lt_min hδ zero_lt_one) ha
  filter_upwards [Metric.tendsto_nhds.mp (h Z hz') ε hε] with n hn
  change P (B n) < δ
  by_contra! hbad
  have hmem := hz n
  unfold A at hmem
  rw [if_pos hbad] at hmem
  rw [Real.dist_eq] at hn
  exact hn.not_ge hmem

end ZeroEvolution
end

open OMA.S_arxiv_2010_14320
open Polynomial MeasureTheory Filter ZeroEvolution
open scoped Topology NNReal ENNReal BoundedContinuousFunction

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14320.main := by
  intro μ hμ t ht ht₁
  rcases ht.eq_or_lt with h|ht₀
  · subst t
    exact ⟨μ,by simp,initial_law μ⟩
  let k (n : ℕ) := ⌊t*(n:ℝ)⌋₊
  have hk (n : ℕ) : k n ≤ n := by
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_right ht₁.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hfrac : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht₀.le).comp tendsto_natCast_atTop_atTop
  obtain ⟨S,hS,hTest⟩ := countable_tests (baseLaw μ) t
  obtain ⟨Z,_,hZ⟩ := select_typical μ k hS (A := fun _ => Set.univ) (δ := 1) zero_lt_one
    (fun n => (measure_univ : (Measure.infinitePi (fun _ : ℕ => μ)) Set.univ = 1).ge)
  obtain ⟨η,c,hm,_,hη⟩ := typical_law hTest hZ hk ht₀ ht₁ hfrac
  refine ⟨(η:Measure ℂ),?_,?_⟩
  · rw [← FiniteMeasure.ennreal_mass,← hm]
    simp
  intro f ε hε
  apply from_typical μ hS k (Y := fun n z => rootStatistic n t z f) _ ε hε
  intro Z' hZ'
  obtain ⟨ν,b,_,hlim,hν⟩ := typical_law hTest hZ' hk ht₀ ht₁ hfrac
  have he := unique_limit hν hη
  subst ν
  apply (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f).congr
  intro n
  exact (stat_int n t (Z' n) f).symm

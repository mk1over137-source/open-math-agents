import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-! Gaussian velocities damp the collisionless reference at every positive frequency. -/
-- Credit: @bigdegenenergy

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4

open OMA.S_mo_463063
open Set MeasureTheory ProbabilityTheory

open private phase box canonical averageMode frequency normalize_isFiniteMeasure from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open private tuned canonical_mass from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
open private freeMode from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

private abbrev Conf (m : ℕ) := EuclideanSpace ℝ (Fin m × Fin 2)

-- Canonical velocity coordinates have the standard real Gaussian law.
private lemma gaussian_coord {m : ℕ} (p : Fin m × Fin 2) :
    MeasurePreserving (fun v : Conf m => v p) (stdGaussian (Conf m)) (gaussianReal 0 1) := by
  have hp : Measurable (fun v : Conf m => v p) := (PiLp.continuous_apply 2 _ p).measurable
  refine ⟨hp, ?_⟩
  have hLp : Measurable (WithLp.toLp 2 : (Fin m × Fin 2 → ℝ) → Conf m) :=
    (MeasurableEquiv.toLp 2 (Fin m × Fin 2 → ℝ)).measurable
  rw [← map_pi_eq_stdGaussian, Measure.map_map hp hLp]
  exact (measurePreserving_eval (fun _ : Fin m × Fin 2 => gaussianReal 0 1) p).map_eq

private lemma gaussian_trig (s : ℝ) :
    (∫ u, Real.cos (s * u) ∂gaussianReal 0 1) = Real.exp (-s ^ 2 / 2) ∧
    (∫ u, Real.sin (s * u) ∂gaussianReal 0 1) = 0 := by
  let f := fun u : ℝ => Complex.exp (((u * s : ℝ) : ℂ) * Complex.I)
  have hf : Integrable f (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop)
      (ae_of_all _ fun u => by simp [f, Complex.norm_exp])
  have hchar : (∫ u, f u ∂gaussianReal 0 1) = Complex.exp (-(s : ℂ) ^ 2 / 2) := by
    simpa [charFun_apply_real, f, mul_comm, neg_div] using
      (charFun_gaussianReal (μ := 0) (v := 1) s)
  have hcos := Complex.reCLM.integral_comp_comm hf
  have hsin := Complex.imCLM.integral_comp_comm hf
  rw [hchar] at hcos hsin
  constructor
  · simpa [f, mul_comm, ← Complex.ofReal_pow, Complex.exp_re] using hcos
  · simpa [f, mul_comm, ← Complex.ofReal_pow, Complex.exp_im] using hsin

private lemma gaussian_average {m : ℕ} (p : Fin m × Fin 2) (a t x : ℝ) :
    (∫ v : Conf m, Real.sin (a * (x + t * v p)) ∂stdGaussian (Conf m)) =
      Real.exp (-(a * t) ^ 2 / 2) * Real.sin (a * x) := by
  let μ := stdGaussian (Conf m)
  have hp := gaussian_coord p
  have hg (f : ℝ → ℝ) (hf : Continuous f) :
      (∫ v : Conf m, f (v p) ∂μ) = ∫ u, f u ∂gaussianReal 0 1 := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.measurable.aestronglyMeasurable]
  rw [hg (fun u => Real.sin (a * (x + t * u))) (by fun_prop)]
  have hx (u : ℝ) : Real.sin (a * (x + t * u)) =
      Real.sin (a * x) * Real.cos ((a * t) * u) +
        Real.cos (a * x) * Real.sin ((a * t) * u) := by
    rw [show a * (x + t * u) = a * x + (a * t) * u by ring, Real.sin_add]
  simp_rw [hx]
  have hi (g : ℝ → ℝ) (hm : Measurable g) (hb : ∀ u, |g u| ≤ 1) :
      Integrable g (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hb u)
  rw [integral_add
    ((hi _ (by fun_prop) (fun _ => Real.abs_cos_le_one _)).const_mul _)
    ((hi _ (by fun_prop) (fun _ => Real.abs_sin_le_one _)).const_mul _),
    integral_const_mul, integral_const_mul, (gaussian_trig (a * t)).1,
    (gaussian_trig (a * t)).2, mul_zero, add_zero, mul_comm]

private lemma free_integral {m : ℕ} (μ : Measure (Conf m)) [IsFiniteMeasure μ]
    (p : Fin m × Fin 2) (a t : ℝ) :
    (∫ z : Conf m × Conf m, Real.sin (a * (z.1 p + t * z.2 p))
      ∂μ.prod (stdGaussian (Conf m))) =
      Real.exp (-(a * t) ^ 2 / 2) * (∫ x, Real.sin (a * x p) ∂μ) := by
  let f := fun z : Conf m × Conf m => Real.sin (a * (z.1 p + t * z.2 p))
  have hi : Integrable f (μ.prod (stdGaussian (Conf m))) :=
    (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop)
      (ae_of_all _ fun z => by simpa [f, Real.norm_eq_abs] using Real.abs_sin_le_one _)
  rw [integral_prod _ hi]
  simp_rw [f, gaussian_average p a t, integral_const_mul]


private lemma gaussian_free_mode {m : ℕ} (μ : Measure (Conf m)) [IsFiniteMeasure μ]
    (a t : ℝ) :
    (∫ z : Conf m × Conf m, averageMode a (z.1 + t • z.2)
      ∂μ.prod (stdGaussian (Conf m))) =
      Real.exp (-(a * t) ^ 2 / 2) * (∫ x, averageMode a x ∂μ) := by
  unfold averageMode
  have hi (i : Fin m) :
      Integrable (fun z : Conf m × Conf m =>
        Real.sin (a * (z.1 (i, 0) + t * z.2 (i, 0)))) (μ.prod (stdGaussian (Conf m))) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
  have hx (i : Fin m) : Integrable (fun x : Conf m => Real.sin (a * x (i, 0))) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [integral_div, integral_div, integral_finsetSum _ (fun i _ => hi i),
    integral_finsetSum _ (fun i _ => hx i)]
  simp_rw [free_integral μ, ← Finset.mul_sum, mul_div_assoc]

private lemma gaussian_free_mode_bound {m : ℕ} (hm : 0 < m) (μ : Measure (Conf m))
    [IsFiniteMeasure μ] (hμ : μ.real univ ≤ 1) (a t : ℝ) :
    |∫ z : Conf m × Conf m, averageMode a (z.1 + t • z.2)
      ∂μ.prod (stdGaussian (Conf m))| ≤ Real.exp (-(a * t) ^ 2 / 2) := by
  rw [gaussian_free_mode, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  have hbound (x : Conf m) : ‖averageMode a x‖ ≤ 1 := by
    unfold averageMode
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
      div_le_iff₀ (Nat.cast_pos.mpr hm), one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => Real.abs_sin_le_one (a * x (i, 0)))
  have hint : |∫ x, averageMode a x ∂μ| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hbound)).trans (by simpa using hμ)
  simpa using mul_le_mul_of_nonneg_left hint (Real.exp_nonneg (-(a * t) ^ 2 / 2))

private lemma gaussian_uniform_decay {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    ∃ L ≥ (0 : ℝ), ∀ b t : ℝ, a ≤ b → L ≤ t → Real.exp (-(b * t) ^ 2 / 2) ≤ η := by
  let L : ℝ := (1 + 2 / η) / a
  have hL : 0 ≤ L := by positivity
  refine ⟨L, hL, fun b t hb ht => ?_⟩
  have ht0 : 0 ≤ t := hL.trans ht
  have hb0 : 0 ≤ b := ha.le.trans hb
  have hbT : 1 + 2 / η ≤ b * t := by
    calc
      _ = a * L := by dsimp [L]; rw [mul_div_cancel₀ _ ha.ne']
      _ ≤ a * t := mul_le_mul_of_nonneg_left ht ha.le
      _ ≤ b * t := mul_le_mul_of_nonneg_right hb ht0
  have hBt1 : 1 ≤ b * t := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hη]
  have hsq : b * t ≤ (b * t) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hBt1) (mul_nonneg hb0 ht0)]
  have hsmall : η⁻¹ ≤ (b * t) ^ 2 / 2 := by
    rw [← one_div]
    linarith only [hbT, hsq, show (2 : ℝ) / η = 2 * (1 / η) by ring]
  rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hη]
  exact hsmall.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

private lemma main : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro k η hη
  have ha : 0 < frequency k := by unfold frequency; positivity
  obtain ⟨L, hL, hdecay⟩ := gaussian_uniform_decay ha hη
  refine ⟨L, hL, ?_⟩
  intro r ε m t hm hε hεhalf ht
  let μ := normalize (volume.restrict
    {x : Config m | Admissible (box r) ε x ∧ ∀ i, x (i, 0) ≤ -ε})
  haveI : IsFiniteMeasure μ := normalize_isFiniteMeasure _
  have hμ : μ.real univ ≤ 1 := by
    have h := canonical_mass m (box r) ε
    change (μ.prod (stdGaussian (Config m))).real univ ≤ 1 at h
    have hgauss : (stdGaussian (Config m)) univ = 1 := measure_univ
    rw [measureReal_def, ← univ_prod_univ, Measure.prod_prod, hgauss, mul_one] at h
    exact h
  have hTune : frequency k ≤ tuned k ε := by
    unfold tuned
    apply (le_div_iff₀ (by linarith : 0 < 1 - ε)).mpr
    nlinarith [mul_nonneg ha.le hε]
  exact (gaussian_free_mode_bound hm μ hμ (tuned k ε) t).trans (hdecay _ t hTune ht)

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4.main

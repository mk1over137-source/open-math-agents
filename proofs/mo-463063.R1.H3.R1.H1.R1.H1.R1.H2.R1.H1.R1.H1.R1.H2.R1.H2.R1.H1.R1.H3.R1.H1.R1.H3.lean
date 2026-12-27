import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

section PartCore

-- Credit: @bigdegenenergy


-- Credit: @bigdegenenergy

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2
open Set MeasureTheory
open scoped Interval InnerProductSpace

open private IsKinetic from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private collisionMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open private weakMode from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def e (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

lemma e_continuous : Continuous e := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

lemma e_self (θ : ℝ) : ⟪e θ, e θ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [e]

lemma e_shift (θ : ℝ) : e (θ + Real.pi) = -e θ := by
  ext i
  fin_cases i <;> simp [e, Real.cos_add_pi, Real.sin_add_pi]

/-- The exchange of the normal components of two velocities. -/
noncomputable def S (θ : ℝ) : Plane × Plane →ₗ[ℝ] Plane × Plane where
  toFun p := (p.1 - ⟪p.1 - p.2, e θ⟫_ℝ • e θ, p.2 + ⟪p.1 - p.2, e θ⟫_ℝ • e θ)
  map_add' p q := by
    ext1
    · simp only [Prod.fst_add, Prod.snd_add, inner_sub_left, inner_add_left]
      module
    · simp only [Prod.fst_add, Prod.snd_add, inner_sub_left, inner_add_left]
      module
  map_smul' c p := by
    ext1
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_sub_left, real_inner_smul_left,
        RingHom.id_apply]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_sub_left, real_inner_smul_left,
        RingHom.id_apply]
      module

lemma S_fst (θ : ℝ) (p : Plane × Plane) :
    (S θ p).1 = p.1 - ⟪p.1 - p.2, e θ⟫_ℝ • e θ := rfl

lemma S_snd (θ : ℝ) (p : Plane × Plane) :
    (S θ p).2 = p.2 + ⟪p.1 - p.2, e θ⟫_ℝ • e θ := rfl

lemma S_inner (θ : ℝ) (p : Plane × Plane) :
    ⟪(S θ p).1 - (S θ p).2, e θ⟫_ℝ = -⟪p.1 - p.2, e θ⟫_ℝ := by
  simp only [S_fst, S_snd, inner_sub_left, inner_add_left, real_inner_smul_left, e_self]
  ring

lemma S_S (θ : ℝ) : Function.Involutive (S θ) := by
  intro p
  ext1
  · rw [S_fst, S_inner, S_fst]
    module
  · rw [S_snd, S_inner, S_snd]
    module

lemma S_shift (θ : ℝ) (p : Plane × Plane) : S (θ + Real.pi) p = S θ p := by
  ext1
  · simp only [S_fst, e_shift, inner_neg_right]
    module
  · simp only [S_snd, e_shift, inner_neg_right]
    module

lemma involution_preserving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (L : E →ₗ[ℝ] E) (h : Function.Involutive L) :
    MeasurePreserving L μ μ := by
  have hL : L ∘ₗ L = LinearMap.id := LinearMap.ext h
  have hdet : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp, hL, LinearMap.det_id]
  have h0 : LinearMap.det L ≠ 0 := fun h0 => by simp [h0] at hdet
  have habs : |(LinearMap.det L)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.mp hdet with h1 | h1 <;> simp [h1]
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ h0, habs]
  simp

lemma S_energy (θ : ℝ) (p : Plane × Plane) :
    ‖(S θ p).1‖ ^ 2 + ‖(S θ p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have h := e_self θ
  simp only [← real_inner_self_eq_norm_sq, S_fst, S_snd, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h,
    real_inner_comm (e θ)]
  ring

noncomputable def B (θ : ℝ) (p : Plane × Plane) : ℝ := max ⟪p.1 - p.2, e θ⟫_ℝ 0

lemma S_continuous : Continuous fun q : (Plane × Plane) × ℝ => S q.2 q.1 := by
  have he := e_continuous
  simp only [S, LinearMap.coe_mk, AddHom.coe_mk]
  fun_prop

lemma B_continuous : Continuous fun q : (Plane × Plane) × ℝ => B q.2 q.1 := by
  have he := e_continuous
  unfold B
  fun_prop

lemma B_nonneg (θ : ℝ) (p : Plane × Plane) : 0 ≤ B θ p := le_max_right _ _

lemma e_norm (θ : ℝ) : ‖e θ‖ = 1 := by
  have h := e_self θ
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

lemma speed_le {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    x ≤ (1 + 1 / β) * Real.exp (β / 2 * x ^ 2) := by
  have h := Real.add_one_le_exp (β / 2 * x ^ 2)
  have h2 : x ≤ (1 + 1 / β) * (β / 2 * x ^ 2 + 1) := by
    have : (1 + 1 / β) * (β / 2 * x ^ 2 + 1) - x =
        (x - 1) ^ 2 / 2 + β / 2 * x ^ 2 + 1 / 2 + 1 / β := by
      field_simp
      ring
    have h3 : 0 < 1 / β := by positivity
    nlinarith [sq_nonneg (x - 1), mul_nonneg hβ.le (sq_nonneg x)]
  exact h2.trans (mul_le_mul_of_nonneg_left h (by positivity))

noncomputable def γ (β : ℝ) (v : Plane) : ℝ := Real.exp (-(β / 2) * ‖v‖ ^ 2)

noncomputable def K (A β : ℝ) : ℝ := 2 * (1 + 1 / β) * A ^ 2

lemma B_bound {β : ℝ} (hβ : 0 < β) (θ : ℝ) (p : Plane × Plane) :
    B θ p * Real.exp (-β * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ≤
      2 * (1 + 1 / β) * (γ β p.1 * γ β p.2) := by
  have hB : B θ p ≤ ‖p.1‖ + ‖p.2‖ := by
    refine max_le ?_ (by positivity)
    refine (real_inner_le_norm _ _).trans ?_
    rw [e_norm, mul_one]
    exact norm_sub_le _ _
  have h1 := speed_le hβ ‖p.1‖
  have h2 := speed_le hβ ‖p.2‖
  have g1 : 1 ≤ Real.exp (β / 2 * ‖p.1‖ ^ 2) := Real.one_le_exp (by positivity)
  have g2 : 1 ≤ Real.exp (β / 2 * ‖p.2‖ ^ 2) := Real.one_le_exp (by positivity)
  have hD : 0 < 1 + 1 / β := by positivity
  have h3 : ‖p.1‖ + ‖p.2‖ ≤ 2 * (1 + 1 / β) *
      (Real.exp (β / 2 * ‖p.1‖ ^ 2) * Real.exp (β / 2 * ‖p.2‖ ^ 2)) := by
    have h4 := mul_le_mul_of_nonneg_left g2 (Real.exp_pos (β / 2 * ‖p.1‖ ^ 2)).le
    have h5 := mul_le_mul_of_nonneg_right g1 (Real.exp_pos (β / 2 * ‖p.2‖ ^ 2)).le
    nlinarith [mul_le_mul_of_nonneg_left h4 hD.le, mul_le_mul_of_nonneg_left h5 hD.le]
  refine (mul_le_mul_of_nonneg_right (hB.trans h3) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, γ, γ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

lemma γ_integrable {β : ℝ} (hβ : 0 < β) : Integrable (γ β) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := ((β / 2 : ℝ) : ℂ)) (by simpa using hβ) 0 (0 : Plane)).norm
  convert h using 1
  ext v
  simp [γ, Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow]

/-- Admissible velocity profiles. -/
def Prof (A β : ℝ) (f : Plane → ℝ) : Prop :=
  Measurable f ∧ ∀ v, 0 ≤ f v ∧ f v ≤ A * Real.exp (-β * ‖v‖ ^ 2)

lemma pair_bound {A β : ℝ} (hβ : 0 < β) {f : Plane → ℝ} (hf : Prof A β f) (θ : ℝ)
    (p q : Plane × Plane) (h : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :
    0 ≤ B θ p * (f q.1 * f q.2) ∧ B θ p * (f q.1 * f q.2) ≤ K A β * (γ β p.1 * γ β p.2) := by
  have h1 := hf.2 q.1
  have h2 := hf.2 q.2
  refine ⟨mul_nonneg (B_nonneg _ _) (mul_nonneg h1.1 h2.1), ?_⟩
  have h3 : f q.1 * f q.2 ≤ A ^ 2 * Real.exp (-β * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
    refine (mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)).trans_eq ?_
    rw [← h, mul_add, Real.exp_add]
    ring
  refine (mul_le_mul_of_nonneg_left h3 (B_nonneg _ _)).trans ?_
  have h4 := mul_le_mul_of_nonneg_left (B_bound hβ θ p) (sq_nonneg A)
  unfold K
  linarith

noncomputable def ν : Measure ((Plane × Plane) × ℝ) :=
  (volume : Measure (Plane × Plane)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))

lemma dom_integrable {β : ℝ} (hβ : 0 < β) (C : ℝ) :
    Integrable (fun q : (Plane × Plane) × ℝ => C * (γ β q.1.1 * γ β q.1.2)) ν := by
  have h : Integrable (fun p : Plane × Plane => γ β p.1 * γ β p.2) volume := by
    rw [Measure.volume_eq_prod]
    exact (γ_integrable hβ).mul_prod (γ_integrable hβ)
  exact (h.comp_fst _).const_mul C

lemma joint_integrable {A β : ℝ} (hβ : 0 < β) {f φ : Plane → ℝ} (hf : Prof A β f)
    (hφ : Measurable φ) (hφ1 : ∀ v, |φ v| ≤ 1) {P Q : (Plane × Plane) × ℝ → Plane × Plane}
    (hP : Measurable P) (hQ : Measurable Q)
    (hE : ∀ q, ‖(Q q).1‖ ^ 2 + ‖(Q q).2‖ ^ 2 = ‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2) :
    Integrable (fun q => φ (P q).1 * (B q.2 q.1 * (f (Q q).1 * f (Q q).2))) ν := by
  refine (dom_integrable hβ (K A β)).mono' ?_ (ae_of_all _ fun q => ?_)
  · exact ((hφ.comp hP.fst).mul (B_continuous.measurable.mul
      ((hf.1.comp hQ.fst).mul (hf.1.comp hQ.snd)))).aestronglyMeasurable
  · have h := pair_bound hβ hf q.2 q.1 (Q q) (hE q)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h.1]
    exact (mul_le_of_le_one_left h.1 (hφ1 _)).trans h.2

noncomputable def coll (f : Plane → ℝ) (v : Plane) : ℝ :=
  ∫ w : Plane, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
    max ⟪v - w, e θ⟫_ℝ 0 *
      (f (v - ⟪v - w, e θ⟫_ℝ • e θ) * f (w + ⟪v - w, e θ⟫_ℝ • e θ) - f v * f w)

lemma iterated {G : (Plane × Plane) × ℝ → ℝ} (hG : Integrable G ν) :
    ∫ q, G q ∂ν = ∫ v : Plane, ∫ w : Plane, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), G ((v, w), θ) := by
  unfold ν at hG ⊢
  rw [integral_prod _ hG, Measure.volume_eq_prod]
  exact integral_prod _ hG.integral_prod_left

/-- The weak form of the collision operator at one point of space. -/
lemma velocity_weak {A β : ℝ} (hβ : 0 < β) {f φ : Plane → ℝ} (hf : Prof A β f)
    (hφ : Measurable φ) (hφ1 : ∀ v, |φ v| ≤ 1) :
    ∫ v, φ v * coll f v = ∫ v : Plane, ∫ w : Plane, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
      max ⟪v - w, e θ⟫_ℝ 0 * (f v * f w) * (φ (v - ⟪v - w, e θ⟫_ℝ • e θ) - φ v) := by
  have hSm : Measurable fun q : (Plane × Plane) × ℝ => S q.2 q.1 := S_continuous.measurable
  have hGa := joint_integrable hβ hf hφ hφ1 measurable_fst hSm (fun q => S_energy q.2 q.1)
  have hLo := joint_integrable hβ hf hφ hφ1 measurable_fst measurable_fst (fun _ => rfl)
  have hGb := joint_integrable hβ hf hφ hφ1 hSm measurable_fst (fun _ => rfl)
  have hswap : (∫ q, φ q.1.1 * (B q.2 q.1 * (f (S q.2 q.1).1 * f (S q.2 q.1).2)) ∂ν) =
      ∫ q, φ (S q.2 q.1).1 * (B q.2 q.1 * (f q.1.1 * f q.1.2)) ∂ν := by
    unfold ν at hGa hGb ⊢
    rw [integral_prod_symm _ hGa, integral_prod_symm _ hGb]
    let h (θ : ℝ) : ℝ := ∫ p : Plane × Plane, φ (S θ p).1 * (B θ p * (f p.1 * f p.2))
    have hstep (θ : ℝ) : (∫ p : Plane × Plane,
        φ p.1 * (B θ p * (f (S θ p).1 * f (S θ p).2))) = h (θ + Real.pi) := by
      have hm : Measurable (S θ) := (S θ).continuous_of_finiteDimensional.measurable
      have hhaar : (volume : Measure (Plane × Plane)).IsAddHaarMeasure := by
        rw [Measure.volume_eq_prod]
        infer_instance
      have hmp : MeasurePreserving (S θ) volume volume :=
        involution_preserving volume (S θ) (S_S θ)
      rw [← hmp.integral_comp (MeasurableEquiv.ofInvolutive (S θ) (S_S θ) hm).measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      rw [S_S θ p, S_shift]
      congr 2
      unfold B
      rw [S_inner, e_shift, inner_neg_right]
    have hper : Function.Periodic h (2 * Real.pi) := by
      intro θ
      have h1 (p : Plane × Plane) : S (θ + 2 * Real.pi) p = S θ p := by
        rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, S_shift, S_shift]
      have h2 : e (θ + 2 * Real.pi) = e θ := by
        rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, e_shift, e_shift, neg_neg]
      simp only [h, h1, B, h2]
    simp_rw [hstep]
    change (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), h (θ + Real.pi)) =
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), h θ
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [← intervalIntegral.integral_of_le h2pi, ← intervalIntegral.integral_of_le h2pi,
      intervalIntegral.integral_comp_add_right h Real.pi, zero_add, add_comm (2 * Real.pi)]
    have hq := hper.intervalIntegral_add_eq Real.pi 0
    rwa [zero_add] at hq
  have hL := iterated (hGa.sub hLo)
  have hR := iterated (hGb.sub hLo)
  have hmid := (integral_sub hGa hLo).trans
    ((congrArg (· - _) hswap).trans (integral_sub hGb hLo).symm)
  refine Eq.trans ?_ ((hL.symm.trans hmid).trans hR |>.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    unfold coll
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [Pi.sub_apply, B, S_fst, S_snd]
    ring
  · refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun w =>
      integral_congr_ae (ae_of_all _ fun θ => ?_)))
    simp only [Pi.sub_apply, B, S_fst]
    ring

/-! Shift along the free flight in the unfolded box -/

lemma half_period {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {b : ℝ}
    {σ : X → X} (hσ : MeasurePreserving σ μ μ) (hσe : MeasurableEmbedding σ)
    {h : ℝ → X → ℝ} (hh : Measurable fun p : ℝ × X => h p.1 p.2) {U : X → ℝ}
    (hU : Integrable U μ) (hb : ∀ y x, |h y x| ≤ U x)
    (hr : ∀ y x, h (2 * b - y) (σ x) = h y x) :
    ∫ x, (∫ y in (-b)..(3 * b), h y x) ∂μ = 2 * ∫ x, (∫ y in (-b)..b, h y x) ∂μ := by
  have hint (g : ℝ → ℝ) (hg : Measurable g) (x : X) (hgb : ∀ y, |g y| ≤ U x) (S T : ℝ) :
      IntervalIntegrable g volume S T := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (C := U x) (by simp [uIoc])).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hgb y))
  have hslice (x : X) : Measurable fun y => h y x := hh.comp (measurable_id.prodMk measurable_const)
  have hI (g : ℝ → X → ℝ) (hg : Measurable fun p : ℝ × X => g p.1 p.2)
      (hgb : ∀ y x, |g y x| ≤ U x) : Integrable (fun x => ∫ y in (-b)..b, g y x) μ := by
    refine (hU.mul_const |b - -b|).mono' ?_ (ae_of_all _ fun x => ?_)
    · simp only [intervalIntegral]
      have hm : Measurable fun p : X × ℝ => g p.2 p.1 := hg.comp measurable_swap
      exact (hm.stronglyMeasurable.integral_prod_right'.sub
        hm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · exact intervalIntegral.norm_integral_le_of_norm_le_const fun y _ =>
        (Real.norm_eq_abs _).trans_le (hgb y x)
  have hsplit (x : X) : (∫ y in (-b)..(3 * b), h y x) =
      (∫ y in (-b)..b, h y x) + ∫ y in (-b)..b, h (2 * b - y) x := by
    rw [intervalIntegral.integral_comp_sub_left (fun y => h y x) (2 * b),
      show 2 * b - b = b by ring, show 2 * b - -b = 3 * b by ring]
    exact (intervalIntegral.integral_add_adjacent_intervals (hint _ (hslice x) x (hb · x) _ _)
      (hint _ (hslice x) x (hb · x) _ _)).symm
  have hh' : Measurable fun p : ℝ × X => h (2 * b - p.1) p.2 :=
    hh.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hrefl : ∫ x, (∫ y in (-b)..b, h (2 * b - y) x) ∂μ = ∫ x, (∫ y in (-b)..b, h y x) ∂μ := by
    rw [← hσ.integral_comp hσe]
    simp_rw [hr]
  simp_rw [hsplit]
  rw [integral_add (hI h hh hb) (hI (fun y x => h (2 * b - y) x) hh' fun y x => hb _ _), hrefl]
  ring

lemma shift_one {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {b : ℝ}
    {σ : X → X} (hσ : MeasurePreserving σ μ μ) (hσe : MeasurableEmbedding σ)
    {s : X → ℝ} (hs : Measurable s) (hsσ : ∀ x, s (σ x) = -s x)
    {g : ℝ → X → ℝ} (hg : Measurable fun p : ℝ × X => g p.1 p.2) {U : X → ℝ}
    (hU : Integrable U μ) (hb : ∀ y x, |g y x| ≤ U x)
    (hr : ∀ y x, g (2 * b - y) (σ x) = g y x) (hp : ∀ y x, g (y + 4 * b) x = g y x) :
    ∫ x, (∫ y in (-b)..b, g (y + s x) x) ∂μ = ∫ x, (∫ y in (-b)..b, g y x) ∂μ := by
  have h₁ := half_period (b := b) hσ hσe (h := fun y x => g (y + s x) x)
    (hg.comp ((measurable_fst.add (hs.comp measurable_snd)).prodMk measurable_snd)) hU
    (fun y x => hb _ _) (fun y x => by
      rw [hsσ, show 2 * b - y + -s x = 2 * b - (y + s x) by ring, hr])
  have h₂ := half_period (b := b) hσ hσe hg hU hb hr
  have h₃ (x : X) : (∫ y in (-b)..(3 * b), g (y + s x) x) = ∫ y in (-b)..(3 * b), g y x := by
    have hper : Function.Periodic (fun y => g y x) (4 * b) := fun y => hp y x
    rw [intervalIntegral.integral_comp_add_right (fun y => g y x) (s x)]
    have h := hper.intervalIntegral_add_eq (-b + s x) (-b)
    rw [show -b + s x + 4 * b = 3 * b + s x by ring, show -b + 4 * b = 3 * b by ring] at h
    exact h
  simp_rw [h₃] at h₁
  linarith

noncomputable def reflectPos (d : Fin 2) (a : ℝ) (x : Plane) : Plane :=
  x + (2 * (a - x d)) • EuclideanSpace.single d (1 : ℝ)

noncomputable def reflectVel (d : Fin 2) (v : Plane) : Plane :=
  v - (2 * v d) • EuclideanSpace.single d (1 : ℝ)

noncomputable def velMap (d : Fin 2) : Plane →ₗ[ℝ] Plane where
  toFun := reflectVel d
  map_add' v w := by
    simp only [reflectVel, PiLp.add_apply]
    module
  map_smul' c v := by
    simp only [reflectVel, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

lemma vel_same (d : Fin 2) (v : Plane) : reflectVel d v d = -v d := by
  simp [reflectVel]; ring

lemma vel_ne {d i : Fin 2} (h : i ≠ d) (v : Plane) : reflectVel d v i = v i := by
  simp [reflectVel, h]

lemma vel_inv (d : Fin 2) : Function.Involutive (reflectVel d) := by
  intro v
  ext i
  by_cases h : i = d
  · subst h; rw [vel_same, vel_same, neg_neg]
  · rw [vel_ne h, vel_ne h]

lemma vel_continuous (d : Fin 2) : Continuous (reflectVel d) :=
  (velMap d).continuous_of_finiteDimensional

lemma vel_preserving (d : Fin 2) : MeasurePreserving (reflectVel d) :=
  involution_preserving volume (velMap d) (vel_inv d)

lemma vel_embedding (d : Fin 2) : MeasurableEmbedding (reflectVel d) :=
  (MeasurableEquiv.ofInvolutive _ (vel_inv d) (vel_continuous d).measurable).measurableEmbedding

lemma vel_norm (d : Fin 2) (v : Plane) : ‖reflectVel d v‖ = ‖v‖ := by
  have h : ‖reflectVel d v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    fin_cases d
    · simp [vel_same, vel_ne]
    · simp [vel_same, vel_ne]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

noncomputable def pt (a b : ℝ) : Plane := !₂[a, b]

lemma pt_measurable : Measurable fun z : ℝ × ℝ => pt z.1 z.2 := by
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)).measurable
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

noncomputable def coords : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma coords_preserving : MeasurePreserving coords :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

lemma coords_apply (v : Plane) : coords v = (v 0, v 1) := rfl

lemma pt_coords (x : Plane) : pt (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl

noncomputable def seg (b : ℝ) : Measure ℝ := volume.restrict (Ioc (-b) b)

lemma seg_finite (b : ℝ) : IsFiniteMeasure (seg b) :=
  ⟨by simp [seg]⟩

lemma rect_integral (r : ℝ) (h : Plane → ℝ) :
    ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, h x =
      ∫ z, h (pt z.1 z.2) ∂((seg 1).prod (seg r)) := by
  have hrect : {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r} =
      coords ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-r) r) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, coords_apply, mem_prod, mem_Icc, abs_le]
  rw [hrect]
  have h1 : (∫ x in coords ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-r) r), h x) =
      ∫ x in coords ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-r) r), h (pt (coords x).1 (coords x).2) := by
    simp only [coords_apply, pt_coords]
  rw [h1, coords_preserving.setIntegral_preimage_emb coords.measurableEmbedding
    (fun z => h (pt z.1 z.2)), Measure.volume_eq_prod, ← Measure.prod_restrict]
  unfold seg
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := (-1 : ℝ)) (b := 1)),
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := -r) (b := r))]

section Box

variable {r : ℝ} {Φ : Plane → Plane → ℝ} {W : Plane → ℝ}

lemma slab_integrable {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) [IsFiniteMeasure ρ]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {U : X → ℝ} (hU : Integrable U μ)
    {G : Y × X → ℝ} (hG : Measurable G) (hb : ∀ p, |G p| ≤ U p.2) : Integrable G (ρ.prod μ) :=
  (hU.comp_snd ρ).mono' hG.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hb p))

lemma box_first (hr : 0 < r) (hΦ : Measurable fun p : Plane × Plane => Φ p.1 p.2)
    (hW : Integrable W) (hb : ∀ x v, |Φ x v| ≤ W v) :
    ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v, Φ x v =
      ∫ q : ℝ × Plane, (∫ y in (-1 : ℝ)..1, Φ (pt y q.1) q.2) ∂((seg r).prod volume) := by
  have := seg_finite 1
  have := seg_finite r
  have hj : Integrable (fun p : (ℝ × ℝ) × Plane => Φ (pt p.1.1 p.1.2) p.2)
      (((seg 1).prod (seg r)).prod volume) :=
    slab_integrable _ hW (hΦ.comp ((pt_measurable.comp measurable_fst).prodMk measurable_snd))
      fun p => hb _ _
  have hk : Integrable (fun p : ℝ × ℝ × Plane => Φ (pt p.1 p.2.1) p.2.2)
      ((seg 1).prod ((seg r).prod volume)) :=
    slab_integrable _ (hW.comp_snd (seg r)) (hΦ.comp ((pt_measurable.comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)) fun p => hb _ _
  rw [rect_integral, integral_prod_symm _ hj.integral_prod_left]
  simp_rw [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
  change _ = ∫ q : ℝ × Plane, (∫ y, Φ (pt y q.1) q.2 ∂(seg 1)) ∂((seg r).prod volume)
  rw [integral_prod _ hk.integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
  exact integral_integral_swap (slab_integrable (seg 1) hW
    (hΦ.comp ((pt_measurable.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd))
    fun p => hb _ _)

lemma box_second (hr : 0 < r) (hΦ : Measurable fun p : Plane × Plane => Φ p.1 p.2)
    (hW : Integrable W) (hb : ∀ x v, |Φ x v| ≤ W v) :
    ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v, Φ x v =
      ∫ q : ℝ × Plane, (∫ y in (-r)..r, Φ (pt q.1 y) q.2) ∂((seg 1).prod volume) := by
  have := seg_finite 1
  have := seg_finite r
  have hj : Integrable (fun p : (ℝ × ℝ) × Plane => Φ (pt p.1.1 p.1.2) p.2)
      (((seg 1).prod (seg r)).prod volume) :=
    slab_integrable _ hW (hΦ.comp ((pt_measurable.comp measurable_fst).prodMk measurable_snd))
      fun p => hb _ _
  have hk : Integrable (fun p : ℝ × ℝ × Plane => Φ (pt p.2.1 p.1) p.2.2)
      ((seg r).prod ((seg 1).prod volume)) :=
    slab_integrable _ (hW.comp_snd (seg 1)) (hΦ.comp ((pt_measurable.comp
      (measurable_snd.fst.prodMk measurable_fst)).prodMk measurable_snd.snd)) fun p => hb _ _
  rw [rect_integral, integral_prod _ hj.integral_prod_left]
  simp_rw [intervalIntegral.integral_of_le (show -r ≤ r by linarith)]
  change _ = ∫ q : ℝ × Plane, (∫ y, Φ (pt q.1 y) q.2 ∂(seg r)) ∂((seg 1).prod volume)
  rw [integral_prod _ hk.integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
  exact integral_integral_swap (slab_integrable (seg r) hW
    (hΦ.comp ((pt_measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
    fun p => hb _ _)

lemma refl_pt_zero (a y x₁ : ℝ) : reflectPos 0 a (pt y x₁) = pt (2 * a - y) x₁ := by
  ext i
  fin_cases i
  · simp [reflectPos, pt]; ring
  · simp [reflectPos, pt]

lemma refl_pt_one (a y x₀ : ℝ) : reflectPos 1 a (pt x₀ y) = pt x₀ (2 * a - y) := by
  ext i
  fin_cases i
  · simp [reflectPos, pt]
  · simp [reflectPos, pt]; ring

lemma vel_prod (b : ℝ) (d : Fin 2) :
    MeasurePreserving (fun q : ℝ × Plane => (q.1, reflectVel d q.2)) ((seg b).prod volume)
      ((seg b).prod volume) ∧
      MeasurableEmbedding (fun q : ℝ × Plane => (q.1, reflectVel d q.2)) := by
  have := seg_finite b
  exact ⟨(MeasurePreserving.id (seg b)).prod (vel_preserving d),
    MeasurableEmbedding.id.prodMap (vel_embedding d)⟩

/-- Free flight preserves the integral of a specular function over the box. -/
lemma box_shift (hr : 0 < r) (hΦ : Measurable fun p : Plane × Plane => Φ p.1 p.2)
    (hW : Integrable W) (hb : ∀ x v, |Φ x v| ≤ W v)
    (hs : ∀ x v, ∀ d : Fin 2, ∀ a : ℝ, |a| = (if d = 0 then 1 else r) →
      Φ (reflectPos d a x) (reflectVel d v) = Φ x v) (τ : ℝ) :
    ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v, Φ (x + τ • v) v =
      ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v, Φ x v := by
  have := seg_finite 1
  have := seg_finite r
  have hc (i : Fin 2) : Measurable fun v : Plane => v i :=
    (EuclideanSpace.proj i).continuous.measurable
  have hs0 (y x₁ : ℝ) (v : Plane) : Φ (pt (2 * 1 - y) x₁) (reflectVel 0 v) = Φ (pt y x₁) v := by
    rw [← refl_pt_zero]; exact hs _ _ 0 1 (by simp)
  have hs0' (y x₁ : ℝ) (v : Plane) : Φ (pt (2 * -1 - y) x₁) (reflectVel 0 v) = Φ (pt y x₁) v := by
    rw [← refl_pt_zero]; exact hs _ _ 0 (-1) (by simp)
  have hs1 (y x₀ : ℝ) (v : Plane) : Φ (pt x₀ (2 * r - y)) (reflectVel 1 v) = Φ (pt x₀ y) v := by
    rw [← refl_pt_one]; exact hs _ _ 1 r (by simp [abs_of_pos hr])
  have hs1' (y x₀ : ℝ) (v : Plane) : Φ (pt x₀ (2 * -r - y)) (reflectVel 1 v) = Φ (pt x₀ y) v := by
    rw [← refl_pt_one]; exact hs _ _ 1 (-r) (by simp [abs_of_pos hr])
  have hm₁ : Measurable fun p : Plane × Plane => Φ (p.1 + τ • p.2) p.2 :=
    hΦ.comp ((measurable_fst.add (measurable_snd.const_smul τ)).prodMk measurable_snd)
  have hm₂ : Measurable fun p : Plane × Plane => Φ (pt (p.1 0) (p.1 1 + τ * p.2 1)) p.2 :=
    hΦ.comp ((pt_measurable.comp (((hc 0).comp measurable_fst).prodMk
      (((hc 1).comp measurable_fst).add (((hc 1).comp measurable_snd).const_mul τ)))).prodMk
        measurable_snd)
  have hadd (x v : Plane) : x + τ • v = pt (x 0 + τ * v 0) (x 1 + τ * v 1) := by
    ext i
    fin_cases i <;> simp [pt]
  calc
    _ = ∫ q : ℝ × Plane, (∫ y in (-1 : ℝ)..1, Φ (pt y q.1 + τ • q.2) q.2)
        ∂((seg r).prod volume) :=
      box_first (Φ := fun x v => Φ (x + τ • v) v) hr hm₁ hW fun x v => hb _ _
    _ = ∫ q : ℝ × Plane, (∫ y in (-1 : ℝ)..1, Φ (pt y (q.1 + τ * q.2 1)) q.2)
        ∂((seg r).prod volume) := by
      have h := shift_one (b := 1) (vel_prod r 0).1 (vel_prod r 0).2
        (s := fun q : ℝ × Plane => τ * q.2 0) (((hc 0).comp measurable_snd).const_mul τ)
        (fun q => by dsimp only; rw [vel_same]; ring)
        (g := fun y q => Φ (pt y (q.1 + τ * q.2 1)) q.2)
        (hΦ.comp ((pt_measurable.comp (measurable_fst.prodMk (measurable_snd.fst.add
          (((hc 1).comp measurable_snd.snd).const_mul τ)))).prodMk measurable_snd.snd))
        (hW.comp_snd (seg r)) (fun y q => hb _ _)
        (fun y q => by dsimp only; rw [vel_ne (by decide), hs0])
        (fun y q => by
          dsimp only
          rw [← hs0' y, ← hs0 (2 * -1 - y), vel_inv]
          congr 2
          ring)
      rw [← h]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [hadd]
      rfl
    _ = ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v, Φ (pt (x 0) (x 1 + τ * v 1)) v :=
      (box_first (Φ := fun x v => Φ (pt (x 0) (x 1 + τ * v 1)) v) hr hm₂ hW
        fun x v => hb _ _).symm
    _ = ∫ q : ℝ × Plane, (∫ y in (-r)..r, Φ (pt q.1 (y + τ * q.2 1)) q.2)
        ∂((seg 1).prod volume) :=
      box_second (Φ := fun x v => Φ (pt (x 0) (x 1 + τ * v 1)) v) hr hm₂ hW fun x v => hb _ _
    _ = ∫ q : ℝ × Plane, (∫ y in (-r)..r, Φ (pt q.1 y) q.2) ∂((seg 1).prod volume) :=
      shift_one (b := r) (vel_prod 1 1).1 (vel_prod 1 1).2
        (s := fun q : ℝ × Plane => τ * q.2 1) (((hc 1).comp measurable_snd).const_mul τ)
        (fun q => by dsimp only; rw [vel_same]; ring)
        (g := fun y q => Φ (pt q.1 y) q.2)
        (hΦ.comp ((pt_measurable.comp (measurable_snd.fst.prodMk measurable_fst)).prodMk
          measurable_snd.snd))
        (hW.comp_snd (seg 1)) (fun y q => hb _ _) (fun y q => hs1 _ _ _)
        (fun y q => by
          rw [← hs1' y, ← hs1 (2 * -r - y), vel_inv]
          congr 2
          ring)
    _ = _ := (box_second hr hΦ hW hb).symm

end Box
/-! The collision operator under reflections, and its size -/

lemma vel_e (d : Fin 2) : ∃ κ : ℝ, ∀ θ, reflectVel d (e θ) = e (κ - θ) := by
  fin_cases d
  · refine ⟨Real.pi, fun θ => ?_⟩
    ext i
    fin_cases i
    · simp [reflectVel, e, Real.cos_pi_sub]; ring
    · simp [reflectVel, e, Real.sin_pi_sub]
  · refine ⟨0, fun θ => ?_⟩
    ext i
    fin_cases i
    · simp [reflectVel, e]
    · simp [reflectVel, e]; ring

lemma vel_inner (d : Fin 2) (v w : Plane) :
    ⟪reflectVel d v, reflectVel d w⟫_ℝ = ⟪v, w⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  fin_cases d
  · simp [vel_same, vel_ne]
  · simp [vel_same, vel_ne]

lemma coll_reflect {f f' : Plane → ℝ} (d : Fin 2) (h : ∀ u, f' (reflectVel d u) = f u)
    (v : Plane) : coll f' (reflectVel d v) = coll f v := by
  obtain ⟨κ, hκ⟩ := vel_e d
  have hsub (a b : Plane) : reflectVel d a - reflectVel d b = reflectVel d (a - b) :=
    ((velMap d).map_sub a b).symm
  have hadd (a b : Plane) : reflectVel d a + reflectVel d b = reflectVel d (a + b) :=
    ((velMap d).map_add a b).symm
  have hsmul (c : ℝ) (a : Plane) : c • reflectVel d a = reflectVel d (c • a) :=
    ((velMap d).map_smul c a).symm
  have he (θ : ℝ) : e θ = reflectVel d (e (κ - θ)) := by
    rw [hκ, sub_sub_cancel]
  unfold coll
  rw [← (vel_preserving d).integral_comp (vel_embedding d)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  let H (θ : ℝ) : ℝ := max ⟪v - w, e θ⟫_ℝ 0 *
      (f (v - ⟪v - w, e θ⟫_ℝ • e θ) * f (w + ⟪v - w, e θ⟫_ℝ • e θ) - f v * f w)
  have hH (θ : ℝ) : max ⟪reflectVel d v - reflectVel d w, e θ⟫_ℝ 0 *
      (f' (reflectVel d v - ⟪reflectVel d v - reflectVel d w, e θ⟫_ℝ • e θ) *
        f' (reflectVel d w + ⟪reflectVel d v - reflectVel d w, e θ⟫_ℝ • e θ) -
        f' (reflectVel d v) * f' (reflectVel d w)) = H (κ - θ) := by
    rw [he θ, hsub, vel_inner, hsmul, hsub, hadd, h, h, h, h]
  simp_rw [hH]
  change _ = ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), H θ
  have hper : Function.Periodic H (2 * Real.pi) := by
    intro θ
    have h2 : e (θ + 2 * Real.pi) = e θ := by
      rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, e_shift, e_shift, neg_neg]
    simp only [H, h2]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← intervalIntegral.integral_of_le h2pi, ← intervalIntegral.integral_of_le h2pi,
    intervalIntegral.integral_comp_sub_left H κ, sub_zero]
  have hq := hper.intervalIntegral_add_eq (κ - 2 * Real.pi) 0
  rwa [zero_add, sub_add_cancel] at hq

noncomputable def Cc (A β : ℝ) : ℝ := K A β * (∫ w, γ β w) * (2 * Real.pi)

lemma coll_bound {A β : ℝ} (hβ : 0 < β) {f : Plane → ℝ} (hf : Prof A β f) (v : Plane) :
    |coll f v| ≤ Cc A β * γ β v := by
  have hin (w : Plane) : ‖∫ θ in Ioc (0 : ℝ) (2 * Real.pi), max ⟪v - w, e θ⟫_ℝ 0 *
      (f (v - ⟪v - w, e θ⟫_ℝ • e θ) * f (w + ⟪v - w, e θ⟫_ℝ • e θ) - f v * f w)‖ ≤
      K A β * (γ β v * γ β w) * (2 * Real.pi) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (0 : ℝ) (2 * Real.pi)) (C := K A β * (γ β v * γ β w))
      (f := fun θ => max ⟪v - w, e θ⟫_ℝ 0 *
        (f (v - ⟪v - w, e θ⟫_ℝ • e θ) * f (w + ⟪v - w, e θ⟫_ℝ • e θ) - f v * f w))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) (fun θ _ => by
        have h1 := pair_bound hβ hf θ (v, w) (S θ (v, w)) (S_energy θ (v, w))
        have h2 := pair_bound hβ hf θ (v, w) (v, w) rfl
        simp only [B, S_fst, S_snd] at h1 h2
        rw [Real.norm_eq_abs, mul_sub, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    refine h.trans_eq ?_
    rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  unfold coll
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (((γ_integrable hβ).const_mul (K A β * γ β v)).mul_const (2 * Real.pi))
    (ae_of_all _ fun w => (hin w).trans_eq (by ring))).trans_eq ?_
  rw [integral_mul_const, integral_const_mul]
  unfold Cc
  ring

lemma coll_measurable {Y : Type*} [MeasurableSpace Y] {G : Y → Plane → ℝ}
    (hG : Measurable fun p : Y × Plane => G p.1 p.2) :
    Measurable fun p : Y × Plane => coll (G p.1) p.2 := by
  have he := e_continuous.measurable
  let α (q : ((Y × Plane) × Plane) × ℝ) : ℝ := ⟪q.1.1.2 - q.1.2, e q.2⟫_ℝ
  have hv : Measurable fun q : ((Y × Plane) × Plane) × ℝ => q.1.1.2 := measurable_fst.fst.snd
  have hw : Measurable fun q : ((Y × Plane) × Plane) × ℝ => q.1.2 := measurable_fst.snd
  have hy : Measurable fun q : ((Y × Plane) × Plane) × ℝ => q.1.1.1 := measurable_fst.fst.fst
  have hα : Measurable α := (hv.sub hw).inner (he.comp measurable_snd)
  have hαe : Measurable fun q => α q • e q.2 := hα.smul (he.comp measurable_snd)
  have h : Measurable fun q : ((Y × Plane) × Plane) × ℝ => max (α q) 0 *
      (G q.1.1.1 (q.1.1.2 - α q • e q.2) * G q.1.1.1 (q.1.2 + α q • e q.2) -
        G q.1.1.1 q.1.1.2 * G q.1.1.1 q.1.2) :=
    (hα.max measurable_const).mul (((hG.comp (hy.prodMk (hv.sub hαe))).mul
      (hG.comp (hy.prodMk (hw.add hαe)))).sub ((hG.comp (hy.prodMk hv)).mul
        (hG.comp (hy.prodMk hw))))
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))).integral_prod_right'.measurable

lemma wave_reflect (k : ℕ) {a : ℝ} (ha : |a| = 1) (y : ℝ) :
    Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (2 * a - y)) =
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * y) := by
  have h1 (y : ℝ) : Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (2 - y)) =
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * y) := by
    have h : (2 * (k : ℝ) + 1) * (Real.pi / 2) * (2 - y) =
        ((2 * k + 1 : ℕ) : ℝ) * Real.pi - (2 * (k : ℝ) + 1) * (Real.pi / 2) * y := by
      push_cast
      ring
    rw [h, Real.sin_nat_mul_pi_sub, pow_add, pow_mul]
    simp
  rcases (abs_eq zero_le_one).mp ha with h | h
  · rw [h, mul_one, h1]
  · rw [h, show (2 * (k : ℝ) + 1) * (Real.pi / 2) * (2 * -1 - y) =
      -((2 * (k : ℝ) + 1) * (Real.pi / 2) * (2 - -y)) by ring, Real.sin_neg, h1, mul_neg,
      Real.sin_neg, neg_neg]

lemma rect_finite (r : ℝ) :
    IsFiniteMeasure (volume.restrict {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  refine (measure_mono ?_).trans_lt
    (measure_closedBall_lt_top (μ := volume) (x := (0 : Plane)) (r := 1 + |r|))
  intro x hx
  have hx1 : |x 1| ≤ |r| := hx.2.trans (le_abs_self r)
  have hs : ‖x‖ ^ 2 = |x 0| ^ 2 + |x 1| ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  have h : ‖x‖ ≤ 1 + |r| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [abs_nonneg r, abs_nonneg (x 0), abs_nonneg (x 1), hx.1]
  simpa [Metric.mem_closedBall, dist_zero_right] using h

lemma fubini_mode {Q : ℝ → Plane → Plane → ℝ} {W : Plane → ℝ} (hW : Integrable W)
    (hQ : Measurable fun p : (ℝ × Plane) × Plane => Q p.1.1 p.1.2 p.2)
    (hQb : ∀ s x v, |Q s x v| ≤ W v) (r a t : ℝ) :
    (∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
      Real.sin (a * x 0) * ∫ s in Ioc 0 t, Q s (x - (t - s) • v) v) =
    ∫ s in Ioc 0 t, ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
      Real.sin (a * x 0) * Q s (x - (t - s) • v) v := by
  let ρ : Measure Plane := volume.restrict {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}
  let σ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hρ : IsFiniteMeasure ρ := rect_finite r
  have hσ : IsFiniteMeasure σ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hc (i : Fin 2) : Measurable fun v : Plane => v i :=
    (EuclideanSpace.proj i).continuous.measurable
  let N (q : (Plane × Plane) × ℝ) : ℝ :=
    Real.sin (a * q.1.1 0) * Q q.2 (q.1.1 - (t - q.2) • q.1.2) q.1.2
  have hNb (q : (Plane × Plane) × ℝ) : |N q| ≤ W q.1.2 := by
    dsimp only [N]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hQb _ _ _)
  have hNm : Measurable N := by
    have h1 : Measurable fun q : (Plane × Plane) × ℝ => Real.sin (a * q.1.1 0) :=
      Real.measurable_sin.comp (((hc 0).comp measurable_fst.fst).const_mul a)
    have h2 : Measurable fun q : (Plane × Plane) × ℝ =>
        ((q.2, q.1.1 - (t - q.2) • q.1.2), q.1.2) :=
      (measurable_snd.prodMk (measurable_fst.fst.sub
        ((measurable_const.sub measurable_snd).smul measurable_fst.snd))).prodMk measurable_fst.snd
    exact h1.mul (hQ.comp h2)
  have hN : Integrable N ((ρ.prod volume).prod σ) := by
    have hd : Integrable (fun q : (Plane × Plane) × ℝ => W q.1.2) ((ρ.prod volume).prod σ) :=
      Integrable.comp_fst (hW.comp_snd ρ) σ
    exact hd.mono' hNm.aestronglyMeasurable
      (ae_of_all _ fun q => (Real.norm_eq_abs (N q)).trans_le (hNb q))
  have h₁ : (∫ q, N q ∂((ρ.prod volume).prod σ)) =
      ∫ x, (∫ v : Plane, (∫ s, N ((x, v), s) ∂σ)) ∂ρ := by
    rw [integral_prod _ hN, integral_prod _ hN.integral_prod_left]
  have hslice (s : ℝ) : Integrable (fun p : Plane × Plane => N (p, s)) (ρ.prod volume) :=
    slab_integrable ρ hW (hNm.comp (measurable_id.prodMk measurable_const)) fun p => hNb (p, s)
  have h₂ : (∫ q, N q ∂((ρ.prod volume).prod σ)) =
      ∫ s, (∫ x, (∫ v : Plane, N ((x, v), s)) ∂ρ) ∂σ := by
    rw [integral_prod_symm _ hN]
    exact integral_congr_ae (ae_of_all _ fun s => integral_prod _ (hslice s))
  refine Eq.trans ?_ (h₁.symm.trans h₂)
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun v => ?_))
  exact (integral_const_mul _ _).symm

lemma shift_mode {r : ℝ} (hr : 0 < r) {q : Plane → Plane → ℝ} {W : Plane → ℝ}
    (hW : Integrable W) (hq : Measurable fun p : Plane × Plane => q p.1 p.2)
    (hqb : ∀ x v, |q x v| ≤ W v)
    (hs : ∀ x v, ∀ d : Fin 2, ∀ b : ℝ, |b| = (if d = 0 then 1 else r) →
      q (reflectPos d b x) (reflectVel d v) = q x v) (k : ℕ) (τ : ℝ) :
    (∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * x 0) * q (x - τ • v) v) =
    ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (x 0 + τ * v 0)) * q x v := by
  let a : ℝ := (2 * (k : ℝ) + 1) * (Real.pi / 2)
  have hc (i : Fin 2) : Measurable fun v : Plane => v i :=
    (EuclideanSpace.proj i).continuous.measurable
  let Φ (x v : Plane) : ℝ := Real.sin (a * (x 0 + τ * v 0)) * q x v
  have hΦ : Measurable fun p : Plane × Plane => Φ p.1 p.2 := by
    have h1 : Measurable fun p : Plane × Plane => Real.sin (a * (p.1 0 + τ * p.2 0)) :=
      Real.measurable_sin.comp ((((hc 0).comp measurable_fst).add
        (((hc 0).comp measurable_snd).const_mul τ)).const_mul a)
    exact h1.mul hq
  have hΦb (x v : Plane) : |Φ x v| ≤ W v := by
    dsimp only [Φ]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hqb _ _)
  have hinv : ∀ x v, ∀ d : Fin 2, ∀ b : ℝ, |b| = (if d = 0 then 1 else r) →
      Φ (reflectPos d b x) (reflectVel d v) = Φ x v := by
    intro x v d b hb
    dsimp only [Φ]
    rw [hs x v d b hb]
    congr 1
    by_cases hd : d = 0
    · subst hd
      have hb1 : |b| = 1 := by simpa using hb
      have hp : reflectPos 0 b x 0 = 2 * b - x 0 := by simp [reflectPos]; ring
      rw [hp, vel_same, show 2 * b - x 0 + τ * -v 0 = 2 * b - (x 0 + τ * v 0) by ring]
      exact wave_reflect k hb1 _
    · have hp : reflectPos d b x 0 = x 0 := by simp [reflectPos, Ne.symm hd]
      rw [hp, vel_ne (Ne.symm hd)]
  refine Eq.trans ?_ (box_shift hr hΦ hW hΦb hinv (-τ))
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun v => ?_))
  dsimp only [Φ]
  have h1 : x + -τ • v = x - τ • v := by module
  have h2 : (x + -τ • v) 0 + τ * v 0 = x 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h2, h1]

lemma weak_all {r c A β t : ℝ} (hr : 0 < r) (hβ : 0 < β) (k : ℕ)
    {F : ℝ → Plane → Plane → ℝ}
    (hm : Measurable fun p : ℝ × Plane × Plane => F p.1 p.2.1 p.2.2)
    (hF : ∀ s x v, 0 ≤ F s x v ∧ F s x v ≤ A * Real.exp (-β * ‖v‖ ^ 2))
    (hs : ∀ s x v, ∀ d : Fin 2, ∀ a : ℝ, |a| = (if d = 0 then 1 else r) →
      F s (reflectPos d a x) (reflectVel d v) = F s x v) :
    (∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * x 0) *
        ∫ s in Ioc 0 t, c * coll (F s (x - (t - s) • v)) v) =
    ∫ s in Ioc 0 t, ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane, ∫ w : Plane,
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        c * (max ⟪v - w, e θ⟫_ℝ 0 * (F s x v * F s x w)) *
          (Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) *
              (x 0 + (t - s) * (v - ⟪v - w, e θ⟫_ℝ • e θ) 0)) -
            Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (x 0 + (t - s) * v 0))) := by
  let W (v : Plane) : ℝ := |c| * (Cc A β * γ β v)
  have hW : Integrable W := ((γ_integrable hβ).const_mul _).const_mul _
  have hc (i : Fin 2) : Measurable fun v : Plane => v i :=
    (EuclideanSpace.proj i).continuous.measurable
  have hprof (s : ℝ) (x : Plane) : Prof A β (F s x) :=
    ⟨hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)), hF s x⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ → Plane → Plane → ℝ, ∀ s x v, Q s x v = c * coll (F s x) v :=
    ⟨fun s x v => c * coll (F s x) v, fun _ _ _ => rfl⟩
  have hQm : Measurable fun p : (ℝ × Plane) × Plane => Q p.1.1 p.1.2 p.2 := by
    simp only [hQdef]
    exact (coll_measurable (G := fun y : ℝ × Plane => F y.1 y.2)
      (hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).const_mul c
  have hQb (s : ℝ) (x v : Plane) : |Q s x v| ≤ W v := by
    rw [hQdef, abs_mul]
    exact mul_le_mul_of_nonneg_left (coll_bound hβ (hprof s x) v) (abs_nonneg c)
  have hQs (s : ℝ) : ∀ x v, ∀ d : Fin 2, ∀ b : ℝ, |b| = (if d = 0 then 1 else r) →
      Q s (reflectPos d b x) (reflectVel d v) = Q s x v := by
    intro x v d b hb
    rw [hQdef, hQdef, coll_reflect d (fun u => hs s x u d b hb)]
  have hQsm (s : ℝ) : Measurable fun p : Plane × Plane => Q s p.1 p.2 := by
    have h2 : Measurable fun p : Plane × Plane => ((s, p.1), p.2) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact hQm.comp h2
  simp only [← hQdef]
  rw [fubini_mode hW hQm hQb]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [shift_mode hr hW (hQsm s) (hQb s) (hQs s) k (t - s)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have hφ : Measurable fun v : Plane =>
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (x 0 + (t - s) * v 0)) :=
    Real.measurable_sin.comp ((((hc 0).const_mul (t - s)).const_add (x 0)).const_mul _)
  have hv := velocity_weak hβ (hprof s x) hφ (fun v => Real.abs_sin_le_one _)
  have hcomm (v : Plane) :
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (x 0 + (t - s) * v 0)) * Q s x v =
      c * (Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (x 0 + (t - s) * v 0)) *
        coll (F s x) v) := by
    rw [hQdef]
    ring
  simp_rw [hcomm]
  rw [integral_const_mul, hv]
  simp_rw [← integral_const_mul, ← mul_assoc]

theorem weak_form : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro r c A β hr hβ k F hF t ht
  let G (s : ℝ) : Plane → Plane → ℝ := F (max s 0)
  have hG (s : ℝ) (hs : s ∈ Ioc 0 t) : G s = F s := by
    dsimp only [G]
    rw [max_eq_left hs.1.le]
  have hpos (s : ℝ) : 0 ≤ max s 0 := le_max_right _ _
  have h := weak_all (c := c) (t := t) (F := G) hr hβ k
    (hF.1.comp ((measurable_fst.max measurable_const).prodMk measurable_snd))
    (fun s x v => ⟨hF.2.1 _ (hpos s) x v, hF.2.2.1 _ (hpos s) x v⟩)
    (fun s x v d a ha => hF.2.2.2.1 _ (hpos s) x v d a ha)
  have hl : collisionMode r c k F t =
      ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
        Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * x 0) *
          ∫ s in Ioc 0 t, c * coll (G s (x - (t - s) • v)) v := by
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun v => ?_))
    change Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * x 0)) *
      (∫ s in (0 : ℝ)..t, c * coll (F s (x - (t - s) • v)) v) = _
    rw [intervalIntegral.integral_of_le ht, ← mul_assoc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [hG s hs]
  rw [hl, h]
  unfold weakMode
  rw [intervalIntegral.integral_of_le ht]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  dsimp only
  rw [hG s hs]
  rfl


lemma S_swap (θ : ℝ) (p : Plane × Plane) :
    S θ p.swap = (S θ p).swap := by
  ext1
  · simp only [S_fst, Prod.fst_swap, Prod.snd_swap, S_snd]
    rw [show p.2 - p.1 = -(p.1 - p.2) by abel, inner_neg_left, neg_smul, sub_neg_eq_add]
  · simp only [S_snd, Prod.fst_swap, Prod.snd_swap, S_fst]
    rw [show p.2 - p.1 = -(p.1 - p.2) by abel, inner_neg_left, neg_smul, ← sub_eq_add_neg]

lemma B_swap_shift (θ : ℝ) (p : Plane × Plane) :
    B (θ + Real.pi) p.swap = B θ p := by
  simp only [B, Prod.fst_swap, Prod.snd_swap, e_shift, inner_neg_right]
  rw [show p.2 - p.1 = -(p.1 - p.2) by abel, inner_neg_left, neg_neg]

lemma angular_period {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi)) :
    (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), g (θ + Real.pi)) =
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), g θ := by
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← intervalIntegral.integral_of_le hπ, ← intervalIntegral.integral_of_le hπ,
    intervalIntegral.integral_comp_add_right g Real.pi, zero_add, add_comm (2 * Real.pi)]
  have h := hg.intervalIntegral_add_eq Real.pi 0
  rwa [zero_add] at h

lemma particle_swap_integral {G : (Plane × Plane) × ℝ → ℝ}
    (hG : Integrable G ν)
    (hG' : Integrable (fun q => G (q.1.swap, q.2 + Real.pi)) ν)
    (hperiod : ∀ p, Function.Periodic (fun θ => G (p, θ)) (2 * Real.pi)) :
    (∫ q, G (q.1.swap, q.2 + Real.pi) ∂ν) = ∫ q, G q ∂ν := by
  unfold ν at hG hG' ⊢
  rw [integral_prod _ hG', integral_prod _ hG]
  have hshift :
      (∫ p : Plane × Plane, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), G (p.swap, θ + Real.pi)) =
        ∫ p : Plane × Plane, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), G (p.swap, θ) :=
      integral_congr_ae (ae_of_all _ fun p => angular_period (hperiod p.swap))
  rw [hshift]
  let J (p : Plane × Plane) := ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), G (p, θ)
  change (∫ p : Plane × Plane, J p.swap) = ∫ p, J p
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure Plane)) (ν := volume)).integral_comp
    (MeasurableEquiv.prodComm : (Plane × Plane) ≃ᵐ (Plane × Plane)).measurableEmbedding J

lemma sqrt_log_bound {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p - (Real.sqrt q - Real.sqrt p) ^ 2 := by
  have hsp := Real.sqrt_pos.mpr hp
  have hsq := Real.sqrt_pos.mpr hq
  have h := Real.log_le_sub_one_of_pos (div_pos hsq hsp)
  rw [Real.log_div hsq.ne' hsp.ne', Real.log_sqrt hq.le, Real.log_sqrt hp.le] at h
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * p by positivity)
  have hp' := Real.sq_sqrt hp.le
  have hq' := Real.sq_sqrt hq.le
  have heq : (2 * p) * (Real.sqrt q / Real.sqrt p - 1) =
      2 * (Real.sqrt p * Real.sqrt q - p) := by
    field_simp
    linear_combination -Real.sqrt q * hp'
  rw [heq] at hmul
  nlinarith only [hmul, hp', hq']

lemma velocity_mass {A β : ℝ} (hβ : 0 < β) {f : Plane → ℝ} (hf : Prof A β f) :
    (∫ v, coll f v) = 0 := by
  simpa using velocity_weak hβ hf (measurable_const (a := (1 : ℝ)))
    (fun _ => by simp)

lemma entropy_pair {A β C : ℝ} (hβ : 0 < β) {f φ : Plane → ℝ}
    (hf : Prof A β f) (hfpos : ∀ v, 0 < f v) (hC : 0 < C) (hφ : Measurable φ)
    (hφbound : ∀ v, |φ v| ≤ C)
    (hlog : ∀ θ p, φ (S θ p).1 + φ (S θ p).2 - (φ p.1 + φ p.2) =
      Real.log (f (S θ p).1 * f (S θ p).2) - Real.log (f p.1 * f p.2)) :
    2 * (∫ v, φ v * coll f v) ≤
      -(∫ q, B q.2 q.1 *
        (Real.sqrt (f (S q.2 q.1).1 * f (S q.2 q.1).2) -
          Real.sqrt (f q.1.1 * f q.1.2)) ^ 2 ∂ν) := by
  let P (q : (Plane × Plane) × ℝ) := f q.1.1 * f q.1.2
  let Q (q : (Plane × Plane) × ℝ) := f (S q.2 q.1).1 * f (S q.2 q.1).2
  let b (q : (Plane × Plane) × ℝ) := B q.2 q.1
  let J (q : (Plane × Plane) × ℝ) := b q * P q * (φ (S q.2 q.1).1 - φ q.1.1)
  let J' (q : (Plane × Plane) × ℝ) := b q * P q * (φ (S q.2 q.1).2 - φ q.1.2)
  let D (q : (Plane × Plane) × ℝ) := b q * (Real.sqrt (Q q) - Real.sqrt (P q)) ^ 2
  have hB (q : (Plane × Plane) × ℝ) : 0 ≤ b q := B_nonneg _ _
  have hP (q : (Plane × Plane) × ℝ) := pair_bound hβ hf q.2 q.1 q.1 rfl
  have hQ (q : (Plane × Plane) × ℝ) := pair_bound hβ hf q.2 q.1 (S q.2 q.1) (S_energy q.2 q.1)
  have hPm : Measurable P := (hf.1.comp measurable_fst.fst).mul (hf.1.comp measurable_fst.snd)
  have hQm : Measurable Q :=
    (hf.1.comp S_continuous.measurable.fst).mul (hf.1.comp S_continuous.measurable.snd)
  have hbi : Integrable (fun q => b q * P q) ν :=
    (dom_integrable hβ (K A β)).mono' (B_continuous.measurable.mul hPm).aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (hP q).1]; exact (hP q).2)
  have hqi : Integrable (fun q => b q * Q q) ν :=
    (dom_integrable hβ (K A β)).mono' (B_continuous.measurable.mul hQm).aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (hQ q).1]; exact (hQ q).2)
  have hJi : Integrable J ν := by
    have hm := (B_continuous.measurable.mul hPm).mul
      ((hφ.comp S_continuous.measurable.fst).sub (hφ.comp measurable_fst.fst))
    refine (hbi.mul_const (2 * C)).mono' hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    dsimp only [J]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP q).1]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith [hφbound (S q.2 q.1).1, hφbound q.1.1])) (hP q).1
  have hJ'i : Integrable J' ν := by
    have hm := (B_continuous.measurable.mul hPm).mul
      ((hφ.comp S_continuous.measurable.snd).sub (hφ.comp measurable_fst.snd))
    refine (hbi.mul_const (2 * C)).mono' hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    dsimp only [J']
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hP q).1]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith [hφbound (S q.2 q.1).2, hφbound q.1.2])) (hP q).1
  have hJi' : (∫ q, J q ∂ν) = ∫ v, φ v * coll f v := by
    have hTest : ∀ v, |φ v / C| ≤ 1 := by
      intro v
      rw [abs_div, abs_of_pos hC, div_le_one hC]
      exact hφbound v
    have h := velocity_weak hβ hf (hφ.div_const C) hTest
    rw [iterated hJi]
    have hl (v : Plane) : φ v * coll f v = C * ((φ v / C) * coll f v) := by
      field_simp
    simp_rw [hl, integral_const_mul, h]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    dsimp only [J, b, B, P, S_fst]
    field_simp <;> ring
  have hswap (q : (Plane × Plane) × ℝ) : J (q.1.swap, q.2 + Real.pi) = J' q := by
    dsimp only [J, J', b, P]
    rw [B_swap_shift, S_shift, S_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  have hswapI : (∫ q, J' q ∂ν) = ∫ q, J q ∂ν := by
    calc
      _ = ∫ q, J (q.1.swap, q.2 + Real.pi) ∂ν := integral_congr_ae (ae_of_all _ fun q => (hswap q).symm)
      _ = _ := ?_
    refine particle_swap_integral hJi (by simpa only [hswap] using hJ'i) ?_
    intro p θ
    rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring]
    dsimp only [J, b, B, P]
    rw [S_shift, S_shift, e_shift, e_shift, neg_neg]
  have hDi : Integrable D ν := by
    have hm := B_continuous.measurable.mul ((hQm.sqrt.sub hPm.sqrt).pow_const 2)
    refine (hqi.add hbi).mono' hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    have hp : 0 ≤ P q := (mul_pos (hfpos _) (hfpos _)).le
    have hq : 0 ≤ Q q := (mul_pos (hfpos _) (hfpos _)).le
    have hbb := hB q
    have hsq : (Real.sqrt (Q q) - Real.sqrt (P q)) ^ 2 ≤ Q q + P q := by
      nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hq,
        mul_nonneg (Real.sqrt_nonneg (Q q)) (Real.sqrt_nonneg (P q))]
    change ‖D q‖ ≤ b q * Q q + b q * P q
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hbb (sq_nonneg _)), ← mul_add]
    exact mul_le_mul_of_nonneg_left hsq hbb
  have hmass : (∫ q, b q * Q q - b q * P q ∂ν) = 0 := by
    rw [show (∫ q, b q * Q q - b q * P q ∂ν) = _ from iterated (hqi.sub hbi)]
    refine Eq.trans ?_ (velocity_mass hβ hf)
    refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun w =>
      integral_congr_ae (ae_of_all _ fun θ => ?_)))
    simp only [b, Q, P, B, S_fst, S_snd, coll]
    ring
  calc
    2 * (∫ v, φ v * coll f v) = ∫ q, J q + J' q ∂ν := by
      rw [integral_add hJi hJ'i, hswapI, hJi']
      ring
    _ ≤ ∫ q, (b q * Q q - b q * P q) - D q ∂ν := by
      refine integral_mono (hJi.add hJ'i) ((hqi.sub hbi).sub hDi) fun q => ?_
      have hl := hlog q.2 q.1
      have h := sqrt_log_bound (mul_pos (hfpos q.1.1) (hfpos q.1.2))
        (mul_pos (hfpos (S q.2 q.1).1) (hfpos (S q.2 q.1).2))
      change P q * (Real.log (Q q) - Real.log (P q)) ≤
        Q q - P q - (Real.sqrt (Q q) - Real.sqrt (P q)) ^ 2 at h
      calc
        J q + J' q = b q * (P q * (Real.log (Q q) - Real.log (P q))) := by
          rw [← show φ (S q.2 q.1).1 + φ (S q.2 q.1).2 - (φ q.1.1 + φ q.1.2) =
            Real.log (Q q) - Real.log (P q) from hl]
          dsimp only [J, J']
          ring
        _ ≤ b q * (Q q - P q - (Real.sqrt (Q q) - Real.sqrt (P q)) ^ 2) :=
          mul_le_mul_of_nonneg_left h (hB q)
        _ = (b q * Q q - b q * P q) - D q := by dsimp only [D]; ring
    _ = _ := by
      have h := integral_sub (hqi.sub hbi) hDi
      simp only [Pi.sub_apply] at h
      rw [h, hmass, zero_sub]


noncomputable def maxwell (β : ℝ) (v : Plane) : ℝ :=
  Real.exp (-β * ‖v‖ ^ 2)

lemma relative_log_balance (β : ℝ) {f : Plane → ℝ} (hf : ∀ v, 0 < f v)
    (θ : ℝ) (p : Plane × Plane) :
    Real.log (f (S θ p).1 / maxwell β (S θ p).1) +
      Real.log (f (S θ p).2 / maxwell β (S θ p).2) -
        (Real.log (f p.1 / maxwell β p.1) + Real.log (f p.2 / maxwell β p.2)) =
      Real.log (f (S θ p).1 * f (S θ p).2) - Real.log (f p.1 * f p.2) := by
  have hdiv (v : Plane) : Real.log (f v / maxwell β v) = Real.log (f v) + β * ‖v‖ ^ 2 := by
    unfold maxwell
    rw [Real.log_div (hf v).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  simp_rw [hdiv, Real.log_mul (hf _).ne' (hf _).ne']
  linear_combination β * S_energy θ p

theorem relative_entropy_pair {A β a : ℝ} (hβ : 0 < β) {f : Plane → ℝ}
    (hf : Prof A β f) (ha : 0 < a) (hlow : ∀ v, a * maxwell β v ≤ f v) :
    2 * (∫ v, Real.log (f v / maxwell β v) * coll f v) ≤
      -(∫ q, B q.2 q.1 *
        (Real.sqrt (f (S q.2 q.1).1 * f (S q.2 q.1).2) -
          Real.sqrt (f q.1.1 * f q.1.2)) ^ 2 ∂ν) := by
  have hg (v : Plane) : 0 < maxwell β v := Real.exp_pos _
  have hpos (v : Plane) : 0 < f v := (mul_pos ha (hg v)).trans_le (hlow v)
  have hA : 0 < A := pos_of_mul_pos_left ((hpos 0).trans_le (hf.2 0).2) (Real.exp_nonneg _)
  have hm : Measurable (maxwell β) := by unfold maxwell; fun_prop
  apply entropy_pair hβ hf hpos (C := 1 + |Real.log a| + |Real.log A|)
    (by positivity) ((hf.1.div hm).log)
  · intro v
    have hlo := Real.log_le_log ha ((le_div_iff₀ (hg v)).mpr (hlow v))
    have hhi := Real.log_le_log (div_pos (hpos v) (hg v))
      ((div_le_iff₀ (hg v)).mpr (hf.2 v).2)
    change |Real.log (f v / maxwell β v)| ≤ _
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (Real.log a), abs_nonneg (Real.log A),
      neg_abs_le (Real.log a), le_abs_self (Real.log A)]
  · exact relative_log_balance β hpos

lemma regularized_profile {A β a : ℝ} {f : Plane → ℝ}
    (hf : Prof A β f) (ha : 0 ≤ a) :
    Prof (A + a) β (fun v => f v + a * maxwell β v) := by
  have hm : Measurable (maxwell β) := by unfold maxwell; fun_prop
  refine ⟨hf.1.add (hm.const_mul a), fun v => ?_⟩
  refine ⟨add_nonneg (hf.2 v).1 (mul_nonneg ha (Real.exp_nonneg _)), ?_⟩
  unfold maxwell
  rw [add_mul]
  exact add_le_add (hf.2 v).2 le_rfl

theorem regularized_entropy_pair {A β a : ℝ} (hβ : 0 < β) {f : Plane → ℝ}
    (hf : Prof A β f) (ha : 0 < a) :
    let g := fun v => f v + a * maxwell β v
    2 * (∫ v, Real.log (g v / maxwell β v) * coll g v) ≤
      -(∫ q, B q.2 q.1 *
        (Real.sqrt (g (S q.2 q.1).1 * g (S q.2 q.1).2) -
          Real.sqrt (g q.1.1 * g q.1.2)) ^ 2 ∂ν) := by
  dsimp only
  exact relative_entropy_pair hβ (regularized_profile hf ha.le) ha
    (fun v => le_add_of_nonneg_left (hf.2 v).1)



lemma profile_A_nonneg {A β : ℝ} {f : Plane → ℝ} (hf : Prof A β f) : 0 ≤ A := by
  simpa using (hf.2 0).1.trans (hf.2 0).2

lemma regularized_pair_difference {A β a : ℝ} {f : Plane → ℝ}
    (hf : Prof A β f) (ha : 0 ≤ a) (v w : Plane) :
    let g := fun u => f u + a * maxwell β u
    0 ≤ g v * g w - f v * f w ∧
      g v * g w - f v * f w ≤
        a * (2 * A + a) * Real.exp (-β * (‖v‖ ^ 2 + ‖w‖ ^ 2)) := by
  have hM (u : Plane) : 0 ≤ maxwell β u := Real.exp_nonneg _
  let g := fun u => f u + a * maxwell β u
  have heq : g v * g w - f v * f w =
      a * (maxwell β v * f w) + a * (f v * maxwell β w) +
        a ^ 2 * (maxwell β v * maxwell β w) := by dsimp only [g]; ring
  change 0 ≤ g v * g w - f v * f w ∧ _
  rw [heq]
  refine ⟨by
    exact add_nonneg (add_nonneg (mul_nonneg ha (mul_nonneg (hM v) (hf.2 w).1))
      (mul_nonneg ha (mul_nonneg (hf.2 v).1 (hM w))))
      (mul_nonneg (sq_nonneg a) (mul_nonneg (hM v) (hM w))), ?_⟩
  have hw : f w ≤ A * maxwell β w := (hf.2 w).2
  have hv : f v ≤ A * maxwell β v := (hf.2 v).2
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (hM v)) ha
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (hM w)) ha
  have hMmul : maxwell β v * maxwell β w = Real.exp (-β * (‖v‖ ^ 2 + ‖w‖ ^ 2)) := by
    unfold maxwell
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hMmul]
  linarith only [h₁, h₂,
    show a * (maxwell β v * (A * maxwell β w)) + a * ((A * maxwell β v) * maxwell β w) +
        a ^ 2 * (maxwell β v * maxwell β w) =
      a * (2 * A + a) * (maxwell β v * maxwell β w) by ring]

noncomputable def perturbationConst (A β a : ℝ) : ℝ :=
  (a * (2 * A + a) * (2 * (1 + 1 / β))) * (∫ w, γ β w) * (2 * Real.pi)

theorem collision_regularization_bound {A β a : ℝ} (hβ : 0 < β) {f : Plane → ℝ}
    (hf : Prof A β f) (ha : 0 ≤ a) (v : Plane) :
    |coll (fun u => f u + a * maxwell β u) v - coll f v| ≤
      perturbationConst A β a * γ β v := by
  let g := fun u => f u + a * maxwell β u
  let D := a * (2 * A + a) * (2 * (1 + 1 / β))
  let X (h : Plane → ℝ) (w : Plane) (θ : ℝ) :=
    B θ (v, w) * (h (S θ (v, w)).1 * h (S θ (v, w)).2 - h v * h w)
  have hA := profile_A_nonneg hf
  have hb (w : Plane) (θ : ℝ) :
      |X g w θ - X f w θ| ≤ D * (γ β v * γ β w) := by
    have hb0 := B_nonneg θ (v, w)
    have hG := regularized_pair_difference hf ha (S θ (v, w)).1 (S θ (v, w)).2
    have hL := regularized_pair_difference hf ha v w
    change 0 ≤ g _ * g _ - f _ * f _ ∧ _ at hG hL
    rw [S_energy] at hG
    have h₁ := mul_le_mul_of_nonneg_left hG.2 hb0
    have h₂ := mul_le_mul_of_nonneg_left hL.2 hb0
    have h₃ := mul_le_mul_of_nonneg_left (B_bound hβ θ (v, w))
      (show 0 ≤ a * (2 * A + a) by positivity)
    change |B θ (v, w) * (g (S θ (v, w)).1 * g (S θ (v, w)).2 - g v * g w) -
      B θ (v, w) * (f (S θ (v, w)).1 * f (S θ (v, w)).2 - f v * f w)| ≤
        D * (γ β v * γ β w)
    rw [abs_le]
    constructor <;> nlinarith only [h₁, h₂, h₃, mul_nonneg hb0 hG.1,
      mul_nonneg hb0 hL.1, show D = a * (2 * A + a) * (2 * (1 + 1 / β)) from rfl]
  have hθ (w : Plane) :
      ‖∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (X g w θ - X f w θ)‖ ≤
        D * (γ β v * γ β w) * (2 * Real.pi) := by
    refine (norm_setIntegral_le_of_norm_le_const
      (s := Ioc (0 : ℝ) (2 * Real.pi)) (μ := volume) (C := D * (γ β v * γ β w))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      (fun θ _ => by simpa only [Real.norm_eq_abs] using hb w θ)).trans_eq ?_
    rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hInside (h : Plane → ℝ) (U : ℝ) (hh : Prof U β h) (w : Plane) :
      IntegrableOn (X h w) (Ioc (0 : ℝ) (2 * Real.pi)) := by
    refine (integrableOn_const (C := K U β * (γ β v * γ β w)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
    · have hm : Measurable fun θ : ℝ => X h w θ := by
        dsimp only [X]
        exact (B_continuous.measurable.comp (measurable_const.prodMk measurable_id)).mul
          (((hh.1.comp (S_continuous.measurable.comp (measurable_const.prodMk measurable_id)).fst).mul
          (hh.1.comp (S_continuous.measurable.comp (measurable_const.prodMk measurable_id)).snd)).sub measurable_const)
      exact hm.aestronglyMeasurable
    · refine ae_of_all _ fun θ => ?_
      have h₁ := pair_bound hβ hh θ (v, w) (S θ (v, w)) (S_energy θ (v, w))
      have h₂ := pair_bound hβ hh θ (v, w) (v, w) rfl
      dsimp only [X]
      rw [Real.norm_eq_abs, mul_sub, abs_le]
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hOutside (h : Plane → ℝ) (U : ℝ) (hh : Prof U β h) :
      Integrable (fun w => ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), X h w θ) volume := by
    refine (((γ_integrable hβ).const_mul (K U β * γ β v)).mul_const (2 * Real.pi)).mono'
      ?_ (ae_of_all _ fun w => ?_)
    · have hp : Measurable fun q : Plane × ℝ => ((v, q.1), q.2) :=
        (measurable_const.prodMk measurable_fst).prodMk measurable_snd
      have hm : Measurable fun q : Plane × ℝ => X h q.1 q.2 := by
        dsimp only [X]
        have hp' := S_continuous.measurable.comp hp
        exact (B_continuous.measurable.comp hp).mul
          (((hh.1.comp hp'.fst).mul (hh.1.comp hp'.snd)).sub (measurable_const.mul (hh.1.comp measurable_fst)))
      exact (hm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · have h₁ := norm_setIntegral_le_of_norm_le_const
        (s := Ioc (0 : ℝ) (2 * Real.pi)) (μ := volume) (C := K U β * (γ β v * γ β w))
        (f := X h w) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) (fun θ _ => by
          have ha := pair_bound hβ hh θ (v, w) (S θ (v, w)) (S_energy θ (v, w))
          have hb := pair_bound hβ hh θ (v, w) (v, w) rfl
          dsimp only [X]
          rw [Real.norm_eq_abs, mul_sub, abs_le]
          constructor <;> linarith [ha.1, ha.2, hb.1, hb.2])
      rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)] at h₁
      exact h₁.trans_eq (by ring)
  have hg := regularized_profile hf ha
  change |(∫ w, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), X g w θ) -
    (∫ w, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), X f w θ)| ≤ _
  rw [← integral_sub (hOutside g (A + a) hg) (hOutside f A hf)]
  simp_rw [← integral_sub (hInside g (A + a) hg _) (hInside f A hf _)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (((γ_integrable hβ).const_mul (D * γ β v)).mul_const (2 * Real.pi))
    (ae_of_all _ fun w => (hθ w).trans_eq (by ring))).trans_eq ?_
  rw [integral_mul_const, integral_const_mul]
  unfold perturbationConst D
  ring


end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2


-- Credit: @bigdegenenergy

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

open Set MeasureTheory
open scoped Interval InnerProductSpace

open private IsKinetic kineticMode initialDensity initialDensity_measurable transport_measurable
  collision from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private transportDensity transportMode collisionDensity collisionMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def rect (r : ℝ) := {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}
noncomputable def test (k : ℕ) (x : Plane) :=
  Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * x 0))

lemma test_measurable (k : ℕ) : Measurable (test k) := by
  unfold test
  exact Real.measurable_sin.comp (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.const_mul _).const_mul _)

lemma rect_finite (r : ℝ) : volume (rect r) ≠ ⊤ := by
  refine ne_of_lt ((measure_mono ?_).trans_lt
    (measure_closedBall_lt_top (μ := volume) (x := (0 : Plane)) (r := 1 + |r|)))
  intro x hx
  change |x 0| ≤ 1 ∧ |x 1| ≤ r at hx
  have hx1 : |x 1| ≤ |r| := hx.2.trans (le_abs_self r)
  have hs : ‖x‖ ^ 2 = |x 0| ^ 2 + |x 1| ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  have hsq := add_le_add
    (pow_le_pow_left₀ (abs_nonneg _) hx.1 2)
    (pow_le_pow_left₀ (abs_nonneg _) hx1 2)
  have h : ‖x‖ ≤ 1 + |r| := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    nlinarith [abs_nonneg r]
  simpa [Metric.mem_closedBall, dist_zero_right] using h

lemma gauss_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (fun v : Plane => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (b : ℂ)) (by simpa) 0 (0 : Plane)).norm
  convert h using 1
  ext v
  simp [Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow]

lemma mode_measurable (r : ℝ) (k : ℕ) {G : ℝ → Plane → Plane → ℝ}
    (hG : Measurable fun p : ℝ × Plane × Plane => G p.1 p.2.1 p.2.2) :
    Measurable (fun t => kineticMode r k (G t)) := by
  have hg : Measurable (fun p : (ℝ × Plane) × Plane =>
      test k p.1.2 * G p.1.1 p.1.2 p.2) :=
    ((test_measurable k).comp measurable_fst.snd).mul
      (hG.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  change Measurable (fun t => ∫ x in rect r, ∫ v, test k x * G t x v)
  exact (hg.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable

lemma mode_inner_integrable_and_bound (k : ℕ) {g : Plane → Plane → ℝ}
    (hg : Measurable fun p : Plane × Plane => g p.1 p.2) {U : Plane → ℝ}
    (hU : Integrable U) (h : ∀ x v, |g x v| ≤ U v) (x : Plane) :
    Integrable (fun v => test k x * g x v) ∧
      |∫ v, test k x * g x v| ≤ ∫ v, U v := by
  have hb : ∀ v, ‖test k x * g x v‖ ≤ U v := by
    intro v
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans
      ((one_mul _).trans_le (h x v))
  refine ⟨hU.mono' ?_ (ae_of_all _ hb), ?_⟩
  · exact ((hg.comp (measurable_const.prodMk measurable_id)).const_mul _).aestronglyMeasurable
  · rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hU (ae_of_all _ hb)

lemma mode_outer_integrable_and_bound (r : ℝ) (k : ℕ) {g : Plane → Plane → ℝ}
    (hg : Measurable fun p : Plane × Plane => g p.1 p.2) {U : Plane → ℝ}
    (hU : Integrable U) (h : ∀ x v, |g x v| ≤ U v) :
    IntegrableOn (fun x => ∫ v, test k x * g x v) (rect r) ∧
      |kineticMode r k g| ≤ ∫ _x in rect r, (∫ v, U v) := by
  have hc : IntegrableOn (fun _ : Plane => ∫ v, U v) (rect r) :=
    integrableOn_const (rect_finite r)
  have hm : Measurable fun p : Plane × Plane => test k p.1 * g p.1 p.2 :=
    ((test_measurable k).comp measurable_fst).mul hg
  have hb : ∀ x, ‖∫ v, test k x * g x v‖ ≤ ∫ v, U v := by
    intro x
    rw [Real.norm_eq_abs]
    exact (mode_inner_integrable_and_bound k hg hU h x).2
  refine ⟨hc.mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    (ae_of_all _ hb), ?_⟩
  change |∫ x in rect r, ∫ v, test k x * g x v| ≤ _
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hc (ae_of_all _ hb)

lemma mode_interval (r : ℝ) (k : ℕ) {G : ℝ → Plane → Plane → ℝ}
    (hG : Measurable fun p : ℝ × Plane × Plane => G p.1 p.2.1 p.2.2)
    {U : Plane → ℝ} (hU : Integrable U) (h : ∀ t ≥ 0, ∀ x v, |G t x v| ≤ U v)
    {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) :
    IntervalIntegrable (fun t => kineticMode r k (G t)) volume S T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hST]
  apply (integrableOn_const (C := ∫ _x in rect r, ∫ v, U v)
    (μ := volume) (s := Ioc S T) (by simp)).mono'
    (mode_measurable r k hG).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hg : Measurable (fun p : Plane × Plane => G t p.1 p.2) :=
    hG.comp (measurable_const.prodMk measurable_id)
  rw [Real.norm_eq_abs]
  exact (mode_outer_integrable_and_bound r k hg hU (h t (hS.trans ht.1.le))).2

lemma transport_slice_measurable (r t : ℝ) :
    Measurable (fun p : Plane × Plane => transportDensity r t p.1 p.2) := by
  let f := fun s (p : Plane × Plane) => transportDensity r s p.1 p.2
  have h : Measurable (Function.uncurry f) := transport_measurable (initialDensity_measurable r)
  exact Measurable.of_uncurry_left (f := f) (x := t) h

set_option maxHeartbeats 1400000 in
theorem mild_mode :
    OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro r c A β hr hβ k F hF S T hS hST
  let B := (2 * r)⁻¹ * (2 * Real.pi)⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hU := (gauss_integrable β hβ).const_mul A
  have hV := (gauss_integrable (1 / 2) (by norm_num)).const_mul B
  have hFbound (t : ℝ) (ht : 0 ≤ t) (x v : Plane) :
      |F t x v| ≤ A * Real.exp (-β * ‖v‖ ^ 2) := by
    rw [abs_of_nonneg (hF.2.1 t ht x v)]
    exact hF.2.2.1 t ht x v
  have hDmeas : Measurable fun p : ℝ × Plane × Plane =>
      transportDensity r p.1 p.2.1 p.2.2 := transport_measurable (initialDensity_measurable r)
  have hDbound (t : ℝ) (x v : Plane) :
      |transportDensity r t x v| ≤ B * Real.exp (-(1 / 2) * ‖v‖ ^ 2) := by
    unfold transportDensity initialDensity
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      dsimp [B]
      ring_nf
      rfl
    · simp only [zero_mul, abs_zero]
      positivity
  have hfi := mode_interval r k hF.1 hU hFbound hS hST
  have hdi : IntervalIntegrable (transportMode r k) volume S T :=
    mode_interval r k hDmeas hV (fun t _ => hDbound t) hS hST
  refine ⟨hfi, hdi, ?_⟩
  have hpoint (t : ℝ) (ht : 0 ≤ t) :
      collisionMode r c k F t = kineticMode r k (F t) - transportMode r k t := by
    have hdensity (x v : Plane) : collisionDensity c F t x v =
        F t x v - transportDensity r t x v := by
      have h := hF.2.2.2.2 t ht (x - t • v) v
      rw [sub_add_cancel] at h
      have hline (s : ℝ) : x - t • v + s • v = x - (t - s) • v := by module
      simp_rw [hline] at h
      unfold collisionDensity transportDensity
      exact (eq_sub_iff_add_eq).2 (by rw [add_comm]; exact h.symm)
    have hfmeas : Measurable (fun p : Plane × Plane => F t p.1 p.2) :=
      hF.1.comp (measurable_const.prodMk measurable_id)
    have hdmeas := transport_slice_measurable r t
    have hfi := mode_outer_integrable_and_bound r k hfmeas hU (hFbound t ht)
    have hdi := mode_outer_integrable_and_bound r k hdmeas hV (hDbound t)
    change (∫ x in rect r, ∫ v, test k x * collisionDensity c F t x v) =
      (∫ x in rect r, ∫ v, test k x * F t x v) -
      (∫ x in rect r, ∫ v, test k x * transportDensity r t x v)
    rw [← integral_sub hfi.1 hdi.1]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp_rw [hdensity, mul_sub]
    exact integral_sub (mode_inner_integrable_and_bound k hfmeas hU (hFbound t ht) x).1
      (mode_inner_integrable_and_bound k hdmeas hV (hDbound t) x).1
  have hEq : (∫ t in S..T, collisionMode r c k F t) =
      ∫ t in S..T, kineticMode r k (F t) - transportMode r k t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hST]
    exact fun t ht => hpoint t (hS.trans ht.1)
  rw [hEq, intervalIntegral.integral_sub hfi hdi]
  ring

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2


-- Credit: @bigdegenenergy

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4

open Set MeasureTheory ProbabilityTheory
open scoped Interval NNReal

open private kineticMode initialDensity from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private frequency from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open private transportMode transportDensity gaussianMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def leftProfile (x : ℝ) : ℝ :=
  if Real.sin (Real.pi / 2 * x) < 0 then 1 else 0
noncomputable def wave (k : ℕ) (x : ℝ) := Real.sin (frequency k * x)

lemma profile_measurable : Measurable leftProfile := by
  unfold leftProfile
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    measurable_const measurable_const

lemma profile_abs_le (x : ℝ) : |leftProfile x| ≤ 1 := by
  unfold leftProfile
  split_ifs <;> norm_num

lemma profile_periodic : Function.Periodic leftProfile 4 := by
  intro x
  have h : Real.pi / 2 * (x + 4) = Real.pi / 2 * x + 2 * Real.pi := by ring
  simp [leftProfile, h, Real.sin_add_two_pi]

lemma profile_reflect (x : ℝ) : leftProfile (2 - x) = leftProfile x := by
  have h : Real.pi / 2 * (2 - x) = Real.pi - Real.pi / 2 * x := by ring
  simp [leftProfile, h, Real.sin_pi_sub]

lemma wave_periodic (k : ℕ) : Function.Periodic (wave k) 4 := by
  intro x
  have h : frequency k * (x + 4) = frequency k * x + (↑(2 * k + 1) : ℝ) * (2 * Real.pi) := by
    push_cast
    unfold frequency
    ring
  simp only [wave, h, Real.sin_add_nat_mul_two_pi]

lemma wave_reflect (k : ℕ) (x : ℝ) : wave k (2 - x) = wave k x := by
  have h : frequency k * (2 - x) = (↑(2 * k + 1) : ℝ) * Real.pi - frequency k * x := by
    push_cast
    unfold frequency
    ring
  rw [wave, h, Real.sin_nat_mul_pi_sub, pow_add, pow_mul]
  simp [wave]

lemma bounded_interval {g : ℝ → ℝ} (hg : Measurable g)
    (h : ∀ x, |g x| ≤ 1) (S T : ℝ) : IntervalIntegrable g volume S T := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := (1 : ℝ)) (by simp [uIoc])).mono'
    hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa [Real.norm_eq_abs] using h x

lemma shift_int (k : ℕ) (s t S T : ℝ) :
    IntervalIntegrable (fun x => wave k (x + s) * leftProfile (x + t)) volume S T :=
  bounded_interval ((by unfold wave; fun_prop : Measurable fun x => wave k (x + s)).mul
      (profile_measurable.comp (by fun_prop))) (fun x => by
    change |wave k (x + s) * leftProfile (x + t)| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (profile_abs_le _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)) S T

lemma left_initial (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, wave k x * leftProfile x) = -(frequency k)⁻¹ := by
  have hL : (∫ x in (-1 : ℝ)..0, wave k x * leftProfile x) =
      ∫ x in (-1 : ℝ)..0, wave k x := by
    simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have h₀ : Real.pi / 2 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.2
    have h₁ : -Real.pi < Real.pi / 2 * x := by nlinarith [Real.pi_pos, hx.1]
    rcases eq_or_lt_of_le h₀ with hzero | hneg
    · have hx0 : x = 0 := (mul_eq_zero.mp hzero).resolve_left (by positivity)
      simp [hx0, wave]
    · simp [leftProfile, Real.sin_neg_of_neg_of_neg_pi_lt hneg h₁]
  have hR : (∫ x in (0 : ℝ)..1, wave k x * leftProfile x) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    trans ∫ _x in Ioc (0 : ℝ) 1, (0 : ℝ)
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      have h₀ : 0 < Real.pi / 2 * x := mul_pos (by positivity) hx.1
      have h₁ : Real.pi / 2 * x < Real.pi := by nlinarith [Real.pi_pos, hx.2]
      simp [leftProfile, (Real.sin_pos_of_pos_of_lt_pi h₀ h₁).not_gt]
    · simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (shift_int k 0 0 (-1) 0) (shift_int k 0 0 0 1)
  simp only [add_zero] at hsplit
  rw [← hsplit, hL, hR, add_zero]
  have hpos : 0 < frequency k := by unfold frequency; positivity
  have hcos : Real.cos (frequency k) = 0 := by
    rw [show frequency k = Real.pi / 2 + (k : ℝ) * Real.pi by unfold frequency; ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi]
    ring
  unfold wave
  rw [intervalIntegral.integral_comp_mul_left Real.sin hpos.ne', integral_sin]
  simp [hcos, Real.cos_neg, smul_eq_mul, mul_comm]

noncomputable def slice (k : ℕ) (u : ℝ) :=
  ∫ x in (-1 : ℝ)..1, wave k x * leftProfile (x - u)

lemma symmetric_slice (k : ℕ) (u : ℝ) :
    slice k u + slice k (-u) = -(2 * (frequency k)⁻¹) * Real.cos (frequency k * u) := by
  let g := fun x => wave k x * leftProfile (x - u)
  let f := fun x => wave k (x + u) * leftProfile x
  have hgsym (x : ℝ) : g (2 - x) = wave k x * leftProfile (x + u) := by
    dsimp [g]
    rw [wave_reflect, show 2 - x - u = 2 - (x + u) by ring, profile_reflect]
  have hfsym (x : ℝ) : f (2 - x) = wave k (x - u) * leftProfile x := by
    dsimp [f]
    rw [show 2 - x + u = 2 - (x - u) by ring, wave_reflect, profile_reflect]
  have hgi (S T : ℝ) : IntervalIntegrable g volume S T := by
    simpa [g, sub_eq_add_neg] using shift_int k 0 (-u) S T
  have hfi (S T : ℝ) : IntervalIntegrable f volume S T := by
    simpa [f] using shift_int k u 0 S T
  have hperiod : Function.Periodic f 4 := by
    intro x
    dsimp [f]
    rw [show x + 4 + u = (x + u) + 4 by ring, wave_periodic, profile_periodic]
  have hshift : (∫ x in (-1 : ℝ)..3, g x) = ∫ x in (-1 : ℝ)..3, f x := by
    have h := intervalIntegral.integral_comp_sub_right (a := (-1 : ℝ)) (b := 3) f u
    have h' := hperiod.intervalIntegral_add_eq (-1 - u) (-1)
    change (∫ x in -1 - u..-1 - u + 4, f x) = ∫ x in -1..-1 + 4, f x at h'
    have h₃ : (3 : ℝ) - u = -1 - u + 4 := by ring
    have h₄ : (-1 : ℝ) + 4 = 3 := by norm_num
    rw [← h₃, h₄] at h'
    simpa [f, g] using h.trans h'
  change (∫ x in (-1 : ℝ)..1, g x) +
    (∫ x in (-1 : ℝ)..1, wave k x * leftProfile (x - -u)) = _
  have hgReflect : (∫ x in (-1 : ℝ)..1, wave k x * leftProfile (x - -u)) =
      ∫ x in (1 : ℝ)..3, g x := by
    simpa only [hgsym, sub_neg_eq_add, show (2 : ℝ) - 1 = 1 by norm_num,
      show (2 : ℝ) - -1 = 3 by norm_num] using
        intervalIntegral.integral_comp_sub_left (a := (-1 : ℝ)) (b := 1) g 2
  have hfReflect : (∫ x in (1 : ℝ)..3, f x) =
      ∫ x in (-1 : ℝ)..1, wave k (x - u) * leftProfile x := by
    simpa only [hfsym, show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - -1 = 3 by norm_num]
      using (intervalIntegral.integral_comp_sub_left (a := (-1 : ℝ)) (b := 1) f 2).symm
  rw [hgReflect, intervalIntegral.integral_add_adjacent_intervals (hgi _ _) (hgi _ _), hshift,
    ← intervalIntegral.integral_add_adjacent_intervals (hfi (-1) 1) (hfi 1 3), hfReflect]
  have hi := shift_int k (-u) 0 (-1) 1
  simp only [add_zero, ← sub_eq_add_neg] at hi
  rw [← intervalIntegral.integral_add (hfi (-1) 1) hi]
  have heq (x : ℝ) :
      f x + wave k (x - u) * leftProfile x =
        (2 * Real.cos (frequency k * u)) * (wave k x * leftProfile x) := by
    unfold f wave
    rw [mul_add, mul_sub, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, left_initial]
  ring

noncomputable abbrev normalLaw : Measure ℝ := gaussianReal 0 1

lemma gaussian_cos (a : ℝ) :
    (∫ v, Real.cos (a * v) ∂normalLaw) = Real.exp (-a ^ 2 / 2) := by
  let f := fun v : ℝ => Complex.exp (((v * a : ℝ) : ℂ) * Complex.I)
  have hf : Integrable f normalLaw :=
    (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop)
      (ae_of_all _ fun v => by simp [f, Complex.norm_exp])
  have h := Complex.reCLM.integral_comp_comm hf
  have hchar : (∫ v, f v ∂normalLaw) = Complex.exp (-(a : ℂ) ^ 2 / 2) := by
    simpa [normalLaw, charFun_apply_real, f, mul_comm, neg_div] using
      (charFun_gaussianReal (μ := 0) (v := 1) a)
  rw [hchar] at h
  simpa [f, mul_comm, ← Complex.ofReal_pow, Complex.exp_re] using h

lemma expected_slice (k : ℕ) (t : ℝ) :
    (∫ v, slice k (t * v) ∂normalLaw) = gaussianMode k t := by
  let g := fun v : ℝ => slice k (t * v)
  have hgMeas : Measurable g := by
    have h : Measurable (fun p : ℝ × ℝ => wave k p.2 * leftProfile (p.2 - t * p.1)) :=
      (by unfold wave; fun_prop : Measurable (fun p : ℝ × ℝ => wave k p.2)).mul
        (profile_measurable.comp (by fun_prop))
    simpa [g, slice, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      using (h.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc (-1 : ℝ) 1))).measurable
  have hg : Integrable g normalLaw := by
    refine (integrable_const (2 : ℝ)).mono' hgMeas.aestronglyMeasurable ?_
    apply ae_of_all
    intro v
    change ‖∫ x in (-1 : ℝ)..1, wave k x * leftProfile (x - t * v)‖ ≤ 2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => wave k x * leftProfile (x - t * v)) (a := (-1 : ℝ)) (b := 1)
      (C := 1) (by
        intro x _
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Real.abs_sin_le_one _) (profile_abs_le _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _))
    norm_num at h
    exact h
  have hm : normalLaw.map (fun x => -x) = normalLaw := by
    simpa [normalLaw] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hgneg : Integrable (fun v => g (-v)) normalLaw :=
    (show MeasurePreserving (fun v : ℝ => -v) normalLaw normalLaw from ⟨by fun_prop, hm⟩).integrable_comp_of_integrable hg
  have he : (∫ v, g (-v) ∂normalLaw) = ∫ v, g v ∂normalLaw := by
    rw [← integral_map (by fun_prop : AEMeasurable (fun x : ℝ => -x) normalLaw)
      hgMeas.aestronglyMeasurable, hm]
  have h : (∫ v, g v ∂normalLaw) + (∫ v, g (-v) ∂normalLaw) =
      -(2 * (frequency k)⁻¹) * Real.exp (-(frequency k * t) ^ 2 / 2) := by
    rw [← integral_add hg hgneg, ← gaussian_cos, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun v => by
      simpa [g, mul_neg, mul_assoc] using symmetric_slice k (t * v)
  rw [he] at h
  change (∫ v, g v ∂normalLaw) = gaussianMode k t
  unfold gaussianMode
  linarith only [h, show -(2 * (frequency k)⁻¹) * Real.exp (-(frequency k * t) ^ 2 / 2) =
    2 * (-Real.exp (-(frequency k * t) ^ 2 / 2) / frequency k) by ring]

noncomputable def coords : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma coords_preserving : MeasurePreserving coords :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

lemma coords_apply (v : Plane) : coords v = (v 0, v 1) := rfl

lemma gaussian_marginal (g : ℝ → ℝ) :
    (∫ v : Plane, (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * ‖v‖ ^ 2) * g (v 0)) =
      ∫ v, g v ∂normalLaw := by
  rw [normalLaw, integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  have h (v : Plane) : (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * ‖v‖ ^ 2) * g (v 0) =
      (gaussianPDFReal 0 1 (coords v).1 * g (coords v).1) * gaussianPDFReal 0 1 (coords v).2 := by
    rw [coords_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [show -(1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) =
        - (v 0 ^ 2 / (2 * 1)) + - (v 1 ^ 2 / (2 * 1)) by ring, Real.exp_add]
    have hs := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
    field_simp [show Real.sqrt (2 * Real.pi) ≠ 0 by positivity]
    rw [hs, mul_comm (g _)]
  simp_rw [h]
  rw [coords_preserving.integral_comp coords.measurableEmbedding
      (fun z => (gaussianPDFReal 0 1 z.1 * g z.1) * gaussianPDFReal 0 1 z.2), Measure.volume_eq_prod,
    integral_prod_mul (fun x => gaussianPDFReal 0 1 x * g x) (gaussianPDFReal 0 1),
    integral_gaussianPDFReal_eq_one _ (by norm_num : (1 : NNReal) ≠ 0), mul_one]
  simp [smul_eq_mul]

lemma kinetic_free (r : ℝ) (hr : 0 < r) (k : ℕ) (t : ℝ) :
    transportMode r k t = gaussianMode k t := by
  let w := fun x v : ℝ => wave k x * leftProfile (x - t * v)
  have hv (x : Plane) :
      (∫ v : Plane, Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * x 0)) *
        transportDensity r t x v) =
      (2 * r)⁻¹ * ∫ v : ℝ, w (x 0) v ∂normalLaw := by
    rw [← integral_const_mul, ← gaussian_marginal]
    apply integral_congr_ae
    exact ae_of_all _ fun v => by
      unfold transportDensity initialDensity w leftProfile wave frequency
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      change _ * ((if Real.sin (Real.pi / 2 * (x 0 - t * v 0)) < 0 then (2 * r)⁻¹ else 0) * _) = _
      split_ifs <;> ring
  unfold transportMode kineticMode
  simp_rw [hv]
  let D := Icc (-1 : ℝ) 1 ×ˢ Icc (-r) r
  have hrect : {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r} = coords ⁻¹' D := by
    ext x
    simp only [D, mem_setOf_eq, mem_preimage, coords_apply, mem_prod, mem_Icc, abs_le]
  rw [hrect]
  change (∫ x in coords ⁻¹' D, (2 * r)⁻¹ * ∫ v : ℝ, w (coords x).1 v ∂normalLaw) = _
  rw [coords_preserving.setIntegral_preimage_emb coords.measurableEmbedding
    (fun z => (2 * r)⁻¹ * ∫ v : ℝ, w z.1 v ∂normalLaw) D, Measure.volume_eq_prod]
  unfold D
  rw [← Measure.prod_restrict, integral_fun_fst (fun x => (2 * r)⁻¹ * ∫ v : ℝ, w x v ∂normalLaw)]
  have hmass : (volume.restrict (Icc (-r) r)).real univ = 2 * r := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hmass, smul_eq_mul, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hInt : Integrable (fun p : ℝ × ℝ => w p.1 p.2)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod normalLaw) := by
    haveI : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Icc]⟩
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((by unfold wave; fun_prop : Measurable fun p : ℝ × ℝ => wave k p.1).mul
        (profile_measurable.comp (by fun_prop))).aestronglyMeasurable
    · change ‖wave k p.1 * leftProfile (p.1 - t * p.2)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (profile_abs_le _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
  rw [integral_integral_swap hInt]
  simpa [w, slice, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc] using expected_slice k t

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4


namespace OMA.KineticWindow

open Set MeasureTheory
open scoped Interval

open private IsKinetic kineticMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private frequency from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open private collisionMode transportMode gaussianMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open private weakMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

abbrev Plane := EuclideanSpace ℝ (Fin 2)

lemma gaussian_window (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ L ≥ (0 : ℝ), ∀ S T : ℝ, L ≤ S → S ≤ T →
      |∫ t in S..T, gaussianMode k t| ≤ η * (T - S) := by
  let a := frequency k
  have ha : 0 < a := by unfold a frequency; positivity
  let L : ℝ := (1 + 2 / (η * a)) / a
  have hL : 0 ≤ L := by positivity
  refine ⟨L, hL, fun S T hS hST => ?_⟩
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hST)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [uIoc_of_le hST] at ht
  have htL : L ≤ t := hS.trans ht.1.le
  have hat : 1 + 2 / (η * a) ≤ a * t := by
    simpa [L, mul_div_cancel₀ _ ha.ne'] using (mul_le_mul_of_nonneg_left htL ha.le)
  have hat1 : 1 ≤ a * t := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hη ha)]
  have hsquare : a * t ≤ (a * t) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hat1) (zero_le_one.trans hat1)]
  have hexp : Real.exp (-(a * t) ^ 2 / 2) ≤ η * a := by
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (mul_pos hη ha)]
    have hinv : (η * a)⁻¹ ≤ (a * t) ^ 2 / 2 := by
      rw [← one_div]
      linarith only [hat, hsquare, show (2 : ℝ) / (η * a) = 2 * (1 / (η * a)) by ring]
    exact hinv.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [Real.norm_eq_abs]
  change |(-Real.exp (-(a * t) ^ 2 / 2)) / a| ≤ η
  rw [abs_div, abs_neg, abs_of_nonneg (Real.exp_nonneg _), abs_of_pos ha, div_le_iff₀ ha]
  exact hexp

lemma window_identity {r c A β : ℝ} (hr : 0 < r) (hβ : 0 < β)
    {F : ℝ → Plane → Plane → ℝ} (hF : IsKinetic r c A β F)
    (k : ℕ) {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) :
    (∫ t in S..T, kineticMode r k (F t)) =
      (∫ t in S..T, gaussianMode k t) + ∫ t in S..T, weakMode r c k F t := by
  have h := (OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.mild_mode
    r c A β hr hβ k F hF S T hS hST).2.2
  simp_rw [OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4.kinetic_free r hr] at h
  refine h.trans ?_
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hST] at ht
  exact OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.weak_form
    r c A β hr hβ k F hF t (hS.trans ht.1)

def WindowDecay (M : ℝ → ℝ → ℕ → (ℝ → Plane → Plane → ℝ) → ℝ → ℝ) : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η A β ℓ : ℝ), 0 < η → 0 < β → 0 < ℓ → ℓ ≤ 1 / 2 → ∃ L ≥ (0 : ℝ),
      ∀ c ∈ Icc cMin cMax, ∀ F : ℝ → Plane → Plane → ℝ, IsKinetic r c A β F →
        ∀ S T : ℝ, L ≤ S → T - S = ℓ →
          |∫ t in S..T, M r c k F t| ≤ η * ℓ

theorem window_decay_equiv :
    OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 ↔
      WindowDecay (fun r _ k F t => kineticMode r k (F t)) := by
  change WindowDecay weakMode ↔ _
  constructor
  · intro hd r cMin cMax hr hcMin hcMax k η A β ℓ hη hβ hℓ hℓhalf
    obtain ⟨L₁, hL₁, hb⟩ := hd r cMin cMax hr hcMin hcMax k (η / 2) A β ℓ
      (half_pos hη) hβ hℓ hℓhalf
    obtain ⟨L₂, hL₂, hg⟩ := gaussian_window k (half_pos hη)
    refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
    intro c hc F hF S T hS hlen
    have h₁ := (le_max_left L₁ L₂).trans hS
    have h₂ := (le_max_right L₁ L₂).trans hS
    have hST : S ≤ T := by linarith
    rw [window_identity hr hβ hF k (hL₁.trans h₁) hST]
    refine (abs_add_le _ _).trans ?_
    have h := add_le_add (hg S T h₂ hST) (hb c hc F hF S T h₁ hlen)
    rw [hlen] at h
    exact h.trans_eq (by ring)
  · intro hd r cMin cMax hr hcMin hcMax k η A β ℓ hη hβ hℓ hℓhalf
    obtain ⟨L₁, hL₁, hb⟩ := hd r cMin cMax hr hcMin hcMax k (η / 2) A β ℓ
      (half_pos hη) hβ hℓ hℓhalf
    obtain ⟨L₂, hL₂, hg⟩ := gaussian_window k (half_pos hη)
    refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
    intro c hc F hF S T hS hlen
    have h₁ := (le_max_left L₁ L₂).trans hS
    have h₂ := (le_max_right L₁ L₂).trans hS
    have hST : S ≤ T := by linarith
    have heq := window_identity hr hβ hF k (hL₁.trans h₁) hST
    rw [show (∫ t in S..T, weakMode r c k F t) =
        (∫ t in S..T, kineticMode r k (F t)) - ∫ t in S..T, gaussianMode k t by
      rw [heq]; ring]
    refine (abs_sub _ _).trans ?_
    have h := add_le_add (hb c hc F hF S T h₁ hlen) (hg S T h₂ hST)
    rw [hlen] at h
    exact h.trans_eq (by ring)

end OMA.KineticWindow

namespace OMA.KineticWindow

open Set MeasureTheory
open scoped Interval

open private IsKinetic kineticMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

theorem bounded_descent {E : ℝ → ℝ} {B ρ δ : ℝ} {m : ℕ}
    (hδ : 0 < δ) (hm0 : 0 < m) (hm : B ≤ (m : ℝ) * δ)
    (h₀ : E 0 ≤ B) (hn : ∀ t ≥ 0, 0 ≤ E t) (hmn : AntitoneOn E (Ici 0))
    (hstep : ∀ j : ℕ, E j - E ((j : ℝ) + 1) ≤ δ → E ((j : ℝ) + 1) ≤ ρ) :
    ∀ t ≥ (m : ℝ), E t ≤ ρ := by
  have hsmall : E m ≤ ρ := by
    by_contra! hbig
    have hdrop (j : ℕ) (hj : j < m) : δ < E j - E ((j : ℝ) + 1) := by
      by_contra! hle
      have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
      have h := hmn (show (0 : ℝ) ≤ (j : ℝ) + 1 by positivity)
        (show (0 : ℝ) ≤ m by positivity) hjm
      exact (h.trans (hstep j hle)).not_gt hbig
    have hind (i : ℕ) (hi : i < m) : E ((i : ℝ) + 1) + ((i : ℝ) + 1) * δ < E 0 := by
      induction i with
      | zero =>
        have h := hdrop 0 hm0
        push_cast at h ⊢
        linarith
      | succ i ih =>
        have h := hdrop (i + 1) hi
        have hi' := ih (by omega)
        push_cast at h ⊢
        linarith
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
    have h := hind i (Nat.lt_succ_self i)
    have hnon := hn ((i : ℝ) + 1) (by positivity)
    push_cast at hm
    linarith
  intro t ht
  exact (hmn (by simp) ((Nat.cast_nonneg m).trans ht) ht).trans hsmall

def RelaxationViaEnergy : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η A β : ℝ), 0 < η → 0 < β → ∃ B δ : ℝ, 0 < δ ∧
      ∀ c ∈ Icc cMin cMax, ∀ F : ℝ → Plane → Plane → ℝ, IsKinetic r c A β F →
        ∃ E : ℝ → ℝ, E 0 ≤ B ∧ (∀ t ≥ 0, 0 ≤ E t) ∧ AntitoneOn E (Ici 0) ∧
          ∃ ρ : ℝ,
            (∀ j : ℕ, E j - E ((j : ℝ) + 1) ≤ δ → E ((j : ℝ) + 1) ≤ ρ) ∧
            (∀ t ≥ 0, E t ≤ ρ → |kineticMode r k (F t)| ≤ η)

theorem window_decay_of_uniform_descent (h : RelaxationViaEnergy) :
    OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  apply window_decay_equiv.mpr
  intro r cMin cMax hr hcMin hcMax k η A β ℓ hη hβ hℓ hℓhalf
  obtain ⟨B, δ, hδ, hE⟩ := h r cMin cMax hr hcMin hcMax k η A β hη hβ
  obtain ⟨n, hn⟩ := exists_nat_ge (B / δ)
  let m : ℕ := n + 1
  have hm0 : 0 < m := by omega
  have hm : B / δ ≤ (m : ℝ) := hn.trans (by exact_mod_cast Nat.le_succ n)
  have hm' := (div_le_iff₀ hδ).mp hm
  refine ⟨m, by positivity, ?_⟩
  intro c hc F hF S T hS hlen
  obtain ⟨E, h₀, hnon, hmn, ρ, hstep, hcontrol⟩ := hE c hc F hF
  have he := bounded_descent hδ hm0 hm' h₀ hnon hmn hstep
  have hST : S ≤ T := by linarith
  rw [← hlen, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hST)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [uIoc_of_le hST] at ht
  have hmt := hS.trans ht.1.le
  simpa only [Real.norm_eq_abs] using hcontrol t ((Nat.cast_nonneg m).trans hmt) (he t hmt)

end OMA.KineticWindow

namespace OMA.KineticWindow

open Set MeasureTheory InformationTheory
open scoped Interval NNReal

lemma regularized_kl_deriv {m a z : ℝ} (hm : 0 < m) (hz : 0 < z / m + a) :
    HasDerivAt (fun x => m * klFun (x / m + a)) (Real.log (z / m + a)) z := by
  have h := ((hasDerivAt_klFun hz.ne').comp z
    (((hasDerivAt_id z).div_const m).add_const a)).const_mul m
  have heq : m * (Real.log (z / m + a) * (1 / m)) = Real.log (z / m + a) := by
    field_simp
  exact heq ▸ h

theorem entropy_chain {a A base M : ℝ} {S T : ℝ} {u : ℝ → ℝ}
    (ha : 0 < a) (hbase : 0 < base) (hM : 0 ≤ M) (hST : S ≤ T)
    (hu : IntervalIntegrable u volume S T) (hb : ∀ t ∈ Icc S T, |u t| ≤ M)
    (g : ℝ → ℝ) (hg : ∀ t ∈ Icc S T, g t = g S + ∫ s in S..t, u s)
    (hval : ∀ t ∈ Icc S T, g t ∈ Icc 0 (A * base)) :
    (∫ t in S..T, Real.log (g t / base + a) * u t) =
      base * klFun (g T / base + a) - base * klFun (g S / base + a) := by
  let K : ℝ≥0 := ⟨|Real.log a| + |Real.log (A + a)|, by positivity⟩
  have hder (z : ℝ) (hz : z ∈ Icc 0 (A * base)) :=
    regularized_kl_deriv hbase (ha.trans_le (le_add_of_nonneg_left (div_nonneg hz.1 hbase.le)))
  have hkl : LipschitzOnWith K (fun z => base * klFun (z / base + a)) (Icc 0 (A * base)) := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun z hz => (hder z hz).hasDerivWithinAt) fun z hz => ?_
    change |Real.log (z / base + a)| ≤ |Real.log a| + |Real.log (A + a)|
    have h₁ : a ≤ z / base + a := le_add_of_nonneg_left (div_nonneg hz.1 hbase.le)
    have h₂ : z / base + a ≤ A + a := add_le_add ((div_le_iff₀ hbase).mpr hz.2) le_rfl
    have hlo := Real.log_le_log ha h₁
    have hhi := Real.log_le_log (ha.trans_le h₁) h₂
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (Real.log a), abs_nonneg (Real.log (A + a)),
      neg_abs_le (Real.log a), le_abs_self (Real.log (A + a))]
  have hint (s : ℝ) (hs : s ∈ Icc S T) : IntervalIntegrable u volume S s := by
    exact hu.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hST]; exact Icc_subset_Icc le_rfl hs.2)
  have hgap (s t : ℝ) (hs : s ∈ Icc S T) (ht : t ∈ Icc S T) :
      g t - g s = ∫ r in s..t, u r := by
    have hst := hu.mono_set (uIcc_subset_Icc hs ht |>.trans (by rw [uIcc_of_le hST]))
    have h := intervalIntegral.integral_add_adjacent_intervals (hint s hs) hst
    rw [hg t ht, hg s hs]
    linarith only [h]
  let M' : ℝ≥0 := ⟨M, hM⟩
  have hgl : LipschitzOnWith M' g (Icc S T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    rw [Real.dist_eq, Real.dist_eq, hgap t s ht hs, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    rw [Real.norm_eq_abs]
    apply hb r
    exact (uIcc_subset_Icc ht hs) (uIoc_subset_uIcc hr)
  have hcomp : LipschitzOnWith (K * M') (fun t => base * klFun (g t / base + a)) (uIcc S T) := by
    rw [uIcc_of_le hST]
    exact hkl.comp hgl hval
  rw [← hcomp.absolutelyContinuousOnInterval.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae'
  · have hae : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [hu.ae_hasDerivAt_integral, hae] with t ht hne htmem
    have ht' : t ∈ uIcc S T := by rw [uIcc_of_le hST]; exact ⟨htmem.1.le, htmem.2⟩
    have hti : t ∈ Icc S T := by rwa [uIcc_of_le hST] at ht'
    have hevent : g =ᶠ[nhds t] fun r => g S + ∫ s in S..r, u s := by
      filter_upwards [Ioo_mem_nhds htmem.1 (lt_of_le_of_ne htmem.2 hne)] with x hx
      exact hg x ⟨hx.1.le, hx.2.le⟩
    have hd := ((ht ht' S (left_mem_uIcc)).const_add (g S)).congr_of_eventuallyEq hevent
    exact ((hder (g t) (hval t hti)).comp t hd).deriv.symm
  · exact ae_of_all _ fun t ht => ((not_lt_of_ge hST) (ht.1.trans_le ht.2)).elim

end OMA.KineticWindow

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

open Set MeasureTheory InformationTheory
open scoped Interval InnerProductSpace

open private IsKinetic initialDensity reflectPos reflectVel from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

def cell (r : ℝ) : Set Plane := {x | |x 0| ≤ 1 ∧ |x 1| ≤ r}
noncomputable def cellIntegral (r : ℝ) (H : Plane → Plane → ℝ) : ℝ :=
  ∫ x in cell r, ∫ v, H x v

lemma phase_slab_integrable {r : ℝ} {H : Plane → Plane → ℝ} {W : Plane → ℝ}
    (hW : Integrable W) (hH : Measurable fun q : Plane × Plane => H q.1 q.2)
    (hb : ∀ x v, |H x v| ≤ W v) :
    Integrable (fun q : Plane × Plane => H q.1 q.2) ((volume.restrict (cell r)).prod volume) := by
  haveI : IsFiniteMeasure (volume.restrict (cell r)) := rect_finite r
  exact slab_integrable _ hW hH (fun q => hb q.1 q.2)

lemma phase_eq_prod {r : ℝ} {H : Plane → Plane → ℝ}
    (hH : Integrable (fun q : Plane × Plane => H q.1 q.2) ((volume.restrict (cell r)).prod volume)) :
    cellIntegral r H = ∫ q : Plane × Plane, H q.1 q.2 ∂((volume.restrict (cell r)).prod volume) :=
  (integral_prod _ hH).symm

lemma phase_time_swap {r S T : ℝ} {Q : ℝ → Plane → Plane → ℝ} {W : Plane → ℝ}
    (hW : Integrable W) (hQ : Measurable fun p : (ℝ × Plane) × Plane => Q p.1.1 p.1.2 p.2)
    (hQb : ∀ s x v, |Q s x v| ≤ W v) (hST : S ≤ T) :
    cellIntegral r (fun x v => ∫ t in S..T, Q t (x + t • v) v) =
      ∫ t in S..T, cellIntegral r (fun x v => Q t (x + t • v) v) := by
  simp only [intervalIntegral.integral_of_le hST]
  let ρ : Measure Plane := volume.restrict (cell r)
  let σ : Measure ℝ := volume.restrict (Ioc S T)
  haveI : IsFiniteMeasure ρ := rect_finite r
  haveI : IsFiniteMeasure σ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let N (q : (Plane × Plane) × ℝ) := Q q.2 (q.1.1 + q.2 • q.1.2) q.1.2
  have hNm : Measurable N :=
    hQ.comp ((measurable_snd.prodMk (measurable_fst.fst.add
      (measurable_snd.smul measurable_fst.snd))).prodMk measurable_fst.snd)
  have hN : Integrable N ((ρ.prod volume).prod σ) := by
    refine (Integrable.comp_fst (hW.comp_snd ρ) σ).mono' hNm.aestronglyMeasurable ?_
    exact ae_of_all _ fun q => (Real.norm_eq_abs (N q)).trans_le (hQb _ _ _)
  have hslice (t : ℝ) : Integrable (fun p : Plane × Plane => N (p, t)) (ρ.prod volume) :=
    slab_integrable ρ hW (hNm.comp (measurable_id.prodMk measurable_const)) fun p => hQb _ _ _
  change (∫ x, (∫ v, (∫ t, N ((x, v), t) ∂σ)) ∂ρ) =
    ∫ t, (∫ x, (∫ v, N ((x, v), t)) ∂ρ) ∂σ
  rw [← integral_prod _ hN.integral_prod_left, ← integral_prod _ hN, integral_prod_symm _ hN]
  exact integral_congr_ae (ae_of_all _ fun t => integral_prod _ (hslice t))

lemma kl_bound_on_compact {u : ℝ} (hu : 0 ≤ u) :
    ∃ K ≥ (0 : ℝ), ∀ z ∈ Icc 0 u, |klFun z| ≤ K := by
  obtain ⟨z, hz, hzmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) u).Nonempty from ⟨0, le_rfl, hu⟩)
    continuous_klFun.abs.continuousOn
  exact ⟨|klFun z|, by positivity, fun _ hy => hzmax hy⟩

lemma log_bound_between {a u z : ℝ} (ha : 0 < a) (hlo : a ≤ z) (hhi : z ≤ u) :
    |Real.log z| ≤ |Real.log a| + |Real.log u| := by
  have h₁ := Real.log_le_log ha hlo
  have h₂ := Real.log_le_log (ha.trans_le hlo) hhi
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (Real.log a), le_abs_self (Real.log u),
    abs_nonneg (Real.log a), abs_nonneg (Real.log u)]

lemma profile_at {r c A β : ℝ} {F : ℝ → Plane → Plane → ℝ}
    (hF : IsKinetic r c A β F) (t : ℝ) (ht : 0 ≤ t) (x : Plane) :
    Prof A β (F t x) :=
  ⟨hF.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
    fun v => ⟨hF.2.1 t ht x v, hF.2.2.1 t ht x v⟩⟩

noncomputable def regularizedEntropy (r β a : ℝ) (F : Plane → Plane → ℝ) : ℝ :=
  cellIntegral r (fun x v => maxwell β v * klFun (F x v / maxwell β v + a))

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

end PartCore

section PartEnt


namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2
open Set MeasureTheory InformationTheory
open scoped Interval InnerProductSpace
open private IsKinetic initialDensity reflectPos reflectVel from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 1000000 in
lemma line_meas {Q : ℝ → Plane → Plane → ℝ}
    (h : Measurable fun p : (ℝ × Plane) × Plane => Q p.1.1 p.1.2 p.2) (x v : Plane) :
    Measurable fun t : ℝ => Q t (x + t • v) v := by
  have hp : Measurable (fun t : ℝ => ((t, x + t • v), v)) := by fun_prop
  exact h.comp hp

set_option maxHeartbeats 1000000 in
lemma coll_meas1 {f : Plane → ℝ} (hf : Measurable f) : Measurable (coll f) := by
  have hPair : Measurable (fun p : Unit × Plane => coll f p.2) :=
    coll_measurable (G := fun (_ : Unit) => f) (hf.comp measurable_snd)
  have hEmbed : Measurable (fun v : Plane => ((), v)) := measurable_const.prodMk measurable_id
  change Measurable ((fun p : Unit × Plane => coll f p.2) ∘ (fun v : Plane => ((), v)))
  exact hPair.comp hEmbed

set_option maxHeartbeats 2000000 in
theorem entropy_transport_identity {r c A β a S T : ℝ} {F : ℝ → Plane → Plane → ℝ}
    (hr : 0 < r) (hβ : 0 < β) (ha : 0 < a) (hF : IsKinetic r c A β F) (hS : 0 ≤ S) (hST : S ≤ T) :
    regularizedEntropy r β a (F T) - regularizedEntropy r β a (F S) =
      ∫ t in S..T, cellIntegral r (fun x v =>
        Real.log (F t x v / maxwell β v + a) * (c * coll (F t x) v)) := by
  have hA := profile_A_nonneg (profile_at hF 0 le_rfl 0)
  obtain ⟨K', hK', hkl⟩ := kl_bound_on_compact (show 0 ≤ A + a by positivity)
  let U := fun v => K' * maxwell β v
  have hUi : Integrable U := by
    have h : maxwell β = γ (2 * β) := by
      funext v
      unfold maxwell γ
      congr 1
      ring
    change Integrable (fun v => K' * maxwell β v)
    simp only [h]
    exact (γ_integrable (by positivity)).const_mul _
  have hMm : Measurable (maxwell β) := by unfold maxwell; fun_prop
  have hM (v : Plane) : 0 < maxwell β v := Real.exp_pos _
  have hMmrev (d : Fin 2) (v : Plane) : maxwell β (reflectVel d v) = maxwell β v := by
    unfold maxwell
    rw [vel_norm]
  let G (t : ℝ) := F (max t 0)
  have hGm : Measurable fun p : ℝ × Plane × Plane => G p.1 p.2.1 p.2.2 :=
    hF.1.comp ((measurable_fst.max measurable_const).prodMk measurable_snd)
  have hGr (t : ℝ) (ht : 0 ≤ t) : G t = F t := by simp only [G, max_eq_left ht]
  have hGprof (t : ℝ) (x : Plane) : Prof A β (G t x) :=
    profile_at hF _ (le_max_right _ _) _
  have hratio (t : ℝ) (x v : Plane) : G t x v / maxwell β v ∈ Icc 0 A :=
    ⟨div_nonneg ((hGprof t x).2 v).1 (hM v).le,
      (div_le_iff₀ (hM v)).mpr ((hGprof t x).2 v).2⟩
  let H (t : ℝ) (x v : Plane) := maxwell β v * klFun (G t x v / maxwell β v + a)
  have hHm (t : ℝ) : Measurable fun p : Plane × Plane => H t p.1 p.2 := by
    have hG : Measurable fun p : Plane × Plane => G t p.1 p.2 :=
      hGm.comp (measurable_const.prodMk measurable_id)
    have hv := hMm.comp (measurable_snd : Measurable fun p : Plane × Plane => p.2)
    exact hv.mul (measurable_klFun.comp ((hG.div hv).add_const a))
  have hHb (t : ℝ) (x v : Plane) : |H t x v| ≤ U v := by
    unfold H U
    rw [abs_mul, abs_of_pos (hM v), mul_comm K']
    refine mul_le_mul_of_nonneg_left (hkl _ ⟨?_, ?_⟩) (hM v).le
    · exact add_nonneg (hratio t x v).1 ha.le
    · exact add_le_add (hratio t x v).2 le_rfl
  have hHref (t : ℝ) (x v : Plane) (d : Fin 2) (b : ℝ)
      (hb : |b| = (if d = 0 then 1 else r)) :
      H t (reflectPos d b x) (reflectVel d v) = H t x v := by
    have hEq : G t (reflectPos d b x) (reflectVel d v) = G t x v :=
      hF.2.2.2.1 (max t 0) (le_max_right _ _) x v d b hb
    dsimp only [H]
    rw [hMmrev, hEq]
  let Q (t : ℝ) (x v : Plane) := c * coll (G t x) v
  have hQm : Measurable fun p : (ℝ × Plane) × Plane => Q p.1.1 p.1.2 p.2 :=
    (coll_measurable (G := fun p : ℝ × Plane => G p.1 p.2)
      (hGm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).const_mul c
  have hQb (t : ℝ) (x v : Plane) : |Q t x v| ≤ |c| * Cc A β * γ β v := by
    unfold Q
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (coll_bound hβ (hGprof t x) v) (abs_nonneg _)
  let Ψ (t : ℝ) (x v : Plane) := Real.log (G t x v / maxwell β v + a) * Q t x v
  have hΨm : Measurable fun p : (ℝ × Plane) × Plane => Ψ p.1.1 p.1.2 p.2 := by
    have hm := hGm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact (((hm.div (hMm.comp measurable_snd)).add_const a).log).mul hQm
  let C := |Real.log a| + |Real.log (A + a)|
  let W (v : Plane) := (C * (|c| * Cc A β)) * γ β v
  have hWi : Integrable W := (γ_integrable hβ).const_mul _
  have hΨb (t : ℝ) (x v : Plane) : |Ψ t x v| ≤ W v := by
    have hl : |Real.log (G t x v / maxwell β v + a)| ≤ C :=
      log_bound_between ha (le_add_of_nonneg_left (hratio t x v).1)
        (add_le_add (hratio t x v).2 le_rfl)
    unfold Ψ W
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hl (hQb t x v) (abs_nonneg _) (by dsimp [C]; positivity)
  have hΨref (t : ℝ) (x v : Plane) (d : Fin 2) (b : ℝ)
      (hb : |b| = (if d = 0 then 1 else r)) :
      Ψ t (reflectPos d b x) (reflectVel d v) = Ψ t x v := by
    have hS₁ (u : Plane) : G t (reflectPos d b x) (reflectVel d u) = G t x u :=
      hF.2.2.2.1 (max t 0) (le_max_right _ _) x u d b hb
    have hc_eq : coll (G t (reflectPos d b x)) (reflectVel d v) = coll (G t x) v :=
      coll_reflect d hS₁ v
    dsimp only [Ψ, Q]
    rw [hMmrev, hS₁, hc_eq]
  have hFTC (x v : Plane) : (∫ t in S..T, Ψ t (x + t • v) v) =
      H T (x + T • v) v - H S (x + S • v) v := by
    let source (t : ℝ) := Q t (x + t • v) v
    have hsrc : Measurable source := line_meas hQm x v
    let M := |c| * Cc A β * γ β v
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hQb 0 x v)
    have hi (u t : ℝ) : IntervalIntegrable source volume u t := by
      refine (intervalIntegrable_const (c := M)).mono_fun hsrc.aestronglyMeasurable ?_
      exact ae_of_all _ fun s => by
        change ‖source s‖ ≤ ‖M‖
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM0]
        exact hQb _ _ _
    have hline (t : ℝ) (ht : 0 ≤ t) :
        G t (x + t • v) v = initialDensity r x v + ∫ s in (0 : ℝ)..t, source s := by
      have h := hF.2.2.2.2 t ht x v
      rw [hGr t ht, h]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht] at hs
      change _ = c * coll (G s (x + s • v)) v
      rw [hGr s hs.1]
      rfl
    have hg (t : ℝ) (ht : t ∈ Icc S T) :
        G t (x + t • v) v = G S (x + S • v) v + ∫ s in S..t, source s := by
      rw [hline t (hS.trans ht.1), hline S hS,
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 S) (hi S t)]
      ring
    have hv (t : ℝ) (_ : t ∈ Icc S T) : G t (x + t • v) v ∈ Icc 0 (A * maxwell β v) :=
      (hGprof t _).2 v
    have hsrcB (t : ℝ) (_ : t ∈ Icc S T) : |source t| ≤ M := hQb t (x + t • v) v
    exact OMA.KineticWindow.entropy_chain ha (hM v) hM0 hST (hi S T) hsrcB
      (fun t => G t (x + t • v) v) hg hv
  have hshift (t : ℝ) : cellIntegral r (fun x v => H t (x + t • v) v) = cellIntegral r (H t) :=
    box_shift (Φ := H t) (W := U) hr (hHm t) hUi (hHb t) (hHref t) t
  have hHs (t : ℝ) : Integrable (fun p : Plane × Plane => H t (p.1 + t • p.2) p.2)
      ((volume.restrict (cell r)).prod volume) :=
    phase_slab_integrable (H := fun x v => H t (x + t • v) v) hUi ((hHm t).comp ((measurable_fst.add
      (measurable_snd.const_smul t)).prodMk measurable_snd)) (fun x v => hHb t _ v)
  calc
    _ = cellIntegral r (H T) - cellIntegral r (H S) := by rw [← hGr S hS, ← hGr T (hS.trans hST)]; rfl
    _ = cellIntegral r (fun x v => H T (x + T • v) v - H S (x + S • v) v) := by
      rw [← hshift T, ← hshift S, phase_eq_prod (hHs T), phase_eq_prod (hHs S)]
      rw [phase_eq_prod ((hHs T).sub (hHs S))]
      exact (integral_sub (hHs T) (hHs S)).symm
    _ = cellIntegral r (fun x v => ∫ t in S..T, Ψ t (x + t • v) v) := by
      congr 1
      exact funext fun x => funext fun v => (hFTC x v).symm
    _ = ∫ t in S..T, cellIntegral r (Ψ t) := by
      rw [phase_time_swap hWi hΨm hΨb hST]
      refine intervalIntegral.integral_congr fun t _ => ?_
      exact box_shift (Φ := Ψ t) (W := W) hr (hΨm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
        hWi (hΨb t) (hΨref t) t
    _ = _ := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hST] at ht
      unfold Ψ Q
      rw [hGr t (hS.trans ht.1)]

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

open Set MeasureTheory InformationTheory Filter
open scoped Interval Topology

open private IsKinetic from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

noncomputable def dIntegrand (f : Plane → ℝ) (q : (Plane × Plane) × ℝ) : ℝ :=
  B q.2 q.1 * (Real.sqrt (f (S q.2 q.1).1 * f (S q.2 q.1).2) -
    Real.sqrt (f q.1.1 * f q.1.2)) ^ 2

noncomputable def dissipation (f : Plane → ℝ) : ℝ := ∫ q, dIntegrand f q ∂ν

set_option maxHeartbeats 1000000 in
lemma dIntegrand_nonneg (f : Plane → ℝ) (q : (Plane × Plane) × ℝ) :
    0 ≤ dIntegrand f q := mul_nonneg (B_nonneg _ _) (sq_nonneg _)

set_option maxHeartbeats 1000000 in
lemma dissipation_nonneg (f : Plane → ℝ) : 0 ≤ dissipation f :=
  integral_nonneg (dIntegrand_nonneg f)

set_option maxHeartbeats 1000000 in
lemma dIntegrand_bound {A β : ℝ} (hβ : 0 < β) {f : Plane → ℝ} (hf : Prof A β f)
    (q : (Plane × Plane) × ℝ) : dIntegrand f q ≤ (2 * K A β) * (γ β q.1.1 * γ β q.1.2) := by
  have hp := pair_bound hβ hf q.2 q.1 q.1 rfl
  have hq := pair_bound hβ hf q.2 q.1 (S q.2 q.1) (S_energy q.2 q.1)
  let p := f q.1.1 * f q.1.2
  let p' := f (S q.2 q.1).1 * f (S q.2 q.1).2
  have h₁ : 0 ≤ p := mul_nonneg (hf.2 _).1 (hf.2 _).1
  have h₂ : 0 ≤ p' := mul_nonneg (hf.2 _).1 (hf.2 _).1
  have hs : (Real.sqrt p' - Real.sqrt p) ^ 2 ≤ p' + p := by
    nlinarith only [Real.sq_sqrt h₁, Real.sq_sqrt h₂,
      mul_nonneg (Real.sqrt_nonneg p') (Real.sqrt_nonneg p)]
  calc
    _ ≤ B q.2 q.1 * (p' + p) := mul_le_mul_of_nonneg_left hs (B_nonneg _ _)
    _ ≤ _ := by
      rw [mul_add]
      have h := add_le_add hq.2 hp.2
      exact h.trans_eq (by ring)

set_option maxHeartbeats 1000000 in
lemma dIntegrand_measurable {X : Type*} [MeasurableSpace X] {f : X → Plane → ℝ}
    (hf : Measurable fun p : X × Plane => f p.1 p.2) :
    Measurable fun p : X × ((Plane × Plane) × ℝ) => dIntegrand (f p.1) p.2 := by
  have hS : Measurable fun p : X × ((Plane × Plane) × ℝ) => S p.2.2 p.2.1 :=
    S_continuous.measurable.comp measurable_snd
  have hB : Measurable fun p : X × ((Plane × Plane) × ℝ) => B p.2.2 p.2.1 :=
    B_continuous.measurable.comp measurable_snd
  have h₁ := hf.comp (measurable_fst.prodMk hS.fst)
  have h₂ := hf.comp (measurable_fst.prodMk hS.snd)
  have h₃ : Measurable fun p : X × ((Plane × Plane) × ℝ) => f p.1 p.2.1.1 :=
    hf.comp (measurable_fst.prodMk measurable_snd.fst.fst)
  have h₄ : Measurable fun p : X × ((Plane × Plane) × ℝ) => f p.1 p.2.1.2 :=
    hf.comp (measurable_fst.prodMk measurable_snd.fst.snd)
  exact hB.mul (((h₁.mul h₂).sqrt.sub (h₃.mul h₄).sqrt).pow_const 2)

set_option maxHeartbeats 1000000 in
lemma dIntegrand_slice_measurable {f : Plane → ℝ} (hf : Measurable f) :
    Measurable (dIntegrand f) := by
  let p (q : (Plane × Plane) × ℝ) := f q.1.1 * f q.1.2
  let q' (q : (Plane × Plane) × ℝ) := f (S q.2 q.1).1 * f (S q.2 q.1).2
  have hp : Measurable p := (hf.comp measurable_fst.fst).mul (hf.comp measurable_fst.snd)
  have hq : Measurable q' :=
    (hf.comp S_continuous.measurable.fst).mul (hf.comp S_continuous.measurable.snd)
  exact B_continuous.measurable.mul (((hq.sqrt.sub hp.sqrt).pow_const 2))

set_option maxHeartbeats 2000000 in
lemma dissipation_bound {A β : ℝ} (hβ : 0 < β) {f : Plane → ℝ} (hf : Prof A β f) :
    dissipation f ≤ ∫ q, (2 * K A β) * (γ β q.1.1 * γ β q.1.2) ∂ν := by
  have hm := dIntegrand_slice_measurable hf.1
  have hi := dom_integrable hβ (2 * K A β)
  exact integral_mono
    (hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dIntegrand_nonneg f q)]
      exact dIntegrand_bound hβ hf q))
    hi (dIntegrand_bound hβ hf)

noncomputable def entropyError (A β a : ℝ) : ℝ :=
  2 * (|Real.log a| + |Real.log (A + a)|) * perturbationConst A β a * (∫ v, γ β v)

set_option maxHeartbeats 1000000 in
lemma entropy_source_bound {A β a : ℝ} (hβ : 0 < β) {f : Plane → ℝ}
    (hf : Prof A β f) (ha : 0 < a) :
    2 * (∫ v, Real.log (f v / maxwell β v + a) * coll f v) ≤
      -dissipation (fun v => f v + a * maxwell β v) + entropyError A β a := by
  let g := fun v => f v + a * maxwell β v
  let P := fun v => Real.log (f v / maxwell β v + a)
  let C := |Real.log a| + |Real.log (A + a)|
  have hA := profile_A_nonneg hf
  have hM (v : Plane) : 0 < maxwell β v := Real.exp_pos _
  have hm : Measurable (maxwell β) := by unfold maxwell; fun_prop
  have hp : Measurable P := ((hf.1.div hm).add_const a).log
  have hP (v : Plane) : |P v| ≤ C := by
    apply log_bound_between ha
    · exact le_add_of_nonneg_left (div_nonneg (hf.2 v).1 (hM v).le)
    · exact add_le_add ((div_le_iff₀ (hM v)).mpr (hf.2 v).2) le_rfl
  have hpEq (v : Plane) : Real.log (g v / maxwell β v) = P v := by
    dsimp only [P, g]
    rw [add_div, mul_div_cancel_right₀ _ (hM v).ne']
  have hg := regularized_profile hf ha.le
  have hreg := regularized_entropy_pair hβ hf ha
  change 2 * (∫ v, Real.log (g v / maxwell β v) * coll g v) ≤ -dissipation g at hreg
  simp_rw [hpEq] at hreg
  have hint (U : ℝ) (u : Plane → ℝ) (hu : Prof U β u) :
      Integrable (fun v => P v * coll u v) := by
    have hmu : Measurable (coll u) := coll_meas1 hu.1
    refine ((γ_integrable hβ).const_mul (C * Cc U β)).mono'
      (hp.mul hmu).aestronglyMeasurable ?_
    refine ae_of_all _ fun v => ?_
    rw [Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_mul (hP v) (coll_bound hβ hu v) (abs_nonneg _) (by dsimp [C]; positivity)
  have hdiff : (∫ v, P v * (coll f v - coll g v)) ≤
      C * perturbationConst A β a * ∫ v, γ β v := by
    have h := norm_integral_le_of_norm_le
      ((γ_integrable hβ).const_mul (C * perturbationConst A β a)) (f := fun v => P v * (coll f v - coll g v))
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, mul_assoc]
        exact mul_le_mul (hP v) (collision_regularization_bound hβ hf ha.le v) (abs_nonneg _)
          (by dsimp [C]; positivity))
    rw [integral_const_mul, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  simp_rw [mul_sub] at hdiff
  rw [integral_sub (hint A f hf) (hint (A + a) g hg)] at hdiff
  unfold entropyError
  linarith only [hreg, hdiff, show 2 * C * perturbationConst A β a * (∫ v, γ β v) =
      2 * (C * perturbationConst A β a * (∫ v, γ β v)) by ring]

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

open Set MeasureTheory Filter
open scoped Interval Topology

open private IsKinetic from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 1000000 in
lemma intervalIntegrable_spatial {r S T C : ℝ} {J : ℝ → Plane → ℝ}
    (hm : Measurable fun q : ℝ × Plane => J q.1 q.2) (hJ : ∀ t x, |J t x| ≤ C)
    (hST : S ≤ T) :
    IntervalIntegrable (fun t => ∫ x in cell r, J t x) volume S T := by
  let ρ : Measure Plane := volume.restrict (cell r)
  let σ : Measure ℝ := volume.restrict (Ioc S T)
  haveI : IsFiniteMeasure ρ := rect_finite r
  haveI : IsFiniteMeasure σ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun q : ℝ × Plane => J q.1 q.2) (σ.prod ρ) :=
    (integrable_const C).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun q => (Real.norm_eq_abs _).trans_le (hJ _ _))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hST]
  exact hi.integral_prod_left

set_option maxHeartbeats 2000000 in
theorem regularized_entropy_dissipation {r c A β a S T : ℝ}
    {F : ℝ → Plane → Plane → ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hβ : 0 < β)
    (ha : 0 < a) (hF : IsKinetic r c A β F) (hS : 0 ≤ S) (hST : S ≤ T) :
    2 * (regularizedEntropy r β a (F T) - regularizedEntropy r β a (F S)) +
        c * (∫ t in S..T, ∫ x in cell r, dissipation (fun v => F t x v + a * maxwell β v)) ≤
      (volume.real (cell r)) * (T - S) * c * entropyError A β a := by
  let G (t : ℝ) := F (max t 0)
  have hGr (t : ℝ) (ht : 0 ≤ t) : G t = F t := by simp only [G, max_eq_left ht]
  have hprof (t : ℝ) (x : Plane) : Prof A β (G t x) := profile_at hF _ (le_max_right _ _) _
  have hGm : Measurable fun p : (ℝ × Plane) × Plane => G p.1.1 p.1.2 p.2 :=
    hF.1.comp (((measurable_fst.fst.max measurable_const).prodMk
      (measurable_fst.snd.prodMk measurable_snd)))
  let H (t : ℝ) (x : Plane) (v : Plane) := G t x v + a * maxwell β v
  let Ψ (t : ℝ) (x : Plane) (v : Plane) :=
    Real.log (G t x v / maxwell β v + a) * coll (G t x) v
  let J (t : ℝ) (x : Plane) := ∫ v, Ψ t x v
  let D (t : ℝ) (x : Plane) := dissipation (H t x)
  let C := |Real.log a| + |Real.log (A + a)|
  let W (v : Plane) := C * Cc A β * γ β v
  have hMm : Measurable (maxwell β) := by unfold maxwell; fun_prop
  have hM (v : Plane) : 0 < maxwell β v := Real.exp_pos _
  have hHm : Measurable fun p : (ℝ × Plane) × Plane => H p.1.1 p.1.2 p.2 :=
    hGm.add ((hMm.comp measurable_snd).const_mul a)
  have hΨm : Measurable fun p : (ℝ × Plane) × Plane => Ψ p.1.1 p.1.2 p.2 :=
    (((hGm.div (hMm.comp measurable_snd)).add_const a).log).mul (coll_measurable (G := fun p : ℝ × Plane => G p.1 p.2) hGm)
  have hJm : Measurable fun p : ℝ × Plane => J p.1 p.2 :=
    hΨm.stronglyMeasurable.integral_prod_right'.measurable
  haveI : SFinite ν := by unfold ν; infer_instance
  have hDm : Measurable fun p : ℝ × Plane => D p.1 p.2 :=
    (dIntegrand_measurable (f := fun p : ℝ × Plane => H p.1 p.2) hHm).stronglyMeasurable.integral_prod_right' (ν := ν) |>.measurable
  have hWi : Integrable W := (γ_integrable hβ).const_mul _
  have hΨb (t : ℝ) (x v : Plane) : |Ψ t x v| ≤ W v := by
    have h₀ : 0 ≤ G t x v / maxwell β v := div_nonneg ((hprof t x).2 v).1 (hM v).le
    have h₁ : G t x v / maxwell β v ≤ A := (div_le_iff₀ (hM v)).mpr ((hprof t x).2 v).2
    have hl := log_bound_between ha (le_add_of_nonneg_left h₀) (add_le_add h₁ le_rfl)
    unfold Ψ W
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hl (coll_bound hβ (hprof t x) v) (abs_nonneg _) (show 0 ≤ C by dsimp [C]; positivity)
  have hJb (t : ℝ) (x : Plane) : |J t x| ≤ ∫ v, W v := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hWi (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (hΨb t x v))
  let B' := ∫ q, (2 * K (A + a) β) * (γ β q.1.1 * γ β q.1.2) ∂ν
  have hDb (t : ℝ) (x : Plane) : |D t x| ≤ B' := by
    rw [abs_of_nonneg (dissipation_nonneg _)]
    exact dissipation_bound hβ (regularized_profile (hprof t x) ha.le)
  have hJi := intervalIntegrable_spatial (r := r) hJm hJb (S := S) (T := T) hST
  have hDi := intervalIntegrable_spatial (r := r) hDm hDb (S := S) (T := T) hST
  haveI : IsFiniteMeasure (volume.restrict (cell r)) := rect_finite r
  have hs (t : ℝ) : 2 * (∫ x in cell r, J t x) ≤
      -(∫ x in cell r, D t x) + (volume.real (cell r)) * entropyError A β a := by
    have hj : IntegrableOn (J t) (cell r) :=
      (integrable_const (∫ v, W v)).mono'
        (hJm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hJb t x))
    have hd : IntegrableOn (D t) (cell r) :=
      (integrable_const B').mono'
        (hDm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hDb t x))
    have hi := integral_mono (hj.const_mul (2 : ℝ)) (hd.neg.add (integrable_const (entropyError A β a)))
      (fun x => entropy_source_bound hβ (hprof t x) ha)
    have heq := integral_add (f := fun x => -D t x) (g := fun _ => entropyError A β a)
      hd.neg (integrable_const (entropyError A β a))
    simp only [Pi.add_apply, Pi.neg_apply, integral_neg, integral_const, smul_eq_mul,
      Measure.restrict_apply_univ, measureReal_def] at heq
    change (∫ x in cell r, 2 * J t x) ≤ ∫ x in cell r, -D t x + entropyError A β a at hi
    rw [heq, integral_const_mul] at hi
    exact hi
  have hI := intervalIntegral.integral_mono_on hST (hJi.const_mul (2 : ℝ))
    (hDi.neg.add (intervalIntegrable_const (c := volume.real (cell r) * entropyError A β a)))
    (fun t _ => hs t)
  have hI' : 2 * (∫ t in S..T, ∫ x in cell r, J t x) ≤
      -(∫ t in S..T, ∫ x in cell r, D t x) +
      (T - S) * (volume.real (cell r) * entropyError A β a) := by
    have heq := intervalIntegral.integral_add
      (f := fun t => -(∫ x in cell r, D t x))
      (g := fun _ => volume.real (cell r) * entropyError A β a)
      hDi.neg (intervalIntegrable_const (c := volume.real (cell r) * entropyError A β a))
    simp only [Pi.add_apply, Pi.neg_apply, intervalIntegral.integral_neg,
      intervalIntegral.integral_const, smul_eq_mul] at heq
    have hI2 : 2 * (∫ t in S..T, ∫ x in cell r, J t x) ≤
        ∫ t in S..T, (-(∫ x in cell r, D t x) + volume.real (cell r) * entropyError A β a) := by
      rw [← intervalIntegral.integral_const_mul]; exact hI
    exact hI2.trans_eq heq
  have hE := entropy_transport_identity hr hβ ha hF hS hST
  have hJ :
      (∫ t in S..T, cellIntegral r (fun x v =>
        Real.log (F t x v / maxwell β v + a) * (c * coll (F t x) v))) =
      c * (∫ t in S..T, ∫ x in cell r, J t x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hST] at ht
    change (∫ x in cell r, ∫ v,
      Real.log (F t x v / maxwell β v + a) * (c * coll (F t x) v)) =
      c * ∫ x in cell r, J t x
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [J, Ψ]
    rw [hGr t (hS.trans ht.1), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun v => by ring)
  have hD :
      (∫ t in S..T, ∫ x in cell r, dissipation (fun v => F t x v + a * maxwell β v)) =
        ∫ t in S..T, ∫ x in cell r, D t x := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hST] at ht
    simp only [D, H, hGr t (hS.trans ht.1)]
  rw [hE, hJ, hD]
  have hscaled := mul_le_mul_of_nonneg_left hI' hc
  linarith only [hscaled, show
    c * (-(∫ t in S..T, ∫ x in cell r, D t x) + (T - S) * (volume.real (cell r) * entropyError A β a)) =
      -(c * (∫ t in S..T, ∫ x in cell r, D t x)) +
        volume.real (cell r) * (T - S) * c * entropyError A β a by ring,
    show c * (2 * ∫ t in S..T, ∫ x in cell r, J t x) =
      2 * (c * ∫ t in S..T, ∫ x in cell r, J t x) by ring]

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

open Set MeasureTheory InformationTheory Filter
open scoped Interval Topology

open private IsKinetic from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

noncomputable def regStep (n : ℕ) : ℝ := Real.exp (-(n : ℝ))

set_option maxHeartbeats 1000000 in
lemma regStep_pos (n : ℕ) : 0 < regStep n := Real.exp_pos _
set_option maxHeartbeats 1000000 in
lemma regStep_le_one (n : ℕ) : regStep n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))

set_option maxHeartbeats 1000000 in
lemma regStep_limit : Tendsto regStep atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop

set_option maxHeartbeats 1000000 in
lemma entropyError_limit {A β : ℝ} (hA : 0 ≤ A) :
    Tendsto (fun n => entropyError A β (regStep n)) atTop (𝓝 0) := by
  have hs :
      Tendsto (fun n => regStep n * |Real.log (regStep n)|) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    convert h using 1
    funext n
    simp [regStep, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_comm]
  have hs' :
      Tendsto (fun n => regStep n * |Real.log (A + regStep n)|) atTop (𝓝 0) := by
    rcases hA.eq_or_lt with heq | hA'
    · simpa only [← heq, zero_add] using hs
    · have ht : Tendsto (fun n => A + regStep n) atTop (𝓝 A) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := A)).add regStep_limit
      have hl := ((Real.continuousAt_log hA'.ne').tendsto.comp ht).abs
      simpa only [zero_mul, Function.comp_apply] using regStep_limit.mul hl
  have hsum : Tendsto (fun n => regStep n *
      (|Real.log (regStep n)| + |Real.log (A + regStep n)|)) atTop (𝓝 0) := by
    simpa only [mul_add, add_zero] using hs.add hs'
  have hlin : Tendsto (fun n => 2 * A + regStep n) atTop (𝓝 (2 * A)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := 2 * A)).add regStep_limit
  have hh := (hsum.mul hlin).const_mul
    (2 * (2 * (1 + 1 / β)) * (∫ w, γ β w) * (2 * Real.pi) * (∫ w, γ β w))
  simp only [zero_mul, mul_zero] at hh
  refine hh.congr fun n => ?_
  unfold entropyError perturbationConst
  ring

set_option maxHeartbeats 1000000 in
lemma entropy_limit {r A β t : ℝ} {F : Plane → Plane → ℝ}
    (hβ : 0 < β) (hA : 0 ≤ A) (hF : Measurable fun p : Plane × Plane => F p.1 p.2)
    (hprof : ∀ x, Prof A β (F x)) :
    Tendsto (fun n => regularizedEntropy r β (regStep n) F) atTop
      (𝓝 (regularizedEntropy r β 0 F)) := by
  obtain ⟨C, hC, hkl⟩ := kl_bound_on_compact (show 0 ≤ A + 1 by positivity)
  let G (a : ℝ) (p : Plane × Plane) := maxwell β p.2 * klFun (F p.1 p.2 / maxwell β p.2 + a)
  let ρ : Measure (Plane × Plane) := (volume.restrict (cell r)).prod volume
  haveI : IsFiniteMeasure (volume.restrict (cell r)) := rect_finite r
  have hM (v : Plane) : 0 < maxwell β v := Real.exp_pos _
  have hMm : Measurable (maxwell β) := by unfold maxwell; fun_prop
  have hgm (a : ℝ) : Measurable (G a) :=
    (hMm.comp measurable_snd).mul (measurable_klFun.comp
      ((hF.div (hMm.comp measurable_snd)).add_const a))
  have hgb (a : ℝ) (ha : a ∈ Icc 0 1) (p : Plane × Plane) : |G a p| ≤ C * maxwell β p.2 := by
    unfold G
    rw [abs_mul, abs_of_pos (hM _), mul_comm C]
    refine mul_le_mul_of_nonneg_left (hkl _ ⟨?_, ?_⟩) (hM _).le
    · exact add_nonneg (div_nonneg ((hprof _).2 _).1 (hM _).le) ha.1
    · exact add_le_add ((div_le_iff₀ (hM _)).mpr ((hprof _).2 _).2) ha.2
  have hWi : Integrable (fun v => C * maxwell β v) := by
    have h : maxwell β = γ (2 * β) := by
      funext v
      unfold maxwell γ
      congr 1
      ring
    simp only [h]
    exact (γ_integrable (by positivity)).const_mul C
  have hd : Integrable (fun p : Plane × Plane => C * maxwell β p.2) ρ := hWi.comp_snd _
  have hi (a : ℝ) (ha : a ∈ Icc 0 1) : Integrable (G a) ρ :=
    hd.mono' (hgm a).aestronglyMeasurable
      (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hgb a ha p))
  have hl (p : Plane × Plane) : Continuous (fun a => G a p) := by unfold G; fun_prop
  have hn (n : ℕ) : regStep n ∈ Icc 0 1 := ⟨(regStep_pos n).le, regStep_le_one n⟩
  have h := tendsto_integral_of_dominated_convergence
    (μ := ρ) (F := fun n => G (regStep n)) (f := G 0)
    (fun p => C * maxwell β p.2) (fun n => (hgm _).aestronglyMeasurable) hd
    (fun n => ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hgb _ (hn n) p))
    (ae_of_all _ fun p => (hl p).continuousAt.tendsto.comp regStep_limit)
  have heq (a : ℝ) (ha : a ∈ Icc 0 1) : regularizedEntropy r β a F = ∫ p, G a p ∂ρ :=
    phase_eq_prod (hi a ha)
  simpa only [← heq 0 (by norm_num), ← heq _ (hn _)] using h

set_option maxHeartbeats 2000000 in
lemma dRegularized_limit {A β : ℝ} (hβ : 0 < β) {f : Plane → ℝ} (hf : Prof A β f) :
    Tendsto (fun n => dissipation (fun v => f v + regStep n * maxwell β v)) atTop
      (𝓝 (dissipation f)) := by
  let G (a : ℝ) (v : Plane) := f v + a * maxwell β v
  have hMm : Measurable (maxwell β) := by unfold maxwell; fun_prop
  have hD (a : ℝ) : Measurable (dIntegrand (G a)) := by
    exact dIntegrand_slice_measurable (hf.1.add (hMm.const_mul a))
  have hbound (n : ℕ) : Prof (A + 1) β (G (regStep n)) := by
    have h := regularized_profile hf (regStep_pos n).le
    exact ⟨h.1, fun v => ⟨(h.2 v).1, (h.2 v).2.trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (regStep_le_one n)) (Real.exp_nonneg _))⟩⟩
  have hlim (p : (Plane × Plane) × ℝ) : Continuous (fun a => dIntegrand (G a) p) := by
    unfold dIntegrand G
    fun_prop
  unfold dissipation
  refine tendsto_integral_of_dominated_convergence
    (fun q => (2 * K (A + 1) β) * (γ β q.1.1 * γ β q.1.2))
    (fun n => (hD (regStep n)).aestronglyMeasurable) (dom_integrable hβ _) ?_ ?_
  · intro n
    exact ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dIntegrand_nonneg _ _)]
      exact dIntegrand_bound hβ (hbound n) q
  · refine ae_of_all _ fun p => ?_
    have h0 : dIntegrand (G 0) p = dIntegrand f p := by
      have : G 0 = f := by funext v; simp [G]
      rw [this]
    have h := (hlim p).continuousAt.tendsto (x := 0)
    simp only [h0] at h
    exact h.comp regStep_limit

set_option maxHeartbeats 1000000 in
lemma dSpacetime_limit {r c A β S T : ℝ} {F : ℝ → Plane → Plane → ℝ}
    (hβ : 0 < β) (hF : IsKinetic r c A β F) (hS : 0 ≤ S) (hST : S ≤ T) :
    Tendsto (fun n => ∫ t in S..T, ∫ x in cell r,
      dissipation (fun v => F t x v + regStep n * maxwell β v)) atTop
      (𝓝 (∫ t in S..T, ∫ x in cell r, dissipation (F t x))) := by
  let ρ : Measure Plane := volume.restrict (cell r)
  let σ : Measure ℝ := volume.restrict (Ioc S T)
  haveI : IsFiniteMeasure ρ := rect_finite r
  haveI : IsFiniteMeasure σ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let G (n : ℕ) (t : ℝ) (x v : Plane) := F t x v + regStep n * maxwell β v
  let D (n : ℕ) (p : ℝ × Plane) := dissipation (G n p.1 p.2)
  have hMm : Measurable (maxwell β) := by unfold maxwell; fun_prop
  have hFm : Measurable fun p : (ℝ × Plane) × Plane => F p.1.1 p.1.2 p.2 :=
    hF.1.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hm (n : ℕ) : Measurable (D n) := by
    have h : Measurable fun p : (ℝ × Plane) × Plane => G n p.1.1 p.1.2 p.2 :=
      hFm.add ((hMm.comp measurable_snd).const_mul _)
    haveI : SFinite ν := by unfold ν; infer_instance
    exact (dIntegrand_measurable (f := fun p : ℝ × Plane => G n p.1 p.2) h).stronglyMeasurable.integral_prod_right' (ν := ν) |>.measurable
  let B' := ∫ q, (2 * K (A + 1) β) * (γ β q.1.1 * γ β q.1.2) ∂ν
  have hb (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : Plane) : |D n (t, x)| ≤ B' := by
    rw [abs_of_nonneg (dissipation_nonneg _)]
    have h := regularized_profile (profile_at hF t ht x) (regStep_pos n).le
    exact dissipation_bound hβ (f := G n t x) (A := A + 1)
      ⟨h.1, fun v => ⟨(h.2 v).1, (h.2 v).2.trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (regStep_le_one n)) (Real.exp_nonneg _))⟩⟩
  have hlim (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun n => ∫ x, D n (t, x) ∂ρ) atTop (𝓝 (∫ x, dissipation (F t x) ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B')
      (fun n => ((hm n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hb n t ht x))
      (ae_of_all _ fun x => dRegularized_limit hβ (profile_at hF t ht x))
  simp only [intervalIntegral.integral_of_le hST]
  refine tendsto_integral_of_dominated_convergence (μ := σ) (fun _ => ρ.real univ * B')
    (fun n => (hm n).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ)) (s := Ioc S T)] with t ht
    refine (norm_integral_le_of_norm_le (μ := ρ) (integrable_const B') (ae_of_all _ fun x =>
      (Real.norm_eq_abs _).trans_le (hb n t (hS.trans ht.1.le) x))).trans_eq ?_
    rw [integral_const, smul_eq_mul]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ)) (s := Ioc S T)] with t ht
    exact hlim t (hS.trans ht.1.le)

set_option maxHeartbeats 2000000 in
theorem integrated_entropy_dissipation {r c A β S T : ℝ} {F : ℝ → Plane → Plane → ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hβ : 0 < β) (hF : IsKinetic r c A β F) (hS : 0 ≤ S) (hST : S ≤ T) :
    2 * (regularizedEntropy r β 0 (F T) - regularizedEntropy r β 0 (F S)) +
      c * (∫ t in S..T, ∫ x in cell r, dissipation (F t x)) ≤ 0 := by
  have ht := hS.trans hST
  have hA := profile_A_nonneg (profile_at hF 0 le_rfl 0)
  have hE (t : ℝ) (ht : 0 ≤ t) := entropy_limit (r := r) (t := t) hβ hA
    (hF.1.comp (measurable_const.prodMk measurable_id)) (profile_at hF t ht)
  have hL := (((hE T ht).sub (hE S hS)).const_mul 2).add
    ((dSpacetime_limit hβ hF hS hST).const_mul c)
  have hR := (entropyError_limit (β := β) hA).const_mul (volume.real (cell r) * (T - S) * c)
  simp only [mul_zero] at hR
  exact le_of_tendsto_of_tendsto' hL hR (fun n =>
    regularized_entropy_dissipation hr hc hβ (regStep_pos n) hF hS hST)

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

namespace OMA.KineticWindow

open MeasureTheory

set_option maxHeartbeats 1000000 in
theorem integral_cauchy_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) (hg₂ : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have hfg : Integrable (fun x => f x * g x) μ := by
    refine ((hf₂.add hg₂).const_mul (1 / 2 : ℝ)).mono' (hf.mul hg) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |f x| * |g x| ≤ (1 / 2 : ℝ) * (f x ^ 2 + g x ^ 2)
    nlinarith only [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  let a := ∫ x, f x ^ 2 ∂μ
  let b := ∫ x, f x * g x ∂μ
  let c := ∫ x, g x ^ 2 ∂μ
  have h (t : ℝ) : 0 ≤ a * (t * t) + (2 * b) * t + c := by
    have h₀ : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have h₁ : (∫ x, (t * f x + g x) ^ 2 ∂μ) =
        ∫ x, (t * t) * f x ^ 2 + ((2 * t) * (f x * g x)) + g x ^ 2 ∂μ := by
      exact integral_congr_ae (ae_of_all _ fun _ => by ring)
    have h₃ := integral_add ((hf₂.const_mul (t * t)).add (hfg.const_mul (2 * t))) hg₂
    have h₂ := integral_add (hf₂.const_mul (t * t)) (hfg.const_mul (2 * t))
    simp only [Pi.add_apply] at h₃ h₂
    rw [h₁, h₃, h₂, integral_const_mul, integral_const_mul] at h₀
    change _ ≤ (t * t) * a + (2 * t) * b + c at h₀
    linarith only [h₀, show (t * t) * a + (2 * t) * b + c = a * (t * t) + (2 * b) * t + c by ring]
  have hdisc := discrim_le_zero h
  unfold discrim at hdisc
  change b ^ 2 ≤ a * c
  nlinarith only [hdisc]

end OMA.KineticWindow

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

open Set MeasureTheory
open scoped InnerProductSpace

set_option maxHeartbeats 2000000 in
theorem collision_norm_sq_le_dissipation {A β : ℝ} (hβ : 0 < β)
    {f : Plane → ℝ} (hf : Prof A β f) :
    (∫ v, |coll f v|) ^ 2 ≤ dissipation f *
      (∫ q, (4 * K A β) * (γ β q.1.1 * γ β q.1.2) ∂ν) := by
  let P (q : (Plane × Plane) × ℝ) := f q.1.1 * f q.1.2
  let Q (q : (Plane × Plane) × ℝ) := f (S q.2 q.1).1 * f (S q.2 q.1).2
  let b (q : (Plane × Plane) × ℝ) := B q.2 q.1
  let U (q : (Plane × Plane) × ℝ) := Real.sqrt (b q) * |Real.sqrt (Q q) - Real.sqrt (P q)|
  let V (q : (Plane × Plane) × ℝ) := Real.sqrt (b q) * (Real.sqrt (Q q) + Real.sqrt (P q))
  have hP (q : (Plane × Plane) × ℝ) : 0 ≤ P q := mul_nonneg (hf.2 _).1 (hf.2 _).1
  have hQ (q : (Plane × Plane) × ℝ) : 0 ≤ Q q := mul_nonneg (hf.2 _).1 (hf.2 _).1
  have hB (q : (Plane × Plane) × ℝ) : 0 ≤ b q := B_nonneg _ _
  have hmP : Measurable P := (hf.1.comp measurable_fst.fst).mul (hf.1.comp measurable_fst.snd)
  have hmQ : Measurable Q :=
    (hf.1.comp S_continuous.measurable.fst).mul (hf.1.comp S_continuous.measurable.snd)
  have hmU : Measurable U := B_continuous.measurable.sqrt.mul ((hmQ.sqrt.sub hmP.sqrt).abs)
  have hmV : Measurable V := B_continuous.measurable.sqrt.mul ((hmQ.sqrt.add hmP.sqrt))
  have hU₂ (q : (Plane × Plane) × ℝ) : U q ^ 2 = dIntegrand f q := by
    dsimp only [U]
    rw [mul_pow, sq_abs, Real.sq_sqrt (hB q)]
    rfl
  have hV₂ (q : (Plane × Plane) × ℝ) : V q ^ 2 ≤ (4 * K A β) * (γ β q.1.1 * γ β q.1.2) := by
    have hp := pair_bound hβ hf q.2 q.1 q.1 rfl
    have hq := pair_bound hβ hf q.2 q.1 (S q.2 q.1) (S_energy q.2 q.1)
    have hsq : (Real.sqrt (Q q) + Real.sqrt (P q)) ^ 2 ≤ 2 * (Q q + P q) := by
      nlinarith only [Real.sq_sqrt (hP q), Real.sq_sqrt (hQ q),
        sq_nonneg (Real.sqrt (Q q) - Real.sqrt (P q))]
    dsimp only [V]
    rw [mul_pow, Real.sq_sqrt (hB q)]
    refine (mul_le_mul_of_nonneg_left hsq (hB q)).trans ?_
    change B q.2 q.1 * (2 * (Q q + P q)) ≤ _
    dsimp only [Q, P]
    linarith only [hp.2, hq.2, show
      B q.2 q.1 * (2 * (f (S q.2 q.1).1 * f (S q.2 q.1).2 + f q.1.1 * f q.1.2)) =
      2 * ((B q.2 q.1 * (f (S q.2 q.1).1 * f (S q.2 q.1).2)) +
        (B q.2 q.1 * (f q.1.1 * f q.1.2))) by ring,
      show (4 * K A β) * (γ β q.1.1 * γ β q.1.2) =
        4 * (K A β * (γ β q.1.1 * γ β q.1.2)) by ring]
  have hUi : Integrable (fun q => U q ^ 2) ν :=
    (dom_integrable hβ (2 * K A β)).mono' (hmU.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hU₂]; exact dIntegrand_bound hβ hf q)
  have hVi : Integrable (fun q => V q ^ 2) ν :=
    (dom_integrable hβ (4 * K A β)).mono' (hmV.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hV₂ q)
  have hh (q : (Plane × Plane) × ℝ) : U q * V q = b q * |Q q - P q| := by
    dsimp only [U, V]
    have hfact : (Real.sqrt (Q q) - Real.sqrt (P q)) * (Real.sqrt (Q q) + Real.sqrt (P q)) =
        Q q - P q := by
      nlinarith only [Real.sq_sqrt (hQ q), Real.sq_sqrt (hP q)]
    rw [← hfact, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    calc
      _ = (Real.sqrt (b q)) ^ 2 * (|Real.sqrt (Q q) - Real.sqrt (P q)| *
          (Real.sqrt (Q q) + Real.sqrt (P q))) := by ring
      _ = _ := by rw [Real.sq_sqrt (hB q)]
  have hUiVi : Integrable (fun q => U q * V q) ν := by
    refine ((hUi.add hVi).const_mul (1 / 2 : ℝ)).mono' (hmU.mul hmV).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, hh, abs_of_nonneg (mul_nonneg (hB q) (abs_nonneg _))]
    rw [← hh]
    change U q * V q ≤ (1 / 2 : ℝ) * (U q ^ 2 + V q ^ 2)
    nlinarith only [sq_nonneg (U q - V q)]
  let φ (v : Plane) := if 0 ≤ coll f v then (1 : ℝ) else -1
  have hφ (v : Plane) : φ v * coll f v = |coll f v| := by
    unfold φ
    split_ifs with hh
    · simp [abs_of_nonneg hh]
    · simp [abs_of_neg (lt_of_not_ge hh)]
  have hφb (v : Plane) : |φ v| ≤ 1 := by unfold φ; split_ifs <;> norm_num
  have hφm : Measurable φ := by
    have hPair : Measurable (fun p : Unit × Plane => coll f p.2) :=
      coll_measurable (G := fun (_ : Unit) => f) (hf.1.comp measurable_snd)
    have hEmbed : Measurable (fun v : Plane => ((), v)) := measurable_const.prodMk measurable_id
    have hm : Measurable (coll f) := by
      change Measurable ((fun p : Unit × Plane => coll f p.2) ∘ (fun v : Plane => ((), v)))
      exact hPair.comp hEmbed
    exact Measurable.ite (measurableSet_le measurable_const hm) measurable_const measurable_const
  have hmS : Measurable fun q : (Plane × Plane) × ℝ => S q.2 q.1 := S_continuous.measurable
  have hG := joint_integrable hβ hf hφm hφb measurable_fst hmS (fun q => S_energy q.2 q.1)
  have hL := joint_integrable (Q := Prod.fst) hβ hf hφm hφb measurable_fst measurable_fst (fun _ => rfl)
  let J (q : (Plane × Plane) × ℝ) := φ q.1.1 * (b q * Q q) - φ q.1.1 * (b q * P q)
  have hJi : Integrable J ν := hG.sub hL
  have hJ : (∫ q, J q ∂ν) = ∫ v, |coll f v| := by
    rw [iterated hJi]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [← hφ v]
    unfold coll
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun θ => by
      simp only [J, b, B, Q, P, S_fst, S_snd]; ring)
  have hb : (∫ v, |coll f v|) ≤ ∫ q, U q * V q ∂ν := by
    rw [← hJ]
    refine integral_mono hJi hUiVi fun q => ?_
    rw [hh]
    have heq : J q = φ q.1.1 * (b q * (Q q - P q)) := by unfold J; ring
    rw [heq]
    calc
      _ ≤ |φ q.1.1 * (b q * (Q q - P q))| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hB q)]
        exact mul_le_of_le_one_left (mul_nonneg (hB q) (abs_nonneg _)) (hφb _)
  have hcs := OMA.KineticWindow.integral_cauchy_sq hmU.aestronglyMeasurable hmV.aestronglyMeasurable hUi hVi
  have hd : (∫ q, U q ^ 2 ∂ν) = dissipation f := by unfold dissipation; simp only [hU₂]
  rw [hd] at hcs
  exact (pow_le_pow_left₀ (integral_nonneg fun v => abs_nonneg (coll f v)) hb 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left (integral_mono hVi (dom_integrable hβ _) hV₂)
      (dissipation_nonneg f)))

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

namespace OMA.KineticWindow

open MeasureTheory InformationTheory

set_option maxHeartbeats 1000000 in
lemma hellinger_le_kl {z : ℝ} (hz : 0 ≤ z) :
    (Real.sqrt z - 1) ^ 2 ≤ klFun z := by
  rcases hz.eq_or_lt with heq | hp
  · simp [← heq, klFun_zero]
  · have h : 0 ≤ 2 * Real.sqrt z * klFun (Real.sqrt z) :=
      mul_nonneg (by positivity) (klFun_nonneg (Real.sqrt_nonneg _))
    rw [klFun_apply, Real.log_sqrt hp.le] at h
    rw [klFun_apply]
    have hsq := Real.sq_sqrt hp.le
    nlinarith only [h, hsq, congrArg (fun x : ℝ => x * Real.log z) hsq]

set_option maxHeartbeats 1000000 in
lemma hellinger_eq_rescaled {f g : ℝ} (hf : 0 ≤ f) (hg : 0 < g) :
    (Real.sqrt f - Real.sqrt g) ^ 2 = g * (Real.sqrt (f / g) - 1) ^ 2 := by
  have heq : Real.sqrt g * Real.sqrt (f / g) = Real.sqrt f := by
    rw [← Real.sqrt_mul hg.le, mul_div_cancel₀ f hg.ne']
  calc
    _ = (Real.sqrt g * (Real.sqrt (f / g) - 1)) ^ 2 := by rw [mul_sub, heq, mul_one]
    _ = _ := by rw [mul_pow, Real.sq_sqrt hg.le]

set_option maxHeartbeats 1000000 in
theorem l1_sq_le_relative_entropy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 < g x)
    (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hH : Integrable (fun x => g x * klFun (f x / g x)) μ) :
    (∫ x, |f x - g x| ∂μ) ^ 2 ≤
      (∫ x, g x * klFun (f x / g x) ∂μ) * (2 * ((∫ x, f x ∂μ) + (∫ x, g x ∂μ))) := by
  let u (x : X) := |Real.sqrt (f x) - Real.sqrt (g x)|
  let v (x : X) := Real.sqrt (f x) + Real.sqrt (g x)
  have hU2 (x : X) : u x ^ 2 ≤ g x * klFun (f x / g x) := by
    unfold u
    rw [sq_abs, hellinger_eq_rescaled (hf x) (hg x)]
    exact mul_le_mul_of_nonneg_left (hellinger_le_kl (div_nonneg (hf x) (hg x).le)) (hg x).le
  have hV2 (x : X) : v x ^ 2 ≤ 2 * (f x + g x) := by
    dsimp only [v]
    nlinarith only [Real.sq_sqrt (hf x), Real.sq_sqrt (hg x).le,
      sq_nonneg (Real.sqrt (f x) - Real.sqrt (g x))]
  have hfm := Real.continuous_sqrt.comp_aestronglyMeasurable hfi.1
  have hgm := Real.continuous_sqrt.comp_aestronglyMeasurable hgi.1
  have hum : AEStronglyMeasurable u μ := continuous_abs.comp_aestronglyMeasurable (hfm.sub hgm)
  have hvm : AEStronglyMeasurable v μ := hfm.add hgm
  have hUi := hH.mono' (hum.mul hum |>.congr (ae_of_all _ fun x => (pow_two (u x)).symm)) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hU2 x)
  have hVi := ((hfi.add hgi).const_mul (2 : ℝ)).mono' (hvm.mul hvm |>.congr (ae_of_all _ fun x => (pow_two (v x)).symm)) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hV2 x)
  have hcs := integral_cauchy_sq hum hvm hUi hVi
  have heq (x : X) : u x * v x = |f x - g x| := by
    change |Real.sqrt (f x) - Real.sqrt (g x)| * (Real.sqrt (f x) + Real.sqrt (g x)) = _
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (f x)) (Real.sqrt_nonneg (g x))), ← abs_mul]
    congr 1
    nlinarith only [Real.sq_sqrt (hf x), Real.sq_sqrt (hg x).le]
  simp_rw [heq] at hcs
  refine hcs.trans (mul_le_mul (integral_mono hUi hH hU2) ?_
    (integral_nonneg fun x => sq_nonneg (v x)) (integral_nonneg fun x =>
      mul_nonneg (hg x).le (klFun_nonneg (div_nonneg (hf x) (hg x).le))))
  rw [← integral_add hfi hgi, ← integral_const_mul]
  exact integral_mono hVi ((hfi.add hgi).const_mul (2 : ℝ)) hV2

end OMA.KineticWindow

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

open Set MeasureTheory
open scoped Interval InnerProductSpace

set_option maxHeartbeats 1000000 in
lemma prepost_integral {G : (Plane × Plane) × ℝ → ℝ} (hG : Integrable G ν)
    (hG' : Integrable (fun q => G (S q.2 q.1, q.2 + Real.pi)) ν)
    (hperiod : ∀ p, Function.Periodic (fun θ => G (p, θ)) (2 * Real.pi)) :
    (∫ q, G (S q.2 q.1, q.2 + Real.pi) ∂ν) = ∫ q, G q ∂ν := by
  unfold ν at hG hG' ⊢
  rw [integral_prod_symm _ hG', integral_prod_symm _ hG]
  let J (θ : ℝ) := ∫ p : Plane × Plane, G (p, θ)
  have hJ : Function.Periodic J (2 * Real.pi) := fun θ =>
    integral_congr_ae (ae_of_all _ fun p => hperiod p θ)
  refine Eq.trans ?_ (angular_period hJ)
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  have hm : Measurable (S θ) := (S θ).continuous_of_finiteDimensional.measurable
  have hhaar : (volume : Measure (Plane × Plane)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hmp : MeasurePreserving (S θ) volume volume := involution_preserving volume (S θ) (S_S θ)
  exact hmp.integral_comp (MeasurableEquiv.ofInvolutive (S θ) (S_S θ) hm).measurableEmbedding
    (fun p => G (p, θ + Real.pi))

set_option maxHeartbeats 1000000 in
lemma gaussian_quad_bound {β : ℝ} (hβ : 0 < β) (v : Plane) :
    ‖v‖ ^ 2 * γ β v ≤ (4 / β) * γ (β / 2) v := by
  have h := Real.add_one_le_exp (β / 4 * ‖v‖ ^ 2)
  have hp : 0 < 4 / β := by positivity
  have h₁ : ‖v‖ ^ 2 ≤ (4 / β) * Real.exp (β / 4 * ‖v‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (h.trans' (by linarith : β / 4 * ‖v‖ ^ 2 ≤ _)) hp.le
    calc
      _ = (4 / β) * (β / 4 * ‖v‖ ^ 2) := by field_simp
      _ ≤ _ := hmul
  exact (mul_le_mul_of_nonneg_right h₁ (Real.exp_nonneg _)).trans_eq (by
    unfold γ
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring)

set_option maxHeartbeats 1000000 in
lemma gaussian_smaller_exponent {β : ℝ} (hβ : 0 < β) (v : Plane) :
    γ β v ≤ γ (β / 2) v := by
  unfold γ
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg hβ.le (sq_nonneg ‖v‖)]

set_option maxHeartbeats 2000000 in
theorem velocity_energy {A β : ℝ} (hβ : 0 < β) {f : Plane → ℝ} (hf : Prof A β f) :
    (∫ v, ‖v‖ ^ 2 * coll f v) = 0 := by
  let P (q : (Plane × Plane) × ℝ) := f q.1.1 * f q.1.2
  let Q (q : (Plane × Plane) × ℝ) := f (S q.2 q.1).1 * f (S q.2 q.1).2
  let b (q : (Plane × Plane) × ℝ) := B q.2 q.1
  let C (q : (Plane × Plane) × ℝ) := b q * (Q q - P q)
  let J (q : (Plane × Plane) × ℝ) := ‖q.1.1‖ ^ 2 * C q
  let J' (q : (Plane × Plane) × ℝ) := ‖q.1.2‖ ^ 2 * C q
  let E (q : (Plane × Plane) × ℝ) := (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2) * C q
  have hmP : Measurable P := (hf.1.comp measurable_fst.fst).mul (hf.1.comp measurable_fst.snd)
  have hmQ : Measurable Q :=
    (hf.1.comp S_continuous.measurable.fst).mul (hf.1.comp S_continuous.measurable.snd)
  have hmC : Measurable C := B_continuous.measurable.mul (hmQ.sub hmP)
  have hb (q : (Plane × Plane) × ℝ) : |C q| ≤ K A β * (γ β q.1.1 * γ β q.1.2) := by
    have h₁ := pair_bound hβ hf q.2 q.1 (S q.2 q.1) (S_energy q.2 q.1)
    have h₂ := pair_bound hβ hf q.2 q.1 q.1 rfl
    dsimp only [C, b, Q, P]
    rw [mul_sub, abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hK : 0 ≤ K A β := by unfold K; positivity
  have hDom := dom_integrable (show 0 < β / 2 by positivity) (K A β * (4 / β))
  have hJi : Integrable J ν := by
    refine hDom.mono' ((measurable_fst.fst.norm.pow_const 2).mul hmC).aestronglyMeasurable ?_
    refine ae_of_all _ fun q => ?_
    dsimp only [J]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hb q) (sq_nonneg _)).trans ?_
    calc
      _ = K A β * ((‖q.1.1‖ ^ 2 * γ β q.1.1) * γ β q.1.2) := by ring
      _ ≤ K A β * (((4 / β) * γ (β / 2) q.1.1) * γ (β / 2) q.1.2) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (gaussian_quad_bound hβ _) (gaussian_smaller_exponent hβ _)
            (Real.exp_nonneg _) (by unfold γ; positivity)) hK
      _ = _ := by ring
  have hJ'i : Integrable J' ν := by
    refine hDom.mono' ((measurable_fst.snd.norm.pow_const 2).mul hmC).aestronglyMeasurable ?_
    refine ae_of_all _ fun q => ?_
    dsimp only [J']
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (hb q) (sq_nonneg _)).trans ?_
    calc
      _ = K A β * (γ β q.1.1 * (‖q.1.2‖ ^ 2 * γ β q.1.2)) := by ring
      _ ≤ K A β * (γ (β / 2) q.1.1 * ((4 / β) * γ (β / 2) q.1.2)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (gaussian_smaller_exponent hβ _) (gaussian_quad_bound hβ _)
            (by unfold γ; positivity) (Real.exp_nonneg _)) hK
      _ = _ := by ring
  have hEi : Integrable E ν := by
    have heq : E = J + J' := by funext q; dsimp only [E, J, J', Pi.add_apply]; ring
    rw [heq]
    exact hJi.add hJ'i
  have hJ : (∫ q, J q ∂ν) = ∫ v, ‖v‖ ^ 2 * coll f v := by
    rw [iterated hJi]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    unfold coll
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun θ => by rfl)
  have hperB (θ : ℝ) : e (θ + 2 * Real.pi) = e θ := by
    rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, e_shift, e_shift, neg_neg]
  have hperS (p : Plane × Plane) (θ : ℝ) : S (θ + 2 * Real.pi) p = S θ p := by
    rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, S_shift, S_shift]
  have hSwap (q : (Plane × Plane) × ℝ) : J (q.1.swap, q.2 + Real.pi) = J' q := by
    dsimp only [J, J', C, b, Q, P]
    rw [B_swap_shift, S_shift, S_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  have hJ' : (∫ q, J' q ∂ν) = ∫ q, J q ∂ν := by
    refine (integral_congr_ae (ae_of_all _ fun q => (hSwap q).symm)).trans ?_
    refine particle_swap_integral hJi (by simp only [hSwap]; exact hJ'i) ?_
    intro p θ
    dsimp only [J, C, b, B, Q, P]
    rw [hperS, hperB]
  have hFlip (q : (Plane × Plane) × ℝ) : E (S q.2 q.1, q.2 + Real.pi) = -E q := by
    dsimp only [E, C, b, B, Q, P]
    rw [S_energy, S_shift, S_S, e_shift, inner_neg_right, S_inner, neg_neg]
    ring
  have hE0 : (∫ q, E q ∂ν) = 0 := by
    have hNeg : Integrable (fun q => -E q) ν := hEi.neg
    have h := prepost_integral hEi (by simp only [hFlip]; exact hNeg)
      (fun p θ => by dsimp only [E, C, b, B, Q, P]; rw [hperS, hperB])
    simp only [hFlip, integral_neg] at h
    linarith
  have hEeq : (∫ q, E q ∂ν) = 2 * ∫ q, J q ∂ν := by
    simp_rw [show ∀ q, E q = J q + J' q from fun q => by dsimp only [E, J, J']; ring]
    rw [integral_add hJi hJ'i, hJ']
    ring
  linarith only [hE0, hEeq, hJ]

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

open Set MeasureTheory
open scoped Interval InnerProductSpace

open private IsKinetic reflectPos reflectVel from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 1000000 in
lemma maxwell_le_gamma {β : ℝ} (hβ : 0 < β) (v : Plane) : maxwell β v ≤ γ β v := by
  unfold maxwell γ
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg hβ.le (sq_nonneg ‖v‖)]

set_option maxHeartbeats 2000000 in
theorem moment_conservation {r c A β t : ℝ} {F : ℝ → Plane → Plane → ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hF : IsKinetic r c A β F) (ht : 0 ≤ t)
    {w : Plane → ℝ} (hwm : Measurable w) (hwr : ∀ d v, w (reflectVel d v) = w v)
    {K' : ℝ} (hK' : 0 ≤ K') (hwb : ∀ v, |w v| * γ β v ≤ K' * γ (β / 2) v)
    (hwc : ∀ f, Prof A β f → (∫ v, w v * coll f v) = 0) :
    cellIntegral r (fun x v => w v * F t x v) = cellIntegral r (fun x v => w v * F 0 x v) := by
  have hA := profile_A_nonneg (profile_at hF 0 le_rfl 0)
  let G (s : ℝ) := F (max s 0)
  have hG (s : ℝ) (hs : 0 ≤ s) : G s = F s := by simp only [G, max_eq_left hs]
  have hprof (s : ℝ) (x : Plane) : Prof A β (G s x) := profile_at hF _ (le_max_right _ _) x
  have hm : Measurable fun p : (ℝ × Plane) × Plane => G p.1.1 p.1.2 p.2 :=
    hF.1.comp ((measurable_fst.fst.max measurable_const).prodMk
      (measurable_fst.snd.prodMk measurable_snd))
  let Φ (s : ℝ) (x v : Plane) := w v * G s x v
  have hΦm (s : ℝ) : Measurable fun p : Plane × Plane => Φ s p.1 p.2 :=
    (hwm.comp measurable_snd).mul (hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hΦb (s : ℝ) (x v : Plane) : |Φ s x v| ≤ A * K' * γ (β / 2) v := by
    unfold Φ
    rw [abs_mul, abs_of_nonneg ((hprof s x).2 v).1, mul_assoc]
    calc
      _ ≤ |w v| * (A * maxwell β v) :=
        mul_le_mul_of_nonneg_left ((hprof s x).2 v).2 (abs_nonneg _)
      _ ≤ |w v| * (A * γ β v) := by gcongr; exact maxwell_le_gamma hβ v
      _ = A * (|w v| * γ β v) := by ring
      _ ≤ A * (K' * γ (β / 2) v) := mul_le_mul_of_nonneg_left (hwb v) hA
  have hΦr (s : ℝ) (x v : Plane) (d : Fin 2) (b : ℝ) (hb : |b| = (if d = 0 then 1 else r)) :
      Φ s (reflectPos d b x) (reflectVel d v) = Φ s x v := by
    have hz : G s (reflectPos d b x) (reflectVel d v) = G s x v :=
      hF.2.2.2.1 (max s 0) (le_max_right _ _) x v d b hb
    dsimp only [Φ]
    rw [hwr, hz]
  let Q (s : ℝ) (x v : Plane) := w v * (c * coll (G s x) v)
  have hQm : Measurable fun p : (ℝ × Plane) × Plane => Q p.1.1 p.1.2 p.2 :=
    (hwm.comp measurable_snd).mul ((coll_measurable (G := fun q : ℝ × Plane => G q.1 q.2) hm).const_mul c)
  let U (v : Plane) := (|c| * Cc A β * K') * γ (β / 2) v
  have hUi : Integrable U := (γ_integrable (by positivity)).const_mul _
  have hC : 0 ≤ |c| * Cc A β := by
    have h0 : 0 ≤ Cc A β * γ β 0 := (abs_nonneg _).trans (coll_bound hβ (hprof 0 0) 0)
    have hγ : γ β 0 = 1 := by simp [γ]
    rw [hγ, mul_one] at h0
    exact mul_nonneg (abs_nonneg _) h0
  have hQb (s : ℝ) (x v : Plane) : |Q s x v| ≤ U v := by
    dsimp only [Q, U]
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |w v| * (|c| * (Cc A β * γ β v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (coll_bound hβ (hprof s x) v)
          (abs_nonneg _)) (abs_nonneg _)
      _ = (|c| * Cc A β) * (|w v| * γ β v) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hwb v) hC).trans_eq (by ring)
  have hQr (s : ℝ) (x v : Plane) (d : Fin 2) (b : ℝ) (hb : |b| = (if d = 0 then 1 else r)) :
      Q s (reflectPos d b x) (reflectVel d v) = Q s x v := by
    have hz (u : Plane) : G s (reflectPos d b x) (reflectVel d u) = G s x u :=
      hF.2.2.2.1 (max s 0) (le_max_right _ _) x u d b hb
    dsimp only [Q]
    rw [hwr, coll_reflect d hz v]
  have hline (x v : Plane) : Φ t (x + t • v) v = Φ 0 x v + ∫ s in (0 : ℝ)..t, Q s (x + s • v) v := by
    have h := hF.2.2.2.2 t ht x v
    have h0 := hF.2.2.2.2 0 le_rfl x v
    simp only [zero_smul, add_zero, intervalIntegral.integral_same] at h0
    unfold Φ
    rw [hG t ht, hG 0 le_rfl, h, h0, mul_add]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    unfold Q
    rw [hG s hs.1]
    rfl
  let ρ : Measure (Plane × Plane) := (volume.restrict (cell r)).prod volume
  have hAint : Integrable (fun v => (A * K') * γ (β / 2) v) :=
    (γ_integrable (by positivity)).const_mul _
  have hi0 : Integrable (fun p : Plane × Plane => Φ 0 p.1 p.2) ρ :=
    phase_slab_integrable hAint (hΦm 0) (hΦb 0)
  have hid : Integrable (fun p : Plane × Plane => ∫ s in (0 : ℝ)..t, Q s (p.1 + s • p.2) p.2) ρ := by
    haveI : IsFiniteMeasure (volume.restrict (cell r)) := rect_finite r
    let σ := volume.restrict (Ioc (0 : ℝ) t)
    haveI : IsFiniteMeasure σ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hN : Measurable fun p : (Plane × Plane) × ℝ => Q p.2 (p.1.1 + p.2 • p.1.2) p.1.2 :=
      hQm.comp ((measurable_snd.prodMk (measurable_fst.fst.add
        (measurable_snd.smul measurable_fst.snd))).prodMk measurable_fst.snd)
    have h := ((hUi.comp_snd (volume.restrict (cell r))).comp_fst σ).mono'
      hN.aestronglyMeasurable (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hQb _ _ _))
    simpa only [intervalIntegral.integral_of_le ht] using h.integral_prod_left
  have hzero (s : ℝ) (x : Plane) : (∫ v, Q s x v) = 0 := by
    simp_rw [show ∀ v, Q s x v = c * (w v * coll (G s x) v) from fun v => by dsimp only [Q]; ring]
    rw [integral_const_mul, hwc _ (hprof s x), mul_zero]
  calc
    _ = cellIntegral r (Φ t) := by unfold Φ; rw [hG t ht]
    _ = cellIntegral r (fun x v => Φ t (x + t • v) v) :=
      (box_shift hr (hΦm t) hAint (hΦb t) (hΦr t) t).symm
    _ = cellIntegral r (fun x v => Φ 0 x v + ∫ s in (0 : ℝ)..t, Q s (x + s • v) v) := by
      congr 1
      exact funext fun x => funext fun v => hline x v
    _ = cellIntegral r (Φ 0) + cellIntegral r (fun x v => ∫ s in (0 : ℝ)..t, Q s (x + s • v) v) := by
      rw [phase_eq_prod (hi0.add hid), phase_eq_prod hi0, phase_eq_prod hid]
      exact integral_add hi0 hid
    _ = _ := by
      rw [phase_time_swap hUi hQm hQb ht]
      have heq (s : ℝ) : cellIntegral r (fun x v => Q s (x + s • v) v) = 0 := by
        unfold cellIntegral cell
        rw [box_shift hr
          (hQm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
          hUi (hQb s) (hQr s) s]
        simp only [hzero, integral_zero]
      simp_rw [heq, intervalIntegral.integral_zero, add_zero]
      unfold Φ
      rw [hG 0 le_rfl]

set_option maxHeartbeats 1000000 in
theorem mass_conserved {r c A β t : ℝ} {F : ℝ → Plane → Plane → ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hF : IsKinetic r c A β F) (ht : 0 ≤ t) :
    cellIntegral r (F t) = cellIntegral r (F 0) := by
  simpa only [one_mul] using moment_conservation hr hβ hF ht
    (w := fun _ => 1) measurable_const (fun _ _ => rfl) (K' := 1) zero_le_one
    (fun v => by simpa using gaussian_smaller_exponent hβ v)
    (fun f hf => by simpa using velocity_mass hβ hf)

set_option maxHeartbeats 1000000 in
theorem energy_conserved {r c A β t : ℝ} {F : ℝ → Plane → Plane → ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hF : IsKinetic r c A β F) (ht : 0 ≤ t) :
    cellIntegral r (fun x v => ‖v‖ ^ 2 * F t x v) =
      cellIntegral r (fun x v => ‖v‖ ^ 2 * F 0 x v) := by
  exact moment_conservation hr hβ hF ht (measurable_norm.pow_const 2)
    (fun d v => by rw [vel_norm]) (K' := 4 / β) (by positivity)
    (fun v => by rw [abs_of_nonneg (sq_nonneg _)]; exact gaussian_quad_bound hβ v)
    (fun f hf => velocity_energy hβ hf)

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

open Set MeasureTheory InformationTheory
open scoped Interval

open private IsKinetic kineticMode from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 1000000 in
lemma entropy_nonneg (r β : ℝ) {f : Plane → Plane → ℝ} (hf : ∀ x v, 0 ≤ f x v) :
    0 ≤ regularizedEntropy r β 0 f := by
  unfold regularizedEntropy cellIntegral
  refine integral_nonneg fun x => integral_nonneg fun v => ?_
  exact mul_nonneg (Real.exp_nonneg _) (klFun_nonneg
    (add_nonneg (div_nonneg (hf x v) (Real.exp_nonneg _)) le_rfl))

set_option maxHeartbeats 1000000 in
lemma entropy_upper_envelope (r : ℝ) {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) :
    ∃ M : ℝ, ∀ f : Plane → Plane → ℝ, (∀ x, Prof A β (f x)) →
      regularizedEntropy r β 0 f ≤ M := by
  obtain ⟨C, hC, hkl⟩ := kl_bound_on_compact hA
  have hMi : Integrable (maxwell β) := by
    have heq : maxwell β = γ (2 * β) := by
      funext v
      unfold maxwell γ
      congr 1
      ring
    rw [heq]
    exact γ_integrable (by positivity)
  haveI : IsFiniteMeasure (volume.restrict (cell r)) := rect_finite r
  refine ⟨∫ _x in cell r, ∫ v, C * maxwell β v, fun f hf => ?_⟩
  have hbound (x v : Plane) :
      |maxwell β v * klFun (f x v / maxwell β v + 0)| ≤ C * maxwell β v := by
    have hp : 0 < maxwell β v := Real.exp_pos _
    rw [abs_mul, abs_of_pos hp, mul_comm C, add_zero]
    exact mul_le_mul_of_nonneg_left (hkl _ ⟨div_nonneg (hf x |>.2 v |>.1) hp.le,
      (div_le_iff₀ hp).mpr (hf x |>.2 v |>.2)⟩) hp.le
  unfold regularizedEntropy cellIntegral
  have hconst : IntegrableOn (fun _ : Plane => ∫ v, C * maxwell β v) (cell r) := integrable_const _
  exact integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun v =>
    mul_nonneg (Real.exp_nonneg _) (klFun_nonneg
      (add_nonneg (div_nonneg ((hf x).2 v).1 (Real.exp_nonneg _)) le_rfl))) hconst
    (ae_of_all _ fun x => (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (hMi.const_mul C)
        (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (hbound x v))))

def EntropyWindowObservability : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η A β : ℝ), 0 < η → 0 < β → ∃ δ ρ : ℝ, 0 < δ ∧
      ∀ c ∈ Icc cMin cMax, ∀ F : ℝ → Plane → Plane → ℝ, IsKinetic r c A β F →
        (∀ j : ℕ, (∫ t in (j : ℝ)..((j : ℝ) + 1), ∫ x in cell r, dissipation (F t x)) ≤ δ →
          regularizedEntropy r β 0 (F ((j : ℝ) + 1)) ≤ ρ) ∧
        (∀ t ≥ 0, regularizedEntropy r β 0 (F t) ≤ ρ → |kineticMode r k (F t)| ≤ η)

set_option maxHeartbeats 2000000 in
theorem h3_of_entropy_observability (h : EntropyWindowObservability) :
    OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  apply OMA.KineticWindow.window_decay_of_uniform_descent
  intro r cMin cMax hr hcMin hcMax k η A β hη hβ
  obtain ⟨δ, ρ, hδ, hobs⟩ := h r cMin cMax hr hcMin hcMax k η A β hη hβ
  by_cases hA : 0 ≤ A
  · obtain ⟨B, hB⟩ := entropy_upper_envelope r hA hβ
    refine ⟨B, cMin * δ / 2, by positivity, ?_⟩
    intro c hc F hF
    have hcpos : 0 < c := hcMin.trans_le hc.1
    let E (t : ℝ) := regularizedEntropy r β 0 (F t)
    have hE (t : ℝ) (ht : 0 ≤ t) : 0 ≤ E t :=
      entropy_nonneg _ _ (hF.2.1 t ht)
    have hEm : AntitoneOn E (Ici 0) := by
      intro S hS T _ hST
      have hs := integrated_entropy_dissipation hr hcpos.le hβ hF (show 0 ≤ S from hS) hST
      have hd : 0 ≤ ∫ t in S..T, ∫ x in cell r, dissipation (F t x) :=
        intervalIntegral.integral_nonneg hST fun _ _ => integral_nonneg fun x => dissipation_nonneg _
      change E T ≤ E S
      change 2 * (E T - E S) + _ ≤ 0 at hs
      linarith only [hs, mul_nonneg hcpos.le hd]
    obtain ⟨hwindow, hcontrol⟩ := hobs c hc F hF
    refine ⟨E, hB _ (profile_at hF 0 le_rfl), hE, hEm, ρ, fun j hj => ?_, hcontrol⟩
    have hs := integrated_entropy_dissipation hr hcpos.le hβ hF (Nat.cast_nonneg j)
      (show (j : ℝ) ≤ (j : ℝ) + 1 by linarith)
    apply hwindow j
    apply le_of_mul_le_mul_left _ hcpos
    change 2 * (E ((j : ℝ) + 1) - E j) + _ ≤ 0 at hs
    linarith only [hs, hj, mul_le_mul_of_nonneg_right hc.1 hδ.le]
  · refine ⟨0, 1, by norm_num, fun c hc F hF => ?_⟩
    exact (hA (profile_A_nonneg (profile_at hF 0 le_rfl 0))).elim

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

open Set MeasureTheory
open scoped Interval

open private IsKinetic from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 2000000 in
theorem collision_spacetime_sq_le_dissipation {r c A β S T : ℝ}
    {F : ℝ → Plane → Plane → ℝ} (hβ : 0 < β) (hF : IsKinetic r c A β F)
    (hS : 0 ≤ S) (hST : S ≤ T) :
    (∫ t in S..T, ∫ x in cell r, ∫ v, |coll (F t x) v|) ^ 2 ≤
      (T - S) * (volume.real (cell r)) *
        (∫ q, (4 * K A β) * (γ β q.1.1 * γ β q.1.2) ∂ν) *
        (∫ t in S..T, ∫ x in cell r, dissipation (F t x)) := by
  let σ : Measure ℝ := volume.restrict (Ioc S T)
  let ρ : Measure Plane := volume.restrict (cell r)
  let μ := σ.prod ρ
  haveI : IsFiniteMeasure σ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure ρ := rect_finite r
  let G (t : ℝ) := F (max t 0)
  let J (p : ℝ × Plane) := ∫ v, |coll (G p.1 p.2) v|
  let D (p : ℝ × Plane) := dissipation (G p.1 p.2)
  have hprof (p : ℝ × Plane) : Prof A β (G p.1 p.2) :=
    profile_at hF _ (le_max_right _ _) _
  have hGm : Measurable fun p : (ℝ × Plane) × Plane => G p.1.1 p.1.2 p.2 :=
    hF.1.comp ((measurable_fst.fst.max measurable_const).prodMk
      (measurable_fst.snd.prodMk measurable_snd))
  have hmJ : Measurable J :=
    (coll_measurable (G := fun p : ℝ × Plane => G p.1 p.2) hGm).abs.stronglyMeasurable.integral_prod_right'.measurable
  haveI : SFinite ν := by unfold ν; infer_instance
  have hmD : Measurable D :=
    (dIntegrand_measurable (f := fun p : ℝ × Plane => G p.1 p.2)
      hGm).stronglyMeasurable.integral_prod_right' (ν := ν) |>.measurable
  let C := ∫ q, (4 * K A β) * (γ β q.1.1 * γ β q.1.2) ∂ν
  have hC : 0 ≤ C := integral_nonneg fun q => by unfold K γ; positivity
  let L := ∫ v, Cc A β * γ β v
  have hL (p : ℝ × Plane) : J p ≤ L := by
    exact integral_mono_of_nonneg (ae_of_all _ fun v => abs_nonneg (coll (G p.1 p.2) v))
      ((γ_integrable hβ).const_mul _) (ae_of_all _ fun v => coll_bound hβ (hprof p) v)
  have hJn (p : ℝ × Plane) : 0 ≤ J p := integral_nonneg fun _ => abs_nonneg _
  have hJi : Integrable J μ := (integrable_const L).mono' hmJ.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (hJn p)).trans_le (hL p)))
  have hJi₂ : Integrable (fun p => J p ^ 2) μ :=
    (integrable_const (L ^ 2)).mono' (hmJ.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hJn p) (hL p) 2)
  have hDi : Integrable D μ := by
    refine (integrable_const (∫ q, (2 * K A β) * (γ β q.1.1 * γ β q.1.2) ∂ν)).mono'
      hmD.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (dissipation_nonneg _)]
    exact dissipation_bound hβ (hprof p)
  have hbound : (∫ p, J p ^ 2 ∂μ) ≤ C * ∫ p, D p ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hJi₂ (hDi.const_mul C) (fun p =>
      (collision_norm_sq_le_dissipation hβ (hprof p)).trans_eq (mul_comm _ _))
  have hcs := OMA.KineticWindow.integral_cauchy_sq (μ := μ)
    hmJ.aestronglyMeasurable (f := J) (g := fun _ => 1) aestronglyMeasurable_const hJi₂
    (by simpa only [one_pow] using integrable_const (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, smul_eq_mul] at hcs
  have hmass : μ.real univ = (T - S) * volume.real (cell r) := by
    unfold μ σ ρ
    rw [measureReal_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hST), measureReal_def]
  have hJ_eq : (∫ p, J p ∂μ) = ∫ t in S..T, ∫ x in cell r, ∫ v, |coll (F t x) v| := by
    rw [integral_prod _ hJi, intervalIntegral.integral_of_le hST]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [ρ, J, G, max_eq_left (hS.trans ht.1.le)]
  have hD_eq : (∫ p, D p ∂μ) = ∫ t in S..T, ∫ x in cell r, dissipation (F t x) := by
    rw [integral_prod _ hDi, intervalIntegral.integral_of_le hST]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [ρ, D, G, max_eq_left (hS.trans ht.1.le)]
  have h := hcs.trans (mul_le_mul_of_nonneg_right hbound (by positivity : 0 ≤ μ.real univ))
  rw [hJ_eq, hD_eq, hmass] at h
  exact h.trans_eq (by unfold C; ring)

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

open Set MeasureTheory
open scoped InnerProductSpace

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

end PartEnt

section PartV1

namespace OMA.Vel
open Set MeasureTheory Filter
open scoped InnerProductSpace FourierTransform ENNReal SchwartzMap ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

section Planch
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 1000000 in
lemma planch_ae {f : V → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : Lp (α := V) ℂ 2) : V → ℂ) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) h1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable fun g hg hgs => ?_
  have hgc : HasCompactSupport (fun x => (g x : ℂ)) := hgs.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  let G : 𝓢(V, ℂ) := hgc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have hG (x : V) : G x = (g x : ℂ) := rfl
  have h := congrArg (fun T => T G) (Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h
  have h3 : (∫ x, (𝓕 G) x • (h2.toLp f) x) = ∫ x, (𝓕 G) x • f x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  have h4 : (∫ x, (𝓕 G) x • f x) = ∫ x, G x • (𝓕 f) x := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := innerₗ V) (f := (G : V → ℂ)) (g := f) Real.continuous_fourierChar
      (by exact continuous_inner) G.integrable h1
    rw [SchwartzMap.fourier_coe]
    refine this.trans ?_
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [flip_innerₗ]
    rfl
  rw [h3, h4] at h
  have hr (F : V → ℂ) : (∫ x : V, g x • F x) = ∫ x : V, G x • F x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [hG]
  rw [hr, hr]
  exact h.symm

set_option maxHeartbeats 1000000 in
lemma planch {f : V → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    (∫⁻ x, ‖𝓕 f x‖ₑ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have h : ‖𝓕 (h2.toLp f)‖ₑ = ‖h2.toLp f‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  rw [Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae (planch_ae h1 h2),
    eLpNorm_congr_ae h2.coeFn_toLp] at h
  have h' (F : V → ℂ) : (∫⁻ x, ‖F x‖ₑ ^ 2) = eLpNorm F 2 volume ^ 2 := by
    have := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure V)) (f := F) (p := 2) (by norm_num)
    simpa using this.symm
  rw [h', h', h]
end Planch

noncomputable def ex (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]
noncomputable def nx (θ : ℝ) : Plane := !₂[-Real.sin θ, Real.cos θ]

noncomputable def R (θ : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun z := (-Real.sin θ * z.1 + Real.cos θ * z.2, Real.cos θ * z.1 + Real.sin θ * z.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

set_option maxHeartbeats 1000000 in
lemma R_R (θ : ℝ) : Function.Involutive (R θ) := by
  intro z
  have h := Real.sin_sq_add_cos_sq θ
  ext
  · simp only [R, LinearMap.coe_mk, AddHom.coe_mk]; linear_combination z.1 * h
  · simp only [R, LinearMap.coe_mk, AddHom.coe_mk]; linear_combination z.2 * h

set_option maxHeartbeats 1000000 in
lemma involution_preserving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (L : E →ₗ[ℝ] E) (h : Function.Involutive L) :
    MeasurePreserving L μ μ := by
  have hL : L ∘ₗ L = LinearMap.id := LinearMap.ext h
  have hdet : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp, hL, LinearMap.det_id]
  have h0 : LinearMap.det L ≠ 0 := fun h0 => by simp [h0] at hdet
  have habs : |(LinearMap.det L)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.mp hdet with h1 | h1 <;> simp [h1]
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ h0, habs]
  simp

noncomputable def cds : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

set_option maxHeartbeats 1000000 in
lemma cds_pres : MeasurePreserving cds :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

/-- Rotated coordinates. -/
noncomputable def rot (θ : ℝ) (z : ℝ × ℝ) : Plane := z.1 • nx θ + z.2 • ex θ

noncomputable def rotE (θ : ℝ) : ℝ × ℝ ≃ᵐ Plane :=
  (MeasurableEquiv.ofInvolutive (R θ) (R_R θ)
    (R θ).continuous_of_finiteDimensional.measurable).trans cds.symm

set_option maxHeartbeats 1000000 in
lemma rotE_apply (θ : ℝ) (z : ℝ × ℝ) : rotE θ z = rot θ z := by
  apply cds.injective
  change cds (cds.symm (R θ z)) = _
  rw [MeasurableEquiv.apply_symm_apply]
  change _ = ((rot θ z) 0, (rot θ z) 1)
  simp only [R, rot, nx, ex, LinearMap.coe_mk, AddHom.coe_mk]
  ext <;> simp <;> ring

set_option maxHeartbeats 1000000 in
lemma rot_pres (θ : ℝ) : MeasurePreserving (rot θ) := by
  have h : rot θ = rotE θ := funext fun z => (rotE_apply θ z).symm
  rw [h]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact (involution_preserving volume (R θ) (R_R θ)).trans cds_pres.symm

set_option maxHeartbeats 1000000 in
lemma rot_emb (θ : ℝ) : MeasurableEmbedding (rot θ) := by
  have h : rot θ = rotE θ := funext fun z => (rotE_apply θ z).symm
  rw [h]; exact (rotE θ).measurableEmbedding

set_option maxHeartbeats 1000000 in
lemma rot_norm (θ : ℝ) (z : ℝ × ℝ) : ‖rot θ z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [rot, nx, ex, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination (z.1 ^ 2 + z.2 ^ 2) * h

set_option maxHeartbeats 1000000 in
lemma rot_inner (θ τ : ℝ) (z : ℝ × ℝ) : ⟪rot θ z, τ • nx θ⟫_ℝ = z.1 * τ := by
  have h := Real.sin_sq_add_cos_sq θ
  simp only [rot, nx, ex, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (z.1 * τ) * h

set_option maxHeartbeats 1000000 in
lemma rot_meas : Measurable fun q : ℝ × ℝ × ℝ => rot q.1 q.2 := by
  have h1 : Continuous nx := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have h2 : Continuous ex := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  unfold rot
  exact (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 • nx q.1 + q.2.2 • ex q.1).measurable

/-- The marginal along the direction with angle `θ`. -/
noncomputable def X (u : Plane → ℝ) (θ y : ℝ) : ℝ := ∫ a, u (rot θ (y, a))

def Env (A β : ℝ) (u : Plane → ℝ) : Prop :=
  Measurable u ∧ ∀ v, |u v| ≤ A * Real.exp (-β * ‖v‖ ^ 2)

set_option maxHeartbeats 1000000 in
lemma X_meas {u : Plane → ℝ} (hu : Measurable u) : Measurable fun q : ℝ × ℝ => X u q.1 q.2 := by
  have h : Measurable fun q : (ℝ × ℝ) × ℝ => u (rot q.1.1 (q.1.2, q.2)) :=
    hu.comp (rot_meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

noncomputable def G1 (β : ℝ) : ℝ := ∫ a : ℝ, Real.exp (-β * a ^ 2)

set_option maxHeartbeats 1000000 in
lemma G1_nonneg (β : ℝ) : 0 ≤ G1 β := integral_nonneg fun _ => (Real.exp_pos _).le

set_option maxHeartbeats 1000000 in
lemma env_rot {A β : ℝ} {u : Plane → ℝ} (hu : Env A β u) (θ : ℝ) (z : ℝ × ℝ) :
    |u (rot θ z)| ≤ A * (Real.exp (-β * z.1 ^ 2) * Real.exp (-β * z.2 ^ 2)) := by
  refine (hu.2 _).trans_eq ?_
  rw [rot_norm, ← Real.exp_add]; congr 2; ring

set_option maxHeartbeats 1000000 in
lemma X_bound {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) (θ y : ℝ) :
    |X u θ y| ≤ (A * G1 β) * Real.exp (-β * y ^ 2) := by
  have h := norm_integral_le_of_norm_le
    ((integrable_exp_neg_mul_sq hβ).const_mul (A * Real.exp (-β * y ^ 2)))
    (f := fun a => u (rot θ (y, a)))
    (ae_of_all _ fun a => (env_rot hu θ (y, a)).trans_eq (by ring))
  rw [integral_const_mul] at h
  exact h.trans_eq (by unfold G1; ring)

set_option maxHeartbeats 1000000 in
lemma env_integrable {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) :
    Integrable u := by
  have h : Integrable (fun z : ℝ × ℝ => u (rot 0 z)) := by
    have hi := ((integrable_exp_neg_mul_sq hβ).mul_prod (integrable_exp_neg_mul_sq hβ)).const_mul A
    rw [← Measure.volume_eq_prod] at hi
    exact hi.mono' (hu.1.comp (rot_pres 0).measurable).aestronglyMeasurable
      (ae_of_all _ fun z => env_rot hu 0 z)
  exact ((rot_pres 0).integrable_comp_emb (rot_emb 0)).mp h

set_option maxHeartbeats 1000000 in
lemma memLp_two {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℂ} {C : ℝ}
    (hf : Integrable f μ) (hb : ∀ y, ‖f y‖ ≤ C) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hf.1]
  refine (hf.norm.const_mul C).mono' (hf.1.norm.pow 2) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
lemma env_A {A β : ℝ} {u : Plane → ℝ} (hu : Env A β u) : 0 ≤ A := by
  simpa using (abs_nonneg _).trans (hu.2 0)

set_option maxHeartbeats 1000000 in
lemma env_memLp {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) :
    MemLp (fun v => (u v : ℂ)) 2 := by
  refine memLp_two (C := A) (env_integrable hβ hu).ofReal fun v => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (hu.2 v).trans (mul_le_of_le_one_right (env_A hu) (Real.exp_le_one_iff.mpr ?_))
  nlinarith [mul_nonneg hβ.le (sq_nonneg ‖v‖)]

set_option maxHeartbeats 1000000 in
lemma X_int {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) (θ : ℝ) :
    Integrable (fun y => (X u θ y : ℂ)) := by
  have hm : Measurable (X u θ) := (X_meas hu.1).comp (measurable_const.prodMk measurable_id)
  exact (((integrable_exp_neg_mul_sq hβ).const_mul (A * G1 β)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun y => X_bound hβ hu θ y)).ofReal

set_option maxHeartbeats 1000000 in
lemma X_memLp {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) (θ : ℝ) :
    MemLp (fun y => (X u θ y : ℂ)) 2 := by
  refine memLp_two (C := A * G1 β) (X_int hβ hu θ) fun y => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (X_bound hβ hu θ y).trans (mul_le_of_le_one_right (mul_nonneg (env_A hu) (G1_nonneg β))
    (Real.exp_le_one_iff.mpr ?_))
  nlinarith [mul_nonneg hβ.le (sq_nonneg y)]

set_option maxHeartbeats 1000000 in
lemma slice {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) (θ τ : ℝ) :
    𝓕 (fun y => (X u θ y : ℂ)) τ = 𝓕 (fun v => (u v : ℂ)) (τ • nx θ) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← (rot_pres θ).integral_comp (rot_emb θ)]
  have hi : Integrable (fun z : ℝ × ℝ => (u (rot θ z) : ℂ)) :=
    ((rot_pres θ).integrable_comp_emb (rot_emb θ)).mpr (env_integrable hβ hu).ofReal
  have hj : Integrable (fun z : ℝ × ℝ =>
      Complex.exp ((↑(-2 * Real.pi * ⟪rot θ z, τ • nx θ⟫_ℝ) * Complex.I)) • (u (rot θ z) : ℂ)) := by
    refine hi.norm.mono' ?_ (ae_of_all _ fun z => ?_)
    · have h3 : Continuous fun z : ℝ × ℝ =>
          Complex.exp ((((-2 * Real.pi * ⟪rot θ z, τ • nx θ⟫_ℝ : ℝ) : ℂ) * Complex.I)) := by
        simp_rw [rot_inner]; fun_prop
      exact h3.aestronglyMeasurable.smul hi.1
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [Measure.volume_eq_prod] at hj ⊢
  rw [integral_prod _ hj]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [rot_inner, smul_eq_mul]
  rw [integral_const_mul]
  unfold X
  rw [← integral_complex_ofReal]
  congr 5
  simp [mul_comm]

set_option maxHeartbeats 1000000 in
lemma ex_periodic : Function.Periodic ex (2 * Real.pi) := fun θ => by
  unfold ex; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

set_option maxHeartbeats 1000000 in
lemma ex_cont : Continuous ex := (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)

set_option maxHeartbeats 1000000 in
lemma nx_eq (θ : ℝ) : nx θ = ex (θ + Real.pi / 2) := by
  unfold nx ex; rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

set_option maxHeartbeats 1000000 in
lemma lper {f : ℝ → ℝ≥0∞} (hf : Function.Periodic f (2 * Real.pi)) (s t : ℝ) :
    (∫⁻ a in Ioc s (s + 2 * Real.pi), f a) = ∫⁻ a in Ioc t (t + 2 * Real.pi), f a := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h (s : ℝ) := AddCircle.lintegral_preimage (2 * Real.pi) s hf.lift
  simp only [Function.Periodic.lift_coe] at h
  rw [h, h]

set_option maxHeartbeats 1000000 in
/-- Polar coordinates in the plane. -/
lemma polar (G : Plane → ℝ≥0∞) (hG : Measurable G) (c : ℝ) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ τ in Ioi (0 : ℝ),
      ENNReal.ofReal τ * G (τ • ex (θ + c))) = ∫⁻ ξ, G ξ := by
  let Q (φ : ℝ) := ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * G (τ • ex φ)
  have hQ : Function.Periodic Q (2 * Real.pi) := fun φ => by simp only [Q, ex_periodic φ]
  have hQc : Function.Periodic (fun θ => Q (θ + c)) (2 * Real.pi) := fun φ => by
    simp only [show φ + 2 * Real.pi + c = φ + c + 2 * Real.pi by ring, hQ (φ + c)]
  have h1 : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), Q (θ + c)) =
      ∫⁻ θ in Ioc (-Real.pi) (-Real.pi + 2 * Real.pi), Q θ := by
    have h := lper hQc 0 (-Real.pi - c)
    rw [zero_add] at h
    rw [h]
    have hmp := (measurePreserving_add_right (volume : Measure ℝ) c)
    have h2 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight c) Q
      (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))
    rw [← h2]
    congr 2
    ext x
    simp only [mem_Ioc, mem_preimage]
    constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  change (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), Q (θ + c)) = _
  rw [h1, show -Real.pi + 2 * Real.pi = Real.pi by ring,
    ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := -Real.pi) (b := Real.pi))]
  rw [← cds_pres.symm.lintegral_comp_emb cds.symm.measurableEmbedding G,
    ← lintegral_comp_polarCoord_symm]
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * G (p.1 • ex p.2) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul (hG.comp ?_)
    exact measurable_fst.smul (ex_cont.measurable.comp measurable_snd)
  have hs (p : ℝ × ℝ) : cds.symm (polarCoord.symm p) = p.1 • ex p.2 := by
    apply cds.injective
    rw [MeasurableEquiv.apply_symm_apply]
    change _ = ((p.1 • ex p.2) 0, (p.1 • ex p.2) 1)
    simp [ex, polarCoord]
  simp_rw [hs, smul_eq_mul]
  rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hm.aemeasurable]

set_option maxHeartbeats 1000000 in
/-- Large frequencies cost a factor. -/
lemma marg_L2 {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) {ρ ε : ℝ} (hρ : 0 < ρ)
    (hs : ∀ ξ : Plane, ‖ξ‖ ≤ ρ → ‖𝓕 (fun v => (u v : ℂ)) ξ‖ ≤ ε) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ y, ‖X u θ y‖ₑ ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * ρ) * ENNReal.ofReal ε ^ 2) +
        ENNReal.ofReal (1 / ρ) * (2 * ∫⁻ v, ‖u v‖ₑ ^ 2) := by
  let g : Plane → ℂ := fun v => (u v : ℂ)
  let G : Plane → ℝ≥0∞ := fun ξ => ‖𝓕 g ξ‖ₑ ^ 2
  have hgi : Integrable g := (env_integrable hβ hu).ofReal
  have hGm : Measurable G := by
    have hc : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) hgi
    exact hc.measurable.enorm.pow_const 2
  have hn : ∀ θ, ‖ex θ‖ = 1 := fun θ => by
    have h : ‖ex θ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ex]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hT (θ : ℝ) : (∫⁻ y, ‖X u θ y‖ₑ ^ 2) = ∫⁻ τ : ℝ, G (τ • nx θ) := by
    have h := planch (X_int hβ hu θ) (X_memLp hβ hu θ)
    simp_rw [slice hβ hu θ] at h
    refine Eq.trans ?_ h.symm
    refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  have hp (θ τ : ℝ) : G (τ • nx θ) ≤ (Icc (-ρ) ρ).indicator (fun _ => ENNReal.ofReal ε ^ 2) τ +
      ENNReal.ofReal (1 / ρ) * (ENNReal.ofReal |τ| * G (τ • nx θ)) := by
    by_cases h : |τ| ≤ ρ
    · rw [indicator_of_mem (show τ ∈ Icc (-ρ) ρ from abs_le.mp h)]
      refine le_add_right ?_
      have h1 : ‖τ • nx θ‖ ≤ ρ := by rw [nx_eq, norm_smul, hn, mul_one]; exact h
      change ‖𝓕 g _‖ₑ ^ 2 ≤ _
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hs _ h1)
    · refine le_add_left ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine le_mul_of_one_le_left' ?_
      rw [ENNReal.one_le_ofReal, one_div, ← div_eq_inv_mul, one_le_div hρ]
      exact (not_le.mp h).le
  have hGG (θ : ℝ) : (∫⁻ τ, ENNReal.ofReal |τ| * G (τ • nx θ)) =
      (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * G (τ • ex (θ + Real.pi / 2))) +
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * G (τ • ex (θ + (Real.pi / 2 + Real.pi))) := by
    have h0 : (∫⁻ τ, ENNReal.ofReal |τ| * G (τ • nx θ)) =
        (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal |τ| * G (τ • nx θ)) +
        ∫⁻ τ in Iic (0 : ℝ), ENNReal.ofReal |τ| * G (τ • nx θ) := by
      rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi]
    rw [h0]
    congr 1
    · refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
      simp only [abs_of_pos (mem_Ioi.mp hτ), nx_eq]
    · rw [← Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := volume) (a := (0 : ℝ)))]
      have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun τ => ENNReal.ofReal |τ| * G (τ • nx θ)) (Iio 0)
      rw [← h2]
      have h3 : (fun x : ℝ => -x) ⁻¹' Iio 0 = Ioi 0 := by ext; simp
      change ∫⁻ τ in (fun x : ℝ => -x) ⁻¹' Iio 0, _ = _
      rw [h3]
      refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
      simp only [abs_neg, abs_of_pos (mem_Ioi.mp hτ)]
      congr 2
      rw [nx_eq, ← add_assoc]
      unfold ex
      ext i
      fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]
  have hG2 : (∫⁻ ξ, G ξ) = ∫⁻ v, ‖u v‖ₑ ^ 2 := by
    refine (planch hgi (env_memLp hβ hu)).trans (lintegral_congr fun v => ?_)
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  have hms (c : ℝ) : Measurable fun θ : ℝ => ∫⁻ τ in Ioi (0 : ℝ),
      ENNReal.ofReal τ * G (τ • ex (θ + c)) := by
    refine Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun p : ℝ × ℝ => ENNReal.ofReal p.2 * G (p.2 • ex (p.1 + c))) ?_
    exact (ENNReal.measurable_ofReal.comp measurable_snd).mul (hGm.comp
      (measurable_snd.smul (ex_cont.measurable.comp (measurable_fst.add_const _))))
  simp_rw [hT]
  calc
    _ ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), (ENNReal.ofReal (2 * ρ) * ENNReal.ofReal ε ^ 2 +
        ENNReal.ofReal (1 / ρ) *
        ((∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * G (τ • ex (θ + Real.pi / 2))) +
          ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * G (τ • ex (θ + (Real.pi / 2 + Real.pi))))) := by
      refine lintegral_mono fun θ => (lintegral_mono (hp θ)).trans_eq ?_
      have hcm : (∫⁻ τ : ℝ, ENNReal.ofReal (1 / ρ) * (ENNReal.ofReal |τ| * G (τ • nx θ))) =
          ENNReal.ofReal (1 / ρ) * ∫⁻ τ : ℝ, ENNReal.ofReal |τ| * G (τ • nx θ) :=
        lintegral_const_mul _ (show Measurable fun τ : ℝ => ENNReal.ofReal |τ| * G (τ • nx θ) from
          (ENNReal.measurable_ofReal.comp measurable_id.abs).mul (hGm.comp (measurable_id.smul_const _)))
      rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc),
        lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
        hcm, hGG]
      congr 1
      rw [mul_comm]; congr 2; ring
    _ = _ := by
      have hcm : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (1 / ρ) *
          ((∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * G (τ • ex (θ + Real.pi / 2))) +
          ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * G (τ • ex (θ + (Real.pi / 2 + Real.pi))))) =
          ENNReal.ofReal (1 / ρ) * ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ((∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * G (τ • ex (θ + Real.pi / 2))) +
          ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * G (τ • ex (θ + (Real.pi / 2 + Real.pi)))) :=
        lintegral_const_mul _ (show Measurable fun θ : ℝ =>
          ((∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * G (τ • ex (θ + Real.pi / 2))) +
          ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * G (τ • ex (θ + (Real.pi / 2 + Real.pi)))) from (hms _).add (hms _))
      rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
        hcm, lintegral_add_left (hms _),
        polar G hGm, polar G hGm, hG2, two_mul (∫⁻ v, ‖u v‖ₑ ^ 2)]
      rw [mul_comm]

set_option maxHeartbeats 1000000 in
lemma interp {t C w ε : ℝ} (ht : 0 ≤ t) (hC : 0 < C) (hw : 0 < w) (hε : 0 < ε)
    (h : t ≤ C * w ^ 2) : t ≤ ε * w + C / ε ^ 2 * t ^ 2 := by
  by_cases h1 : C * w ≤ ε
  · have : C * w ^ 2 ≤ ε * w := by nlinarith
    have : 0 ≤ C / ε ^ 2 * t ^ 2 := by positivity
    linarith
  · by_cases h2 : t ≤ ε * w
    · have : 0 ≤ C / ε ^ 2 * t ^ 2 := by positivity
      linarith
    · push_neg at h1 h2
      have h3 : ε ^ 2 ≤ C * t := by nlinarith
      have h4 : t ≤ C / ε ^ 2 * t ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      have : 0 < ε * w := by positivity
      linarith

set_option maxHeartbeats 1000000 in
/-- Small low frequencies force small marginals. -/
theorem marg_small {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ > 0, ∃ ε > 0, ∀ u : Plane → ℝ, Env A β u →
      (∀ ξ : Plane, ‖ξ‖ ≤ ρ → ‖𝓕 (fun v => (u v : ℂ)) ξ‖ ≤ ε) →
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ y, ‖X u θ y‖ₑ) ≤ ENNReal.ofReal κ := by
  let C := A * (G1 β + 1)
  have hG := G1_nonneg β
  have hC : 0 < C := by positivity
  let W := G1 (β / 2)
  have hW : 0 ≤ W := G1_nonneg _
  let U : ℝ := ∫ z : ℝ × ℝ, A ^ 2 * (Real.exp (-β * z.1 ^ 2) * Real.exp (-β * z.2 ^ 2))
  have hU : 0 ≤ U := integral_nonneg fun z => by positivity
  have hπ := Real.pi_pos
  let ε₁ := κ / 4 / (2 * Real.pi * (W + 1))
  have hε₁ : 0 < ε₁ := by positivity
  let D := C / ε₁ ^ 2
  have hD : 0 < D := by positivity
  let ρ := 4 * D * (2 * (U + 1)) / κ
  have hρ : 0 < ρ := by positivity
  let ε := min 1 (κ / 4 / (D * (2 * Real.pi) * (2 * ρ)))
  have hε : 0 < ε := by positivity
  refine ⟨ρ, hρ, ε, hε, fun u hu hs => ?_⟩
  have hM := marg_L2 hβ hu hρ hs
  have hu2 : (∫⁻ v, ‖u v‖ₑ ^ 2) ≤ ENNReal.ofReal U := by
    rw [← (rot_pres 0).lintegral_comp_emb (rot_emb 0)]
    have hi := ((integrable_exp_neg_mul_sq hβ).mul_prod (integrable_exp_neg_mul_sq hβ)).const_mul (A ^ 2)
    rw [← Measure.volume_eq_prod] at hi
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => by positivity)]
    refine lintegral_mono fun z => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := env_rot hu 0 z
    have h1 : Real.exp (-β * z.1 ^ 2) * Real.exp (-β * z.2 ^ 2) ≤ 1 := by
      rw [← Real.exp_add]; apply Real.exp_le_one_iff.mpr
      nlinarith [mul_nonneg hβ.le (sq_nonneg z.1), mul_nonneg hβ.le (sq_nonneg z.2)]
    have h2 : 0 < Real.exp (-β * z.1 ^ 2) * Real.exp (-β * z.2 ^ 2) := by positivity
    calc ‖u (rot 0 z)‖ ^ 2 ≤ (A * (Real.exp (-β * z.1 ^ 2) * Real.exp (-β * z.2 ^ 2))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = A ^ 2 * ((Real.exp (-β * z.1 ^ 2) * Real.exp (-β * z.2 ^ 2)) *
          (Real.exp (-β * z.1 ^ 2) * Real.exp (-β * z.2 ^ 2))) := by ring
      _ ≤ A ^ 2 * (Real.exp (-β * z.1 ^ 2) * Real.exp (-β * z.2 ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)
          exact mul_le_of_le_one_left h2.le h1
  have hpt (θ y : ℝ) : ‖X u θ y‖ₑ ≤ ENNReal.ofReal (ε₁ * Real.exp (-(β / 2) * y ^ 2)) +
      ENNReal.ofReal D * ‖X u θ y‖ₑ ^ 2 := by
    have h := interp (abs_nonneg (X u θ y)) hC (Real.exp_pos (-(β / 2) * y ^ 2)) hε₁ (by
      refine (X_bound hβ hu θ y).trans ?_
      rw [← Real.exp_nat_mul]
      have : -β * y ^ 2 = ((2 : ℕ) : ℝ) * (-(β / 2) * y ^ 2) := by push_cast; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA.le)
        (Real.exp_pos _).le)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hD.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h
  have hXm : Measurable fun q : ℝ × ℝ => ‖X u q.1 q.2‖ₑ ^ 2 := (X_meas hu.1).enorm.pow_const 2
  have hw : (∫⁻ y : ℝ, ENNReal.ofReal (ε₁ * Real.exp (-(β / 2) * y ^ 2))) =
      ENNReal.ofReal (ε₁ * W) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_neg_mul_sq (half_pos hβ)).const_mul ε₁)
      (ae_of_all _ fun y => by positivity), integral_const_mul]
    rfl
  calc
    _ ≤ ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), (ENNReal.ofReal (ε₁ * W) +
        ENNReal.ofReal D * ∫⁻ y, ‖X u θ y‖ₑ ^ 2) := by
      refine lintegral_mono fun θ => (lintegral_mono (hpt θ)).trans_eq ?_
      have hmy : Measurable fun y => ‖X u θ y‖ₑ ^ 2 :=
        ((X_meas hu.1).comp (measurable_const.prodMk measurable_id)).enorm.pow_const 2
      rw [lintegral_add_left (by fun_prop), hw, lintegral_const_mul (ENNReal.ofReal D) hmy]
    _ = ENNReal.ofReal (ε₁ * W) * ENNReal.ofReal (2 * Real.pi) +
        ENNReal.ofReal D * ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ y, ‖X u θ y‖ₑ ^ 2 := by
      rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
        lintegral_const_mul _ (hXm.lintegral_prod_right')]
    _ ≤ ENNReal.ofReal (ε₁ * W) * ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal D *
        (ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * ρ) * ENNReal.ofReal ε ^ 2) +
          ENNReal.ofReal (1 / ρ) * (2 * ENNReal.ofReal U)) := by
      gcongr
      exact hM.trans (by gcongr)
    _ = ENNReal.ofReal (ε₁ * W * (2 * Real.pi) + D * (2 * Real.pi * (2 * ρ * ε ^ 2) +
          1 / ρ * (2 * U))) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_pow hε.le]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have a1 : ε₁ * W * (2 * Real.pi) ≤ κ / 4 := by
        have : ε₁ * (2 * Real.pi * (W + 1)) = κ / 4 := div_mul_cancel₀ _ (by positivity)
        nlinarith [mul_pos hε₁ hπ]
      have a2 : D * (2 * Real.pi * (2 * ρ * ε ^ 2)) ≤ κ / 4 := by
        have h1 : ε ^ 2 ≤ ε := by
          have : ε ≤ 1 := min_le_left _ _
          nlinarith
        have h2 : ε * (D * (2 * Real.pi) * (2 * ρ)) ≤ κ / 4 :=
          (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        calc _ = ε ^ 2 * (D * (2 * Real.pi) * (2 * ρ)) := by ring
          _ ≤ ε * (D * (2 * Real.pi) * (2 * ρ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ _ := h2
      have a3 : D * (1 / ρ * (2 * U)) ≤ κ / 4 := by
        have h1 : D * (1 / ρ * (2 * U)) = D * (2 * U) / ρ := by ring
        rw [h1, div_le_iff₀ hρ]
        have h2 : κ / 4 * ρ = D * (2 * (U + 1)) := by
          simp only [ρ]; field_simp
        rw [h2]
        nlinarith
      nlinarith

end OMA.Vel

end PartV1

section PartV2

namespace OMA.Vel
open Set MeasureTheory Filter
open scoped InnerProductSpace FourierTransform ENNReal

open OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2 (S S_fst S_snd S_inner S_S S_shift S_energy S_continuous)

noncomputable def fr (F : Plane → ℝ) (ξ : Plane) : ℂ := 𝓕 (fun v => (F v : ℂ)) ξ

set_option maxHeartbeats 1000000 in
lemma fr_eq (F : Plane → ℝ) (ξ : Plane) :
    fr F ξ = ∫ v, Complex.exp (((-2 * Real.pi * ⟪v, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * (F v : ℂ) := by
  unfold fr
  rw [Real.fourier_eq']
  simp only [smul_eq_mul]

/-- One constant for all low moments. -/
noncomputable def Mo (A β : ℝ) : ℝ := A * (1 + 8 / β ^ 2) * ∫ v : Plane, Real.exp (-(β / 2) * ‖v‖ ^ 2)

set_option maxHeartbeats 1000000 in
lemma gauss_env (β : ℝ) : Env 1 β (fun v => Real.exp (-β * ‖v‖ ^ 2)) :=
  ⟨by fun_prop, fun v => by rw [abs_of_pos (Real.exp_pos _), one_mul]⟩

set_option maxHeartbeats 1000000 in
lemma pow_gauss {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : k ≤ 4) (t : ℝ) (ht : 0 ≤ t) :
    t ^ k * Real.exp (-β * t ^ 2) ≤ (1 + 8 / β ^ 2) * Real.exp (-(β / 2) * t ^ 2) := by
  have h1 : t ^ k ≤ 1 + t ^ 4 := by
    rcases le_total t 1 with h | h
    · have := pow_le_one₀ (n := k) ht h
      have : 0 ≤ t ^ 4 := by positivity
      linarith
    · have := pow_le_pow_right₀ h hk
      linarith
  have h2 := Real.pow_div_factorial_le_exp (β / 2 * t ^ 2) (by positivity) 2
  have h3 : t ^ 4 ≤ 8 / β ^ 2 * Real.exp (β / 2 * t ^ 2) := by
    have h : t ^ 4 = 8 / β ^ 2 * ((β / 2 * t ^ 2) ^ 2 / (Nat.factorial 2 : ℝ)) := by
      simp only [Nat.factorial]; push_cast; field_simp; ring
    rw [h]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 1 ≤ Real.exp (β / 2 * t ^ 2) := Real.one_le_exp (by positivity)
  have h5 : t ^ k ≤ (1 + 8 / β ^ 2) * Real.exp (β / 2 * t ^ 2) := by rw [add_mul, one_mul]; linarith
  refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

set_option maxHeartbeats 1000000 in
lemma mom {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) {k : ℕ} (hk : k ≤ 4)
    {w : Plane → ℝ} (hw : Measurable w) (hwb : ∀ v, |w v| ≤ ‖v‖ ^ k) :
    Integrable (fun v => w v * u v) ∧ (∫ v, |w v * u v|) ≤ Mo A β := by
  have hi : Integrable (fun v : Plane => A * (1 + 8 / β ^ 2) * Real.exp (-(β / 2) * ‖v‖ ^ 2)) :=
    (env_integrable (half_pos hβ) (gauss_env (β / 2))).const_mul _
  have hb (v : Plane) : |w v * u v| ≤ A * (1 + 8 / β ^ 2) * Real.exp (-(β / 2) * ‖v‖ ^ 2) := by
    rw [abs_mul]
    refine (mul_le_mul (hwb v) (hu.2 v) (abs_nonneg _) (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_left (pow_gauss hβ hk ‖v‖ (norm_nonneg _)) (env_A hu)
    calc _ = A * (‖v‖ ^ k * Real.exp (-β * ‖v‖ ^ 2)) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have hint : Integrable (fun v => w v * u v) :=
    hi.mono' (hw.mul hu.1).aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hint, (integral_mono hint.abs hi hb).trans_eq ?_⟩
  rw [integral_const_mul]; rfl

set_option maxHeartbeats 1000000 in
lemma mom0 {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) : (∫ v, |u v|) ≤ Mo A β := by
  have h := (mom hβ hu (k := 0) (by norm_num) (w := fun _ => 1) measurable_const (by simp)).2
  simpa using h

set_option maxHeartbeats 1000000 in
lemma ex_norm (θ : ℝ) : ‖ex θ‖ = 1 := by
  have h : ‖ex θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ex]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

set_option maxHeartbeats 1000000 in
lemma exp_lip (x y : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤
    |x - y| := by
  have h : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

set_option maxHeartbeats 1000000 in
lemma phase_cont (ξ : Plane) : Continuous fun v : Plane =>
    Complex.exp (((-2 * Real.pi * ⟪v, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) := by fun_prop

set_option maxHeartbeats 1000000 in
lemma fr_int {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) (ξ : Plane) :
    Integrable fun v => Complex.exp (((-2 * Real.pi * ⟪v, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * (u v : ℂ) := by
  refine (env_integrable hβ hu).norm.mono' ((phase_cont ξ).aestronglyMeasurable.mul
    (Complex.measurable_ofReal.comp hu.1).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

set_option maxHeartbeats 1000000 in
lemma fr_bound {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) (ξ : Plane) :
    ‖fr u ξ‖ ≤ ∫ v, |u v| := by
  rw [fr_eq]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun v => ?_))
  simp only
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

set_option maxHeartbeats 1000000 in
lemma fr_lip {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) (ξ η : Plane) :
    ‖fr u ξ - fr u η‖ ≤ 8 * Mo A β * ‖ξ - η‖ := by
  rw [fr_eq, fr_eq, ← integral_sub (fr_int hβ hu ξ) (fr_int hβ hu η)]
  have hm := mom hβ hu (k := 1) (by norm_num) (w := fun v => ‖v‖) measurable_norm (by simp)
  have hπ := Real.pi_lt_four
  refine (norm_integral_le_of_norm_le (hm.1.abs.const_mul (8 * ‖ξ - η‖)) (ae_of_all _ fun v => ?_)).trans ?_
  · rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg v)]
    have h := exp_lip (-2 * Real.pi * ⟪v, ξ⟫_ℝ) (-2 * Real.pi * ⟪v, η⟫_ℝ)
    have h2 : |-2 * Real.pi * ⟪v, ξ⟫_ℝ - -2 * Real.pi * ⟪v, η⟫_ℝ| ≤ 8 * ‖ξ - η‖ * ‖v‖ := by
      rw [← mul_sub, ← inner_sub_right, abs_mul]
      have h3 := abs_real_inner_le_norm v (ξ - η)
      have h4 : |-2 * Real.pi| ≤ 8 := by rw [abs_le]; constructor <;> linarith [Real.pi_pos]
      calc _ ≤ 8 * (‖v‖ * ‖ξ - η‖) := mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    calc _ ≤ (8 * ‖ξ - η‖ * ‖v‖) * |u v| := mul_le_mul_of_nonneg_right (h.trans h2) (abs_nonneg _)
      _ = _ := by ring
  · rw [integral_const_mul]
    calc _ ≤ 8 * ‖ξ - η‖ * Mo A β := mul_le_mul_of_nonneg_left hm.2 (by positivity)
      _ = _ := by ring

/-- The pair defect at one angle. -/
noncomputable def qd (F : Plane → ℝ) (θ : ℝ) : ℝ :=
  ∫ p : Plane × Plane, |F (S θ p).1 * F (S θ p).2 - F p.1 * F p.2|

set_option maxHeartbeats 1000000 in
lemma S_pres (θ : ℝ) : MeasurePreserving (S θ) (volume : Measure (Plane × Plane)) volume := by
  have hhaar : (volume : Measure (Plane × Plane)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  exact involution_preserving volume (S θ) (S_S θ)

set_option maxHeartbeats 1000000 in
lemma S_emb (θ : ℝ) : MeasurableEmbedding (S θ) :=
  (MeasurableEquiv.ofInvolutive (S θ) (S_S θ)
    (S θ).continuous_of_finiteDimensional.measurable).measurableEmbedding

set_option maxHeartbeats 1000000 in
lemma S_two_pi (θ : ℝ) : S (θ + 2 * Real.pi) = S θ := by
  refine LinearMap.ext fun p => ?_
  rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, S_shift, S_shift]

set_option maxHeartbeats 1000000 in
lemma S_dot (θ s : ℝ) (p : Plane × Plane) :
    ⟪(S θ p).1, s • nx θ⟫_ℝ + ⟪(S θ p).2, s • ex θ⟫_ℝ = ⟪p.1, s • (ex θ + nx θ)⟫_ℝ := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [S_fst, S_snd]
  change ⟪p.1 - ⟪p.1 - p.2, ex θ⟫_ℝ • ex θ, s • nx θ⟫_ℝ + ⟪p.2 + ⟪p.1 - p.2, ex θ⟫_ℝ • ex θ, s • ex θ⟫_ℝ = _
  have h1 : ⟪ex θ, ex θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ex_norm]; norm_num
  have h2 : ⟪ex θ, nx θ⟫_ℝ = 0 := by
    simp [ex, nx, PiLp.inner_apply, Fin.sum_univ_two]; ring
  simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, h1, h2]
  ring

set_option maxHeartbeats 1000000 in
lemma env_pair {A β : ℝ} (hβ : 0 < β) {F : Plane → ℝ} (hF : Env A β F) :
    Integrable fun p : Plane × Plane => F p.1 * F p.2 := by
  rw [Measure.volume_eq_prod]
  exact (env_integrable hβ hF).mul_prod (env_integrable hβ hF)

set_option maxHeartbeats 1000000 in
lemma env_pair' {A β : ℝ} (hβ : 0 < β) {F : Plane → ℝ} (hF : Env A β F) (θ : ℝ) :
    Integrable fun p : Plane × Plane => F (S θ p).1 * F (S θ p).2 :=
  ((S_pres θ).integrable_comp_emb (S_emb θ)).mpr (env_pair hβ hF)

set_option maxHeartbeats 1000000 in
lemma rel {A β : ℝ} (hβ : 0 < β) {F : Plane → ℝ} (hF : Env A β F) (s θ : ℝ) :
    ‖fr F (s • nx θ) * fr F (s • ex θ) - fr F (s • (ex θ + nx θ)) * fr F 0‖ ≤ qd F θ := by
  let ph (x : ℝ) : ℂ := Complex.exp (((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  have hph (x y : ℝ) : ph x * ph y = ph (x + y) := by
    simp only [ph]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hphc : Continuous ph := by fun_prop
  have hprod (ξ η : Plane) : fr F ξ * fr F η =
      ∫ p : Plane × Plane, ph (⟪p.1, ξ⟫_ℝ + ⟪p.2, η⟫_ℝ) * ((F p.1 * F p.2 : ℝ) : ℂ) := by
    rw [fr_eq, fr_eq, ← integral_prod_mul, ← Measure.volume_eq_prod]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [← hph]
    simp only [ph]; push_cast; ring
  have h1 : fr F (s • nx θ) * fr F (s • ex θ) = ∫ p : Plane × Plane,
      ph ⟪p.1, s • (ex θ + nx θ)⟫_ℝ * ((F (S θ p).1 * F (S θ p).2 : ℝ) : ℂ) := by
    rw [hprod, ← (S_pres θ).integral_comp (S_emb θ)]
    simp_rw [S_dot]
  have h2 : fr F (s • (ex θ + nx θ)) * fr F 0 = ∫ p : Plane × Plane,
      ph ⟪p.1, s • (ex θ + nx θ)⟫_ℝ * ((F p.1 * F p.2 : ℝ) : ℂ) := by
    rw [hprod]; simp only [inner_zero_right, add_zero]
  have hc : Continuous fun p : Plane × Plane => ph ⟪p.1, s • (ex θ + nx θ)⟫_ℝ := by
    exact hphc.comp (by fun_prop)
  have hi {H : Plane × Plane → ℝ} (hH : Integrable H) :
      Integrable fun p => ph ⟪p.1, s • (ex θ + nx θ)⟫_ℝ * ((H p : ℝ) : ℂ) := by
    refine hH.norm.mono' (hc.aestronglyMeasurable.mul hH.ofReal.1) (ae_of_all _ fun p => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  rw [h1, h2, ← integral_sub (hi (env_pair' hβ hF θ)) (hi (env_pair hβ hF))]
  refine norm_integral_le_of_norm_le ((env_pair' hβ hF θ).sub (env_pair hβ hF)).abs
    (ae_of_all _ fun p => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_sub,
    Complex.norm_real]
  rfl

set_option maxHeartbeats 1000000 in
lemma qd_nonneg (F : Plane → ℝ) (θ : ℝ) : 0 ≤ qd F θ := integral_nonneg fun _ => abs_nonneg _

set_option maxHeartbeats 1000000 in
lemma qd_meas {F : Plane → ℝ} (hF : Measurable F) : Measurable (qd F) := by
  have hS : Measurable fun q : ℝ × (Plane × Plane) => S q.1 q.2 := by
    have := S_continuous.measurable.comp ((measurable_snd (α := ℝ) (β := Plane × Plane)).prodMk
      (measurable_fst (α := ℝ) (β := Plane × Plane)))
    exact this
  have h : Measurable fun q : ℝ × (Plane × Plane) =>
      |F (S q.1 q.2).1 * F (S q.1 q.2).2 - F q.2.1 * F q.2.2| :=
    (((hF.comp hS.fst).mul (hF.comp hS.snd)).sub
      ((hF.comp measurable_snd.fst).mul (hF.comp measurable_snd.snd))).abs
  exact h.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 1000000 in
lemma qd_le {A β : ℝ} (hβ : 0 < β) {F : Plane → ℝ} (hF : Env A β F) (θ : ℝ) :
    qd F θ ≤ 2 * ∫ p : Plane × Plane, |F p.1 * F p.2| := by
  have h1 := env_pair hβ hF
  have h2 := env_pair' hβ hF θ
  have h3 : (∫ p, |F (S θ p).1 * F (S θ p).2|) = ∫ p : Plane × Plane, |F p.1 * F p.2| :=
    (S_pres θ).integral_comp (S_emb θ) (fun p : Plane × Plane => |F p.1 * F p.2|)
  rw [two_mul]
  nth_rewrite 1 [← h3]
  rw [← integral_add h2.abs h1.abs]
  exact integral_mono (h2.sub h1).abs (h2.abs.add h1.abs) fun p => abs_sub _ _

set_option maxHeartbeats 1000000 in
lemma pick {A β : ℝ} (hβ : 0 < β) {F : Plane → ℝ} (hF : Env A β F) {ε : ℝ}
    (h : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), qd F θ) ≤ ε) (θ₀ : ℝ) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ∃ θ ∈ Ioc θ₀ (θ₀ + w), qd F θ ≤ ε / w := by
  have hi (s : Set ℝ) (hs : volume s ≠ ⊤) : IntegrableOn (qd F) s := by
    refine (integrableOn_const (C := 2 * ∫ p : Plane × Plane, |F p.1 * F p.2|) hs).mono'
      (qd_meas hF.1).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (qd_nonneg _ _)]
    exact qd_le hβ hF θ
  have hper : Function.Periodic (qd F) (2 * Real.pi) := fun θ => by unfold qd; rw [S_two_pi]
  have hπ := Real.pi_gt_three
  have h1 : (∫ θ in Ioc θ₀ (θ₀ + w), qd F θ) ≤ ε := by
    have h2 := hper.intervalIntegral_add_eq θ₀ 0
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      zero_add] at h2
    rw [← h2] at h
    refine le_trans ?_ h
    refine setIntegral_mono_set (hi _ measure_Ioc_lt_top.ne) (ae_of_all _ fun θ => qd_nonneg _ _) ?_
    exact (Ioc_subset_Ioc_right (by linarith)).eventuallyLE
  obtain ⟨θ, hθ, h3⟩ := exists_le_setAverage (μ := volume) (s := Ioc θ₀ (θ₀ + w))
    (by simp [hw]) (by simp) (hi _ measure_Ioc_lt_top.ne)
  refine ⟨θ, hθ, h3.trans ?_⟩
  rw [setAverage_eq, measureReal_def, Real.volume_Ioc, add_sub_cancel_left,
    ENNReal.toReal_ofReal hw.le, smul_eq_mul, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h1 hw.le

set_option maxHeartbeats 1000000 in
lemma ex_lip (θ φ : ℝ) : ‖ex θ - ex φ‖ ≤ 2 * |θ - φ| := by
  have h1 : |Real.cos θ - Real.cos φ| ≤ |θ - φ| := Real.abs_cos_sub_cos_le θ φ
  have h2 : |Real.sin θ - Real.sin φ| ≤ |θ - φ| := Real.abs_sin_sub_sin_le θ φ
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [ex, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have := sq_le_sq' (by linarith [abs_nonneg (θ - φ), neg_abs_le (Real.cos θ - Real.cos φ)] :
    -|θ - φ| ≤ Real.cos θ - Real.cos φ) ((le_abs_self _).trans h1)
  have := sq_le_sq' (by linarith [abs_nonneg (θ - φ), neg_abs_le (Real.sin θ - Real.sin φ)] :
    -|θ - φ| ≤ Real.sin θ - Real.sin φ) ((le_abs_self _).trans h2)
  nlinarith [sq_nonneg (|θ - φ|)]

set_option maxHeartbeats 1000000 in
/-- Approximate relation at every angle. -/
lemma rel_all {A β : ℝ} (hβ : 0 < β) {F : Plane → ℝ} (hF : Env A β F) (h1 : (∫ v, |F v|) ≤ 1)
    (hf0 : fr F 0 = 1) {ε w Q : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (hQ : 0 ≤ Q)
    (h : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), qd F θ) ≤ ε) (s θ : ℝ) (hs : |s| ≤ Q) :
    ‖fr F (s • nx θ) * fr F (s • ex θ) - fr F (s • (ex θ + nx θ))‖ ≤
      ε / w + 64 * Mo A β * Q * w := by
  obtain ⟨φ, hφ, hq⟩ := pick hβ hF h θ hw hw1
  have hr := (rel hβ hF s φ).trans hq
  rw [hf0, mul_one] at hr
  have hM : 0 ≤ Mo A β := (integral_nonneg fun _ => abs_nonneg _).trans (mom0 hβ hF)
  have hd : |θ - φ| ≤ w := by rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2]
  have hn (ξ : Plane) : ‖fr F ξ‖ ≤ 1 := (fr_bound hβ hF ξ).trans h1
  have he : ‖ex θ - ex φ‖ ≤ 2 * w := (ex_lip θ φ).trans (by linarith)
  have hnx : ‖nx θ - nx φ‖ ≤ 2 * w := by
    rw [nx_eq, nx_eq]
    refine (ex_lip _ _).trans ?_
    rw [add_sub_add_right_eq_sub]; linarith
  have hl (a b : Plane) (c : ℝ) (hab : ‖a - b‖ ≤ c) :
      ‖fr F (s • a) - fr F (s • b)‖ ≤ 8 * Mo A β * (Q * c) := by
    refine (fr_lip hβ hF _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hs hab (norm_nonneg _) hQ
  have e1 := hl _ _ _ he
  have e2 := hl _ _ _ hnx
  have e3 := hl (ex θ + nx θ) (ex φ + nx φ) (4 * w) (by
    rw [show ex θ + nx θ - (ex φ + nx φ) = (ex θ - ex φ) + (nx θ - nx φ) by abel]
    exact (norm_add_le _ _).trans (by linarith))
  have key : fr F (s • nx θ) * fr F (s • ex θ) - fr F (s • (ex θ + nx θ)) =
      (fr F (s • nx φ) * fr F (s • ex φ) - fr F (s • (ex φ + nx φ))) +
      (fr F (s • nx θ) - fr F (s • nx φ)) * fr F (s • ex θ) +
      fr F (s • nx φ) * (fr F (s • ex θ) - fr F (s • ex φ)) -
      (fr F (s • (ex θ + nx θ)) - fr F (s • (ex φ + nx φ))) := by ring
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  have t1 := norm_add_le ((fr F (s • nx φ) * fr F (s • ex φ) - fr F (s • (ex φ + nx φ))) +
      (fr F (s • nx θ) - fr F (s • nx φ)) * fr F (s • ex θ))
      (fr F (s • nx φ) * (fr F (s • ex θ) - fr F (s • ex φ)))
  have t2 := norm_add_le (fr F (s • nx φ) * fr F (s • ex φ) - fr F (s • (ex φ + nx φ)))
      ((fr F (s • nx θ) - fr F (s • nx φ)) * fr F (s • ex θ))
  have t3 : ‖(fr F (s • nx θ) - fr F (s • nx φ)) * fr F (s • ex θ)‖ ≤ 8 * Mo A β * (Q * (2 * w)) := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hn _)).trans e2
  have t4 : ‖fr F (s • nx φ) * (fr F (s • ex θ) - fr F (s • ex φ))‖ ≤ 8 * Mo A β * (Q * (2 * w)) := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hn _)).trans e1
  linarith

set_option maxHeartbeats 1000000 in
/-- Dyadic propagation of closeness. -/
lemma iterate {hf hg : ℝ → ℝ → ℂ} {C Q δ d : ℝ} (hδ : 0 ≤ δ)
    (bf : ∀ s θ, ‖hf s θ‖ ≤ 1) (bg : ∀ s θ, ‖hg s θ‖ ≤ 1)
    (rf : ∀ s θ, |s| ≤ Q → ‖hf s (θ + Real.pi / 2) * hf s θ - hf (√2 * s) (θ + Real.pi / 4)‖ ≤ δ)
    (rg : ∀ s θ, |s| ≤ Q → ‖hg s (θ + Real.pi / 2) * hg s θ - hg (√2 * s) (θ + Real.pi / 4)‖ ≤ δ)
    (s : ℝ) (base : ∀ θ, ‖hf s (θ + Real.pi / 2) * hf s θ - hg s (θ + Real.pi / 2) * hg s θ‖ ≤ C * d) :
    ∀ j : ℕ, |√2 ^ j * s| ≤ Q → ∀ θ, ‖hf (√2 ^ j * s) (θ + Real.pi / 2) * hf (√2 ^ j * s) θ -
      hg (√2 ^ j * s) (θ + Real.pi / 2) * hg (√2 ^ j * s) θ‖ ≤ 2 ^ j * (C * d + 4 * δ) - 4 * δ := by
  have prod2 {a b c d : ℂ} {x y : ℝ} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (h1 : ‖a - c‖ ≤ x)
      (h2 : ‖b - d‖ ≤ y) : ‖a * b - c * d‖ ≤ x + y := by
    rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans h1
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans h2
  have pb {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  have h2 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have step (h : ℝ → ℝ → ℂ) (b : ∀ s θ, ‖h s θ‖ ≤ 1)
      (r : ∀ s θ, |s| ≤ Q → ‖h s (θ + Real.pi / 2) * h s θ - h (√2 * s) (θ + Real.pi / 4)‖ ≤ δ)
      (s θ : ℝ) (hs : |s| ≤ Q) :
      ‖h (√2 * s) (θ + Real.pi / 2) * h (√2 * s) θ -
        (h s (θ + Real.pi / 4 + Real.pi / 2) * h s (θ + Real.pi / 4)) *
        (h s (θ - Real.pi / 4 + Real.pi / 2) * h s (θ - Real.pi / 4))‖ ≤ δ + δ := by
    have h3 := r s (θ + Real.pi / 4) hs
    have h4 := r s (θ - Real.pi / 4) hs
    rw [show θ + Real.pi / 4 + Real.pi / 4 = θ + Real.pi / 2 by ring] at h3
    rw [show θ - Real.pi / 4 + Real.pi / 4 = θ by ring] at h4
    rw [norm_sub_rev] at h3 h4
    exact prod2 (b _ _) (pb (b _ _) (b _ _)) h3 h4
  intro j
  induction j with
  | zero => intro _ θ; simpa using base θ
  | succ j ih =>
    intro hj θ
    have he : √2 ^ (j + 1) * s = √2 * (√2 ^ j * s) := by ring
    have hj' : |√2 ^ j * s| ≤ Q := by
      rw [he, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at hj
      exact (le_mul_of_one_le_left (abs_nonneg _) h2).trans hj
    have ih := ih hj'
    rw [he]
    set t := √2 ^ j * s
    have f1 := step hf bf rf t θ hj'
    have g1 := step hg bg rg t θ hj'
    have m1 := prod2 (pb (bf _ _) (bf _ _)) (pb (bg _ _) (bg _ _)) (ih (θ + Real.pi / 4)) (ih (θ - Real.pi / 4))
    have tri (a b c d : ℂ) : ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖d - c‖ := by
      rw [show a - d = (a - b) + (b - c) - (d - c) by ring]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    refine (tri _ _ _ _).trans ((add_le_add (add_le_add f1 m1) g1).trans_eq ?_)
    ring

set_option maxHeartbeats 1000000 in
lemma tay (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2)‖ ≤
    4 * |x| ^ 3 := by
  have hI : ((x : ℂ) * Complex.I) ^ 2 = -(x : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  rcases le_or_gt |x| 1 with h | h
  · have h1 := Complex.exp_bound (x := (x : ℂ) * Complex.I) (by rw [hn]; exact h) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hI, hn] at h1
    norm_num [Nat.factorial] at h1
    have h2 : (1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2) = 1 + (x : ℂ) * Complex.I + -(x : ℂ) ^ 2 / 2 := by ring
    rw [h2]
    refine h1.trans ?_
    have : 0 ≤ |x| ^ 3 := by positivity
    linarith
  · have h1 : ‖Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2)‖ ≤
        1 + (1 + |x| + |x| ^ 2 / 2) := by
      refine (norm_sub_le _ _).trans (add_le_add (Complex.norm_exp_ofReal_mul_I x).le ?_)
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · rw [hn]; simp
      · simp
    have h2 : |x| ≤ |x| ^ 3 := le_self_pow₀ h.le (by norm_num)
    have h3 : |x| ^ 2 ≤ |x| ^ 3 := pow_le_pow_right₀ h.le (by norm_num)
    linarith

end OMA.Vel

end PartV2

section PartV3

namespace OMA.Vel
open Set MeasureTheory Filter
open scoped InnerProductSpace FourierTransform ENNReal

open OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2 (S S_fst S_snd S_inner S_S S_shift S_energy S_continuous)

set_option maxHeartbeats 1000000 in
lemma expand {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) (ξ : Plane) :
    ‖fr u ξ - (((∫ v, u v : ℝ) : ℂ) + ((∫ v, (-2 * Real.pi * ⟪v, ξ⟫_ℝ) * u v : ℝ) : ℂ) * Complex.I -
      ((∫ v, (-2 * Real.pi * ⟪v, ξ⟫_ℝ) ^ 2 * u v : ℝ) : ℂ) / 2)‖ ≤ 4 * (8 * ‖ξ‖) ^ 3 * Mo A β := by
  let x (v : Plane) : ℝ := -2 * Real.pi * ⟪v, ξ⟫_ℝ
  have hxb (v : Plane) : |x v| ≤ 8 * ‖ξ‖ * ‖v‖ := by
    have h3 := abs_real_inner_le_norm v ξ
    have h4 : |-2 * Real.pi| ≤ 8 := by
      rw [abs_le]; constructor <;> linarith [Real.pi_pos, Real.pi_lt_four]
    simp only [x]; rw [abs_mul]
    calc _ ≤ 8 * (‖v‖ * ‖ξ‖) := mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hxm : Measurable x := by simp only [x]; fun_prop
  have h0 := env_integrable hβ hu
  have hG := env_integrable hβ hu
  have hm (k : ℕ) (hk : k ≤ 4) := mom hβ hu hk (w := fun v => ‖v‖ ^ k) (measurable_norm.pow_const k)
    (fun v => by rw [abs_of_nonneg (by positivity)])
  have h1 : Integrable (fun v => x v * u v) := by
    refine ((hm 1 (by norm_num)).1.abs.const_mul (8 * ‖ξ‖)).mono' (hxm.mul hu.1).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul (x v), abs_mul (‖v‖ ^ 1), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((hxb v).trans_eq ?_) (abs_nonneg _)
    rw [pow_one, abs_norm]
  have h2 : Integrable (fun v => x v ^ 2 * u v) := by
    refine ((hm 2 (by norm_num)).1.abs.const_mul ((8 * ‖ξ‖) ^ 2)).mono'
      ((hxm.pow_const 2).mul hu.1).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_pow, abs_pow, abs_norm, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hxb v) 2
  have heq : fr u ξ - (((∫ v, u v : ℝ) : ℂ) + ((∫ v, x v * u v : ℝ) : ℂ) * Complex.I -
      ((∫ v, x v ^ 2 * u v : ℝ) : ℂ) / 2) =
      ∫ v, (Complex.exp ((x v : ℂ) * Complex.I) -
        (1 + (x v : ℂ) * Complex.I - (x v : ℂ) ^ 2 / 2)) * (u v : ℂ) := by
    have c0 : Integrable (fun v => ((u v : ℝ) : ℂ)) := h0.ofReal
    have c1 : Integrable (fun v => ((x v * u v : ℝ) : ℂ) * Complex.I) := h1.ofReal.mul_const _
    have c2 : Integrable (fun v => ((x v ^ 2 * u v : ℝ) : ℂ) / 2) := h2.ofReal.div_const _
    have c3 : Integrable (fun v => ((u v : ℝ) : ℂ) + ((x v * u v : ℝ) : ℂ) * Complex.I) := c0.add c1
    have c4 : Integrable (fun v => ((u v : ℝ) : ℂ) + ((x v * u v : ℝ) : ℂ) * Complex.I -
      ((x v ^ 2 * u v : ℝ) : ℂ) / 2) := c3.sub c2
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_complex_ofReal,
      ← integral_mul_const, ← integral_div, ← integral_add c0 c1, ← integral_sub c3 c2,
      fr_eq, ← integral_sub (fr_int hβ hu ξ) c4]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [x, Pi.add_apply]
    push_cast
    ring
  change ‖fr u ξ - (((∫ v, u v : ℝ) : ℂ) + ((∫ v, x v * u v : ℝ) : ℂ) * Complex.I -
      ((∫ v, x v ^ 2 * u v : ℝ) : ℂ) / 2)‖ ≤ _
  rw [heq]
  refine (norm_integral_le_of_norm_le ((hm 3 (by norm_num)).1.abs.const_mul (4 * (8 * ‖ξ‖) ^ 3))
    (ae_of_all _ fun v => ?_)).trans ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((tay (x v)).trans ?_) (abs_nonneg _)
    rw [abs_pow, abs_norm, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hxb v) 3) (by norm_num)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hm 3 (by norm_num)).2 (by positivity)

/-- Data of a normalized profile compared with a reference profile. -/
structure Near (A β e : ℝ) (F G : Plane → ℝ) : Prop where
  envF : Env A β F
  envG : Env A β G
  posF : ∀ v, 0 ≤ F v
  posG : ∀ v, 0 ≤ G v
  massF : ∫ v, F v = 1
  massG : ∫ v, G v = 1
  m0 : |∫ v : Plane, v 0 * (F v - G v)| ≤ e
  m1 : |∫ v : Plane, v 1 * (F v - G v)| ≤ e
  m2 : |∫ v : Plane, ‖v‖ ^ 2 * (F v - G v)| ≤ e

set_option maxHeartbeats 1000000 in
lemma abs_mass {F : Plane → ℝ} (h : ∀ v, 0 ≤ F v) (h1 : ∫ v, F v = 1) : (∫ v, |F v|) = 1 := by
  rw [← h1]; exact integral_congr_ae (ae_of_all _ fun v => abs_of_nonneg (h v))

set_option maxHeartbeats 1000000 in
lemma fr_zero (F : Plane → ℝ) : fr F 0 = ((∫ v, F v : ℝ) : ℂ) := by
  rw [fr_eq, ← integral_complex_ofReal]
  simp

set_option maxHeartbeats 1000000 in
lemma env_sub {A β : ℝ} {F G : Plane → ℝ} (hF : Env A β F) (hG : Env A β G) :
    Env (2 * A) β (fun v => F v - G v) :=
  ⟨hF.1.sub hG.1, fun v => (abs_sub _ _).trans (by linarith [hF.2 v, hG.2 v])⟩

set_option maxHeartbeats 1000000 in
lemma fr_sub {A β : ℝ} (hβ : 0 < β) {F G : Plane → ℝ} (hF : Env A β F) (hG : Env A β G) (ξ : Plane) :
    fr (fun v => F v - G v) ξ = fr F ξ - fr G ξ := by
  rw [fr_eq, fr_eq, fr_eq, ← integral_sub (fr_int hβ hF ξ) (fr_int hβ hG ξ)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  push_cast; ring

set_option maxHeartbeats 1000000 in
lemma coord_int {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) (i : Fin 2) :
    Integrable fun v : Plane => v i * u v :=
  (mom hβ hu (k := 1) (by norm_num) (w := fun v : Plane => v i)
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable) (fun v => by
      rw [pow_one, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i)).1

set_option maxHeartbeats 1000000 in
lemma base {A β e : ℝ} (hβ : 0 < β) {F G : Plane → ℝ} (h : Near A β e F G) (he : 0 ≤ e)
    {M : ℝ} (hM1 : 1 ≤ M) (hMA : Mo A β ≤ M) (hM2 : Mo (2 * A) β ≤ M) (s θ : ℝ) (hs : |s| ≤ 1) :
    ‖fr F (s • nx θ) * fr F (s • ex θ) - fr G (s • nx θ) * fr G (s • ex θ)‖ ≤
      40000 * M ^ 2 * (e + |s| ^ 3) := by
  let u := fun v => F v - G v
  have hu : Env (2 * A) β u := env_sub h.envF h.envG
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_four
  have hs0 := abs_nonneg s
  have hnxn : ‖nx θ‖ = 1 := by rw [nx_eq, ex_norm]
  have hu0 : (∫ v, u v) = 0 := by
    simp only [u]
    rw [integral_sub (env_integrable hβ h.envF) (env_integrable hβ h.envG), h.massF, h.massG, sub_self]
  let U0 := ∫ v : Plane, v 0 * u v
  let U1 := ∫ v : Plane, v 1 * u v
  have hU0 : |U0| ≤ e := h.m0
  have hU1 : |U1| ≤ e := h.m1
  have hlin (φ : ℝ) : |∫ v, (-2 * Real.pi * ⟪v, s • ex φ⟫_ℝ) * u v| ≤ 16 * |s| * e := by
    have h1 : (∫ v, (-2 * Real.pi * ⟪v, s • ex φ⟫_ℝ) * u v) =
        (-2 * Real.pi * s) * (Real.cos φ * U0 + Real.sin φ * U1) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((coord_int hβ hu 0).const_mul _) ((coord_int hβ hu 1).const_mul _),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp [ex, PiLp.inner_apply, Fin.sum_univ_two]; ring
    rw [h1, abs_mul]
    have h2 : |-2 * Real.pi * s| ≤ 8 * |s| := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ hs0
      rw [abs_le]; constructor <;> linarith
    have h3 : |Real.cos φ * U0 + Real.sin φ * U1| ≤ 2 * e := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have a := mul_le_mul (Real.abs_cos_le_one φ) hU0 (abs_nonneg _) zero_le_one
      have b := mul_le_mul (Real.abs_sin_le_one φ) hU1 (abs_nonneg _) zero_le_one
      linarith
    calc _ ≤ 8 * |s| * (2 * e) := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hlin' : |∫ v, (-2 * Real.pi * ⟪v, s • nx θ⟫_ℝ) * u v| ≤ 16 * |s| * e := by
    rw [nx_eq]; exact hlin _
  have hqi (w : Plane) (hw : ‖w‖ = 1) : Integrable (fun v => ⟪v, w⟫_ℝ ^ 2 * u v) ∧
      (∫ v, |⟪v, w⟫_ℝ ^ 2 * u v|) ≤ Mo (2 * A) β := by
    refine mom hβ hu (k := 2) (by norm_num) (by fun_prop) fun v => ?_
    rw [abs_pow]
    have := abs_real_inner_le_norm v w
    rw [hw, mul_one] at this
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hq (w : Plane) : (∫ v, (-2 * Real.pi * ⟪v, s • w⟫_ℝ) ^ 2 * u v) =
      4 * Real.pi ^ 2 * s ^ 2 * ∫ v, ⟪v, w⟫_ℝ ^ 2 * u v := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [real_inner_smul_right]; ring
  have hp16 : 4 * Real.pi ^ 2 ≤ 64 := by nlinarith
  have hsum : |(∫ v, (-2 * Real.pi * ⟪v, s • nx θ⟫_ℝ) ^ 2 * u v) +
      ∫ v, (-2 * Real.pi * ⟪v, s • ex θ⟫_ℝ) ^ 2 * u v| ≤ 64 * e := by
    rw [hq, hq, ← mul_add, ← integral_add (hqi _ hnxn).1 (hqi _ (ex_norm θ)).1]
    have h1 : (∫ v, (⟪v, nx θ⟫_ℝ ^ 2 * u v + ⟪v, ex θ⟫_ℝ ^ 2 * u v)) = ∫ v, ‖v‖ ^ 2 * u v := by
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      have h := Real.sin_sq_add_cos_sq θ
      simp only
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [ex, nx, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((v 0) ^ 2 + (v 1) ^ 2) * u v * h
    rw [h1, abs_mul, abs_of_nonneg (by positivity)]
    have h2 : |s| ^ 2 ≤ 1 := pow_le_one₀ hs0 hs
    rw [sq_abs] at h2
    have h3 : 4 * Real.pi ^ 2 * s ^ 2 ≤ 64 := by
      calc _ ≤ 4 * Real.pi ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 64 := by linarith
    exact mul_le_mul h3 h.m2 (abs_nonneg _) (by norm_num)
  have hq1 (w : Plane) (hw : ‖w‖ = 1) : |∫ v, (-2 * Real.pi * ⟪v, s • w⟫_ℝ) ^ 2 * u v| ≤
      64 * |s| ^ 2 * M := by
    rw [hq, abs_mul, abs_of_nonneg (by positivity), sq_abs]
    refine mul_le_mul (mul_le_mul_of_nonneg_right hp16 (sq_nonneg s)) ?_ (abs_nonneg _) (by positivity)
    exact (abs_integral_le_integral_abs).trans ((hqi w hw).2.trans hM2)
  let T (ξ : Plane) : ℂ := ((∫ v, u v : ℝ) : ℂ) + ((∫ v, (-2 * Real.pi * ⟪v, ξ⟫_ℝ) * u v : ℝ) : ℂ) * Complex.I -
      ((∫ v, (-2 * Real.pi * ⟪v, ξ⟫_ℝ) ^ 2 * u v : ℝ) : ℂ) / 2
  have hr (w : Plane) (hw : ‖w‖ = 1) : ‖fr u (s • w) - T (s • w)‖ ≤ 2048 * M * |s| ^ 3 := by
    refine (expand hβ hu (s • w)).trans ?_
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs]
    calc _ = 2048 * |s| ^ 3 * Mo (2 * A) β := by ring
      _ ≤ 2048 * |s| ^ 3 * M := mul_le_mul_of_nonneg_left hM2 (by positivity)
      _ = _ := by ring
  have hs3 : |s| ^ 3 ≤ |s| ^ 2 := pow_le_pow_of_le_one hs0 hs (by norm_num)
  have hs2 : |s| ^ 2 ≤ |s| := by nlinarith
  have nI (a : ℝ) : ‖(a : ℂ) * Complex.I‖ = |a| := by simp
  have n2 (a : ℝ) : ‖(a : ℂ) / 2‖ = |a| / 2 := by simp
  have hP (w : Plane) (hw : ‖w‖ = 1) (hl : |∫ v, (-2 * Real.pi * ⟪v, s • w⟫_ℝ) * u v| ≤ 16 * |s| * e) :
      ‖fr u (s • w)‖ ≤ 16 * e + 2080 * M * |s| ^ 2 := by
    have h1 : ‖T (s • w)‖ ≤ 16 * |s| * e + 32 * |s| ^ 2 * M := by
      simp only [T, hu0, Complex.ofReal_zero, zero_add]
      refine (norm_sub_le _ _).trans ?_
      rw [nI, n2]
      linarith [hq1 w hw]
    have h2 : ‖fr u (s • w)‖ ≤ ‖fr u (s • w) - T (s • w)‖ + ‖T (s • w)‖ := by
      simpa using norm_add_le (fr u (s • w) - T (s • w)) (T (s • w))
    have h3 : 16 * |s| * e ≤ 16 * e := by nlinarith
    have h4 : 2048 * M * |s| ^ 3 ≤ 2048 * M * |s| ^ 2 := mul_le_mul_of_nonneg_left hs3 (by positivity)
    linarith [hr w hw]
  have hPP : ‖fr u (s • nx θ) + fr u (s • ex θ)‖ ≤ 64 * e + 4096 * M * |s| ^ 3 := by
    have h1 : ‖T (s • nx θ) + T (s • ex θ)‖ ≤ 64 * e := by
      have h2 : T (s • nx θ) + T (s • ex θ) =
          ((∫ v, (-2 * Real.pi * ⟪v, s • nx θ⟫_ℝ) * u v : ℝ) : ℂ) * Complex.I +
          ((∫ v, (-2 * Real.pi * ⟪v, s • ex θ⟫_ℝ) * u v : ℝ) : ℂ) * Complex.I -
          (((∫ v, (-2 * Real.pi * ⟪v, s • nx θ⟫_ℝ) ^ 2 * u v) +
            (∫ v, (-2 * Real.pi * ⟪v, s • ex θ⟫_ℝ) ^ 2 * u v) : ℝ) : ℂ) / 2 := by
        simp only [T, hu0]; push_cast; ring
      rw [h2]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [nI, nI, n2]
      have := hlin θ
      have : 16 * |s| * e ≤ 16 * e := by nlinarith
      linarith
    have h3 : fr u (s • nx θ) + fr u (s • ex θ) = (fr u (s • nx θ) - T (s • nx θ)) +
        (fr u (s • ex θ) - T (s • ex θ)) + (T (s • nx θ) + T (s • ex θ)) := by ring
    rw [h3]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith [hr _ hnxn, hr _ (ex_norm θ)]
  have h1F (H : Plane → ℝ) (hH : Env A β H) (hm : ∫ v, H v = 1) (w : Plane) (hw : ‖w‖ = 1) :
      ‖fr H (s • w) - 1‖ ≤ 8 * M * |s| := by
    have h := fr_lip hβ hH (s • w) 0
    rw [fr_zero, hm, sub_zero, norm_smul, hw, mul_one, Real.norm_eq_abs] at h
    simp only [Complex.ofReal_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hs0)
  have key : fr F (s • nx θ) * fr F (s • ex θ) - fr G (s • nx θ) * fr G (s • ex θ) =
      (fr u (s • nx θ) + fr u (s • ex θ)) + fr u (s • nx θ) * (fr F (s • ex θ) - 1) +
        (fr G (s • nx θ) - 1) * fr u (s • ex θ) := by
    simp only [u]
    rw [fr_sub hβ h.envF h.envG, fr_sub hβ h.envF h.envG]; ring
  rw [key]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul]
  have b1 := mul_le_mul (hP _ hnxn hlin') (h1F F h.envF h.massF _ (ex_norm θ)) (norm_nonneg _) (by positivity)
  have b2 := mul_le_mul (h1F G h.envG h.massG _ hnxn) (hP _ (ex_norm θ) (hlin θ)) (norm_nonneg _) (by positivity)
  have c1 : (16 * e + 2080 * M * |s| ^ 2) * (8 * M * |s|) ≤ 128 * M ^ 2 * e + 16640 * M ^ 2 * |s| ^ 3 := by
    have a1 : (16 * e) * (8 * M * |s|) ≤ 128 * M ^ 2 * e := by
      have : M * |s| ≤ M ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hMM : M ≤ M ^ 2 := by nlinarith
  have c2 : 4096 * M * |s| ^ 3 ≤ 4096 * M ^ 2 * |s| ^ 3 := by
    have : 0 ≤ |s| ^ 3 := by positivity
    nlinarith
  have c3 : 64 * e ≤ 64 * M ^ 2 * e := by nlinarith
  have c4 : 0 ≤ M ^ 2 * |s| ^ 3 := by positivity
  have c5 : 0 ≤ M ^ 2 * e := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
lemma ex_quarter (θ : ℝ) : √2 • ex (θ + Real.pi / 4) = ex θ + nx θ := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i
  fin_cases i
  · simp [ex, nx, Real.cos_add]; linear_combination (Real.cos θ - Real.sin θ) / 2 * h
  · simp [ex, nx, Real.sin_add]; linear_combination (Real.cos θ + Real.sin θ) / 2 * h

set_option maxHeartbeats 1000000 in
lemma exists_angle (ξ : Plane) : ∃ φ : ℝ, ξ = ‖ξ‖ • ex φ := by
  let z : ℂ := ⟨ξ 0, ξ 1⟩
  have hz : ‖z‖ = ‖ξ‖ := by
    have h1 : ‖z‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]; ring
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
  obtain ⟨φ, h0, h1⟩ : ∃ φ : ℝ, ‖ξ‖ * Real.cos φ = ξ 0 ∧ ‖ξ‖ * Real.sin φ = ξ 1 :=
    ⟨z.arg, by rw [← hz]; exact Complex.norm_mul_cos_arg z, by rw [← hz]; exact Complex.norm_mul_sin_arg z⟩
  refine ⟨φ, ?_⟩
  ext i
  fin_cases i
  · simp [ex, h0]
  · simp [ex, h1]

set_option maxHeartbeats 1000000 in
theorem low_freq {A β : ℝ} (hβ : 0 < β) {G : Plane → ℝ} (hGq : ∀ θ, qd G θ = 0) {Q ε : ℝ}
    (hQ : 0 < Q) (hε : 0 < ε) :
    ∃ δ > 0, ∀ F, Near A β δ F G → (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), qd F θ) ≤ δ →
      ∀ ξ : Plane, ‖ξ‖ ≤ Q → ‖fr F ξ - fr G ξ‖ ≤ ε := by
  let M := 1 + |Mo A β| + |Mo (2 * A) β|
  have hM1 : 1 ≤ M := by simp only [M]; linarith [abs_nonneg (Mo A β), abs_nonneg (Mo (2 * A) β)]
  have hMA : Mo A β ≤ M := by
    simp only [M]; linarith [le_abs_self (Mo A β), abs_nonneg (Mo (2 * A) β)]
  have hM2 : Mo (2 * A) β ≤ M := by
    simp only [M]; linarith [le_abs_self (Mo (2 * A) β), abs_nonneg (Mo A β)]
  let C := 40000 * M ^ 2
  have hC : 0 < C := by positivity
  have h2 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt] <;> norm_num
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (Q + 4 * C * Q ^ 3 / ε) h2
  have hjQ : Q ≤ √2 ^ j := by
    have : 0 ≤ 4 * C * Q ^ 3 / ε := by positivity
    linarith
  have hjC : 4 * C * Q ^ 3 / ε ≤ √2 ^ j := by linarith
  have hr0 : 0 < √2 ^ j := by positivity
  let δ₁ := ε / 4 / (2 + 4 * 2 ^ j)
  have hδ₁ : 0 < δ₁ := by positivity
  let w := min 1 (δ₁ / 2 / (64 * M * Q))
  have hw : 0 < w := by positivity
  have hw1 : w ≤ 1 := min_le_left _ _
  have hwM : 64 * M * Q * w ≤ δ₁ / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 64 * M * Q)).mp (min_le_right 1 (δ₁ / 2 / (64 * M * Q)))
    linarith
  let δ := min (w * (δ₁ / 2)) (ε / 4 / (2 ^ j * C))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun F h hq ξ hξ => ?_⟩
  have hrelF (s θ : ℝ) (hs : |s| ≤ Q) :
      ‖fr F (s • nx θ) * fr F (s • ex θ) - fr F (s • (ex θ + nx θ))‖ ≤ δ₁ := by
    refine (rel_all hβ h.envF (abs_mass h.posF h.massF).le (by rw [fr_zero, h.massF]; simp)
      hw hw1 hQ.le hq s θ hs).trans ?_
    have h1 : δ / w ≤ δ₁ / 2 := by
      rw [div_le_iff₀ hw]; exact (min_le_left _ _).trans_eq (mul_comm _ _)
    have h3 : 64 * Mo A β * Q * w ≤ 64 * M * Q * w := by gcongr
    linarith
  have hrelG (s θ : ℝ) (hs : |s| ≤ Q) :
      ‖fr G (s • nx θ) * fr G (s • ex θ) - fr G (s • (ex θ + nx θ))‖ ≤ δ₁ := by
    refine (rel_all hβ h.envG (abs_mass h.posG h.massG).le (by rw [fr_zero, h.massG]; simp)
      hw hw1 hQ.le (ε := 0) (by simp [hGq]) s θ hs).trans ?_
    have h3 : 64 * Mo A β * Q * w ≤ 64 * M * Q * w := by gcongr
    rw [zero_div]; linarith
  obtain ⟨φ, hφ⟩ := exists_angle ξ
  let θ := φ - Real.pi / 4
  let s := ‖ξ‖ / √2
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hsQ : |s| ≤ Q := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self (norm_nonneg _) h2.le).trans hξ
  have hξs : ξ = s • (ex θ + nx θ) := by
    rw [← ex_quarter, smul_smul, div_mul_cancel₀ _ hs2.ne', sub_add_cancel]; exact hφ
  let s₀ := s / √2 ^ j
  have hs₀ : √2 ^ j * s₀ = s := mul_div_cancel₀ _ hr0.ne'
  have hs₀a : |s₀| = |s| / √2 ^ j := by rw [abs_div, abs_of_pos hr0]
  have hs₀1 : |s₀| ≤ 1 := by rw [hs₀a, div_le_one hr0]; exact hsQ.trans hjQ
  have hbF (s θ : ℝ) : ‖fr F (s • ex θ)‖ ≤ 1 := (fr_bound hβ h.envF _).trans (abs_mass h.posF h.massF).le
  have hbG (s θ : ℝ) : ‖fr G (s • ex θ)‖ ≤ 1 := (fr_bound hβ h.envG _).trans (abs_mass h.posG h.massG).le
  have hit := iterate (hf := fun s θ => fr F (s • ex θ)) (hg := fun s θ => fr G (s • ex θ))
    (C := C) (Q := Q) (δ := δ₁) (d := δ + |s₀| ^ 3) hδ₁.le hbF hbG
    (fun s θ hs => by
      have := hrelF s θ hs
      rw [← ex_quarter, smul_smul, nx_eq, mul_comm s] at this; exact this)
    (fun s θ hs => by
      have := hrelG s θ hs
      rw [← ex_quarter, smul_smul, nx_eq, mul_comm s] at this; exact this)
    s₀ (fun θ => by
      have := base hβ h hδ.le hM1 hMA hM2 s₀ θ hs₀1
      rw [nx_eq] at this; exact this) j (by rw [hs₀]; exact hsQ) θ
  rw [hs₀, ← nx_eq] at hit
  have e1 := hrelF s θ hsQ
  have e2 := hrelG s θ hsQ
  rw [← hξs] at e1 e2
  have tri (a b c d : ℂ) : ‖a - d‖ ≤ ‖b - a‖ + ‖b - c‖ + ‖c - d‖ := by
    rw [show a - d = -(b - a) + (b - c) + (c - d) by ring]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq (by rw [norm_neg])) le_rfl)
  refine (tri _ _ _ _).trans ((add_le_add (add_le_add e1 hit) e2).trans ?_)
  have k1 : 2 ^ j * (C * δ) ≤ ε / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 2 ^ j * C)).mp (min_le_right (w * (δ₁ / 2)) (ε / 4 / (2 ^ j * C)))
    calc _ = δ * (2 ^ j * C) := by ring
      _ ≤ _ := this
  have k2 : (2 + 4 * 2 ^ j) * δ₁ = ε / 4 := by
    simp only [δ₁]; field_simp
  have k3 : 2 ^ j * (C * |s₀| ^ 3) ≤ ε / 4 := by
    have hsq : (√2 ^ j) ^ 2 = 2 ^ j := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    have h1 : 2 ^ j * (C * |s₀| ^ 3) = C * |s| ^ 3 / √2 ^ j := by
      rw [hs₀a, ← hsq]; field_simp
    rw [h1, div_le_iff₀ hr0]
    have h3 : 4 * C * Q ^ 3 ≤ √2 ^ j * ε := (div_le_iff₀ hε).mp hjC
    have h4 : C * |s| ^ 3 ≤ C * Q ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hsQ 3) hC.le
    linarith
  have k4 : 2 ^ j * (C * (δ + |s₀| ^ 3) + 4 * δ₁) = 2 ^ j * (C * δ) + 2 ^ j * (C * |s₀| ^ 3) +
    4 * 2 ^ j * δ₁ := by ring
  rw [k4]
  linarith

end OMA.Vel

end PartV3

section PartV4

namespace OMA.Vel
open Set MeasureTheory Filter
open scoped InnerProductSpace FourierTransform ENNReal

open OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2 (S S_fst S_snd S_inner S_S S_shift S_energy S_continuous)

noncomputable def Nm (u : Plane → ℝ) (θ : ℝ) : ℝ≥0∞ := ∫⁻ y, ‖X u θ y‖ₑ

noncomputable def X' (u : Plane → ℝ) (θ a : ℝ) : ℝ := ∫ y, u (rot θ (y, a))

set_option maxHeartbeats 1000000 in
lemma rot_quarter (θ y a : ℝ) : rot (θ + Real.pi / 2) (y, a) = rot θ (a, -y) := by
  ext i
  fin_cases i <;> simp [rot, nx, ex, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] <;> ring

set_option maxHeartbeats 1000000 in
lemma X'_eq (u : Plane → ℝ) (θ a : ℝ) : X' u θ a = X u (θ + Real.pi / 2) (-a) := by
  unfold X' X; simp only [rot_quarter, neg_neg]

set_option maxHeartbeats 1000000 in
lemma X'_norm (u : Plane → ℝ) (θ : ℝ) : (∫⁻ a, ‖X' u θ a‖ₑ) = Nm u (θ + Real.pi / 2) := by
  simp_rw [X'_eq]
  exact lintegral_neg_eq_self (μ := (volume : Measure ℝ)) (fun y => ‖X u (θ + Real.pi / 2) y‖ₑ)

set_option maxHeartbeats 1000000 in
lemma Nm_le {F : Plane → ℝ} (hF : Measurable F) (θ : ℝ) : Nm F θ ≤ ∫⁻ v, ‖F v‖ₑ := by
  rw [← (rot_pres θ).lintegral_comp_emb (rot_emb θ), Measure.volume_eq_prod]
  refine le_of_le_of_eq ?_ (lintegral_prod (fun z : ℝ × ℝ => ‖F (rot θ z)‖ₑ)
    (hF.comp (rot_pres θ).measurable).enorm.aemeasurable).symm
  exact lintegral_mono fun y => enorm_integral_le_lintegral_enorm _

set_option maxHeartbeats 1000000 in
lemma S_rot (θ y a y2 a2 : ℝ) : S θ (rot θ (y, a), rot θ (y2, a2)) =
    (rot θ (y, a2), rot θ (y2, a)) := by
  have h1 : ⟪ex θ, ex θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ex_norm]; norm_num
  have h2 : ⟪nx θ, ex θ⟫_ℝ = 0 := by
    simp [ex, nx, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have h3 : ⟪rot θ (y, a) - rot θ (y2, a2), ex θ⟫_ℝ = a - a2 := by
    simp only [rot, inner_sub_left, inner_add_left, real_inner_smul_left, h1, h2]; ring
  ext1
  · rw [S_fst]
    change rot θ (y, a) - ⟪rot θ (y, a) - rot θ (y2, a2), ex θ⟫_ℝ • ex θ = rot θ (y, a2)
    rw [h3]; simp only [rot]; module
  · rw [S_snd]
    change rot θ (y2, a2) + ⟪rot θ (y, a) - rot θ (y2, a2), ex θ⟫_ℝ • ex θ = rot θ (y2, a)
    rw [h3]; simp only [rot]; module

set_option maxHeartbeats 1000000 in
/-- Crossed products factor into marginals. -/
lemma cross {u F : Plane → ℝ} (hu : Measurable u) (hF : Measurable F) (θ : ℝ) :
    (∫⁻ v, ‖∫ w, u (S θ (v, w)).1 * F (S θ (v, w)).2‖ₑ) = Nm u θ * Nm F (θ + Real.pi / 2) := by
  have h (y a : ℝ) : (∫ w, u (S θ (rot θ (y, a), w)).1 * F (S θ (rot θ (y, a), w)).2) =
      X' F θ a * X u θ y := by
    rw [← (rot_pres θ).integral_comp (rot_emb θ)]
    have : ∀ z : ℝ × ℝ, u (S θ (rot θ (y, a), rot θ z)).1 * F (S θ (rot θ (y, a), rot θ z)).2 =
        F (rot θ (z.1, a)) * u (rot θ (y, z.2)) := fun z => by
      rw [show z = (z.1, z.2) from rfl, S_rot, mul_comm]
    simp_rw [this]
    rw [Measure.volume_eq_prod]
    exact integral_prod_mul (fun y2 => F (rot θ (y2, a))) (fun a2 => u (rot θ (y, a2)))
  rw [← (rot_pres θ).lintegral_comp_emb (rot_emb θ)]
  have h' : ∀ z : ℝ × ℝ, ‖∫ w, u (S θ (rot θ z, w)).1 * F (S θ (rot θ z, w)).2‖ₑ =
      ‖X u θ z.1‖ₑ * ‖X' F θ z.2‖ₑ := fun z => by
    rw [show z = (z.1, z.2) from rfl, h, enorm_mul, mul_comm]
  simp_rw [h']
  have hm (u : Plane → ℝ) (hu : Measurable u) (φ : ℝ) : Measurable (X u φ) :=
    (X_meas hu).comp (measurable_const.prodMk measurable_id)
  have hm' : Measurable (X' F θ) := by
    have : X' F θ = fun a => X F (θ + Real.pi / 2) (-a) := funext fun a => X'_eq F θ a
    rw [this]; exact (hm F hF _).comp measurable_neg
  rw [Measure.volume_eq_prod, lintegral_prod_mul (hm u hu θ).enorm.aemeasurable hm'.enorm.aemeasurable,
    X'_norm]
  rfl

set_option maxHeartbeats 1000000 in
lemma Nm_periodic (u : Plane → ℝ) : Function.Periodic (Nm u) (2 * Real.pi) := fun θ => by
  have h : rot (θ + 2 * Real.pi) = rot θ := by
    funext z; simp only [rot, nx, ex, Real.cos_add_two_pi, Real.sin_add_two_pi]
  unfold Nm X; rw [h]

set_option maxHeartbeats 1000000 in
lemma Nm_shift (u : Plane → ℝ) (c : ℝ) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), Nm u (θ + c)) = ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), Nm u θ := by
  have hQc : Function.Periodic (fun θ => Nm u (θ + c)) (2 * Real.pi) := fun φ => by
    simp only [show φ + 2 * Real.pi + c = φ + c + 2 * Real.pi by ring, Nm_periodic u (φ + c)]
  have h := lper hQc 0 (-c)
  rw [zero_add] at h
  rw [h]
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) c)
  have h2 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight c) (Nm u)
    (Ioc 0 (2 * Real.pi))
  rw [← h2]
  congr 2
  ext x
  simp only [mem_Ioc, mem_preimage]
  constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]

set_option maxHeartbeats 1000000 in
lemma pair_slice {A β : ℝ} (hβ : 0 < β) {F G : Plane → ℝ} (hF : Env A β F) (hG : Env A β G)
    (θ : ℝ) (v : Plane) :
    Integrable (fun w => F (S θ (v, w)).1 * G (S θ (v, w)).2) := by
  have hA := env_A hF
  have hm : Measurable fun w : Plane => S θ (v, w) :=
    (S θ).continuous_of_finiteDimensional.measurable.comp (measurable_const.prodMk measurable_id)
  refine ((env_integrable hβ (gauss_env β)).const_mul (A * A)).mono'
    ((hF.1.comp hm.fst).mul (hG.1.comp hm.snd)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (hF.2 _) (hG.2 _) (abs_nonneg _) (by positivity)).trans ?_
  have hE := S_energy θ (v, w)
  calc _ = A * A * (Real.exp (-β * ‖(S θ (v, w)).1‖ ^ 2) * Real.exp (-β * ‖(S θ (v, w)).2‖ ^ 2)) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp only at hE
      nlinarith [mul_nonneg hβ.le (sq_nonneg ‖v‖)]

set_option maxHeartbeats 1000000 in
/-- Closeness in `L¹` from the pair defect and the marginals. -/
lemma angle_bound {A β : ℝ} (hβ : 0 < β) {F G : Plane → ℝ} (hF : Env A β F) (hG : Env A β G)
    (pF : ∀ v, 0 ≤ F v) (pG : ∀ v, 0 ≤ G v) (mF : ∫ v, F v = 1) (mG : ∫ v, G v = 1)
    (hinv : ∀ θ p, G (S θ p).1 * G (S θ p).2 = G p.1 * G p.2) (θ : ℝ) :
    (∫⁻ v, ‖F v - G v‖ₑ) ≤ ENNReal.ofReal (qd F θ) +
      (Nm (fun v => F v - G v) θ + Nm (fun v => F v - G v) (θ + Real.pi / 2)) := by
  let u := fun v => F v - G v
  have hu : Env (2 * A) β u := env_sub hF hG
  have hA := env_A hF
  have up {H : Plane → ℝ} (hH : Env A β H) : Env (2 * A) β H :=
    ⟨hH.1, fun v => (hH.2 v).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)⟩
  have one (H : Plane → ℝ) (hH : Env A β H) (p : ∀ v, 0 ≤ H v) (m : ∫ v, H v = 1) (φ : ℝ) :
      Nm H φ ≤ 1 := by
    refine (Nm_le hH.1 φ).trans_eq ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (env_integrable hβ hH)]
    simp_rw [Real.norm_eq_abs]
    rw [abs_mass p m, ENNReal.ofReal_one]
  let d (v w : Plane) := F v * F w - F (S θ (v, w)).1 * F (S θ (v, w)).2
  have hpt (v : Plane) : ‖F v - G v‖ₑ ≤ (∫⁻ w, ‖d v w‖ₑ) +
      (‖∫ w, u (S θ (v, w)).1 * F (S θ (v, w)).2‖ₑ + ‖∫ w, G (S θ (v, w)).1 * u (S θ (v, w)).2‖ₑ) := by
    have i1 := (env_integrable hβ hF).const_mul (F v)
    have i2 := (env_integrable hβ hG).const_mul (G v)
    have i3 := pair_slice hβ hF hF θ v
    have i4 := pair_slice hβ hu (up hF) θ v
    have i5 := pair_slice hβ (up hG) hu θ v
    have h : F v - G v = (∫ w, d v w) + ((∫ w, u (S θ (v, w)).1 * F (S θ (v, w)).2) +
        ∫ w, G (S θ (v, w)).1 * u (S θ (v, w)).2) := by
      rw [← integral_add i4 i5]
      have : (∫ w, d v w) + (∫ w, (u (S θ (v, w)).1 * F (S θ (v, w)).2 +
          G (S θ (v, w)).1 * u (S θ (v, w)).2)) = ∫ w, (F v * F w - G v * G w) := by
        have j1 : Integrable (fun w => d v w) := i1.sub i3
        have j2 : Integrable (fun w => u (S θ (v, w)).1 * F (S θ (v, w)).2 +
          G (S θ (v, w)).1 * u (S θ (v, w)).2) := i4.add i5
        rw [← integral_add j1 j2]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        have hi := hinv θ (v, w)
        simp only [d, u, Pi.add_apply] at hi ⊢
        linear_combination -hi
      rw [this, integral_sub i1 i2, integral_const_mul, integral_const_mul, mF, mG]; ring
    rw [h]
    refine (enorm_add_le _ _).trans (add_le_add (enorm_integral_le_lintegral_enorm _) (enorm_add_le _ _))
  have hmS : Measurable (S θ) := (S θ).continuous_of_finiteDimensional.measurable
  have hdm : Measurable fun p : Plane × Plane => ‖d p.1 p.2‖ₑ :=
    (((hF.1.comp measurable_fst).mul (hF.1.comp measurable_snd)).sub
      ((hF.1.comp hmS.fst).mul (hF.1.comp hmS.snd))).enorm
  have hcm (H K : Plane → ℝ) (hH : Measurable H) (hK : Measurable K) :
      Measurable fun v => ‖∫ w, H (S θ (v, w)).1 * K (S θ (v, w)).2‖ₑ :=
    ((hH.comp hmS.fst).mul (hK.comp hmS.snd)).stronglyMeasurable.integral_prod_right'.measurable.enorm
  have hq : (∫⁻ v, ∫⁻ w, ‖d v w‖ₑ) = ENNReal.ofReal (qd F θ) := by
    rw [← lintegral_prod _ hdm.aemeasurable, ← Measure.volume_eq_prod]
    unfold qd
    have hint : Integrable (fun p : Plane × Plane =>
      |F (S θ p).1 * F (S θ p).2 - F p.1 * F p.2|) := ((env_pair' hβ hF θ).sub (env_pair hβ hF)).abs
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun p => abs_nonneg _)]
    refine lintegral_congr fun p => ?_
    rw [← ofReal_norm, Real.norm_eq_abs, abs_sub_comm]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hdm.lintegral_prod_right', lintegral_add_left (hcm u F hu.1 hF.1), hq,
    cross hu.1 hF.1, cross hG.1 hu.1]
  gcongr
  · exact mul_le_of_le_one_right' (one F hF pF mF _)
  · exact mul_le_of_le_one_left' (one G hG pG mG _)

set_option maxHeartbeats 1000000 in
/-- Velocity stability: a profile with small pair defect and nearly correct moments is near `G`. -/
theorem vel_stable {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) {G : Plane → ℝ}
    (hinv : ∀ θ p, G (S θ p).1 * G (S θ p).2 = G p.1 * G p.2) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ F, Near A β δ F G → (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), qd F θ) ≤ δ →
      (∫ v, |F v - G v|) ≤ κ := by
  have hπ := Real.pi_gt_three
  obtain ⟨ρ, hρ, ε, hε, hm⟩ := marg_small (A := 2 * A) (by positivity) hβ hκ
  obtain ⟨δ, hδ, hl⟩ := low_freq (A := A) hβ (G := G) (fun θ => by unfold qd; simp [hinv]) hρ hε
  refine ⟨min δ κ, by positivity, fun F h hq => ?_⟩
  have h' : Near A β δ F G := { h with
    m0 := h.m0.trans (min_le_left _ _)
    m1 := h.m1.trans (min_le_left _ _)
    m2 := h.m2.trans (min_le_left _ _) }
  have hlow := hl F h' (hq.trans (min_le_left _ _))
  have hu := env_sub h.envF h.envG
  have hN := hm _ hu (fun ξ hξ => by
    have := hlow ξ hξ
    rw [← fr_sub hβ h.envF h.envG] at this; exact this)
  change (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), Nm (fun v => F v - G v) θ) ≤ _ at hN
  have hqi : IntegrableOn (qd F) (Ioc (0 : ℝ) (2 * Real.pi)) := by
    refine (integrableOn_const (C := 2 * ∫ p : Plane × Plane, |F p.1 * F p.2|) measure_Ioc_lt_top.ne).mono'
      (qd_meas h.envF.1).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (qd_nonneg _ _)]
    exact qd_le hβ h.envF θ
  have hNm : Measurable (Nm (fun v => F v - G v)) := (X_meas hu.1).enorm.lintegral_prod_right'
  have hI := setLIntegral_mono' (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 2 * Real.pi))
    (fun θ _ => angle_bound hβ h.envF h.envG h.posF h.posG h.massF h.massG hinv θ)
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
    lintegral_add_left (qd_meas h.envF.1).ennreal_ofReal, lintegral_add_left hNm, Nm_shift,
    ← ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ fun θ => qd_nonneg _ _),
    ← ofReal_integral_norm_eq_lintegral_enorm (env_integrable hβ hu)] at hI
  have hI2 := hI.trans (add_le_add (ENNReal.ofReal_le_ofReal (hq.trans (min_le_right _ _)))
    (add_le_add hN hN))
  rw [← ENNReal.ofReal_add hκ.le hκ.le, ← ENNReal.ofReal_add hκ.le (by positivity),
    ← ENNReal.ofReal_mul (integral_nonneg fun _ => norm_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hI2
  simp_rw [Real.norm_eq_abs] at hI2
  have h0 : 0 ≤ ∫ v, |F v - G v| := integral_nonneg fun _ => abs_nonneg _
  nlinarith

end OMA.Vel

end PartV4

section PartV5

namespace OMA.Disp
open Set MeasureTheory Filter
open scoped Topology Interval

abbrev Plane := EuclideanSpace ℝ (Fin 2)
open OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2 (seg seg_finite coords coords_preserving coords_apply pt pt_measurable pt_coords)

/-- Unfolded torus. -/
noncomputable def TT (r : ℝ) : Measure Plane := ((seg 2).prod (seg (2 * r))).map coords.symm

set_option maxHeartbeats 1000000 in
lemma TT_fin (r : ℝ) : IsFiniteMeasure (TT r) := by
  haveI := seg_finite 2; haveI := seg_finite (2 * r)
  unfold TT; infer_instance

set_option maxHeartbeats 1000000 in
lemma symm_pt (z : ℝ × ℝ) : coords.symm z = pt z.1 z.2 := by
  apply coords.injective
  rw [coords.apply_symm_apply, coords_apply]
  simp [pt]

set_option maxHeartbeats 1000000 in
lemma TT_int (r : ℝ) (h : Plane → ℝ) :
    ∫ x, h x ∂(TT r) = ∫ z, h (pt z.1 z.2) ∂((seg 2).prod (seg (2 * r))) := by
  unfold TT
  rw [integral_map_equiv]; simp only [symm_pt]

set_option maxHeartbeats 1000000 in
lemma seg_mass {b : ℝ} (hb : 0 ≤ b) : (seg b).real univ = 2 * b := by
  unfold seg
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by linarith)]; ring

set_option maxHeartbeats 1000000 in
lemma TT_mass {r : ℝ} (hr : 0 < r) : (TT r).real univ = 16 * r := by
  haveI := seg_finite 2; haveI := seg_finite (2 * r)
  unfold TT
  rw [measureReal_def, coords.symm.map_apply, preimage_univ, ← univ_prod_univ, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, seg_mass (by norm_num), seg_mass (by linarith)]
  ring

/-- Periodic functions of position. -/
def Per (r : ℝ) (h : Plane → ℝ) : Prop := (∀ x, h (x + pt 4 0) = h x) ∧ ∀ x, h (x + pt 0 (4 * r)) = h x

set_option maxHeartbeats 1000000 in
lemma seg_shift {b : ℝ} {f : ℝ → ℝ} (hb : 0 ≤ b) (hf : Function.Periodic f (2 * b)) (y : ℝ) :
    ∫ z, f (z + y) ∂(seg b) = ∫ z, f z ∂(seg b) := by
  unfold seg
  rw [← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_right]
  have h := hf.intervalIntegral_add_eq (-b + y) (-b)
  rwa [show -b + y + 2 * b = b + y by ring, show -b + 2 * b = b by ring] at h

set_option maxHeartbeats 1000000 in
lemma TT_shift {r C : ℝ} (hr : 0 < r) {h : Plane → ℝ} (hm : Measurable h) (hb : ∀ x, |h x| ≤ C)
    (hp : Per r h) (y : Plane) : ∫ x, h (x + y) ∂(TT r) = ∫ x, h x ∂(TT r) := by
  haveI := seg_finite 2; haveI := seg_finite (2 * r)
  have hi (y : Plane) : Integrable (fun z : ℝ × ℝ => h (pt z.1 z.2 + y)) ((seg 2).prod (seg (2 * r))) :=
    (integrable_const C).mono' (hm.comp (pt_measurable.add_const y)).aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb _))
  have hadd (a b : ℝ) (y : Plane) : pt a b + y = pt (a + y 0) (b + y 1) := by
    ext i; fin_cases i <;> simp [pt]
  have p1 (b : ℝ) : Function.Periodic (fun a => h (pt a b)) (2 * 2) := fun a => by
    have := hp.1 (pt a b)
    rw [hadd] at this
    simpa [pt, show (2 : ℝ) * 2 = 4 by norm_num] using this
  have p2 (a : ℝ) : Function.Periodic (fun b => h (pt a b)) (2 * (2 * r)) := fun b => by
    have := hp.2 (pt a b)
    rw [hadd] at this
    simpa [pt, show (2 : ℝ) * (2 * r) = 4 * r by ring] using this
  have h0 : Integrable (fun z : ℝ × ℝ => h (pt z.1 z.2)) ((seg 2).prod (seg (2 * r))) := by
    simpa using hi 0
  rw [TT_int, TT_int, integral_prod _ (hi y), integral_prod _ h0]
  simp only [hadd]
  have e1 (a : ℝ) : (∫ b, h (pt (a + y 0) (b + y 1)) ∂(seg (2 * r))) = ∫ b, h (pt (a + y 0) b) ∂(seg (2 * r)) :=
    seg_shift (by linarith) (p2 (a + y 0)) (y 1)
  simp_rw [e1]
  exact seg_shift (b := 2) (f := fun a => ∫ b, h (pt a b) ∂(seg (2 * r))) (by norm_num)
    (fun a => integral_congr_ae (ae_of_all _ fun b => p1 b a)) (y 0)

set_option maxHeartbeats 1000000 in
lemma prod_dom {r : ℝ} {W : Plane → ℝ} (hW : Integrable W) {Φ : Plane → Plane → ℝ}
    (hm : Measurable fun p : Plane × Plane => Φ p.1 p.2) (hb : ∀ x v, |Φ x v| ≤ W v) :
    Integrable (fun p : Plane × Plane => Φ p.1 p.2) ((TT r).prod volume) := by
  haveI := TT_fin r
  exact (hW.comp_snd (TT r)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hb _ _))

set_option maxHeartbeats 1000000 in
/-- Free flight on the torus. -/
lemma flight {r : ℝ} (hr : 0 < r) {W : Plane → ℝ} (hW : Integrable W) {Φ : Plane → Plane → ℝ}
    (hm : Measurable fun p : Plane × Plane => Φ p.1 p.2) (hb : ∀ x v, |Φ x v| ≤ W v)
    (hp : ∀ v, Per r fun x => Φ x v) (τ : ℝ) :
    (∫ x, (∫ v, Φ (x + τ • v) v) ∂(TT r)) = ∫ x, (∫ v, Φ x v) ∂(TT r) := by
  haveI := TT_fin r
  have hm' : Measurable fun p : Plane × Plane => Φ (p.1 + τ • p.2) p.2 :=
    hm.comp ((measurable_fst.add (measurable_snd.const_smul τ)).prodMk measurable_snd)
  have i1 := prod_dom (r := r) hW (Φ := fun x v => Φ (x + τ • v) v) hm' (fun x v => hb _ _)
  have i2 := prod_dom (r := r) hW hm hb
  have e1 : (∫ x, (∫ v, Φ (x + τ • v) v) ∂(TT r)) = ∫ v, ∫ x, Φ (x + τ • v) v ∂(TT r) :=
    (integral_prod _ i1).symm.trans (integral_prod_symm _ i1)
  have e2 : (∫ x, (∫ v, Φ x v) ∂(TT r)) = ∫ v, ∫ x, Φ x v ∂(TT r) :=
    (integral_prod _ i2).symm.trans (integral_prod_symm _ i2)
  rw [e1, e2]
  exact integral_congr_ae (ae_of_all _ fun v => TT_shift hr
    (hm.comp (measurable_id.prodMk measurable_const)) (fun x => hb x v) (hp v) (τ • v))

set_option maxHeartbeats 1000000 in
lemma avg {W b : Plane → ℝ} (hW : Integrable W) (hWm : Measurable W) {r C η τ D : ℝ} (hr : 0 < r)
    (hbm : Measurable b) (hbC : ∀ x, |b x| ≤ C) (hbp : Per r b) (hb0 : ∫ x, b x ∂(TT r) = 0)
    (hD : ∀ᵐ u ∂(TT r), ‖u‖ ≤ D) (hτ : τ ≠ 0)
    (hη : ∀ u : Plane, ‖u‖ ≤ D → (∫ v, |W (v + τ⁻¹ • u) - W v|) ≤ η) (y : Plane) :
    |∫ v, W v * b (y + τ • v)| ≤ C * η := by
  haveI := TT_fin r
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbC 0)
  have hL := TT_mass hr
  set J := ∫ v, W v * b (y + τ • v)
  have hJ (u : Plane) : J = ∫ v, W (v + τ⁻¹ • u) * b (y + τ • v + u) := by
    refine (integral_add_right_eq_self (μ := volume) (fun v => W v * b (y + τ • v)) (τ⁻¹ • u)).symm.trans ?_
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [smul_add, smul_smul, mul_inv_cancel₀ hτ, one_smul, add_assoc]
  have hbs (u v : Plane) : |b (y + τ • v + u)| ≤ C := hbC _
  have hm2 : Measurable fun p : Plane × Plane => b (y + τ • p.2 + p.1) :=
    hbm.comp (((measurable_snd.const_smul τ).const_add y).add measurable_fst)
  have i1 (u : Plane) : Integrable fun v => W (v + τ⁻¹ • u) * b (y + τ • v + u) :=
    (hW.comp_add_right _).mul_bdd (hm2.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (hbs _ _))
  have i2 (u : Plane) : Integrable fun v => W v * b (y + τ • v + u) :=
    hW.mul_bdd (hm2.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (hbs _ _))
  have hz : (∫ u, (∫ v, W v * b (y + τ • v + u)) ∂(TT r)) = 0 := by
    have hi := prod_dom (r := r) (hW.abs.mul_const C) (Φ := fun u v => W v * b (y + τ • v + u))
      ((hWm.comp measurable_snd).mul hm2) (fun u v => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbs _ _) (abs_nonneg _))
    rw [← integral_prod _ hi, integral_prod_symm _ hi]
    refine integral_eq_zero_of_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [integral_const_mul]
    have := TT_shift hr hbm hbC hbp (y + τ • v)
    simp_rw [add_comm (y + τ • v)]
    rw [this, hb0, mul_zero]; rfl
  have hpt (u : Plane) : J - (∫ v, W v * b (y + τ • v + u)) =
      ∫ v, (W (v + τ⁻¹ • u) - W v) * b (y + τ • v + u) := by
    rw [hJ u, ← integral_sub (i1 u) (i2 u)]
    exact integral_congr_ae (ae_of_all _ fun v => by dsimp only; ring)
  have hle : ∀ᵐ u ∂(TT r), ‖J - (∫ v, W v * b (y + τ • v + u))‖ ≤ C * η := by
    filter_upwards [hD] with u hu
    rw [hpt u]
    have hd := ((hW.comp_add_right (τ⁻¹ • u)).sub hW).abs
    calc _ ≤ ∫ v, C * |W (v + τ⁻¹ • u) - W v| := by
          refine norm_integral_le_of_norm_le (hd.const_mul C) (ae_of_all _ fun v => ?_)
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hbs _ _) (abs_nonneg _)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hη u hu) hC
  have hin : Integrable (fun u => ∫ v, W v * b (y + τ • v + u)) (TT r) :=
    (prod_dom (r := r) (hW.abs.mul_const C) (Φ := fun u v => W v * b (y + τ • v + u))
      ((hWm.comp measurable_snd).mul hm2) (fun u v => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbs _ _) (abs_nonneg _))).integral_prod_left
  have h1 := norm_integral_le_of_norm_le_const hle
  rw [integral_sub (integrable_const J) hin, hz, sub_zero, integral_const, hL, smul_eq_mul,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 16 * r), mul_comm (C * η)] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

noncomputable def GW (C b : ℝ) (v : Plane) : ℝ := C * Real.exp (-b * ‖v‖ ^ 2)

set_option maxHeartbeats 1000000 in
lemma GW_meas (C b : ℝ) : Measurable (GW C b) := by unfold GW; fun_prop

set_option maxHeartbeats 1000000 in
lemma GW_int (C : ℝ) {b : ℝ} (hb : 0 < b) : Integrable (GW C b) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (b : ℂ)) (by simpa using hb) 0
    (0 : Plane)).re
  refine Integrable.const_mul (h.congr (ae_of_all _ fun v => ?_)) C
  have : (-(b : ℂ) * (‖v‖ : ℂ) ^ 2 + 0 * ((inner ℝ (0 : Plane) v : ℝ) : ℂ)) = ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  dsimp only
  rw [this, ← Complex.ofReal_exp]; rfl

set_option maxHeartbeats 1000000 in
lemma GW_cont {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ h : Plane, ‖h‖ ≤ δ → (∫ v, |GW C b (v + h) - GW C b v|) ≤ η := by
  have ht : Tendsto (fun h : Plane => ∫ v, |GW C b (v + h) - GW C b v|) (𝓝 0) (𝓝 (∫ _v : Plane, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => GW (C * Real.exp b) (b / 2) v + GW C b v) ?_ ?_
      ((GW_int _ (by positivity)).add (GW_int _ hb)) ?_
    · exact Eventually.of_forall fun h =>
        (((GW_meas C b).comp (measurable_id.add_const h)).sub (GW_meas C b)).abs.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0 : Plane) one_pos] with h hh
      refine ae_of_all _ fun v => ?_
      have hh' : ‖h‖ < 1 := by simpa using hh
      rw [Real.norm_eq_abs, abs_abs]
      have p1 : 0 ≤ GW C b (v + h) := by unfold GW; positivity
      have p2 : 0 ≤ GW C b v := by unfold GW; positivity
      have p3 : GW C b (v + h) ≤ GW (C * Real.exp b) (b / 2) v := by
        unfold GW
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
        have t1 : ‖v‖ ≤ ‖v + h‖ + ‖h‖ := by
          have := norm_sub_le (v + h) h; rwa [add_sub_cancel_right] at this
        have t2 : ‖v‖ ^ 2 ≤ 2 * ‖v + h‖ ^ 2 + 2 := by
          nlinarith [norm_nonneg v, norm_nonneg h, norm_nonneg (v + h), sq_nonneg (‖v + h‖ - ‖h‖)]
        nlinarith
      rw [abs_le]; constructor <;> linarith
    · refine ae_of_all _ fun v => ?_
      have hc : Continuous fun h : Plane => |GW C b (v + h) - GW C b v| := by unfold GW; fun_prop
      simpa using hc.tendsto 0
  rw [integral_zero] at ht
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (gt_mem_nhds hη))
  exact ⟨δ / 2, by positivity, fun u hu => (h (by rw [dist_zero_right]; linarith)).le⟩

set_option maxHeartbeats 1000000 in
lemma TT_bdd (r : ℝ) (hr : 0 < r) : ∀ᵐ u ∂(TT r), ‖u‖ ≤ 2 + 2 * r := by
  unfold TT
  rw [ae_map_iff coords.symm.measurable.aemeasurable (measurableSet_le measurable_norm measurable_const)]
  unfold seg
  rw [Measure.prod_restrict]
  refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr (ae_of_all _ fun z hz => ?_)
  rw [symm_pt]
  have h1 : |z.1| ≤ 2 := abs_le.mpr ⟨hz.1.1.le, hz.1.2⟩
  have h2 : |z.2| ≤ 2 * r := abs_le.mpr ⟨hz.2.1.le, hz.2.2⟩
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [pt, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_abs z.1, sq_abs z.2, abs_nonneg z.1, abs_nonneg z.2]

noncomputable def mean (r : ℝ) (w : Plane → Plane → ℝ) : ℝ := (16 * r)⁻¹ * ∫ x, (∫ v, w x v) ∂(TT r)
noncomputable def fluc (r : ℝ) (w : Plane → Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  (∫ v, w (x - t • v) v) - mean r w

structure Adm (r C b : ℝ) (w : Plane → Plane → ℝ) : Prop where
  meas : Measurable fun p : Plane × Plane => w p.1 p.2
  bd : ∀ x v, |w x v| ≤ GW C b v
  per : ∀ v, Per r fun x => w x v

set_option maxHeartbeats 1000000 in
lemma fluc_meas {r C b : ℝ} {w : Plane → Plane → ℝ} (h : Adm r C b w) :
    Measurable fun p : ℝ × Plane => fluc r w p.1 p.2 := by
  have : Measurable fun q : (ℝ × Plane) × Plane => w (q.1.2 - q.1.1 • q.2) q.2 :=
    h.meas.comp ((measurable_fst.snd.sub (measurable_fst.fst.smul measurable_snd)).prodMk measurable_snd)
  exact (this.stronglyMeasurable.integral_prod_right').measurable.sub_const _

set_option maxHeartbeats 1000000 in
lemma inner_bd {r C b : ℝ} (hb : 0 < b) {w : Plane → Plane → ℝ} (h : Adm r C b w) (f : Plane → Plane) :
    |∫ v, w (f v) v| ≤ ∫ v, GW C b v := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (GW_int C hb) (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (h.bd _ v))

set_option maxHeartbeats 1000000 in
lemma mean_bd {r C b : ℝ} (hr : 0 < r) (hb : 0 < b) {w : Plane → Plane → ℝ} (h : Adm r C b w) :
    |mean r w| ≤ ∫ v, GW C b v := by
  haveI := TT_fin r
  have h1 := norm_integral_le_of_norm_le_const (μ := TT r) (f := fun x => ∫ v, w x v)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (inner_bd hb h fun _ => x))
  rw [TT_mass hr, Real.norm_eq_abs] at h1
  unfold mean
  rw [abs_mul, abs_of_pos (by positivity : 0 < (16 * r)⁻¹), inv_mul_le_iff₀ (by positivity), mul_comm (16 * r)]
  exact h1

set_option maxHeartbeats 1000000 in
lemma fluc_bd {r C b : ℝ} (hr : 0 < r) (hb : 0 < b) {w : Plane → Plane → ℝ} (h : Adm r C b w) (t : ℝ) (x : Plane) :
    |fluc r w t x| ≤ 2 * ∫ v, GW C b v := by
  unfold fluc
  have h1 := inner_bd hb h fun v => x - t • v
  have h2 := mean_bd hr hb h
  exact (abs_sub _ _).trans (by linarith)

set_option maxHeartbeats 1000000 in
lemma fluc_per {r C b : ℝ} {w : Plane → Plane → ℝ} (h : Adm r C b w) (t : ℝ) : Per r (fluc r w t) := by
  constructor <;> intro x <;> unfold fluc <;> congr 1 <;>
    refine integral_congr_ae (ae_of_all _ fun v => ?_) <;> dsimp only
  · rw [add_sub_right_comm]; exact (h.per v).1 _
  · rw [add_sub_right_comm]; exact (h.per v).2 _

set_option maxHeartbeats 1000000 in
lemma per_shift {r : ℝ} {f : Plane → ℝ} (h : Per r f) (y : Plane) : Per r fun x => f (x + y) :=
  ⟨fun x => by dsimp only; rw [add_right_comm]; exact h.1 _, fun x => by dsimp only; rw [add_right_comm]; exact h.2 _⟩

set_option maxHeartbeats 1000000 in
lemma per_mul {r : ℝ} {f g : Plane → ℝ} (h : Per r f) (h' : Per r g) : Per r fun x => f x * g x :=
  ⟨fun x => by dsimp only; rw [h.1, h'.1], fun x => by dsimp only; rw [h.2, h'.2]⟩

set_option maxHeartbeats 1000000 in
lemma fluc_zero {r C b : ℝ} (hr : 0 < r) (hb : 0 < b) {w : Plane → Plane → ℝ} (h : Adm r C b w) (t : ℝ) :
    ∫ x, fluc r w t x ∂(TT r) = 0 := by
  haveI := TT_fin r
  have hf := flight hr (GW_int C hb) h.meas h.bd h.per (-t)
  simp only [neg_smul, ← sub_eq_add_neg] at hf
  have hm : Measurable fun p : Plane × Plane => w (p.1 - t • p.2) p.2 :=
    h.meas.comp ((measurable_fst.sub (measurable_snd.const_smul t)).prodMk measurable_snd)
  have hi := (prod_dom (r := r) (Φ := fun x v => w (x - t • v) v) (GW_int C hb) hm fun x v => h.bd _ v).integral_prod_left
  unfold fluc
  rw [integral_sub hi (integrable_const _), hf, integral_const, TT_mass hr, smul_eq_mul]
  unfold mean
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, sub_self]

set_option maxHeartbeats 1000000 in
/-- Energy identity by free flight. -/
lemma fluc_sq {r C b : ℝ} (hr : 0 < r) (hb : 0 < b) {w : Plane → Plane → ℝ} (h : Adm r C b w) (t : ℝ) :
    ∫ x, fluc r w t x ^ 2 ∂(TT r) = ∫ x, (∫ v, fluc r w t (x + t • v) * w x v) ∂(TT r) := by
  haveI := TT_fin r
  have hfm : Measurable (fluc r w t) := (fluc_meas h).comp (measurable_const.prodMk measurable_id)
  have hm : Measurable fun p : Plane × Plane => w (p.1 - t • p.2) p.2 :=
    h.meas.comp ((measurable_fst.sub (measurable_snd.const_smul t)).prodMk measurable_snd)
  have hf := flight hr ((GW_int C hb).const_mul (2 * ∫ v, GW C b v))
    (Φ := fun x v => fluc r w t x * w (x - t • v) v) ((hfm.comp measurable_fst).mul hm)
    (fun x v => by
      rw [abs_mul]
      exact mul_le_mul (fluc_bd hr hb h t x) (h.bd _ v) (abs_nonneg _) ((abs_nonneg _).trans (fluc_bd hr hb h t x)))
    (fun v => per_mul (fluc_per h t) (by
      simpa only [sub_eq_add_neg] using per_shift (h.per v) (-(t • v)))) t
  simp only [add_sub_cancel_right] at hf
  rw [hf]
  simp_rw [integral_const_mul]
  have hb1 (x : Plane) : ‖fluc r w t x‖ ≤ 2 * ∫ v, GW C b v := (Real.norm_eq_abs _).trans_le (fluc_bd hr hb h t x)
  have hi : Integrable (fluc r w t) (TT r) :=
    (integrable_const _).mono' hfm.aestronglyMeasurable (ae_of_all _ hb1)
  have hi2 : Integrable (fun x => fluc r w t x ^ 2) (TT r) := by
    simp_rw [sq]; exact hi.mul_bdd hfm.aestronglyMeasurable (ae_of_all _ hb1)
  have he (x : Plane) : fluc r w t x * (∫ v, w (x - t • v) v) = fluc r w t x ^ 2 + mean r w * fluc r w t x := by
    have : (∫ v, w (x - t • v) v) = fluc r w t x + mean r w := by unfold fluc; ring
    rw [this]; ring
  simp_rw [he]
  rw [integral_add hi2 (hi.const_mul _), integral_const_mul, fluc_zero hr hb h, mul_zero, add_zero]

set_option maxHeartbeats 1000000 in
lemma corr {r C b η δ : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hb : 0 < b) (hδ : 0 < δ)
    (hη : ∀ h : Plane, ‖h‖ ≤ δ → (∫ v, |GW C b (v + h) - GW C b v|) ≤ η)
    {w : Plane → Plane → ℝ} (h : Adm r C b w) (s t : ℝ) :
    |∫ x, (∫ v, GW C b v * (fluc r w t (x + t • v) * fluc r w s (x + s • v))) ∂(TT r)| ≤
      16 * r * (2 * ∫ v, GW C b v) ^ 2 * (η + if |s - t| < (2 + 2 * r) / δ then ∫ v, GW C b v else 0) := by
  haveI := TT_fin r
  set Q := ∫ v, GW C b v
  have hGp (v : Plane) : 0 ≤ GW C b v := by unfold GW; positivity
  have hQ : 0 ≤ Q := integral_nonneg hGp
  have hη0 : 0 ≤ η := (integral_nonneg fun _ => abs_nonneg _).trans (hη 0 (by simpa using hδ.le))
  have hfm (t : ℝ) : Measurable (fluc r w t) := (fluc_meas h).comp (measurable_const.prodMk measurable_id)
  have hB := fluc_bd hr hb h
  have hf := flight hr ((GW_int C hb).mul_const ((2 * Q) * (2 * Q)))
    (Φ := fun x v => GW C b v * (fluc r w t x * fluc r w s (x + (s - t) • v)))
    (((GW_meas C b).comp measurable_snd).mul (((hfm t).comp measurable_fst).mul
      ((hfm s).comp (measurable_fst.add (measurable_snd.const_smul (s - t))))))
    (fun x v => by
      rw [abs_mul, abs_mul, abs_of_nonneg (hGp v)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hB t x) (hB s _) (abs_nonneg _) (by positivity)) (hGp v))
    (fun v => per_mul (f := fun _ => GW C b v) ⟨fun _ => rfl, fun _ => rfl⟩
      (per_mul (fluc_per h t) (per_shift (fluc_per h s) _))) t
  have e1 (x v : Plane) : x + t • v + (s - t) • v = x + s • v := by rw [sub_smul]; abel
  simp only [e1] at hf
  rw [hf]
  have hin (x : Plane) : ‖∫ v, GW C b v * (fluc r w t x * fluc r w s (x + (s - t) • v))‖ ≤
      (2 * Q) ^ 2 * (η + if |s - t| < (2 + 2 * r) / δ then Q else 0) := by
    have : (∫ v, GW C b v * (fluc r w t x * fluc r w s (x + (s - t) • v))) =
        fluc r w t x * ∫ v, GW C b v * fluc r w s (x + (s - t) • v) := by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun v => by dsimp only; ring)
    rw [this, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, sq, mul_assoc (2 * Q)]
    refine mul_le_mul (hB t x) ?_ (abs_nonneg _) (by positivity)
    split_ifs with hs
    · have h1 : ‖∫ v, GW C b v * fluc r w s (x + (s - t) • v)‖ ≤ ∫ v, GW C b v * (2 * Q) := by
        refine norm_integral_le_of_norm_le ((GW_int C hb).mul_const _) (ae_of_all _ fun v => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hGp v)]
        exact mul_le_mul_of_nonneg_left (hB s _) (hGp v)
      rw [integral_mul_const, Real.norm_eq_abs] at h1
      nlinarith [mul_nonneg hQ hη0]
    · rw [add_zero]
      have hD : 0 < (2 + 2 * r) / δ := by positivity
      have hst : 0 < |s - t| := hD.trans_le (not_lt.mp hs)
      refine avg (GW_int C hb) (GW_meas C b) hr (hfm s) (hB s) (fluc_per h s) (fluc_zero hr hb h s)
        (TT_bdd r hr) (abs_pos.mp hst) (fun u hu => hη _ ?_) x
      rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ hst]
      exact hu.trans ((div_le_iff₀ hδ).mp (not_lt.mp hs))
  have h1 := norm_integral_le_of_norm_le_const (μ := TT r) (ae_of_all _ hin)
  rw [TT_mass hr, Real.norm_eq_abs] at h1
  linarith

set_option maxHeartbeats 1000000 in
lemma close_pairs {M d : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d) (Q : ℝ) (hQ : 0 ≤ Q) :
    (∫ p, (if |p.2 - p.1| < d then Q else 0) ∂((volume.restrict (Ioc 0 M)).prod (volume.restrict (Ioc 0 M)))) ≤
      M * (2 * d * Q) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) M)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hs : MeasurableSet {p : ℝ × ℝ | |p.2 - p.1| < d} :=
    measurableSet_lt (measurable_snd.sub measurable_fst).abs measurable_const
  have hi : Integrable (fun p : ℝ × ℝ => if |p.2 - p.1| < d then Q else 0)
      ((volume.restrict (Ioc 0 M)).prod (volume.restrict (Ioc 0 M))) := by
    refine (integrable_const Q).mono' (Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    split_ifs <;> simp [abs_of_nonneg hQ, hQ]
  rw [integral_prod _ hi]
  have h1 (t : ℝ) : ‖∫ s in Ioc 0 M, (if |s - t| < d then Q else 0)‖ ≤ 2 * d * Q := by
    have h0 : (fun s => if |s - t| < d then Q else 0) = (Ioo (t - d) (t + d)).indicator fun _ => Q := by
      funext s
      simp only [indicator, mem_Ioo, abs_lt]
      congr 1
      exact propext ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    rw [h0, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun s => indicator_nonneg (fun _ _ => hQ) s)]
    have hii : Integrable ((Ioo (t - d) (t + d)).indicator fun _ : ℝ => Q) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))
    refine (setIntegral_le_integral hii (ae_of_all _ fun s => indicator_nonneg (fun _ _ => hQ) s)).trans ?_
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    exact le_of_eq (by ring)
  have h2 := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc (0 : ℝ) M)) (ae_of_all _ h1)
  rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hM, sub_zero, mul_comm (2 * d * Q)] at h2
  exact (le_abs_self _).trans h2

set_option maxHeartbeats 1000000 in
/-- Long time dispersion of the velocity averages. -/
theorem dispersion {r C b : ℝ} (hr : 0 < r) (hC : 0 < C) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ > 0, ∀ M ≥ M₀, ∀ w, Adm r C b w →
      (∫ t in Ioc 0 M, ∫ x, fluc r w t x ^ 2 ∂(TT r)) ≤ ε * M := by
  haveI := TT_fin r
  set Q := ∫ v, GW C b v with hQd
  have hGp (v : Plane) : 0 ≤ GW C b v := by unfold GW; positivity
  have hQ : 0 ≤ Q := integral_nonneg hGp
  let l := ε / (2 * (16 * r * Q + 1))
  have hl : 0 < l := by positivity
  let P := 16 * r * (2 * Q) ^ 2
  have hP : 0 ≤ P := by positivity
  let η := ε * l / (P + 1)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hh⟩ := GW_cont hC.le hb hη
  let d := (2 + 2 * r) / δ
  have hd : 0 < d := by positivity
  refine ⟨2 * d * Q / η + 1, by positivity, fun M hM w h => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hMd : 2 * d * Q ≤ η * M := by
    have : 2 * d * Q / η ≤ M := by linarith
    rwa [div_le_iff₀ hη, mul_comm M] at this
  let σ : Measure ℝ := volume.restrict (Ioc 0 M)
  haveI : IsFiniteMeasure σ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hσ : σ.real univ = M := by
    unfold σ; rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hM0.le, sub_zero]
  let PP : Measure (Plane × Plane) := (TT r).prod volume
  have hB := fluc_bd hr hb h
  let N (p : Plane × Plane) (t : ℝ) := fluc r w t (p.1 + t • p.2)
  have hNm : Measurable fun q : (Plane × Plane) × ℝ => N q.1 q.2 :=
    (fluc_meas h).comp (measurable_snd.prodMk (measurable_fst.fst.add (measurable_snd.smul measurable_fst.snd)))
  have hNb (p : Plane × Plane) (t : ℝ) : ‖N p t‖ ≤ 2 * Q := (Real.norm_eq_abs _).trans_le (hB _ _)
  let I (p : Plane × Plane) := ∫ t, N p t ∂σ
  have hIm : Measurable I := (hNm.stronglyMeasurable.integral_prod_right').measurable
  have hIb (p : Plane × Plane) : ‖I p‖ ≤ 2 * Q * M := by
    have := norm_integral_le_of_norm_le_const (μ := σ) (ae_of_all _ (hNb p)); rwa [hσ] at this
  have hG2 : Integrable (fun p : Plane × Plane => GW C b p.2) PP := (GW_int C hb).comp_snd (TT r)
  have hG2m : Measurable fun p : Plane × Plane => GW C b p.2 := (GW_meas C b).comp measurable_snd
  have i1 : Integrable (fun q : ℝ × (Plane × Plane) => N q.2 q.1 * w q.2.1 q.2.2) (σ.prod PP) := by
    refine ((hG2.const_mul (2 * Q)).comp_snd σ).mono' ((hNm.comp measurable_swap).mul
      (h.meas.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [norm_mul]
    exact mul_le_mul (hNb _ _) (h.bd _ _) (norm_nonneg _) (by positivity)
  have s1 : (∫ t, ∫ x, fluc r w t x ^ 2 ∂(TT r) ∂σ) = ∫ p, I p * w p.1 p.2 ∂PP := by
    have e (t : ℝ) : (∫ x, fluc r w t x ^ 2 ∂(TT r)) = ∫ p, N p t * w p.1 p.2 ∂PP := by
      rw [fluc_sq hr hb h]
      refine (integral_prod (fun p : Plane × Plane => N p t * w p.1 p.2) ?_).symm
      refine (hG2.const_mul (2 * Q)).mono' ((hNm.comp (measurable_id.prodMk measurable_const)).mul
        h.meas).aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [norm_mul]
      exact mul_le_mul (hNb _ _) (h.bd _ _) (norm_nonneg _) (by positivity)
    simp_rw [e]
    rw [integral_integral_swap i1]
    simp_rw [integral_mul_const]; rfl
  have i2 : Integrable (fun p => GW C b p.2 * I p ^ 2) PP := by
    refine (hG2.mul_const ((2 * Q * M) ^ 2)).mono' (hG2m.mul (hIm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (hGp _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hIb p) 2) (hGp _)
  have hGQ : (∫ p, GW C b p.2 ∂PP) = 16 * r * Q := by
    unfold PP
    rw [integral_prod _ hG2]; dsimp only; rw [integral_const, TT_mass hr, smul_eq_mul]
  have s2 : (∫ p, I p * w p.1 p.2 ∂PP) ≤ l * M * (16 * r * Q) + (4 * (l * M))⁻¹ * ∫ p, GW C b p.2 * I p ^ 2 ∂PP := by
    rw [← hGQ, ← integral_const_mul, ← integral_const_mul, ← integral_add (hG2.const_mul _) (i2.const_mul _)]
    refine integral_mono ?_ ((hG2.const_mul _).add (i2.const_mul _)) ?_
    · refine (hG2.const_mul (2 * Q * M)).mono' (hIm.mul h.meas).aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [norm_mul]
      exact mul_le_mul (hIb _) (h.bd _ _) (norm_nonneg _) (by positivity)
    · intro p
      have hlM : 0 < l * M := by positivity
      have h1 : |I p| ≤ l * M + (4 * (l * M))⁻¹ * I p ^ 2 := by
        have : 0 ≤ (4 * (l * M))⁻¹ * (|I p| - 2 * (l * M)) ^ 2 := by positivity
        have e : (4 * (l * M))⁻¹ * (|I p| - 2 * (l * M)) ^ 2 =
            (4 * (l * M))⁻¹ * |I p| ^ 2 - |I p| + l * M := by field_simp; ring
        rw [e, sq_abs] at this; linarith
      calc I p * w p.1 p.2 ≤ |I p| * GW C b p.2 := (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bd _ _) (abs_nonneg _))
        _ ≤ (l * M + (4 * (l * M))⁻¹ * I p ^ 2) * GW C b p.2 := mul_le_mul_of_nonneg_right h1 (hGp _)
        _ = _ := by simp only [Pi.add_apply]; ring
  have i3 : Integrable (fun q : (Plane × Plane) × (ℝ × ℝ) => GW C b q.1.2 * (N q.1 q.2.1 * N q.1 q.2.2))
      (PP.prod (σ.prod σ)) := by
    refine ((hG2.mul_const ((2 * Q) * (2 * Q))).comp_fst (σ.prod σ)).mono' ((hG2m.comp measurable_fst).mul
      ((hNm.comp (measurable_fst.prodMk measurable_snd.fst)).mul
        (hNm.comp (measurable_fst.prodMk measurable_snd.snd)))).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hGp _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hNb _ _) (hNb _ _) (norm_nonneg _) (by positivity)) (hGp _)
  have s3 : (∫ p, GW C b p.2 * I p ^ 2 ∂PP) ≤ P * (2 * η * M ^ 2) := by
    have e (p : Plane × Plane) : GW C b p.2 * I p ^ 2 =
        ∫ q, GW C b p.2 * (N p q.1 * N p q.2) ∂(σ.prod σ) := by
      rw [integral_const_mul, integral_prod_mul (fun t => N p t) (fun t => N p t), sq]
    simp_rw [e]
    rw [integral_integral_swap i3]
    have hs : MeasurableSet {p : ℝ × ℝ | |p.2 - p.1| < d} :=
      measurableSet_lt (measurable_snd.sub measurable_fst).abs measurable_const
    have i4 : Integrable (fun q : ℝ × ℝ => if |q.2 - q.1| < d then Q else 0) (σ.prod σ) := by
      refine (integrable_const Q).mono' (Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      split_ifs <;> simp [abs_of_nonneg hQ, hQ]
    calc _ ≤ ∫ q, P * (η + if |q.2 - q.1| < d then Q else 0) ∂(σ.prod σ) := by
          refine integral_mono i3.integral_prod_right (((integrable_const η).add i4).const_mul P) fun q => ?_
          refine (le_abs_self _).trans ?_
          have hc := corr hr hC.le hb hδ hh h q.2 q.1
          have : (∫ p, GW C b p.2 * (N p q.1 * N p q.2) ∂PP) =
              ∫ x, (∫ v, GW C b v * (fluc r w q.1 (x + q.1 • v) * fluc r w q.2 (x + q.2 • v))) ∂(TT r) := by
            refine integral_prod (fun p : Plane × Plane => GW C b p.2 * (N p q.1 * N p q.2)) ?_
            refine (hG2.mul_const ((2 * Q) * (2 * Q))).mono' (hG2m.mul
              ((hNm.comp (measurable_id.prodMk measurable_const)).mul
                (hNm.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable (ae_of_all _ fun p => ?_)
            rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hGp _)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hNb _ _) (hNb _ _) (norm_nonneg _) (by positivity)) (hGp _)
          rw [this]; exact hc
      _ = P * (M ^ 2 * η + ∫ q, (if |q.2 - q.1| < d then Q else 0) ∂(σ.prod σ)) := by
          rw [integral_const_mul, integral_add (integrable_const η) i4, integral_const, smul_eq_mul,
            measureReal_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, hσ, sq]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hP
          have := close_pairs hM0.le hd.le Q hQ
          nlinarith [mul_le_mul_of_nonneg_left hMd hM0.le]
  change (∫ t, ∫ x, fluc r w t x ^ 2 ∂(TT r) ∂σ) ≤ _
  rw [s1]
  refine s2.trans ?_
  have hlM : 0 < l * M := by positivity
  have t1 : l * M * (16 * r * Q) ≤ ε / 2 * M := by
    have : l * (16 * r * Q) ≤ ε / 2 := by
      unfold l
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith
  have t2 : (4 * (l * M))⁻¹ * (P * (2 * η * M ^ 2)) ≤ ε / 2 * M := by
    rw [inv_mul_le_iff₀ (by positivity)]
    have : P * η ≤ ε * l := by
      unfold η
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hε hl]
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg M)]
  have := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ (4 * (l * M))⁻¹)
  linarith

end OMA.Disp

end PartV5

section PartV6

namespace OMA.Vel
open Set MeasureTheory Filter
open scoped InnerProductSpace Topology

open OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2 (S S_fst S_snd S_inner S_S S_shift S_energy S_continuous e e_self e_shift B B_nonneg B_continuous γ γ_integrable K Prof pair_bound ν dom_integrable dIntegrand dissipation dIntegrand_nonneg dIntegrand_bound dIntegrand_slice_measurable dissipation_nonneg angular_period)

noncomputable def bb (q : (Plane × Plane) × ℝ) : ℝ := ⟪q.1.1 - q.1.2, e q.2⟫_ℝ

set_option maxHeartbeats 1000000 in
lemma e_cont : Continuous e := OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.e_continuous

set_option maxHeartbeats 1000000 in
lemma bb_cont : Continuous bb := by
  unfold bb
  exact ((continuous_fst.fst.sub continuous_fst.snd)).inner (e_cont.comp continuous_snd)

set_option maxHeartbeats 1000000 in
lemma bb_split (p : Plane × Plane) (θ : ℝ) : |bb (p, θ)| = B θ p + B (θ + Real.pi) p := by
  unfold bb B
  simp only [e_shift, inner_neg_right]
  rcases le_total 0 ⟪p.1 - p.2, e θ⟫_ℝ with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]

set_option maxHeartbeats 1000000 in
lemma nu_sf : SFinite ν := by unfold ν; infer_instance

noncomputable def dd (f : Plane → ℝ) (q : (Plane × Plane) × ℝ) : ℝ :=
  (Real.sqrt (f (S q.2 q.1).1 * f (S q.2 q.1).2) - Real.sqrt (f q.1.1 * f q.1.2)) ^ 2

set_option maxHeartbeats 1000000 in
lemma dis_abs {A β : ℝ} (hβ : 0 < β) {f : Plane → ℝ} (hf : Prof A β f) :
    Integrable (fun q => |bb q| * dd f q) ν ∧ (∫ q, |bb q| * dd f q ∂ν) = 2 * dissipation f := by
  have hd := dom_integrable hβ (2 * K A β)
  have hm := dIntegrand_slice_measurable hf.1
  have hs : Measurable fun q : (Plane × Plane) × ℝ => (q.1, q.2 + Real.pi) :=
    measurable_fst.prodMk (measurable_snd.add_const _)
  have i1 : Integrable (dIntegrand f) ν := hd.mono' hm.aestronglyMeasurable (ae_of_all _ fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (dIntegrand_nonneg f q)]; exact dIntegrand_bound hβ hf q)
  have i2 : Integrable (fun q : (Plane × Plane) × ℝ => dIntegrand f (q.1, q.2 + Real.pi)) ν :=
    hd.mono' (hm.comp hs).aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dIntegrand_nonneg f _)]; exact dIntegrand_bound hβ hf (q.1, q.2 + Real.pi))
  have hper (p : Plane × Plane) : Function.Periodic (fun θ => dIntegrand f (p, θ)) (2 * Real.pi) := fun θ => by
    have h1 : e (θ + 2 * Real.pi) = e θ := by
      rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, e_shift, e_shift, neg_neg]
    have h2 : S (θ + 2 * Real.pi) p = S θ p := by
      rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, S_shift, S_shift]
    simp only [dIntegrand, B, h1, h2]
  have he : (fun q => |bb q| * dd f q) = fun q => dIntegrand f q + dIntegrand f (q.1, q.2 + Real.pi) := by
    funext q
    obtain ⟨p, θ⟩ := q
    simp only [bb_split, dIntegrand, dd, S_shift]; ring
  have h2 : (∫ q : (Plane × Plane) × ℝ, dIntegrand f (q.1, q.2 + Real.pi) ∂ν) = dissipation f := by
    unfold dissipation
    unfold ν at i1 i2 ⊢
    rw [integral_prod _ i2, integral_prod _ i1]
    exact integral_congr_ae (ae_of_all _ fun p => angular_period (hper p))
  rw [he]
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2, h2]; unfold dissipation; ring

set_option maxHeartbeats 1000000 in
lemma bb_ne : ∀ᵐ q ∂ν, bb q ≠ 0 := by
  haveI : (volume : Measure (Plane × Plane)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hs : MeasurableSet {q | bb q = 0} := bb_cont.measurable (measurableSet_singleton 0)
  rw [ae_iff]
  simp only [not_not]
  unfold ν
  rw [Measure.prod_apply_symm hs]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun θ => ?_)
  let l : Plane × Plane →ₗ[ℝ] ℝ :=
    (innerₛₗ ℝ (e θ)).comp (LinearMap.fst ℝ Plane Plane - LinearMap.snd ℝ Plane Plane)
  have hl : (fun p : Plane × Plane => (p, θ)) ⁻¹' {q | bb q = 0} = (LinearMap.ker l : Set (Plane × Plane)) := by
    ext p
    simp only [mem_preimage, mem_setOf_eq, SetLike.mem_coe, LinearMap.mem_ker, bb, l]
    rw [real_inner_comm]; rfl
  change volume ((fun p : Plane × Plane => (p, θ)) ⁻¹' {q | bb q = 0}) = 0
  rw [hl]
  refine Measure.addHaar_submodule _ _ fun htop => ?_
  have h0 : ((e θ, 0) : Plane × Plane) ∈ LinearMap.ker l := htop ▸ Submodule.mem_top
  have h1 : l (e θ, 0) = 1 := by
    have : l (e θ, 0) = ⟪e θ, e θ - 0⟫_ℝ := rfl
    rw [this, sub_zero, e_self]
  rw [LinearMap.mem_ker, h1] at h0
  exact one_ne_zero h0

noncomputable def Lam (β : ℝ) (q : (Plane × Plane) × ℝ) : ℝ := γ β q.1.1 * γ β q.1.2

set_option maxHeartbeats 1000000 in
lemma Lam_pos (β : ℝ) (q : (Plane × Plane) × ℝ) : 0 < Lam β q := by unfold Lam γ; positivity

set_option maxHeartbeats 1000000 in
lemma Lam_int {β : ℝ} (hβ : 0 < β) : Integrable (Lam β) ν := by
  have h := dom_integrable hβ 1
  simp only [one_mul] at h
  exact h

set_option maxHeartbeats 1000000 in
lemma reg_small {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∃ h > 0, Integrable (fun q => h / (h + |bb q|) * Lam β q) ν ∧ (∫ q, h / (h + |bb q|) * Lam β q ∂ν) ≤ ε := by
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hu (n : ℕ) : 0 < u n := by unfold u; positivity
  have hm (n : ℕ) : Measurable fun q => u n / (u n + |bb q|) * Lam β q :=
    (measurable_const.div (bb_cont.measurable.abs.const_add _)).mul
      (by unfold Lam γ; fun_prop)
  have hb (n : ℕ) (q : (Plane × Plane) × ℝ) : ‖u n / (u n + |bb q|) * Lam β q‖ ≤ Lam β q := by
    have h0 := hu n
    have h1 : u n / (u n + |bb q|) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [abs_nonneg (bb q)])
    have h2 : 0 ≤ u n / (u n + |bb q|) := by positivity
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2, abs_of_pos (Lam_pos β q)]
    exact mul_le_of_le_one_left (Lam_pos β q).le h1
  have ht : Tendsto (fun n => ∫ q, u n / (u n + |bb q|) * Lam β q ∂ν) atTop (𝓝 (∫ _q, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (Lam β) (fun n => (hm n).aestronglyMeasurable)
      (Lam_int hβ) (fun n => ae_of_all _ (hb n)) ?_
    filter_upwards [bb_ne] with q hq
    have h0 : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n => u n / (u n + |bb q|) * Lam β q) atTop (𝓝 (0 / (0 + |bb q|) * Lam β q)) :=
      (h0.div (h0.add_const _) (by simpa using hq)).mul_const _
    simpa using h1
  rw [integral_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨u n, hu n, (Lam_int hβ).mono' (hm n).aestronglyMeasurable (ae_of_all _ (hb n)), hn.le⟩

set_option maxHeartbeats 1000000 in
lemma prof_env {A β : ℝ} {f : Plane → ℝ} (hf : Prof A β f) : Env A β f :=
  ⟨hf.1, fun v => by rw [abs_of_nonneg (hf.2 v).1]; exact (hf.2 v).2⟩

set_option maxHeartbeats 1000000 in
lemma prof_pair {A β : ℝ} (hβ : 0 < β) {f : Plane → ℝ} (hf : Prof A β f) (q : (Plane × Plane) × ℝ)
    {z : Plane × Plane} (hz : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = ‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2) :
    f z.1 * f z.2 ≤ A ^ 2 * Lam β q := by
  have hA := env_A (prof_env hf)
  calc f z.1 * f z.2 ≤ (A * Real.exp (-β * ‖z.1‖ ^ 2)) * (A * Real.exp (-β * ‖z.2‖ ^ 2)) :=
        mul_le_mul (hf.2 _).2 (hf.2 _).2 (hf.2 _).1 (by positivity)
    _ = A ^ 2 * Real.exp (-β * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := by
        rw [mul_add, Real.exp_add]; ring
    _ ≤ _ := by
        unfold Lam γ
        rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg A)
        rw [hz]
        nlinarith [mul_nonneg hβ.le (add_nonneg (sq_nonneg ‖q.1.1‖) (sq_nonneg ‖q.1.2‖))]

set_option maxHeartbeats 1000000 in
/-- Pair defects are controlled by the dissipation. -/
theorem qd_dis {A β : ℝ} (hβ : 0 < β) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C ≥ (0 : ℝ), ∀ f, Prof A β f →
      (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), qd f θ) ≤ κ + C * dissipation f := by
  obtain ⟨h, hh, hi, hs⟩ := reg_small hβ (show 0 < κ / 2 / (A ^ 2 + 1) by positivity)
  let Z := ∫ q, Lam β q ∂ν
  have hZ : 0 ≤ Z := integral_nonneg fun q => (Lam_pos β q).le
  have hK : 0 ≤ K A β := by unfold K; positivity
  let l := κ / 2 / (8 * K A β / h * Z + 1)
  have hl : 0 < l := by positivity
  refine ⟨1 / (2 * l * h), by positivity, fun f hf => ?_⟩
  haveI := nu_sf
  obtain ⟨iD, eD⟩ := dis_abs hβ hf
  let P (q : (Plane × Plane) × ℝ) := f q.1.1 * f q.1.2
  let P' (q : (Plane × Plane) × ℝ) := f (S q.2 q.1).1 * f (S q.2 q.1).2
  have hP (q) : 0 ≤ P q := mul_nonneg (hf.2 _).1 (hf.2 _).1
  have hP' (q) : 0 ≤ P' q := mul_nonneg (hf.2 _).1 (hf.2 _).1
  have hmP : Measurable P := (hf.1.comp measurable_fst.fst).mul (hf.1.comp measurable_fst.snd)
  have hmP' : Measurable P' :=
    (hf.1.comp S_continuous.measurable.fst).mul (hf.1.comp S_continuous.measurable.snd)
  have b1 (q) : P q ≤ A ^ 2 * Lam β q := prof_pair hβ hf q rfl
  have b2 (q) : P' q ≤ A ^ 2 * Lam β q := prof_pair hβ hf q (S_energy q.2 q.1)
  have bx (q) : |P' q - P q| ≤ A ^ 2 * Lam β q := by
    rw [abs_le]; constructor <;> linarith [hP q, hP' q, b1 q, b2 q]
  have ix : Integrable (fun q => |P' q - P q|) ν :=
    ((Lam_int hβ).const_mul (A ^ 2)).mono' (hmP'.sub hmP).abs.aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs, abs_abs]; exact bx q)
  have e1 : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), qd f θ) = ∫ q, |P' q - P q| ∂ν := by
    unfold ν at ix ⊢
    rw [integral_prod_symm _ ix]; rfl
  have bB (q) : |bb q| * (P q + P' q) ≤ 4 * K A β * Lam β q := by
    obtain ⟨p, θ⟩ := q
    rw [bb_split]
    have t1 := (pair_bound hβ hf θ p p rfl).2
    have t2 := (pair_bound hβ hf (θ + Real.pi) p p rfl).2
    have t3 := (pair_bound hβ hf θ p (S θ p) (S_energy θ p)).2
    have t4 := (pair_bound hβ hf (θ + Real.pi) p (S θ p) (S_energy θ p)).2
    dsimp only [P, P', Lam]
    nlinarith
  have hpt (q) : |P' q - P q| ≤ A ^ 2 * (h / (h + |bb q|) * Lam β q) +
      (8 * K A β / h * l) * Lam β q + 1 / (4 * l * h) * (|bb q| * dd f q) := by
    set x := |P' q - P q|
    set b := |bb q|
    have hb : 0 ≤ b := abs_nonneg _
    have hx : 0 ≤ x := abs_nonneg _
    have hhb : 0 < h + b := by positivity
    have s1 : x = h / (h + b) * x + b / (h + b) * x := by field_simp
    have s2 : h / (h + b) * x ≤ A ^ 2 * (h / (h + b) * Lam β q) := by
      calc _ ≤ h / (h + b) * (A ^ 2 * Lam β q) := mul_le_mul_of_nonneg_left (bx q) (by positivity)
        _ = _ := by ring
    have s3 : x ≤ 1 / (4 * l) * dd f q + 2 * l * (P q + P' q) := by
      have r1 := Real.sq_sqrt (hP q)
      have r2 := Real.sq_sqrt (hP' q)
      have n1 := Real.sqrt_nonneg (P q)
      have n2 := Real.sqrt_nonneg (P' q)
      have hxe : x = |√(P' q) - √(P q)| * (√(P' q) + √(P q)) := by
        rw [← abs_of_nonneg (add_nonneg n2 n1), ← abs_mul]
        change |P' q - P q| = _
        congr 1; nlinarith
      have hde : dd f q = |√(P' q) - √(P q)| ^ 2 := by rw [sq_abs]; rfl
      rw [hde, hxe]
      set y := |√(P' q) - √(P q)|
      set z := √(P' q) + √(P q)
      have hz : z ^ 2 ≤ 2 * (P q + P' q) := by
        unfold z; nlinarith [sq_nonneg (√(P' q) - √(P q))]
      have hq : 0 ≤ 1 / (4 * l) * (y - 2 * l * z) ^ 2 := by positivity
      have he : 1 / (4 * l) * (y - 2 * l * z) ^ 2 = 1 / (4 * l) * y ^ 2 - y * z + l * z ^ 2 := by
        field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hz hl.le]
    have s4 : b / (h + b) * x ≤ b / h * x :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hb hh (by linarith)) hx
    have s5 : b / h * x ≤ 8 * K A β / h * l * Lam β q + 1 / (4 * l * h) * (b * dd f q) := by
      calc b / h * x ≤ b / h * (1 / (4 * l) * dd f q + 2 * l * (P q + P' q)) :=
            mul_le_mul_of_nonneg_left s3 (by positivity)
        _ = 1 / (4 * l * h) * (b * dd f q) + 2 * l / h * (b * (P q + P' q)) := by field_simp
        _ ≤ 1 / (4 * l * h) * (b * dd f q) + 2 * l / h * (4 * K A β * Lam β q) := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (bB q) (by positivity))
        _ = _ := by ring
    linarith
  rw [e1]
  have j1 := hi.const_mul (A ^ 2)
  have j2 := (Lam_int hβ).const_mul (8 * K A β / h * l)
  have j3 := iD.const_mul (1 / (4 * l * h))
  have hI := integral_mono ix ((j1.add j2).add j3) hpt
  have hE : (∫ q, (A ^ 2 * (h / (h + |bb q|) * Lam β q) +
      (8 * K A β / h * l) * Lam β q + 1 / (4 * l * h) * (|bb q| * dd f q)) ∂ν) =
      A ^ 2 * (∫ q, h / (h + |bb q|) * Lam β q ∂ν) + 8 * K A β / h * l * Z + 1 / (4 * l * h) * (2 * dissipation f) := by
    have j12 : Integrable (fun q => A ^ 2 * (h / (h + |bb q|) * Lam β q) + (8 * K A β / h * l) * Lam β q) ν := j1.add j2
    rw [integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, eD]
  have hI' := hI.trans_eq hE
  have u1 : A ^ 2 * (∫ q, h / (h + |bb q|) * Lam β q ∂ν) ≤ κ / 2 := by
    refine (mul_le_mul_of_nonneg_left hs (sq_nonneg A)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg A]
  have u2 : 8 * K A β / h * l * Z ≤ κ / 2 := by
    have : 8 * K A β / h * l * Z = (8 * K A β / h * Z) * (κ / 2) / (8 * K A β / h * Z + 1) := by
      unfold l; ring
    have h0 : 0 ≤ 8 * K A β / h * Z := by positivity
    rw [this, div_le_iff₀ (by positivity)]; nlinarith
  have u3 : 1 / (4 * l * h) * (2 * dissipation f) = 1 / (2 * l * h) * dissipation f := by
    field_simp; ring
  linarith

noncomputable def Gs (v : Plane) : ℝ := (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * ‖v‖ ^ 2)

set_option maxHeartbeats 1000000 in
lemma Gs_pos (v : Plane) : 0 < Gs v := by unfold Gs; positivity
set_option maxHeartbeats 1000000 in
lemma Gs_meas : Measurable Gs := by unfold Gs; fun_prop
set_option maxHeartbeats 1000000 in
lemma Gs_env : Env (2 * Real.pi)⁻¹ (1 / 2) Gs := ⟨Gs_meas, fun v => (abs_of_pos (Gs_pos v)).le⟩
set_option maxHeartbeats 1000000 in
lemma Gs_int : Integrable Gs := env_integrable (by norm_num) Gs_env

set_option maxHeartbeats 1000000 in
lemma Gs_mass : ∫ v, Gs v = 1 := by
  unfold Gs
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) (by norm_num : (0 : ℝ) < 1 / 2)]
  simp
  field_simp

set_option maxHeartbeats 1000000 in
lemma Gs_inv (θ : ℝ) (p : Plane × Plane) : Gs (S θ p).1 * Gs (S θ p).2 = Gs p.1 * Gs p.2 := by
  have h := S_energy θ p
  unfold Gs
  have (x y : ℝ) : (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * x) * ((2 * Real.pi)⁻¹ * Real.exp (-(1 / 2) * y)) =
      (2 * Real.pi)⁻¹ ^ 2 * Real.exp (-(1 / 2) * (x + y)) := by rw [mul_add, Real.exp_add]; ring
  rw [this, this, h]

set_option maxHeartbeats 1000000 in
lemma Gs_odd (i : Fin 2) : ∫ v : Plane, v i * Gs v = 0 := by
  have h := integral_neg_eq_self (fun v : Plane => v i * Gs v) volume
  have h2 : (fun v : Plane => (-v) i * Gs (-v)) = fun v => -(v i * Gs v) := by
    funext v; simp [Gs]
  rw [h2, integral_neg] at h; linarith

noncomputable def E2 : ℝ := ∫ v : Plane, ‖v‖ ^ 2 * Gs v
set_option maxHeartbeats 1000000 in
lemma E2_nonneg : 0 ≤ E2 := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (Gs_pos v).le

set_option maxHeartbeats 1000000 in
lemma env_sq_int {A β : ℝ} (hβ : 0 < β) {u : Plane → ℝ} (hu : Env A β u) :
    Integrable fun v : Plane => ‖v‖ ^ 2 * u v := by
  have hA := env_A hu
  have h : Env (A * (2 / β)) (β / 2) fun v => ‖v‖ ^ 2 * u v := by
    refine ⟨(measurable_norm.pow_const 2).mul hu.1, fun v => ?_⟩
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖v‖ ^ 2 ≤ 2 / β * Real.exp (β / 2 * ‖v‖ ^ 2) := by
      have := Real.add_one_le_exp (β / 2 * ‖v‖ ^ 2)
      have h3 : ‖v‖ ^ 2 = 2 / β * (β / 2 * ‖v‖ ^ 2) := by field_simp
      rw [h3]
      have h4 : 2 / β * (β / 2 * ‖v‖ ^ 2) = ‖v‖ ^ 2 := h3.symm
      rw [h4]; nth_rewrite 1 [h3]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ‖v‖ ^ 2 * |u v| ≤ (2 / β * Real.exp (β / 2 * ‖v‖ ^ 2)) * (A * Real.exp (-β * ‖v‖ ^ 2)) :=
          mul_le_mul h1 (hu.2 v) (abs_nonneg _) (by positivity)
      _ = A * (2 / β) * (Real.exp (β / 2 * ‖v‖ ^ 2) * Real.exp (-β * ‖v‖ ^ 2)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  exact env_integrable (by positivity) h

set_option maxHeartbeats 1000000 in
/-- Small moment errors and small dissipation force closeness to the Maxwellian. -/
theorem stab0 {A β ρ : ℝ} (hA : 0 < A) (hβ : 0 < β) (hρ : 0 < ρ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ e₀ > 0, ∀ f, Prof A β f → |(∫ v, f v) - ρ| ≤ e₀ → |∫ v : Plane, v 0 * f v| ≤ e₀ →
      |∫ v : Plane, v 1 * f v| ≤ e₀ → |(∫ v : Plane, ‖v‖ ^ 2 * f v) - ρ * E2| ≤ e₀ → dissipation f ≤ e₀ →
      (∫ v, |f v - ρ * Gs v|) ≤ κ := by
  let A' := 2 * A / ρ + (2 * Real.pi)⁻¹
  let β' := min β (1 / 2)
  have hβ' : 0 < β' := lt_min hβ (by norm_num)
  have hA' : 0 < A' := by positivity
  obtain ⟨δ, hδ, hV⟩ := vel_stable hA' hβ' Gs_inv (show 0 < κ / (4 * ρ) by positivity)
  obtain ⟨C, hC, hQ⟩ := qd_dis (A := A) hβ (show 0 < ρ ^ 2 * δ / 8 by positivity)
  have hE := E2_nonneg
  let s := min (min (ρ / 2) (κ / 2)) (min (ρ * δ / (2 * (1 + E2))) (ρ ^ 2 * δ / (8 * (C + 1))))
  have hs : 0 < s := by positivity
  refine ⟨s, hs, fun f hf h0 h1 h2 h3 h4 => ?_⟩
  have s1 : s ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have s2 : s ≤ κ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have s3 : s * (2 * (1 + E2)) ≤ ρ * δ :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have s4 : s * (8 * (C + 1)) ≤ ρ ^ 2 * δ :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  set m := ∫ v, f v with hm
  have hmρ : ρ / 2 ≤ m := by linarith [(abs_le.mp h0).1]
  have hm2 : m ≤ 2 * ρ := by linarith [(abs_le.mp h0).2]
  have hm0 : 0 < m := by linarith
  have hfe := prof_env hf
  have hfi := env_integrable hβ hfe
  let F v := m⁻¹ * f v
  have hinv : m⁻¹ ≤ 2 / ρ := by
    rw [inv_le_comm₀ hm0 (by positivity), inv_div]; exact hmρ
  have hexp (b : ℝ) (hb : β' ≤ b) (v : Plane) : Real.exp (-b * ‖v‖ ^ 2) ≤ Real.exp (-β' * ‖v‖ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖)])
  have hFe : Env A' β' F := ⟨hf.1.const_mul _, fun v => by
    unfold F
    rw [abs_mul, abs_of_pos (inv_pos.mpr hm0)]
    calc m⁻¹ * |f v| ≤ 2 / ρ * (A * Real.exp (-β' * ‖v‖ ^ 2)) :=
          mul_le_mul hinv ((hfe.2 v).trans (mul_le_mul_of_nonneg_left (hexp β (min_le_left _ _) v) hA.le))
            (abs_nonneg _) (by positivity)
      _ = 2 * A / ρ * Real.exp (-β' * ‖v‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold A'; linarith [show 0 < (2 * Real.pi)⁻¹ by positivity]) (Real.exp_pos _).le⟩
  have hGe : Env A' β' Gs := ⟨Gs_meas, fun v => (Gs_env.2 v).trans
    (mul_le_mul (by unfold A'; linarith [show 0 < 2 * A / ρ by positivity]) (hexp _ (min_le_right _ _) v)
      (Real.exp_pos _).le hA'.le)⟩
  have hmi : m⁻¹ * s ≤ δ := by
    rw [inv_mul_le_iff₀ hm0]; nlinarith [mul_nonneg hs.le hE, mul_pos hs hδ]
  have hodd (i : Fin 2) (hi : |∫ v : Plane, v i * f v| ≤ s) : |∫ v : Plane, v i * (F v - Gs v)| ≤ δ := by
    have e : (∫ v : Plane, v i * (F v - Gs v)) = m⁻¹ * ∫ v : Plane, v i * f v := by
      have a1 := coord_int hβ hfe i
      have a2 := coord_int (by norm_num) Gs_env i
      rw [← sub_zero (m⁻¹ * _), ← Gs_odd i, ← integral_const_mul, ← integral_sub (a1.const_mul _) a2]
      exact integral_congr_ae (ae_of_all _ fun v => by unfold F; dsimp only; ring)
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hm0)]
    exact (mul_le_mul_of_nonneg_left hi (inv_pos.mpr hm0).le).trans hmi
  have hN : Near A' β' δ F Gs := by
    refine ⟨hFe, hGe, fun v => mul_nonneg (inv_pos.mpr hm0).le (hf.2 v).1, fun v => (Gs_pos v).le, ?_, Gs_mass,
      hodd 0 h1, hodd 1 h2, ?_⟩
    · unfold F; rw [integral_const_mul, ← hm, inv_mul_cancel₀ hm0.ne']
    · have e : (∫ v : Plane, ‖v‖ ^ 2 * (F v - Gs v)) =
          m⁻¹ * (((∫ v : Plane, ‖v‖ ^ 2 * f v) - ρ * E2) + (ρ - m) * E2) := by
        have a1 := env_sq_int hβ hfe
        have a2 := env_sq_int (by norm_num) Gs_env
        have : (∫ v : Plane, ‖v‖ ^ 2 * (F v - Gs v)) = m⁻¹ * (∫ v : Plane, ‖v‖ ^ 2 * f v) - E2 := by
          unfold E2
          rw [← integral_const_mul, ← integral_sub (a1.const_mul _) a2]
          exact integral_congr_ae (ae_of_all _ fun v => by unfold F; dsimp only; ring)
        rw [this]; field_simp; ring
      rw [e, abs_mul, abs_of_pos (inv_pos.mpr hm0), inv_mul_le_iff₀ hm0]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hE, abs_sub_comm ρ m]
      have := mul_le_mul_of_nonneg_right h0 hE
      nlinarith [mul_le_mul_of_nonneg_right hmρ hδ.le]
  have hqF (θ : ℝ) : qd F θ = m⁻¹ ^ 2 * qd f θ := by
    unfold qd
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    unfold F; dsimp only
    rw [show ∀ a b c d : ℝ, m⁻¹ * a * (m⁻¹ * b) - m⁻¹ * c * (m⁻¹ * d) = m⁻¹ ^ 2 * (a * b - c * d) by intros; ring,
      abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hq : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), qd F θ) ≤ δ := by
    simp_rw [hqF]
    rw [integral_const_mul]
    have q1 := hQ f hf
    have q2 : C * dissipation f ≤ C * s := mul_le_mul_of_nonneg_left h4 hC
    have q3 : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), qd f θ) ≤ ρ ^ 2 / 4 * δ := by nlinarith
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    have : ρ ^ 2 / 4 ≤ m ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hδ.le]
  have hfin := hV F hN hq
  have hFi := env_integrable hβ' hFe
  have hb (v : Plane) : |f v - ρ * Gs v| ≤ m * |F v - Gs v| + |m - ρ| * Gs v := by
    have : f v - ρ * Gs v = m * (F v - Gs v) + (m - ρ) * Gs v := by
      unfold F; field_simp; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hm0, abs_of_pos (Gs_pos v)]
  have hdi : Integrable (fun v => |F v - Gs v|) := (hFi.sub Gs_int).abs
  have := integral_mono (hfi.sub (Gs_int.const_mul ρ)).abs ((hdi.const_mul m).add (Gs_int.const_mul |m - ρ|)) hb
  refine this.trans ?_
  have e : (∫ v, (m * |F v - Gs v| + |m - ρ| * Gs v)) = m * (∫ v, |F v - Gs v|) + |m - ρ| := by
    rw [integral_add (hdi.const_mul m) (Gs_int.const_mul _), integral_const_mul, integral_const_mul, Gs_mass, mul_one]
  refine (le_of_eq e).trans ?_
  have t1 : m * (∫ v, |F v - Gs v|) ≤ 2 * ρ * (κ / (4 * ρ)) :=
    mul_le_mul hm2 hfin (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  have t2 : 2 * ρ * (κ / (4 * ρ)) = κ / 2 := by field_simp; ring
  linarith

set_option maxHeartbeats 1000000 in
/-- Linear form of the stability estimate. -/
theorem stab {A β ρ : ℝ} (hA : 0 < A) (hβ : 0 < β) (hρ : 0 < ρ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C ≥ (0 : ℝ), ∀ f, Prof A β f →
      (∫ v, |f v - ρ * Gs v|) ≤ κ + C * (|(∫ v, f v) - ρ| + |∫ v : Plane, v 0 * f v| +
        |∫ v : Plane, v 1 * f v| + |(∫ v : Plane, ‖v‖ ^ 2 * f v) - ρ * E2| + dissipation f) := by
  obtain ⟨e₀, he, h⟩ := stab0 hA hβ hρ hκ
  let T := (∫ v : Plane, A * Real.exp (-β * ‖v‖ ^ 2)) + ρ
  have hT : 0 ≤ T := add_nonneg (integral_nonneg fun v => by positivity) hρ.le
  refine ⟨T / e₀, by positivity, fun f hf => ?_⟩
  have hd := dissipation_nonneg f
  have a0 := abs_nonneg ((∫ v, f v) - ρ)
  have a1 := abs_nonneg (∫ v : Plane, v 0 * f v)
  have a2 := abs_nonneg (∫ v : Plane, v 1 * f v)
  have a3 := abs_nonneg ((∫ v : Plane, ‖v‖ ^ 2 * f v) - ρ * E2)
  by_cases hs : (|(∫ v, f v) - ρ| + |∫ v : Plane, v 0 * f v| +
        |∫ v : Plane, v 1 * f v| + |(∫ v : Plane, ‖v‖ ^ 2 * f v) - ρ * E2| + dissipation f) ≤ e₀
  · have := h f hf (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    exact this.trans (le_add_of_nonneg_right (by positivity))
  · have hs := (not_le.mp hs).le
    have hfi := env_integrable hβ (prof_env hf)
    have hgi : Integrable fun v : Plane => A * Real.exp (-β * ‖v‖ ^ 2) :=
      env_integrable hβ (A := A) ⟨by fun_prop, fun v => (abs_of_nonneg (by positivity)).le⟩
    have h1 : (∫ v, |f v - ρ * Gs v|) ≤ T := by
      have := integral_mono (hfi.sub (Gs_int.const_mul ρ)).abs (hgi.add (Gs_int.const_mul ρ)) (fun v => by
        change |f v - ρ * Gs v| ≤ A * Real.exp (-β * ‖v‖ ^ 2) + ρ * Gs v
        have p1 := (hf.2 v).1
        have p2 := (hf.2 v).2
        have p3 := mul_pos hρ (Gs_pos v)
        have p4 : 0 ≤ A * Real.exp (-β * ‖v‖ ^ 2) := by positivity
        rw [abs_le]; constructor <;> linarith)
      refine this.trans (le_of_eq ?_)
      have e := integral_add hgi (Gs_int.const_mul ρ)
      rw [integral_const_mul ρ, Gs_mass, mul_one] at e
      exact e
    have h2 : T ≤ T / e₀ * (|(∫ v, f v) - ρ| + |∫ v : Plane, v 0 * f v| +
        |∫ v : Plane, v 1 * f v| + |(∫ v : Plane, ‖v‖ ^ 2 * f v) - ρ * E2| + dissipation f) := by
      calc T = T / e₀ * e₀ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
    linarith

end OMA.Vel

end PartV6

section PartV7

namespace OMA.Core7
open Set MeasureTheory Filter
open scoped Topology Interval

abbrev Plane := EuclideanSpace ℝ (Fin 2)
open OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2 (seg seg_finite coords pt pt_measurable rect_integral rect_finite box_shift reflectPos reflectVel vel_norm vel_inv cell cellIntegral phase_slab_integrable phase_eq_prod phase_time_swap Prof profile_at coll coll_bound coll_reflect coll_measurable Cc γ γ_integrable dissipation dissipation_nonneg dissipation_bound dIntegrand_measurable ν K mass_conserved energy_conserved collision_spacetime_sq_le_dissipation)
open OMA.Disp
open OMA.Vel (Gs Gs_pos Gs_int Gs_mass Gs_meas E2 Gs_env env_sq_int Env env_integrable prof_env)
open private IsKinetic initialDensity from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 1000000 in
lemma bdd_int {f : ℝ → ℝ} {C : ℝ} (hm : Measurable f) (hb : ∀ y, |f y| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := C)).mono_fun hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  change ‖f y‖ ≤ ‖C‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (hb y).trans (le_abs_self _)

set_option maxHeartbeats 1000000 in
lemma seg_iv {b : ℝ} (hb : 0 ≤ b) (f : ℝ → ℝ) : ∫ y, f y ∂(seg b) = ∫ y in (-b)..b, f y := by
  unfold seg; rw [intervalIntegral.integral_of_le (by linarith)]

set_option maxHeartbeats 1000000 in
lemma fold_even {b C : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ} (hm : Measurable f) (hbd : ∀ y, |f y| ≤ C)
    (h1 : ∀ y, f (2 * b - y) = f y) (h2 : ∀ y, f (-(2 * b) - y) = f y) :
    ∫ y, f y ∂(seg (2 * b)) = 2 * ∫ y, f y ∂(seg b) := by
  have hi := bdd_int hm hbd
  rw [seg_iv (by linarith), seg_iv hb]
  have e1 : (∫ y in b..(2 * b), f y) = ∫ y in (0 : ℝ)..b, f y := by
    have := intervalIntegral.integral_comp_sub_left (a := b) (b := 2 * b) f (2 * b)
    simp only [h1] at this
    rw [this]; congr 1 <;> ring
  have e2 : (∫ y in (-(2 * b))..(-b), f y) = ∫ y in (-b)..(0 : ℝ), f y := by
    have := intervalIntegral.integral_comp_sub_left (a := -(2 * b)) (b := -b) f (-(2 * b))
    simp only [h2] at this
    rw [this]; congr 1 <;> ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-(2 * b)) (-b)) (hi (-b) (2 * b)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-b) b) (hi b (2 * b)), e1, e2]
  have := intervalIntegral.integral_add_adjacent_intervals (hi (-b) 0) (hi 0 b)
  linarith

set_option maxHeartbeats 1000000 in
lemma fold_odd {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ}
    (h1 : ∀ y, f (2 * b - y) = -f y) (hp : Function.Periodic f (4 * b)) :
    ∫ y, f y ∂(seg (2 * b)) = 0 := by
  rw [seg_iv (by linarith)]
  have := intervalIntegral.integral_comp_sub_left (a := -(2 * b)) (b := 2 * b) f (2 * b)
  simp only [h1, intervalIntegral.integral_neg] at this
  have h := hp.intervalIntegral_add_eq (2 * b - 2 * b) (-(2 * b))
  rw [show 2 * b - 2 * b + 4 * b = 2 * b - -(2 * b) by ring, show -(2 * b) + 4 * b = 2 * b by ring] at h
  linarith

set_option maxHeartbeats 1000000 in
lemma pt_int {r C : ℝ} {h : Plane → ℝ} (hm : Measurable h) (hb : ∀ x, |h x| ≤ C) (a b : ℝ) :
    Integrable (fun z : ℝ × ℝ => h (pt z.1 z.2)) ((seg a).prod (seg b)) := by
  haveI := seg_finite a; haveI := seg_finite b
  exact (integrable_const C).mono' (hm.comp pt_measurable).aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hb _))

set_option maxHeartbeats 1000000 in
lemma rp0 (a y b : ℝ) : reflectPos 0 a (pt y b) = pt (2 * a - y) b := by
  ext i; fin_cases i <;> simp [reflectPos, pt] <;> ring
set_option maxHeartbeats 1000000 in
lemma rp1 (a y b : ℝ) : reflectPos 1 a (pt b y) = pt b (2 * a - y) := by
  ext i; fin_cases i <;> simp [reflectPos, pt] <;> ring

set_option maxHeartbeats 1000000 in
lemma pt_m1 (b : ℝ) : Measurable fun y => pt y b := pt_measurable.comp (measurable_id.prodMk measurable_const)
set_option maxHeartbeats 1000000 in
lemma pt_m2 (a : ℝ) : Measurable fun y => pt a y := pt_measurable.comp (measurable_const.prodMk measurable_id)

set_option maxHeartbeats 1000000 in
lemma TT_even {r C : ℝ} (hr : 0 < r) {h : Plane → ℝ} (hm : Measurable h) (hb : ∀ x, |h x| ≤ C)
    (hs : ∀ x, ∀ d : Fin 2, ∀ a : ℝ, |a| = (if d = 0 then 1 else r) → h (reflectPos d a x) = h x) :
    ∫ x, h x ∂(TT r) = 4 * ∫ x in cell r, h x := by
  haveI := seg_finite 1; haveI := seg_finite 2; haveI := seg_finite r; haveI := seg_finite (2 * r)
  unfold cell
  rw [rect_integral, TT_int, integral_prod _ (pt_int (r := r) hm hb 2 (2 * r)), integral_prod _ (pt_int (r := r) hm hb 1 r)]
  have i1 (a : ℝ) : (∫ b, h (pt a b) ∂(seg (2 * r))) = 2 * ∫ b, h (pt a b) ∂(seg r) := by
    refine fold_even hr.le (hm.comp (pt_m2 a)) (fun y => hb _) (fun y => ?_) (fun y => ?_)
    · rw [← rp1 r y a]; exact hs _ 1 r (by simp [abs_of_pos hr])
    · have := rp1 (-r) y a
      rw [show 2 * -r - y = -(2 * r) - y by ring] at this
      rw [← this]; exact hs _ 1 (-r) (by simp [abs_of_pos hr])
  simp_rw [i1]
  rw [integral_const_mul]
  haveI := seg_finite r
  have hmm : Measurable fun a => ∫ b, h (pt a b) ∂(seg r) :=
    ((hm.comp pt_measurable).stronglyMeasurable.integral_prod_right').measurable
  have hbb (a : ℝ) : |∫ b, h (pt a b) ∂(seg r)| ≤ C * (seg r).real univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun b => (Real.norm_eq_abs _).trans_le (hb _))
  have i2 := fold_even (b := 1) zero_le_one hmm hbb
    (fun y => integral_congr_ae (ae_of_all _ fun b => by
      (try dsimp only); rw [← rp0 1 y b]; exact hs _ 0 1 (by simp)))
    (fun y => integral_congr_ae (ae_of_all _ fun b => by
      try dsimp only
      have := rp0 (-1) y b
      rw [show 2 * -1 - y = -(2 * 1) - y by ring] at this
      rw [← this]; exact hs _ 0 (-1) (by simp)))
  rw [mul_one] at i2
  rw [i2]; ring

set_option maxHeartbeats 1000000 in
lemma TT_odd {r C : ℝ} (hr : 0 < r) {h : Plane → ℝ} (hm : Measurable h) (hb : ∀ x, |h x| ≤ C)
    (hp : Per r h) (d : Fin 2)
    (hs : ∀ x, ∀ a : ℝ, |a| = (if d = 0 then 1 else r) → h (reflectPos d a x) = -h x) :
    ∫ x, h x ∂(TT r) = 0 := by
  haveI := seg_finite 2; haveI := seg_finite (2 * r)
  have hadd (a b c e : ℝ) : pt a b + pt c e = pt (a + c) (b + e) := by
    ext i; fin_cases i <;> simp [pt]
  rw [TT_int]
  fin_cases d
  · rw [integral_prod_symm _ (pt_int (r := r) hm hb 2 (2 * r))]
    refine integral_eq_zero_of_ae (ae_of_all _ fun b => ?_)
    have := fold_odd (b := 1) zero_le_one (f := fun y => h (pt y b))
      (fun y => by (try dsimp only); rw [← rp0 1 y b]; exact hs _ 1 (by simp))
      (fun y => by (try dsimp only); rw [← hp.1 (pt y b), hadd]; simp)
    rwa [mul_one] at this
  · rw [integral_prod _ (pt_int (r := r) hm hb 2 (2 * r))]
    refine integral_eq_zero_of_ae (ae_of_all _ fun a => ?_)
    exact fold_odd hr.le (f := fun y => h (pt a y))
      (fun y => by (try dsimp only); rw [← rp1 r y a]; exact hs _ r (by simp [abs_of_pos hr]))
      (fun y => by (try dsimp only); rw [← hp.2 (pt a y), hadd]; simp)

set_option maxHeartbeats 1000000 in
lemma cell_le {r C : ℝ} (hr : 0 < r) {h : Plane → ℝ} (hm : Measurable h) (hb : ∀ x, |h x| ≤ C)
    (h0 : ∀ x, 0 ≤ h x) : ∫ x in cell r, h x ≤ ∫ x, h x ∂(TT r) := by
  have hi := pt_int (r := r) hm hb 2 (2 * r)
  unfold cell
  rw [rect_integral, TT_int]
  unfold seg at hi ⊢
  rw [Measure.prod_restrict] at hi ⊢
  rw [Measure.prod_restrict]
  exact setIntegral_mono_set hi (ae_of_all _ fun z => h0 _)
    (HasSubset.Subset.eventuallyLE (prod_mono (Ioc_subset_Ioc (by norm_num) (by norm_num))
      (Ioc_subset_Ioc (by linarith) (by linarith))))

set_option maxHeartbeats 1000000 in
/-- Specular symmetry gives periodicity. -/
lemma spec_per {r : ℝ} (hr : 0 < r) {h : Plane → Plane → ℝ}
    (hs : ∀ x v, ∀ d : Fin 2, ∀ a : ℝ, |a| = (if d = 0 then 1 else r) →
      h (reflectPos d a x) (reflectVel d v) = h x v) (v : Plane) : Per r fun x => h x v := by
  constructor
  · intro x
    have e : x + pt 4 0 = reflectPos 0 1 (reflectPos 0 (-1) x) := by
      ext i; fin_cases i <;> simp [reflectPos, pt] <;> ring
    try dsimp only
    rw [e, ← hs x v 0 (-1) (by simp), ← hs (reflectPos 0 (-1) x) (reflectVel 0 v) 0 1 (by simp), vel_inv 0 v]
  · intro x
    have e : x + pt 0 (4 * r) = reflectPos 1 r (reflectPos 1 (-r) x) := by
      ext i; fin_cases i <;> simp [reflectPos, pt] <;> ring
    try dsimp only
    rw [e, ← hs x v 1 (-r) (by simp [abs_of_pos hr]),
      ← hs (reflectPos 1 (-r) x) (reflectVel 1 v) 1 r (by simp [abs_of_pos hr]), vel_inv 1 v]

set_option maxHeartbeats 1000000 in
lemma init_cell {r : ℝ} (hr : 0 < r) (w : Plane → ℝ) :
    cellIntegral r (fun x v => w v * initialDensity r x v) = ∫ v, w v * Gs v := by
  haveI := seg_finite 1; haveI := seg_finite r
  let p (y : ℝ) : ℝ := if Real.sin (Real.pi / 2 * y) < 0 then 1 else 0
  have e (x v : Plane) : w v * initialDensity r x v = ((2 * r)⁻¹ * p (x 0)) * (w v * Gs v) := by
    unfold initialDensity Gs p; split_ifs <;> ring
  unfold cellIntegral cell
  simp_rw [e, integral_const_mul]
  rw [integral_mul_const, integral_const_mul, rect_integral]
  have e2 : (fun z : ℝ × ℝ => p (pt z.1 z.2 0)) = fun z => p z.1 * (1 : ℝ) := by
    funext z; simp [pt]
  rw [e2, integral_prod_mul p (fun _ => (1 : ℝ)), integral_const, seg_mass hr.le, seg_iv zero_le_one]
  have hpm : Measurable p := Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const
  have hpb (y : ℝ) : |p y| ≤ 1 := by unfold p; split_ifs <;> simp
  have hi := bdd_int hpm hpb
  have hπ := Real.pi_pos
  have a1 : (∫ y in (-1 : ℝ)..0, p y) = 1 := by
    have : (∫ y in (-1 : ℝ)..0, p y) = ∫ y in (-1 : ℝ)..0, (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      have : Real.sin (Real.pi / 2 * y) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [hy.2]) (by nlinarith [hy.1])
      simp [p, this]
    rw [this]; simp
  have a2 : (∫ y in (0 : ℝ)..1, p y) = 0 := by
    have : (∫ y in (0 : ℝ)..1, p y) = ∫ y in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le zero_le_one] at hy
      have : 0 ≤ Real.sin (Real.pi / 2 * y) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hy.1]) (by nlinarith [hy.2])
      simp [p, not_lt.mpr this]
    rw [this]; simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1), a1, a2]
  simp only [smul_eq_mul, mul_one, add_zero, one_mul]
  field_simp

set_option maxHeartbeats 1000000 in
lemma F_zero {r c A β : ℝ} {F : ℝ → Plane → Plane → ℝ} (hF : IsKinetic r c A β F) (x v : Plane) :
    F 0 x v = initialDensity r x v := by
  have h0 := hF.2.2.2.2 0 le_rfl x v
  simpa only [zero_smul, add_zero, intervalIntegral.integral_same] using h0

set_option maxHeartbeats 1000000 in
lemma cell_mass {r c A β t : ℝ} {F : ℝ → Plane → Plane → ℝ} (hr : 0 < r) (hβ : 0 < β)
    (hF : IsKinetic r c A β F) (ht : 0 ≤ t) : cellIntegral r (F t) = 1 := by
  rw [mass_conserved hr hβ hF ht]
  have := init_cell hr (fun _ => 1)
  simp only [one_mul, Gs_mass] at this
  rw [← this]
  congr 1; funext x v; exact F_zero hF x v

set_option maxHeartbeats 1000000 in
lemma cell_energy {r c A β t : ℝ} {F : ℝ → Plane → Plane → ℝ} (hr : 0 < r) (hβ : 0 < β)
    (hF : IsKinetic r c A β F) (ht : 0 ≤ t) : cellIntegral r (fun x v => ‖v‖ ^ 2 * F t x v) = E2 := by
  rw [energy_conserved hr hβ hF ht]
  have := init_cell hr (fun v => ‖v‖ ^ 2)
  unfold E2; rw [← this]
  congr 1; funext x v; rw [F_zero hF x v]

set_option maxHeartbeats 1000000 in
/-- Weighted Gaussian domination. -/
lemma dom_w {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (v : Plane) :
    (1 + ‖v‖ ^ 2) * (A * Real.exp (-β * ‖v‖ ^ 2)) ≤ GW (A * (1 + 2 / β)) (β / 2) v := by
  unfold GW
  have h1 : 1 + ‖v‖ ^ 2 ≤ (1 + 2 / β) * Real.exp (β / 2 * ‖v‖ ^ 2) := by
    have h := Real.add_one_le_exp (β / 2 * ‖v‖ ^ 2)
    have h2 : 1 ≤ Real.exp (β / 2 * ‖v‖ ^ 2) := Real.one_le_exp (by positivity)
    have h3 : 2 / β * (β / 2 * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 / β by positivity)
    have h5 : 0 < 2 / β := by positivity
    nlinarith
  calc _ ≤ ((1 + 2 / β) * Real.exp (β / 2 * ‖v‖ ^ 2)) * (A * Real.exp (-β * ‖v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = A * (1 + 2 / β) * (Real.exp (β / 2 * ‖v‖ ^ 2) * Real.exp (-β * ‖v‖ ^ 2)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

set_option maxHeartbeats 1000000 in
lemma dom_w2 {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) (v : Plane) :
    (1 + ‖v‖ ^ 2) ^ 2 * (A * Real.exp (-β * ‖v‖ ^ 2)) ≤
      GW (A * (1 + 2 / β) * (1 + 2 / (β / 2))) (β / 2 / 2) v := by
  have h1 := dom_w hA hβ v
  have h2 := dom_w (A := A * (1 + 2 / β)) (β := β / 2) (by positivity) (by positivity) v
  rw [sq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2

set_option maxHeartbeats 1000000 in
lemma F_meas {r c A β t : ℝ} {F : ℝ → Plane → Plane → ℝ} (hF : IsKinetic r c A β F) :
    Measurable fun p : Plane × Plane => F t p.1 p.2 := hF.1.comp (measurable_const.prodMk measurable_id)

set_option maxHeartbeats 1000000 in
lemma adm {r c A β S : ℝ} {F : ℝ → Plane → Plane → ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hβ : 0 < β)
    (hF : IsKinetic r c A β F) (hS : 0 ≤ S) {ψ : Plane → ℝ} (hψ : Measurable ψ) (hb : ∀ v, |ψ v| ≤ 1 + ‖v‖ ^ 2) :
    Adm r (A * (1 + 2 / β)) (β / 2) fun x v => ψ v * F S x v := by
  refine ⟨(hψ.comp measurable_snd).mul (F_meas hF), fun x v => ?_, fun v => ?_⟩
  · rw [abs_mul, abs_of_nonneg (hF.2.1 S hS x v)]
    exact (mul_le_mul (hb v) (hF.2.2.1 S hS x v) (hF.2.1 S hS x v) (by positivity)).trans (dom_w hA hβ v)
  · have := spec_per hr (h := F S) (hF.2.2.2.1 S hS) v
    exact ⟨fun x => congrArg (ψ v * ·) (this.1 x), fun x => congrArg (ψ v * ·) (this.2 x)⟩

set_option maxHeartbeats 1000000 in
lemma slab_bd {r C b : ℝ} (hb : 0 < b) {w : Plane → Plane → ℝ} (h : Adm r C b w) :
    (Measurable fun x => ∫ v, w x v) ∧ ∀ x, |∫ v, w x v| ≤ ∫ v, GW C b v :=
  ⟨(h.meas.stronglyMeasurable.integral_prod_right').measurable, fun x => inner_bd hb h fun _ => x⟩

set_option maxHeartbeats 1000000 in
lemma mean_even {r c A β S : ℝ} {F : ℝ → Plane → Plane → ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hβ : 0 < β)
    (hF : IsKinetic r c A β F) (hS : 0 ≤ S) {ψ : Plane → ℝ} (hψ : Measurable ψ) (hb : ∀ v, |ψ v| ≤ 1 + ‖v‖ ^ 2)
    (he : ∀ d v, ψ (reflectVel d v) = ψ v) :
    mean r (fun x v => ψ v * F S x v) = (4 * r)⁻¹ * cellIntegral r (fun x v => ψ v * F S x v) := by
  have h := adm hr hA hβ hF hS hψ hb
  obtain ⟨h1, h2⟩ := slab_bd (by positivity) h
  unfold mean
  rw [TT_even hr h1 h2 (fun x d a ha => ?_)]
  · unfold cellIntegral; field_simp; ring
  · rw [← (OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.vel_preserving d).integral_comp
      (OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.vel_embedding d)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    try dsimp only
    rw [he]
    congr 1
    exact hF.2.2.2.1 S hS x v d a ha

set_option maxHeartbeats 1000000 in
lemma mean_odd {r c A β S : ℝ} {F : ℝ → Plane → Plane → ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hβ : 0 < β)
    (hF : IsKinetic r c A β F) (hS : 0 ≤ S) {ψ : Plane → ℝ} (hψ : Measurable ψ) (hb : ∀ v, |ψ v| ≤ 1 + ‖v‖ ^ 2)
    (d : Fin 2) (he : ∀ v, ψ (reflectVel d v) = -ψ v) :
    mean r (fun x v => ψ v * F S x v) = 0 := by
  have h := adm hr hA hβ hF hS hψ hb
  obtain ⟨h1, h2⟩ := slab_bd (by positivity) h
  unfold mean
  rw [TT_odd hr h1 h2 ⟨fun x => integral_congr_ae (ae_of_all _ fun v => (h.per v).1 x),
    fun x => integral_congr_ae (ae_of_all _ fun v => (h.per v).2 x)⟩ d (fun x a ha => ?_), mul_zero]
  rw [← (OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.vel_preserving d).integral_comp
      (OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.vel_embedding d), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  try dsimp only
  have := hF.2.2.2.1 S hS x v d a ha
  rw [he, neg_mul]
  congr 2

end OMA.Core7

end PartV7

section PartV7b

namespace OMA.Core7
open Set MeasureTheory Filter
open scoped Topology Interval

open OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2 (seg seg_finite coords pt pt_measurable rect_integral rect_finite box_shift reflectPos reflectVel vel_norm vel_inv cell cellIntegral phase_slab_integrable phase_eq_prod phase_time_swap Prof profile_at coll coll_bound coll_reflect coll_measurable Cc γ γ_integrable dissipation dissipation_nonneg dissipation_bound dIntegrand_measurable ν K mass_conserved energy_conserved collision_spacetime_sq_le_dissipation)
open OMA.Disp
open OMA.Vel (Gs Gs_pos Gs_int Gs_mass Gs_meas E2 Gs_env env_sq_int Env env_integrable prof_env)
open private IsKinetic initialDensity from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- Defect from free transport. -/
noncomputable def df (F : ℝ → Plane → Plane → ℝ) (S t : ℝ) (x v : Plane) : ℝ :=
  F (S + t) x v - F S (x - t • v) v

set_option maxHeartbeats 1000000 in
lemma flow_meas {Q : ℝ → Plane → Plane → ℝ}
    (h : Measurable fun p : (ℝ × Plane) × Plane => Q p.1.1 p.1.2 p.2) :
    Measurable fun p : (Plane × Plane) × ℝ => Q p.2 (p.1.1 + p.2 • p.1.2) p.1.2 := by
  have hp : Measurable fun p : (Plane × Plane) × ℝ => ((p.2, p.1.1 + p.2 • p.1.2), p.1.2) :=
    (measurable_snd.prodMk (measurable_fst.fst.add
        (measurable_snd.smul measurable_fst.snd))).prodMk measurable_fst.snd
  exact h.comp hp

set_option maxHeartbeats 1000000 in
lemma slice_meas {Q : ℝ → Plane → Plane → ℝ}
    (h : Measurable fun p : (ℝ × Plane) × Plane => Q p.1.1 p.1.2 p.2) (s : ℝ) :
    Measurable fun p : Plane × Plane => Q s p.1 p.2 := by
  have hp : Measurable fun p : Plane × Plane => ((s, p.1), p.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact h.comp hp

set_option maxHeartbeats 2000000 in
lemma duhamel {r c A β S t M : ℝ} {F : ℝ → Plane → Plane → ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hβ : 0 < β)
    (hF : IsKinetic r c A β F) (hS : 0 ≤ S) (ht : 0 ≤ t) (htM : t ≤ M) :
    cellIntegral r (fun x v => |df F S t x v|) ≤
      c * ∫ s in S..(S + M), ∫ x in cell r, ∫ v, |coll (F s x) v| := by
  have hprof (s : ℝ) (x : Plane) : Prof A β (F (max s 0) x) := profile_at hF _ (le_max_right _ _) x
  have hGm : Measurable fun p : (ℝ × Plane) × Plane => F (max p.1.1 0) p.1.2 p.2 :=
    hF.1.comp ((measurable_fst.fst.max measurable_const).prodMk (measurable_fst.snd.prodMk measurable_snd))
  let Q (s : ℝ) (x v : Plane) := |coll (F (max s 0) x) v|
  have hQm : Measurable fun p : (ℝ × Plane) × Plane => Q p.1.1 p.1.2 p.2 :=
    (coll_measurable (G := fun p : ℝ × Plane => F (max p.1 0) p.2) hGm).abs
  have hWi : Integrable fun v => Cc A β * γ β v := (γ_integrable hβ).const_mul _
  have hQb (s : ℝ) (x v : Plane) : |Q s x v| ≤ Cc A β * γ β v := by
    unfold Q; rw [abs_abs]; exact coll_bound hβ (hprof s x) v
  have hQr (s : ℝ) (x v : Plane) (d : Fin 2) (a : ℝ) (ha : |a| = (if d = 0 then 1 else r)) :
      Q s (reflectPos d a x) (reflectVel d v) = Q s x v := by
    unfold Q
    exact congrArg abs (coll_reflect d (fun u => hF.2.2.2.1 (max s 0) (le_max_right _ _) x u d a ha) v)
  have hSt : 0 ≤ S + t := by linarith
  have hA : 0 ≤ A := OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.profile_A_nonneg (hprof 0 0)
  let U (v : Plane) := 2 * A * Real.exp (-β * ‖v‖ ^ 2)
  have hUi : Integrable U := by
    refine env_integrable (A := 2 * A) hβ ⟨by unfold U; fun_prop, fun v => ?_⟩
    rw [abs_of_nonneg (by unfold U; positivity)]
  have hdm : Measurable fun p : Plane × Plane => |df F S t p.1 p.2| := by
    unfold df
    exact ((F_meas hF).sub ((F_meas hF (t := S)).comp ((measurable_fst.sub (measurable_snd.const_smul t)).prodMk measurable_snd))).abs
  have hdb (x v : Plane) : |(|df F S t x v|)| ≤ U v := by
    rw [abs_abs]; unfold df U
    have a1 := hF.2.1 _ hSt x v
    have a2 := hF.2.2.1 _ hSt x v
    have a3 := hF.2.1 _ hS (x - t • v) v
    have a4 := hF.2.2.1 _ hS (x - t • v) v
    rw [abs_le]; constructor <;> linarith
  have hsub (d : Fin 2) (a : ℝ) (x v : Plane) :
      reflectPos d a x - t • reflectVel d v = reflectPos d a (x - t • v) := by
    ext i
    by_cases h : i = d
    · subst h; simp [reflectPos, reflectVel]; ring
    · simp [reflectPos, reflectVel, h]
  have hdr (x v : Plane) (d : Fin 2) (a : ℝ) (ha : |a| = (if d = 0 then 1 else r)) :
      |df F S t (reflectPos d a x) (reflectVel d v)| = |df F S t x v| := by
    unfold df
    rw [hsub]
    have h1 : F (S + t) (reflectPos d a x) (reflectVel d v) = F (S + t) x v := hF.2.2.2.1 _ hSt x v d a ha
    have h2 : F S (reflectPos d a (x - t • v)) (reflectVel d v) = F S (x - t • v) v := hF.2.2.2.1 _ hS _ v d a ha
    rw [h1, h2]
  have b1 : cellIntegral r (fun x v => |df F S t x v|) =
      cellIntegral r (fun x v => |df F S t (x + (S + t) • v) v|) :=
    (box_shift hr hdm hUi hdb hdr (S + t)).symm
  have hsrc (x v : Plane) (a b : ℝ) : IntervalIntegrable (fun s => coll (F (max s 0) (x + s • v)) v) volume a b := by
    have hm := OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.line_meas
      (Q := fun s x v => coll (F (max s 0) x) v)
      (coll_measurable (G := fun p : ℝ × Plane => F (max p.1 0) p.2) hGm) x v
    exact bdd_int hm (fun s => coll_bound hβ (hprof s _) v) a b
  have hline (s : ℝ) (hs : 0 ≤ s) (x v : Plane) : F s (x + s • v) v = initialDensity r x v +
      c * ∫ u in (0 : ℝ)..s, coll (F (max u 0) (x + u • v)) v := by
    have h := hF.2.2.2.2 s hs x v
    rw [h, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hs] at hu
    try dsimp only
    rw [max_eq_left hu.1]; rfl
  have hpt (x v : Plane) : |df F S t (x + (S + t) • v) v| ≤ c * ∫ s in S..(S + M), Q s (x + s • v) v := by
    have e : df F S t (x + (S + t) • v) v = c * ∫ s in S..(S + t), coll (F (max s 0) (x + s • v)) v := by
      unfold df
      rw [show x + (S + t) • v - t • v = x + S • v by rw [add_smul]; abel, hline _ hSt, hline _ hS,
        ← intervalIntegral.integral_add_adjacent_intervals (hsrc x v 0 S) (hsrc x v S (S + t))]
      ring
    rw [e, abs_mul, abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (ae_of_all _ fun s => abs_nonneg _) (hsrc x v S (S + M)).abs
  have hSM : S ≤ S + M := by linarith
  have hI : Integrable (fun p : Plane × Plane => ∫ s in S..(S + M), Q s (p.1 + s • p.2) p.2)
      ((volume.restrict (cell r)).prod volume) := by
    have hN : Measurable fun p : (Plane × Plane) × ℝ => Q p.2 (p.1.1 + p.2 • p.1.2) p.1.2 :=
      flow_meas hQm
    refine phase_slab_integrable (H := fun x v => ∫ s in S..(S + M), Q s (x + s • v) v)
      (hWi.mul_const M) ?_ (fun x v => ?_)
    · simp_rw [intervalIntegral.integral_of_le hSM]
      exact (hN.stronglyMeasurable.integral_prod_right').measurable
    · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := S) (b := S + M)
        (f := fun s => Q s (x + s • v) v) (fun s _ => (Real.norm_eq_abs _).trans_le (hQb s _ v))
      rwa [add_sub_cancel_left, abs_of_nonneg (ht.trans htM), Real.norm_eq_abs] at this
  have hL : Integrable (fun p : Plane × Plane => |df F S t (p.1 + (S + t) • p.2) p.2|)
      ((volume.restrict (cell r)).prod volume) :=
    phase_slab_integrable (H := fun x v => |df F S t (x + (S + t) • v) v|) hUi
      (hdm.comp ((measurable_fst.add (measurable_snd.const_smul (S + t))).prodMk measurable_snd)) fun x v => hdb _ v
  rw [b1, phase_eq_prod hL]
  refine (integral_mono hL (hI.const_mul c) fun p => hpt p.1 p.2).trans ?_
  have e0 := phase_eq_prod (H := fun x v => ∫ s in S..(S + M), Q s (x + s • v) v) hI
  rw [integral_const_mul, ← e0, phase_time_swap hWi hQm hQb hSM]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hc
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hSM] at hs
  have := box_shift (Φ := Q s) hr (slice_meas hQm s)
    hWi (hQb s) (hQr s) s
  unfold cellIntegral cell
  try dsimp only at this ⊢
  rw [this]
  simp only [Q, max_eq_left (hS.trans hs.1)]

end OMA.Core7

end PartV7b

section PartV8

namespace OMA.Core7
open Set MeasureTheory Filter
open scoped Topology Interval

open OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2 (rect_finite reflectPos reflectVel vel_norm cell cellIntegral phase_slab_integrable phase_eq_prod Prof profile_at coll γ dissipation dissipation_nonneg dissipation_bound dIntegrand_measurable ν K collision_spacetime_sq_le_dissipation seg_finite seg pt pt_measurable rect_integral)
open OMA.Disp
open OMA.Vel (Gs Gs_pos Gs_int Gs_mass Gs_meas E2 Gs_env env_sq_int Env env_integrable prof_env stab)
open private IsKinetic initialDensity from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

set_option maxHeartbeats 1000000 in
lemma cell_vol {r : ℝ} (hr : 0 < r) : volume.real (cell r) = 4 * r := by
  haveI := seg_finite 1; haveI := seg_finite r
  have h := rect_integral r (fun _ => (1 : ℝ))
  rw [setIntegral_const, integral_const, measureReal_def ((seg 1).prod (seg r)), ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, seg_mass zero_le_one, seg_mass hr.le] at h
  simp only [smul_eq_mul, mul_one] at h
  unfold cell; rw [h]; ring

noncomputable def wt (F : ℝ → Plane → Plane → ℝ) (S : ℝ) (ψ : Plane → ℝ) (x v : Plane) : ℝ := ψ v * F S x v

set_option maxHeartbeats 1000000 in
/-- One averaged moment differs from its mean by the dispersion term and the defect. -/
lemma moment_close {r c A β S t : ℝ} {F : ℝ → Plane → Plane → ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hβ : 0 < β)
    (hF : IsKinetic r c A β F) (hS : 0 ≤ S) (ht : 0 ≤ t) {ψ : Plane → ℝ} (hψ : Measurable ψ)
    (hb : ∀ v, |ψ v| ≤ 1 + ‖v‖ ^ 2) {l R : ℝ} (hl : 0 < l) (hR : 0 < R) (x : Plane) :
    |(∫ v, ψ v * F (S + t) x v) - mean r (wt F S ψ)| ≤ l + (4 * l)⁻¹ * fluc r (wt F S ψ) t x ^ 2 +
      (R * (∫ v, |df F S t x v|) + R⁻¹ * ∫ v, GW (2 * A * (1 + 2 / β) * (1 + 2 / (β / 2))) (β / 2 / 2) v) := by
  have hSt : 0 ≤ S + t := by linarith
  have h1 := adm hr hA hβ hF hSt hψ hb
  have h2 := adm hr hA hβ hF hS hψ hb
  have i1 : Integrable fun v => ψ v * F (S + t) x v :=
    (GW_int _ (by positivity)).mono' (h1.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (h1.bd x v))
  have i2 : Integrable fun v => ψ v * F S (x - t • v) v :=
    (GW_int _ (by positivity)).mono' (h2.meas.comp ((measurable_const.sub (measurable_id.const_smul t)).prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (h2.bd _ v))
  have e : (∫ v, ψ v * F (S + t) x v) - mean r (wt F S ψ) =
      fluc r (wt F S ψ) t x + ∫ v, ψ v * df F S t x v := by
    have : (∫ v, ψ v * df F S t x v) = (∫ v, ψ v * F (S + t) x v) - ∫ v, ψ v * F S (x - t • v) v := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun v => by unfold df; (try dsimp only); ring)
    rw [this]; unfold fluc wt; ring
  have hdb (v : Plane) : |df F S t x v| ≤ 2 * A * Real.exp (-β * ‖v‖ ^ 2) := by
    unfold df
    have a1 := hF.2.1 _ hSt x v
    have a2 := hF.2.2.1 _ hSt x v
    have a3 := hF.2.1 _ hS (x - t • v) v
    have a4 := hF.2.2.1 _ hS (x - t • v) v
    rw [abs_le]; constructor <;> linarith
  have hdm : Measurable (df F S t x) := by
    unfold df
    exact ((F_meas hF).comp (measurable_const.prodMk measurable_id)).sub
      ((F_meas hF (t := S)).comp ((measurable_const.sub (measurable_id.const_smul t)).prodMk measurable_id))
  have hdi : Integrable (fun v => |df F S t x v|) := by
    refine (env_integrable (A := 2 * A) hβ ⟨hdm, hdb⟩).abs
  have hgi := GW_int (2 * A * (1 + 2 / β) * (1 + 2 / (β / 2))) (show 0 < β / 2 / 2 by positivity)
  have hd : |∫ v, ψ v * df F S t x v| ≤ R * (∫ v, |df F S t x v|) +
      R⁻¹ * ∫ v, GW (2 * A * (1 + 2 / β) * (1 + 2 / (β / 2))) (β / 2 / 2) v := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hdi.const_mul R) (hgi.const_mul _), ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hdi.const_mul R).add (hgi.const_mul _)) (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have q0 := dom_w2 (A := 2 * A) (by positivity) hβ v
    have q1 := abs_nonneg (df F S t x v)
    have q2 : (1 + ‖v‖ ^ 2) ^ 2 * |df F S t x v| ≤ GW (2 * A * (1 + 2 / β) * (1 + 2 / (β / 2))) (β / 2 / 2) v :=
      (mul_le_mul_of_nonneg_left (hdb v) (by positivity)).trans q0
    set q := 1 + ‖v‖ ^ 2
    have q3 : q ≤ R + R⁻¹ * q ^ 2 := by
      have : 0 ≤ R⁻¹ * ((q - R) ^ 2 + q * R) := by
        have : 0 ≤ q := by positivity
        positivity
      have e : R⁻¹ * ((q - R) ^ 2 + q * R) = R⁻¹ * q ^ 2 - q + R := by field_simp; ring
      linarith
    calc |ψ v| * |df F S t x v| ≤ (R + R⁻¹ * q ^ 2) * |df F S t x v| :=
          mul_le_mul_of_nonneg_right ((hb v).trans q3) q1
      _ = R * |df F S t x v| + R⁻¹ * (q ^ 2 * |df F S t x v|) := by ring
      _ ≤ _ := by gcongr
  have hf : |fluc r (wt F S ψ) t x| ≤ l + (4 * l)⁻¹ * fluc r (wt F S ψ) t x ^ 2 := by
    set y := fluc r (wt F S ψ) t x
    have h0 : 0 ≤ (4 * l)⁻¹ * (|y| - 2 * l) ^ 2 := by positivity
    have e : (4 * l)⁻¹ * (|y| - 2 * l) ^ 2 = (4 * l)⁻¹ * |y| ^ 2 - |y| + l := by field_simp; ring
    rw [e, sq_abs] at h0; linarith
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hf hd)

noncomputable def psi (i : Fin 4) (v : Plane) : ℝ := ![1, v 0, v 1, ‖v‖ ^ 2] i

set_option maxHeartbeats 1000000 in
lemma coord_le (v : Plane) (i : Fin 2) : |v i| ≤ 1 + ‖v‖ ^ 2 := by
  have h : v i ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v i - 1), sq_nonneg (v i + 1)]

set_option maxHeartbeats 1000000 in
lemma psi_meas (i : Fin 4) : Measurable (psi i) := by
  fin_cases i
  · exact measurable_const
  · exact (show Measurable fun v : Plane => v 0 by fun_prop)
  · exact (show Measurable fun v : Plane => v 1 by fun_prop)
  · exact measurable_norm.pow_const 2

set_option maxHeartbeats 1000000 in
lemma psi_bd (i : Fin 4) (v : Plane) : |psi i v| ≤ 1 + ‖v‖ ^ 2 := by
  have h0 := sq_nonneg ‖v‖
  fin_cases i
  · change |(1 : ℝ)| ≤ _; rw [abs_one]; linarith
  · exact coord_le v 0
  · exact coord_le v 1
  · change |‖v‖ ^ 2| ≤ _; rw [abs_of_nonneg h0]; linarith

noncomputable def tgt (r : ℝ) (i : Fin 4) : ℝ := ![(4 * r)⁻¹, 0, 0, (4 * r)⁻¹ * E2] i

set_option maxHeartbeats 1000000 in
lemma psi_mean {r c A β S : ℝ} {F : ℝ → Plane → Plane → ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hβ : 0 < β)
    (hF : IsKinetic r c A β F) (hS : 0 ≤ S) (i : Fin 4) : mean r (wt F S (psi i)) = tgt r i := by
  have hm := psi_meas i
  have hb := psi_bd i
  fin_cases i
  · have h := mean_even hr hA hβ hF hS hm hb (fun _ _ => rfl)
    refine h.trans ?_
    have : cellIntegral r (fun x v => psi 0 v * F S x v) = 1 := by
      rw [← cell_mass hr hβ hF hS]; congr 1; funext x v; exact one_mul _
    exact (congrArg _ this).trans (mul_one _)
  · exact mean_odd hr hA hβ hF hS hm hb 0 (fun v => by
      change reflectVel 0 v 0 = -v 0; simp [reflectVel]; ring)
  · exact mean_odd hr hA hβ hF hS hm hb 1 (fun v => by
      change reflectVel 1 v 1 = -v 1; simp [reflectVel]; ring)
  · have h := mean_even hr hA hβ hF hS hm hb (fun d v => by
      change ‖reflectVel d v‖ ^ 2 = ‖v‖ ^ 2; rw [vel_norm])
    exact h.trans (congrArg _ (cell_energy hr hβ hF hS))

/-- Total distance to the global Maxwellian. -/
noncomputable def dist1 (r : ℝ) (f : Plane → Plane → ℝ) : ℝ :=
  ∫ x in cell r, ∫ v, |f x v - (4 * r)⁻¹ * Gs v|

set_option maxHeartbeats 2000000 in
theorem core_claim {r cMax A β : ℝ} (hr : 0 < r) (hc : 0 ≤ cMax) (hA : 0 < A) (hβ : 0 < β) {κ : ℝ} (hκ : 0 < κ) :
    ∃ M > 0, ∃ δ > 0, ∀ c ∈ Icc 0 cMax, ∀ F, IsKinetic r c A β F → ∀ S ≥ 0,
      (∫ t in S..(S + M), ∫ x in cell r, dissipation (F t x)) ≤ δ →
      ∃ t ∈ Icc S (S + M), dist1 r (F t) ≤ κ := by
  haveI := TT_fin r
  haveI hcf : IsFiniteMeasure (volume.restrict (cell r)) := rect_finite r
  have hV := cell_vol hr
  obtain ⟨C, hC, hst⟩ := stab hA hβ (show 0 < (4 * r)⁻¹ by positivity) (show 0 < κ / (6 * (4 * r)) by positivity)
  set N := ∫ v, GW (2 * A * (1 + 2 / β) * (1 + 2 / (β / 2))) (β / 2 / 2) v with hN
  have hN0 : 0 ≤ N := integral_nonneg fun v => by unfold GW; positivity
  let l := κ / (6 * (16 * r * (C + 1)))
  have hl : 0 < l := by positivity
  let R := 6 * (C + 1) * (16 * r) * (N + 1) / κ
  have hR : 0 < R := by positivity
  let ε := κ * (4 * l) / (6 * 8 * (C + 1) * (1 + 4 * l))
  have hε : 0 < ε := by positivity
  obtain ⟨M₀, hM₀, hdisp⟩ := dispersion hr (C := A * (1 + 2 / β)) (by positivity) (show 0 < β / 2 by positivity) hε
  let M := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM : 0 < M := by linarith
  let Z := ∫ q, (4 * K A β) * (γ β q.1.1 * γ β q.1.2) ∂ν
  have hZ : 0 ≤ Z := integral_nonneg fun q => by unfold K γ; positivity
  let y := κ / (6 * (4 * R * (C + 1)))
  have hy : 0 < y := by positivity
  let E := cMax ^ 2 * (M * (4 * r) * Z)
  have hE : 0 ≤ E := by positivity
  let δ := min ε (y ^ 2 / (E + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨M, hM, δ, hδ, fun c hc F hF S hS hdiss => ?_⟩
  have hSM : S ≤ S + M := by linarith
  have hD (t : ℝ) (ht : t ∈ Ioc 0 M) : cellIntegral r (fun x v => |df F S t x v|) ≤ y := by
    have h1 := duhamel hr hc.1 hβ hF hS ht.1.le ht.2
    have h2 := collision_spacetime_sq_le_dissipation hβ hF hS hSM
    set J := ∫ s in S..(S + M), ∫ x in cell r, ∫ v, |coll (F s x) v|
    have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hSM fun _ _ =>
      integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _
    refine h1.trans ?_
    refine abs_le_of_sq_le_sq' ?_ hy.le |>.2
    rw [hV, add_sub_cancel_left] at h2
    have h3 : J ^ 2 ≤ M * (4 * r) * Z * (y ^ 2 / (E + 1)) :=
      h2.trans (mul_le_mul_of_nonneg_left (hdiss.trans (min_le_right _ _)) (by positivity))
    have hc2 : c ^ 2 ≤ cMax ^ 2 := pow_le_pow_left₀ hc.1 hc.2 2
    calc (c * J) ^ 2 = c ^ 2 * J ^ 2 := by ring
      _ ≤ cMax ^ 2 * (M * (4 * r) * Z * (y ^ 2 / (E + 1))) := mul_le_mul hc2 h3 (sq_nonneg _) (sq_nonneg _)
      _ = E * y ^ 2 / (E + 1) := by unfold E; ring
      _ ≤ y ^ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg y]
  have hprof (s : ℝ) (x : Plane) : Prof A β (F (max s 0) x) := profile_at hF _ (le_max_right _ _) x
  have hadm (i : Fin 4) : Adm r (A * (1 + 2 / β)) (β / 2) (wt F S (psi i)) := adm hr hA.le hβ hF hS (psi_meas i) (psi_bd i)
  let σ : Measure ℝ := volume.restrict (Ioc 0 M)
  haveI : IsFiniteMeasure σ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let a (i : Fin 4) (t : ℝ) := ∫ x, fluc r (wt F S (psi i)) t x ^ 2 ∂(TT r)
  let D (t : ℝ) := ∫ x in cell r, dissipation (F (max (S + t) 0) x)
  let Q := 2 * ∫ v, GW (A * (1 + 2 / β)) (β / 2) v
  have hfb (i : Fin 4) (t : ℝ) (x : Plane) : ‖fluc r (wt F S (psi i)) t x ^ 2‖ ≤ Q ^ 2 := by
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (fluc_bd hr (by positivity) (hadm i) t x) 2
  have hfm (i : Fin 4) : Measurable fun p : ℝ × Plane => fluc r (wt F S (psi i)) p.1 p.2 ^ 2 :=
    (fluc_meas (hadm i)).pow_const 2
  have ia (i : Fin 4) : Integrable (a i) σ :=
    (integrable_const (Q ^ 2 * (TT r).real univ)).mono'
      (hfm i).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun t => norm_integral_le_of_norm_le_const (ae_of_all _ (hfb i t)))
  have a0 (i : Fin 4) (t : ℝ) : 0 ≤ a i t := integral_nonneg fun _ => sq_nonneg _
  haveI := OMA.Vel.nu_sf
  have hGm : Measurable fun p : (ℝ × Plane) × Plane => F (max (S + p.1.1) 0) p.1.2 p.2 :=
    hF.1.comp ((((measurable_fst.fst.const_add S).max measurable_const)).prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hdm : Measurable fun p : ℝ × Plane => dissipation (F (max (S + p.1) 0) p.2) :=
    ((dIntegrand_measurable (f := fun p : ℝ × Plane => F (max (S + p.1) 0) p.2)
      hGm).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  let DB := ∫ q, (2 * K A β) * (γ β q.1.1 * γ β q.1.2) ∂ν
  have hdb (t : ℝ) (x : Plane) : ‖dissipation (F (max (S + t) 0) x)‖ ≤ DB := by
    rw [Real.norm_eq_abs, abs_of_nonneg (dissipation_nonneg _)]
    exact dissipation_bound hβ (hprof _ x)
  have iD : Integrable D σ :=
    (integrable_const (DB * (volume.restrict (cell r)).real univ)).mono'
      hdm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun t => norm_integral_le_of_norm_le_const (ae_of_all _ (hdb t)))
  have D0 (t : ℝ) : 0 ≤ D t := integral_nonneg fun _ => dissipation_nonneg _
  have eD : (∫ t, D t ∂σ) ≤ δ := by
    refine le_trans (le_of_eq ?_) hdiss
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := M) (fun s => ∫ x in cell r, dissipation (F (max s 0) x)) S
    rw [add_zero, intervalIntegral.integral_of_le hM.le] at h
    refine h.trans (intervalIntegral.integral_congr fun s hs => ?_)
    rw [uIcc_of_le hSM] at hs
    (try dsimp only); rw [max_eq_left (hS.trans hs.1)]
  have iZ : Integrable (fun t => (∑ i, a i t) + D t) σ := (integrable_finset_sum _ fun i _ => ia i).add iD
  obtain ⟨t, ht, hZt⟩ := exists_le_setAverage (μ := volume) (s := Ioc 0 M) (by simp [hM]) measure_Ioc_lt_top.ne iZ
  have hZt' : (∑ i, a i t) + D t ≤ 5 * ε := by
    refine hZt.trans ?_
    rw [setAverage_eq, Real.volume_real_Ioc_of_le hM.le, sub_zero, smul_eq_mul, inv_mul_le_iff₀ hM]
    change (∫ t, ((∑ i, a i t) + D t) ∂σ) ≤ _
    rw [integral_add (integrable_finset_sum _ fun i _ => ia i) iD, integral_finset_sum _ fun i _ => ia i]
    have h1 : (∑ i : Fin 4, ∫ t, a i t ∂σ) ≤ ∑ _i : Fin 4, ε * M :=
      Finset.sum_le_sum fun i _ => hdisp M (le_max_left _ _) _ (hadm i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    have h2 : δ ≤ ε := min_le_left _ _
    nlinarith
  refine ⟨S + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  have hSt : 0 ≤ S + t := by linarith [ht.1]
  have hmx : max (S + t) 0 = S + t := max_eq_left hSt
  let u (x : Plane) := ∫ v, |df F S t x v|
  have hdfm : Measurable fun p : Plane × Plane => |df F S t p.1 p.2| := by
    unfold df
    exact ((F_meas hF).sub ((F_meas hF (t := S)).comp ((measurable_fst.sub (measurable_snd.const_smul t)).prodMk measurable_snd))).abs
  have hUi : Integrable fun v : Plane => 2 * A * Real.exp (-β * ‖v‖ ^ 2) :=
    env_integrable (A := 2 * A) hβ ⟨by fun_prop, fun v => (abs_of_nonneg (by positivity)).le⟩
  have hdfb (x v : Plane) : |(|df F S t x v|)| ≤ 2 * A * Real.exp (-β * ‖v‖ ^ 2) := by
    rw [abs_abs]; unfold df
    have a1 := hF.2.1 _ hSt x v
    have a2 := hF.2.2.1 _ hSt x v
    have a3 := hF.2.1 _ hS (x - t • v) v
    have a4 := hF.2.2.1 _ hS (x - t • v) v
    rw [abs_le]; constructor <;> linarith
  have iu : Integrable u (volume.restrict (cell r)) :=
    (phase_slab_integrable (H := fun x v => |df F S t x v|) hUi hdfm hdfb).integral_prod_left
  have hu : (∫ x in cell r, u x) ≤ y := hD t ht
  let b (i : Fin 4) (x : Plane) := fluc r (wt F S (psi i)) t x ^ 2
  have hbm (i : Fin 4) : Measurable (b i) := (hfm i).comp (measurable_const.prodMk measurable_id)
  have ib (i : Fin 4) : Integrable (b i) (volume.restrict (cell r)) :=
    (integrable_const (Q ^ 2)).mono' (hbm i).aestronglyMeasurable (ae_of_all _ (hfb i t))
  have hba (i : Fin 4) : (∫ x in cell r, b i x) ≤ a i t :=
    cell_le hr (hbm i) (fun x => (Real.norm_eq_abs _).symm.trans_le (hfb i t x)) fun _ => sq_nonneg _
  let g (x : Plane) := dissipation (F (max (S + t) 0) x)
  have ig : Integrable g (volume.restrict (cell r)) :=
    (integrable_const DB).mono' (hdm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hdb t))
  let H (x : Plane) := κ / (6 * (4 * r)) + C * ((4 * l + 4 * (R⁻¹ * N)) + (4 * l)⁻¹ * (∑ i, b i x) + 4 * R * u x + g x)
  have hpt (x : Plane) : (∫ v, |F (S + t) x v - (4 * r)⁻¹ * Gs v|) ≤ H x := by
    refine (hst _ (profile_at hF _ hSt x)).trans ?_
    unfold H
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC)
    have hm (i : Fin 4) := moment_close hr hA.le hβ hF hS ht.1.le (psi_meas i) (psi_bd i) hl hR x
    simp only [psi_mean hr hA.le hβ hF hS, ← hN] at hm
    have m0 := hm 0
    have m1 := hm 1
    have m2 := hm 2
    have m3 := hm 3
    have e0 : (∫ v, psi 0 v * F (S + t) x v) = ∫ v, F (S + t) x v :=
      integral_congr_ae (ae_of_all _ fun v => one_mul _)
    rw [e0] at m0
    change |(∫ v, F (S + t) x v) - (4 * r)⁻¹| ≤ _ at m0
    change |(∫ v : Plane, v 0 * F (S + t) x v) - 0| ≤ _ at m1
    change |(∫ v : Plane, v 1 * F (S + t) x v) - 0| ≤ _ at m2
    change |(∫ v : Plane, ‖v‖ ^ 2 * F (S + t) x v) - (4 * r)⁻¹ * E2| ≤ _ at m3
    rw [sub_zero] at m1 m2
    have hg : dissipation (F (S + t) x) = g x := by unfold g; rw [hmx]
    rw [hg, Fin.sum_univ_four]
    change _ ≤ 4 * l + 4 * (R⁻¹ * N) + (4 * l)⁻¹ * (fluc r (wt F S (psi 0)) t x ^ 2 + fluc r (wt F S (psi 1)) t x ^ 2 +
      fluc r (wt F S (psi 2)) t x ^ 2 + fluc r (wt F S (psi 3)) t x ^ 2) + 4 * R * (∫ v, |df F S t x v|) + g x
    linarith
  have isb : Integrable (fun x => ∑ i, b i x) (volume.restrict (cell r)) := integrable_finset_sum _ fun i _ => ib i
  have iH : Integrable H (volume.restrict (cell r)) :=
    (integrable_const _).add (((((integrable_const _).add (isb.const_mul _)).add (iu.const_mul _)).add ig).const_mul C)
  have eH : (∫ x in cell r, H x) = (4 * r) * (κ / (6 * (4 * r))) + C * ((4 * r) * (4 * l + 4 * (R⁻¹ * N)) +
      (4 * l)⁻¹ * (∑ i, ∫ x in cell r, b i x) + 4 * R * (∫ x in cell r, u x) + ∫ x in cell r, g x) := by
    unfold H
    have k0 : Integrable (fun _ : Plane => 4 * l + 4 * (R⁻¹ * N)) (volume.restrict (cell r)) := integrable_const _
    have k1 : Integrable (fun x => 4 * l + 4 * (R⁻¹ * N) + (4 * l)⁻¹ * ∑ i, b i x) (volume.restrict (cell r)) :=
      k0.add (isb.const_mul _)
    have k2 : Integrable (fun x => 4 * l + 4 * (R⁻¹ * N) + (4 * l)⁻¹ * (∑ i, b i x) + 4 * R * u x) (volume.restrict (cell r)) :=
      k1.add (iu.const_mul _)
    have k3 : Integrable (fun x => 4 * l + 4 * (R⁻¹ * N) + (4 * l)⁻¹ * (∑ i, b i x) + 4 * R * u x + g x) (volume.restrict (cell r)) :=
      k2.add ig
    rw [integral_add (integrable_const _) (k3.const_mul C), integral_const_mul, integral_add k2 ig,
      integral_add k1 (iu.const_mul _), integral_add k0 (isb.const_mul _), integral_const_mul, integral_const_mul,
      integral_finset_sum _ fun i _ => ib i, setIntegral_const, setIntegral_const, hV, smul_eq_mul, smul_eq_mul]
  have hle : dist1 r (F (S + t)) ≤ ∫ x in cell r, H x := by
    unfold dist1
    exact integral_mono_of_nonneg (ae_of_all _ fun x => integral_nonneg fun v => abs_nonneg _) iH (ae_of_all _ hpt)
  refine hle.trans ?_
  rw [eH]
  have hsb : (∑ i, ∫ x in cell r, b i x) ≤ ∑ i, a i t := Finset.sum_le_sum fun i _ => hba i
  have hgD : (∫ x in cell r, g x) = D t := rfl
  have t1 : (4 * r) * (κ / (6 * (4 * r))) = κ / 6 := by field_simp
  have t2 : C * ((4 * r) * (4 * l)) ≤ κ / 6 := by
    have : (C + 1) * ((4 * r) * (4 * l)) = κ / 6 := by unfold l; field_simp; ring
    have h : 0 ≤ (4 * r) * (4 * l) := by positivity
    nlinarith
  have t3 : C * ((4 * r) * (4 * (R⁻¹ * N))) ≤ κ / 6 := by
    have h1 : (C + 1) * ((4 * r) * (4 * (R⁻¹ * (N + 1)))) = κ / 6 := by unfold R; field_simp; ring
    have h : 0 ≤ (4 * r) * (4 * (R⁻¹ * N)) := by positivity
    have h2 : (4 * r) * (4 * (R⁻¹ * N)) ≤ (4 * r) * (4 * (R⁻¹ * (N + 1))) := by gcongr; linarith
    nlinarith
  have t4 : C * (4 * R * (∫ x in cell r, u x)) ≤ κ / 6 := by
    have h1 : (C + 1) * (4 * R * y) = κ / 6 := by unfold y; field_simp
    have h2 : 4 * R * (∫ x in cell r, u x) ≤ 4 * R * y := mul_le_mul_of_nonneg_left hu (by positivity)
    have h3 : 0 ≤ 4 * R * y := by positivity
    nlinarith
  have hs0 : 0 ≤ ∑ i, a i t := Finset.sum_nonneg fun i _ => a0 i t
  have t5 : C * ((4 * l)⁻¹ * (∑ i, ∫ x in cell r, b i x) + ∫ x in cell r, g x) ≤ κ / 6 := by
    have h1 : (4 * l)⁻¹ * (∑ i, ∫ x in cell r, b i x) + ∫ x in cell r, g x ≤ ((4 * l)⁻¹ + 1) * (5 * ε) := by
      rw [hgD]
      have q1 : (4 * l)⁻¹ * (∑ i, ∫ x in cell r, b i x) ≤ (4 * l)⁻¹ * ∑ i, a i t :=
        mul_le_mul_of_nonneg_left hsb (by positivity)
      have q2 : 0 < (4 * l)⁻¹ := by positivity
      nlinarith [mul_nonneg q2.le (D0 t), mul_le_mul_of_nonneg_left hZt' q2.le, D0 t]
    have h2 : (C + 1) * (((4 * l)⁻¹ + 1) * (8 * ε)) = κ / 6 := by unfold ε; field_simp
    have h3 : 0 ≤ ((4 * l)⁻¹ + 1) * ε := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 hC
    nlinarith [mul_nonneg hC h3]
  linarith

end OMA.Core7

end PartV8

section PartV9

namespace OMA.Core7
open Set MeasureTheory Filter InformationTheory
open scoped Topology Interval

open OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2 (rect_finite cell cellIntegral phase_slab_integrable phase_eq_prod Prof profile_at dissipation dissipation_nonneg regularizedEntropy maxwell kl_bound_on_compact entropy_nonneg entropy_upper_envelope integrated_entropy_dissipation seg_finite seg pt pt_measurable rect_integral)
open OMA.Disp
open OMA.Vel (Gs Gs_pos Gs_int Gs_mass Gs_meas E2 Gs_env env_sq_int Env env_integrable prof_env)
open private IsKinetic initialDensity kineticMode from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

noncomputable def Mst (r : ℝ) (v : Plane) : ℝ := (4 * r)⁻¹ * Gs v

set_option maxHeartbeats 1000000 in
lemma Mst_pos {r : ℝ} (hr : 0 < r) (v : Plane) : 0 < Mst r v := mul_pos (by positivity) (Gs_pos v)
set_option maxHeartbeats 1000000 in
lemma Mst_meas (r : ℝ) : Measurable (Mst r) := Gs_meas.const_mul _
set_option maxHeartbeats 1000000 in
lemma mw_pos (β : ℝ) (v : Plane) : 0 < maxwell β v := Real.exp_pos _
set_option maxHeartbeats 1000000 in
lemma mw_meas (β : ℝ) : Measurable (maxwell β) := by unfold maxwell; fun_prop
set_option maxHeartbeats 1000000 in
lemma mw_int {β : ℝ} (hβ : 0 < β) : Integrable (maxwell β) :=
  env_integrable (A := 1) hβ ⟨mw_meas β, fun v => by rw [abs_of_pos (mw_pos β v), one_mul]; rfl⟩

set_option maxHeartbeats 1000000 in
lemma prof_int {A β : ℝ} (hβ : 0 < β) : Integrable fun v : Plane => A * maxwell β v := (mw_int hβ).const_mul A

set_option maxHeartbeats 1000000 in
lemma ph_int {r A β : ℝ} (hβ : 0 < β) {f : Plane → Plane → ℝ}
    (hm : Measurable fun p : Plane × Plane => f p.1 p.2) (hf : ∀ x, Prof A β (f x)) :
    Integrable (fun p : Plane × Plane => f p.1 p.2) ((volume.restrict (cell r)).prod volume) :=
  phase_slab_integrable (prof_int hβ) hm fun x v => by rw [abs_of_nonneg ((hf x).2 v).1]; exact ((hf x).2 v).2

set_option maxHeartbeats 1000000 in
lemma ratio {A β : ℝ} {f : Plane → ℝ} (hf : Prof A β f) (v : Plane) : f v / maxwell β v ∈ Icc 0 A :=
  ⟨div_nonneg (hf.2 v).1 (mw_pos β v).le, (div_le_iff₀ (mw_pos β v)).mpr (hf.2 v).2⟩

set_option maxHeartbeats 1000000 in
lemma ent_int {r A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) {f : Plane → Plane → ℝ}
    (hm : Measurable fun p : Plane × Plane => f p.1 p.2) (hf : ∀ x, Prof A β (f x)) :
    Integrable (fun p : Plane × Plane => maxwell β p.2 * klFun (f p.1 p.2 / maxwell β p.2 + 0))
      ((volume.restrict (cell r)).prod volume) := by
  obtain ⟨C, hC, hkl⟩ := kl_bound_on_compact hA
  refine phase_slab_integrable (H := fun x v => maxwell β v * klFun (f x v / maxwell β v + 0)) ((mw_int hβ).const_mul C)
    (((mw_meas β).comp measurable_snd).mul (measurable_klFun.comp ((hm.div ((mw_meas β).comp measurable_snd)).add_const 0)))
    fun x v => ?_
  rw [abs_mul, abs_of_pos (mw_pos β v), mul_comm C, add_zero]
  exact mul_le_mul_of_nonneg_left (hkl _ (ratio (hf x) v)) (mw_pos β v).le

set_option maxHeartbeats 1000000 in
lemma ent_upper {r A β : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hβ : 0 < β) (hM : Prof A β (Mst r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ f : Plane → Plane → ℝ, (Measurable fun p : Plane × Plane => f p.1 p.2) → (∀ x, Prof A β (f x)) →
      dist1 r f ≤ κ → regularizedEntropy r β 0 f ≤ regularizedEntropy r β 0 (fun _ => Mst r) + ε := by
  haveI : IsFiniteMeasure (volume.restrict (cell r)) := rect_finite r
  obtain ⟨C, hC, hkl⟩ := kl_bound_on_compact hA
  let W := ∫ p : Plane × Plane, maxwell β p.2 ∂((volume.restrict (cell r)).prod volume)
  have hW : 0 ≤ W := integral_nonneg fun p => (mw_pos β p.2).le
  let e := ε / 2 / (W + 1)
  have he : 0 < e := by positivity
  have huc : UniformContinuousOn klFun (Icc 0 A) :=
    isCompact_Icc.uniformContinuousOn_of_continuous continuous_klFun.continuousOn
  obtain ⟨d, hd, hdd⟩ := Metric.uniformContinuousOn_iff.mp huc e he
  let L := 2 * C / d
  have hL : 0 ≤ L := by positivity
  have hlip (y z : ℝ) (hy : y ∈ Icc 0 A) (hz : z ∈ Icc 0 A) : klFun y ≤ klFun z + e + L * |y - z| := by
    by_cases h : |y - z| < d
    · have := hdd y hy z hz h
      rw [Real.dist_eq] at this
      have h2 := (abs_lt.mp this).2
      have h3 : 0 ≤ L * |y - z| := by positivity
      linarith
    · have h1 := (abs_le.mp (hkl y hy)).2
      have h2 := (abs_le.mp (hkl z hz)).1
      have h3 : 2 * C ≤ L * |y - z| := by
        calc 2 * C = L * d := by unfold L; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (not_lt.mp h) hL
      linarith
  refine ⟨ε / 2 / (L + 1), by positivity, fun f hm hf hdist => ?_⟩
  have hMm : Measurable fun p : Plane × Plane => Mst r p.2 := (Mst_meas r).comp measurable_snd
  have i1 := ent_int (r := r) hA hβ hm hf
  have i2 := ent_int (r := r) (f := fun _ => Mst r) hA hβ hMm fun _ => hM
  have i3 : Integrable (fun p : Plane × Plane => maxwell β p.2) ((volume.restrict (cell r)).prod volume) :=
    (mw_int hβ).comp_snd _
  have i4 : Integrable (fun p : Plane × Plane => |f p.1 p.2 - Mst r p.2|) ((volume.restrict (cell r)).prod volume) :=
    ((ph_int hβ hm hf).sub (ph_int (f := fun _ => Mst r) hβ hMm fun _ => hM)).abs
  have hpt (p : Plane × Plane) : maxwell β p.2 * klFun (f p.1 p.2 / maxwell β p.2 + 0) ≤
      maxwell β p.2 * klFun (Mst r p.2 / maxwell β p.2 + 0) + (e * maxwell β p.2 + L * |f p.1 p.2 - Mst r p.2|) := by
    have hp := mw_pos β p.2
    simp only [add_zero]
    have h := mul_le_mul_of_nonneg_left (hlip _ _ (ratio (hf p.1) p.2) (ratio hM p.2)) hp.le
    have e1 : maxwell β p.2 * |f p.1 p.2 / maxwell β p.2 - Mst r p.2 / maxwell β p.2| = |f p.1 p.2 - Mst r p.2| := by
      rw [← sub_div, abs_div, abs_of_pos hp]; field_simp
    calc _ ≤ _ := h
      _ = maxwell β p.2 * klFun (Mst r p.2 / maxwell β p.2) + (e * maxwell β p.2 +
        L * (maxwell β p.2 * |f p.1 p.2 / maxwell β p.2 - Mst r p.2 / maxwell β p.2|)) := by ring
      _ = _ := by rw [e1]
  have hI := integral_mono i1 (i2.add ((i3.const_mul e).add (i4.const_mul L))) hpt
  have hE : (∫ p : Plane × Plane, (maxwell β p.2 * klFun (Mst r p.2 / maxwell β p.2 + 0) + (e * maxwell β p.2 + L * |f p.1 p.2 - Mst r p.2|))
      ∂((volume.restrict (cell r)).prod volume)) = regularizedEntropy r β 0 (fun _ => Mst r) + (e * W + L * dist1 r f) := by
    have j : Integrable (fun p : Plane × Plane => e * maxwell β p.2 + L * |f p.1 p.2 - Mst r p.2|) ((volume.restrict (cell r)).prod volume) :=
      (i3.const_mul e).add (i4.const_mul L)
    rw [integral_add i2 j, integral_add (i3.const_mul e) (i4.const_mul L), integral_const_mul, integral_const_mul,
      integral_prod _ i4, integral_prod _ i2]
    rfl
  have h1 : regularizedEntropy r β 0 f ≤ regularizedEntropy r β 0 (fun _ => Mst r) + (e * W + L * dist1 r f) := by
    unfold regularizedEntropy
    rw [phase_eq_prod i1]
    exact hI.trans_eq hE
  have h2 : e * W ≤ ε / 2 := by
    unfold e; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h3 : L * dist1 r f ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left hdist hL).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

set_option maxHeartbeats 1000000 in
lemma kl_shift {f m M : ℝ} (hf : 0 ≤ f) (hm : 0 < m) (hM : 0 < M) :
    m * klFun (f / m + 0) = m * klFun (M / m + 0) + M * klFun (f / M) + (f - M) * Real.log (M / m) := by
  simp only [add_zero, klFun_apply]
  have h1 : m * (f / m * Real.log (f / m) + 1 - f / m) = f * Real.log (f / m) + m - f := by field_simp
  have h2 : m * (M / m * Real.log (M / m) + 1 - M / m) = M * Real.log (M / m) + m - M := by field_simp
  have h3 : M * (f / M * Real.log (f / M) + 1 - f / M) = f * Real.log (f / M) + M - f := by field_simp
  rw [h1, h2, h3]
  rcases hf.eq_or_lt with h | h
  · rw [← h]; ring
  · rw [Real.log_div h.ne' hm.ne', Real.log_div h.ne' hM.ne', Real.log_div hM.ne' hm.ne']; ring

set_option maxHeartbeats 1000000 in
lemma sq_prof_int {A β : ℝ} (hβ : 0 < β) : Integrable fun v : Plane => ‖v‖ ^ 2 * (A * maxwell β v) := by
  have : Env |A| β fun v => A * maxwell β v :=
    ⟨(mw_meas β).const_mul A, fun v => by rw [abs_mul, abs_of_pos (mw_pos β v)]; rfl⟩
  exact env_sq_int hβ this

set_option maxHeartbeats 1000000 in
/-- Relative entropy identity and `L¹` control. -/
lemma ent_lower {r A β : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hβ : 0 < β) (hM : Prof A β (Mst r))
    {f : Plane → Plane → ℝ} (hm : Measurable fun p : Plane × Plane => f p.1 p.2) (hf : ∀ x, Prof A β (f x))
    (h1 : cellIntegral r f = 1) (h2 : cellIntegral r (fun x v => ‖v‖ ^ 2 * f x v) = E2) :
    dist1 r f ^ 2 ≤ (regularizedEntropy r β 0 f - regularizedEntropy r β 0 (fun _ => Mst r)) * 4 := by
  haveI : IsFiniteMeasure (volume.restrict (cell r)) := rect_finite r
  have hV := cell_vol hr
  have hMm : Measurable fun p : Plane × Plane => Mst r p.2 := (Mst_meas r).comp measurable_snd
  let μ := (volume.restrict (cell r)).prod (volume : Measure Plane)
  have i1 := ent_int (r := r) hA hβ hm hf
  have i2 := ent_int (r := r) (f := fun _ => Mst r) hA hβ hMm fun _ => hM
  have i3 := ph_int (r := r) hβ hm hf
  have i4 := ph_int (r := r) (f := fun _ => Mst r) hβ hMm fun _ => hM
  have hsq (g : Plane → Plane → ℝ) (hgm : Measurable fun p : Plane × Plane => g p.1 p.2) (hg : ∀ x, Prof A β (g x)) :
      Integrable (fun p : Plane × Plane => ‖p.2‖ ^ 2 * g p.1 p.2) μ :=
    phase_slab_integrable (H := fun x v => ‖v‖ ^ 2 * g x v) (sq_prof_int (A := A) hβ)
      ((measurable_snd.norm.pow_const 2).mul hgm) fun x v => by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) ((hg x).2 v).1)]
        exact mul_le_mul_of_nonneg_left ((hg x).2 v).2 (sq_nonneg _)
  have i5 := hsq f hm hf
  have i6 := hsq (fun _ => Mst r) hMm fun _ => hM
  let α := Real.log ((4 * r)⁻¹ * (2 * Real.pi)⁻¹)
  have hlog (v : Plane) : Real.log (Mst r v / maxwell β v) = α + (β - 1 / 2) * ‖v‖ ^ 2 := by
    have hc : 0 < (4 * r)⁻¹ * (2 * Real.pi)⁻¹ := by positivity
    have : Mst r v / maxwell β v = (4 * r)⁻¹ * (2 * Real.pi)⁻¹ * Real.exp ((β - 1 / 2) * ‖v‖ ^ 2) := by
      rw [div_eq_iff (mw_pos β v).ne']
      unfold Mst Gs maxwell
      rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add, ← mul_assoc]
      congr 2; ring
    rw [this, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hpt (p : Plane × Plane) : Mst r p.2 * klFun (f p.1 p.2 / Mst r p.2) =
      maxwell β p.2 * klFun (f p.1 p.2 / maxwell β p.2 + 0) - maxwell β p.2 * klFun (Mst r p.2 / maxwell β p.2 + 0) -
        (α * (f p.1 p.2 - Mst r p.2) + (β - 1 / 2) * (‖p.2‖ ^ 2 * f p.1 p.2 - ‖p.2‖ ^ 2 * Mst r p.2)) := by
    rw [kl_shift ((hf p.1).2 p.2).1 (mw_pos β p.2) (Mst_pos hr p.2), hlog]; ring
  have k1 : Integrable (fun p : Plane × Plane => α * (f p.1 p.2 - Mst r p.2)) μ := (i3.sub i4).const_mul α
  have k2 : Integrable (fun p : Plane × Plane => (β - 1 / 2) * (‖p.2‖ ^ 2 * f p.1 p.2 - ‖p.2‖ ^ 2 * Mst r p.2)) μ :=
    (i5.sub i6).const_mul _
  have k3 : Integrable (fun p : Plane × Plane => maxwell β p.2 * klFun (f p.1 p.2 / maxwell β p.2 + 0) -
      maxwell β p.2 * klFun (Mst r p.2 / maxwell β p.2 + 0)) μ := i1.sub i2
  have k4 : Integrable (fun p : Plane × Plane => α * (f p.1 p.2 - Mst r p.2) +
      (β - 1 / 2) * (‖p.2‖ ^ 2 * f p.1 p.2 - ‖p.2‖ ^ 2 * Mst r p.2)) μ := k1.add k2
  have iH : Integrable (fun p : Plane × Plane => Mst r p.2 * klFun (f p.1 p.2 / Mst r p.2)) μ := by
    simp_rw [hpt]; exact k3.sub k4
  have c1 : (∫ p : Plane × Plane, f p.1 p.2 ∂μ) = 1 := (phase_eq_prod i3).symm.trans h1
  have c2 : (∫ p : Plane × Plane, Mst r p.2 ∂μ) = 1 := by
    refine (phase_eq_prod (H := fun _ => Mst r) i4).symm.trans ?_
    unfold cellIntegral Mst
    change (∫ _x in cell r, ∫ v : Plane, (4 * r)⁻¹ * Gs v) = 1
    rw [integral_const_mul, Gs_mass, setIntegral_const, hV, smul_eq_mul]; field_simp
  have c3 : (∫ p : Plane × Plane, ‖p.2‖ ^ 2 * f p.1 p.2 ∂μ) = E2 :=
    (phase_eq_prod (H := fun x v => ‖v‖ ^ 2 * f x v) i5).symm.trans h2
  have c4 : (∫ p : Plane × Plane, ‖p.2‖ ^ 2 * Mst r p.2 ∂μ) = E2 := by
    refine (phase_eq_prod (H := fun _ v => ‖v‖ ^ 2 * Mst r v) i6).symm.trans ?_
    unfold cellIntegral Mst
    have : (∫ v : Plane, ‖v‖ ^ 2 * ((4 * r)⁻¹ * Gs v)) = (4 * r)⁻¹ * E2 := by
      unfold E2; rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun v => by (try dsimp only); ring)
    change (∫ _x in cell r, ∫ v : Plane, ‖v‖ ^ 2 * ((4 * r)⁻¹ * Gs v)) = E2
    rw [this, setIntegral_const, hV, smul_eq_mul]; field_simp
  have hId : (∫ p : Plane × Plane, Mst r p.2 * klFun (f p.1 p.2 / Mst r p.2) ∂μ) =
      regularizedEntropy r β 0 f - regularizedEntropy r β 0 (fun _ => Mst r) := by
    simp_rw [hpt]
    rw [integral_sub k3 k4, integral_sub i1 i2, integral_add k1 k2, integral_const_mul, integral_const_mul,
      integral_sub i3 i4, integral_sub i5 i6, c1, c2, c3, c4]
    unfold regularizedEntropy
    rw [phase_eq_prod i1, phase_eq_prod (H := fun _ v => maxwell β v * klFun (Mst r v / maxwell β v + 0)) i2]
    ring
  have hl := OMA.KineticWindow.l1_sq_le_relative_entropy (μ := μ) (f := fun p => f p.1 p.2) (g := fun p => Mst r p.2)
    (fun p => ((hf p.1).2 p.2).1) (fun p => Mst_pos hr p.2) i3 i4 iH
  rw [hId, c1, c2] at hl
  have hd : dist1 r f = ∫ p : Plane × Plane, |f p.1 p.2 - Mst r p.2| ∂μ := by
    have i7 : Integrable (fun p : Plane × Plane => |f p.1 p.2 - Mst r p.2|) μ := (i3.sub i4).abs
    rw [integral_prod _ i7]; rfl
  rw [hd]
  exact hl.trans_eq (by norm_num)

set_option maxHeartbeats 1000000 in
lemma mode_bd {r A β : ℝ} (hr : 0 < r) (hβ : 0 < β) (hM : Prof A β (Mst r)) (k : ℕ)
    {f : Plane → Plane → ℝ} (hm : Measurable fun p : Plane × Plane => f p.1 p.2) (hf : ∀ x, Prof A β (f x)) :
    |kineticMode r k f| ≤ dist1 r f := by
  haveI : IsFiniteMeasure (volume.restrict (cell r)) := rect_finite r
  haveI := seg_finite 1; haveI := seg_finite r
  have hMm : Measurable fun p : Plane × Plane => Mst r p.2 := (Mst_meas r).comp measurable_snd
  let w : ℝ := (2 * (k : ℝ) + 1) * (Real.pi / 2)
  let s (x : Plane) := Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * x 0))
  have hs (x : Plane) : |s x| ≤ 1 := Real.abs_sin_le_one _
  have i3 := ph_int (r := r) hβ hm hf
  have i4 := ph_int (r := r) (f := fun _ => Mst r) hβ hMm fun _ => hM
  have i5 := (i3.sub i4).abs
  have hz : (∫ x in cell r, s x) = 0 := by
    unfold cell
    rw [rect_integral]
    have e : (fun z : ℝ × ℝ => s (pt z.1 z.2)) = fun z => Real.sin (w * z.1) * (1 : ℝ) := by
      funext z; simp only [s, w, pt, PiLp.toLp_apply, Matrix.cons_val_zero, mul_one]; congr 1; ring
    rw [e, integral_prod_mul (fun y => Real.sin (w * y)) (fun _ => (1 : ℝ)), seg_iv zero_le_one]
    have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) (fun y => Real.sin (w * y))
    simp only [mul_neg, Real.sin_neg, intervalIntegral.integral_neg, neg_neg] at h
    have : (∫ y in (-1 : ℝ)..1, Real.sin (w * y)) = 0 := by linarith
    rw [this, zero_mul]
  have hfi (x : Plane) : Integrable (f x) := env_integrable hβ (prof_env (hf x))
  have hMi : Integrable (Mst r) := Gs_int.const_mul _
  have hMs : (∫ v, Mst r v) = (4 * r)⁻¹ := by unfold Mst; rw [integral_const_mul, Gs_mass, mul_one]
  have e1 (x : Plane) : (∫ v, s x * f x v) = s x * (∫ v, (f x v - Mst r v)) + (4 * r)⁻¹ * s x := by
    rw [integral_const_mul, integral_sub (hfi x) hMi, hMs]; ring
  have i6 : Integrable (fun x => ∫ v, (f x v - Mst r v)) (volume.restrict (cell r)) := (i3.sub i4).integral_prod_left
  have hsm : Measurable s := by simp only [s]; fun_prop
  have i7 : Integrable (fun x => s x * ∫ v, (f x v - Mst r v)) (volume.restrict (cell r)) :=
    i6.norm.mono' (hsm.aestronglyMeasurable.mul i6.aestronglyMeasurable) (ae_of_all _ fun x => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hs x))
  have i8 : Integrable s (volume.restrict (cell r)) :=
    (integrable_const (1 : ℝ)).mono' hsm.aestronglyMeasurable (ae_of_all _ hs)
  have e2 : kineticMode r k f = ∫ x in cell r, s x * ∫ v, (f x v - Mst r v) := by
    change (∫ x in cell r, ∫ v, s x * f x v) = _
    simp_rw [e1]
    rw [integral_add i7 (i8.const_mul _), integral_const_mul, hz, mul_zero, add_zero]
  rw [e2, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (g := fun x => ∫ v, |f x v - Mst r v|) i5.integral_prod_left (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hs x)).trans (norm_integral_le_integral_norm _)

set_option maxHeartbeats 1000000 in
lemma kin_mono {r c A β A' β' : ℝ} {F : ℝ → Plane → Plane → ℝ} (hA : A ≤ A') (hA' : 0 ≤ A') (hβ : β' ≤ β)
    (hF : IsKinetic r c A β F) : IsKinetic r c A' β' F :=
  ⟨hF.1, hF.2.1, fun t ht x v => (hF.2.2.1 t ht x v).trans
    ((mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hβ (sq_nonneg ‖v‖)])) hA')), hF.2.2.2⟩

set_option maxHeartbeats 2000000 in
theorem main : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  apply OMA.KineticWindow.window_decay_equiv.mpr
  intro r cMin cMax hr hcMin hcMax k η A₀ β₀ ℓ hη hβ₀ hℓ _
  let A := |A₀| + (4 * r)⁻¹ * (2 * Real.pi)⁻¹
  let β := min β₀ (1 / 2)
  have hβ : 0 < β := lt_min hβ₀ (by norm_num)
  have hA : 0 < A := by positivity
  have hMP : Prof A β (Mst r) := by
    refine ⟨Mst_meas r, fun v => ⟨(Mst_pos hr v).le, ?_⟩⟩
    unfold Mst Gs
    rw [← mul_assoc]
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hA.le
    · unfold A; linarith [abs_nonneg A₀]
    · nlinarith [mul_le_mul_of_nonneg_right (min_le_right β₀ (1 / 2)) (sq_nonneg ‖v‖)]
  obtain ⟨κ, hκ, hup⟩ := ent_upper hr hA.le hβ hMP (show 0 < η ^ 2 / 4 by positivity)
  have hcM : 0 < cMax := hcMin.trans_le hcMax
  obtain ⟨M, hM, δ, hδ, hcore⟩ := core_claim hr hcM.le hA hβ hκ
  obtain ⟨B, hB⟩ := entropy_upper_envelope r hA.le hβ
  let δ' := cMin * δ / 2
  have hδ' : 0 < δ' := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (B / δ')
  let m : ℕ := n + 1
  have hm0 : 0 < m := by omega
  have hm : B / δ' ≤ (m : ℝ) := hn.trans (by exact_mod_cast Nat.le_succ n)
  have hm' := (div_le_iff₀ hδ').mp hm
  refine ⟨m * M, by positivity, ?_⟩
  intro c hc F hF₀ S T hS hlen
  have hF : IsKinetic r c A β F := kin_mono ((le_abs_self A₀).trans (by unfold A; linarith [show 0 < (4 * r)⁻¹ * (2 * Real.pi)⁻¹ by positivity])) hA.le (min_le_left _ _) hF₀
  have hc0 : 0 < c := hcMin.trans_le hc.1
  let E (t : ℝ) := regularizedEntropy r β 0 (F t)
  let e₀ := regularizedEntropy r β 0 (fun _ => Mst r)
  have hEm (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : E b ≤ E a := by
    have hs := integrated_entropy_dissipation hr hc0.le hβ hF ha hab
    have hd : 0 ≤ ∫ t in a..b, ∫ x in cell r, dissipation (F t x) :=
      intervalIntegral.integral_nonneg hab fun _ _ => integral_nonneg fun x => dissipation_nonneg _
    change 2 * (E b - E a) + _ ≤ 0 at hs
    linarith only [hs, mul_nonneg hc0.le hd]
  have hstep (j : ℕ) (hj : E (M * j) - E (M * ((j : ℝ) + 1)) ≤ δ') : E (M * ((j : ℝ) + 1)) ≤ e₀ + η ^ 2 / 4 := by
    have hj0 : 0 ≤ M * (j : ℝ) := by positivity
    have he : M * ((j : ℝ) + 1) = M * j + M := by ring
    have hle : M * (j : ℝ) ≤ M * j + M := by linarith
    have hs := integrated_entropy_dissipation hr hc0.le hβ hF hj0 hle
    change 2 * (E (M * j + M) - E (M * j)) + _ ≤ 0 at hs
    rw [he] at hj ⊢
    have hd : (∫ t in (M * (j : ℝ))..(M * j + M), ∫ x in cell r, dissipation (F t x)) ≤ δ := by
      apply le_of_mul_le_mul_left _ hc0
      have := mul_le_mul_of_nonneg_right hc.1 hδ.le
      have h2 : 2 * δ' = cMin * δ := by unfold δ'; ring
      linarith
    obtain ⟨t, ht, hdt⟩ := hcore c ⟨hc0.le, hc.2⟩ F hF _ hj0 hd
    have ht0 : 0 ≤ t := hj0.trans ht.1
    exact (hEm t _ ht0 ht.2).trans (hup (F t) (F_meas hF) (profile_at hF t ht0) hdt)
  have hbd := OMA.KineticWindow.bounded_descent (E := fun t => E (M * t)) (B := B) (ρ := e₀ + η ^ 2 / 4) hδ' hm0 hm'
    (hB _ (profile_at hF _ (by simp))) (fun t ht => entropy_nonneg _ _ (hF.2.1 _ (by positivity)))
    (fun a ha b _ hab => hEm _ _ (mul_nonneg hM.le ha) (mul_le_mul_of_nonneg_left hab hM.le)) hstep
  have hST : S ≤ T := by linarith
  rw [← hlen, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hST)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [uIoc_of_le hST] at ht
  have htS : m * M ≤ t := hS.trans ht.1.le
  have ht0 : 0 ≤ t := le_trans (by positivity) htS
  have h1 := hbd (t / M) ((le_div_iff₀ hM).mpr htS)
  have h1' : E t ≤ e₀ + η ^ 2 / 4 := by
    have e : M * (t / M) = t := by field_simp
    rwa [e] at h1
  have h2 := ent_lower hr hA.le hβ hMP (F_meas hF) (profile_at hF t ht0) (cell_mass hr hβ hF ht0) (cell_energy hr hβ hF ht0)
  have h3 : dist1 r (F t) ^ 2 ≤ η ^ 2 := by
    refine h2.trans ?_
    change (E t - e₀) * 4 ≤ _
    linarith
  rw [Real.norm_eq_abs]
  exact (mode_bd hr hβ hMP k (F_meas hF) (profile_at hF t ht0)).trans (abs_le_of_sq_le_sq' h3 hη.le).2

end OMA.Core7

end PartV9

theorem OMA.solution : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 :=
  OMA.Core7.main

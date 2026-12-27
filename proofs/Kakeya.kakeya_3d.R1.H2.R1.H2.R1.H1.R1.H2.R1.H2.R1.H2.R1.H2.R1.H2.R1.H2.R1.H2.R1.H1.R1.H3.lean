import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Narrow step at every scale d ^ sigma: anisotropic dilation of one cell of the tree (dir_facts, cell), few cells through
-- each point by stickiness and the convex condition for a thin slab (slab), and summation over the cells with a
-- large shaded mass. The dilation keeps the convex condition, because its determinant is 512 r ^ 2.

namespace OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3

open MeasureTheory Metric Module
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1 (mem_tube sum_volume_le)
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 (tube_vol inner3 small_pow fin_facts mass_real kt_use)

/-- Anisotropic dilation: expansion by `1 / (8 r)` across `v₀`, contraction by `1 / 8` along `v₀`. -/
noncomputable def D (v₀ : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) (x : (EuclideanSpace ℝ (Fin 3))) : (EuclideanSpace ℝ (Fin 3)) :=
  (1 / 8 : ℝ) • (r⁻¹ • x + ((1 - r⁻¹) * inner ℝ v₀ x) • v₀)

/-- The inverse dilation, as a linear map. -/
noncomputable def G (v₀ : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)) where
  toFun y := (8 : ℝ) • (r • y + ((1 - r) * inner ℝ v₀ y) • v₀)
  map_add' x y := by rw [inner_add_right]; module
  map_smul' t x := by rw [real_inner_smul_right, RingHom.id_apply]; module

theorem G_apply (v₀ : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) (y : (EuclideanSpace ℝ (Fin 3))) :
    G v₀ r y = (8 : ℝ) • (r • y + ((1 - r) * inner ℝ v₀ y) • v₀) := rfl

theorem D_add (v₀ : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) (x y : (EuclideanSpace ℝ (Fin 3))) : D v₀ r (x + y) = D v₀ r x + D v₀ r y := by
  simp only [D]; rw [inner_add_right]; module

theorem D_smul (v₀ : (EuclideanSpace ℝ (Fin 3))) (r t : ℝ) (x : (EuclideanSpace ℝ (Fin 3))) : D v₀ r (t • x) = t • D v₀ r x := by
  simp only [D]; rw [real_inner_smul_right]; module

theorem D_sub (v₀ : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) (x y : (EuclideanSpace ℝ (Fin 3))) : D v₀ r (x - y) = D v₀ r x - D v₀ r y := by
  simp only [D]; rw [inner_sub_right]; module

theorem inner_self_one {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) : inner ℝ v₀ v₀ = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, h0, one_pow]

theorem D_G {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (y : (EuclideanSpace ℝ (Fin 3))) : D v₀ r (G v₀ r y) = y := by
  rw [G_apply, D_smul, D_add, D_smul, D_smul]
  simp only [D]
  rw [inner_self_one h0]
  match_scalars <;> field_simp <;> ring

theorem G_D {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (x : (EuclideanSpace ℝ (Fin 3))) : G v₀ r (D v₀ r x) = x := by
  rw [G_apply]
  simp only [D]
  rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_self_one h0]
  match_scalars <;> field_simp <;> ring

theorem G_det {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) (r : ℝ) : LinearMap.det (G v₀ r) = 512 * r ^ 2 := by
  have hs : v₀ 0 * v₀ 0 + v₀ 1 * v₀ 1 + v₀ 2 * v₀ 2 = 1 := by
    rw [← inner3, inner_self_one h0]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (G v₀ r) =
      Matrix.of fun i j => 8 * (r * (if i = j then 1 else 0) + (1 - r) * v₀ j * v₀ i) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [G_apply, EuclideanSpace.inner_single_right, PiLp.single_apply]
    split_ifs <;> ring
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, hM, Matrix.det_fin_three]
  simp
  linear_combination (512 * r ^ 2 * (1 - r)) * hs

theorem D_norm {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (x : (EuclideanSpace ℝ (Fin 3))) :
    ‖D v₀ r x‖ ≤ ‖x‖ / (8 * r) ∧
      ‖x‖ ^ 2 - inner ℝ v₀ x ^ 2 ≤ (8 * r * ‖D v₀ r x‖) ^ 2 := by
  have e : D v₀ r x = (1 / (8 * r)) • (x - ((1 - r) * inner ℝ v₀ x) • v₀) := by
    simp only [D]
    match_scalars <;> field_simp
    ring
  have h1 : ‖x - ((1 - r) * inner ℝ v₀ x) • v₀‖ ^ 2 = ‖x‖ ^ 2 - (1 - r ^ 2) * inner ℝ v₀ x ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, h0, real_inner_smul_right, real_inner_comm, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have h2 : ‖D v₀ r x‖ = ‖x - ((1 - r) * inner ℝ v₀ x) • v₀‖ / (8 * r) := by
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  have hq := sq_nonneg (inner ℝ v₀ x)
  constructor
  · rw [h2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h1]
    nlinarith [mul_nonneg (show 0 ≤ 1 - r ^ 2 by nlinarith) hq]
  · rw [h2, mul_div_cancel₀ _ (by positivity), h1]
    nlinarith [mul_nonneg (sq_nonneg r) hq]

/-- Normalisation. -/
noncomputable def nz (e : (EuclideanSpace ℝ (Fin 3))) : (EuclideanSpace ℝ (Fin 3)) := ‖e‖⁻¹ • e

theorem nz_norm {e : (EuclideanSpace ℝ (Fin 3))} (h : 0 < ‖e‖) : ‖nz e‖ = 1 := by
  rw [nz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']

theorem nz_smul {t : ℝ} (ht : 0 < t) (e : (EuclideanSpace ℝ (Fin 3))) : nz (t • e) = nz e := by
  rw [nz, nz, norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul]
  congr 1
  field_simp

theorem nz_unit {e : (EuclideanSpace ℝ (Fin 3))} (h : ‖e‖ = 1) : nz e = e := by
  rw [nz, h, inv_one, one_smul]

theorem nz_near {e v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) (he : ‖e - v₀‖ ≤ 1 / 32) : ‖nz e - v₀‖ ≤ 1 / 10 := by
  have h1 : |‖e‖ - 1| ≤ 1 / 32 := by
    have := (abs_norm_sub_norm_le e v₀).trans he; rwa [h0] at this
  have hp : 0 < ‖e‖ := by linarith [(abs_le.mp h1).1]
  have h2 : ‖nz e - e‖ ≤ 1 / 32 := by
    have : nz e - e = (‖e‖⁻¹ - 1) • e := by rw [nz]; module
    rw [this, norm_smul, Real.norm_eq_abs, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul,
      inv_mul_cancel₀ hp.ne', one_mul, abs_sub_comm]
    exact h1
  have := norm_sub_le_norm_sub_add_norm_sub (nz e) e v₀
  linarith

theorem nz_upper {e f v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) (he : ‖e - v₀‖ ≤ 1 / 32) (hf : ‖f - v₀‖ ≤ 1 / 32) :
    ‖nz e - nz f‖ ≤ 3 * ‖e - f‖ := by
  have h1 : |‖e‖ - 1| ≤ 1 / 32 := by
    have := (abs_norm_sub_norm_le e v₀).trans he; rwa [h0] at this
  have h2 : |‖f‖ - 1| ≤ 1 / 32 := by
    have := (abs_norm_sub_norm_le f v₀).trans hf; rwa [h0] at this
  have hp : 0 < ‖e‖ := by linarith [(abs_le.mp h1).1]
  have hq : 0 < ‖f‖ := by linarith [(abs_le.mp h2).1]
  have h3 : ‖e‖ • (nz e - nz f) = (e - f) + ((‖f‖ - ‖e‖) * ‖f‖⁻¹) • f := by
    simp only [nz]
    match_scalars <;> field_simp
    ring
  have h4 : ‖e‖ * ‖nz e - nz f‖ ≤ 2 * ‖e - f‖ := by
    have h5 := congrArg norm h3
    rw [norm_smul, norm_norm] at h5
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ hq.ne', mul_one,
      Real.norm_eq_abs, abs_sub_comm]
    linarith [abs_norm_sub_norm_le e f]
  nlinarith [(abs_le.mp h1).1, norm_nonneg (nz e - nz f), norm_nonneg (e - f)]

theorem nz_lower {e f v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) (he : ‖e - v₀‖ ≤ 1 / 32) (hf : ‖f - v₀‖ ≤ 1 / 32)
    (hq : |inner ℝ v₀ (e - f)| ≤ ‖e - f‖ / 16) : ‖e - f‖ / 2 ≤ ‖nz e - nz f‖ := by
  have h1 : |‖e‖ - 1| ≤ 1 / 32 := by
    have := (abs_norm_sub_norm_le e v₀).trans he; rwa [h0] at this
  have h2 : |‖f‖ - 1| ≤ 1 / 32 := by
    have := (abs_norm_sub_norm_le f v₀).trans hf; rwa [h0] at this
  rw [abs_le] at h1 h2
  have hp : 0 < ‖e‖ := by linarith
  have hq' : 0 < ‖f‖ := by linarith
  have k1 : (‖e‖ - ‖f‖) * (‖e‖ + ‖f‖) = inner ℝ (e + f) (e - f) := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm e f]
    ring
  have k2 : inner ℝ (e + f) (e - f) = 2 * inner ℝ v₀ (e - f) +
      inner ℝ ((e - v₀) + (f - v₀)) (e - f) := by
    rw [← real_inner_smul_left, ← inner_add_left]
    congr 1
    module
  have k3 : |inner ℝ (e + f) (e - f)| ≤ 3 / 16 * ‖e - f‖ := by
    rw [k2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := abs_real_inner_le_norm ((e - v₀) + (f - v₀)) (e - f)
    have h3 := norm_add_le (e - v₀) (f - v₀)
    nlinarith [norm_nonneg (e - f)]
  rw [← k1, abs_mul, abs_of_pos (by linarith : 0 < ‖e‖ + ‖f‖)] at k3
  have k4 : |‖e‖ - ‖f‖| ≤ ‖e - f‖ / 8 := by
    nlinarith [abs_nonneg (‖e‖ - ‖f‖), norm_nonneg (e - f)]
  have h3 : e - f = ‖e‖ • (nz e - nz f) + ((‖e‖ - ‖f‖) * ‖f‖⁻¹) • f := by
    simp only [nz]
    match_scalars <;> field_simp
    ring
  have h5 : ‖e - f‖ ≤ ‖e‖ * ‖nz e - nz f‖ + |‖e‖ - ‖f‖| := by
    conv_lhs => rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_norm, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc,
      inv_mul_cancel₀ hq'.ne', mul_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg (nz e - nz f)]

/-- The direction map of the rescaling and its properties in a small cap. -/
theorem dir_facts {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∀ v : (EuclideanSpace ℝ (Fin 3)), ‖v‖ = 1 → ‖v - v₀‖ ≤ r / 32 →
      0 < ‖D v₀ r v‖ ∧ ‖D v₀ r v‖ ≤ 1 ∧ ‖nz (D v₀ r v) - v₀‖ ≤ 1 / 10 ∧
        nz (G v₀ r (nz (D v₀ r v))) = v) ∧
    ∀ v w : (EuclideanSpace ℝ (Fin 3)), ‖v‖ = 1 → ‖w‖ = 1 → ‖v - v₀‖ ≤ r / 32 → ‖w - v₀‖ ≤ r / 32 →
      ‖nz (D v₀ r v) - nz (D v₀ r w)‖ ≤ 3 * (‖v - w‖ / r) ∧
      ‖v - w‖ / (8 * r) ≤ ‖nz (D v₀ r v) - nz (D v₀ r w)‖ := by
  have hD0 : (8 : ℝ) • D v₀ r v₀ = v₀ := by
    simp only [D]
    rw [inner_self_one h0]
    match_scalars
    field_simp
    ring
  have hn : ∀ v : (EuclideanSpace ℝ (Fin 3)), nz ((8 : ℝ) • D v₀ r v) = nz (D v₀ r v) := fun v => nz_smul (by norm_num) _
  have hsub : ∀ v w : (EuclideanSpace ℝ (Fin 3)), ‖(8 : ℝ) • D v₀ r v - (8 : ℝ) • D v₀ r w‖ = 8 * ‖D v₀ r (v - w)‖ := by
    intro v w
    rw [← smul_sub, ← D_sub, norm_smul]
    norm_num
  have hnear : ∀ v : (EuclideanSpace ℝ (Fin 3)), ‖v - v₀‖ ≤ r / 32 → ‖(8 : ℝ) • D v₀ r v - v₀‖ ≤ 1 / 32 := by
    intro v hv
    have h1 := hsub v v₀
    rw [hD0] at h1
    rw [h1]
    have h2 := (D_norm h0 hr hr1 (v - v₀)).1
    have h3 : ‖v - v₀‖ / (8 * r) ≤ (r / 32) / (8 * r) := by gcongr
    have h4 : (r / 32) / (8 * r) = 1 / 256 := by field_simp; norm_num
    linarith
  constructor
  · intro v hv hvv
    have h1 := hnear v hvv
    have h2 : |‖(8 : ℝ) • D v₀ r v‖ - 1| ≤ 1 / 32 := by
      have := (abs_norm_sub_norm_le _ _).trans h1; rwa [h0] at this
    rw [norm_smul, abs_le] at h2
    norm_num at h2
    have hp : 0 < ‖D v₀ r v‖ := by linarith
    refine ⟨hp, by linarith, ?_, ?_⟩
    · rw [← hn]; exact nz_near h0 h1
    · rw [show nz (D v₀ r v) = ‖D v₀ r v‖⁻¹ • D v₀ r v from rfl, map_smul, G_D h0 hr,
        nz_smul (inv_pos.mpr hp), nz_unit hv]
  · intro v w hv hw hvv hww
    have h1 := hnear v hvv
    have h2 := hnear w hww
    obtain ⟨h3, h4⟩ := D_norm h0 hr hr1 (v - w)
    have hq : |inner ℝ v₀ (v - w)| ≤ ‖v - w‖ / 32 := by
      have hz : inner ℝ (v + w) (v - w) = (0 : ℝ) := by
        rw [real_inner_add_sub_eq_zero_iff, hv, hw]
      have hin : inner ℝ v₀ (v - w) = -(1 / 2) * inner ℝ ((v - v₀) + (w - v₀)) (v - w) := by
        have : (v - v₀) + (w - v₀) = (v + w) - (2 : ℝ) • v₀ := by module
        rw [this, inner_sub_left, hz, real_inner_smul_left]
        ring
      rw [hin, abs_mul]
      have k1 := abs_real_inner_le_norm ((v - v₀) + (w - v₀)) (v - w)
      have k2 := norm_add_le (v - v₀) (w - v₀)
      have k3 : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
      rw [k3]
      nlinarith [norm_nonneg (v - w)]
    have hinn : inner ℝ v₀ ((8 : ℝ) • D v₀ r v - (8 : ℝ) • D v₀ r w) = inner ℝ v₀ (v - w) := by
      rw [← smul_sub, ← D_sub]
      simp only [D]
      rw [smul_smul, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, inner_self_one h0]
      ring
    have hlow : ‖v - w‖ / (2 * r) ≤ 8 * ‖D v₀ r (v - w)‖ := by
      rw [div_le_iff₀ (by positivity)]
      refine le_of_sq_le_sq ?_ (by positivity)
      have k1 : inner ℝ v₀ (v - w) ^ 2 ≤ (‖v - w‖ / 32) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2
      nlinarith [sq_nonneg ‖v - w‖]
    have hlow1 : ‖v - w‖ / 2 ≤ 8 * ‖D v₀ r (v - w)‖ := by
      refine le_trans ?_ hlow
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith)
    rw [← hn v, ← hn w]
    constructor
    · refine (nz_upper h0 h1 h2).trans ?_
      rw [hsub]
      have : ‖v - w‖ / (8 * r) = ‖v - w‖ / r / 8 := by field_simp
      linarith
    · refine le_trans ?_ (nz_lower h0 h1 h2 ?_)
      · rw [hsub]
        have e1 : ‖v - w‖ / (8 * r) = ‖v - w‖ / (2 * r) / 4 := by field_simp; ring
        have : 0 ≤ ‖v - w‖ / (2 * r) := by positivity
        rw [e1]
        linarith
      · rw [hinn, hsub]
        linarith


theorem preim_vol {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (p : (EuclideanSpace ℝ (Fin 3))) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    volume.real {x | p + G v₀ r x ∈ S} = volume.real S / (512 * r ^ 2) := by
  have hdet : LinearMap.det (G v₀ r) ≠ 0 := by rw [G_det h0]; positivity
  have e : {x | p + G v₀ r x ∈ S} = (G v₀ r) ⁻¹' ((fun x => p + x) ⁻¹' S) := rfl
  rw [Measure.real, e, Measure.addHaar_preimage_linearMap volume hdet, measure_preimage_add, G_det h0,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), Measure.real]
  field_simp

/-- A long thin convex neighbourhood of a unit segment, symmetric about the origin. -/
theorem slab {v : (EuclideanSpace ℝ (Fin 3))} (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)), Convex ℝ K ∧ (∀ x ∈ K, -x ∈ K) ∧ volume K ≤ ENNReal.ofReal (160 * s ^ 2) ∧
      ∀ (l : ℝ) (y : (EuclideanSpace ℝ (Fin 3))), -1 ≤ l → l ≤ 1 → ‖y - l • v‖ < s → y ∈ K := by
  refine ⟨{y | ∃ l : ℝ, -1 ≤ l ∧ l ≤ 1 ∧ y - l • v ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) s}, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨l, l0, l1, hl⟩ z ⟨m, m0, m1, hm⟩ a b ha hb hab
    refine ⟨a * l + b * m, by nlinarith, by nlinarith, ?_⟩
    have h := convex_ball (0 : (EuclideanSpace ℝ (Fin 3))) s hl hm ha hb hab
    have e : a • y + b • z - (a * l + b * m) • v = a • (y - l • v) + b • (z - m • v) := by module
    rw [e]
    exact h
  · rintro y ⟨l, l0, l1, hl⟩
    refine ⟨-l, by linarith, by linarith, ?_⟩
    have e : -y - (-l) • v = -(y - l • v) := by module
    rw [e, mem_ball_zero_iff, norm_neg, ← mem_ball_zero_iff]
    exact hl
  · have hsub : {y | ∃ l : ℝ, -1 ≤ l ∧ l ≤ 1 ∧ y - l • v ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) s} ⊆
        thickening s (affineSegment ℝ (-v) (-v + v)) ∪ thickening s (affineSegment ℝ 0 (0 + v)) := by
      rintro y ⟨l, l0, l1, hl⟩
      rw [mem_ball_zero_iff] at hl
      rcases le_total 0 l with h | h
      · refine Or.inr (mem_tube.mpr ⟨l, h, l1, ?_⟩)
        rwa [zero_add]
      · refine Or.inl (mem_tube.mpr ⟨l + 1, by linarith, by linarith, ?_⟩)
        have e : y - (-v + (l + 1) • v) = y - l • v := by module
        rwa [e]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add (tube_vol _ v hv hs hs1) (tube_vol _ v hv hs hs1)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · intro l y l0 l1 h
    exact ⟨l, l0, l1, mem_ball_zero_iff.mpr h⟩

set_option maxHeartbeats 1000000 in
/-- The estimate for one cell of the tree, by anisotropic dilation. `d` is the scale of the family,
`δ` is the scale after the dilation. -/
theorem cell {ε ζ' η' δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (HQ : ∀ (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))), (fun ζ δ V =>
    ∃ (u : (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))), ‖u‖ = 1 ∧
      (∀ v ∈ V, ‖v.2‖ = 1 ∧ v.2 ∈ closedBall u (1 / 10 : ℝ) ∧ v.1 ∈ closedBall 0 3) ∧
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ)
          * δ ^ 2) ≤ ENNReal.ofReal (δ ^ (-ζ)) * volume K) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) ∧
      (∀ j, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j) ∧
      ∀ j, ∀ v ∈ V, δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤ ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) ζ' δ V →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2))) →
      ENNReal.ofReal (δ ^ η' * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))
    {d r z : ℝ} {M : ℕ} (hd : 0 < d) (hr : r = 32 * (1 / 2) ^ M) (hr1 : r ≤ 1)
    (hδd : δ = d / (8 * r)) (V : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3))) (c : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ)))
    (hV : ∀ v ∈ V, ‖v.2‖ = 1) (hKT : ∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ V ∧ ∀ x ∈ thickening d (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * d ^ 2)
        ≤ ENNReal.ofReal (d ^ (-z)) * volume K)
    (hY : ∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening d (affineSegment ℝ v.1 (v.1 + v.2)))
    (t1 : ∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w)
    (t2 : ∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w → ‖w - v‖ ≤ (1 / 2) ^ j)
    (t3 : ∀ j : ℕ, ∀ v ∈ V, d ^ z * ((1 / 2) ^ j / d) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ))
    (hz : δ ^ ζ' * 65536 ≤ d ^ z) (t₀ : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (hv₀ : t₀ ∈ V) (T : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))))
    (hT : ∀ w, w ∈ T ↔ w ∈ V ∧ c M w = c M t₀)
    (hmass : 8 * δ ^ η' * (T.card : ℝ) * d ^ 2 ≤ ∑ v ∈ T, volume.real (Y v)) :
    8 * δ ^ ε * (T.card : ℝ) * d ^ 2 ≤ volume.real (⋃ v ∈ T, Y v) := by
  classical
  have hs : (0 : ℝ) < (1 / 2) ^ M := by positivity
  have hr0 : 0 < r := by rw [hr]; positivity
  have hsr : (1 / 2 : ℝ) ^ M = r / 32 := by rw [hr]; ring
  have hdδ : d = 8 * r * δ := by rw [hδd]; field_simp
  obtain ⟨v₀, hv0⟩ : ∃ v₀, v₀ = t₀.2 := ⟨_, rfl⟩
  have h0 : ‖v₀‖ = 1 := by rw [hv0]; exact hV t₀ hv₀
  obtain ⟨F1, F2⟩ := dir_facts h0 hr0 hr1
  have hTV : ∀ v ∈ T, v ∈ V := fun v hv => ((hT v).mp hv).1
  have hTn : ∀ v ∈ T, ‖v.2 - v₀‖ ≤ r / 32 ∧ ‖v.1 - t₀.1‖ ≤ r / 32 := by
    intro v hv
    have := t2 M t₀ hv₀ v (hTV v hv) ((hT v).mp hv).2.symm
    rw [hsr] at this
    rw [hv0]
    exact ⟨(norm_snd_le (v - t₀)).trans this, (norm_fst_le (v - t₀)).trans this⟩
  have hnest : ∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + M) v = c (j + M) w → c M v = c M w := by
    intro j
    induction j with
    | zero => intro v _ w _ h; simpa using h
    | succ j ih =>
      intro v hv w hw h
      rw [Nat.add_right_comm] at h
      exact ih v hv w hw (t1 _ v hv w hw h)
  obtain ⟨φ, hφ⟩ : ∃ φ : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), ∀ v, φ v = (D v₀ r (v.1 - t₀.1), nz (D v₀ r v.2)) := ⟨_, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), ∀ v, ψ v = (G v₀ r v.1 + t₀.1, nz (G v₀ r v.2)) := ⟨_, fun _ => rfl⟩
  have hinv : ∀ v ∈ T, ψ (φ v) = v := by
    intro v hv
    rw [hψ, hφ]
    refine Prod.ext ?_ (F1 v.2 (hV v (hTV v hv)) (hTn v hv).1).2.2.2
    change G v₀ r (D v₀ r (v.1 - t₀.1)) + t₀.1 = v.1
    rw [G_D h0 hr0, sub_add_cancel]
  have hinj : Set.InjOn φ T := fun v hv w hw h => by
    rw [← hinv v hv, ← hinv w hw, h]
  have hup : ∀ v ∈ T, ∀ w ∈ T, ‖(φ v).2 - (φ w).2‖ ≤ 3 * (‖v.2 - w.2‖ / r) := by
    intro v hv w hw
    rw [hφ, hφ]
    exact (F2 v.2 w.2 (hV v (hTV v hv)) (hV w (hTV w hw)) (hTn v hv).1 (hTn w hw).1).1
  let V' : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) := T.image φ
  let Y' : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → Set (EuclideanSpace ℝ (Fin 3)) := fun y => {x | t₀.1 + G v₀ r x ∈ Y (ψ y)}
  let c' : ℕ → ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := fun j y => c (j + M) (ψ y)
  have eY : ∀ v ∈ T, Y' (φ v) = {x | t₀.1 + G v₀ r x ∈ Y v} := fun v hv => by
    simp only [Y', hinv v hv]
  have ec : ∀ j, ∀ v ∈ T, c' j (φ v) = c (j + M) v := fun j v hv => by simp only [c', hinv v hv]
  have hcard : (V'.card : ℝ) = T.card := by
    exact_mod_cast Finset.card_image_of_injOn hinj
  have hV' : ∀ y ∈ V', ‖y.2‖ = 1 ∧ y.2 ∈ closedBall v₀ (1 / 10 : ℝ) ∧ y.1 ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 3 := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨f1, _, f3, _⟩ := F1 v.2 (hV v (hTV v hv)) (hTn v hv).1
    rw [hφ, mem_closedBall, mem_closedBall_zero_iff, dist_eq_norm]
    refine ⟨nz_norm f1, f3, ?_⟩
    refine (D_norm h0 hr0 hr1 _).1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith [(hTn v hv).2]
  -- the dilation maps a thin tube into a tube of the new family
  have htub : ∀ v ∈ T, ∀ x ∈ thickening d (affineSegment ℝ v.1 (v.1 + v.2)),
      D v₀ r (x - t₀.1) ∈ thickening δ (affineSegment ℝ (φ v).1 ((φ v).1 + (φ v).2)) := by
    intro v hv x hx
    obtain ⟨f1, f2, _, _⟩ := F1 v.2 (hV v (hTV v hv)) (hTn v hv).1
    obtain ⟨t, k0, k1, k2⟩ := mem_tube.mp hx
    refine mem_tube.mpr ⟨t * ‖D v₀ r v.2‖, by positivity, ?_, ?_⟩
    · calc t * ‖D v₀ r v.2‖ ≤ 1 * 1 := by gcongr
        _ = 1 := one_mul 1
    · have e1 : (t * ‖D v₀ r v.2‖) • (φ v).2 = t • D v₀ r v.2 := by
        rw [hφ, nz, smul_smul, mul_assoc, mul_inv_cancel₀ f1.ne', mul_one]
      have e2 : D v₀ r (x - t₀.1) - ((φ v).1 + (t * ‖D v₀ r v.2‖) • (φ v).2) =
          D v₀ r (x - (v.1 + t • v.2)) := by
        rw [e1, hφ, ← D_smul, ← D_add, ← D_sub]
        congr 1
        change x - t₀.1 - (v.1 - t₀.1 + t • v.2) = x - (v.1 + t • v.2)
        abel
      rw [e2, hδd]
      refine (D_norm h0 hr0 hr1 _).1.trans_lt ?_
      exact div_lt_div_of_pos_right k2 (by positivity)
  have hY' : ∀ y ∈ V', MeasurableSet (Y' y) ∧
      Y' y ⊆ thickening δ (affineSegment ℝ y.1 (y.1 + y.2)) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨g1, g2⟩ := hY v (hTV v hv)
    rw [eY v hv]
    constructor
    · exact ((G v₀ r).continuous_of_finiteDimensional.measurable.const_add t₀.1) g1
    · intro x hx
      have := htub v hv _ (g2 hx)
      rwa [add_sub_cancel_left, D_G h0 hr0] at this
  -- the convex condition after the dilation
  have hKT' : ∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      ENNReal.ofReal (({t | t ∈ V' ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * δ ^ 2)
        ≤ ENNReal.ofReal (δ ^ (-ζ')) * volume K := by
    intro p K k1 k2
    obtain ⟨L, hL⟩ : ∃ L : Set (EuclideanSpace ℝ (Fin 3)), L = {x | D v₀ r x ∈ K} := ⟨_, rfl⟩
    have l1 : Convex ℝ L := by
      rw [hL]
      intro x hx y hy a b ha hb hab
      change D v₀ r (a • x + b • y) ∈ K
      rw [D_add, D_smul, D_smul]
      exact k1 hx hy ha hb hab
    have l2 : ∀ x ∈ L, -x ∈ L := by
      rw [hL]
      intro x hx
      change D v₀ r (-x) ∈ K
      have e : D v₀ r (-x) = -D v₀ r x := by
        rw [← neg_one_smul ℝ x, D_smul, neg_one_smul]
      rw [e]
      exact k2 _ hx
    have hdet : LinearMap.det (G v₀ r) ≠ 0 := by rw [G_det h0]; positivity
    have l3 : volume K = ENNReal.ofReal ((512 * r ^ 2)⁻¹) * volume L := by
      have e : K = (G v₀ r) ⁻¹' L := by
        ext x
        rw [hL]
        change x ∈ K ↔ D v₀ r (G v₀ r x) ∈ K
        rw [D_G h0 hr0]
      rw [e, Measure.addHaar_preimage_linearMap volume hdet, G_det h0, abs_of_pos (by positivity)]
    have l4 := hKT (t₀.1 + G v₀ r p) L l1 l2
    have l5 : ({t | t ∈ V' ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) ≤
        ({t | t ∈ V ∧ ∀ x ∈ thickening d (affineSegment ℝ t.1 (t.1 + t.2)), x - (t₀.1 + G v₀ r p) ∈ L}.ncard : ℝ) := by
      refine Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn ψ ?_ ?_ (V.finite_toSet.subset fun t ht => ht.1))
      · rintro y ⟨hy, hy2⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        rw [hinv v hv]
        refine ⟨hTV v hv, fun x hx => ?_⟩
        have := hy2 _ (htub v hv x hx)
        rw [hL]
        change D v₀ r (x - (t₀.1 + G v₀ r p)) ∈ K
        rwa [← sub_sub, D_sub v₀ r (x - t₀.1), D_G h0 hr0]
      · rintro y ⟨hy, _⟩ y₁ ⟨hy₁, _⟩ h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy₁
        rw [hinv v hv, hinv w hw] at h
        rw [h]
    have l6 : 8 * d ^ (-z) ≤ δ ^ (-ζ') := by
      have p1 : 0 < δ ^ ζ' := Real.rpow_pos_of_pos hδ _
      have p2 : 0 < d ^ z := Real.rpow_pos_of_pos hd _
      rw [Real.rpow_neg hd.le, Real.rpow_neg hδ.le, ← div_eq_mul_inv, div_le_iff₀ p2, ← div_eq_inv_mul,
        le_div_iff₀ p1]
      linarith
    have p3 : 0 < d ^ (-z) := Real.rpow_pos_of_pos hd _
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ({t | t ∈ V ∧ ∀ x ∈ thickening d (affineSegment ℝ t.1 (t.1 + t.2)),
      x - (t₀.1 + G v₀ r p) ∈ L}.ncard : ℝ) := ⟨_, rfl⟩
    rw [← hn] at l4 l5
    calc _ ≤ ENNReal.ofReal (n * δ ^ 2) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right l5 (by positivity))
      _ = ENNReal.ofReal ((64 * r ^ 2)⁻¹) * ENNReal.ofReal (n * d ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), hdδ]
          congr 1
          field_simp
          ring
      _ ≤ ENNReal.ofReal ((64 * r ^ 2)⁻¹) * (ENNReal.ofReal (d ^ (-z)) * volume L) := by gcongr
      _ = ENNReal.ofReal (8 * d ^ (-z)) * volume K := by
          rw [l3, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
          norm_num
      _ ≤ _ := by gcongr
  obtain ⟨hf', hU'⟩ := fin_facts hδ hδ1 (fun y hy => (hV' y hy).1) hY'
  have s1 : ∀ j : ℕ, ∀ v ∈ V', ∀ w ∈ V', c' (j + 1) v = c' (j + 1) w → c' j v = c' j w := by
      intro j y hy y₁ hy₁ h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy₁
      rw [ec _ v hv, ec _ w hw] at h ⊢
      rw [Nat.add_right_comm] at h
      exact t1 _ v (hTV v hv) w (hTV w hw) h
  have s2 : ∀ j : ℕ, ∀ v ∈ V', ∀ w ∈ V', c' j v = c' j w → ‖w - v‖ ≤ (1 / 2) ^ j := by
      intro j y hy y₁ hy₁ h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy₁
      rw [ec _ v hv, ec _ w hw] at h
      have k := t2 _ v (hTV v hv) w (hTV w hw) h
      have k1 : ‖w.2 - v.2‖ ≤ _ := (norm_snd_le (w - v)).trans k
      have k2 : ‖w.1 - v.1‖ ≤ _ := (norm_fst_le (w - v)).trans k
      rw [pow_add, hsr] at k1 k2
      have hj : (0 : ℝ) < (1 / 2) ^ j := by positivity
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖(φ w).1 - (φ v).1‖ ≤ _
        rw [hφ, hφ, ← D_sub]
        refine (D_norm h0 hr0 hr1 _).1.trans ?_
        have e : w.1 - t₀.1 - (v.1 - t₀.1) = w.1 - v.1 := by abel
        rw [e, div_le_iff₀ (by positivity)]
        have : 0 < (1 / 2 : ℝ) ^ j * r := by positivity
        linarith
      · refine (hup w hw v hv).trans ?_
        have : ‖w.2 - v.2‖ / r ≤ (1 / 2) ^ j / 32 := by
          rw [div_le_iff₀ hr0]; linarith
        linarith
  have s3 : ∀ j : ℕ, ∀ v ∈ V', δ ^ ζ' * ((1 / 2) ^ j / δ) ^ 2 ≤
      ({w | w ∈ V' ∧ c' j w = c' j v}.ncard : ℝ) := by
      intro j y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have h1 := t3 (j + M) v (hTV v hv)
      have h2 : ({w | w ∈ V ∧ c (j + M) w = c (j + M) v}.ncard : ℝ) ≤
          ({w | w ∈ V' ∧ c' j w = c' j (φ v)}.ncard : ℝ) := by
        refine Nat.cast_le.mpr ?_
        have hmem : ∀ w ∈ {w | w ∈ V ∧ c (j + M) w = c (j + M) v}, w ∈ T := fun w hw =>
          (hT w).mpr ⟨hw.1, (hnest j w hw.1 v (hTV v hv) hw.2).trans ((hT v).mp hv).2⟩
        refine Set.ncard_le_ncard_of_injOn φ ?_ (fun w hw w₁ hw₁ h => hinj (hmem w hw) (hmem w₁ hw₁) h)
          (V'.finite_toSet.subset fun z hz => hz.1)
        intro w hw
        refine ⟨Finset.mem_image_of_mem _ (hmem w hw), ?_⟩
        rw [ec _ w (hmem w hw), ec _ v hv]
        exact hw.2
      refine le_trans ?_ (h1.trans h2)
      have e : ((1 / 2 : ℝ) ^ j / δ) ^ 2 = 65536 * ((1 / 2) ^ (j + M) / d) ^ 2 := by
        rw [pow_add, hsr, hdδ]
        field_simp
        norm_num
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hz (by positivity)
  have key := HQ V' Y' ⟨v₀, c', h0, hV', hKT', s1, s2, s3⟩ hY'
    (by
      rw [mass_real hf', Finset.sum_image hinj]
      have e1 : ∑ v ∈ T, volume.real (Y' (φ v)) = (∑ v ∈ T, volume.real (Y v)) / (512 * r ^ 2) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [eY v hv, preim_vol h0 hr0]
      rw [e1, le_div_iff₀ (by positivity), hcard]
      refine le_trans (le_of_eq ?_) hmass
      rw [hdδ]
      ring)
  have eU : (⋃ y ∈ V', Y' y) = {x | t₀.1 + G v₀ r x ∈ ⋃ v ∈ T, Y v} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨y, hy, hx⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      rw [eY v hv] at hx
      exact ⟨v, hv, hx⟩
    · rintro ⟨v, hv, hx⟩
      exact ⟨φ v, Finset.mem_image_of_mem _ hv, by rw [eY v hv]; exact hx⟩
  have key2 : δ ^ ε * (V'.card : ℝ) * δ ^ 2 ≤ volume.real (⋃ y ∈ V', Y' y) :=
    (ENNReal.ofReal_le_iff_le_toReal hU').mp key
  rw [eU, preim_vol h0 hr0, le_div_iff₀ (by positivity), hcard] at key2
  refine le_trans (le_of_eq ?_) key2
  rw [hdδ]
  ring

end OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3

open MeasureTheory Metric in
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1 (mem_tube sum_volume_le) in
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 (tube_vol small_pow fin_facts mass_real kt_use) in
open OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  intro ε hε hQ σ hσ hσ1 ε₁ hε₁
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 - σ := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by linarith
  rw [← hτ] at hε₁
  obtain ⟨ζ', hζ', η', hη', d', hd', HQ⟩ := hQ
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ε₁ - τ * ε := ⟨_, rfl⟩
  have hg0 : 0 < g := by linarith
  obtain ⟨d₁, hd₁, G1⟩ := small_pow (c := τ * ζ' / 2) (K := 65536) (by positivity) (by norm_num)
  obtain ⟨d₂, hd₂, G2⟩ := small_pow (c := τ * η' / 2) (K := 16) (by positivity) (by norm_num)
  obtain ⟨d₃, hd₃, G3⟩ := small_pow (c := g / 2) (K := 259200 * 512 ^ ε) (by linarith) (by positivity)
  obtain ⟨d₄, hd₄, G4⟩ := small_pow (c := σ) (K := 64) hσ (by norm_num)
  obtain ⟨d₅, hd₅, G5⟩ := small_pow (c := τ) (K := 1 / d') hτ0 (by positivity)
  obtain ⟨d₆, hd₆, G6⟩ := small_pow (c := τ) (K := 64) hτ0 (by norm_num)
  obtain ⟨ζ, hζd⟩ : ∃ ζ : ℝ, ζ = min (τ * ζ' / 2) (g / 8) := ⟨_, rfl⟩
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = min (τ * η' / 2) (g / 4) := ⟨_, rfl⟩
  have hζ : 0 < ζ := by rw [hζd]; exact lt_min (by positivity) (by linarith)
  have hη : 0 < η := by rw [hηd]; exact lt_min (by positivity) (by linarith)
  have hζa : ζ ≤ τ * ζ' / 2 := by rw [hζd]; exact min_le_left _ _
  have hζb : ζ ≤ g / 8 := by rw [hζd]; exact min_le_right _ _
  have hηa : η ≤ τ * η' / 2 := by rw [hηd]; exact min_le_left _ _
  have hηb : η ≤ g / 4 := by rw [hηd]; exact min_le_right _ _
  clear hζd hηd
  refine ⟨ζ, hζ, η, hη, min (min 1 d₁) (min (min d₂ d₃) (min d₄ (min d₅ d₆))),
    lt_min (lt_min one_pos hd₁) (lt_min (lt_min hd₂ hd₃) (lt_min hd₄ (lt_min hd₅ hd₆))), ?_⟩
  rintro d hd hlt V Y ⟨u, c, hu, hV, hKT, t1, t2, t3⟩ hY hM hnar
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl0, hl1⟩, ⟨hl2, hl3⟩, hl4, hl5, hl6⟩ := hlt
  have hd1 : d ≤ 1 := hl0.le
  obtain ⟨hf, hUf⟩ := fin_facts hd hd1 (fun v hv => (hV v hv).1) hY
  rw [mass_real hf] at hM
  refine (ENNReal.ofReal_le_iff_le_toReal hUf).mpr ?_
  change _ ≤ volume.real (⋃ v ∈ V, Y v)
  -- the scales
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = d ^ σ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = d ^ τ := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact Real.rpow_pos_of_pos hd _
  have hq0 : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos hd _
  have hqq : q * p = d := by
    rw [hq, hp, ← Real.rpow_add hd, hτ, add_sub_cancel, Real.rpow_one]
  have hp64 : p * 64 ≤ 1 := by rw [hp]; exact G6 d hd hl6
  have h64 : q * 64 ≤ 1 := by rw [hq]; exact G4 d hd hl4
  have hqd' : p ≤ d' := by
    have := G5 d hd hl5
    rw [← hp, mul_one_div, div_le_one hd'] at this
    exact this
  have hqpow : ∀ x : ℝ, p ^ x = d ^ (τ * x) := by
    intro x
    rw [hp, ← Real.rpow_mul hd.le]
  obtain ⟨M, hM1, hM2⟩ := exists_nat_pow_near_of_lt_one hq0 (by linarith : q ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (1 / 2 : ℝ) ^ M := ⟨_, rfl⟩
  have hs2 : s < 2 * q := by rw [hs]; rw [pow_succ] at hM1; linarith
  rw [← hs] at hM2
  have hs0 : 0 < s := by linarith
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = d / (8 * (32 * s)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδd]; positivity
  have hδu : δ ≤ p / 256 := by
    rw [hδd, div_le_iff₀ (by positivity), ← hqq]
    nlinarith
  have hδl : p / 512 ≤ δ := by
    rw [hδd, le_div_iff₀ (by positivity), ← hqq]
    nlinarith
  have hz : δ ^ ζ' * 65536 ≤ d ^ ζ := by
    have k1 : δ ^ ζ' ≤ p ^ ζ' := Real.rpow_le_rpow hδ0.le (by linarith) hζ'.le
    have k2 : p ^ ζ' = d ^ (τ * ζ' / 2) * d ^ (τ * ζ' / 2) := by
      rw [hqpow, ← Real.rpow_add hd]; congr 1; ring
    have k3 := G1 d hd hl1
    have k4 : d ^ (τ * ζ' / 2) ≤ d ^ ζ := Real.rpow_le_rpow_of_exponent_ge hd hd1 hζa
    have k5 : 0 < d ^ (τ * ζ' / 2) := Real.rpow_pos_of_pos hd _
    rw [k2] at k1
    nlinarith
  have hm : 8 * δ ^ η' ≤ d ^ η / 2 := by
    have k1 : δ ^ η' ≤ p ^ η' := Real.rpow_le_rpow hδ0.le (by linarith) hη'.le
    have k2 : p ^ η' = d ^ (τ * η' / 2) * d ^ (τ * η' / 2) := by
      rw [hqpow, ← Real.rpow_add hd]; congr 1; ring
    have k3 := G2 d hd hl2
    have k4 : d ^ (τ * η' / 2) ≤ d ^ η := Real.rpow_le_rpow_of_exponent_ge hd hd1 hηa
    have k5 : 0 < d ^ (τ * η' / 2) := Real.rpow_pos_of_pos hd _
    rw [k2] at k1
    nlinarith
  -- the cells
  let T : ((Fin 3 → ℤ) × (Fin 3 → ℤ)) → Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) := fun k => V.filter fun w => c M w = k
  let K : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := V.image (c M)
  let good : ((Fin 3 → ℤ) × (Fin 3 → ℤ)) → Prop := fun k =>
    d ^ η / 2 * ((T k).card : ℝ) * d ^ 2 ≤ ∑ v ∈ T k, volume.real (Y v)
  have hTV : ∀ k, ∀ v ∈ T k, v ∈ V := fun k v hv => (Finset.mem_filter.mp hv).1
  have hcell : ∀ k ∈ K.filter good, 8 * δ ^ ε * ((T k).card : ℝ) * d ^ 2 ≤
      volume.real (⋃ v ∈ T k, Y v) := by
    intro k hk
    obtain ⟨hkK, hkg⟩ := Finset.mem_filter.mp hk
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hkK
    refine cell (η' := η') (ζ' := ζ') hδ0 (by linarith)
      (fun V Y e1 e2 e3 => HQ δ hδ0 (by linarith) V Y e1 e2 e3 trivial)
      hd (r := 32 * s) (M := M) (by rw [hs]) (by linarith) hδd V Y c (fun v hv => (hV v hv).1) hKT hY
      t1 t2 t3 hz v₀ hv₀ _ (fun w => Finset.mem_filter) (le_trans ?_ hkg)
    gcongr
  have hsumT : ∀ f : ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))) → ℝ, ∑ k ∈ K, ∑ v ∈ T k, f v = ∑ v ∈ V, f v := fun f =>
    Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem _ hv) f
  have hcardT : ∑ k ∈ K, ((T k).card : ℝ) = V.card := by
    have := hsumT fun _ => 1
    simpa using this
  have hN : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  have hd2 : 0 < d ^ 2 := by positivity
  have hE : 0 < d ^ η := Real.rpow_pos_of_pos hd _
  -- the good cells hold many tubes
  have hgoodN : d ^ η * V.card ≤ 160 * ∑ k ∈ K.filter good, ((T k).card : ℝ) := by
    have k1 : ∀ k ∈ K, ∑ v ∈ T k, volume.real (Y v) ≤
        (if good k then 80 * d ^ 2 * ((T k).card : ℝ) else 0) + d ^ η / 2 * ((T k).card : ℝ) * d ^ 2 := by
      intro k _
      have h0 : 0 ≤ d ^ η / 2 * ((T k).card : ℝ) * d ^ 2 := by positivity
      by_cases h : good k
      · rw [if_pos h]
        have : ∑ v ∈ T k, volume.real (Y v) ≤ ∑ _v ∈ T k, 80 * d ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
          exact (measure_mono (hY v (hTV k v hv)).2).trans
            (tube_vol v.1 v.2 (hV v (hTV k v hv)).1 hd hd1)
        rw [Finset.sum_const, nsmul_eq_mul] at this
        linarith
      · rw [if_neg h, zero_add]
        exact (not_le.mp h).le
    have k2 := Finset.sum_le_sum k1
    rw [hsumT, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum, hcardT] at k2
    have k3 : (d ^ η * V.card) * d ^ 2 ≤ (160 * ∑ k ∈ K.filter good, ((T k).card : ℝ)) * d ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right k3 hd2
  -- few cells through each point
  have hZ : 0 < d ^ ζ := Real.rpow_pos_of_pos hd _
  have hdq : d ≤ q := by nlinarith
  let Fx : (EuclideanSpace ℝ (Fin 3)) → Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := fun x => K.filter fun k => ∃ v ∈ T k, x ∈ Y v
  have hFx : ∀ x, ((Fx x).card : ℝ) ≤ 12960 / (d ^ ζ * d ^ ζ) := by
    intro x
    rcases (Fx x).eq_empty_or_nonempty with h | ⟨k₀, hk₀⟩
    · rw [h, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨_, v, hv, hxv⟩ := Finset.mem_filter.mp hk₀
    have hvV := hTV _ v hv
    obtain ⟨L, l1, l2, l3, l4⟩ := slab (hV v hvV).1 (s := 9 * s) (by positivity) (by linarith)
    have hdisj : Set.PairwiseDisjoint (↑(Fx x)) T := by
      intro k _ k' _ hne
      refine Finset.disjoint_left.mpr fun w hw hw' => hne ?_
      exact (Finset.mem_filter.mp hw).2.symm.trans (Finset.mem_filter.mp hw').2
    have c0 : (Fx x).biUnion T ⊆ V := by
      intro w hw
      obtain ⟨k, _, hwk⟩ := Finset.mem_biUnion.mp hw
      exact hTV _ _ hwk
    have c2 : ∀ w ∈ (Fx x).biUnion T, ∀ y ∈ thickening d (affineSegment ℝ w.1 (w.1 + w.2)), y - x ∈ L := by
      intro w hw y hy
      obtain ⟨k, hk, hwk⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨_, v', hv', hxv'⟩ := Finset.mem_filter.mp hk
      have e1 := hnar x v' (hTV _ _ hv') v hvV hxv' hxv
      have e2 := t2 M v' (hTV _ _ hv') w (hTV _ _ hwk)
        ((Finset.mem_filter.mp hv').2.trans (Finset.mem_filter.mp hwk).2.symm)
      rw [← hs] at e2
      rw [← hq] at e1
      have e3 : ‖w.1 - v'.1‖ ≤ s := (norm_fst_le (w - v')).trans e2
      have e4 : ‖w.2 - v'.2‖ ≤ s := (norm_snd_le (w - v')).trans e2
      obtain ⟨a, a0, a1, ha⟩ := mem_tube.mp hy
      obtain ⟨b, b0, b1, hb⟩ := mem_tube.mp ((hY v' (hTV _ _ hv')).2 hxv')
      refine l4 (a - b) (y - x) (by linarith) (by linarith) ?_
      have e : y - x - (a - b) • v.2 = (y - (w.1 + a • w.2)) - (x - (v'.1 + b • v'.2)) + (w.1 - v'.1)
          + a • (w.2 - v'.2) + (a - b) • (v'.2 - v.2) := by module
      have n1 : ‖a • (w.2 - v'.2)‖ ≤ 1 * s := by
        rw [norm_smul, Real.norm_of_nonneg a0]; gcongr
      have n2 : ‖(a - b) • (v'.2 - v.2)‖ ≤ 1 * (2 * q) := by
        rw [norm_smul, Real.norm_eq_abs]
        have : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        gcongr
      rw [e]
      have m1 := norm_add_le ((y - (w.1 + a • w.2)) - (x - (v'.1 + b • v'.2)) + (w.1 - v'.1)
          + a • (w.2 - v'.2)) ((a - b) • (v'.2 - v.2))
      have m2 := norm_add_le ((y - (w.1 + a • w.2)) - (x - (v'.1 + b • v'.2)) + (w.1 - v'.1))
          (a • (w.2 - v'.2))
      have m3 := norm_add_le ((y - (w.1 + a • w.2)) - (x - (v'.1 + b • v'.2))) (w.1 - v'.1)
      have m4 := norm_sub_le (y - (w.1 + a • w.2)) (x - (v'.1 + b • v'.2))
      linarith
    have c1 := kt_use (Real.rpow_pos_of_pos hd (-ζ)).le (by positivity) hKT c0 x L l1 l2 l3 c2
    have c3 : ∀ k ∈ Fx x, d ^ ζ * (s / d) ^ 2 ≤ ((T k).card : ℝ) := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hk).1
      have := t3 M w hw
      rw [← hs] at this
      refine this.trans (le_of_eq ?_)
      rw [← Set.ncard_coe_finset]
      congr 2
      ext z
      simp [T]
    rw [Finset.card_biUnion hdisj] at c1
    have c5 : ((Fx x).card : ℝ) * (d ^ ζ * (s / d) ^ 2) * d ^ 2 ≤ d ^ (-ζ) * (160 * (9 * s) ^ 2) := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) c1
      push_cast
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum c3
    rw [le_div_iff₀ (mul_pos hZ hZ)]
    have c6 : 0 < s ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ c6
    have c7 : d ^ ζ * d ^ (-ζ) = 1 := by rw [← Real.rpow_add hd, add_neg_cancel, Real.rpow_zero]
    calc _ = d ^ ζ * (((Fx x).card : ℝ) * (d ^ ζ * (s / d) ^ 2) * d ^ 2) := by field_simp
      _ ≤ d ^ ζ * (d ^ (-ζ) * (160 * (9 * s) ^ 2)) := by gcongr
      _ = (d ^ ζ * d ^ (-ζ)) * (160 * (9 * s) ^ 2) := by ring
      _ = _ := by rw [c7]; ring
  have hover := sum_volume_le (K.filter good) (fun k => ⋃ v ∈ T k, Y v)
    (fun k _ => Finset.measurableSet_biUnion _ fun v hv => (hY v (hTV k v hv)).1) Fx ⌊12960 / (d ^ ζ * d ^ ζ)⌋₊
    (fun x => Nat.le_floor (hFx x))
    (by
      intro k hk x hx
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, v, hv, hxv⟩)
  have hsubU : (⋃ k ∈ K.filter good, ⋃ v ∈ T k, Y v) ⊆ ⋃ v ∈ V, Y v := by
    intro x hx
    obtain ⟨k, _, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨v, hv, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨v, hTV k v hv, hx⟩
  have hfT : ∀ k ∈ K.filter good, volume (⋃ v ∈ T k, Y v) ≠ ⊤ := fun k _ =>
    measure_ne_top_of_subset (Set.biUnion_subset_biUnion_left fun v hv => hTV k v hv) hUf
  have hover2 : ∑ k ∈ K.filter good, volume.real (⋃ v ∈ T k, Y v) ≤
      12960 / (d ^ ζ * d ^ ζ) * volume.real (⋃ v ∈ V, Y v) := by
    have o1 := hover.trans (mul_le_mul_right (measure_mono hsubU) _)
    have o2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hUf) o1
    rw [ENNReal.toReal_sum hfT, ENNReal.toReal_mul, ENNReal.toReal_natCast] at o2
    refine o2.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) ENNReal.toReal_nonneg)
  have hall := (Finset.sum_le_sum hcell).trans hover2
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hall
  -- arithmetic
  generalize ∑ k ∈ K.filter good, ((T k).card : ℝ) = N at hgoodN hall
  generalize volume.real (⋃ v ∈ V, Y v) = U at hall ⊢
  have a1 : d ^ (τ * ε) ≤ 512 ^ ε * δ ^ ε := by
    rw [← hqpow, ← Real.mul_rpow (by norm_num) hδ0.le]
    exact Real.rpow_le_rpow hp0.le (by linarith) hε.le
  have hA : 0 < d ^ (τ * ε) := Real.rpow_pos_of_pos hd _
  have hB : (0 : ℝ) < 512 ^ ε := by positivity
  have hC : 0 < δ ^ ε := Real.rpow_pos_of_pos hδ0 _
  have a2 : δ ^ ε * N * d ^ 2 * (d ^ ζ * d ^ ζ) ≤ 1620 * U := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hZ hZ)] at hall
    linarith
  have a3 : d ^ (τ * ε) * (d ^ η * V.card) * d ^ 2 * (d ^ ζ * d ^ ζ) ≤ 259200 * 512 ^ ε * U := by
    calc _ ≤ (512 ^ ε * δ ^ ε) * (160 * N) * d ^ 2 * (d ^ ζ * d ^ ζ) := by gcongr
      _ = 160 * 512 ^ ε * (δ ^ ε * N * d ^ 2 * (d ^ ζ * d ^ ζ)) := by ring
      _ ≤ 160 * 512 ^ ε * (1620 * U) := by gcongr
      _ = _ := by ring
  have a4 : d ^ ε₁ ≤ d ^ (τ * ε) * d ^ η * (d ^ ζ * d ^ ζ) * d ^ (g / 2) := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd, ← Real.rpow_add hd, ← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  have a5 := G3 d hd hl3
  have hH : 0 < d ^ (g / 2) := Real.rpow_pos_of_pos hd _
  have hU0 : 0 ≤ U := by
    have : 0 ≤ d ^ (τ * ε) * (d ^ η * V.card) * d ^ 2 * (d ^ ζ * d ^ ζ) := by positivity
    have h2 := this.trans a3
    exact nonneg_of_mul_nonneg_right h2 (by positivity)
  calc d ^ ε₁ * (V.card : ℝ) * d ^ 2 ≤ (d ^ (τ * ε) * d ^ η * (d ^ ζ * d ^ ζ) * d ^ (g / 2)) * V.card * d ^ 2 := by
        gcongr
    _ = d ^ (g / 2) * (d ^ (τ * ε) * (d ^ η * V.card) * d ^ 2 * (d ^ ζ * d ^ ζ)) := by ring
    _ ≤ d ^ (g / 2) * (259200 * 512 ^ ε * U) := by gcongr
    _ = (d ^ (g / 2) * (259200 * 512 ^ ε)) * U := by ring
    _ ≤ 1 * U := by gcongr
    _ = U := one_mul U


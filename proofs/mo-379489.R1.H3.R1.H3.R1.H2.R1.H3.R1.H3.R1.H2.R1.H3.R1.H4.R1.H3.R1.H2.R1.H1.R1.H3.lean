import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

private abbrev Param := Direction 3 × Space 3

private def tube (δ : ℝ) (p : Param) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}

private noncomputable def e0 : Space 3 :=
  EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private lemma inner_e0 (z : Space 3) : ⟪z, e0⟫ = z 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [e0]

private noncomputable def reflectToE0 (ω : Direction 3) : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
  (ℝ ∙ ((ω : Space 3) - e0))ᗮ.reflection

private lemma reflectToE0_apply (ω : Direction 3) : reflectToE0 ω (ω : Space 3) = e0 := by
  have h1 : reflectToE0 ω ((ω : Space 3) - e0) = -((ω : Space 3) - e0) :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have hω_norm : ‖(ω : Space 3)‖ = 1 := by simp
  have hmem : (ω : Space 3) + e0 ∈ (ℝ ∙ ((ω : Space 3) - e0))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm e0 (ω : Space 3), hω_norm, norm_e0]
    ring
  have h2 : reflectToE0 ω ((ω : Space 3) + e0) = (ω : Space 3) + e0 :=
    Submodule.reflection_mem_subspace_eq_self hmem
  rw [map_sub] at h1
  rw [map_add] at h2
  have hsum : (2 : ℝ) • reflectToE0 ω (ω : Space 3) = (2 : ℝ) • e0 := by
    rw [two_smul, two_smul]
    calc reflectToE0 ω (ω : Space 3) + reflectToE0 ω (ω : Space 3)
        = (reflectToE0 ω (ω : Space 3) + reflectToE0 ω e0) +
            (reflectToE0 ω (ω : Space 3) - reflectToE0 ω e0) := by abel
      _ = ((ω : Space 3) + e0) + -((ω : Space 3) - e0) := by rw [h2, h1]
      _ = e0 + e0 := by abel
  exact smul_right_injective (Space 3) (by norm_num : (2 : ℝ) ≠ 0) hsum


private lemma abs_reflectToE0_coord_le_norm (ω : Direction 3) (v : Space 3) (i : Fin 3) :
    |(reflectToE0 ω v) i| ≤ ‖v‖ := by
  have h1 : |(reflectToE0 ω v) i| ≤ ‖reflectToE0 ω v‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (reflectToE0 ω v) i
  simpa using h1


private lemma volume_preimage_linearIsometryEquiv (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (s : Set (Space 3)) :
    volume (U ⁻¹' s) = volume s := by
  have hmp : MeasurePreserving U.toMeasurableEquiv volume volume := by
    simpa [LinearIsometryEquiv.coe_toMeasurableEquiv] using U.measurePreserving
  have hpre : (U : Space 3 → Space 3) ⁻¹' s = U.toMeasurableEquiv ⁻¹' s := by
    ext x; simp [LinearIsometryEquiv.coe_toMeasurableEquiv]
  rw [hpre, hmp.measure_preimage_equiv s]

private noncomputable def toPi3 : Space 3 ≃ᵐ (Fin 3 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm

private lemma mp_toPi3 : MeasurePreserving toPi3 volume volume :=
  EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)

private lemma volume_pi_box (S0 S1 S2 : Set ℝ) :
    volume {x : Space 3 | x 0 ∈ S0 ∧ x 1 ∈ S1 ∧ x 2 ∈ S2} =
      volume S0 * volume S1 * volume S2 := by
  let P : Set (Fin 3 → ℝ) := Set.univ.pi ![S0, S1, S2]
  have hpre : toPi3 ⁻¹' P = {x : Space 3 | x 0 ∈ S0 ∧ x 1 ∈ S1 ∧ x 2 ∈ S2} := by
    ext x
    simp only [mem_preimage, P, mem_univ_pi, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i <;> assumption
  rw [← hpre, mp_toPi3.measure_preimage_equiv P, MeasureTheory.volume_pi_pi]
  simp [Fin.prod_univ_three, mul_assoc]

private lemma volume_affine_box (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3)
    {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (_ha₂ : 0 ≤ a₂) :
    volume ((fun z : Space 3 => U z + x₀) ''
      {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) =
      ENNReal.ofReal (a₀ * a₁ * a₂) := by
  let S : Set (Space 3) := {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}
  have heq : (fun z : Space 3 => U z + x₀) '' S =
      (fun y : Space 3 => y + (-x₀)) ⁻¹' (U.symm ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [add_assoc] using hz
    · intro hy
      refine ⟨U.symm (y + (-x₀)), hy, ?_⟩
      simp [add_assoc]
  rw [heq, MeasureTheory.measure_preimage_add_right, volume_preimage_linearIsometryEquiv,
    volume_pi_box]
  simp only [Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul ha₀, ← ENNReal.ofReal_mul (mul_nonneg ha₀ ha₁)]


theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro δ hδ hδ₁ p
  let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 p.1).symm
  let shift : Space 3 := WithLp.toLp 2 ![δ, δ, δ]
  let x₀ : Space 3 := p.2 - U shift
  let B : Set (Space 3) := (fun z : Space 3 => U z + x₀) ''
    {z : Space 3 | z 0 ∈ Icc 0 (1 + 2 * δ) ∧ z 1 ∈ Icc 0 (2 * δ) ∧ z 2 ∈ Icc 0 (2 * δ)}
  have hsub : tube δ p ⊆ B := by
    rintro x ⟨t, ht, hdist⟩
    let u : Space 3 := x - (p.2 + t • (p.1 : Space 3))
    have hu : ‖u‖ ≤ δ := by simpa [u, dist_eq_norm] using hdist
    let z : Space 3 := reflectToE0 p.1 (x - p.2) + shift
    have hz_eq : U z + x₀ = x := by
      dsimp [z, U, x₀]
      rw [map_add, LinearIsometryEquiv.symm_apply_apply]
      abel
    have hxm : x - p.2 = t • (p.1 : Space 3) + u := by dsimp [u]; abel
    have hmap : reflectToE0 p.1 (x - p.2) = t • e0 + reflectToE0 p.1 u := by
      rw [hxm, map_add, map_smul, reflectToE0_apply]
    have hu0 : |(reflectToE0 p.1 u) 0| ≤ δ := (abs_reflectToE0_coord_le_norm p.1 u 0).trans hu
    have hu1 : |(reflectToE0 p.1 u) 1| ≤ δ := (abs_reflectToE0_coord_le_norm p.1 u 1).trans hu
    have hu2 : |(reflectToE0 p.1 u) 2| ≤ δ := (abs_reflectToE0_coord_le_norm p.1 u 2).trans hu
    have hu0' := abs_le.mp hu0
    have hu1' := abs_le.mp hu1
    have hu2' := abs_le.mp hu2
    refine ⟨z, ?_, hz_eq⟩
    refine ⟨?_, ?_, ?_⟩
    · have hz0 : z 0 = t + (reflectToE0 p.1 u) 0 + δ := by
        simp [z, hmap, e0, shift]
      rw [hz0]; constructor <;> linarith [ht.1, ht.2, hu0'.1, hu0'.2]
    · have hz1 : z 1 = (reflectToE0 p.1 u) 1 + δ := by
        simp [z, hmap, e0, shift]
      rw [hz1]; constructor <;> linarith [hu1'.1, hu1'.2]
    · have hz2 : z 2 = (reflectToE0 p.1 u) 2 + δ := by
        simp [z, hmap, e0, shift]
      rw [hz2]; constructor <;> linarith [hu2'.1, hu2'.2]
  have hbox : Convex ℝ
      {z : Space 3 | z 0 ∈ Icc 0 (1 + 2 * δ) ∧ z 1 ∈ Icc 0 (2 * δ) ∧ z 2 ∈ Icc 0 (2 * δ)} := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx0, hx1, hx2⟩
    rcases hy with ⟨hy0, hy1, hy2⟩
    exact ⟨convex_Icc _ _ hx0 hy0 ha hb hab, convex_Icc _ _ hx1 hy1 ha hb hab,
      convex_Icc _ _ hx2 hy2 ha hb hab⟩
  have hBconv : Convex ℝ B := by
    let f : Space 3 →ᵃ[ℝ] Space 3 :=
      (AffineMap.const ℝ (Space 3) x₀) + U.toLinearEquiv.toLinearMap.toAffineMap
    have hf (z : Space 3) : f z = U z + x₀ := by
      change x₀ + U z = U z + x₀
      exact add_comm _ _
    simpa only [B, ← hf] using hbox.affine_image f
  refine ⟨B, hBconv, hsub, ?_⟩
  calc
    _ = ENNReal.ofReal ((1 + 2 * δ) * (2 * δ) * (2 * δ)) :=
      volume_affine_box U x₀ (by positivity) (by positivity) (by positivity)
    _ ≤ ENNReal.ofReal (16 * δ ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      have h : 1 + 2 * δ ≤ 4 := by linarith
      calc
        _ ≤ 4 * (2 * δ) * (2 * δ) := by gcongr
        _ = _ := by ring

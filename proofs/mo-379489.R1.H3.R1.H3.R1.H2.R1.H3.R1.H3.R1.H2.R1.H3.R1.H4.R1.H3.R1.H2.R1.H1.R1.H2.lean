import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Pointwise

private abbrev Param := Direction 3 × Space 3

private def tube (δ : ℝ) (p : Param) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}

private def distinctTubes (δ : ℝ) (S : Finset Param) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ (p = q ∨
    (1 / 2 : ℝ≥0∞) * max (volume (tube δ p)) (volume (tube δ q)) <
      volume (tube δ p ∩ tube δ q))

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


private theorem ball_subset_tube (δ : ℝ) (p : Param) :
    closedBall p.2 δ ⊆ tube δ p := by
  intro x hx
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa only [zero_smul, add_zero] using mem_closedBall.mp hx⟩

private theorem tube_volume_pos {δ : ℝ} (hδ : 0 < δ) (p : Param) :
    0 < volume (tube δ p) := by
  refine lt_of_lt_of_le ?_ (measure_mono (ball_subset_tube δ p))
  rw [EuclideanSpace.volume_closedBall_fin_three]
  positivity

private def axis (p : Param) (t : ℝ) : Space 3 :=
  p.2 + t • (p.1 : Space 3)

private def sectionTube (δ : ℝ) (p : Param) (a : ℝ) : Set (Space 3) :=
  {x | ∃ t ∈ Icc a (a + 1 / 100), dist x (axis p t) ≤ δ / 1000}

private theorem section_meas (δ : ℝ) (p : Param) (a : ℝ) :
    MeasurableSet (sectionTube δ p a) := by
  have heq : sectionTube δ p a =
      (fun q : ℝ × Space 3 => axis p q.1 + q.2) ''
        (Icc a (a + 1 / 100) ×ˢ closedBall (0 : Space 3) (δ / 1000)) := by
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      refine ⟨(t, x - axis p t), ⟨ht, ?_⟩, by exact add_sub_cancel _ _⟩
      simpa [mem_closedBall, dist_eq_norm] using hx
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      exact ⟨t, ht, by simpa [mem_closedBall, dist_eq_norm] using hu⟩
  rw [heq]
  exact ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (by unfold axis; fun_prop)).isClosed.measurableSet

private theorem section_sub {δ a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a)
    (ha' : a + 1 / 100 ≤ 1) (p : Param) :
    sectionTube δ p a ⊆ tube δ p := by
  rintro x ⟨t, ht, hx⟩
  exact ⟨t, ⟨ha.trans ht.1, ht.2.trans ha'⟩, hx.trans (by linarith)⟩

private theorem section_volume {δ : ℝ} (hδ : 0 < δ) (p : Param) (a : ℝ) :
    ENNReal.ofReal (δ ^ 2 / 100000000) ≤ volume (sectionTube δ p a) := by
  let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := (reflectToE0 p.1).symm
  have hdir : U e0 = (p.1 : Space 3) := by
    dsimp [U]
    rw [← reflectToE0_apply p.1, LinearIsometryEquiv.symm_apply_apply]
  let d := δ / 1000
  let shift : Space 3 := WithLp.toLp 2 ![0, d / 2, d / 2]
  let x₀ : Space 3 := axis p a - U shift
  let B : Set (Space 3) := (fun z : Space 3 => U z + x₀) ''
    {z : Space 3 | z 0 ∈ Icc 0 (1 / 100) ∧ z 1 ∈ Icc 0 d ∧ z 2 ∈ Icc 0 d}
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hsub : B ⊆ sectionTube δ p a := by
    rintro _ ⟨z, ⟨hz0, hz1, hz2⟩, rfl⟩
    refine ⟨a + z 0, ⟨by linarith [hz0.1], by linarith [hz0.2]⟩, ?_⟩
    let e := z - (z 0) • e0 - shift
    have heq : U z + x₀ - axis p (a + z 0) = U e := by
      dsimp [e, x₀, axis]
      rw [map_sub, map_sub, map_smul, hdir, add_smul]
      abel
    rw [dist_eq_norm, heq, LinearIsometryEquiv.norm_map]
    have he0 : e 0 = 0 := by simp [e, e0, shift]
    have he1 : e 1 = z 1 - d / 2 := by simp [e, e0, shift]
    have he2 : e 2 = z 2 - d / 2 := by simp [e, e0, shift]
    have hh1 : |z 1 - d / 2| ≤ d / 2 := abs_le.mpr ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
    have hh2 : |z 2 - d / 2| ≤ d / 2 := abs_le.mpr ⟨by linarith [hz2.1], by linarith [hz2.2]⟩
    have hs1 := pow_le_pow_left₀ (abs_nonneg _) hh1 2
    have hs2 := pow_le_pow_left₀ (abs_nonneg _) hh2 2
    rw [sq_abs] at hs1 hs2
    apply le_of_pow_le_pow_left₀ two_ne_zero hd
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, he0, he1, he2]
    change _ ≤ d ^ 2
    nlinarith [sq_nonneg d]
  calc
    _ = volume B := by
      rw [volume_affine_box U x₀ (by norm_num) hd hd]
      congr 1
      dsimp [d]
      ring
    _ ≤ _ := measure_mono hsub

private theorem axis_sub (p : Param) (s t : ℝ) :
    axis p t - axis p s = (t - s) • (p.1 : Space 3) := by
  unfold axis
  rw [sub_smul]
  abel

private theorem unit_dir (p : Param) : ‖(p.1 : Space 3)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp p.1.property

private theorem direction_bound {δ s t s' t' : ℝ} (hδ : 0 < δ) {p q : Param}
    {x y : Space 3} (hs : s ∈ Icc 0 (1 / 100)) (ht : t ∈ Icc (99 / 100) 1)
    (hs' : s' ∈ Icc 0 (1 / 100)) (ht' : t' ∈ Icc (99 / 100) 1)
    (hx : dist x (axis p s) ≤ δ / 1000) (hy : dist y (axis p t) ≤ δ / 1000)
    (hx' : dist x (axis q s') ≤ δ / 1000) (hy' : dist y (axis q t') ≤ δ / 1000) :
    ‖(p.1 : Space 3) - (q.1 : Space 3)‖ ≤ δ / 100 := by
  let A := t - s
  let B := t' - s'
  have hA : 98 / 100 ≤ A := by dsimp [A]; linarith [ht.1, hs.2]
  have hB : 98 / 100 ≤ B := by dsimp [B]; linarith [ht'.1, hs'.2]
  have hvec (k : Param) (s t : ℝ)
      (hx : dist x (axis k s) ≤ δ / 1000) (hy : dist y (axis k t) ≤ δ / 1000) :
      ‖(t - s) • (k.1 : Space 3) - (y - x)‖ ≤ δ / 500 := by
    rw [← axis_sub, show axis k t - axis k s - (y - x) =
      (axis k t - y) + (x - axis k s) by abel]
    have hy' : ‖axis k t - y‖ ≤ δ / 1000 := by
      rwa [norm_sub_rev, ← dist_eq_norm]
    have hx' : ‖x - axis k s‖ ≤ δ / 1000 := by rwa [← dist_eq_norm]
    exact (norm_add_le _ _).trans (by linarith)
  have hclose : ‖A • (p.1 : Space 3) - B • (q.1 : Space 3)‖ ≤ δ / 250 := by
    rw [show A • (p.1 : Space 3) - B • (q.1 : Space 3) =
      (A • (p.1 : Space 3) - (y - x)) + ((y - x) - B • (q.1 : Space 3)) by abel]
    have hp := hvec p s t hx hy
    have hq := hvec q s' t' hx' hy'
    exact (norm_add_le _ _).trans (by rw [norm_sub_rev (y - x)]; linarith)
  have hlen := abs_norm_sub_norm_le (A • (p.1 : Space 3)) (B • (q.1 : Space 3))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, unit_dir p, unit_dir q,
    abs_of_nonneg (by linarith : 0 ≤ A), abs_of_nonneg (by linarith : 0 ≤ B), mul_one, mul_one] at hlen
  have hsmall := hlen.trans hclose
  have hscaled : ‖A • ((p.1 : Space 3) - (q.1 : Space 3))‖ ≤ δ / 125 := by
    rw [show A • ((p.1 : Space 3) - (q.1 : Space 3)) =
      (A • (p.1 : Space 3) - B • (q.1 : Space 3)) + (B - A) • (q.1 : Space 3) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, unit_dir q, mul_one, Real.norm_eq_abs, abs_sub_comm B A]
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ A)] at hscaled
  nlinarith [mul_nonneg (sub_nonneg.mpr hA) (norm_nonneg ((p.1 : Space 3) - (q.1 : Space 3)))]

private theorem overlap {δ s s' : ℝ} (hδ : 0 < δ) {p q : Param} {x : Space 3}
    (hs : s ∈ Icc 0 (1 / 100)) (hs' : s' ∈ Icc 0 (1 / 100))
    (hx : dist x (axis p s) ≤ δ / 1000) (hx' : dist x (axis q s') ≤ δ / 1000)
    (hdir : ‖(p.1 : Space 3) - (q.1 : Space 3)‖ ≤ δ / 100)
    (hfin : volume (tube δ p) ≠ ∞) :
    (1 / 2 : ℝ≥0∞) * volume (tube δ p) < volume (tube δ p ∩ tube δ q) := by
  let ρ : ℝ := 9 / 10
  let W := ((1 - ρ) • axis p (1 / 2)) +ᵥ (ρ • tube δ p)
  have hmeasure : volume W = ENNReal.ofReal (ρ ^ 3) * volume (tube δ p) := by
    dsimp only [W]
    rw [measure_vadd, Measure.addHaar_smul_of_nonneg _ (by norm_num [ρ])]
    simp [Space]
  have hsub : W ⊆ tube δ p ∩ tube δ q := by
    intro z hz
    rcases hz with ⟨v, hv, rfl⟩
    rcases hv with ⟨b, ⟨t, ht, hb⟩, rfl⟩
    let j := (1 - ρ) / 2 + ρ * t
    let j' := j + s' - s
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hj0 : 1 / 20 ≤ j := by dsimp [j, ρ]; linarith
    have hj1 : j ≤ 19 / 20 := by dsimp [j, ρ]; linarith
    have hj' : j' ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [j']; linarith [hs.2, hs'.1],
      by dsimp [j']; linarith [hs.1, hs'.2]⟩
    have hcent : ‖axis p j - axis q j'‖ ≤ δ / 50 := by
      have heq : axis p j - axis q j' = (axis p s - x) + (x - axis q s') +
          (j - s) • ((p.1 : Space 3) - (q.1 : Space 3)) := by
        dsimp [axis, j']
        module
      rw [heq]
      have hp : ‖axis p s - x‖ ≤ δ / 1000 := by rwa [norm_sub_rev, ← dist_eq_norm]
      have hq : ‖x - axis q s'‖ ≤ δ / 1000 := by rwa [← dist_eq_norm]
      have hsm : ‖(j - s) • ((p.1 : Space 3) - (q.1 : Space 3))‖ ≤ δ / 100 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2] : 0 ≤ j - s)]
        calc
          _ ≤ (j - s) * (δ / 100) := mul_le_mul_of_nonneg_left hdir (by linarith [hs.2])
          _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ 1 - (j - s) by linarith [hs.1]) hδ.le]
      exact (norm_add_le _ _).trans (by linarith [norm_add_le (axis p s - x) (x - axis q s')])
    let z := (1 - ρ) • axis p (1 / 2) + ρ • b
    have hdev : ‖z - axis p j‖ ≤ ρ * δ := by
      have heq : z - axis p j = ρ • (b - axis p t) := by
        dsimp [z, axis, j]
        module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num [ρ])]
      exact mul_le_mul_of_nonneg_left (by simpa only [axis, dist_eq_norm] using hb) (by norm_num [ρ])
    change z ∈ tube δ p ∩ tube δ q
    exact ⟨⟨j, ⟨by linarith, by linarith⟩, by
        change dist z (axis p j) ≤ δ
        rw [dist_eq_norm]
        dsimp [ρ] at hdev
        linarith⟩,
      ⟨j', hj', by
        change dist z (axis q j') ≤ δ
        rw [dist_eq_norm, show z - axis q j' = (z - axis p j) + (axis p j - axis q j') by abel]
        exact (norm_add_le _ _).trans (by dsimp [ρ] at hdev; linarith)⟩⟩
  calc
    _ < ENNReal.ofReal (ρ ^ 3) * volume (tube δ p) := by
      apply ENNReal.mul_lt_mul_left (ne_of_gt (tube_volume_pos hδ p)) hfin
      have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℝ) / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [hhalf, ENNReal.ofReal_lt_ofReal_iff (by norm_num [ρ])]
      norm_num [ρ]
    _ = volume W := hmeasure.symm
    _ ≤ _ := measure_mono hsub

private def pairs (δ : ℝ) (p : Param) : Set (Space 3 × Space 3) :=
  sectionTube δ p 0 ×ˢ sectionTube δ p (99 / 100)

private theorem pairs_disjoint {δ : ℝ} (hδ : 0 < δ) {G : Finset Param}
    (hG : distinctTubes δ G) (hfin : ∀ p ∈ G, volume (tube δ p) ≠ ∞) :
    (↑G : Set Param).PairwiseDisjoint (pairs δ) := by
  intro p hp q hq hne
  refine disjoint_left.mpr ?_
  rintro ⟨x, y⟩ ⟨⟨s, hs, hx⟩, ⟨t, ht, hy⟩⟩ ⟨⟨s', hs', hx'⟩, ⟨t', ht', hy'⟩⟩
  have hs : s ∈ Icc 0 (1 / 100) := by simpa only [zero_add] using hs
  have hs' : s' ∈ Icc 0 (1 / 100) := by simpa only [zero_add] using hs'
  have ht : t ∈ Icc (99 / 100) 1 := by convert ht using 1; norm_num
  have ht' : t' ∈ Icc (99 / 100) 1 := by convert ht' using 1; norm_num
  have hdir := direction_bound hδ hs ht hs' ht' hx hy hx' hy'
  apply hG p hp q hq hne
  right
  rcases le_total (volume (tube δ p)) (volume (tube δ q)) with h | h
  · rw [max_eq_right h, inter_comm]
    rw [norm_sub_rev] at hdir
    exact overlap hδ hs' hs hx' hx hdir (hfin q hq)
  · rw [max_eq_left h]
    exact overlap hδ hs hs' hx hx' hdir (hfin p hp)

private theorem packing : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  refine ⟨100000000 ^ 2, by norm_num, ?_⟩
  intro δ hδ _ G hG K _ _ ht b hb hvol
  let μ := (volume : Measure (Space 3)).prod (volume : Measure (Space 3))
  let a : ℝ := δ ^ 2 / 100000000
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hfin p (hp : p ∈ G) : volume (tube δ p) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono (ht p hp)).trans hvol)
  have hparts : ∀ p ∈ G, MeasurableSet (pairs δ p) :=
    fun p _ => (section_meas δ p 0).prod (section_meas δ p _)
  have hsub : (⋃ p ∈ G, pairs δ p) ⊆ K ×ˢ K := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨p, hp, hpairs⟩ := hx
    exact ⟨ht p hp (section_sub hδ (by norm_num) (by norm_num) p hpairs.1),
      ht p hp (section_sub hδ (by norm_num) (by norm_num) p hpairs.2)⟩
  have hpair (p : Param) : ENNReal.ofReal a * ENNReal.ofReal a ≤ μ (pairs δ p) := by
    dsimp only [pairs, μ]
    rw [Measure.prod_prod]
    exact mul_le_mul' (section_volume hδ p 0) (section_volume hδ p _)
  have hvol' : ENNReal.ofReal ((G.card : ℝ) * a ^ 2) ≤ ENNReal.ofReal (b ^ 2) := by
    calc
      _ = ∑ _p ∈ G, (ENNReal.ofReal a * ENNReal.ofReal a) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (G.card : ℝ)), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow ha, pow_two, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ G, μ (pairs δ p) := Finset.sum_le_sum fun p _ => hpair p
      _ = μ (⋃ p ∈ G, pairs δ p) :=
        (measure_biUnion_finset (pairs_disjoint hδ hG hfin) hparts).symm
      _ ≤ μ (K ×ˢ K) := measure_mono hsub
      _ = volume K * volume K := Measure.prod_prod K K
      _ ≤ _ := by rw [ENNReal.ofReal_pow hb, pow_two]; exact mul_le_mul' hvol hvol
  have hreal := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg b)).mp hvol'
  apply (le_div_iff₀ (by positivity : 0 < a ^ 2)).mpr at hreal
  calc
    (G.card : ℝ) ≤ b ^ 2 / a ^ 2 := hreal
    _ = _ := by dsimp [a]; field_simp

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2.packing

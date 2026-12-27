import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal

private abbrev Param := Direction 3 × Space 3

private def tube (δ : ℝ) (p : Param) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}

private def bounded (S : Finset Param) : Prop :=
  ∀ p ∈ S, ‖p.2‖ ≤ 2

private def distinctTubes (δ : ℝ) (S : Finset Param) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ (p = q ∨
    (1 / 2 : ℝ≥0∞) * max (volume (tube δ p)) (volume (tube δ q)) <
      volume (tube δ p ∩ tube δ q))

private def shading (δ density : ℝ) (S : Finset Param) (Y : Param → Set (Space 3)) : Prop :=
  ∀ p ∈ S, MeasurableSet (Y p) ∧ Y p ⊆ tube δ p ∧
    ENNReal.ofReal (density * δ ^ 2) ≤ volume (Y p)

private def convexFrostman (δ l : ℝ) (S : Finset Param) : Prop :=
  ∀ K : Set (Space 3), Convex ℝ K → ∀ F ⊆ S, (∀ p ∈ F, tube δ p ⊆ K) →
    (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (l * (S.card : ℝ)) * volume K

private def shift (z : Space 3) : Param ≃ Param where
  toFun p := (p.1, p.2 - z)
  invFun p := (p.1, p.2 + z)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

private theorem shift_tube (δ : ℝ) (z : Space 3) (p : Param) :
    tube δ (shift z p) = (fun x => x + z) ⁻¹' tube δ p := by
  ext x
  change (∃ t ∈ Icc (0 : ℝ) 1, dist x ((p.2 - z) + t • (p.1 : Space 3)) ≤ δ) ↔
    ∃ t ∈ Icc (0 : ℝ) 1, dist (x + z) (p.2 + t • (p.1 : Space 3)) ≤ δ
  have he (t : ℝ) : dist x ((p.2 - z) + t • (p.1 : Space 3)) =
      dist (x + z) (p.2 + t • (p.1 : Space 3)) := by
    rw [← dist_add_right x ((p.2 - z) + t • (p.1 : Space 3)) z]
    congr 1
    abel
  simp only [he]

private theorem shift_volume (z : Space 3) (K : Set (Space 3)) :
    volume ((fun x => x + z) ⁻¹' K) = volume K :=
  (show MeasurePreserving (MeasurableEquiv.addRight z) volume volume from
    measurePreserving_add_right volume z).measure_preimage_equiv K

private theorem unitBound_of_midpoint {δ : ℝ} (hδ : δ ≤ 1 / 4) {p : Param}
    (hm : ‖p.2 + (1 / 2 : ℝ) • (p.1 : Space 3)‖ ≤ 1 / 4) :
    tube δ p ⊆ closedBall (0 : Space 3) 1 := by
  rintro x ⟨t, ht, hd⟩
  have hu : ‖(p.1 : Space 3)‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
  have hc (t : ℝ) :
      p.2 + t • (p.1 : Space 3) =
        (p.2 + (1 / 2 : ℝ) • (p.1 : Space 3)) + (t - 1 / 2) • (p.1 : Space 3) := by
    rw [sub_smul]
    abel
  have habs : |t - 1 / 2| ≤ (1 / 2 : ℝ) :=
    abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcenter : ‖p.2 + t • (p.1 : Space 3)‖ ≤ 3 / 4 := by
    rw [hc]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
    linarith
  rw [mem_closedBall, dist_zero_right]
  have hh := dist_triangle x (p.2 + t • (p.1 : Space 3)) 0
  rw [dist_zero_right, dist_zero_right] at hh
  linarith

private theorem localize : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
  classical
  obtain ⟨K, _, hKfin, hK⟩ :=
    (isCompact_closedBall (0 : Space 3) 3).finite_cover_balls (by norm_num : (0 : ℝ) < 1 / 4)
  let T := hKfin.toFinset
  have hcover (x : Space 3) (hx : ‖x‖ ≤ 3) : ∃ z ∈ T, dist x z < 1 / 4 := by
    have hh := hK (show x ∈ closedBall (0 : Space 3) 3 by simpa [mem_closedBall] using hx)
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hh
    exact ⟨z, hKfin.mem_toFinset.mpr hz, hxz⟩
  obtain ⟨z₀, hz₀, _⟩ := hcover 0 (by simp)
  have hT : T.Nonempty := ⟨z₀, hz₀⟩
  have hTnat : 0 < T.card := hT.card_pos
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hTnat
  refine ⟨(T.card : ℝ), by exact_mod_cast hTnat, ?_⟩
  intro δ hδ l density hl S Y hn hb hx hf hy
  let mid (p : Param) : Space 3 := p.2 + (1 / 2 : ℝ) • (p.1 : Space 3)
  have hmid (p : Param) (hp : p ∈ S) : ‖mid p‖ ≤ 3 := by
    have hu : ‖(p.1 : Space 3)‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, hu, mul_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [hb p hp]
  let cell (p : Param) := if h : p ∈ S then Classical.choose (hcover (mid p) (hmid p h)) else z₀
  have hcell (p : Param) (hp : p ∈ S) :
      cell p ∈ T ∧ dist (mid p) (cell p) < 1 / 4 := by
    rw [show cell p = Classical.choose (hcover (mid p) (hmid p hp)) by simp [cell, hp]]
    exact Classical.choose_spec (hcover (mid p) (hmid p hp))
  obtain ⟨z, _, hcard⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (fun p hp => (hcell p hp).1) hT (b := (S.card : ℝ) / (T.card : ℝ))
    (by rw [nsmul_eq_mul]; field_simp; norm_num)
  let U := S.filter fun p => cell p = z
  have hsize : (S.card : ℝ) ≤ (T.card : ℝ) * (U.card : ℝ) := by
    have h := (div_le_iff₀ hTpos).mp hcard
    simpa [U, mul_comm] using h
  have hU : U ⊆ S := Finset.filter_subset _ _
  have hpU : U.Nonempty := by
    have hN : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
    have hUp : (0 : ℝ) < U.card := pos_of_mul_pos_right (hN.trans_le hsize) hTpos.le
    exact Finset.card_pos.mp (by exact_mod_cast hUp)
  let e := shift z
  let F := U.image e
  let Z (q : Param) := (fun x : Space 3 => x + z) ⁻¹' Y (e.symm q)
  have hFcard : F.card = U.card := Finset.card_image_of_injective _ e.injective
  have htube (p : Param) := shift_tube δ z p
  have hsub (p : Param) (hp : p ∈ U) : tube δ (e p) ⊆ closedBall (0 : Space 3) 1 := by
    have h := (hcell p (hU hp)).2
    rw [(Finset.mem_filter.mp hp).2, dist_eq_norm] at h
    apply unitBound_of_midpoint hδ
    change ‖p.2 - z + (1 / 2 : ℝ) • (p.1 : Space 3)‖ ≤ _
    change ‖p.2 + (1 / 2 : ℝ) • (p.1 : Space 3) - z‖ < 1 / 4 at h
    rw [show p.2 - z + (1 / 2 : ℝ) • (p.1 : Space 3) =
      p.2 + (1 / 2 : ℝ) • (p.1 : Space 3) - z by abel]
    exact h.le
  refine ⟨F, Z, hpU.image _, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hsub p hp
  · intro p hp q hq hpq
    obtain ⟨p, hpU, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hqU, rfl⟩ := Finset.mem_image.mp hq
    have hne : p ≠ q := fun h => hpq (congrArg e h)
    intro h
    rcases h with heq | hi
    · exact hpq heq
    · apply hx p (hU hpU) q (hU hqU) hne
      right
      change _ * max (volume (tube δ (shift z p))) (volume (tube δ (shift z q))) <
        volume (tube δ (shift z p) ∩ tube δ (shift z q)) at hi
      rwa [htube p, htube q, ← Set.preimage_inter, shift_volume, shift_volume, shift_volume] at hi
  · intro V hV G hG hGV
    let Vold := (fun x : Space 3 => x + (-z)) ⁻¹' V
    let Gold := G.image e.symm
    have hGcard : Gold.card = G.card := Finset.card_image_of_injective _ e.symm.injective
    have hGold (q : Param) (hq : q ∈ Gold) : q ∈ S ∧ tube δ q ⊆ Vold := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      constructor
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hG hp)
        simpa using hU hv
      · intro x hx'
        have hmem : x + (-z) ∈ tube δ p := by
          have he : e (e.symm p) = p := e.apply_symm_apply p
          rw [← he, htube (e.symm p)]
          simpa using hx'
        exact hGV p hp hmem
    have h := hf Vold (hV.translate_preimage_left (-z)) Gold
      (fun q hq => (hGold q hq).1) (fun q hq => (hGold q hq).2)
    rw [hGcard, shift_volume (-z)] at h
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    rw [hFcard]
    calc
      l * (S.card : ℝ) ≤ l * ((T.card : ℝ) * (U.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsize hl
      _ = _ := by ring
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hm, hsubset, hv⟩ := hy p (hU hp)
    change MeasurableSet ((fun x : Space 3 => x + z) ⁻¹' Y (e.symm (e p))) ∧
      (fun x : Space 3 => x + z) ⁻¹' Y (e.symm (e p)) ⊆ tube δ (shift z p) ∧
      ENNReal.ofReal (density * δ ^ 2) ≤ volume ((fun x : Space 3 => x + z) ⁻¹' Y (e.symm (e p)))
    rw [e.symm_apply_apply, htube, shift_volume]
    exact ⟨hm.preimage (measurable_id.add_const z), preimage_mono hsubset, hv⟩
  · have hsubset : (⋃ q ∈ F, Z q) ⊆ (fun x : Space 3 => x + z) ⁻¹' (⋃ p ∈ S, Y p) := by
      intro x hx'
      obtain ⟨q, hq, hqx⟩ := Set.mem_iUnion₂.mp hx'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact Set.mem_iUnion₂.mpr ⟨p, hU hp, by simpa [Z] using hqx⟩
    exact (measure_mono hsubset).trans_eq (shift_volume z _)

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3.localize

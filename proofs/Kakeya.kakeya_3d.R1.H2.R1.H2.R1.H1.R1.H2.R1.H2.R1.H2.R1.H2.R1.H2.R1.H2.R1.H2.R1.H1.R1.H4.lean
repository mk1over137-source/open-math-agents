import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Wolff hairbrush bound for Katz-Tao convex families of tubes (T. Wolff, Rev. Mat. Iberoam. 11 (1995)).
-- A tube is a pair (base point, direction). At each point we choose the finest scale A ^ (-j) at which
-- a cell of nearly equal lines still carries a fixed share of the tubes through the point. Inside this
-- cell the directions are spread at relative scale 1 / A, and the hairbrush of a typical tube fills the
-- claimed volume. The convex condition is used two times: for fat tubes (cell_count) and for slabs
-- (slab_count). The pattern lemmas come from the accepted proof for direction-separated tubes.

namespace OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4

open MeasureTheory Metric Module

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A tube is given by its base point and its direction. -/
abbrev X := E3 × E3

theorem mem_tube {a v x : E3} {δ : ℝ} : x ∈ thickening δ (affineSegment ℝ a (a + v)) ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ‖x - (a + t • v)‖ < δ := by
  rw [mem_thickening_iff]
  constructor
  · rintro ⟨_, ⟨t, ⟨h0, h1⟩, rfl⟩, h⟩
    refine ⟨t, h0, h1, ?_⟩
    rw [dist_eq_norm] at h
    simpa [AffineMap.lineMap_apply, add_comm] using h
  · rintro ⟨t, h0, h1, h⟩
    refine ⟨a + t • v, ⟨t, ⟨h0, h1⟩, ?_⟩, by rwa [dist_eq_norm]⟩
    simp [AffineMap.lineMap_apply, add_comm]

theorem vol_ball_le (x : E3) {r : ℝ} (hr : 0 ≤ r) : volume (ball x r) ≤ ENNReal.ofReal (5 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 0 ≤ r ^ 3 := by positivity
  nlinarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_left Real.pi_lt_d2.le h3]

/-- Volume of a piece of a tube with parameters in an interval of length `L`. -/
theorem piece (a v : E3) (hv : ‖v‖ = 1) {δ L t0 : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) (S : Set E3)
    (hS : ∀ x ∈ S, ∃ t : ℝ, t0 ≤ t ∧ t ≤ t0 + L ∧ ‖x - (a + t • v)‖ < δ) :
    volume S ≤ ENNReal.ofReal (40 * δ ^ 2 * (L + δ)) := by
  have hcov : S ⊆ ⋃ k ∈ Finset.range (⌊L / δ⌋₊ + 1), ball (a + (t0 + k * δ) • v) (2 * δ) := by
    intro x hx
    obtain ⟨t, h0, h1, h⟩ := hS x hx
    have hq : 0 ≤ (t - t0) / δ := div_nonneg (by linarith) hδ.le
    refine Set.mem_iUnion₂.mpr ⟨⌊(t - t0) / δ⌋₊, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hδ.le)
    · have f1 := Nat.floor_le hq
      have f2 := Nat.lt_floor_add_one ((t - t0) / δ)
      set k : ℝ := (⌊(t - t0) / δ⌋₊ : ℝ)
      rw [le_div_iff₀ hδ] at f1
      rw [div_lt_iff₀ hδ] at f2
      rw [mem_ball, dist_eq_norm]
      have e : x - (a + (t0 + k * δ) • v) = (x - (a + t • v)) + (t - t0 - k * δ) • v := by
        module
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
  calc volume S ≤ volume (⋃ k ∈ Finset.range (⌊L / δ⌋₊ + 1), ball (a + (t0 + k * δ) • v) (2 * δ)) :=
        measure_mono hcov
    _ ≤ ∑ k ∈ Finset.range (⌊L / δ⌋₊ + 1), volume (ball (a + (t0 + k * δ) • v) (2 * δ)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (⌊L / δ⌋₊ + 1), ENNReal.ofReal (5 * (2 * δ) ^ 3) :=
        Finset.sum_le_sum fun k _ => vol_ball_le _ (by positivity)
    _ = ENNReal.ofReal ((⌊L / δ⌋₊ + 1 : ℕ) * (5 * (2 * δ) ^ 3)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have f1 := Nat.floor_le (div_nonneg hL hδ.le)
        rw [le_div_iff₀ hδ] at f1
        push_cast
        have hd2 : 0 ≤ 40 * δ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left f1 hd2]

theorem tube_vol (a v : E3) (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    volume (thickening δ (affineSegment ℝ a (a + v))) ≤ ENNReal.ofReal (80 * δ ^ 2) := by
  refine (piece a v hv (L := 1) (t0 := 0) hδ zero_le_one _ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    obtain ⟨t, h0, h1, h⟩ := mem_tube.mp hx
    exact ⟨t, h0, by linarith, h⟩
  · have hd2 : 0 ≤ 40 * δ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hd2]

/-- Transversality of two unit vectors at small distance. -/
theorem transv (v w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖v - w‖ ≤ 1) (p q : ℝ) :
    |p| * ‖v - w‖ ≤ 2 * ‖p • v - q • w‖ := by
  have e1 := norm_sub_sq_real v w
  have e2 := norm_sub_sq_real (p • v) (q • w)
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, hv, hw, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at e2
  rw [hv, hw] at e1
  set c := inner ℝ v w
  have hd2 : ‖v - w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hd
  have hc0 : 0 ≤ c := by nlinarith
  have hc1 : 0 ≤ 1 - c := by nlinarith [sq_nonneg ‖v - w‖]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, sq_abs, e1, e2]
  have h1 : 0 ≤ p ^ 2 * ((1 - c) * (1 + 2 * c)) := by positivity
  nlinarith [sq_nonneg (q - p * c)]

theorem inter_vol (a b v w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖v - w‖ ≤ 1)
    (hne : v ≠ w) {δ : ℝ} (hδ : 0 < δ) :
    volume (thickening δ (affineSegment ℝ a (a + v)) ∩ thickening δ (affineSegment ℝ b (b + w)))
      ≤ ENNReal.ofReal (680 * δ ^ 3 * (1 / ‖v - w‖)) := by
  have hpos : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set S := thickening δ (affineSegment ℝ a (a + v)) ∩ thickening δ (affineSegment ℝ b (b + w))
    with hSdef
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h, measure_empty]; exact zero_le
  obtain ⟨t0, _, _, ht0⟩ := mem_tube.mp hx0.1
  obtain ⟨s0, _, _, hs0⟩ := mem_tube.mp hx0.2
  have hone : 1 ≤ 1 / ‖v - w‖ := (one_le_div hpos).mpr hd
  refine (piece a v hv (L := 16 * δ / ‖v - w‖) (t0 := t0 - 8 * δ / ‖v - w‖) hδ (by positivity)
    S ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    obtain ⟨t, _, _, ht⟩ := mem_tube.mp hx.1
    obtain ⟨s, _, _, hs⟩ := mem_tube.mp hx.2
    have e : (t - t0) • v - (s - s0) • w =
        ((x0 - (a + t0 • v)) - (x - (a + t • v))) + ((x - (b + s • w)) - (x0 - (b + s0 • w))) := by
      module
    have hn : ‖(t - t0) • v - (s - s0) • w‖ ≤ 4 * δ := by
      rw [e]
      have n1 := norm_add_le ((x0 - (a + t0 • v)) - (x - (a + t • v)))
        ((x - (b + s • w)) - (x0 - (b + s0 • w)))
      have n2 := norm_sub_le (x0 - (a + t0 • v)) (x - (a + t • v))
      have n3 := norm_sub_le (x - (b + s • w)) (x0 - (b + s0 • w))
      linarith
    have hT := transv v w hv hw hd (t - t0) (s - s0)
    have hab : |t - t0| ≤ 8 * δ / ‖v - w‖ := by
      rw [le_div_iff₀ hpos]; linarith
    rw [abs_le] at hab
    refine ⟨t, by linarith [hab.1], ?_, ht⟩
    have : 16 * δ / ‖v - w‖ = 8 * δ / ‖v - w‖ + 8 * δ / ‖v - w‖ := by ring
    rw [this]
    linarith [hab.2]
  · have e : 40 * δ ^ 2 * (16 * δ / ‖v - w‖ + δ) = 640 * δ ^ 3 * (1 / ‖v - w‖) + 40 * δ ^ 3 := by
      ring
    rw [e]
    have h3 : 0 ≤ 40 * δ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hone h3]

/-- Overlap of two tubes with distance of directions truncated at `δ`. -/
theorem inter_vol' (a b v w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖v - w‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    volume (thickening δ (affineSegment ℝ a (a + v)) ∩ thickening δ (affineSegment ℝ b (b + w)))
      ≤ ENNReal.ofReal (680 * δ ^ 3 * (1 / max ‖v - w‖ δ)) := by
  rcases le_total ‖v - w‖ δ with h | h
  · rw [max_eq_right h]
    refine (measure_mono Set.inter_subset_left).trans ((tube_vol a v hv hδ h1).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have e : 680 * δ ^ 3 * (1 / δ) = 680 * δ ^ 2 := by field_simp
    rw [e]
    nlinarith [sq_nonneg δ]
  · rw [max_eq_left h]
    refine inter_vol a b v w hv hw hd ?_ hδ
    rintro rfl
    rw [sub_self, norm_zero] at h
    linarith

/-- The L2 inequality with a free parameter. -/
theorem l2 {ι : Type*} (V : Finset ι) (Y : ι → Set E3) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (l : ℝ) :
    2 * l * ∑ v ∈ V, volume.real (Y v) ≤
      ∑ v ∈ V, ∑ w ∈ V, volume.real (Y v ∩ Y w) + l ^ 2 * volume.real (⋃ v ∈ V, Y v) := by
  classical
  have hUm : MeasurableSet (⋃ v ∈ V, Y v) := Finset.measurableSet_biUnion V hm
  have hUf : volume (⋃ v ∈ V, Y v) ≠ ⊤ :=
    ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hf v hv).lt_top)).ne
  have hint : ∀ s : Set E3, MeasurableSet s → volume s ≠ ⊤ →
      Integrable (s.indicator (1 : E3 → ℝ)) volume := fun s hs hs' =>
    (integrable_indicator_iff hs).mpr (integrableOn_const hs')
  have hI : ∀ v ∈ V, Integrable ((Y v).indicator (1 : E3 → ℝ)) volume := fun v hv =>
    hint _ (hm v hv) (hf v hv)
  have hII : ∀ v ∈ V, ∀ w ∈ V, Integrable ((Y v ∩ Y w).indicator (1 : E3 → ℝ)) volume :=
    fun v hv w hw => hint _ ((hm v hv).inter (hm w hw))
      (measure_ne_top_of_subset Set.inter_subset_left (hf v hv))
  have hUI := hint _ hUm hUf
  have key : ∫ x, 2 * l * ∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x ≤
      ∫ x, (∑ v ∈ V, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : E3 → ℝ) x +
        l ^ 2 * (⋃ v ∈ V, Y v).indicator (1 : E3 → ℝ) x) := by
    refine integral_mono ((integrable_finsetSum V hI).const_mul _)
      ((integrable_finsetSum V fun v hv => integrable_finsetSum V (hII v hv)).add
        (hUI.const_mul _)) fun x => ?_
    have hsq : ∑ v ∈ V, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : E3 → ℝ) x =
        (∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [Set.inter_indicator_one]
      rfl
    show 2 * l * ∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x ≤
      ∑ v ∈ V, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : E3 → ℝ) x +
        l ^ 2 * (⋃ v ∈ V, Y v).indicator (1 : E3 → ℝ) x
    rw [hsq]
    by_cases hx : x ∈ ⋃ v ∈ V, Y v
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      nlinarith [sq_nonneg (∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x - l)]
    · have h0 : ∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x = 0 := by
        refine Finset.sum_eq_zero fun v hv => Set.indicator_of_notMem (fun h => hx ?_) _
        exact Set.mem_iUnion₂.mpr ⟨v, hv, h⟩
      rw [h0, Set.indicator_of_notMem hx]
      simp
  rw [integral_const_mul, integral_finsetSum V hI,
    integral_add (integrable_finsetSum V fun v hv => integrable_finsetSum V (hII v hv))
      (hUI.const_mul _), integral_const_mul, integral_indicator_one hUm,
    integral_finsetSum V fun v hv => integrable_finsetSum V (hII v hv)] at key
  have e1 : ∑ v ∈ V, ∫ x, (Y v).indicator (1 : E3 → ℝ) x = ∑ v ∈ V, volume.real (Y v) :=
    Finset.sum_congr rfl fun v hv => integral_indicator_one (hm v hv)
  have e2 : ∑ v ∈ V, ∫ x, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : E3 → ℝ) x =
      ∑ v ∈ V, ∑ w ∈ V, volume.real (Y v ∩ Y w) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [integral_finsetSum V (hII v hv)]
    exact Finset.sum_congr rfl fun w hw => integral_indicator_one ((hm v hv).inter (hm w hw))
  rw [e1, e2] at key
  exact key

/-- Choice of the parameter with a general row bound. -/
theorem arith2 {n U A B C Q D : ℝ} (hQ : 0 < Q) (hC : 0 < C) (hD : 0 < D)
    (hl2 : ∀ l : ℝ, 2 * l * A ≤ B + l ^ 2 * U) (hA : n * Q ≤ A) (hB : B ≤ C * n * D) :
    n * Q ^ 2 ≤ C * D * U := by
  have h := hl2 (C * D / Q)
  have h1 : 2 * (C * D / Q) * (n * Q) ≤ 2 * (C * D / Q) * A :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have e1 : 2 * (C * D / Q) * (n * Q) = 2 * (C * n * D) := by
    field_simp
  have h2 : C * n * D ≤ (C * D / Q) ^ 2 * U := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Q ^ 2 / (C * D) by positivity)
  have e2 : Q ^ 2 / (C * D) * (C * n * D) = n * Q ^ 2 := by
    field_simp
  have e3 : Q ^ 2 / (C * D) * ((C * D / Q) ^ 2 * U) = C * D * U := by
    field_simp
  rwa [e2, e3] at h3

/-- Dyadic summation of inverse distances under a linear count. -/
theorem dyadic_lin {ι : Type*} (s : Finset ι) (d : ι → ℝ) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hd : ∀ i ∈ s, δ ≤ d i)
    (hc : ∀ r, δ ≤ r → ((s.filter fun i => d i < r).card : ℝ) ≤ C * (r / δ)) (J : ℕ) :
    ∑ i ∈ s, (if d i < 2 ^ J * δ then 1 / d i else 0) ≤ 2 * C * J / δ := by
  induction J with
  | zero =>
    rw [Finset.sum_eq_zero]
    · positivity
    · intro i hi
      rw [if_neg]
      have := hd i hi
      simpa using this
  | succ J ih =>
    have hR : 0 < 2 ^ J * δ := by positivity
    have h1 : ∑ i ∈ s, (if d i < 2 ^ (J + 1) * δ then 1 / d i else 0) ≤
        ∑ i ∈ s, ((if d i < 2 ^ J * δ then 1 / d i else 0) +
          (if d i < 2 ^ (J + 1) * δ then 1 / (2 ^ J * δ) else 0)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hdi : 0 < d i := hδ.trans_le (hd i hi)
      by_cases h2 : d i < 2 ^ (J + 1) * δ
      · rw [if_pos h2, if_pos h2]
        by_cases h3 : d i < 2 ^ J * δ
        · rw [if_pos h3]
          have : 0 ≤ 1 / (2 ^ J * δ) := by positivity
          linarith
        · rw [if_neg h3, zero_add]
          exact one_div_le_one_div_of_le hR (not_lt.mp h3)
      · rw [if_neg h2, if_neg h2, add_zero]
        split_ifs
        · positivity
        · exact le_rfl
    refine h1.trans ?_
    have h8 : ∑ i ∈ s, (if d i < 2 ^ (J + 1) * δ then 1 / (2 ^ J * δ) else 0) =
        ((s.filter fun i => d i < 2 ^ (J + 1) * δ).card : ℝ) * (1 / (2 ^ J * δ)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_add_distrib, h8]
    have hge : δ ≤ 2 ^ (J + 1) * δ :=
      le_mul_of_one_le_left hδ.le (one_le_pow₀ one_le_two)
    have h4 := hc _ hge
    have h5 : ((s.filter fun i => d i < 2 ^ (J + 1) * δ).card : ℝ) * (1 / (2 ^ J * δ)) ≤
        C * (2 ^ (J + 1) * δ / δ) * (1 / (2 ^ J * δ)) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h6 : C * (2 ^ (J + 1) * δ / δ) * (1 / (2 ^ J * δ)) = 2 * C / δ := by
      rw [pow_succ]
      field_simp
    have h7 : 2 * C * ((J + 1 : ℕ) : ℝ) / δ = 2 * C * J / δ + 2 * C / δ := by
      push_cast; ring
    rw [h7]
    rw [h6] at h5
    exact add_le_add ih h5

/-- The part of a tube near a transversal line. -/
theorem near_vol (a v b w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖v - w‖ ≤ 1)
    {δ ρ α : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ) (hα : 0 < α) (hαd : α ≤ ‖v - w‖) :
    volume (thickening δ (affineSegment ℝ b (b + w)) ∩ {x | ∃ t : ℝ, ‖x - (a + t • v)‖ < ρ})
      ≤ ENNReal.ofReal (680 * δ ^ 2 * (ρ / α)) := by
  set S := thickening δ (affineSegment ℝ b (b + w)) ∩ {x | ∃ t : ℝ, ‖x - (a + t • v)‖ < ρ}
    with hSdef
  have hρ0 : 0 < ρ := hδ.trans_le hρ
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h, measure_empty]; exact zero_le
  obtain ⟨s0, _, _, hs0⟩ := mem_tube.mp hx0.1
  obtain ⟨t0, ht0⟩ := hx0.2
  refine (piece b w hw (L := 16 * (ρ / α)) (t0 := s0 - 8 * (ρ / α)) hδ (by positivity)
    S ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    obtain ⟨s, _, _, hs⟩ := mem_tube.mp hx.1
    obtain ⟨t, ht⟩ := hx.2
    have e : (s - s0) • w - (t - t0) • v =
        ((x0 - (b + s0 • w)) - (x - (b + s • w))) + ((x - (a + t • v)) - (x0 - (a + t0 • v))) := by
      module
    have hn : ‖(s - s0) • w - (t - t0) • v‖ ≤ 4 * ρ := by
      rw [e]
      have n1 := norm_add_le ((x0 - (b + s0 • w)) - (x - (b + s • w)))
        ((x - (a + t • v)) - (x0 - (a + t0 • v)))
      have n2 := norm_sub_le (x0 - (b + s0 • w)) (x - (b + s • w))
      have n3 := norm_sub_le (x - (a + t • v)) (x0 - (a + t0 • v))
      linarith
    have hT := transv w v hw hv (by rw [norm_sub_rev]; exact hd) (s - s0) (t - t0)
    rw [norm_sub_rev w v] at hT
    have hab : |s - s0| ≤ 8 * (ρ / α) := by
      rw [mul_div_assoc', le_div_iff₀ hα]
      have := mul_le_mul_of_nonneg_left hαd (abs_nonneg (s - s0))
      linarith
    rw [abs_le] at hab
    exact ⟨s, by linarith [hab.1], by linarith [hab.2], hs⟩
  · have h1 : ρ ≤ ρ / α := by
      rw [le_div_iff₀ hα]
      nlinarith [hαd.trans hd]
    have h2 : 0 ≤ 40 * δ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (hρ.trans h1) h2]

/-- Two tubes of the hairbrush that meet far from the axis have nearly coplanar directions. -/
theorem slab_dir (av v aw w az z x y y' n : E3) {δ ρ θ K : ℝ}
    (hnn : ‖n‖ = 1) (hnv : inner ℝ n v = 0) (hnw : inner ℝ n w = 0)
    (hδ : 0 < δ) (hρ : 6 * δ ≤ ρ) (hθ : 0 < θ) (hK0 : 0 ≤ K) (hzv : ‖z - v‖ ≤ 4 * θ)
    (hK : 48 * θ ≤ K * ρ)
    (h1 : x ∈ thickening δ (affineSegment ℝ aw (aw + w)))
    (h2 : x ∈ thickening δ (affineSegment ℝ az (az + z)))
    (h3 : y ∈ thickening δ (affineSegment ℝ aw (aw + w)))
    (h4 : y ∈ thickening δ (affineSegment ℝ av (av + v)))
    (h5 : y' ∈ thickening δ (affineSegment ℝ az (az + z)))
    (h6 : y' ∈ thickening δ (affineSegment ℝ av (av + v)))
    (hfar : ∀ t : ℝ, ρ ≤ ‖x - (av + t • v)‖) : |inner ℝ n z| ≤ K * δ := by
  obtain ⟨s, _, _, r1⟩ := mem_tube.mp h1
  obtain ⟨s1, _, _, r2⟩ := mem_tube.mp h2
  obtain ⟨s0, _, _, r3⟩ := mem_tube.mp h3
  obtain ⟨t0, _, _, r4⟩ := mem_tube.mp h4
  obtain ⟨s2, _, _, r5⟩ := mem_tube.mp h5
  obtain ⟨t1, _, _, r6⟩ := mem_tube.mp h6
  have e1 : (s1 - s2) • z = (s - s0) • w + (t0 - t1) • v +
      (((y' - (az + s2 • z)) - (x - (az + s1 • z))) + ((x - (aw + s • w)) - (y - (aw + s0 • w))) +
        ((y - (av + t0 • v)) - (y' - (av + t1 • v)))) := by
    module
  set R := ((y' - (az + s2 • z)) - (x - (az + s1 • z))) +
    ((x - (aw + s • w)) - (y - (aw + s0 • w))) +
        ((y - (av + t0 • v)) - (y' - (av + t1 • v))) with hR
  have hRn : ‖R‖ ≤ 6 * δ := by
    have n0 := norm_add₃_le (a := (y' - (az + s2 • z)) - (x - (az + s1 • z)))
      (b := (x - (aw + s • w)) - (y - (aw + s0 • w)))
      (c := (y - (av + t0 • v)) - (y' - (av + t1 • v)))
    have n1 := norm_sub_le (y' - (az + s2 • z)) (x - (az + s1 • z))
    have n2 := norm_sub_le (x - (aw + s • w)) (y - (aw + s0 • w))
    have n3 := norm_sub_le (y - (av + t0 • v)) (y' - (av + t1 • v))
    linarith
  have hin : (s1 - s2) * inner ℝ n z = inner ℝ n R := by
    have := congrArg (fun q => inner ℝ n q) e1
    simp only [inner_add_right, real_inner_smul_right, hnv, hnw, mul_zero, zero_add] at this
    exact this
  have hup : |s1 - s2| * |inner ℝ n z| ≤ 6 * δ := by
    rw [← abs_mul, hin]
    have := abs_real_inner_le_norm n R
    rw [hnn, one_mul] at this
    exact this.trans hRn
  have e2 : x - (av + (t1 + (s1 - s2)) • v) = (s1 - s2) • (z - v) +
      (((x - (az + s1 • z)) - (y' - (az + s2 • z))) + (y' - (av + t1 • v))) := by
    module
  have hlow : ρ ≤ |s1 - s2| * (4 * θ) + 3 * δ := by
    refine (hfar (t1 + (s1 - s2))).trans ?_
    rw [e2]
    have n0 := norm_add_le ((s1 - s2) • (z - v))
      (((x - (az + s1 • z)) - (y' - (az + s2 • z))) + (y' - (av + t1 • v)))
    have n1 := norm_add_le ((x - (az + s1 • z)) - (y' - (az + s2 • z))) (y' - (av + t1 • v))
    have n2 := norm_sub_le (x - (az + s1 • z)) (y' - (az + s2 • z))
    rw [norm_smul, Real.norm_eq_abs] at n0
    have n3 := mul_le_mul_of_nonneg_left hzv (abs_nonneg (s1 - s2))
    linarith
  have hσ : ρ ≤ 8 * θ * |s1 - s2| := by linarith
  have h7 : 6 ≤ K * |s1 - s2| := by
    have := mul_le_mul_of_nonneg_left hσ hK0
    have h8 : θ * 48 ≤ θ * (8 * (K * |s1 - s2|)) := by linarith
    have := le_of_mul_le_mul_left h8 hθ
    linarith
  have h9 : 0 < |s1 - s2| := by
    rcases (abs_nonneg (s1 - s2)).eq_or_lt with h | h
    · rw [← h] at h7; linarith
    · exact h
  have h10 : |s1 - s2| * |inner ℝ n z| ≤ |s1 - s2| * (K * δ) := by
    nlinarith [mul_le_mul_of_nonneg_right h7 hδ.le]
  exact le_of_mul_le_mul_left h10 h9

theorem exists_normal (v w : E3) :
    ∃ n : E3, ‖n‖ = 1 ∧ inner ℝ n v = 0 ∧ inner ℝ n w = 0 := by
  classical
  have hf : finrank ℝ (Submodule.span ℝ ({v, w} : Set E3)) ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ℝ) ({v, w} : Finset E3)
    rw [Finset.coe_insert, Finset.coe_singleton] at h
    exact h.trans Finset.card_le_two
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v, w} : Set E3))
  have h3 : finrank ℝ E3 = 3 := by simp
  have hne : (Submodule.span ℝ ({v, w} : Set E3))ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot, h3] at hadd
    omega
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Submodule.mem_orthogonal'] at hn
  refine ⟨(‖n‖⁻¹) • n, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn0)]
  · rw [real_inner_smul_left, hn v (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_left, hn w (Submodule.subset_span (by simp)), mul_zero]

theorem quarter {n M : ℝ} (hn : 0 < n) : n * (M / (4 * n)) = M / 4 := by
  field_simp

/-- Optimization of the free parameter in the double count. -/
theorem opt_arith {M e n q κ T : ℝ} (he : 0 < e) (hκ : 0 < κ) (hM : 0 ≤ M)
    (h : ∀ t : ℝ, 0 ≤ t → t * M / 4 - t ^ 2 / 6 * e ≤ T) (hT : T * κ ≤ n * (q * e)) :
    M ^ 2 * κ ≤ 32 * e ^ 2 * n * q := by
  have h1 := h (3 * M / (4 * e)) (by positivity)
  have h2 : 3 * M / (4 * e) * M / 4 - (3 * M / (4 * e)) ^ 2 / 6 * e = 3 * M ^ 2 / (32 * e) := by
    field_simp
    ring
  rw [h2] at h1
  have h3 := (mul_le_mul_of_nonneg_right h1 hκ.le).trans hT
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
  have h4 : 0 ≤ M ^ 2 * κ := by positivity
  linarith

open Classical in
/-- The set of directions whose shading contains `x`. -/
noncomputable def pat (V : Finset X) (Y : X → Set E3) (x : E3) : Finset X :=
  V.filter fun v => x ∈ Y v

theorem mem_pat {V : Finset X} {Y : X → Set E3} {x : E3} {v : X} :
    v ∈ pat V Y x ↔ v ∈ V ∧ x ∈ Y v := by
  classical
  unfold pat
  simp only [Finset.mem_filter]

theorem meas_pat (Y : X → Set E3) (V : Finset X) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (Q : Finset X → Prop) : MeasurableSet {x | Q (pat V Y x)} := by
  classical
  induction V using Finset.induction_on generalizing Q with
  | empty =>
    have : ∀ x, pat ∅ Y x = ∅ := by
      intro x
      ext z
      simp [mem_pat]
    simp only [this]
    exact MeasurableSet.const _
  | insert v V hv ih =>
    have h1 := ih (fun w hw => hm w (Finset.mem_insert_of_mem hw))
    have hYv := hm v (Finset.mem_insert_self v V)
    have e : {x | Q (pat (insert v V) Y x)} =
        (Y v ∩ {x | Q (insert v (pat V Y x))}) ∪ ((Y v)ᶜ ∩ {x | Q (pat V Y x)}) := by
      ext x
      by_cases hx : x ∈ Y v
      · have h : pat (insert v V) Y x = insert v (pat V Y x) := by
          ext z
          simp only [mem_pat, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact Or.inl h
            · exact Or.inr ⟨h, h'⟩
          · rintro (rfl | ⟨h, h'⟩)
            · exact ⟨Or.inl rfl, hx⟩
            · exact ⟨Or.inr h, h'⟩
        simp [h, hx]
      · have h : pat (insert v V) Y x = pat V Y x := by
          ext z
          simp only [mem_pat, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact absurd (h ▸ h') hx
            · exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩
            exact ⟨Or.inr h, h'⟩
        simp [h, hx]
    rw [e]
    exact (hYv.inter (h1 fun P => Q (insert v P))).union (hYv.compl.inter (h1 Q))

theorem fam_vol (Y : X → Set E3) (V : Finset X) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset X)) (hS : ∀ P ∈ S, P.Nonempty) :
    volume.real {x | pat V Y x ∈ S} = ∑ P ∈ S, volume.real {x | pat V Y x = P} := by
  have e : {x | pat V Y x ∈ S} = ⋃ P ∈ S, {x | pat V Y x = P} := by
    ext x
    simp
  have h1 : Set.PairwiseDisjoint (↑S) fun P => {x | pat V Y x = P} := by
    intro P _ P' _ hne
    refine Set.disjoint_left.mpr fun x hx hx' => hne ?_
    exact (show pat V Y x = P from hx).symm.trans hx'
  have h2 : ∀ P ∈ S, MeasurableSet {x | pat V Y x = P} := by
    intro P _
    exact meas_pat Y V hm fun Q => Q = P
  have h3 : ∀ P ∈ S, volume {x | pat V Y x = P} ≠ ⊤ := by
    intro P hP
    obtain ⟨v, hv⟩ := hS P hP
    by_cases hvV : v ∈ V
    · refine measure_ne_top_of_subset ?_ (hf v hvV)
      intro x hx
      have hx' : pat V Y x = P := hx
      rw [← hx'] at hv
      exact (mem_pat.mp hv).2
    · have : {x | pat V Y x = P} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => hvV ?_
        have hx' : pat V Y x = P := hx
        rw [← hx'] at hv
        exact (mem_pat.mp hv).1
      rw [this, measure_empty]
      exact ENNReal.zero_ne_top
  rw [e, measureReal_biUnion_finset h1 h2 h3]

open Classical in
theorem y_eq (Y : X → Set E3) (V : Finset X) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset X)) (hS : ∀ P ∈ S, P.Nonempty)
    (w : X) (hw : w ∈ V) :
    volume.real (Y w ∩ {x | pat V Y x ∈ S}) =
      ∑ P ∈ S, if w ∈ P then volume.real {x | pat V Y x = P} else 0 := by
  rw [← Finset.sum_filter, ← fam_vol Y V hm hf _ fun P hP => hS P (Finset.mem_filter.mp hP).1]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_filter, mem_pat]
  tauto

open Classical in
theorem pr_le (Y : X → Set E3) (V : Finset X) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset X)) (hS : ∀ P ∈ S, P.Nonempty)
    (v w : X) (hv : v ∈ V) :
    (∑ P ∈ S, if v ∈ P ∧ w ∈ P then volume.real {x | pat V Y x = P} else 0) ≤
      volume.real (Y v ∩ Y w) := by
  rw [← Finset.sum_filter, ← fam_vol Y V hm hf _ fun P hP => hS P (Finset.mem_filter.mp hP).1]
  refine measureReal_mono ?_ (measure_ne_top_of_subset Set.inter_subset_left (hf v hv))
  intro x hx
  simp only [Set.mem_setOf_eq, Finset.mem_filter, mem_pat] at hx
  exact ⟨hx.2.1.2, hx.2.2.2⟩

open Classical in
/-- Mass of a family of patterns on a set of directions. -/
theorem mass_eq (Y : X → Set E3) (V : Finset X) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset X)) (hS : ∀ P ∈ S, P.Nonempty)
    (W : Finset X) (hW : W ⊆ V) :
    ∑ w ∈ W, volume.real (Y w ∩ {x | pat V Y x ∈ S}) =
      ∑ P ∈ S, volume.real {x | pat V Y x = P} * ((W.filter fun w => w ∈ P).card : ℝ) := by
  rw [Finset.sum_congr rfl fun w hw => y_eq Y V hm hf S hS w (hW hw), Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

open Classical in
/-- Double counting: in a broad family some tube has a large hairbrush. -/
theorem local_bound (S : Finset (Finset X)) (W : Finset X) (a : Finset X → ℝ)
    (ha : ∀ P, 0 ≤ a P) {α q κ e M : ℝ} (hq : 0 ≤ q) (hκ : 0 < κ)
    (y : X → ℝ) (hy : ∀ w, y w = ∑ P ∈ S, if w ∈ P then a P else 0)
    (pr : X → X → ℝ) (hpr : ∀ v w, pr v w = ∑ P ∈ S, if v ∈ P ∧ w ∈ P then a P else 0)
    (he : e = ∑ P ∈ S, a P) (hM : M = ∑ w ∈ W, y w)
    (hpair : ∀ v ∈ W, ∀ w ∈ W, α ≤ ‖v.2 - w.2‖ → pr v w ≤ q)
    (hbroad : ∀ P ∈ S, ∀ v ∈ W, v ∈ P →
      8 * (W.filter fun w => w ∈ P ∧ ‖v.2 - w.2‖ < α).card ≤ (W.filter fun w => w ∈ P).card)
    (hhair : ∀ v ∈ W, ∀ H ⊆ W, (∀ w ∈ H, α ≤ ‖v.2 - w.2‖ ∧ 0 < pr v w ∧ M ≤ 4 * W.card * y w) →
      (H.card : ℝ) * κ ≤ e) :
    M ^ 2 * κ ≤ 32 * e ^ 2 * W.card * q := by
  have he0 : 0 ≤ e := by rw [he]; exact Finset.sum_nonneg fun P _ => ha P
  have hy0 : ∀ w, 0 ≤ y w := by
    intro w
    rw [hy]
    exact Finset.sum_nonneg fun P _ => by split_ifs <;> [exact ha P; exact le_rfl]
  have hye : ∀ w, y w ≤ e := by
    intro w
    rw [hy, he]
    exact Finset.sum_le_sum fun P _ => by split_ifs <;> [exact le_rfl; exact ha P]
  have hM0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun w _ => hy0 w
  have hMe : M ≤ W.card * e := by
    rw [hM, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun w _ => hye w
  have hn0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  rcases hM0.eq_or_lt with hMz | hMpos
  · have h0 : 0 ≤ 32 * e ^ 2 * W.card * q :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg e)) hn0) hq
    have h1 : M ^ 2 * κ = 0 := by rw [← hMz, zero_pow two_ne_zero, zero_mul]
    exact h1.le.trans h0
  have hnpos : (0 : ℝ) < W.card := by
    rcases hn0.eq_or_lt with h | h
    · rw [← h, zero_mul] at hMe; linarith
    · exact h
  have hepos : 0 < e := by
    rcases he0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hMe; linarith
    · exact h
  let good : X → Prop := fun w => M ≤ 4 * W.card * y w
  let G : X → ℝ := fun v => ∑ w ∈ W, if good w ∧ α ≤ ‖v.2 - w.2‖ then pr v w else 0
  have hup : ∀ v ∈ W, G v * κ ≤ q * e := by
    intro v hv
    set H := W.filter fun w => α ≤ ‖v.2 - w.2‖ ∧ 0 < pr v w ∧ good w with hH
    have h1 : G v ≤ H.card * q := by
      have : (H.card : ℝ) * q = ∑ w ∈ W, if α ≤ ‖v.2 - w.2‖ ∧ 0 < pr v w ∧ good w then q else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [this]
      refine Finset.sum_le_sum fun w hw => ?_
      by_cases h2 : good w ∧ α ≤ ‖v.2 - w.2‖
      · rw [if_pos h2]
        by_cases h3 : 0 < pr v w
        · rw [if_pos ⟨h2.2, h3, h2.1⟩]
          exact hpair v hv w hw h2.2
        · rw [if_neg fun h => h3 h.2.1]
          exact not_lt.mp h3
      · rw [if_neg h2, if_neg fun h => h2 ⟨h.2.2, h.1⟩]
    have h2 := hhair v hv H (Finset.filter_subset _ _) fun w hw => (Finset.mem_filter.mp hw).2
    calc G v * κ ≤ H.card * q * κ := mul_le_mul_of_nonneg_right h1 hκ.le
      _ = q * (H.card * κ) := by ring
      _ ≤ q * e := mul_le_mul_of_nonneg_left h2 hq
  have hupS : (∑ v ∈ W, G v) * κ ≤ W.card * (q * e) := by
    rw [Finset.sum_mul, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hup
  let f : Finset X → ℝ := fun P =>
    ∑ v ∈ W, ∑ w ∈ W, if (good w ∧ α ≤ ‖v.2 - w.2‖) ∧ (v ∈ P ∧ w ∈ P) then (1 : ℝ) else 0
  have hGf : ∑ v ∈ W, G v = ∑ P ∈ S, a P * f P := by
    have h1 : ∀ v w, (if good w ∧ α ≤ ‖v.2 - w.2‖ then pr v w else 0) =
        ∑ P ∈ S, a P * (if (good w ∧ α ≤ ‖v.2 - w.2‖) ∧ (v ∈ P ∧ w ∈ P) then (1 : ℝ) else 0) := by
      intro v w
      by_cases h : good w ∧ α ≤ ‖v.2 - w.2‖
      · rw [if_pos h, hpr]
        refine Finset.sum_congr rfl fun P _ => ?_
        by_cases h' : v ∈ P ∧ w ∈ P
        · rw [if_pos h', if_pos ⟨h, h'⟩, mul_one]
        · rw [if_neg h', if_neg fun h2 => h' h2.2, mul_zero]
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun P _ => ?_
        rw [if_neg fun h2 => h h2.1, mul_zero]
    calc ∑ v ∈ W, G v = ∑ v ∈ W, ∑ w ∈ W, ∑ P ∈ S,
          a P * (if (good w ∧ α ≤ ‖v.2 - w.2‖) ∧ (v ∈ P ∧ w ∈ P) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => h1 v w
      _ = ∑ v ∈ W, ∑ P ∈ S, ∑ w ∈ W,
          a P * (if (good w ∧ α ≤ ‖v.2 - w.2‖) ∧ (v ∈ P ∧ w ∈ P) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ P ∈ S, ∑ v ∈ W, ∑ w ∈ W,
          a P * (if (good w ∧ α ≤ ‖v.2 - w.2‖) ∧ (v ∈ P ∧ w ∈ P) then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ P ∈ S, a P * f P := by
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f, Finset.mul_sum]
  let m : Finset X → ℝ := fun P => ((W.filter fun w => w ∈ P).card : ℝ)
  let b : Finset X → ℝ := fun P => ((W.filter fun w => w ∈ P ∧ ¬ good w).card : ℝ)
  have hfm : ∀ P ∈ S, m P * (7 / 8 * m P - b P) ≤ f P := by
    intro P hP
    have h1 : ∀ v ∈ W.filter (fun w => w ∈ P), 7 / 8 * m P - b P ≤
        ∑ w ∈ W, if (good w ∧ α ≤ ‖v.2 - w.2‖) ∧ (v ∈ P ∧ w ∈ P) then (1 : ℝ) else 0 := by
      intro v hv
      obtain ⟨hvW, hvP⟩ := Finset.mem_filter.mp hv
      rw [Finset.sum_boole]
      have hb := hbroad P hP v hvW hvP
      have hc : (W.filter fun w => w ∈ P).card ≤
          (W.filter fun w => (good w ∧ α ≤ ‖v.2 - w.2‖) ∧ (v ∈ P ∧ w ∈ P)).card +
          (W.filter fun w => w ∈ P ∧ ¬ good w).card +
          (W.filter fun w => w ∈ P ∧ ‖v.2 - w.2‖ < α).card := by
        refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        intro w hw
        obtain ⟨hwW, hwP⟩ := Finset.mem_filter.mp hw
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases hg : good w
        · by_cases hα : α ≤ ‖v.2 - w.2‖
          · exact Or.inl (Or.inl ⟨hwW, ⟨hg, hα⟩, hvP, hwP⟩)
          · exact Or.inr ⟨hwW, hwP, not_le.mp hα⟩
        · exact Or.inl (Or.inr ⟨hwW, hwP, hg⟩)
      have hb1 : (8 : ℝ) * ((W.filter fun w => w ∈ P ∧ ‖v.2 - w.2‖ < α).card : ℝ) ≤
          ((W.filter fun w => w ∈ P).card : ℝ) := by
        exact_mod_cast hb
      have hb' : (8 : ℝ) * ((W.filter fun w => w ∈ P ∧ ‖v.2 - w.2‖ < α).card : ℝ) ≤ m P := hb1
      have hc1 : ((W.filter fun w => w ∈ P).card : ℝ) ≤
          ((W.filter fun w => (good w ∧ α ≤ ‖v.2 - w.2‖) ∧ (v ∈ P ∧ w ∈ P)).card : ℝ) +
          ((W.filter fun w => w ∈ P ∧ ¬ good w).card : ℝ) +
          ((W.filter fun w => w ∈ P ∧ ‖v.2 - w.2‖ < α).card : ℝ) := by
        exact_mod_cast hc
      have hc' : m P ≤
          ((W.filter fun w => (good w ∧ α ≤ ‖v.2 - w.2‖) ∧ (v ∈ P ∧ w ∈ P)).card : ℝ) + b P +
          ((W.filter fun w => w ∈ P ∧ ‖v.2 - w.2‖ < α).card : ℝ) := hc1
      linarith
    have h2 := Finset.card_nsmul_le_sum _ _ _ h1
    rw [nsmul_eq_mul] at h2
    refine h2.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
    intro v _ _
    exact Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num
  have hf0 : ∀ P, 0 ≤ f P := fun P =>
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num
  have hflow : ∀ P ∈ S, ∀ t : ℝ, 0 ≤ t → t / 2 * (m P - 2 * b P) - t ^ 2 / 6 ≤ f P := by
    intro P hP t ht
    have hm0 : 0 ≤ m P := Nat.cast_nonneg _
    by_cases h : m P ≤ 2 * b P
    · have h1 : t / 2 * (m P - 2 * b P) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h2 : 0 ≤ t ^ 2 / 6 := by positivity
      linarith [hf0 P]
    · have hb0 : 0 ≤ b P := Nat.cast_nonneg _
      have h1 : m P * (3 / 8 * m P) ≤ m P * (7 / 8 * m P - b P) :=
        mul_le_mul_of_nonneg_left (by linarith) hm0
      have h2 : t / 2 * (m P - 2 * b P) ≤ t / 2 * m P :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 := hfm P hP
      nlinarith [sq_nonneg (3 * m P - 2 * t)]
  have hMm : ∑ P ∈ S, a P * m P = M := by
    rw [hM, Finset.sum_congr rfl fun w _ => hy w, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hbb : ∑ P ∈ S, a P * b P ≤ M / 4 := by
    have h1 : ∑ P ∈ S, a P * b P = ∑ w ∈ W.filter (fun w => ¬ good w), y w := by
      rw [Finset.sum_congr rfl fun w _ => hy w, Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => ?_
      have h5 : (W.filter fun w => ¬ good w).filter (fun w => w ∈ P) =
          W.filter fun w => w ∈ P ∧ ¬ good w := by
        rw [Finset.filter_filter]
        exact Finset.filter_congr fun w _ => and_comm
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h5]
      exact mul_comm _ _
    rw [h1]
    have h2 : ∀ w ∈ W.filter (fun w => ¬ good w), y w ≤ M / (4 * W.card) := by
      intro w hw
      have h3 : ¬ (M ≤ 4 * W.card * y w) := (Finset.mem_filter.mp hw).2
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul]
    have h3 : ((W.filter fun w => ¬ good w).card : ℝ) ≤ W.card :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    exact quarter hnpos
  have hlow : ∀ t : ℝ, 0 ≤ t → t * M / 4 - t ^ 2 / 6 * e ≤ ∑ v ∈ W, G v := by
    intro t ht
    rw [hGf]
    have h1 : ∑ P ∈ S, a P * (t / 2 * (m P - 2 * b P) - t ^ 2 / 6) ≤ ∑ P ∈ S, a P * f P :=
      Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hflow P hP t ht) (ha P)
    have h2 : ∑ P ∈ S, a P * (t / 2 * (m P - 2 * b P) - t ^ 2 / 6) =
        t / 2 * ∑ P ∈ S, a P * m P - t * ∑ P ∈ S, a P * b P - t ^ 2 / 6 * ∑ P ∈ S, a P := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun P _ => ?_
      ring
    rw [h2, hMm, ← he] at h1
    have h3 := mul_le_mul_of_nonneg_left hbb ht
    linarith
  exact opt_arith hepos hκ hM0 hlow hupS

theorem net_exists (f : X → X) (V : Finset X) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C ⊆ V, (∀ v ∈ C, ∀ w ∈ C, v ≠ w → θ ≤ ‖f v - f w‖) ∧ ∀ v ∈ V, ∃ c ∈ C, ‖f c - f v‖ < θ := by
  classical
  obtain ⟨q, hq⟩ : ∃ q : Finset X → Prop, ∀ C, q C ↔ ∀ v ∈ C, ∀ w ∈ C, v ≠ w → θ ≤ ‖f v - f w‖ :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image (V.powerset.filter q) Finset.card
    ⟨∅, by simp [hq]⟩
  rw [Finset.mem_filter, Finset.mem_powerset, hq] at hC
  refine ⟨C, hC.1, hC.2, fun v hv => ?_⟩
  by_contra hcon
  push Not at hcon
  have hvC : v ∉ C := by
    intro h
    have := hcon v h
    rw [sub_self, norm_zero] at this
    linarith
  have h1 := hmax (insert v C) (by
    rw [Finset.mem_filter, Finset.mem_powerset, hq]
    refine ⟨Finset.insert_subset hv hC.1, ?_⟩
    intro x hx z hz hxz
    rw [Finset.mem_insert] at hx hz
    rcases hx with rfl | hx <;> rcases hz with rfl | hz
    · exact absurd rfl hxz
    · rw [norm_sub_rev]; exact hcon z hz
    · exact hcon x hx
    · exact hC.2 x hx z hz hxz)
  rw [Finset.card_insert_of_notMem hvC] at h1
  omega

/-- Volume of a box around the origin with sides along an orthonormal frame. -/
theorem box_vol (b : OrthonormalBasis (Fin 3) ℝ E3) {p q s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) :
    volume {x : E3 | |inner ℝ (b 0) x| ≤ p ∧ |inner ℝ (b 1) x| ≤ q ∧ |inner ℝ (b 2) x| ≤ s} ≤
      ENNReal.ofReal (8 * (p * q * s)) := by
  let r : Fin 3 → ℝ := ![p, q, s]
  have h1 := b.measurePreserving_repr
  have h2 := PiLp.volume_preserving_ofLp (Fin 3)
  have h3 := h2.comp h1
  have e : {x : E3 | |inner ℝ (b 0) x| ≤ p ∧ |inner ℝ (b 1) x| ≤ q ∧ |inner ℝ (b 2) x| ≤ s} =
      ((@WithLp.ofLp 2 (Fin 3 → ℝ)) ∘ b.repr) ⁻¹' (Set.Icc (-r) r) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Fin.forall_fin_succ,
      Function.comp, OrthonormalBasis.repr_apply_apply, abs_le, r]
    simp
    tauto
  rw [e, h3.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  rw [Fin.prod_univ_three]
  simp only [r, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-- An orthonormal frame with two given vectors. -/
theorem frame (w n : E3) (hw : ‖w‖ = 1) (hn : ‖n‖ = 1) (h : inner ℝ n w = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = w ∧ b 2 = n := by
  obtain ⟨m, hm, h1, h2⟩ := exists_normal w n
  have ho : Orthonormal ℝ ![w, m, n] := by
    rw [orthonormal_iff_ite]
    intro i j
    have h' : inner ℝ w n = 0 := by rw [real_inner_comm]; exact h
    have h1' : inner ℝ w m = 0 := by rw [real_inner_comm]; exact h1
    have h2' : inner ℝ n m = 0 := by rw [real_inner_comm]; exact h2
    fin_cases i <;> fin_cases j <;> simp [h, h', h1, h1', h2, h2', hw, hn, hm]
  have hc := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  refine ⟨OrthonormalBasis.mk ho hc.ge, ?_, ?_⟩
  · rw [OrthonormalBasis.coe_mk]; rfl
  · rw [OrthonormalBasis.coe_mk]; rfl

/-- The Katz-Tao convex condition for a family of tubes. -/
def KT (T : Finset X) (δ M : ℝ) : Prop :=
  ∀ (p : E3) (K : Set E3), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
    ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * δ ^ 2)
      ≤ ENNReal.ofReal M * volume K

theorem kt_count {T S : Finset X} {δ M v : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v) (hK : KT T δ M) (hS : S ⊆ T)
    (p : E3) (K : Set E3) (h1 : Convex ℝ K) (h2 : ∀ x ∈ K, -x ∈ K)
    (h3 : volume K ≤ ENNReal.ofReal v)
    (h4 : ∀ t ∈ S, ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K) :
    (S.card : ℝ) * δ ^ 2 ≤ M * v := by
  have hsub : (S.card : ℝ) ≤
      ({t | t ∈ T ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) := by
    rw [← Set.ncard_coe_finset]
    exact Nat.cast_le.mpr (Set.ncard_le_ncard (fun t ht => ⟨hS ht, h4 t ht⟩)
      (T.finite_toSet.subset fun t ht => ht.1))
  have h := (hK p K h1 h2).trans (mul_le_mul_right h3 _)
  rw [← ENNReal.ofReal_mul hM, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact (mul_le_mul_of_nonneg_right hsub (sq_nonneg δ)).trans h

theorem slab_convex (n : E3) (c : ℝ) : Convex ℝ {x : E3 | |inner ℝ n x| ≤ c} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_setOf_eq, abs_le] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hs, mul_le_mul_of_nonneg_left hx.2 hs,
    mul_le_mul_of_nonneg_left hy.1 ht, mul_le_mul_of_nonneg_left hy.2 ht]

/-- Tubes that meet the tube `w`, have direction near `w` and lie near the plane normal to `n`. -/
theorem slab_count {T S : Finset X} {δ M K r : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 ≤ M)
    (hKT : KT T δ M) (hS : S ⊆ T) (hK : 1 ≤ K) (hr : δ ≤ r) (w : X) (n : E3)
    (hw : ‖w.2‖ = 1) (hn : ‖n‖ = 1) (hnw : inner ℝ n w.2 = 0) (h1 : ∀ z ∈ S, ‖z.2‖ = 1)
    (hd : ∀ z ∈ S, ‖w.2 - z.2‖ ≤ r) (hin : ∀ z ∈ S, |inner ℝ n z.2| ≤ K * δ)
    (hmeet : ∀ z ∈ S, ∃ x, x ∈ thickening δ (affineSegment ℝ w.1 (w.1 + w.2)) ∧
      x ∈ thickening δ (affineSegment ℝ z.1 (z.1 + z.2))) :
    (S.card : ℝ) ≤ 640 * M * K * (r / δ) := by
  obtain ⟨b, hb0, hb2⟩ := frame w.2 n hw hn hnw
  have hb1w : inner ℝ (b 1) w.2 = 0 := by
    rw [← hb0]; exact b.orthonormal.2 (by decide)
  have hb1 : ‖b 1‖ = 1 := b.orthonormal.1 1
  have hr0 : 0 < r := hδ.trans_le hr
  have hKδ : δ ≤ K * δ := le_mul_of_one_le_left hδ.le hK
  have h := kt_count (v := 8 * (5 * (4 * r) * (4 * (K * δ)))) hM (by positivity) hKT hS w.1
    {x : E3 | |inner ℝ (b 0) x| ≤ 5 ∧ |inner ℝ (b 1) x| ≤ 4 * r ∧ |inner ℝ (b 2) x| ≤ 4 * (K * δ)}
    ((slab_convex _ _).inter ((slab_convex _ _).inter (slab_convex _ _)))
    (by
      intro x hx
      simpa only [Set.mem_setOf_eq, inner_neg_right, abs_neg] using hx)
    (box_vol b (by norm_num) (by positivity) (by positivity))
    (by
      intro z hz y hy
      obtain ⟨x, hx1, hx2⟩ := hmeet z hz
      obtain ⟨p, hp0, hp1, hp⟩ := mem_tube.mp hx1
      obtain ⟨s, hs0, hs1, hs⟩ := mem_tube.mp hx2
      obtain ⟨q, hq0, hq1, hq⟩ := mem_tube.mp hy
      have e : y - w.1 = p • w.2 + (q - s) • z.2 + ((y - (z.1 + q • z.2)) + ((x - (w.1 + p • w.2)) -
          (x - (z.1 + s • z.2)))) := by module
      set E := (y - (z.1 + q • z.2)) + ((x - (w.1 + p • w.2)) - (x - (z.1 + s • z.2))) with hE
      have hEn : ‖E‖ ≤ 3 * δ := by
        have n2 := norm_add_le (y - (z.1 + q • z.2)) ((x - (w.1 + p • w.2)) - (x - (z.1 + s • z.2)))
        have n3 := norm_sub_le (x - (w.1 + p • w.2)) (x - (z.1 + s • z.2))
        linarith
      have hqs : |q - s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hi : ∀ m : E3, ‖m‖ = 1 → |inner ℝ m E| ≤ 3 * δ := fun m hm => by
        have := abs_real_inner_le_norm m E
        rw [hm, one_mul] at this
        exact this.trans hEn
      have hz1 : ∀ m : E3, |(q - s) * inner ℝ m z.2| ≤ |inner ℝ m z.2| := fun m => by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hqs
      refine ⟨?_, ?_, ?_⟩
      · rw [e, hb0, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hw]
        have a1 := hi w.2 hw
        have a2 := hz1 w.2
        have a3 := abs_real_inner_le_norm w.2 z.2
        rw [hw, h1 z hz] at a3
        have a4 := abs_add_le (p * 1 ^ 2 + (q - s) * inner ℝ w.2 z.2) (inner ℝ w.2 E)
        have a5 := abs_add_le (p * 1 ^ 2) ((q - s) * inner ℝ w.2 z.2)
        have a6 : |p * 1 ^ 2| ≤ 1 := by rw [one_pow, mul_one, abs_of_nonneg hp0]; exact hp1
        linarith
      · rw [e, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hb1w, mul_zero, zero_add]
        have a1 := hi _ hb1
        have a2 := hz1 (b 1)
        have a3 := abs_real_inner_le_norm (b 1) (w.2 - z.2)
        rw [hb1, one_mul, inner_sub_right, hb1w, zero_sub, abs_neg] at a3
        have a4 := abs_add_le ((q - s) * inner ℝ (b 1) z.2) (inner ℝ (b 1) E)
        have a5 := hd z hz
        linarith
      · rw [e, hb2, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hnw, mul_zero, zero_add]
        have a1 := hi _ hn
        have a2 := hz1 n
        have a4 := abs_add_le ((q - s) * inner ℝ n z.2) (inner ℝ n E)
        have a5 := hin z hz
        linarith)
  rw [mul_div_assoc', le_div_iff₀ hδ]
  have h2 : ((S.card : ℝ) * δ) * δ ≤ (640 * M * K * r) * δ := by nlinarith
  exact le_of_mul_le_mul_right h2 hδ

/-- Coordinates of the line of a tube: the point on the plane normal to `u`, and the direction. -/
noncomputable def ln (u : E3) (t : X) : X := (t.1 - (inner ℝ t.1 u / inner ℝ t.2 u) • t.2, t.2)

theorem inner_lower {u v : E3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ‖v - u‖ ≤ 1 / 10) :
    99 / 100 ≤ inner ℝ v u := by
  have e := norm_sub_sq_real v u
  rw [hu, hv] at e
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith

/-- Two tubes with a common point: the distance of the lines is at most the angle plus `δ`. -/
theorem ln_near {u x : E3} {t s : X} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu : ‖u‖ = 1)
    (ht : ‖t.2‖ = 1 ∧ ‖t.2 - u‖ ≤ 1 / 10 ∧ ‖t.1‖ ≤ 2)
    (hs : ‖s.2‖ = 1 ∧ ‖s.2 - u‖ ≤ 1 / 10 ∧ ‖s.1‖ ≤ 2)
    (h1 : x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)))
    (h2 : x ∈ thickening δ (affineSegment ℝ s.1 (s.1 + s.2))) :
    ‖ln u t - ln u s‖ ≤ 12 * max ‖t.2 - s.2‖ δ := by
  obtain ⟨a, ha0, ha1, ha⟩ := mem_tube.mp h1
  obtain ⟨b, hb0, hb1, hb⟩ := mem_tube.mp h2
  have c1 := inner_lower hu ht.1 ht.2.1
  have c2 := inner_lower hu hs.1 hs.2.1
  set P := t.1 + a • t.2 with hP
  set P' := s.1 + b • s.2 with hP'
  set cv := inner ℝ t.2 u with hcv
  set cw := inner ℝ s.2 u with hcw
  set D := ‖t.2 - s.2‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  obtain ⟨al, hal⟩ : ∃ al, al = inner ℝ P u / cv := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be, be = inner ℝ P' u / cw := ⟨_, rfl⟩
  have hal' : al * cv = inner ℝ P u := by rw [hal]; field_simp
  have hbe' : be * cw = inner ℝ P' u := by rw [hbe]; field_simp
  have q1 : (ln u t).1 = P - al • t.2 := by
    have : al = inner ℝ t.1 u / cv + a := by
      rw [hal, hP, inner_add_left, real_inner_smul_left, add_div, mul_div_assoc, div_self (by linarith),
        mul_one]
    rw [this]; simp only [ln, hP, hcv]; module
  have q2 : (ln u s).1 = P' - be • s.2 := by
    have : be = inner ℝ s.1 u / cw + b := by
      rw [hbe, hP', inner_add_left, real_inner_smul_left, add_div, mul_div_assoc, div_self (by linarith),
        mul_one]
    rw [this]; simp only [ln, hP', hcw]; module
  have hPn : ‖P‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, ht.1, Real.norm_of_nonneg ha0]; linarith [ht.2.2]
  have hPP : ‖P - P'‖ ≤ 2 * δ := by
    have e : P - P' = (x - P') - (x - P) := by abel
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  have i1 : |inner ℝ P u| ≤ 3 := by
    have := abs_real_inner_le_norm P u
    rw [hu, mul_one] at this; linarith
  have i2 : |inner ℝ (P - P') u| ≤ 2 * δ := by
    have := abs_real_inner_le_norm (P - P') u
    rw [hu, mul_one] at this; linarith
  have i3 : |cv - cw| ≤ D := by
    have := abs_real_inner_le_norm (t.2 - s.2) u
    rw [hu, mul_one, inner_sub_left] at this; exact this
  have halb : |al| ≤ 304 / 100 := by
    rw [← hal', abs_mul, abs_of_nonneg (by linarith : 0 ≤ cv)] at i1
    nlinarith [abs_nonneg al]
  have hab : |al - be| ≤ 21 / 10 * δ + 32 / 10 * D := by
    have e : (al - be) * cw = inner ℝ (P - P') u - al * (cv - cw) := by
      rw [inner_sub_left, ← hal', ← hbe']; ring
    have h3 : |(al - be) * cw| ≤ 2 * δ + 304 / 100 * D := by
      rw [e]
      refine (abs_sub _ _).trans (add_le_add i2 ?_)
      rw [abs_mul]
      exact mul_le_mul halb i3 (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ cw)] at h3
    nlinarith [abs_nonneg (al - be)]
  have hm1 : D ≤ max D δ := le_max_left _ _
  have hm2 : δ ≤ max D δ := le_max_right _ _
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [Prod.fst_sub, q1, q2]
    have e : P - al • t.2 - (P' - be • s.2) = (P - P') - (al • (t.2 - s.2) + (al - be) • s.2) := by
      module
    rw [e]
    have n1 := norm_sub_le (P - P') (al • (t.2 - s.2) + (al - be) • s.2)
    have n2 := norm_add_le (al • (t.2 - s.2)) ((al - be) • s.2)
    rw [norm_smul, norm_smul, hs.1, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at n2
    have n3 := mul_le_mul_of_nonneg_right halb hD0
    linarith
  · rw [Prod.snd_sub]
    show D ≤ _
    linarith

/-- The number of tubes of the family whose lines are near a given line. -/
theorem cell_count {T W : Finset X} {δ M θ : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hKT : KT T δ M)
    (hθ : δ ≤ θ) (hθ1 : θ ≤ 1) (u : E3) (hu : ‖u‖ = 1)
    (hT : ∀ t ∈ T, ‖t.2‖ = 1 ∧ ‖t.2 - u‖ ≤ 1 / 10 ∧ ‖t.1‖ ≤ 2) (hW : W ⊆ T) (c : X)
    (hc : ‖c.2‖ = 1) (h : ∀ w ∈ W, ‖ln u c - ln u w‖ < 24 * θ) :
    (W.card : ℝ) ≤ 50000000 * M * (θ / δ) ^ 2 := by
  have hθ0 : 0 < θ := hδ.trans_le hθ
  obtain ⟨n, hn, hn1, -⟩ := exists_normal c.2 c.2
  obtain ⟨b, hb0, hb2⟩ := frame c.2 n hc hn hn1
  have hbn : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hb1 : inner ℝ (b 1) c.2 = 0 := by rw [← hb0]; exact b.orthonormal.2 (by decide)
  have hb2' : inner ℝ (b 2) c.2 = 0 := by rw [← hb0]; exact b.orthonormal.2 (by decide)
  have hh := kt_count (v := 8 * (103 * (100 * θ) * (100 * θ))) hM (by positivity) hKT hW (ln u c).1
    {x : E3 | |inner ℝ (b 0) x| ≤ 103 ∧ |inner ℝ (b 1) x| ≤ 100 * θ ∧ |inner ℝ (b 2) x| ≤ 100 * θ}
    ((slab_convex _ _).inter ((slab_convex _ _).inter (slab_convex _ _)))
    (by
      intro x hx
      simpa only [Set.mem_setOf_eq, inner_neg_right, abs_neg] using hx)
    (box_vol b (by norm_num) (by positivity) (by positivity))
    (by
      intro w hw y hy
      obtain ⟨s, hs0, hs1, hs⟩ := mem_tube.mp hy
      obtain ⟨g1, g2, g3⟩ := hT w (hW hw)
      have c1 := inner_lower hu g1 g2
      have hd := h w hw
      rw [Prod.norm_def, max_lt_iff] at hd
      obtain ⟨d1, d2⟩ := hd
      rw [Prod.fst_sub] at d1
      have d2' : ‖c.2 - w.2‖ < 24 * θ := d2
      obtain ⟨r, hr⟩ : ∃ r, r = inner ℝ w.1 u / inner ℝ w.2 u := ⟨_, rfl⟩
      have hrb : |r| ≤ 203 / 100 := by
        have i1 := abs_real_inner_le_norm w.1 u
        rw [hu, mul_one] at i1
        have e : r * inner ℝ w.2 u = inner ℝ w.1 u := by rw [hr]; field_simp
        rw [← e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ inner ℝ w.2 u)] at i1
        nlinarith [abs_nonneg r]
      have hsr : |s + r| ≤ 304 / 100 := by
        have := abs_add_le s r
        rw [abs_of_nonneg hs0] at this; linarith
      have e : y - (ln u c).1 = (s + r) • c.2 + ((y - (w.1 + s • w.2)) - (((ln u c).1 - (ln u w).1) +
          (s + r) • (c.2 - w.2))) := by
        have : (ln u w).1 = w.1 - r • w.2 := by rw [hr]; rfl
        rw [this]; module
      set E := (y - (w.1 + s • w.2)) - (((ln u c).1 - (ln u w).1) + (s + r) • (c.2 - w.2)) with hE
      have hEn : ‖E‖ ≤ 99 * θ := by
        have n1 := norm_sub_le (y - (w.1 + s • w.2)) (((ln u c).1 - (ln u w).1) + (s + r) • (c.2 - w.2))
        have n2 := norm_add_le ((ln u c).1 - (ln u w).1) ((s + r) • (c.2 - w.2))
        rw [norm_smul, Real.norm_eq_abs] at n2
        have n3 := mul_le_mul hsr d2'.le (norm_nonneg _) (by norm_num)
        linarith
      have hi : ∀ i, |inner ℝ (b i) E| ≤ 99 * θ := fun i => by
        have := abs_real_inner_le_norm (b i) E
        rw [hbn i, one_mul] at this
        exact this.trans hEn
      refine ⟨?_, ?_, ?_⟩
      · rw [e, inner_add_right, real_inner_smul_right, hb0, real_inner_self_eq_norm_sq, hc, one_pow, mul_one]
        have a1 := hi 0
        rw [hb0] at a1
        have a2 := abs_add_le (s + r) (inner ℝ c.2 E)
        linarith
      · rw [e, inner_add_right, real_inner_smul_right, hb1, mul_zero, zero_add]
        linarith [hi 1]
      · rw [e, inner_add_right, real_inner_smul_right, hb2', mul_zero, zero_add]
        linarith [hi 2])
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  have : 0 ≤ M * θ ^ 2 := by positivity
  nlinarith

/-- A net in the space of lines has bounded overlap. -/
theorem overlap (f : X → X) (C : Finset X) {r : ℝ} (hr : 0 < r)
    (hs : ∀ v ∈ C, ∀ w ∈ C, v ≠ w → r ≤ ‖f v - f w‖) (g : X) (hg : ∀ c ∈ C, ‖f c - g‖ ≤ 2 * r) :
    C.card ≤ 15625 := by
  classical
  have hrn : ∀ x : X, ‖r⁻¹ • x‖ = ‖x‖ / r := fun x => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, div_eq_inv_mul]
  have hsep : ∀ v ∈ C, ∀ w ∈ C, v ≠ w → 1 ≤ ‖r⁻¹ • (f v - g) - r⁻¹ • (f w - g)‖ := by
    intro v hv w hw hne
    rw [← smul_sub, sub_sub_sub_cancel_right, hrn, le_div_iff₀ hr, one_mul]
    exact hs v hv w hw hne
  have hinj : Set.InjOn (fun c => r⁻¹ • (f c - g)) C := by
    intro v hv w hw h
    by_contra hne
    have := hsep v hv w hw hne
    simp only at h
    rw [h, sub_self, norm_zero] at this
    linarith
  rw [← Finset.card_image_of_injOn hinj]
  have h := Besicovitch.card_le_of_separated (C.image fun c => r⁻¹ • (f c - g)) (by
      intro c hc
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
      rw [hrn, div_le_iff₀ hr]
      exact hg v hv)
    (by
      intro c hc d hd hne
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
      exact hsep v hv w hw fun h => hne (by rw [h]))
  have hfr : finrank ℝ X = 6 := by simp [X, E3]
  rw [hfr] at h
  exact h.trans (by norm_num)

/-- The hairbrush of one tube: tubes that meet the tube `v` at angle at least `α`. -/
theorem hairbrush {T H : Finset X} (v : X) (hv : ‖v.2‖ = 1) (Z : X → Set E3)
    {δ θ α ρ l K Mo : ℝ} (L : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ 2 ^ L * δ)
    (hMo : 0 < Mo) (hKT : KT T δ Mo) (hHT : H ⊆ T)
    (hθ : 0 < θ) (hα : 0 < α) (hl : 0 < l) (hK : 1 ≤ K) (hρ : 6 * δ ≤ ρ)
    (hρl : 1360 * ρ ≤ l * α) (hKρ : 48 * θ ≤ K * ρ)
    (h1 : ∀ w ∈ H, ‖w.2‖ = 1) (hd : ∀ w ∈ H, ∀ z ∈ H, ‖w.2 - z.2‖ ≤ 1 / 5)
    (hdv : ∀ w ∈ H, ‖v.2 - w.2‖ ≤ 1 / 5)
    (hvα : ∀ w ∈ H, α ≤ ‖v.2 - w.2‖) (hvθ : ∀ w ∈ H, ‖w.2 - v.2‖ ≤ 4 * θ)
    (hmeet : ∀ w ∈ H, ∃ y, y ∈ thickening δ (affineSegment ℝ v.1 (v.1 + v.2)) ∧
      y ∈ thickening δ (affineSegment ℝ w.1 (w.1 + w.2)))
    (hm : ∀ w ∈ H, MeasurableSet (Z w))
    (hsub : ∀ w ∈ H, Z w ⊆ thickening δ (affineSegment ℝ w.1 (w.1 + w.2)))
    (hvol : ∀ w ∈ H, l * δ ^ 2 ≤ volume.real (Z w)) :
    (H.card : ℝ) * (l ^ 2 * δ ^ 2) ≤
      3481600 * Mo * K * ((L : ℝ) + 1) * volume.real (⋃ w ∈ H, Z w) := by
  classical
  have hρ0 : 0 < ρ := by linarith
  set F : Set E3 := {x | ∃ t : ℝ, ‖x - (v.1 + t • v.2)‖ < ρ} with hFdef
  have hFm : MeasurableSet F := by
    have e : F = ⋃ t : ℝ, ball (v.1 + t • v.2) ρ := by
      ext x
      simp [hFdef, dist_eq_norm]
    rw [e]
    exact (isOpen_iUnion fun t => isOpen_ball).measurableSet
  have hZle : ∀ w ∈ H, volume (Z w) ≤ ENNReal.ofReal (80 * δ ^ 2) := fun w hw =>
    (measure_mono (hsub w hw)).trans (tube_vol w.1 w.2 (h1 w hw) hδ hδ1)
  have hZf : ∀ w ∈ H, volume (Z w) ≠ ⊤ := fun w hw =>
    ((hZle w hw).trans_lt ENNReal.ofReal_lt_top).ne
  have hXm : ∀ w ∈ H, MeasurableSet (Z w \ F) := fun w hw => (hm w hw).diff hFm
  have hXf : ∀ w ∈ H, volume (Z w \ F) ≠ ⊤ := fun w hw =>
    measure_ne_top_of_subset Set.diff_subset (hZf w hw)
  have hXvol : ∀ w ∈ H, l / 2 * δ ^ 2 ≤ volume.real (Z w \ F) := by
    intro w hw
    have hnear := near_vol v.1 v.2 w.1 w.2 hv (h1 w hw) ((hdv w hw).trans (by norm_num)) hδ
      (by linarith : δ ≤ ρ) hα (hvα w hw)
    have hnearR : volume.real (thickening δ (affineSegment ℝ w.1 (w.1 + w.2)) ∩ F) ≤
        680 * δ ^ 2 * (ρ / α) := ENNReal.toReal_le_of_le_ofReal (by positivity) hnear
    have hnf : volume (thickening δ (affineSegment ℝ w.1 (w.1 + w.2)) ∩ F) ≠ ⊤ :=
      (hnear.trans_lt ENNReal.ofReal_lt_top).ne
    have hcov : Z w ⊆ (Z w \ F) ∪ (thickening δ (affineSegment ℝ w.1 (w.1 + w.2)) ∩ F) := by
      intro x hx
      by_cases hxF : x ∈ F
      · exact Or.inr ⟨hsub w hw hx, hxF⟩
      · exact Or.inl ⟨hx, hxF⟩
    have hle := (measureReal_mono hcov (measure_union_ne_top (hXf w hw) hnf)).trans
      (measureReal_union_le _ _)
    have h2 : 680 * δ ^ 2 * (ρ / α) ≤ l / 2 * δ ^ 2 := by
      have : ρ / α ≤ l / 1360 := by
        rw [div_le_div_iff₀ hα (by norm_num)]; linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 680 * δ ^ 2)]
    linarith [hvol w hw]
  have hK0 : 0 ≤ K := by linarith
  have hrow : ∀ w ∈ H, ∑ z ∈ H, volume.real ((Z w \ F) ∩ (Z z \ F)) ≤
      870400 * Mo * K * ((L : ℝ) + 1) * δ ^ 2 := by
    intro w hw
    obtain ⟨n, hn1, hnv, hnw⟩ := exists_normal v.2 w.2
    set S := H.filter fun z => |inner ℝ n z.2| ≤ K * δ ∧
      ∃ x, x ∈ thickening δ (affineSegment ℝ w.1 (w.1 + w.2)) ∧
        x ∈ thickening δ (affineSegment ℝ z.1 (z.1 + z.2)) with hSdef
    have q2 : ∑ z ∈ H, volume.real ((Z w \ F) ∩ (Z z \ F)) ≤
        ∑ z ∈ S, 680 * δ ^ 3 * (1 / max ‖w.2 - z.2‖ δ) := by
      rw [hSdef, Finset.sum_filter]
      refine Finset.sum_le_sum fun z hzH => ?_
      rcases ((Z w \ F) ∩ (Z z \ F)).eq_empty_or_nonempty with h | ⟨x, hx⟩
      · rw [h, measureReal_empty]
        split_ifs
        · positivity
        · exact le_rfl
      · obtain ⟨y, hy1, hy2⟩ := hmeet w hw
        obtain ⟨y', hy1', hy2'⟩ := hmeet z hzH
        have hfar : ∀ t : ℝ, ρ ≤ ‖x - (v.1 + t • v.2)‖ := by
          intro t
          by_contra hlt
          exact hx.1.2 ⟨t, not_le.mp hlt⟩
        have hsl := slab_dir v.1 v.2 w.1 w.2 z.1 z.2 x y y' n hn1 hnv hnw hδ hρ hθ hK0
          (hvθ z hzH) hKρ (hsub w hw hx.1.1) (hsub z hzH hx.2.1) hy2 hy1 hy2' hy1' hfar
        rw [if_pos ⟨hsl, x, hsub w hw hx.1.1, hsub z hzH hx.2.1⟩]
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        exact (measure_mono (Set.inter_subset_inter (Set.diff_subset.trans (hsub w hw))
          (Set.diff_subset.trans (hsub z hzH)))).trans
          (inter_vol' w.1 z.1 w.2 z.2 (h1 w hw) (h1 z hzH)
            ((hd w hw z hzH).trans (by norm_num)) hδ hδ1)
    have hSm : ∀ z ∈ S, z ∈ H ∧ |inner ℝ n z.2| ≤ K * δ ∧
      ∃ x, x ∈ thickening δ (affineSegment ℝ w.1 (w.1 + w.2)) ∧
        x ∈ thickening δ (affineSegment ℝ z.1 (z.1 + z.2)) := fun z hz => Finset.mem_filter.mp hz
    have q3 : ∑ z ∈ S, 1 / max ‖w.2 - z.2‖ δ ≤ 2 * (640 * Mo * K) * ((L : ℝ) + 1) / δ := by
      have h := dyadic_lin S (fun z => max ‖w.2 - z.2‖ δ) hδ (by positivity : 0 ≤ 640 * Mo * K)
        (fun z _ => le_max_right _ _)
        (fun r hr => slab_count hδ hδ1 hMo.le hKT
          (fun z hz => hHT (hSm z (Finset.mem_filter.mp hz).1).1) hK hr w n (h1 w hw) hn1 hnw
          (fun z hz => h1 z (hSm z (Finset.mem_filter.mp hz).1).1)
          (fun z hz => (le_max_left _ _).trans (Finset.mem_filter.mp hz).2.le)
          (fun z hz => (hSm z (Finset.mem_filter.mp hz).1).2.1)
          (fun z hz => (hSm z (Finset.mem_filter.mp hz).1).2.2)) (L + 1)
      push_cast at h
      refine le_trans (le_of_eq ?_) h
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [if_pos]
      have h2 := hd w hw z (hSm z hz).1
      rw [pow_succ]
      exact max_lt (by linarith) (by linarith)
    rw [← Finset.mul_sum] at q2
    have q4 : 680 * δ ^ 3 * ∑ z ∈ S, 1 / max ‖w.2 - z.2‖ δ ≤
        680 * δ ^ 3 * (2 * (640 * Mo * K) * ((L : ℝ) + 1) / δ) :=
      mul_le_mul_of_nonneg_left q3 (by positivity)
    have q5 : 680 * δ ^ 3 * (2 * (640 * Mo * K) * ((L : ℝ) + 1) / δ) =
        870400 * Mo * K * ((L : ℝ) + 1) * δ ^ 2 := by
      field_simp
      ring
    linarith
  have hB : ∑ w ∈ H, ∑ z ∈ H, volume.real ((Z w \ F) ∩ (Z z \ F)) ≤
      870400 * Mo * K * ((L : ℝ) + 1) * (H.card : ℝ) * δ ^ 2 := by
    refine (Finset.sum_le_card_nsmul H _ _ hrow).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]
    ring
  have hA : (H.card : ℝ) * (l / 2 * δ ^ 2) ≤ ∑ w ∈ H, volume.real (Z w \ F) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hXvol
  have hfin := arith2 (by positivity : (0 : ℝ) < l / 2 * δ ^ 2)
    (by positivity : (0 : ℝ) < 870400 * Mo * K * ((L : ℝ) + 1))
    (by positivity : (0 : ℝ) < δ ^ 2) (l2 H (fun w => Z w \ F) hXm hXf) hA hB
  have hUf : volume (⋃ w ∈ H, Z w) ≠ ⊤ :=
    ((measure_biUnion_finset_le H Z).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hZf v hv).lt_top)).ne
  have hUU : volume.real (⋃ w ∈ H, (Z w \ F)) ≤ volume.real (⋃ w ∈ H, Z w) :=
    measureReal_mono (Set.iUnion₂_mono fun w _ => Set.diff_subset) hUf
  have hd2 : 0 < δ ^ 2 := by positivity
  have h5 : δ ^ 2 * ((H.card : ℝ) * (l ^ 2 * δ ^ 2)) ≤
      δ ^ 2 * (3481600 * Mo * K * ((L : ℝ) + 1) * volume.real (⋃ w ∈ H, (Z w \ F))) := by
    have e : (H.card : ℝ) * (l / 2 * δ ^ 2) ^ 2 =
      δ ^ 2 * ((H.card : ℝ) * (l ^ 2 * δ ^ 2)) / 4 := by ring
    rw [e] at hfin
    linarith
  refine (le_of_mul_le_mul_left h5 hd2).trans ?_
  exact mul_le_mul_of_nonneg_left hUU (by positivity)

/-- Choice of the finest scale at which one cell still carries a fixed share of the pattern. -/
theorem sel_exists (f : X → X) (V P : Finset X) (hPV : P ⊆ V) (hP : P.Nonempty)
    (hdiam : ∀ v ∈ P, ∀ w ∈ P, ‖v.2 - w.2‖ ≤ 1 / 5) (J : ℕ) (θ : ℕ → ℝ) (h0 : θ 0 = 1)
    (hnear : ∀ j ≤ J, ∀ v ∈ P, ∀ w ∈ P, ‖v.2 - w.2‖ < θ j → ‖f v - f w‖ ≤ 12 * θ j)
    (C : ℕ → Finset X) (hC : ∀ j, ∀ v ∈ V, ∃ c ∈ C j, ‖f c - f v‖ < 12 * θ j) :
    ∃ i : (_ : ℕ) × X, i ∈ (Finset.range (J + 1)).sigma C ∧
      P.card ≤ 8 ^ i.1 * (P.filter fun w => ‖f i.2 - f w‖ < 24 * θ i.1).card ∧
      (i.1 < J → ∀ v ∈ P, 8 ^ (i.1 + 1) * (P.filter fun w => ‖v.2 - w.2‖ < θ (i.1 + 1)).card <
        P.card) := by
  classical
  let q : ℕ → Prop := fun j =>
    ∃ v ∈ P, P.card ≤ 8 ^ j * (P.filter fun w => ‖v.2 - w.2‖ < θ j).card
  have hq0 : q 0 := by
    obtain ⟨v, hv⟩ := hP
    refine ⟨v, hv, ?_⟩
    rw [pow_zero, one_mul]
    refine Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨hw, ?_⟩
    rw [h0]
    linarith [hdiam v hv w hw]
  set j := Nat.findGreatest q J with hj
  have hqj : q j := Nat.findGreatest_spec (Nat.zero_le J) hq0
  have hjJ : j ≤ J := Nat.findGreatest_le J
  have hnext : j < J → ∀ v ∈ P, 8 ^ (j + 1) * (P.filter fun w => ‖v.2 - w.2‖ < θ (j + 1)).card <
      P.card := by
    intro hlt v hv
    by_contra hcon
    exact Nat.findGreatest_is_greatest (P := q) (n := J) (Nat.lt_succ_self j) hlt
      ⟨v, hv, not_lt.mp hcon⟩
  obtain ⟨v, hv, h⟩ := hqj
  obtain ⟨c, hc, hcv⟩ := hC j v (hPV hv)
  refine ⟨⟨j, c⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjJ), hc⟩, ?_, hnext⟩
  refine h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun w hw => ?_))
  obtain ⟨hwP, hw⟩ := Finset.mem_filter.mp hw
  refine Finset.mem_filter.mpr ⟨hwP, ?_⟩
  have e : f c - f w = (f c - f v) + (f v - f w) := by abel
  show ‖f c - f w‖ < 24 * θ j
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  linarith [hnear j hjJ v hv w hwP hw]

/-- Final arithmetic in one cell. -/
theorem cell_arith {δ A θ M e n : ℝ} (hδ : 0 < δ) (hA : 10 ^ 6 ≤ A) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hM : 0 < M)
    (h : M ^ 2 * (δ ^ 2 / (2727346176000 * A ^ 10)) ≤ 32 * e ^ 2 * n * (680 * δ ^ 3 * (A / θ)))
    (hlow : 4 / A ^ 2 * n * δ ^ 2 ≤ M) (hup : M ≤ n * (80 * δ ^ 2))
    (he : 0 ≤ e) (hn : n ≤ 50000000 * A * (θ / δ) ^ 2) :
    Real.sqrt δ * M ≤ A ^ 10 * e := by
  have hA0 : 0 < A := by linarith
  have e1 : M ^ 2 * (δ ^ 2 / (2727346176000 * A ^ 10)) * (2727346176000 * A ^ 10 * θ / δ ^ 2) =
      M ^ 2 * θ := by field_simp
  have e2 : 32 * e ^ 2 * n * (680 * δ ^ 3 * (A / θ)) * (2727346176000 * A ^ 10 * θ / δ ^ 2) =
      59347052789760000 * e ^ 2 * n * δ * A ^ 11 := by
    field_simp
    ring
  have h1 : M ^ 2 * θ ≤ 59347052789760000 * e ^ 2 * n * δ * A ^ 11 := by
    rw [← e1, ← e2]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have h2 : 4 * n * δ ^ 2 ≤ M * A ^ 2 := by
    have : 4 / A ^ 2 * n * δ ^ 2 = 4 * n * δ ^ 2 / A ^ 2 := by ring
    rw [this, div_le_iff₀ (by positivity)] at hlow
    exact hlow
  have h3 : M * (M * θ * δ) ≤ M * (14836763197440000 * e ^ 2 * A ^ 13) := by
    have a1 := mul_le_mul_of_nonneg_right h1 hδ.le
    have a2 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 14836763197440000 * e ^ 2 * A ^ 11)
    calc M * (M * θ * δ) = M ^ 2 * θ * δ := by ring
      _ ≤ _ := a1
      _ = 14836763197440000 * e ^ 2 * A ^ 11 * (4 * n * δ ^ 2) := by ring
      _ ≤ _ := a2
      _ = _ := by ring
  have h4 : M * θ * δ ≤ 14836763197440000 * e ^ 2 * A ^ 13 := le_of_mul_le_mul_left h3 hM
  have h5 : M ≤ 4000000000 * A * θ := by
    have a1 : n * (80 * δ ^ 2) ≤ 50000000 * A * (θ / δ) ^ 2 * (80 * δ ^ 2) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    have a2 : 50000000 * A * (θ / δ) ^ 2 * (80 * δ ^ 2) = 4000000000 * A * (θ * θ) := by
      field_simp; norm_num
    have a3 : 4000000000 * A * (θ * θ) ≤ 4000000000 * A * θ :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have h6 : M ^ 2 * δ ≤ 59347052789760000000000000 * e ^ 2 * A ^ 14 := by
    have a1 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ M * δ)
    have a2 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4000000000 * A)
    calc M ^ 2 * δ = M * (M * δ) := by ring
      _ ≤ _ := a1
      _ = 4000000000 * A * (M * θ * δ) := by ring
      _ ≤ _ := a2
      _ = _ := by ring
  have h7 : (59347052789760000000000000 : ℝ) ≤ A ^ 6 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hA 6)
  have h8 : M ^ 2 * δ ≤ (A ^ 10 * e) ^ 2 := by
    have a1 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ e ^ 2 * A ^ 14)
    calc M ^ 2 * δ ≤ 59347052789760000000000000 * e ^ 2 * A ^ 14 := h6
      _ = 59347052789760000000000000 * (e ^ 2 * A ^ 14) := by ring
      _ ≤ A ^ 6 * (e ^ 2 * A ^ 14) := a1
      _ = (A ^ 10 * e) ^ 2 := by ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hδ.le]
  linarith

set_option maxHeartbeats 1000000 in
open Classical in
/-- The estimate for the part of the union selected by one scale and one cell. -/
theorem cell {δ A θ : ℝ} (L : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 10 ^ 6 ≤ A)
    (hL : 1 ≤ 2 ^ L * δ) (hL2 : (L : ℝ) + 1 ≤ A ^ 2) (hθδ : δ ≤ θ) (hθ1 : θ ≤ 1)
    (V : Finset X) (Y : X → Set E3) (f : X → X) (hf2 : ∀ t, (f t).2 = t.2) (hKT : KT V δ A)
    (hV : ∀ v ∈ V, ‖v.2‖ = 1)
    (hdist : ∀ v ∈ V, ∀ w ∈ V, ‖v.2 - w.2‖ ≤ 1 / 5)
    (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hsub : ∀ v ∈ V, Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2)))
    (hle : ∀ v ∈ V, volume (Y v) ≤ ENNReal.ofReal (80 * δ ^ 2))
    (c : X) (S : Finset (Finset X)) (hS : ∀ P ∈ S, P.Nonempty) (hSV : ∀ P ∈ S, P ⊆ V)
    (hbr : 13600 * A ^ 3 * δ ≤ θ → ∀ P ∈ S, ∀ v ∈ P,
      8 * (P.filter fun w => ‖v.2 - w.2‖ < θ / A).card ≤ (P.filter fun w => ‖f c - f w‖ < 24 * θ).card)
    (W : Finset X) (hW : W = V.filter fun w => ‖f c - f w‖ < 24 * θ)
    (hn : (W.card : ℝ) ≤ 50000000 * A * (θ / δ) ^ 2) (M e : ℝ)
    (hM : M = ∑ w ∈ W, volume.real (Y w ∩ {x | pat V Y x ∈ S}))
    (he : e = volume.real {x | pat V Y x ∈ S}) :
    M ≤ 4 / A ^ 2 * W.card * δ ^ 2 ∨ Real.sqrt δ * M ≤ A ^ 10 * e := by
  have hf : ∀ v ∈ V, volume (Y v) ≠ ⊤ := fun v hv =>
    ((hle v hv).trans_lt ENNReal.ofReal_lt_top).ne
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hθ : 0 < θ := hδ.trans_le hθδ
  have hWV : W ⊆ V := by rw [hW]; exact Finset.filter_subset _ _
  have hWc : ∀ w ∈ W, ‖f c - f w‖ < 24 * θ := fun w hw => by
    rw [hW] at hw; exact (Finset.mem_filter.mp hw).2
  have hSm : MeasurableSet {x | pat V Y x ∈ S} := meas_pat Y V hm fun Q => Q ∈ S
  have hSf : volume {x | pat V Y x ∈ S} ≠ ⊤ := by
    have h1 : volume (⋃ v ∈ V, Y v) ≠ ⊤ :=
      ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
        (hf v hv).lt_top)).ne
    refine measure_ne_top_of_subset ?_ h1
    intro x hx
    obtain ⟨v, hv⟩ := hS _ hx
    exact Set.mem_iUnion₂.mpr ⟨v, (mem_pat.mp hv).1, (mem_pat.mp hv).2⟩
  have he0 : 0 ≤ e := by rw [he]; exact measureReal_nonneg
  have hyle : ∀ w ∈ W, volume.real (Y w ∩ {x | pat V Y x ∈ S}) ≤ 80 * δ ^ 2 := fun w hw =>
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono Set.inter_subset_left).trans (hle w (hWV hw)))
  have hye : ∀ w ∈ W, volume.real (Y w ∩ {x | pat V Y x ∈ S}) ≤ e := fun w _ => by
    rw [he]; exact measureReal_mono Set.inter_subset_right hSf
  have hup : M ≤ W.card * (80 * δ ^ 2) := by
    rw [hM, ← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hyle
  have hMe : M ≤ W.card * e := by
    rw [hM, ← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hye
  have hM0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun w _ => measureReal_nonneg
  by_cases hlow : M ≤ 4 / A ^ 2 * W.card * δ ^ 2
  · exact Or.inl hlow
  refine Or.inr ?_
  have hlow' := not_le.mp hlow
  have hMpos : 0 < M := lt_of_le_of_lt (by positivity) hlow'
  by_cases hsm : 13600 * A ^ 3 * δ ≤ θ
  swap
  · -- few tubes: the trivial bound is enough
    have h1 : θ / δ ≤ 13600 * A ^ 3 := by
      rw [div_le_iff₀ hδ]; exact (not_le.mp hsm).le
    have h2 : (W.card : ℝ) ≤ A ^ 10 := by
      have a1 := pow_le_pow_left₀ (by positivity) h1 2
      have a2 : (9248000000000000 : ℝ) ≤ A ^ 3 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hA 3)
      have a3 := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ A ^ 7)
      calc (W.card : ℝ) ≤ 50000000 * A * (θ / δ) ^ 2 := hn
        _ ≤ 50000000 * A * (13600 * A ^ 3) ^ 2 := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = 9248000000000000 * A ^ 7 := by ring
        _ ≤ A ^ 3 * A ^ 7 := a3
        _ = A ^ 10 := by ring
    have h3 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
    have h4 : Real.sqrt δ * M ≤ 1 * M := mul_le_mul_of_nonneg_right h3 hM0
    have h5 := mul_le_mul_of_nonneg_right h2 he0
    linarith
  set aa : Finset X → ℝ := fun P => volume.real {x | pat V Y x = P} with haa
  let y : X → ℝ := fun w => ∑ P ∈ S, if w ∈ P then aa P else 0
  let pr : X → X → ℝ := fun v w => ∑ P ∈ S, if v ∈ P ∧ w ∈ P then aa P else 0
  have hyy : ∀ w ∈ W, volume.real (Y w ∩ {x | pat V Y x ∈ S}) = y w := fun w hw =>
    y_eq Y V hm hf S hS w (hWV hw)
  have hprle : ∀ v ∈ W, ∀ w ∈ W, pr v w ≤ volume.real (Y v ∩ Y w) := fun v hv w _ =>
    pr_le Y V hm hf S hS v w (hWV hv)
  have hα : 0 < θ / A := by positivity
  have hne : ∀ v w : X, θ / A ≤ ‖v.2 - w.2‖ → v.2 ≠ w.2 := by
    intro v w h hvw
    rw [hvw, sub_self, norm_zero] at h
    linarith
  have key := local_bound S W aa (fun P => measureReal_nonneg) (α := θ / A)
    (q := 680 * δ ^ 3 * (A / θ)) (κ := δ ^ 2 / (2727346176000 * A ^ 10)) (e := e) (M := M)
    (by positivity) (by positivity) y (fun _ => rfl) pr (fun _ _ => rfl)
    (by rw [he]; exact fam_vol Y V hm hf S hS)
    (by rw [hM]; exact Finset.sum_congr rfl hyy)
    (by
      intro v hv w hw hvw
      refine (hprle v hv w hw).trans ?_
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      refine (measure_mono (Set.inter_subset_inter (hsub v (hWV hv)) (hsub w (hWV hw)))).trans ?_
      refine (inter_vol v.1 w.1 v.2 w.2 (hV v (hWV hv)) (hV w (hWV hw))
        ((hdist v (hWV hv) w (hWV hw)).trans (by norm_num)) (hne v w hvw) hδ).trans ?_
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := one_div_le_one_div_of_le hα hvw
      rwa [one_div_div] at this)
    (by
      intro P hP v _ hvP
      have h := hbr hsm P hP v hvP
      have e1 : (W.filter fun w => w ∈ P) = P.filter fun w => ‖f c - f w‖ < 24 * θ := by
        ext w
        rw [hW]
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h2, h3⟩; exact ⟨⟨hSV P hP h2, h3⟩, h2⟩
      rw [e1]
      refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) h
      intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr hw')
    (by
      intro v hv H hHW hH
      have hHV : ∀ w ∈ H, w ∈ V := fun w hw => hWV (hHW hw)
      have hb := hairbrush v (hV v (hWV hv)) (fun w => Y w ∩ {x | pat V Y x ∈ S})
        (δ := δ) (θ := 12 * θ) (α := θ / A) (ρ := θ / (1360 * A ^ 3)) (l := 1 / A ^ 2)
        (K := 783360 * A ^ 3) L hδ hδ1 hL hA0 hKT hHV (by positivity) hα (by positivity)
        (by
          have := one_le_pow₀ (n := 3) hA1
          linarith)
        (by
          rw [le_div_iff₀ (by positivity)]
          have : 0 ≤ A ^ 3 * δ := by positivity
          linarith)
        (le_of_eq (by field_simp)) (le_of_eq (by field_simp; norm_num))
        (fun w hw => hV w (hHV w hw))
        (fun w hw z hz => hdist w (hHV w hw) z (hHV z hz))
        (fun w hw => hdist v (hWV hv) w (hHV w hw))
        (fun w hw => (hH w hw).1)
        (fun w hw => by
          have h1 := hWc v hv
          have h2 := hWc w (hHW hw)
          rw [Prod.norm_def, max_lt_iff, Prod.snd_sub, hf2, hf2] at h1 h2
          have e1 : w.2 - v.2 = (c.2 - v.2) - (c.2 - w.2) := by abel
          rw [e1]
          exact (norm_sub_le _ _).trans (by linarith [h1.2, h2.2]))
        (fun w hw => by
          have h1 := (hH w hw).2.1.trans_le (hprle v hv w (hHW hw))
          rcases (Y v ∩ Y w).eq_empty_or_nonempty with h2 | ⟨x, hx⟩
          · rw [h2, measureReal_empty] at h1
            exact absurd h1 (lt_irrefl _)
          · exact ⟨x, hsub v (hWV hv) hx.1, hsub w (hHV w hw) hx.2⟩)
        (fun w hw => (hm w (hHV w hw)).inter hSm)
        (fun w hw => Set.inter_subset_left.trans (hsub w (hHV w hw)))
        (fun w hw => by
          have h1 := (hH w hw).2.2
          rw [← hyy w (hHW hw)] at h1
          have hnpos : (0 : ℝ) < W.card :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, hHW hw⟩)
          have h2 : 4 * (W.card : ℝ) * (1 / A ^ 2 * δ ^ 2) ≤
              4 * (W.card : ℝ) * volume.real (Y w ∩ {x | pat V Y x ∈ S}) := by
            refine le_trans (le_trans (le_of_eq ?_) hlow'.le) h1
            ring
          exact le_of_mul_le_mul_left h2 (by positivity))
      have hU : volume.real (⋃ w ∈ H, (Y w ∩ {x | pat V Y x ∈ S})) ≤ e := by
        rw [he]
        exact measureReal_mono (Set.iUnion₂_subset fun w _ => Set.inter_subset_right) hSf
      have h2 : 3481600 * A * (783360 * A ^ 3) * ((L : ℝ) + 1) *
          volume.real (⋃ w ∈ H, (Y w ∩ {x | pat V Y x ∈ S})) ≤
          3481600 * A * (783360 * A ^ 3) * A ^ 2 * e := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by positivity)) hU measureReal_nonneg
          (by positivity)
      have h3 := hb.trans h2
      have h4 := mul_le_mul_of_nonneg_right h3
        (by positivity : 0 ≤ 1 / (2727346176000 * A ^ 6))
      have e1 : 3481600 * A * (783360 * A ^ 3) * A ^ 2 * e * (1 / (2727346176000 * A ^ 6)) = e := by
        field_simp
        ring
      have e2 : (H.card : ℝ) * ((1 / A ^ 2) ^ 2 * δ ^ 2) * (1 / (2727346176000 * A ^ 6)) =
          H.card * (δ ^ 2 / (2727346176000 * A ^ 10)) := by
        field_simp
      rw [e1, e2] at h4
      exact h4)
  exact cell_arith hδ hA hθ hθ1 hMpos key hlow'.le hup he0 hn

set_option maxHeartbeats 1000000 in
open Classical in
theorem core {δ A : ℝ} (J : ℕ) (hδ : 0 < δ) (hA : 10 ^ 6 ≤ A) (hAJ : A ^ J * δ = 1)
    (hAB : 250000 * ((J : ℝ) + 1) * 8 ^ J ≤ A)
    (u : E3) (V : Finset X) (Y : X → Set E3) (hu : ‖u‖ = 1) (hKT : KT V δ A)
    (hV : ∀ t ∈ V, ‖t.2‖ = 1 ∧ ‖t.2 - u‖ ≤ 1 / 10 ∧ ‖t.1‖ ≤ 2)
    (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hsub : ∀ v ∈ V, Y v ⊆ thickening δ (affineSegment ℝ v.1 (v.1 + v.2)))
    (hvol : (V.card : ℝ) * (1 / A * δ ^ 2) ≤ ∑ v ∈ V, volume.real (Y v)) :
    Real.sqrt δ * ((V.card : ℝ) * δ ^ 2) ≤ A ^ 12 * volume.real (⋃ v ∈ V, Y v) := by
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hδ1 : δ ≤ 1 := by
    have h1 := one_le_pow₀ (n := J) hA1
    nlinarith
  have h8J : (1 : ℝ) ≤ 8 ^ J := one_le_pow₀ (by norm_num)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hdist : ∀ v ∈ V, ∀ w ∈ V, ‖v.2 - w.2‖ ≤ 1 / 5 := by
    intro v hv w hw
    have h1 := (hV v hv).2.1
    have h2 := (hV w hw).2.1
    have e : v.2 - w.2 = (v.2 - u) - (w.2 - u) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have hle : ∀ v ∈ V, volume (Y v) ≤ ENNReal.ofReal (80 * δ ^ 2) := fun v hv =>
    (measure_mono (hsub v hv)).trans (tube_vol v.1 v.2 (hV v hv).1 hδ hδ1)
  have hf : ∀ v ∈ V, volume (Y v) ≠ ⊤ := fun v hv =>
    ((hle v hv).trans_lt ENNReal.ofReal_lt_top).ne
  -- number of dyadic shells
  obtain ⟨L, hL, hL2⟩ : ∃ L : ℕ, 1 ≤ 2 ^ L * δ ∧ (L : ℝ) + 1 ≤ A ^ 2 := by
    refine ⟨⌈A⌉₊ * J, ?_, ?_⟩
    · have h1 : A ≤ 2 ^ ⌈A⌉₊ := by
        refine (Nat.le_ceil A).trans ?_
        exact_mod_cast (Nat.lt_two_pow_self (n := ⌈A⌉₊)).le
      have h2 := pow_le_pow_left₀ hA0.le h1 J
      rw [← pow_mul] at h2
      rw [← hAJ]
      exact mul_le_mul_of_nonneg_right h2 hδ.le
    · have h1 := (Nat.ceil_lt_add_one hA0.le).le
      have h2 : ((⌈A⌉₊ * J : ℕ) : ℝ) ≤ (A + 1) * J := by
        push_cast
        exact mul_le_mul_of_nonneg_right h1 hJ0
      have h3 : 250000 * ((J : ℝ) + 1) ≤ A := by
        refine le_trans ?_ hAB
        exact le_mul_of_one_le_right (by positivity) h8J
      nlinarith
  let θ : ℕ → ℝ := fun j => (1 / A) ^ j
  have hθ0 : ∀ j, 0 < θ j := fun j => by positivity
  have hθ1 : ∀ j, θ j ≤ 1 := fun j =>
    pow_le_one₀ (by positivity) ((div_le_one hA0).mpr hA1)
  have hθJ : θ J = δ := by
    have : θ J = 1 / A ^ J := by simp only [θ, one_div, inv_pow]
    rw [this, div_eq_iff (by positivity)]
    linarith
  have hθs : ∀ j, θ (j + 1) = θ j / A := fun j => by
    simp only [θ, pow_succ]
    ring
  have hθδ : ∀ j, j ≤ J → δ ≤ θ j := fun j hj => by
    rw [← hθJ]
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one hA0).mpr hA1) hj
  choose C hCV hCs hCn using fun j => net_exists (ln u) V (by have := hθ0 j; positivity : 0 < 12 * θ j)
  let good : Finset X → Prop := fun P => P.Nonempty ∧
    ∀ v ∈ P, ∀ w ∈ P, ‖ln u v - ln u w‖ ≤ 12 * max ‖v.2 - w.2‖ δ
  have hsel : ∀ P : Finset X, P ⊆ V ∧ good P →
      ∃ i : (_ : ℕ) × X, i ∈ (Finset.range (J + 1)).sigma C ∧
      P.card ≤ 8 ^ i.1 * (P.filter fun w => ‖ln u i.2 - ln u w‖ < 24 * θ i.1).card ∧
      (i.1 < J → ∀ v ∈ P, 8 ^ (i.1 + 1) * (P.filter fun w => ‖v.2 - w.2‖ < θ (i.1 + 1)).card <
        P.card) := fun P hP =>
    sel_exists (ln u) V P hP.1 hP.2.1 (fun v hv w hw => hdist v (hP.1 hv) w (hP.1 hw)) J θ (pow_zero _)
      (fun j hj v hv w hw h => (hP.2.2 v hv w hw).trans
        (mul_le_mul_of_nonneg_left (max_le h.le (hθδ j hj)) (by norm_num))) C hCn
  choose! sel hsel1 hsel2 hsel3 using hsel
  set I := (Finset.range (J + 1)).sigma C with hI
  set All := V.powerset.filter good with hAll
  have hAll' : ∀ P ∈ All, P ⊆ V ∧ good P := fun P hP => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hP
    exact ⟨Finset.mem_powerset.mp h1, h2⟩
  have hreal : ∀ x, (pat V Y x).Nonempty → pat V Y x ∈ All := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun w hw => (mem_pat.mp hw).1, hx,
      fun v hv w hw => by
        obtain ⟨v1, v2⟩ := mem_pat.mp hv
        obtain ⟨w1, w2⟩ := mem_pat.mp hw
        exact ln_near hδ hδ1 hu (hV v v1) (hV w w1) (hsub v v1 v2) (hsub w w1 w2)⟩
  have hmaps : ∀ P ∈ All, sel P ∈ I := fun P hP => hsel1 P (hAll' P hP)
  set U := volume.real (⋃ v ∈ V, Y v) with hU
  let aa : Finset X → ℝ := fun P => volume.real {x | pat V Y x = P}
  have haa0 : ∀ P, 0 ≤ aa P := fun P => measureReal_nonneg
  let S : ((_ : ℕ) × X) → Finset (Finset X) := fun i => All.filter fun P => sel P = i
  have hSne : ∀ i, ∀ P ∈ S i, P.Nonempty := fun i P hP =>
    (hAll' P (Finset.mem_filter.mp hP).1).2.1
  let W : ((_ : ℕ) × X) → Finset X := fun i => V.filter fun w => ‖ln u i.2 - ln u w‖ < 24 * θ i.1
  let M : ((_ : ℕ) × X) → ℝ := fun i =>
    ∑ w ∈ W i, volume.real (Y w ∩ {x | pat V Y x ∈ S i})
  let e : ((_ : ℕ) × X) → ℝ := fun i => volume.real {x | pat V Y x ∈ S i}
  have hAllU : volume.real {x | pat V Y x ∈ All} = U := by
    rw [hU]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨v, hv⟩ := (hAll' _ h).2.1
      exact ⟨v, (mem_pat.mp hv).1, (mem_pat.mp hv).2⟩
    · rintro ⟨v, hv, hx⟩
      exact hreal x ⟨v, mem_pat.mpr ⟨hv, hx⟩⟩
  have hesum : ∑ i ∈ I, e i = U := by
    rw [← hAllU, fam_vol Y V hm hf All fun P hP => (hAll' P hP).2.1,
      ← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_congr rfl fun i _ => fam_vol Y V hm hf (S i) (hSne i)
  have hT : (V.card : ℝ) * (1 / A * δ ^ 2) ≤ ∑ P ∈ All, aa P * (P.card : ℝ) := by
    refine hvol.trans (le_of_eq ?_)
    have h2 := mass_eq Y V hm hf All (fun P hP => (hAll' P hP).2.1) V (Finset.Subset.refl V)
    have h3 : ∀ v ∈ V, volume.real (Y v ∩ {x | pat V Y x ∈ All}) = volume.real (Y v) := by
      intro v hv
      congr 1
      refine Set.inter_eq_left.mpr fun x hx => ?_
      exact hreal x ⟨v, mem_pat.mpr ⟨hv, hx⟩⟩
    rw [Finset.sum_congr rfl h3] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun P hP => ?_
    have : V.filter (fun w => w ∈ P) = P := by
      ext w
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(hAll' P hP).1 h, h⟩⟩
    rw [this]
  have hMsum : ∑ P ∈ All, aa P * (P.card : ℝ) ≤ 8 ^ J * ∑ i ∈ I, M i := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 : M i = _ := mass_eq Y V hm hf (S i) (hSne i) (W i) (Finset.filter_subset _ _)
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    obtain ⟨hPA, hPi⟩ := Finset.mem_filter.mp hP
    have h2 := hsel2 P (hAll' P hPA)
    rw [hPi] at h2
    have h3 : (W i).filter (fun w => w ∈ P) = P.filter fun w => ‖ln u i.2 - ln u w‖ < 24 * θ i.1 := by
      ext w
      simp only [W, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, h4⟩, h5⟩; exact ⟨h5, h4⟩
      · rintro ⟨h4, h5⟩; exact ⟨⟨(hAll' P hPA).1 h4, h5⟩, h4⟩
    rw [h3]
    have h4 : (P.card : ℝ) ≤ 8 ^ i.1 * ((P.filter fun w => ‖ln u i.2 - ln u w‖ < 24 * θ i.1).card : ℝ) := by
      exact_mod_cast h2
    have h5 : i.1 ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hi).1)
    have h6 : (8 : ℝ) ^ i.1 ≤ 8 ^ J := pow_le_pow_right₀ (by norm_num) h5
    have h7 := h4.trans (mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg _))
    calc aa P * (P.card : ℝ) ≤
        aa P * (8 ^ J * ((P.filter fun w => ‖ln u i.2 - ln u w‖ < 24 * θ i.1).card : ℝ)) :=
          mul_le_mul_of_nonneg_left h7 (haa0 P)
      _ = _ := by ring
  have hnsum : ∑ i ∈ I, ((W i).card : ℝ) ≤ 15625 * ((J : ℝ) + 1) * V.card := by
    rw [hI, Finset.sum_sigma]
    have h1 : ∀ j ∈ Finset.range (J + 1),
        ∑ c ∈ C j, ((W ⟨j, c⟩).card : ℝ) ≤ 15625 * (V.card : ℝ) := by
      intro j _
      have h2 : ∑ c ∈ C j, ((W ⟨j, c⟩).card : ℝ) =
          ∑ w ∈ V, (((C j).filter fun c => ‖ln u c - ln u w‖ < 24 * θ j).card : ℝ) := by
        have h3 : ∀ c, ((W ⟨j, c⟩).card : ℝ) =
            ∑ w ∈ V, if ‖ln u c - ln u w‖ < 24 * θ j then (1 : ℝ) else 0 := fun c =>
          (Finset.sum_boole _ _).symm
        rw [Finset.sum_congr rfl fun c _ => h3 c, Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_boole _ _
      rw [h2]
      have h4 : ∀ w ∈ V, (((C j).filter fun c => ‖ln u c - ln u w‖ < 24 * θ j).card : ℝ) ≤ 15625 := by
        intro w _
        have := overlap (ln u) ((C j).filter fun c => ‖ln u c - ln u w‖ < 24 * θ j)
          (by have := hθ0 j; positivity : 0 < 12 * θ j)
          (fun v hv z hz => hCs j v (Finset.mem_filter.mp hv).1 z (Finset.mem_filter.mp hz).1) (ln u w)
          (fun c hc => (Finset.mem_filter.mp hc).2.le.trans (le_of_eq (by ring)))
        exact_mod_cast this
      refine (Finset.sum_le_card_nsmul _ _ _ h4).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, mul_comm]
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, Finset.card_range]
    push_cast
    ring
  have hcell : ∀ i ∈ I, Real.sqrt δ * M i ≤
      4 / A ^ 2 * δ ^ 2 * Real.sqrt δ * (W i).card + A ^ 10 * e i := by
    intro i hi
    have hiJ : i.1 ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hi).1)
    have h := cell L hδ hδ1 hA hL hL2 (hθδ i.1 hiJ) (hθ1 i.1) V Y (ln u) (fun _ => rfl) hKT (fun v hv => (hV v hv).1) hdist hm hsub hle
      i.2 (S i) (hSne i) (fun P hP => (hAll' P (Finset.mem_filter.mp hP).1).1)
      (by
        intro hbig P hP v hv
        obtain ⟨hPA, hPi⟩ := Finset.mem_filter.mp hP
        have hlt : i.1 < J := by
          refine lt_of_le_of_ne hiJ fun h => ?_
          rw [h, hθJ] at hbig
          have : 1 ≤ A ^ 3 := one_le_pow₀ hA1
          nlinarith
        have h2 := hsel2 P (hAll' P hPA)
        have h3 := hsel3 P (hAll' P hPA)
        rw [hPi] at h2 h3
        have h4 := h3 hlt v hv
        rw [hθs, pow_succ, mul_assoc] at h4
        exact (Nat.lt_of_mul_lt_mul_left (h4.trans_le h2)).le)
      (W i) rfl
      (cell_count hδ hA0.le hKT (hθδ i.1 hiJ) (hθ1 i.1) u hu hV (Finset.filter_subset _ _) i.2
        (hV _ (hCV _ (Finset.mem_sigma.mp hi).2)).1 fun w hw => (Finset.mem_filter.mp hw).2)
      (M i) (e i) rfl rfl
    have he0 : 0 ≤ A ^ 10 * e i := mul_nonneg (by positivity) measureReal_nonneg
    have hn0 : 0 ≤ 4 / A ^ 2 * δ ^ 2 * Real.sqrt δ * ((W i).card : ℝ) := by positivity
    rcases h with h | h
    · have := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg δ)
      have e1 : Real.sqrt δ * (4 / A ^ 2 * ((W i).card : ℝ) * δ ^ 2) =
        4 / A ^ 2 * δ ^ 2 * Real.sqrt δ * (W i).card := by ring
      linarith
    · linarith
  have hsum := Finset.sum_le_sum hcell
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hesum] at hsum
  have hU0 : 0 ≤ U := measureReal_nonneg
  set q := Real.sqrt δ with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg δ
  set X := q * ((V.card : ℝ) * δ ^ 2) with hX
  have hX0 : 0 ≤ X := by positivity
  have g1 : X / A ≤ 8 ^ J * (q * ∑ i ∈ I, M i) := by
    have := mul_le_mul_of_nonneg_left (hT.trans hMsum) hq0
    have e1 : q * ((V.card : ℝ) * (1 / A * δ ^ 2)) = X / A := by rw [hX]; ring
    rw [e1] at this
    linarith
  have g2 : q * ∑ i ∈ I, M i ≤ 62500 * ((J : ℝ) + 1) / A ^ 2 * X + A ^ 10 * U := by
    refine hsum.trans (add_le_add ?_ le_rfl)
    refine (mul_le_mul_of_nonneg_left hnsum (by positivity)).trans (le_of_eq ?_)
    rw [hX]
    ring
  have g3 : X / A ≤ 8 ^ J * (62500 * ((J : ℝ) + 1) / A ^ 2 * X + A ^ 10 * U) :=
    g1.trans (mul_le_mul_of_nonneg_left g2 (by positivity))
  have g4 := mul_le_mul_of_nonneg_right g3 (by positivity : 0 ≤ A ^ 2)
  have e4 : X / A * A ^ 2 = X * A := by field_simp
  have e5 : 8 ^ J * (62500 * ((J : ℝ) + 1) / A ^ 2 * X + A ^ 10 * U) * A ^ 2 =
      62500 * ((J : ℝ) + 1) * 8 ^ J * X + 8 ^ J * (A ^ 12 * U) := by field_simp
  rw [e4, e5] at g4
  have g5 := mul_le_mul_of_nonneg_right hAB hX0
  have h8A : (8 : ℝ) ^ J ≤ A / 250000 := by
    have : 0 ≤ (J : ℝ) * 8 ^ J := by positivity
    linarith
  have g6 := mul_le_mul_of_nonneg_right h8A (by positivity : 0 ≤ A ^ 12 * U)
  have g7 : A * X ≤ A * (A ^ 12 * U) := by
    have : 0 ≤ A * (A ^ 12 * U) := by positivity
    linarith
  exact le_of_mul_le_mul_left g7 hA0

end OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4

open MeasureTheory Metric OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  classical
  intro ε hε
  have hg : 0 < ε - 1 / 2 := by linarith
  obtain ⟨J0, hJ0⟩ := exists_nat_ge (12 / (ε - 1 / 2))
  set J : ℕ := J0 + 1 with hJdef
  have hJne : J ≠ 0 := Nat.succ_ne_zero _
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJne)
  have hη : (0 : ℝ) < (J : ℝ)⁻¹ := inv_pos.mpr hJpos
  have hJ11 : 12 * (J : ℝ)⁻¹ ≤ ε - 1 / 2 := by
    have h1 : 12 / (ε - 1 / 2) ≤ J := by
      refine hJ0.trans ?_
      rw [hJdef]
      push_cast
      linarith
    rw [div_le_iff₀ hg] at h1
    rw [← div_eq_mul_inv, div_le_iff₀ hJpos]
    linarith
  set A0 : ℝ := 10 ^ 6 + 250000 * ((J : ℝ) + 1) * 8 ^ J with hA0def
  have hA0pos : 0 < A0 := by positivity
  refine ⟨(J : ℝ)⁻¹, hη, (A0⁻¹) ^ J, by positivity, ?_⟩
  intro δ hδ hlt u T Y hu hT hY hK hM
  set p : ℝ := δ ^ ((J : ℝ)⁻¹) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hδ _
  have hpJ : p ^ J = δ := Real.rpow_inv_natCast_pow hδ.le hJne
  have hpA : p ≤ A0⁻¹ := by
    have h1 := Real.rpow_le_rpow hδ.le hlt.le hη.le
    rwa [Real.pow_rpow_inv_natCast (by positivity) hJne] at h1
  have hAA : A0 ≤ p⁻¹ := (le_inv_comm₀ hp0 hA0pos).mp hpA
  have hBpos : 0 ≤ 250000 * ((J : ℝ) + 1) * 8 ^ J := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [← hpJ]
    refine pow_le_one₀ hp0.le (hpA.trans ?_)
    refine inv_le_one_of_one_le₀ ?_
    rw [hA0def]
    linarith
  have hT' : ∀ t ∈ T, ‖t.2‖ = 1 ∧ ‖t.2 - u‖ ≤ 1 / 10 ∧ ‖t.1‖ ≤ 2 := by
    intro t ht
    obtain ⟨g1, g2, g3⟩ := hT t ht
    rw [mem_closedBall, dist_eq_norm] at g2 g3
    rw [sub_zero] at g3
    exact ⟨g1, g2, g3⟩
  have hle : ∀ t ∈ T, volume (Y t) ≤ ENNReal.ofReal (80 * δ ^ 2) := fun t ht =>
    (measure_mono (hY t ht).2).trans (tube_vol t.1 t.2 (hT t ht).1 hδ hδ1)
  have hf : ∀ t ∈ T, volume (Y t) ≠ ⊤ := fun t ht =>
    ((hle t ht).trans_lt ENNReal.ofReal_lt_top).ne
  rw [Real.rpow_neg hδ.le, ← hp] at hK
  have hc := core (A := p⁻¹) J hδ (by linarith) (by rw [inv_pow, hpJ]; exact inv_mul_cancel₀ hδ.ne')
    (by linarith) u T Y hu hK hT' (fun t ht => (hY t ht).1) (fun t ht => (hY t ht).2)
    (by
      rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.mpr hf), ENNReal.toReal_sum hf] at hM
      refine le_trans (le_of_eq ?_) hM
      rw [one_div, inv_inv]
      ring)
  have hUf : volume (⋃ t ∈ T, Y t) ≠ ⊤ :=
    ((measure_biUnion_finset_le T Y).trans_lt (ENNReal.sum_lt_top.mpr fun t ht =>
      (hf t ht).lt_top)).ne
  rw [ENNReal.ofReal_le_iff_le_toReal hUf]
  change _ ≤ volume.real (⋃ t ∈ T, Y t)
  have hexp : δ ^ ε ≤ p ^ 12 * Real.sqrt δ := by
    have h1 : p ^ 12 * Real.sqrt δ = δ ^ (12 * (J : ℝ)⁻¹ + 1 / 2) := by
      rw [Real.rpow_add hδ, ← Real.sqrt_eq_rpow, hp, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
      congr 2
      push_cast
      ring
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ p ^ 12)
  have h3 : p ^ 12 * (p⁻¹ ^ 12 * volume.real (⋃ t ∈ T, Y t)) = volume.real (⋃ t ∈ T, Y t) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow, one_mul]
  rw [h3] at h2
  refine le_trans ?_ h2
  have h4 := mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ (T.card : ℝ) * δ ^ 2)
  calc δ ^ ε * (T.card : ℝ) * δ ^ 2 = δ ^ ε * ((T.card : ℝ) * δ ^ 2) := by ring
    _ ≤ p ^ 12 * Real.sqrt δ * ((T.card : ℝ) * δ ^ 2) := h4
    _ = p ^ 12 * (Real.sqrt δ * ((T.card : ℝ) * δ ^ 2)) := by ring

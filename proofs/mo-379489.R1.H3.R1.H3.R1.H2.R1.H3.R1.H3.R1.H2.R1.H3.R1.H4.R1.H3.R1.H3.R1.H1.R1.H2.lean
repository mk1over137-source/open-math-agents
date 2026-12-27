import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal Pointwise

private abbrev Param := Direction 3 × Space 3

private def tube (δ : ℝ) (p : Param) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}

private def bounded (S : Finset Param) : Prop :=
  ∀ p ∈ S, ‖p.2‖ ≤ 2

private def distinctTubes (δ : ℝ) (S : Finset Param) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ (p = q ∨
    (1 / 2 : ℝ≥0∞) * max (volume (tube δ p)) (volume (tube δ q)) <
      volume (tube δ p ∩ tube δ q))

private theorem tube_subset_ball {δ : ℝ} (hδ : δ ≤ 1) {p : Param} (hp : ‖p.2‖ ≤ 2) :
    tube δ p ⊆ closedBall (0 : Space 3) 4 := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := hx
  have hu : ‖(p.1 : Space 3)‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
  have hc : ‖p.2 + t • (p.1 : Space 3)‖ ≤ 3 := by
    have h := norm_add_le p.2 (t • (p.1 : Space 3))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hu, mul_one] at h
    linarith [ht.2]
  rw [mem_closedBall, dist_zero_right]
  have h := dist_triangle x (p.2 + t • (p.1 : Space 3)) 0
  rw [dist_zero_right, dist_zero_right] at h
  linarith

private theorem ball_subset_tube (δ : ℝ) (p : Param) :
    closedBall p.2 δ ⊆ tube δ p := by
  intro x hx
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa only [zero_smul, add_zero] using mem_closedBall.mp hx⟩

private abbrev vec (p : Param) : Space 3 := p.1

private theorem coord_norm (x : Space 3) (i : Fin 3) : |x i| ≤ ‖x‖ :=
  PiLp.norm_apply_le x i

private theorem norm_of_coords {x : Space 3} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ 2 * c := by
  have hn := EuclideanSpace.real_norm_sq_eq x
  have ht : ∑ i : Fin 3, (x i) ^ 2 ≤ 3 * c ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin 3, c ^ 2 := Finset.sum_le_sum fun i _ =>
        sq_le_sq.mpr (by simpa [abs_of_nonneg hc] using h i)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  nlinarith [norm_nonneg x, sq_nonneg c]

private theorem vec_norm (p : Param) : ‖vec p‖ = 1 :=
  mem_sphere_zero_iff_norm.mp p.1.property

private theorem exists_pivot (p : Param) : ∃ j : Fin 3, 1 / 2 ≤ |vec p j| := by
  by_contra! h
  have hn := (EuclideanSpace.real_norm_sq_eq (vec p)).symm
  rw [vec_norm, one_pow] at hn
  rw [Fin.sum_univ_three] at hn
  have hsq (i : Fin 3) : (vec p i) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by simpa using (h i).le)
  nlinarith [hsq 0, hsq 1, hsq 2]

private noncomputable def slope (p : Param) (j : Fin 3) : Space 3 :=
  (vec p j)⁻¹ • vec p

private noncomputable def intercept (p : Param) (j : Fin 3) : Space 3 :=
  p.2 - p.2 j • slope p j

private theorem slope_apply (p : Param) (j i : Fin 3) :
    slope p j i = vec p i / vec p j := by
  simp [slope, div_eq_mul_inv, mul_comm]

private theorem intercept_apply (p : Param) (j i : Fin 3) :
    intercept p j i = p.2 i - p.2 j * slope p j i := rfl

private theorem matched_centers {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {p q : Param} (hp : ‖p.2‖ ≤ 2) (j : Fin 3)
    (hj : 1 / 2 ≤ |vec p j|) (hk : 1 / 2 ≤ |vec q j|)
    (hsign : 0 ≤ vec p j ↔ 0 ≤ vec q j)
    (hstart : |p.2 j - q.2 j| ≤ 1 / 100)
    (hdir : ‖slope p j - slope q j‖ ≤ δ / 500)
    (hbase : ‖intercept p j - intercept q j‖ ≤ δ / 500)
    {t : ℝ} (ht : t ∈ Icc (1 / 20 : ℝ) (19 / 20)) :
    ∃ s ∈ Icc (0 : ℝ) 1, dist (p.2 + t • vec p) (q.2 + s • vec q) ≤ δ / 10 := by
  have hpn : vec p j ≠ 0 := by intro h; rw [h, abs_zero] at hj; linarith
  have hqn : vec q j ≠ 0 := by intro h; rw [h, abs_zero] at hk; linarith
  have hcoord : |vec p j| ≤ 1 := (coord_norm _ _).trans (vec_norm p).le
  let r := vec p j / vec q j
  have hr : 0 ≤ r := by
    by_cases h : 0 ≤ vec p j
    · exact div_nonneg h (hsign.mp h)
    · apply div_nonneg_of_nonpos (le_of_not_ge h)
      exact le_of_not_ge (fun hh => h (hsign.mpr hh))
  have hvec : vec p - r • vec q = vec p j • (slope p j - slope q j) := by
    simp [r, slope, smul_sub, smul_smul, mul_inv_cancel₀ hpn, div_eq_mul_inv]
  have hratio : |r - 1| ≤ δ / 500 := by
    have hh := abs_norm_sub_norm_le (r • vec q) (vec p)
    rw [norm_smul, vec_norm, vec_norm, Real.norm_eq_abs, abs_of_nonneg hr, mul_one,
      norm_sub_rev, hvec, norm_smul, Real.norm_eq_abs] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hdir (abs_nonneg _)).trans (by nlinarith))
  let s := (p.2 j - q.2 j) / vec q j + t * r
  have hoff : |(p.2 j - q.2 j) / vec q j| ≤ 1 / 50 := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hqn)]
    linarith
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have ht1 : t ≤ 1 := by linarith [ht.2]
  have hsclose : |s - t| ≤ 1 / 50 + δ / 500 := by
    rw [show s - t = (p.2 j - q.2 j) / vec q j + t * (r - 1) by dsimp [s]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg ht0]
    have hh := mul_le_mul_of_nonneg_left hratio ht0
    nlinarith
  have hsabs := abs_le.mp hsclose
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hsabs.1], by linarith [ht.2, hsabs.2]⟩
  let z := p.2 j + t * vec p j
  have hz : |z| ≤ 3 := by
    refine (abs_add_le _ _).trans ?_
    have hh := (coord_norm p.2 j).trans hp
    rw [abs_mul, abs_of_nonneg ht0]
    nlinarith
  have hl (b : Param) {x : ℝ} (hbj : vec b j ≠ 0) :
      b.2 + x • vec b = intercept b j + (b.2 j + x * vec b j) • slope b j := by
    rw [intercept, slope, smul_smul, smul_smul, add_mul, mul_assoc x, mul_inv_cancel₀ hbj, mul_one, add_smul]
    abel
  have hzs : q.2 j + s * vec q j = z := by
    dsimp [s, r, z]
    field_simp
    ring
  refine ⟨s, hs, ?_⟩
  rw [dist_eq_norm, hl p hpn, hl q hqn, hzs]
  change ‖intercept p j + z • slope p j - (intercept q j + z • slope q j)‖ ≤ _
  rw [show intercept p j + z • slope p j - (intercept q j + z • slope q j) =
    (intercept p j - intercept q j) + z • (slope p j - slope q j) by rw [smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hh := mul_le_mul_of_nonneg_left hdir (abs_nonneg z)
  nlinarith

/-- A homothetic copy of the first tube fits in the intersection. -/
private theorem overlap_lower {δ : ℝ} {p q : Param}
    (hmatch : ∀ t ∈ Icc (1 / 20 : ℝ) (19 / 20),
      ∃ s ∈ Icc (0 : ℝ) 1, dist (p.2 + t • vec p) (q.2 + s • vec q) ≤ δ / 10) :
    ENNReal.ofReal ((9 / 10 : ℝ) ^ 3) * volume (tube δ p) ≤ volume (tube δ p ∩ tube δ q) := by
  let b := (1 / 10 : ℝ) • p.2 + (1 / 20 : ℝ) • vec p
  let f (x : Space 3) := (9 / 10 : ℝ) • x + b
  have hv : volume (f '' tube δ p) =
      ENNReal.ofReal ((9 / 10 : ℝ) ^ 3) * volume (tube δ p) := by
    have he : f '' tube δ p = (· + b) '' ((9 / 10 : ℝ) • tube δ p) := by
      rw [← Set.image_smul, Set.image_image]
    rw [he, Set.image_add_right, measure_preimage_add_right, Measure.addHaar_smul_of_nonneg _ (by norm_num)]
    simp [Space]
  rw [← hv]
  apply measure_mono
  rintro y ⟨x, ⟨t, ht, hxt⟩, rfl⟩
  let t' := 1 / 20 + (9 / 10 : ℝ) * t
  have ht' : t' ∈ Icc (1 / 20 : ℝ) (19 / 20) :=
    ⟨by dsimp [t']; linarith [ht.1], by dsimp [t']; linarith [ht.2]⟩
  have he : f x - (p.2 + t' • vec p) = (9 / 10 : ℝ) • (x - (p.2 + t • vec p)) := by
    dsimp [f, b, t']
    rw [smul_sub, smul_add, smul_smul, add_smul]
    module
  have hp : dist (f x) (p.2 + t' • vec p) ≤ (9 / 10 : ℝ) * δ := by
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hxt) (by norm_num)
  obtain ⟨s, hs, hd⟩ := hmatch t' ht'
  have ht'' : t' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hδ : 0 ≤ δ := le_trans dist_nonneg hxt
  exact ⟨⟨t', ht'', by linarith⟩, ⟨s, hs, (dist_triangle _ _ _).trans (by linarith)⟩⟩

private theorem overlap_of_close {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {p q : Param} (hp : ‖p.2‖ ≤ 2) (hq : ‖q.2‖ ≤ 2) (j : Fin 3)
    (hj : 1 / 2 ≤ |vec p j|) (hk : 1 / 2 ≤ |vec q j|)
    (hsign : 0 ≤ vec p j ↔ 0 ≤ vec q j)
    (hstart : |p.2 j - q.2 j| ≤ 1 / 100)
    (hdir : ‖slope p j - slope q j‖ ≤ δ / 500)
    (hbase : ‖intercept p j - intercept q j‖ ≤ δ / 500) :
    (1 / 2 : ℝ≥0∞) * max (volume (tube δ p)) (volume (tube δ q)) <
      volume (tube δ p ∩ tube δ q) := by
  have h₁ := overlap_lower (fun _ ht =>
    matched_centers hδ hδ₁ hp j hj hk hsign hstart hdir hbase ht)
  have h₂ := overlap_lower (fun _ ht =>
    matched_centers hδ hδ₁ hq j hk hj hsign.symm (by rwa [abs_sub_comm])
      (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) ht)
  rw [inter_comm] at h₂
  have hb (z : Param) (hz : ‖z.2‖ ≤ 2) :
      (volume (tube δ z)) ≠ 0 ∧ (volume (tube δ z)) ≠ ⊤ := by
    refine ⟨ne_of_gt (lt_of_lt_of_le (measure_closedBall_pos volume _ hδ)
      (measure_mono (ball_subset_tube δ z))), ?_⟩
    exact ne_of_lt ((measure_mono (tube_subset_ball hδ₁ hz)).trans_lt
      (measure_closedBall_lt_top))
  have hl (z : Param) (hz : ‖z.2‖ ≤ 2) :
      (1 / 2 : ℝ≥0∞) * volume (tube δ z) <
        ENNReal.ofReal ((9 / 10 : ℝ) ^ 3) * volume (tube δ z) := by
    apply ENNReal.mul_lt_mul_left (hb z hz).1 (hb z hz).2
    have he : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [he, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    norm_num
  rcases le_total (volume (tube δ p)) (volume (tube δ q)) with hh | hh
  · rw [max_eq_right hh]
    exact (hl q hq).trans_le h₂
  · rw [max_eq_left hh]
    exact (hl p hp).trans_le h₁


private noncomputable def pivot (p : Param) : Fin 3 := Classical.choose (exists_pivot p)

private theorem pivot_spec (p : Param) : 1 / 2 ≤ |vec p (pivot p)| :=
  Classical.choose_spec (exists_pivot p)

private theorem slope_bound (p : Param) (j i : Fin 3) (hj : 1 / 2 ≤ |vec p j|) :
    |slope p j i| ≤ 2 := by
  rw [slope_apply, abs_div, div_le_iff₀ (by linarith : 0 < |vec p j|)]
  linarith [(coord_norm (vec p) i).trans (vec_norm p).le]

private theorem intercept_bound {p : Param} (hp : ‖p.2‖ ≤ 2)
    (j i : Fin 3) (hj : 1 / 2 ≤ |vec p j|) : |intercept p j i| ≤ 6 := by
  rw [intercept_apply, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul]
  have h₁ := (coord_norm p.2 i).trans hp
  have h₂ := (coord_norm p.2 j).trans hp
  have h₃ := mul_le_mul h₂ (slope_bound p j i hj) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  linarith

private theorem floor_close {s x y : ℝ} (hs : 0 < s) (h : ⌊x / s⌋ = ⌊y / s⌋) :
    |x - y| ≤ s := by
  have hx := Int.floor_le (x / s)
  have hxx := Int.lt_floor_add_one (x / s)
  have hy := Int.floor_le (y / s)
  have hyy := Int.lt_floor_add_one (y / s)
  rw [h] at hx hxx
  have hsub : |x / s - y / s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rwa [← sub_div, abs_div, abs_of_pos hs, div_le_one hs] at hsub

private theorem norm_of_floor {δ : ℝ} (hδ : 0 < δ) (j : Fin 3) {x y : Space 3}
    (h₀ : x j = y j)
    (h : ∀ i : Fin 2, ⌊x (j.succAbove i) / (δ / 1000)⌋ = ⌊y (j.succAbove i) / (δ / 1000)⌋) :
    ‖x - y‖ ≤ δ / 500 := by
  convert norm_of_coords (x := x - y) (by positivity : 0 ≤ δ / 1000) ?_ using 1
  · ring
  · intro i
    change |x i - y i| ≤ δ / 1000
    by_cases hi : i = j
    · subst i
      rw [h₀, sub_self, abs_zero]
      positivity
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      exact floor_close (by positivity) (h k)

/-- Use a coarse coordinate for the start and a fine grid for the four line coordinates. -/
private noncomputable def tubeCode (δ : ℝ) (p : Param) :
    (Fin 3 × Bool) × ℤ × (Bool × Fin 2 → ℤ) :=
  let j := pivot p
  ((j, decide (0 ≤ vec p j)), ⌊p.2 j / (1 / 100 : ℝ)⌋,
    fun i => ⌊(if i.1 then intercept p j (j.succAbove i.2)
                else slope p j (j.succAbove i.2)) / (δ / 1000)⌋)

private theorem tubeCode_inj {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {S : Finset Param} (hb : bounded S) (hx : distinctTubes δ S) :
    (↑S : Set Param).InjOn (tubeCode δ) := by
  intro p hp q hq he
  by_contra hn
  have hj : pivot p = pivot q := congrArg (fun x => x.1.1) he
  have hu := pivot_spec p
  have hv := pivot_spec q
  rw [← hj] at hv
  have hsign : 0 ≤ vec p (pivot p) ↔ 0 ≤ vec q (pivot p) := by
    have hh := congrArg (fun x => x.1.2) he
    change decide (0 ≤ vec p (pivot p)) = decide (0 ≤ vec q (pivot q)) at hh
    rw [← hj] at hh
    simpa only [decide_eq_decide] using hh
  have ha : |p.2 (pivot p) - q.2 (pivot p)| ≤ 1 / 100 := by
    have hh := congrArg (fun x => x.2.1) he
    change ⌊p.2 (pivot p) / (1 / 100 : ℝ)⌋ = ⌊q.2 (pivot q) / (1 / 100 : ℝ)⌋ at hh
    rw [← hj] at hh
    exact floor_close (by norm_num) hh
  have hslots (tag : Bool) (i : Fin 2) :=
    congrArg (fun x => x.2.2 (tag, i)) he
  have hsj (b : Param) (h : 1 / 2 ≤ |vec b (pivot p)|) :
      slope b (pivot p) (pivot p) = 1 := by
    rw [slope_apply]
    apply div_self
    intro h'
    rw [h', abs_zero] at h
    linarith
  have hdir := norm_of_floor hδ (pivot p) ((hsj p hu).trans (hsj q hv).symm) (fun i => by
    have hh := hslots false i
    change ⌊slope p (pivot p) ((pivot p).succAbove i) / (δ / 1000)⌋ =
      ⌊slope q (pivot q) ((pivot q).succAbove i) / (δ / 1000)⌋ at hh
    rwa [← hj] at hh)
  have hbase := norm_of_floor hδ (pivot p) (show intercept p (pivot p) (pivot p) =
      intercept q (pivot p) (pivot p) by
    rw [intercept_apply, intercept_apply, hsj p hu, hsj q hv, mul_one, mul_one, sub_self, sub_self])
    (fun i => by
      have hh := hslots true i
      change ⌊intercept p (pivot p) ((pivot p).succAbove i) / (δ / 1000)⌋ =
        ⌊intercept q (pivot q) ((pivot q).succAbove i) / (δ / 1000)⌋ at hh
      rwa [← hj] at hh)
  exact hx p hp q hq hn (Or.inr (overlap_of_close hδ hδ₁ (hb p hp) (hb q hq) _
    hu hv hsign ha hdir hbase))

private theorem packing_bound {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {S : Finset Param} (hb : bounded S) (hx : distinctTubes δ S) :
    δ ^ 4 * (S.card : ℝ) ≤ 2406 * (12003 : ℝ) ^ 4 := by
  classical
  let L : ℤ := ⌈6000 / δ⌉
  have hL : 0 ≤ L := Int.ceil_nonneg (by positivity)
  let G := Finset.Icc (-L) L
  let C := (Finset.univ : Finset (Fin 3 × Bool)) ×ˢ
    (Finset.Icc (-200 : ℤ) 200 ×ˢ Fintype.piFinset (fun (_ : Bool × Fin 2) => G))
  have hm : Set.MapsTo (tubeCode δ) (↑S : Set Param) (↑C : Set _) := by
    intro p hp
    simp only [C, tubeCode, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_Icc, Fintype.mem_piFinset]
    constructor
    · have hh := abs_le.mp ((coord_norm p.2 (pivot p)).trans (hb p hp))
      constructor
      · apply Int.le_floor.mpr
        norm_num
        linarith [hh.1]
      · calc _ ≤ ⌊(200 : ℝ)⌋ := Int.floor_le_floor ?_
             _ = _ := by norm_num
        norm_num
        linarith [hh.2]
    · intro i
      let z := if i.1 then intercept p (pivot p) ((pivot p).succAbove i.2)
          else slope p (pivot p) ((pivot p).succAbove i.2)
      have hz : |z| ≤ 6 := by
        dsimp [z]
        split
        · exact intercept_bound (hb p hp) _ _ (pivot_spec p)
        · exact (slope_bound p _ _ (pivot_spec p)).trans (by norm_num)
      have hdiv : |z / (δ / 1000)| ≤ 6000 / δ := by
        rw [abs_div, abs_of_pos (by positivity : 0 < δ / 1000), div_le_div_iff₀ (by positivity) hδ]
        nlinarith
      obtain ⟨hl, hr⟩ := abs_le.mp hdiv
      have hceil : 6000 / δ ≤ (L : ℝ) := Int.le_ceil _
      change ⌊z / (δ / 1000)⌋ ∈ G
      simp only [G, Finset.mem_Icc]
      refine ⟨Int.le_floor.mpr ?_, by simpa using Int.floor_le_floor (hr.trans hceil)⟩
      push_cast
      linarith
  have hcard := Finset.card_le_card_of_injOn (tubeCode δ) hm (tubeCode_inj hδ hδ₁ hb hx)
  have hc : C.card = 2406 * G.card ^ 4 := by
    simp [C, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc]
    ring
  rw [hc] at hcard
  have hcard' : (S.card : ℝ) ≤ 2406 * (G.card : ℝ) ^ 4 := by exact_mod_cast hcard
  have hGint : (G.card : ℤ) = L + 1 - -L := Int.card_Icc_of_le (-L) L (by omega)
  have hG : (G.card : ℝ) = 2 * (L : ℝ) + 1 := by
    have hh := congrArg (fun n : ℤ => (n : ℝ)) hGint
    push_cast at hh
    linarith
  have hcount : δ * (G.card : ℝ) ≤ 12003 := by
    have hR : (L : ℝ) < 6000 / δ + 1 := Int.ceil_lt_add_one _
    have hmul := mul_lt_mul_of_pos_left hR hδ
    have hcancel : δ * (6000 / δ) = 6000 := by field_simp
    rw [mul_add, hcancel, mul_one] at hmul
    rw [hG]
    nlinarith
  calc
    δ ^ 4 * (S.card : ℝ) ≤ δ ^ 4 * (2406 * (G.card : ℝ) ^ 4) := by gcongr
    _ = 2406 * (δ * (G.card : ℝ)) ^ 4 := by ring
    _ ≤ _ := by gcongr

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
  refine ⟨2406 * (12003 : ℝ) ^ 4, by norm_num, ?_⟩
  intro δ hδ hδ₁ S hb hx
  exact OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2.packing_bound hδ hδ₁ hb hx

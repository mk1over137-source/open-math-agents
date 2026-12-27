import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Trilinear Kakeya estimate in R^3 with a power loss, after L. Guth, A short proof of the
-- multilinear Kakeya inequality (arXiv:1409.4683).
-- The directions are cut into caps of radius nu = delta ^ (1 / J). For three transversal caps a tube
-- of radius W looks parallel in a ball of radius W / nu, so a discrete Loomis-Whitney inequality
-- bounds the integral over the ball (local_lw). Averaging over all balls moves the estimate from
-- scale W to scale W + W / nu (step). J steps reach unit scale, where the bound is trivial.
-- The family is any finite set of tubes; only the net of caps is separated.

namespace OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

open MeasureTheory Metric Module
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1 (mem_tube)
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
  (vol_ball_le inner3 small_pow)

/-- Ambient space. -/
abbrev E3 := (EuclideanSpace ℝ (Fin 3))

/-- A tube is given by its base point and its direction. -/
abbrev Tu := E3 × E3

/-- The triple product. -/
def tri (v w z : E3) : ℝ := (v 1 * w 2 - v 2 * w 1) * z 0
            + (v 2 * w 0 - v 0 * w 2) * z 1 + (v 0 * w 1 - v 1 * w 0) * z 2

/-- The tube of radius `W` about the unit segment from `a v` in direction `v`. -/
def Tb (a : Tu → E3) (W : ℝ) (v : Tu) : Set E3 := thickening W (affineSegment ℝ (a v) (a v + v.2))

theorem mem_Tb {a : Tu → E3} {W : ℝ} {v : Tu} {x : E3} :
    x ∈ Tb a W v ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ‖x - (a v + t • v.2)‖ < W := mem_tube

open Classical in
/-- Number of tubes of radius `W` through `x`. -/
noncomputable def cnt (a : Tu → E3) (A : Finset Tu) (W : ℝ) (x : E3) : ℝ :=
  ((A.filter fun v => x ∈ Tb a W v).card : ℝ)

theorem cnt_nonneg (a : Tu → E3) (A : Finset Tu) (W : ℝ) (x : E3) : 0 ≤ cnt a A W x :=
  Nat.cast_nonneg _

theorem cnt_le (a : Tu → E3) (A : Finset Tu) (W : ℝ) (x : E3) : cnt a A W x ≤ A.card := by
  classical
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

theorem cnt_meas (a : Tu → E3) (A : Finset Tu) (W : ℝ) : Measurable (cnt a A W) := by
  classical
  have e : cnt a A W = fun x => ∑ v ∈ A, (Tb a W v).indicator (fun _ => (1 : ℝ)) x := by
    funext x
    unfold cnt
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Set.indicator_apply]
  rw [e]
  exact Finset.measurable_sum _ fun v _ =>
    measurable_const.indicator isOpen_thickening.measurableSet

/-- The three-dimensional discrete Loomis-Whitney inequality. -/
theorem lw (I J K : Finset ℤ) (F G H : ℤ × ℤ → ℝ) (hF : ∀ p, 0 ≤ F p) (hG : ∀ p, 0 ≤ G p)
    (hH : ∀ p, 0 ≤ H p) :
    ∑ i ∈ I, ∑ p ∈ J ×ˢ K, √(F p) * √(G (i, p.2)) * √(H (i, p.1)) ≤
      √(∑ p ∈ J ×ˢ K, F p) * √(∑ p ∈ I ×ˢ K, G p) * √(∑ p ∈ I ×ˢ J, H p) := by
  have h1 : ∀ i ∈ I, ∑ p ∈ J ×ˢ K, √(F p) * √(G (i, p.2)) * √(H (i, p.1)) ≤
      √(∑ p ∈ J ×ˢ K, F p) * (√(∑ k ∈ K, G (i, k)) * √(∑ j ∈ J, H (i, j))) := by
    intro i _
    have h2 := Real.sum_sqrt_mul_sqrt_le (J ×ˢ K) (f := F) (g := fun p => G (i, p.2) * H (i, p.1))
      hF fun p => mul_nonneg (hG _) (hH _)
    have h3 : ∑ p ∈ J ×ˢ K, G (i, p.2) * H (i, p.1) =
        (∑ k ∈ K, G (i, k)) * ∑ j ∈ J, H (i, j) := by
      rw [Finset.sum_product, Finset.sum_mul_sum, Finset.sum_comm]
    rw [h3, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => hG _)] at h2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) h2
    rw [Real.sqrt_mul (hG _), mul_assoc]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine (Real.sum_sqrt_mul_sqrt_le I (fun i => Finset.sum_nonneg fun _ _ => hG _)
    fun i => Finset.sum_nonneg fun _ _ => hH _).trans (le_of_eq ?_)
  rw [Finset.sum_product, Finset.sum_product]

/-- Inside a ball of radius `R` a tube has bounded width in the directions normal to `e`. -/
theorem window {a : Tu → E3} {W R ν : ℝ} (hW : 0 < W) (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hR : ν * R ≤ W)
    {m e y x x' : E3} {v : Tu} (hm : ‖m‖ ≤ 1) (hme : inner ℝ m e = 0) (hv : ‖v.2‖ = 1) (hve : ‖v.2 - e‖ ≤ ν)
    (hx : x ∈ Tb a W v) (hx' : x' ∈ Tb a W v) (hb : x ∈ ball y R) (hb' : x' ∈ ball y R) :
    |inner ℝ m x - inner ℝ m x'| ≤ 6 * W := by
  obtain ⟨t, -, -, ht⟩ := mem_Tb.mp hx
  obtain ⟨t', -, -, ht'⟩ := mem_Tb.mp hx'
  rw [mem_ball, dist_eq_norm] at hb hb'
  set p := x - (a v + t • v.2)
  set p' := x' - (a v + t' • v.2)
  have e1 : x - x' = p - p' + (t - t') • v.2 := by simp only [p, p']; module
  have e2 : (t - t') • v.2 = (x - y) - (x' - y) - p + p' := by simp only [p, p']; module
  have h1 : |t - t'| ≤ 2 * R + 2 * W := by
    have h2 : ‖(t - t') • v.2‖ = |t - t'| := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
    rw [← h2, e2]
    have n1 := norm_add_le ((x - y) - (x' - y) - p) p'
    have n2 := norm_sub_le ((x - y) - (x' - y)) p
    have n3 := norm_sub_le (x - y) (x' - y)
    linarith
  have h3 : |inner ℝ m v.2| ≤ ν := by
    have : inner ℝ m v.2 = inner ℝ m (v.2 - e) := by rw [inner_sub_right, hme, sub_zero]
    rw [this]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖m‖ * ‖v.2 - e‖ ≤ 1 * ν := by gcongr
      _ = ν := one_mul ν
  have h4 : |inner ℝ m (p - p')| ≤ 2 * W := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := norm_sub_le p p'
    calc ‖m‖ * ‖p - p'‖ ≤ 1 * (2 * W) := by gcongr; linarith
      _ = _ := one_mul _
  rw [← inner_sub_right, e1, inner_add_right, real_inner_smul_right]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h5 : |t - t'| * |inner ℝ m v.2| ≤ (2 * R + 2 * W) * ν := by
    gcongr
    exact (abs_nonneg _).trans h1
  nlinarith

open Classical in
/-- Total number of occupied cells of one family. -/
theorem fam_count {a : Tu → E3} {A : Finset Tu} {W R ν : ℝ} (hW : 0 < W) (hR0 : 0 < R)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hR : ν * R ≤ W) {m n e y : E3} (hm : ‖m‖ ≤ 1) (hn : ‖n‖ ≤ 1)
    (hme : inner ℝ m e = 0) (hne : inner ℝ n e = 0) (hA : ∀ v ∈ A, ‖v.2‖ = 1 ∧ ‖v.2 - e‖ ≤ ν)
    (I J : Finset ℤ) :
    ∑ p ∈ I ×ˢ J, ((A.filter fun v => ∃ x ∈ ball y R, x ∈ Tb a W v ∧ ⌊inner ℝ m x / W⌋ = p.1 ∧
      ⌊inner ℝ n x / W⌋ = p.2).card : ℝ) ≤ 169 * cnt a A (W + R) y := by
  have e1 : ∑ p ∈ I ×ˢ J, ((A.filter fun v => ∃ x ∈ ball y R, x ∈ Tb a W v ∧
      ⌊inner ℝ m x / W⌋ = p.1 ∧ ⌊inner ℝ n x / W⌋ = p.2).card : ℝ) =
      ∑ v ∈ A, (((I ×ˢ J).filter fun p : ℤ × ℤ => ∃ x ∈ ball y R, x ∈ Tb a W v ∧
        ⌊inner ℝ m x / W⌋ = p.1 ∧ ⌊inner ℝ n x / W⌋ = p.2).card : ℝ) := by
    exact_mod_cast Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := I ×ˢ J) (t := A) (fun (p : ℤ × ℤ) v => ∃ x ∈ ball y R, x ∈ Tb a W v ∧
        ⌊inner ℝ m x / W⌋ = p.1 ∧ ⌊inner ℝ n x / W⌋ = p.2)
  have e2 : 169 * cnt a A (W + R) y = ∑ v ∈ A, if y ∈ Tb a (W + R) v then (169 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [e1, e2]
  refine Finset.sum_le_sum fun v hv => ?_
  by_cases hex : ∃ x ∈ ball y R, x ∈ Tb a W v
  · obtain ⟨x0, hb0, hx0⟩ := hex
    have hy : y ∈ Tb a (W + R) v := by
      obtain ⟨t, h0, h1, ht⟩ := mem_Tb.mp hx0
      refine mem_Tb.mpr ⟨t, h0, h1, ?_⟩
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hb0
      have e3 : y - (a v + t • v.2) = (y - x0) + (x0 - (a v + t • v.2)) := by abel
      rw [e3]
      exact (norm_add_le _ _).trans_lt (by linarith)
    rw [if_pos hy]
    have hfl : ∀ l : E3, ‖l‖ ≤ 1 → inner ℝ l e = 0 → ∀ x ∈ ball y R, x ∈ Tb a W v →
        ⌊inner ℝ l x / W⌋ ∈ Finset.Icc (⌊inner ℝ l x0 / W⌋ - 6) (⌊inner ℝ l x0 / W⌋ + 6) := by
      intro l hl hle x hb hx
      have h1 := window hW hν hν1 hR hl hle (hA v hv).1 (hA v hv).2 hx hx0 hb hb0
      have h2 : |inner ℝ l x / W - inner ℝ l x0 / W| ≤ 6 := by
        rw [← sub_div, abs_div, abs_of_pos hW, div_le_iff₀ hW]
        exact h1
      rw [abs_le] at h2
      rw [Finset.mem_Icc]
      constructor
      · rw [Int.le_floor]
        push_cast
        linarith [Int.floor_le (inner ℝ l x0 / W)]
      · rw [← Int.lt_add_one_iff, Int.floor_lt]
        push_cast
        linarith [Int.lt_floor_add_one (inner ℝ l x0 / W)]
    have hsub : ((I ×ˢ J).filter fun p : ℤ × ℤ => ∃ x ∈ ball y R, x ∈ Tb a W v ∧
        ⌊inner ℝ m x / W⌋ = p.1 ∧ ⌊inner ℝ n x / W⌋ = p.2) ⊆
        Finset.Icc (⌊inner ℝ m x0 / W⌋ - 6) (⌊inner ℝ m x0 / W⌋ + 6) ×ˢ
        Finset.Icc (⌊inner ℝ n x0 / W⌋ - 6) (⌊inner ℝ n x0 / W⌋ + 6) := by
      intro p hp
      obtain ⟨-, x, hb, hx, h1, h2⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_product, ← h1, ← h2]
      exact ⟨hfl m hm hme x hb hx, hfl n hn hne x hb hx⟩
    have hc := Finset.card_le_card hsub
    have e : ∀ z : ℤ, (Finset.Icc (z - 6) (z + 6)).card = 13 := by
      intro z
      rw [Int.card_Icc]
      omega
    rw [Finset.card_product, e, e] at hc
    exact_mod_cast hc
  · have h0 : ((I ×ˢ J).filter fun p : ℤ × ℤ => ∃ x ∈ ball y R, x ∈ Tb a W v ∧
        ⌊inner ℝ m x / W⌋ = p.1 ∧ ⌊inner ℝ n x / W⌋ = p.2) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun p _ h => hex ?_
      obtain ⟨x, hb, hx, -⟩ := h
      exact ⟨x, hb, hx⟩
    rw [h0]
    split_ifs <;> simp

/-- The integrand attached to three families. -/
noncomputable def gg (a : Tu → E3) (A₁ A₂ A₃ : Finset Tu) (W : ℝ) (x : E3) : ℝ :=
  √(cnt a A₁ W x) * √(cnt a A₂ W x) * √(cnt a A₃ W x)

theorem gg_nonneg (a : Tu → E3) (A₁ A₂ A₃ : Finset Tu) (W : ℝ) (x : E3) :
    0 ≤ gg a A₁ A₂ A₃ W x := by unfold gg; positivity

theorem gg_meas (a : Tu → E3) (A₁ A₂ A₃ : Finset Tu) (W : ℝ) : Measurable (gg a A₁ A₂ A₃ W) :=
  ((cnt_meas a A₁ W).sqrt.mul (cnt_meas a A₂ W).sqrt).mul (cnt_meas a A₃ W).sqrt

/-- Dual vectors of a triple. -/
theorem dual3 (e₁ e₂ e₃ : E3) (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1) :
    ∃ m₁ m₂ m₃ : E3, (‖m₁‖ ≤ 1 ∧ ‖m₂‖ ≤ 1 ∧ ‖m₃‖ ≤ 1) ∧
      (inner ℝ m₁ e₂ = 0 ∧ inner ℝ m₁ e₃ = 0) ∧ (inner ℝ m₂ e₁ = 0 ∧ inner ℝ m₂ e₃ = 0) ∧
      (inner ℝ m₃ e₁ = 0 ∧ inner ℝ m₃ e₂ = 0) ∧
      ∀ z : E3, tri e₁ e₂ e₃ • z =
        (inner ℝ m₁ z) • e₁ + (inner ℝ m₂ z) • e₂ + (inner ℝ m₃ z) • e₃ := by
  have cr : ∀ v w : E3, ‖v‖ = 1 → ‖w‖ = 1 → ∃ c : E3, ‖c‖ ≤ 1 ∧ ∀ z : E3, inner ℝ c z =
      (v 1 * w 2 - v 2 * w 1) * z 0 + (v 2 * w 0 - v 0 * w 2) * z 1
        + (v 0 * w 1 - v 1 * w 0) * z 2 := by
    intro v w hv hw
    refine ⟨WithLp.toLp 2 ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0],
      ?_, fun z => by rw [inner3]; simp⟩
    have hv3 : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
      rw [← inner3, real_inner_self_eq_norm_sq, hv, one_pow]
    have hw3 : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 1 := by
      rw [← inner3, real_inner_self_eq_norm_sq, hw, one_pow]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [← real_inner_self_eq_norm_sq, inner3]
    have e : (v 1 * w 2 - v 2 * w 1) * (v 1 * w 2 - v 2 * w 1)
        + (v 2 * w 0 - v 0 * w 2) * (v 2 * w 0 - v 0 * w 2)
        + (v 0 * w 1 - v 1 * w 0) * (v 0 * w 1 - v 1 * w 0) =
        1 - (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) ^ 2 := by
      linear_combination (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) * hv3 + hw3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [e]
    nlinarith [sq_nonneg (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)]
  obtain ⟨m₁, a1, b1⟩ := cr e₂ e₃ h2 h3
  obtain ⟨m₂, a2, b2⟩ := cr e₃ e₁ h3 h1
  obtain ⟨m₃, a3, b3⟩ := cr e₁ e₂ h1 h2
  refine ⟨m₁, m₂, m₃, ⟨a1, a2, a3⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun z => ?_⟩
  · rw [b1]; ring
  · rw [b1]; ring
  · rw [b2]; ring
  · rw [b2]; ring
  · rw [b3]; ring
  · rw [b3]; ring
  · rw [b1, b2, b3]
    ext i
    fin_cases i <;> simp [tri] <;> ring

/-- Volume of a cell. -/
theorem cell_vol {m₁ m₂ m₃ e₁ e₂ e₃ : E3} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    {τ W : ℝ} (hτ : 0 < τ) (hW : 0 < W) (hD : τ ≤ |tri e₁ e₂ e₃|)
    (hz : ∀ z : E3, tri e₁ e₂ e₃ • z =
        (inner ℝ m₁ z) • e₁ + (inner ℝ m₂ z) • e₂ + (inner ℝ m₃ z) • e₃) (i j k : ℤ) :
    volume {x : E3 | ⌊inner ℝ m₁ x / W⌋ = i ∧ ⌊inner ℝ m₂ x / W⌋ = j ∧ ⌊inner ℝ m₃ x / W⌋ = k} ≤
      ENNReal.ofReal (320 * (W / τ) ^ 3) := by
  set S := {x : E3 | ⌊inner ℝ m₁ x / W⌋ = i ∧ ⌊inner ℝ m₂ x / W⌋ = j ∧ ⌊inner ℝ m₃ x / W⌋ = k}
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h, measure_empty]; exact zero_le
  have hsub : S ⊆ ball x0 (4 * (W / τ)) := by
    intro x hx
    have hf : ∀ (m : E3) (l : ℤ), ⌊inner ℝ m x / W⌋ = l → ⌊inner ℝ m x0 / W⌋ = l →
        |inner ℝ m (x - x0)| ≤ W := by
      intro m l e1 e2
      have := Int.abs_sub_lt_one_of_floor_eq_floor (e1.trans e2.symm)
      rw [← sub_div, abs_div, abs_of_pos hW, div_lt_one hW, ← inner_sub_right] at this
      exact this.le
    have g1 := hf m₁ i hx.1 hx0.1
    have g2 := hf m₂ j hx.2.1 hx0.2.1
    have g3 := hf m₃ k hx.2.2 hx0.2.2
    have h4 : |tri e₁ e₂ e₃| * ‖x - x0‖ ≤ 3 * W := by
      rw [← Real.norm_eq_abs, ← norm_smul, hz]
      refine (norm_add₃_le).trans ?_
      rw [norm_smul, norm_smul, norm_smul, h1, h2, h3, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs]
      linarith
    have h5 : τ * ‖x - x0‖ ≤ 3 * W := (mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans h4
    rw [mem_ball, dist_eq_norm, mul_div_assoc', lt_div_iff₀ hτ]
    linarith
  refine (measure_mono hsub).trans ((vol_ball_le x0 (by positivity)).trans (le_of_eq ?_))
  congr 1
  ring

open Classical in
/-- Local trilinear estimate in a ball of radius `R`, where the tubes look parallel. -/
theorem local_lw {a : Tu → E3} {A₁ A₂ A₃ : Finset Tu} {W R ν τ : ℝ} (hW : 0 < W) (hR0 : 0 < R)
    (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (hR : ν * R ≤ W) (hτ : 0 < τ) {e₁ e₂ e₃ : E3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1) (hD : τ ≤ |tri e₁ e₂ e₃|)
    (hA₁ : ∀ v ∈ A₁, ‖v.2‖ = 1 ∧ ‖v.2 - e₁‖ ≤ ν) (hA₂ : ∀ v ∈ A₂, ‖v.2‖ = 1 ∧ ‖v.2 - e₂‖ ≤ ν)
    (hA₃ : ∀ v ∈ A₃, ‖v.2‖ = 1 ∧ ‖v.2 - e₃‖ ≤ ν) (y : E3) :
    ∫⁻ x in ball y R, ENNReal.ofReal (gg a A₁ A₂ A₃ W x) ≤
      ENNReal.ofReal (10 ^ 6 * (W / τ) ^ 3) * ENNReal.ofReal (gg a A₁ A₂ A₃ (W + R) y) := by
  obtain ⟨m₁, m₂, m₃, ⟨a1, a2, a3⟩, ⟨b12, b13⟩, ⟨b21, b23⟩, ⟨b31, b32⟩, hz⟩ := dual3 e₁ e₂ e₃ h1 h2 h3
  let I : E3 → Finset ℤ := fun m =>
    Finset.Icc ⌊(inner ℝ m y - R) / W⌋ ⌊(inner ℝ m y + R) / W⌋
  have hI : ∀ m : E3, ‖m‖ ≤ 1 → ∀ x ∈ ball y R, ⌊inner ℝ m x / W⌋ ∈ I m := by
    intro m hm x hx
    rw [mem_ball, dist_eq_norm] at hx
    have h4 : |inner ℝ m x - inner ℝ m y| ≤ R := by
      rw [← inner_sub_right]
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖m‖ * ‖x - y‖ ≤ 1 * R := by gcongr
        _ = R := one_mul R
    rw [abs_le] at h4
    refine Finset.mem_Icc.mpr ⟨Int.floor_le_floor ?_, Int.floor_le_floor ?_⟩
    · exact div_le_div_of_nonneg_right (by linarith) hW.le
    · exact div_le_div_of_nonneg_right (by linarith) hW.le
  let F : E3 → E3 → Finset Tu → ℤ × ℤ → ℝ := fun m n A p =>
    ((A.filter fun v => ∃ x ∈ ball y R, x ∈ Tb a W v ∧ ⌊inner ℝ m x / W⌋ = p.1 ∧
      ⌊inner ℝ n x / W⌋ = p.2).card : ℝ)
  have hF0 : ∀ m n A p, 0 ≤ F m n A p := fun m n A p => Nat.cast_nonneg _
  have hF : ∀ m n A, ∀ x ∈ ball y R,
      cnt a A W x ≤ F m n A (⌊inner ℝ m x / W⌋, ⌊inner ℝ n x / W⌋) := by
    intro m n A x hx
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_right _
      fun v _ hv => ⟨x, hx, hv, rfl, rfl⟩))
  let c : ℤ → ℤ × ℤ → ℝ := fun i p => √(F m₂ m₃ A₁ p) * √(F m₁ m₃ A₂ (i, p.2)) *
    √(F m₁ m₂ A₃ (i, p.1))
  have hc0 : ∀ i p, 0 ≤ c i p := fun i p => by positivity
  let Q : ℤ → ℤ × ℤ → Set E3 := fun i p =>
    {x : E3 | ⌊inner ℝ m₁ x / W⌋ = i ∧ ⌊inner ℝ m₂ x / W⌋ = p.1 ∧ ⌊inner ℝ m₃ x / W⌋ = p.2}
  have hQm : ∀ i p, MeasurableSet (Q i p) := by
    intro i p
    have hf : ∀ m : E3, Measurable fun x : E3 => ⌊inner ℝ m x / W⌋ := fun m =>
      Int.measurable_floor.comp ((continuous_const.inner continuous_id).measurable.div_const W)
    exact (hf m₁ (measurableSet_singleton i)).inter
      ((hf m₂ (measurableSet_singleton p.1)).inter (hf m₃ (measurableSet_singleton p.2)))
  have hpt : ∀ x ∈ ball y R, ENNReal.ofReal (gg a A₁ A₂ A₃ W x) ≤
      ∑ i ∈ I m₁, ∑ p ∈ I m₂ ×ˢ I m₃, (Q i p).indicator (fun _ => ENNReal.ofReal (c i p)) x := by
    intro x hx
    have hi := hI m₁ a1 x hx
    have hp : ((⌊inner ℝ m₂ x / W⌋, ⌊inner ℝ m₃ x / W⌋) : ℤ × ℤ) ∈ I m₂ ×ˢ I m₃ :=
      Finset.mem_product.mpr ⟨hI m₂ a2 x hx, hI m₃ a3 x hx⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ p ∈ I m₂ ×ˢ I m₃,
      (Q i p).indicator (fun _ => ENNReal.ofReal (c i p)) x) (fun _ _ => zero_le) hi)
    refine le_trans ?_ (Finset.single_le_sum (f := fun p =>
      (Q ⌊inner ℝ m₁ x / W⌋ p).indicator (fun _ => ENNReal.ofReal (c ⌊inner ℝ m₁ x / W⌋ p)) x)
      (fun _ _ => zero_le) hp)
    have hxQ : x ∈ Q ⌊inner ℝ m₁ x / W⌋ (⌊inner ℝ m₂ x / W⌋, ⌊inner ℝ m₃ x / W⌋) := ⟨rfl, rfl, rfl⟩
    simp only [Set.indicator_of_mem hxQ]
    refine ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul (mul_le_mul (Real.sqrt_le_sqrt (hF m₂ m₃ A₁ x hx))
      (Real.sqrt_le_sqrt (hF m₁ m₃ A₂ x hx)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_le_sqrt (hF m₁ m₂ A₃ x hx)) (Real.sqrt_nonneg _) (by positivity)
  have hV0 : 0 ≤ 320 * (W / τ) ^ 3 := by positivity
  have hsum : ∑ i ∈ I m₁, ∑ p ∈ I m₂ ×ˢ I m₃, c i p ≤ 2197 * gg a A₁ A₂ A₃ (W + R) y := by
    have k0 := lw (I m₁) (I m₂) (I m₃) (F m₂ m₃ A₁) (F m₁ m₃ A₂) (F m₁ m₂ A₃) (hF0 _ _ _)
      (hF0 _ _ _) (hF0 _ _ _)
    have k1 := fam_count (a := a) (y := y) hW hR0 hν hν1 hR a2 a3 b21 b31 hA₁ (I m₂) (I m₃)
    have k2 := fam_count (a := a) (y := y) hW hR0 hν hν1 hR a1 a3 b12 b32 hA₂ (I m₁) (I m₃)
    have k3 := fam_count (a := a) (y := y) hW hR0 hν hν1 hR a1 a2 b13 b23 hA₃ (I m₁) (I m₂)
    have h169 : ∀ q : ℝ, √(169 * q) = 13 * √q := by
      intro q
      rw [Real.sqrt_mul (by norm_num), show (169 : ℝ) = 13 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have k1' := (Real.sqrt_le_sqrt k1).trans (h169 _).le
    have k2' := (Real.sqrt_le_sqrt k2).trans (h169 _).le
    have k3' := (Real.sqrt_le_sqrt k3).trans (h169 _).le
    refine k0.trans ((mul_le_mul (mul_le_mul k1' k2' (Real.sqrt_nonneg _) (by positivity)) k3'
      (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_))
    unfold gg
    ring
  calc ∫⁻ x in ball y R, ENNReal.ofReal (gg a A₁ A₂ A₃ W x)
      ≤ ∫⁻ x in ball y R, ∑ i ∈ I m₁, ∑ p ∈ I m₂ ×ˢ I m₃,
          (Q i p).indicator (fun _ => ENNReal.ofReal (c i p)) x :=
        setLIntegral_mono' measurableSet_ball hpt
    _ ≤ ∫⁻ x, ∑ i ∈ I m₁, ∑ p ∈ I m₂ ×ˢ I m₃,
          (Q i p).indicator (fun _ => ENNReal.ofReal (c i p)) x := setLIntegral_le_lintegral _ _
    _ = ∑ i ∈ I m₁, ∑ p ∈ I m₂ ×ˢ I m₃, ENNReal.ofReal (c i p) * volume (Q i p) := by
        rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun p _ =>
          measurable_const.indicator (hQm i p)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_finsetSum _ fun p _ => measurable_const.indicator (hQm i p)]
        exact Finset.sum_congr rfl fun p _ => lintegral_indicator_const (hQm i p) _
    _ ≤ ∑ i ∈ I m₁, ∑ p ∈ I m₂ ×ˢ I m₃, ENNReal.ofReal (c i p * (320 * (W / τ) ^ 3)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => ?_
        rw [ENNReal.ofReal_mul (hc0 i p)]
        exact mul_le_mul_right (cell_vol h1 h2 h3 hτ hW hD hz i p.1 p.2) _
    _ = ENNReal.ofReal ((∑ i ∈ I m₁, ∑ p ∈ I m₂ ×ˢ I m₃, c i p) * (320 * (W / τ) ^ 3)) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg
          (Finset.sum_nonneg fun p _ => hc0 i p) hV0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hc0 i p) hV0]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hg := gg_nonneg a A₁ A₂ A₃ (W + R) y
        have h9 : 0 ≤ (W / τ) ^ 3 := by positivity
        have h10 := mul_le_mul_of_nonneg_right hsum hV0
        nlinarith [mul_nonneg hg h9]

/-- One step up in scale: average the local estimate over all balls. -/
theorem step {a : Tu → E3} {A₁ A₂ A₃ : Finset Tu} {W ν τ : ℝ} (hW : 0 < W)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hτ : 0 < τ) {e₁ e₂ e₃ : E3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1) (hD : τ ≤ |tri e₁ e₂ e₃|)
    (hA₁ : ∀ v ∈ A₁, ‖v.2‖ = 1 ∧ ‖v.2 - e₁‖ ≤ ν) (hA₂ : ∀ v ∈ A₂, ‖v.2‖ = 1 ∧ ‖v.2 - e₂‖ ≤ ν)
    (hA₃ : ∀ v ∈ A₃, ‖v.2‖ = 1 ∧ ‖v.2 - e₃‖ ≤ ν) :
    ∫⁻ x, ENNReal.ofReal (gg a A₁ A₂ A₃ W x) ≤
      ENNReal.ofReal (10 ^ 6 * (ν / τ) ^ 3) *
        ∫⁻ x, ENNReal.ofReal (gg a A₁ A₂ A₃ (W * (1 + 1 / ν)) x) := by
  set R := W / ν with hRdef
  have hR0 : 0 < R := by positivity
  have hR : ν * R ≤ W := by rw [hRdef]; exact (mul_div_cancel₀ W hν.ne').le
  have hWR : W * (1 + 1 / ν) = W + R := by rw [hRdef]; ring
  rw [hWR]
  let g : E3 → ENNReal := fun x => ENNReal.ofReal (gg a A₁ A₂ A₃ W x)
  have hg : Measurable g := (gg_meas a A₁ A₂ A₃ W).ennreal_ofReal
  have hvol : ∀ x : E3, ENNReal.ofReal (R ^ 3) ≤ volume (ball x R) := by
    intro x
    rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hR0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ R ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le this]
  have hswap : ∫⁻ y : E3, ∫⁻ x in ball y R, g x = ∫⁻ x : E3, g x * volume (ball x R) := by
    have e1 : ∀ y : E3, ∫⁻ x in ball y R, g x =
        ∫⁻ x, ({p : E3 × E3 | dist p.2 p.1 < R}.indicator (fun p => g p.2)) (y, x) := by
      intro y
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun x => ?_
      by_cases h : dist x y < R
      · rw [Set.indicator_of_mem (mem_ball.mpr h), Set.indicator_of_mem (show (y, x) ∈ _ from h)]
      · rw [Set.indicator_of_notMem (fun h' => h (mem_ball.mp h')),
          Set.indicator_of_notMem (show (y, x) ∉ _ from h)]
    have hS : MeasurableSet {p : E3 × E3 | dist p.2 p.1 < R} :=
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
    simp_rw [e1]
    rw [lintegral_lintegral_swap (f := fun y x =>
      ({p : E3 × E3 | dist p.2 p.1 < R}.indicator (fun p => g p.2)) (y, x))
      ((hg.comp measurable_snd).indicator hS).aemeasurable]
    refine lintegral_congr fun x => ?_
    have e2 : ∀ y : E3, ({p : E3 × E3 | dist p.2 p.1 < R}.indicator (fun p => g p.2)) (y, x) =
        (ball x R).indicator (fun _ => g x) y := by
      intro y
      by_cases h : dist x y < R
      · rw [Set.indicator_of_mem (show (y, x) ∈ _ from h),
          Set.indicator_of_mem (mem_ball.mpr (by rwa [dist_comm] at h))]
      · rw [Set.indicator_of_notMem (show (y, x) ∉ _ from h),
          Set.indicator_of_notMem (fun h' => h (by rw [dist_comm]; exact mem_ball.mp h'))]
    simp_rw [e2]
    exact lintegral_indicator_const measurableSet_ball _
  have hmain : ENNReal.ofReal (R ^ 3) * ∫⁻ x, g x ≤ ENNReal.ofReal (10 ^ 6 * (W / τ) ^ 3) *
      ∫⁻ x, ENNReal.ofReal (gg a A₁ A₂ A₃ (W + R) x) := by
    calc ENNReal.ofReal (R ^ 3) * ∫⁻ x, g x = ∫⁻ x, g x * ENNReal.ofReal (R ^ 3) := by
          rw [lintegral_mul_const _ hg, mul_comm]
      _ ≤ ∫⁻ x, g x * volume (ball x R) :=
          lintegral_mono fun x => mul_le_mul_right (hvol x) _
      _ = ∫⁻ y : E3, ∫⁻ x in ball y R, g x := hswap.symm
      _ ≤ ∫⁻ y : E3, ENNReal.ofReal (10 ^ 6 * (W / τ) ^ 3) *
            ENNReal.ofReal (gg a A₁ A₂ A₃ (W + R) y) :=
          lintegral_mono fun y => local_lw hW hR0 hν.le hν1 hR hτ h1 h2 h3 hD hA₁ hA₂ hA₃ y
      _ = _ := lintegral_const_mul _ (gg_meas a A₁ A₂ A₃ (W + R)).ennreal_ofReal
  have hR3 : ENNReal.ofReal (R ^ 3) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  refine (ENNReal.mul_le_mul_iff_right hR3 ENNReal.ofReal_ne_top).mp (hmain.trans (le_of_eq ?_))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [hRdef]
  field_simp

/-- Planar packing bound. -/
theorem packing {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (hF : finrank ℝ F = 2) {ι : Type*} (s : Finset ι)
    (f : ι → F) (x : F) {r ρ : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * ρ ≤ ‖f i - f j‖)
    (hball : ∀ i ∈ s, ‖f i - x‖ ≤ r) : (s.card : ℝ) * ρ ^ 2 ≤ (r + ρ) ^ 2 := by
  have hdisj : Set.PairwiseDisjoint (↑s) fun i => ball (f i) ρ := by
    intro i hi j hj hij
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm]
    linarith [hsep i hi j hj hij]
  have hsub : (⋃ i ∈ s, ball (f i) ρ) ⊆ ball x (r + ρ) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_eq_norm]
    linarith [hball i hi]
  have h := measure_mono (μ := (volume : Measure F)) hsub
  rw [measure_biUnion_finset hdisj (fun i _ => measurableSet_ball)] at h
  simp only [Measure.addHaar_ball_of_pos volume _ hρ,
    Measure.addHaar_ball_of_pos volume _ (add_pos_of_nonneg_of_pos hr hρ), hF] at h
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have h0 : (volume : Measure F) (ball 0 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have h1 : (volume : Measure F) (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h2 := (ENNReal.mul_le_mul_iff_left h0 h1).mp h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

/-- Projection along the cap centre nearly preserves differences of unit vectors in the cap. -/
theorem proj_lower (u v w : (EuclideanSpace ℝ (Fin 3))) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvu : ‖v - u‖ ≤ 1 / 10) (hwu : ‖w - u‖ ≤ 1 / 10) :
    ‖v - w‖ / 2 ≤ ‖((ℝ ∙ u)ᗮ).orthogonalProjectionOnto (v - w)‖ := by
  have hpy := Submodule.norm_sq_eq_add_norm_sq_projection (𝕜 := ℝ) (v - w) (ℝ ∙ u)
  have hs : ‖(ℝ ∙ u).orthogonalProjectionOnto (v - w)‖ = |inner ℝ u (v - w)| := by
    have := Submodule.starProjection_unit_singleton ℝ hu (v - w)
    have h0 : ‖(ℝ ∙ u).orthogonalProjectionOnto (v - w)‖ = ‖(ℝ ∙ u).starProjection (v - w)‖ := rfl
    rw [h0, this, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have hz : inner ℝ (v + w) (v - w) = 0 := by
    rw [real_inner_add_sub_eq_zero_iff, hv, hw]
  have hin : inner ℝ u (v - w) = -(1 / 2) * inner ℝ ((v - u) + (w - u)) (v - w) := by
    have : (v - u) + (w - u) = (v + w) - (2 : ℝ) • u := by module
    rw [this, inner_sub_left, hz, real_inner_smul_left]
    ring
  have hb : |inner ℝ u (v - w)| ≤ 1 / 10 * ‖v - w‖ := by
    rw [hin, abs_mul]
    have h1 := abs_real_inner_le_norm ((v - u) + (w - u)) (v - w)
    have h2 := norm_add_le (v - u) (w - u)
    have h3 : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
    rw [h3]
    nlinarith [norm_nonneg (v - w),
      mul_le_mul_of_nonneg_right (h2.trans (add_le_add hvu hwu)) (norm_nonneg (v - w))]
  rw [hs] at hpy
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hb2 : |inner ℝ u (v - w)| ^ 2 ≤ (1 / 10 * ‖v - w‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hb 2
  nlinarith [sq_nonneg ‖v - w‖]

theorem count (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3))) (hu : ‖u‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ))
    (hs : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) (v : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) (hr : δ ≤ r) :
    ((V.filter fun w => ‖v - w‖ < r).card : ℝ) ≤ 25 * (r / δ) ^ 2 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  have hF : finrank ℝ (ℝ ∙ u)ᗮ = 2 := Submodule.finrank_orthogonal_span_singleton hu0
  have hp := packing hF (V.filter fun w => ‖v - w‖ < r)
    (fun w => ((ℝ ∙ u)ᗮ).orthogonalProjectionOnto w) (((ℝ ∙ u)ᗮ).orthogonalProjectionOnto v)
    (ρ := δ / 4) (r := r) (by positivity) (hδ.le.trans hr)
    (by
      intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).1
      have hj' := (Finset.mem_filter.mp hj).1
      have := proj_lower u i j hu (hV i hi').1 (hV j hj').1
        (by simpa [dist_eq_norm] using (hV i hi').2) (by simpa [dist_eq_norm] using (hV j hj').2)
      rw [← map_sub]
      linarith [hs i hi' j hj' hij])
    (by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      rw [← map_sub]
      refine (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans ?_
      rw [norm_sub_rev]
      exact hi'.le)
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  have : (r + δ / 4) ^ 2 ≤ (5 / 4 * r) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith

theorem net_exists (V : Finset E3) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C ⊆ V, (∀ v ∈ C, ∀ w ∈ C, v ≠ w → θ ≤ ‖v - w‖) ∧ ∀ v ∈ V, ∃ c ∈ C, ‖c - v‖ < θ := by
  classical
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image
    (V.powerset.filter fun C => ∀ v ∈ C, ∀ w ∈ C, v ≠ w → θ ≤ ‖v - w‖) Finset.card
    ⟨∅, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  refine ⟨C, hC.1, hC.2, fun v hv => ?_⟩
  by_contra hcon
  push Not at hcon
  have hvC : v ∉ C := by
    intro h
    have := hcon v h
    rw [sub_self, norm_zero] at this
    linarith
  have h1 := hmax (insert v C) (by
    rw [Finset.mem_filter, Finset.mem_powerset]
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

/-- `J` steps up in scale. -/
theorem iter {a : Tu → E3} {A₁ A₂ A₃ : Finset Tu} {W ν τ : ℝ} (hW : 0 < W)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hτ : 0 < τ) {e₁ e₂ e₃ : E3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1) (hD : τ ≤ |tri e₁ e₂ e₃|)
    (hA₁ : ∀ v ∈ A₁, ‖v.2‖ = 1 ∧ ‖v.2 - e₁‖ ≤ ν) (hA₂ : ∀ v ∈ A₂, ‖v.2‖ = 1 ∧ ‖v.2 - e₂‖ ≤ ν)
    (hA₃ : ∀ v ∈ A₃, ‖v.2‖ = 1 ∧ ‖v.2 - e₃‖ ≤ ν) (J : ℕ) :
    ∫⁻ x, ENNReal.ofReal (gg a A₁ A₂ A₃ W x) ≤
      ENNReal.ofReal ((10 ^ 6 * (ν / τ) ^ 3) ^ J) *
        ∫⁻ x, ENNReal.ofReal (gg a A₁ A₂ A₃ (W * (1 + 1 / ν) ^ J) x) := by
  induction J with
  | zero => simp
  | succ J ih =>
    refine ih.trans ?_
    have h := step (a := a) (W := W * (1 + 1 / ν) ^ J) (by positivity) hν hν1 hτ h1 h2 h3 hD
      hA₁ hA₂ hA₃
    refine (mul_le_mul_right h _).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_succ, mul_assoc, ← pow_succ]

/-- Trivial bound at unit scale. -/
theorem coarse {a : Tu → E3} {V A₁ A₂ A₃ : Finset Tu} {W : ℝ} (hW : 0 < W)
    (h1 : A₁ ⊆ V) (h2 : A₂ ⊆ V) (h3 : A₃ ⊆ V) (hV : ∀ v ∈ V, ‖v.2‖ = 1)
    (ha : ∀ v ∈ V, a v ∈ closedBall (0 : E3) 3) :
    ∫⁻ x, ENNReal.ofReal (gg a A₁ A₂ A₃ W x) ≤
      ENNReal.ofReal (√(V.card : ℝ) ^ 3 * (5 * (4 + W) ^ 3)) := by
  classical
  have hpt : ∀ x : E3, ENNReal.ofReal (gg a A₁ A₂ A₃ W x) ≤
      (ball (0 : E3) (4 + W)).indicator (fun _ => ENNReal.ofReal (√(V.card : ℝ) ^ 3)) x := by
    intro x
    by_cases hx : x ∈ ball (0 : E3) (4 + W)
    · rw [Set.indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have hc : ∀ A ⊆ V, √(cnt a A W x) ≤ √(V.card : ℝ) := fun A hA =>
        Real.sqrt_le_sqrt ((cnt_le a A W x).trans (by exact_mod_cast Finset.card_le_card hA))
      have e : √(V.card : ℝ) ^ 3 = √(V.card : ℝ) * √(V.card : ℝ) * √(V.card : ℝ) := by ring
      rw [e]
      exact mul_le_mul (mul_le_mul (hc _ h1) (hc _ h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (hc _ h3) (Real.sqrt_nonneg _) (by positivity)
    · have h0 : cnt a A₁ W x = 0 := by
        unfold cnt
        rw [Finset.filter_eq_empty_iff.mpr, Finset.card_empty, Nat.cast_zero]
        intro v hv hxv
        refine hx ?_
        obtain ⟨t, ht0, ht1, ht⟩ := mem_Tb.mp hxv
        have hav := ha v (h1 hv)
        rw [mem_closedBall_zero_iff] at hav
        rw [mem_ball_zero_iff]
        have e : x = (x - (a v + t • v.2)) + a v + t • v.2 := by abel
        rw [e]
        refine (norm_add₃_le).trans_lt ?_
        rw [norm_smul, hV v (h1 hv), mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
        linarith
      unfold gg
      rw [h0]
      simp
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_indicator_const measurableSet_ball, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (vol_ball_le 0 (by positivity)) _

/-- The trilinear estimate for three transversal caps. -/
theorem cap_bound {a : Tu → E3} {V A₁ A₂ A₃ : Finset Tu} {δ ν τ : ℝ} (hδ : 0 < δ)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hτ : 0 < τ) {e₁ e₂ e₃ : E3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1) (hD : τ ≤ |tri e₁ e₂ e₃|)
    (hV : ∀ v ∈ V, ‖v.2‖ = 1) (ha : ∀ v ∈ V, a v ∈ closedBall (0 : E3) 3)
    (hA₁ : ∀ v ∈ A₁, v ∈ V ∧ ‖v.2 - e₁‖ ≤ ν) (hA₂ : ∀ v ∈ A₂, v ∈ V ∧ ‖v.2 - e₂‖ ≤ ν)
    (hA₃ : ∀ v ∈ A₃, v ∈ V ∧ ‖v.2 - e₃‖ ≤ ν) (J : ℕ) (hJ : ν ^ J = δ) :
    ∫⁻ x, ENNReal.ofReal (gg a A₁ A₂ A₃ δ x) ≤
      ENNReal.ofReal ((10 ^ 6 / τ ^ 3) ^ J * δ ^ 3 * (√(V.card : ℝ) ^ 3 * (5 * (4 + 2 ^ J) ^ 3))) := by
  have k1 := iter (a := a) hδ hν hν1 hτ h1 h2 h3 hD (fun v hv => ⟨hV v (hA₁ v hv).1, (hA₁ v hv).2⟩)
    (fun v hv => ⟨hV v (hA₂ v hv).1, (hA₂ v hv).2⟩)
    (fun v hv => ⟨hV v (hA₃ v hv).1, (hA₃ v hv).2⟩) J
  have k2 := coarse (a := a) (V := V) (A₁ := A₁) (A₂ := A₂) (A₃ := A₃)
    (W := δ * (1 + 1 / ν) ^ J) (by positivity)
    (fun v hv => (hA₁ v hv).1) (fun v hv => (hA₂ v hv).1) (fun v hv => (hA₃ v hv).1) hV ha
  refine k1.trans ((mul_le_mul_right k2 _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (10 ^ 6 * (ν / τ) ^ 3) ^ J = (10 ^ 6 / τ ^ 3) ^ J * δ ^ 3 := by
    rw [← hJ, ← pow_mul, mul_comm J 3, pow_mul, ← mul_pow]
    congr 1
    rw [div_pow]
    ring
  have e2 : δ * (1 + 1 / ν) ^ J ≤ 2 ^ J := by
    have h4 : 1 + 1 / ν ≤ 2 / ν := by
      rw [le_div_iff₀ hν, add_mul, one_div_mul_cancel hν.ne']
      linarith
    calc δ * (1 + 1 / ν) ^ J ≤ δ * (2 / ν) ^ J := by gcongr
      _ = 2 ^ J := by
        rw [← hJ, ← mul_pow, mul_div_cancel₀ _ hν.ne']
  rw [e1]
  gcongr

theorem tri_bound (v w z : E3) : |tri v w z| ≤ ‖v‖ * ‖w‖ * ‖z‖ := by
  set c : E3 := WithLp.toLp 2
    ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0] with hc
  have e : tri v w z = inner ℝ c z := by rw [inner3]; simp [hc, tri]
  have hcn : ‖c‖ ≤ ‖v‖ * ‖w‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e1 : ‖c‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - (inner ℝ v w) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner3, inner3, inner3, inner3]
      simp only [hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [e1, mul_pow]
    linarith [sq_nonneg (inner ℝ v w)]
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans ?_
  gcongr

theorem tri_near {v w z c₁ c₂ c₃ : E3} {ν : ℝ} (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (h1 : ‖c₁‖ = 1) (h2 : ‖c₂‖ = 1) (d1 : ‖v - c₁‖ ≤ ν) (d2 : ‖w - c₂‖ ≤ ν) (d3 : ‖z - c₃‖ ≤ ν) :
    |tri v w z| ≤ |tri c₁ c₂ c₃| + 3 * ν := by
  have e : tri v w z = tri c₁ c₂ c₃ + (tri (v - c₁) w z + tri c₁ (w - c₂) z + tri c₁ c₂ (z - c₃)) := by
    unfold tri
    simp only [PiLp.sub_apply]
    ring
  have b1 := tri_bound (v - c₁) w z
  have b2 := tri_bound c₁ (w - c₂) z
  have b3 := tri_bound c₁ c₂ (z - c₃)
  rw [hw, hz, mul_one, mul_one] at b1
  rw [h1, hz, mul_one, one_mul] at b2
  rw [h1, h2, one_mul, one_mul] at b3
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := abs_add_three (tri (v - c₁) w z) (tri c₁ (w - c₂) z) (tri c₁ c₂ (z - c₃))
  linarith

theorem sqrt_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    √(∑ i ∈ s, f i) ≤ ∑ i ∈ s, √(f i) := by
  have h0 : 0 ≤ ∑ i ∈ s, √(f i) := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨h0, ?_⟩
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := s) (f := fun i => √(f i))
    fun i _ => Real.sqrt_nonneg _
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
  exact (Real.sq_sqrt (hf i)).symm

open Classical in
/-- Pointwise passage from transversal triples to triples of transversal caps. -/
theorem caps {a : Tu → E3} {V : Finset Tu} {C : Finset E3} {δ ν θ : ℝ} (hν : 6 * ν ≤ θ) (hCV : ∀ c ∈ C, ‖c‖ = 1)
    (hV : ∀ v ∈ V, ‖v.2‖ = 1) (hC : ∀ v ∈ V, ∃ c ∈ C, ‖c - v.2‖ < ν) (x : E3) :
    √({p : Tu × Tu × Tu | (p.1 ∈ V ∧ x ∈ Tb a δ p.1) ∧ (p.2.1 ∈ V ∧ x ∈ Tb a δ p.2.1) ∧
        (p.2.2 ∈ V ∧ x ∈ Tb a δ p.2.2) ∧ θ ≤ |tri p.1.2 p.2.1.2 p.2.2.2|}.ncard : ℝ) ≤
      ∑ q ∈ (C ×ˢ C ×ˢ C).filter (fun q => θ / 2 ≤ |tri q.1 q.2.1 q.2.2|),
        gg a (V.filter fun v => ‖v.2 - q.1‖ ≤ ν) (V.filter fun v => ‖v.2 - q.2.1‖ ≤ ν)
          (V.filter fun v => ‖v.2 - q.2.2‖ ≤ ν) δ x := by
  set D := (C ×ˢ C ×ˢ C).filter (fun q => θ / 2 ≤ |tri q.1 q.2.1 q.2.2|) with hD
  let B : E3 → Finset Tu := fun c => (V.filter fun v => ‖v.2 - c‖ ≤ ν).filter fun v => x ∈ Tb a δ v
  have h1 : ({p : Tu × Tu × Tu | (p.1 ∈ V ∧ x ∈ Tb a δ p.1) ∧ (p.2.1 ∈ V ∧ x ∈ Tb a δ p.2.1) ∧
        (p.2.2 ∈ V ∧ x ∈ Tb a δ p.2.2) ∧ θ ≤ |tri p.1.2 p.2.1.2 p.2.2.2|}.ncard : ℝ) ≤
      ∑ q ∈ D, ((B q.1).card : ℝ) * (B q.2.1).card * (B q.2.2).card := by
    have h2 : {p : Tu × Tu × Tu | (p.1 ∈ V ∧ x ∈ Tb a δ p.1) ∧ (p.2.1 ∈ V ∧ x ∈ Tb a δ p.2.1) ∧
        (p.2.2 ∈ V ∧ x ∈ Tb a δ p.2.2) ∧ θ ≤ |tri p.1.2 p.2.1.2 p.2.2.2|} ⊆
        ↑(D.biUnion fun q => B q.1 ×ˢ B q.2.1 ×ˢ B q.2.2) := by
      rintro ⟨v, w, z⟩ ⟨⟨hv, hxv⟩, ⟨hw, hxw⟩, ⟨hz, hxz⟩, ht⟩
      obtain ⟨c₁, hc1, d1⟩ := hC v hv
      obtain ⟨c₂, hc2, d2⟩ := hC w hw
      obtain ⟨c₃, hc3, d3⟩ := hC z hz
      rw [norm_sub_rev] at d1 d2 d3
      have h3 := tri_near (c₃ := c₃) (hV w hw) (hV z hz) (hCV c₁ hc1) (hCV c₂ hc2)
        d1.le d2.le d3.le
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(c₁, c₂, c₃), ?_, ?_⟩)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc1, Finset.mem_product.mpr
          ⟨hc2, hc3⟩⟩, ?_⟩
        change θ ≤ |tri v.2 w.2 z.2| at ht
        change θ / 2 ≤ |tri c₁ c₂ c₃|
        linarith
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv, d1.le⟩, hxv⟩, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw, d2.le⟩, hxw⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz, d3.le⟩, hxz⟩⟩⟩
    have h4 := (Set.ncard_le_ncard h2 (Finset.finite_toSet _))
    rw [Set.ncard_coe_finset] at h4
    have h5 := h4.trans Finset.card_biUnion_le
    simp only [Finset.card_product] at h5
    calc _ ≤ ((∑ q ∈ D, (B q.1).card * ((B q.2.1).card * (B q.2.2).card) : ℕ) : ℝ) :=
          Nat.cast_le.mpr h5
      _ = _ := by
        push_cast
        exact Finset.sum_congr rfl fun q _ => by ring
  refine (Real.sqrt_le_sqrt h1).trans ((sqrt_sum D _ fun q => by positivity).trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rfl

end OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

open MeasureTheory Metric in
open OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1 in
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 (small_pow) in
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_nat_gt (24 / ε)
  have hJ0 : (0 : ℝ) < J := lt_trans (by positivity) hJ
  have hJne : J ≠ 0 := by rintro rfl; simp at hJ0
  have hJε : 24 / (J : ℝ) < ε := by
    rw [div_lt_iff₀ hε] at hJ
    rw [div_lt_iff₀ hJ0]
    linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min ε 1 / (24 * J) := ⟨_, rfl⟩
  have hmin : 0 < min ε 1 := lt_min hε one_pos
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have hκJ : κ * J = min ε 1 / 24 := by rw [hκdef]; field_simp
  have hκ1 : κ ≤ 1 / (2 * J) := by
    rw [hκdef, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [min_le_right ε 1]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 15625 * (8 * 10 ^ 6) ^ J * (5 * (4 + 2 ^ J) ^ 3) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨d₁, hd₁, G1⟩ := small_pow (c := ε / 2) (by linarith) hK0
  obtain ⟨d₂, hd₂, G2⟩ := small_pow (c := 1 / (2 * J)) (K := 6) (by positivity) (by norm_num)
  refine ⟨κ, hκ, min (min d₁ d₂) 1, lt_min (lt_min hd₁ hd₂) one_pos, ?_⟩
  intro δ hδ hlt u V hu hV
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl1, hl2⟩, hl3⟩ := hlt
  have hδ1 : δ ≤ 1 := hl3.le
  have g1 := G1 δ hδ hl1
  have g2 := G2 δ hδ hl2
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = δ ^ (1 / (J : ℝ)) := ⟨_, rfl⟩
  have hν : 0 < ν := by rw [hνdef]; exact Real.rpow_pos_of_pos hδ _
  have hν1 : ν ≤ 1 := by rw [hνdef]; exact Real.rpow_le_one hδ.le hδ1 (by positivity)
  have hνJ : ν ^ J = δ := by
    rw [hνdef, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, one_div_mul_cancel hJ0.ne', Real.rpow_one]
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = δ ^ κ := ⟨_, rfl⟩
  have hθ : 0 < θ := by rw [hθdef]; exact Real.rpow_pos_of_pos hδ _
  have hνθ : 6 * ν ≤ θ := by
    have e : ν = δ ^ (1 / (2 * (J : ℝ))) * δ ^ (1 / (2 * (J : ℝ))) := by
      rw [hνdef, ← Real.rpow_add hδ]
      congr 1
      field_simp
      norm_num
    have h3 : δ ^ (1 / (2 * (J : ℝ))) ≤ θ := by
      rw [hθdef]; exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hκ1
    have h4 : 0 < δ ^ (1 / (2 * (J : ℝ))) := Real.rpow_pos_of_pos hδ _
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right g2 h4.le]
  obtain ⟨C, hCV', hCs, hCn'⟩ := net_exists (V.image Prod.snd) hν
  have hCV : ∀ c ∈ C, ‖c‖ = 1 ∧ c ∈ closedBall u (1 / 10 : ℝ) := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hCV' hc)
    exact ⟨(hV v hv).1, (hV v hv).2.1⟩
  have hCn : ∀ v ∈ V, ∃ c ∈ C, ‖c - v.2‖ < ν := fun v hv => hCn' _ (Finset.mem_image_of_mem _ hv)
  have hC1 : ∀ c ∈ C, ‖c‖ = 1 := fun c hc => (hCV c hc).1
  have hCc : (C.card : ℝ) ≤ 25 / ν ^ 2 := by
    have c1 := count u C hu hν hCV hCs u 1 hν1
    have c2 : C.filter (fun w => ‖u - w‖ < 1) = C := by
      refine Finset.filter_true_of_mem fun w hw => ?_
      have := (hCV w hw).2
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at this
      linarith
    rw [c2, div_pow, one_pow, mul_one_div] at c1
    exact c1
  have hVn : ∀ v ∈ V, ‖v.2‖ = 1 := fun v hv => (hV v hv).1
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (10 ^ 6 / (θ / 2) ^ 3) ^ J * δ ^ 3 *
    (√(V.card : ℝ) ^ 3 * (5 * (4 + 2 ^ J) ^ 3)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  let D := (C ×ˢ C ×ˢ C).filter (fun q => θ / 2 ≤ |tri q.1 q.2.1 q.2.2|)
  let g : E3 × E3 × E3 → E3 → ℝ := fun q => gg Prod.fst (V.filter fun v => ‖v.2 - q.1‖ ≤ ν)
    (V.filter fun v => ‖v.2 - q.2.1‖ ≤ ν) (V.filter fun v => ‖v.2 - q.2.2‖ ≤ ν) δ
  have hpt : ∀ x : E3, ENNReal.ofReal (√({p : Tu × Tu × Tu | (p.1 ∈ V ∧ x ∈ Tb Prod.fst δ p.1) ∧
        (p.2.1 ∈ V ∧ x ∈ Tb Prod.fst δ p.2.1) ∧
        (p.2.2 ∈ V ∧ x ∈ Tb Prod.fst δ p.2.2) ∧ θ ≤ |tri p.1.2 p.2.1.2 p.2.2.2|}.ncard : ℝ)) ≤
      ∑ q ∈ D, ENNReal.ofReal (g q x) := by
    intro x
    rw [← ENNReal.ofReal_sum_of_nonneg fun q _ => gg_nonneg _ _ _ _ _ _]
    exact ENNReal.ofReal_le_ofReal (caps hνθ hC1 hVn hCn x)
  have hint : ∫⁻ x : E3, ENNReal.ofReal (√({p : Tu × Tu × Tu | (p.1 ∈ V ∧ x ∈ Tb Prod.fst δ p.1) ∧
        (p.2.1 ∈ V ∧ x ∈ Tb Prod.fst δ p.2.1) ∧
        (p.2.2 ∈ V ∧ x ∈ Tb Prod.fst δ p.2.2) ∧ θ ≤ |tri p.1.2 p.2.1.2 p.2.2.2|}.ncard : ℝ)) ≤
      ENNReal.ofReal ((25 / ν ^ 2) ^ 3 * X) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_finsetSum _ fun q _ => (gg_meas _ _ _ _ _).ennreal_ofReal]
    have hq : ∀ q ∈ D, ∫⁻ x, ENNReal.ofReal (g q x) ≤ ENNReal.ofReal X := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨c1, hq1⟩ := Finset.mem_product.mp hq1
      obtain ⟨c2, c3⟩ := Finset.mem_product.mp hq1
      rw [hX]
      exact cap_bound hδ hν hν1 (half_pos hθ) (hC1 _ c1) (hC1 _ c2) (hC1 _ c3) hq2
        hVn (fun v hv => (hV v hv).2.2) (fun v hv => Finset.mem_filter.mp hv) (fun v hv => Finset.mem_filter.mp hv)
        (fun v hv => Finset.mem_filter.mp hv) J hνJ
    refine (Finset.sum_le_sum hq).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hX0)
    have h5 : (D.card : ℝ) ≤ (C.card : ℝ) ^ 3 := by
      have : D.card ≤ C.card * (C.card * C.card) := by
        refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
        rw [Finset.card_product, Finset.card_product]
      calc (D.card : ℝ) ≤ ((C.card * (C.card * C.card) : ℕ) : ℝ) := Nat.cast_le.mpr this
        _ = _ := by push_cast; ring
    exact h5.trans (by gcongr)
  rw [hθdef] at hint
  refine hint.trans (ENNReal.ofReal_le_ofReal ?_)
  have hsq : √((δ ^ 2 * (V.card : ℝ)) ^ 3) = δ ^ 3 * √(V.card : ℝ) ^ 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) V.card)
    symm
    calc δ ^ 3 * √(V.card : ℝ) ^ 3 * (δ ^ 3 * √(V.card : ℝ) ^ 3) =
          δ ^ 6 * (√(V.card : ℝ) * √(V.card : ℝ)) ^ 3 := by ring
      _ = _ := by rw [this]; ring
  have hexp : δ ^ ε * K ≤ ν ^ 6 * θ ^ (3 * J) := by
    have e1 : ν ^ 6 * θ ^ (3 * J) = δ ^ (6 / (J : ℝ) + 3 * (κ * J)) := by
      rw [hνdef, hθdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le,
        ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
      congr 1
      push_cast
      ring
    have e2 : 6 / (J : ℝ) + 3 * (κ * J) ≤ ε / 2 := by
      have : 6 / (J : ℝ) = 24 / J / 4 := by ring
      rw [hκJ, this]
      linarith [min_le_left ε 1]
    have e3 : δ ^ ε = δ ^ (ε / 2) * δ ^ (ε / 2) := by rw [← Real.rpow_add hδ, add_halves]
    have h6 : 0 < δ ^ (ε / 2) := Real.rpow_pos_of_pos hδ _
    rw [e1]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 e2)
    rw [e3]
    nlinarith [mul_le_mul_of_nonneg_left g1 h6.le]
  have hE : 0 < δ ^ ε := Real.rpow_pos_of_pos hδ _
  have hνθ0 : 0 < ν ^ 6 * θ ^ (3 * J) := by positivity
  have hinv : K / (ν ^ 6 * θ ^ (3 * J)) ≤ δ ^ (-ε) := by
    rw [Real.rpow_neg hδ.le, div_le_iff₀ hνθ0, ← div_eq_inv_mul, le_div_iff₀ hE]
    linarith
  have hform : (25 / ν ^ 2) ^ 3 * X =
      K / (ν ^ 6 * θ ^ (3 * J)) * (δ ^ 3 * √(V.card : ℝ) ^ 3) := by
    have e4 : (10 ^ 6 / (θ / 2) ^ 3 : ℝ) = 8 * 10 ^ 6 / θ ^ 3 := by
      field_simp
      norm_num
    have e5 : ((θ ^ 3) ^ J : ℝ) = θ ^ (3 * J) := (pow_mul θ 3 J).symm
    have e6 : ((ν ^ 2) ^ 3 : ℝ) = ν ^ 6 := (pow_mul ν 2 3).symm
    rw [hX, hK, e4, div_pow, div_pow, e5, e6]
    ring
  rw [hform, hsq]
  exact mul_le_mul_of_nonneg_right hinv (by positivity)

import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Nearest-site distance-prefix chart decomposition and canonical 3x3 symmetric
traceless Hessian spectral conditioning recovery for isolated unit-ball
Maxwell equilibria.
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1

open scoped RealInnerProductSpace BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def matMulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (v : E) : E :=
  WithLp.toLp 2 (fun r : Fin 3 => ∑ c : Fin 3, M r c * v c)

private lemma norm_sq_eq_sum_three (v : E) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_sum_three (u v : E) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma frob_norm_sq_bound (M : Matrix (Fin 3) (Fin 3) ℝ) (u : E) :
    ‖matMulVec M u‖ ^ 2 ≤ (∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2) * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_sum_three, norm_sq_eq_sum_three]
  simp only [matMulVec, WithLp.ofLp_toLp, Fin.sum_univ_three]
  have hrow : ∀ r : Fin 3,
      (M r 0 * u 0 + M r 1 * u 1 + M r 2 * u 2) ^ 2 ≤
      (M r 0 ^ 2 + M r 1 ^ 2 + M r 2 ^ 2) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
    intro r
    nlinarith [sq_nonneg (M r 0 * u 1 - M r 1 * u 0),
               sq_nonneg (M r 0 * u 2 - M r 2 * u 0),
               sq_nonneg (M r 1 * u 2 - M r 2 * u 1)]
  linarith [hrow 0, hrow 1, hrow 2]

private lemma inner_matMulVec_symm (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hT : M.transpose = M) (u w : E) :
    ⟪matMulVec M u, w⟫ = ⟪u, matMulVec M w⟫ := by
  have h10 : M 1 0 = M 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hT 0) 1
  have h20 : M 2 0 = M 0 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hT 0) 2
  have h21 : M 2 1 = M 1 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hT 1) 2
  rw [inner_eq_sum_three, inner_eq_sum_three]
  simp only [matMulVec, WithLp.ofLp_toLp, Fin.sum_univ_three]
  rw [h10, h20, h21]
  ring

private lemma cayley_hamilton_symm_traceless (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hT : M.transpose = M) (htr : M.trace = 0) (v : E) :
    let SM : ℝ := ∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2
    M.det • v = matMulVec M (matMulVec M (matMulVec M v)) - (SM / 2) • matMulVec M v := by
  have h10 : M 1 0 = M 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hT 0) 1
  have h20 : M 2 0 = M 0 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hT 0) 2
  have h21 : M 2 1 = M 1 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hT 1) 2
  have h22 : M 2 2 = -M 0 0 - M 1 1 := by
    rw [Matrix.trace, Fin.sum_univ_three] at htr
    simp only [Matrix.diag_apply] at htr
    linarith
  dsimp only
  ext r
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
  rcases hr with rfl | rfl | rfl <;>
  · simp only [matMulVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp, Fin.sum_univ_three, Matrix.det_fin_three]
    rw [h10, h20, h21, h22]
    ring

lemma spectral_conditioning_symm_traceless (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hT : M.transpose = M) (htr : M.trace = 0) (v : E) :
    let SM : ℝ := ∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2
    2 * |M.det| * ‖v‖ ≤ SM * ‖matMulVec M v‖ := by
  dsimp only
  set SM : ℝ := ∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2
  set w : E := matMulVec M v
  have hSM_nonneg : 0 ≤ SM :=
    Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun c _ => sq_nonneg _))
  have hch : M.det • v = matMulVec M (matMulVec M w) - (SM / 2) • w :=
    cayley_hamilton_symm_traceless M hT htr v
  have hnorm_sq : ‖M.det • v‖ ^ 2 = ‖matMulVec M (matMulVec M w) - (SM / 2) • w‖ ^ 2 := by
    rw [hch]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hnorm_sq
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_right] at hnorm_sq
  have hsym : ⟪matMulVec M (matMulVec M w), w⟫ = ‖matMulVec M w‖ ^ 2 := by
    rw [inner_matMulVec_symm M hT (matMulVec M w) w, real_inner_self_eq_norm_sq]
  rw [hsym] at hnorm_sq
  have hcs : ‖matMulVec M (matMulVec M w)‖ ^ 2 ≤ SM * ‖matMulVec M w‖ ^ 2 :=
    frob_norm_sq_bound M (matMulVec M w)
  have h4 : M.det ^ 2 * ‖v‖ ^ 2 ≤ (SM / 2) ^ 2 * ‖w‖ ^ 2 := by linarith
  have hsq : (2 * |M.det| * ‖v‖) ^ 2 ≤ (SM * ‖w‖) ^ 2 := by
    calc (2 * |M.det| * ‖v‖) ^ 2 = 4 * (M.det ^ 2 * ‖v‖ ^ 2) := by
            rw [mul_pow, mul_pow, sq_abs]; ring
      _ ≤ 4 * ((SM / 2) ^ 2 * ‖w‖ ^ 2) := by linarith
      _ = (SM * ‖w‖) ^ 2 := by ring
  have h1 : 0 ≤ 2 * |M.det| * ‖v‖ := by positivity
  have h2 : 0 ≤ SM * ‖w‖ := by positivity
  nlinarith

noncomputable def hessMat {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let u : Fin n → ℝ := fun j => ‖x - a j‖⁻¹
  Matrix.of (fun r c =>
    (if r = c then ∑ j, q j * u j ^ 3 else 0) -
    3 * ∑ j, q j * u j ^ 5 * (x r - a j r) * (x c - a j c))

lemma hessMat_transpose {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    (hessMat q a x).transpose = hessMat q a x := by
  ext r c
  simp only [hessMat, Matrix.transpose_apply, Matrix.of_apply]
  have hcond : (if c = r then ∑ j, q j * ‖x - a j‖⁻¹ ^ 3 else (0 : ℝ)) =
      (if r = c then ∑ j, q j * ‖x - a j‖⁻¹ ^ 3 else 0) := by
    by_cases h : r = c
    · subst h; simp
    · have h' : c ≠ r := Ne.symm h
      simp [h, h']
  rw [hcond]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma hessMat_trace {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hne : ∀ j, x ≠ a j) :
    (hessMat q a x).trace = 0 := by
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, hessMat, Matrix.of_apply, ↓reduceIte]
  have hsum :
      (∑ j : Fin n, q j * ‖x - a j‖⁻¹ ^ 5 * (x 0 - a j 0) * (x 0 - a j 0)) +
      (∑ j : Fin n, q j * ‖x - a j‖⁻¹ ^ 5 * (x 1 - a j 1) * (x 1 - a j 1)) +
      (∑ j : Fin n, q j * ‖x - a j‖⁻¹ ^ 5 * (x 2 - a j 2) * (x 2 - a j 2)) =
      ∑ j : Fin n, q j * ‖x - a j‖⁻¹ ^ 3 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hdj : ‖x - a j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne j))
    have hnsq : ‖x - a j‖ ^ 2 =
        (x 0 - a j 0) ^ 2 + (x 1 - a j 1) ^ 2 + (x 2 - a j 2) ^ 2 := by
      simpa [PiLp.sub_apply] using norm_sq_eq_sum_three (x - a j)
    have hcancel : ‖x - a j‖⁻¹ ^ 5 * ‖x - a j‖ ^ 2 = ‖x - a j‖⁻¹ ^ 3 := by
      field_simp [hdj]
    calc q j * ‖x - a j‖⁻¹ ^ 5 * (x 0 - a j 0) * (x 0 - a j 0) +
          q j * ‖x - a j‖⁻¹ ^ 5 * (x 1 - a j 1) * (x 1 - a j 1) +
          q j * ‖x - a j‖⁻¹ ^ 5 * (x 2 - a j 2) * (x 2 - a j 2)
        = q j * (‖x - a j‖⁻¹ ^ 5 * ((x 0 - a j 0) ^ 2 + (x 1 - a j 1) ^ 2 + (x 2 - a j 2) ^ 2)) := by
            ring
      _ = q j * (‖x - a j‖⁻¹ ^ 5 * ‖x - a j‖ ^ 2) := by rw [← hnsq]
      _ = q j * ‖x - a j‖⁻¹ ^ 3 := by rw [hcancel]
  linarith

private lemma hasDerivAt_single_term (q : ℝ) (d v : E) (hd : d ≠ 0) :
    HasDerivAt
      (fun t : ℝ => (q * ‖d + t • v‖⁻¹ ^ 3) • (d + t • v))
      ((q * ‖d‖⁻¹ ^ 3) • v - (3 * q * ‖d‖⁻¹ ^ 5 * ⟪d, v⟫) • d)
      0 := by
  let g : ℝ → ℝ := fun t => ‖d‖ ^ 2 + 2 * ⟪d, v⟫ * t + ‖v‖ ^ 2 * t ^ 2
  have hg_eq : ∀ t : ℝ, ‖d + t • v‖ ^ 2 = g t := by
    intro t
    dsimp only [g]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
    ring_nf
    simp [sq_abs]
  have hfn_eq : (fun t : ℝ => (q * ‖d + t • v‖⁻¹ ^ 3) • (d + t • v)) =
      (fun t : ℝ => (q * (g t) ^ (-(3 : ℝ) / 2)) • (d + t • v)) := by
    funext t
    congr 2
    have hnn : 0 ≤ ‖d + t • v‖ := norm_nonneg _
    rw [← hg_eq t]
    have hpow : (‖d + t • v‖ ^ 2) ^ (-(3 : ℝ) / 2) = ‖d + t • v‖ ^ (-(3 : ℝ)) := by
      rw [← Real.rpow_natCast ‖d + t • v‖ 2, ← Real.rpow_mul hnn]
      norm_num
    rw [hpow, show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnn,
      Real.rpow_natCast, inv_pow]
  rw [hfn_eq]
  have hg0 : g 0 = ‖d‖ ^ 2 := by simp [g]
  have hg0_pos : 0 < g 0 := by
    rw [hg0]
    exact sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hg_deriv : HasDerivAt g (2 * ⟪d, v⟫) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ‖d‖ ^ 2 + 2 * ⟪d, v⟫ * t) (2 * ⟪d, v⟫) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪d, v⟫)).const_add (‖d‖ ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => ‖v‖ ^ 2 * t ^ 2) 0 0 := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * (0 : ℝ) ^ 1) 0 :=
        hasDerivAt_pow 2 (0 : ℝ)
      simpa using hsq.const_mul (‖v‖ ^ 2)
    simpa [g] using h1.fun_add h2
  have hrpow : HasDerivAt (fun t : ℝ => (g t) ^ (-(3 : ℝ) / 2))
      ((2 * ⟪d, v⟫) * (-(3 : ℝ) / 2) * (g 0) ^ (-(3 : ℝ) / 2 - 1)) 0 :=
    hg_deriv.rpow_const (Or.inl hg0_pos.ne')
  have hscal : HasDerivAt (fun t : ℝ => q * (g t) ^ (-(3 : ℝ) / 2))
      (q * ((2 * ⟪d, v⟫) * (-(3 : ℝ) / 2) * (g 0) ^ (-(3 : ℝ) / 2 - 1))) 0 :=
    hrpow.const_mul q
  have hvec : HasDerivAt (fun t : ℝ => d + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add d
  have hprod := hscal.fun_smul hvec
  have hval0 : (g 0) ^ (-(3 : ℝ) / 2) = ‖d‖⁻¹ ^ 3 := by
    rw [hg0, ← Real.rpow_natCast ‖d‖ 2, ← Real.rpow_mul (norm_nonneg d)]
    have h1 : ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) := by norm_num
    rw [h1, Real.rpow_neg (norm_nonneg d), Real.rpow_natCast, inv_pow]
  have hval1 : (g 0) ^ (-(3 : ℝ) / 2 - 1) = ‖d‖⁻¹ ^ 5 := by
    rw [hg0, ← Real.rpow_natCast ‖d‖ 2, ← Real.rpow_mul (norm_nonneg d)]
    have h1 : ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2 - 1) = -((5 : ℕ) : ℝ) := by norm_num
    rw [h1, Real.rpow_neg (norm_nonneg d), Real.rpow_natCast, inv_pow]
  have hder_eq :
      (q * (g 0) ^ (-(3 : ℝ) / 2)) • v +
        (q * ((2 * ⟪d, v⟫) * (-(3 : ℝ) / 2) * (g 0) ^ (-(3 : ℝ) / 2 - 1))) • (d + (0 : ℝ) • v) =
      (q * ‖d‖⁻¹ ^ 3) • v - (3 * q * ‖d‖⁻¹ ^ 5 * ⟪d, v⟫) • d := by
    rw [hval0, hval1, zero_smul, add_zero]
    rw [show q * ((2 * ⟪d, v⟫) * (-(3 : ℝ) / 2) * ‖d‖⁻¹ ^ 5) = -(3 * q * ‖d‖⁻¹ ^ 5 * ⟪d, v⟫) by ring]
    rw [neg_smul, sub_eq_add_neg]
  rwa [hder_eq] at hprod

private lemma hasDerivAt_field {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x v : E)
    (hne : ∀ j, x ≠ a j) :
    HasDerivAt
      (fun t : ℝ => ∑ j : Fin n, (q j * ‖(x + t • v) - a j‖⁻¹ ^ 3) • ((x + t • v) - a j))
      (matMulVec (hessMat q a x) v)
      0 := by
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ j : Fin n, (q j * ‖(x - a j) + t • v‖⁻¹ ^ 3) • ((x - a j) + t • v))
      (∑ j : Fin n,
        ((q j * ‖x - a j‖⁻¹ ^ 3) • v - (3 * q j * ‖x - a j‖⁻¹ ^ 5 * ⟪x - a j, v⟫) • (x - a j)))
      0 :=
    HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => hasDerivAt_single_term (q j) (x - a j) v (sub_ne_zero.mpr (hne j)))
  have hfeq :
      (fun t : ℝ => ∑ j : Fin n, (q j * ‖(x + t • v) - a j‖⁻¹ ^ 3) • ((x + t • v) - a j)) =
      (fun t : ℝ => ∑ j : Fin n, (q j * ‖(x - a j) + t • v‖⁻¹ ^ 3) • ((x - a j) + t • v)) := by
    funext t
    apply Finset.sum_congr rfl
    intro j _
    rw [show (x + t • v) - a j = (x - a j) + t • v by abel]
  rw [hfeq]
  have hdeq :
      (∑ j : Fin n,
        ((q j * ‖x - a j‖⁻¹ ^ 3) • v - (3 * q j * ‖x - a j‖⁻¹ ^ 5 * ⟪x - a j, v⟫) • (x - a j))) =
      matMulVec (hessMat q a x) v := by
    ext r
    simp only [matMulVec, hessMat, WithLp.ofLp_toLp, Matrix.of_apply,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sub, Pi.sub_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    have hdiag :
        (∑ c : Fin 3, (if r = c then ∑ j : Fin n, q j * ‖x - a j‖⁻¹ ^ 3 else 0) * v c) =
        ∑ j : Fin n, q j * ‖x - a j‖⁻¹ ^ 3 * v r := by
      simp [Finset.sum_mul]
    have hoff :
        (∑ c : Fin 3, (3 * ∑ j : Fin n, q j * ‖x - a j‖⁻¹ ^ 5 * (x r - a j r) * (x c - a j c)) * v c) =
        ∑ j : Fin n, 3 * q j * ‖x - a j‖⁻¹ ^ 5 * ⟪x - a j, v⟫ * (x r - a j r) := by
      have h1 : ∀ j : Fin n,
          ⟪x - a j, v⟫ = ∑ c : Fin 3, (x c - a j c) * v c := by
        intro j
        rw [inner_eq_sum_three, Fin.sum_univ_three]
        simp [PiLp.sub_apply]
      calc (∑ c : Fin 3, (3 * ∑ j : Fin n, q j * ‖x - a j‖⁻¹ ^ 5 * (x r - a j r) * (x c - a j c)) * v c)
          = ∑ c : Fin 3, ∑ j : Fin n,
              (3 * q j * ‖x - a j‖⁻¹ ^ 5 * (x r - a j r)) * ((x c - a j c) * v c) := by
              apply Finset.sum_congr rfl
              intro c _
              rw [Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = ∑ j : Fin n, ∑ c : Fin 3,
              (3 * q j * ‖x - a j‖⁻¹ ^ 5 * (x r - a j r)) * ((x c - a j c) * v c) :=
              Finset.sum_comm
        _ = ∑ j : Fin n, 3 * q j * ‖x - a j‖⁻¹ ^ 5 * ⟪x - a j, v⟫ * (x r - a j r) := by
              apply Finset.sum_congr rfl
              intro j _
              rw [← Finset.mul_sum, ← h1 j]
              ring
    rw [hdiag, hoff]
  rwa [hdeq] at hsum

lemma hessMat_det_ne_zero {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (c₀ ρ₀ : ℝ) (hc₀ : 0 < c₀) (hρ₀ : 0 < ρ₀)
    (hne : ∀ j, x ≠ a j)
    (hFx : (∑ j : Fin n, (q j * ‖x - a j‖⁻¹ ^ 3) • (x - a j)) = 0)
    (hlin : ∀ y : E, ‖y - x‖ ≤ ρ₀ →
      c₀ * ‖y - x‖ ≤ ‖∑ j : Fin n, (q j * ‖y - a j‖⁻¹ ^ 3) • (y - a j)‖) :
    (hessMat q a x).det ≠ 0 := by
  intro hdet
  obtain ⟨vFun, hv_ne, hMv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : E := WithLp.toLp 2 vFun
  have hv_ne0 : v ≠ 0 := by
    intro hv0
    apply hv_ne
    funext r
    exact congrArg (fun z : E => z r) hv0
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne0
  have hMv : matMulVec (hessMat q a x) v = 0 := by
    ext r
    have hr : (hessMat q a x).mulVec vFun r = 0 := congrFun hMv_zero r
    change ∑ c : Fin 3, (hessMat q a x) r c * vFun c = 0
    exact hr
  let γ : ℝ → E := fun t =>
    ∑ j : Fin n, (q j * ‖(x + t • v) - a j‖⁻¹ ^ 3) • ((x + t • v) - a j)
  have hγ0 : γ 0 = 0 := by
    change ∑ j : Fin n, (q j * ‖(x + (0 : ℝ) • v) - a j‖⁻¹ ^ 3) • ((x + (0 : ℝ) • v) - a j) = 0
    rw [zero_smul, add_zero]
    exact hFx
  have hderiv : HasDerivAt γ 0 0 := by
    rw [← hMv]
    exact hasDerivAt_field q a x v hne
  have hmono : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ) :=
    nhdsWithin_mono 0 (fun t (ht : 0 < t) => Set.mem_compl_singleton_iff.mpr (ne_of_gt ht))
  have htend : Filter.Tendsto (fun t : ℝ => ‖t⁻¹ • (γ (0 + t) - γ 0)‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖(0 : E)‖) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left hmono).norm
  rw [norm_zero] at htend
  have hpos_val : 0 < c₀ * ‖v‖ := mul_pos hc₀ hv_norm_pos
  have hev_small : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖t⁻¹ • (γ (0 + t) - γ 0)‖ < c₀ * ‖v‖ :=
    htend.eventually (gt_mem_nhds hpos_val)
  have hev_pos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  have hev_rad : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t < ρ₀ / ‖v‖ :=
    (continuousWithinAt_id.tendsto).eventually (gt_mem_nhds (div_pos hρ₀ hv_norm_pos))
  obtain ⟨t, ht_small, ht_pos, ht_rad⟩ := (hev_small.and (hev_pos.and hev_rad)).exists
  rw [zero_add] at ht_small
  have hnorm_diff : ‖(x + t • v) - x‖ = t * ‖v‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hle_rad : ‖(x + t • v) - x‖ ≤ ρ₀ := by
    rw [hnorm_diff]
    exact ((lt_div_iff₀ hv_norm_pos).mp ht_rad).le
  have hlow : c₀ * (t * ‖v‖) ≤ ‖γ t‖ := by
    have h := hlin (x + t • v) hle_rad
    rwa [hnorm_diff] at h
  have hnorm_slope : ‖t⁻¹ • (γ t - γ 0)‖ = t⁻¹ * ‖γ t‖ := by
    rw [hγ0, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
  rw [hnorm_slope] at ht_small
  have hlow2 : c₀ * ‖v‖ ≤ t⁻¹ * ‖γ t‖ := by
    have h1 := mul_le_mul_of_nonneg_left hlow (inv_pos.mpr ht_pos).le
    have h2 : t⁻¹ * (c₀ * (t * ‖v‖)) = c₀ * ‖v‖ := by
      field_simp [ht_pos.ne']
    linarith
  linarith

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1

open scoped RealInnerProductSpace BigOperators in
open OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1 in
theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  classical
  intro n hn q a U r κ _ha ha_gt _hq_ne hU
  dsimp only at hU
  have hn_pos : 0 < n := by omega
  let i0 : Fin n := ⟨0, hn_pos⟩
  let assign : EuclideanSpace ℝ (Fin 3) → Fin n × Fin n := fun x =>
    if hx : x ∈ U then
      let i : Fin n := (hU x hx).2.2.2.2.1.choose
      let near : Finset (Fin n) := Finset.univ.filter (fun j => ‖a j - a i‖ ≤ r x)
      let hne : near.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
        simpa using (hU x hx).2.2.1.le⟩⟩
      let j₀ : Fin n := (Finset.exists_max_image near (fun j => ‖a j - a i‖) hne).choose
      (i, j₀)
    else (i0, i0)
  let W : Fin n × Fin n → Finset (EuclideanSpace ℝ (Fin 3)) :=
    fun p => U.filter (fun x => assign x = p)
  refine ⟨W, ?_, ?_⟩
  · have hcard := Finset.card_eq_sum_card_fiberwise (f := assign) (s := U)
      (t := (Finset.univ : Finset (Fin n × Fin n))) (fun _ _ => Finset.mem_univ _)
    exact hcard.le
  · intro p
    dsimp only
    intro x hxW
    have hxU : x ∈ U := (Finset.mem_filter.mp hxW).1
    have hassign : assign x = p := (Finset.mem_filter.mp hxW).2
    have hux := hU x hxU
    let i : Fin n := hux.2.2.2.2.1.choose
    have hi_eq : r x = ‖x - a i‖ := hux.2.2.2.2.1.choose_spec
    let near : Finset (Fin n) := Finset.univ.filter (fun j => ‖a j - a i‖ ≤ r x)
    have hnear_ne : near.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
      simpa using hux.2.2.1.le⟩⟩
    let hmax_ex := Finset.exists_max_image near (fun j => ‖a j - a i‖) hnear_ne
    let j₀ : Fin n := hmax_ex.choose
    have hj₀_spec := hmax_ex.choose_spec
    have hj₀_mem : j₀ ∈ near := hj₀_spec.1
    have hj₀_max : ∀ j ∈ near, ‖a j - a i‖ ≤ ‖a j₀ - a i‖ := hj₀_spec.2
    have hj₀_le_r : ‖a j₀ - a i‖ ≤ r x := (Finset.mem_filter.mp hj₀_mem).2
    have hp_eq : (i, j₀) = p := by
      simpa [assign, hxU, i, near, hmax_ex, j₀] using hassign
    have hp1 : p.1 = i := (congrArg Prod.fst hp_eq).symm
    have hp2 : p.2 = j₀ := (congrArg Prod.snd hp_eq).symm
    rw [hp1, hp2]
    have hne_aj : ∀ j : Fin n, x ≠ a j := by
      intro j heq
      have h1 : ⟪x, x⟫ < 1 := hux.1
      have h2 : 1 < ⟪a j, a j⟫ := ha_gt j
      rw [heq] at h1
      linarith
    have hrx_pos : 0 < ‖x - a i‖ := by linarith [hux.2.2.1]
    have hmin : ∀ j : Fin n, ‖x - a i‖ ≤ ‖x - a j‖ := by
      intro j
      rw [← hi_eq]
      exact hux.2.2.2.1 j
    have hS_in : ∀ j ∈ Finset.univ.filter (fun j => ‖a j - a i‖ ≤ ‖a j₀ - a i‖),
        ‖a j - a i‖ ≤ ‖x - a i‖ := by
      intro j hj
      have hjle : ‖a j - a i‖ ≤ ‖a j₀ - a i‖ := (Finset.mem_filter.mp hj).2
      linarith
    have hS_out : ∀ j ∉ Finset.univ.filter (fun j => ‖a j - a i‖ ≤ ‖a j₀ - a i‖),
        ‖x - a i‖ < ‖a j - a i‖ := by
      intro j hj
      have hgt : ‖a j₀ - a i‖ < ‖a j - a i‖ := by
        by_contra hle
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hle⟩)
      by_contra hle_r
      have hj_near : j ∈ near := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith [not_lt.mp hle_r]⟩
      linarith [hj₀_max j hj_near]
    have hsymm : (hessMat q a x).transpose = hessMat q a x := hessMat_transpose q a x
    have htrace : (hessMat q a x).trace = 0 := hessMat_trace q a x hne_aj
    have hA_pos : 0 < ∑ j : Fin n, |q j| * ‖x - a j‖⁻¹ ^ 2 := hux.2.2.2.2.2.1
    have hr_pos : 0 < r x := hux.2.2.1
    have hκ_pos : 0 < κ x := by linarith [hux.2.2.2.2.2.2.1]
    have hρ_pos : 0 < r x / (320 * κ x) := hux.2.2.2.2.2.2.2.1
    have hdet : (hessMat q a x).det ≠ 0 := by
      refine hessMat_det_ne_zero q a x
        ((∑ j : Fin n, |q j| * ‖x - a j‖⁻¹ ^ 2) / (2 * κ x * r x))
        (2 * (r x / (320 * κ x)))
        (div_pos hA_pos (by positivity))
        (by linarith)
        hne_aj
        hux.2.1
        (fun y hy => (hux.2.2.2.2.2.2.2.2 y hy).2)
    refine ⟨hux.1, hux.2.1, hrx_pos, hmin, hS_in, hS_out, hsymm, htrace, hdet, ?_⟩
    intro v
    exact spectral_conditioning_symm_traceless (hessMat q a x) hsymm htrace v

import OMAStatements.S_mo_338369

/-!
# GUE, tau-function of Painlevé II, and an article of Forrester-Witte

This file proves the statement `OMA.S_mo_338369.main`. In outline:

* The substitution `y = t - x` turns the averages into Hankel determinants of the moments of
  `y^a exp(t y - y²/2)` on `[0, ∞)`. The ratio of the averages for `a + 1` and `a` is a product
  `q_0 ⋯ q_{n-1}` of ratios of squared norms of monic orthogonal polynomials, and its logarithmic
  derivative in `t` is a single quantity `e_n ≥ 0`.
* Integration by parts gives `e_n (e_n + q_n + q_{n-1} - t) = n` and
  `q_n (q_n + e_n + e_{n+1} - t) = n + a + 1`. It also gives `q_n + e_n ≥ t`. With the first relation
  this bounds `e_n` above, for `t > 0` and `t² ≥ 4 n`, by the smaller root of `x² - t x + n`. With a
  Cauchy-Schwarz inequality the first relation bounds `e_n` below for every `n`.
* At the edge `t = 2 √N + N^(-1/6) s` and for `n` at most of order `N^(2/3)`, the derivative of the
  logarithm in `s` is therefore `n / (2 N^(2/3))` with a vanishing error. The two relations together
  show that `q_n + e_n - t` is small, so that the ratio at `s = 0` is asymptotic to the product of
  `√N + √(N - j)` over `j < n`. This gives the limit `exp(c s / 2)`.
* Conversely, a limit that is not zero everywhere forces `n / N^(2/3)` to be bounded, because the
  lower bound for `e_n` holds for every `n`. The previous step, applied at `s` and `s + 1`, then
  shows that `n / N^(2/3)` converges.
-/

noncomputable section

namespace EdgeRatio

section
/-!
## Moments of the translated Gaussian

Moments of the translated Gaussian weight on the positive half-line.
The exponential majorant gives integrability and removes the boundary
term at infinity in the moment recurrence.
-/

open MeasureTheory Filter Set
open scoped Topology

/-- The moment `∫ y^j exp(t y - y²/2) dy` over `[0, ∞)`. -/
def moment (j : ℕ) (t : ℝ) : ℝ :=
  ∫ y in Ici (0 : ℝ), y ^ j * Real.exp (t*y - y^2/2)

theorem moment_bound (j : ℕ) (t y : ℝ) (hy : 0 ≤ y) :
    y ^ j * Real.exp (t*y - y^2/2) ≤
      (j.factorial * Real.exp ((t+2)^2/2)) * Real.exp (-y) := by
  have h := Real.pow_div_factorial_le_exp y hy j
  rw [div_le_iff₀ (by positivity)] at h
  calc
    _ ≤ (Real.exp y * j.factorial) * Real.exp (t*y - y^2/2) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = j.factorial * Real.exp (y + (t*y - y^2/2)) := by rw [Real.exp_add]; ring
    _ ≤ j.factorial * Real.exp ((t+2)^2/2 + -y) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      nlinarith [sq_nonneg (t + 2 - y)]
    _ = _ := by rw [Real.exp_add, mul_assoc]

theorem moment_integrable (j : ℕ) (t : ℝ) :
    IntegrableOn (fun y : ℝ => y ^ j * Real.exp (t*y - y^2/2)) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul
    ((j.factorial : ℝ) * Real.exp ((t+2)^2/2)))
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' : 0 ≤ y := le_of_lt hy
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact moment_bound j t y hy'

/-- Differentiating with respect to the translation raises the moment order.
On the neighborhood `x ≤ t + 1`, the derivative is dominated by the next
moment integrand with translation `t + 1`. -/
theorem moment_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (moment j) (moment (j+1) t) t := by
  let F := fun (i : ℕ) (x y : ℝ) => y ^ i * Real.exp (x*y - y^2/2)
  have hmeas (i : ℕ) (x : ℝ) : AEStronglyMeasurable (F i x) (volume.restrict (Ici 0)) :=
    (moment_integrable i x).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F j) (F' := F (j+1)) (bound := F (j+1) (t+1))
    (Iic_mem_nhds (show t < t + 1 by linarith)) (Eventually.of_forall (hmeas j))
    (moment_integrable j t) (hmeas _ _) ?_ (moment_integrable (j+1) (t+1)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    intro x hx
    have hy' : 0 ≤ y := hy
    have hx' : x ≤ t + 1 := hx
    unfold F
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right hx' hy') le_rfl))
      (by positivity)
  · refine ae_of_all _ (fun y x _ => ?_)
    unfold F
    have h := (((hasDerivAt_id' x).mul_const y).sub_const (y^2/2)).exp.const_mul (y^j)
    convert! h using 1
    ring

theorem moment_tail (j : ℕ) (t : ℝ) :
    Tendsto (fun y : ℝ => y^j * Real.exp (t*y - y^2/2)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
    ((j.factorial : ℝ) * Real.exp ((t+2)^2/2))
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop 0] with y hy
    exact moment_bound j t y hy

/-- Integrate the derivative of `y^(j+1) exp(t y − y²/2)`. The extra factor
of `y` kills the boundary term at zero even for the zeroth moment. -/
theorem moment_rec (j : ℕ) (t : ℝ) :
    moment (j+2) t = t * moment (j+1) t + (j+1 : ℝ) * moment j t := by
  let f := fun (i : ℕ) (y : ℝ) => y^i * Real.exp (t*y - y^2/2)
  let g := fun y => t * f (j+1) y + (j+1 : ℝ) * f j y - f (j+2) y
  have hd (y : ℝ) (_ : y ∈ Ici (0 : ℝ)) : HasDerivAt (f (j+1)) (g y) y := by
    have hy := hasDerivAt_id' y
    have he := ((hy.const_mul t).sub ((hy.fun_pow 2).div_const 2)).exp
    have hp := (hy.fun_pow (j+1)).fun_mul he
    unfold g f
    convert! hp using 1
    simp only [Pi.sub_apply, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.add_sub_cancel,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    ring
  have hi (i : ℕ) : Integrable (f i) (volume.restrict (Ici 0)) := moment_integrable i t
  have h₁ := (hi (j+1)).const_mul t
  have h₂ := (hi j).const_mul (j+1 : ℝ)
  have hg : IntegrableOn g (Ioi 0) := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi]
    exact (h₁.add h₂).sub (hi (j+2))
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' hd hg (moment_tail (j+1) t)
  rw [← integral_Ici_eq_integral_Ioi] at hh
  unfold g at hh
  have hsum : Integrable (fun y => t * f (j+1) y + (j+1 : ℝ) * f j y)
      (volume.restrict (Ici 0)) := h₁.add h₂
  rw [integral_sub hsum (hi (j+2)), integral_add h₁ h₂,
    integral_const_mul, integral_const_mul] at hh
  have hz : f (j+1) 0 = 0 := by simp [f]
  rw [hz, sub_zero] at hh
  exact (sub_eq_zero.mp hh).symm

end

section
/-!
## The averages as Hankel determinants
-/

open MeasureTheory ProbabilityTheory OMA.S_mo_338369 Matrix Equiv

/-- The Hankel matrix of the moments of `y^a exp(t y - y²/2)`. -/
def gram (n a : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => moment (a + i.val + j.val) t

theorem gram_det_pos (n a : ℕ) (t : ℝ) : 0 < (gram n a t).det := by
  apply Matrix.PosDef.det_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [gram, Matrix.conjTranspose, add_right_comm]
  intro v hv
  let p : Polynomial ℝ := ∑ i : Fin n, Polynomial.monomial i.val (v i)
  have hp : p ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    intro h
    apply hi
    have := congrArg (fun q => Polynomial.coeff q i.val) h
    simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this
  let f : ℝ → ℝ := fun y => (p.eval y) ^ 2 * (y ^ a * Real.exp (t*y - y^2/2))
  have hf : ∀ y, f y = ∑ i : Fin n, ∑ j : Fin n,
      v i * v j * (y ^ (a + i.val + j.val) * Real.exp (t*y - y^2/2)) := by
    intro y
    have hpe : p.eval y = ∑ i : Fin n, v i * y ^ i.val := by
      simp [p, Polynomial.eval_finsetSum]
    simp only [f]
    rw [hpe, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_add]
    ring
  have hint : IntegrableOn f (Set.Ici 0) := by
    rw [funext hf]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (moment_integrable _ t).const_mul _))
  have he : star v ⬝ᵥ (gram n a t *ᵥ v) = ∫ y in Set.Ici (0:ℝ), f y := by
    simp_rw [hf]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (moment_integrable _ t).const_mul _))]
    simp_rw [integral_finsetSum _ (fun j _ => (moment_integrable _ t).const_mul _),
      integral_const_mul]
    simp only [dotProduct, mulVec, gram, Matrix.of_apply, moment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, star_trivial]
    ring
  rw [he]
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have hsub : Set.Ioi (0:ℝ) \ (p.rootSet ℝ) ⊆ Function.support f ∩ Set.Ici 0 := by
      rintro y ⟨hy, hr⟩
      have hy' : (0:ℝ) < y := hy
      refine ⟨?_, hy'.le⟩
      have hpy : p.eval y ≠ 0 := by
        intro h
        apply hr
        rw [Polynomial.mem_rootSet]
        exact ⟨hp, by simpa using h⟩
      simp only [Function.mem_support, f]
      positivity
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [measure_sdiff_null ((p.rootSet_finite ℝ).measure_zero _)]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    have hy' : (0:ℝ) ≤ y := hy
    simp only [f, Pi.zero_apply]
    positivity

/-- The Gaussian constant split off by the reflection `y = t - x`. -/
def kap (t : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-t^2/2)

lemma kap_pos (t : ℝ) : 0 < kap t := by unfold kap; positivity

/-- One factor of the integrand, with its cutoff. -/
private def ker (j : ℕ) (t : ℝ) : ℝ → ℝ := fun x => (t - x) ^ j * if x ≤ t then 1 else 0

private lemma ker_pdf (j : ℕ) (t y : ℝ) :
    gaussianPDFReal 0 1 (t - y) * ker j t (t - y) =
      kap t * (Set.Ici 0).indicator (fun y => y ^ j * Real.exp (t*y - y^2/2)) y := by
  by_cases h : 0 ≤ y
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr h)]
    simp only [ker, gaussianPDFReal, kap, sub_sub_cancel, sub_le_self_iff, h, if_true,
      NNReal.coe_one, mul_one, sub_zero]
    rw [show -(t - y)^2 / 2 = -t^2/2 + (t*y - y^2/2) by ring, Real.exp_add]
    ring
  · rw [Set.indicator_of_notMem (by simpa using h)]
    simp [ker, h]

private lemma ker_integrable (j : ℕ) (t : ℝ) : Integrable (ker j t) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have h : Integrable (fun y => kap t *
      (Set.Ici 0).indicator (fun y => y ^ j * Real.exp (t*y - y^2/2)) y) :=
    ((moment_integrable j t).integrable_indicator measurableSet_Ici).const_mul _
  simp_rw [← ker_pdf] at h
  have h' := h.comp_sub_left t
  simpa only [sub_sub_cancel, smul_eq_mul, toReal_gaussianPDF] using h'

private lemma ker_integral (j : ℕ) (t : ℝ) :
    ∫ x, ker j t x ∂(gaussianReal 0 1) = kap t * moment j t := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_sub_left_eq_self _ volume t]
  simp_rw [smul_eq_mul, ker_pdf]
  rw [integral_const_mul, integral_indicator measurableSet_Ici]
  rfl

variable {n : ℕ}

private lemma vand_det (t : ℝ) (x : Fin n → ℝ) :
    OMA.S_mo_338369.vandermonde x = (Matrix.vandermonde fun i => t - x i).det := by
  rw [det_vandermonde]
  unfold OMA.S_mo_338369.vandermonde
  simp only [sub_sub_sub_cancel_left]

private lemma ker_mul (a b c : ℕ) (t x : ℝ) :
    (t - x) ^ b * (t - x) ^ c * ker a t x = ker (a+b+c) t x := by
  unfold ker
  rw [pow_add, pow_add]
  ring

private def term (a : ℕ) (t : ℝ) (σ τ : Perm (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ((Perm.sign σ : ℤ) : ℝ) *
    (((Perm.sign τ : ℤ) : ℝ) * ∏ i, ker (a + (τ i).val + (σ i).val) t (x i))

private lemma expand_weight (a : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    OMA.S_mo_338369.vandermonde x ^ 2 * (∏ i, ker a t (x i)) =
      ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), term a t σ τ x := by
  have hd : (Matrix.vandermonde fun i => t - x i).det =
      ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℝ) * ∏ i, (t - x i) ^ (σ i).val := by
    rw [← det_transpose, det_apply']
    simp only [transpose_apply, vandermonde_apply]
  rw [vand_det t, hd, sq, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hk : (∏ i, (t - x i) ^ (τ i).val) * (∏ i, (t - x i) ^ (σ i).val) *
      (∏ i, ker a t (x i)) = ∏ i, ker (a + (τ i).val + (σ i).val) t (x i) := by
    simp only [← Finset.prod_mul_distrib, ker_mul]
  rw [term, ← hk]
  ring

private lemma term_integral (a : ℕ) (t : ℝ) (σ τ : Perm (Fin n)) :
    (∫ x, term a t σ τ x ∂(Measure.pi fun _ => gaussianReal 0 1)) =
      ((Perm.sign σ : ℤ) : ℝ) *
        (((Perm.sign τ : ℤ) : ℝ) * (kap t ^ n * ∏ i, gram n a t (τ i) (σ i))) := by
  unfold term
  rw [integral_const_mul, integral_const_mul, integral_fintype_prod_eq_prod
    (E := fun _ : Fin n => ℝ) (fun i => ker (a + (τ i).val + (σ i).val) t)]
  simp only [ker_integral, gram, of_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private lemma term_integrable (a : ℕ) (t : ℝ) (σ τ : Perm (Fin n)) :
    Integrable (term a t σ τ) (Measure.pi fun _ => gaussianReal 0 1) := by
  unfold term
  apply Integrable.const_mul
  apply Integrable.const_mul
  exact Integrable.fintype_prod (f := fun i => ker (a + (τ i).val + (σ i).val) t)
    (fun _ => ker_integrable _ t)

private lemma integral_row (a : ℕ) (t : ℝ) (σ : Perm (Fin n)) :
    (∑ τ : Perm (Fin n), ∫ x, term a t σ τ x ∂(Measure.pi fun _ => gaussianReal 0 1)) =
      kap t ^ n * (gram n a t).det := by
  have hsgn : ((Perm.sign σ : ℤ) : ℝ) * ((Perm.sign σ : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [← one_mul (gram n a t).det, ← hsgn, mul_assoc, ← det_permute' σ, det_apply']
  simp only [term_integral, Finset.mul_sum, submatrix_apply, id_eq]
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

/-- Andréief's integration identity for the average in the question. -/
private theorem integral_det (n a : ℕ) (t : ℝ) :
    (∫ x : Fin n → ℝ, OMA.S_mo_338369.vandermonde x ^ 2 *
      ∏ k, ((t - x k) ^ a * if x k ≤ t then 1 else 0) ∂(gauss n)) =
      n.factorial * (kap t ^ n * (gram n a t).det) := by
  have h : ∀ x : Fin n → ℝ, OMA.S_mo_338369.vandermonde x ^ 2 *
      ∏ k, ((t - x k) ^ a * if x k ≤ t then 1 else 0) =
      ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), term a t σ τ x := expand_weight a t
  simp_rw [h, gauss]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _
    (fun τ _ => term_integrable a t σ τ))]
  simp_rw [integral_finsetSum _ (fun τ _ => term_integrable a t _ τ), integral_row]
  simp [Fintype.card_perm]

private lemma integral_pos_cut (n a : ℕ) (t : ℝ) :
    0 < ∫ x : Fin n → ℝ, OMA.S_mo_338369.vandermonde x ^ 2 *
      ∏ k, ((t - x k) ^ a * if x k ≤ t then 1 else 0) ∂(gauss n) := by
  rw [integral_det]
  have := gram_det_pos n a t
  have := kap_pos t
  positivity

private lemma pow_integrable (j : ℕ) :
    Integrable (fun x : ℝ => x ^ j) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (j : NNReal)).integrable_norm_pow'
  refine (h.congr' ?_ ?_)
  · fun_prop
  · exact ae_of_all _ fun x => by simp

private lemma vand_integrable (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => OMA.S_mo_338369.vandermonde x ^ 2) (gauss n) := by
  have hd (x : Fin n → ℝ) : OMA.S_mo_338369.vandermonde x =
      ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℝ) * ∏ i, (0 - x i) ^ (σ i).val := by
    rw [vand_det 0, ← det_transpose, det_apply']
    simp only [transpose_apply, vandermonde_apply]
  have he (x : Fin n → ℝ) : OMA.S_mo_338369.vandermonde x ^ 2 =
      ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℝ) *
        (((Perm.sign τ : ℤ) : ℝ) * ∏ i, (0 - x i) ^ ((σ i).val + (τ i).val)) := by
    rw [hd, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [pow_add, Finset.prod_mul_distrib]
    ring
  simp_rw [he]
  refine integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => ?_
  apply Integrable.const_mul
  apply Integrable.const_mul
  refine Integrable.fintype_prod (f := fun i (x : ℝ) => (0 - x) ^ ((σ i).val + (τ i).val))
    (fun i => ?_)
  have h := (pow_integrable ((σ i).val + (τ i).val)).const_mul
    ((-1 : ℝ) ^ ((σ i).val + (τ i).val))
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [← mul_pow]
  ring

theorem Z_pos (n : ℕ) : 0 < Z n := by
  unfold Z
  have h : (∫ x : Fin n → ℝ, OMA.S_mo_338369.vandermonde x ^ 2 *
      ∏ k, ((0 - x k) ^ 0 * if x k ≤ 0 then 1 else 0) ∂(gauss n)) ≤
      ∫ x : Fin n → ℝ, OMA.S_mo_338369.vandermonde x ^ 2 ∂(gauss n) := by
    apply integral_mono_of_nonneg _ (vand_integrable n) _
    · refine ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun k _ => ?_)
      split <;> simp
    · refine ae_of_all _ fun x => mul_le_of_le_one_right (sq_nonneg _) ?_
      refine Finset.prod_le_one (fun k _ => ?_) (fun k _ => ?_) <;> split <;> simp
  have := (integral_pos_cut n 0 0).trans_le h
  positivity

theorem E_pos (n a : ℕ) (t : ℝ) : 0 < E n a t := by
  unfold E
  have := Z_pos n
  have := integral_pos_cut n a t
  positivity

/-- The normalising constants cancel in the ratio. -/
theorem ratio_det (n a : ℕ) (t : ℝ) :
    E n (a+1) t / E n a t = (gram n (a+1) t).det / (gram n a t).det := by
  unfold E
  rw [integral_det, integral_det]
  have := (Z_pos n).ne'
  have := (gram_det_pos n a t).ne'
  have := (kap_pos t).ne'
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end

section
/-!
## Derivative of a Hankel determinant

Each differentiated column coincides with its successor. Consequently
only the last column contributes to the derivative.
-/

open Matrix Equiv

/-- Differentiate a determinant by replacing one column at a time. -/
theorem det_deriv_columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t) :
    HasDerivAt (fun s => (A s).det)
      (∑ k, ((A t).updateCol k fun i => B i k).det) t := by
  simp_rw [det_apply']
  rw [Finset.sum_comm]
  apply HasDerivAt.fun_sum
  intro σ _
  rw [← Finset.mul_sum]
  apply HasDerivAt.const_mul
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun j s => A s (σ j) j) (f' := fun j => B (σ j) j) (fun j _ => h (σ j) j)
  convert! hp using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), smul_eq_mul, updateCol_apply, if_pos rfl]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [updateCol_apply, if_neg (Finset.ne_of_mem_erase hj)]

theorem gram_deriv (n a : ℕ) (t : ℝ) :
    HasDerivAt (fun s => (gram (n+1) a s).det)
      (Matrix.of fun i j : Fin (n+1) =>
        moment (a+i.val+(if j.val = n then n+1 else j.val)) t).det t := by
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of fun i j => moment (a+i.val+j.val+1) t
  have h := det_deriv_columns (gram (n+1) a) B t
    (fun i j => moment_deriv (a+i.val+j.val) t)
  have hz (k : Fin (n+1)) (_ : k ∈ Finset.univ) (hk : k ≠ Fin.last n) :
      ((gram (n+1) a t).updateCol k fun i => B i k).det = 0 := by
    have hkn : k.val ≠ n := fun h => hk (Fin.ext h)
    let j : Fin (n+1) := ⟨k.val+1, by omega⟩
    have hkj : k ≠ j := fun e => Nat.ne_of_lt (Nat.lt_succ_self k.val) (congrArg Fin.val e)
    apply det_zero_of_column_eq hkj
    intro i
    simp [hkj.symm, gram, B, j, Nat.add_assoc]
  rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _) hz] at h
  convert! h using 1
  congr 1
  ext i j
  by_cases hj : j = Fin.last n
  · subst j
    simp [B, Nat.add_assoc]
  · have hjn : j.val ≠ n := fun h => hj (Fin.ext h)
    simp [gram, hj, hjn]

end

section
/-!
## Positive pivots for the translated Gaussian moments

At stage `n`, `P n a j t` pairs the monic polynomial of degree `n` with
the monomial of degree `j` in the weight of order `a`. We implement the
elimination directly on rows. The leading principal minors are positive,
so the pivots in this recursion are always positive.
-/

open Matrix

/-- `P n a j t` is the integral of `p_n(y) y^j` against the weight of order `a`. In particular
`P n a n t` is the squared norm of `p_n`. -/
def P : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, a, j, t => moment (a+j) t
  | n+1, a, j, t => P n (a+1) j t - P n (a+1) n t / P n a n t * P n a j t

/-- Replacing the last row by the eliminated row starting at `i` does not
change the determinant if the leading term has index `n`. If all terms
are earlier rows, the determinant vanishes by alternation. -/
lemma det_replace (n a : ℕ) (t : ℝ) (f : Fin (n+1) → ℕ)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hA : ∀ i k, A i k = moment (a+i.val+f k) t)
    (m i : ℕ) (h : i + m ≤ n) :
    (A.updateRow (Fin.last n) (fun k => P m (a+i) (f k) t)).det =
      if i + m = n then A.det else 0 := by
  induction m generalizing i with
  | zero =>
    simp only [Nat.add_zero] at h ⊢
    let r : Fin (n+1) := ⟨i, by omega⟩
    have he : (fun k => P 0 (a+i) (f k) t) = A r := by
      ext k
      rw [P, hA]
    rw [he]
    split
    · rename_i hi
      have hr : r = Fin.last n := Fin.ext hi
      rw [hr, updateRow_eq_self]
    · rename_i hi
      exact det_updateRow_eq_zero (fun hh => hi (congrArg Fin.val hh))
  | succ m ih =>
    have he :
        (fun k => P (m+1) (a+i) (f k) t) =
        (fun k => P m (a+(i+1)) (f k) t) +
          (-(P m (a+i+1) m t / P m (a+i) m t)) • (fun k => P m (a+i) (f k) t) := by
      ext k
      rw [P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg,
        Nat.add_assoc a i 1]
    rw [he, det_updateRow_add, det_updateRow_smul, ih (i+1) (by omega), ih i (by omega),
      if_neg (show i+m ≠ n by omega), mul_zero, add_zero, show i+1+m = i+m.succ by omega]

theorem P_det_of_zero (n a j : ℕ) (t : ℝ) (hz : ∀ k < n, P n a k t = 0) :
    (Matrix.of fun i k : Fin (n+1) =>
      moment (a+i.val+(if k.val = n then j else k.val)) t).det =
      (gram n a t).det * P n a j t := by
  let f (k : Fin (n+1)) := if k.val = n then j else k.val
  let A := Matrix.of fun i k : Fin (n+1) => moment (a+i.val+f k) t
  have he := det_replace n a t f A (fun _ _ => rfl) n 0 (by omega)
  simp only [Nat.zero_add, Nat.add_zero, if_true] at he
  change A.det = _
  rw [← he, det_succ_row _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · rw [updateRow_self, submatrix_updateRow_succAbove, Fin.succAbove_last]
    have hminor : A.submatrix Fin.castSucc Fin.castSucc = gram n a t := by
      ext i k
      simp [A, f, gram, k.isLt.ne]
    rw [hminor, Fin.val_last, ← two_mul, pow_mul, neg_sq]
    simp [f, mul_comm]
  · intro k _ hk
    have hk' : k.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt)
      (fun h => hk (Fin.ext h))
    rw [updateRow_self, show f k = k.val by simp [f, hk'.ne], hz k.val hk', mul_zero, zero_mul]
  · simp

theorem gram_succ_of_zero (n a : ℕ) (t : ℝ) (hz : ∀ k < n, P n a k t = 0) :
    (gram (n+1) a t).det = (gram n a t).det * P n a n t := by
  have he := P_det_of_zero n a n t hz
  have hh : (Matrix.of fun i k : Fin (n+1) =>
      moment (a+i.val+(if k.val = n then n else k.val)) t) = gram (n+1) a t := by
    ext i k
    by_cases hk : k.val = n <;> simp [gram, hk]
  rw [hh] at he
  exact he

theorem P_pos_of_zero (n a : ℕ) (t : ℝ) (hz : ∀ k < n, P n a k t = 0) :
    0 < P n a n t := by
  have he := gram_succ_of_zero n a t hz
  have hp := gram_det_pos (n+1) a t
  rw [he] at hp
  exact pos_of_mul_pos_right hp (gram_det_pos n a t).le

theorem P_zero (n a j : ℕ) (t : ℝ) (hj : j < n) : P n a j t = 0 := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    rw [P]
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | h
    · rw [div_mul_cancel₀ _ (P_pos_of_zero _ _ _ (ih a)).ne', sub_self]
    · rw [ih (a+1) _ h, ih a _ h, mul_zero, sub_zero]

theorem P_pos (n a : ℕ) (t : ℝ) : 0 < P n a n t :=
  P_pos_of_zero n a t (fun k => P_zero n a k t)

theorem P_det (n a j : ℕ) (t : ℝ) :
    (Matrix.of fun i k : Fin (n+1) =>
      moment (a+i.val+(if k.val = n then j else k.val)) t).det =
      (gram n a t).det * P n a j t :=
  P_det_of_zero n a j t (fun k => P_zero n a k t)

theorem gram_succ (n a : ℕ) (t : ℝ) :
    (gram (n+1) a t).det = (gram n a t).det * P n a n t :=
  gram_succ_of_zero n a t (fun k => P_zero n a k t)

end

section
/-!
## Pairing monic polynomials against sequences

If the input sequence is a list of moments, T pairs the corresponding
monomials with the coefficients of the monic orthogonal polynomial.
This lets us use the moment recurrence without differentiating polynomials.
-/

/-- `T n a t f` is the sum of `c_i f(i)`, where `c_i` is the coefficient of `y^i` in `p_n`. -/
def T : ℕ → ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, _, _, f => f 0
  | n+1, a, t, f => T n (a+1) t (fun i => f (i+1)) -
      P n (a+1) n t / P n a n t * T n a t f

/-- The integral of `p_n(y)² y^k` against the weight of order `a`. -/
def B (n a k : ℕ) (t : ℝ) : ℝ := T n a t (fun i => P n a (i+k) t)

theorem T_top (n a : ℕ) (t : ℝ) (f : ℕ → ℝ) (hf : ∀ i < n, f i = 0) :
    T n a t f = f n := by
  induction n generalizing a f with
  | zero => rfl
  | succ n ih =>
    rw [T, ih _ _ (fun i hi => hf (i+1) (by omega)), ih _ _ (fun i hi => hf i (by omega)),
      hf n (by omega), mul_zero, sub_zero]

theorem T_moment (n a j : ℕ) (t : ℝ) :
    T n a t (fun i => moment (a+i+j) t) = P n a j t := by
  induction n generalizing a with
  | zero => simp [T, P]
  | succ n ih =>
    rw [T, P, ih]
    simp_rw [show ∀ i : ℕ, a+(i+1)+j = a+1+i+j by intros; omega, ih]

theorem B_zero (n a : ℕ) (t : ℝ) : B n a 0 t = P n a n t := by
  exact T_top n a t _ (fun i hi => P_zero n a i t hi)

theorem T_linear (n a : ℕ) (t u v : ℝ) (f g : ℕ → ℝ) :
    T n a t (fun i => u * f i + v * g i) = u * T n a t f + v * T n a t g := by
  induction n generalizing a f g with
  | zero => rfl
  | succ n ih =>
    rw [T, ih (a+1) (fun i => f (i+1)) (fun i => g (i+1)), ih, T, T]
    ring

end

section
/-!
## Two moment identities from integration by parts

Apply the moment recurrence with two independent polynomial indices.
In the first identity both monic polynomials have degree n. In the second
they have degrees n+1 and n, and the second uses the weight raised by one.
-/

lemma T_mul (n a : ℕ) (t c : ℝ) (f : ℕ → ℝ) :
    T n a t (fun i => c * f i) = c * T n a t f := by
  simpa using T_linear n a t c 0 f f

lemma T_add (n a : ℕ) (t : ℝ) (f g : ℕ → ℝ) :
    T n a t (fun i => f i + g i) = T n a t f + T n a t g := by
  simpa using T_linear n a t 1 1 f g

lemma T_submul (n a : ℕ) (t c : ℝ) (f g : ℕ → ℝ) :
    T n a t (fun i => f i - c * g i) = T n a t f - c * T n a t g := by
  simpa [sub_eq_add_neg] using T_linear n a t 1 (-c) f g

lemma T_swap (n a m b : ℕ) (t : ℝ) (f : ℕ → ℕ → ℝ) :
    T n a t (fun i => T m b t (fun j => f i j)) =
      T m b t (fun j => T n a t (fun i => f i j)) := by
  induction n generalizing a f with
  | zero => rfl
  | succ n ih =>
    simp only [T]
    rw [ih (a+1) (fun i j => f (i+1) j), ih,
      T_submul m b t _ (fun j => T n (a+1) t (fun i => f (i+1) j))
        (fun j => T n a t (fun i => f i j))]

/-- The integral of `y p_n'(y) y^j` against the weight of order `a`. -/
def U (n a j : ℕ) (t : ℝ) :=
  T n a t (fun i => (i:ℝ) * moment (a+i+j) t)

lemma P_rec (n a j : ℕ) (t : ℝ) :
    P n a (j+2) t =
      t * P n a (j+1) t + ((a:ℝ)+j+1) * P n a j t + U n a j t := by
  simp only [← T_moment, U]
  rw [← T_linear, ← T_add]
  congr 1
  funext i
  rw [← Nat.add_assoc, moment_rec, ← Nat.add_assoc]
  push_cast
  ring

lemma U_swap (m b n a : ℕ) (t : ℝ) :
    T m b t (fun j => U n a j t) =
      T n a t (fun i => (i:ℝ) * T m b t (fun j => moment (a+i+j) t)) := by
  unfold U
  rw [T_swap m b n a t (fun j i => (i:ℝ) * moment (a+i+j) t)]
  simp_rw [T_mul]

lemma U_self (n a : ℕ) (t : ℝ) :
    T n a t (fun j => U n a j t) = n * P n a n t := by
  have aux (i : ℕ) : T n a t (fun j => moment (a+i+j) t) = P n a i t := by
    simp_rw [show ∀ j : ℕ, a+i+j = a+j+i by intros; omega, T_moment]
  rw [U_swap]
  simp_rw [aux]
  apply T_top
  intro i hi
  rw [P_zero n a i t hi, mul_zero]

lemma U_prev (n a : ℕ) (t : ℝ) :
    T n (a+1) t (fun j => U (n+1) a j t) = ((n:ℝ)+1) * P n (a+1) n t := by
  rw [U_swap, T_top]
  · simp_rw [show ∀ j : ℕ, a+(n+1)+j = a+1+j+n by intros; omega, T_moment, Nat.cast_succ]
  intro i hi
  cases i with
  | zero => simp
  | succ k =>
    simp_rw [show ∀ j : ℕ, a+(k+1)+j = a+1+j+k by intros; omega, T_moment,
      P_zero n (a+1) k t (by omega), mul_zero]

/-- Integration by parts against the square of a monic polynomial. -/
lemma norm_rec (n a : ℕ) (t : ℝ) :
    B n a 2 t = t * B n a 1 t + (2*(n:ℝ)+a+1) * P n a n t := by
  have h : T n a t (fun i => ((a:ℝ)+i+1) * P n a i t) =
      ((a:ℝ)+n+1) * P n a n t := by
    apply T_top
    intro i hi
    rw [P_zero n a i t hi, mul_zero]
  unfold B
  simp_rw [P_rec n a _ t]
  rw [T_add, T_add, T_mul, h, U_self]
  ring

/-- Integration by parts against consecutive monic polynomials with
weights differing by one power of the integration variable. -/
lemma mixed_rec (n a : ℕ) (t : ℝ) :
    ((n:ℝ)+1)*P n (a+1) n t = B (n+1) a 1 t +
      (P n (a+1) n t / P n a n t - t) * P (n+1) a (n+1) t := by
  have h : T n (a+1) t (fun i => ((a:ℝ)+i+1) * P (n+1) a i t) = 0 := by
    rw [T_top]
    · rw [P_zero (n+1) a n t (by omega), mul_zero]
    intro i hi
    rw [P_zero (n+1) a i t (by omega), mul_zero]
  have h1 : T n (a+1) t (fun i => P (n+1) a (i+1) t) = P (n+1) a (n+1) t := by
    apply T_top
    intro i hi
    exact P_zero (n+1) a (i+1) t (by omega)
  have h2 : T n a t (fun i => P (n+1) a (i+1) t) = P (n+1) a (n+1) t := by
    apply T_top
    intro i hi
    exact P_zero (n+1) a (i+1) t (by omega)
  unfold B
  rw [T, h2]
  simp_rw [P_rec (n+1) a _ t]
  rw [T_add, T_add, T_mul, h, h1, U_prev]
  ring

end

section
/-!
## A Cauchy-Schwarz inequality for the squared norms

We realize the elimination rows as polynomials evaluated on the half-line.
Integrating a weighted square gives `(B n a 1)^2 ≤ P n a n * B n a 2`.
-/

open MeasureTheory Set

/-- The monic orthogonal polynomial `p_n` for the weight of order `a`, evaluated at `y`. -/
def poly : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | n+1, a, t, y => y * poly n (a+1) t y - P n (a+1) n t / P n a n t * poly n a t y

/-- The weight `y^j exp(t y - y²/2)`. -/
def w (j : ℕ) (t y : ℝ) := y^j * Real.exp (t*y - y^2/2)

lemma w_succ (j : ℕ) (t y : ℝ) : w (j+1) t y = y * w j t y := by
  unfold w
  rw [pow_succ]
  ring

/-- `f` is integrable on `[0, ∞)` with integral `I`. -/
def HasInt (f : ℝ → ℝ) (I : ℝ) : Prop :=
  IntegrableOn f (Ici 0) ∧ (∫ y in Ici (0:ℝ), f y) = I

lemma int_step {f g h : ℝ → ℝ} {I J c : ℝ}
    (hg : HasInt g I) (hh : HasInt h J)
    (he : ∀ y, f y = g y - c * h y) : HasInt f (I - c * J) := by
  rw [funext he]
  refine ⟨hg.1.sub (hh.1.const_mul c), ?_⟩
  rw [integral_sub hg.1 (hh.1.const_mul c), integral_const_mul, hg.2, hh.2]

lemma int_single (n a j : ℕ) (t : ℝ) :
    HasInt (fun y => poly n a t y * w (a+j) t y) (P n a j t) := by
  induction n generalizing a with
  | zero =>
    simp only [poly, one_mul, P]
    exact ⟨moment_integrable _ _, rfl⟩
  | succ n ih =>
    rw [P]
    refine int_step (ih (a+1)) (ih a) ?_
    intro y
    rw [poly, show a+1+j = a+j+1 by omega, w_succ]
    ring

lemma int_pair (n a m b k : ℕ) (t : ℝ) :
    HasInt (fun y => poly m b t y * (poly n a t y * w (a+k) t y))
      (T m b t (fun i => P n a (i+k) t)) := by
  induction m generalizing b k with
  | zero =>
    simp only [poly, one_mul, T, Nat.zero_add]
    exact int_single n a k t
  | succ m ih =>
    rw [T]
    simp only [show ∀ i : ℕ, i+1+k = i+(k+1) by intro i; omega]
    refine int_step (ih (b+1) (k+1)) (ih b k) ?_
    intro y
    rw [poly, ← Nat.add_assoc, w_succ]
    ring

lemma pos_three {f g h : ℝ → ℝ} {I J K : ℝ} (c d e : ℝ)
    (hf : HasInt f I) (hg : HasInt g J) (hh : HasInt h K)
    (he : ∀ y, 0 ≤ y → 0 ≤ c * f y - d * g y + e * h y) :
    0 ≤ c * I - d * J + e * K := by
  have hi : Integrable (fun y => c * f y - d * g y) (volume.restrict (Ici 0)) :=
    (hf.1.const_mul c).sub (hg.1.const_mul d)
  have hp : 0 ≤ ∫ y in Ici (0:ℝ), c * f y - d * g y + e * h y :=
    setIntegral_nonneg measurableSet_Ici (fun y hy => he y hy)
  rw [integral_add hi (hh.1.const_mul e), integral_sub (hf.1.const_mul c) (hg.1.const_mul d),
    integral_const_mul, integral_const_mul, integral_const_mul, hf.2, hg.2, hh.2] at hp
  exact hp

lemma int_pivot (n a : ℕ) (t : ℝ) :
    HasInt (fun y => poly n a t y * (poly n a t y * w a t y)) (P n a n t) := by
  have h := int_pair n a n a 0 t
  simp only [Nat.add_zero] at h
  rw [T_top _ _ _ _ (fun i hi => P_zero n a i t hi)] at h
  exact h

lemma int_B (n a k : ℕ) (t : ℝ) :
    HasInt (fun y => poly n a t y * (poly n a t y * w (a+k) t y)) (B n a k t) :=
  int_pair n a n a k t

lemma w_nn (a : ℕ) (t y : ℝ) (hy : 0 ≤ y) : 0 ≤ w a t y := by
  unfold w
  positivity

/-- Integrate the square of the centered coordinate times the polynomial. -/
theorem variance (n a : ℕ) (t : ℝ) :
    (B n a 1 t)^2 ≤ P n a n t * B n a 2 t := by
  have h := pos_three ((P n a n t)^2) (2 * P n a n t * B n a 1 t) ((B n a 1 t)^2)
    (int_B n a 2 t) (int_B n a 1 t) (int_pivot n a t) (by
      intro y hy
      rw [show a+2 = a+1+1 by rfl, w_succ (a+1), w_succ a]
      convert! mul_nonneg (sq_nonneg ((P n a n t * y - B n a 1 t) * poly n a t y))
        (w_nn a t y hy) using 1
      ring)
  apply le_of_mul_le_mul_left _ (P_pos n a t)
  linarith

end

section
/-!
## The discrete Painlevé IV relations

Let `p_n` be the monic orthogonal polynomials for `w_a(y) = y^a exp(t y - y²/2)` on `[0, ∞)` and
`h_n^(a)` their squared norms, which is `P n a n t` in the code. Write `q n = h_n^(a+1) / h_n^(a)`
(`qu n a t` in the code), and `e n` (`el n a t`) for the difference of the subleading coefficients
of the polynomials of degree `n` for the weights of order `a` and `a + 1`. Then `q n + e n` is the
diagonal recurrence coefficient. Integration by parts gives two relations between
the `q` and `e`, and the bound `t ≤ q n + e n`.
-/

open MeasureTheory Filter Set
open scoped Topology

/-- Minus the subleading coefficient of the monic orthogonal polynomial. -/
def sl : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, a, t => sl n (a+1) t + P n (a+1) n t / P n a n t

/-- The ratio of the squared norms of `p_n` for the weights of order `a + 1` and `a`. -/
def qu (n a : ℕ) (t : ℝ) : ℝ := P n (a+1) n t / P n a n t

/-- The difference of the subleading coefficients of `p_n` for the weights of order `a` and `a + 1`. -/
def el (n a : ℕ) (t : ℝ) : ℝ := sl n (a+1) t - sl n a t

lemma qu_pos (n a : ℕ) (t : ℝ) : 0 < qu n a t := div_pos (P_pos _ _ _) (P_pos _ _ _)

lemma qu_mul (n a : ℕ) (t : ℝ) : P n (a+1) n t = qu n a t * P n a n t :=
  (div_mul_cancel₀ _ (P_pos n a t).ne').symm

lemma el_zero (a : ℕ) (t : ℝ) : el 0 a t = 0 := by simp [el, sl]

theorem T_top2 (n a : ℕ) (t : ℝ) (f : ℕ → ℝ) (hf : ∀ i, i + 1 < n → f i = 0) :
    T n a t f = f n - sl n a t * f (n-1) := by
  induction n generalizing a f with
  | zero => simp [T, sl]
  | succ n ih =>
    rw [T, ih (a+1) (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega)),
      T_top n a t f (fun i hi => hf i (by omega)), sl, Nat.add_sub_cancel]
    rcases n with _ | n
    · simp [sl]
    · simp only [Nat.add_sub_cancel]
      ring

/-- The pairing of `p_n` with `y^(n+1)`, from orthogonality of `p_(n+1)`. -/
lemma P_next (n a : ℕ) (t : ℝ) : P n a (n+1) t = sl (n+1) a t * P n a n t := by
  have h := T_swap n a (n+1) a t (fun j i => moment (a+i+j) t)
  simp_rw [T_moment] at h
  rw [T_top n a t _ (fun i hi => P_zero (n+1) a i t (by omega)),
    P_zero (n+1) a n t (by omega)] at h
  have aux (j : ℕ) : T n a t (fun i => moment (a+j+i) t) = P n a j t := by
    simp_rw [show ∀ i : ℕ, a+j+i = a+i+j by intros; omega, T_moment]
  simp_rw [aux] at h
  rw [T_top2 (n+1) a t _ (fun i hi => P_zero n a i t (by omega)), Nat.add_sub_cancel] at h
  linarith

lemma P_succ (n a : ℕ) (t : ℝ) :
    P (n+1) a (n+1) t = el (n+1) a t * P n (a+1) n t := by
  rw [P, P_next n (a+1) t, P_next n a t, el]
  have := (P_pos n a t).ne'
  field_simp

lemma el_pos (n a : ℕ) (t : ℝ) : 0 < el (n+1) a t := by
  have h := P_pos (n+1) a t
  rw [P_succ] at h
  exact pos_of_mul_pos_left h (P_pos n (a+1) t).le

lemma el_nn (n a : ℕ) (t : ℝ) : 0 ≤ el n a t := by
  rcases n with _ | n
  · rw [el_zero]
  · exact (el_pos n a t).le

lemma sl_succ (n a : ℕ) (t : ℝ) : sl (n+1) a t = sl n a t + (qu n a t + el n a t) := by
  rw [sl, qu, el]
  ring

lemma B_one (n a : ℕ) (t : ℝ) : B n a 1 t = (qu n a t + el n a t) * P n a n t := by
  unfold B
  rw [T_top2 n a t _ (fun i hi => P_zero n a (i+1) t hi), P_next, sl_succ]
  rcases n with _ | n
  · simp [sl]
  · simp only [Nat.add_sub_cancel]
    ring

/-- First relation: integrate by parts against `p_(n+1)` and `p_n` for the next weight. -/
theorem rel_one (n a : ℕ) (t : ℝ) :
    el (n+1) a t * (qu (n+1) a t + el (n+1) a t + qu n a t - t) = n + 1 := by
  have h := mixed_rec n a t
  rw [B_one, P_succ, ← qu] at h
  have hp := P_pos n (a+1) t
  apply mul_right_cancel₀ hp.ne'
  linarith

/-- Second relation: integrate by parts against the two polynomials of degree `n`. -/
theorem rel_two (n a : ℕ) (t : ℝ) :
    qu n a t * (qu n a t + el n a t + el (n+1) a t - t) = n + a + 1 := by
  have h₁ : T n (a+1) t (fun i => P n a (i+2) t) =
      (sl (n+1) (a+1) t - sl n a t) * P n (a+1) n t := by
    have hs := T_swap n (a+1) n a t (fun i k => moment (a+k+(i+2)) t)
    simp_rw [T_moment] at hs
    rw [hs]
    simp_rw [show ∀ i k : ℕ, a+k+(i+2) = a+1+i+(k+1) by intros; omega, T_moment]
    rw [T_top2 n a t _ (fun i hi => P_zero n (a+1) (i+1) t hi), P_next]
    rcases n with _ | n
    · simp [sl]
    · simp only [Nat.add_sub_cancel]
      ring
  have h₂ : T n (a+1) t (fun i => P n a (i+1) t) = P n (a+1) n t := by
    rw [T_top2 n (a+1) t _ (fun i hi => P_zero n a (i+1) t hi), P_next, sl, ← qu, qu_mul]
    rcases n with _ | n
    · simp [sl]
    · simp only [Nat.add_sub_cancel]
      ring
  have h₃ : T n (a+1) t (fun i => ((a:ℝ)+i+1) * P n a i t) = ((a:ℝ)+n+1) * P n a n t := by
    apply T_top
    intro i hi
    rw [P_zero n a i t hi, mul_zero]
  have h₄ : T n (a+1) t (fun j => U n a j t) = 0 := by
    rw [U_swap]
    have aux : ∀ i ≤ n, (i:ℝ) * T n (a+1) t (fun j => moment (a+i+j) t) = 0 := by
      intro i hi
      rcases i with _ | i
      · simp
      · simp_rw [show ∀ j : ℕ, a+(i+1)+j = a+1+j+i by intros; omega, T_moment]
        rw [P_zero n (a+1) i t (by omega), mul_zero]
    rw [T_top _ _ _ _ (fun i hi => aux i hi.le)]
    exact aux n le_rfl
  have h := h₁
  simp_rw [P_rec n a _ t] at h
  rw [T_add, T_add, T_mul, h₂, h₃, h₄] at h
  have he : sl (n+1) (a+1) t - sl n a t = qu n a t + el n a t + el (n+1) a t := by
    rw [el, el, sl_succ n a]
    unfold el
    ring
  rw [he, qu_mul] at h
  apply mul_right_cancel₀ (P_pos n a t).ne'
  linarith

/-- A crude upper bound for the diagonal coefficient. -/
theorem alpha_sq (n a : ℕ) (t : ℝ) :
    (qu n a t + el n a t)^2 ≤ t * (qu n a t + el n a t) + (2*n + a + 1) := by
  have h := variance n a t
  rw [norm_rec, B_one] at h
  have hp := P_pos n a t
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  linarith

/-! ### The diagonal coefficient is at least `t` -/

/-- The zeroth moment recurrence, with its boundary term. -/
theorem moment_one (t : ℝ) : moment 1 t = t * moment 0 t + 1 := by
  let f := fun (i : ℕ) (y : ℝ) => y^i * Real.exp (t*y - y^2/2)
  have hd (y : ℝ) (_ : y ∈ Ici (0 : ℝ)) :
      HasDerivAt (f 0) (t * f 0 y - f 1 y) y := by
    have hy := hasDerivAt_id' y
    have he := ((hy.const_mul t).sub ((hy.fun_pow 2).div_const 2)).exp
    have : f 0 = fun y => Real.exp (t*y - y^2/2) := by ext; simp [f]
    rw [this]
    convert! he using 1
    simp [f]
    ring
  have hi (i : ℕ) : Integrable (f i) (volume.restrict (Ici 0)) := moment_integrable i t
  have hg : IntegrableOn (fun y => t * f 0 y - f 1 y) (Ioi 0) := by
    rw [← integrableOn_Ici_iff_integrableOn_Ioi]
    exact ((hi 0).const_mul t).sub (hi 1)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' hd hg (moment_tail 0 t)
  rw [← integral_Ici_eq_integral_Ioi, integral_sub ((hi 0).const_mul t) (hi 1),
    integral_const_mul] at hh
  have h0 : f 0 0 = 1 := by simp [f]
  rw [h0] at hh
  change t * moment 0 t - moment 1 t = 0 - 1 at hh
  linarith

/-- The boundary term of the moment recurrence: `1` for `j = 0` and `0` otherwise. -/
def del (j : ℕ) : ℝ := if j = 0 then 1 else 0

lemma moment_step (j : ℕ) (t : ℝ) :
    moment (j+1) t - t * moment j t = j * moment (j-1) t + del j := by
  rcases j with _ | j
  · rw [moment_one]; simp [del]
  · rw [moment_rec]; simp [del]

lemma int_gen (m b c : ℕ) (t : ℝ) :
    HasInt (fun y => poly m b t y * w c t y) (T m b t (fun i => moment (c+i) t)) := by
  induction m generalizing b c with
  | zero =>
    simp only [poly, one_mul, T, Nat.add_zero]
    exact ⟨moment_integrable _ _, rfl⟩
  | succ m ih =>
    have hs : (fun i => moment (c+(i+1)) t) = fun i => moment (c+1+i) t := by
      funext i; congr 1; omega
    rw [T, hs]
    refine int_step (ih (b+1) (c+1)) (ih b c) ?_
    intro y
    rw [poly, w_succ]
    ring

lemma int_gen2 (m b n a c : ℕ) (t : ℝ) :
    HasInt (fun y => poly m b t y * (poly n a t y * w c t y))
      (T m b t (fun i => T n a t (fun k => moment (c+i+k) t))) := by
  induction m generalizing b c with
  | zero =>
    simp only [poly, one_mul, T, Nat.add_zero]
    exact int_gen n a c t
  | succ m ih =>
    have hs : (fun i => T n a t (fun k => moment (c+(i+1)+k) t)) =
        fun i => T n a t (fun k => moment (c+1+i+k) t) := by
      funext i; congr 1; funext k; congr 1; omega
    rw [T, hs]
    refine int_step (ih (b+1) (c+1)) (ih b c) ?_
    intro y
    rw [poly, w_succ]
    ring

lemma sq_nn (n a c : ℕ) (t : ℝ) :
    0 ≤ T n a t (fun i => T n a t (fun k => moment (c+i+k) t)) := by
  have h := int_gen2 n a n a c t
  rw [← h.2]
  refine setIntegral_nonneg measurableSet_Ici fun y hy => ?_
  have := w_nn c t y hy
  rw [← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) this

/-- The mean of `y - t` against `p_n² w_a` is nonnegative: after an integration by
parts only the boundary term and the derivative of `y^a` survive. -/
theorem alpha_ge (n a : ℕ) (t : ℝ) : t ≤ qu n a t + el n a t := by
  have key : 0 ≤ B n a 1 t - t * P n a n t := by
    have h₀ : B n a 1 t - t * P n a n t =
        T n a t (fun i => T n a t (fun k =>
          moment (a+k+i+1) t - t * moment (a+k+i) t)) := by
      rw [← B_zero n a t]
      unfold B
      rw [← T_submul]
      congr 1
      funext i
      rw [T_submul]
      simp_rw [show ∀ k : ℕ, a+k+i+1 = a+k+(i+1) by intros; omega, T_moment, Nat.add_zero]
    have h₁ : ∀ i ≤ n, (i:ℝ) * T n a t (fun k => moment (a+k+i-1) t) = 0 := by
      intro i hi
      rcases i with _ | i
      · simp
      · simp_rw [show ∀ k : ℕ, a+k+(i+1)-1 = a+k+i by intros; omega, T_moment]
        rw [P_zero n a i t (by omega), mul_zero]
    have h₂ : T n a t (fun i => (i:ℝ) * T n a t (fun k => moment (a+k+i-1) t)) = 0 := by
      rw [T_top _ _ _ _ (fun i hi => h₁ i hi.le)]
      exact h₁ n le_rfl
    have h₃ : T n a t (fun i => T n a t (fun k => (k:ℝ) * moment (a+k+i-1) t)) = 0 := by
      rw [T_swap n a n a t (fun i k => (k:ℝ) * moment (a+k+i-1) t)]
      simp_rw [T_mul]
      rw [← h₂]
      congr 1
      funext i
      simp_rw [show ∀ k : ℕ, a+i+k-1 = a+k+i-1 by intros; omega]
    have h₄ : 0 ≤ T n a t (fun i => T n a t (fun k => (a:ℝ) * moment (a+k+i-1) t)) := by
      rcases a with _ | b
      · simp_rw [T_mul]; simp
      · simp_rw [T_mul, show ∀ k i : ℕ, b+1+k+i-1 = b+i+k by intros; omega]
        exact mul_nonneg (by positivity) (sq_nn n (b+1) b t)
    have h₅ : 0 ≤ T n a t (fun i => T n a t (fun k => del (a+k+i))) := by
      rcases a with _ | b
      · have : ∀ i k : ℕ, del (0+k+i) = del i * del k := by
          intro i k
          unfold del
          rcases i with _ | i <;> rcases k with _ | k <;> simp
        simp_rw [this, T_mul, mul_comm _ (T n 0 t _), T_mul]
        exact mul_self_nonneg _
      · have : ∀ i k : ℕ, del (b+1+k+i) = 0 * del 0 := by
          intro i k
          simp [del]
        simp_rw [this, T_mul]
        simp
    rw [h₀]
    have hsum : ∀ i k : ℕ, moment (a+k+i+1) t - t * moment (a+k+i) t =
        ((a:ℝ) * moment (a+k+i-1) t + (k:ℝ) * moment (a+k+i-1) t) +
        ((i:ℝ) * moment (a+k+i-1) t + del (a+k+i)) := by
      intro i k
      rw [moment_step]
      push_cast
      ring
    simp_rw [hsum, T_add, T_mul n a t (_ : ℝ)] at *
    linarith
  rw [B_one] at key
  have hp := P_pos n a t
  apply le_of_mul_le_mul_right _ hp
  linarith

end

section
/-!
## The ratio as a product, its logarithmic derivative, and two-sided bounds
-/

open MeasureTheory Filter Set
open scoped Topology

/-- The ratio of consecutive averages, after cancelling constants. -/
def Rr (n a : ℕ) (t : ℝ) : ℝ := (gram n (a+1) t).det / (gram n a t).det

lemma Rr_pos (n a : ℕ) (t : ℝ) : 0 < Rr n a t :=
  div_pos (gram_det_pos _ _ _) (gram_det_pos _ _ _)

/-- The ratio is the product `q_0 ⋯ q_{n-1}`. -/
theorem Rr_prod (n a : ℕ) (t : ℝ) : Rr n a t = ∏ j ∈ Finset.range n, qu j a t := by
  induction n with
  | zero => simp [Rr]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Rr, Rr, qu, gram_succ, gram_succ]
    have := (gram_det_pos n a t).ne'
    have := (P_pos n a t).ne'
    field_simp

lemma logGram (n a : ℕ) (t : ℝ) :
    HasDerivAt (fun x => Real.log (gram n a x).det) (sl n a t) t := by
  rcases n with _ | n
  · simpa [sl] using hasDerivAt_const t (0:ℝ)
  have h := (gram_deriv n a t).log (gram_det_pos (n+1) a t).ne'
  rw [P_det, gram_succ n a t, mul_div_mul_left _ _ (gram_det_pos n a t).ne', P_next,
    mul_div_cancel_right₀ _ (P_pos n a t).ne'] at h
  exact h

theorem logRatio (n a : ℕ) (t : ℝ) :
    HasDerivAt (fun x => Real.log (Rr n a x)) (el n a t) t := by
  have h : (fun x => Real.log (Rr n a x)) = fun x =>
      Real.log (gram n (a+1) x).det - Real.log (gram n a x).det := by
    funext x
    exact Real.log_div (gram_det_pos _ _ _).ne' (gram_det_pos _ _ _).ne'
  rw [h]
  exact (logGram n (a+1) t).sub (logGram n a t)

lemma alpha_le (n a : ℕ) (t : ℝ) :
    2 * (qu n a t + el n a t) ≤ t + √(t^2 + 4*(2*n+a+1)) := by
  have h := alpha_sq n a t
  have : 2 * (qu n a t + el n a t) - t ≤ √(t^2 + 4*(2*n+a+1)) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  linarith

/-- Lower bound for the logarithmic derivative, for every size and every cutoff. -/
theorem el_lower (n a : ℕ) (t : ℝ) : n / √(t^2 + 4*(2*n+a+1)) ≤ el n a t := by
  rcases n with _ | n
  · simp [el_zero]
  have hs : 0 < √(t^2 + 4*(2*((n+1 : ℕ):ℝ)+a+1)) := Real.sqrt_pos_of_pos (by positivity)
  rw [div_le_iff₀ hs]
  have h₁ := alpha_le (n+1) a t
  have h₂ := alpha_le n a t
  have hm : √(t^2 + 4*(2*(n:ℝ)+a+1)) ≤ √(t^2 + 4*(2*((n+1 : ℕ):ℝ)+a+1)) := by
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have hr := rel_one n a t
  have he := el_nn n a t
  calc ((n+1 : ℕ) : ℝ) = el (n+1) a t * (qu (n+1) a t + el (n+1) a t + qu n a t - t) := by
        rw [hr]; push_cast; ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (el_pos n a t).le
        linarith

/-- The semicircle bound, which is the small root of `g (t - g) = n`. -/
def gg (n : ℕ) (t : ℝ) : ℝ := (t - √(t^2 - 4*n)) / 2

lemma gg_zero {t : ℝ} (ht : 0 < t) : gg 0 t = 0 := by simp [gg, Real.sqrt_sq ht.le]

lemma gg_mul {n : ℕ} {t : ℝ} (h : 4*(n:ℝ) ≤ t^2) : gg n t * (t - gg n t) = n := by
  have := Real.sq_sqrt (sub_nonneg.mpr h)
  unfold gg
  linear_combination (-1/4) * this

lemma gg_half (n : ℕ) (t : ℝ) : gg n t ≤ t / 2 := by
  have := Real.sqrt_nonneg (t^2 - 4*n)
  unfold gg
  linarith

lemma gg_mono (n : ℕ) (t : ℝ) : gg n t ≤ gg (n+1) t := by
  have : √(t^2 - 4*((n+1 : ℕ):ℝ)) ≤ √(t^2 - 4*n) := by
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  unfold gg
  linarith

/-- Upper bound for the logarithmic derivative beyond the spectral edge. -/
theorem el_upper (n a : ℕ) {t : ℝ} (ht : 0 < t) (h : 4*(n:ℝ) ≤ t^2) : el n a t ≤ gg n t := by
  induction n with
  | zero => rw [el_zero, gg_zero ht]
  | succ n ih =>
    have hn := ih (by push_cast at h; linarith)
    have hm := gg_mono n t
    have hh := gg_half (n+1) t
    have hg := gg_mul h
    have hr := rel_one n a t
    have h₁ := alpha_ge (n+1) a t
    have h₂ := alpha_ge n a t
    have hp := el_pos n a t
    have hl : el (n+1) a t * (t - gg (n+1) t) ≤ gg (n+1) t * (t - gg (n+1) t) := by
      rw [hg]
      push_cast
      rw [← hr]
      apply mul_le_mul_of_nonneg_left _ hp.le
      linarith
    exact le_of_mul_le_mul_right hl (by linarith)

private lemma near_upper {n m T b τ θ g : ℝ} (hT : 0 < T) (hn : 0 ≤ n) (hm : 2*n ≤ m)
    (hθ0 : 0 ≤ θ) (hTθ : T*θ = b + 4*m/T) (hs : θ ≤ 1/2)
    (h₁ : T - b ≤ τ) (hτ0 : T/2 ≤ τ) (hg0 : 0 ≤ g) (hgh : g ≤ τ/2) (hg : g*(τ-g) = n) :
    g ≤ n/T + 2*θ*(n/T) := by
  have hgs : g ≤ 4*n/T := by
    rw [le_div_iff₀ hT]
    have := mul_le_mul_of_nonneg_left (show T ≤ 4*(τ-g) by linarith) hg0
    linarith
  have hden : T*(1-θ) ≤ τ - g := by
    have : 4*n/T ≤ 4*m/T := div_le_div_of_nonneg_right (by linarith) hT.le
    linarith
  have h1 : 0 < 1-θ := by linarith
  have hu : g * (1-θ) ≤ n/T := by
    rw [le_div_iff₀ hT]
    linarith [mul_le_mul_of_nonneg_left hden hg0]
  have hq : 0 ≤ n/T := by positivity
  have h3 : n/T ≤ (n/T + 2*θ*(n/T))*(1-θ) := by
    linarith [mul_nonneg hq (mul_nonneg hθ0 (show 0 ≤ 1-2*θ by linarith))]
  exact le_of_mul_le_mul_right (hu.trans h3) h1

private lemma near_lower {n m T b τ θ : ℝ} (hT : 0 < T) (hn : 0 ≤ n) (hm : 0 < m) (hb : 0 ≤ b)
    (hθ0 : 0 ≤ θ) (hTθ : T*θ = b + 4*m/T) (h₂ : τ ≤ T + b) (hτp : 0 < τ) :
    n/T - 2*θ*(n/T) ≤ n / √(τ^2 + 4*m) := by
  have hsq : √(τ^2 + 4*m) ≤ T*(1+θ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hsqτ : τ^2 ≤ (T+b)^2 := pow_le_pow_left₀ hτp.le h₂ 2
    have he : T*(1+θ) = (T+b) + 4*m/T := by linarith
    have hx : 4*m = T*(4*m/T) := by field_simp
    have hy : 0 ≤ 4*m/T := by positivity
    rw [he]
    linarith [mul_nonneg hb hy, mul_nonneg hT.le hy, sq_nonneg (4*m/T)]
  have hsp : 0 < √(τ^2 + 4*m) := Real.sqrt_pos_of_pos (by positivity)
  have hq : 0 ≤ n/T := by positivity
  rw [le_div_iff₀ hsp]
  rcases le_or_gt (1-2*θ) 0 with hneg | hpos
  · have : (n/T - 2*θ*(n/T)) * √(τ^2 + 4*m) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ hsp.le
      linarith [mul_nonneg hq (show 0 ≤ 2*θ-1 by linarith)]
    linarith
  · calc (n/T - 2*θ*(n/T)) * √(τ^2 + 4*m)
        = (n/T)*(1-2*θ) * √(τ^2 + 4*m) := by ring
      _ ≤ (n/T)*(1-2*θ) * (T*(1+θ)) := by
          apply mul_le_mul_of_nonneg_left hsq; positivity
      _ = n * ((1-2*θ)*(1+θ)) := by field_simp
      _ ≤ n * 1 := by
          apply mul_le_mul_of_nonneg_left _ hn
          linarith [sq_nonneg θ]
      _ = n := mul_one _

/-- Near a far cutoff the logarithmic derivative is `n / T` up to a small relative error. -/
theorem el_near (n a : ℕ) {T b τ θ : ℝ} (hT : 0 < T) (hb : 0 ≤ b)
    (hθ : θ = (b + 4*(2*n+a+1)/T)/T) (hs : θ ≤ 1/2) (hτ : |τ - T| ≤ b) :
    |el n a τ - n/T| ≤ 2*θ*(n/T) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  have hTθ : T*θ = b + 4*(2*n+a+1)/T := by rw [hθ]; field_simp
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  obtain ⟨h₁, h₂⟩ := abs_le.mp hτ
  have hTs : T*θ ≤ T/2 := by linarith [mul_le_mul_of_nonneg_left hs hT.le]
  have hc : 0 ≤ 4*(2*(n:ℝ)+a+1)/T := by positivity
  have hτ0 : T/2 ≤ τ := by linarith
  have hτp : 0 < τ := by linarith
  have h4 : 4*(n:ℝ) ≤ τ^2 := by
    have : 4*(2*(n:ℝ)+a+1)/T ≤ T/2 := by linarith
    rw [div_le_iff₀ hT] at this
    have hsq : (T/2)^2 ≤ τ^2 := pow_le_pow_left₀ (by positivity) hτ0 2
    linarith
  have hg := gg_mul h4
  have hgh := gg_half n τ
  have hg0 : 0 ≤ gg n τ := by
    have : 0 ≤ gg n τ * (τ - gg n τ) := hg ▸ hn
    exact nonneg_of_mul_nonneg_left this (by linarith)
  have hU := (el_upper n a hτp h4).trans (near_upper hT hn (by linarith) hθ0 hTθ hs
    (by linarith) hτ0 hg0 hgh hg)
  have hL := (near_lower hT hn (by positivity) hb hθ0 hTθ (by linarith) hτp).trans
    (el_lower n a τ)
  rw [abs_le]
  constructor <;> linarith

/-- The logarithm of the ratio is affine near a far cutoff, up to a small relative error. -/
theorem log_near (n a : ℕ) {T b τ θ : ℝ} (hT : 0 < T) (hb : 0 ≤ b)
    (hθ : θ = (b + 4*(2*n+a+1)/T)/T) (hs : θ ≤ 1/2) (hτ : |τ - T| ≤ b) :
    |Real.log (Rr n a τ) - Real.log (Rr n a T) - n/T*(τ - T)| ≤ 2*θ*(n/T)*|τ - T| := by
  have hconv : Convex ℝ (Icc (T-b) (T+b)) := convex_Icc _ _
  have hmem : ∀ x, x ∈ Icc (T-b) (T+b) ↔ |x - T| ≤ b := by
    intro x
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => Real.log (Rr n a x) - n/T*x) (f' := fun x => el n a x - n/T)
    (C := 2*θ*(n/T)) (x := T) (y := τ)
    (fun x _ => ((logRatio n a x).sub (by
      simpa using (hasDerivAt_id x).const_mul ((n:ℝ)/T))).hasDerivWithinAt)
    (fun x hx => el_near n a hT hb hθ hs ((hmem x).mp hx))
    ((hmem T).mpr (by simpa using hb)) ((hmem τ).mpr hτ)
  simp only [Real.norm_eq_abs] at h
  convert! h using 2
  ring

end

section
/-!
## The ratio at the edge against an explicit product

At a cutoff `T` with `n` small compared with `T²`, each factor `q_j` lies between
`T - g_j` and `(T - g_j)(1 + η)`, with `η` small enough for all `n` factors together.
-/

open Finset

/-- The excess of the diagonal coefficient over the cutoff. -/
def ex (j a : ℕ) (T : ℝ) : ℝ := qu j a T + el j a T - T

section
variable {n a : ℕ} {T ρ : ℝ} (hT : 0 < T) (hρ : T^2 * ρ = n + 2) (hs : ρ ≤ 1/16)

include hT hρ in
lemma rho_nn : 0 ≤ ρ := by
  have h : 0 ≤ T^2 * ρ := by rw [hρ]; positivity
  exact nonneg_of_mul_nonneg_right h (by positivity)

include hρ hs in
lemma far (j : ℕ) (hj : j ≤ n + 2) : 4*(j:ℝ) ≤ T^2 := by
  have hj' : (j:ℝ) ≤ n + 2 := by exact_mod_cast hj
  have := mul_le_mul_of_nonneg_left hs (sq_nonneg T)
  linarith [sq_nonneg T]

include hT hρ hs in
lemma gg_small (j : ℕ) (hj : j ≤ n + 2) : 0 ≤ gg j T ∧ gg j T ≤ 2*ρ*T ∧ 2*ρ*T ≤ T/8 := by
  have hj' : (j:ℝ) ≤ n + 2 := by exact_mod_cast hj
  have hg := gg_mul (far hρ hs j hj)
  have hh := gg_half j T
  have h0 : 0 ≤ gg j T := by
    have : 0 ≤ gg j T * (T - gg j T) := hg ▸ Nat.cast_nonneg j
    exact nonneg_of_mul_nonneg_left this (by linarith)
  refine ⟨h0, ?_, by linarith [mul_le_mul_of_nonneg_right hs hT.le]⟩
  have h₁ := mul_le_mul_of_nonneg_left (show T/2 ≤ T - gg j T by linarith) h0
  apply le_of_mul_le_mul_right _ hT
  linarith

include hT hρ hs in
lemma el_small (j : ℕ) (hj : j ≤ n + 2) : el j a T ≤ 2*ρ*T :=
  (el_upper j a hT (far hρ hs j hj)).trans (gg_small hT hρ hs j hj).2.1

include hT hρ hs in
lemma qu_big (j : ℕ) (hj : j ≤ n + 2) : 7*T/8 ≤ qu j a T := by
  have h₁ := el_small (a := a) hT hρ hs j hj
  have h₂ := (gg_small hT hρ hs j hj).2.2
  have h₃ := alpha_ge j a T
  linarith

lemma ex_nn (j a : ℕ) (T : ℝ) : 0 ≤ ex j a T := by
  have := alpha_ge j a T
  unfold ex
  linarith

/-- The two relations combine to a contraction for the excess. -/
lemma ex_rec (j a : ℕ) (T : ℝ) :
    qu j a T * ex j a T = a + el (j+1) a T * ex (j+1) a T := by
  have h₁ := rel_one j a T
  have h₂ := rel_two j a T
  unfold ex
  linarith

include hT hρ hs in
/-- The contraction with explicit constants. -/
lemma ex_step (j : ℕ) (hj : j ≤ n + 1) :
    ex j a T ≤ 2*(a/T) + 3*ρ*ex (j+1) a T := by
  have hq := qu_big (a := a) hT hρ hs j (by omega)
  have he := el_small (a := a) hT hρ hs (j+1) (by omega)
  have h := ex_rec j a T
  have h₁ := mul_le_mul_of_nonneg_right hq (ex_nn j a T)
  have h₂ := mul_le_mul_of_nonneg_right he (ex_nn (j+1) a T)
  have h₃ := mul_nonneg (mul_nonneg (rho_nn hT hρ) hT.le) (ex_nn (j+1) a T)
  have ha : (a:ℝ) = T*(a/T) := by field_simp
  have ha' : 0 ≤ T*((a:ℝ)/T) := by positivity
  apply le_of_mul_le_mul_left _ hT
  linarith

include hT hρ in
/-- A first bound for the excess, from the bound for the diagonal coefficient alone. -/
lemma ex_crude (j : ℕ) (hj : j ≤ n + 2) : ex j a T ≤ 2*ρ*T + (a+1)/T := by
  have hj' : (j:ℝ) ≤ n + 2 := by exact_mod_cast hj
  have h := alpha_sq j a T
  have h₀ := ex_nn j a T
  have h₁ : ex j a T * T ≤ 2*j + a + 1 := by
    have : (ex j a T + T)^2 ≤ T*(ex j a T + T) + (2*j+a+1) := by
      simpa [ex] using h
    linarith [sq_nonneg (ex j a T)]
  apply le_of_mul_le_mul_right _ hT
  have : (2*ρ*T + ((a:ℝ)+1)/T)*T = 2*(T^2*ρ) + (a+1) := by field_simp
  rw [this, hρ]
  linarith

include hT hρ hs in
/-- Two steps of the contraction, started from the crude bound. -/
lemma ex_small (j : ℕ) (hj : j ≤ n) : ex j a T ≤ 3*((a+1)/T) + 18*ρ^3*T := by
  have h₀ := rho_nn hT hρ
  have h₁ := ex_step (a := a) hT hρ hs j (by omega)
  have h₂ := ex_step (a := a) hT hρ hs (j+1) (by omega)
  have h₃ := ex_crude (a := a) hT hρ (j+1+1) (by omega)
  have hA : 0 ≤ ((a:ℝ)+1)/T := by positivity
  have hA' : (a:ℝ)/T ≤ (a+1)/T := div_le_div_of_nonneg_right (by linarith) hT.le
  set A := ((a:ℝ)+1)/T
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 3*ρ by positivity)
  have h₅ : ex (j+1) a T ≤ 2*A + 3*ρ*(2*ρ*T + A) := by linarith
  have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 3*ρ by positivity)
  have h₇ : ρ*A ≤ 1/16*A := mul_le_mul_of_nonneg_right hs hA
  have h₈ : ρ*(ρ*A) ≤ 1/16*(1/16*A) :=
    mul_le_mul hs h₇ (mul_nonneg h₀ hA) (by norm_num)
  calc ex j a T ≤ 2*A + 3*ρ*(2*A + 3*ρ*(2*ρ*T + A)) := by linarith
    _ = 2*A + 6*(ρ*A) + 9*(ρ*(ρ*A)) + 18*ρ^3*T := by ring
    _ ≤ _ := by linarith

include hT hρ hs in
/-- The upper bound `g_j` for `e_j` is nearly attained. -/
lemma gap_small (j : ℕ) (hj : j ≤ n) :
    gg j T - el j a T ≤ 3*((a+1)/T) + 18*ρ^3*T + 1/T := by
  have h₀ := rho_nn hT hρ
  have hT' : 0 < 1/T := by positivity
  have hD : 0 ≤ 3*(((a:ℝ)+1)/T) + 18*ρ^3*T := by positivity
  have hD' := fun i hi => ex_small (a := a) hT hρ hs i hi
  set D := 3*(((a:ℝ)+1)/T) + 18*ρ^3*T
  induction j with
  | zero => rw [gg_zero hT, el_zero]; linarith
  | succ j ih =>
    have hw := ih (by omega)
    have hw0 := sub_nonneg.mpr (el_upper j a hT (far hρ hs j (by omega)))
    have hd := hD' j (by omega)
    have hd' := hD' (j+1) hj
    have hg := gg_mul (far hρ hs (j+1) (by omega))
    have hg' := gg_mul (far hρ hs j (by omega))
    obtain ⟨hs0, hs1, hs2⟩ := gg_small hT hρ hs (j+1) (by omega)
    obtain ⟨hs0', hs1', _⟩ := gg_small hT hρ hs j (by omega)
    have he := el_small (a := a) hT hρ hs (j+1) (by omega)
    have hr := rel_one j a T
    push_cast at hg
    -- consecutive roots differ by at most `2 / T`
    have hγ : gg (j+1) T - gg j T ≤ 2*(1/T) := by
      have h1 : (gg (j+1) T - gg j T)*(T - gg (j+1) T - gg j T) = 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left (show 3*T/4 ≤ T - gg (j+1) T - gg j T by linarith)
        (sub_nonneg.mpr (gg_mono j T))
      apply le_of_mul_le_mul_right _ hT
      have : 2*(1/T)*T = 2 := by field_simp
      linarith
    have key : (gg (j+1) T - el (j+1) a T)*(T - gg (j+1) T) =
        el (j+1) a T * (ex (j+1) a T + ex j a T + (gg j T - el j a T)
          + (gg (j+1) T - gg j T)) := by
      unfold ex
      linarith
    have hx := ex_nn j a T
    have hx' := ex_nn (j+1) a T
    have hm := sub_nonneg.mpr (gg_mono j T)
    set S := ex (j+1) a T + ex j a T + (gg j T - el j a T) + (gg (j+1) T - gg j T)
    have hS0 : 0 ≤ S := by positivity
    have hS : S ≤ 3*(D + 1/T) := by linarith
    have hv := sub_nonneg.mpr (el_upper (j+1) a hT (far hρ hs (j+1) (by omega)))
    have h1 := mul_le_mul_of_nonneg_left (show 7*T/8 ≤ T - gg (j+1) T by linarith) hv
    have h2 := mul_le_mul (he.trans hs2) hS hS0 (by positivity)
    apply le_of_mul_le_mul_right _ hT
    linarith [mul_nonneg hD hT.le, mul_nonneg hT'.le hT.le]

include hT hρ hs in
/-- Upper and lower comparison of the logarithm of the ratio with the product. -/
theorem prod_near :
    0 ≤ Real.log (Rr n a T) - ∑ j ∈ range n, Real.log (T - gg j T) ∧
    Real.log (Rr n a T) - ∑ j ∈ range n, Real.log (T - gg j T) ≤
      n * ((9*(a+1)+2)/T^2 + 54*ρ^3) := by
  rw [Rr_prod, Real.log_prod (fun j _ => (qu_pos j a T).ne'), ← sum_sub_distrib]
  have h₀ := rho_nn hT hρ
  have hj : ∀ j ∈ range n, 0 ≤ Real.log (qu j a T) - Real.log (T - gg j T) ∧
      Real.log (qu j a T) - Real.log (T - gg j T) ≤ (9*(a+1)+2)/T^2 + 54*ρ^3 := by
    intro j hj
    have hj := (mem_range.mp hj).le
    obtain ⟨hs0, hs1, hs2⟩ := gg_small hT hρ hs j (by omega)
    have hd := ex_small (a := a) hT hρ hs j hj
    have hw := gap_small (a := a) hT hρ hs j hj
    have hu := el_upper j a hT (far hρ hs j (by omega))
    have hp : 0 < T - gg j T := by linarith
    have hlo : T - gg j T ≤ qu j a T := by
      have := alpha_ge j a T
      linarith
    refine ⟨sub_nonneg.mpr (Real.log_le_log hp hlo), ?_⟩
    rw [← Real.log_div (qu_pos j a T).ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos (qu_pos j a T) hp)).trans ?_
    rw [div_sub_one hp.ne', div_le_iff₀ hp]
    have hq : qu j a T - (T - gg j T) ≤ 2*(3*((a+1)/T) + 18*ρ^3*T) + 1/T := by
      unfold ex at hd
      linarith
    refine hq.trans ?_
    have hc : 0 ≤ (9*((a:ℝ)+1)+2)/T^2 + 54*ρ^3 := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show 7*T/8 ≤ T - gg j T by linarith) hc)
    have : ((9*((a:ℝ)+1)+2)/T^2 + 54*ρ^3)*(7*T/8) =
        63/8*((a+1)/T) + 7/4*(1/T) + 189/4*ρ^3*T := by
      field_simp
      ring
    rw [this]
    have h1 : 0 ≤ ((a:ℝ)+1)/T := by positivity
    have h2 : 0 ≤ 1/T := by positivity
    have h3 : 0 ≤ ρ^3*T := by positivity
    linarith
  refine ⟨sum_nonneg fun j h => (hj j h).1, ?_⟩
  refine (sum_le_sum fun j h => (hj j h).2).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

end
end

section
/-!
## Limits at the soft edge
-/

open Filter Finset
open scoped Topology
open OMA.S_mo_338369

/-! ### Powers of `N`, written through `w = N^(1/6)` -/

/-- `N^(1/6)`. -/
def sixth (N : ℕ) : ℝ := (N : ℝ) ^ (1/6 : ℝ)

lemma sixth_pos {N : ℕ} (hN : 1 ≤ N) : 0 < sixth N := by
  have : (0:ℝ) < N := by exact_mod_cast hN
  unfold sixth; positivity

lemma sixth_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ sixth N :=
  Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

lemma sixth_six (N : ℕ) : sixth N ^ 6 = N := by
  rw [sixth, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  norm_num

lemma sixth_four (N : ℕ) : (N : ℝ) ^ (2/3 : ℝ) = sixth N ^ 4 := by
  rw [sixth, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  norm_num

lemma sixth_sqrt (N : ℕ) : √(N : ℝ) = sixth N ^ 3 := by
  rw [sixth, ← Real.rpow_mul_natCast (Nat.cast_nonneg N), Real.sqrt_eq_rpow]
  norm_num

lemma sixth_inv (N : ℕ) : (N : ℝ) ^ (-(1/6) : ℝ) = (sixth N)⁻¹ := by
  rw [sixth, Real.rpow_neg (Nat.cast_nonneg N)]

lemma sixth_top : Tendsto sixth atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop

lemma sixth_inv_lim : Tendsto (fun N => (sixth N)⁻¹) atTop (𝓝 0) :=
  sixth_top.inv_tendsto_atTop

lemma edge_eq (N : ℕ) (s : ℝ) : edge N s = 2 * sixth N ^ 3 + (sixth N)⁻¹ * s := by
  rw [edge, sixth_sqrt, sixth_inv]

/-! ### Sizes of order `N^(2/3)` -/

/-- The size is at most a constant times `N^(2/3)`. -/
def Small (n : ℕ → ℕ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, (n N : ℝ) ≤ C * sixth N ^ 4

/-- The small parameter of `log_near` at the cutoff `2 √N`. -/
def par (b : ℝ) (n a N : ℕ) : ℝ := (b + 4*(2*n+a+1)/(2*sixth N^3))/(2*sixth N^3)

lemma par_lim {n : ℕ → ℕ} (hn : Small n) (b : ℝ) (hb : 0 ≤ b) (a : ℕ) :
    Tendsto (fun N => par b (n N) a N) atTop (𝓝 0) := by
  obtain ⟨C, hC, hn⟩ := hn
  have h : Tendsto (fun N => (b + (2*C + a + 1)) * (sixth N)⁻¹) atTop (𝓝 0) := by
    simpa using sixth_inv_lim.const_mul (b + (2*C + a + 1))
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have := sixth_pos hN
    unfold par
    positivity
  · filter_upwards [hn, eventually_ge_atTop 1] with N hnN hN
    have hw := sixth_pos hN
    have hw1 := sixth_one hN
    unfold par
    set w := sixth N
    have h2 : 1 ≤ w^2 := one_le_pow₀ hw1
    have h4 : 1 ≤ w^4 := one_le_pow₀ hw1
    have h5 : 1 ≤ w^5 := one_le_pow₀ hw1
    have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
    have he : (b + 4*(2*(n N : ℝ)+a+1)/(2*w^3))/(2*w^3) =
        (b*w^3/2 + (2*(n N : ℝ)+a+1))/w^6 := by
      field_simp
      ring
    rw [he, div_le_iff₀ (by positivity), show (b + (2*C+a+1))*w⁻¹*w^6 = (b + (2*C+a+1))*w^5 by
      field_simp]
    have e1 : b*w^3 ≤ b*w^5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (by norm_num)) hb
    have e2 : C*w^4 ≤ C*w^5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (by norm_num)) hC
    have e3 : ((a:ℝ)+1)*1 ≤ (a+1)*w^5 := mul_le_mul_of_nonneg_left h5 (by positivity)
    have e4 : 0 ≤ b*w^3 := by positivity
    linarith

/-- The logarithm of the ratio in the edge variable is linear up to `o(1)`. -/
theorem log_edge {n : ℕ → ℕ} (hn : Small n) (a : ℕ) (s : ℝ) :
    Tendsto (fun N => Real.log (Rr (n N) a (edge N s)) - Real.log (Rr (n N) a (2*sixth N^3))
      - (n N : ℝ)/sixth N^4 * (s/2)) atTop (𝓝 0) := by
  have hpar := par_lim hn |s| (abs_nonneg s) a
  obtain ⟨C, hC, hn⟩ := hn
  have hlim : Tendsto (fun N => par |s| (n N) a N * (C*|s|)) atTop (𝓝 0) := by
    simpa using hpar.mul_const (C*|s|)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hn, eventually_ge_atTop 1,
    hpar.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with N hnN hN hp
  have hw := sixth_pos hN
  have hw1 := sixth_one hN
  have hp0 : 0 ≤ par |s| (n N) a N := by unfold par; positivity
  have hd : edge N s - 2*sixth N^3 = (sixth N)⁻¹ * s := by rw [edge_eq]; ring
  have hinv : (sixth N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
  have habs : |edge N s - 2*sixth N^3| = (sixth N)⁻¹*|s| := by
    rw [hd, abs_mul, abs_of_pos (inv_pos.mpr hw)]
  have h := log_near (n N) a (T := 2*sixth N^3) (b := |s|) (τ := edge N s) (by positivity)
    (abs_nonneg s) rfl hp (by
      rw [habs]
      exact mul_le_of_le_one_left (abs_nonneg s) hinv)
  rw [habs, hd] at h
  have e1 : (n N : ℝ)/(2*sixth N^3)*((sixth N)⁻¹*s) = (n N : ℝ)/sixth N^4*(s/2) := by
    field_simp
  have e2 : 2*(par |s| (n N) a N)*((n N : ℝ)/(2*sixth N^3))*((sixth N)⁻¹*|s|) =
      par |s| (n N) a N * ((n N : ℝ)/sixth N^4*|s|) := by
    field_simp
  change |_ - _ - _| ≤ 2*(par |s| (n N) a N)*_*_ at h
  rw [e1, e2] at h
  rw [Real.norm_eq_abs]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hp0)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg s)
  rwa [div_le_iff₀ (by positivity)]

lemma edge_gap (N j : ℕ) :
    2*sixth N^3 - gg j (2*sixth N^3) = √(N:ℝ) + √((N:ℝ) - j) := by
  have h : (2*sixth N^3)^2 - 4*(j:ℝ) = 2^2*((N:ℝ) - j) := by
    rw [← sixth_six N]; ring
  rw [gg, h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), ← sixth_sqrt]
  ring

lemma const_pos {n N : ℕ} (hN : 1 ≤ N) : 0 < const n N := by
  have : (0:ℝ) < N := by exact_mod_cast hN
  apply prod_pos
  intro j _
  have := Real.sqrt_pos_of_pos this
  positivity

lemma log_const {n N : ℕ} (hN : 1 ≤ N) :
    Real.log (const n N) = -∑ j ∈ range n, Real.log (2*sixth N^3 - gg j (2*sixth N^3)) := by
  have : (0:ℝ) < √(N:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hN)
  rw [const, Real.log_prod (fun j _ => by positivity), ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Real.log_inv, edge_gap]

/-- At `s = 0` the explicit constant normalises the ratio. -/
theorem log_center {n : ℕ → ℕ} (hn : Small n) (a : ℕ) :
    Tendsto (fun N => Real.log (const (n N) N) + Real.log (Rr (n N) a (2*sixth N^3)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hn⟩ := hn
  let K : ℝ := C*(9*(a+1)+2)/4 + C*((C+2)^3)*54/64
  have hlim : Tendsto (fun N => K*(sixth N)⁻¹) atTop (𝓝 0) := by
    simpa using sixth_inv_lim.const_mul K
  have hbig := sixth_top.eventually (eventually_ge_atTop (4*(C+2)))
  have key : ∀ᶠ N in atTop,
      0 ≤ Real.log (const (n N) N) + Real.log (Rr (n N) a (2*sixth N^3)) ∧
      Real.log (const (n N) N) + Real.log (Rr (n N) a (2*sixth N^3)) ≤ K*(sixth N)⁻¹ := by
    filter_upwards [hn, eventually_ge_atTop 1, hbig] with N hnN hN hbN
    have hw := sixth_pos hN
    have hw1 := sixth_one hN
    have hT : 0 < 2*sixth N^3 := by positivity
    rw [log_const hN]
    set w := sixth N
    have hw2 : w ≤ w^2 := by simpa using pow_le_pow_right₀ hw1 (show 1 ≤ 2 by norm_num)
    have hw4 : 1 ≤ w^4 := one_le_pow₀ hw1
    have hn2 : (n N : ℝ) + 2 ≤ (C+2)*w^4 := by linarith
    have hn0 : (0:ℝ) ≤ n N := Nat.cast_nonneg _
    have hρ : (2*w^3)^2*(((n N : ℝ)+2)/(4*w^6)) = n N + 2 := by field_simp; ring
    have hρ' : ((n N : ℝ)+2)/(4*w^6) ≤ (C+2)/(4*w^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc ((n N : ℝ)+2)*(4*w^2) ≤ ((C+2)*w^4)*(4*w^2) :=
            mul_le_mul_of_nonneg_right hn2 (by positivity)
        _ = (C+2)*(4*w^6) := by ring
    have hs : ((n N : ℝ)+2)/(4*w^6) ≤ 1/16 := by
      refine hρ'.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h := prod_near (a := a) hT hρ hs
    refine ⟨by linarith [h.1], ?_⟩
    have h' := h.2
    have hC2 : 0 ≤ C+2 := by linarith
    have hbound : (n N : ℝ)*((9*((a:ℝ)+1)+2)/(2*w^3)^2 + 54*(((n N : ℝ)+2)/(4*w^6))^3) ≤
        K*w⁻¹ := by
      have h1 : (((n N : ℝ)+2)/(4*w^6))^3 ≤ ((C+2)/(4*w^2))^3 :=
        pow_le_pow_left₀ (by positivity) hρ' 3
      have h2 : (n N : ℝ)*((9*((a:ℝ)+1)+2)/(2*w^3)^2 + 54*(((n N : ℝ)+2)/(4*w^6))^3) ≤
          (C*w^4)*((9*((a:ℝ)+1)+2)/(2*w^3)^2 + 54*((C+2)/(4*w^2))^3) := by
        apply mul_le_mul hnN _ (by positivity) (by positivity)
        linarith
      refine h2.trans ?_
      have h3 : (C*w^4)*((9*((a:ℝ)+1)+2)/(2*w^3)^2 + 54*((C+2)/(4*w^2))^3) = K*(w^2)⁻¹ := by
        simp only [K]
        field_simp
        ring
      rw [h3]
      have hK : 0 ≤ K := by positivity
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hw hw2) hK
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)

lemma ratio_eq (n a N : ℕ) (s : ℝ) : ratio n a N s = Rr n a (edge N s) :=
  ratio_det n a (edge N s)

lemma ratio_pos (n a N : ℕ) (s : ℝ) : 0 < ratio n a N s := by
  rw [ratio_eq]; exact Rr_pos _ _ _

/-- The normalised ratio is `exp (x s / 2 + o(1))`, where `x = n / N^(2/3)`. -/
theorem log_main {n : ℕ → ℕ} (hn : Small n) (a : ℕ) (s : ℝ) :
    Tendsto (fun N => Real.log (const (n N) N * ratio (n N) a N s)
      - (n N : ℝ)/sixth N^4 * (s/2)) atTop (𝓝 0) := by
  have h := (log_edge hn a s).add (log_center hn a)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.log_mul (const_pos hN).ne' (ratio_pos _ _ _ _).ne', ratio_eq]
  ring

/-- Sufficiency, with the explicit constant. -/
theorem limit_of_size {n : ℕ → ℕ} {c : ℝ}
    (hc : Tendsto (fun N => (n N : ℝ)/sixth N^4) atTop (𝓝 c)) (a : ℕ) (s : ℝ) :
    Tendsto (fun N => const (n N) N * ratio (n N) a N s) atTop (𝓝 (Real.exp (c*s/2))) := by
  have hn : Small n := by
    refine ⟨|c|+1, by positivity, ?_⟩
    filter_upwards [hc.eventually (ge_mem_nhds (show c < |c|+1 by linarith [le_abs_self c])),
      eventually_ge_atTop 1] with N h hN
    have := sixth_pos hN
    rwa [div_le_iff₀ (by positivity)] at h
  have h := ((log_main hn a s).add (hc.mul_const (s/2))).rexp
  rw [zero_add, show c*(s/2) = c*s/2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [sub_add_cancel, Real.exp_log (mul_pos (const_pos hN) (ratio_pos _ _ _ _))]

/-! ### Necessity -/

private lemma size_algebra {n m w b M : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m) (hw : 1 ≤ w) (hb : 0 ≤ b)
    (h : (n*w⁻¹)^2 ≤ M^2*((2*w^3+b)^2 + 4*(2*n+m))) :
    n ≤ (M^2*((2+b)^2+4*m) + 8*M^2 + 1)*w^4 := by
  have hw0 : 0 < w := by linarith
  have h1 : n^2 ≤ M^2*((2*w^3+b)^2 + 4*(2*n+m))*w^2 := by
    have := mul_le_mul_of_nonneg_right h (sq_nonneg w)
    calc n^2 = (n*w⁻¹)^2*w^2 := by field_simp
      _ ≤ _ := this
  have h2 : (2*w^3+b)^2 ≤ (2+b)^2*w^6 := by
    have : 2*w^3+b ≤ (2+b)*w^3 := by
      linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hw (n := 3)) hb]
    calc (2*w^3+b)^2 ≤ ((2+b)*w^3)^2 := pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  have h3 : m*w^2 ≤ m*w^8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by norm_num)) hm
  have h4 : n*w^2 ≤ n*w^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by norm_num)) hn
  have hM : 0 ≤ M^2 := sq_nonneg M
  set A := M^2*((2+b)^2+4*m) with hA
  have hA0 : 0 ≤ A := by positivity
  have h5 : n^2 ≤ A*w^8 + 8*M^2*(n*w^4) := by
    calc n^2 ≤ M^2*((2*w^3+b)^2 + 4*(2*n+m))*w^2 := h1
      _ = M^2*((2*w^3+b)^2*w^2 + 8*(n*w^2) + 4*(m*w^2)) := by ring
      _ ≤ M^2*((2+b)^2*w^6*w^2 + 8*(n*w^4) + 4*(m*w^8)) := by gcongr
      _ = _ := by rw [hA]; ring
  by_contra hcon
  push Not at hcon
  have hw4 : 0 < w^4 := by positivity
  have h6 : w^4 ≤ n := by
    have : 0 ≤ (A + 8*M^2)*w^4 := by positivity
    linarith
  have h7 := mul_lt_mul_of_pos_right hcon (show 0 < n by linarith)
  have h8 : A*w^4*w^4 ≤ A*w^4*n := mul_le_mul_of_nonneg_left h6 (by positivity)
  have h9 : 0 < w^4*n := mul_pos hw4 (by linarith)
  linarith

/-- A limit that is nonzero somewhere bounds the size by a multiple of `N^(2/3)`. -/
theorem small_of_limit {n : ℕ → ℕ} {a : ℕ} {d : ℕ → ℝ} {F : ℝ → ℝ}
    (hF : ∀ s, Tendsto (fun N => d N * ratio (n N) a N s) atTop (𝓝 (F s)))
    {s : ℝ} (hs : F s ≠ 0) : Small n := by
  let M := F (s+1)/F s + 1
  let b := |s| + 1
  refine ⟨M^2*((2+b)^2+4*((a:ℝ)+1)) + 8*M^2 + 1, by positivity, ?_⟩
  have hquo := (hF (s+1)).div (hF s) hs
  filter_upwards [hquo.eventually (ge_mem_nhds (show F (s+1)/F s < M by simp [M])),
    (hF s).eventually_ne hs, eventually_ge_atTop 1] with N hq hne hN
  have hw := sixth_pos hN
  have hw1 := sixth_one hN
  have hd := left_ne_zero_of_mul hne
  simp only [Pi.div_apply, mul_div_mul_left _ _ hd, ratio_eq] at hq
  have hgap : edge N (s+1) - edge N s = (sixth N)⁻¹ := by rw [edge_eq, edge_eq]; ring
  have hinv : 0 < (sixth N)⁻¹ := inv_pos.mpr hw
  have hinv1 : (sixth N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
  have hlt : edge N s < edge N (s+1) := by linarith
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (fun x => Real.log (Rr (n N) a x))
    (fun x => el (n N) a x) hlt
    (fun x _ => (logRatio (n N) a x).continuousAt.continuousWithinAt)
    (fun x _ => logRatio (n N) a x)
  have hlo := el_lower (n N) a ξ
  rw [he, hgap, ← Real.log_div (Rr_pos _ _ _).ne' (Rr_pos _ _ _).ne', le_div_iff₀ hinv] at hlo
  have hlog := (Real.log_le_self (div_pos (Rr_pos (n N) a (edge N (s+1)))
    (Rr_pos (n N) a (edge N s))).le).trans hq
  have hle := hlo.trans hlog
  have hsq0 : 0 < ξ^2 + 4*(2*(n N : ℝ)+a+1) := by positivity
  have hsp := Real.sqrt_pos_of_pos hsq0
  have h1 : (n N : ℝ)*(sixth N)⁻¹ ≤ M*√(ξ^2 + 4*(2*(n N : ℝ)+a+1)) := by
    have := mul_le_mul_of_nonneg_right hle hsp.le
    calc (n N : ℝ)*(sixth N)⁻¹ = (n N : ℝ)/√(ξ^2 + 4*(2*(n N : ℝ)+a+1))*(sixth N)⁻¹
          * √(ξ^2 + 4*(2*(n N : ℝ)+a+1)) := by field_simp
      _ ≤ _ := this
  have h2 : ((n N : ℝ)*(sixth N)⁻¹)^2 ≤ M^2*(ξ^2 + 4*(2*(n N : ℝ)+a+1)) := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow M, Real.sq_sqrt hsq0.le] at this
  have hξb : ξ^2 ≤ (2*sixth N^3 + b)^2 := by
    have hw3 : 0 < sixth N^3 := by positivity
    have hin : |(sixth N)⁻¹*s| ≤ |s| := by
      rw [abs_mul, abs_of_pos hinv]
      exact mul_le_of_le_one_left (abs_nonneg s) hinv1
    obtain ⟨hi1, hi2⟩ := abs_le.mp hin
    rw [Set.mem_Ioo, edge_eq, edge_eq] at hξ
    apply sq_le_sq'
    · simp only [b]; linarith [hξ.1]
    · simp only [b]; linarith [hξ.2]
  have h3 := size_algebra (n := n N) (m := (a:ℝ)+1) (w := sixth N) (b := b) (M := M)
    (Nat.cast_nonneg _) (by positivity) hw1 (by positivity) (by
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
      linarith)
  exact h3

/-- Necessity: if the limit is nonzero somewhere, then `n / N^(2/3)` converges to some `c ≥ 0`. -/
theorem size_of_limit {n : ℕ → ℕ} {a : ℕ} {d : ℕ → ℝ} {F : ℝ → ℝ}
    (hF : ∀ s, Tendsto (fun N => d N * ratio (n N) a N s) atTop (𝓝 (F s)))
    {s : ℝ} (hs : F s ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun N => (n N : ℝ)/sixth N^4) atTop (𝓝 c) := by
  have hn := small_of_limit hF hs
  let ε := fun N => (Real.log (const (n N) N * ratio (n N) a N (s+1))
      - (n N : ℝ)/sixth N^4 * ((s+1)/2)) - (Real.log (const (n N) N * ratio (n N) a N s)
      - (n N : ℝ)/sixth N^4 * (s/2))
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa using (log_main hn a (s+1)).sub (log_main hn a s)
  have hquo : Tendsto (fun N => Real.exp ((n N : ℝ)/sixth N^4/2 + ε N)) atTop
      (𝓝 (F (s+1)/F s)) := by
    refine ((hF (s+1)).div (hF s) hs).congr' ?_
    filter_upwards [(hF s).eventually_ne hs, eventually_ge_atTop 1] with N hne hN
    have hd := left_ne_zero_of_mul hne
    have hk := const_pos (n := n N) hN
    have h1 := ratio_pos (n N) a N (s+1)
    have h0 := ratio_pos (n N) a N s
    have he : (n N : ℝ)/sixth N^4/2 + ε N =
        Real.log (const (n N) N * ratio (n N) a N (s+1)) -
        Real.log (const (n N) N * ratio (n N) a N s) := by
      simp only [ε]; ring
    simp only [Pi.div_apply]
    rw [he, Real.exp_sub, Real.exp_log (mul_pos hk h1), Real.exp_log (mul_pos hk h0),
      mul_div_mul_left _ _ hd, mul_div_mul_left _ _ hk.ne']
  have hge : 1 ≤ F (s+1)/F s := by
    have he0 := hε.rexp
    rw [Real.exp_zero] at he0
    refine le_of_tendsto_of_tendsto' he0 hquo fun N => ?_
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (n N : ℝ)/sixth N^4/2 := by unfold sixth; positivity
    linarith
  refine ⟨2*Real.log (F (s+1)/F s), by linarith [Real.log_nonneg hge], ?_⟩
  have h := ((hquo.log (by linarith)).sub hε).const_mul 2
  rw [sub_zero] at h
  refine h.congr fun N => ?_
  rw [Real.log_exp]
  ring

lemma shift_size {u : ℕ → ℕ} (k : ℕ) (c : ℝ) :
    Tendsto (fun N => ((k + u N : ℕ) : ℝ)/sixth N^4) atTop (𝓝 c) ↔
      Tendsto (fun N : ℕ => (u N : ℝ)/(N : ℝ)^(2/3 : ℝ)) atTop (𝓝 c) := by
  have hk : Tendsto (fun N => (k : ℝ)/sixth N^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp sixth_top)
  constructor
  · intro h
    have := h.sub hk
    rw [sub_zero] at this
    refine this.congr fun N => ?_
    rw [sixth_four, ← sub_div]
    push_cast
    ring
  · intro h
    have := hk.add h
    rw [zero_add] at this
    refine this.congr fun N => ?_
    rw [sixth_four, ← add_div]
    push_cast
    ring

/-- All limits that are not identically zero: the third clause of the statement. -/
theorem classification (u : ℕ → ℕ) (k a : ℕ) (d : ℕ → ℝ) (F : ℝ → ℝ) :
    ((∃ s, F s ≠ 0) ∧
        ∀ s, Tendsto (fun N => d N * ratio (k + u N) a N s) atTop (𝓝 (F s))) ↔
      ∃ c A : ℝ, 0 ≤ c ∧ A ≠ 0 ∧
        Tendsto (fun N : ℕ => (u N : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 c) ∧
        Tendsto (fun N => d N / const (k + u N) N) atTop (𝓝 A) ∧
        ∀ s, F s = A * Real.exp (c * s / 2) := by
  constructor
  · rintro ⟨⟨s, hs⟩, hF⟩
    obtain ⟨c, hc, hsize⟩ := size_of_limit (n := fun N => k + u N) hF hs
    have hlim := fun t => limit_of_size (n := fun N => k + u N) hsize a t
    have hA : Tendsto (fun N => d N / const (k + u N) N) atTop (𝓝 (F 0)) := by
      have h := (hF 0).div (hlim 0) (Real.exp_pos _).ne'
      rw [mul_zero, zero_div, Real.exp_zero, div_one] at h
      refine h.congr fun N => ?_
      exact mul_div_mul_right _ _ (ratio_pos (k + u N) a N 0).ne'
    have hform : ∀ t, F t = F 0 * Real.exp (c*t/2) := by
      intro t
      refine tendsto_nhds_unique (hF t) ((hA.mul (hlim t)).congr' ?_)
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [← mul_assoc, div_mul_cancel₀ _ (const_pos hN).ne']
    refine ⟨c, F 0, hc, fun h0 => hs ?_, (shift_size k c).mp hsize, hA, hform⟩
    rw [hform s, h0, zero_mul]
  · rintro ⟨c, A, _, hA0, hu, hA, hF⟩
    refine ⟨⟨0, by rw [hF 0]; exact mul_ne_zero hA0 (Real.exp_pos _).ne'⟩, fun s => ?_⟩
    rw [hF s]
    refine (hA.mul (limit_of_size (n := fun N => k + u N) ((shift_size k c).mpr hu) a s)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [← mul_assoc, div_mul_cancel₀ _ (const_pos hN).ne']

/-- Matrices of size `k + N` have only the zero limit: the last clause of the statement. -/
theorem no_edge_size (k a : ℕ) (d : ℕ → ℝ) (F : ℝ → ℝ)
    (hF : ∀ s, Tendsto (fun N => d N * ratio (k + N) a N s) atTop (𝓝 (F s))) (s : ℝ) :
    F s = 0 := by
  by_contra hs
  obtain ⟨c, A, -, -, hu, -⟩ := (classification (fun N => N) k a d F).mp ⟨⟨s, hs⟩, hF⟩
  have h : Tendsto (fun N => sixth N^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp sixth_top
  refine not_tendsto_nhds_of_tendsto_atTop (h.congr' ?_) c hu
  filter_upwards [eventually_ge_atTop 1] with N hN
  have := sixth_pos hN
  rw [sixth_four, eq_div_iff (by positivity), ← sixth_six N]
  ring

theorem two_thirds_top : Tendsto (fun N : ℕ => (N : ℝ)^(2/3 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop

theorem floor_top {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => ⌊c * (N : ℝ) ^ (2/3 : ℝ)⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (two_thirds_top.const_mul_atTop hc)

theorem floor_ratio {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => (⌊c * (N : ℝ) ^ (2/3 : ℝ)⌋₊ : ℝ)/(N : ℝ)^(2/3 : ℝ)) atTop (𝓝 c) :=
  (tendsto_nat_floor_mul_div_atTop hc.le).comp two_thirds_top

end

end EdgeRatio

end

theorem OMA.solution : type_of% @OMA.S_mo_338369.main := by
  refine ⟨⟨EdgeRatio.Z_pos, EdgeRatio.E_pos⟩, ?_, EdgeRatio.classification, EdgeRatio.no_edge_size⟩
  intro c hc u hu
  obtain rfl : u = fun N : ℕ => ⌊c * (N : ℝ) ^ (2 / 3 : ℝ)⌋₊ := funext hu
  refine ⟨EdgeRatio.floor_top hc, fun k N hN => EdgeRatio.const_pos hN, fun k a s => ?_⟩
  exact EdgeRatio.limit_of_size (n := fun N => k + ⌊c * (N : ℝ) ^ (2 / 3 : ℝ)⌋₊)
    ((EdgeRatio.shift_size k c).mpr (EdgeRatio.floor_ratio hc)) a s

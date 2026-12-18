import OMAStatements.S_mo_338369

-- A common integrable envelope for both tails.
open MeasureTheory Filter
open scoped Topology
open OMA.S_mo_338369

namespace WallLimit

def Good (r b : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ (r = 1 ∨ b = 1)

def gap (b z : ℝ) : ℝ := 1 - b - b * z

noncomputable def expo (r z : ℝ) : ℝ := (1-r)*z - (r*z)^2 / 2

noncomputable def W (n a : ℕ) (r b : ℝ) (x : Fin n → ℝ) : ℝ :=
  if ∀ i, 0 ≤ gap b (x i) then
    vand x * (∏ i, gap b (x i)) ^ a * Real.exp (∑ i, expo r (x i))
  else 0

noncomputable def J (n a : ℕ) (r b : ℝ) : ℝ := ∫ x, W n a r b x

variable {r b : ℝ} {n : ℕ}

lemma vand_nn (x : Fin n → ℝ) : 0 ≤ vand x := by
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro j _
  split <;> positivity

lemma Wnn (n a : ℕ) (r b : ℝ) : 0 ≤ W n a r b := by
  intro x
  change 0 ≤ W n a r b x
  unfold W
  split
  · rename_i h
    have : 0 ≤ ∏ i, gap b (x i) := Finset.prod_nonneg (fun i _ => h i)
    exact mul_nonneg (mul_nonneg (vand_nn x) (pow_nonneg this _)) (Real.exp_pos _).le
  · exact le_rfl

lemma Wmeas (n a : ℕ) (r b : ℝ) : Measurable (W n a r b) := by
  have hc : Continuous (vand (n:=n)) := by
    unfold vand
    apply continuous_finsetProd
    intro i _
    apply continuous_finsetProd
    intro j _
    split <;> fun_prop
  have hs : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ gap b (x i)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by unfold gap; fun_prop)
  unfold W
  apply Measurable.ite hs.measurableSet
  · unfold gap expo
    fun_prop
  · exact measurable_const

lemma expobd (h : Good r b) (z : ℝ) (hz : 0 ≤ gap b z) :
    expo r z ≤ 2 - |z|/2 := by
  unfold expo
  rcases h with ⟨hr, hr', _, _, h|h⟩
  · rw [h]
    nlinarith [sq_abs z, sq_nonneg (|z|-1)]
  · rw [h] at hz
    unfold gap at hz
    have hn : z ≤ 0 := by linarith
    rw [abs_of_nonpos hn]
    rcases le_total r (1/2) with hsmall|hlarge
    · nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (neg_nonneg.mpr hn), sq_nonneg (r*z)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (neg_nonneg.mpr hn),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr') hn, sq_nonneg (r*z+1)]

lemma sum_bd (h : Good r b) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ gap b (x i)) :
    ∑ i, expo r (x i) ≤ 2 * n - ‖x‖/2 := by
  have hh : ‖x‖ ≤ ∑ i, |x i| := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f:=fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => expobd h _ (hx i)))
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  linarith

lemma poly_bd (h : Good r b) (a : ℕ) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ gap b (x i)) :
    vand x * (∏ i, gap b (x i)) ^ a ≤ (2 * (1+‖x‖))^(n*n + n*a) := by
  have coord : ∀ i, |x i| ≤ ‖x‖ := fun i => by simpa using norm_le_pi_norm x i
  rw [pow_add, pow_mul, pow_mul]
  apply mul_le_mul _ _ (pow_nonneg (Finset.prod_nonneg (fun i _ => hx i)) _) (by positivity)
  · have H : vand x ≤ ∏ _i : Fin n, ∏ _j : Fin n, 2 * (1+‖x‖) := by
      apply Finset.prod_le_prod
      · intro i _
        apply Finset.prod_nonneg
        intro j _
        split <;> positivity
      intro i _
      apply Finset.prod_le_prod
      · intro j _
        split <;> positivity
      intro j _
      split
      · linarith [norm_nonneg x]
      · linarith [abs_sub (x i) (x j), coord i, coord j]
    simpa using H
  · apply pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => hx i))
    have H : (∏ i, gap b (x i)) ≤ ∏ _i : Fin n, 2 * (1+‖x‖) := by
      apply Finset.prod_le_prod (fun i _ => hx i)
      intro i _
      unfold gap
      have hi := mul_le_mul_of_nonneg_left (neg_le_abs (x i) |>.trans (coord i)) h.2.2.1
      nlinarith [h.2.2.1, h.2.2.2.1, norm_nonneg x]
    simpa using H

noncomputable def major (n d : ℕ) (x : Fin n → ℝ) : ℝ :=
  (2^d * (2^(d+(n+1)) * ((d+(n+1)).factorial : ℝ)) * Real.exp (2*n+1/2)) *
    (1+‖x‖) ^ (-((n+1 : ℕ) : ℝ))

lemma majorInt (n d : ℕ) : Integrable (major n d) := by
  unfold major
  apply Integrable.const_mul
  apply integrable_one_add_norm
  simp

lemma growth (d n : ℕ) (x : Fin n → ℝ) :
    (2*(1+‖x‖))^d * Real.exp (2*n-‖x‖/2) ≤ major n d x := by
  have hp : 0 < 1+‖x‖ := by positivity
  have hz := Real.pow_div_factorial_le_exp ((1+‖x‖)/2) (by positivity) (d+(n+1))
  rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at hz
  unfold major
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ = 2^d * ((1+‖x‖)^(d+(n+1))) * Real.exp (2*n-‖x‖/2) := by
      rw [pow_add, mul_pow]; ring
    _ ≤ 2^d * (Real.exp ((1+‖x‖)/2) * ((d+(n+1)).factorial : ℝ) * 2^(d+(n+1))) *
        Real.exp (2*n-‖x‖/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity)) (by positivity)
    _ = _ := by
      rw [show (2 * (n:ℝ) + 1/2) = (1+‖x‖)/2 + (2*n-‖x‖/2) by ring, Real.exp_add]
      ring

lemma majorizes (h : Good r b) (a : ℕ) (x : Fin n → ℝ) :
    ‖W n a r b x‖ ≤ major n (n*n + n*a) x := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Wnn n a r b x)]
  refine le_trans ?_ (growth _ _ x)
  unfold W
  split
  · rename_i hx
    exact mul_le_mul (poly_bd h a x hx) (Real.exp_le_exp.mpr (sum_bd h x hx))
      (Real.exp_pos _).le (by positivity)
  · positivity

lemma Jpos (h : Good r b) (n a : ℕ) : 0 < J n a r b := by
  have hi : Integrable (W n a r b) :=
    (majorInt n (n*n+n*a)).mono' (Wmeas _ _ _ _).aestronglyMeasurable
      (ae_of_all _ (majorizes h a))
  apply (integral_pos_iff_support_of_nonneg (Wnn n a r b) hi).mpr
  let U := {x : Fin n → ℝ | 0 < vand x ∧ ∀ i, 0 < gap b (x i)}
  have ho : IsOpen U := by
    have hc : Continuous (vand (n:=n)) := by
      unfold vand
      apply continuous_finsetProd
      intro i _
      apply continuous_finsetProd
      intro j _
      split <;> fun_prop
    unfold U
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_lt continuous_const hc).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by unfold gap; fun_prop))
  have hn : U.Nonempty := by
    refine ⟨fun i => -1 - (i.val:ℝ), ?_, ?_⟩
    · apply Finset.prod_pos
      intro i _
      apply Finset.prod_pos
      intro j _
      split
      · norm_num
      · rename_i hij
        apply abs_pos.mpr
        intro he
        apply hij
        apply Fin.ext
        exact_mod_cast (show (i.val:ℝ) = j.val by linarith)
    · intro i
      unfold gap
      nlinarith [mul_nonneg h.2.2.1 (Nat.cast_nonneg (α:=ℝ) i.val)]
  apply lt_of_lt_of_le (ho.measure_pos volume hn) (measure_mono ?_)
  intro x hx
  obtain ⟨hv, hg⟩ := hx
  change W n a r b x ≠ 0
  rw [W, if_pos (fun i => (hg i).le)]
  have hp : 0 < ∏ i, gap b (x i) := Finset.prod_pos (fun i _ => hg i)
  exact (mul_pos (mul_pos hv (pow_pos hp _)) (Real.exp_pos _)).ne'

lemma Jlim (n a : ℕ) (R B : ℕ → ℝ) (h : ∀ m, Good (R m) (B m))
    (hr : Tendsto R atTop (𝓝 r)) (hb : Tendsto B atTop (𝓝 b)) (edge : b = 0 ∨ b = 1) :
    Tendsto (fun m => J n a (R m) (B m)) atTop (𝓝 (J n a r b)) := by
  unfold J
  refine tendsto_integral_of_dominated_convergence (major n (n*n+n*a))
    (fun m => (Wmeas _ _ _ _).aestronglyMeasurable) (majorInt _ _)
    (fun m => ae_of_all _ (majorizes (h m) a)) (ae_of_all _ ?_)
  intro x
  have hg (i : Fin n) : Tendsto (fun m => gap (B m) (x i)) atTop (𝓝 (gap b (x i))) :=
    (tendsto_const_nhds.sub hb).sub (hb.mul_const _)
  have he (i : Fin n) : Tendsto (fun m => expo (R m) (x i)) atTop (𝓝 (expo r (x i))) := by
    unfold expo
    exact ((tendsto_const_nhds.sub hr).mul_const _).sub (((hr.mul_const _).pow 2).div_const _)
  by_cases hx : ∀ i, 0 ≤ gap b (x i)
  · have hin : ∀ᶠ m in atTop, ∀ i, 0 ≤ gap (B m) (x i) := by
      apply eventually_all.mpr
      intro i
      rcases edge with h0|h1
      · exact (hg i).eventually (le_mem_nhds (by simp [gap, h0]))
      · have ht := hx i
        rw [h1, gap] at ht
        exact Eventually.of_forall fun m => by
          unfold gap
          have hneg := mul_nonpos_of_nonneg_of_nonpos (h m).2.2.1 (show x i ≤ 0 by linarith)
          linarith [(h m).2.2.2.1]
    have hp : Tendsto (fun m => ∏ i, gap (B m) (x i)) atTop (𝓝 (∏ i, gap b (x i))) :=
      tendsto_finsetProd _ (fun i _ => hg i)
    have hs : Tendsto (fun m => ∑ i, expo (R m) (x i)) atTop (𝓝 (∑ i, expo r (x i))) :=
      tendsto_finsetSum _ (fun i _ => he i)
    rw [W, if_pos hx]
    apply (((hp.pow a).const_mul (vand x)).mul hs.rexp).congr'
    filter_upwards [hin] with m hm
    simp only [W, if_pos hm]
  · rw [W, if_neg hx]
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    apply tendsto_const_nhds.congr'
    filter_upwards [(hg i).eventually (gt_mem_nhds hi)] with m hm
    rw [W, if_neg (fun hh => not_lt_of_ge (hh i) hm)]

noncomputable def R (t : ℝ) : ℝ := (1 + max (-t) 0)⁻¹
noncomputable def B (t : ℝ) : ℝ := (1 + max t 0)⁻¹
noncomputable def scale (t : ℝ) : ℝ := (1 + max t 0) * R t

lemma Rp (t : ℝ) : 0 < R t := by unfold R; positivity

lemma good (t : ℝ) : Good (R t) (B t) := by
  refine ⟨(Rp t).le, ?_, by unfold B; positivity, ?_, ?_⟩
  · exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (le_max_right _ _))
  · exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (le_max_right _ _))
  · rcases le_total 0 t with h|h
    · left; simp [R, max_eq_right (neg_nonpos.mpr h)]
    · right; simp [B, max_eq_right h]

lemma scalep (t : ℝ) : 0 < scale t :=
  mul_pos (by positivity) (Rp t)

-- Use x = min(t,0) + R(t) z. All powers of the scale factor cancel
-- except one per eigenvalue in the consecutive-moment ratio.
noncomputable def jac (n : ℕ) (r : ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if i = j then 1 else r

lemma jacPos (hr : 0 < r) (n : ℕ) : 0 < jac n r := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split <;> positivity

lemma vand_aff (u : ℝ) (hr : 0 < r) (x : Fin n → ℝ) :
    vand ((fun _ => u) + r • x) = jac n r * vand x := by
  unfold vand jac
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_add_left_eq_sub,
    ← mul_sub, abs_mul, abs_of_pos hr]
  split <;> simp

lemma gap_aff (t z : ℝ) :
    t - (min t 0 + R t * z) = scale t * gap (B t) z := by
  unfold scale gap R B
  rcases le_total t 0 with h|h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    have hp : 0 < 1+t := by linarith
    field_simp
    ring

lemma exp_aff (t z : ℝ) :
    -(min t 0 + R t * z)^2 / 2 = -(min t 0)^2 / 2 + expo (R t) z := by
  unfold expo R
  rcases le_total t 0 with h|h
  · rw [min_eq_left h, max_eq_left (neg_nonneg.mpr h)]
    have hp : 0 < 1+ -t := by linarith
    field_simp
    ring
  · rw [min_eq_right h, max_eq_right (neg_nonpos.mpr h)]; ring

lemma weight_aff (n a : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    weight n a t ((fun _ => min t 0) + R t • x) =
    (jac n (R t) * Real.exp (n * (-(min t 0)^2/2)) * (scale t ^ n) ^ a) *
    W n a (R t) (B t) x := by
  have cutoff : (∀ i : Fin n, ((fun _ : Fin n => min t 0) + R t • x : Fin n → ℝ) i ≤ t) ↔
      ∀ i, 0 ≤ gap (B t) (x i) := by
    apply forall_congr'
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← sub_nonneg, gap_aff, mul_nonneg_iff_of_pos_left (scalep t)]
  unfold weight W
  rw [vand_aff _ (Rp t), if_congr cutoff rfl rfl]
  split
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gap_aff, exp_aff,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Real.exp_add, Finset.prod_mul_distrib, Finset.prod_const, mul_pow]
    ring
  · rw [mul_zero]

noncomputable def factor (n : ℕ) (t : ℝ) : ℝ :=
  R t ^ Module.finrank ℝ (Fin n → ℝ) * jac n (R t) * Real.exp (n * (-(min t 0)^2/2))

lemma factorPos (n : ℕ) (t : ℝ) : 0 < factor n t :=
  mul_pos (mul_pos (pow_pos (Rp t) _) (jacPos (Rp t) _)) (Real.exp_pos _)

lemma normalize (n a : ℕ) (t : ℝ) :
    Z n a t = factor n t * (scale t ^ n)^a * J n a (R t) (B t) := by
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin n → ℝ))
    (fun y => weight n a t ((fun _ => min t 0) + y)) (R t) (hR:=(Rp t).le)
  simp only [weight_aff, integral_const_mul, integral_add_left_eq_self, smul_eq_mul] at he
  unfold Z factor J
  have hp := Rp t
  rw [← mul_inv_cancel_left₀ (pow_ne_zero (Module.finrank ℝ (Fin n → ℝ)) hp.ne')
    (∫ x, weight n a t x), ← he]
  ring

lemma Zpos (n a : ℕ) (t : ℝ) : 0 < Z n a t := by
  rw [normalize]
  exact mul_pos (mul_pos (factorPos _ _) (pow_pos (pow_pos (scalep t) _) _)) (Jpos (good t) _ _)

lemma ratio (n a : ℕ) (t v : ℝ) :
    v ^ n * (Z n (a+1) t / Z n a t) =
    (v * scale t) ^ n * (J n (a+1) (R t) (B t) / J n a (R t) (B t)) := by
  rw [normalize, normalize, pow_succ, mul_pow]
  have hf := factorPos n t
  have hp := scalep t
  have hj := Jpos (good t) n a
  field_simp

lemma rootlim : Tendsto (fun N : ℕ => 2 * Real.sqrt N) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)

lemma shiftlim : Tendsto (fun N : ℕ => (N:ℝ)^(-(1/6:ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp tendsto_natCast_atTop_atTop

lemma ends (s : ℝ) :
    ∃ r b : ℝ, Good r b ∧ (b = 0 ∨ b = 1) ∧ (0 < s → b = 0) ∧
      Tendsto (fun N => R (wall s N)) atTop (𝓝 r) ∧
      Tendsto (fun N => B (wall s N)) atTop (𝓝 b) := by
  rcases lt_trichotomy s 0 with hs|hs|hs
  · have ht : Tendsto (fun N => -wall s N) atTop atTop := by
      have h := (rootlim.const_mul_atTop (neg_pos.mpr hs)).atTop_add shiftlim.neg
      simpa only [wall, neg_add, neg_mul, mul_comm s] using h
    refine ⟨0, 1, by norm_num [Good], Or.inr rfl, by intro hh; linarith, ?_, ?_⟩
    · apply (tendsto_atTop_add_const_left atTop 1 ht).inv_tendsto_atTop.congr'
      filter_upwards [ht.eventually (eventually_ge_atTop 0)] with N h
      simp [R, max_eq_left h]
    · apply tendsto_const_nhds.congr'
      filter_upwards [ht.eventually (eventually_ge_atTop 0)] with N h
      simp [B, max_eq_right (neg_nonneg.mp h)]
  · subst s
    have ht : Tendsto (fun N => wall 0 N) atTop (𝓝 0) := by simpa [wall] using shiftlim
    refine ⟨1, 1, by norm_num [Good], Or.inr rfl, by intro hh; linarith, ?_, ?_⟩
    · simpa [R] using
        ((tendsto_const_nhds (x:=(1:ℝ))).add (ht.neg.max (tendsto_const_nhds (x:=(0:ℝ))))).inv₀
          (by norm_num)
    · simpa [B] using
        ((tendsto_const_nhds (x:=(1:ℝ))).add (ht.max (tendsto_const_nhds (x:=(0:ℝ))))).inv₀
          (by norm_num)
  · have ht : Tendsto (fun N => wall s N) atTop atTop := by
      simpa only [wall, mul_comm s] using (rootlim.const_mul_atTop hs).atTop_add shiftlim
    refine ⟨1, 0, by norm_num [Good], Or.inl rfl, fun _ => rfl, ?_, ?_⟩
    · apply tendsto_const_nhds.congr'
      filter_upwards [ht.eventually (eventually_ge_atTop 0)] with N h
      simp [R, max_eq_right (neg_nonpos.mpr h)]
    · apply (tendsto_atTop_add_const_left atTop 1 ht).inv_tendsto_atTop.congr'
      filter_upwards [ht.eventually (eventually_ge_atTop 0)] with N h
      simp [B, max_eq_left h]

lemma scale_eq (t : ℝ) : scale t = R t + max t 0 := by
  rcases le_total t 0 with h|h
  · simp [scale, max_eq_right h]
  · simp [scale, R, max_eq_right (neg_nonpos.mpr h)]

lemma scale_lim (s : ℝ) (hr : Tendsto (fun N => R (wall s N)) atTop (𝓝 r)) :
    Tendsto (fun N : ℕ => (2 * Real.sqrt N)⁻¹ * scale (wall s N)) atTop (𝓝 (max s 0)) := by
  have h : Tendsto (fun N : ℕ => (2 * Real.sqrt N)⁻¹ * wall s N) atTop (𝓝 s) := by
    have h0 := shiftlim.div_atTop rootlim
    have aux := (tendsto_const_nhds (x:=s)).add h0
    rw [add_zero] at aux
    apply aux.congr'
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hp : 0 < 2 * Real.sqrt N := by positivity
    rw [wall, mul_add, inv_mul_cancel_left₀ hp.ne', div_eq_inv_mul]
  have h0 := hr.div_atTop rootlim
  have H := h0.add (h.max (tendsto_const_nhds (x:=(0:ℝ))))
  rw [zero_add] at H
  apply H.congr'
  filter_upwards with N
  rw [scale_eq, mul_add, mul_max_of_nonneg _ _ (by positivity), mul_zero, div_eq_inv_mul]

end WallLimit

open WallLimit

theorem WallLimit.explicit_limit :
    (∀ n a : ℕ, ∀ t : ℝ, 0 < Z n a t) ∧
    ∀ k a : ℕ, ∀ s : ℝ,
      Tendsto (fun N : ℕ =>
        ((2 * Real.sqrt N)⁻¹) ^ (k+1) *
        (Z (k+1) (a+1) (wall s N) / Z (k+1) a (wall s N)))
        atTop (𝓝 ((max s 0) ^ (k+1))) := by
  refine ⟨Zpos, ?_⟩
  intro k a s
  obtain ⟨r, b, hg, he, hs, hr, hb⟩ := ends s
  have lim (j : ℕ) := Jlim (k+1) j _ _ (fun N => good (wall s N)) hr hb he
  have H := ((scale_lim s hr).pow (k+1)).mul ((lim (a+1)).div (lim a) (Jpos hg _ _).ne')
  have hj : (max s 0) ^ (k+1) * (J (k+1) (a+1) r b / J (k+1) a r b) = (max s 0) ^ (k+1) := by
    rcases le_or_gt s 0 with h|h
    · simp [max_eq_right h]
    · have eq : J (k+1) (a+1) r b = J (k+1) a r b := by simp [J, W, gap, hs h]
      rw [eq, div_self (Jpos hg _ _).ne', mul_one]
  rw [hj] at H
  exact H.congr' (Eventually.of_forall fun N => (ratio (k+1) a (wall s N) _).symm)

theorem OMA.solution : type_of% @OMA.S_mo_338369.main := by
  refine ⟨fun _ => 1, fun k N => ((2 * Real.sqrt N)⁻¹) ^ (k+1),
    fun k s _ => (max s 0) ^ (k+1), fun _ _ => le_rfl, ?_, ?_, ?_⟩
  · intro k N hN
    have h : 0 < N := hN
    positivity
  · intro k a
    exact ⟨0, 1, by simp⟩
  · intro k a s
    exact ⟨fun N _ => explicit_limit.1 _ _ _, explicit_limit.2 k a s⟩

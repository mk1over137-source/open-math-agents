import OMAStatements.S_mo_458404

-- Credit: @mk1over137-source
namespace OMA.S_mo_458404

theorem trace_agree {A B U : SU2} (h : U * A = B * U) :
    (A : Mat).trace = (B : Mat).trace := by
  have h₁ : (A : Mat) = (↑(U⁻¹) : Mat) * (↑(B * U) : Mat) := by
    exact congrArg (fun C : SU2 => (C : Mat)) (show A = U⁻¹ * (B * U) by rw [← h, inv_mul_cancel_left])
  rw [h₁, Matrix.trace_mul_comm]
  have h₂ : (↑(B * U) : Mat) * (↑(U⁻¹) : Mat) = B := by
    exact congrArg (fun C : SU2 => (C : Mat)) (show B * U * U⁻¹ = B by group)
  rw [h₂]

noncomputable def circleEntry (t : Parameter) : ℝ := Real.sqrt (1 - t.val ^ 2)

noncomputable def rotation (t : Parameter) : Mat :=
  !![(t.val : ℂ), -(circleEntry t : ℂ); (circleEntry t : ℂ), (t.val : ℂ)]

theorem rotation_mem (t : Parameter) : rotation t ∈ SU2 := by
  have hh : (circleEntry t : ℂ) ^ 2 = 1 - (t.val : ℂ) ^ 2 := by
    have h : circleEntry t ^ 2 = 1 - t.val ^ 2 := by
      apply Real.sq_sqrt
      nlinarith [t.property.1, t.property.2]
    exact_mod_cast h
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotation, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        ← pow_two, hh] <;> ring
  · simp [rotation, Matrix.det_fin_two, ← pow_two, hh]

noncomputable def circleRep (t : Parameter) : SU2 := ⟨rotation t, rotation_mem t⟩

theorem rotation_trace (t : Parameter) :
    (circleRep t : Mat).trace = (t.val : ℂ) + t.val := by
  change (rotation t).trace = _
  simp [Matrix.trace, Fin.sum_univ_two, rotation]

theorem exterior_family : ExteriorFamily := by
  intro G _ m lk hlk
  refine ⟨fun t => (zpowersHom SU2 (circleRep t)).comp lk, ?_, ?_⟩
  · intro t g h
    simp only [MonoidHom.comp_apply, ← map_mul, mul_comm (lk g) (lk h)]
  · rintro s t ⟨U, h⟩
    have hm := h m
    simp only [MonoidHom.comp_apply, hlk, zpowersHom_apply,
      show (Multiplicative.ofAdd (1 : ℤ)).toAdd = 1 by rfl,
      zpow_one] at hm
    have e := trace_agree hm
    rw [rotation_trace, rotation_trace] at e
    apply Subtype.ext
    apply Complex.ofReal_injective
    linear_combination e / 2

open scoped ComplexConjugate

noncomputable def trSpin (z w : ℂ) (h : z * conj z + w * conj w = 1) : SU2 := by
  refine ⟨!![z, w; -conj w, conj z], ?_⟩
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
    · exact h
    · ring
    · ring
    · linear_combination h
  · simp [Matrix.det_fin_two]
    linear_combination h

noncomputable def trX : SU2 :=
  trSpin Complex.I 0 (by simp)

noncomputable def trU (t : Parameter) : ℝ := Real.sqrt (3 / 4 - (t : ℝ) ^ 2)

theorem trU_rad (t : Parameter) : 0 < 3 / 4 - (t : ℝ) ^ 2 := by
  nlinarith [t.property.1, t.property.2]

noncomputable def trY (t : Parameter) : SU2 := by
  refine trSpin (1 / 2 + Complex.I * (t : ℝ)) (trU t) ?_
  have hu : (trU t : ℂ) ^ 2 = 3/4 - ((t : ℝ) : ℂ)^2 := by
    have hh : trU t ^ 2 = 3/4 - (t : ℝ) ^ 2 := Real.sq_sqrt (trU_rad t).le
    simpa only [Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
      using congrArg Complex.ofReal hh
  simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I, Complex.conj_ofReal]
  linear_combination hu - ((t : ℝ) : ℂ)^2 * Complex.I_sq

theorem tr_relation (t : Parameter) : trX ^ 2 = trY t ^ 3 := by
  have hx : (trX : Mat) + star (trX : Mat) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trX, trSpin, Matrix.star_eq_conjTranspose]
  have hy : (trY t : Mat) + star (trY t : Mat) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trY, trSpin, Matrix.star_eq_conjTranspose, map_ofNat] <;> ring
  have xu := Matrix.mem_unitaryGroup_iff.mp trX.property.1
  have yu := Matrix.mem_unitaryGroup_iff.mp (trY t).property.1
  replace hx := congrArg (fun a : Mat => (trX : Mat) * a) hx
  replace hy := congrArg (fun a : Mat => (trY t : Mat) * a) hy
  simp only [mul_add, xu, mul_zero] at hx
  simp only [mul_add, yu, mul_one] at hy
  apply Subtype.ext
  change (trX : Mat) ^ 2 = (trY t : Mat) ^ 3
  rw [sq, pow_succ, sq, eq_sub_of_add_eq hx, eq_sub_of_add_eq hy, sub_mul, one_mul,
    eq_sub_of_add_eq hy]
  abel

theorem tr_irred (t : Parameter) : IrreduciblePair trX (trY t) := by
  rintro ⟨v, a, b, hv, hx, hy⟩
  have hu : (trU t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (trU_rad t)).ne'
  have h₀ := congrFun hx 0
  have h₁ := congrFun hx 1
  have k₀ := congrFun hy 0
  have k₁ := congrFun hy 1
  simp [trX, trY, trSpin, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁ k₀ k₁
  apply hv
  by_cases h : v 0 = 0
  · simp [h, hu] at k₀
    ext i
    fin_cases i
    · exact h
    · exact k₀
  · have ha : a = Complex.I := (h₀.resolve_right h).symm
    rw [ha, ← neg_mul] at h₁
    have hz : v 1 = 0 := by
      by_contra hn
      have e : -Complex.I = Complex.I := mul_right_cancel₀ hn h₁
      have := congrArg Complex.im e
      norm_num at this
    simp [hz, hu, h] at k₁

theorem tr_product_trace (t : Parameter) :
    (↑(trX * trY t) : Mat).trace = -2 * (t : ℝ) := by
  change ((trX : Mat) * (trY t : Mat)).trace = _
  simp [Matrix.trace_fin_two, trX, trY, trSpin, map_ofNat]
  linear_combination 2 * ((t : ℝ) : ℂ) * Complex.I_sq

theorem trefoil_family : TrefoilFamily := by
  refine ⟨fun _ => trX, trY, fun t => ⟨tr_relation t, tr_irred t⟩, ?_⟩
  rintro s t ⟨U, hx, hy⟩
  have hc : U * (trX * trY s) = (trX * trY t) * U := by
    rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  have h := trace_agree hc
  rw [tr_product_trace, tr_product_trace] at h
  exact Subtype.ext (Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) h))

open scoped Topology in
theorem counting_formula : CountingFormula := by
  intro ι inst s d r hr
  let w (x : ι) : ℝ := weight (s x)
  -- Differentiate the Laurent sum on a neighborhood avoiding zero.
  have h₁ : deriv (alexander s d) =ᶠ[𝓝 (1 : ℝ)]
      (fun t => ∑ x, w x * ((d x : ℝ) * t ^ (d x - 1))) := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun x _ =>
      (hasDerivAt_zpow (d x) t (Or.inl ht)).const_mul (w x))).deriv
  have h₂ : deriv (deriv (alexander s d)) 1 =
      ∑ x, w x * ((d x : ℝ) * ((d x : ℝ) - 1)) := by
    rw [h₁.deriv_eq]
    apply (HasDerivAt.fun_sum (u := Finset.univ) (fun x _ =>
      ((hasDerivAt_zpow (d x - 1) (1 : ℝ) (Or.inl one_ne_zero)).const_mul
        (d x : ℝ)).const_mul (w x))).deriv.trans
    simp
  -- Reflection of the grades negates the signed first moment.
  have h₀ : (∑ x, w x * (d x : ℝ)) = 0 := by
    have h := Equiv.sum_comp r (fun x => w x * (d x : ℝ))
    have hs (x : ι) : w (r x) = w x := by simp [w, (hr x).1]
    simp only [hs, fun x => (hr x).2, Int.cast_neg, mul_neg, Finset.sum_neg_distrib] at h
    linarith
  unfold casson
  rw [h₂, mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h₀, sub_zero]
  unfold markedCount
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, Int.natCast_natAbs, abs_mul_abs_self, Int.cast_mul]
  dsimp [w]
  ring

theorem outside_list : NoFiniteList := by
  intro n A B
  obtain ⟨X, Y, h, sep⟩ := trefoil_family
  by_contra hcover
  have cover (t : Parameter) : ∃ (i : Fin n) (U : SU2),
      U * X t = A i * U ∧ U * Y t = B i * U := by
    by_contra hn
    exact hcover ⟨X t, Y t, (h t).1, (h t).2, fun i hi => hn ⟨i, hi⟩⟩
  choose f U hu using cover
  have : Infinite Parameter := Set.Ioo.infinite (by norm_num : -(1/2 : ℝ) < 1/2)
  obtain ⟨s, t, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  apply hne
  apply sep
  refine ⟨(U t)⁻¹ * U s, ?_, ?_⟩
  · apply mul_left_cancel (a := U t)
    rw [← mul_assoc, mul_inv_cancel_left, (hu s).1, he, ← mul_assoc,
      (hu t).1, mul_assoc, mul_inv_cancel_left]
  · apply mul_left_cancel (a := U t)
    rw [← mul_assoc, mul_inv_cancel_left, (hu s).2, he, ← mul_assoc,
      (hu t).2, mul_assoc, mul_inv_cancel_left]

theorem trefoil_value : casson (fun t => t - 1 + t⁻¹) = 1 := by
  let s : Fin 3 → Bool := ![true, false, true]
  let d : Fin 3 → ℤ := ![1, 0, -1]
  have ha : alexander s d = fun t => t - 1 + t⁻¹ := by
    funext t
    simp [alexander, s, d, Fin.sum_univ_succ, weight]
    ring
  have h := counting_formula (Fin 3) s d (Equiv.swap 0 2) (by decide)
  have hc : markedCount s d = 2 := by decide
  rw [ha, hc] at h
  norm_num at h
  linarith

end OMA.S_mo_458404

open OMA.S_mo_458404 in
theorem OMA.solution : type_of% @OMA.S_mo_458404.main :=
  ⟨exterior_family, outside_list, trefoil_value, counting_formula⟩

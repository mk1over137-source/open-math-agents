import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Hecke norms of Kummer representatives

At a cusp with parameter t, the q translations multiply the parameter
t^(1/q) by all q-th roots of unity. Their product has support in powers
divisible by q. The resulting integral formula is multiplicative and
independent of the primitive root. It commutes with coefficient maps
already before reduction.
-/

noncomputable section

open scoped PowerSeries MatrixGroups
open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

namespace KummerHecke

section Formal

variable {R S : Type*} [CommRing R] [CommRing S]

def orbitProduct (q : ℕ) (ξ : R) (F : R⟦X⟧) : R⟦X⟧ :=
  ∏ j ∈ Finset.range q, PowerSeries.rescale (ξ ^ j) F

def contract (q : ℕ) (U : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk (fun n => PowerSeries.coeff (q * n) U)

def norm (q : ℕ) (hq : q ≠ 0) (ξ : R) (F : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.expand q hq F * contract q (orbitProduct q ξ F)

theorem changeRing (q : ℕ) (hq : q ≠ 0) (ξ : R) (φ : R →+* S) (F : R⟦X⟧) :
    PowerSeries.map φ (norm q hq ξ F) = norm q hq (φ ξ) (PowerSeries.map φ F) := by
  have hc (U : R⟦X⟧) :
      PowerSeries.map φ (contract q U) = contract q (PowerSeries.map φ U) := by
    apply PowerSeries.ext
    intro n
    simp only [contract, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  simp only [norm, map_mul, PowerSeries.map_expand, hc, orbitProduct, map_prod,
    ← PowerSeries.rescale_map, map_pow]

private lemma cycle {M : Type*} [CommMonoid M] (q : ℕ) (f : ℕ → M) (h : f q = f 0) :
    (∏ j ∈ Finset.range q, f (j + 1)) = ∏ j ∈ Finset.range q, f j := by
  cases q with
  | zero => simp
  | succ n =>
    rw [Finset.prod_range_succ, h, Finset.prod_range_succ']

private lemma invariant (q : ℕ) (ξ : R) (hξ : IsPrimitiveRoot ξ q) (F : R⟦X⟧) :
    PowerSeries.rescale ξ (orbitProduct q ξ F) = orbitProduct q ξ F := by
  simp only [orbitProduct, map_prod, PowerSeries.rescale_rescale, ← pow_succ]
  apply cycle q (fun j => PowerSeries.rescale (ξ ^ j) F)
  rw [hξ.pow_eq_one, pow_zero]

private lemma expand_injective (q : ℕ) (hq : q ≠ 0) :
    Function.Injective (PowerSeries.expand q hq (R := R)) := by
  intro F G h
  apply PowerSeries.ext
  intro n
  simpa only [PowerSeries.coeff_expand_mul] using
    congrArg (PowerSeries.coeff (R := R) (q * n)) h

variable [IsDomain R]

theorem expandNorm (q : ℕ) (hq : q ≠ 0) (ξ : R) (hξ : IsPrimitiveRoot ξ q)
    (F : R⟦X⟧) :
    let E := PowerSeries.expand q hq (R := R)
    E (norm q hq ξ F) = E (E F) * ∏ j ∈ Finset.range q, PowerSeries.rescale (ξ ^ j) F := by
  let P := orbitProduct q ξ F
  have he : PowerSeries.expand q hq (contract q P) = P := by
    apply PowerSeries.ext
    intro n
    by_cases hd : q ∣ n
    · obtain ⟨m, rfl⟩ := hd
      rw [PowerSeries.coeff_expand_mul, contract, PowerSeries.coeff_mk]
    · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hd]
      have h : ξ ^ n * PowerSeries.coeff n P = PowerSeries.coeff n P := by
        rw [← PowerSeries.coeff_rescale, show PowerSeries.rescale ξ P = P from invariant q ξ hξ F]
      have hn : ξ ^ n - 1 ≠ 0 := sub_ne_zero.mpr (mt (hξ.pow_eq_one_iff_dvd n).mp hd)
      have hz : (ξ ^ n - 1) * PowerSeries.coeff n P = 0 := by rw [sub_mul, h, one_mul, sub_self]
      exact ((mul_eq_zero.mp hz).resolve_left hn).symm
  dsimp only [norm]
  unfold P at he
  rw [map_mul, he]
  rfl

theorem norm_mul (q : ℕ) (hq : q ≠ 0) (ξ : R) (hξ : IsPrimitiveRoot ξ q)
    (F G : R⟦X⟧) :
    norm q hq ξ (F * G) = norm q hq ξ F * norm q hq ξ G := by
  apply expand_injective q hq
  rw [map_mul (PowerSeries.expand q hq) (norm q hq ξ F) (norm q hq ξ G),
    expandNorm q hq ξ hξ, expandNorm q hq ξ hξ, expandNorm q hq ξ hξ]
  simp only [map_mul, Finset.prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

theorem norm_one (q : ℕ) (hq : q ≠ 0) (ξ : R) (hξ : IsPrimitiveRoot ξ q) :
    norm q hq ξ 1 = 1 := by
  apply expand_injective q hq
  rw [expandNorm q hq ξ hξ]
  simp

private lemma product_all (q : ℕ) (hq : q ≠ 0) (ξ : R) (hξ : IsPrimitiveRoot ξ q)
    (F : R⟦X⟧) [DecidableEq R] :
    orbitProduct q ξ F =
      ∏ t ∈ Polynomial.nthRootsFinset q (1 : R), PowerSeries.rescale t F := by
  letI : NeZero q := ⟨hq⟩
  have e : (Finset.range q).image (fun j => ξ ^ j) = Polynomial.nthRootsFinset q (1 : R) := by
    ext t
    rw [Finset.mem_image, Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hq)]
    constructor
    · rintro ⟨j, _, rfl⟩
      rw [← pow_mul, mul_comm j, pow_mul, hξ.pow_eq_one, one_pow]
    · intro ht
      obtain ⟨j, hj, he⟩ := hξ.eq_pow_of_pow_eq_one ht
      exact ⟨j, Finset.mem_range.mpr hj, he⟩
  have hi : Set.InjOn (fun j => ξ ^ j) (↑(Finset.range q) : Set ℕ) := by
    intro i hi j hj h
    exact hξ.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  rw [← e, Finset.prod_image hi]
  <;> rfl

theorem independent (q : ℕ) (hq : q ≠ 0) (ξ η : R)
    (hξ : IsPrimitiveRoot ξ q) (hη : IsPrimitiveRoot η q) (F : R⟦X⟧) :
    norm q hq ξ F = norm q hq η F := by
  classical
  rw [norm, norm, product_all q hq ξ hξ, product_all q hq η hη]

theorem galois (q : ℕ) (hq : q ≠ 0) (ξ : R) (hξ : IsPrimitiveRoot ξ q)
    (φ : R ≃+* R) (F : R⟦X⟧) :
    PowerSeries.map φ.toRingHom (norm q hq ξ F) =
      norm q hq ξ (PowerSeries.map φ.toRingHom F) := by
  rw [changeRing]
  exact independent q hq _ _ (hξ.map_of_injective φ.injective) hξ _

end Formal

section Analytic

open Complex

def Sums (t : ℂ) (F : ℂ⟦X⟧) (a : ℂ) : Prop :=
  HasSum (fun n => PowerSeries.coeff n F * t ^ n) a

private lemma Sums.mul {t : ℂ} {F G : ℂ⟦X⟧} {a b : ℂ}
    (ha : Sums t F a) (hb : Sums t G b) :
    Sums t (F * G) (a * b) := by
  let u := fun n => PowerSeries.coeff n F * t ^ n
  let v := fun n => PowerSeries.coeff n G * t ^ n
  change HasSum u a at ha
  change HasSum v b at hb
  have he : (fun n => PowerSeries.coeff n (F * G) * t ^ n) =
      (fun n : ℕ => ∑ s ∈ Finset.HasAntidiagonal.antidiagonal n, u s.1 * v s.2) := by
    funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro s hs
    dsimp only [u, v]
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hs, pow_add, mul_mul_mul_comm]
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm
    ha.summable.norm hb.summable.norm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.summable.norm
    hb.summable.norm, ha.tsum_eq, hb.tsum_eq] at h
  rwa [Sums, he]

private lemma sums_one (t : ℂ) : Sums t 1 1 := by
  have h := hasSum_single (f := fun n : ℕ => PowerSeries.coeff n (1 : ℂ⟦X⟧) * t ^ n) 0
    (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn, zero_mul])
  simpa [Sums, PowerSeries.coeff_one] using h

private lemma sums_product (t : ℂ) (U : ℕ → ℂ⟦X⟧) (f : ℕ → ℂ) (s : Finset ℕ)
    (h : ∀ j ∈ s, Sums t (U j) (f j)) :
    Sums t (∏ j ∈ s, U j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using sums_one t
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma sums_expand (q : ℕ) (hq : q ≠ 0) (t : ℂ) (F : ℂ⟦X⟧) (a : ℂ) :
    Sums t (PowerSeries.expand q hq F) a ↔ Sums (t^q) F a := by
  let H := fun n => PowerSeries.coeff n (PowerSeries.expand q hq F) * t ^ n
  have hi : Function.Injective (fun n : ℕ => q * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) h
  have hz : ∀ n ∉ Set.range (fun m : ℕ => q * m), H n = 0 := by
    intro n hn
    have h : ¬ q ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    dsimp only [H]
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h, zero_mul]
  have he : (H ∘ (fun n : ℕ => q * n)) = fun n => PowerSeries.coeff n F * (t ^ q) ^ n := by
    funext n
    simp only [Function.comp_apply, H, PowerSeries.coeff_expand_mul, pow_mul]
  change HasSum H a ↔ HasSum (fun n => PowerSeries.coeff n F * (t ^ q) ^ n) a
  rw [← hi.hasSum_iff hz, he]

private lemma sums_rescale (ξ t : ℂ) (F : ℂ⟦X⟧) (a : ℂ)
    (h : Sums (ξ * t) F a) : Sums t (PowerSeries.rescale ξ F) a := by
  have e : (fun n => PowerSeries.coeff n (PowerSeries.rescale ξ F) * t ^ n) =
      (fun n => PowerSeries.coeff n F * (ξ * t)^n) := by
    funext n
    rw [PowerSeries.coeff_rescale, mul_pow]
    ring
  rwa [Sums, e]

def parameter (z : ℍ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))

def AtInfinity (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im → Sums (parameter z) F (f z)

def alpha (q : ℕ) (j : Fin (q+1)) (z : ℍ) : ℍ :=
  if j.val = q then ofComplex ((q : ℂ) * (z : ℂ))
  else ofComplex (((z : ℂ) + (j.val : ℂ)) / (q : ℂ))

def analyticNorm (q : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∏ j : Fin (q+1), f (alpha q j z)

private lemma analyticNorm_eq (q : ℕ) (f : ℍ → ℂ) (z : ℍ) :
    analyticNorm q f z = f (ofComplex ((q : ℂ) * (z : ℂ))) *
    ∏ j ∈ Finset.range q, f (ofComplex (((z : ℂ) + j) / q)) := by
  rw [analyticNorm, Fin.prod_univ_castSucc, mul_comm]
  simp only [alpha, Fin.val_last, ↓reduceIte, Fin.val_castSucc]
  rw [← Fin.prod_univ_eq_prod_range]
  apply congrArg (fun t => f (ofComplex ((q : ℂ) * (z : ℂ))) * t)
  refine Finset.prod_congr rfl ?_
  intro j _
  rw [if_neg j.isLt.ne]

def root (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

theorem atInfinity_norm (q : ℕ) (hq : q ≠ 0) (f : ℍ → ℂ) (F : ℂ⟦X⟧)
    (hf : AtInfinity f F) :
    AtInfinity (analyticNorm q f) (norm q hq (root q) F) := by
  obtain ⟨C, hC, hF⟩ := hf
  have hpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hge : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have hn : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hξ : IsPrimitiveRoot (root q) q := Complex.isPrimitiveRoot_exp q hq
  refine ⟨q * C, mul_nonneg hpos.le hC, ?_⟩
  intro z hz
  let t := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / q)
  have tpow : parameter z = t ^ q := by
    dsimp only [parameter, t]
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp <;> ring
  let w := ofComplex ((q : ℂ) * (z : ℂ))
  have iw : ((q : ℂ) * (z : ℂ)).im = (q : ℝ) * z.im := by
    simp [Complex.mul_im]
  have ew : (w : ℂ) = (q : ℂ) * (z : ℂ) :=
    congrArg (fun a : ℍ => (a : ℂ)) (ofComplex_apply_of_im_pos
      (show 0 < ((q : ℂ) * (z : ℂ)).im by rw [iw]; exact mul_pos hpos z.im_pos))
  have hw : C < w.im := by
    change C < (w : ℂ).im
    rw [ew, iw]
    exact lt_of_le_of_lt (le_mul_of_one_le_left hC hge)
      (hz.trans_le (le_mul_of_one_le_left z.im_pos.le hge))
  have hpw : parameter w = (t ^ q) ^ q := by
    rw [← tpow]
    dsimp only [parameter]
    rw [ew, ← Complex.exp_nat_mul]
    congr 1
    ring
  have main : Sums t (PowerSeries.expand q hq (PowerSeries.expand q hq F)) (f w) := by
    rw [sums_expand, sums_expand, ← hpw]
    exact hF w hw
  let u := fun j : ℕ => ofComplex (((z : ℂ) + j) / q)
  have translates : Sums t (orbitProduct q (root q) F) (∏ j ∈ Finset.range q, f (u j)) := by
    refine sums_product t (fun j => PowerSeries.rescale (root q ^ j) F)
      (fun j => f (u j)) (Finset.range q) ?_
    intro j _
    have eji : (((z : ℂ) + j) / q).im = z.im / q := by simp
    have ej : (u j : ℂ) = ((z : ℂ) + j) / q :=
      congrArg (fun a : ℍ => (a : ℂ)) (ofComplex_apply_of_im_pos
        (show 0 < (((z : ℂ) + j) / q).im by rw [eji]; exact div_pos z.im_pos hpos))
    have hj : C < (u j).im := by
      change C < (u j : ℂ).im
      rw [ej, eji, lt_div_iff₀ hpos, mul_comm]
      exact hz
    have he : parameter (u j) = root q ^ j * t := by
      dsimp only [parameter, root, t]
      rw [ej, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      ring
    apply sums_rescale
    rw [← he]
    exact hF _ hj
  rw [tpow, ← sums_expand q hq, expandNorm q hq _ hξ, analyticNorm_eq]
  exact main.mul translates

end Analytic

section Holomorphic

open Filter Topology

def Regular (u : ℍ → ℂ) : Prop :=
  AnalyticOnNhd ℂ (fun z : ℂ => u (ofComplex z)) {z : ℂ | 0 < z.im}

def Nonvanishing (u : ℍ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im → u z ≠ 0

def CuspGrowth (u : ℍ → ℂ) : Prop :=
  ∀ g : GL (Fin 2) ℚ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im →
    ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (C * z.im)

private lemma regular_alpha (q : ℕ) (hq : q ≠ 0) (j : Fin (q+1))
    (u : ℍ → ℂ) (hu : Regular u) : Regular (fun z => u (alpha q j z)) := by
  intro z hz
  change 0 < z.im at hz
  have hp : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have ev : ∀ᶠ w : ℂ in 𝓝 z, 0 < w.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  by_cases hj : j.val = q
  · let a := fun w : ℂ => (q : ℂ) * w
    have ha : AnalyticAt ℂ a z := analyticAt_const.mul analyticAt_id
    have hz' : 0 < (a z).im := by simpa [a, Complex.mul_im] using mul_pos hp hz
    apply ((hu (a z) hz').comp ha).congr
    filter_upwards [ev] with w hw
    have he : ((ofComplex w : ℍ) : ℂ) = w :=
      congrArg (fun t : ℍ => (t : ℂ)) (ofComplex_apply_of_im_pos hw)
    simp only [Function.comp_apply, alpha, hj, if_true, if_false, he, a]
  · let a := fun w : ℂ => (w + (j.val : ℂ)) / (q : ℂ)
    have ha : AnalyticAt ℂ a z := (analyticAt_id.add analyticAt_const).div_const
    have hz' : 0 < (a z).im := by simpa [a] using div_pos hz hp
    apply ((hu (a z) hz').comp ha).congr
    filter_upwards [ev] with w hw
    have he : ((ofComplex w : ℍ) : ℂ) = w :=
      congrArg (fun t : ℍ => (t : ℂ)) (ofComplex_apply_of_im_pos hw)
    simp only [Function.comp_apply, alpha, hj, if_true, if_false, he, a]

theorem regular_norm (q : ℕ) (hq : q ≠ 0) (u : ℍ → ℂ) (hu : Regular u) :
    Regular (analyticNorm q u) := by
  intro z hz
  have h (s : Finset (Fin (q+1))) :
      AnalyticAt ℂ (fun w => ∏ j ∈ s, u (alpha q j (ofComplex w))) z := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact analyticAt_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (regular_alpha q hq i u hu z hz).mul ih
  exact h Finset.univ

theorem nonvanishing_norm (q : ℕ) (hq : q ≠ 0) (u : ℍ → ℂ) (hu : Nonvanishing u) :
    Nonvanishing (analyticNorm q u) := by
  obtain ⟨C, hC, hu⟩ := hu
  have hp : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hge : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  refine ⟨q * C, mul_nonneg hp.le hC, ?_⟩
  intro z hz
  unfold analyticNorm
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  apply hu
  unfold alpha
  split
  · have h : C < ((q : ℂ) * (z : ℂ)).im := by
      have he : C < (q : ℝ) * z.im :=
        lt_of_le_of_lt (le_mul_of_one_le_left hC hge)
          (hz.trans_le (le_mul_of_one_le_left z.im_pos.le hge))
      simpa [Complex.mul_im] using he
    rw [ofComplex_apply_of_im_pos (hC.trans_lt h)]
    exact h
  · have h : C < (((z : ℂ) + (j.val : ℂ)) / q).im := by
      simp only [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      rw [lt_div_iff₀ hp, mul_comm]
      exact hz
    rw [ofComplex_apply_of_im_pos (hC.trans_lt h)]
    exact h

private lemma rational_alpha (q : ℕ) (hq : q ≠ 0) (j : Fin (q+1)) :
    ∃ g : GL (Fin 2) ℚ, ∀ z : ℍ,
      alpha q j z = Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z := by
  let A : Matrix (Fin 2) (Fin 2) ℚ :=
    if j.val = q then !![(q:ℚ), 0; 0, 1] else !![1, (j.val:ℚ); 0, (q:ℚ)]
  have hd : A.det = q := by
    unfold A
    split <;> simp [Matrix.det_fin_two_of]
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero A
    (by rw [hd]; exact Nat.cast_ne_zero.mpr hq)
  let B := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g
  have hv : B.val = (Rat.castHom ℝ).mapMatrix A := rfl
  have hp : 0 < B.det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hv, ← RingHom.map_det, hd, map_natCast]
    exact_mod_cast Nat.pos_of_ne_zero hq
  refine ⟨g, ?_⟩
  intro z
  change alpha q j z = B • z
  have entry (i k : Fin 2) : B i k = (A i k : ℝ) := rfl
  rw [← ofComplex_apply (B • z), coe_smul_of_det_pos hp]
  by_cases hj : j.val = q <;> simp [alpha, num, denom, entry, A, hj]

private lemma growth_mul {u v : ℍ → ℂ} (hu : CuspGrowth u) (hv : CuspGrowth v) :
    CuspGrowth (fun z => u z * v z) := by
  intro g
  obtain ⟨C, hC, hc⟩ := hu g
  obtain ⟨D, hD, hd⟩ := hv g
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro z hz
  rw [_root_.norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hc z (by linarith)) (hd z (by linarith))
    (norm_nonneg _) (Real.exp_pos _).le

theorem growth_norm (q : ℕ) (hq : q ≠ 0) (u : ℍ → ℂ) (hu : CuspGrowth u) :
    CuspGrowth (analyticNorm q u) := by
  have hα (j : Fin (q+1)) : CuspGrowth (fun z => u (alpha q j z)) := by
    obtain ⟨a, ha⟩ := rational_alpha q hq j
    intro b
    obtain ⟨C, hC, hc⟩ := hu (a*b)
    refine ⟨C, hC, ?_⟩
    intro z hz
    simpa only [ha, map_mul, mul_smul] using hc z hz
  have h (s : Finset (Fin (q+1))) : CuspGrowth (fun z => ∏ j ∈ s, u (alpha q j z)) := by
    induction s using Finset.induction_on with
    | empty =>
      intro g
      exact ⟨0, le_rfl, fun z _ => by simp⟩
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact growth_mul (hα i) ih
  exact h Finset.univ

end Holomorphic

section Characters

open Filter Topology

variable {m l : ℕ} [NeZero l]

def Multiplier (x : Gamma0 m → ZMod l) (u : ℍ → ℂ) : Prop :=
  ∀ (a : Gamma0 m) (z : ℍ), u ((a : SL(2, ℤ)) • z) = root l ^ (x a).val * u z

def Represents (x : Gamma0 m → ZMod l) (F : ℂ⟦X⟧) : Prop :=
  ∃ u : ℍ → ℂ, Regular u ∧ Nonvanishing u ∧ CuspGrowth u ∧
    AtInfinity (fun z => u z ^ l) F ∧ Multiplier x u

private lemma root_primitive : IsPrimitiveRoot (root l) l :=
  Complex.isPrimitiveRoot_exp l (NeZero.ne l)

private lemma exponent_sum {J : Type*} (s : Finset J) (v : J → ZMod l) :
    (∏ j ∈ s, root l ^ (v j).val) = root l ^ (∑ j ∈ s, v j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← pow_add]
    apply pow_eq_pow_of_modEq _ (root_primitive (l := l)).pow_eq_one
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add, ZMod.natCast_zmod_val]

private lemma root_inj {x y : ZMod l} (h : root l ^ x.val = root l ^ y.val) : x = y :=
  ZMod.val_injective l (root_primitive.pow_inj x.val_lt y.val_lt h)

private lemma high (C : ℝ) (hC : 0 ≤ C) : ∃ z : ℍ, C < z.im := by
  refine ⟨⟨⟨0, C + 1⟩, by change 0 < C + 1; linarith⟩, ?_⟩
  change C < C + 1
  linarith

private lemma proportional {u v : ℍ → ℂ} {F : ℂ⟦X⟧}
    (hu : Regular u) (hv : Regular v) (hv' : Nonvanishing v)
    (hf : AtInfinity (fun z => u z ^ l) F) (hg : AtInfinity (fun z => v z ^ l) F) :
    ∃ c : ℂ, ∀ z : ℍ, u z = c * v z := by
  obtain ⟨A, hA, h₁⟩ := hf
  obtain ⟨B, _, h₂⟩ := hg
  obtain ⟨C, _, h₃⟩ := hv'
  let D := max A (max B C)
  have hd : 0 ≤ D := hA.trans (le_max_left _ _)
  obtain ⟨a, ha⟩ := high D hd
  have hp : ∀ᶠ w : ℂ in 𝓝[≠] (a : ℂ),
      ∃ j : Fin l, u (ofComplex w) = root l ^ j.val * v (ofComplex w) := by
    have ev : ∀ᶠ w : ℂ in 𝓝 (a : ℂ), D < w.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds ha
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds ev] with w hw
    let z := ofComplex w
    have hz : D < z.im := by
      dsimp only [z]
      rw [ofComplex_apply_of_im_pos (hd.trans_lt hw)]
      exact hw
    obtain ⟨ha', hb', hc'⟩ := (show A < z.im ∧ B < z.im ∧ C < z.im by
      simpa only [D, max_lt_iff] using hz)
    have eq : u z ^ l = v z ^ l := HasSum.unique (h₁ z ha') (h₂ z hb')
    have hvz := h₃ z hc'
    have he : (u z / v z)^l = 1 := by rw [div_pow, eq, div_self (pow_ne_zero _ hvz)]
    obtain ⟨j, hj, hej⟩ := root_primitive.eq_pow_of_pow_eq_one he
    exact ⟨⟨j, hj⟩, (div_eq_iff hvz).mp hej.symm⟩
  obtain ⟨j, hj⟩ := Filter.frequently_exists.mp hp.frequently
  let c := root l ^ j.val
  have hc : AnalyticOnNhd ℂ (fun w : ℂ => c * v (ofComplex w)) {w : ℂ | 0 < w.im} :=
    fun w hw => analyticAt_const.mul (hv w hw)
  have connected : IsPreconnected {w : ℂ | 0 < w.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have h := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hu hc connected
    (show (a : ℂ) ∈ {w : ℂ | 0 < w.im} from a.im_pos) hj
  refine ⟨c, fun z => ?_⟩
  simpa only [ofComplex_apply] using
    h (show (z : ℂ) ∈ {w : ℂ | 0 < w.im} from z.im_pos)

theorem unique {x y : Gamma0 m → ZMod l} {F : ℂ⟦X⟧}
    (hx : Represents x F) (hy : Represents y F) : x = y := by
  obtain ⟨u, hu, ⟨C, hC, hnu⟩, _, hf, hm⟩ := hx
  obtain ⟨v, hv, hnv, _, hg, hn⟩ := hy
  obtain ⟨c, hc⟩ := proportional hu hv hnv hf hg
  obtain ⟨z, hz⟩ := high C hC
  funext a
  apply root_inj
  apply mul_right_cancel₀ (hnu z hz)
  unfold Multiplier at hm hn
  rw [← hm, hc, hc z, hn]
  ring

theorem transfer {x : Gamma0 m → ZMod l} {u : ℍ → ℂ} (hu : Multiplier x u)
    (q : ℕ) (a : Gamma0 m) (s : Equiv.Perm (Fin (q+1))) (d : Fin (q+1) → Gamma0 m)
    (hd : ∀ j z, alpha q j ((a : SL(2, ℤ)) • z) =
      (d j : SL(2, ℤ)) • alpha q (s j) z) (z : ℍ) :
    analyticNorm q u ((a : SL(2, ℤ)) • z) =
      root l ^ (∑ j, x (d j)).val * analyticNorm q u z := by
  unfold analyticNorm
  unfold Multiplier at hu
  simp_rw [hd, hu]
  rw [Finset.prod_mul_distrib, exponent_sum _ (fun j => x (d j)),
    Equiv.prod_comp s (fun j => u (alpha q j z))]

theorem norm_represents {x y : Gamma0 m → ZMod l} {F : ℂ⟦X⟧}
    (hf : Represents x F) (q : ℕ) (hq : q ≠ 0)
    (ht : ∀ a : Gamma0 m, ∃ (s : Equiv.Perm (Fin (q+1))) (d : Fin (q+1) → Gamma0 m),
      (∀ j z, alpha q j ((a : SL(2, ℤ)) • z) = (d j : SL(2, ℤ)) • alpha q (s j) z) ∧
      y a = ∑ j, x (d j)) :
    Represents y (norm q hq (root q) F) := by
  obtain ⟨u, hu, hn, hg, hx, hm⟩ := hf
  refine ⟨analyticNorm q u, regular_norm q hq u hu, nonvanishing_norm q hq u hn,
    growth_norm q hq u hg, ?_, ?_⟩
  · have hp : (fun z => analyticNorm q u z ^ l) = analyticNorm q (fun z => u z ^ l) := by
      funext z
      simp only [analyticNorm, Finset.prod_pow]
    rw [hp]
    exact atInfinity_norm q hq _ _ hx
  · intro a z
    obtain ⟨s, d, hd, ha⟩ := ht a
    rw [ha]
    exact transfer hm q a s d hd z

end Characters

namespace HeckeCosets

open CongruenceSubgroup UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev IMat := Matrix (Fin 2) (Fin 2) ℤ

private def repMat (q : ℕ) (j : Fin (q + 1)) : IMat :=
  if j.val = q then !![(q : ℤ), 0; 0, 1] else !![1, (j.val : ℤ); 0, (q : ℤ)]

private theorem det_repMat (q : ℕ) (j : Fin (q + 1)) : (repMat q j).det = q := by
  unfold repMat
  split <;> simp [Matrix.det_fin_two]

private theorem repMat_lower (q : ℕ) (j : Fin (q + 1)) : repMat q j 1 0 = 0 := by
  unfold repMat
  split <;> rfl

-- Modulo q the first column either vanishes or spans both columns.
private theorem factor_prime (q : ℕ) (hq : q.Prime) (A : IMat) (hd : A.det = q) :
    ∃ (j : Fin (q + 1)) (B : IMat), A = B * repMat q j := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  by_cases hz : (A 0 0 : ZMod q) = 0 ∧ (A 1 0 : ZMod q) = 0
  · obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz.1
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz.2
    refine ⟨Fin.last q, !![u, A 0 1; v, A 1 1], ?_⟩
    apply Matrix.ext
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [repMat, Matrix.mul_apply, Fin.sum_univ_two, hu, hv, mul_comm]
  have hd' : (A 0 0 : ZMod q) * A 1 1 = (A 0 1 : ZMod q) * A 1 0 := by
    simpa only [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, sub_eq_zero] using congrArg (fun z : ℤ => (z : ZMod q)) hd
  obtain ⟨t, ht, ht'⟩ : ∃ t : ZMod q, (A 0 1 : ZMod q) = (A 0 0 : ZMod q) * t ∧
      (A 1 1 : ZMod q) = (A 1 0 : ZMod q) * t := by
    by_cases ha : (A 0 0 : ZMod q) = 0
    · have hc : (A 1 0 : ZMod q) ≠ 0 := fun h => hz ⟨ha, h⟩
      refine ⟨(A 1 1 : ZMod q) / A 1 0, ?_, (mul_div_cancel₀ _ hc).symm⟩
      rw [← mul_div_assoc, eq_div_iff hc, hd']
    · refine ⟨(A 0 1 : ZMod q) / A 0 0, (mul_div_cancel₀ _ ha).symm, ?_⟩
      rw [← mul_div_assoc, eq_div_iff ha, mul_comm _ (A 0 0 : ZMod q), hd', mul_comm]
  have liftRow (i : Fin 2) (hi : (A i 1 : ZMod q) = (A i 0 : ZMod q) * t) :
      ∃ u : ℤ, A i 1 = A i 0 * t.val + u * q := by
    have hdiv : (q : ℤ) ∣ A i 1 - A i 0 * t.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [ZMod.natCast_zmod_val, hi]
    obtain ⟨u, hu⟩ := hdiv
    exact ⟨u, by rw [mul_comm u, add_comm]; exact sub_eq_iff_eq_add.mp hu⟩
  obtain ⟨u, hu⟩ := liftRow 0 ht
  obtain ⟨v, hv⟩ := liftRow 1 ht'
  refine ⟨⟨t.val, Nat.lt_succ_of_lt t.val_lt⟩, !![A 0 0, u; A 1 0, v], ?_⟩
  apply Matrix.ext
  intro i k
  fin_cases i <;> fin_cases k <;>
    simp [repMat, ne_of_lt t.val_lt, Matrix.mul_apply, Fin.sum_univ_two, hu, hv]

private theorem unique_repMat (q : ℕ) (hq : q.Prime) (i j : Fin (q + 1)) (B : IMat)
    (hb : repMat q i = B * repMat q j) : i = j := by
  letI : Fact q.Prime := ⟨hq⟩
  have entry (r s : Fin 2) := congrArg (fun A : IMat => (A r s : ZMod q)) hb
  by_cases hi : i.val = q
  · by_cases hj : j.val = q
    · exact Fin.ext (hi.trans hj.symm)
    have hc : (B 1 0 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two] using (entry 1 0).symm
    have he : (1 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, hc, ZMod.natCast_self]
        using entry 1 1
    exact (one_ne_zero he).elim
  by_cases hj : j.val = q
  · have he : (1 : ZMod q) = 0 := by
      simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_self]
        using entry 0 0
    exact (one_ne_zero he).elim
  have ha : (B 0 0 : ZMod q) = 1 := by
    simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two] using (entry 0 0).symm
  have he : (i.val : ZMod q) = (j.val : ZMod q) := by
    simpa [repMat, hi, hj, Matrix.mul_apply, Fin.sum_univ_two, ha, ZMod.natCast_self]
      using entry 0 1
  have hi' : i.val < q := by omega
  have hj' : j.val < q := by omega
  apply Fin.ext
  simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val he

private theorem translate_repMat (m q : ℕ) (hq : q.Prime) (h : ¬ q ∣ m) (a : Gamma0 m)
    (j : Fin (q + 1)) :
    ∃ (k : Fin (q + 1)) (b : Gamma0 m), repMat q j * a.val.val = b.val.val * repMat q k := by
  have hd : (repMat q j * a.val.val).det = q := by
    rw [Matrix.det_mul, det_repMat, a.val.property, mul_one]
  obtain ⟨k, B, hb⟩ := factor_prime q hq _ hd
  have hB : B.det = 1 := by
    rw [hb, Matrix.det_mul, det_repMat] at hd
    exact mul_right_cancel₀ (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0)
      (hd.trans (one_mul _).symm)
  have ha : (a.val.val 1 0 : ZMod m) = 0 := Gamma0_mem.mp a.property
  have hz : (B 1 0 : ZMod m) * (repMat q k 0 0 : ZMod m) = 0 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, repMat_lower, Int.cast_add,
      Int.cast_mul, Int.cast_zero, ha, mul_zero, zero_mul, add_zero] using
      congrArg (fun M : IMat => (M 1 0 : ZMod m)) hb.symm
  have hu : IsUnit (repMat q k 0 0 : ZMod m) := by
    by_cases hk : k.val = q
    · simpa [repMat, hk] using ZMod.isUnit_prime_of_not_dvd hq h
    · simp [repMat, hk]
  refine ⟨k, ⟨⟨B, hB⟩, Gamma0_mem.mpr ?_⟩, hb⟩
  exact hu.mul_left_eq_zero.mp hz

private theorem perm (m q : ℕ) (hq : q.Prime) (h : ¬ q ∣ m) (a : Gamma0 m) :
    ∃ (σ : Equiv.Perm (Fin (q+1))) (δ : Fin (q+1) → Gamma0 m),
      (∀ j, repMat q j * a.val.val = (δ j).val.val * repMat q (σ j)) ∧
      ∀ j z, alpha q j ((a : SL(2, ℤ)) • z) = (δ j : SL(2, ℤ)) • alpha q (σ j) z := by
  choose f δ hδ using translate_repMat m q hq h a
  have hinj : Function.Injective f := by
    intro i j hij
    let B : IMat := (δ i).val.val * ((δ j).val⁻¹).val
    have hd : B * (δ j).val.val = (δ i).val.val := by
      change ((δ i).val * (δ j).val⁻¹ * (δ j).val).val = _
      rw [inv_mul_cancel_right]
    have ha : a.val.val * (a.val⁻¹).val = (1 : IMat) := by
      change (a.val * a.val⁻¹).val = _
      rw [mul_inv_cancel]
      rfl
    have he : repMat q i * a.val.val = B * (repMat q j * a.val.val) := by
      rw [hδ i, hδ j, hij, ← mul_assoc, hd]
    apply unique_repMat q hq i j B
    calc
      repMat q i = repMat q i * a.val.val * (a.val⁻¹).val := by rw [mul_assoc, ha, mul_one]
      _ = B * repMat q j := by rw [he, mul_assoc B (repMat q j * a.val.val), mul_assoc (repMat q j), ha, mul_one]
  let φ : IMat →+* Matrix (Fin 2) (Fin 2) ℝ := (algebraMap ℤ ℝ).mapMatrix
  have hpos (i : Fin (q + 1)) : 0 < (φ (repMat q i)).det := by
    unfold φ
    rw [← RingHom.map_det, det_repMat, map_natCast]
    exact Nat.cast_pos.mpr hq.pos
  let G (i : Fin (q + 1)) : GL (Fin 2) ℝ :=
    GeneralLinearGroup.mkOfDetNeZero (φ (repMat q i)) (hpos i).ne'
  have act (i : Fin (q + 1)) (z : ℍ) : alpha q i z = G i • z := by
    have hp : 0 < (G i).det.val := hpos i
    have coeff (r s : Fin 2) : G i r s = (repMat q i r s : ℝ) := rfl
    rw [← ofComplex_apply (G i • z), coe_smul_of_det_pos hp]
    by_cases hi : i.val = q <;> simp [alpha, num, denom, coeff, repMat, hi]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), δ, hδ, ?_⟩
  intro j z
  have hg : G j * SpecialLinearGroup.mapGL ℝ a.val =
      SpecialLinearGroup.mapGL ℝ (δ j).val * G (f j) := by
    apply Units.ext
    have he := congrArg φ (hδ j)
    rw [map_mul, map_mul] at he
    exact he
  rw [act, act]
  change G j • (SpecialLinearGroup.mapGL ℝ a.val • z) =
    SpecialLinearGroup.mapGL ℝ (δ j).val • (G (f j) • z)
  rw [← mul_smul, ← mul_smul, hg]

private lemma factor_unique {m q : ℕ} (hq : q.Prime) {i j : Fin (q+1)} {a b : Gamma0 m}
    (he : a.val.val * repMat q i = b.val.val * repMat q j) : i = j ∧ a = b := by
  have hu : (a.val⁻¹).val * a.val.val = (1 : IMat) := by
    change (a.val⁻¹ * a.val).val = _
    rw [inv_mul_cancel]
    rfl
  have hi : i = j := by
    apply unique_repMat q hq i j ((a.val⁻¹).val * b.val.val)
    rw [mul_assoc, ← he, ← mul_assoc, hu, one_mul]
  subst j
  refine ⟨rfl, ?_⟩
  have e := congrArg (fun A : IMat => A * (repMat q i).adjugate) he
  have hs : (q : ℤ) • a.val.val = (q : ℤ) • b.val.val := by
    simpa only [mul_assoc, Matrix.mul_adjugate, det_repMat, mul_smul_comm, mul_one] using e
  apply Subtype.ext
  apply Subtype.ext
  apply Matrix.ext
  intro r s
  have hx : (q : ℤ) * a.val.val r s = (q : ℤ) * b.val.val r s :=
    congrArg (fun A : IMat => A r s) hs
  exact mul_left_cancel₀ (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0) hx

/-- The exact matrix representatives give a cocycle before passage to the
action on the upper half-plane. This retains integral liftability. -/
theorem cocycle (m q : ℕ) (hq : q.Prime) (hm : ¬ q ∣ m) :
    ∃ (s : Gamma0 m → Equiv.Perm (Fin (q+1))) (d : Gamma0 m → Fin (q+1) → Gamma0 m),
      (∀ (a : Gamma0 m) j z, alpha q j ((a : SL(2, ℤ)) • z) =
        (d a j : SL(2, ℤ)) • alpha q (s a j) z) ∧
      ∀ a b j, s (a*b) j = s b (s a j) ∧ d (a*b) j = d a j * d b (s a j) := by
  choose s d hsd using perm m q hq hm
  have fact (a : Gamma0 m) := (hsd a).1
  refine ⟨s, d, fun a => (hsd a).2, ?_⟩
  intro a b j
  apply factor_unique hq
  rw [← fact (a*b) j]
  change repMat q j * (a.val.val * b.val.val) =
    ((d a j).val.val * (d b (s a j)).val.val) * repMat q (s b (s a j))
  rw [← mul_assoc, fact a j, mul_assoc, fact b (s a j), ← mul_assoc]

end HeckeCosets

section Action

variable {m l : ℕ} [NeZero l]

private lemma integral_action (X : AddSubgroup (Gamma0 m → ZMod l))
    (hX : ∀ x, x ∈ X ↔ ∃ a : Gamma0 m → ℤ,
      (∀ g h, a (g*h) = a g + a h) ∧ ∀ g, x g = (a g : ZMod l))
    (q : ℕ) (hq : q.Prime) (hm : ¬ q ∣ m) :
    ∃ N : X →+ X, ∀ (x : X) (a : Gamma0 m),
      ∃ (s : Equiv.Perm (Fin (q+1))) (d : Fin (q+1) → Gamma0 m),
        (∀ j z, alpha q j ((a : SL(2, ℤ)) • z) = (d j : SL(2, ℤ)) • alpha q (s j) z) ∧
        (N x).val a = ∑ j, x.val (d j) := by
  obtain ⟨s, d, ha, hc⟩ := HeckeCosets.cocycle m q hq hm
  let T := fun (x : X) (a : Gamma0 m) => ∑ j, x.val (d a j)
  have belongs (x : X) : T x ∈ X := by
    obtain ⟨u, hu, he⟩ := (hX x.val).mp x.property
    refine (hX _).mpr ⟨fun a => ∑ j, u (d a j), ?_, ?_⟩
    · intro a b
      simp only [show ∀ j, d (a*b) j = d a j * d b (s a j) from fun j => (hc a b j).2,
        hu, Finset.sum_add_distrib]
      rw [Equiv.sum_comp (s a) (fun j => u (d b j))]
    · intro a
      simp only [T, he, Int.cast_sum]
  let N : X →+ X :=
    { toFun := fun x => ⟨T x, belongs x⟩
      map_zero' := by
        apply Subtype.ext
        funext a
        change (∑ _j : Fin (q+1), (0 : ZMod l)) = 0
        simp
      map_add' := by
        intro x y
        apply Subtype.ext
        funext a
        change (∑ j, (x.val (d a j) + y.val (d a j))) = T x a + T y a
        exact Finset.sum_add_distrib }
  exact ⟨N, fun _ a => ⟨s a, d a, ha a, rfl⟩⟩

/-- A Hecke norm for all the characters and all representatives.
The conjugating coefficient map is arbitrary. It need not fix the q-th
roots of unity and the prime q can equal l. -/
theorem action (X : AddSubgroup (Gamma0 m → ZMod l))
    (hX : ∀ x, x ∈ X ↔ ∃ a : Gamma0 m → ℤ,
      (∀ g h, a (g*h) = a g + a h) ∧ ∀ g, x g = (a g : ZMod l))
    (K : Type) [Field K] (ι : K →+* ℂ)
    (U : X → PowerSeries K) (hU : ∀ x : X, Represents x.val (PowerSeries.map ι (U x)))
    (q : ℕ) (hq : q.Prime) (hm : ¬ q ∣ m) (ξ : K) (hξ : IsPrimitiveRoot ξ q) :
    ∃ (N : X →+ X) (T : PowerSeries K →* PowerSeries K),
      (∀ F, let E := PowerSeries.expand q hq.ne_zero (R := K)
        E (T F) = E (E F) * ∏ j ∈ Finset.range q, PowerSeries.rescale (ξ ^ j) F) ∧
      (∀ (x : X) (F : PowerSeries K), Represents x.val (PowerSeries.map ι F) →
        Represents (N x).val (PowerSeries.map ι (T F))) ∧
      (∀ (r : X → X) (g : K ≃+* K),
        (∀ (x : X) (F : PowerSeries K), Represents x.val (PowerSeries.map ι F) →
          Represents (r x).val (PowerSeries.map ι (PowerSeries.map g.toRingHom F))) →
        ∀ x, r (N x) = N (r x)) ∧
      ∀ (x : X) (a : Gamma0 m) (s : Equiv.Perm (Fin (q+1))) (d : Fin (q+1) → Gamma0 m),
        (∀ j z, alpha q j ((a : SL(2, ℤ)) • z) = (d j : SL(2, ℤ)) • alpha q (s j) z) →
        (N x).val a = ∑ j, x.val (d j) := by
  obtain ⟨N, hN⟩ := integral_action X hX q hq hm
  let T : PowerSeries K →* PowerSeries K :=
    { toFun := norm q hq.ne_zero ξ
      map_one' := norm_one q hq.ne_zero ξ hξ
      map_mul' := norm_mul q hq.ne_zero ξ hξ }
  have compat (x : X) (F : PowerSeries K) (hf : Represents x.val (PowerSeries.map ι F)) :
      Represents (N x).val (PowerSeries.map ι (T F)) := by
    change Represents _ (PowerSeries.map ι (norm q hq.ne_zero ξ F))
    rw [changeRing, independent q hq.ne_zero (ι ξ) (root q) (hξ.map_of_injective ι.injective)
      (Complex.isPrimitiveRoot_exp q hq.ne_zero)]
    exact norm_represents hf q hq.ne_zero (hN x)
  refine ⟨N, T, expandNorm q hq.ne_zero ξ hξ, compat, ?_, ?_⟩
  · intro r g hr x
    have a := hr (N x) (T (U x)) (compat x _ (hU x))
    have e : PowerSeries.map g.toRingHom (T (U x)) = T (PowerSeries.map g.toRingHom (U x)) :=
      galois q hq.ne_zero ξ hξ g (U x)
    rw [e] at a
    apply Subtype.ext
    exact unique a (compat (r x) _ (hr x _ (hU x)))
  · intro x a s d hd
    obtain ⟨s', d', hd', e⟩ := hN x a
    obtain ⟨u, _, hn, _, _, hu⟩ := hU x
    obtain ⟨C, hC, hc⟩ := nonvanishing_norm q hq.ne_zero u hn
    obtain ⟨z, hz⟩ := high C hC
    rw [e]
    apply root_inj
    apply mul_right_cancel₀ (hc z hz)
    exact (transfer hu q a s' d' hd' z).symm.trans (transfer hu q a s d hd z)

end Action

end KummerHecke

end

open scoped PowerSeries MatrixGroups
open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

set_option maxHeartbeats 1100000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro m l _ K _ ι X R hX reps q hq hm ⟨ξ, hξ⟩
  choose U hU using reps
  obtain ⟨N, T, hT, compat, commutes, value⟩ :=
    KummerHecke.action X hX K ι U hU q hq hm ξ hξ
  refine ⟨⇑N, commutes, value, ?_⟩
  intro A _ _ j hj t ht x F hf
  let V := KummerHecke.norm q hq.ne_zero t F
  have eq : PowerSeries.map j V = T (PowerSeries.map j F) := by
    unfold V
    rw [KummerHecke.changeRing, KummerHecke.independent q hq.ne_zero (j t) ξ
      (ht.map_of_injective hj) hξ]
    apply KummerHecke.expand_injective q hq.ne_zero
    exact (KummerHecke.expandNorm q hq.ne_zero ξ hξ _).trans (hT _).symm
  refine ⟨V, ?_, KummerHecke.expandNorm q hq.ne_zero t ht F⟩
  rw [eq]
  exact compat x _ hf

import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Holomorphic Kummer representatives of liftable characters

An absolutely convergent average of products of two Eisenstein summands
has the required multiplier. Dominated convergence at i ensures a nonzero
average in some weight. For m > 1 the modular unit Δ(mz)/Δ(z) clears the
pole at infinity. The Petersson bound for Δ controls the remaining cusps.
In level one the integral lift kills both generators, so the constant
function suffices.
-/

noncomputable section
namespace A1Kummer

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open EisensteinSeries Filter Topology Function Set
open scoped MatrixGroups Manifold

variable {m l : ℕ} [NeZero l] {ζ : ℂ}

def Liftable (u : Gamma0 m → ZMod l) : Prop :=
  ∃ a : Gamma0 m → ℤ, (∀ g h, a (g * h) = a g + a h) ∧ ∀ g, u g = (a g : ZMod l)

def phase (ζ : ℂ) (x : ZMod l) : ℂ := ζ ^ x.val

lemma phase_add (hζ : IsPrimitiveRoot ζ l) (x y : ZMod l) :
    phase ζ (x + y) = phase ζ x * phase ζ y := by
  unfold phase
  rw [← pow_add]
  apply pow_eq_pow_of_modEq _ hζ.pow_eq_one
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simp only [Nat.cast_add, ZMod.natCast_zmod_val]

lemma phase_pow (hζ : IsPrimitiveRoot ζ l) (x : ZMod l) : phase ζ x ^ l = 1 := by
  rw [phase, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

lemma phase_norm (hζ : IsPrimitiveRoot ζ l) (x : ZMod l) : ‖phase ζ x‖ = 1 := by
  rw [phase, norm_pow, hζ.norm'_eq_one (NeZero.ne l), one_pow]

lemma phase_ne (hζ : IsPrimitiveRoot ζ l) (x : ZMod l) : phase ζ x ≠ 0 := by
  exact norm_ne_zero_iff.mp (by rw [phase_norm hζ]; exact one_ne_zero)

variable {u : Gamma0 m → ZMod l}

lemma Liftable.add (hu : Liftable u) (g h : Gamma0 m) : u (g * h) = u g + u h := by
  obtain ⟨a, ha, he⟩ := hu
  rw [he, ha, Int.cast_add, he, he]

lemma Liftable.torsion (hu : Liftable u) {g : Gamma0 m} {n : ℕ}
    (hn : 0 < n) (hg : g ^ n = 1) : u g = 0 := by
  obtain ⟨a, ha, he⟩ := hu
  have h1 : a 1 = 0 := by
    have h := ha 1 1
    rw [one_mul] at h
    omega
  have hp (k : ℕ) : a (g ^ k) = (k : ℤ) * a g := by
    induction k with
    | zero => simp [h1]
    | succ k ih => rw [pow_succ, ha, ih, Nat.cast_succ, add_mul, one_mul]
  have heq := hp n
  rw [hg, h1] at heq
  have hag := (mul_eq_zero.mp heq.symm).resolve_left (by positivity)
  rw [he, hag, Int.cast_zero]

-- A matrix is recorded by its two rows so that a product estimate on two copies
-- of the integer lattice gives a summable majorant for the average.
private def rows (A : SL(2, ℤ)) : (Fin 2 → ℤ) × (Fin 2 → ℤ) := (A.val 0, A.val 1)

private def pair (A : SL(2, ℤ)) (g : Gamma0 m) := rows (g.val * A)

private lemma pair_inj (A : SL(2, ℤ)) : Injective (pair (m := m) A) := by
  intro g h e
  have he : g.val * A = h.val * A := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  exact Subtype.ext (mul_right_cancel he)

private def kernel (k : ℤ) (M : SL(2, ℤ)) (z : ℍ) : ℂ :=
  eisSummand k (M.val 0) z * eisSummand k (M.val 1) z

private def series (ζ : ℂ) (u : Gamma0 m → ZMod l) (k : ℤ)
    (A : SL(2, ℤ)) (z : ℍ) : ℂ :=
  ∑' g : Gamma0 m, (phase ζ (u g))⁻¹ * kernel k (g.val * A) z

private lemma kernel_apply (k : ℤ) (M B : SL(2, ℤ)) (z : ℍ) :
    kernel k M (B • z) = denom B z ^ (k + k) * kernel k (M * B) z := by
  have row (i : Fin 2) : (M.val i ᵥ* B.val) = (M * B).val i := by
    funext j
    rfl
  rw [kernel, eisSummand_SL2_apply, eisSummand_SL2_apply, kernel,
    zpow_add₀ (denom_ne_zero _ _), row, row]
  ring

private lemma series_apply (ζ : ℂ) (u : Gamma0 m → ZMod l) (k : ℤ)
    (A B : SL(2, ℤ)) (z : ℍ) :
    series ζ u k A (B • z) = denom B z ^ (k + k) * series ζ u k (A * B) z := by
  unfold series
  rw [← tsum_mul_left]
  apply tsum_congr
  intro g
  rw [kernel_apply, mul_assoc g.val]
  ring

private lemma series_translate (hζ : IsPrimitiveRoot ζ l) (hu : Liftable u)
    (k : ℤ) (h : Gamma0 m) (A : SL(2, ℤ)) (z : ℍ) :
    series ζ u k (h.val * A) z = phase ζ (u h) * series ζ u k A z := by
  unfold series
  rw [← tsum_mul_left]
  refine Eq.trans ?_ ((Equiv.mulRight h).tsum_eq
    (fun g => phase ζ (u h) * ((phase ζ (u g))⁻¹ * kernel k (g.val * A) z)))
  apply tsum_congr
  intro g
  change (phase ζ (u g))⁻¹ * kernel k (g.val * (h.val * A)) z =
    phase ζ (u h) * ((phase ζ (u (g * h)))⁻¹ * kernel k ((g * h).val * A) z)
  rw [hu.add, phase_add hζ, Subgroup.coe_mul, mul_assoc g.val, mul_inv]
  have hn := phase_ne hζ (u h)
  rw [← mul_assoc (phase ζ (u h)), mul_left_comm (phase ζ (u h)),
    mul_inv_cancel₀ hn, mul_one]

private lemma strip_bound (hζ : IsPrimitiveRoot ζ l) (u : Gamma0 m → ZMod l)
    {k : ℤ} (hk : 3 ≤ k) (A : SL(2, ℤ)) (a b : ℝ) (hb : 0 < b) :
    ∃ M : Gamma0 m → ℝ, Summable M ∧
      ∀ g z, z ∈ verticalStrip a b →
        ‖(phase ζ (u g))⁻¹ * kernel k (g.val * A) z‖ ≤ M g := by
  have hk' : (2 : ℝ) < k := by exact_mod_cast (show (2 : ℤ) < k by omega)
  let V := fun x : Fin 2 → ℤ => r ⟨⟨a,b⟩,hb⟩ ^ (-(k : ℝ)) * ‖x‖ ^ (-(k : ℝ))
  have hV : Summable V := (summable_one_div_norm_rpow hk').mul_left _
  have hV0 : 0 ≤ V := by
    intro x
    have hr := r_pos (⟨⟨a,b⟩,hb⟩ : ℍ)
    dsimp only [V, Pi.zero_apply]
    positivity
  have hh := (hV.mul_of_nonneg hV hV0 hV0).comp_injective (pair_inj (m := m) A)
  refine ⟨_, hh, ?_⟩
  intro g z hz
  have row (p : Fin 2 → ℤ) : ‖eisSummand k p z‖ ≤ V p := by
    rw [eisSummand, norm_zpow, ← Real.rpow_intCast, Int.cast_neg]
    exact summand_bound_of_mem_verticalStrip (by linarith : (0 : ℝ) ≤ k) p hb hz
  rw [norm_mul, norm_inv, phase_norm hζ, inv_one, one_mul, kernel, norm_mul]
  exact mul_le_mul (row _) (row _) (norm_nonneg _) (hV0 _)

private lemma holomorphic (hζ : IsPrimitiveRoot ζ l) (u : Gamma0 m → ZMod l)
    {k : ℤ} (hk : 3 ≤ k) (A : SL(2, ℤ)) : MDiff (series ζ u k A) := by
  let f := fun (g : Gamma0 m) (z : ℍ) => (phase ζ (u g))⁻¹ * kernel k (g.val * A) z
  let S := fun (s : Finset (Gamma0 m)) (z : ℍ) => ∑ g ∈ s, f g z
  have hS : TendstoLocallyUniformly S (series ζ u k A) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨a, b, hb, hK'⟩ := subset_verticalStrip_of_isCompact hK
    obtain ⟨M, hM, hbound⟩ := strip_bound hζ u hk A a b hb
    exact (tendstoUniformlyOn_tsum (f := f) hM hbound).mono hK'
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hc : TendstoLocallyUniformlyOn (fun s => S s ∘ ofComplex)
      (series ζ u k A ∘ ofComplex) atTop {z : ℂ | 0 < z.im} := by
    apply (tendstoLocallyUniformlyOn_univ.mpr hS).comp ofComplex (fun _ _ => Set.mem_univ _)
    intro z hz
    exact (mdifferentiableAt_ofComplex hz).continuousAt.continuousWithinAt
  refine hc.differentiableOn (Eventually.of_forall fun s => ?_) isOpen_upperHalfPlaneSet
  change DifferentiableOn ℂ (fun z : ℂ => ∑ g ∈ s, f g (ofComplex z)) _
  apply DifferentiableOn.fun_sum
  intro g _
  exact (differentiableOn_const (phase ζ (u g))⁻¹).mul ((eisSummand_extension_differentiableOn k
    ((g.val * A).val 0)).mul (eisSummand_extension_differentiableOn k ((g.val * A).val 1)))

-- At i the norm of the product of the two linear forms is at least one.
-- Equality singles out the four signed rotations of the square lattice.
private def linearI (a b : ℤ) : ℂ := (a : ℂ) * Complex.I + b

private def valueI (A : SL(2, ℤ)) : ℂ :=
  linearI (A 0 0) (A 0 1) * linearI (A 1 0) (A 1 1)

private lemma linearI_sq (a b : ℤ) :
    ‖linearI a b‖ ^ 2 = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [linearI]
  <;> ring

private lemma unit_rows (A : SL(2, ℤ))
    (h₀ : A 0 0 ^ 2 + A 0 1 ^ 2 = 1) (h₁ : A 1 0 ^ 2 + A 1 1 ^ 2 = 1) :
    A ^ 4 = 1 ∧ valueI A ^ 12 = 1 := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have hs : (A 1 1 - A 0 0) ^ 2 + (A 1 0 + A 0 1) ^ 2 = 0 := by
    linear_combination h₀ + h₁ - 2 * hd
  have hda : A 1 1 = A 0 0 := by
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
    nlinarith [sq_nonneg (A 1 0 + A 0 1)]
  have hcb : A 1 0 = - A 0 1 := by
    apply eq_neg_of_add_eq_zero_left
    apply (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
    nlinarith [sq_nonneg (A 1 1 - A 0 0)]
  have hnegS : (-ModularGroup.S).val = !![0, 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have rot : A = 1 ∨ A = -1 ∨ A = ModularGroup.S ∨ A = -ModularGroup.S := by
    by_cases hb : A 0 1 = 0
    · have ha : A 0 0 ^ 2 = 1 := by simpa [hb] using h₀
      rcases sq_eq_one_iff.mp ha with h | h
      · left
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hda, hcb, h, hb, Matrix.one_apply]
      · right; left
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hda, hcb, h, hb, Matrix.one_apply]
    · have ha : A 0 0 = 0 := by
        by_contra h
        have hpos := sq_pos_of_ne_zero h
        have hpos' := sq_pos_of_ne_zero hb
        omega
      have hb' : A 0 1 ^ 2 = 1 := by simpa [ha] using h₀
      rcases sq_eq_one_iff.mp hb' with h | h
      · right; right; right
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hda, hcb, ha, h, hnegS, ModularGroup.coe_S]
      · right; right; left
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hda, hcb, ha, h, hnegS, ModularGroup.coe_S]
  have hS : ModularGroup.S * ModularGroup.S = -1 := Subtype.ext ModularGroup.S_mul_S_eq
  constructor
  · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq, sq]
    rcases rot with rfl | rfl | rfl | rfl <;> simp [hS]
  · have hI : valueI A = Complex.I ∨ valueI A = -Complex.I := by
      rcases rot with rfl | rfl | rfl | rfl <;>
        simp [valueI, linearI, hnegS, ModularGroup.coe_S, Matrix.one_apply]
    rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul]
    rcases hI with h | h <;> norm_num [h, Complex.I_sq]

private lemma norm_valueI (A : SL(2, ℤ)) :
    (A ^ 4 = 1 ∧ valueI A ^ 12 = 1) ∨ 1 < ‖valueI A‖ := by
  have hd := A.property
  rw [Matrix.det_fin_two] at hd
  have hb : 1 ≤ (A 0 0 ^ 2 + A 0 1 ^ 2) * (A 1 0 ^ 2 + A 1 1 ^ 2) := by
    have he : (A 0 0 ^ 2 + A 0 1 ^ 2) * (A 1 0 ^ 2 + A 1 1 ^ 2) =
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 + (A 0 0 * A 1 0 + A 0 1 * A 1 1) ^ 2 := by ring
    rw [he, hd, one_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rcases hb.eq_or_lt with h | h
  · left
    have h0 : 0 ≤ A 0 0 ^ 2 + A 0 1 ^ 2 := by positivity
    have h1 : 0 ≤ A 1 0 ^ 2 + A 1 1 ^ 2 := by positivity
    have aux (x y : ℤ) (hx : 0 ≤ x) (hxy : 1 = x * y) : 1 ≤ x := by
      by_contra! hlt
      have hx0 : x = 0 := by omega
      simp [hx0] at hxy
    have hx := aux _ _ h0 h
    have hy := aux _ _ h1 (h.trans (mul_comm _ _))
    apply unit_rows A
    · apply le_antisymm _ hx
      exact (le_mul_of_one_le_right h0 hy).trans h.ge
    · apply le_antisymm _ hy
      exact (le_mul_of_one_le_left h1 hx).trans h.ge
  · right
    rw [← one_lt_sq_iff₀ (norm_nonneg _), valueI, norm_mul, mul_pow, linearI_sq, linearI_sq]
    exact_mod_cast h

private lemma kernel_at_I (A : SL(2, ℤ)) :
    kernel 12 A I = (valueI A ^ 12)⁻¹ := by
  rw [kernel, eisSummand, eisSummand, ← mul_zpow, _root_.zpow_neg]
  change (valueI A ^ ((12 : ℕ) : ℤ))⁻¹ = _
  rw [zpow_natCast]

private lemma kernel_power (n : ℕ) (A : SL(2, ℤ)) (z : ℍ) :
    kernel (12 * (n : ℤ)) A z = kernel 12 A z ^ n := by
  rw [kernel, kernel, mul_pow]
  simp only [eisSummand, ← neg_mul, _root_.zpow_mul, zpow_natCast]

private lemma kernel_dichotomy (g : Gamma0 m) :
    (g ^ 4 = 1 ∧ kernel 12 g.val I = 1) ∨ ‖kernel 12 g.val I‖ < 1 := by
  rcases norm_valueI g.val with ⟨hg, hv⟩ | h
  · left
    refine ⟨Subtype.ext (by simpa only [Subgroup.coe_pow, Subgroup.coe_one] using hg), ?_⟩
    rw [kernel_at_I, hv, inv_one]
  · right
    rw [kernel_at_I, norm_inv, norm_pow]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h (by decide))

private lemma nonzero (hζ : IsPrimitiveRoot ζ l) (hu : Liftable u) :
    ∃ n : ℕ, 0 < n ∧ series ζ u (12 * (n : ℤ)) 1 I ≠ 0 := by
  classical
  let b := fun g : Gamma0 m => kernel 12 g.val I
  let w := fun g : Gamma0 m => if b g = 1 then (1 : ℝ) else 0
  let F := fun (n : ℕ) (g : Gamma0 m) => (phase ζ (u g))⁻¹ * b g ^ (n+1)
  have hs : Summable fun g => ‖b g‖ := by
    obtain ⟨M, hM, hm⟩ := strip_bound hζ u (k := 12) (by decide) 1 1 1 zero_lt_one
    apply hM.of_nonneg_of_le (fun g => norm_nonneg (b g))
    intro g
    have hI : I ∈ verticalStrip 1 1 := by simp [mem_verticalStrip_iff, I]
    simpa only [norm_mul, norm_inv, phase_norm hζ, inv_one, one_mul, mul_one, b] using hm g I hI
  have hv (g) : 0 ≤ w g := by unfold w; split <;> norm_num
  have hw : Summable w := hs.of_nonneg_of_le hv fun g => by
    unfold w
    split
    · rename_i h
      rw [h, norm_one]
    · exact norm_nonneg _
  have h1 : w 1 = 1 := by
    have he : valueI 1 = Complex.I := by simp [valueI, linearI, Matrix.one_apply]
    have hb : b 1 = 1 := by
      change kernel 12 1 I = 1
      rw [kernel_at_I, he, show (12 : ℕ) = 2 * 6 by rfl, pow_mul, Complex.I_sq]
      norm_num
    exact if_pos hb
  have hp : 0 < ∑' g, w g := lt_of_lt_of_le (by rw [h1]; exact zero_lt_one)
    (hw.le_tsum 1 (fun j _ => hv j))
  have ht (g : Gamma0 m) : Tendsto (fun n => F n g) atTop (𝓝 (w g : ℂ)) := by
    rcases kernel_dichotomy g with ⟨hg, he⟩ | h
    · have he' : b g = 1 := he
      simp only [F, w, he', if_true, Complex.ofReal_one, one_pow,
        hu.torsion (by decide : 0 < 4) hg, phase, ZMod.val_zero,
        pow_zero, inv_one, one_mul]
      exact tendsto_const_nhds
    · have hne : b g ≠ 1 := fun he => by
        change ‖b g‖ < 1 at h
        rw [he, norm_one] at h
        exact lt_irrefl _ h
      have ht0 : Tendsto (fun n : ℕ => b g ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
      simpa only [F, w, if_neg hne, Complex.ofReal_zero, pow_succ, zero_mul, mul_zero]
        using (ht0.mul_const (b g)).const_mul ((phase ζ (u g))⁻¹)
  have hbound (n : ℕ) (g : Gamma0 m) : ‖F n g‖ ≤ ‖b g‖ := by
    have hb : ‖b g‖ ≤ 1 := by
      rcases kernel_dichotomy g with ⟨_,he⟩ | h
      · change ‖kernel 12 g.val I‖ ≤ 1
        rw [he, norm_one]
      · exact h.le
    unfold F
    rw [norm_mul, norm_inv, phase_norm hζ, inv_one, one_mul, norm_pow, pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb)
  have hlim : Tendsto (fun n => ∑' g, F n g) atTop (𝓝 ((∑' g, w g : ℝ) : ℂ)) := by
    rw [Complex.ofReal_tsum]
    exact tendsto_tsum_of_dominated_convergence (f := F) (g := fun g => (w g : ℂ))
      hs ht (Eventually.of_forall hbound)
  obtain ⟨n, hn⟩ := (hlim.eventually_ne (Complex.ofReal_ne_zero.mpr hp.ne')).exists
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  simpa only [series, kernel_power, mul_one, F, b] using hn

-- The multiplier of every width-m translation is killed by l, even after
-- transport to an arbitrary cusp.
private lemma denom_translation (n : ℤ) (z : ℍ) :
    denom (ModularGroup.T ^ n : SL(2, ℤ)) z = 1 := by
  simp [denom, ModularGroup.coe_T_zpow, -map_zpow]

private lemma series_shift (hζ : IsPrimitiveRoot ζ l) (hu : Liftable u)
    (k : ℤ) (A : SL(2, ℤ)) (d : ℤ) :
    ∃ c : ℂ, c ^ l = 1 ∧ ‖c‖ = 1 ∧
      ∀ z : ℍ, series ζ u k A (ModularGroup.T ^ ((m : ℤ) * d) • z) =
        c * series ζ u k A z := by
  let B := ModularGroup.T ^ ((m : ℤ) * d)
  have hB : B ∈ Gamma m := by
    simpa only [Int.natAbs_natCast, B] using
      ModularGroup_T_pow_mem_Gamma (m : ℤ) ((m : ℤ) * d) (dvd_mul_right _ _)
  have hc : A * B * A⁻¹ ∈ Gamma m := (Gamma_normal m).conj_mem _ hB A
  let g : Gamma0 m := ⟨A * B * A⁻¹, Gamma0_mem.mpr (Gamma_mem.mp hc).2.2.1⟩
  have hAB : A * B = g.val * A := by
    change A * B = (A * B * A⁻¹) * A
    rw [mul_assoc _ A⁻¹ A, inv_mul_cancel, mul_one]
  refine ⟨phase ζ (u g), phase_pow hζ _, phase_norm hζ _, fun z => ?_⟩
  rw [series_apply, denom_translation, _root_.one_zpow, one_mul, hAB, series_translate hζ hu]

private lemma bounded (hm : 0 < m) (hζ : IsPrimitiveRoot ζ l) (hu : Liftable u)
    {k : ℤ} (hk : 3 ≤ k) (A : SL(2, ℤ)) :
    IsBoundedAtImInfty (series ζ u k A) := by
  obtain ⟨M, hM, hbound⟩ := strip_bound hζ u hk A m 1 zero_lt_one
  refine isBoundedAtImInfty_iff.mpr ⟨∑' g, M g, 1, ?_⟩
  intro z hz
  obtain ⟨d, hd⟩ := ModularGroup_T_zpow_mem_verticalStrip z hm
  obtain ⟨c, _, hn, hc⟩ := series_shift hζ hu k A d
  have h := verticalStrip_anti_right _ hz hd
  have hh : ‖series ζ u k A (ModularGroup.T ^ ((m : ℤ) * d) • z)‖ ≤ ∑' g, M g :=
    tsum_of_norm_bounded hM.hasSum (fun g => hbound g _ h)
  rwa [hc z, norm_mul, hn, one_mul] at hh

private lemma periodic_of_shift {f : ℍ → ℂ} {d : ℕ}
    (hf : ∀ z : ℍ, f (ModularGroup.T ^ (d : ℤ) • z) = f z) :
    Periodic (f ∘ ofComplex) (d : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + (d : ℝ) : ℂ).im := by simpa using hw
    rw [Function.comp_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw]
    have he : (⟨w + (d : ℝ),hw'⟩ : ℍ) =
        ModularGroup.T ^ (d : ℤ) • (⟨w,hw⟩ : ℍ) := by
      rw [modular_T_zpow_smul]
      ext
      simp [add_comm]
    rw [he, hf]
  · have hw' : (w + (d : ℝ) : ℂ).im ≤ 0 := by simpa using le_of_not_gt hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw',
      ofComplex_apply_of_im_nonpos (le_of_not_gt hw)]

private lemma delta_move (A : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (A • z) =
      denom A z ^ (12 : ℤ) * ModularForm.discriminant z :=
  SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) CuspForm.discriminant
    (γ := (A : GL (Fin 2) ℝ)) ⟨A, rfl⟩ z

private lemma delta_holo : MDiff ModularForm.discriminant :=
  CuspForm.discriminant.holo'

private def root (ζ : ℂ) (u : Gamma0 m → ZMod l) (n : ℕ) (z : ℍ) : ℂ :=
  series ζ u (12 * (n : ℤ)) 1 z / ModularForm.discriminant z ^ (2 * n)

private lemma root_move (ζ : ℂ) (u : Gamma0 m → ZMod l) (n : ℕ)
    (A : SL(2, ℤ)) (z : ℍ) :
    root ζ u n (A • z) =
      series ζ u (12 * (n : ℤ)) A z / ModularForm.discriminant z ^ (2 * n) := by
  have he : denom A z ^ ((12 : ℤ) * n + 12 * n) =
      (denom A z ^ (12 : ℤ)) ^ (2 * n : ℕ) := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
    congr 1
    push_cast
    ring
  rw [root, series_apply, one_mul, delta_move, mul_pow, he,
    mul_div_mul_left _ _ (pow_ne_zero _ (zpow_ne_zero _ (denom_ne_zero _ _)))]

private lemma root_phase (hζ : IsPrimitiveRoot ζ l) (hu : Liftable u)
    (n : ℕ) (g : Gamma0 m) (z : ℍ) :
    root ζ u n (g.val • z) = phase ζ (u g) * root ζ u n z := by
  have e := series_translate hζ hu (12 * (n : ℤ)) g 1 z
  rw [mul_one] at e
  rw [root_move, e, root, mul_div_assoc]

private lemma root_holo (hζ : IsPrimitiveRoot ζ l) (u : Gamma0 m → ZMod l)
    {n : ℕ} (hn : 0 < n) : MDiff (root ζ u n) := by
  have hk : 3 ≤ 12 * (n : ℤ) := by omega
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.mp (holomorphic hζ u hk 1)).div
    ((UpperHalfPlane.mdifferentiable_iff.mp delta_holo).pow (2 * n))
    (fun z _ => pow_ne_zero _ (ModularForm.discriminant_ne_zero (ofComplex z)))

open ModularForm

private lemma bpow {F : ℍ → ℂ} (hF : BoundedAtFilter atImInfty F) (n : ℕ) :
    BoundedAtFilter atImInfty (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact const_boundedAtFilter _ (1 : ℂ)
  | succ n ih =>
    rw [pow_succ]
    exact BoundedAtFilter.mul ih hF

section Unit
variable (m) [NeZero m]

private def dilate (z : ℍ) : ℍ :=
  ⟨m * (z : ℂ), by
    have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
    simpa using mul_pos hm z.im_pos⟩

private lemma dilate_im (z : ℍ) : (dilate m z).im = (m : ℝ) * z.im := by
  change ((m : ℂ) * (z : ℂ)).im = (m : ℝ) * (z : ℂ).im
  rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]

def unitAtInfty (z : ℍ) : ℂ := discriminant (dilate m z) / discriminant z

theorem unit_nonzero (z : ℍ) : unitAtInfty m z ≠ 0 :=
  div_ne_zero (discriminant_ne_zero _) (discriminant_ne_zero _)

private lemma dilated_holo : MDiff (fun z => discriminant (dilate m z)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hu : MapsTo (fun z : ℂ => (m : ℂ) * z) {z | 0 < z.im} {z | 0 < z.im} := by
    intro z hz
    change 0 < z.im at hz
    change 0 < ((m : ℂ) * z).im
    simpa using mul_pos (show 0 < (m : ℝ) by exact_mod_cast NeZero.pos m) hz
  have hf : MDiff discriminant := delta_holo
  refine ((UpperHalfPlane.mdifferentiable_iff.mp hf).comp (by fun_prop) hu).congr ?_
  intro z hz
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos (hu hz)] <;> rfl

theorem unit_holo : MDiff (unitAtInfty m) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (UpperHalfPlane.mdifferentiable_iff.mp (dilated_holo m)).div
    (UpperHalfPlane.mdifferentiable_iff.mp delta_holo)
    (fun z _ => discriminant_ne_zero (ofComplex z))

private lemma entry_denom (A : SL(2, ℤ)) (z : ℍ) :
    denom A z = (A 1 0 : ℂ) * z + A 1 1 := by simp [denom]

private lemma entry_smul (A : SL(2, ℤ)) (z : ℍ) :
    ((A • z : ℍ) : ℂ) = ((A 0 0 : ℂ) * z + A 0 1) / denom A z := by
  rw [coe_specialLinearGroup_apply]
  simp [entry_denom]

theorem unit_invariant : ∀ g : Gamma0 m, ∀ z : ℍ, unitAtInfty m (g.val • z) = unitAtInfty m z := by
  rintro ⟨A,hA⟩ z
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hA)
  have hd := A.property
  rw [Matrix.det_fin_two, hc] at hd
  let B : SL(2, ℤ) := ⟨!![A 0 0, (m : ℤ) * A 0 1; c, A 1 1], by
    rw [Matrix.det_fin_two_of]
    linear_combination hd⟩
  have hb : denom B (dilate m z) = denom A z := by
    rw [entry_denom, entry_denom, hc]
    change (c : ℂ) * ((m : ℂ) * z) + (A 1 1 : ℂ) = _
    push_cast
    ring
  have he : B • dilate m z = dilate m (A • z) := by
    rw [UpperHalfPlane.ext_iff, entry_smul, hb]
    change ((A 0 0 : ℂ) * ((m : ℂ) * z) + (((m : ℤ) * A 0 1 : ℤ) : ℂ)) / denom A z =
      (m : ℂ) * ((A • z : ℍ) : ℂ)
    rw [entry_smul]
    push_cast
    ring
  change unitAtInfty m (A • z) = unitAtInfty m z
  rw [unitAtInfty, unitAtInfty, ← he, delta_move, hb, delta_move,
    mul_div_mul_left _ _ (zpow_ne_zero _ (denom_ne_zero _ _))]

private lemma dilate_tendsto : Tendsto (dilate m) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  simp only [comp_def, dilate_im]
  exact tendsto_comap.const_mul_atTop (by exact_mod_cast NeZero.pos m)

-- At infinity the extra factor has order m - 2, including order zero at level two.
private lemma unit_at_infty (hm : 2 ≤ m) :
    IsBoundedAtImInfty (fun z => unitAtInfty m z / discriminant z) := by
  obtain ⟨e, he, heq⟩ : ∃ e : ℍ → ℂ, Tendsto e atImInfty (𝓝 1) ∧
      ∀ z : ℍ, discriminant z = Periodic.qParam 1 z * e z :=
    ⟨_, tendsto_atImInfty_tprod_one_sub_eta_q_pow, discriminant_eq_q_prod⟩
  have hq := qParam_tendsto_atImInfty (h := 1) zero_lt_one
  have h := ((hq.pow (m - 2)).mul (he.comp (dilate_tendsto m))).div
    (he.pow 2) (by simp)
  refine (h.congr (fun z => ?_)).isBigO_one ℝ
  have hd : Periodic.qParam 1 (dilate m z) = Periodic.qParam 1 z ^ m := by
    simp only [Periodic.qParam, dilate, coe_mk, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1
    ring
  have he0 : e z ≠ 0 := (mul_ne_zero_iff.mp
    (show Periodic.qParam 1 z * e z ≠ 0 by rw [← heq]; exact discriminant_ne_zero z)).2
  have hq0 : Periodic.qParam 1 z ≠ 0 := Periodic.qParam_ne_zero _
  change Periodic.qParam 1 z ^ (m - 2) * e (dilate m z) / e z ^ 2 =
    unitAtInfty m z / discriminant z
  have hp : Periodic.qParam 1 z ^ m =
      Periodic.qParam 1 z ^ (m-2) * Periodic.qParam 1 z ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [unitAtInfty, heq, heq, hd, hp]
  field_simp <;> ring

-- At every other cusp one extra discriminant suffices. Its automorphy
-- factor cancels against the power of Im(Az) in the Petersson estimate.
private lemma unit_at_cusps (A : SL(2, ℤ)) :
    IsBoundedAtImInfty (fun z : ℍ => unitAtInfty m (A • z) * discriminant z) := by
  obtain ⟨C,hC⟩ := CuspFormClass.exists_bound CuspForm.discriminant
  refine isBoundedAtImInfty_iff.mpr ⟨C,1,fun z hz => ?_⟩
  let w := dilate m (A • z)
  have h : ‖discriminant w‖ ≤ C / w.im ^ (6 : ℕ) := by
    have hb := hC w
    change ‖discriminant w‖ ≤ C / w.im ^ (((12 : ℤ) : ℝ) / 2) at hb
    rw [show ((12 : ℤ) : ℝ) / 2 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hb
    exact hb
  have h' := (le_div_iff₀ (pow_pos w.im_pos 6)).mp h
  have hd : 0 < ‖denom A z‖ := norm_pos_iff.mpr (denom_ne_zero _ _)
  have hw : 1 ≤ w.im * ‖denom A z‖ ^ 2 := by
    unfold w
    rw [dilate_im, ModularGroup.im_smul_eq_div_normSq, ← Complex.sq_norm, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast NeZero.pos m) hz
  have hE : unitAtInfty m (A • z) * discriminant z =
      discriminant w / denom A z ^ (12 : ℕ) := by
    rw [unitAtInfty, delta_move, div_mul_eq_div_div, div_mul_cancel₀ _ (discriminant_ne_zero _)]
    change discriminant w / denom A z ^ ((12 : ℕ) : ℤ) = _
    rw [zpow_natCast]
  rw [hE, norm_div, norm_pow, div_le_iff₀ (pow_pos hd _)]
  refine (le_mul_of_one_le_right (norm_nonneg _)
    (one_le_pow₀ (n := 6) hw)).trans ?_
  rw [mul_pow, ← pow_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h' (by positivity)

end Unit

private lemma exp_bound {f : ℍ → ℂ} {n : ℕ}
    (hf : IsBoundedAtImInfty (fun z => f z * discriminant z ^ n)) :
    ∃ K : ℝ, ∀ᶠ z in atImInfty, ‖f z‖ ≤ Real.exp (K * z.im) := by
  obtain ⟨e, he, heq⟩ : ∃ e : ℍ → ℂ, Tendsto e atImInfty (𝓝 1) ∧
      ∀ z : ℍ, discriminant z = Periodic.qParam 1 z * e z :=
    ⟨_, tendsto_atImInfty_tprod_one_sub_eta_q_pow, discriminant_eq_q_prod⟩
  have hq : IsBoundedAtImInfty (fun z => f z * Periodic.qParam 1 z ^ n) := by
    have he' : IsBoundedAtImInfty (fun z => (e z ^ n)⁻¹) :=
      ((he.pow n).inv₀ (by simp)).isBigO_one ℝ
    have heq' : (fun z => f z * Periodic.qParam 1 z ^ n) =
        (fun z => f z * discriminant z ^ n) * (fun z => (e z ^ n)⁻¹) := by
      funext z
      have he0 : e z ≠ 0 := (mul_ne_zero_iff.mp
        (show Periodic.qParam 1 z * e z ≠ 0 by rw [← heq]; exact discriminant_ne_zero z)).2
      rw [Pi.mul_apply, heq, mul_pow, ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero _ he0)]
    rw [heq']
    exact BoundedAtFilter.mul hf he'
  obtain ⟨M,B,hB⟩ := isBoundedAtImInfty_iff.mp hq
  refine ⟨1 + (n : ℝ) * 2 * Real.pi, ?_⟩
  apply (atImInfty_mem _).mpr
  refine ⟨max M B, fun z hz => ?_⟩
  have h := hB z ((le_max_right M B).trans hz)
  rw [norm_mul, norm_pow, Periodic.norm_qParam, coe_im, div_one, ← Real.exp_nat_mul] at h
  apply (mul_le_mul_iff_left₀ (Real.exp_pos ((n : ℝ) * (-2 * Real.pi * z.im)))).mp
  refine h.trans (((le_max_left M B).trans hz).trans ?_)
  rw [← Real.exp_add, show (1 + (n : ℝ) * 2 * Real.pi) * z.im +
    ↑n * (-2 * Real.pi * z.im) = z.im by ring]
  linarith [Real.add_one_le_exp z.im]

open OnePoint in
private lemma rational_growth {f : ℍ → ℂ}
    (hf : ∀ A : SL(2, ℤ), ∃ n : ℕ,
      IsBoundedAtImInfty (fun z : ℍ => f (A • z) * discriminant z ^ n))
    (g : GL (Fin 2) ℚ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z : ℍ, c < z.im →
      ‖f (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (c * z.im) := by
  let G := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g
  have hc : IsCusp (G • (∞ : OnePoint ℝ)) 𝒮ℒ := by
    apply isCusp_SL2Z_iff.mpr
    refine ⟨g • ∞, ?_⟩
    rw [← Rat.coe_castHom, OnePoint.map_smul, OnePoint.map_infty]
  obtain ⟨A,hA⟩ := isCusp_SL2Z_iff'.mp hc
  let H := (A : GL (Fin 2) ℝ)⁻¹ * G
  have hH : H 1 0 = 0 := by
    apply smul_infty_eq_self_iff.mp
    unfold H
    rw [mul_smul, hA]
    exact inv_smul_smul _ _
  let r := |H 0 0 / H 1 1|
  have him (z : ℍ) : (H • z).im = r * z.im := by
    simp [r, im_smul, num, denom, hH, abs_div, abs_mul, abs_of_pos z.im_pos,
      mul_div_right_comm]
  obtain ⟨n,hn⟩ := hf A
  obtain ⟨K,hK⟩ := exp_bound (f := fun z => f (A • z)) hn
  have ht := (tendsto_smul_atImInfty hH).eventually hK
  obtain ⟨B,hB⟩ := (atImInfty_mem _).mp ht
  let C := max 0 (max B (K * r))
  refine ⟨C, le_max_left _ _, fun z hz => ?_⟩
  have hBC : B ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKC : K * r ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have h : ‖f (A • (H • z))‖ ≤ Real.exp (K * (H • z).im) := hB z (hBC.trans hz.le)
  have hAG : A • (H • z) = G • z := by
    change (A : GL (Fin 2) ℝ) • (H • z) = _
    rw [← mul_smul, show (A : GL (Fin 2) ℝ) * H = G by exact mul_inv_cancel_left _ _]
  rw [hAG, him, ← mul_assoc] at h
  exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKC z.im_pos.le))

open ModularGroup in
private lemma level_one {x : Gamma0 1 → ZMod l} (hx : Liftable x) :
    ∀ g, x g = 0 := by
  let D : SL(2, ℤ) → Gamma0 1 := fun A => ⟨A, Gamma0_mem.mpr (Subsingleton.elim _ _)⟩
  have hmul (A B : SL(2, ℤ)) : x (D (A * B)) = x (D A) + x (D B) :=
    hx.add (D A) (D B)
  have h1 : x (D 1) = 0 := hx.torsion (n := 1) zero_lt_one (pow_one (1 : Gamma0 1))
  have hS : x (D S) = 0 := by
    apply hx.torsion (by decide : 0 < 4)
    apply Subtype.ext
    change S ^ 4 = 1
    have hs : S * S = -1 := Subtype.ext S_mul_S_eq
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq, sq, hs, neg_mul_neg, one_mul]
  have hST : x (D (S * T)) = 0 := by
    apply hx.torsion (by decide : 0 < 6)
    apply Subtype.ext
    change (S * T) ^ 6 = 1
    have hs : (S * T) ^ 3 = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hs, sq, neg_mul_neg, one_mul]
  rw [hmul, hS, zero_add] at hST
  have hzero (A : SL(2, ℤ)) : x (D A) = 0 := by
    have hA : A ∈ Subgroup.closure {S, T} := by simp [SpecialLinearGroup.SL2Z_generators]
    induction hA using Subgroup.closure_induction with
    | one => exact h1
    | mem g hg =>
      simp only [mem_insert_iff, mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact hS
      · exact hST
    | mul a b _ _ ha hb => rw [hmul, ha, hb, zero_add]
    | inv a _ ha =>
      have h := hmul a a⁻¹
      rw [mul_inv_cancel, h1, ha, zero_add] at h
      exact h.symm
  exact fun g => hzero g.val

private lemma normalised (hm : 0 < m) (hζ : IsPrimitiveRoot ζ l) (hu : Liftable u) :
    ∃ f : ℍ → ℂ, MDiff f ∧ f I ≠ 0 ∧ IsBoundedAtImInfty f ∧
      (∀ A : SL(2, ℤ), ∃ k : ℕ,
        IsBoundedAtImInfty (fun z : ℍ => f (A • z) * discriminant z ^ k)) ∧
      ∀ (a : Gamma0 m) z, f (a.val • z) = phase ζ (u a) * f z := by
  by_cases h : m = 1
  · subst m
    refine ⟨fun _ => 1, ?_, one_ne_zero, const_boundedAtFilter _ _, ?_, ?_⟩
    · rw [UpperHalfPlane.mdifferentiable_iff]
      exact differentiableOn_const (1 : ℂ)
    · intro A
      refine ⟨0, ?_⟩
      simp only [pow_zero, one_mul]
      exact const_boundedAtFilter _ _
    · intro g z
      rw [level_one hu g, phase, ZMod.val_zero, pow_zero, mul_one]
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨n, hn, hne⟩ := nonzero hζ hu
  have hk : 3 ≤ 12 * (n : ℤ) := by omega
  let r := 2 * n
  let f : ℍ → ℂ := fun z => root ζ u n z * unitAtInfty m z ^ r
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [UpperHalfPlane.mdifferentiable_iff]
    exact (UpperHalfPlane.mdifferentiable_iff.mp (root_holo hζ u hn)).mul
      ((UpperHalfPlane.mdifferentiable_iff.mp (unit_holo m)).pow r)
  · exact mul_ne_zero (div_ne_zero hne (pow_ne_zero _ (discriminant_ne_zero I)))
      (pow_ne_zero _ (unit_nonzero m I))
  · have he : f = series ζ u (12 * (n : ℤ)) 1 *
        (fun z => unitAtInfty m z / discriminant z) ^ r := by
      funext z
      dsimp only [f, root, Pi.mul_apply, Pi.pow_apply, r]
      rw [div_pow, div_mul_eq_mul_div, ← mul_div_assoc]
    rw [he]
    exact BoundedAtFilter.mul (bounded hm hζ hu hk 1) (bpow (unit_at_infty m (by omega)) r)
  · intro A
    refine ⟨r+r, ?_⟩
    have he : (fun z : ℍ => f (A • z) * discriminant z ^ (r+r)) =
        series ζ u (12 * (n : ℤ)) A *
          (fun z : ℍ => unitAtInfty m (A • z) * discriminant z) ^ r := by
      funext z
      dsimp only [f, Pi.mul_apply, Pi.pow_apply]
      rw [root_move, pow_add, mul_pow]
      change _ / discriminant z ^ r * _ * _ = _
      field_simp [discriminant_ne_zero] <;> ring
    rw [he]
    exact BoundedAtFilter.mul (bounded hm hζ hu hk A) (bpow (unit_at_cusps m A) r)
  · intro a z
    dsimp only [f]
    rw [root_phase hζ hu, unit_invariant, mul_assoc]

private lemma nonvanishing_near_cusp {F : ℍ → ℂ}
    (hp : Periodic (F ∘ ofComplex) (1 : ℝ)) (hf : MDiff F)
    (hb : IsBoundedAtImInfty F) (hi : F I ≠ 0) :
    ∀ᶠ z in atImInfty, F z ≠ 0 := by
  have ha : AnalyticOnNhd ℂ (cuspFunction 1 F) (Metric.ball 0 1) := fun _ hz =>
    (differentiableOn_cuspFunction_ball zero_lt_one hp hf hb).analyticAt
      (Metric.isOpen_ball.mem_nhds hz)
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  rcases (ha 0 h0).eventually_eq_zero_or_eventually_ne_zero with h | h
  · have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected h0 h
    have hq : Periodic.qParam 1 I ∈ Metric.ball (0 : ℂ) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using
        Periodic.norm_qParam_lt_one (h := 1) zero_lt_one I.im_pos
    have hI := he hq
    rw [eq_cuspFunction I one_ne_zero hp, Pi.zero_apply] at hI
    exact (hi hI).elim
  · have ht : Tendsto (fun z : ℍ => Periodic.qParam 1 z) atImInfty (𝓝[≠] 0) :=
      (Periodic.qParam_tendsto zero_lt_one).comp tendsto_coe_atImInfty
    filter_upwards [ht.eventually h] with z hz
    rwa [eq_cuspFunction z one_ne_zero hp] at hz

private lemma root_periodic {f : ℍ → ℂ} (hζ : IsPrimitiveRoot ζ l)
    (ht : ∀ (a : Gamma0 m) z, f (a.val • z) = phase ζ (u a) * f z) :
    Periodic ((f ^ l) ∘ ofComplex) (1 : ℝ) := by
  let a : Gamma0 m := ⟨ModularGroup.T, Gamma0_mem.mpr (by simp [ModularGroup.T])⟩
  have hp : ∀ z : ℍ, (f ^ l) (ModularGroup.T ^ ((1 : ℕ) : ℤ) • z) = (f ^ l) z := by
    intro z
    rw [Nat.cast_one, zpow_one, Pi.pow_apply, Pi.pow_apply]
    change f (a.val • z) ^ l = f z ^ l
    rw [ht, mul_pow, phase_pow hζ, one_mul]
  simpa only [Nat.cast_one] using periodic_of_shift (d := 1) hp

end A1Kummer

open A1Kummer UpperHalfPlane Filter Function
open scoped Manifold

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro m hm l hl x hx
  let ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  have hζ : IsPrimitiveRoot ζ l := Complex.isPrimitiveRoot_exp l hl.out.ne_zero
  obtain ⟨f, hf, hi, hb, hg, ht⟩ := normalised hm hζ (u := x) hx
  have hp := root_periodic hζ ht
  have hfl : MDiff (f ^ l) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (UpperHalfPlane.mdifferentiable_iff.mp hf).pow _
  have hbl : IsBoundedAtImInfty (f ^ l) := bpow hb _
  have hil : (f ^ l) I ≠ 0 := pow_ne_zero _ hi
  refine ⟨qExpansion 1 (f ^ l), f, ?_, ?_, rational_growth hg, ?_, ht⟩
  · intro z hz
    exact (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  · obtain ⟨B,hB⟩ := (atImInfty_mem _).mp (nonvanishing_near_cusp hp hfl hbl hil)
    refine ⟨max 0 B, le_max_left _ _, fun z hz he => ?_⟩
    have hn : (f ^ l) z ≠ 0 := hB z ((le_max_right 0 B).trans hz.le)
    rw [Pi.pow_apply, he, zero_pow hl.out.ne_zero] at hn
    exact hn rfl
  · refine ⟨0, le_rfl, fun z _ => ?_⟩
    simpa only [smul_eq_mul, Periodic.qParam, Complex.ofReal_one, div_one, Pi.pow_apply] using
      UpperHalfPlane.hasSum_qExpansion zero_lt_one hp hfl hbl z

end

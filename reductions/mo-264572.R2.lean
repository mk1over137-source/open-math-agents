import OMAStatements.S_mo_264572
import Mathlib

-- Reduction mo-264572.R2 of Pi in collisions
-- Credit: @dchaplinsky
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_264572_R2


-- Source: https://mathoverflow.net/questions/264572/pi-in-collisions
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380970
-- Credit: @dchaplinsky for the angle criterion and gap arguments.

namespace CollisionWidth
open Finset Real Filter
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/OeisA11545.conjecture1.R1.H2.R1.lean#L37-L48 (via LTS Wiki)
-- Credit: @sturdy4days for the alternating-series bracket and decimal-block criterion.
private theorem atan_bounds {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    (∑ i ∈ range (2*k), (-1:ℝ)^i * (x^(2*i+1) / (2*i+1))) ≤ arctan x ∧
    arctan x ≤ ∑ i ∈ range (2*k+1), (-1:ℝ)^i * (x^(2*i+1) / (2*i+1)) := by
  let f (i : ℕ) := x^(2*i+1) / (2*i+1 : ℝ)
  have hanti : Antitone f := by
    intro i j hij
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hx1.le (by omega)) (by positivity)
      (by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega))
  have hsum := (Real.hasSum_arctan (x:=x) (by simp [Real.norm_eq_abs,abs_of_nonneg hx,hx1])).tendsto_sum_nat
  have hlim : Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ)^i * f i) atTop (𝓝 (arctan x)) := by
    simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_div_assoc] using hsum
  exact ⟨hanti.alternating_series_le_tendsto hlim k, hanti.tendsto_le_alternating_series hlim k⟩

private theorem scaled {x : ℝ} (hx : 0 < x) (hx10 : x ≤ 1/10) :
    x < (1+x^2/3)*arctan x ∧ (π+x^2)*arctan x < π*x := by
  have hx1 : x < 1 := by linarith
  have h2 : x^2 ≤ 1/100 := by
    have := pow_le_pow_left₀ hx.le hx10 2
    norm_num at this
    exact this
  have h4 : x^4 ≤ x^2 := pow_le_pow_of_le_one hx.le hx1.le (by decide)
  have hlo : x - x^3/3 + x^5/5 - x^7/7 ≤ arctan x := by
    have h := (atan_bounds hx.le hx1 2).1
    norm_num [sum_range_succ] at h
    linarith only [h]
  have hhi : arctan x ≤ x - x^3/3 + x^5/5 := by
    have h := (atan_bounds hx.le hx1 1).2
    norm_num [sum_range_succ] at h
    linarith only [h]
  constructor
  · have hpos : 0 < 4/45 - 8*x^2/105 - x^4/21 := by linarith only [h2,h4]
    calc
      x < (1+x^2/3)*(x - x^3/3 + x^5/5 - x^7/7) := by
        linarith only [mul_pos (pow_pos hx 5) hpos]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
  · have hpx := mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg x)
    have hpos : 0 < π/3 - 1 + x^2/3 - π*x^2/5 - x^4/5 := by
      linarith only [pi_gt_d2,h2,h4,hpx]
    calc
      _ ≤ (π+x^2)*(x - x^3/3 + x^5/5) := mul_le_mul_of_nonneg_left hhi (by positivity)
      _ < π*x := by linarith only [mul_pos (pow_pos hx 3) hpos]

theorem third {m : ℝ} (hm : 10 ≤ m) : π / arctan (1/m) < π*m + (π/3)/m := by
  have hm0 : 0 < m := by linarith
  have hx : 0 < 1/m := by positivity
  have hx10 : 1/m ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) hm
  rw [div_lt_iff₀ (arctan_pos.mpr hx)]
  calc
    π = π*m*(1/m) := by field_simp
    _ < π*m*((1+(1/m)^2/3)*arctan (1/m)) :=
      mul_lt_mul_of_pos_left (scaled hx hx10).1 (by positivity)
    _ = _ := by field_simp

theorem lower {m : ℝ} (hm : 10 ≤ m) : π*m + 1/m < π / arctan (1/m) := by
  have hm0 : 0 < m := by linarith
  have hx : 0 < 1/m := by positivity
  have hx10 : 1/m ≤ 1/10 := one_div_le_one_div_of_le (by norm_num) hm
  rw [lt_div_iff₀ (arctan_pos.mpr hx)]
  calc
    _ = m*((π+(1/m)^2)*arctan (1/m)) := by field_simp
    _ < m*(π*(1/m)) := mul_lt_mul_of_pos_left (scaled hx hx10).2 hm0
    _ = π := by field_simp

end CollisionWidth

namespace CollisionAngle
open Real

private theorem positive_sine {x : ℝ} (low : 0 < x) (high : x < 2*π) :
    x < π ↔ 0 < sin x := by
  refine ⟨sin_pos_of_pos_of_lt_pi low, ?_⟩
  intro h
  by_contra! h'
  have hn := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h')
    (show x-π ≤ π by linarith)
  rw [sin_sub_pi] at hn
  linarith

/-- In this narrow range, the sign of a single imaginary part decides
whether the candidate is below the angular threshold. -/
theorem hit_iff {m : ℝ} {k : ℤ} (hm : 10 ≤ m) (lo : π*m < k)
    (hi : (k : ℝ) < π*m + 2/m) :
    (k : ℝ) < π / arctan (1/m) ↔ 0 < (((m:ℂ) + Complex.I)^k.toNat).im := by
  have hm0 : 0 < m := by linarith
  have hk : 0 < (k : ℝ) := lt_trans (mul_pos pi_pos hm0) lo
  have hk0 : 0 ≤ k := by exact_mod_cast hk.le
  have hkcast : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
  have ha : 0 < arctan (1/m) := arctan_pos.mpr (by positivity)
  have hsmall : arctan (1/m) < 1/m := by
    simpa only [tan_arctan] using lt_tan ha (arctan_lt_pi_div_two _)
  have high : (k : ℝ) * arctan (1/m) < 2*π := by
    have h₁ : 2/m < 1 := (div_lt_one hm0).mpr (by linarith)
    have h₂ : (1:ℝ) < π*m := by nlinarith only [pi_gt_three,hm]
    apply lt_trans (mul_lt_mul_of_pos_left hsmall hk)
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hm0]
    linarith only [hi,h₁,h₂]
  let z := (m:ℂ) + Complex.I
  have hz : 0 < z.re := by simpa [z] using hm0
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have harg : z.arg = arctan (1/m) := by
    have h := arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hz))
      (Complex.arg_lt_pi_div_two_iff.mpr (.inl hz))
    rw [Complex.tan_arg] at h
    simpa [z] using h.symm
  have hpow := Complex.arg_pow_coe_angle z k.toNat
  rw [harg, ← Real.Angle.natCast_mul_eq_nsmul, hkcast] at hpow
  have hs := congrArg Real.Angle.sin hpow
  rw [Real.Angle.sin_coe, Real.Angle.sin_coe, Complex.sin_arg] at hs
  rw [lt_div_iff₀ ha, positive_sine (mul_pos hk ha) high, ← hs,
    div_pos_iff_of_pos_right (norm_pos_iff.mpr (pow_ne_zero _ hz0))]

end CollisionAngle

/-
Spacing and propagation of integer hits in the open intervals between
π times a decimal scale and π divided by the arctangent of its reciprocal.
-/
namespace CollisionGap
open Real

private theorem scale {n : ℕ} (hn : 1 ≤ n) : (10:ℝ) ≤ 10^n := by
  simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) hn

private theorem unique {a : ℝ} {x y : ℤ}
    (hx : a < (x:ℝ)) (hx' : (x:ℝ) < a + 1)
    (hy : a < (y:ℝ)) (hy' : (y:ℝ) < a + 1) : x = y := by
  have h₁ : (x:ℝ) < y+1 := by linarith
  have h₂ : (y:ℝ) < x+1 := by linarith
  have h₃ : x < y+1 := by exact_mod_cast h₁
  have h₄ : y < x+1 := by exact_mod_cast h₂
  omega

/-- At scales less than a doubling of the exponent apart,
the later integer must be the earlier one with zeros appended. -/
theorem same_integer
    (coarse : ∀ {m : ℝ}, 10 ≤ m → π / arctan (1/m) < π*m + 2/m)
    {n t : ℕ} {k l : ℤ} (hn : 1 ≤ n) (hnt : n < t) (ht : t < 2*n)
    (hk : π*10^n < (k:ℝ) ∧ (k:ℝ) < π/arctan (1/10^n))
    (hl : π*10^t < (l:ℝ) ∧ (l:ℝ) < π/arctan (1/10^t)) :
    l = k*10^(t-n) ∧ (10:ℤ) ∣ l := by
  have hd : (0:ℝ) < 10^(t-n) := by positivity
  have hscale : (10:ℝ)^t = 10^n*10^(t-n) := by
    rw [← pow_add, Nat.add_sub_of_le hnt.le]
  have hsmall : (10:ℝ)^(t-n+1) ≤ 10^n :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at hsmall
  have hr : 2/(10:ℝ)^n * 10^(t-n) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith only [hsmall, hd]
  have htens := scale (show 1 ≤ t by omega)
  have hr' : 2/(10:ℝ)^t < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [htens]
  have hu : (l:ℝ) < π*10^t + 1 :=
    (hl.2.trans (coarse htens)).trans (by linarith only [hr'])
  have hcast : ((k*10^(t-n) : ℤ):ℝ) = (k:ℝ)*10^(t-n) := by push_cast; try rfl
  have hlo : π*10^t < ((k*10^(t-n) : ℤ):ℝ) := by
    rw [hcast, hscale, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hk.1 hd
  have hhi : ((k*10^(t-n) : ℤ):ℝ) < π*10^t + 1 := by
    rw [hcast, hscale]
    linarith only [hr, mul_lt_mul_of_pos_right (hk.2.trans (coarse (scale hn))) hd]
  have eq := unique hl.1 hu hlo hhi
  refine ⟨eq, ?_⟩
  rw [eq]
  apply dvd_mul_of_dvd_right
  simpa only [pow_one] using pow_dvd_pow (10:ℤ) (by omega : 1 ≤ t-n)

private theorem atan_multiple {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (d : ℕ) (hd : (d:ℝ)*x ≤ 1) : arctan ((d:ℝ)*x) ≤ d * arctan x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hd
    have hu : (d:ℝ)*x ≤ 1 := by linarith only [hd, hx]
    have hprod : (d:ℝ)*x*x < 1 := by
      linarith only [mul_le_mul_of_nonneg_right hu hx, hx']
    rw [Nat.cast_succ]
    calc
      arctan (((d:ℝ)+1)*x) = arctan ((d:ℝ)*x+x) := by rw [add_mul, one_mul]
      _ ≤ arctan ((d:ℝ)*x) + arctan x := by
        rw [Real.arctan_add hprod, Real.arctan_le_arctan_iff, le_div_iff₀ (sub_pos.mpr hprod)]
        have h : 0 ≤ ((d:ℝ)*x+x)*((d:ℝ)*x*x) := by positivity
        linarith only [h]
      _ ≤ (d:ℝ)*arctan x + arctan x := by linarith only [ih hu]
      _ = ((d:ℝ)+1)*arctan x := by ring

/-- Erasing trailing zeros preserves a hit, down to exponent one.
This implication uses no approximation to the arctangent. -/
theorem descend {u t : ℕ} {j l : ℤ} (hu : 1 ≤ u) (hut : u ≤ t)
    (e : l = j*10^(t-u))
    (hl : π*10^t < (l:ℝ) ∧ (l:ℝ) < π/arctan (1/10^t)) :
    π*10^u < (j:ℝ) ∧ (j:ℝ) < π/arctan (1/10^u) := by
  let d : ℕ := 10^(t-u)
  have hd : (0:ℝ) < d := by dsimp [d]; positivity
  have he : (10:ℝ)^t = 10^u*(d:ℝ) := by
    dsimp [d]
    push_cast
    rw [← pow_add, Nat.add_sub_of_le hut]
  have el : (l:ℝ) = (j:ℝ)*d := by dsimp [d]; exact_mod_cast e
  have left : π*10^u < (j:ℝ) := by
    have h := hl.1
    rw [he, el, ← mul_assoc] at h
    by_contra! hbad
    exact h.not_ge (mul_le_mul_of_nonneg_right hbad hd.le)
  have hj : (0:ℝ) < j := lt_trans (by positivity) left
  have hscale : (d:ℝ)*(1/(10:ℝ)^t) = 1/10^u := by
    rw [he]
    field_simp
  have hx : 1/(10:ℝ)^t < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [scale (hu.trans hut)]
  have hu' : (d:ℝ)*(1/(10:ℝ)^t) ≤ 1 := by
    rw [hscale, div_le_iff₀ (by positivity)]
    linarith only [scale hu]
  have hat := atan_multiple (by positivity) hx d hu'
  rw [hscale] at hat
  have hupp := (lt_div_iff₀ (Real.arctan_pos.mpr (by positivity))).mp hl.2
  rw [el, mul_assoc] at hupp
  refine ⟨left, (lt_div_iff₀ (Real.arctan_pos.mpr (by positivity))).mpr ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hat hj.le) hupp

theorem intermediate
    (coarse : ∀ {m : ℝ}, 10 ≤ m → π / arctan (1/m) < π*m + 2/m)
    {n t : ℕ} {k l : ℤ} (hn : 1 ≤ n) (hnt : n < t) (ht : t < 2*n)
    (hk : π*10^n < (k:ℝ) ∧ (k:ℝ) < π/arctan (1/10^n))
    (hl : π*10^t < (l:ℝ) ∧ (l:ℝ) < π/arctan (1/10^t))
    {u : ℕ} (hnu : n ≤ u) (hut : u ≤ t) :
    π*10^u < ((k*10^(u-n):ℤ):ℝ) ∧ ((k*10^(u-n):ℤ):ℝ) < π/arctan (1/10^u) := by
  refine descend (hn.trans hnu) hut ?_ hl
  rw [(same_integer coarse hn hnt ht hk hl).1, mul_assoc, ← pow_add,
    show u-n+(t-u)=t-n by omega]

/-- For arbitrarily large n, all exponents strictly between n and 2n
are free of hits. Otherwise each hit would propagate to the next scale,
and eventually its scaled distance above π·10^n would exceed one. -/
theorem arbitrarily_long_gaps
    (coarse : ∀ {m : ℝ}, 10 ≤ m → π / arctan (1/m) < π*m + 2/m)
    (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ t : ℕ, n < t → t < 2*n →
      ¬ ∃ k : ℤ, π*10^t < (k:ℝ) ∧ (k:ℝ) < π/arctan (1/10^t) := by
  by_contra! dense
  obtain ⟨a, ha, _, k, hk⟩ := dense (N+2) (by omega)
  have hits (r : ℕ) :
      π*10^(a+r) < ((k*10^r:ℤ):ℝ) ∧
        ((k*10^r:ℤ):ℝ) < π/arctan (1/10^(a+r)) := by
    induction r with
    | zero => simpa using hk
    | succ r ih =>
      obtain ⟨t, hlt, htu, l, hl⟩ := dense (a+r) (by omega)
      have h := intermediate coarse (show 1 ≤ a+r by omega) hlt htu ih hl
        (u := a+r.succ) (by omega) (by omega)
      rw [mul_assoc, ← pow_add, show r+(a+r.succ-(a+r))=r.succ by omega] at h
      exact h
  have hd : 0 < (k:ℝ) - π*10^a := sub_pos.mpr hk.1
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (1/((k:ℝ)-π*10^a)) (show (1:ℝ)<10 by norm_num)
  have hlarge := (div_lt_iff₀ hd).mp hr
  have htens := scale (show 1 ≤ a+r by omega)
  have hnarrow : 2/(10:ℝ)^(a+r) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [htens]
  have hsmall : ((k*10^r:ℤ):ℝ) < π*10^(a+r)+1 :=
    ((hits r).2.trans (coarse htens)).trans (by linarith only [hnarrow])
  rw [pow_add] at hsmall
  push_cast at hsmall
  linarith only [hlarge, hsmall]

/-- If every sufficiently late hit were divisible by ten, it would
descend to the preceding exponent. One late gap therefore persists. -/
theorem eventual_of_primitive
    (coarse : ∀ {m : ℝ}, 10 ≤ m → π / arctan (1/m) < π*m + 2/m)
    (primitive : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℤ, ¬ (10:ℤ) ∣ k →
      ¬ (π*10^n < (k:ℝ) ∧ (k:ℝ) < π/arctan (1/10^n))) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℤ,
      ¬ (π*10^n < (k:ℝ) ∧ (k:ℝ) < π/arctan (1/10^n)) := by
  obtain ⟨N, hN⟩ := primitive
  obtain ⟨a, ha, gap⟩ := arbitrarily_long_gaps coarse (N+2)
  refine ⟨a+1, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro k hit
    exact gap (a+1) (by omega) (by omega) ⟨k, hit⟩
  | succ n hn ih =>
    intro k hit
    by_cases h : (10:ℤ) ∣ k
    · obtain ⟨j, hj⟩ := h
      have e : k = j * 10^(n.succ-n) := by
        rw [show n.succ-n=1 by omega, pow_one, mul_comm, hj]
      exact ih j (descend (by omega) (by omega) e hit)
    · exact hN _ (by omega) k h hit

theorem eventual_iff_primitive
    (coarse : ∀ {m : ℝ}, 10 ≤ m → π / arctan (1/m) < π*m + 2/m) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℤ,
      ¬ (π*10^n < (k:ℝ) ∧ (k:ℝ) < π/arctan (1/10^n))) ↔
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℤ, ¬ (10:ℤ) ∣ k →
      ¬ (π*10^n < (k:ℝ) ∧ (k:ℝ) < π/arctan (1/10^n))) := by
  refine ⟨?_, eventual_of_primitive coarse⟩
  rintro ⟨N, hN⟩
  exact ⟨N, fun n hn k _ => hN n hn k⟩

end CollisionGap

namespace HalfAngle
open Real

theorem half_im_pos {m : ℝ} {h : ℕ} (hm : 10 ≤ m) (lo : π*m < ((2*h : ℕ) : ℝ))
    (hi : ((2*h : ℕ) : ℝ) < π*m + 2/m) :
    0 < (((m:ℂ)+Complex.I)^h).im := by
  push_cast at lo hi
  have hm0 : 0 < m := by linarith
  have hh : 0 < (h:ℝ) := by linarith only [lo, mul_pos pi_pos hm0]
  have ha : 0 < arctan (1/m) := arctan_pos.mpr (by positivity)
  have hsmall : arctan (1/m) < 1/m := by
    simpa only [tan_arctan] using lt_tan ha (arctan_lt_pi_div_two _)
  have high : (h : ℝ) * arctan (1/m) < π := by
    have h₁ : 2/m < 1 := (div_lt_one hm0).mpr (by linarith)
    have h₂ : (1:ℝ) < π*m := by nlinarith only [pi_gt_three,hm]
    apply lt_trans (mul_lt_mul_of_pos_left hsmall hh)
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hm0]
    linarith only [hi,h₁,h₂]
  let z := (m:ℂ) + Complex.I
  have hz : 0 < z.re := by simpa [z] using hm0
  have hz0 : z ≠ 0 := by
    intro he
    simp [he] at hz
  have harg : z.arg = arctan (1/m) := by
    have he := arctan_tan (Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl hz))
      (Complex.arg_lt_pi_div_two_iff.mpr (.inl hz))
    rw [Complex.tan_arg] at he
    simpa [z] using he.symm
  have hpow := Complex.arg_pow_coe_angle z h
  rw [harg, ← Real.Angle.natCast_mul_eq_nsmul] at hpow
  have hs := congrArg Real.Angle.sin hpow
  rw [Real.Angle.sin_coe, Real.Angle.sin_coe, Complex.sin_arg] at hs
  have hp := sin_pos_of_pos_of_lt_pi (mul_pos hh ha) high
  rw [← hs, div_pos_iff_of_pos_right (norm_pos_iff.mpr (pow_ne_zero _ hz0))] at hp
  exact hp

theorem even_iff {m : ℝ} {h : ℕ} (hm : 10 ≤ m) (lo : π*m < ((2*h : ℕ) : ℝ))
    (hi : ((2*h : ℕ) : ℝ) < π*m + 2/m) :
    0 < (((m:ℂ)+Complex.I)^(2*h)).im ↔ 0 < (((m:ℂ)+Complex.I)^h).re := by
  have hp := half_im_pos hm lo hi
  rw [pow_mul', pow_two, Complex.mul_im, mul_comm _ (((m:ℂ)+Complex.I)^h).re, ← two_mul,
    mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 2), mul_pos_iff_of_pos_right hp]

theorem odd_iff (m : ℝ) (h : ℕ) :
    let z := ((m:ℂ)+Complex.I)^h
    0 < (((m:ℂ)+Complex.I)^(2*h+1)).im ↔ 0 < z.re^2 + 2*m*z.re*z.im - z.im^2 := by
  dsimp only
  rw [pow_succ, pow_mul', pow_two]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_add, add_zero, mul_one]
  ring_nf

end HalfAngle

namespace CollisionEndpoint
open Real

/-- Twice the angle has rational cosine strictly between 1/2 and 1.
Niven's theorem therefore rules out every rational threshold. -/
theorem irrational_threshold {m : ℕ} (hm : 2 ≤ m) :
    Irrational (π / arctan (1/(m:ℝ))) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have ha : 0 < arctan (1/(m:ℝ)) := arctan_pos.mpr (by positivity)
  have hc : cos (2 * arctan (1/(m:ℝ))) =
      ((m:ℝ)^2-1) / ((m:ℝ)^2+1) := by
    rw [cos_two_mul, cos_sq_arctan]
    field_simp
    ring
  have hpos : 0 < (m:ℝ)^2 + 1 := by positivity
  have hl : 1/2 < cos (2 * arctan (1/(m:ℝ))) := by
    rw [hc, lt_div_iff₀ hpos]
    nlinarith
  have hu : cos (2 * arctan (1/(m:ℝ))) < 1 := by
    rw [hc, div_lt_iff₀ hpos]
    linarith
  rintro ⟨q,hq⟩
  have hq0 : 0 < (q:ℝ) := hq.symm ▸ div_pos pi_pos ha
  have hr : ∃ t : ℚ, 2 * arctan (1/(m:ℝ)) = t * π := by
    refine ⟨2/q, ?_⟩
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hq0.ne']
    linarith only [(eq_div_iff ha.ne').mp hq]
  have hrat : ∃ t : ℚ, cos (2 * arctan (1/(m:ℝ))) = t := by
    refine ⟨((m:ℚ)^2-1)/((m:ℚ)^2+1), ?_⟩
    push_cast
    exact hc
  have h := niven hr hrat
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h | h <;> linarith only [h,hl,hu]

theorem ne_threshold {m : ℕ} (hm : 10 ≤ m) (k : ℤ) :
    (k : ℝ) ≠ π / arctan (1/(m:ℝ)) :=
  ((irrational_threshold (m := m) (by omega)).ne_int k).symm

end CollisionEndpoint

open Real

theorem big_scale {n : ℕ} (hn : 1 ≤ n) : (10:ℝ) ≤ 10^n := by
  simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 10 by norm_num) hn

theorem relax {m : ℝ} (hm : 10 ≤ m) :
    π*m+(π/3)/m < π*m+2/m := by
  have pos : 0 < m := by linarith
  gcongr
  linarith [pi_lt_four]

theorem coarse {m : ℝ} (hm : 10 ≤ m) : π/arctan (1/m) < π*m + 2/m :=
  (CollisionWidth.third hm).trans (relax hm)

/-- At a positive exponent the upper endpoint cannot be an integer. -/
theorem floor_eq_iff {n : ℕ} (hn : 1 ≤ n) :
    ⌊π / arctan (1 / (10:ℝ)^n)⌋ = ⌊π / (1 / (10:ℝ)^n)⌋ ↔
      ∀ k : ℤ, ¬ (π*10^n < (k:ℝ) ∧ (k:ℝ) < π / arctan (1/10^n)) := by
  have endpoint (k : ℤ) : (k:ℝ) ≠ π / arctan (1/(10:ℝ)^n) := by
    have hm : 10 ≤ (10:ℕ)^n := by exact_mod_cast big_scale hn
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using CollisionEndpoint.ne_threshold hm k
  have below := lt_trans (lt_add_of_pos_right _ (by positivity : 0 < 1/(10:ℝ)^n))
    (CollisionWidth.lower (big_scale hn))
  rw [show π / (1 / (10:ℝ)^n) = π * 10^n by rw [one_div, div_inv_eq_mul]]
  constructor
  · intro eq k hit
    have h := Int.le_floor.mpr hit.2.le
    rw [eq] at h
    exact hit.1.not_ge (Int.le_floor.mp h)
  · intro valid
    refine le_antisymm (Int.le_floor.mpr ?_) (Int.floor_mono below.le)
    by_contra! h
    exact valid _ ⟨h,lt_of_le_of_ne (Int.floor_le _) (endpoint _)⟩

/-- Entire intervals of agreement at arbitrarily large scales. -/
theorem long_agreement (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ t : ℕ, n < t → t < 2*n →
      ⌊π / arctan (1 / (10:ℝ)^t)⌋ = ⌊π / (1 / (10:ℝ)^t)⌋ := by
  obtain ⟨n,hn,good⟩ := CollisionGap.arbitrarily_long_gaps coarse N
  refine ⟨n,hn,fun t ht hu => (floor_eq_iff (by omega)).2 ?_⟩
  exact fun k hit => good t ht hu ⟨k,hit⟩

/- Separate even and odd integer candidates k at the start of a run of
failures. Only candidates not divisible by ten are needed. Write M = 10^n.
Instead of comparing arctangents, test the real and imaginary parts of
(M+i)^h where h is the integer part of k/2. Both parts are integers. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, A ≤ n → ∀ h : ℕ, ¬ 5 ∣ h →
    let m : ℝ := 10^n
    π*m < ((2*h:ℕ):ℝ) → ((2*h:ℕ):ℝ) < π*m + (π/3)/m →
      (((10:ℂ)^n + Complex.I)^h).re ≤ 0

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, A ≤ n → ∀ h : ℕ,
    let m : ℝ := 10^n
    let z := ((10:ℂ)^n + Complex.I)^h
    π*m < ((2*h+1:ℕ):ℝ) → ((2*h+1:ℕ):ℝ) < π*m + (π/3)/m →
      z.re^2 + 2*m*z.re*z.im - z.im^2 ≤ 0

theorem primitive_free (he : H1) (ho : H2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℤ, ¬ (10:ℤ) ∣ k →
      ¬ (π*10^n < (k:ℝ) ∧ (k:ℝ) < π/arctan (1/10^n)) := by
  obtain ⟨A,even⟩ := he
  obtain ⟨B,odd⟩ := ho
  refine ⟨max 1 (max A B), ?_⟩
  rintro n hn k nd ⟨lo,hi⟩
  have big := big_scale (by omega : 1 ≤ n)
  have hk : 0 < k := by exact_mod_cast (lt_trans (by positivity) lo : (0:ℝ) < k)
  have upper := hi.trans (CollisionWidth.third big)
  have near := hi.trans (coarse big)
  have pos := (CollisionAngle.hit_iff big lo near).mp hi
  let h := k.toNat / 2
  rcases (by omega : k.toNat = 2*h ∨ k.toNat = 2*h+1) with e | e
  · have eq : ((2*h:ℕ):ℝ) = k := by rw [← e]; exact_mod_cast Int.toNat_of_nonneg hk.le
    rw [e] at pos
    have sign := (HalfAngle.even_iff (h:=h) big (eq.symm ▸ lo) (eq.symm ▸ near)).mp pos
    push_cast at sign
    rw [← eq] at lo upper
    exact (not_lt.mpr (even n (by omega) h (by omega) lo upper)) sign
  · have eq : ((2*h+1:ℕ):ℝ) = k := by rw [← e]; exact_mod_cast Int.toNat_of_nonneg hk.le
    rw [e] at pos
    have sign := (HalfAngle.odd_iff ((10:ℝ)^n) h).mp pos
    push_cast at sign
    rw [← eq] at lo upper
    exact (not_lt.mpr (odd n (by omega) h lo upper)) sign

theorem sufficient (he : H1) (ho : H2) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ⌊π / arctan (1 / (10:ℝ)^n)⌋ = ⌊π / (1 / (10:ℝ)^n)⌋ := by
  obtain ⟨N,valid⟩ := CollisionGap.eventual_of_primitive coarse (primitive_free he ho)
  exact ⟨N+1, fun n hn => (floor_eq_iff (by omega)).2 (valid n (by omega))⟩

theorem nonpositive {n k : ℕ} (hn : 1 ≤ n)
    (eq : ⌊π / arctan (1 / (10:ℝ)^n)⌋ = ⌊π / (1 / (10:ℝ)^n)⌋)
    (lo : π*10^n < (k:ℝ)) (hi : (k:ℝ) < π*10^n+(π/3)/10^n) :
    (((10:ℂ)^n+Complex.I)^k).im ≤ 0 := by
  have h := big_scale hn
  have hk : π*10^n < ((k:ℤ):ℝ) := by simpa using lo
  have hk' : ((k:ℤ):ℝ) < π*10^n+2/10^n := by simpa using hi.trans (relax h)
  apply le_of_not_gt
  intro pos
  apply (floor_eq_iff hn).mp eq k
  refine ⟨hk,(CollisionAngle.hit_iff h hk hk').mpr ?_⟩
  simpa using pos

theorem necessary
    (valid : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ⌊π / arctan (1 / (10:ℝ)^n)⌋ = ⌊π / (1 / (10:ℝ)^n)⌋) : H1 ∧ H2 := by
  obtain ⟨N,all⟩ := valid
  constructor
  · refine ⟨N+1,?_⟩
    intro n hn h _
    dsimp only
    intro lo hi
    have big := big_scale (by omega : 1 ≤ n)
    have test := HalfAngle.even_iff (h:=h) big lo (hi.trans (relax big))
    push_cast at test
    exact le_of_not_gt (fun pos => (not_lt.mpr
      (nonpositive (by omega) (all n (by omega)) lo hi)) (test.mpr pos))
  · refine ⟨N+1,?_⟩
    intro n hn h
    dsimp only
    intro lo hi
    have test := HalfAngle.odd_iff ((10:ℝ)^n) h
    dsimp only at test
    push_cast at test
    exact le_of_not_gt (fun pos => (not_lt.mpr
      (nonpositive (by omega) (all n (by omega)) lo hi)) (test.mpr pos))

theorem main : H1 → H2 → type_of% @OMA.S_mo_264572.main := by
  exact sufficient

end OMA.R_mo_264572_R2

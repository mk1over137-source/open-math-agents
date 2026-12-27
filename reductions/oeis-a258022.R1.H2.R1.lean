import OMAReductions.R_oeis_a258022_R1
import Mathlib

-- Reduction oeis-a258022.R1.H2.R1 of step oeis-a258022.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a258022_R1_H2_R1


-- Source: https://oeis.org/A258022
-- Source: https://lefttosolve.com/p/oeis-a258020/agent.txt
-- Credit: @i-kacba for the external search via continued fractions and integer bounds.

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380879
-- Credit: @dchaplinsky for the binary splitting proof.
/- A rational enclosure by binary splitting of paired arctangent terms.
The second component stores the product of the odd denominators. -/
namespace CollisionBound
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

private theorem paired (q : ℝ) (k : ℕ) :
    (∑ i ∈ range (2*k), (-1:ℝ)^i * ((1/q)^(2*i+1)/(2*i+1))) =
      ∑ i ∈ range k, ((1/q)^(4*i+1)/(1+4*i) - (1/q)^(4*i+3)/(1+4*i+2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    rw [pow_succ (-1:ℝ) (2*k), (even_two.mul_right k).neg_one_pow]
    push_cast
    rw [show 2*(2*k)+1 = 4*k+1 by omega, show 2*(2*k+1)+1 = 4*k+3 by omega]
    ring

section
variable (tree : ℕ → ℕ → ℕ → ℕ × ℕ)
variable (base : ∀ q d, tree q 0 d = (q^2*(d+2)-d, d*(d+2)))
variable (next : ∀ q i d, tree q (i+1) d =
    let l := tree q i d
    let r := tree q i (d+4*2^i)
    (l.1*r.2*q^(4*2^i)+r.1*l.2,l.2*r.2))

include base next in
theorem binary_eval (q h d : ℕ) (hq : 1 < q) (hd : 0 < d) :
    0 < (tree q h d).2 ∧
    (∑ i ∈ range (2^h), ((1/(q:ℝ))^(4*i+1)/(d+4*i) - (1/(q:ℝ))^(4*i+3)/(d+4*i+2))) =
      (q:ℝ)*(tree q h d).1 / ((tree q h d).2*(q:ℝ)^(4*2^h)) := by
  have qp : (0:ℝ) < q := by positivity
  have dp : (0:ℝ) < d := by positivity
  induction h generalizing d with
  | zero =>
    rw [base]
    have hs : d ≤ q^2*(d+2) := le_trans (by omega : d ≤ d+2)
      (Nat.le_mul_of_pos_left _ (by positivity))
    constructor
    · exact Nat.mul_pos hd (by omega)
    simp only [pow_zero, sum_range_one, zero_add, Nat.cast_zero, mul_zero,
      add_zero, Nat.cast_sub hs, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, mul_one]
    field_simp
  | succ h ih =>
    obtain ⟨hl, il⟩ := ih d hd dp
    obtain ⟨hr, ir⟩ := ih (d+4*2^h) (by omega) (by positivity)
    rw [next]
    dsimp only
    refine ⟨Nat.mul_pos hl hr, ?_⟩
    have split : 2^(h+1) = 2^h+2^h := by rw [pow_succ]; omega
    rw [split, sum_range_add, il]
    have tail :
        (∑ i ∈ range (2^h), ((1/(q:ℝ))^(4*(2^h+i)+1)/(d+4*↑(2^h+i : ℕ)) -
          (1/(q:ℝ))^(4*(2^h+i)+3)/(d+4*↑(2^h+i : ℕ)+2))) =
          (q:ℝ)*(tree q h (d+4*2^h)).1 /
            ((tree q h (d+4*2^h)).2*(q:ℝ)^(4*2^h)) / (q:ℝ)^(4*2^h) := by
      rw [← ir, sum_div]
      apply sum_congr rfl
      intro i _
      rw [show 4*(2^h+i)+1 = (4*i+1)+4*2^h by ring,
          show 4*(2^h+i)+3 = (4*i+3)+4*2^h by ring, pow_add, pow_add]
      push_cast
      rw [show (d:ℝ)+4*(2^h+i) = (d+4*2^h)+4*i by ring, one_div, inv_pow, inv_pow, inv_pow]
      ring
    rw [tail, Nat.mul_add, pow_add]
    have lp : (0:ℝ) < (tree q h d).2 := by exact_mod_cast hl
    have rp : (0:ℝ) < (tree q h (d+4*2^h)).2 := by exact_mod_cast hr
    push_cast
    field_simp

private theorem floor_bounds (x d S v : ℕ) (hd : 0 < d) (he : S*x/d = v) :
    (v:ℝ) ≤ S*((x:ℝ)/d) ∧ S*((x:ℝ)/d) < v+1 := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [← mul_div_assoc, le_div_iff₀ hp, div_lt_iff₀ hp]
  subst v
  constructor
  · exact_mod_cast Nat.div_mul_le_self (S*x) d
  · exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (S*x/d))

include base next in
theorem atan_cell (q h S v : ℕ) (hq : 1 < q) (size : S ≤ q^(4*2^h))
    (hv : S*(q*(tree q h 1).1)/((tree q h 1).2*q^(4*2^h)) = v) :
    (v:ℝ) ≤ S*arctan (1/(q:ℝ)) ∧ S*arctan (1/(q:ℝ)) ≤ v+2 := by
  have qp : (0:ℝ) < q := by positivity
  have q1 : (1:ℝ) < q := by exact_mod_cast hq
  have bound := atan_bounds (show (0:ℝ) ≤ 1/q by positivity) ((div_lt_one qp).mpr q1) (2^h)
  obtain ⟨hd,hs⟩ := binary_eval tree base next q h 1 hq (by decide)
  rw [sum_range_succ, paired, (even_two.mul_right (2^h)).neg_one_pow] at bound
  simp only [Nat.cast_one] at hs
  rw [hs] at bound
  have hit := floor_bounds _ _ _ _ (by exact Nat.mul_pos hd (by positivity)) hv
  push_cast at hit
  have tail : (S:ℝ) * (1 * ((1/(q:ℝ))^(2*(2*2^h)+1)/(2*↑(2*2^h:ℕ)+1))) ≤ 1 := by
    rw [one_mul, one_div, inv_pow, ← one_div, ← mul_div_assoc, ← mul_div_assoc, mul_one]
    rw [div_le_iff₀ (by positivity), one_mul, div_le_iff₀ (by positivity)]
    calc
      _ ≤ (q:ℝ)^(4*2^h) := by exact_mod_cast size
      _ ≤ (q:ℝ)^(2*(2*2^h)+1) := pow_le_pow_right₀ q1.le (by omega)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) (2*2^h)])
  have ns : (0:ℝ) ≤ S := Nat.cast_nonneg _
  constructor
  · exact hit.1.trans (mul_le_mul_of_nonneg_left bound.1 ns)
  · have upper := mul_le_mul_of_nonneg_left bound.2 ns
    rw [mul_add] at upper
    linarith only [tail, upper, hit.2]

end

theorem machin (D S A B P : ℕ)
    (scale : S = 10^(D+10))
    (f : (A:ℝ) ≤ S*arctan (1/(5:ℝ)) ∧ S*arctan (1/(5:ℝ)) ≤ A+2)
    (g : (B:ℝ) ≤ S*arctan (1/(239:ℝ)) ∧ S*arctan (1/(239:ℝ)) ≤ B+2)
    (hl : 10^10*P + 4*(B+2) ≤ 16*A)
    (hu : 16*(A+2) ≤ 10^10*(P+1) + 4*B) :
    (P:ℝ) ≤ π * 10^D ∧ π * 10^D ≤ ((P+1:ℕ):ℝ) := by
  have hm : (S:ℝ)*π = 16*((S:ℝ)*arctan (1/5))-4*((S:ℝ)*arctan (1/239)) := by
    simp only [one_div]
    linear_combination -4*(S:ℝ)*Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have l : (10:ℝ)^10*P + 4*(B+2) ≤ 16*A := by exact_mod_cast hl
  have u : 16*((A:ℝ)+2) ≤ 10^10*(P+1) + 4*B := by exact_mod_cast hu
  have hscale : (S:ℝ) = 10^D*10^10 := by rw [scale, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  have low : (10:ℝ)^10*P ≤ S*π := by linarith only [l, hm, f.1, g.2]
  have high : (S:ℝ)*π ≤ 10^10*((P:ℝ)+1) := by linarith only [u, hm, f.2, g.1]
  rw [hscale] at low high
  push_cast
  constructor <;> linarith only [low,high]
end CollisionBound

namespace UpperBlock
open Real

theorem alpha_props : 0 < 2 / π ∧ 2 / π < 1 ∧ Irrational (2 / π) := by
  refine ⟨by positivity, (div_lt_one pi_pos).mpr (by linarith only [pi_gt_three]), ?_⟩
  simpa only [Nat.cast_two] using irrational_pi.natCast_div (by decide : (2 : ℕ) ≠ 0)

-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a258022.R1.H1.lean#L19-L74 (via LTS Wiki)
private lemma arctan_bounds {x : ℝ} (hx : 0 < x) :
    x/(1+x^2) ≤ arctan x ∧ arctan x ≤ x := by
  obtain ⟨c,hc,eq⟩ := exists_deriv_eq_slope arctan hx continuous_arctan.continuousOn
    (differentiable_arctan.differentiableOn)
  rw [Real.deriv_arctan] at eq
  simp [arctan_zero] at eq
  have hcx : c^2 ≤ x^2 := by nlinarith [sq_nonneg (x-c),mul_nonneg (sub_nonneg.mpr hc.2.le) (add_nonneg hc.1.le hx.le)]
  rw [← one_div] at eq
  have ec := (div_eq_div_iff (show 1+c^2 ≠ 0 by positivity) hx.ne').mp eq
  have ea : 0 ≤ arctan x := arctan_nonneg.mpr hx.le
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg ea (sub_nonneg.mpr hcx)]
  · nlinarith [mul_nonneg ea (sq_nonneg c)]

theorem window {n q : ℤ} (hn : 100 ≤ n)
    (lo : arctan (1/((n:ℝ)+1)) < (q:ℝ)*π/2-n)
    (hi : (q:ℝ)*π/2-n < arctan (1/((n:ℝ)-1))) :
    0 < (q:ℝ) - 2/π*n ∧ 3*(n:ℝ)*(q - 2/π*n) < 2 ∧
    2 < ((q:ℝ)*π-2*n)*(n+2) ∧ ((q:ℝ)*π-2*n)*(n-1) < 2 := by
  have nr : (100:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ)-1 := by linarith
  have pos₁ : 0 < (n:ℝ)+1 := by linarith
  have pos₂ : 0 < (n:ℝ)+2 := by linarith
  have al := (arctan_bounds (one_div_pos.mpr pos₁)).1
  have au := (arctan_bounds (one_div_pos.mpr pos)).2
  have le : 1/((n:ℝ)+2) ≤ (1/(n+1))/(1+(1/(n+1))^2) := by
    have e : 1/((n:ℝ)+1)/(1+(1/(n+1))^2) = (n+1)/((n+1)^2+1) := by field_simp
    rw [e]
    apply (div_le_div_iff₀ pos₂ (by positivity)).mpr
    nlinarith
  have l := (div_lt_iff₀ pos₂).mp (le.trans_lt (al.trans_lt lo))
  have u := (lt_div_iff₀ pos).mp (hi.trans_le au)
  have cap : (q:ℝ)*π/2 - n < 1/99 :=
    (hi.trans_le au).trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have delta : (q:ℝ) - 2/π*n = 2*((q:ℝ)*π/2-n)/π := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hp := (arctan_pos.mpr (one_div_pos.mpr pos₁)).trans lo
    rw [delta]
    exact div_pos (mul_pos (by norm_num) hp) pi_pos
  · rw [delta, ← mul_div_assoc, div_lt_iff₀ pi_pos]
    linarith only [u, cap, pi_gt_d2]
  · linarith only [l]
  · linarith only [u]

end UpperBlock

namespace UpperBlock

private lemma strict_line {α : ℝ} (irr : Irrational α) (a : ℤ)
    {b : ℤ} (hb : 0 < b) : α*b ≠ (a:ℝ) := by
  intro h
  exact irr.ne_rational a b ((eq_div_iff (by exact_mod_cast hb.ne')).mpr h)

/-- Keeping c/d fixed, advance the lower endpoint until its error
is positive and smaller than the upper error. -/
private lemma improve_lower {α : ℝ} (irr : Irrational α)
    {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d) (det : b*c-a*d=1)
    (lo : (a:ℝ) < α*b) (hi : α*d < (c:ℝ))
    (ok : d ≤ b ∨ (c:ℝ)-α*d < α*b-a) :
    ∃ A B : ℤ, 0 < B ∧ d ≤ B ∧ B*c-A*d=1 ∧
      (A:ℝ) < α*B ∧ α*B-A < (c:ℝ)-α*d := by
  let E := (c:ℝ)-α*d
  let F := α*b-a
  have he : 0 < E := sub_pos.mpr hi
  have hf : 0 < F := sub_pos.mpr lo
  let t := ⌊F/E⌋
  have ht : 0 ≤ t := Int.floor_nonneg.mpr (div_nonneg hf.le he.le)
  have hB : 0 < b+t*d := add_pos_of_pos_of_nonneg hb (mul_nonneg ht hd.le)
  have cap : d ≤ b+t*d := by
    rcases ok with h | h
    · exact h.trans (le_add_of_nonneg_right (mul_nonneg ht hd.le))
    · have h1 : 0 < t := Int.floor_pos.mpr ((one_le_div he).mpr h.le)
      have := mul_le_mul_of_nonneg_right (show 1 ≤ t by omega) hd.le
      linarith
  have iden : α*((b+t*d:ℤ):ℝ)-((a+t*c:ℤ):ℝ) = F-t*E := by
    dsimp only [F,E]
    push_cast
    ring
  have pos : 0 ≤ α*((b+t*d:ℤ):ℝ)-((a+t*c:ℤ):ℝ) := by
    rw [iden]
    exact Int.sub_floor_div_mul_nonneg F he
  refine ⟨a+t*c,b+t*d,hB,cap,?_,?_,?_⟩
  · rw [show (b+t*d)*c-(a+t*c)*d = b*c-a*d by ring, det]
  · exact lt_of_le_of_ne (sub_nonneg.mp pos) (strict_line irr _ hB).symm
  · rw [iden]
    exact Int.sub_floor_div_mul_lt F he

/-- Choose the last possible upper denominator up to n. After improvement
of the lower endpoint, the next upper denominator must be greater than n. -/
theorem bracket {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (irr : Irrational α)
    (n : ℤ) (hn : 1 ≤ n) :
    ∃ a b c d r : ℤ, 0 < b ∧ 0 < d ∧ 0 < r ∧ b*c-a*d=1 ∧
      (a:ℝ) < α*b ∧ ((c+r*a:ℤ):ℝ) > α*((d+r*b:ℤ):ℝ) ∧
      ((c+(r+1)*a:ℤ):ℝ) < α*((d+(r+1)*b:ℤ):ℝ) ∧
      d ≤ n ∧ n < d+r*b ∧ d ≤ b ∧ ((c:ℝ)-α*d) < 1/(d:ℝ) := by
  let P (d : ℤ) := d ≤ n ∧ 0 < d ∧ ∃ a b c : ℤ, 0 < b ∧ b*c-a*d=1 ∧
    (a:ℝ) < α*b ∧ α*d < (c:ℝ) ∧ (d ≤ b ∨ (c:ℝ)-α*d < α*b-a)
  have first : P 1 :=
    ⟨hn,by decide,0,1,1,by decide,by decide,by simpa using ha,
      by simpa using ha1,Or.inl le_rfl⟩
  obtain ⟨d,hP,hmax⟩ := Int.exists_greatest_of_bdd (P := P)
    ⟨n,fun _ h => h.1⟩ ⟨1,first⟩
  obtain ⟨hdn,hd,u,v,c,hv,det₀,lo₀,hi,ok⟩ := hP
  obtain ⟨a,b,hb,hdb,det,lo,lt⟩ := improve_lower irr hv hd det₀ lo₀ hi ok
  let E := (c:ℝ)-α*d
  let F := α*b-a
  have he : 0 < E := sub_pos.mpr hi
  have hf : 0 < F := sub_pos.mpr lo
  let r := ⌊E/F⌋
  have hr : 0 < r := Int.floor_pos.mpr ((one_le_div hf).mpr lt.le)
  have step := mul_pos hr hb
  have hd' : 0 < d+r*b := add_pos hd step
  have iden : ((c+r*a:ℤ):ℝ)-α*((d+r*b:ℤ):ℝ) = E-r*F := by
    dsimp only [E,F]
    push_cast
    ring
  have high : α*((d+r*b:ℤ):ℝ) < ((c+r*a:ℤ):ℝ) := by
    apply lt_of_le_of_ne _ (strict_line irr _ hd')
    apply sub_nonneg.mp
    rw [iden]
    exact Int.sub_floor_div_mul_nonneg E hf
  have small : ((c+r*a:ℤ):ℝ)-α*((d+r*b:ℤ):ℝ) < α*b-a := by
    rw [iden]
    exact Int.sub_floor_div_mul_lt E hf
  refine ⟨a,b,c,d,r,hb,hd,hr,det,lo,high,?_,hdn,?_,hdb,?_⟩
  · push_cast at small ⊢
    linarith only [small]
  · by_contra! h
    have next : P (d+r*b) := by
      refine ⟨h,hd',a,b,c+r*a,hb,?_,lo,high,Or.inr small⟩
      rw [show b*(c+r*a)-a*(d+r*b) = b*c-a*d by ring,det]
    exact (not_lt_of_ge (hmax _ next)) (lt_add_of_pos_right d step)
  · have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
    have detR : (b:ℝ)*c-a*d=1 := by exact_mod_cast det
    apply (lt_div_iff₀ hdR).mpr
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show (d:ℝ) ≤ b by exact_mod_cast hdb) he.le)
    dsimp only [E]
    linarith only [detR,mul_lt_mul_of_pos_right lo hdR]

end UpperBlock

namespace UpperBlock

/-- A positive first coordinate forces the single interior case.
For y ≥ 2 the error bound already fails using n ≥ b+d.
For y = 1 use x*(r-x) ≥ r-1 on the interior integer points. -/
private theorem nonzero_coordinates {b d r n x y : ℤ}
    (hb : 0 < b) (hd : 0 < d) (hr : 0 < r) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hn : n = x*b+y*d) (hhi : n < d+r*b)
    (bound : 3*n*(r*y-x) < 2*(d+r*b)) : r = 2 ∧ x = 1 ∧ y = 1 := by
  have hxr : x < r := by
    by_contra! h
    linarith only [hn, hhi, mul_le_mul_of_nonneg_right h hb.le,
      mul_le_mul_of_nonneg_right hy hd.le]
  have hy1 : y = 1 := by
    by_contra h
    have hgap : r ≤ r*y-x := by
      linarith only [hxr, mul_le_mul_of_nonneg_left (show 2 ≤ y by omega) hr.le]
    have hbase : b+d ≤ n := by
      linarith only [hn, mul_le_mul_of_nonneg_right hx hb.le,
        mul_le_mul_of_nonneg_right hy hd.le]
    have hprod := mul_le_mul hbase hgap hr.le (show 0 ≤ n by omega)
    linarith only [bound, hprod, hd, mul_pos hr hb,
      mul_le_mul_of_nonneg_right (show 1 ≤ r by omega) hd.le]
  subst y
  have hr2 : r ≤ 2 := by
    by_contra! h
    have hprod : r-1 ≤ x*(r-x) := by
      linarith only [mul_nonneg (show 0 ≤ x-1 by omega) (show 0 ≤ r-x-1 by omega)]
    rw [hn] at bound
    linarith only [bound, hd, mul_le_mul_of_nonneg_right hprod hb.le,
      mul_le_mul_of_nonneg_right (show 1 ≤ r-x by omega) hd.le,
      mul_le_mul_of_nonneg_right (show 3 ≤ r by omega) hb.le]
  omega

/-- Use the two determinant coordinates x = c*n-d*q and y = b*q-a*n. -/
theorem classify {α : ℝ} {a b c d r n q : ℤ}
    (hb : 0 < b) (hd : 0 < d) (hr : 0 < r) (det : b*c-a*d=1)
    (low : (a:ℝ) < α*b) (up : ((c+r*a:ℤ):ℝ) > α*((d+r*b:ℤ):ℝ))
    (hlo : d ≤ n) (hhi : n < d+r*b)
    (pos : 0 < (q:ℝ)-α*n) (tiny : 3*(n:ℝ)*(q-α*n) < 2) :
    (∃ t : ℤ, 0 < t ∧ n=t*d ∧ q=t*c) ∨ (r=2 ∧ n=d+b ∧ q=c+a) := by
  let x := c*n-d*q
  let y := b*q-a*n
  have hn : n = x*b+y*d := by
    dsimp [x, y]
    linarith only [congrArg (fun z : ℤ => n*z) det]
  have hq : q = x*a+y*c := by
    dsimp [x, y]
    linarith only [congrArg (fun z : ℤ => q*z) det]
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hlo' : (d:ℝ) ≤ n := by exact_mod_cast hlo
  have hn' := hd'.trans_le hlo'
  push_cast at up
  have hc : α*d < (c:ℝ) := by linarith only [up, mul_lt_mul_of_pos_left low hr']
  have hx : 0 ≤ x := by
    have h : (-1:ℝ) < x := by
      dsimp [x]
      push_cast
      linarith only [tiny, mul_lt_mul_of_pos_right hc hn',
        mul_le_mul_of_nonneg_right hlo' pos.le]
    have : -1 < x := by exact_mod_cast h
    omega
  have hy : 0 < y := by
    have h : (0:ℝ) < y := by
      dsimp [y]
      push_cast
      linarith only [mul_lt_mul_of_pos_left pos hb', mul_lt_mul_of_pos_right low hn']
    exact_mod_cast h
  by_cases hx0 : x = 0
  · left
    refine ⟨y, hy, ?_, ?_⟩
    · simpa only [hx0, zero_mul, zero_add] using hn
    · simpa only [hx0, zero_mul, zero_add] using hq
  have hgap : (r:ℝ)*y-x < ((q:ℝ)-α*n)*((d:ℝ)+(r:ℝ)*b) := by
    dsimp [x, y]
    push_cast
    linarith only [mul_lt_mul_of_pos_left up hn']
  have bound : 3*(n:ℝ)*((r:ℝ)*y-x) < 2*((d:ℝ)+(r:ℝ)*b) := by
    linarith only [mul_lt_mul_of_pos_left hgap (by positivity : 0 < 3*(n:ℝ)),
      mul_lt_mul_of_pos_right tiny (by positivity : 0 < (d:ℝ)+(r:ℝ)*b)]
  have hi : 3*n*(r*y-x) < 2*(d+r*b) := by exact_mod_cast bound
  obtain ⟨hr2,hx1,hy1⟩ := nonzero_coordinates hb hd hr (by omega : 1 ≤ x)
    (by omega : 1 ≤ y) hn hhi hi
  rw [hx1, hy1, one_mul, one_mul] at hn hq
  exact Or.inr ⟨hr2, hn.trans (add_comm _ _), hq.trans (add_comm _ _)⟩

end UpperBlock

namespace UpperBlock

/-- An upper bound for the product at u excludes all smaller multipliers. -/
private theorem below_cut {P S c d u : ℕ} (hs : 0 < S)
    (hp : Real.pi * S ≤ ((P+1:ℕ):ℝ)) (he : 2*d*S < c*P)
    (cut : u*(u*d+2)*(c*(P+1)-2*d*S) ≤ 2*S)
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ u)
    (hlo : 2 < (z*c*Real.pi-2*(z*d))*(z*d+2)) : False := by
  have he' : 2*d*S ≤ c*(P+1) := he.le.trans (Nat.mul_le_mul_left c (Nat.le_succ P))
  have hcut : ((u*(u*d+2)*(c*(P+1)-2*d*S):ℕ):ℝ) ≤ ((2*S:ℕ):ℝ) :=
    Nat.cast_le.mpr cut
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub he'] at hcut
  push_cast at hp
  have hpos : (0:ℝ) ≤ (c:ℝ)*(P+1)-2*d*S :=
    sub_nonneg.mpr (by exact_mod_cast he')
  have upper : ((c:ℝ)*Real.pi-2*d)*S ≤ c*(P+1)-2*d*S := by
    linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg c)]
  have hmul : z*d+2 ≤ (u:ℝ)*d+2 := by
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg d)]
  have comp : z*(z*d+2) ≤ (u:ℝ)*(u*d+2) :=
    mul_le_mul hu hmul (by positivity) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ z*(z*d+2))
  have h₂ := mul_le_mul_of_nonneg_right comp hpos
  have hs' : (0:ℝ) < S := by exact_mod_cast hs
  linarith only [mul_lt_mul_of_pos_right hlo hs', h₁, h₂, hcut]

/-- A lower bound for the product at u excludes all larger multipliers. -/
private theorem above_cut {P S c d u : ℕ} (hs : 0 < S)
    (hp : (P:ℝ) ≤ Real.pi * S) (hd : 0 < d) (he : 2*d*S < c*P) (hu : 1 ≤ u)
    (cut : 2*S ≤ u*(u*d-1)*(c*P-2*d*S))
    {z : ℝ} (hz : (u:ℝ) ≤ z)
    (hhi : (z*c*Real.pi-2*(z*d))*(z*d-1) < 2) : False := by
  have hud : 1 ≤ u*d := by exact Nat.mul_pos hu hd
  have hcut : ((2*S:ℕ):ℝ) ≤ ((u*(u*d-1)*(c*P-2*d*S):ℕ):ℝ) :=
    Nat.cast_le.mpr cut
  simp only [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub he.le, Nat.cast_sub hud] at hcut
  have hpos : (0:ℝ) ≤ (c:ℝ)*P-2*d*S := sub_nonneg.mpr (by exact_mod_cast he.le)
  have lower : (c:ℝ)*P-2*d*S ≤ (c*Real.pi-2*d)*S := by
    linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg c)]
  have hud' : (0:ℝ) ≤ (u:ℝ)*d-1 := sub_nonneg.mpr (by exact_mod_cast hud)
  have hz' : 0 ≤ z := (Nat.cast_nonneg u).trans hz
  have hmul : (u:ℝ)*d-1 ≤ z*d-1 := by
    linarith only [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg d)]
  have comp : (u:ℝ)*(u*d-1) ≤ z*(z*d-1) := mul_le_mul hz hmul hud' hz'
  have h₁ := mul_le_mul_of_nonneg_right comp hpos
  have h₂ := mul_le_mul_of_nonneg_left lower (mul_nonneg hz' (hud'.trans hmul))
  have hs' : (0:ℝ) < S := by exact_mod_cast hs
  linarith only [hcut, h₁, h₂, mul_lt_mul_of_pos_right hhi hs']

theorem no_multiple {P S c d t : ℕ} (hs : 0 < S)
    (hp : (P:ℝ) ≤ Real.pi * S ∧ Real.pi * S ≤ ((P+1:ℕ):ℝ))
    (hd : 0 < d) (he : 2*d*S < c*P)
    (low : t*(t*d+2)*(c*(P+1)-2*d*S) ≤ 2*S)
    (high : 2*S ≤ (t+1)*((t+1)*d-1)*(c*P-2*d*S))
    {n q y : ℤ} (hy : 0 < y) (en : n = y*(d:ℤ)) (eq : q = y*(c:ℤ))
    (hlo : 2 < ((q:ℝ)*Real.pi-2*n)*(n+2)) (hhi : ((q:ℝ)*Real.pi-2*n)*(n-1) < 2) :
    False := by
  rw [en, eq] at hlo hhi
  push_cast at hlo hhi
  rcases le_or_gt y (t:ℤ) with h | h
  · exact below_cut hs hp.2 he low (z := y) (by exact_mod_cast hy.le) (by exact_mod_cast h) hlo
  · have hnext : ((t+1:ℕ):ℝ) ≤ y := by exact_mod_cast (show (t:ℤ)+1 ≤ y by omega)
    exact above_cut hs hp.1 hd he (by omega : 1 ≤ t+1) high hnext hhi

theorem no_single {P S c d : ℕ} (hs : 0 < S)
    (hp : (P:ℝ) ≤ Real.pi * S ∧ Real.pi * S ≤ ((P+1:ℕ):ℝ))
    (hd : 0 < d) (he : 2*d*S < c*P)
    (cut : (d+2)*(c*(P+1)-2*d*S) ≤ 2*S ∨ 2*S ≤ (d-1)*(c*P-2*d*S))
    (hlo : 2 < ((c:ℝ)*Real.pi-2*d)*(d+2)) (hhi : ((c:ℝ)*Real.pi-2*d)*(d-1) < 2) :
    False := by
  rcases cut with h | h
  · exact below_cut (u := 1) (z := 1) hs hp.2 he (by simpa using h)
      zero_le_one (by simp) (by simpa using hlo)
  · exact above_cut (u := 1) (z := 1) hs hp.1 hd he le_rfl (by simpa using h)
      (by simp) (by simpa using hhi)

end UpperBlock

namespace UpperBlock
open Real

/-- A rational enclosure of π certifies one whole interval of denominators. -/
theorem advance {P S a b c d r t : ℕ} (hs : 0 < S)
    (hp : (P:ℝ) ≤ π * S ∧ π * S ≤ ((P+1:ℕ):ℝ))
    {n q : ℤ} (pos : 0 < (q:ℝ)-2/π*n) (tiny : 3*(n:ℝ)*(q-2/π*n)<2)
    (hlo : 2 < ((q:ℝ)*π-2*n)*(n+2)) (hhi : ((q:ℝ)*π-2*n)*(n-1) < 2)
    (ok : 0 < b ∧ 0 < d ∧ 0 < r ∧ b*c = a*d+1 ∧ a*(P+1) < 2*b*S ∧
      2*(d+r*b)*S < (c+r*a)*P ∧ 2*d*S < c*P ∧
      t*(t*d+2)*(c*(P+1)-2*d*S) ≤ 2*S ∧ 2*S ≤ (t+1)*((t+1)*d-1)*(c*P-2*d*S) ∧
      (r = 2 → (2*(d+b)*S < (c+a)*P ∧
        ((d+b+2)*((c+a)*(P+1)-2*(d+b)*S) ≤ 2*S ∨
         2*S ≤ (d+b-1)*((c+a)*P-2*(d+b)*S)))))
    (start : (d:ℤ) ≤ n) : ((d+r*b:ℕ):ℤ) ≤ n := by
  obtain ⟨hb,hd,hr,det,left,right,he,low,high,mid⟩ := ok
  have sp : (0:ℝ) < S := by exact_mod_cast hs
  have L : ((a:ℤ):ℝ) < 2/π*((b:ℤ):ℝ) := by
    have H : (a:ℝ)*((P+1:ℕ):ℝ) < 2*b*S := by exact_mod_cast left
    push_cast
    rw [div_mul_eq_mul_div,lt_div_iff₀ pi_pos]
    apply lt_of_mul_lt_mul_right _ sp.le
    linarith only [H,mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (α:=ℝ) a)]
  have U : (((c:ℤ)+r*a:ℤ):ℝ) > 2/π*(((d:ℤ)+r*b:ℤ):ℝ) := by
    have H : (2:ℝ)*(d+r*(b:ℝ))*S < (c+r*(a:ℝ))*P := by exact_mod_cast right
    push_cast
    rw [gt_iff_lt,div_mul_eq_mul_div,div_lt_iff₀ pi_pos]
    apply lt_of_mul_lt_mul_right _ sp.le
    linarith only [H,mul_le_mul_of_nonneg_left hp.1 (by positivity : 0 ≤ (c:ℝ)+r*a)]
  have determinant : (b:ℤ)*c-a*d=1 := sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact_mod_cast det)
  by_contra! h
  push_cast at h
  rcases classify (by exact_mod_cast hb) (by exact_mod_cast hd) (by exact_mod_cast hr)
    determinant L U start h pos tiny with ⟨y,hy,en,eq⟩ | ⟨hr2,en,eq⟩
  · exact no_multiple hs hp hd he low high hy en eq hlo hhi
  · obtain ⟨he',cut⟩ := mid (by exact_mod_cast hr2)
    rw [en,eq] at hlo hhi
    exact no_single hs hp (by omega) he' cut (by simpa using hlo) (by simpa using hhi)

private theorem propagate (n : ℤ)
    (step : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) × Bool)
    (scan : ℕ → (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) × Bool)
    (zero : ∀ w, scan 0 w = step w)
    (next : ∀ k w, scan (k+1) w =
        let l := scan k w
        let r := scan k l.1
        (r.1,l.2 && r.2))
    (valid : ∀ w, (step w).2 = true → (w.2.2.2:ℤ) ≤ n → ((step w).1.2.2.2:ℤ) ≤ n)
    (k : ℕ) (w : ℕ × ℕ × ℕ × ℕ) (ok : (scan k w).2 = true) (hle : (w.2.2.2:ℤ) ≤ n) :
    ((scan k w).1.2.2.2:ℤ) ≤ n := by
  induction k generalizing w with
  | zero => rw [zero] at ok ⊢; exact valid w ok hle
  | succ k ih =>
    rw [next] at ok ⊢
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
    exact ih _ h₂ (ih w h₁ hle)

open CollisionBound

/- Every checked block sends a hypothetical witness beyond its upper edge.
Binary composition covers 8192 consecutive blocks. -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32000 in
theorem finite_exclusion {n q : ℤ} (hn : 10000000000 < n)
    (pos : 0 < (q:ℝ)-2/π*n) (tiny : 3*(n:ℝ)*(q-2/π*n)<2)
    (hlo : 2 < ((q:ℝ)*π-2*n)*(n+2)) (hhi : ((q:ℝ)*π-2*n)*(n-1) < 2) :
    10^8456 < n := by
  let tree (q h d : ℕ) : ℕ × ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun u => (q^2*(u+2)-u, u*(u+2)))
      (fun i f u =>
        let l := f u
        let r := f (u+4*2^i)
        (l.1*r.2*q^(4*2^i)+r.1*l.2,l.2*r.2)) h d
  let M : ℕ := 10^(17000+10)
  let x := tree 5 13 1
  let y := tree 239 11 1
  let A := M*(5*x.1)/(x.2*5^(4*2^13))
  let B := M*(239*y.1)/(y.2*239^(4*2^11))
  let P := (16*A-4*B)/10^10
  let S : ℕ := 10^17000
  let step (w : ℕ × ℕ × ℕ × ℕ) :=
    let a := w.1
    let b := w.2.1
    let c := w.2.2.1
    let d := w.2.2.2
    let e := c*P-2*d*S
    let f := 2*b*S-a*P
    let r := e/f
    let s := f/(e%f)
    let t := Nat.sqrt (2*S/(d*e))
    let C := c+r*a
    let D := d+r*b
    let ok := decide (
      0 < b ∧ 0 < d ∧ 0 < r ∧ b*c = a*d+1 ∧ a*(P+1) < 2*b*S ∧
      2*D*S < C*P ∧ 2*d*S < c*P ∧
      t*(t*d+2)*(c*(P+1)-2*d*S) ≤ 2*S ∧ 2*S ≤ (t+1)*((t+1)*d-1)*e ∧
      (r = 2 → (2*(d+b)*S < (c+a)*P ∧
        ((d+b+2)*((c+a)*(P+1)-2*(d+b)*S) ≤ 2*S ∨
         2*S ≤ (d+b-1)*((c+a)*P-2*(d+b)*S)))))
    ((a+s*C,b+s*D,C,D),ok)
  let scan (k : ℕ) :=
    Nat.rec (motive := fun _ => (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) × Bool)
      step (fun _ f w =>
        let l := f w
        let r := f l.1
        (r.1,l.2 && r.2)) k
  let start : ℕ × ℕ × ℕ × ℕ := (11439654911,17969367914,1963319607,3083975227)
  have checked :
      M ≤ 5^(4*2^13) ∧ M ≤ 239^(4*2^11) ∧
      10^10*P + 4*(B+2) ≤ 16*A ∧ 16*(A+2) ≤ 10^10*(P+1) + 4*B ∧
      (scan 13 start).2 = true ∧ 10^8456 < (scan 13 start).1.2.2.2 := by
    clear * -
    decide +kernel +revert
  obtain ⟨sizeA,sizeB,low,high,passed,large⟩ := checked
  have bound := atan_cell tree (by intros; rfl) (by intros; rfl)
  have f := bound 5 13 M A (by decide) sizeA rfl
  have g := bound 239 11 M B (by decide) sizeB rfl
  have hp : (P:ℝ) ≤ π * S ∧ π * S ≤ ((P+1:ℕ):ℝ) := by
    simpa only [S, Nat.cast_pow, Nat.cast_ofNat] using machin 17000 M A B P rfl f g low high
  have hs : 0 < S := by unfold S; positivity
  have valid : ∀ w, (step w).2 = true → (w.2.2.2:ℤ) ≤ n → ((step w).1.2.2.2:ℤ) ≤ n := by
    rintro ⟨a,b,c,d⟩ check hle
    let e := c*P-2*d*S
    let r := e/(2*b*S-a*P)
    let t := Nat.sqrt (2*S/(d*e))
    exact advance (a:=a) (b:=b) (c:=c) (d:=d) (r:=r) (t:=t) hs hp pos tiny hlo hhi
      (of_decide_eq_true check) hle
  have result := propagate n step scan (by intros; rfl) (by intros; rfl)
    valid 13 start passed (by change 3083975227 ≤ n; omega)
  exact lt_of_lt_of_le (by exact_mod_cast large) result

end UpperBlock

open Real

theorem near {n : ℕ} (hn : 10000000000 < n)
    {j : ℤ} (lo : arctan (1/((n:ℝ)+1)) < (2*(j:ℝ)+1)*π/2-n)
    (hi : (2*(j:ℝ)+1)*π/2-n < arctan (1/((n:ℝ)-1))) :
    10^8456 < (n:ℤ) ∧
    0 < ((2*j+1:ℤ):ℝ)-2/π*((n:ℤ):ℝ) ∧
    3*((n:ℤ):ℝ)*(((2*j+1:ℤ):ℝ)-2/π*((n:ℤ):ℝ)) < 2 ∧
    2 < (((2*j+1:ℤ):ℝ)*π-2*((n:ℤ):ℝ))*(((n:ℤ):ℝ)+2) ∧
    (((2*j+1:ℤ):ℝ)*π-2*((n:ℤ):ℝ))*(((n:ℤ):ℝ)-1) < 2 := by
  have H := UpperBlock.window (n:=(n:ℤ)) (q:=2*j+1)
    (by omega) (by simpa using lo) (by simpa using hi)
  exact ⟨UpperBlock.finite_exclusion (by exact_mod_cast hn) H.1 H.2.1 H.2.2.1 H.2.2.2,H⟩


namespace UpperBlock
open Real

/-- After fixing the ratio c/d, the two inequalities determine the
multiplier uniquely by rounding one positive real square root. -/
theorem nearest {c d t : ℤ} (hd : 0 < d) (ht : 0 < t) (hn : 100 ≤ t*d)
    (hlo : 2 < (((t*c:ℤ):ℝ)*π-2*((t*d:ℤ):ℝ))*(((t*d:ℤ):ℝ)+2))
    (hhi : (((t*c:ℤ):ℝ)*π-2*((t*d:ℤ):ℝ))*(((t*d:ℤ):ℝ)-1) < 2) :
    t = ⌊Real.sqrt (2/((d:ℝ)*(c*π-2*d)))+1/2⌋ := by
  let e := (c:ℝ)*π-2*d
  have td : (100:ℝ) ≤ (t:ℝ)*d := by exact_mod_cast hn
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have t1 : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have he : ((t*c:ℤ):ℝ)*π-2*((t*d:ℤ):ℝ) = (t:ℝ)*e := by
    dsimp [e]
    push_cast
    ring
  rw [he, Int.cast_mul] at hlo hhi
  have ep : 0 < e := by
    by_contra! h
    have hu := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos tp.le h)
      (show 0 ≤ (t:ℝ)*d+2 by positivity)
    linarith only [hu,hlo]
  have es : e < 1 := by
    by_contra! h
    have hp : 1 ≤ (t:ℝ)*e := one_le_mul_of_one_le_of_one_le t1 h
    have hu := mul_le_mul_of_nonneg_right hp (show 0 ≤ (t:ℝ)*d-1 by linarith only [td])
    linarith only [hu,hhi,td]
  have d2 : 2 ≤ (d:ℝ) := by
    suffices 2 ≤ d by exact_mod_cast this
    by_contra! h
    have de : (d:ℝ) = 1 := by exact_mod_cast (show d = 1 by omega)
    dsimp [e] at ep es
    by_cases hc : 0 < c
    · have h1 : 1 ≤ (c:ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
      linarith only [de,es,pi_gt_three,mul_le_mul_of_nonneg_right h1 pi_pos.le]
    · have h0 : (c:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hc
      linarith only [de,ep,mul_nonpos_of_nonpos_of_nonneg h0 pi_pos.le]
  have lo : (t:ℝ)-1/2 < Real.sqrt (2/((d:ℝ)*e)) := by
    apply Real.lt_sqrt_of_sq_lt
    apply (lt_div_iff₀ (mul_pos dp ep)).mpr
    have h : ((t:ℝ)-1/2)^2*d ≤ (t:ℝ)*(t*d-1) := by
      linarith only [t1,mul_nonneg (show 0 ≤ (t:ℝ)-1/4 by linarith only [t1]) (sub_nonneg.mpr d2)]
    linarith only [mul_le_mul_of_nonneg_right h ep.le,hhi]
  have hi : Real.sqrt (2/((d:ℝ)*e)) < (t:ℝ)+1/2 := by
    apply (Real.sqrt_lt' (by positivity)).mpr
    apply (div_lt_iff₀ (mul_pos dp ep)).mpr
    have h : (t:ℝ)*(t*d+2) ≤ ((t:ℝ)+1/2)^2*d := by
      linarith only [dp,mul_nonneg tp.le (sub_nonneg.mpr d2)]
    linarith only [mul_le_mul_of_nonneg_right h ep.le,hlo]
  symm
  apply Int.floor_eq_iff.mpr
  change (t:ℝ) ≤ Real.sqrt (2/((d:ℝ)*e)) + 1/2 ∧ Real.sqrt (2/((d:ℝ)*e)) + 1/2 < (t:ℝ)+1
  constructor <;> linarith only [lo,hi]

end UpperBlock

/- A possible exception above the verified range is represented using
a/b < 2/π < c/d, bc−ad = 1. In the first case only one multiple
of c/d can work. Its scale is determined here by rounding. -/
def H1 : Prop :=
  ∀ a b c d : ℤ, 0 < d → d ≤ b → b*c-a*d=1 → (a:ℝ) < 2/π*b →
    ((c+a:ℤ):ℝ) > 2/π*((d+b:ℤ):ℝ) →
    let t := ⌊Real.sqrt (2/((d:ℝ)*(c*π-2*d)))+1/2⌋
    let n := t*d
    let q := t*c
    0 < t → 10^8456 < n → 0 < q → Odd q →
      ¬ (arctan (1/((n:ℝ)+1)) < (q:ℝ)*π/2-n ∧
        (q:ℝ)*π/2-n < arctan (1/((n:ℝ)-1)))

/- The second case is just the mediant, without any scaling, and only
when adding the lower vector twice is possible but three times is not. -/
def H2 : Prop :=
  ∀ a b c d : ℤ, 0 < d → d ≤ b → b*c-a*d=1 → (a:ℝ) < 2/π*b →
    ((c+2*a:ℤ):ℝ) > 2/π*((d+2*b:ℤ):ℝ) →
    ((c+3*a:ℤ):ℝ) < 2/π*((d+3*b:ℤ):ℝ) →
    let n := d+b
    let q := c+a
    10^8456 < n → 0 < q → Odd q →
      ¬ (arctan (1/((n:ℝ)+1)) < (q:ℝ)*π/2-n ∧
        (q:ℝ)*π/2-n < arctan (1/((n:ℝ)-1)))

theorem sufficient (principal : H1) (middle : H2) :
    ∀ n : ℕ, 10000000000 < n → ∀ j : ℤ, 0 ≤ j →
      ¬ (arctan (1/((n:ℝ)+1)) < (2*(j:ℝ)+1)*π/2-n ∧
        (2*(j:ℝ)+1)*π/2-n < arctan (1/((n:ℝ)-1))) := by
  rintro n hn j hj ⟨lo,hi⟩
  obtain ⟨cap,pos,tiny,hlo,hhi⟩ := near hn lo hi
  obtain ⟨ha,ha1,irr⟩ := UpperBlock.alpha_props
  obtain ⟨a,b,c,d,r,hb,hd,hr,det,left,right,stop,start,finish,order,_⟩ :=
    UpperBlock.bracket ha ha1 irr n (by omega)
  have above : ((c+a:ℤ):ℝ) > 2/π*((d+b:ℤ):ℝ) := by
    have rr : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    push_cast at right ⊢
    linarith only [right, mul_nonneg (sub_nonneg.mpr rr) (sub_nonneg.mpr left.le)]
  have odd : Odd (2*j+1) := ⟨j,rfl⟩
  have jp : 0 < 2*j+1 := by omega
  rcases UpperBlock.classify hb hd hr det left right start finish pos tiny with
    ⟨y,hy,en,eq⟩ | ⟨hr2,en,eq⟩
  · rw [en,eq] at hlo hhi
    have round := UpperBlock.nearest hd hy (by omega) hlo hhi
    have test := principal a b c d hd order det left above
    dsimp only at test
    rw [← round,← en,← eq] at test
    apply test hy cap jp odd
    simpa using And.intro lo hi
  · subst r
    have test := middle a b c d hd order det left right (by simpa using stop)
    dsimp only at test
    rw [← en,← eq] at test
    apply test cap jp odd
    simpa using And.intro lo hi

theorem above_small {K : ℕ} (size : 10 ≤ K) {n : ℤ} (h : 10^K < n) :
    10000000000 < n := by
  have powbound : (10:ℤ)^10 ≤ 10^K := pow_le_pow_right₀ (by decide) size
  have base : (10000000000:ℤ) = 10^(10:ℕ) := by norm_num
  rw [base]
  exact powbound.trans_lt h

theorem necessary
    (valid : ∀ n : ℕ, 10000000000 < n → ∀ j : ℤ, 0 ≤ j →
      ¬ (arctan (1/((n:ℝ)+1)) < (2*(j:ℝ)+1)*π/2-n ∧
        (2*(j:ℝ)+1)*π/2-n < arctan (1/((n:ℝ)-1)))) : H1 ∧ H2 := by
  have test (n q : ℤ) (cap : 10^8456 < n) (pos : 0 < q) (odd : Odd q) :
      ¬ (arctan (1/((n:ℝ)+1)) < (q:ℝ)*π/2-n ∧
        (q:ℝ)*π/2-n < arctan (1/((n:ℝ)-1))) := by
    obtain ⟨j,rfl⟩ := odd
    have hn := above_small (K:=8456) (by decide) cap
    have h := valid n.toNat (by omega) j (by omega)
    have cast : (n.toNat:ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ n)
    simpa [cast] using h
  exact ⟨fun _ _ _ _ _ _ _ _ _ _ => test _ _,fun _ _ _ _ _ _ _ _ _ _ => test _ _⟩

theorem main : H1 → H2 → OMA.R_oeis_a258022_R1.H2 := by
  exact sufficient

end OMA.R_oeis_a258022_R1_H2_R1

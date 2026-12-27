import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- p = (2m)^4 + 1 is 1 mod 16, so 2 is a square mod p: with x = 2m, x^4 = -1 and
-- (x - x^3)^2 = 2. By Fermat 2^((p-1)/2) = (x - x^3)^(p-1) = 1 mod p, so p cannot
-- divide 2^((p-1)/2) + 1 (that would force p to divide 2).

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2

theorem not_dvd (m : ℕ) (hm : Odd m) (hp : ((2 * m) ^ 4 + 1).Prime) :
    ¬ ((2 * m) ^ 4 + 1) ∣ 2 ^ (8 * m ^ 4) + 1 := by
  intro hpd
  haveI : Fact ((2 * m) ^ 4 + 1).Prime := ⟨hp⟩
  have hm1 : 1 ≤ m := hm.pos
  have hbig : 2 < (2 * m) ^ 4 + 1 := by
    have : 2 ≤ 2 * m := by omega
    have : 2 ^ 4 ≤ (2 * m) ^ 4 := Nat.pow_le_pow_left this 4
    omega
  have htwo : (2 : ZMod ((2 * m) ^ 4 + 1)) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod ((2 * m) ^ 4 + 1)) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'
    omega
  have hself : (((2 * m) ^ 4 + 1 : ℕ) : ZMod ((2 * m) ^ 4 + 1)) = 0 := ZMod.natCast_self _
  have hx : ((m : ZMod ((2 * m) ^ 4 + 1)) * 2) ^ 4 = -1 := by
    push_cast at hself
    linear_combination hself
  have hs : ((m : ZMod ((2 * m) ^ 4 + 1)) * 2 - ((m : ZMod ((2 * m) ^ 4 + 1)) * 2) ^ 3) ^ 2
      = 2 := by
    linear_combination (((m : ZMod ((2 * m) ^ 4 + 1)) * 2) ^ 2 - 2) * hx
  have hs0 : ((m : ZMod ((2 * m) ^ 4 + 1)) * 2 - ((m : ZMod ((2 * m) ^ 4 + 1)) * 2) ^ 3) ≠ 0 := by
    intro h0
    rw [h0] at hs
    exact htwo (by rw [← hs]; ring)
  have hferm := ZMod.pow_card_sub_one_eq_one hs0
  have hcard : (2 * m) ^ 4 + 1 - 1 = 2 * (8 * m ^ 4) := by ring_nf; omega
  rw [hcard, pow_mul, hs] at hferm
  have hz : ((2 ^ (8 * m ^ 4) + 1 : ℕ) : ZMod ((2 * m) ^ 4 + 1)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hpd
  push_cast at hz
  rw [hferm] at hz
  exact htwo (by linear_combination hz)

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro m hm _ hp hdvd
  exact OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2.not_dvd
    m hm hp ((dvd_pow_self _ two_ne_zero).trans hdvd)

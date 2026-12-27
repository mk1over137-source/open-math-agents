import OMAReductions.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H2_R1

-- Credit: @mjkang-estrella
-- Erdős 288, https://www.erdosproblems.com/288 and Formal Conjectures
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/ErdosProblems/288.lean
-- Long interval case of @justinehler's reduction in @MBimrose's branch
-- https://lefttosolve.com/p/Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H2.R1.H2
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos288.erdos_288.R3.H2.R4.H2.R1.H3.R1.H2.R1.lean
-- We use the binomial constraint of that reduction, but only integer
-- bounds are needed. For the classical upper bound lcm(1,...,m) ≤ 4^m
-- see also Nair and the exposition by Chan and Norrish, theorem 3:
-- https://trustworthy.systems/publications/full_text/Chan_Norrish_19.pdf
-- We prove the bound here by Kummer carries. For the lower bound use
-- disjoint groups of sixty positions, choosing ten from each. Each
-- group contributes at least 2^36. The remaining positions suffice
-- because 5d < 6c implies 6(d-c) < d. This also works above 10^7.

namespace LongInterval

open Nat Finset

-- A prime power above the midpoint generates a carry in base p.
private lemma half_dvd (m k : ℕ) (hm : 2 ≤ m) (hk : k = (m+1)/2) :
    lcmUpto m ∣ lcmUpto k * m.choose k := by
  have hkm : k ≤ m := by omega
  rw [← factorization_prime_le_iff_dvd (lcmUpto_ne_zero m)
    (mul_ne_zero (lcmUpto_ne_zero k) (choose_ne_zero hkm))]
  intro p hp
  rw [factorization_lcmUpto m hp, Nat.factorization_mul (lcmUpto_ne_zero k) (choose_ne_zero hkm),
    Finsupp.add_apply, factorization_lcmUpto k hp]
  by_cases hl : p.log m ≤ p.log k
  · omega
  have hlo : k < p ^ p.log m := lt_of_not_ge fun h => hl (le_log_of_pow_le hp.one_lt h)
  have hup := Nat.pow_log_le_self p (x:=m) (by omega)
  have hs : p.log m - 1 ≤ p.log k := by
    apply le_log_of_pow_le hp.one_lt
    have ht : p ^ (p.log m - 1) * 2 ≤ m := calc
      _ ≤ p ^ (p.log m - 1) * p := Nat.mul_le_mul_left _ hp.two_le
      _ = p ^ p.log m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ ≤ m := hup
    omega
  have hc : 0 < (m.choose k).factorization p := by
    rw [factorization_choose hp hkm (Nat.lt_succ_self _)]
    refine Finset.card_pos.mpr ⟨p.log m, Finset.mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
    rw [Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt (show m-k < p ^ p.log m by omega)]
    omega
  omega

private lemma cap (m : ℕ) : lcmUpto m ≤ 2^(2*m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 2
    · interval_cases m <;> norm_num [lcmUpto]
    let k := (m+1)/2
    have hk : k < m := by dsimp [k]; omega
    have h₁ := Nat.le_of_dvd (Nat.mul_pos (lcmUpto_pos k) (choose_pos hk.le))
      (half_dvd m k (by omega) rfl)
    have h₂ : m.choose k ≤ 2^(m-1) := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using choose_succ_le_two_pow (m-1) k
    refine h₁.trans ((Nat.mul_le_mul (ih k hk) h₂).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)

-- Take one term of Vandermonde's sum.
private lemma block (a b i j : ℕ) :
    a.choose i * b.choose j ≤ (a+b).choose (i+j) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f:=fun t : ℕ × ℕ => a.choose t.1 * b.choose t.2)
    (fun _ _ => Nat.zero_le _) (show (i,j) ∈ antidiagonal (i+j) from mem_antidiagonal.mpr rfl)

private lemma many (t : ℕ) : 2^(36*t) ≤ (60*t).choose (10*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, pow_add]
    exact (Nat.mul_le_mul ih (show 2^36 ≤ Nat.choose 60 10 by decide +kernel)).trans
      (block _ _ _ _)

private lemma lower (d w : ℕ) (hd : 6*w < d) :
    2^(36*(w/10)) ≤ d.choose (w+1) := by
  let t := w/10
  have ht : 10*t ≤ w := by dsimp [t]; omega
  have h : 1 ≤ (d-60*t).choose (w+1-10*t) := choose_pos (by omega)
  have u := (Nat.mul_le_mul (many t) h).trans (block _ _ _ _)
  rwa [mul_one, Nat.add_sub_of_le (show 60*t ≤ d by omega),
    Nat.add_sub_of_le (show 10*t ≤ w+1 by omega)] at u

end LongInterval

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1_H2_R1.H2 := by
  intro b c d hb _ _ hcd hratio hw _ hbound _ _ _
  have h : 2^(36*((d-c)/10)) ≤ 2^(2*b) := calc
    _ ≤ d.choose (d-c+1) := LongInterval.lower d (d-c) (by omega)
    _ ≤ (d-c+1) * d.choose (d-c+1) := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ Nat.lcmUpto b := hbound
    _ ≤ _ := LongInterval.cap b
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

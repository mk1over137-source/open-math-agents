import OMAReductions.R_mo_67907_R1

-- Credit: @mk1over137-source
-- Step mo-67907.R1.H3. The odd progression gives the stronger bound p + 1 ≤ 2 J.
-- Thanks to the contributors of board note #1232779 for the gcd weights
-- and the Möbius argument for boundedness.

open OMA.S_mo_67907 OMA.R_mo_67907_R1

namespace OddSieve

open ArithmeticFunction in
open scoped ArithmeticFunction.Moebius in
private theorem feasible_bdd {m : ℕ} (hm : 0 < m) : BddAbove {I : ℝ | Feasible m I} := by
  -- Möbius inversion of the divisor sum of the totient.
  have hφ := (sum_eq_iff_sum_mul_moebius_eq
      (f := fun d => (d.totient : ℝ)) (g := fun d => (d : ℝ))).mp
        (fun n _ => by exact_mod_cast Nat.sum_totient n) m hm
  rw [Nat.sum_divisorsAntidiagonal (fun d q => (μ d : ℝ) * (q : ℝ))] at hφ
  refine ⟨(m.divisors.card : ℝ) / ((m.totient : ℝ) / m), ?_⟩
  rintro I ⟨a, _, ha, hrow⟩
  have hpos : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  apply (le_div_iff₀ (by positivity : 0 < (m.totient : ℝ) / m)).mpr
  have hI : ∑ d ∈ m.divisors, (μ d : ℝ) * (I / d) = I * (m.totient / (m : ℝ)) := by
    rw [← hφ, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div (Nat.mem_divisors.mp hd).1 hd']
    field_simp
  -- The column indexed by D has Möbius sum zero unless D = 1.
  have hcancel : ∑ d ∈ m.divisors, (μ d : ℝ) *
      (∑ D ∈ m.divisors.filter (d ∣ ·), a D) = 0 := by
    simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun D hD => ?_
    have hfilter : m.divisors.filter (· ∣ D) = D.divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, (Nat.pos_of_mem_divisors hD).ne'⟩,
        fun h => ⟨⟨h.1.trans (Nat.mem_divisors.mp hD).1, hm.ne'⟩, h.1⟩⟩
    rw [← Finset.sum_filter, hfilter, ← Finset.sum_mul, ← Int.cast_sum,
      ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
    by_cases h : D = 1
    · simp [h, ha]
    · simp [h]
  rw [← hI, ← sub_zero (∑ d ∈ m.divisors, (μ d : ℝ) * (I / d)), ← hcancel,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := by
      refine Finset.sum_le_sum fun d hd => ?_
      rw [← mul_sub]
      obtain ⟨hl, hu⟩ := hrow d hd
      rcases moebius_eq_or d with h | h | h
      · simp [h]
      · simpa [h] using hu
      · rw [h, Int.cast_neg, Int.cast_one, neg_one_mul]
        exact neg_le.mp hl
    _ = _ := by simp

private theorem odd_row {p d : ℕ} (hd : 0 < d) (ho : Odd d) (hp : Odd p) (hp3 : 3 ≤ p) :
    |((p : ℝ) + 1) / 2 / d -
      (((Finset.Icc 3 p).filter (fun x => Odd x ∧ d ∣ x)).card : ℝ)| ≤ 1 := by
  let b : ℕ := if d = 1 then 1 else 0
  let n := (p / d + 1) / 2 - b
  have bound (t : ℕ) : d * (2 * t + 1) ≤ p ↔ t < (p / d + 1) / 2 := by
    rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le hd]
    omega
  have start (t : ℕ) : 3 ≤ d * (2 * t + 1) ↔ b ≤ t := by
    unfold b
    split
    · subst d
      rw [one_mul]
      omega
    · have := Nat.odd_iff.mp ho
      have := Nat.le_mul_of_pos_right d (show 0 < 2 * t + 1 by omega)
      omega
  have hc : ((Finset.Icc 3 p).filter (fun x => Odd x ∧ d ∣ x)).card = n := by
    unfold n
    rw [← Nat.card_Ico]
    symm
    refine Finset.card_bij (fun t _ => d * (2 * t + 1)) ?_ ?_ ?_
    · intro t ht
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(start t).mpr h₁, (bound t).mpr h₂⟩,
        ho.mul ⟨t,rfl⟩, dvd_mul_right _ _⟩
    · intro s _ t _ h
      have := (Nat.mul_right_inj hd.ne').mp h
      omega
    · intro x hx
      obtain ⟨hi,hodd,k,rfl⟩ := Finset.mem_filter.mp hx
      obtain ⟨t,rfl⟩ := (Nat.odd_mul.mp hodd).2
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
      exact ⟨t, Finset.mem_Ico.mpr ⟨(start t).mp h₁,(bound t).mp h₂⟩, rfl⟩
  have upper : 2 * n * d ≤ p + 1 + 2 * d := by
    have h : 2 * n ≤ p / d + 1 := by
      have hq : 0 ≤ p / d := Nat.zero_le _
      unfold n
      omega
    have H := Nat.mul_le_mul_right d h
    rw [Nat.add_mul, Nat.one_mul] at H
    have := Nat.div_mul_le_self p d
    omega
  have lower : p + 1 ≤ 2 * n * d + 2 * d := by
    by_cases he : d = 1
    · subst d
      have := Nat.odd_iff.mp hp
      simp only [n,b,if_true,Nat.div_one,Nat.mul_one]
      omega
    · have h : p / d ≤ 2 * n := by simp only [n,b,if_neg he]; omega
      have H := Nat.mul_le_mul_right d h
      have := Nat.lt_div_mul_add (a := p) hd
      omega
  have U : 2 * (n : ℝ) * d ≤ p + 1 + 2 * (d : ℝ) := by exact_mod_cast upper
  have L : (p : ℝ) + 1 ≤ 2 * (n : ℝ) * d + 2 * (d : ℝ) := by exact_mod_cast lower
  have hrd : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [hc, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hrd, div_le_iff₀ hrd]
  constructor <;> linarith only [U,L]

/-- Group 3, 5, …, p by gcd with the product of odd primes up to p.
The omitted 1 costs exactly one unit only in the first divisor row. -/
theorem odd_threshold (k : ℕ) (hk : 0 < k) :
    (Nat.nth Nat.Prime k : ℝ) + 1 ≤
      2 * jlin (∏ i ∈ Finset.range k, Nat.nth Nat.Prime (i + 1)) := by
  let p := Nat.nth Nat.Prime k
  let m := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime (i + 1)
  have hm : 0 < m := tail_pos k
  have hs := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp : 2 < p := by simpa only [Nat.nth_prime_zero_eq_two, p] using hs hk
  have hodd : Odd p := (Nat.prime_nth_prime k).odd_of_ne_two hp.ne'
  let S := (Finset.Icc 3 p).filter Odd
  let a := fun D => ∑ x ∈ S, if Nat.gcd x m = D then (1 : ℝ) else 0
  have h1 (x : ℕ) (hx : x ∈ S) : Nat.gcd x m ≠ 1 := by
    obtain ⟨h, ho⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, hxp⟩ := Finset.mem_Icc.mp h
    have hq := Nat.minFac_prime (show x ≠ 1 by omega)
    have he := Nat.nth_count hq
    have hi := hs.le_iff_le.mp (he.trans_le ((Nat.minFac_le (by omega)).trans hxp))
    have hz : Nat.count Nat.Prime x.minFac ≠ 0 := by
      intro h0
      rw [h0, Nat.nth_prime_zero_eq_two] at he
      have htwo := ho.of_dvd_nat (Nat.minFac_dvd x)
      rw [← he] at htwo
      exact (by decide : ¬ Odd (2 : ℕ)) htwo
    have hdiv : x.minFac ∣ m := by
      have hmem : Nat.count Nat.Prime x.minFac - 1 ∈ Finset.range k :=
        Finset.mem_range.mpr (by omega)
      have ht := Finset.dvd_prod_of_mem (fun i => Nat.nth Nat.Prime (i + 1)) hmem
      rwa [Nat.sub_add_cancel (by omega), he] at ht
    exact fun h0 => hq.not_dvd_one (h0 ▸ Nat.dvd_gcd (Nat.minFac_dvd x) hdiv)
  have hfeas : Feasible m (((p : ℝ) + 1) / 2) := by
    refine ⟨a, fun _ => Finset.sum_nonneg fun _ _ => by split <;> simp, ?_, ?_⟩
    · exact Finset.sum_eq_zero fun x hx => if_neg (h1 x hx)
    intro d hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hmass : ∑ D ∈ m.divisors.filter (d ∣ ·), a D =
        (((Finset.Icc 3 p).filter (fun x => Odd x ∧ d ∣ x)).card : ℝ) := by
      unfold a
      rw [Finset.sum_comm, ← Finset.filter_filter, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Finset.sum_ite_eq, Finset.mem_filter, Nat.mem_divisors, Nat.gcd_dvd_right,
        Nat.dvd_gcd_iff, hdvd, and_true, true_and]
      exact if_congr (and_iff_right hm.ne') rfl rfl
    rw [hmass]
    exact abs_le.mp (odd_row (Nat.pos_of_mem_divisors hd) ((odd_tail k).of_dvd_nat hdvd) hodd hp)
  have hl : ((p : ℝ) + 1) / 2 ≤ jlin m := le_csSup (feasible_bdd hm) hfeas
  rw [mul_comm]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hl

end OddSieve

theorem OMA.solution : OMA.R_mo_67907_R1.H3 := by
  intro n hn
  exact le_trans (le_add_of_nonneg_right zero_le_one) (OddSieve.odd_threshold (n - 1) (by omega))

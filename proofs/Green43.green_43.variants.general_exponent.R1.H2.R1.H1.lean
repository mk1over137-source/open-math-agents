import OMAReductions.R_Green43_green_43_variants_general_exponent_R1_H2_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Proof of `Green43.green_43.variants.general_exponent.R1.H2.R1.H1`

For `α ≤ 0`, choose `β = 1 / 4`. We prove `Green43.SievedLowerBoundExp (1 / 4)` via:
1. A quantitative Chebyshev/Bertrand lower bound on the number of primes in `(m, 2m]`,
   derived from `Nat.centralBinom m` and Mathlib's `primorial_le_four_pow`.
2. A Cauchy–Schwarz second-moment lower bound on `sievedCard N a (N^{1/4}) (2 * N^{1/4})`
   using the primes `p ∈ (⌊N^{1/4}⌋, 2 * ⌊N^{1/4}⌋]`.
-/

namespace OMA.P_Green43_green_43_variants_general_exponent_R1_H2_R1_H1

open Finset Filter Real

private lemma four_pow_le_centralBinom (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m := by
  have h1 : 4 ^ m = (1 + 1) ^ (2 * m) := by
    rw [show (1 + 1 : ℕ) = 2 by rfl, pow_mul]
    norm_num
  rw [h1, add_pow]
  calc ∑ k ∈ Finset.range (2 * m + 1), 1 ^ k * 1 ^ (2 * m - k) * Nat.choose (2 * m) k
      = ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k := by simp
    _ ≤ ∑ _k ∈ Finset.range (2 * m + 1), Nat.centralBinom m := by
        refine Finset.sum_le_sum fun k _ => ?_
        simpa [Nat.centralBinom] using Nat.choose_le_middle k (2 * m)
    _ = (2 * m + 1) * Nat.centralBinom m := by simp

private lemma centralBinom_le_small_mul_large (m : ℕ) (hm : 2 < m) :
    Nat.centralBinom m ≤
      (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) *
        (2 * m) ^ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card := by
  have hm_pos : 0 < m := by omega
  have h2m_pos : 1 ≤ 2 * m := by omega
  let f : ℕ → ℕ := fun p => p ^ (Nat.centralBinom m).factorization p
  let A := Finset.range (2 * m / 3 + 1)
  let B := Finset.Ioc m (2 * m)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_range] at hxA
    rw [Finset.mem_Ioc] at hxB
    omega
  have hsub_union : A ∪ B ⊆ Finset.range (2 * m + 1) := by
    intro x hx
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hx with hA | hB
    · rw [Finset.mem_range] at hA; omega
    · rw [Finset.mem_Ioc] at hB; omega
  have hfactor : Nat.centralBinom m = (∏ p ∈ A, f p) * (∏ p ∈ B, f p) := by
    rw [← Finset.prod_union hdisj]
    refine (Eq.trans ?_ m.prod_pow_factorization_centralBinom).symm
    refine Finset.prod_subset hsub_union fun x hx hxnot => ?_
    rw [Finset.mem_range] at hx
    simp only [A, B, Finset.mem_union, Finset.mem_range, Finset.mem_Ioc, not_or] at hxnot
    have hx_le_m : x ≤ m := by omega
    have h2m_lt_3x : 2 * m < 3 * x := by omega
    by_cases hp : x.Prime
    · dsimp only [f]
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hm hx_le_m h2m_lt_3x, pow_zero]
    · dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime m.centralBinom hp, pow_zero]
  have hA_le : ∏ p ∈ A, f p ≤ (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) := by
    let S := A.filter Nat.Prime
    have hS_eq : ∏ p ∈ S, f p = ∏ p ∈ A, f p := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime m.centralBinom h, pow_zero]
    rw [← hS_eq, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * m))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * m)).trans ?_
      · exact Nat.pow_factorization_choose_le (mul_pos two_pos hm_pos)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * m))).card = Nat.sqrt (2 * m) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right h2m_pos ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * m / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        refine (Nat.pow_le_pow_right (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.mp h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  have hB_le : ∏ p ∈ B, f p ≤ (2 * m) ^ (B.filter Nat.Prime).card := by
    have hBP : ∏ p ∈ B.filter Nat.Prime, f p = ∏ p ∈ B, f p := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime m.centralBinom h, pow_zero]
    rw [← hBP]
    calc ∏ p ∈ B.filter Nat.Prime, f p
        ≤ ∏ _p ∈ B.filter Nat.Prime, (2 * m) :=
          Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (mul_pos two_pos hm_pos)
      _ = (2 * m) ^ (B.filter Nat.Prime).card := Finset.prod_const _
  rw [hfactor]
  exact Nat.mul_le_mul hA_le hB_le

/-- Quantitative Bertrand bound: for all sufficiently large `m`,
`m / 6 ≤ #((Ioc m (2 * m)).filter Nat.Prime) * Real.log (2 * m)`. -/
private lemma primes_in_Ioc_lower :
    ∀ᶠ m : ℕ in atTop,
      (m : ℝ) / 6 ≤ (((Finset.Ioc m (2 * m)).filter Nat.Prime).card : ℝ) * Real.log (2 * (m : ℝ)) := by
  have hlog_o : (fun m : ℕ => Real.log (2 * (m : ℝ))) =o[atTop]
      (fun m : ℕ => (2 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
    have ht : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    exact h1.comp_tendsto ht
  have hlog_ev : ∀ᶠ m : ℕ in atTop, Real.log (2 * (m : ℝ)) ≤ (2 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
    filter_upwards [hlog_o.eventuallyLE, eventually_ge_atTop 2] with m hm hm2
    have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by norm_cast; omega)
    have hrpow_nn : 0 ≤ (2 * (m : ℝ)) ^ (1 / 4 : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hlog_nn, Real.norm_eq_abs, abs_of_nonneg hrpow_nn] at hm
    exact hm
  filter_upwards [hlog_ev, eventually_ge_atTop 1000000] with m hm_log hm_big
  have hm_gt2 : 2 < m := by omega
  have h1 := (four_pow_le_centralBinom m).trans
    (Nat.mul_le_mul_left (2 * m + 1) (centralBinom_le_small_mul_large m hm_gt2))
  have h1r : ((4 : ℝ) ^ m) ≤ ((2 * m + 1 : ℕ) : ℝ) *
      (((2 * m : ℕ) : ℝ) ^ Nat.sqrt (2 * m) * (4 : ℝ) ^ (2 * m / 3) *
        ((2 * m : ℕ) : ℝ) ^ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card) := by
    exact_mod_cast h1
  have hpos_lhs : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hlog_ineq := Real.log_le_log hpos_lhs h1r
  have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have h2m1_le : ((2 * m + 1 : ℕ) : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by
    push_cast; nlinarith [show (1000000 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_big]
  have hlog_2m1 : Real.log ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * Real.log (2 * (m : ℝ)) := by
    calc Real.log ((2 * m + 1 : ℕ) : ℝ)
        ≤ Real.log ((2 * (m : ℝ)) ^ 2) := Real.log_le_log (by positivity) h2m1_le
      _ = 2 * Real.log (2 * (m : ℝ)) := by rw [Real.log_pow]; ring
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, h2m_cast] at hlog_ineq
  have hdiv_le : ((2 * m / 3 : ℕ) : ℝ) ≤ 2 * (m : ℝ) / 3 := by
    have : (3 : ℝ) * ((2 * m / 3 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast Nat.mul_div_le (2 * m) 3
    linarith
  have hlog4_gt1 : (1 : ℝ) < Real.log 4 := by
    have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have := Real.log_lt_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at this
  have hsqrt_le : (Nat.sqrt (2 * m) : ℝ) ≤ (2 * (m : ℝ)) ^ (1 / 2 : ℝ) := by
    have hsq : (Nat.sqrt (2 * m) : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by
      rw [sq]
      exact_mod_cast Nat.sqrt_le (2 * m)
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hsq
  have herr : ((Nat.sqrt (2 * m) : ℝ) + 2) * Real.log (2 * (m : ℝ)) ≤ (m : ℝ) / 6 := by
    have h2m_ge : (2000000 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (1000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_big
      linarith
    have h2_le_sqrt : (2 : ℝ) ≤ (2 * (m : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hprod_le : ((Nat.sqrt (2 * m) : ℝ) + 2) * Real.log (2 * (m : ℝ)) ≤
        2 * (2 * (m : ℝ)) ^ (3 / 4 : ℝ) := by
      have h1' : (Nat.sqrt (2 * m) : ℝ) + 2 ≤ 2 * (2 * (m : ℝ)) ^ (1 / 2 : ℝ) := by linarith
      have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
      calc ((Nat.sqrt (2 * m) : ℝ) + 2) * Real.log (2 * (m : ℝ))
          ≤ (2 * (2 * (m : ℝ)) ^ (1 / 2 : ℝ)) * (2 * (m : ℝ)) ^ (1 / 4 : ℝ) :=
            mul_le_mul h1' hm_log hlog_nn (by positivity)
        _ = 2 * ((2 * (m : ℝ)) ^ (1 / 2 : ℝ) * (2 * (m : ℝ)) ^ (1 / 4 : ℝ)) := by ring
        _ = 2 * (2 * (m : ℝ)) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add h2m_pos]; norm_num
    have h24 : (24 : ℝ) ≤ (2 * (m : ℝ)) ^ (1 / 4 : ℝ) := by
      have hpow4 : (24 : ℝ) ^ (4 : ℝ) ≤ 2 * (m : ℝ) := by
        have : (24 : ℝ) ^ (4 : ℝ) = 331776 := by norm_num
        linarith
      calc (24 : ℝ) = ((24 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (2 * (m : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
    have hstep : 2 * (2 * (m : ℝ)) ^ (3 / 4 : ℝ) ≤ (m : ℝ) / 6 := by
      have hmul : 24 * (2 * (m : ℝ)) ^ (3 / 4 : ℝ) ≤
          (2 * (m : ℝ)) ^ (1 / 4 : ℝ) * (2 * (m : ℝ)) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right h24 (by positivity)
      rw [← Real.rpow_add h2m_pos] at hmul
      norm_num at hmul
      linarith
    linarith
  have hlog4_pos : 0 ≤ Real.log 4 := by linarith
  have h4part : (m : ℝ) / 3 ≤ ((m : ℝ) - ((2 * m / 3 : ℕ) : ℝ)) * Real.log 4 := by
    have : (m : ℝ) / 3 ≤ (m : ℝ) - ((2 * m / 3 : ℕ) : ℝ) := by linarith
    nlinarith
  linarith

/-- Number of integers in `[1, N]` congruent to `a` modulo `d > 0` is at least `N / d` (floor). -/
private lemma card_cong_ge (N d : ℕ) (hd : 0 < d) (a : ℤ) :
    N / d ≤ ((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (d : ℤ) ∣ n - a).card := by
  let r : ℤ := a % (d : ℤ)
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hr0 : 0 ≤ r := Int.emod_nonneg a hd_pos.ne'
  have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos a hd_pos
  let base : ℤ := if r = 0 then (d : ℤ) else r
  have hbase_pos : 1 ≤ base := by dsimp only [base]; split_ifs <;> omega
  have hbase_le : base ≤ (d : ℤ) := by dsimp only [base]; split_ifs <;> omega
  have hbase_dvd : (d : ℤ) ∣ base - a := by
    have h1 : (d : ℤ) ∣ r - a := by
      dsimp only [r]; rw [Int.emod_def]; exact ⟨-(a / (d : ℤ)), by ring⟩
    dsimp only [base]
    split_ifs with h0
    · rw [h0] at h1
      have : (d : ℤ) ∣ a := dvd_neg.mp (by simpa using h1)
      exact dvd_sub (dvd_refl _) this
    · exact h1
  let f : ℕ → ℤ := fun k => base + (k : ℤ) * (d : ℤ)
  have hfinj : Function.Injective f := by
    intro k₁ k₂ h
    dsimp only [f] at h
    have : ((k₁ : ℤ) - (k₂ : ℤ)) * (d : ℤ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0 <;> omega
  have hsub : (Finset.range (N / d)).image f ⊆
      (Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (d : ℤ) ∣ n - a := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp only [f]; nlinarith
    · have hmul : (k + 1) * d ≤ N :=
        (Nat.mul_le_mul_right d hk).trans (Nat.div_mul_le_self N d)
      have hmul_z : ((k : ℤ) + 1) * (d : ℤ) ≤ (N : ℤ) := by exact_mod_cast hmul
      dsimp only [f]; nlinarith
    · dsimp only [f]
      rw [show base + (k : ℤ) * (d : ℤ) - a = (base - a) + (k : ℤ) * (d : ℤ) by ring]
      exact dvd_add hbase_dvd (dvd_mul_left _ _)
  calc N / d = (Finset.range (N / d)).card := (Finset.card_range _).symm
    _ = ((Finset.range (N / d)).image f).card :=
        (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ ((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (d : ℤ) ∣ n - a).card :=
        Finset.card_le_card hsub

/-- Any subset of `[1, N]` whose pairwise differences are divisible by `d > 0` has size `≤ N / d + 1`. -/
private lemma card_cong_le (N d : ℕ) (hd : 0 < d) (A : Finset ℤ)
    (hA_sub : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hA_diff : ∀ x ∈ A, ∀ y ∈ A, (d : ℤ) ∣ x - y) :
    A.card ≤ N / d + 1 := by
  have hfinj : Set.InjOn (fun x : ℤ => (x - 1).toNat / d) (A : Set ℤ) := by
    intro x hx y hy heq
    dsimp only at heq
    have hxI := Finset.mem_Icc.mp (hA_sub hx)
    have hyI := Finset.mem_Icc.mp (hA_sub hy)
    obtain ⟨c, hc⟩ := hA_diff x hx y hy
    have hx_eq : ((x - 1).toNat : ℤ) = x - 1 := Int.toNat_of_nonneg (by omega)
    have hy_eq : ((y - 1).toNat : ℤ) = y - 1 := Int.toNat_of_nonneg (by omega)
    have h1z : ((x - 1).toNat : ℤ) =
        (d : ℤ) * ((x - 1).toNat / d : ℕ) + ((x - 1).toNat % d : ℕ) := by
      exact_mod_cast (Nat.div_add_mod (x - 1).toNat d).symm
    have h2z : ((y - 1).toNat : ℤ) =
        (d : ℤ) * ((y - 1).toNat / d : ℕ) + ((y - 1).toNat % d : ℕ) := by
      exact_mod_cast (Nat.div_add_mod (y - 1).toNat d).symm
    have hm1 : (x - 1).toNat % d < d := Nat.mod_lt _ hd
    have hm2 : (y - 1).toNat % d < d := Nat.mod_lt _ hd
    have hdiff : x - y = (((x - 1).toNat % d : ℕ) : ℤ) - (((y - 1).toNat % d : ℕ) : ℤ) := by
      rw [heq] at h1z
      linarith
    have hzero : c = 0 := by
      have h1 : (d : ℤ) * c = (((x - 1).toNat % d : ℕ) : ℤ) - (((y - 1).toNat % d : ℕ) : ℤ) := by
        linarith
      have h2 : -(d : ℤ) < (d : ℤ) * c ∧ (d : ℤ) * c < (d : ℤ) := by omega
      nlinarith
    rw [hzero, mul_zero] at hc
    omega
  have himg : A.image (fun x : ℤ => (x - 1).toNat / d) ⊆ Finset.range (N / d + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    have hxI := Finset.mem_Icc.mp (hA_sub hx)
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.div_le_div_right ?_
    have : ((x - 1).toNat : ℤ) = x - 1 := Int.toNat_of_nonneg (by omega)
    omega
  calc A.card = (A.image (fun x : ℤ => (x - 1).toNat / d)).card :=
        (Finset.card_image_of_injOn hfinj).symm
    _ ≤ (Finset.range (N / d + 1)).card := Finset.card_le_card himg
    _ = N / d + 1 := Finset.card_range _

/-- Second-moment lower bound: given a nonempty set `P` of primes in `(m, 2m]` inside `[lo, hi)`
with `10 ≤ m` and `m^4 ≤ N`, Cauchy–Schwarz yields `#P * N / (64 * m) ≤ sievedCard N a lo hi`. -/
private lemma sievedCard_ge_of_primes (N m : ℕ) (a : ℕ → ℤ) (lo hi : ℝ)
    (hm_ge : 10 ≤ m) (hm4 : m ^ 4 ≤ N)
    (P : Finset ℕ) (hP_sub : P ⊆ (Finset.Ioc m (2 * m)).filter Nat.Prime)
    (hP_range : ∀ p ∈ P, lo ≤ (p : ℝ) ∧ (p : ℝ) < hi)
    (hP_nonempty : P.Nonempty) :
    (P.card : ℝ) * (N : ℝ) / (64 * (m : ℝ)) ≤ (Green43.sievedCard N a lo hi : ℝ) := by
  classical
  let I : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ)
  let S : Finset ℤ := Green43.sievedSet N a lo hi
  let c : ℤ → ℕ := fun n => (P.filter fun (p : ℕ) => (p : ℤ) ∣ n - a p).card
  have hc_supp : ∀ n ∈ I, 0 < c n → n ∈ S := by
    intro n hn hcpos
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hcpos
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hpdvd : (p : ℤ) ∣ n - a p := (Finset.mem_filter.mp hp).2
    have hpr := hP_range p hpP
    exact Finset.mem_filter.mpr ⟨hn, p, (Finset.mem_filter.mp (hP_sub hpP)).2, hpr.1, hpr.2, hpdvd⟩
  have hS_sub_I : S ⊆ I := Finset.filter_subset _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_le_m4 : m ≤ m ^ 4 := Nat.le_self_pow (by decide) m
  have hm2_le_m4 : m ^ 2 ≤ m ^ 4 := by
    rw [show m ^ 4 = m ^ 2 * m ^ 2 by ring]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have h8m_le_N : 8 * m ≤ N := by
    have : 8 * m ≤ m ^ 2 := by nlinarith [hm_ge]
    exact (this.trans hm2_le_m4).trans hm4
  have hsum1_eq : ∑ n ∈ S, (c n : ℝ) =
      ∑ p ∈ P, ((I.filter fun n => (p : ℤ) ∣ n - a p).card : ℝ) := by
    have hSI : ∑ n ∈ S, (c n : ℝ) = ∑ n ∈ I, (c n : ℝ) := by
      refine Finset.sum_subset hS_sub_I fun n hn hnS => ?_
      have hc0 : c n = 0 := by
        by_contra hne
        exact hnS (hc_supp n hn (Nat.pos_of_ne_zero hne))
      simp [hc0]
    rw [hSI]
    have hnat : ∑ n ∈ I, c n = ∑ p ∈ P, (I.filter fun n => (p : ℤ) ∣ n - a p).card := by
      simp_rw [c, Finset.card_filter]
      rw [Finset.sum_comm]
    exact_mod_cast hnat
  have hsum1_lb : (P.card : ℝ) * ((N : ℝ) / (4 * (m : ℝ))) ≤ ∑ n ∈ S, (c n : ℝ) := by
    rw [hsum1_eq]
    calc (P.card : ℝ) * ((N : ℝ) / (4 * (m : ℝ)))
        = ∑ _p ∈ P, ((N : ℝ) / (4 * (m : ℝ))) := by simp
      _ ≤ ∑ p ∈ P, ((I.filter fun n => (p : ℤ) ∣ n - a p).card : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP_sub hp)).1
          have hp_pos : 0 < p := by omega
          have hge_r : ((N / p : ℕ) : ℝ) ≤ ((I.filter fun n => (p : ℤ) ∣ n - a p).card : ℝ) := by
            exact_mod_cast card_cong_ge N p hp_pos (a p)
          have hdiv : (N : ℝ) / (4 * (m : ℝ)) ≤ ((N / p : ℕ) : ℝ) := by
            have h1 : N ≤ p * (N / p) + p := by
              have := Nat.div_add_mod N p
              have := Nat.mod_lt N hp_pos
              omega
            have h1r : (N : ℝ) ≤ (p : ℝ) * ((N / p : ℕ) : ℝ) + (p : ℝ) := by exact_mod_cast h1
            have hp_le : (p : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hpI.2
            have h8mr : 8 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast h8m_le_N
            have h2 : (N : ℝ) / 2 ≤ (p : ℝ) * ((N / p : ℕ) : ℝ) := by linarith
            have h3 : (N : ℝ) / 2 ≤ 2 * (m : ℝ) * ((N / p : ℕ) : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) (N / p)]
            rw [div_le_iff₀ (by positivity)]
            linarith
          exact hdiv.trans hge_r
  have hsum2_ub : ∑ n ∈ S, (c n : ℝ) ^ 2 ≤ 4 * (P.card : ℝ) * ((N : ℝ) / (m : ℝ)) := by
    have hnat_eq : ∑ n ∈ S, c n ^ 2 ≤
        ∑ p ∈ P, ∑ q ∈ P, (I.filter fun n => (p : ℤ) ∣ n - a p ∧ (q : ℤ) ∣ n - a q).card := by
      have h1 : ∑ n ∈ S, c n ^ 2 ≤ ∑ n ∈ I, c n ^ 2 := Finset.sum_le_sum_of_subset hS_sub_I
      have h2 : ∑ n ∈ I, c n ^ 2 =
          ∑ p ∈ P, ∑ q ∈ P, (I.filter fun n => (p : ℤ) ∣ n - a p ∧ (q : ℤ) ∣ n - a q).card := by
        have hsq : ∀ n ∈ I, c n ^ 2 =
            ∑ p ∈ P, ∑ q ∈ P, if (p : ℤ) ∣ n - a p ∧ (q : ℤ) ∣ n - a q then 1 else 0 := by
          intro n _
          have hcf : c n = ∑ p ∈ P, if (p : ℤ) ∣ n - a p then 1 else 0 := Finset.card_filter _ _
          rw [sq, hcf, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> simp_all
        rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.card_filter]
      exact h2 ▸ h1
    have hpair_ub : ∀ p ∈ P, ∀ q ∈ P,
        ((I.filter fun n => (p : ℤ) ∣ n - a p ∧ (q : ℤ) ∣ n - a q).card : ℝ) ≤
          if p = q then (N : ℝ) / (m : ℝ) + 1 else (N : ℝ) / ((m : ℝ) ^ 2) + 1 := by
      intro p hp q hq
      have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP_sub hp)).1
      have hqI := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hP_sub hq)).1
      have hpP := (Finset.mem_filter.mp (hP_sub hp)).2
      have hqP := (Finset.mem_filter.mp (hP_sub hq)).2
      split_ifs with hpq
      · have hle := card_cong_le N p (by omega)
          (I.filter fun n => (p : ℤ) ∣ n - a p ∧ (q : ℤ) ∣ n - a q)
          (Finset.filter_subset _ _) fun x hx y hy => by
            rw [show x - y = (x - a p) - (y - a p) by ring]
            exact dvd_sub (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1
        have hler : ((I.filter fun n => (p : ℤ) ∣ n - a p ∧ (q : ℤ) ∣ n - a q).card : ℝ) ≤
            ((N / p : ℕ) : ℝ) + 1 := by exact_mod_cast hle
        have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]
          have h1 : (N / p) * m ≤ N := (Nat.mul_le_mul_left _ (by omega)).trans (Nat.div_mul_le_self N p)
          exact_mod_cast h1
        linarith
      · have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hpP hqP).mpr hpq)
        have hle := card_cong_le N (p * q) (Nat.mul_pos hpP.pos hqP.pos)
          (I.filter fun n => (p : ℤ) ∣ n - a p ∧ (q : ℤ) ∣ n - a q)
          (Finset.filter_subset _ _) fun x hx y hy => by
            have hdp : (p : ℤ) ∣ x - y := by
              rw [show x - y = (x - a p) - (y - a p) by ring]
              exact dvd_sub (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1
            have hdq : (q : ℤ) ∣ x - y := by
              rw [show x - y = (x - a q) - (y - a q) by ring]
              exact dvd_sub (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.2
            push_cast
            exact hcop.mul_dvd hdp hdq
        have hler : ((I.filter fun n => (p : ℤ) ∣ n - a p ∧ (q : ℤ) ∣ n - a q).card : ℝ) ≤
            ((N / (p * q) : ℕ) : ℝ) + 1 := by exact_mod_cast hle
        have hdiv : ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((m : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have h1 : (N / (p * q)) * m ^ 2 ≤ N :=
            (Nat.mul_le_mul_left _ (by nlinarith [hpI.1, hqI.1])).trans (Nat.div_mul_le_self N (p * q))
          exact_mod_cast h1
        linarith
    have hreal_le : ∑ n ∈ S, (c n : ℝ) ^ 2 ≤
        ∑ p ∈ P, ∑ q ∈ P, (if p = q then (N : ℝ) / (m : ℝ) + 1 else (N : ℝ) / ((m : ℝ) ^ 2) + 1) := by
      have h1 : ∑ n ∈ S, (c n : ℝ) ^ 2 ≤
          ∑ p ∈ P, ∑ q ∈ P, ((I.filter fun n => (p : ℤ) ∣ n - a p ∧ (q : ℤ) ∣ n - a q).card : ℝ) := by
        exact_mod_cast hnat_eq
      exact h1.trans (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair_ub p hp q hq)
    have hdiag_off : ∑ p ∈ P, ∑ q ∈ P,
        (if p = q then (N : ℝ) / (m : ℝ) + 1 else (N : ℝ) / ((m : ℝ) ^ 2) + 1) ≤
        (P.card : ℝ) * ((N : ℝ) / (m : ℝ) + 1) + (P.card : ℝ) ^ 2 * ((N : ℝ) / ((m : ℝ) ^ 2) + 1) := by
      have hpt : ∀ p ∈ P, ∑ q ∈ P,
          (if p = q then (N : ℝ) / (m : ℝ) + 1 else (N : ℝ) / ((m : ℝ) ^ 2) + 1) ≤
          ((N : ℝ) / (m : ℝ) + 1) + (P.card : ℝ) * ((N : ℝ) / ((m : ℝ) ^ 2) + 1) := by
        intro p hp
        have ha1 : (0 : ℝ) ≤ (N : ℝ) / (m : ℝ) + 1 := by positivity
        have ha2 : (0 : ℝ) ≤ (N : ℝ) / ((m : ℝ) ^ 2) + 1 := by positivity
        calc ∑ q ∈ P, (if p = q then (N : ℝ) / (m : ℝ) + 1 else (N : ℝ) / ((m : ℝ) ^ 2) + 1)
            ≤ ∑ q ∈ P, ((if p = q then (N : ℝ) / (m : ℝ) + 1 else 0) + ((N : ℝ) / ((m : ℝ) ^ 2) + 1)) := by
              refine Finset.sum_le_sum fun q _ => ?_
              split_ifs <;> linarith
          _ = ((N : ℝ) / (m : ℝ) + 1) + (P.card : ℝ) * ((N : ℝ) / ((m : ℝ) ^ 2) + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hp, Finset.sum_const, nsmul_eq_mul]
      calc ∑ p ∈ P, ∑ q ∈ P, _
          ≤ ∑ _p ∈ P, (((N : ℝ) / (m : ℝ) + 1) + (P.card : ℝ) * ((N : ℝ) / ((m : ℝ) ^ 2) + 1)) :=
            Finset.sum_le_sum hpt
        _ = (P.card : ℝ) * ((N : ℝ) / (m : ℝ) + 1) + (P.card : ℝ) ^ 2 * ((N : ℝ) / ((m : ℝ) ^ 2) + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hP_le_m : (P.card : ℝ) ≤ (m : ℝ) := by
      have : P.card ≤ m := by
        calc P.card ≤ ((Finset.Ioc m (2 * m)).filter Nat.Prime).card := Finset.card_le_card hP_sub
          _ ≤ (Finset.Ioc m (2 * m)).card := Finset.card_filter_le _ _
          _ = m := by rw [Nat.card_Ioc]; omega
      exact_mod_cast this
    have h1_le_Nm : (1 : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, one_mul]
      exact_mod_cast hm_le_m4.trans hm4
    have hP_le_Nm : (P.card : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      have hm2r : (m : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hm2_le_m4.trans hm4
      nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
    have hP2_div : (P.card : ℝ) ^ 2 * ((N : ℝ) / (m : ℝ) ^ 2) ≤ (P.card : ℝ) * ((N : ℝ) / (m : ℝ)) := by
      have : (P.card : ℝ) ^ 2 * ((N : ℝ) / (m : ℝ) ^ 2) =
          ((P.card : ℝ) / (m : ℝ)) * ((P.card : ℝ) * ((N : ℝ) / (m : ℝ))) := by
        field_simp [hm_pos.ne']
      rw [this]
      have hratio : (P.card : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hP_le_m
      nlinarith [show 0 ≤ (P.card : ℝ) * ((N : ℝ) / (m : ℝ)) by positivity]
    have hP2_one : (P.card : ℝ) ^ 2 ≤ (P.card : ℝ) * ((N : ℝ) / (m : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
    have hP_one : (P.card : ℝ) ≤ (P.card : ℝ) * ((N : ℝ) / (m : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
    exact (hreal_le.trans hdiag_off).trans (by linarith)
  have hCS : (∑ n ∈ S, (c n : ℝ)) ^ 2 ≤ (S.card : ℝ) * ∑ n ∈ S, (c n : ℝ) ^ 2 := by
    by_cases hSc : S.card = 0
    · rw [Finset.card_eq_zero.mp hSc]; simp
    · have hSc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSc)
      set T : ℝ := ∑ n ∈ S, (c n : ℝ)
      have hnn : 0 ≤ ∑ n ∈ S, ((S.card : ℝ) * (c n : ℝ) - T) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ n ∈ S, ((S.card : ℝ) * (c n : ℝ) - T) ^ 2 =
          (S.card : ℝ) * ((S.card : ℝ) * (∑ n ∈ S, (c n : ℝ) ^ 2) - T ^ 2) := by
        have h1 : ∑ n ∈ S, ((S.card : ℝ) * (c n : ℝ) - T) ^ 2 =
            (S.card : ℝ) ^ 2 * (∑ n ∈ S, (c n : ℝ) ^ 2) -
            2 * (S.card : ℝ) * T * (∑ n ∈ S, (c n : ℝ)) +
            ∑ _n ∈ S, T ^ 2 := by
          have hterm : ∀ n ∈ S, ((S.card : ℝ) * (c n : ℝ) - T) ^ 2 =
              (S.card : ℝ) ^ 2 * (c n : ℝ) ^ 2 - (2 * (S.card : ℝ) * T) * (c n : ℝ) + T ^ 2 := by
            intro n _; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        change (S.card : ℝ) ^ 2 * (∑ n ∈ S, (c n : ℝ) ^ 2) -
            2 * (S.card : ℝ) * T * T + (S.card : ℝ) * T ^ 2 = _
        ring
      rw [hexp] at hnn
      nlinarith
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_nonempty.card_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have h1 : ((P.card : ℝ) * ((N : ℝ) / (4 * (m : ℝ)))) ^ 2 ≤
      (S.card : ℝ) * (4 * (P.card : ℝ) * ((N : ℝ) / (m : ℝ))) := by
    have hsq : ((P.card : ℝ) * ((N : ℝ) / (4 * (m : ℝ)))) ^ 2 ≤ (∑ n ∈ S, (c n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum1_lb 2
    have hmul : (S.card : ℝ) * ∑ n ∈ S, (c n : ℝ) ^ 2 ≤
        (S.card : ℝ) * (4 * (P.card : ℝ) * ((N : ℝ) / (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum2_ub (Nat.cast_nonneg _)
    exact (hsq.trans hCS).trans hmul
  change (P.card : ℝ) * (N : ℝ) / (64 * (m : ℝ)) ≤ (S.card : ℝ)
  rw [div_le_iff₀ (by positivity)]
  have hden_pos : (0 : ℝ) < 4 * (P.card : ℝ) * ((N : ℝ) / (m : ℝ)) := by positivity
  have h2 : (P.card : ℝ) * (N : ℝ) * (4 * (P.card : ℝ) * ((N : ℝ) / (m : ℝ))) =
      64 * (m : ℝ) * ((P.card : ℝ) * ((N : ℝ) / (4 * (m : ℝ)))) ^ 2 := by
    field_simp [hm_pos.ne']; ring
  nlinarith

private lemma sievedLowerBound_quarter : Green43.SievedLowerBoundExp (1 / 4 : ℝ) := by
  classical
  intro ε hε
  have hm_tendsto : Tendsto (fun N : ℕ => ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have hprimes_ev : ∀ᶠ N : ℕ in atTop,
      ((⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 6) ≤
        (((Finset.Ioc ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ (2 * ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊)).filter Nat.Prime).card : ℝ) *
          Real.log (2 * (⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ)) :=
    hm_tendsto.eventually primes_in_Ioc_lower
  have hlog_o : (fun N : ℕ => 384 * Real.log (2 * (N : ℝ))) =o[atTop]
      (fun N : ℕ => (N : ℝ) ^ ε) := by
    have h1 := isLittleO_log_rpow_atTop hε
    have h2 : (fun N : ℕ => Real.log (2 * (N : ℝ))) =o[atTop] (fun N : ℕ => (2 * (N : ℝ)) ^ ε) :=
      h1.comp_tendsto (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    have h3 : (fun N : ℕ => (2 * (N : ℝ)) ^ ε) =O[atTop] (fun N : ℕ => (N : ℝ) ^ ε) := by
      refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ ε) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      rw [Real.mul_rpow (by norm_num) hN0, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
    exact (h2.trans_isBigO h3).const_mul_left 384
  have hlog_eps : ∀ᶠ N : ℕ in atTop, 384 * Real.log (2 * (N : ℝ)) ≤ (N : ℝ) ^ ε := by
    filter_upwards [hlog_o.eventuallyLE, eventually_ge_atTop 2] with N hN hN2
    have hnn1 : 0 ≤ 384 * Real.log (2 * (N : ℝ)) :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by norm_cast; omega))
    have hnn2 : 0 ≤ (N : ℝ) ^ ε := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn1, Real.norm_eq_abs, abs_of_nonneg hnn2] at hN
    exact hN
  filter_upwards [hprimes_ev, hlog_eps, eventually_ge_atTop (10 ^ 16)] with N hP_lb hlog_lb hN_big a
  set m : ℕ := ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hN_ge : (10 ^ 16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big
  have hm_ge : 10000 ≤ m := by
    refine Nat.le_floor ?_
    push_cast
    have h10 : (10000 : ℝ) = ((10 ^ 16 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [show (10 ^ 16 : ℝ) = (10000 : ℝ) ^ (4 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h10]
    exact Real.rpow_le_rpow (by norm_num) hN_ge (by norm_num)
  have hm_le_rpow : (m : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hrpow_lt_m1 : (N : ℝ) ^ (1 / 4 : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm4_le_N : m ^ 4 ≤ N := by
    have h1 : (m : ℝ) ^ (4 : ℝ) ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_rpow (by norm_num)
    rw [← Real.rpow_mul (Nat.cast_nonneg N)] at h1
    norm_num at h1
    exact_mod_cast h1
  let P : Finset ℕ := (Finset.Ioc m (2 * m)).filter Nat.Prime
  have hP_in_range : ∀ p ∈ P, (N : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    intro p hp
    have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hpP := (Finset.mem_filter.mp hp).2
    constructor
    · have : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpI.1
      linarith
    · have hp_ne_2m : p ≠ 2 * m := by
        intro heq
        rw [heq] at hpP
        rcases hpP.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 m) with h | h <;> omega
      have : (p : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (show p < 2 * m by omega)
      linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by
    have : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith)
  have hP_nonempty : P.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < (P.card : ℝ) := by nlinarith
    exact_mod_cast this
  have hS_ge_P := sievedCard_ge_of_primes N m a ((N : ℝ) ^ (1 / 4 : ℝ)) (2 * (N : ℝ) ^ (1 / 4 : ℝ))
    (by omega) hm4_le_N P (Finset.Subset.refl P) hP_in_range hP_nonempty
  set S_card : ℝ := (Green43.sievedCard N a ((N : ℝ) ^ (1 / 4 : ℝ)) (2 * (N : ℝ) ^ (1 / 4 : ℝ)) : ℝ)
  have hlog_mono : Real.log (2 * (m : ℝ)) ≤ Real.log (2 * (N : ℝ)) := by
    apply Real.log_le_log (by positivity)
    have : m ≤ N := (Nat.le_self_pow (by decide) m).trans hm4_le_N
    have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have hS_log : (N : ℝ) ≤ S_card * (384 * Real.log (2 * (N : ℝ))) := by
    have h1 : (P.card : ℝ) * (N : ℝ) ≤ 64 * (m : ℝ) * S_card := by
      have := (div_le_iff₀ (by positivity)).mp hS_ge_P
      linarith
    have h2 : (m : ℝ) / 6 * (N : ℝ) ≤ (P.card : ℝ) * Real.log (2 * (m : ℝ)) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hP_lb hN_pos.le
    have h3 : (P.card : ℝ) * (N : ℝ) * Real.log (2 * (m : ℝ)) ≤
        64 * (m : ℝ) * S_card * Real.log (2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right h1 hlog_pos.le
    have h4 : (m : ℝ) * (N : ℝ) ≤ (m : ℝ) * (S_card * (384 * Real.log (2 * (m : ℝ)))) := by
      nlinarith
    have h5 : (N : ℝ) ≤ S_card * (384 * Real.log (2 * (m : ℝ))) :=
      le_of_mul_le_mul_left h4 hm_pos
    have h6 : S_card * (384 * Real.log (2 * (m : ℝ))) ≤ S_card * (384 * Real.log (2 * (N : ℝ))) := by
      gcongr
    exact h5.trans h6
  have hN_split : (N : ℝ) ^ (1 - ε) * (N : ℝ) ^ ε = (N : ℝ) := by
    rw [← Real.rpow_add hN_pos]; simp
  have hS_eps : (N : ℝ) ^ (1 - ε) * (N : ℝ) ^ ε ≤ S_card * (N : ℝ) ^ ε := by
    rw [hN_split]
    exact hS_log.trans (mul_le_mul_of_nonneg_left hlog_lb (Nat.cast_nonneg _))
  exact le_of_mul_le_mul_right hS_eps (by positivity)

end OMA.P_Green43_green_43_variants_general_exponent_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green43_green_43_variants_general_exponent_R1_H2_R1.H1 := by
  intro α hα0 _
  refine ⟨1 / 4, by linarith, by norm_num,
    OMA.P_Green43_green_43_variants_general_exponent_R1_H2_R1_H1.sievedLowerBound_quarter⟩

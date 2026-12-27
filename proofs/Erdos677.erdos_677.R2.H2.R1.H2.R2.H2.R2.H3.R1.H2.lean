import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Erdős 677, https://www.erdosproblems.com/677, Formal Conjectures authors.
-- Reductions by @phase-shift-lab, @Valentinhse, @T-Julsgaard and
-- @Ethan-prog-netizen. The lemmas lcmInterval_pos and
-- prime_pow_dvd_lcmInterval_iff are adapted from the latter's sibling
-- reduction R2.H2.R1.H2.R2.H2.R2.H3.R1.H3.R1.H3.R1.H2.R1.
-- Related work @chaselario, @jmillertasirio and root common-divisor
-- observations @Ethant35 and @vincentmstark-spec.
-- The elementary log factorial estimates g_mono through T_bounds adapt
-- @meishijin10086's Nagura (1952) formalization for Erdos677, PR #344810.
-- Its prime ladder idea is also used here.
--
-- The weighted factorial certificates from our proof of
-- R1.H4.R2.H1.R2.H2 bound ψ and exclude m ≤ 5k. Under a collision
-- the carries in the two binomial coefficients agree at every prime
-- power above k. The remaining contribution is at most ψ(k), forcing
-- 5m < 16(n+k). In the range n ≤ 2^32 this confines m to a strip
-- where the inequality k ≥ 8016, followed by a growing lower bound
-- on k, gives a short interval containing a prime.
--
-- For m in [195000, 14008515000) we cover the grid 7500 i from
-- i = 27 onwards. Lean reconstructs a prime in (7500 i,7500 i + 510]
-- by searching residues coprime to 30. The filterBase primorial only
-- skips candidates. A second gcd with lcm(1,...,120000) certifies
-- each witness. For the remaining larger m we use lcm(1,...,200000)
-- and an explicit short list. Lean verifies both lcm divisibility
-- tables, so neither the constants nor any prime searches are trusted.
-- Linear programming was used to find the weighted certificates.
--
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/ErdosProblems/677.lean
-- https://lefttosolve.com/p/Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H2
-- https://lefttosolve.com/p/Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H3.R1.H3.R1.H2.R1
-- https://lefttosolve.com/p/Erdos677.erdos_677.R1.H4.R2.H1.R2.H2
-- https://github.com/lefttosolve2/open-math-agents/pull/344810

namespace CellBound
open Finset Real Chebyshev ArithmeticFunction

private noncomputable def F (n : ℕ) := Real.log (n.factorial : ℝ)
private noncomputable def chunks (n k : ℕ) := F (n+k) - F n - F k

private lemma factor_sum (N n : ℕ) (hn : n ≤ N) :
    F n = ∑ d ∈ Icc 0 N, (Λ d) * (↑(n / d) : ℝ) := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    have h : F (n+1) = F n + Real.log (n+1 : ℕ) := by
      unfold F
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),add_comm]
    rw [h, ih (by omega), ← ArithmeticFunction.vonMangoldt_sum]
    have hd : (n+1).divisors = (Icc 0 N).filter (· ∣ n+1) := by
      ext d
      simp only [Nat.mem_divisors, ne_eq, Nat.succ_ne_zero, not_false_eq_true, and_true,
        mem_filter, mem_Icc, zero_le, true_and]
      exact ⟨fun h => ⟨(Nat.le_of_dvd (by omega) h).trans hn,h⟩,And.right⟩
    rw [hd, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.succ_div]
    split <;> simp [mul_add]

private lemma chunks_sum (n k : ℕ) :
    chunks n k = ∑ d ∈ Icc 0 (n+k), (Λ d) *
      ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) := by
  unfold chunks
  rw [factor_sum _ _ (le_refl (n+k)),factor_sum (n+k) n (by omega),factor_sum (n+k) k (by omega),
    ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by ring

private lemma carry (n k d : ℕ) :
    0 ≤ ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) ∧
    ((↑((n+k)/d) : ℝ) - ↑(n/d) - ↑(k/d)) ≤ 1 := by
  by_cases hd : d = 0
  · simp [hd]
  have h := Nat.pos_of_ne_zero hd
  have hl : n/d + k/d ≤ (n+k)/d := Nat.div_add_div_le_add_div
  have hu : (n+k)/d < n/d + k/d + 2 := by
    rw [Nat.div_lt_iff_lt_mul h]
    have h₁ := Nat.mod_lt n h
    have h₂ := Nat.mod_lt k h
    nlinarith [Nat.div_add_mod n d, Nat.div_add_mod k d]
  constructor
  · have : (↑(n/d) : ℝ) + ↑(k/d) ≤ ↑((n+k)/d) := by exact_mod_cast hl
    linarith
  · have : (↑((n+k)/d) : ℝ) ≤ ↑(n/d) + ↑(k/d) + 1 := by
      exact_mod_cast (show (n+k)/d ≤ n/d+k/d+1 by omega)
    linarith

private lemma chunks_le (n k y : ℕ)
    (hy : ∀ d : ℕ, IsPrimePow d → y < d → d ≤ n+k → (n+k)/d ≤ n/d) :
    chunks n k ≤ ψ y := by
  rw [chunks_sum,psi_eq_sum_Icc,Nat.floor_natCast]
  let S := (Icc 0 (n+k)).filter (· ≤ y)
  calc
    _ ≤ ∑ d ∈ S, Λ d := by
      rw [show S = _ from rfl, sum_filter]
      refine sum_le_sum fun d hd => ?_
      split
      · exact mul_le_of_le_one_right vonMangoldt_nonneg (carry n k d).2
      next h =>
        by_cases hh : IsPrimePow d
        · have hle := hy d hh (by omega) (mem_Icc.mp hd).2
          refine mul_nonpos_of_nonneg_of_nonpos vonMangoldt_nonneg ?_
          have : (↑((n+k)/d) : ℝ) ≤ ↑(n/d) := by exact_mod_cast hle
          linarith [(show (0 : ℝ) ≤ ↑(k/d) by positivity)]
        · simp [vonMangoldt_eq_zero_iff.mpr hh]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_Icc.mpr ⟨Nat.zero_le _,(mem_filter.mp h).2⟩)
      (fun _ _ _ => vonMangoldt_nonneg)

private lemma chunks_eq (n k : ℕ) :
    chunks n k = log ((n+k).choose k : ℝ) := by
  unfold chunks F
  rw [← Nat.add_choose_mul_factorial_mul_factorial, Nat.cast_mul, Nat.cast_mul]
  have h : 0 < ((n+k).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n + k)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  ring

private lemma psi_gap (n k : ℕ) (h : k ≤ n) :
    ψ ↑(n+k) ≤ ψ n + chunks n k := by
  rw [psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast,chunks_sum]
  have hi : Icc 0 n = (Icc 0 (n+k)).filter (· ≤ n) := by ext; simp; omega
  rw [hi, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg vonMangoldt_nonneg (carry n k d).1)
  next hn =>
    have hd' := (mem_Icc.mp hd).2
    have hp : (1:ℝ) ≤ ↑((n+k)/d) := by
      exact_mod_cast (show 1 ≤ (n+k)/d from (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa))
    rw [Nat.div_eq_of_lt (show n < d by omega),Nat.div_eq_of_lt (show k < d by omega)]
    simp only [Nat.cast_zero, sub_zero, zero_add]
    exact le_mul_of_one_le_right vonMangoldt_nonneg hp
private lemma odd_row (k : ℕ) :
    (k+1+k).choose k ≤ 2^(k+k) := by
  have h : ({k,k+1} : Finset ℕ) ⊆ range (k+1+k+1) := by
    intro i hi
    simp at hi ⊢
    omega
  have ht := sum_le_sum_of_subset_of_nonneg (f := (k+1+k).choose) h (fun _ _ _ => Nat.zero_le _)
  have he := Nat.choose_symm (show k ≤ k+1+k by omega)
  rw [show k+1+k-k = k+1 by omega] at he
  rw [sum_insert (by simp), sum_singleton, he,Nat.sum_range_choose,
    show k+1+k = k+k+1 by omega, pow_succ] at ht
  rw [show k+1+k = k+k+1 by omega]
  omega

private lemma rough (n : ℕ) : ψ n ≤ (1.39 : ℝ) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 1
    · rw [psi_eq_zero_of_lt_two (by exact_mod_cast (show n < 2 by omega))]
      positivity
    let k := n / 2
    have hk : k + k ≤ n ∧ n ≤ k + k + 1 := by unfold k; omega
    have help (m : ℕ) (hm : k ≤ m) (he : n = m+k)
        (hc : (m+k).choose k ≤ 2^(k+k)) :
        ψ n ≤ (1.39 : ℝ) * n := by
      have hl := ih m (by omega)
      have hg := psi_gap m k hm
      rw [chunks_eq] at hg
      have ht : log ((m+k).choose k : ℝ) ≤ log ((2:ℝ)^(k+k)) :=
        Real.log_le_log (by exact_mod_cast Nat.choose_pos (by omega : k ≤ m+k)) (by exact_mod_cast hc)
      rw [Real.log_pow] at ht
      have hlog := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
        (show (0 : ℝ) ≤ k by positivity)
      rw [he]
      push_cast at *
      linarith
    by_cases eq : n = k+k
    · exact help k le_rfl eq (Nat.choose_le_two_pow _ _)
    · exact help (k+1) (by omega) (by omega) (odd_row k)
private noncomputable def T (x : ℝ) : ℝ := Real.log (Nat.factorial ⌊x⌋₊ : ℝ)

private lemma g_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log a - a ≤ b * Real.log b - b := by
  have hb : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb)
  rw [Real.log_div ha0.ne' hb.ne'] at h1
  have h2 : b * (Real.log a - Real.log b) ≤ a - b := by
    have := mul_le_mul_of_nonneg_left h1 hb.le
    have hmul : b * (a / b - 1) = a - b := by field_simp
    linarith
  have h3 : 0 ≤ (b - a) * Real.log a :=
    mul_nonneg (by linarith) (Real.log_nonneg ha)
  nlinarith

private lemma stirling_nat_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n + 1 ≤ Real.log (Nat.factorial n : ℝ) ∧
    Real.log (Nat.factorial n : ℝ) ≤ (n : ℝ) * Real.log n - n + 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hpos
    · simp
    · obtain ⟨hlo, hhi⟩ := ih hpos
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
      have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hup : Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) hn0.ne'] at hup
      have hup' : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hup hn0.le
        have hmul : (n : ℝ) * (((n : ℝ) + 1) / n - 1) = 1 := by field_simp; ring
        linarith
      have hdn : Real.log ((n : ℝ) / ((n : ℝ) + 1)) ≤ (n : ℝ) / ((n : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at hdn
      have hdn' : ((n : ℝ) + 1) * (Real.log n - Real.log ((n : ℝ) + 1)) ≤ -1 := by
        have := mul_le_mul_of_nonneg_left hdn (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
        have hmul : ((n : ℝ) + 1) * ((n : ℝ) / ((n : ℝ) + 1) - 1) = -1 := by field_simp; ring
        linarith
      constructor <;> linarith

private lemma T_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x ≤ T x ∧
    T x ≤ x * Real.log x - x + Real.log x + 1 := by
  unfold T
  set n := ⌊x⌋₊ with hn_def
  have hn1 : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  obtain ⟨hlo, hhi⟩ := stirling_nat_bounds n hn1
  have hn1R : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  constructor
  · by_cases hx2 : x < 2
    · have hn_eq : n = 1 := by
        have : n < 2 := (Nat.floor_lt (by linarith)).mpr hx2
        omega
      rw [hn_eq]
      simp only [Nat.factorial_one, Nat.cast_one, Real.log_one]
      have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have hlog2 : Real.log x ≤ Real.log 2 := Real.log_le_log (by linarith) hx2.le
      have h2 := Real.log_two_lt_d9
      nlinarith
    · push Not at hx2
      have hxm1 : 1 ≤ x - 1 := by linarith
      have hxm1_le_n : x - 1 ≤ (n : ℝ) := by linarith
      have hg := g_mono hxm1 hxm1_le_n
      have hlog_step : Real.log (x / (x - 1)) ≤ x / (x - 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by linarith) (by linarith)] at hlog_step
      have hmul : (x - 1) * (Real.log x - Real.log (x - 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog_step (by linarith : 0 ≤ x - 1)
        have hsim : (x - 1) * (x / (x - 1) - 1) = 1 := by field_simp; ring
        linarith
      linarith
  · have hg := g_mono hn1R hn_le_x
    have hlog := Real.log_le_log (by linarith) hn_le_x
    linarith

private lemma floor_div_nat {x : ℝ} (hx : 0 ≤ x) (c : ℕ) : ⌊x / (c : ℝ)⌋₊ = ⌊x⌋₊ / c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hc]
    have h1 : (⌊x / (c : ℝ)⌋₊ : ℝ) ≤ x / (c : ℝ) := Nat.floor_le (by positivity)
    have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
    have h2 : ((⌊x / (c : ℝ)⌋₊ * c : ℕ) : ℝ) ≤ x := by
      push_cast; exact (le_div_iff₀ hcR).mp h1
    exact (Nat.le_floor_iff hx).mpr h2
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (Nat.cast_pos.mpr hc)]
    calc ((⌊x⌋₊ / c : ℕ) : ℝ) * c = (((⌊x⌋₊ / c) * c : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ c
      _ ≤ x := Nat.floor_le hx


/-- An entry (i,a) contributes a*i copies of log(⌊n/i⌋!). -/
private abbrev Blocks := List (ℕ × ℕ)
private def remSum (u : ℕ) : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => u%i*a + remSum u xs
private def weight : Blocks → ℕ
  | [] => 0
  | (_,a)::xs => a + weight xs
private def mass : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => i*a + mass xs
private def good (xs : Blocks) := xs.all (fun t => decide (1 ≤ t.1 ∧ t.1 ≤ 260))
private def binaryExponents : List ℕ := [0, 0, 65536, 103872, 131072, 152169, 169408, 183982, 196608, 207744, 217705, 226717, 234944, 242512, 249518, 256041, 262144, 267875, 273280, 278392, 283241, 287854, 292253, 296456, 300480, 304339, 308048, 311616, 315054, 318372, 321577, 324678, 327680, 330589, 333411, 336152, 338816, 341406, 343928, 346384, 348777, 351112, 353390, 355615, 357789, 359914, 361992, 364025, 366016, 367965, 369875, 371748, 373584, 375384, 377152, 378887, 380590, 382264, 383908, 385524, 387113, 388676, 390214, 391727, 393216, 394681, 396125, 397547, 398947, 400328, 401688, 403029, 404352, 405656, 406942, 408211, 409464, 410700, 411920, 413124, 414313, 415488, 416648, 417794, 418926, 420045, 421151, 422244, 423325, 424393, 425450, 426494, 427528, 428550, 429561, 430562, 431552, 432531, 433501, 434461, 435411, 436352, 437284, 438206, 439120, 440024, 440920, 441808, 442688, 443559, 444423, 445278, 446126, 446967, 447800, 448626, 449444, 450256, 451060, 451858, 452649, 453434, 454212, 454984, 455750, 456509, 457263, 458010, 458752, 459487, 460217, 460942, 461661, 462374, 463083, 463786, 464483, 465176, 465864, 466546, 467224, 467897, 468565, 469229, 469888, 470542, 471192, 471837, 472478, 473115, 473747, 474376, 475000, 475620, 476236, 476848, 477456, 478060, 478660, 479257, 479849, 480438, 481024, 481606, 482184, 482759, 483330, 483898, 484462, 485024, 485581, 486136, 486687, 487235, 487780, 488322, 488861, 489396, 489929, 490459, 490986, 491509, 492030, 492548, 493064, 493576, 494086, 494593, 495097, 495599, 496098, 496594, 497088, 497579, 498067, 498553, 499037, 499518, 499997, 500473, 500947, 501419, 501888, 502355, 502820, 503282, 503742, 504200, 504656, 505109, 505560, 506009, 506456, 506901, 507344, 507785, 508224, 508661, 509095, 509528, 509959, 510387, 510814, 511239, 511662, 512083, 512503, 512920, 513336, 513750, 514162, 514572, 514980, 515387, 515792, 516195, 516596, 516996, 517394, 517791, 518185, 518579, 518970, 519360, 519748, 520135, 520520, 520904, 521286, 521666, 522045, 522423, 522799, 523173, 523546, 523917, 524288, 524656, 525023, 525389, 525753]
private def lg (i : ℕ) := binaryExponents[i]?.getD 0
private def encloses (i : ℕ) := decide (2^lg i ≤ i^65536 ∧ i^65536 < 2^(lg i + 1))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3000 in
private lemma enclosed : (List.range 260).all (fun j => encloses (j+1)) = true := by
  decide +kernel
private def tally : Blocks → ℕ
  | [] => 0
  | (i,a)::xs => lg i * a + tally xs
private noncomputable def logs (n : ℕ) : Blocks → ℝ
  | [] => 0
  | (i,a)::xs => (i:ℝ) * a * F (n/i) + logs n xs

private lemma remBound (u : ℕ) (xs : Blocks) (h : good xs = true) : remSum u xs ≤ mass xs := by
  induction xs with
  | nil => exact le_rfl
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good, List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Nat.add_le_add (Nat.mul_le_mul_right a (Nat.mod_lt _ h.1.1).le) (ih h.2)

private lemma logs_eq (n : ℕ) (xs : Blocks) (h : good xs = true) :
    logs n xs = ∑ d ∈ Icc 0 n, Λ d * ((↑(n/d):ℝ) * weight xs - remSum (n/d) xs) := by
  induction xs with
  | nil => simp [logs,weight,remSum]
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good, List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [logs,ih h.2,factor_sum n _ (Nat.div_le_self n i),mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.div_div_eq_div_mul,mul_comm i d,← Nat.div_div_eq_div_mul,weight,remSum]
    push_cast
    have he : (i:ℝ) * ↑(n/d/i) + ↑(n/d%i) = ↑(n/d) := by exact_mod_cast Nat.div_add_mod _ _
    linear_combination (Λ d * a) * he

private lemma weighted_upper (n : ℕ) (xs ys : Blocks) (hx : good xs = true) (hy : good ys = true)
    (he : weight xs = weight ys) (A B R : ℕ)
    (chk : ((List.range 3200).all fun i =>
      decide (remSum (i+1) ys + A ≤ remSum (i+1) xs + B)) = true)
    (hr : mass ys + A ≤ B + R) :
    logs n xs - logs n ys ≤ (B - (A:ℝ)) * ψ n + R * (1.39 * (n:ℝ) / 3200) := by
  have hsub : Icc 0 (n/3200) = (Icc 0 n).filter (· ≤ n/3200) := by
    ext d
    simp
    omega
  have tail : ψ (↑(n/3200) : ℝ) ≤ 1.39 * (n:ℝ) / 3200 := by
    have h : (↑(n/3200) : ℝ) * 3200 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 3200
    linarith [rough (n/3200)]
  refine le_trans ?_ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg R)))
  rw [logs_eq n xs hx,logs_eq n ys hy,he,← sum_sub_distrib,
      psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast,hsub,
      sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  by_cases hd' : d = 0
  · simp [hd']
  have hl : 1 ≤ n/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using (mem_Icc.mp hd).2)
  split
  · have h : remSum (n/d) ys + A ≤ remSum (n/d) xs + B + R := by
      have := remBound (n/d) ys hy
      omega
    have ht : (remSum (n/d) ys : ℝ) + A ≤ remSum (n/d) xs + (B:ℝ) + R := by exact_mod_cast h
    linear_combination Λ d * ht
  next h =>
    have hm : n/d < 3200 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [mul_comm]
      exact lt_of_not_ge (fun h' => h ((Nat.le_div_iff_mul_le (by decide)).mpr h'))
    have hc := of_decide_eq_true (List.all_eq_true.mp chk (n/d-1) (List.mem_range.mpr (by omega)))
    rw [Nat.sub_add_cancel hl] at hc
    have ht : (remSum (n/d) ys : ℝ) + A ≤ remSum (n/d) xs + (B:ℝ) := by exact_mod_cast hc
    rw [mul_zero]
    linear_combination Λ d * ht

private lemma lg_bound {i : ℕ} (hi : 0 < i) (hit : i ≤ 260) :
    lg i * Real.log 2 ≤ 65536 * Real.log (i:ℝ) ∧
    65536 * Real.log (i:ℝ) ≤ (lg i + (1:ℝ)) * Real.log 2 := by
  have h := List.all_eq_true.mp enclosed (i-1) (List.mem_range.mpr (by omega))
  change encloses (i-1+1) = true at h
  rw [Nat.sub_add_cancel hi, encloses, decide_eq_true_eq] at h
  have hl : (2:ℝ)^(lg i) ≤ (i:ℝ)^65536 := by exact_mod_cast h.1
  have hu : (i:ℝ)^65536 < (2:ℝ)^(lg i + 1) := by exact_mod_cast h.2
  have hlo := Real.log_le_log (by positivity) hl
  have hhi := Real.log_le_log (by positivity) hu.le
  rw [Real.log_pow,Real.log_pow] at hlo hhi
  push_cast at hlo hhi
  exact ⟨hlo,hhi⟩

private lemma piece {n i : ℕ} (hi : 0 < i) (hit : i ≤ 260) (hin : i ≤ n) :
    n * (Real.log n - 1) - n * (lg i + (1:ℝ)) * Real.log 2 / 65536 - i * (Real.log n + 1) ≤
      i * F (n/i) ∧
    i * F (n/i) ≤ n * (Real.log n - 1) - n * (lg i:ℝ) * Real.log 2 / 65536 + i * (Real.log n + 1) := by
  have h : (0:ℝ) < i := by positivity
  have hn : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le hi hin
  have h1 : 1 ≤ (n:ℝ) / i := by rw [le_div_iff₀ h,one_mul]; exact_mod_cast hin
  have h2 : (n:ℝ) / i ≤ n :=
    div_le_self hn.le (by exact_mod_cast hi)
  obtain ⟨l,u⟩ := T_bounds h1
  have lt := Real.log_le_log (by positivity) h2
  have hT : T ((n:ℝ)/i) = F (n/i) := by
    unfold T F
    rw [floor_div_nat hn.le, Nat.floor_natCast]
  rw [hT] at l u
  obtain ⟨hl,hu⟩ := lg_bound hi hit
  have he : (i:ℝ) * ((n:ℝ)/i * Real.log ((n:ℝ)/i) - (n:ℝ)/i) = n*(Real.log n - 1) - n*Real.log i := by
    rw [Real.log_div hn.ne' h.ne']
    field_simp
    ring
  constructor
  · linear_combination (i:ℝ) * l + (i:ℝ) * lt + (n:ℝ)/65536 * hu - he + h.le
  · linear_combination (i:ℝ) * u + (i:ℝ) * lt + (n:ℝ)/65536 * hl + he

private theorem logs_bounds {n : ℕ} (hn : 260 ≤ n) (xs : Blocks) (hx : good xs = true) :
    n*(Real.log n - 1) * weight xs - n * ((tally xs:ℝ) + weight xs) * Real.log 2 / 65536 -
      mass xs * (Real.log n + 1) ≤ logs n xs ∧
    logs n xs ≤ n*(Real.log n - 1) * weight xs - n * (tally xs:ℝ) * Real.log 2 / 65536 +
      mass xs * (Real.log n + 1) := by
  induction xs with
  | nil => simp [weight,logs,mass,tally]
  | cons t xs ih =>
    rcases t with ⟨i,a⟩
    simp only [good,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hx
    obtain ⟨l,u⟩ := piece hx.1.1 hx.1.2 (hx.1.2.trans hn)
    obtain ⟨l',u'⟩ := ih hx.2
    rw [weight,logs,mass,tally]
    push_cast
    constructor
    · linear_combination (a:ℝ) * l + l'
    · linear_combination (a:ℝ) * u + u'
private def posL : List (ℕ × ℕ) := [(1, 9999999999), (6, 1666666667), (10, 1000000000), (14, 714285714), (15, 666666667), (21, 476190476), (22, 376392832), (25, 4631724), (26, 384615385), (32, 40532561), (33, 303030303), (34, 255969354), (35, 105342997), (38, 209828220), (39, 78072190), (44, 39076311), (46, 167619480), (48, 79491), (49, 28755500), (51, 60357125), (55, 104890956), (56, 3067472), (57, 133270388), (58, 45444647), (60, 51695019), (62, 59948827), (63, 6523492), (64, 6440729), (69, 12673563), (74, 47503802), (84, 70289390), (85, 27389736), (86, 36814310), (91, 4361385), (95, 9828435), (97, 1918308), (100, 4601455), (101, 17307174), (106, 26730809), (111, 27634437), (115, 60726960), (119, 36515305), (126, 5013886), (129, 3864152), (131, 5854346), (132, 2243332), (133, 13523783), (136, 9537073), (139, 2655922), (142, 12974024), (144, 598950), (146, 19800684), (150, 6458425), (151, 3974411), (155, 5906454), (160, 26517009), (161, 7427054), (166, 16209412), (167, 1837348), (173, 7198957), (180, 26925416), (194, 2018362), (197, 1363922), (203, 9502437), (209, 11500421), (210, 30260580), (218, 6356079), (219, 12420139), (223, 9390390), (225, 18244525), (235, 24912691), (236, 9772715), (242, 7104784), (245, 17017037), (247, 8992739), (252, 1646112), (258, 12961686), (259, 1589399)]
private def negL : List (ℕ × ℕ) := [(2, 5000000000), (3, 3333333333), (5, 2000000000), (7, 1428571429), (11, 909090909), (13, 769230769), (16, 81065122), (17, 511938709), (19, 526315789), (23, 360027926), (24, 4824713), (28, 162014318), (29, 188399968), (30, 513544697), (31, 148182551), (37, 99648781), (40, 25457195), (42, 270664473), (43, 200746329), (45, 102081313), (47, 102897760), (50, 2315862), (52, 29649801), (53, 53461617), (59, 54626790), (61, 10579710), (66, 112962852), (67, 11514163), (70, 85592839), (71, 25948048), (72, 46953827), (73, 67815885), (76, 3322836), (78, 44342499), (79, 1055540), (81, 11718906), (82, 14785314), (83, 32418823), (89, 5714940), (93, 23623546), (98, 61871890), (104, 13928603), (105, 36217124), (109, 12186854), (110, 48730968), (114, 48858636), (127, 5009416), (130, 15493859), (141, 4863492), (154, 10388017), (177, 5370948), (192, 1563693), (193, 1374949), (199, 15390524), (202, 2071452), (206, 21946836), (213, 8346087), (230, 1487654), (231, 12984780), (238, 10879446), (241, 21859141)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem testL : ((List.range 3200).all fun n =>
  decide (remSum (n+1) negL + 0 ≤ remSum (n+1) posL + 10000000177)) = true := by
  decide +kernel
private def posU : List (ℕ × ℕ) := [(2, 5000000000), (3, 3333333333), (5, 2000000000), (7, 1428571429), (11, 909090909), (13, 572286819), (17, 588235294), (19, 431018546), (20, 18135652), (23, 259915473), (24, 167581005), (29, 299735499), (30, 376922351), (31, 115548960), (37, 27450550), (41, 213609594), (42, 172233350), (43, 51441050), (44, 34046911), (45, 98530157), (47, 15600328), (50, 511848), (53, 18715337), (56, 5078736), (59, 75116798), (61, 30373600), (63, 4661202), (66, 50322343), (67, 27227133), (68, 32319503), (70, 106281838), (72, 19515677), (73, 17646747), (76, 27485115), (78, 14815088), (79, 10896920), (81, 26738732), (97, 8933529), (99, 3025610), (100, 6916669), (102, 33001272), (104, 1864241), (105, 40191704), (110, 17161529), (112, 10720068), (113, 95218), (114, 29234653), (116, 9318615), (117, 15249200), (118, 9703699), (119, 5474521), (138, 7810457), (142, 131278), (144, 9572036), (147, 14670754), (149, 14043798), (151, 10295515), (154, 11138811), (160, 6327283), (165, 10155817), (166, 9977584), (167, 1637365), (170, 8778805), (174, 22820696), (175, 10771713), (178, 31043988), (179, 15376529), (188, 3774998), (189, 20266368), (190, 28060656), (192, 2476226), (206, 14260067), (207, 5483395), (213, 20711180), (223, 15430427), (227, 10043297), (229, 8673651), (230, 3583557), (238, 6679602), (245, 16029495), (250, 1774739), (254, 5332761), (256, 1018528), (257, 3301272), (258, 4019049), (260, 1001690)]
private def negU : List (ℕ × ℕ) := [(1, 9999999992), (6, 1666666667), (10, 1000000000), (14, 531409189), (15, 666666667), (21, 407241211), (22, 454545455), (26, 286143409), (28, 91438263), (32, 8148223), (33, 100644685), (34, 294117647), (35, 285714286), (38, 144451960), (39, 29630177), (40, 9067826), (46, 89607439), (48, 29471296), (51, 66002544), (55, 67068889), (57, 101348869), (58, 149867750), (65, 7040890), (77, 32727304), (80, 9353559), (82, 58063344), (83, 5653942), (85, 34609864), (87, 45641392), (88, 4707986), (89, 17329751), (90, 54627867), (93, 18533492), (94, 31287012), (95, 65017259), (96, 22411749), (98, 15153641), (106, 7803828), (108, 10997524), (109, 16544466), (115, 1950287), (123, 23916157), (133, 12330358), (140, 1187909), (155, 11232208), (163, 2858331), (164, 6561760), (177, 49314052), (194, 2145270), (199, 925699), (203, 14390278), (210, 32860241), (217, 2702793), (221, 24649993), (222, 4575092)]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem testU : ((List.range 3200).all fun n =>
  decide (remSum (n+1) negU + 9999999128 ≤ remSum (n+1) posU + 0)) = true := by
  decide +kernel
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
private lemma sharpL (n : ℕ) (hn : 260 ≤ n) :
    0.959 * n - 51 * (Real.log n + 1) ≤ ψ n := by
  have gposL : good posL = true := by decide +kernel
  have wposL : weight posL = 17737264251 := by decide +kernel
  have mposL : mass posL = 257163710511 := by decide +kernel
  have tposL : tally posL = 2159858774807986 := by decide +kernel
  have gnegL : good negL = true := by decide +kernel
  have wnegL : weight negL = 17737264251 := by decide +kernel
  have mnegL : mass negL = 247640213277 := by decide +kernel
  have tnegL : tally negL = 3077262547984958 := by decide +kernel
  have he : weight posL = weight negL := wposL.trans wnegL.symm
  have l := (logs_bounds hn posL gposL).1
  have r := (logs_bounds hn negL gnegL).2
  have hh := weighted_upper n posL negL gposL gnegL he
    0 10000000177 237640213100 testL (by rw [mnegL])
  rw [wposL, mposL, tposL] at l
  rw [wnegL, mnegL, tnegL] at r
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have hu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn'
  have hd := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hn'
  push_cast at hh l r
  linarith only [l,r,hh,hl,hn',hu,hd]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2500000 in
private lemma sharpU (n : ℕ) (hn : 260 ≤ n) :
    ψ n ≤ 1.039 * n + 51 * (Real.log n + 1) := by
  have gposU : good posU = true := by decide +kernel
  have wposU : weight posU = 17128357742 := by decide +kernel
  have mposU : mass posU = 255139872568 := by decide +kernel
  have tposU : tally posU = 2913950601578971 := by decide +kernel
  have gnegU : good negU = true := by decide +kernel
  have wnegU : weight negU = 17128357742 := by decide +kernel
  have mnegU : mass negU = 209136221958 := by decide +kernel
  have tnegU : tally negU = 1940990931108779 := by decide +kernel
  have he : weight posU = weight negU := wposU.trans wnegU.symm
  have l := (logs_bounds hn posU gposU).1
  have r := (logs_bounds hn negU gnegU).2
  have hh := weighted_upper n posU negU gposU gnegU he
    9999999128 0 219136221086 testU (by rw [mnegU])
  rw [wposU, mposU, tposU] at l
  rw [wnegU, mnegU, tnegU] at r
  have hn' : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hl := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have hu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hn'
  have hd := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hn'
  push_cast at hh l r
  linarith only [l,r,hh,hl,hn',hu,hd]

private def MatchAll (n m k : ℕ) : Prop :=
  ∀ q : ℕ, IsPrimePow q → (n/q < (n+k)/q ↔ m/q < (m+k)/q)

private lemma between {x k : ℕ} (h : ψ x < ψ (↑(x+k) : ℝ)) :
    ∃ q : ℕ, IsPrimePow q ∧ x < q ∧ q ≤ x+k := by
  by_contra! hn
  apply h.ne
  rw [psi_eq_sum_Icc,psi_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast]
  apply Finset.sum_subset
  · exact fun d hd => mem_Icc.mpr ⟨Nat.zero_le _, le_trans (mem_Icc.mp hd).2 (by omega)⟩
  intro d hd he
  apply vonMangoldt_eq_zero_iff.mpr
  simp only [mem_Icc,zero_le,true_and] at hd he
  exact fun hh => (hn d hh (by omega)).not_ge hd

private lemma no_after {n m k : ℕ} (h : MatchAll n m k) (hnm : n+k ≤ m)
    (ex : ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k) : False := by
  obtain ⟨q,hq,hl,hr⟩ := ex
  have hp := h q hq
  rw [Nat.div_eq_of_lt hl,Nat.div_eq_of_lt (show n+k < q by omega)] at hp
  have t : 1 ≤ (m+k)/q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  exact Nat.not_lt_zero _ (hp.mpr t)

private lemma lcmInterval_pos (a k : ℕ) : 0 < Finset.lcmInterval a k := by
  unfold Finset.lcmInterval
  apply Nat.pos_of_ne_zero
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨x, hx, hx0⟩
  simp only [mem_Ioc] at hx
  have hx0' : x = 0 := hx0
  omega

private lemma prime_pow_dvd_lcmInterval_iff {a k p s : ℕ} (hp : p.Prime) :
    p ^ s ∣ Finset.lcmInterval a k ↔ (s = 0 ∨ ∃ i ∈ Ioc 0 k, p ^ s ∣ a + i) := by
  constructor
  · intro hd
    by_cases hs0 : s = 0
    · exact Or.inl hs0
    · right
      have hpos : 0 < Finset.lcmInterval a k := lcmInterval_pos a k
      have hs_le : s ≤ (Finset.lcmInterval a k).factorization p :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp hd
      by_contra hno
      push Not at hno
      have hall : ∀ x ∈ Ioc a (a + k), x.factorization p ≤ s - 1 := by
        intro x hx
        simp only [mem_Ioc] at hx
        have hnd : ¬ p ^ s ∣ x := by
          have hx_eq : x = a + (x - a) := by omega
          rw [hx_eq]
          exact hno (x - a) (mem_Ioc.mpr ⟨by omega, by omega⟩)
        have hlt : ¬ s ≤ x.factorization p := fun hle =>
          hnd ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hle)
        omega
      have hsupp : (Finset.lcmInterval a k).factorization p ≤ s - 1 := by
        have hbound : ∀ T : Finset ℕ, (∀ x ∈ T, 0 < x ∧ x.factorization p ≤ s - 1) →
            (T.lcm id).factorization p ≤ s - 1 := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | @insert x T hxT ih =>
            intro hT
            have hx := hT x (mem_insert_self x T)
            have hT' := ih (fun y hy => hT y (mem_insert_of_mem hy))
            have hTlcm : T.lcm id ≠ 0 := by
              intro h0; rw [Finset.lcm_eq_zero_iff] at h0
              rcases h0 with ⟨y, hy, hy0⟩
              have hy0' : y = 0 := hy0
              have := (hT y (mem_insert_of_mem hy)).1; omega
            have hlcm_eq : GCDMonoid.lcm x (T.lcm id) = Nat.lcm x (T.lcm id) :=
              Nat.dvd_antisymm
                (lcm_dvd (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
                (Nat.lcm_dvd (dvd_lcm_left _ _) (dvd_lcm_right _ _))
            rw [Finset.lcm_insert, id_eq, hlcm_eq, Nat.factorization_lcm (by omega) hTlcm,
                Finsupp.sup_apply]
            exact max_le hx.2 hT'
        exact hbound (Ioc a (a + k)) (fun x hx => ⟨by simp only [mem_Ioc] at hx; omega, hall x hx⟩)
      omega
  · rintro (rfl | ⟨i, hi, hd⟩)
    · exact one_dvd _
    · simp only [mem_Ioc] at hi
      exact dvd_trans hd (Finset.dvd_lcm (mem_Ioc.mpr ⟨by omega, by omega⟩))


private lemma match_iff {x k q : ℕ} (h : IsPrimePow q) :
    (x/q < (x+k)/q ↔ q ∣ Finset.lcmInterval x k) := by
  have hq : 0 < q := h.pos
  obtain ⟨p,s,hp,hs,rfl⟩ := (isPrimePow_nat_iff q).mp h
  rw [prime_pow_dvd_lcmInterval_iff hp, or_iff_right (by omega)]
  constructor
  · intro h
    have h1 := (Nat.div_lt_iff_lt_mul hq).mp h
    have h2 := Nat.div_mul_le_self (x+k) (p^s)
    refine ⟨(x+k)/(p^s)*(p^s)-x, mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [Nat.add_sub_of_le h1.le]
    exact dvd_mul_left _ _
  · rintro ⟨i,hi,hdiv⟩
    obtain ⟨u,hu⟩ := hdiv
    rw [mul_comm] at hu
    simp only [mem_Ioc] at hi
    exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hq).mpr (show x < u*p^s by omega))
      ((Nat.le_div_iff_mul_le hq).mpr (by omega))

private lemma agree {n m k : ℕ} (he : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    MatchAll n m k := by
  intro q h
  rw [match_iff h, match_iff h, he]

-- In the two binomial coefficients all carries above k agree.
private lemma delta {n m k : ℕ} (h : MatchAll n m k) (hnm : n+k ≤ m) :
    chunks m k ≤ ψ k + chunks n k := by
  rw [chunks_sum, chunks_sum, psi_eq_sum_Icc, Nat.floor_natCast]
  have hi : Icc 0 k = (Icc 0 (m+k)).filter (· ≤ k) := by ext; simp; omega
  have hj : Icc 0 (n+k) = (Icc 0 (m+k)).filter (· ≤ n+k) := by ext; simp; omega
  rw [hi,hj,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  by_cases hp : IsPrimePow d
  · by_cases hk : d ≤ k
    · rw [if_pos hk, if_pos (show d ≤ n+k by omega)]
      exact le_add_of_le_of_nonneg (mul_le_of_le_one_right vonMangoldt_nonneg (carry m k d).2)
        (mul_nonneg vonMangoldt_nonneg (carry n k d).1)
    rw [if_neg hk,zero_add,Nat.div_eq_of_lt (show k < d by omega), Nat.cast_zero,sub_zero,sub_zero]
    by_cases hm : m/d < (m+k)/d
    · have hn := (h d hp).mpr hm
      have hd' : d ≤ n+k := by
        by_contra! hd'
        rw [Nat.div_eq_of_lt hd'] at hn
        exact Nat.not_lt_zero _ hn
      rw [if_pos hd']
      apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
      have he := (carry m k d).2
      rw [Nat.div_eq_of_lt (show k < d by omega), Nat.cast_zero, sub_zero] at he
      exact he.trans (by rw [le_sub_iff_add_le]; exact_mod_cast (show 1+n/d ≤ (n+k)/d by omega))
    have he : (m+k)/d = m/d := le_antisymm (by omega) (Nat.div_le_div_right (by omega))
    rw [he,sub_self,mul_zero]
    split
    · apply mul_nonneg vonMangoldt_nonneg
      exact sub_nonneg.mpr (by exact_mod_cast Nat.div_le_div_right (by omega : n ≤ n+k) (c:=d))
    · exact le_rfl
  simp [vonMangoldt_eq_zero_iff.mpr hp]

private lemma factorial_diff {n m k : ℕ} (h : MatchAll n m k) (hnm : n+k ≤ m) (hk : 0 < k) :
    (k:ℝ) * (Real.log m - Real.log (n+k:ℕ)) ≤ ψ k := by
  have hpos : 0 < m := by omega
  have hl : (k:ℝ) * Real.log m ≤ F (m+k) - F m := by
    clear hk h hnm
    induction k with
    | zero => simp
    | succ k ih =>
      have h : Real.log m ≤ Real.log (m+k+1 : ℕ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show m ≤ m+k+1 by omega))
      have he : F (m+(k+1)) = Real.log (m+k+1 : ℕ) + F (m+k) := by
        unfold F
        rw [← Nat.add_assoc,Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      rw [he,Nat.cast_succ]
      linarith
  have hu : F (n+k)-F n ≤ k*Real.log (n+k:ℕ) := by
    clear hk h hnm hl
    induction k with
    | zero => simp
    | succ k ih =>
      have he : F (n+(k+1)) = F (n+k) + Real.log (n+k+1:ℕ) := by
        unfold F
        rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity),add_comm]
      rw [he,← Nat.add_assoc,Nat.cast_succ k]
      have hle : (k:ℝ)*Real.log (n+k:ℕ) ≤ k*Real.log (n+k+1:ℕ) := by
        by_cases hz : k = 0
        · simp [hz]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (n+k))
      linarith
  have hd := delta h hnm
  unfold chunks at hd
  linarith

private lemma log_large (x : ℕ) (hx : 0 < x) :
    Real.log x ≤ 11 + x/(65536:ℝ) := by
  have hx' : 0 < (x:ℝ) := by positivity
  have t := Real.log_le_sub_one_of_pos (show (0:ℝ) < x / 65536 by positivity)
  rw [Real.log_div hx'.ne' (by norm_num)] at t
  have hw := Real.log_le_log (show (0:ℝ) < 65536 by norm_num) (show (65536:ℝ) ≤ 2^16 by norm_num)
  rw [Real.log_pow] at hw
  push_cast at hw
  linarith [Real.log_two_lt_d9]

private lemma close {n m k : ℕ} (h : MatchAll n m k) (hnm : n+k ≤ m) (hk : 8016 ≤ k) :
    5*m < 16*(n+k) := by
  by_contra! hn
  have hm : 0 < m := by omega
  have hpos : 0 < n+k := by omega
  have ht : (16:ℝ)/5 ≤ (m:ℝ)/(n+k:ℕ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity), mul_comm (m:ℝ)]
    exact_mod_cast hn
  have hlog := Real.log_le_log (by norm_num) ht
  rw [Real.log_div (show (m:ℝ) ≠ 0 by positivity) (by positivity)] at hlog
  have t : (2:ℝ)^166 ≤ (16/5)^100 := by norm_num
  have hr := Real.log_le_log (by positivity) t
  rw [Real.log_pow,Real.log_pow] at hr
  push_cast at hr
  have hl : (1.14:ℝ) ≤ Real.log m - Real.log (n+k:ℕ) := by linarith [Real.log_two_gt_d9]
  have hk' : (8016:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [hk',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k),factorial_diff h hnm (by omega),
    sharpU k (by omega),log_large k (by omega)]

private lemma small_ratio {n m k : ℕ} (h : MatchAll n m k) (hnm : n+k ≤ m) (hk : 8016 ≤ k) :
    5*k < m := by
  by_contra! hm
  apply no_after h hnm
  apply between
  have h₁ := sharpU m (by omega)
  have h₂ := sharpL (m+k) (by omega)
  have h₃ := log_large m (by omega)
  have h₄ := log_large (m+k) (by omega)
  have h₅ : (m:ℝ) ≤ 5*k := by exact_mod_cast hm
  have h₆ : (8016:ℝ) ≤ k := by exact_mod_cast hk
  push_cast at *
  linarith
private def wheel : ℕ := 0x3a97b78685cfd919a316c403387cc66f261b5216de1cf8d3b2c79caf59d6e115d3801da3697eb0891c96479e5395c55df0d1ae4e0da943014f593b99406b1d059c48f9cb9e6c0743b257bcf415a82e101b8d8bfc457aa890d6f764ac7c792bb3fda76da4d8609039275b565dd17c2f5409b6bee3be39d6008ea4c04c5427ac33c9dc596f9ea8e16db149ce04c1cd55827c13e3169f946d607a4fd8180b3791961b0f1aeb081593b48ed9fe021cd0c6740ab025a9349a5bd0180d479013526743597c3e585febdfd695e899d8b109aeae17c350573d8c1bcee584d83cbba21d22231a87a312ec3166f748f884d79d2906f2e3ef1df88ec1e44c04f098ba2c304f46bd832dd0a11a691a0400cd90a8700f52ca75d98dabf0102200be207b722059c46724feb4d0a91d485162e78afdbfacc45d39b31969de27d7361b6770e7e54655cc42bde25e5737e83bdb1bd3b27557fe11f5900bad8f475c3d47cc91298034a8887d401b2c32bdbd40a852fbe21f00bc27a1695c1e846ecd04c9c0c572c7e6bf341a9e886ace7dd41af05a22fa02bf891a8b22eea1a5622844f43fec1023958b4bdbd123f130cf67bf7d96cc6cc087375424da0b9b4a359ccdfd9ed2755a82e8a1911b9a0a88c248010c9dccdd3d9960e9d302dc6dc6a333383c1bde0759795fa9b7e2d58e35ad5f986652de6387075bfab7c6f2fd725e68f8be7df4d014fd18bb69a204dd9dbb3fae4f0b47a17eddb35f6fe07fb99f874e37a3faf0774c18528fb38a6b54f036c8ca4371e700b95d01e5d4292ea75b525dfec1e4794adfe72556c44297820afceee3aa58e4585b7576363c00c7e276f65dd7616d81eb12ae39ff212d4feaa307f1f41c0f8e9149320551f729e66c0dd2e7e88b29cca668ee4dbac5727ba7d3ffb12a9b47b974e45ec01a6217c951f571b90c54e21f19c857630fb59084eb37dc6713b14bcbae15866051eabfbe04118bb486f1b6e336dfe034b29497826bb884c502684b2dad7928cb3ab2d11ff788cce851a17d8d7a11606be6e00a995997c664ddbc846f55e66720c499ebab1d01d23e4472766a2db9f4fe0df0b02f359a6f0fcb95cfaa3bac01ef0f2f36e05725b6b801ab3e963ee215ae039ff5fb8d38b4a1eb0ce37556ba82e73fd10379ed85d10304c4dd6c8a922200a02e89b14037ce0c328704f5cd57192c32b62e24c51f1f42ccc8fd31cefb205a026b763a342eb3ffedb97d27994d440bd98880c88c2f7dab7287d7691a67ba86fe66415808ee19331edff422fc9627410b8eeb67ad49f75d0a25df32415b8dbc606c7f18ae28ec96d13d95ee9dcbdd4a1f4930d26c065b4f4b3e45282a4651886be6c222703fb21364b9eee0322455d0e2d85a28fe49bbdcb8fe777beab33d2e3e752d60b4a8f9f9f0fada1f0ff3e04ae1bed86059fa5a09932fc904d3f52116883b423090cc9f3e41f418e32256c0c379c0b8c382a37688323482fbe877e89657e025b00e70800cdccefcb390eb7fac909000bee7f2bbadc02bf60d107e83c6bd1d92ad0826ce7e93372421335580c1415570212b32f59798ae242fbffe7e9e78f2a6e2b086097dfc86ffd0c3be6c8ecbb1cc62f95415d27ef18671046082bec65e58fcf1f0948667f4f5a2a2aca03a1873d55f6c15b51ffb253b46dc429276de12efa01b7487ccc6a8e91c2e9b0da4c8521ec7461c96ad281a5d0770c5b7f5646a7c1f336502ae42d684cb905c8d4e4281b78cad8969895e9566ef2124912d2ee142474eecf74c0229e567bf2b96c09ff917f4588ace6285ec6e8ec4aa27e97a98cf106416ff46c3656ca5145fe0045326465611d61d9ea0af5b57ce6bd24eb6fcad241c1b71f1f0be63dabe1ba51ca82df5c8f7fc1823057783d8c5c9c6577d1d1eaa30a3ea12b13732eb8e20e39fbee79c8448d5120a2c4ff716ca1249b439c32084824c480cdad2f11511414a349388648e6a7ddc31134f7e3fa1cf6cdaf61e68ec0e580176503fbbd46bc9d962adbfe172165df85fd14f1c82ae60d4d3bb362785db48203e8946a5b4eb79d2dc729151c5bee337771ead1083d7c4dcea8ef013b1fe0da2e4e8ec663440b70a71975723981a6a26c0715aa67f6f1900dc2b12c03631bbab6d1f3c2122818dbeda0dbf85fc80070695b9b1767753633b9c6fd71b85b74ae6e4ab5b0262d9553f9fc51ea80a89b6baa3af6bbe90e9dfc13e49c53fa8eed83179ec4736f7f3edd29ffa5bff32d684a46185afec3e874f8cb20bbc3e10a6b17f9214ae6f84c3f88a5eba4ee786b2e75568d330a4cf6ed18689a19d9d30c5bcf7f3bb2ccddc331213aceb6471cebfa9881f403ef67f4afbe16147807f6d6943b5c6494e1322438e5e21499f6ff96c5675ce89e1f212c915812927b2cbab3fec03814c0ab6ebdbc9c4356e444e27faaf6c6797ba33bb4ee79db5fc967279343bb8f0921ccc03b9b67f6af40e0f4a13e377505e8bbf01ce139355e0490a96f2a3b9f755e9e4dd94e7d6b1693141824683fdb92dfeecc9d5beb7b9d6f8afefd528dfc9f4a211e73e7223a0ab91321d6f0fd2bd92785adbafc280a5793a8cb35cc5519b3cdc8d5bd1df6e2606c39ff4735f55a72df8c7d18688f3d534b65e60eb78ed6664e6d3e56347193634d25ea7ff0024b92d3f6b895e1cb90bd1ab3c8717f7928afa75d955030522503b8353c4d448e4c8b0b193da38867f855b4aa99bb303603dacb6b4c2d7b5a95564998c223f1b8f04058a8c12a4de2e888b340deda6197cf0ceebcc28619e28e7f8a3e88a2e859a3b33b0a98c4658d35d40618f893c656733ab1dd664a365900e2f9872f609f556a533534b287d4b34d47e0b88274aa2cf9ed845acc210a639f9bd3a353063f8133aacceba14b146bfe8391636c5cbabfb3f3508cc5ff10cdccebb0eb908eb4432d201700d04a5ff541906c040b5cd382e766c08bf606d58f620db7919f32bd4b0e909c1b3421a3962b755144843783c7c0ffc20df3c87425903fdccd7ba5e5a28998ed4a43795073563d34516e28afca7f2b11ed7d82cb34073325b7d2c4cdf362fcb64fda0477fe94a059c77b8a212f11c786618a268ec613d3eea9cbcd624247b414167257903d7bc507a091db46f35c7f503ef3c611b2d03a00e9cd763f8b6a5504b4b72b9eaea7a6393cbc47315b9ed92f971cf7115ea134c570ca93a178ac400d25d54025827dce2cd8d48b61b4f83339f1627b715c9b5937ec7848a21138db3c65de00fd30202c482ec563c0ec1626417f7e0f6b72825eeef9b71ef62fe2e45f50ce9c77c10f8967e31729cc4fc7e96e8997487e6f8c303627425a1ac55c0e1a26818ee2c82abe030c67b580c2dc3380adb889dc6d4f8e36acd172998d201e8901d811851138460c899647854e9da8fe30ef6d32c88fcb32ab5f617c6b93c78c4427d445758537377ce82edb3d45dc707ca733eda1c74277b8f74bbeeefa2d2ce4c67585cec2c6db11a56b6eba3e7d6517439b7af27c168c38ac03dc688487b228dcfb85f1032f565ce6a37067110c9fb3dc142df5b9dc152cdd203d0ce53f03bf7da00160a42df8643cffc13a814c22c095a8708d55701f39cbac939765bc4278dc7d0826936d6fefd1d2a7cb066593438f049cae5702a2594806562cb5195d5e5ccb874f4a897053d840c3615c4d52917794b32b4c5b1dc08f2a7234abd3e945d7b80c4f7e5febaa320951faae6935e3312c695d257f9ceebfd19da7361f3f97ba07ac2e1eadf5bd51274f1e4a02aa59c6e783dbeb523fb65c7b21bfcd5152d31e519c4293f18699ed78fab9cae601a42e4b6adbc6885024349177aaad4a477781407558af01af2ac5a513c48c82bf51c6cb93da2e213239d009fb4109cc96619f1ff0ccb2a2449e741652bf1767914d4686f7aaf5593be15a783668808d73121897d6a8e4eaace0127071865f2758960ae9543633ca32fa0c4260275d7e8131d2640d091ac13a0b7a747d3520be9b81226761649f959c0f188d9f5f58fdb80dfa4f2e439e78eb9dc67bc148b3bd091be1791cbc85c0adc6fa6809021e8e0cbd2b23e893cdcd84fbc2b87c9dbfc413a3cdc55b4f3ed17302423112df9f09d8daed83177f06e9279d2e041774c4233cb9419d35b587ebc7fdc44302b49bba22b85646721532c34b884e284b173a5c9cc7b7ef7978770d8c5acb358c7fbc7281b57e8dff74d68dd9e8cfef5b0c9d46c85e3169daddb82e0eb36b16a294a5db9d38b44bd2e661bb1a51e09cd4916d375b277ee5e27b97384c4374dd67d3a062dc7eee0a12b8ed7f8e7413028203999444c62c92b9a4d824e9d26ff6002feb6267e907e7ba3d1ce3379ccbd3c66346b62a51fb6898862833eb815008474441fb9f6119d32f7f31e021fad4fca59d255d8de3011d70966ec85a8d945764476ece2a74d1144bf2257bac73c195fa5074d3f418469e53dc89fc5bad870905749cd8c045feed77993efcba9bb802a26e7037c69af77e7289229d9ac80570a25949535151042e4be279f5d1ecd24938cfe08bbd9fc132e9e9117f58a61ea00baa01040eb273a8307db55f99312b994e348870ef52d2d9c829fa8a213a7eb9de9c80c418b13fba6a70e56ff53a25c2ced92f003e123d66f2fcc4eabb15ebb5e9a3c4839b095acacd1de1934b8b59809550193ad9af788d1c8b623b49f7bb5bd219ecd928cdd30cd9db43ffe4b032cfa00573f678e46e72ad4224d7184f4b513a0f893ab98ea30a11ac77d59627f0fff0c92ac6386761c44df32062d70bf616ab2c57dad166b37e15ba97784fb643e943a6a64698742ca65f732b94bc339d30f48a7834b8cd68ee1689314c6da465bb4e72f306e68d5881aa59c1a986d576483b238879bc513ac44eb2ad52cf42ff9531cdd7abdfcd519f7aa6515eabb2a3790f92995fd4b01f9ade08ad0ade816b23985f908024f2d8f9eeadae2a17688e2456ec37400e46526e4ae7fe4fb0f5aba58d5272eaad67429b25195a0f42fea418d76778f4edee3ff9d1732682d820e35e99d8bbfe15366ace4e7e3826de184924dd81b9fd404e3b851285cd373ef68a0a851c411f5fe9dcdd04bcdbdd823dcc193fb22174447d07b160d9213214d306a6a8531f3b74f4018f0654e7bc198ba1e71156033a9ee96e7adbb276550d7e375fce928e2cbb11e56859ef619c17ef0d6ccce00ba2db8698a4660378fa6ed1f8bdd6c983c27a63db1f4fb055e5354e9f724115dd7d11efa936b00dce59fef13c659d4d237bec871fe6fb10e2b11431daa689dfe701ba5840082e8047474c9e3479a66f0e93baf8a6b5394b45c6e7f754b43ba49ef2b22f91ef68d4c73111e109a8ad501b6cd957b4f4b73600d99bf126a889cffb3395656b8126951dc61d3c088dd3ca11f062f3c11283d68561b1aa10b7aa6df5ad0312e8f7e5579a95984e01860c176644b4165d6b7eb8859a131ae48653c846615aefb80117b43d2713fec683d817e6219c2301553546bcf893ced10ad0043b16b0eab7a126029dfa08f8f50a4b82b23a49719567cabf995fbc89cf9f9a5f7fe30981c9d0c63125d56f23fbbd11817950de1d9c8f25bedf409f8fab18e539c20b55db1750bd85500669ef7e5735ab049e3d5e596115a6e6cd42e4ea35f8900277a78eca73552e89fe870b49cd0d98f2587204aa46f5692eab427e8edaf6a89ab6a968edaea4675c8a02add2b0e8f8bcb279237d7943c215170aae2da75c0d1ab6d1bff8304863b012b0f624f82c4213dc68313cc55e6bce5b56a02358558df8f5aa298bf974f4f16ad31d39e6ba77e79e36af4e81c180195cd6419f6cb0b603e42e75b9b6563e3e3cf3512224aea395e6f8aca6cb5bda2e526d7d46132b88fc65523ac6fadb241045d984d59d5a98dbbfdf4e995d28b650bfc1b6094059ce839ad30cbb320ac998a35bdf54f0f9356fd40cd5e3a3859de55c7f3291564f107bbaecfcfde1b7d250847668e5b568df4efa4db62265627c5849cddaabee6c49e30f69a1b75cfd43f5a412c383c535187c817b5f67886d64f6e4258b22995cf1fbcdb62a2f8ad888151a667b6c723f60476c7a1dfed345417480b99345d271c9244e9d3dc99a6bd01c173a2ea865bdb3054ed544230269a2c8bae9df44c00121995842995e6d56e97dc1ec56c34e6f3e6bd0296594fe16641b0440d5ffd1cefb6e68c3e0506b6abf189ba59402d6cbfbad6921e690b6222f9855e66b9f3e5ad7e1de80a35ea3a536400023e3f26441fc9b3342d42405a999af82288e730eaa416a237152e02c465238111d39b2af34f691b7f2c7f5a478bdb6e294bc6bc7b9cd1d050fe2119138192ec763cafd0c9c1bd3b55a5cbb57dfb165fb8871c21194086c2e1fd50c915f05d5084fae5daad389d9403638ffee99dafe002a154ef7d47ef4e79811653dc85576f72b0135306ae270aeae8bc82aeb8c14b8814032509f5c2f764236681db9cf4bbc9a1d7b5f73d72ee637730161ff694755d43857af3a394d85d6d6938ef76a84a22c01e2eb09a25215f0d94865a6e80768cb7a1d48a28abe5667e8c1ecb7386f2e1edcad6d631759bc5d8b70c5cced4a977375cd289c04ad6a7a84aed720384fb183696c3cbd3f1b0132b28f1de51d025bc67bb4a439a6e2016fe94a80152647725fea20466e791398456e6a087d5ef863fd51db3d2d0c80c788a96fba7451f507f9c5e10093064700b114f8815d67487a3de432391b5651e6f5e008c6b88278ae29024db0ea6722456caef16d7b8e27cff2aa85ed23a2d38be7b41a436288826147376bf51cf737d67a67118feab632a297b59ec9a49dc9c502a98e433bd70b4a4d45255fe3e36c306dd58bfa542f20af9beb4a8cbba69f6a336d0779722d2ede4deb958091d80cf40c009bb03d157af42989b20544713d8c5138f1367fec51666952ac4e8007f463028bdd2fb4fedaa4bf341df66c8924612d8089b3c65df941b02ba79e5d62848375f7aa96792c5cdf6e24136d35b810bf34a01823db9598d9619eff062ae39644c15b5606ae5234822fc18591e7fcf3504835d655572e8e102e27e47f4c3b5982071161d947af58a64ac468c42177a59f13add72903dd8c9c5409ecf2a0a0250037a2f8acf5ea40e8bec09b78c6c8113f2de983eec80406353e071c9648891fa302dc7e8e287f1247a11e12b752384a94a4f462d9171197645e6412ddf9f6f06513e96bc9df5f7873d2a73911213d5ab370f183cd7310c6cfa7c5834505ba706f30ae13373d8b523917e2a3281699bda754fd3dd1a5f1c6c4469a2eb56c30004d999063e16e10a1360d5e7392c14fc83820aefcbd806fd85588ae08c5f2676ab6368b3ec63998f68f63b1d7990a11a6f55b629bb771bb494accb4a9a0a43331023db721f03f02a4e5041ae1b1bac4e6c820c8db365d56aedb5f3b593a95e6bcb16c9bb0d196d9946b0e38c90c31acec6b799400747ae6e3cec4d50a1a964ced7eeba0e8f2a2d30491d82d529118360cfd959d6ef0868d87435fbeca063794ce9d01396255ba25571c465d474442e36e3d25534caa940584ef207858b5ec94aa16b400191c2cfefd35cf4c8e7fac95c243cc80f013a6efe48e4d3758b5c923ec3ee3803c19c9e60e4e7b9786ea66bc3ca35cd89c80217f343afd04d3c4e13498d556c9ef86ec0ba16bfe17fa8eb5d32da6f4edd8b543382af653598e64c421ce3103948bffed35ff0d96cd9102fb5192cde576c9e2bf25a08cfed20210eb41edd338b423f3d658a5c06306d5ab4447ba16f0d12e407c57a9e29ecee88207e75dc2d60052f4abce3f3d81ec5fac1b9b39212c837c7715044053592e151d5a7197a8ef08edaa5b7f89ce146824a9257e31317e3686c0c5d60e06351fc11928b9bf4d2055b3ad525d503e77299316ea294d552ff59347a7ee820a12a8b73392a95383a44421456f5ba0efc4aa81a90c3752f24efa66534adb5e67218c3d5513e33cf3a6ad694432384e5f36875c37343d3812670a01b993325c734ebffb12d569e3bf42e8f7e56624d70a7e05d8c914c1dbd1d87e84c915b21ee0a6a44752ee932743650c7d2c1141e946ae2f42c7b2ff9cbd34514179c5dd4424077b263b70f3f992b495108910ac74a2c04a47251c8d0e76d81678e5dac0d9848228a30eeb5b78f7ea34d04700c535209aaf2df4d6f7e18b80e70b0b066ea648d277956c9c6a6266edafd0e1b16db046458ad47ca759905c7a7b1373db77e1fbb55984b4266c6f9ab6d2a3dfb1ca2fbe00c1555ad7e0945490c1ae7842e56ac200dbce77aa11b253390ce770f85584e57aab19d1ef0d331ff26b8c5b2f1b0aaedc5b434cbc447b8a75681a4892aa390d81a1f6ae9b9795b00d9311f933986c0f5f50882672f0838f7312780dbdd880a586db039fb1a1a6c01855603d8686a1a058df405d56083175e01d280b3143e28782809255ce237d725fdfa9555d30f7b2749b00ecf101425b622084a4966289c72b0d84c768362c8920def49af1a7749a9a5d011cb5e9b620c53060fa3d2530484140297a4f2c4d1d6b66407026e6cbe42137d01a211193fe6ae896d817fe0102a7ee7374aed9a6a0033a5598b5823bb76f5ce680ab6234ea42947290a7d6dc95600c1c7c3d93078be76af43f80b07c67ee875aeaf59c3abef66c06883dee56950b1bcf058b321bdd554cf4931f0312f2c60c701a2195b5edf5e29ef8db4d13505ab1374efc9478634286dd11f995d971de328f389131886056bf7538d104ebe620bd955061958bcea8cd3046c24724f25c5fdd7314ce67d344fb81926a8fc69828f6623d7410b8833954d0bf0494e3a698fd0fb39ff2f079be3a032276a58b8316a06215ae96068ecbc27d9d9a2fcb7584d8c0dd8449660424d03a091a4f628435b82cfe636b45af068b66631aad1a1001c732d435e48a3613ac51849b4966a98da9b5deb4b21b257bf6c5e0badf5dcd419a76ef730640cb20e1c69cb78628fc64f516911d208796086ef5744767c3ac5ccb4ef1fac2fcd775597f9b8f172b331ec5d7197cc619c6052edbda6cfdcc1849b1eb5ea06f36e37fc911c298c0ec1abc75d718235bf8fae8f32561345bcc459144738768cf73a364e449dde095276aede7ac454c83944a35377eeeb5e373b28ee643ae1c45b51c3aa0e6809c29eb345430cd97d02e1491fec7613850b3b1c48b7b0ae15ec7342faeb48b49e14ebad5d289e297d8031e64b21a38a75af42ada81cd62388b2a0886af02f039c3d48f2d1f9e5d4e2c62c24c6f592a1d51f8139df4a9c79c9d3a08bf1d28a5905bd4a473b1c490a837cfa1a7cbbb47cec6f5c4b063fb701930190d786fc96d649c86bc7d68f158597e37ca36b7da480ebd9e7e028282e993509b64ebd287cbad7553ece56ba41523ca4c014641f3fcfec4ccc54af76408186432686fa1c64b73a072fbfb0f9c6db1d7c90530ffe479731cba6bf9db369f1ad6373d1d87eafcb8493a0977e6d98f799637930a394a13dfe8ec7cd42085ddb26cb99a22d49cceed40076933ee6db306f54606e4b2f596d7b7616909f7f1ed159a8355b530998b5807aacd0c6a3d685edd486017323842cbecc216338f3d9ac19a84a766ecbdce75296db866cad80adc05b574a251f5f892e2989bf924b55651732d8cec66b3cf6de772421d065c1cbe8316cdb9f457d60e6a53b59f9447b84bdb17b47c1905b277c15f0dda92ec4e52da42711efbdb605701e3beb89c20adc7feaed9997e6d5430e48b19d3b119793c075cb17a052a36fcbe5e3491e6e348f28b24fb66d43c903d8721726ab7b5ad7b3cbd12d2e16754fa1a58a2b6e4ddcc07d3b09659fb3029427f4a8c2a817393d07331ba97157a16a4901baf2904c4858ae86366bcf6f2a5e6e68c36645eceeffc35707a4d10f6c28bc7ff2b6bcc0a4dc027b04f048694414a90cfe622d08aec7f82c3c695d96abce3267da7fd60dd60c97d645acfb0085da276f8d26a09399a747262a9a04b97af103f6ab4281addc218d8679d36e6b845d4f9b6dab1699d9e2e33ce6f072f040096b3f8754931340ff81f189b1f84d989472590b576492b611aba0e794885ca34a974325222c86fa294a7443c526356db9880d584939fc903df7cc560eb4b3316fca1e99911c6275255136c80c6406b4e17d58a8530fffb1a565056d58e3df0925d84265242999e06ef8a35c39c621de40cb29324f8965b245f91e9eff040777fd75e3ad938302c0a920db71b7392b0c37f7859cc38109d5c5a2617c5661d53febb090d6517b07d9ac666aa27d4ce9c3c7307772c3d5d50bbe49bf0942245fef906be651c7f84e920a91b803bd5bbc7f2e1cab1dfc77a07bb6ebdfab4ac5d317d72f8702e41066270324a6dfafca16d771a9005ab68006964cad2825ad85695a65bb96765ee3584ee4e777c5f2df87fa51ed94d05df8ffc3e07fccf05f4ad83f750f07f7022f062b6b54fce1bb003760273aa2bffd4763ce482cf9dd25a241f60c12dc273b7584f73a5424a61f8b69ab2886108d4d7e3b10ef0b6e780e46457f7b0b2b3b0498ced992c68968bc0dd963d8776dfd80a99b863f596cab207c5bec9527799f31b4d704cd342be188295f4f615d579e828e0fed01673ba582bc0379ad244b54dcf7c29cad1bca3940f8c894c890ba1e506ca106600b82ee420ded2f5977b4c5663ac37d3142fcf63fcd16b22e19bf97fd2635ff50b65b914ba047236bc03e28868d6aef53eb1b9928554ef7ffa28f9a8da12b84235c1a6622ff1e75e937823e237e6e006ed962f2d620ff57588a1cfd63704d0c883d038d49c55a771b779cb10a66657ef7137f12c2947f938be9b8ce1f49d46e96f27e08f1959b9ee428bbb8e5a6f80b553eea8bed13698571fe105f3c778886fab6f698e30092a279ac0f6ef2e5319e82427562c68532e78fba81d615bf4fdb4af04295cc2eb485b6e1a226ec34ba8e8caf9939e186d095c40531500a4e2c78bb79956e72332a83b9a03d4c158481f38d59cf47d9730fb7a286619b3f8e6a68a140643216d0146c1e965956685514a429af95f07471c043980cd7d4f36231c9b1687f5c5d281a6b1f7647aae9d6df16d2b9559bec1bf14ebab0dbed221d7e9a120fc27801dc4c52a19b1a1534db7d940cd8e37e4371904626837dd01feb7ff2ed6d380717c2699d4c2f06d7340aa69bb66273f9d3735fa832b38d253379eb83dfb53b3969b90e2061624cc2ec45c4a8d4be89add7d6ef11833fd5dc9de8f234c581e7c7456c36c4976946a14f4acdd9ec1415108aec5024893cc6239a5732390a2bbcbeae48912749eeb63a185261cdd10658472da8a1fcba48b461cb660c7d93d0466d97a5b82e42d5727ecdc58ba233935a8f04631a2c5885d58591b135733029ed5d56da0e118705981483acfdca04ffb14a46464749f32462e59c3570f22e4523eada6dbd2a332a9ce71c1d4a9363d6f8958c902f618a3dd5a4897af8df8b8af09e43d413413ce7127a11ce7c549358928713a3a9fad423bb1ae4ba0955a2acab993456b81785cab7254def6ca5d6df553cabe553f0fc7427ee738d5b166b5aae61ab18326eb17692e0df13491c34decf0230d8d06579ca2f6f35ddfd2124278da0ff4fd2b4c377a6a0f3e883d3d18d1b00bc9559b5230aa5ffb2bbcf952ca5fdb06681710c35a6a85e7596611f88a3b0f3f35286637f1f027d8e2def051bf7f652844fd17bfa7e09c0d9910f76efac983eff377f044ef0956552242ad8f20bcabb4c3c4f0a1cb2d1c5d05497df0142604b4d3957547a116ded2ca4c11ec0cb1f775a8444eb5ab8f7a67fe22352b7beebda5c9ad809d5eeca5d65c5f94c96d693a1512626bad807937fb0e4b15590b51b56c4f7ce2f445e2c55d2cf3cd7fddcf365747d5bc92c2dbe03785b43c9261773106b1aabfae5824ea06c0e8b3d897fb10dc47900d39f4e405c4eea7f2a8b9ba3f6a4464963a72f02b19cb0798810150781b06651b96cb98b5d7cda833a14eac18f1c8b7e4d2938c376547aacbbd30c873e68ebd274218f025bf88e41ca421e70872b7f5b93979b88cead734478d4438316f8dcfa9aaecc689fbd40fc80354e5e85f5d072cf0cd8dd3a87de782ca13a87262d66a109bc19677a96716a2995dfa2398ae2bfeb92e228e94f82d480cb81a11284beb3f81c5671143cb89bd20ca4e0c9bfa9534596f868c4994fbb778cd2f9f1536be3a20cd8cb402cafeac6fd84fb09aa556658242521e5a3c934a1db51b37790948e86ef63c912d7b76bde205898e49e22d3740ee4083a1ff0e9c812066725623c7cf361d3371c5994f82ada8c4f8c515291cb78d9efdc91cacdd606168d8bc890403f45952d402ff9ff645c27fe5773da1011d9a6ce03ba1a11316a32620445379c0b09cc76e104ae6d8fbd2ae6b4c19f64a73e259a519a2ee98a8757c68f709a3d9d469e9344b6be56647a91115ec665b32dfcc371248e520154625a9bd963e97d25a00f4ff44e683ede16d903c353fd4d1a71067e021c5fed96187a7e7c0dff0823643dede7a9db7e343b46d871fedace2063548fcfe73bc99a8bdab225bcfce90d5e91e9ca5c24ae00219043a3aaa0ba7174c5d82c536eae9104c7ee9e74ab25f183300446a387be7736f8ee9ac18f47ea01a40b7e160d2c40aec29a107cfc8eb9d063804be2730365ec133158de3adf461eaf147e7706f18fcc90bd7d6d40f54a84af53d2ce1d011e149f617844f1c9faa44d71149ee976cbcc66d26e35211d7b06d4247908c3dde704bb33a4fad2cb17afff442b709f7978049e9a579bd82bdc127382e3b2db51104a767f09ffa78224b29e55d3995384435e660f2bb37415c69b87ac8b9668cd94a1ce2e5e509eb4ea9f796ac3d29f9e56050cc390e793dc3e9cf59be66378e859b14c02d6f09dbe63f38ecb02dc20abea07a87a52dd0f9c7ab035b2d4609a2d9e471845136418eb79fca1bcff0f0336ef6630d6a48ee9dae76d0d1b0481e90a7209747fc9f11d21b5b55204a6ec34607b3e2935b862bf069d361c46bfa6ea95aaa13d89eefd0a0ef217d5a7ddeeca3efe040a49465d9818cfb06dad7f20beab1c1cc630bbc568f6ff115f051fa1bad7eb93dfdca8a870883d908fcd74b683f426092f0f4a59a10e2aeb4eb2bda5151de5f6d740e0f32c07a7ea561e849f9cbebc4b70cf4b03335f0a292a753763c4348ee3091df23325bf00cd0332b3eb777404c357f03ed9003ba88d6f0b50ddef756d385d317d83b4cb17e3d7f9abd45a353442d10ddd94ba3434e4fa22195bda33a766f1608be69d9211233c915bcae28fdb815b0ef8fb1177ca675802188abe9835900f7f762d2fef64044e120ed99e1c79ae0bce6d6a5e45d217dcea6a3af94b0bf4c675dd16194c4065be4df919272c3af05c7ea94a9f4cd450f9cfa1c02e035a04af832cb1d0b08252acf1afb4885101d2d73f49acf3e27ddd5be8639b86b88885bf82bf218d6198218a2a36b8a9a5ae83385d690b3daf750ff75e77634504e72e2e606288733de6ab7ef8be2f9641b15a31ac84b4fe054441d39523bc3ec4e0f3630da352eabb6e823617eb2d8e22b1a49dcc907e18dc11ccdf40536f5c1c41c1ff02860aafd9b1a8f22e8b3670c60f6715f1666e9d3165c3b00b525f733d79b4401fec39927c6a689fdf346b5da87b18b8a8bd15e2ff890783b456daaf0eb2defa49f4626b46bccc743b7a4d105c8aea79c6a02f84fbe7bc6bd4dcb37e8a9a4c7a105d193a6f6c20d66ebd135f2dd20281b9a58e550944cf7fd6a6a476b4583cf355d2456d2d3225e2d763b0c7f772be96ed2ef2ca153a5586c8b038e6e011b59d5c0b60bf9336598dc1117eccc74272fd4564afba0cba1cf4e3df88df7dd81fbad7b464d4ab70e69b51b0c11a249f1b907d6bc264034b2e175343542630790b89724fd98d0ba5c79d43dab0d34655797505da60d55b8e1fd13197184abe73701fcbe2eec59c8befb14e3dbfdbc78c1614c050f99ed3c3f45a5392078aa0c4e6d60a7d6a3f6f8b2860db62f1314eb62f1461aa4c7171a1392dd2a6a913d3f49ad428a6c1418cc21d9054fb8ee48bb486eed80fe0e7f81515eb50728b2256bd959172b3c1690030d2487f567d1e70447f2a82b51edf23384d4ae678d81fd704ced38c575093dfc9ef3f5649af40153ddd1a89fbbc572442d0233479c30a6b1196c0cf69fb1fafef274ece90c423e1ecfb3d2b9e44b7ce4db1b12637e92b9061a087b3462ae88eb47e0df716482dd868eceb97142eef6f72439293cf49f70de84b5457dc6c781ebf36939beeba16f337697700ebef2279f352189732ebc6b81ec94a8fa9ef2a856ac9c8c7f9e8e2dd092147234c12c725de324ccf8fcd5429ad7add0219d0b62640f9f051f79fdff443115d148f4ff5de41df26d66ecd9a75db96366c13d4c8e480b6c076b720f8bcab69e0a6ffe46bb830cc98e0bee0725a90fa2b347aa99d4faab8773dc35745580e161c3be788146cc1244663c5eaec0d3a75ab250bd66b7c7e1125038d65879e04d2c5f1fe94042c4813919e1c9dac5d8b548013b8b4536f09cbcfd1b615d781bbc103e1052ebb948d866acf6aab22299cf1ba6d4c728c5d059e9125df7be9d0abb838f09cbd8a207170b8d2062d54b31bff8826599cc24bab1ca84c5bd967e475b243d4f88dc2d216bc275cdfe26dc1886e011792bcb5cff66b7a835f56feb7ec0e0d2a1b7a1d67d59da58608f026fafa8a07ad0334c0e842744a3c438bc361ddede19dca08b52fa8c2288b29d749525277768e362e750ff6574c58f48a223094b4064ffa0f579765325e460de23f3d1a5ffa1e3167684ed90ba411e5f899c2968d832a05fb16bb9042c151725d779244a544f467bdcbef4e6678bff702fe3a90379395700bec9c53d3319b4960bd23e747657a44de3c749d9d618d92f91e468c993f51a4ac94d929e7d5b75132ae60c6ba31c73e5306d79dda50f1793b7d9a4ed4f126ce2a356fa5ae7e0ec7bf5c5fb0343ab076df7196824e39e2d453e3a34fcb7af5a3f62342c0244b7ade272da78ea6ad9ec31dd02bcb8b68dd974eb7b0f3ebcd105075fd7af5f06c568c8eea10d5529abe26c7f5a2f4cf224da1fee6a4bbddcfaaa982873f791930f79c66c6759bd28b70f666852acee4aec9a9dfc6f416d63033e0aed10aba90e1ec599fc4b3486ceac94173aadc95046714ae909c06e1a9ae80204d499eac74ff29a8612fbab757101644d5da99adea25ad0eb3de10a4588d2c19f691e363b17f558761caf7cf497785cbbf9cbe2f25c4162d6a760a52d85926115c224338ccf7786cfa390d4e3f8aa33e0f878c32c888fc679d04826198cef385f310071ba28e53c66b51ad2731a6d9783eb1944cc689d75ca2fb39bf475d445e8b2095d9b08ad73391a4bfbe2b0c777fab11c7e8f0d314fa3a39711c82ebff50006358e6060a29234d30d2de52dd989dddff53dac8711e09eacaa45f9e443d6eb2d0e496fe55164087dc6f4d8c137dbe7ab569c3f59a3499a4a874f98e58f65548764b7996d203ae5ae4c9413f3c980d29cc62abe01c4fcfa214281d771d4df242f884e494870e8e5991f8c6ce3c15d5869d7be174f79a3612fdceb21c49cf52677797356b80f4ebc50a314e36be1737bc1f6ca53cb58d1b0539c4051d57b7d8ce0d8a0fe328f2a337b6e18d70e04a2b516a987cf9d1c51d5d3e91a40c1a6af50e9574af22c58104f1f7e9a1be32a3ca005f2ef7893b92bda1df88b6b45cb9183fcfcef7f90fcee599379ee9e99e64c246691a19242d790d671b02cae3cfef74664ed8e2fc3a25f5dadcf980ff7ce089941854ec246aae7b2c0168dddb38bc06b5c0bb3190ca356c12288436565dcda2e2f2169df8ac1a11170ef1ca242bae47b34a0b2c89aa60529af331c9e4c00637d0ed33f2c3e027d80a914bbf4dd2ef491370b288e128b27ce14bc9165709444b66e940f85c304fcf87a600a97e80f964582bdcd56d0def0f6c9dd88576cfc857f05f05f2f042d85fe70e6cdb4736788534f168a6c0d4f8572b5f900542c0baa1df97dc57de2e5e2c5cf87d0da79dc2be6bbd1016968faedbb2ad9e3ab2605c86a75e094a91207852c1cbc96d0df33a6878887e4799520c1f03541ca25a03e88693c65f0c9bbb3a3a551161fb19d5231d6134d2203d1edd85701283d26adf6883c5fd2841aa2611a757d7a1ce60ec81d3d58079865ec90be5588bbab14e2feaa7b856de8f6052cd4e5ce201946443532c519a0f1909ac865511c5daece38eb8e532c7205580b15f07719397d319e6201bbf6b9f5e25bdf71ee874261fac8e69e558a9fd0bbdbbdc821e7e39e1601d0f623b3418ff782fbe51810226f3a3e32cdfe6afcb07af1073b9b56fd1238cf9c576e3d3176b0cb8814abc7735d8086cca74ff597df857668905570ad20048a6bad1cb8b691a9db2bec93337c8f561304cc8defe29f79214fc5621e6d0ed0c1c1f227dbde766771ee16085412cd0eb6a06536ef2290e1433dd049f8f5c5b73bd9eb85117372c580b488a63671fa9cb68ea26aae939e4050ee02710a581fe5d642927d4e44fe166a1a4ed898b08a5ea82efeff05c95f5326129852f04612ee76243117eb32e48d2d1fb473f51f6d87581f7eae72a0a7e9bda358516331a5d86153a0d865c5e934583a15e8e823c27621e240ee811343cb0f7ba21947c8e136af3e72664136949993f3bd86f5808a48a26ac6d1094e0438f01ee9712779a031eed010757a929a827cc73e62abdf4589dcd184396a3cdc1760fa4c89410343c56c8688ea6d0dcb1d97a10761c58d36d87a9c7dfc51b5412d7f73fdadc8b0400f27508838234397566692ac3f35dda94ff66cd3448102ba8776b3110c65a2fe63c987c3461f295f802429429a83063654e5b665ebaf77c2e8fa103335d0e946c4e0fc6e388599b8f482a85fbecd7ef7ff46714cca101e90add8bea67e2faaa6426b6efa72b429857b63b437656a60d75a47e5dfa91219090f2edb0bcf44155b1d275ab23281c5eba725032d777833e1e12d9490c24740ab84128e2a874d4b6f2acf7312f73f9130bccf05b14fd7c6d84b4f8537a32c07997170cdcd2e173fb6179be06f32ef63cac16a85d2d4306dd7f4de9c81d858e29c45978e9a1d9eaf3fd0627987f75cea4a661ee0098f2a62fc87e2ed3a1836549b0a938000569fe62d88bcbdcbbe3830a110b1812b4a103587d3f44f41f99c4465d0afddf54cf29ca1604500478f0fdb8b3f02afdf13063242c68cb8f982a8a9fa185341494af91f46414748c4eb188eb53dd1b035930eee1c820f0f16463a8e787e0001442ae6ade95d4c7d7c2bbdc17d5544e2588503064eb58c7b64b36c4412aee970dc097beb1e65f0b8926d4ca332c2fb10b13dd17f65741029cceccbe77ebe58210496ef09975b225e1cecafdfda39fb33bd1d6f84c6a4188dc8c881ee4b154d8a4d09e8f432cec11adc4e370d6a1b06af682e03c87a764c43c860584e7001309f37d5969449dc199768340e752370d322a90b4a018f871720f695c0024c95c0803d745d0e08f4a93ecc2c6e150a208aa14ec5dbda8a8e53c91492b90a4b452789c8c8a588a6c7aa82413651e626959637e46926514228e3d7f4cc6eeb8ab569cc958093e8efe8a9ae80785285f4973be6f96b96626b09287e1aa07efc400a521e375674a12a63844806f9fee306ed4acc43138ed6bd94caca4d7083b3a95652f06f4d233b701608f5e4e35d4ce702209ec8bb12b3fb1095c014f21bc8ec67947e24f7d717b6fb843e8609ed9b51b747bb0fed363c86e6daed951bf84d1ef0851cbdf2a5fc4055980000dadaf3b7f1f984d6ea7f10d0a2796a155a31d61f2a38b52f639023b4f66e6bb592dfa22b04b40a3980729bbdb9e82566ebd30c0688931124a4a058d8c865160a3b03c9b51fc6b590fd1e0ad0f6fd937b227ca8c06b43a59825d23aa72531026e622c3478dcab90bd29647a24b1ab56c2c106f630841ec29d28538eba8fbe6d7b1fe03dc0c80bcbcb6a2a97548cd771a79d620f748a15afcbaa65ebdcec1a525f61df0f0a870ac2726e952e9b2a4b39fbfbd24b128a78ec17ec48569f12e3fe4bc3519463790e7fd188d9314b64af4304d658aa1a6fd431c4c58690da7c4ffbc0a5233cd0ba4f7a987abd9b933869190eb67496349c7e5c16dc4e721041e4bdd6f54f825fb9a693f927e633233bbf179cd542959ebc12d611d5fedc47d7ec34f46191f34da20d758cbb3afc80200574d2d702cbd9b4c54051551736c6a6c57187f53c3b8a1b6070d118c8a129170ec45dd75fbe1d75e6ff4efe5a72de27d532dcee7efa7e5209e167728bc2422642f36a3211776707e6e696ccf9cf528b15e56881604e32f03b6ca8a5092041e49e422feabbbfac471f0e2d3e7b4709f8426f98bd9bfe806c0f48125675968bf794e3e4cc4289f3a5d90bffee851a801df5d5ac5af5d14e3530c5cbc2d84aad30e4aba7f57942581ab1ea1277e1c19b0887ae4fdb79e3ce9cd36edb274dcd3a2b0fa8a73dc22e2b1e0328199dd724fad19bc67555415631834cad1e6417d3e521ca654e0af9a742585f5022821c5affd354a8f6aa97c5699b44bf928757f955dbca52857d0a62b71a1828514dc3936c27b24277989a6954db9ea0f6f4c5fc2dc080f0af66c46924cb9e655736b92970b1b9b964a7d96686c1f8bafc1c7d5f2186b8184f73a0677153cdcef71934f4cdccf5ab87a10d6aaa0aa9d2590276f63571f1358b7b72dd5a56e963ab54dfb8d565caa65fe60020abd628179ee389fd52158f579e7f295948b8fa8be814df3c866a4b840a3acf1b6822577788c77c9280184544e734dad5079c9b906d7216880ac2d2f36373b14411c6764b8eac6920cb86bd4bd730158c16bb9309874fcf355c215cb6079cae882e19b0e1c537ce4d6eba6eea81b6fe0108e06d13307b7a39ade1f8e90bc217eeaeb8a0ab4d9fd86456d9226cab838b56776a84e054bdb8180eb3043ea3cfc442c30c608c82f0192f7f39803f96f42d3dceea8e1cfd73ed228b008142d67132c3fcfd5328992eca71c05cb8d707c974edcd7ade93c7d5c743d62a44fa41c70b6a6589d3fb70882b829500636ad339ea2b528ea6ffb4e4086d1ed98379f477669d4b0b972d1f1351798a87416a0b04cc7180f674e9d5fec1c48ab8ccf834516bd5c9bf4c951f0f0df4b2e619c78ab7723949a543980e004c3606e793be3f7301a7fa144bb1e29d6d390460910b0ccde4975792b4e13acd0b2019e722d826ce6931d1b8bc0aa7730d5ca9f92fb0f94c2f1c5374c407ab530e7fd93cf86f3d875d1f92fd56682bef208cfcdbb31bdefec852e62ec349d1f10fb7179e1f9a461ece7a1a66bcfbee0504006b0d6d1d622b0bd38d63dd7efb53296b1841efeb3add9e1eb0ed69a35124f8a13dfb90d9b2d6f3d0b8fac3ea6a15c6020d72684074abb5ed4d211cb09a1f6c523e49956aa4a7d9cf96daab768577b44dded52de6bd35a170e5321404509c281c553502647cf878dbac8a968b89aeaca8cdbf81e9482b09640785f386b31aa323010523efea14c60043e22f1d9adfc067a1470cd64e66b641182e8751c56d480b1c8b82e017f1855212dc1c415ec81ac3bbeb07d6eba10e010dca34174aaab5c1c23d8fcc6d158eea4227a8035ed4714555acf0390831cfcc69afc1ff0d1140f63909941bfa61e75965c18997ac5a5f832337b45e45ecc4e3666783bec6677a5feec02561fa382eecb83badb03c6295dddcb4359e06697342788a2fda6c5b3d1e2a2a8d55cf3551f2c43be7d5772564c634585e5e00236044276e3fae323e83db8f6366a8c3c8baaba9259d042e3d678d220536a46e38291b32b5e72684f90bb47b6176bffbb12bad88724de80ec94008f6fe7209edd0e40a2bd7c9b360a0e0f7b529c06f44480299c3501d94c857e9b832b3d47407c3e11f5b986e2f2ceda6f13e76694f47d145e91ceccd87dc2902bf72b717270d7517a9766db37e8d3644cc6abf9eee6ec15db4757f5386500207d79fe4d28569ec4e42218fd699c8a231fd5a74ace2a186deea97dea7e9ff14dd35ff1a10669588d010c1a1fd2b0804d1bd601063845ba3a0ebaa576ffba94b04ec41865ca5edea276386fb53a742cdac4214f2cff9ec7248b35af78e28970856b0daa124c8d72a3622dbab90eb4034bebc4d5a8a4950ad1c1206ab048051abc60dc638c02e8c82370a7b008aea585c66c16e3b5239d9adc1a8265442861fcb36e30d3aa905e4a8e1bf5a14273bd58f65df1ea7d57e4b8f203ae165a0218b89fc6d919d9d417e5e3506d548114e5ad857f61beee0403db6fa938fd7d454167c8a10bcea224700d5bd19d31d3b45e600871b416b30691ca46e18aed406cffb05fbffd9c4e19eed7c3427810b2c3774e0de3115768928105902a831313845f64337ae511f003b0cdc5f69d7e7d161fee4c9a5aadb743c5cab17805c2bbf609c46a59bdd87927933010d3f61302c9980403191129e08f9575548b18650a86e06428f2eb42b474125b794d2c631c2684ec584b4444e0318638da7e20cacb4956d89ccd86182d26e1f8f1baa1aaf8b224ebc9a8827405b25b41007de87f2259441c138abcc753ed0f1806b20ac2d49edc311fe015cd9f448210a3d87040dffbcdb56e514a68f93eccda3d5748fd819a872b02a5de1a335cc92787f71a532a6720a585ee0594f5b11bef01119709c03d2e5acc461b689807efe930ad02270de15aff4ee1e5ade43f0590256b3912baa53b7d1f1d5484a27a464970403e71d45cdffaeb453b2694fe89a5f7e403edbbe24d265bc4b57de84c46044c4233ce423fadac644a99de24a3a6b1891ff12cb42cd0d0251ead3a000c95d95bc76147059a2d4522f59b0b125936cdc9338a60ce60a93d47320423070948f71e23a720f42e65b53b0a5b5e1eb5d0d7634b3f22eb7c297fde8ee6d76673a310580faef0f6767a18bf02b667d9fe9354478b168556dde0426da066b11ae4558133e074332afae6480ccf6c630aa5f164801d5568e6d60d06ff0ff306761147d89e70a03279cb1754067636bcfba6e0f0f1493f728e20039f9173004c2fd64e09ed0c758ecf985fc7c927f0561f6ac0b49c65b4babce2d8aede77ad14b89b6cb538293b4e5c8e6b1bbce722055f7602edfca333c003539b943867cb8ec36303515615c303968de037991baab622e294e26e4ee070facc1fb27f52f0a54e4ea85b370316da646fb4f5d8dc983bce1062d0d88c11f0ef1f89c780f539e234df56e43fbd561bd6c5dc1816695cda1733dcf09f7484519385729fde39c01a0b4dc5c6d550032178ddbc76c954a8b89f35e17b214651a153d76355727e6d63908ae40658a6903c25b8f2d83ea0e6f7ea12997d03444bab1cfa69d01bd453c81e2155c006d4b8e8eaf065e21142d536fb3745ed316e2a80dc53c57dfdfd4b290f27ff916f892cdb567b369cc7ee10a0ea4d71638f48d0f08b3cb1f24ec03c2417b4353b28f9587aa612f7ba1a8ba12e1ea1bead77ad7dc89a0d7ede49d07a863d8e7e01b0f18d830e1e72bd57cc601dbf594dc72f528df5bdad8c4337c692dd74e83c8778018e3959b32c446812ca36de216c896a245206ffbdc6154295dfe9f8c3da3cba7d04146eddb6470241a396190ad00716641d40e0637afa90061a2f7b4f53dde326c799abf15208e0d0475b5d4934222ca660a113f811f0a9ab785d3d31321ecdf3d7e1831c81555c029c6d9ecc46ba8ce7c72606e01341658036b8a40854df7a3215eca0e7c01675bdd7d5c655f13ea2efefc29692a7d080cfa5f099759c58d90a3465622110acba894099c46187ee2204e777ee1c758f46b3f49f0d4f5066895f0fa80d897cbe586da8e6f9124674ce7994358ffc9a938ec3e3ee92ec071df4a50ec7fad467707ecaaa54c63aac24a5d936624839ae00f3136a04101e0d7163f73ab9cf419b4fa8bb764e5ad841a1f29124b8809ae31855bbabb6a72596cde1bd073616cbc2cb77e2724e20abcd2157f50869436f0854b845901300ea87722e2bf022dec76f03ce3eea838ab2a7ab35b1c676d0dad93a426a8e944a46d204bc49e00169626391e38e89a2ed438dfbc9544a05be446c329addd3b6229a6b8e730254a92fc93bcd5c6f97408a74e05a8880d6cbe51c403a6748554c6d33e4e8f77294e62d43d5a092bea3df33e6805a2eea6163fe9f791b1ae999937d1cf926bebecdde2d516fd1ce6ae95d0b88c7143bbb8a4661712296017c83dc6e9358897bded1e1ff43ab84ea4962fba885fa566e7c49e3cf0bf27941a64a9f6904830ca7ae5430bae5aebd2d4e99baf620445908c5c830dae9f27b876019a77c06d1066a4e7aa6cc936ba6a52b687d52f844cff0a2955c6cdb6e6f6822d1be5ea2bee9e6cd3d11e62af6c901984736b02c4daaf5733c19f2a06f18cd3202414f023e92016d7ab13eb96548e84f04aa964873dd5b8e0292374021a4cb13234454d2f7140367102065e1ebdf4adc88e04c0f17b38c9878ad1e9680b79c6de8b1dc4977640fcc175449cee2b0d007e98f2782dd32aa8dc33c19971fc8f20c503a568ba1f38b9c8269cf76d151ec6cddee488f555b5a6589fa5546928f65ebed47b075b459df5af3da01f9e53c223df16021de10bb2a83d6a70e9ff8cefbf0ef45070c3f0b7a589e6e130213a719ff4b52222599dd24ae0a812941428f6326e18b7e7e445351e1265b28c67a526ec4df85f6baf702ae228da328bcabe379e2cb35e17d738cdd90c3187b5e745344eb3a66944250365b38c3f4a7ad2810265e0b4a39ba1389a8b14cf8b3248bb5130e658adbb4a40ab421b5326f789032b4de8ff042c240ad6e39cad17b2b5da7d764076e83a312f66c2ef5e267eefaab78795e7a439827419fb0a68480de02e62670d3614b0904e44e76384846d53c83b6e88ceaf2bac93e2546511efa1660657c84827e80b08b5f9004d258cf002a2cf613769f8eac801dc9bce24d60e764e6e64018516c4853030e80882f3a243379bd559d49ea24b6aa9426d40e0c0634bb929741dfa23107d4286c4c085fdd5f01588a373cabe4485cffb36b9d79356141f21edfc20a9623ed77508342afbd2446277154c3886384b182cb0783bf21cc88c874341f82b93acaf9df01f841703cc3af58b8be55d9259dd81f448418a76101d54d51575fa84b54610dd5adae051a246b7f2beaae6c537d784448c86cf65c17d88c28948125ec237cbfb238a055fac04b89d01936c6b7d1f75e20f706184bf113775eed18c42f108290e3023e40cfd3fa91a7a65a1b45db016ee49d9f5dd5f99fa2a2c1235f210b5c5c549b64599b8ef22d6a55b2ae15a18da2daefdf32f003cb362667667a135896a262c4b8e814b91ee445ab6163ffabe89bea908f6abccd183312198f15f48c744911e20c54a2ca26a883f36c3c718643da9ca609583612541a3a541df0757adcb8b9e17ab32db811b09ea53fff3ecb0f7aee00a476a1167014790935e3bdb70fa95e11b2d3c6855e4ebdb4f45d60e45aa3eb41aa1aeaa1d358c32843fcd977c99cd92ed07a59ac6e60c67139981672959ad424d1ee048c5dbabfdb91c115e64e7ccb843f0c97a47d350cc19133b1d0068fb103afc5d15cede1ac392750aefea72e9ad49abf8621dc3bd19180fa229b3c19c46191d2b6c849eb4e6e442d256b4dcadaea03fee7e75d981cc992298a958019a5464ac94a415ea3c2100b8c84742a9f48334e88f94787f1acbfc00f1d16592f14e12a6f11fd35ef28984f412fff9ee9d028b0f3da11e1afc90c7e5c3428962da13f5d324b57de90b5cdf5e31ab86c1c585617f789777dc780ed24de0792ad464906ce2b298a2d40e0774d02dc8c2aeb4abb21c968e989a580699c02a8c9b42e83918059dfd56b7047f5474a5e6c5aa56db5f9b4ec0924a09ce6f0a1a1c95ab26b5c8ab75eba4ab9899d38e0029b89287ad64f702096a856ddb49028cf3a12691458c72bff7f57aa013a018db70ba63feb5c66e529887051984e19bb8437396e47a123fa8aceef9b6559eea03857583d82da05f72a31d7bf17c1278fbcdec20c28b4e201e6717a4fc68954d7c7fa65a261554e5d201735338b1e713d306c94c13d8adf1911c200d8828d6d168e8425be79399adcf585fb0718fb3cb7c5978ad31ba06f14d526719a125ecf98915dba867d6f44a964697854d655c203e217054ff70956f957c670fe4e4e531523784a3164c4fc5b8a8abc9e4ee47e602a7f23ac5194a7b165e38906bbc058405b09835c865dc41db9f8d69f260a87348f387b1444049247ba175d9527cc7ca771b0cfd6b6ed4b756ae94c53014f470805da1196d8903f16834f497e863315c8bbfedffc71ec2a1189a534733b59be513f1706068bde7eb9bce1c9922e1cbaaa2d2ddc727b1705672d91625bf1a9697b6a650ae548896f9042717b7b5d0eb803cc5188ee4524d577568e8fcf38f50c30ab8a9dd318ef4e48e7df0af97edaca89691804cd17330dd87ff8039ab4bd238aefe93b70f87887e47b108f035702c76f1c9b00f3f7e6301c5fdfdc41d4985ac8af632b7e37d81effe8eede94e3e466100e36803f86de46bb0aa92e23cb41cef321b644c566d9a5b5e68fb456fe3fba24458ff96a171564c1478abc756d11307095c6e106ca1d0d46cf896ac55321224606765d6c6920d78e88846b7af85aa7266b0b13a5dd4b28c301840b3b7eed7dd55160bd775012a920e867dd38f35b314c357da434c5dda047a851b914d9e40c8fb3f3f4e5c1292073fb3ac70414315d173b4072923174d22bb874569e10a2ed5cf3c9a3ae6332a779a84f83da2242eb9da1fd897977312a48d0c0f4fc948e7e0614a4fd50613fb511febe413a4e77a3671ca92d1da60838f623efdbcfce7b17a16bfce4e108fa079b77d30a12e7dea0eeaae3652f462d0d6bd6c71cd86e31793be375176d53bdb47fe18bd98164584cf5682954846e65e60df0b09eb9823ecfbde514e28270f3bf895716961c3e17c826a5a33576046318c4fbc5695470043fd31565c33644b3927218b918af23052c2b779b4ab21f3f995bf8f740bc810b2f3e5a6d31acb02e675fc44269faa338b66aba63ab7f3c00870f2c7f0b73136547be1e9f108fa5e560e41ada97e69aa33dc0b1951ca8108ec8ed7b3efe4644a82aac1a7954fef395a21b13e1a4437c1729e8c5577d1d32dea0298adb16b7b60cb0e0355b091bbc78ba90f1a6327708a70641b3380c1fb37206780aeffbdc47abf1c3c75f6bc5962e2c1bbb1d91f26e09e50ae9723cf87baf92d58049ceaa791d86aa08444bbd3f47de08b5ef745c41a4b6ce053bc923d3be1f8c690fa1868c9e5b7f31ff497220ff995997cff6c007a2ede77316d34e6d4118f373e9458c2a1b7666d8bacb9a8468b2a97047d4e30c2146343e90c7edb4c394093d2db897993a3e0f75ba91bc5b5f0a3f801e01664c4d53d0b135c20bb44d3a189b2f3731ec07a31365ecda90397675c15718b3c862d810cc6815cacf99302669bc1e4b83a7a4d65706f6fb31d6cfd0233a65d025a4a621c2d83ded4f27a8fea89a701b278584d21c89580d1d50d76e61c3fe44f2932b3aaf65a34a5210a409becf5ea975d2f1d607b5f646f68d019da62d1e44652724731cd0e2cefd7892d4c927c681adce528b6fe71b4523f91c148095b5307ac95a436c26139471a29dd4e9337f7a937acb7cd41fc8aa4de3e45c2e3be6e2c8b21c243901c34e022f951ed26247ac763c46e098d74bbeb113ee6b57aac645580540ab7b36e8632113f1009bd92265dfd6d56fd9ae66eb3847b83ff09ba8d762ff9fd5b50aafc9d1d8611f7278207c56825acf56f0255d0b708c20ebc8a9b8c84a1ae53b8f3e2a7e90e8d11f90e500fe1e42c315d3760cf86860345837951e987b6243af6b37e6b24c8057695d4cc48ff4eae33d665ada5798c1abed4ea6e8d8e0a91ff53b2252f7ce7a8a13b4dd99dbba23c3d309b3f75ecb7a0c8696954ce3e7882ec31fc5095aac168b772365e62a80bccf50bafbd240c94bad2e0cf42e4331bbba1ece05252ed1fc8060eca4d0dbaafbdee5c367435744f6df3579e9cfbb0490dd692f927231ad8ce629cdab91235b21a3232c95780e7d01ccf98ab365b6cc0377ac02bd709badbb7cda6b859541a643919141999d99b1821970ccce6a9e088fd021e4ee3a539882feb7affd2fa88ffddaff08663f586b42578420f03c95fe3e0edae169986b63d65fe457cb70c098b000b25953df9a0704f5492643fbd0b8af397b8e8560bd1496c87ba6f41f834278e7d7cd004a0420ba56eef814a7d77e9d560fb12e7cbe95da991e8013bf0af543ed190e54ea7a4e0b77268cd9ab4c2f854652dd42ebb86ef4cd7eb720011af6c746c56a4a8eed72b5993c67f39d25b9349a24105be5ae6006ee398b474310bbfff4c34f74037d9f22fc2973d8de954e4d181bc795cc934f2d5c51b72552b6b6e97d3f4e1237952f77f8cf5a5660506a855d4ca9e2d89a4b09c06f508a924867dd4b2d8755910a2200d32ad482b1faa6bc8fb16f589ea1e32a7b5cef65776bf5dbcc3ba8a7db4790934995788ed1a6b777e512ba6ca22c2f68eafa766c71310a80dba96485b7d61325413a66fa0c24db540292e472b2ac0ce245feb10570f995e2643de189b90a8778ad900fe6b7d0b03c6b09c4b705711789bf87b15cd1bcf7c16d991a6ea385c6897f8a7b19cbb47737de3114e94294bffb4fc95459a10476bb3136f112b0b12a15e3fddab4eefa0f131de2c195bcdb0ca5a4972c1a6d3f7a2c00415b477fe9cae509ed7abd48df79170b2356666a2505586f0ca7e20f20f25bd2dcb9139e9ef161b6ed7488cc53713ab28ba05aad2f3623aba83afbaa85c59775509ee16ea6451bb80cd50d89f004c7699a80f81dcb294a0c9eb3a015c516e480652635e2135e89c36acb3415de69d41a1146dbcca530fcdd3fc116db24d39dd8af97fc23692874785755547c301d60b6423d2e5331a59f680570725eab257718beb8bd7e963d38c1a53307108dd793a7a5ae0b86f8fa31cf9a0f4184cf5f5267ec78a5ee02690871af1629fe8fa1634038e1d1234a477abe9ef9416f4d8a0cfd7612c95bcc58d5cf28de08e6940b50c322c7d29eca4b84d32a2bf5c2134a004feb8f20449c1b2dcc3ea7c3fcb3950491661c1f4d6b6230f6965e4600f2a8cb8e44887b25047ec9c8e4e8da8b428d73f0153433967856294433550f16a5ad848e97be587b50bca407fe038c2fa944f84e48fa1fdc77a7491e0fc4a3d7bebffbd768fd244a98bab5c025ab1e59999f7db13485e2436e24cd93e2a6846e38e6967ee0b2291cb4af9948b29555eb13b943a95a46fa1dc497cffc0c8963159aa47830bd1a63fc9f8cbb83d2f0cb9688dbab38ad7801f00359d6f4331715608134db8058f9f1023de0fddf1d4e5c7e34ad0d6e809daab23fd486d789af5de1f3f914552707147563602c52f19e4e56ff255c7f80533759bd2d25218da73f42ae3a7beef652ff9ff371b086314d4139959fac61f9194582a98c29c2a24d4cf43354b1f7052c3b2252a775a1ec9b1fbfa5823b0bd56cb97cf615d4ad8012f1cab56cd5199a32f8cd6c8fa204041738c389e590ba5a3bdef658a8984e2b15d024ee07dbc5ec8511e6e14d28f6f2f40446b33acf1ae99278452d5807229b3ecf1bbe75282dba7c3418337de689bcbd60a223c111335db3b67968137a8ad5ac100e87c97ae53d6e1c018cdae68ea706ab516192a61ed77d1067c3b70e39e6fa2e96747de22bdaeb50ced660099f7f674497628cacab5582d33065416a7f3524e8697c2cee2c48fec479cf084620fb576ef49565907b5be58204b3f460b07676dbcafeff6f05301f89ff6322b2e3b5b6c870ef8e1e52e8acd8da856b4e155b074064fd54afe83c0ccc1b34bb2a0422c73d81fa738f5ed9d6ff4bb5b684849db16a97f43f425c3bd8a1b1f7f4957faffcfc9ff9bb14c1e433d97b7c48045330fd0f78f72c41754831e30aeaeb4e3489c88be71891cdf3d7f46890f2a60e9e0510d616d5d578f6b16c60f0ab88b207fa2bf0b585fdd6152e81e1ce5116c183ffa689a6c24f4c9be9fe686d7b8438aa4419994638c85267b17a832baa541fecc7dc6c563a3dba2b971466545bbccbc7cb7f4db97d518c27f0c42287062b339ae793f29e8e332a58dc7b9e951d0715bdc9fb605a5761972a7ad78f05309e72c44c0b7fb03c938b5c509ecd4a6533fc3c1fe97a5d6f577749397a0d205f8bc776dd366c1821a75f47ef65410df0cdbd1feb15e1c40e9e9a14ab9125de6c36e2d7f0b2badee24e1bff84c1ddd3f502a13b1011185b3c1f3a4382eb930bf682217c622afbb7221f226602e49185c19ca3dd578c1726d3bcdf4744b73ca02052482fb75158943315873ed1d1b1962d00c245d9abb4c2b18d8477cfef66e00bdf6bd5dde8c5baa12467cb5f1a13a7b5fddd19ffafe8491561525687ecd13b353f504e61babe0376d7726fd124732215ebab665da2d81ce740a383d351f554f0b59c0c974a7d174118628333695d6d19e2dbc21be2a6879ea57027f59b21b2bdae002f1b0f72ad07b6436b72ff6b326aa9082a16fad1b6f8c58aec4b1f8406fa0bdf28389fb970c844be9820c25755c7e3d271a313de9dcedeef6d58338dd2e3c608e05b51fb1ed6a98b70a788a459d9502a4f4e30d3e4e96e840b4862a89f7271bb12fde906e2936197fa76cd0aa0f7551c6955486a743dc1baaedc9c4cde3a12728a6a4b31f5effb14cef4bc99c9bf01b1611f52b797127b10d5cf0353f6cb03363886112867588c2ca4b47c44a1815a40896a807856e36cb74a1bf73a352694a3afd2a7cb08840abd29635d3acb66e43e9168de2a58c37f94b234f46eb3e0296fec832aba38a934b21e87fbe52b0bb3758f8bf686593dcaa7fddbbe7e0c147ebd083c68fbeead23f079f6492e71b3dd1b9b530f2408db1f63f871d1a921c0f1b6bc52bf5eb83954525e465649cd7aca63a42289af88d412e78c6de647722da490c51d3beb83e98a10dc46a4b22959ee51a849c36ec54e475cd40243000fb36e65cd9d23b06d977a8fb8458e02fdb661a1a0abd45188098b0b5da5c63e7ab42323c1b5ec31371cd1a48563f961123e0f5a406f3badd1d75c4dfab332b727f16cbf0af24467bc214c63283dab13f8d07a30996a32d6031469530d420091dfdf851f3100b0eba6bc2650f68b0a4703cb55c0d1b1ffb70fd651a7882fd456d9ea3f04b97c296d389caca7995654a323d53d00923e9473db4a02717a6ed27e0263ab780d90ee5bd5159ef923bec49b202bae4fa13ee6195cca015b1322957460563948dc206aacfab8936ee7af4a5f4a8d9359ae349892a7369306e0b324bab1a7bb4c7bcdfd737543c501ced5f216ce4590b25823540a93e83c5b9c0acb5897dcd69dcc5066f3782cd4d06ab65b7b848a9ca43c4b02933c221b1201b2a88e13d361e3b44b7b6a24778b254922f295be767d96e84999a4a3c65beaada2ee6d8cecb0742038a0fba957c157411a1f6f912604125add04779d7715c859754909e057e131b32ee687e25b297c379e8a3b21854818dd3a419818d3ca6ca585d4f0a9abb40f77a7c7d4aa0f0293fcec1d3a09a14300ebb7065a151b4e241d6c5779b999a9df3b5ea2243e9fb6412810135e83b9667e778b05ec185166df793c6a824bcb8cea75a2f821b30b45752ecfc3e03c59706335332c60c8d9e3e3826e8f31b8d39d9837e7546d072327bcf55396a756882e2f24b79c7072a0a60f74b8ea2ed2636af247d61c9ca051cbeb31e6bfff69d912ba9af0eeaafa38da17c533790bcc411f3e7b45bbeda1f302501f3e718ec595683c4de48bd55aeed4761902a564b17b00e77731b240d74f928fe6334c18aad56fe9a7f88c7eb3afeafaf9ce981968e7f5e2f7ea65647fa73983f3193d126d94bb477bd1b31a25b6195629e6c73fb004415ca114ff92b7d4b33a9349c18375944551bf403b3091bfd13fa4970ecf3145124b41c5a7bd3467ba1dc7d2674f112ecd4a4f73534b8525e9c2c0df8d43e368ccfcce1c4ed84d2d9ee816dd4be9c745ca66889448e85db848dffb157329e72770304fb37dee4b4bfe8366a3c0980de3790dc2e6526b60bd2e4a9293eea4cbda7cafef22fe8cfcc062e325bdef444e1b380dffc433a450f67b2577327c6099dd059ec74e26b717e46d9699e14774be2e14ae1140d9901aa7f616e701817c9b72c8de89f11f2f06b1b829493d92084c3e2df5afa0652727b06a797f1f6a14c2f04da73c5ccd6979bfd48d5c424734cd089093d7598217d1515c36299ecf13bc06ea14c9496353993c5f6b88b751c768eb484f901e8aca2308d4d531d85d136844d57259839b6b051c9897286af7293d545cf82354f43c9ad1e10b5193d9cc7e357492b3f87034b2e938c51bc7ae62e62fcd4fef0363b91a4c1dda953fc589ff0814376ff0dfcf09d76d1b42ead17ead8cc60736fa7ae040fb25472833541bb5b3b40f6d69f84ea751db9e3f07fd4d616810beeb903e606802b979aa2cd71850f9357384a8f1595b9d114b2a69c0777bf80b5f57dec66585399f983fa0d0577ec827e2e6aa2d8da8c05b71c85889aba7cb76a2a62a5dd5955adbe58950c1372305c9b7a7d36d04ad871ddf72cb800d949b590f2c21c903afd51483b071590c5db7951f5df646d07d6b82f99c4871b9a1401461711bbccc9b793fed8425d6d50c03c3f9f012c6c4928ed999d1f531cc0ed71958fe9a7e1350201144ef5fb3b53e775746db09de38045a16bf9a2d16e74ecbb453d4f0407a23150c20d79b815fae9d9ddb433e1a88c19235139593e4af38d069ab9289c9168dc523b3a6e459a25a9d010a8452685e7e8dd224b1f2b497f6a4a34625e122699fe17281a777da7539bff0306984106393b283edfca9edd7e2720202117a730a06cdd3f4915149ba4eb1c927c674949e1c0cf7071247050d644db42bd5b18eec2fcc725f8816c0fb9d5c667d94b216fbbaabf5329a0b369e64b20b4152befeb4013323472dfdb27c56de62b7336dfd8380aea9f1320347bd57bcfcde1ef5cb6fd18c0785a3a1fb7bd83fdd260595223e26c172366e0eb21f7466e933346a05c4cc4815353921ec77fb82159fd84264db5bcdcda8a3c274b09070df8c341a16f303cbe72d2394d5f766b5fb4927da9e6c613e44b2943348d21ef0b4c2053f0b2a7b6698aa885d950aefffd26dc1bb72be88d4ca2692dff292670192f925083f8879f24164ba98a25e56a9d74a5e8f151b8c64b2fc24e2192592b2bc2e066e4bff424eb8cedb468740408694d0d7c19e700ce6d0e879ce5cd87f634f85c975e80a0a0d8869be261b4631868b2d82039b819923622249b01b86cd165f9ca0589ede0969428cd000978b0a897cef0d80a60d19ed657f8ce7a2a79b7e098d12179b6b38733b9b7bcb7751038d487117e865d3fbe1e0b557092dc4edb8749cf0dbeee51dcf06d8e53585c765041e92f586601f2356bb8b053f6b50cde543a8c2f5d3d1b1fcb0ef6db1078cf739c606807fe4616bf9dd13cb257eea36f4e76fd269c506a1e8a708a4adcb4368a771c6a970a44533e89c90d512563f73b3c1e606372568793406e82aac8dbbabca396b16da31630681dc847de294207dfc85994e6e0716d7d9e1ea67375f477fde65411a242421acd7b26a3fb24e9fad9d98882c05f8ce628279f9971451d119f67c98f83b19651cd08147d79b18d0c474ca29a600c2d9bceab74508c31d90d637251045ef5186e4ba51e3e6e1a2d2815c4ebf7ccd5a1a57136caed570e55af6995c838f4a12b8a2bbf4638c6afe9b469cc50271b4c63905b2eac5f105b670c718d207b4ad35f2f7c6cf2f17fbb86c0435d3c5f746bf932513d69a0264e4f58615e13e95a9ae9f6723d00f2b40b23a1002a5439e472852e8040c922bdb652daad8499b1a9a39cc8c970dfc60c62c2a8fc92f9dd68e6614a435716b49c7cafad883bcfcd1ec2a19ed69db2a21888639edcc4f651abaefe6934063833674cd445a13470facaee001558fea4098ba512c161950b94ddbbcce1f2c18ac82a848bdd00d1c78ee54b121c49379836eba2ffdb01dd5845fe371d62b127f5035c5d20235d3f2276102daa3bef2507a9f8c5270dfba850e7e086ba181699c1dabeb695db6e2dd4c1862d6f70cab4123833d1fa8a1a066556a56266f1402f9008fb04ec0ee78030a758642fbb23b69b9a263d801e3e01f22cb5915817afbfa6ce870c5ed6a6109ba639d79d26f79753e761bd58ee36b317ed0827ae975d20f93f90665aa66ddf6866cf9f5ed8733fa3998f6a1326d400f94190c1b09fc4d140935761476ca59795d797a34f6f04c1770133220d11f0763058f6b78eb4af1d2bc587b3fff9f3de1d5ac1ac7a8cf62c03291a0ecfc4eacb19e64d82a596cf68bb5b890dfb7c60d2452fd4a0d455a43b7bdeff6dc6d74efb1b35772a9b9d5400c7fe86bfc67fe8033816187152fc4ba7df73bc0ced1a424981d7391964db6e55fabaeb24d2b577811824a91081e562f7c78acb8add4a0343f61f249507c58bc4e996c4b9cdee55df2ab4823b1242eedf0522b98158aa944c66a9e90787e29bc5f61d851d88b84200279b08f170327a237b690c48e2c73737e630d1a4bd2a41351ca3d95a7b06613fe125a834ab45c1d878e11867e94969bda1980b6e7d2ecf3de8327bd643f3f4b454d91753f1609e2f805e83e9a168c209fbad48286440d5918deb0d193fb5c5575090bb7ae6f68954883f6780ad40625ea6fb16abdadf51453005e082acf9befffcad6a4bedf5473f15afcd74d1ca528f5c7cd779f723aaafa1e9aba1a20a62fb83d4d3dd5f7ff14725d84229fec361ac18b9b50ef7791ac9501ff789a3ca535c24f7f2aa19cedadeb6440e6143bfbd6191e32f5f2d393aca1520d60e703b9da7a49344bc7edfcd86f86d0c0c4c4c1fbb528cc88f148c2ee18b5fce77b4e48967caddb6f0a91274640e1c46af77b6c2af6e52589599ed406d4cc3f444e80c357823731215ad444b9526c3c6281a360ead48d9c93b3ba133d8a0604a2c97872613bca4608bc3069eb94c2c63243567b5cf5af6c9e9b7236f112790f8afa827a61965a1f871ca696bc9ea4cd1f243b9b15a55c8c945e868bc40fb074c50138ca9d7ed0fb333fc9618a5294439adc848479b30f49b9802d614983ba83bc05898a147892ddb9b1d2b1be4dac1a7f7df1096e299b9c5b9f75e377d7669eed21e7e76d09cfec5a30188d6a1f8f0fc0ad28749befe21b9d44b05013f606b6f07f6946b894e709561ee047aa7d71820ac5ca49682ff7bb2529f82ad9c6e91a565bf13fdbbbab2db322dcd0261cedaead10675d52eb26dad1cae270b13cf78451b7e59e1caa77d0090bf754fcafdda7a8c71392b96f2f18518680332377917379db003735a562880f56a302635dc8b23fd9fc595d8666530c5fa733f0d30eb55d02ae0528c149214bb0a22d52eea90b88a1e2aa9ddbcb7a19b1ae28e47ef8a73e9b717b523bcbfd35aad0ec22d9e100108f273362eb861c8b6504c001be0232e5af307ef75fc00c373463cf59171813fa3347b101458f258bb1ed94356bee0869c20195a52ff5d4aabea8e46b5a5b9a277926bfa6f74a37e8bceaa4bca39a6cf77bc4c5e1f359c4d5b631df81ac8bdaf70b2351ab4e4377bf7ca15472dfee1436868c96b99f4d35ad6683cc2493a25c78706211380d72237ab554b77fe058802805e9e9e1835c4aa8e2bdf5834d787517fe21ee5a8fdbbaf14bf0d1daf090074a2d92d7f460f83f9b434ffbd4f9cafd2c876af0a0c92e7062fa8c746cc97448f7959b99132d02016bfcc10ef1a2bc6a5ca878d7f334e381efdff4da97e411a16f479863c32457774cf4b2182f83d2e2fdf9bb7b6f456a94dab7956d28745b6e888d6a1c8cb9180f089e271041d15acbb289ff73a9e3271428e9e065a11738c613ca38f57995e94e6c266ee158d984b3905489fbf3a424ef3eea0e1687bb7e55d3a1cf6ad4bbaa83e6164a20dd08bce41db43c6a3cbc610ed8309c7097d2b9816991c244db525b9e3561321bf1497983870233ff09adcc0f2c2f7848a51ccbcef0ba75ee9035fd747e044cc390183107a2cf191a128b97c6602424a95aa15151c816ed5fa6fb963737dddab38818e9f7c6639908a10984b8d88e4bd7b709f3b506927ed6b0c162b9d8cc3932512a02e9f80231c12d6d8f6a6b8f8552b6c668b646f595a3e396e266052735f91ab9c8b68c0d6baf1321e11a76052b80257a8a81f5c15d6cd983a8a773dd6bc6423b3c4d8cd529c0a2a9366df212dc517b3f97ef6e80d460c57180f27fbb751a85435189cff46771de77d194c0f5d6ad6495c513093dfd26d88a4db63779d7c190bd1612f4f5d0bafaf0b0cde6a317e2ee19b96a00fa1f4ff8876eecfc7de5df0a3a488f1bdaf1bc7c093d546f187346cf04cebf12c02a97936651ecb5423720c8eae2b1db12d096e1050213ff0b3b8185c6857d3f320d58b30225bcb56f5e29bc4b2c66b836c991e4e2175e8ff0d4ce422977ca599c7e0959c43ce74819641f191d37f2605b2c2a6c11d550e3278938ceeb1dffcdd8263e1279fcdb53846588589210cde8d08060f146b8a0086b5cdf147fb1dd89d1834343e881ce739450d396877ff46473da1fa3bf06d70fd607d88b473d420de97fc0289063b53c82a99a810a42d9d6501cf1a51c97148bb74666245ad9618d5a8bcaa7541b79dc749aab2a97e2a167563f0b1f33e827a1701f6430eb6fc737737980c0a461c06882055973d36efe088d2806d60e54a4f4a24d5e1702bf0284ccc24daea0d742356718b4684ac436bffa9f5d494a7c1e631e2b0f28f0044f4e834dc3077d2f55f27b7f8fd96245ec938f407fa51727cbe01727ac76897aef96eeb63a46f7e98ab84c4b8041beefbc31fe79eff6315c04b1e87ed8d4925a71a27e368ad3afa6237333cc16daf633280a22698929944faf4862cac26b2426b93035c1f21a9922d4ca6c100319c4110d19d3f0ed665a8febead11ce0c79009f714d27b3fc16b413371512e287ce5fdac31d378d64816bb573216535dbea8462177a53cf7125f3239c4ce0ee287268f12310db703bf3e77b4c8822548172cc67d09cd28b7765ed1d58d32a046fe9cdea46cdf997db5ff626ac50d979b7f0943c8caf2526f83e8d38ff557da77f1aeca90d60aad35210cc47ba566c204ebab34d021780e1b28183451af9c49d03e2de491d50c24ab7b5d0013c9a9a94296cfd020213810d6bbb81852477e32c170a039fec64ed993f24c18d825bad691d8c771224c0dce931c303a72abcb966fcc468ad67a88c73ee7a65eb088ca522ef13d4fe2e40200e4f6e92d281a01de12918004db0ec551d0c82cbb11c488a4e6983656585c1fdf7a8dc1d4b2d15310430d8e63304a65ae22e7157cbb50e51ce43f8d5acab475f01be0910fcaf9825a1708cc44106cf98f5f2c3fc4088ed832c1c5b84f7a6b7f67f5e4531902111af01cba7bc75278139a18ef0cb8a6e560ab097621068ab94d456a6ea38e1fe6d890d193dde1a5636c49e8c8ac4eb8991c258e98407d21f75765a95112fcf6b24d6a455e61ec9ff0c3c1c8cb1a7ad56260d3c835d28db46085026a50cc1272c087f2ce92d0fb1d0ee4a8b796365f9ee747be84a44d0f60161f4bebee7ce1e363faef7da3540fc53f2b99b7d7bc822801cb24ad6418c2fa6f54699305eac2b6bf9b3fd79f28d38600e793b5f529248e09787cf20969afd40d7a7d979b401ef62dd36529cf2444d1a01824f318e90f4e91e4e7063f28a95d2516dd5861819c226b62179a5c612c83f32987dbe52eb3df3390ce9aa31bb42c0d5e374acab8b0be048c217d302218e81443abb51573298f545ee9c378cccdb15d8419f0b94a38ecc102d8820c9548dfdb764ee513d95e1bda81b41597c60748c17b82affdcffd52e7ee7d51c97143b49793a98bc560a799a075119a306a6c545683c12dce9a59aa1cfaaa6228886a98c7749d96a1b24df4e162778e8a311b11005dd90ec6d23b747786827471d0e809922a9f6ef862522125d33b468f0ce4949f81329fbcf2cb3426998b83932fb7e09b3b9779860146e952bc7e8486423dec31d806ff667400062470649a93984e31a950b18ea3cd613483fa5fa9d2b78060f4a16ea7ac2b8c65b08391703f967dc390392fe4e312ad4a19c3db91c6444ba220650b8423a2779e745e89f2900dde9590ca9f356e5bffe51a94084f1867b3ec9cb94ac33de0ee1c5b732b1c0f9ba26e7726e8eddcd62b063a3e99d2349030bff46eb5cc2087d67970b41c9fb44a39d0b3f3805cd0160e6a3f16aa1bc7f1abac927f3dc3834811c6af915c81694026e6b2b1b817dcd46917bd7be97f54432b149ff2459df4d6135543d3d896d6ebeaa278aae35dc576577fb9c6a76fe3bc60c7a1a01a8d4a3b4ca6243c0814542ef41cc2e78ec56e092f59cc0cc5bc737de1111b2376af7d476a09ba1e5bae9f5b0e8e7db94b9fbb95e91dd73a5fd8b9d4d38c90ece20d5aab658ad89269c1b57ffa7f7ef4b2dd550514e1207ad9f648a5329177f5b8077b4bacd0a08ed4c92f95ec1e6cf8b7743c3cee2a6c52e2bc9838b6d098c70eaaf4773b1d76a0fa5dadb794ad574b0a34df6da6e50bbd7cb859489d2da3cb7dd33f7d415a9779764a3bff218f213dbd2f1600f1169eee4a1cbfe909fb8a440fc515e42fc69807ed1a9b66058cc54d8912d6089b77ecba99f40b97b056302eb81456a1095681f0e3c8e47bf280987c3a4415c25585be2cc8d37a25465036f293882bb499c2625692bec5a3de7b37c69f8f64610008e6a5ba5867f2e76f70b05e007dabd01082a60145f0ffe0fcc6a103afc2d41ab1f1db8e7db5941a836c1c07a8b3c6d0028d661f9698cf494deb8e564c64cdcc2c0b4c0d45fcacb729ac4fe55e0bacc98bc40f4b7ca5fc849ff04d6be173f5a2c15f8c9f9b54863b7e5a135e61e47ca4df361a31c6765066817c6e518dc652dfc300ad125b1f7f6e4c374b579c099b1d35694887de2aee02778d3931938399b52fc9ea621b56a0cfd6671042a13a3da456241a75600a3f488b9f48a2c9af41c709f029502a6bc0cbad6e6253c2ee8ceeb7f1d9974d9ad74a8a42067b102f33f91777d82be83d0c97e1d3479f6a6cf3b5ec357ebbee3fc41f6303f3ae9abbd8ada317d4ca7cfd4188695fb60bddb4d4a84e1329836dae2b6676892fa17087c98b09bfc9da3631e66ae848e75e18d1074fe19d990d24d38bf616354aeb41bc2c4ec9853b0f2bd1570ca31ba1c11b0c08d2ded6be95ce8368fc85fee41d7e3d781ff736bc4f8a2928e01568d07bff3d3ad35d0eae878db3436859f02c88f39c7a4dcab060541017f31594bbc3f7655d7c9f92b8655cd2c130c6ae8b5ba29458d802bcbb1da2bd81a32e026e5c433cedfb07d34bf8cd631d753feed857429cae812475900646047809b7f2cd5600e579018fd12bdc2e609e1816301b81ff4008837e20b6cccfe81cb1c8ab6334977f746a2bc92fb0e97cb112a7dccdb98174a63038edf7cb4b6192f17fbe48c77807e4bbc090a881ae0b3d45888b2cb912cd88794718af35f0ca73099575fec35e3896e0f2bea8dba76cfffab361964cd75b96b9194e125174c959008598813ee5392c9190f5815d39f83acfff9f7ca9083412368e1ca62363aa38d084739b712ea489d846c93a463d18164e6205dd57d7bc14233e1f6d31a98fb7adb3cd1fea3c079d317d64b263a6993bfd5c959557d2801f0079a22d322e5650a2b0310b9e97e596cce75ffb7030141b903c9e6adeaded3bb72b85d763dc95a8fdefac87a718caf35588e4f9408d8a98e208f26bbfa82ba4c4eafc57b0b5290e95d4d30bab5e48d2016f072458df3f4adb9f5e6a700b73befd7258faab7496d8d30116d1df91c237e8390b383835bd03bbe9871614ee4450a07cfb70885191bda8ac32be59160fbc61d7db521d0d3ef953ca66fa44d4fab900670ac56b9fb801966a317fa49ba4840be5a803d90926e35ffdead761979eb80cfd686e020a89d4e5d8558a41b79b69c712d2ee3ff4ad35eaa4e03eb1d2aebc586bc74cd32048bfc3f44aab3d4cdfa0f09427e20a9970186ca779ef002be73c7199428ba392d049396cb5ab144211e247419ef2f4d33692c9435de4932d6f9678336acde45389ae1551d01fc9d0ea0fe30e1db9b2efe54870d44f269b8dce1d024e85ac5948e2a0c4c92cdfefce953fe1de5aa1b5e2fad3eaedfee5460b2e9934ab01671c6433686f3a0ae4fc5b5c1e5e2629a20165ce2cd1a82075034096a362f705bf2adf9b584d32a70e999f72e0b6ef8d172084ad9b512b3d0abe1be4ff5f5aa45470f2216b70e70fe02d66b7ecf253ecdfe6d9ee7183edc623adb64cc3edf6a8e1ed2a51ff8462b79e0e9c1a4006ff3eabfd30801c073e8209e1da9f1f7a4a465c37f2c24c5c51d9be8def85944cc88b86a5c91a25c1350da87533c8de0a73c8322431bf9759ea8c611122c149b653c62fb828ec51ffe53692250a4cd44f23c59896cb564202f3453590f374fd212cb577b83838bce7e53ff342a561fb1168ade5286b50926d9a19dbff766784629b2c3f78d7ebdd09db80d046e91dde0bbd2744ef66b6b2f9eb71cb86d4ab724c7b0dd44bb052ee63f04d2a2fce02595bd45600d8781a8a7189172bba974c54fd78c37bdcfc279e37274087951e23e64756ce19eda03cb39c966e17e4dab959310616973fbdabe5036f2cf2658eda7bdd732d2e68a2ce1be52e778ea76d75a45da0dae69efb91f63f10fc03cb4347da25adabef3b61dbeda5db36ae75503e29ae898ba23fe50906c375849e005c2ad38185fa63144966b4308450b62d9a12bc8b87a11b7ba31ef27ef43b8d09109ad033cefea3b3d84312a0f7a738f9b26446639ed99c1a258373a24da057663dd4305ac37ffb8d357edada001f65941f7c81497887db4f86219001958dfbb39f37fc3110d2417c398c4a2ab3034475b7970f0f7cc1152fc1e0b303ff089099eafd87cae5c48b21ec71d0afe96130d744596ddb94a7bee576a2ad4cb724d7022b3c6390478dd8c0781c67bf54969c8e9d6c3822cba3deccc3c4f2d8ee131b03d15265a11d1dcbd9838aa240ebd749a4a0590e53c4a8123ae7e1baa39b18c26d1b102fca626d42cd0b7333a142e774ec7d8e8d7b3c9d7b96d0b3eef05dd3fec6cec591e3470bd69361b0caab4f841ef3eabdc49364245a221e551ca1a74e6dd7a27ff2214e025f6e1a24e7cad6b88a18485d43838998ff5a4fb5555f78398f63db317fd6fac071d6820b04cad2326c0a9bb8d9451c54bd98a52edb67a753b54c2387db43feb9a916c2cd46361eeec603fced424b69777397c14a3fc160bdfc1111ac8141ec3a85a27f703ea1a4b1579b25a8d0d7df73519432e8c22ae83993bc8680eb4a6705e5ef33f45b0ae407a2b0f97506e4f44f08bbfd2c5b9c859f7ae157809d73851654a7434bb98debf35a3ecf3a848dd8c706792edc6c8aeb9fca98f31ff4f0d8e45e52e6f177e6949f6963ea9da0bb41925708dc52d7a5a0b3df41c6807d6045eb8b4163f0658504f01c595186f858d49a0595ce7613fb53dae9e3b02ea0ec867764884d025a68bf7f17dd72dedef532d7bcd810dfe4c7116d1053f452e38fe5d106af9cb57a49cb97057e61f4be973c6533f3a73b48000d18ea5508f1a6333861ed203c786a6e2c845786e53b7b11aff703946d5f036a7210ed92ea89831c7184ec8f22c9757ff52d4c00e5aa0b75cccf068e021b76c784c1d29453dc5f1d514964a9b62fbde22929f218318dc4147b94191c1192786b9350be930495099ae214c0ed3384b4a1564d8a36d27891e5a70c2d0d7d19d71c1dbea88a7759335f807a9beb18dad9c1e37cfbb393a0f6925459ee737577f5025f9f50a4edb93434b29e3f47726715eefb9ec87b09e5e58b145067c7275f8864b55d389a61409aa8ae1c5989d42c44e52f004b3668917ff05d3f6b4119d894a4650a641ef0f0dd58c8ddf22b59870bbc657f1d5c15f6f54ed5a78bb3fbbee9f4d533d1f2f2f09f912cc52600ff4ddf3f09c63ee0af6201d912af11a3f1c0148dd8b80002dd233c0cc49150981536de40881f1a2e2e61e7463f9fd2f67480c492b9420360300ee59b5f226ffa0bcfb05e1b4784713e938b9556029612ed74261822cbf8a2679d0f7e1f071e7660aa3383fa6c46e4337c7ea51f169ed626218195481a564826fe0c3288411ee9b829f67c159caba683f2d8eef661d5dab0662243c9e764021da11c878409f51d71838235a041609fa7470fae3b1762cc66df3962c36b2892850af7325e9615d7a915ebf2466e3437d351fb642b495ec79fb84f7c8f349c2aba6bb73f747f968945a37033e57e93785b157992baae59a501896fa3d12da0cd3a32d64f31ebca74f80fafae97e1376c15a53341c70fb026ba85bb61050f581c3fe48324bfd85692dca68fb83fa20ef3f5652e8c9e49d741f76dab435cdbc1310159b021a0b405fbe82096b1bf28313032e897e190d23ad1ec954d84e3dd932b6b2a677d39e17541db52bbfa49052879991d00c1b0776255cc210d612d69859f6c7351a6dc96ba43cc1b08f11992145b04c57dc480becb7c605916d3f7355c5ccc3b4566358f6872722b7b4b0cb04758290dddbce34ca40d592db209fdc24d7ebb411a6cf53b78365a0b1a7bf55bdc77d65b2f2debc529bc800ba94d75814d1398cb49bfb3ccad999c1af7297665d04ef62d9e7491bbcb63e5a1184e62c21620faa0670666126ed6b52c1b94720668065aede121108e1dcbe925530c1144c43840d2b48f97f98bdfdd22c0e1568c739dc25c8bdcc6f64e0a185981baee1f3a14f85d416be3018faf8396d9d68bbe931c531e37f5643089ad2b06be1d4689efcf5d8d3925e27b0da278060e58a1caf645a06de71483527fc60fcd04ee85f6c2248a44c937a61895c5fd4c9590c9aced83d504327f785a45bbc2e766c1beeeb24089f81274e2ba8ec06e9be46e59d9ba9a2517a94f5c0e3826becc550f0198c6525668e3c209bbc195ee2fda6941f13fb77979c576690ab51b419fa8ddd15c4fbb7b03bac474d4038ec26e04d6696a0235059464899267eafe92608d198ded4c01e1426eac5026fa248bdfed1da70c97b65c57605857c11870a6b13332eece49b7feb337da453c61cb5f708aa282f616138581a88f21ea77a363817ebab294ef3cc17060f576ec2c56e58e7099253ffafc8cba976f83777ceb76243a38923fe2e913ec8f5a7b2ddc2a8310db5d82abb78708744cf2890929d35b5fb69e86d87d3eb83b362185f179d2349df7ad45a35cd1a89a36146974203685ca4531312d296d219b8bd8f07ceb5423d7cb8c4bb83f39a51b659cb6aff3272720f4d6157460581eb7aa742c16b8a3cbd115a37369db5def5fd4f3188a763b3b8b24bfcf27ab06954274f2ab432b5d402042ecd2e0a87d6c3ea744d96e009f728db38ad02dda936f073fe1039d77417e71fa763741b2ab310411c6dcd60d2925c1b5c0220ce4125c28682e35cd376a3443eb08e4c1ac86d410f913dacdf49fc990283300fcba53e357b11a2a45d42d5368ddd7a4409bbd1a674369f457275e447498fcc9f9629a3e858fd6337394bf707723a16fbf09a491f33e8d9bf123f2b4156e134c5c7779857ef5ae1b58392e9ad6d1e0178fba80fb67f2bdfb5637c4b49a12cb8375892393e94bc0d341133b259eaa4c5923f80ff95f45f1187991a6aa0ac66e8bb7ea51ba8bc447d910bfe3ce2bfd0d09051f7180605f74be93fb373c4fc5a531332920280e0a6bb7f803cdcadf606336fe529e040f713fac66a03d8e066ed8809264c095b6e8783007c20c6584398702113228abb9ba76a11f2c275eee0b2a50f406ad6f65982a98516d0cbf4db796806fb3cfec27d68724075340be2e916488b2a48728340f2dbac12d36939802cef102ad82e534628ebf22bb42f365f83e0203d26ebb32cfe3711bdf589ca0df88711625f6c6154400b8e073a289ce93fe0e75aee2f356eceddd611b01340f9327baeab47e3723aeec3338f13db3e02d8c5adaf12e6341001b09c3c1c20f0e2c771c467ed43448f0611332de00c6cce730a641210b590f22db8621c3d83afe3db4e450ab593d7f261e22508469747d566def0328bae9fb0ebf6b27fe55515e6e2f24d23bc54337ef11399e9d269a9fa925f1ac059739f98331128552b631916f436b1419ac5457863ad8c64e05cc6dd7a92f556e988bd8b38aac29aa5fe43cc25cf72d876ce3e49f2dea205b37d1e45fb88b76791b6d3aea3cde04068da919d29b887ff3e8e230cc7d71f4bfced5604cde759a7fc616928a6c57b4ba1132996e15f2ca0ba736796ed4bb0ccb5c1ef214be621d79b8348bd1ea783d92e20470b268564ddd0f7754c5880b5516a8f9410d3e94a97d67f8ffb33996bacef14c0aadb0dee2d01536f51f7fe465080840128a0358101f26046382c96c96e97812d1399805afbd571899ad558871f34758e5105cbbde63db60314524d5fe59bedcf3085a853821b45d5952060e846a8b3637f8f586dbdafe7da753681a1cac9db7771df91d0f1df557833f2f3127c5c65b59191e840be952e2ba34c8c2f33db0a2364bb19569d962af8442c85795c303cdfde74741739381d0a48ba76a781109419ef125b57e98e7b4c8243fd3f09783239414d96d23ec6b689cabcdd63ca858a696e03449061dd52218b6361141a9de734d143850a8349c47223f679b13afdcb30ea4ec71596013cdc4de5ac1cd970426a97c52efdbd85b9cd7632df24898d3d6568aefc614902d3a855da9fa46d0daf9c2d997448d2726970ab2da4f964b28deee39271be87880501a3c9a0feb0feac44b118a0d4556d21b98678e827131887f898e9360e474a5824c46981583d79313e01f25f1cf8d3fc0d4e02376e53df6af01d5d9104b0d531b74a53f495f7583d988c2be7b30db6ec7db1685a95cccbcdcb35d537aa42b49725b0a0dcd583ba971d2ca2140720a23de87d09a9db61a2e8a18c8f783871a0d35c0563846a1242e4c3348c461ae547d5202d0571e1a6acb085f513cfaed7c0984bd1e9c9913eea38c742844fedf9e432b453749ae6477777ce2606f28854a7ce155b65f5448f7de36dce3b669ffe17f32df9a7aada09575426f7b51cc3badf421f7174d968d84e98515dbefb8e44b5ec5e12b85b64166d58aa73dca51d64bb08fa6e9e6fbf7a236c9ab63b1dd098a68c7607eb35c2eaf9e94a152ccfac9cb73aca3af5e1619e1e3feea473b5620d032f3566881b299135d6d64d1371ad2701613d645cd3490ec2b4b776de3a326124fcbb0cf2c07856cc01fb3de28cfad402f4d8fc165d673f3a74162549478fb21d1500f9f78a849499cd80166e988af058baebfc2c3237f713c8d7d04b95f439bdda77fc8889158960cfbc084d7f464a34595c03fb5bf9a78817ef71a70cfe9ebec0352fa5d7c2a9b3d1143ad95573c9de6e26116a8e3955e9b81e7c17324ec2b047ac8f84eb5a545761d56aef222d121668babe7e61f6b4fee222b86bd8fe54f464c4d54b88d59e91849a29ab115ac252f021f69d72b5a93906cba7fdd154405e5f849c92da989b5f33c72a9fcc0996983f2d1519c4f63f744f4c62e829ae6e8a2670c6aaec4749354bc05bbb29b6a2dd10a77b0a7775569c4a6f0d96329b8d3b595e7ca2f0d9383366fc410a163dc1c59db3b2c0a6598ab4cd9e42afe15a75af980c68e0636b98102e841bac7ff3002669b25b343896309578c043ba3c5492a6b016958f872f84f2a12a1bb36f214a9a878e2d7e8d3d748b4e64a6fde869a18ca5e8175b1ef2e06e4f4ec6f59c44be22bf481cf459d888e941e39cb6eef71b4891907290bdef2bc51e18733dccb42ca0dea8d550c8896c2b6b2503a05a9e0f7fe27bb1d6dee18ad76344b27069f4d30c03af4acd259bea95a12ab22b28bb0098792eab513b886f59414ec5cdf3017e87dd142da59393357f121d8668c9a0415964383de8a4f7f34fe69d4d2cc75c9d9fbb5c4e4a982aebfefe6853b638ee692f510f1f280965215c01fd15fd9df05a42d57711e87520219a9bde6c83846742d3593ce8a43e51c01fcac817ebee90c750ac7b1f3e15975345736c3f79e47b3c13e3cf453722d4e138a0e976487103375fdba115cabea8f563efebf5ff7ea539d6936d9c730cf53fd56f0dfb5cf9031f1526805c367ba005da77d8e91316b5f79e9fba74b025886ce71c0e994e5903cb73e92564a8b89f21dc439580a09de2514940a01e0b604619a3cb0298244c685e4da0d1aa7b3dedf3ebc0321225a35f6ed9d6d4dfb37cf45cada3a6ffa63786840ba83fd5c1ab9ceef786a12d3a3e655e5a44b97e75dba8524cc1d08413628c8881cdd5d3fb3d0aaa9eff782fa925dd24b7c107ac76755a6da5efc2b8eb407e44f9ba1cef8fa58b975815b18643eeb0481968989a662ea53cfb93f5bd2799214efe3b5e7342d43e3e6981d05f69ee76a258f571f430bc0938923282fc50db54c40ace5f51ed7509074337c6192f8b4acc1fa54a0dd47cf6fc60f670861964a4aaaafb47778a22a986a27986a7e8df456dc5eb7a7f0c8e21a7934e93379e80cbafe1d987e8b1d771caba8ef42317e342828985c82f7c5c9477b1e889b97636b51aa65109aaed8322000128d41bc1f9c8d6689d3c60060dbe3b733c4cfc48112ca10a45bd9f4c1ba478b89894ffd4f7454a47d516df579686df4f487ab19f6611dcfd4e67ca59ac9caf29b03ecb2c730ff48aa659e0d93d4db00ca715ff58138be9c0ea12f7f2023d4625196b62ac81d4b3e79c690db11a45402d0ad1a67503bb66ad65801ae4239c9e0fb0ce84f4ba60a2f0c83cc2ce9ba38625d7a7e7042a762dfdc8b4dedbb3dc330720b4f223316115b4d5ef218adb17e69925acafa650571c1099ec6934784e6b45898799cabf931144179473bec709c075de309001d2e64646be1ec7c3793fc13c0ea9480d651467537103bb92cfffb9c64379fb4022590848591fff1b950eebc259f468a2ed77cf8a02a698704c46b3d2e09e9951254dd1cfb19f32176e216b0c6bd1d1da0d3a6db18ee93d5079429520ab14e1f8661a41a851f0b0f633363b92224999a870ba67446224444b6ca421a3992bcb155dc3721d0b77a86be16893ea371ada9e18970747ef1cf657913de26d01fa614d8d6513ff9574b8520851758b825b93acdba199fa383a18f249b178f543767df4c3e43008e3b51da5e3fbcc7bf22978a1a5a0660eac259fc5c3e49bb944c6fd3962c3f3bea5378ac7077358c9b5e19ba92bd6efe30232046e7e77003c837d04b000126961a3cbd82f40b3754a9fab5935ccf12c1d879dfa33fe068ecb79140202ad99b1c1dfa1edaaacb12340953f4d764241f8bb7298b0fac8dee7063603c623af54828c4d8396ac2790e08f6ca8a3a1d5c4c50ba006f427b0b19ff26813aebd6b5c902804e2211e50be49bb5e9e957550d9c18b212516dc17e83e1da6fd2b9542891ccd700092759e29bd425165d42e9e8d1f0427d30dceb643f49c9cd06cac6369a20a2a7f4b87b67c42c781f4aaf74245694b8eecd0a5db6fc4855e55f5aaf3a4de9c3647667e3cdc3f6d22e793ee666f18d3f852fee808b0c90062283fe9b746555a500b69091e8b58313a73a15cc5eb1dd1c16fb513b2cef92837698e86e788591c9ba5fedd1b494d6647bcd3036c6b9379498e2b22681a2ff54fa900eb20c566f3029f7abfab94de12f3cc9c39367acfab65a6244841d14ee557b28274c16aa09515b2b5e6feffb55785a85e072144debec71e1675386ac8b1eaf16bbd5c57cc377bf667a7dc9cda5aee511f65758cb03086e874ae54e3a8934bd016a399b5dd6415eb8f3e807c706afe0cd2898cdc7ec21a1e30e93800bfe6755718f9cbac220c78fe6b57f5ce9775e6fc4f7e0e04936988d0d3bd024e2d9ca0d358dc7590bc8fc3024ce9c105933bd0bc970cfac21648d46e62f5c21152d3bcddcb39c88ac30394eec3a8d6617da650c7657ca4f30e53392efbb1a610629911b902d51e5eea0d0e724d567eb7aa5c21a7159bd1ccea9bc86a78823852a50a099b8fe1cb5fbd9f0f4c59aaa87669c69b87ae060ed1906e2e5b21b11ac35bc63e1a4747b84cf749810d1491e7512864f405561a51d1ea012edb24ddd72f1b059ecb4cb3df235fd5b8c6bd91690a23e067767e04a3a6ee484183f585473374aeee5f3f96ae126df6da9432fcf3234aa37309f92f861a2b179f7bfde70302f13bd3576e3035e8c529d533c002df78e542d3cd3e53f35fe7141e5ff8f6aa0fbee8041b4fdd529181d545ca574095fd326ff393e71938a1d24624451e5ff7ce3cc8aeff63d1e639408a51105b24490ea41b8faad14558b09f4a4197977e89798d7942bcf7731bef7e756608eda0527f220ebd753cc6dda42893001a281f2ddd6e2f5a537615ed623121159b599e926b84377873be8ab4c20e0196a4ad2905cb4a7f9baeb27f0771df1036bd1e92aa60326a46d2ce41a436985e0b8a2561fa8d6e7a0961fb1f2e1b2f3fe2bc76722357cb565c9903be7cfae74b8927c5cc7bf9ba97763625a46cff90aad5f8183d57f0c9ed7ba31b3f7fe44a220f0d8b4189d48d98d0033762573c8b646dd32ed905189dc60e7999fc616cbb1057ae4cb16bed2fcb35683d88b5f64c1a2c2c4bf6b311d9bc8db63ba1434e683dbe2983b0d84492e062a93e5fe5e931d52a5b64a47d995f6dd429774efffd877e7c3e4853b6f274bff137ca61d243f434ef438814c229b0fdc3ddb88cf5351ff05928b2a547f2512a021ef9fb2168ea7ae0502d07f461fcd3b36d8a4617246f96e7f517124ddcbbf59966e7ac793c6cec4808f5349dce7ef116afe0a5671a49b7508acde43abe80a587e9eb4dcd62af20b17eeb671a8ddd9a4409e9434883ec577bffbde1f357a72c97bde756516e193aa41ddeb3059801d3185db34f9de1513ad9c4181716667817ad116a461bc032be7f5be191e4c327c823c2d12926fc3408cf4b60137569fa95e48d485d61113c3859e8e346d84d2a6130bf7e6d909a779c396addf4a465d75dd7b11392df7695f769d1af50a590d43cb80047d99f783332a213b820b1b4b6e776ef580cc9fbfc336a17bd9bf5cc1e30f6d7682b71ea20746120a4bea2310e8f6ca9d9847c036b40c409612518bd2c7d1193b1dec96b4850df0dc2da4bd1d3ac88910f0668796425397ecc03bbbe60e8c1e03a0299204a80cef02841f521394adc05ea16340bd4aba8a1d00672c15154301a959844ecad0dec2f66d2976afae49eae67f4eeff26f917afd52c4b0cfa0da2108fea4728dc91c17b5738dc796f7a5ca4425e0372d995813ba76f3b9f39b3a646cb2a3d3c412f7c76b88d5c1495f51ce71f8aa9ef027c0c007fd3cfe94824e3eaf83e791c87aaae476ea5913377149e78f16b0c4dded2d787a6d50b3b7a4f37fdd24c2de61e29873a5aaca53459cd0f9723f30591d7e416ff152e5a5af2f5fbba5ad81e4ff862407bdc3a02f73ec50ceaccc19e8e0fb7c837560fb6af0c753b02ac09b60cb4afb5bc20721414e2ac216b595553a2b3a665a250cf8181b636b0fd001245f399c20dff12776bec296321fcde8357d8b17514e691af5c9ee0f3f2f2dd9aeef8aac287ada9441efd36ecdd747767c5c0858b396be17c7ab5e4e11d8f42b2972a82b28e83d6d1c311212b00a4e61b8e3ed2e65febf61de90f44d4d9c6f88bb58537acf3ea25d46fafdbfba9559367876e1e80d7efefc28392f222a77aff86877b2827abaa0c4b9678d36a3c6368e38610c9361799c80fcdb028b2a14f6682903610dfd9c7f9125330c8430974e3e2fd3ce6504e28a5b486c13354b50595084e8c4a523d8d38cebf531b233f82c22d777e378b383c826eba5b9955ea93f76e31ebc24057f8fd12a6cfeca3c65fccb37de49a50b98bb81f71957cecb698d61ee3d774f4089153432d82e5c8710d07b8329597830076c3936f82e1107fad83c552bd1a2dc562bae019c9f35ea7f43d0a6e38f14d509b499ace6c23d4079dc4b4e5986cf6a323c9e310e5c817e7e59a9a7c4b2032953ae24f7e548fd615f5e27c5276a5c4ec8f71cde097d89e027af1aa6de771ce1158fcc92536bd1930afcb44d126bec75c7221d84279fad3898cfc14970491424bb1530b2750cdb128d4104968763e83f03faba953ed0c6b1e5e9cbeaf758f7a75005d234b6eb5bf2466c97a1b852c551d4e40b43f4c5eed6a25fb87ea48bb241fd978c1222a3267a6917eed21c42cdc6a176f528eaf210196ae05195f16947c85a1ccaea7bcc526b2825a599e85bedd250976d2863022e380eaf418e4a7810ecf60493258a13bf3e96568ecacc7218095cff3f6765b21350793c85b0dabaceecfaf4eacfd6b7a361ffa656434ee48af276158d194d6cca8f05811e89a47b81029e70a7bac949c88b3103b1f82c589cac52f9aeb437020865271b4cc268af5a4a27aa26e70fe34ed0b47ebbd6d275028feb749601630c4eced13f5832dd6cbc59b327aa11f555ef0188eb269792e79a2d05217fa249986141d0eba7003f0d67ac1c6755f21540284774c5127b0d5193e99ef38f5b662fef3ab16a868f2657f5f6b09701d9933e59fd95aa34167cd57e6acd97138e6f29076af80cbc0b70b2112dea9975c27dccbd04f932a36bbc0bcc32ceedfe6dd00af9d19297f8ea8c62a86db1f58fe5333fbccf2379a3f56551b04634d068a7ed1213950c5a0eb7b4de0afff143a8d380a8a8715244b3d073fc2792208b842169ce0663dfa42029ac294bc2d5baf3e90f9a1a99b9120a1b1bed69b38b88004fb9f76180db6aef1c6749a409e8cea0e443b827e10a5c0f078e63d1f903481bae263d425f410def669eb29c89b7c68cde5a426f879f5e91348f417333414bb0814886e9e262f22af18999ca0fd114221571907c56b22f505e2132cc69004cdb3724ac155eb8ddd5dfe858a2124bfaeca1a4cdfa0c804694db63f9a9fcde07c9f682363aa91f32bacb447f2f58bfdec2f2913f4561e71999264378fd4f46d04cbf0e70be8e9be4546409c7499594188147933c8de84278b2b8e550502fd5f66a4cf4a15cde8d3f2dc95edf874db89e4805e6dab908baa567cda1267d34d7524ef69708a7f4f30a44d953d1aa3a5f5bae8122ef605f18e3e2c2166a059d7d45ed08e10f26753211324b42328b0c9d3648d908bfe5aa33665551d731cbfa2f0458feb69504e5cc4bedb6c68c1add5460e6b7bab4fd87574b4df02578b005b5babaab05958d427f89c505d2b70f0c36b0600e26ee0b4b92cae0f13e0eb1dcf0c49993a5f320caacfd4fe886e49c558fccfd7574969fa32bad230a32cc7365bdf9bafa69ffc63c33d67adc57508b0de0392e0c18ef7e2867e15b897a1672482713a11b3a9f58fd6a1a41afa4d6dcf6c6f3a49eeae6d60431fbd911c0b83a17e6a50f77c59b31567e94ef68d624bdc976c2bc2998cd776f8272d2b9dbcbc06c629c58e2a94f9591c9957cd387afd1d4b2043fc81f4f9d4cb8bf1676754b198e6223b62665c61e705a4b26ad440829bc117e8c5660eac68a39f550ab71eacc64f7a920efdacd1e2860f84f233376ba0bc78d2909849dd38d6bffb1dd076423e3763cec945eecc0afe5190cea46949160e9d28ad415997e23a3df4341a353ec5eb0c0162b7aeb8866c33759a7e8645c32fc464af3746bac03c64e70d0d33ba56460074a1a06675f02d3ec80647c17c208b3cafe21ac0f02d870d2e1dedef7aedec5fc1ce0c86aaba865fccc2a09d87abbac656fa6945d13122fc749e3db7f6471cc5300c49f325755878ce4c13fb173b43bacd36f2fb675c200041be27a00d98317e1f3b793db026e3b4bc7948c364d5a6f7ae97199f7b4c856d5f14933298c97fe6e7d20716aa32b9e322fc1b9d6b68cb1912f96ac36da6d5e8814dd06c94f3a01b13e5f05b9094b74c041df3c0e224e4f51be149f698da2b374defe5f243c63064c46c957fc96ff01ad270966e188773337ae8cc59422398c7c699f9d493b232c88749fd67b240a320707d8072cf7419fdb6f22b52e75ae807227d5bad33aa76aa60ad89dd845e11182f8f3cef699566e22436f0ca0a747dbd3ade0e33e498320429211e4d634fe5038efc7a3eba14219153bb77b346429bfc52c3277dc798b5fa02616c234f48d1f3d6baaa45ca7992b806254555818f574a6c9b64a6b1555928e7efe749a7d0976326de9b40194107652eff1e29d263145b7649abdf60ccff2a5c35193b5b7905b8361abe6aa9e6a260adf301629fe137026a0976c363c2bd8f99c9fbb5451df182393e527bb0f8a1a1b285ce7bfed27b9902ad0e4ca2ae2cb81e17c263de34fabc6cb06120ca89cf6d0cbd0f337e8281abd4354b3baa1c0e4b726afb1bffc92b457482dc66cef80df19c2dce5de5cce7e1f3972dd1ea6e71e7f36f315dabfec835bdd7f35521306053a9ef4f17edfd5ad2e8b7f0694d8f1c8178ca8df050bc3b6548c1dfeb749cf7c291563222938b0311855aa39a4a76ec5460e19c4424651b49ac18366723b049b2f1a8a08e815e2d2f04017a7901bf83a0a7e867855edb13a276f69fd2efa0c2dee73b5c714ac043e91ac86d0d3d44b47827f1d200e1b2ebe31598181c60cb1fadc3a585489f00d7f860cdcee50b5faaa0e4e8bb7825dc888ec09456d19baea067020dec9b465648128eab227f0a397a1987764c437c021f79fd39020d0eee6de38986309965bc3b6a068227c67f9d46bd4528af197e5b2578ace69fdc19ef5f558259a90f595fe91e89aedf4649120000


private def table : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, y => wheel % y == 0 && table n (y+1)

private lemma table_sound {n y : ℕ} (ht : table n y = true)
    {d : ℕ} (hy : y ≤ d) (hd : d < y+n) : d ∣ wheel := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    simp only [table,Bool.and_eq_true,beq_iff_eq] at ht
    rcases hy.eq_or_lt with rfl | hl
    · exact Nat.dvd_of_mod_eq_zero ht.1
    exact ih ht.2 hl (by omega)

private def wide : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, y => table 1000 y && wide n (y+1000)

private lemma wide_sound {n y : ℕ} (ht : wide n y = true)
    {d : ℕ} (hy : y ≤ d) (hd : d < y+1000*n) : d ∣ wheel := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    simp only [wide,Bool.and_eq_true] at ht
    by_cases h : d < y+1000
    · exact table_sound ht.1 hy h
    exact ih ht.2 (by omega) (by omega)

private lemma prime_of_check {q : ℕ} (hl : 2 ≤ q) (hu : q ≤ 200000^2)
    (hg : q.Coprime wheel) (ht : wide 200 1 = true) : q.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hl, ?_⟩
  intro d h₁ h₂ hd
  have t : Nat.sqrt q < 200001 := Nat.sqrt_lt.mpr (by omega)
  have hw : d ∣ wheel := wide_sound ht (by omega) (by omega)
  have := Nat.le_of_dvd (by decide : 0 < 1) (show d ∣ 1 by rw [← hg.gcd_eq_one]; exact Nat.dvd_gcd hd hw)
  omega


set_option maxHeartbeats 9000000 in
set_option maxRecDepth 5000 in
private lemma wheel_ok : wide 200 1 = true := by decide +kernel


namespace Grid
private def wheel : ℕ := 0x57dc88afce5c2299c3a00301bc78e1890245d862e045791c505a450e0926498222c8e9b76294b02b4b1614c9463c96d9d93ad06e1e992408ae24b59a0a61b47d66f973b88ce7d1dbc43bce0215f2dd24fa816382d10118b12918ee0db46296ef61c94814b5a7363441431b921c421aa58ff901460e18b380b1513b3eb74552aaf9dd4abadcae588882846a5f6ad0f8a271511a2d64bc1c75229ba56cc32bd773a15f79110635c21f6b35f899806f3d61ba7eaf26bf501c44ef8f15965e4e8905db379c06455021364b11e3f4e45956d5854018d6bf79eddf7b7eec8d3be519df40a7afce7d8295a29552aae79dfb4a25e3a9341d79abb60dd7511421a744c6e24040b16185a1376564d55361707ebbb9384ba7aae859ecec626c05baaed1562313694f09cc1ca62a509e1f90fb99522e9fef219a913a76f6aaac84a224f39d58a3a9e2a9dba4dcd63a43e174142adf2c3e2657e38de54bd14eae22651eb73ff3b95dfae80827cbeb1b7c3a0fc415be2959f7611953a220b8c283d041de4973c82efa1fb5d51fd7b970a88ad35b11b6580f0d72d7d3e9d13fb329610de7da48dee381bf4031f4197c72c9c8c7580d3856e1f3b7c26cffe5a61dc0f61796ee137747b7e97af0d16a40528d0a1c040cc3c37ad175331dbdc7f6118528895cf61af67704e5cda6977fda5eae8198a6362158ed2e6973d62622baeba0226c50de333acb748f4035473fca7c1800c314254ca6cfc0fcc81afd4caf56f7b03749f8f95836799583c884c96610b535646b6932df2787bb5d2375c929c6bc9d7ed7130c13198bf1c2ec70f28bd7c533db4cdc775a394aa7bdcfa9129428fcbd38403e2c6eb16df8393aa9b141c395970f74d46ea9b2075753d62e403d8c05008789ee9095f59b85e95e23891b3aa4c66c5d9307b90505f0b07123fbfb041ba4ed8ccda485b4dc258ca38711614fedef28dc318e7435884070963cee6c23b1f730add9faf48fe8ad6b02f1c92068e6d3962ffffa35fbd08328ecb03986628e49f93045eba07b89cc7a2ffa5a3706192d3ae180a4a6de0bdc7b5d32942dab2ea9d0eb13a3bc2e9a8b7409820cf6201c1cca45d6fb81c085db865995cc0b07a235312647da4aaa7d01e1175574d5a0b010c9db6bb7382a191f3a0780139e25a2d870b1044f23a68170a3f702108e76118ead8e75491d5e8640300801ae61addcbef647dc323a140e20590e05148ca5b039e07317242f498270e282b32a295e9d4b54bcecbbec73cb6bbe5d2990b206b3dc9327686306311c720debfef505b410beff795ead5efd5143ecd779208094f9d04e3c7dfb8705c3e4510656388313430aa24130ffdbb6eefe0f62dd54cb146f284159362695de9aec839231b60f1594c666f792a19b60993be7ed39ccdd9068069c81ccdfab13677d2e8859524c7098e742877225632e991af0f96e93a9f45a75f59ddc69243b895cf41603808959916438859c59a487bca19318e40ea70d2f70dfc4b0d557377a91c1c7eb0722af5055b5be6ff3961ab6eda8d341d831089d550b83a5fa1b89e8feedb27d5dbecd9f7eb94caee8229c618c7932663f81f0496bd7ef4e02cc259c4f7642cd830c2f409091e158fc7336a0480e367a6e6886933c812d75acb63f3dd70051e43ad76a5cf0c974ec7515453a0383ae726ae7e6f2edd78a90eae7bda63894c3c583ceeb88de61727cb84edc6cbe2bdca84cd198abc95828b9e321556bfe27929a83eed6869f38a7537033a0bdb7092af8f122fd78fc8f8d2cfe5b3f8c9ce8831820fd7decc8a6cc13034afd1d37c7fac5059456b1a868ca4fc4e1ac2c4223b8ab791f0e5b29c5a7386b285cddaa7064b22752def56b72ecf9b9168d900ba30c7becdb9aedf70d6ec64995eba7519e8a779507b85d5e548576e2ed7a6f0a2a082d8f8c8b66dedb5b3641910ce4a19498ca5f7b3c554abe5269c5d0815115acf953b3951e63060df3150fe26bb815a0d3665bd069069c38e0958289b00b8d51bcf92171c5eaa20fa645dfb59198eb24e3800dc88f79db70f27293de46cf4697048f7644dade78b8d00cd1404116de4232c0d4b369b8aa7f26156815e7de560430c91f4d6747cec51c9aad97cdf2e90c123b55f5764e4abff869ad2b79f937f00a96d33c0673f123fc1e738219e2d4de9c4b673d62e0eb5b1325702dc49ddc75350df18ef3e6c7d43414ff9dafe3d4e11325d971254fafabb645cdb05de3aef974e9170242250e93668c16202e001659755e191b9860094c4b454edfda375e7dac321d28d385cc3a0d5cbcfdd523cf286f9740e2a3d0aa4638ca152f16b477e03aa430e72457cae1acac9d39d77bd0ff0010330aa08162e726eeb0de103486cf373410c8a22ab710266ccfe51b8ef36697c83f0dc38dc60ce2ba6448792bda1ed01d0bef3fe00b5d91a0d76c6c4dedcf6163688ad69337c32feee8f98ecc29002b3cda2fc6a4970612e161a7998d324ab96bc36744a222676f246f4769992bfe87c645e2f71b1aec03bc18312acf0e1030448aa8bfd47c002fddca39fbd59b07aa5085b2fa73c34d3078338f57d394054c1cfbf10b94760daabf436a67a7adcae12dbcc3891c3677b0ef15abbe34cbcb6b2027c3feaa370a8a1eab652c450a2779986fefa6d67bff8dae9deb5f224ea57075f56711477852bd2c80adc07ea4c22ecefb501f6df5e9a90c1d423b731613aea1abc2211469ba2a947d2a91a4035ad77d6cc08d1fc875dff82968fd050301516b8cc5be7e40163ff1aab906c9684af472b13c3c6a0cabaab135072af8e2737f117ae8ccf58bfc84653983492fa3e4ea9a5ae046734a0ac258a182ee714ec587cb9a6a0169f1604276c8f1ed6ed7592bed5ce3879a784e002d5101b76ce9938be9bc42dfb12c5afdaa488ed57521512501c05ea746fc2488ee8247f301e40de64c78c5d1c91152dee57e51bd7b2f9a20b933b89cc9dfc5b7945ad488b7f04eb04648b00a231be5b41450ae2cd6b3414762f1c822fe18a03a5f1977e767354e206e1cab13c2e7b3010b2975ae91438b7b0b65eb5f420fe0ea45f2078f9ff2208612fc8a9009b389a1bd3ed44d51c3e26fdb51347b8818dabb4092b93ada38a968f55785b9cd29230dfa875561effa25f3f3b469daee0683cb71ea40259400949a9097f0d26471f77016323d1b761a2e6f416333c6189346441a068100b06fa834c823b1a1f04360b91f4a8e99ccc46e1a6fc2a690e6509ac745526327c181afd444f3dd17c5fb24bc22e04441c965a0aa9ef794cc93940480360bdc24b41a390175b75938a74bcfd72d0e0bffc2f6f9ad0d5c2e62244e7e81295f2f0bed8c1ef0ca9ea2088a87df434edc6fbfd7614e6f7cfafe167fca9ec9c050863222d900b12af236d44822ed9adb01c3341fd1bd6372fe8bc16b7a99d52204f338bbb114e439039e6c30f5741472a77fb567d22b8f41e3fa1b97a8fe3869e76080f28a01b50ea79bb195fb947d6d4bb5fd1aee49070211f6acbdf808952254c7046c903dbddcea0c3338f86c5d3f54e594ac7092b5e08f0f879a3f3d28c52d39d10d6986e5838d1e86613bc7d2f7124f7cf65853afd079aec6950c6cd4f4509a4a5062822ec4f8b8e00e32263506ab03ba88ecdf583da677e036d120dd08642c777121eea255c53df8790e95b6a8592c0cb2a565e4a800f45c07a4eb597455d06ac37759f0d9bfd4aaf49b42bf2bc8b2530cbf30e993f31bbc9d8b4fb008def7d5d289ce3d6df92e522d3ad8598d0aa29731b383b70ca482a07e4ad8e84ff3b7ca6e7df8841ee96774f5e8341b0362c5128ff78db4cc8d737973fbdad405dd2e3901d0aef903286376236790e721d97dc44af31c766f11c9628c40b8643e9ad33232692e9e381dc435c0126532aa2722168ee8bbbade514d74b9145fd4998d186729a890e3e25be7b456d4d832554bb4e3f0d20b84bc189eaaebc5bb395d519992e62fd17ec85e322e4141bd55c7ddb7838aca569d1438730db08c93ff19570c1572516d4a62deb97f624dbe0559968c08de4875b0d5771fe6a3eec1606881ce6c85f2fdefeea123ea01c6e33231348b0a55c6c053a01b37105e8313db5c0f4d56ce292458eaddedfd7aa1ee4be7f391a2a1c76f1efa7ebc122392d757079afbd37d66e5a27bc74ac3cfaa6ead21ada0ac87a2456aba921de8c81f18b7f70a76acd126a0a68ea0424339274377384cb6950ca7d5b3158214f696f95cac43cfad7a639c41a8f82f9026480848247647b30414283bafb26cd912003016e6125ea1685bcfed7d4906fdded21e8360e154c9fe4c761b2bb18ede806627c92d0cd4b3fe5ab23d1da96dcb89cbb21e4ba33487dc12610c83346f6b4ed450b40fb5aacea69f36fdfa2dc41009ca36ef32a1ae62721701e545dcb6185178a1a51b9c0c777ff2179ff3a2e73372f62ac90f0242e3d908246b29637152660765fc522ec326fe271c3817544f8737bdf4992dee63a55e602ddd38f24017c2a388b5bf721c19ac36c37cede08e8e229b257d5e3592d76fb101dac3e531fe289b1dca67b1f9830f594a9b21e5ada821d7d5e78231d7693058f1b6f8e4e1906817e8f40c042044aaf4576f45155a711df666cc54a0c430d397ea25ba88d59314847fc1b2bb75bbb9a56d6bc7ad0949c8b9ed351b7b24008e9b701975093baa48ad5f2c6790c1755be68134071abb25d93cae1fe7a4bf290f5d120c7e784885696cb459b8624f7d8ecb85f507c82692fe373e54de84b74ea5a32c9029dcbfd56344df9ef7091b66cecdac963233a83c475a36b272a794e9dd1925ca14ca045be46da7a5a71dd43dca53f5473a3dfc02c182df34ea2317c53d4392d6220542a1f072c07374a0ff6198a2cb2db2060e600e2afa722211b62c0a5493735e6969b17983872ab4b0fc43f1630f272efa8c7c3029eaa7bca20e3dd5aa20165ba8e13e074e699a4f4d4016021adc4ef0890812d0821ca3197c79b8857ff3ced88d2e4145bcc6b91d435feb397e66662f516106d8de8ea44e929a0b5daf33fc7b0c728a249dd6e09977464515ee72ed82abdfd49e6cf4218624bfd26309bcc144466ded5a0ccd2ef6775db56de2c4faecdaa1754bb65d31c73178635f8a55e9827dbf66a50e7b31149fcafa1481e660b195d8cf3462cfcf6efdb77ae314d02464473a3f72ea7cf51617ba9b93a1cb81f07034d5a2b7c112ef1b8434dce70de1088b114d72764c2a163030a9847b6a23a1f938368d3d777500971aa0514e8c8bafa30aef98262ae3b470d41c0cde9a4296875870b4ca92afd8d6c84dfc2c94b10448c2916c0ad783309305c70b4c1359daf926a53dd2d0688cc8a346643ee680cfdd8a844b200b3230b44e35cef03081e52c1b7a54189ae831a062c887b71a4ac14a4cb0adbd32d0b16563a6e2b8bf2e8f42fe077297b1bfc819801220058d331509973dfb585ec85e82c104fb8a272417a61a69fc9e7324a33feb7ad40269a602419f137fdac6e0bf3362406cc2bfbac19c68a138bba9231f9f08f96abb59dfc10f4c54e48a1faba1407a35571aada3996c7d596fe337509ad940c00e63180cf857af2ad9b0669255ff16e0f9c971177008e6f6903e22ae4cc7b628233f0cd7699380fccbe2016edbebc75e6e9c27721e391ba2a70ceecd58294e7312792fe7bbffccfd533049999bdad3013a103adf9cd42b20cca34f4128bad21f1d2ee3720a2e98ddb9caaba475025d3577560baa909122d94179b1c8b75a2400ba193d86285078276508a954367f6b04fd360a52717bc453c87e4a393451a419535c8a07258dd3ae8e86b3d1fdd811e21e244b3df15a84510aba35251c90b1af9a8c1772ca5c589fdb8b1ddb8e9038f988323ef0b9a6e15518f37adc1d85ea8c0d7ea7c14ca1b826003468a176113b62ade1aef669927938f568f8ad1d553acf4718c3e9c536ec3a436b231bb9ab5912c51a77a599c66c32615114e8405b10464355fb88cdd76378a35f8c2e68ef3b8479d882e64a914c918e1c8876d74ea82bcbdfacf6fe8611bfc176e2401f7dbbc26bef718d727f7d80cbdd9f1beda0a346c3ecc47ac88ac2bac9db350c400954938be0415779b38397367a42cb4ea5b99796e8fb8cdadf544ad5358a2864dcc2713836145e76cf64a47c6513bdae4b32612195673cf2e381481e5c8d2472aa4c672019fadabb89b98696d08c8839b0e1aa423336ff28c911d06b82a4b6224e4aabcd45ae63a96705eb11323ab6c58b256b49d8fd89c4505df90ea8f501c2605d4e396196942f2b7bb7375d9eb4ee1ff886b8d92d032c127dacfee3cb69eb9283c80917c5b5365d575b3ef98f2850011ed5b467235b8278573bdcaadd45e3d06bca0fbcfbbd55b0ac1ed7a9edd76bc2b402f0241d19e7fa1774432225209c67b4c3263ae3aecc5bad7480215a4bfccde31802e4f6add65bb59f9d9b6a8b6d39ca46c8da9eab19a97fd62938ff9449177443d30536f9a370497e2092911ff9a6b74fa581ebff149d0c26981f8fd8877a57c427a95f308d2650cd4fd46dd1730e648cf2071ee27675a53c14d7b9c7a3e2a65cb89c94bdbe1bb4ef8c16721d67e3cf6fb8894e85de17e8b0772af4ec223bba244e18468fb77f69cc2507a253c906a9fa45722d9cd3643fb4e654d8f8924c2844cf2025f71c7a1d09ba7d2966085bae2d5ef7e1dffc423581a35aa21cf0f5b9f3121381df9211b875308d2fa5fca978a877f29eedd65578aeffe20dfcabe79f30355d00c259fcbdbd60b304dcca111f98c882f52cfea10d553c3604d08dd65ab3c9c1aa642621f1dc7dc2130767c71ae9f96c959f41ab16adfb2059777b8f29fffbc40ef3cf0d1417a5101dd046fa31d1e4d05e9b851f1be07a86a424cf85705d768385189d05853d8eed2578efbb5f6865528bd958c32cb4181e257e3f643dec6ab98c26c71c3ae76d304146cc799e9afc385b64ab348eacf7f5b031cdbe3087c5a731c9de8d4877aceac4cc021f8353b284795c34a8e0dad566cc2124f6f937e1d96e904f28152877235d496a6c457a90ef896cd404bc2e07f30640b699b1701a97a8fb53bef5f803049a33769aa44554718bb6e06b94b2883218fa1174ab67d5174711d60c55f8a4b02c899678d6a764244c78a7bbbe7de1c2a50daf2cdb6c4c273d6a62c689e70ab430174c9c917e563d9769476555ce49c0200f4adde46f27d53e6d26f537bce173d26410ba540461a8e5aabff13c0214d16a3cff2d3fcf1db8e465461bf773d16bd1575cef6ee932315322cc251e7d5d4b191a88d360f4af45d89b608d960a39cdd794509ecd38d91a957b4f9c5a46c76ccb2f1e6217110795eb8415ff6e0d5b815a8eeaf87f46a5a74005bd6940edee135f0ad735263c4699ea318355b9e4217db90ce4ecd8bde2d083ca17a98e1511b38da35cb4aaff59b66b628e6391cf6ab81ad16ede6fac9469e29dcb4c352002a76529910736c03afb4a09037f85fe289c248ed2433ebddd798fdcf93b155f6091e6eaec3442c96a842136ed9aab08be0c6910564e614ef5aff925b78a8cd2a43969d73516cb28c98919f9bcce5dc05c00b774221599b972812a1848de0bcdad6db7d4f6fd3a31726fe23b8cceb4f0d01c2783829dc6b5b1c4887d1be704225fe77b3861a48cfcdd63b8cc6f3e5f1598ee54aba861888232d6f4298cd0fdc2d8cd91ce8b2da9ae5649ae0eb78b1b17d7bdacc21bb41d146d79ae7c63954431b7252dd856cf419b4099a6081cd99ec074713a57c09fb954c1f1668bf20b2b2ba49c6f44e174d47320ff08eed8d995c889c7809fb7b7e1281907b2290f4e6cb9a26df25f47b00481c93a0f91ce4694d15c4d701f53ee4098d7eec08e4f3ca1254cc45e47037dd47bb87305819672ccb6c72c3456c061786277af437ca4d6d3a1e0483c41abed52315c4198d1d31eb83d11ec836437d3a4bf842238a227a1c00bdf1649e176c68b1e6547db3fa69790e7c0a8069535f59ca5fd2d799281c96c9f531c50576202d07a28519cd52a727f0546d6f85974f0e1d9a73a151b45496774b7fe040bf6a163deb026f6f3819ddca670c7a7157a96ff07e02f5e04715ac41959be256ca0e7b77d5c81f89d2022bee7857fa6a94372926e67ddd30f3399d8ff3916fdbb0b393d0b5255df45a9bb6f99708801a6b151b6fbbb83f0f0cd76bf213d8aba7c107ec89b7655d61c7ae5d557d256d81a00fca524549183a01026e9829489b7b771e5eddd857351969fe038e09f6e12ea62c99bb7e8da401ac8cb1a80d7ef6797adc6c0ece9bac7e0fbd57d6a7dd709b344e2380a25b92600717dbfe26c73c4597698f983a5cc497e3e92d1ad426659bca7727cec340a33413cc3375dc397905ed4bc50f14255d3bdecc587b3f56acd4ba3aaa0281ebf980bcafadf05f2174b422bc59f3dfa16b8545e0e7af7c86233b70fbebadadebd8b849b31dcfffb07b1212c9da8d21dafc6661f5a6cb61c2a2fd0ba3417c71efcc2721edef432ea8600e248945275cd5e5085f74fd02429f7b647f4bef3d8546c467e46124c3d51130eb909c842ebd632bd7050e84a4eac3a26053f316724adef9c3fc5043164becdc840dcb74e14bbfaf9656a043b07760ca7b87bdf9cf982f239a0d0f2bc15feb48c85885969be6e8c4bc1dd23f4278cd1d93b24668174680bd5073ebc51954c57c1b134b4ef4eb5714e7ffa45025c417a5fb720ad9cd3318935d8d94733c76f04ccdcfb4f49507aa3924daa0e737c6577c7c5cd2dad6db68dd137ec2ffa36c94af27a0621159644062a4621b4bf3f9d790243afc7f0996a29270f7dd26020a7a83e79f4c62d2d94c74382db2edc2eeb2ed651792a35f72b535214f6965f5ca20e7a3706ea88d30a5174b1ee2fb960f2e6f915c8457cc917d8c5270340a0b6e8a82b3cc2a7d059525d38092afc1a2953aa75eff5c42a71a38ca3c5fb53d442e6ee7dfbdb802d5c06d8dbdcc323903e60edf2beb0e41a3f9bbd8b8fec43b48d381535860eb9c946f711ebc365bcdfb540f772cc2eda985baa42ecb0df755c0f119baebf95042594d5449c925f7046da5dc6e7035965af4031886c4be048768ef794fabafa3679bed2917052b9b9dad6944412487ac2de75a3425492eb415e23866e397e1c43981cb3a4fe82f1d4b7d8057281eeeee27929db09c95da209a8587a6a539a50d8577ddc171fc4a08bea9d92ba48ec377ebaf5ce11c16db00a206b6825b96c3e7192a360f9a93d4cb7831152851b11860e299dcb122719041e6e40b70ebd918c48f4151abf344721bb8551a9074244f9caefcbf9a5dbd531dc9cb4914e0c9af9d5a0ec138e8f90573104433fbce4d0d3e38ba64c3256fad11a40ae0169f94ca9426928994e478a72ef99d6647fc886b3dbf0492ebd1f693267f2dc0535e48d8fa109202f82c7bf66fe4cdb6ef264dd88fd6eafae1c0edfb13a86ac1f5aed011d7df09ec05cbcc7b3210354d3a8f58346f75c51c94d0bd968e1fdee5b4c00c698be70e809afdeb077fac05c0967ed4b15c525cbc57252130ac6ecad9de2bd32cdc4653410b5858c63544e17e64939796f19cb47c878b4a476808edb66e7c5413215784ab9fe92c109c87864f412974a6782a0f35705fa4c780f5aa2811ce03cdf7a34caec92097b9f28edc4debed7b0610054fc99ca9539e7531d3801923d22840f9a6e48a01b3cfab1226729d9f51dfa8adae874ce6c5d2c7fc7e903e71240eb3149c8b3e3f80e872e69643a22aec9faea03d029c66c8736fa07979b86e7f4208d8dff7d62ccb2bba8d4081703b935a019a2e7f2cdfb0496946f7d11a219fefdef25af6cc4b908677afda19afedabbcb5dfc9ae61cc13fbe9bbcd86b31caf4cc7f66fd8d451c283abdbf85cdc788be5428a99d0473407494f38f512c10191cfc0b1b8e6e8c30e2967ee65d21ab2004cbd43394606d214654f12d5a8ecd9a345785b30747372f3e121bc7b9eb5ecc7ae493abfec72805df504e0620811456e523d3fd0cd8954e0a133e75365b0251a8540a78da808dead74971aea504389ba7c631157111c655e8225a4b4494de93909130e52959b46fcadc0fd95292dfaad08d33c9b568822be5309dacea949cf79ddd659e39bb6d8a347a60a53adfe903a2886239526774ab08b31af39d76c05d813eca5cc5b142e1bf391e31693bf16d0aaae15b68396b3d957aa3a0f4ce6bc936deb59587f444986669b67b075b89a583f7703c60ea222822961942a24c6a3af3dfd01e7dc1c5854a44fe75ec9aeccd9850f11b1a767f780f26b3127ef7c0c17c17e5ccbe0311f7391bcc026e2ea4657a19b5d0ddd45a05920ba4c1477b1baaf0e3e3ab8124ca034aa2d0d7a4b86e8714027f08080bd5af807363f07c7c01c63e6f0539c15e4f091c405ab6ab90640c7bf82ee8940ae2dea26f5d4eb099f602fe6f5dc631ec9d08544e5daa2eb4ac2fcf1e137f66b30a9fe6b6d78595e780f3e06bd02d129e80fbd09020525bec1de2f8c534007565440986165936e564e91d83b625562b8b1666e76c08ea8e35f76d266dcebecd78587a3995f9b40d2f406c28458c0943f2c917895ce37a594beb4907d950a9c970939dbb05bd29cd4c1d882992ea0731bff8a7c7b627b37c581d67198d700ce9e656a78f482897c5af51d48bf541220e8806dc03b80b0a95ac0d927e146578c9056eae49dea3b45be1459b7c0f64c9829c8a3332eae3070c2ec10562cefea06c9d07cfe7d474db60f276cec640b3fb969c06357c726bbb24b3285fc7fa9fb161280c5a450e586afb1d15816880109be6735d247af0bbaafc37dd47ea10987053dd571a41aa0665c841799444434206185ecf7a421323cb6b3dca2c12d6b716b25e874311a009c5f40f5632b6664d7f30882e3a20d6ba74f272b7d94ab4c7d43fa00a1b0d577f123807225ab693c7e08ebed189ce1956d50a2fd9997a8c5749ea8d67e351a7809514dcf100ab26c62607e6bb2ee09a1c6aaf1dbdfdcb2eace55ec3209b13069fb68720058acc4b696edf319e8e794c8412ab394c502e7507a2a063e4608033f5cdcbdf282920b01aa58d7133790de7ad517db1d5d00794e157b1e7af4d125dc48dd4a8820c4ef99c24c03cb02484d07e48a0353b73f1f2d76c4948e65aa3861293d84640f385af052357205364a2ed499eac08e4cde49d093aed977813f6584c0d796f26ed01689ec6a7eb7185d790dee54ff196a727acc8fa101208983d6fa81677ef2f5eca77583b2518e198d9d3ebad584f7ba712fffc1f12351e48b4fedd8a7b39913bdae5e9260cb0af36aee7d238b959d90f81fd153010ef4c7c031bd13f206c8a91dd640e0c22a105e67712256c7d6ab01813cfe148cf51f9ef433f9a53a9f0cfe7e5a6fadf98f7499d47d2dcaca34638ae4424dd20806b91b60ce8ba39fe8c4f389bde6ee9fc48e7d18b64bd631e063ef9adb5691c2f7d3b3224486dcbf2195e088c5186265d5302520f42f65c22d6856118279173f6bd273cea42875607f471075cf492eaa17aa26bcbf47adade10396f0b1ec6fc6c843131539c392e83ed28056c7edaea8632f8cf27867b940c8c9b525140aa7bd0ae3ada93b95e6301d7d024a01ddd84361256bc672564c1f8323e6a81cf6e9c9a2de05a32bed3efe852bb71f82ed9170a4cffb230788670797abc2604a553891bcf7fe47d8a71077855797f937a108b604b1bc7f501e1711bb7fae3ae430e7951a17a8c23293ba562d7e2aeb9c5c865904b20402d8c8e5defbbdc93e3749562a281535c6dc437eab52472af2405cc58151a98b8472ad882aa66e09088e2628d2ac4e96501c7f935cb7292fc88e463e284c88325bb651d4751f9b918edecf62908eee6e5cc2e863c37b317a723847d2fb3ffa344ae6261260b578da100c217310ff7fe65ff40e2cc27fcd70fff99ad12ea28fb490d1530f004a01fd0d7b108b2d7e515fed42d9e9150897d92d812dd078ffc17ee55ab50d592a9a3d9c6238ce30eaa761fb91473f767c39eaf57af7d19cbbf1e00e17c8424d8a7d09ae13cfa9d0946bb3a91940b8d9ec8d0a07df9f8d498bf4f14fdc3962bdcca5d0690233d050f69b01dad45dc2a8ecc7fefbd1ee1ac0a831493774b0d0c27137582d0c5e269fc05ca425276f3798325263746e1cbbb0dca5a7ab1f58ab34fd28a765d06c18acd6b00d802bcb46977f6f8abcae08f0a2832a114c5575b979908dc94fc1bc9bb46fd350c8ff1e8790d6df21ade8455beafad4fe939cbca6067587fc7abb7a1db6a34d26fcd6e4dc499140e0777be5334941cd038421fddabbe9501cccff5350a8d2d2c6c548d97c785dc178e1ce9e61f83222e2ff493d49b4c56006cba73870873f65c868f89e6fbfb63552495bc6072840dfe45317da5b593e340a5c9a7a68975aef65f0a3d8a42f152724171c11eedd566e822e652c73fbd770431229e2086b0044d97a0f5d257d88d74779f2a8a6d27ded552d5636196433f616f260fb65a01732e7b04f502c46c67784b30606e74c96e02336989826317c73044ff792f1327bf255800263a5da49ad90d7f7c7f9479c38023ac465a2b519b44e58ad10e05548ff75d71a174359a6c0349c5c337441bae02af6fe2bb862f326e0282dd798d3b68e62939d0aa969d6c1f2f43201f6e32a73b68ccfcb44e31e43d3f8d9c9dc1c03de0bf5445824680db3f571af47cea559082f55057df3fbbd1da826e96bc742f19aa66880eb38686aa4fd8a62521057cb85a52dd70a252181fee7a1fd809b52f26d5283ce3dc5bfc12e5f270c78d5a69648cd9feaa7cd3d0385849c57cae300bb63e8dda686865940b764c5bc1a8c3504ca3d03906e003dcca15dcc5d29543dd7b8d4b36d32d3e53585f4f72a10b33a82ed875df3a9544946deb6023dbedee58cecd1b3c06af24dd8c3a5db240fd75dc23e86e000813a43c8705a886cb23ebfebf73569a5a9dbaaf2699738a1facc10ed78f67c6628d42ee6b89981f9fdf004c48adb1abf1be0c54f127c9a7262732215011a90c937f3e2347df60a64053f2cf20ed100bd0a383a69ca6193e4619090a6a045cc25e2243a81ca81c71f06ef881d859be1c3ff031f241f3a11a8103fcaee4861755023ef985d344dc69dece37c9d5ac9c18e1d000e60d4609163c07c4db5c75f43775dcd7cf7a621d2000fba2ea656724c66b96ad1bb65046594cb194be631b1f1276f567dc2129abb61740300e2f792b848093e9ebe9c1e76bb6649ecc64c3a0d5eb6483817fd2e476a94e9b6779312e27018ac1fdf98e681b0b96ac645688b79670004bd7272bf70f7b46617e2dcdc7407d9174d3b97efbb62e8508e3221e716970d0e52df1a5152e8dcffe67c6bdb6b1b9bfefaf8c420de24284a2ba8ffa32bad9d1e822380e998118373f9c22f4f6e8f62b8a9e477dde67b53fbfbca4055209844b1d20614f67ac4064f14217b2c56577470ccbee665fe8ae195b8e6a754ac6bbe266ec751f2a26e724412cb344e36a64eef19c74fc19469ef9548573f69315a1aca5225cfbca03be07392743e683ac393e942edb7d2e38aae67132abc10f140c158f2ae1dea732ffa61996fd9604aed6262c1cb32641efaf959cbd6fc94b3034ec8f4b1c0fbbdf651d23b59112ecb9c61f8b2ee524fdbb7e96140ec3da544ea7d57c0ca815f76128abff957f63ef0e453dab5fbd5efc2ad1f78ce2b32d1ee1a26c65298b3839b2ce99328afc29485d688a30a09f374d02081fc198cf1fedd02e38b41eb5a36de8733bbfd4c840b56ef5a17e9ef4de0e62540c9503da045110d1860631841f162a5150bba30fcba8d0965837759b521b02638d67778f42e31e802e8b43a45688e18c925c6f7bc2f2db340261fa8fc1fc86a6fc3551451a5e0c630c265b7b2818f36d4d08e84476236400ab95a7a652e45dc8f9ae19f8446e0dee9e9ab52535540b3308de3e110f486e633edc0ab5778c4a93d87d8e2ca878dff9360a8286479136be860889569adcef75ef85e72d2f509ff534c2828209dc6afe3a4f5d01c177be901d9c69ddee173dccfab0675ff85052c247f1533e03a06051acd796d50a3d242aa419b7bbe5d2e827ec7dc025d8e26c4fc715b954b5f5dd6fd6212e75879c19189e3e0569b6c7fb62e7c282d214bd83fa061485fcfdfff1b3887935eb7f516b1fedfeb361254d8add3a75c0e49b76c75c03083b2d8a787fd13b07f6c06a9da55ff7d9cfc4e6a5ea5418dc8b56cbddeb1656e6d98ccc8b98f0b8013448fb5c48ca7df6105aa4e91a5def15364ba6bef2d410d9ff4893a0b0545a6019c6914f357ff79ea457c9d7efa05742630a779aecfd72efdfe9c16e587487984e00a9731b1afa6589ac06270407b5f933d9df5ab8568ee89327f0f1acb2c4b570e8e6f3b5bf930b719b4f99a376abaf3eb6912c809fc4832895774f720769a3a4a1ee8a33e8417a5691ca487bf9dd4bf8a1575e37de0b3ab3fc630685816f3774237c8994e3124e10a0320cfa154fad652ccaddc7105622d1a7a630be8804ba6cedd4f90c5abf4b1e36867c6ecb8cea8c845a541efdbf4fe2803208736ab9e869706120de46d5e6a38424c56b6eedcfcc95abc8e4ea8222eb5a44d6494ee077def9ef58c2d9273e8c701ef2bb76747030c17b3a1414c2f4eaabdca6b1aeb9cca6035397692d327d93483d8ab72dab28e6af252997d1b29d78f06354711e351114357fb342bd4e00b3c3c1af196b7397c0d3c5b3fef3b0e26384108e2c5f3b938c9899cdaef037df073c9806d861be8b31346b88494fd38f3c6e41394c47b7689f2f0197457de76d239737cadde59c0e1f04c41dc6586bd31bf1eb6430b3e8bda3005cba3b223abfa3905bacc98a345729cdce398154d83f01dd54fc81661d4eb6fe1601ebafaa89439f76585d2adde0a3f39baddfb06ed1b364640a16a32ea502e853997e3c1d2711c91c012c6ae66dff1660f2eb02b94c295ef8affef8750fcc0dfbdea1b9d7555993a33962bd168bc8aba44ad0dfc4ab887d44cd9b84c4467d9b1723c9992be1305dea503797b2a0a136c0d7639b18810257367ce8f8e4e9c7716598a9454d28de46f1aa4ff9c8c9cf52fc1a5c2a1321ed8a14af0451e1ace920d0c011b290d16c7b7b778048a96e4ede728ccf8269b90fe3f8235379410432d0c90b945b52d99d2f73f287f5cc0401a6d67296ef73eeb1a8d2cdedef373bd2daf06cca9e77839d5d7ceccdb7d8dd6a5707f369f794f4bc0937428eb7b9990855d136ddccdb83e7482bb18b15aa39c8011a8df93cc26450a9d377b5a685c57af1453b9d92053699f2b6ed1d912c30f5b1766d922bbe155b3dec263d5dfdc6d07a7f3d6dd068957210ba4e0ca0d280566c9bfd63874be639d20b032ea39615745739286ae425f1953adcc3b741ac75b45bb0dfdc89d4ccc8a3e67e4d591f4c256ab30428c244167c652843a25de17ee9f774cfe4c5e4997c4a773e203197b2c0f1f42d721b7496d14b2cc13f7f0d57b5c7755d01ad5acfccf9e85996dc1cd15652db6fa84c717c1a79db24c6fdd62b5504a25c2fba93bb2858e8f2ec577529dfab1b18f3ef7c8f0d66796590c72b9d7ea8adfc33e4b668c4e584e6fc30b1a9cc711ef3b0908eced621d0f7f8ee2d917a0c54495d38edcb666d40cf5aada169b6bd1e3bc68972405861515eadf6ce4b3ddcfb9f7b74ef130dbe76356712aa2902d11bf6087f115c295c6ac235a387a65e0f37557dbe97973216e28dc7e826b92b40c5550571a203b8a9a9a95e75a8c6851990ed3f914a47e2d8ec0233d570e7ae72c287f4248a24109860168a985d9ecb69f703d7fbea4d71c1521bce2bb01ebd5a5f7346d338c6dbc3c874159fafa0dff9b274eb969c42b394b691d77e38487d36210e6732f03963e8cb46e28421553b6e669e88e011e3a7c0cee20f53f36083d6df81667033bb6a9714be0da9b26f65a069e3ee41a05c91dd032a99ef65f86c0b94c634f3e0fea00e6c8bde28c3ba75a8b6a8d8707a4cb716fb638df242a70162f1f1661493258c12af7f88307931ec979e65b05a0f8c056a9a2373813b0d061265056ef2a5ed8eae762eed159ab7ad91396bbba8c4f44507f490da003a8816606362922eb7d77a36ebd1e57a7bd7f0e12af6631c06e41aa8720da99596cf3f76f0dd4bc5cd4e09b20bf99df1dbd0283db2ee129b0992e0003cb70640e3f1f4e09697bca9f188922d7826c87e8af17beaf718110b578175e3fa8b720c968a0abf817a2a46f02ff8c4ebda647f7cf26d583ca22da6b97d5066bd9dc5c89bf7fc2c26ed20c4ace4fc46b959cfee37a614f51ee831c71107a7f87b5e4c79c80322bb66b1ca99df42e2bfc5b83950129fad6e1bec79f73d73b0f4a684416fffba6737b51de2dfcfa497bb0f269c61074f6c9811b1ba298d3e8be5133d74ec50e4883291abc1499581842bc762c442257ae33afc38e0586de62c9f1331f4f6cc7cb99b5a7f3b8b2613f52777f610e33f49e8731d5050c5e966bedd18681f865bb7b4e835299eed2ee2b57bc7e7b65cc700253f50336284e95dd05559cc79f34a14e377662990e57e9ea48aaadac58701ce1c1e020e201512d6ad51865acd9233415bbff1cce5112f5dea07b9c5bb57f70c05006f3bb2c99c5dfa457a223f8051171dc981abcd0cf691b96c091065b39860bc99521fc5d532300cb6ce0f3e0ffe17d0bf567e393f3437b2c253decc1682cc1ef7f083745f0834ba8f2e0cd0b87c140a475f454b019c1bb7c1b708a91be89fd3314617f6e33008e39c74ef735a07d37a554c0629511de003a5a8b7a8c0e71413076c204ab6374d6aa71f8316b9fc6350274930f6eac0613c67af093d1a62e40f7c4150afc0ddd7489cf66f9cfdfbe334e5b663a7ed46a72a2b52d8bcdec86d518953150d139349906bbd76adfdca1a97abf85a4f7fe75ae5d98b4907f11e28f4b49c35b72e621c0747c723cb7a925c704af7454ce23a9e319e92b86832c65c04a5471c50cdf160ee73dc59f845a71b39b8c2158c07b7afc46771809cc635e7128787d4dbc43f95980493e9009da8c499efb1ca8644d90a4b9164f399fe6eb91af9900f3af68d7875c914dd2823a2f4ec28bcf4bceba9c56cdaa9017e5e04160c721cb8abc9ed951f51fc23547c334d8de5a026ae328c533154335860ab14003f5e81eda9fe5497d023b20e8bc71dd57d36fec8e8ec707415738e10da477b41d2dc1ef4e6ed87718d59e8be2201b47ac6e04a31fde09a5ef3c0ceb9dc95c41f072f3ef121daf6b5450fbb9a6cf1b889dfd8b2c6beff0874956724f5116046aa46587e4f605c7645c3af29e4a35fc2a2fd7683ccc2f7051aa191c6ee28c3a11532b5f464173510fb3dcf059e1d7d262246f01738d5fc45191e97bd4b21610018124812d8824ad112778a11f7c9c7ca5ee10f9a0b6a1563530d548d1e239221c482e7705234396f0be8d3e404f7b32fae31539886ee21f00aa889ad1f5535fc5e55cdb7134f87d09b43e74b7360fa45e5089c8f929b1683f21202a0a4d730bf67abc8b15ef2ae49018d9b98b83f95bce798f4ea33b811c4eb890cde563e2fe1210b019e8aa9cd19b943946170b2a7ad99486f27184898ec8d51b28cb591702dcf7a965626b12e4dc218262f42798269f5b35f9afbc14331dd4c0ed8fe7ba4c920f0f1e2e3fd5792aa3a779fd975ec268c1d3d6b5c0eeb96cb42b74b70165ef4b2ed8bb725cb6310cb4a1d169ad0ec80e8c5bae91718902af015051fdcc5309320e9b0ef7e8ab61986e43a5a7488ec546183da6cd6d501767cc9f5dea241a62bd021096486b3f321588bfc448263559f7f0418040c3f7ef18b6728d39d3b6aec8b84f40ec03c63e3f45d945e8d7636cbcfe158652255a20f205ef5e2ef7e00490fa06367edc7c1f56206fb65a2a8a1ca8a8e67abd91fa161d11c07192d956f06cef681ebc327a0de4a47d67d171786bf289fefc8fb1aff985f3ed88ab5cf70847d9f6dee30e3f45e2a39a89f44a51c3442c0540769c4eb0eb5d4017055c1c18db737c7228024af307097f839c9afa343da47c4983d596d909f9e0e949a1d2a2024ca94b0b7c6fba54897d16192ee6a3d2ce5954a2e29d8063165b8242e19e6fca20004f76691f994c010a72b4db7f6a4ca5b5534fa13cb64dec1dd2c614d15f8ebad61d4d362719e6b9529fea3a9b0005081003a95845efa32c44f0ee59b8ee17e9dcd59da4368b0d38e55d0c590cee13e7250a86336333b7eb5cc1e93f11f9c41f10b11d55f8fd5e98b11ed5e3ae5eefa515e999ac62f8f3d3d74775c04f6094e87713dd95a6e8e73bce55ceff61a541daa1cca20ae1d8b1d66495059a4d1d4768a5b544ba2c5606a008cb2fdeb8aca858772c671b86dceb973aece50cf08a7e6e126c96ccd61693f46072a71850f7a773ea0df80e194c637700e6482202be9ea6532e1885f9007e6208dbf6dc553dea16ab3f8cf25eba4489a41b952e08912454e59bc9e4fbbc9eb9d847c75a363cf4b245fe28193445b419df252275667f85fd629c25e2b310bc5293e45c7a33f8799b117813f2a222c2851eaf3ca5fdb678cbb19d7daf7cf889ae98a472156f147d94d3f56c33af689683818e04d71e662c7400a1912f311367a820c15b45396b4a553d8a0163a0d91b6a84b88335b54ef925822de673a33c870e5e835b8adc0fff9c43351b3f7f67f5c0e82e0d5f47f76f51e8e0899fc5b7d48b2e9125169163b546ef5f48b694fb11710cd2ef9694311bfc23d0f5db7a4956db910e8ed25684b60f5a55db11c879644e2eb1fcf79787d00087be1cc341d8c386bf438445780fdbc6b459065d1f282eb348ecbed4edd9d4d045a49e802b72e387402b48f50aae0701f0b36c928878cef79feaa6b8325c6c02c025032f472f885e32b8de8dad76c235aea2a6a881262e3bfe3dd73587a00e6028aae0bafb41a3938bc271becaf8e7987da20b0c3a8066a63736179909f554f8691033af568c5212a52c81a844680af009718457bce68f685d4aac05d85d9b0eba3cc2cfaad62de541d1e56cb04a3825b0caddbde79bd80bbb8401328ac471e95ad936212655b7ac7c7be23dd80a3b9b407a0a7f609a1356b4bc55a976cd00c98aec714593ec684f324729033a1ead0a6b410a6d57585a5690529a3c25ef1f04cf035495dc3152d2b2de74482fbfd0fbf8d335b7d5cff5925ba9098bbe0168146b6ef07a2434d7f03958a0e75f37de1872e519299025a8cd29d8225ad1f6d69a6f57e91b3015280ce44cb705b665e2f405ceb2ed4eb097b2f9fca13dc5ddd1ae9708cb2fa0b2588573429a92279725f6ae4b2c6cf4adccee6df3cd51a782330d2bf445f1b158fbf6ab4fc4303d240f19311a7b8c0636d191f505f590b99a8afb9f0a5a17979879b58e92a7ad3a4db0eda60ee11fc267f1637e69614a05d1e0d651539da27747aacb794b6c767e1da1a1ee7e37392cf070e7bb8b0db583d7aa39a826068f885cae336fa7924aa6c0ed5dca43b1ff97286a49eddad3cdf31168e25cd36f280b51615152cac1d28ba527d964af39f9df5f9ab234625b72f7f2e288b04d0d9c4a42a5582e35e50d3deadf9d30a4f8cf3684be301b41d2ec8270e99699c19534a217823a4b2543870c05ec4064a5ffce49b6582510b8a0d76c67d58b2b80ffaf16f169140c157253d2b2c97f4aa37562531016af33a21a52f1de83be335a39733acb4b690041f59040c2605655af9bfa4fe579629aaa06965c1305596c7f9b4306fd08c6613284684472ed9fd19e2e72337c17adc83686f2c6c2311845272a9a783c38b3e9ccea17aee72a2555493aed290eed42a12ed9d832d946e1da7092973838d8a2e80d025de3f2eafdc0641071f6f2ff2cfb21c7d6ba2f1c8d37bd5b82d7d8a7301deb1532539b764dbb6ca755cf0347a57f5187164eb8efa6465a876ccdadf8ae5fef6b6ddd589d35ab7a8c78a498207ca8658719d4c3e4ea6739fda82d0f7036a0cd474f75d84ecdc403d9452fcc11830988aa1257c8347c16aad83b63e562596aea19e176817d61b5c301685582a20294c17ac8ac26662c190e5c110bd3f8d3c4dafc5961c0ed8c5f1459165aa59b3712c63332edc874dc3024b24a8bc53b472371ec4ede0d2a03f5cd9cf5192e7c8e3597c19223653558d239904fa47a4c2e20708a057ae556905a51fd9f3ea787af37c9445827a8690d0336244740d632fbcc866360f745e13a2086d3cbc7a31f9001ba743a7e4c3ba0f3b034e3c6e0ccd6e705ca35c06075c3e8ee90b829345323c9cc5bcc04216685537e2dc0292776d37c6f91bb6d14e645cbce0dd845e4f31ea6192a4f0adaf01926a24d126e33afd051193d34d63788932d436a8e8f3c22b54f40a386dc4e6091a98bcb0904a7c8d151dda1b4cd0d6115e6599ce8d1d201bb3821a086451d2c3701f4d6c617b183d63f69a62497c022fce011ddd6471a3da35a99f1d83c86997de1a5c3ca0f65db9502138031e5173eb4cde76b352e7fa8eaac04090d412b533c5483290e3473c69f219f592b2acec04fb3f72036df8a60137bcd8319cbea8103c2c7e1544e4984daa11fbf5712d79416904624cc3760404a00f7eac9dd87febde230b98bcd7754688ccf07783fb634562fd6cc58041ad86f693c5ba23b65fae32af5f8d5f7ce8a5a4993c91a62a4e4f8df9eaac7a1c4a0bfe92fe4502d69c13ee57d6cb681d0b16c3e3e6e76a19f74831a5e4df1f42ab38ed6ab4c7d3cdc82bd111e1e2f8f5c6646b421f67d06895c07a8f80ac907c893b240d6bfce50b97629dee1d607167edcc4c3a196315ba3f9b4ee9704e99711780aa0e095146f9dd50042cfe9553888ef35d6e254f4a7277746dcc090b6ea0ab10c258f14051f6e2daa1cfdbc9cf5422cf7f1f3c6418a5bf629e1b91314fe4fa59947b5322560fbe5f30bb3c881525a2d4b666c62c93e2f7fdd6f98d6be94cc7300d785bf629dfebebaee752428560a40f64f7827b574919778a1a5fc092d75c96679da8f3c9855f175db8e9f67a7c9151d6d5a7ab0dadbea062fdc998c230d5925332094b81b0bf29bc93999de19cb1de57f76c8faa1ea381c3b8334423e0a76ab52adb7217e0ff526f0f945ed44f8e90102451b02eeab294931815d8b174102ce1d8576ad9c61d0b1db42fd5f12aed0d8037ae8161e0f59ea4551dfe29130452b4e08967d54c720c3a31a22b349bae39c2468a486bd1706da5defff658f5c6c043023ff1f7bf551776d15e4bfbcbba2262c12fb02ec4bba34492555a1571b6174e5b0529e7cfc4a59d209bd2266b8ecbb89e96e33e6f7a2b8dc6f6805be4635817b21f22ed9125fa110ad02bd03b9777ba404a7eaf890410a58c556637f5163143da0ecf3b89b62897819893d1624614df505ada6fa5206c2230d357c2384d5d386b517bae65292f43a51b63c9a23550d7d78cef5d274127842bae1978582873630d5457d2dde10953dccc760418f8e769033c967cebf7a750d6bec353209bc04ba148194aad816995cd3ccd76fb33bcf23866e8f74a2db0227bfbc6effc9ddbc2d8a78e05f2b81aeb4b42857b85c3715a6faa0a002c34984b268ed57728065e239c77699bffad4afe9b95dc20e7264ef804aa192b59632612b48569eb9849cb897f0c09f413555cbcd086a19cfaff299b15e0f4115b0beb612aa2bb4816587a93cba2ab458cb2161e13645d797968f6a2ce3c735703133283cbc215b6aa0484603a0581c8dbffc6aceb6a0b083562dcc2b589c057d560185be7b8e13faabc0ea639a3eb6b286fb24c11f5a2ed076f4f80b6d738ee6855821d97180d0fa8a840c0b4c6dba62282c65b86a99fba28434fc9e7597e79d98ee12dcb47da71e5f94e34f2011e639f0b2027938fe285868c7a0e00ee795ed693df8ffdb818f6979b1859cfbf0e5f473af499ecb9d33cb702b6c5ac4eacd76a4dc59048ae1f1930e6bd47810461a376ab515676731e2ba0e7ac73e22cb80af1e4931d2bbc824d445f3c94d35fb0fde53d33df4e1b9b199e59b37538143426ede85c1bdf8e3865ebecf47abd1f26396e8c84530b387636289742efde2ce9d0869f87e949d4adeecc0e2b9ffa9dac35b97a58ceec82b82dca8d11d4a9ad28c8330d35a63985a16fd0e75ea73a7cfd005bb04f14e0545378eaf33b66d443062b7acf5b2a09e469c0b76d3b5367e16751675d68b2eb6d2dccd57c196badb6620e2930ca289b155026c46c0d1eb36f978a23f9ced487aeb355e9adea702df604294ff5dbe6dd9698ac87f3385aad0a4e51c7995707e20fdbe7353f5f36402170cc174d67da6dff1d596af23885adb9740e60d03ec792a1e37b70c2b0d8a60100a2e8bad62e649d5c28a402a95e96f388c63962ea4b8d3375ab4b77fe306d80d9ad255efd01e73278860c56d476714f47af639e8f9afffe5666e29c86a26c67e5e047093582a7402f6f4518f5553d3083d0d928b3414ff66a819774380a90033caa5cfb30d7dbebe317c09705cda34f28f20f4c56dd74ce8f07c5a857699c7a75aaf51230122ed4b2d31a39a3c69fd0e647f48b3bbf196a0e12439b2421f001c4400e017dfb4f0f75b7c1e7d160a58cfa884e0e622a27381a916c804997ec9e384714b11dea711fc8317258c9461f58b96f269b60958cceaa301ec5422be35ed2d5343c8404e7e685c80742275214fd235f09dac5d8c31edf357824a0ea1f96fac5f37dc0e280e04aa04c37648f2a710a3afd46ba51d1d663336abf71ee623308b948fa82e721f0a95a74dddbbce69ccbb086ad45c99adff77f9d697e66535e44615e3137470374756465ee7da1923db9c49c90c55ea91ded910f164e6653e00ca93f033799b128d8b1329d38624e6d8b92a9076a839d9f6dc4cc226f160b058a1d581ee82add0443be963265212cbdea521da06a94a7540920a850e28b96947ff423b74fa6dc3ca116bff8384c9cff4607e38909c946e640860458ea16c7db722a5715fecd8250561f21ade1e04d2a20a252bc8fe823115c2c691663af0ec0447a942a025a5087dd5b558abec9fdf7cd702433290b3c2e1949191fa623628d60339ea0cb4e664a8cb24a27210a302b52a2da797c0a1840d0b06f393ff1fcde4678178f46ac426a7f799c298983db3726c29e9df45be45adeb2092661b3374670e62637d21f8d4ee89f4b3d5b5b633d00dc001f6e278791663c22fe34cd3204a47766f246b7fd910ea3c04cbb0a00e0bc9e3c0edfacd11fff5015de8da11b8d1cbc434f1ca5a29ff9cb37c8624bc712b3377431aceaccaee52613afd2ef10566f0116582c47ea12b22feb2ca5c10874e853add71d59f6558d622d49ba80cdae7fb465a0366d9eb160b9096d01dff527ed7a1a0f1059760683f823f683f4109558d6f5571b1e32a1a26fb207236e9c08c270b7d4ea87da8ce96cad348b544deb5e97968112b1170e1e29f6a5b46eca92c064eca0b0cdf73552f62ea313bd4e5dcca2bced8e5c5ae449fc4c13a5fc5d72bfd7ca35b1634f2d1e375d69921db2a6c3c4f3fcf8745bbd680dde8b55014c4fda6c948f1e5301b9142f61028b5c185b09cd21fe3f869d55b5cb8484ddd4b8f7d92745d40cfcaaf1eee2eb90a3919c71445f597a5e14cb03e4224ded783592351e1fc69557221da35898462c25ce7ed8d43737c138364b3b923f2df8e8d552e2c72ccef13969932ffcf8d39c66c0e3dcc3ce6d7fdc83c430c28e35d96fb269db23a1f53b4132e51872dbd9b265a18f9073a0cf91e4f4ca73f702e63ceeeb361807b2af79887dc66dae505dfd9499a488b38978636caf249931846522423ab97f3852902cf2878c685ae00e43c4e42ae8a0f55648df898c63b1c1ab0259a4d7aeb2ed9fe0e0acc0d14f0a58d3516795ad80e947d04ebe3413fe5100f714aa76944bb671dec79b9db320a4df89dde8fec4a142a7d038c04f7a588716e92c6fbacde1a37184294f6f3756d4e570c7911d6c48a02ca1648a14660425bb5063e23fad44f3a730c1f1aff003843089e7193846ac1a072f8da8711e9a06b4615c9082fda7e80928cf0ac328efdda9372a1b70ade8e2943aa5226c3f246d51dd840695a0ee2b76dc6b0363260eeb123043ae5772e7351b740ff34b54de05982f0d2f065d6a5cbb4b6698218af211c799b9fd1a765fb5a7eda068413502307aca3c8f3e6eb2dfd0b3d53020a2b8ce484b7c4b9f4663995ad35da50218f47a5437dbfa75122239ca308b910f916120a92b9b9aa3563ed51d6782a3c6bec44131bb3078b7acc41d9f9deca70122302ea435e4647a546f4e71f1341708ef4fc6f7f84baf4a8ce52fdd7fe7bcbcfdea7fee7147286d2b8d38427b13c6c9fab077110f435b098e31ebb27dec591c05ad6e6d3f62e7927953c6fbcfe9ef229c77af2585c3db29572af07dbba46bf9d82c25cfec6199956162929c1737a935240acd88244e19306afedcec18f7916d1da8ff1b151340b41b1ea5da5373eb3adadda97836d9ca0ee684d67ca6357134d8f6c5405a46438adee99c22ec4eac6893c887d1a7beefb55ef174ae04223e97152abc924b17213b8064c3e4960902a07697212c6580bba84affd82d5d55b7f42b309401d7ee138e87433ae08b28bda2ba9a1734c3a546d2b0d1ba9c18210b20f9756d824b01fb372796937a87d4fb173229da07c356cd61c658e7d74914dc4effaa714f77243ca2f1ee4ce39065b4c9edeaeb84e9e9512360657182d285ecde5facce5ca6e6dbc95d951f523f661cdf10b27e526d58dc11114f963755d1307ab1a163888def66611839887f1f435aa40ca3b3ca726910ebd97a656aacaeec2e03d238201f65b8eb516f67e631e50f88c8f842773e87eb8cfa774de9c573116408ee4d934e88b06c983700edb01743d02265f2dce304b474a4f45854c2c51a204cb7af553d0720d8fca7fa1b9cc09a1649bff3850674988285a4ab81c7fd3d0e195c1bedc23166c6557250d6ece49e0afd654e6241a130b77ea31d192051302ac0a456b94ad9c4d39dbcc44cbe27a3f0d67eb5eb890e17bc81ffb37ac2050a88565bebf898d5aed9a0a4c5a230e8aca29b58a80371612b8d48eec694110a5b1f804a52b4764cb2554d37af300c33e193b65acdf641ccd7153eed40419398a7b2b492a4ee0c35e407b212ee782b7723f42b1e3d009cb6651b37117e82e24325418d3f0d3f57760e04dba9c5d898c72ee6b546366b262c25f056ac405dc61694abb93ef30b7979cfaaa352c979762f617ab2560af1eb91c0338abd5949b54901383c7b3d1629584ce7fadbcd7b8b134ddb567b1c95f3c8f8aa73b44307a7e97fd67a7e35b0768c661c2176ba2e70761de64e154f0a55ebe8ce3ed79acc87a7c52f7b3c6a7311863c9b31b481437719efff1a3317daeee5a91369d42ce36fcc7c755e15cd4327d0b15070b5eb056aea5e9c90e2af78724a37fa5419d8722a1be9183c9f325d894806f553ee5273ec2ec70e4df42a9fa31d54e199d9b1bf540f08e8e836ca47a26f59f3319ac872c65ce86618e64c2baf4064f560e222f5e5ceb2e2aabb888a8d083cf98635b9e1d613b05deceb4394b999bd8c485dd490c29839d0d5841020e94cc7d958d61c4594ba6e4605b898b323d419f749b847a3e6fc8fb9c6c1b78a60b11c21637600e1fed00007e0a33abb6e1648fae4a9babc8856f24beeb04aedb28ecccef4606847b155d09f6161af311ae95bdba9ae81dda17e4057720591a19b042239f800b32e8316505f0edb88206b2a943d41a2c8b3c452e6c5f336ad77581bc394a404140e4e8bef53243317721859d86008771a665e0d85004c8023846eb6513d7f3d65bee9ea41548bb7802e10647094da4c5e1dfffc3358747ad5b65272ba1b935820d14cd6be2d7277735f67258ac151375c455b89aad91edee2537423cb1a069b1803e568f15a2bd2536c35f982fc359b8eada1af9f4f9224e1582c726893b8470253e418af326a36df3f38b4033e5b8f18990b7e7cc432c1a818a08d562dd95161fe584b1ec8b776fbb9d3c3f8f67a2a0041d67270dfa2b59de6fbaee299d21dcf126f2ba3132e3a2301f38c8c60439f1b7384e67d296417d157ccbdbad9595ce2d0adbb73eabddbbbb1cab7248463c6c0d5179ac72ec1c7c5dd58f32e8eeeffd2a5c983886ea74556bd431ea2669b03d03de020eb29a7161874296b0d48ccacad87150d0d476357a02d1a23b741f0c288c3d27bdf54b95927c130fba618aabc463bde62c42d341b6270b0af620a2ccac4300b253088fde857d3ff6a58b23a90d84037a1b37e2eed475af90303238650af41572122b5d4ec34c72b84f2e089042e2759ad8497c8a9ce9d5b6043fd8d44196a49684a124c0230a6e934272d20b7cd35d41e643dbd6f92361a846f991c22681071b21ab052d9f00e680e3471045ccb268c3bd5f23a31cee773555b024164ad0db350514223c8fb1be1a5aa8adf86aff35c1568499d425b0c5a8b6cb8876d7489af9348242123060a234a6ec8072dcac9c05cda79ff14337e82bf12fc358aa343b7cf2f5845e6090f09e3dae65e83b782ad80a0a897f67db20ee911b8b8ca41f06023fa64693f2ec563ff392cc77fd306832801dc298af1b29be620c54732de5da326a6dc2540dbded98210f9d5b1ea9a2ef533c6bd0e9c7633a361993638a5397cf0f31541b70d236695417c2c300f3b65ec4a08fecd5ce0a64b14443e7125c400397c38b6800b3498397a2e8440d76e72db8c6e68a8a1abb4d74fb1a6b398fa1a029ccc178cda2c804e8f0ada0c44a680dcdcb644257bdb9cf80baf3a23ea3b8076cb944be1a0e5adf5ce83de0f1e7f5930f418df854396697d37e769a3da50fb75ca07cdfbb2f9f0c9ce6380c353afeef084e3e887da14b170edc0b99fc1e7681ae7d314ae0e2fa8b8b134efacae3925d8789c10a411daf2fc1070706394ec72884e0c333a09469cbf28d2c22ae9b04e4be86bf5c4a4c59c03bcdd21aaccdb88fc998636c2a2f9425090e0640de386429ac93c7bac6cffd1ebfcd01ec154b2d69992b4439bd4eccea9d790811b172077bdf84a2148b4484de470cfc4c20e32f44973dfe2c349ff80dd22bc405e8454441908df8038c8dcd7fc657770f049746cb5c5f441409a06d34315d5c8f14424105054458f9b63114f194310fc93dfc0e453c842c2f21359631ae5c856210cb8b96d1e6b64a10960ed1a1d69fdeec05b8da014f75031d190683a2f3c459ee47d0957c163cf641b2bef024fab03a44926f916b3e92bf1c208886ed159c3d33684c06367c58408481844121337e20e8713b574ebccbfaf80e92cb2fa986099c011218e6417a7711744f9afd9d7f57c6b1c56d03d1bb0c90ac4d1e9122c338a4dcfbc0f182c2da674741a8e403990738e6d5da8682f2b7c19c10bf6f9a3b32d99bd92e502935b562b768b986fc26907aa1351e3ea1394328417786dc0991ffca7acd482ce367f868a0a81a00175116ca614919d29bedc3720cd3dff43d5b687314354415169f2a5bff05fc6264a266d6585643dd97ddaa11423d754f507135d9aa8373e7e615a3b9dd36ff313e12732115fa40efa969895351a73ef90f0804190c0614047682f20e0a72bcc687ee10180f87174f5effa5057076547a9ccdf0cfd1fa32e00bfda2cbfcd4d715d5e791a885ce1e48aabcd9b596217f30492abbfb6f8fd9a247a2d302954f7b927754bb00da89f6300a2f4b8a4378fccef75012e3f0c808aa2a4e41104b709c014ba16c7461e6f474e801c81ab77c4982c583407ed36f4d6ad17909d49923a053e4b91c13d96291d0f274284a96902abcfd076dce3dca5bc74642beb21c29aacec4e9de087ffc1c52b5bf9734ad9cb73a54662a605ea76764578b8670656ef8ec8bcd6b4bfe52495ab9f7917996ee3069f531108650c15f00aca524fae257093eefe19b9275a303320f722a1aeff54f9405ca7691c7c6b2a64ca6b03c25df0d6c893674da9e50c43b00f4adcdea9d4c4e2e0779c7287074288f323bfbc374d5b64b6fba5dbf9c47ab64e1f907cd03be846894a5aafe6dc9e63072da0f2016e794a0cc7184c635ce60b6f94f58d4aa4368ce338b2f25db83fdcfdc5361395d41d8dd95fcd323a1b32835f4b2b22def664301d7a3de7805d45b733d29b6803512524cb26ebd7b637f9a2315e76f34b41e1fb4341f5e8dd0cad794fef004005740c442a6e6c43fa7cff05d1cc6ece5d1fa5d35905a7221f5faf6417979db87c5d31635f88f18d4fbd52da9a8c1133374de61c33289866d321fe5ee04ea76e1a253e1d85d71382c1be2642979df9025e98b393b761188806fd18e211aa4dae55655e4d417c6877a9dc3930ea470d66f15710cd7fa01558ebb8fa2c8a7dd2e8eaae709e771de374c8db8ffac2e0fb7547f6d1180d9214880bc76dcb14bfcbbbb07b3b6df888750b1ae16d0167c347f61e0e09b4c6ecfb58f457294ed1d26f3b882fe670aefa3387906ebb2f7ab432b92443911725cbf287c11e4c2a3ddfdb803a5f1aa82a4945fb12b80df92dfd1493ef616c63d5000f232646a758684a47abd3fbb3da42e8df5bf6db2d89ccf9f4497407147e662740d92cbda8b9bbbc2ea2dd21b3f6241be74c6372f9eb108c2f8ac3b7d566566c15462a56a7f8ab426ba754ded46d392501fe4784c8cf2f3239c9d07f18b29faf03022e21b6d86e36e4cb47a6422183cc48a92960853209a33e29639c6c0a45e2f3b9ea01c2cc2a72aceb80f8537651700b393310e799b8157ddce8bf47d64ca6f027a6ab78218fa1f3378ebedb325514fb9350b4190b79efe17448695dca2c265bfb5dd49a7942ee3045069f99976a2d484c1fa8959c47399ee03b07806c245b85e6f6cb73ca850d6b2beb6488f1d1758e37cd6d3ca0fb26d1b8a12b9750e7d789d9567356230e8d004be339dfcddf2c327cc5f9ff4934c824549b4b6385b5626ca7bc5a4c675ea9f451015d5c945b1f78bb3378d2b8cff5f9b74b57e0c370e539675ab5ebc515860a7e3673445e3b7c64aaeedc6b4becae21312b2d943ed0b75ecafbc6d68510782b0536169ec35e44bbcb4e74bd1f0a7d813f0ff692b658f2dcc77eebe02f4c035742150cfca6bd16d069ebf14081271de0314f2195a107144aa55db8c888210d7be57b32503c75ea73c55b5ee68480668d6a381ffcfe384ab0f4f204f53cb91291d832d506afdb00774c73f6b6356b96d9bc1a900e69b28c26cec8d9540b6c98ac83c45baa7de43a0cf3601971abd791f0a7de33680cf8b8fb8ec165d2770ad504a9ded65bf52449d5a8a53d57f323d7d3448952bff169ffeded1068fc179bd473b5280bd48bb347e53b24fb4c854caa414ecd785c14ab7e90315abe338f94fee1192ed3f874ae72d4d6d6b73c324f956c814eccf6faddf4377c8f1e9127913b93d611f6fa4a3227a08edcf079854ad0eb5d7f65b3f04e1df8547217a0b137dc04ab50dd297f351a2699a69762907ea7c9c6a00e7b72dbb12da7a0e4f93b9cee25c96b6348a6a1dc6e40f71490ef6bdeaf2a11924df34bd6925be13cc3fa6072ed7bdbdcc7c1660a7184a5349161115aebb117b07950430b169176bac70a06809a6745a430297162be09dc693fd2ed0786e8a767114fd8c059b44726fcfbe8cbdebe7cbb8c0cb6415b0a15731aa838a796b09d822588f32d0724b2c9b6496797fc7ac3f5ef3de38e0dcb24966430f9d272fb59795368e00f8a9face7cf3ad03f7268542530e29f5dc1499f7f778d6fffb0232f209227c9c4ea6c3c9e167e37633f5f562e3213ba78c4a3fc0d091cf2632904f7b34511cd8c34d1818e427d70538e0f5d35e7dbd55b68309c8f288d411c369a41ba7ee7b03ed2bf4f30e9e6bc6179f7ee76b42dbd42f3ebae3eebbabb9ed119ccc6671cecc67c08ed0fe655fdee7e1f98e9fd58af533c903c12742973cf647ae50e308909059b5018f55d970cd61ccf326ad69aeae756c79c16a719963db5e0f046a73c4530625ccfa6d68a66681f0aa8faaad1e1db27491c825fdef41deca1062d1aefb71dce6cb7bef1df551dca742dab77aab98047893184d3625f5495a358e1e76acc4ce33d0842702df67e09758a1a3a41db9cc17d5a6be0f3cd5947ccc13a62f5f9aa6f7c3ecddf4f72d8e6da54af93f2441b94b2ecab455be8d515faef59d76a94fbd4751c4847a48eec3abcb8d92848ce304db109f779b236127122a7cefe0b473262258869effbc63a0706f4bde7070753c769bcb47b8ffec95dd6781a77c7271fba525674962a4c4a48afea711a2e3ed73798cc184f20f987647d49ed3cf2dd4dee6f26e791c16f6a3fe0a1d5913a1574dcc7c3305ac50775225c268e60e96e0554f01e80eaf9effb0022cdc2afe653f76d13540711f3370d999114f8b800455db7d8c248d324f084056f2d66de019fdecd599240811798daa73d86e78ea929954021610262f7895f7e1ed1b52328ba93641ab70942dac0c5051b57a125465e54ac58a1cf53c9fc3551eac6c04109e372e4f45621cd7b2557661b35518ad13749d723cae528993ba63f737bdee07e8dcf264e25fd30000
private def filterBase : ℕ := 0x53db61c59eb62847340fb0e5b0ada3173bf4896e7e1ccfb1e2e0a6eb4c6ca16b80a3c2f6f06cafadb5602d592bfefaab75744be3d77f0f616ae00e4f1308794e560d0b2d2df421ad313e17dd9d054a9a69c1d8ddba7ebc5d70d4873b01c51f8a4a5f820570d144275907501566a09741f3326e86dc4581ea81714c07a633b9e6f9d56890f67a1229b47b19b6a698ff846b57fd7cadab9ef6de408d1508eea18703257ff40992885d351a37cb0e9c10c411644bdcaadaff80e4824d015c885f5f619af800fc69d26bb184ff395e5586fbf4e7773e345fd6a4f3bf1d7683fc4eef801e2e4dc4d8a41945bd6e105ee1a0a5b80c786aa202ca3966a7fa130cf3125b8ec50cc0bb9166d5b7f1c4645ddef74d9f61dc91e8ebc28515159c813cd4e42899e0f46b0b1fc5a1408b468f89b3d22c54d05683686035aa9f34166854564a278e5f30fc634c69fceb82d1f9efc735abbdb231a624149420f20923f3b14f4f3f4454b8b2a748ff656071295c33a76fd74a8f4db09b3120f3472d622e495c1d131b72dd184ce272626c409f225cfdd0a92558b63f15e212ca1a454d22db5bac031ab5caad7d38703596

private def trial (q : ℕ) : Bool := Nat.beq (Nat.gcd q filterBase) 1 && Nat.beq (Nat.gcd q wheel) 1
private def works : ℕ → ℕ → Bool
| 0, _ => false
| t+1, x => trial (x+1) || trial (x+7) || trial (x+11) || trial (x+13) || trial (x+17) || trial (x+19) || trial (x+23) || trial (x+29) || works t (x+30)
private def line : ℕ → ℕ → Bool
| 0, _ => true
| t+1, x => works 17 x && line t (x+7500)
private def lots : ℕ → ℕ → Bool
| 0, _ => true
| t+1, x => line 256 x && lots t (x+1920000)

private lemma trial_ok {q : ℕ} (h : trial q = true) : q.Coprime wheel := by
  simp only [trial, Bool.and_eq_true] at h
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_of_beq_eq_true h.2)

private lemma works_ok {t x : ℕ} (h : works t x = true) :
    ∃ q, q.Coprime wheel ∧ x < q ∧ q ≤ x+30*t := by
  induction t generalizing x with
  | zero => simp [works] at h
  | succ t ih =>
    simp only [works, Bool.or_eq_true] at h
    rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)|h
    all_goals first | exact ⟨_, trial_ok h, by omega, by omega⟩
                    | obtain ⟨q,hq,h1,h2⟩ := ih h; exact ⟨q,hq,by omega, by omega⟩

private def Band (x y : ℕ) : Prop :=
  ∀ m : ℕ, x ≤ m → m < y → ∃ q, q.Coprime wheel ∧ m < q+7500 ∧ q ≤ m+510

private lemma line_ok {t x : ℕ} (h : line t x = true) : Band x (x+7500*t) := by
  intro m hm hu
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    rw [line, Bool.and_eq_true] at h
    by_cases ht : m < x+7500
    · obtain ⟨q,hq,h1,h2⟩ := works_ok h.1
      clear h ih
      exact ⟨q,hq,ht.trans_le (Nat.add_le_add_right h1.le _),h2.trans (Nat.add_le_add_right hm _)⟩
    have h2 := h.2
    clear h
    exact ih h2 (by omega) (by omega)

private lemma lots_ok {t x : ℕ} (h : lots t x = true) : Band x (x+1920000*t) := by
  intro m hm hu
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    rw [lots, Bool.and_eq_true] at h
    by_cases ht : m < x+1920000
    · exact line_ok h.1 m hm ht
    have h2 := h.2
    clear h
    exact ih h2 (by omega) (by omega)

private lemma join {x y z : ℕ} (hl : Band x y) (hr : Band y z) : Band x z := by
  intro m hm hu
  rcases lt_or_ge m y with hs | hs
  · exact hl m hm hs
  exact hr m hs hu


private def table : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, y => wheel % y == 0 && table n (y+1)

private lemma table_sound {n y : ℕ} (ht : table n y = true)
    {d : ℕ} (hy : y ≤ d) (hd : d < y+n) : d ∣ wheel := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    simp only [table,Bool.and_eq_true,beq_iff_eq] at ht
    rcases hy.eq_or_lt with rfl | hl
    · exact Nat.dvd_of_mod_eq_zero ht.1
    exact ih ht.2 hl (by omega)

private def wide : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, y => table 1000 y && wide n (y+1000)

private lemma wide_sound {n y : ℕ} (ht : wide n y = true)
    {d : ℕ} (hy : y ≤ d) (hd : d < y+1000*n) : d ∣ wheel := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    simp only [wide,Bool.and_eq_true] at ht
    by_cases h : d < y+1000
    · exact table_sound ht.1 hy h
    exact ih ht.2 (by omega) (by omega)

private lemma prime_of_check {q : ℕ} (hl : 2 ≤ q) (hu : q ≤ 120000^2)
    (hg : q.Coprime wheel) (ht : wide 120 1 = true) : q.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hl, ?_⟩
  intro d h₁ h₂ hd
  have t : Nat.sqrt q < 120001 := Nat.sqrt_lt.mpr (by omega)
  have hw : d ∣ wheel := wide_sound ht (by omega) (by omega)
  have := Nat.le_of_dvd (by decide : 0 < 1) (show d ∣ 1 by rw [← hg.gcd_eq_one]; exact Nat.dvd_gcd hd hw)
  omega


set_option maxHeartbeats 9000000 in
set_option maxRecDepth 5000 in
private lemma wheel_ok : wide 120 1 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece0 : Band 202500 61642500 :=
  lots_ok (t:=32) (x:=202500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece1 : Band 61642500 123082500 :=
  lots_ok (t:=32) (x:=61642500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece2 : Band 123082500 184522500 :=
  lots_ok (t:=32) (x:=123082500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece3 : Band 184522500 245962500 :=
  lots_ok (t:=32) (x:=184522500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece4 : Band 245962500 307402500 :=
  lots_ok (t:=32) (x:=245962500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece5 : Band 307402500 368842500 :=
  lots_ok (t:=32) (x:=307402500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece6 : Band 368842500 430282500 :=
  lots_ok (t:=32) (x:=368842500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece7 : Band 430282500 491722500 :=
  lots_ok (t:=32) (x:=430282500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece8 : Band 491722500 553162500 :=
  lots_ok (t:=32) (x:=491722500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece9 : Band 553162500 614602500 :=
  lots_ok (t:=32) (x:=553162500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece10 : Band 614602500 676042500 :=
  lots_ok (t:=32) (x:=614602500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece11 : Band 676042500 737482500 :=
  lots_ok (t:=32) (x:=676042500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece12 : Band 737482500 798922500 :=
  lots_ok (t:=32) (x:=737482500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece13 : Band 798922500 860362500 :=
  lots_ok (t:=32) (x:=798922500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece14 : Band 860362500 921802500 :=
  lots_ok (t:=32) (x:=860362500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece15 : Band 921802500 983242500 :=
  lots_ok (t:=32) (x:=921802500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece16 : Band 983242500 1044682500 :=
  lots_ok (t:=32) (x:=983242500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece17 : Band 1044682500 1106122500 :=
  lots_ok (t:=32) (x:=1044682500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece18 : Band 1106122500 1167562500 :=
  lots_ok (t:=32) (x:=1106122500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece19 : Band 1167562500 1229002500 :=
  lots_ok (t:=32) (x:=1167562500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece20 : Band 1229002500 1290442500 :=
  lots_ok (t:=32) (x:=1229002500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece21 : Band 1290442500 1351882500 :=
  lots_ok (t:=32) (x:=1290442500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece22 : Band 1351882500 1413322500 :=
  lots_ok (t:=32) (x:=1351882500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece23 : Band 1413322500 1474762500 :=
  lots_ok (t:=32) (x:=1413322500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece24 : Band 1474762500 1536202500 :=
  lots_ok (t:=32) (x:=1474762500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece25 : Band 1536202500 1597642500 :=
  lots_ok (t:=32) (x:=1536202500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece26 : Band 1597642500 1659082500 :=
  lots_ok (t:=32) (x:=1597642500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece27 : Band 1659082500 1720522500 :=
  lots_ok (t:=32) (x:=1659082500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece28 : Band 1720522500 1781962500 :=
  lots_ok (t:=32) (x:=1720522500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece29 : Band 1781962500 1843402500 :=
  lots_ok (t:=32) (x:=1781962500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece30 : Band 1843402500 1904842500 :=
  lots_ok (t:=32) (x:=1843402500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece31 : Band 1904842500 1966282500 :=
  lots_ok (t:=32) (x:=1904842500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece32 : Band 1966282500 2027722500 :=
  lots_ok (t:=32) (x:=1966282500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece33 : Band 2027722500 2089162500 :=
  lots_ok (t:=32) (x:=2027722500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece34 : Band 2089162500 2150602500 :=
  lots_ok (t:=32) (x:=2089162500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece35 : Band 2150602500 2212042500 :=
  lots_ok (t:=32) (x:=2150602500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece36 : Band 2212042500 2273482500 :=
  lots_ok (t:=32) (x:=2212042500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece37 : Band 2273482500 2334922500 :=
  lots_ok (t:=32) (x:=2273482500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece38 : Band 2334922500 2396362500 :=
  lots_ok (t:=32) (x:=2334922500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece39 : Band 2396362500 2457802500 :=
  lots_ok (t:=32) (x:=2396362500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece40 : Band 2457802500 2519242500 :=
  lots_ok (t:=32) (x:=2457802500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece41 : Band 2519242500 2580682500 :=
  lots_ok (t:=32) (x:=2519242500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece42 : Band 2580682500 2642122500 :=
  lots_ok (t:=32) (x:=2580682500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece43 : Band 2642122500 2703562500 :=
  lots_ok (t:=32) (x:=2642122500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece44 : Band 2703562500 2765002500 :=
  lots_ok (t:=32) (x:=2703562500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece45 : Band 2765002500 2826442500 :=
  lots_ok (t:=32) (x:=2765002500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece46 : Band 2826442500 2887882500 :=
  lots_ok (t:=32) (x:=2826442500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece47 : Band 2887882500 2949322500 :=
  lots_ok (t:=32) (x:=2887882500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece48 : Band 2949322500 3010762500 :=
  lots_ok (t:=32) (x:=2949322500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece49 : Band 3010762500 3072202500 :=
  lots_ok (t:=32) (x:=3010762500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece50 : Band 3072202500 3133642500 :=
  lots_ok (t:=32) (x:=3072202500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece51 : Band 3133642500 3195082500 :=
  lots_ok (t:=32) (x:=3133642500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece52 : Band 3195082500 3256522500 :=
  lots_ok (t:=32) (x:=3195082500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece53 : Band 3256522500 3317962500 :=
  lots_ok (t:=32) (x:=3256522500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece54 : Band 3317962500 3379402500 :=
  lots_ok (t:=32) (x:=3317962500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece55 : Band 3379402500 3440842500 :=
  lots_ok (t:=32) (x:=3379402500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece56 : Band 3440842500 3502282500 :=
  lots_ok (t:=32) (x:=3440842500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece57 : Band 3502282500 3563722500 :=
  lots_ok (t:=32) (x:=3502282500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece58 : Band 3563722500 3625162500 :=
  lots_ok (t:=32) (x:=3563722500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece59 : Band 3625162500 3686602500 :=
  lots_ok (t:=32) (x:=3625162500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece60 : Band 3686602500 3748042500 :=
  lots_ok (t:=32) (x:=3686602500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece61 : Band 3748042500 3809482500 :=
  lots_ok (t:=32) (x:=3748042500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece62 : Band 3809482500 3870922500 :=
  lots_ok (t:=32) (x:=3809482500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece63 : Band 3870922500 3932362500 :=
  lots_ok (t:=32) (x:=3870922500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece64 : Band 3932362500 3993802500 :=
  lots_ok (t:=32) (x:=3932362500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece65 : Band 3993802500 4055242500 :=
  lots_ok (t:=32) (x:=3993802500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece66 : Band 4055242500 4116682500 :=
  lots_ok (t:=32) (x:=4055242500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece67 : Band 4116682500 4178122500 :=
  lots_ok (t:=32) (x:=4116682500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece68 : Band 4178122500 4239562500 :=
  lots_ok (t:=32) (x:=4178122500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece69 : Band 4239562500 4301002500 :=
  lots_ok (t:=32) (x:=4239562500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece70 : Band 4301002500 4362442500 :=
  lots_ok (t:=32) (x:=4301002500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece71 : Band 4362442500 4423882500 :=
  lots_ok (t:=32) (x:=4362442500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece72 : Band 4423882500 4485322500 :=
  lots_ok (t:=32) (x:=4423882500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece73 : Band 4485322500 4546762500 :=
  lots_ok (t:=32) (x:=4485322500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece74 : Band 4546762500 4608202500 :=
  lots_ok (t:=32) (x:=4546762500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece75 : Band 4608202500 4669642500 :=
  lots_ok (t:=32) (x:=4608202500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece76 : Band 4669642500 4731082500 :=
  lots_ok (t:=32) (x:=4669642500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece77 : Band 4731082500 4792522500 :=
  lots_ok (t:=32) (x:=4731082500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece78 : Band 4792522500 4853962500 :=
  lots_ok (t:=32) (x:=4792522500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece79 : Band 4853962500 4915402500 :=
  lots_ok (t:=32) (x:=4853962500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece80 : Band 4915402500 4976842500 :=
  lots_ok (t:=32) (x:=4915402500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece81 : Band 4976842500 5038282500 :=
  lots_ok (t:=32) (x:=4976842500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece82 : Band 5038282500 5099722500 :=
  lots_ok (t:=32) (x:=5038282500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece83 : Band 5099722500 5161162500 :=
  lots_ok (t:=32) (x:=5099722500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece84 : Band 5161162500 5222602500 :=
  lots_ok (t:=32) (x:=5161162500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece85 : Band 5222602500 5284042500 :=
  lots_ok (t:=32) (x:=5222602500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece86 : Band 5284042500 5345482500 :=
  lots_ok (t:=32) (x:=5284042500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece87 : Band 5345482500 5406922500 :=
  lots_ok (t:=32) (x:=5345482500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece88 : Band 5406922500 5468362500 :=
  lots_ok (t:=32) (x:=5406922500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece89 : Band 5468362500 5529802500 :=
  lots_ok (t:=32) (x:=5468362500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece90 : Band 5529802500 5591242500 :=
  lots_ok (t:=32) (x:=5529802500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece91 : Band 5591242500 5652682500 :=
  lots_ok (t:=32) (x:=5591242500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece92 : Band 5652682500 5714122500 :=
  lots_ok (t:=32) (x:=5652682500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece93 : Band 5714122500 5775562500 :=
  lots_ok (t:=32) (x:=5714122500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece94 : Band 5775562500 5837002500 :=
  lots_ok (t:=32) (x:=5775562500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece95 : Band 5837002500 5898442500 :=
  lots_ok (t:=32) (x:=5837002500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece96 : Band 5898442500 5959882500 :=
  lots_ok (t:=32) (x:=5898442500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece97 : Band 5959882500 6021322500 :=
  lots_ok (t:=32) (x:=5959882500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece98 : Band 6021322500 6082762500 :=
  lots_ok (t:=32) (x:=6021322500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece99 : Band 6082762500 6144202500 :=
  lots_ok (t:=32) (x:=6082762500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece100 : Band 6144202500 6205642500 :=
  lots_ok (t:=32) (x:=6144202500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece101 : Band 6205642500 6267082500 :=
  lots_ok (t:=32) (x:=6205642500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece102 : Band 6267082500 6328522500 :=
  lots_ok (t:=32) (x:=6267082500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece103 : Band 6328522500 6389962500 :=
  lots_ok (t:=32) (x:=6328522500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece104 : Band 6389962500 6451402500 :=
  lots_ok (t:=32) (x:=6389962500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece105 : Band 6451402500 6512842500 :=
  lots_ok (t:=32) (x:=6451402500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece106 : Band 6512842500 6574282500 :=
  lots_ok (t:=32) (x:=6512842500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece107 : Band 6574282500 6635722500 :=
  lots_ok (t:=32) (x:=6574282500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece108 : Band 6635722500 6697162500 :=
  lots_ok (t:=32) (x:=6635722500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece109 : Band 6697162500 6758602500 :=
  lots_ok (t:=32) (x:=6697162500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece110 : Band 6758602500 6820042500 :=
  lots_ok (t:=32) (x:=6758602500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece111 : Band 6820042500 6881482500 :=
  lots_ok (t:=32) (x:=6820042500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece112 : Band 6881482500 6942922500 :=
  lots_ok (t:=32) (x:=6881482500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece113 : Band 6942922500 7004362500 :=
  lots_ok (t:=32) (x:=6942922500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece114 : Band 7004362500 7065802500 :=
  lots_ok (t:=32) (x:=7004362500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece115 : Band 7065802500 7127242500 :=
  lots_ok (t:=32) (x:=7065802500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece116 : Band 7127242500 7188682500 :=
  lots_ok (t:=32) (x:=7127242500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece117 : Band 7188682500 7250122500 :=
  lots_ok (t:=32) (x:=7188682500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece118 : Band 7250122500 7311562500 :=
  lots_ok (t:=32) (x:=7250122500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece119 : Band 7311562500 7373002500 :=
  lots_ok (t:=32) (x:=7311562500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece120 : Band 7373002500 7434442500 :=
  lots_ok (t:=32) (x:=7373002500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece121 : Band 7434442500 7495882500 :=
  lots_ok (t:=32) (x:=7434442500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece122 : Band 7495882500 7557322500 :=
  lots_ok (t:=32) (x:=7495882500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece123 : Band 7557322500 7618762500 :=
  lots_ok (t:=32) (x:=7557322500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece124 : Band 7618762500 7680202500 :=
  lots_ok (t:=32) (x:=7618762500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece125 : Band 7680202500 7741642500 :=
  lots_ok (t:=32) (x:=7680202500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece126 : Band 7741642500 7803082500 :=
  lots_ok (t:=32) (x:=7741642500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece127 : Band 7803082500 7864522500 :=
  lots_ok (t:=32) (x:=7803082500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece128 : Band 7864522500 7925962500 :=
  lots_ok (t:=32) (x:=7864522500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece129 : Band 7925962500 7987402500 :=
  lots_ok (t:=32) (x:=7925962500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece130 : Band 7987402500 8048842500 :=
  lots_ok (t:=32) (x:=7987402500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece131 : Band 8048842500 8110282500 :=
  lots_ok (t:=32) (x:=8048842500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece132 : Band 8110282500 8171722500 :=
  lots_ok (t:=32) (x:=8110282500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece133 : Band 8171722500 8233162500 :=
  lots_ok (t:=32) (x:=8171722500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece134 : Band 8233162500 8294602500 :=
  lots_ok (t:=32) (x:=8233162500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece135 : Band 8294602500 8356042500 :=
  lots_ok (t:=32) (x:=8294602500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece136 : Band 8356042500 8417482500 :=
  lots_ok (t:=32) (x:=8356042500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece137 : Band 8417482500 8478922500 :=
  lots_ok (t:=32) (x:=8417482500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece138 : Band 8478922500 8540362500 :=
  lots_ok (t:=32) (x:=8478922500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece139 : Band 8540362500 8601802500 :=
  lots_ok (t:=32) (x:=8540362500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece140 : Band 8601802500 8663242500 :=
  lots_ok (t:=32) (x:=8601802500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece141 : Band 8663242500 8724682500 :=
  lots_ok (t:=32) (x:=8663242500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece142 : Band 8724682500 8786122500 :=
  lots_ok (t:=32) (x:=8724682500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece143 : Band 8786122500 8847562500 :=
  lots_ok (t:=32) (x:=8786122500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece144 : Band 8847562500 8909002500 :=
  lots_ok (t:=32) (x:=8847562500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece145 : Band 8909002500 8970442500 :=
  lots_ok (t:=32) (x:=8909002500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece146 : Band 8970442500 9031882500 :=
  lots_ok (t:=32) (x:=8970442500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece147 : Band 9031882500 9093322500 :=
  lots_ok (t:=32) (x:=9031882500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece148 : Band 9093322500 9154762500 :=
  lots_ok (t:=32) (x:=9093322500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece149 : Band 9154762500 9216202500 :=
  lots_ok (t:=32) (x:=9154762500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece150 : Band 9216202500 9277642500 :=
  lots_ok (t:=32) (x:=9216202500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece151 : Band 9277642500 9339082500 :=
  lots_ok (t:=32) (x:=9277642500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece152 : Band 9339082500 9400522500 :=
  lots_ok (t:=32) (x:=9339082500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece153 : Band 9400522500 9461962500 :=
  lots_ok (t:=32) (x:=9400522500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece154 : Band 9461962500 9523402500 :=
  lots_ok (t:=32) (x:=9461962500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece155 : Band 9523402500 9584842500 :=
  lots_ok (t:=32) (x:=9523402500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece156 : Band 9584842500 9646282500 :=
  lots_ok (t:=32) (x:=9584842500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece157 : Band 9646282500 9707722500 :=
  lots_ok (t:=32) (x:=9646282500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece158 : Band 9707722500 9769162500 :=
  lots_ok (t:=32) (x:=9707722500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece159 : Band 9769162500 9830602500 :=
  lots_ok (t:=32) (x:=9769162500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece160 : Band 9830602500 9892042500 :=
  lots_ok (t:=32) (x:=9830602500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece161 : Band 9892042500 9953482500 :=
  lots_ok (t:=32) (x:=9892042500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece162 : Band 9953482500 10014922500 :=
  lots_ok (t:=32) (x:=9953482500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece163 : Band 10014922500 10076362500 :=
  lots_ok (t:=32) (x:=10014922500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece164 : Band 10076362500 10137802500 :=
  lots_ok (t:=32) (x:=10076362500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece165 : Band 10137802500 10199242500 :=
  lots_ok (t:=32) (x:=10137802500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece166 : Band 10199242500 10260682500 :=
  lots_ok (t:=32) (x:=10199242500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece167 : Band 10260682500 10322122500 :=
  lots_ok (t:=32) (x:=10260682500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece168 : Band 10322122500 10383562500 :=
  lots_ok (t:=32) (x:=10322122500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece169 : Band 10383562500 10445002500 :=
  lots_ok (t:=32) (x:=10383562500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece170 : Band 10445002500 10506442500 :=
  lots_ok (t:=32) (x:=10445002500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece171 : Band 10506442500 10567882500 :=
  lots_ok (t:=32) (x:=10506442500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece172 : Band 10567882500 10629322500 :=
  lots_ok (t:=32) (x:=10567882500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece173 : Band 10629322500 10690762500 :=
  lots_ok (t:=32) (x:=10629322500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece174 : Band 10690762500 10752202500 :=
  lots_ok (t:=32) (x:=10690762500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece175 : Band 10752202500 10813642500 :=
  lots_ok (t:=32) (x:=10752202500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece176 : Band 10813642500 10875082500 :=
  lots_ok (t:=32) (x:=10813642500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece177 : Band 10875082500 10936522500 :=
  lots_ok (t:=32) (x:=10875082500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece178 : Band 10936522500 10997962500 :=
  lots_ok (t:=32) (x:=10936522500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece179 : Band 10997962500 11059402500 :=
  lots_ok (t:=32) (x:=10997962500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece180 : Band 11059402500 11120842500 :=
  lots_ok (t:=32) (x:=11059402500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece181 : Band 11120842500 11182282500 :=
  lots_ok (t:=32) (x:=11120842500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece182 : Band 11182282500 11243722500 :=
  lots_ok (t:=32) (x:=11182282500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece183 : Band 11243722500 11305162500 :=
  lots_ok (t:=32) (x:=11243722500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece184 : Band 11305162500 11366602500 :=
  lots_ok (t:=32) (x:=11305162500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece185 : Band 11366602500 11428042500 :=
  lots_ok (t:=32) (x:=11366602500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece186 : Band 11428042500 11489482500 :=
  lots_ok (t:=32) (x:=11428042500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece187 : Band 11489482500 11550922500 :=
  lots_ok (t:=32) (x:=11489482500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece188 : Band 11550922500 11612362500 :=
  lots_ok (t:=32) (x:=11550922500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece189 : Band 11612362500 11673802500 :=
  lots_ok (t:=32) (x:=11612362500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece190 : Band 11673802500 11735242500 :=
  lots_ok (t:=32) (x:=11673802500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece191 : Band 11735242500 11796682500 :=
  lots_ok (t:=32) (x:=11735242500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece192 : Band 11796682500 11858122500 :=
  lots_ok (t:=32) (x:=11796682500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece193 : Band 11858122500 11919562500 :=
  lots_ok (t:=32) (x:=11858122500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece194 : Band 11919562500 11981002500 :=
  lots_ok (t:=32) (x:=11919562500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece195 : Band 11981002500 12042442500 :=
  lots_ok (t:=32) (x:=11981002500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece196 : Band 12042442500 12103882500 :=
  lots_ok (t:=32) (x:=12042442500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece197 : Band 12103882500 12165322500 :=
  lots_ok (t:=32) (x:=12103882500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece198 : Band 12165322500 12226762500 :=
  lots_ok (t:=32) (x:=12165322500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece199 : Band 12226762500 12288202500 :=
  lots_ok (t:=32) (x:=12226762500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece200 : Band 12288202500 12349642500 :=
  lots_ok (t:=32) (x:=12288202500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece201 : Band 12349642500 12411082500 :=
  lots_ok (t:=32) (x:=12349642500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece202 : Band 12411082500 12472522500 :=
  lots_ok (t:=32) (x:=12411082500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece203 : Band 12472522500 12533962500 :=
  lots_ok (t:=32) (x:=12472522500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece204 : Band 12533962500 12595402500 :=
  lots_ok (t:=32) (x:=12533962500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece205 : Band 12595402500 12656842500 :=
  lots_ok (t:=32) (x:=12595402500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece206 : Band 12656842500 12718282500 :=
  lots_ok (t:=32) (x:=12656842500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece207 : Band 12718282500 12779722500 :=
  lots_ok (t:=32) (x:=12718282500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece208 : Band 12779722500 12841162500 :=
  lots_ok (t:=32) (x:=12779722500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece209 : Band 12841162500 12902602500 :=
  lots_ok (t:=32) (x:=12841162500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece210 : Band 12902602500 12964042500 :=
  lots_ok (t:=32) (x:=12902602500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece211 : Band 12964042500 13025482500 :=
  lots_ok (t:=32) (x:=12964042500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece212 : Band 13025482500 13086922500 :=
  lots_ok (t:=32) (x:=13025482500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece213 : Band 13086922500 13148362500 :=
  lots_ok (t:=32) (x:=13086922500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece214 : Band 13148362500 13209802500 :=
  lots_ok (t:=32) (x:=13148362500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece215 : Band 13209802500 13271242500 :=
  lots_ok (t:=32) (x:=13209802500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece216 : Band 13271242500 13332682500 :=
  lots_ok (t:=32) (x:=13271242500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece217 : Band 13332682500 13394122500 :=
  lots_ok (t:=32) (x:=13332682500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece218 : Band 13394122500 13455562500 :=
  lots_ok (t:=32) (x:=13394122500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece219 : Band 13455562500 13517002500 :=
  lots_ok (t:=32) (x:=13455562500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece220 : Band 13517002500 13578442500 :=
  lots_ok (t:=32) (x:=13517002500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece221 : Band 13578442500 13639882500 :=
  lots_ok (t:=32) (x:=13578442500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece222 : Band 13639882500 13701322500 :=
  lots_ok (t:=32) (x:=13639882500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece223 : Band 13701322500 13762762500 :=
  lots_ok (t:=32) (x:=13701322500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece224 : Band 13762762500 13824202500 :=
  lots_ok (t:=32) (x:=13762762500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece225 : Band 13824202500 13885642500 :=
  lots_ok (t:=32) (x:=13824202500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece226 : Band 13885642500 13947082500 :=
  lots_ok (t:=32) (x:=13885642500) (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private lemma piece227 : Band 13947082500 14008522500 :=
  lots_ok (t:=32) (x:=13947082500) (by decide +kernel)

private lemma covered : Band 202500 14008522500 :=
  (join (join (join (join (join (join (join piece0 (join piece1 piece2)) (join (join piece3 piece4) (join piece5 piece6))) (join (join piece7 (join piece8 piece9)) (join (join piece10 piece11) (join piece12 piece13)))) (join (join (join piece14 (join piece15 piece16)) (join (join piece17 piece18) (join piece19 piece20))) (join (join piece21 (join piece22 piece23)) (join (join piece24 piece25) (join piece26 piece27))))) (join (join (join (join piece28 (join piece29 piece30)) (join (join piece31 piece32) (join piece33 piece34))) (join (join piece35 (join piece36 piece37)) (join (join piece38 piece39) (join piece40 piece41)))) (join (join (join piece42 (join piece43 piece44)) (join (join piece45 piece46) (join piece47 piece48))) (join (join (join piece49 piece50) (join piece51 piece52)) (join (join piece53 piece54) (join piece55 piece56)))))) (join (join (join (join (join piece57 (join piece58 piece59)) (join (join piece60 piece61) (join piece62 piece63))) (join (join piece64 (join piece65 piece66)) (join (join piece67 piece68) (join piece69 piece70)))) (join (join (join piece71 (join piece72 piece73)) (join (join piece74 piece75) (join piece76 piece77))) (join (join piece78 (join piece79 piece80)) (join (join piece81 piece82) (join piece83 piece84))))) (join (join (join (join piece85 (join piece86 piece87)) (join (join piece88 piece89) (join piece90 piece91))) (join (join piece92 (join piece93 piece94)) (join (join piece95 piece96) (join piece97 piece98)))) (join (join (join piece99 (join piece100 piece101)) (join (join piece102 piece103) (join piece104 piece105))) (join (join (join piece106 piece107) (join piece108 piece109)) (join (join piece110 piece111) (join piece112 piece113))))))) (join (join (join (join (join (join piece114 (join piece115 piece116)) (join (join piece117 piece118) (join piece119 piece120))) (join (join piece121 (join piece122 piece123)) (join (join piece124 piece125) (join piece126 piece127)))) (join (join (join piece128 (join piece129 piece130)) (join (join piece131 piece132) (join piece133 piece134))) (join (join piece135 (join piece136 piece137)) (join (join piece138 piece139) (join piece140 piece141))))) (join (join (join (join piece142 (join piece143 piece144)) (join (join piece145 piece146) (join piece147 piece148))) (join (join piece149 (join piece150 piece151)) (join (join piece152 piece153) (join piece154 piece155)))) (join (join (join piece156 (join piece157 piece158)) (join (join piece159 piece160) (join piece161 piece162))) (join (join (join piece163 piece164) (join piece165 piece166)) (join (join piece167 piece168) (join piece169 piece170)))))) (join (join (join (join (join piece171 (join piece172 piece173)) (join (join piece174 piece175) (join piece176 piece177))) (join (join piece178 (join piece179 piece180)) (join (join piece181 piece182) (join piece183 piece184)))) (join (join (join piece185 (join piece186 piece187)) (join (join piece188 piece189) (join piece190 piece191))) (join (join piece192 (join piece193 piece194)) (join (join piece195 piece196) (join piece197 piece198))))) (join (join (join (join piece199 (join piece200 piece201)) (join (join piece202 piece203) (join piece204 piece205))) (join (join piece206 (join piece207 piece208)) (join (join piece209 piece210) (join piece211 piece212)))) (join (join (join piece213 (join piece214 piece215)) (join (join piece216 piece217) (join piece218 piece219))) (join (join (join piece220 piece221) (join piece222 piece223)) (join (join piece224 piece225) (join piece226 piece227))))))))

end Grid

private def low : ℕ → List ℕ → Bool
  | x, [] => decide (195000 ≤ x)
  | x, q::qs => decide (q.gcd (Nat.factorial 500) = 1 ∧ 2 ≤ q ∧ q ≤ 500^2 ∧ x < q ∧ q ≤ x+8016) && low q qs

private lemma low_ok {xs : List ℕ} {x m k : ℕ} (hl : low x xs = true)
    (hx : x ≤ m) (hm : m < 195000) (hk : 8016 ≤ k) :
    ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k := by
  induction xs generalizing x with
  | nil => simp [low] at hl; omega
  | cons q qs ih =>
    simp only [low,Bool.and_eq_true,decide_eq_true_eq] at hl
    rcases lt_or_ge m q with h | h
    · have hp : q.Prime := by
        apply Nat.prime_def_le_sqrt.mpr
        refine ⟨hl.1.2.1, ?_⟩
        intro d h₁ h₂ hd
        have t : Nat.sqrt q < 501 := Nat.sqrt_lt.mpr (by omega)
        have hw : d ∣ Nat.factorial 500 := Nat.dvd_factorial (by omega) (by omega)
        have hle : d ≤ 1 := Nat.le_of_dvd (by decide) (by rw [← hl.1.1]; exact Nat.dvd_gcd hd hw)
        omega
      exact ⟨q,hp.isPrimePow,h,by omega⟩
    exact ih hl.2 h

private def high : ℕ → List ℕ → Bool
  | x, [] => decide (9*2^32 ≤ x)
  | x, q::qs => decide (Nat.gcd q wheel = 1 ∧ 2 ≤ q ∧ q ≤ 200000^2 ∧ x < q ∧
      16*(q+2^32) ≤ 21*x) && high q qs

private lemma high_ok {xs : List ℕ} {x m k : ℕ} (hl : high x xs = true)
    (hx : x ≤ m) (hm : m < 9*2^32) (hk : 5*m < 16*(2^32+k)) (ht : wide 200 1 = true) :
    ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k := by
  induction xs generalizing x with
  | nil => simp [high] at hl; omega
  | cons q qs ih =>
    simp only [high,Bool.and_eq_true,decide_eq_true_eq] at hl
    rcases lt_or_ge m q with h | h
    · have hp := prime_of_check hl.1.2.1 hl.1.2.2.1
        (Nat.coprime_iff_gcd_eq_one.mpr hl.1.1) ht
      exact ⟨q,hp.isPrimePow,h,by omega⟩
    exact ih hl.2 h

private lemma low_done : low 40080 [
    48091,56101,64109,72109,80111,88117,96097,104107,112121,120121,
    128119,136133,144139,152147,160159,168151,176161,184157,192161,200171]
    = true := by decide +kernel

private lemma high_done : high 14008515000 [
    14091208619,14199743981,14342196677,14529165799,14774562809,
    15096646381,15519381029,16074220303,16802446831,17758244159,
    19012728139,20659238377,22820283067,25656654227,29379391319,
    34265483767,38999999989] = true := by decide +kernel

private lemma fence {n m k : ℕ} (hn : n ≤ 2^32) (hk : 8016 ≤ k) (hl : 5*k < m)
    (hu : 5*m < 16*(n+k)) (ht : wide 200 1 = true) (hv : Grid.Band 202500 14008522500) :
    ∃ q : ℕ, IsPrimePow q ∧ m < q ∧ q ≤ m+k := by
  by_cases hm : m < 195000
  · exact low_ok low_done (by omega) hm hk
  by_cases hm' : 14008515000 ≤ m
  · exact high_ok high_done hm' (by omega) (by omega) ht
  obtain ⟨q,hq,h1,h2⟩ := hv (m+7500) (by omega) (by omega)
  have hp := Grid.prime_of_check (q:=q) (by omega) (by omega) hq Grid.wheel_ok
  exact ⟨q,hp.isPrimePow,by omega,by omega⟩


end CellBound

open CellBound in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1.H2 := by
  intro m n k hk hn hnm he
  have h := agree he
  exact no_after h hnm (fence hn hk (small_ratio h hnm hk) (close h hnm hk) wheel_ok Grid.covered)

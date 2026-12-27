import OMAReductions.R_Erdos677_erdos_677_R5_H4_R2
import Mathlib

-- Credit: @mjkang-estrella
-- Erdős 677, https://www.erdosproblems.com/677 and Formal Conjectures
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/ErdosProblems/677.lean
-- @Ethan-prog-netizen's R5 and @mikkolaaks0's displacement split
-- https://lefttosolve.com/p/Erdos677.erdos_677.R5.H4.R2.H1
-- https://github.com/Ethan-prog-netizen/erdos-677-tier1-v3/blob/main/core/Erdos677/LinearShift.lean
-- We use the parent lemmas binomial_lower, common_dvd_differences and
-- binomial_dvd_block. Related observations @Ethant35, @vincentmstark-spec.
-- For k ≥ 29 this specializes my proof for the low-m case in the
-- @sntntHb, @dogaozden and @Ethan-prog-netizen branch
-- https://lefttosolve.com/p/Erdos677.erdos_677.R1.H4.R1.H2.R2.H2
-- Earlier 29 ≤ k < 131072 case, also using a ladder with paired
-- witnesses in the exceptional gaps, by @Ethan-prog-netizen:
-- https://lefttosolve.com/p/Erdos677.erdos_677.R1.H4.R1.H2.R1.H2
-- Common-divisor observations @Ethant35 and @vincentmstark-spec.
-- The lcmInterval lemmas adapt @Ethan-prog-netizen's sibling reduction
-- https://lefttosolve.com/p/Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H3.R1.H3.R1.H2.R1
-- The elementary log factorial estimates g_mono through T_bounds adapt
-- @meishijin10086's Nagura (1952) proof, which also used a prime ladder.
-- https://github.com/lefttosolve2/open-math-agents/pull/344810
-- My earlier weighted factorial certificates and log binomial bounds:
-- https://lefttosolve.com/p/Erdos677.erdos_677.R1.H4.R2.H1.R2.H2
-- https://lefttosolve.com/p/Erdos677.erdos_677.R1.H4.R2.H2.R2.H1.R1.H3
--
-- Collision at displacement at most 4k forces the common LCM to divide
-- lcm(1,...,5k-1). We prove a bound on ψ(5k) for every k, squeezing
-- the second endpoint below 324k. For k < 29 the divisibility test alone
-- leaves just (m,k)=(19,3),(32,4) after removing k=1,2. In each remaining
-- case two primes force incompatible positions for the first interval.
-- The larger lengths use a prime ladder and a narrower subdivision of
-- n/m from the displacement bound. For large k, shared prime powers q
-- hit by multiples u q and v q have reduced ratio a/b = u/v. For each
-- b, all possible points gcd(u,v) q fit into one short interval. This
-- bounds their contribution by one smaller log binomial coefficient.
-- The remaining tail is charged directly to ψ. Certificates discovered
-- with SymPy, linear programming and subdivision are all checked in Lean.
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

-- A reduced denominator b can collect hits at many different multiples.
private def Sample (m n k b x : ℕ) : Prop :=
  m < b*x ∧ b*x ≤ m+k ∧ ∃ a : ℕ, a < b ∧ a.Coprime b ∧ n < a*x ∧ a*x ≤ n+k

private structure Tile (m n k R S L H : ℕ) : Prop where
  scale : 10000000 ≤ k
  floorR : 95 ≤ R
  ceilS : S ≤ 2592
  lo : R*k ≤ 8*m
  hi : 8*m ≤ S*k
  left : L*m ≤ 65536*n
  right : 65536*n ≤ H*m

private def topNum (R H b : ℕ) : ℕ :=
  min (b-1) (b*(H*R+8*65536)/(65536*R))

private def shrink (R L H b a : ℕ) : ℕ :=
  min (a*8*65536) (min (b*8*65536-R*(a*65536-b*H)) (a*8*65536-R*(b*L-a*65536)))

private def grade (R L H b : ℕ) : ℕ :=
  let a := topNum R H b
  if a = 0 then 0
  else if b*L*R < (a-1)*65536*(R+8) then 65536
  else if a*65536*(R+8) ≤ b*L*R ∨ a.gcd b ≠ 1 then 0
  else shrink R L H b a / (a*8) + 1

private lemma num_bounds {m n k R S L H a b x : ℕ} (h : Tile m n k R S L H)
    (hx : m < b*x) (hy : b*x ≤ m+k) (hab : a < b)
    (hl : n < a*x) (hu : a*x ≤ n+k) :
    0 < a ∧ a ≤ topNum R H b ∧ b*L*R < a*65536*(R+8) := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hl)
  have hb : 0 < b := by omega
  have hk : 0 < k := lt_of_lt_of_le (by decide) h.scale
  have hr : 0 < R := lt_of_lt_of_le (by decide) h.floorR
  have hm : 0 < m := by
    have h1 := h.lo
    have h2 : 0 < R*k := by positivity
    omega
  refine ⟨ha,le_min (by omega) ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_),?_⟩
  · apply le_of_mul_le_mul_right _ hm
    linear_combination
      a * 65536 * R * hx.le + b * 65536 * R * hu + b * R * h.right + b * 65536 * h.lo
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le m)
    linear_combination
      b * R * h.left + b * 65536 * R * hl + a * 65536 * R * hy + a * 65536 * h.lo

private lemma span_right {m n k R S L H a b x y : ℕ} (h : Tile m n k R S L H)
    (hf : b*(x-y) ≤ k) (hab : a ≤ b) (hy : m < b*y) (hu : a*x ≤ n+k) (hlt : y ≤ x) :
    a*8*65536*(b*(x-y)) ≤ (b*8*65536-R*(a*65536-b*H))*k := by
  rw [Nat.sub_mul]
  apply Nat.le_sub_of_add_le
  have hd := Nat.sub_add_cancel hlt
  by_cases he : a*65536 ≤ b*H
  · rw [Nat.sub_eq_zero_of_le he, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 8 hab)) hf
  linear_combination
    a * 8 * 65536 * hy.le + b * 8 * 65536 * hu + b * 8 * h.right +
    (a*65536-b*H) * h.lo + a * 8 * 65536 * b * hd +
    8 * m * (Nat.sub_add_cancel (le_of_not_ge he))

private lemma span_left {m n k R S L H a b x y : ℕ} (h : Tile m n k R S L H)
    (hf : b*(x-y) ≤ k) (hx : b*x ≤ m+k) (hl : n < a*y) (hlt : y ≤ x) :
    a*8*65536*(b*(x-y)) ≤ (a*8*65536-R*(b*L-a*65536))*k := by
  rw [Nat.sub_mul]
  apply Nat.le_sub_of_add_le
  by_cases he : b*L ≤ a*65536
  · rw [Nat.sub_eq_zero_of_le he, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    exact Nat.mul_le_mul_left _ hf
  have hd := Nat.sub_add_cancel hlt
  linear_combination
    a * 8 * 65536 * hx + b * 8 * 65536 * hl.le + b * 8 * h.left +
    (b*L-a*65536) * h.lo + a * 8 * 65536 * b * hd +
    8 * m * (Nat.sub_add_cancel (le_of_not_ge he))

private lemma grade_ok {m n k R S L H b x y : ℕ} (h : Tile m n k R S L H)
    (hx : Sample m n k b x) (hy : Sample m n k b y) (hle : y ≤ x) :
    0 < grade R L H b ∧ 65536 * (b*(x-y)) ≤ grade R L H b * k := by
  obtain ⟨hx1,hx2,a,ha,hac,ha1,ha2⟩ := hx
  obtain ⟨hy1,hy2,c,hc,_,hc1,hc2⟩ := hy
  obtain ⟨hap,ha3,ha4⟩ := num_bounds h hx1 hx2 ha ha1 ha2
  obtain ⟨hcp,hc3,hc4⟩ := num_bounds h hy1 hy2 hc hc1 hc2
  have full : b*(x-y) ≤ k := by rw [Nat.mul_sub]; omega
  unfold grade
  dsimp only
  rw [if_neg (by omega)]
  split
  · exact ⟨by decide, Nat.mul_le_mul_left _ full⟩
  next hcut =>
    have ha' : a = topNum R H b := by
      by_contra! hne
      have h' := Nat.mul_le_mul_right (R+8) (Nat.mul_le_mul_right 65536
        (show a ≤ topNum R H b - 1 by omega))
      omega
    have hc' : c = topNum R H b := by
      by_contra! hne
      have h' := Nat.mul_le_mul_right (R+8) (Nat.mul_le_mul_right 65536
        (show c ≤ topNum R H b - 1 by omega))
      omega
    have he : c = a := hc'.trans ha'.symm
    rw [he] at hc1
    rw [← ha',if_neg (not_or.mpr ⟨not_le_of_gt ha4, not_not.mpr hac.gcd_eq_one⟩)]
    refine ⟨Nat.succ_pos _,?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < a*8 by positivity)
    rw [← Nat.mul_assoc (a*8) 65536,← Nat.mul_assoc (a*8) _ k]
    apply le_trans _ (Nat.mul_le_mul_right k
      (show shrink R L H b a ≤ a*8 * (shrink R L H b a / (a*8) + 1) by
        exact (Nat.lt_mul_div_succ _ (by positivity)).le))
    unfold shrink
    rw [← min_mul_mul_right,← min_mul_mul_right]
    exact le_min (Nat.mul_le_mul_left _ full)
      (le_min (span_right h full ha.le hy1 ha2 hle) (span_left h full hx2 hc1 hle))

open scoped Classical

private noncomputable def ticket (m n k b q : ℕ) : ℝ :=
  if k < q ∧ ∃ x, Sample m n k b x ∧ q ∣ x then Λ q else 0

private noncomputable def charge (m n k b : ℕ) :=
  ∑ q ∈ Icc 0 (m+k), ticket m n k b q

private lemma ticket_nn (m n k b q : ℕ) : 0 ≤ ticket m n k b q := by
  unfold ticket
  split
  · exact vonMangoldt_nonneg
  · exact le_rfl

private lemma collect_hits {m n k B q : ℕ} (hm : n+k ≤ m) (hh : MatchAll n m k)
    (hp : IsPrimePow q) (hq : m/q < (m+k)/q) (hlarge : (m+k)/(B+1) < q)
    (hk : k < q) :
    ∃ b ∈ Icc 2 B, ticket m n k b q = Λ q := by
  have hen := (Nat.div_lt_iff_lt_mul hp.pos).mp ((hh q hp).mpr hq)
  have hem := (Nat.div_lt_iff_lt_mul hp.pos).mp hq
  have hen' := Nat.div_mul_le_self (n+k) q
  have hem' := Nat.div_mul_le_self (m+k) q
  have hB := (Nat.div_lt_iff_lt_mul (by omega : 0 < B+1)).mp hlarge
  obtain ⟨a,b,hab,hu,hv⟩ := Nat.exists_coprime ((n+k)/q) ((m+k)/q)
  let g := Nat.gcd ((n+k)/q) ((m+k)/q)
  let x := g*q
  have ax : (n+k)/q*q = a*x := by rw [hu, Nat.mul_assoc]
  have bx : (m+k)/q*q = b*x := by rw [hv, Nat.mul_assoc]
  rw [ax] at hen hen'
  rw [bx] at hem hem'
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hen; omega)
  have hl : a < b := lt_of_mul_lt_mul_right (show a*x < b*x by omega) (Nat.zero_le _)
  have h' : 0 < g := by
    by_contra! hg
    have hz : x = 0 := by simp [x, Nat.eq_zero_of_le_zero hg]
    rw [hz,mul_zero] at hem
    omega
  have hv' : (m+k)/q ≤ B := by
    have := (Nat.div_lt_iff_lt_mul hp.pos).mpr (show m+k < (B+1)*q by rwa [mul_comm])
    omega
  have hb : b ≤ B := (Nat.le_mul_of_pos_right b h').trans (hv.symm.le.trans hv')
  refine ⟨b,mem_Icc.mpr ⟨by omega,hb⟩,?_⟩
  exact if_pos ⟨hk,x,⟨hem,hem',a,hl,hab,hen,hen'⟩,dvd_mul_left q g⟩

private lemma budget {m n k B : ℕ} (hm : n+k ≤ m) (hh : MatchAll n m k)
    (hB : k ≤ (m+k)/(B+1)) :
    chunks m k ≤ ψ (↑((m+k)/(B+1)):ℝ) + ∑ b ∈ Icc 2 B, charge m n k b := by
  rw [chunks_sum,psi_eq_sum_Icc,Nat.floor_natCast]
  have hi : Icc 0 ((m+k)/(B+1)) = (Icc 0 (m+k)).filter (· ≤ (m+k)/(B+1)) := by
    have := Nat.div_le_self (m+k) (B+1)
    ext; simp; omega
  unfold charge
  rw [hi, sum_filter, sum_comm (s:=Icc 2 B), ← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hn := sum_nonneg (s:=Icc 2 B) (fun b _ => ticket_nn m n k b q)
  have ht := mul_le_of_le_one_right (vonMangoldt_nonneg (n:=q)) (carry m k q).2
  split
  · exact ht.trans (le_add_of_nonneg_right hn)
  next h =>
    rw [zero_add]
    by_cases hp : IsPrimePow q
    · by_cases hg : m/q < (m+k)/q
      · obtain ⟨b,hb,he⟩ := collect_hits (B:=B) hm hh hp hg (by omega) (by omega)
        exact ht.trans (he ▸ single_le_sum (f:=fun b => ticket m n k b q)
          (fun b _ => ticket_nn m n k b q) hb)
      have hi : (↑((m+k)/q):ℝ) ≤ ↑(m/q) := by exact_mod_cast le_of_not_gt hg
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos vonMangoldt_nonneg
        (by linarith [show (0:ℝ) ≤ ↑(k/q) by positivity])) hn
    rw [vonMangoldt_eq_zero_iff.mpr hp, zero_mul]
    exact hn

private lemma charge_le {m n k b lo len : ℕ} (hu : lo+len ≤ m+k) (hl : len ≤ k)
    (cover : ∀ x, Sample m n k b x → lo < x ∧ x ≤ lo+len) :
    charge m n k b ≤ chunks lo len := by
  have hi : Icc 0 (lo+len) = (Icc 0 (m+k)).filter (· ≤ lo+len) := by ext; simp; omega
  rw [charge,chunks_sum,hi,sum_filter]
  apply sum_le_sum
  intro q _
  unfold ticket
  split
  next h =>
    obtain ⟨hk,x,hx,u,rfl⟩ := h
    obtain ⟨h1,h2⟩ := cover _ hx
    rw [mul_comm] at h1 h2
    have h0 : 0 < q := by omega
    rw [if_pos (by exact (Nat.le_mul_of_pos_left q (by by_contra! hu; simp [Nat.eq_zero_of_le_zero hu] at h1)).trans h2)]
    have hlt := (Nat.div_lt_iff_lt_mul h0).mpr h1
    have hle := (Nat.le_div_iff_mul_le h0).mpr h2
    apply le_mul_of_one_le_right vonMangoldt_nonneg
    rw [Nat.div_eq_of_lt (show len < q by omega),Nat.cast_zero,sub_zero,le_sub_iff_add_le]
    exact_mod_cast (show 1 + lo/q ≤ (lo+len)/q by omega)
  split
  · exact mul_nonneg vonMangoldt_nonneg (carry lo len q).1
  · exact le_rfl
private lemma upper_chunk (x t : ℕ) (ht : 0 < t) :
    chunks x t ≤ t*(Real.log (x+t:ℕ) - Real.log t + 1) := by
  have hu : F (x+t)-F x ≤ t*Real.log (x+t:ℕ) := by
    clear ht
    induction t with
    | zero => simp
    | succ t ih =>
      have he : F (x+(t+1)) = F (x+t) + Real.log (x+t+1:ℕ) := by
        unfold F
        rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity),add_comm]
      rw [he,← Nat.add_assoc,Nat.cast_succ t]
      have hle : (t:ℝ)*Real.log (x+t:ℕ) ≤ t*Real.log (x+t+1:ℕ) := by
        by_cases hz : t = 0
        · simp [hz]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (x+t))
      linarith
  have hl := (stirling_nat_bounds t ht).1
  unfold chunks F at *
  linarith


-- Supporting lines to w ↦ w (1 + log(A/w)).
private def tax (w b p c : ℕ) : ℕ :=
  (1000000/c + p*w/65536)/b + 11

private def fee (w b p : ℕ) : ℕ :=
  if w = 0 then 0 else
    min (tax w b p 1) (min (tax w b (p+694000) 2)
      (min (tax w b (p+1388000) 4) (tax w b (p+2776000) 16)))

private lemma tangent {lo len k b c S p : ℕ} (hlen : 0 < len)
    (hk : 0 < k) (hb : 0 < b) (hc : 0 < c)
    (hend : 8*(b*(lo+len)) ≤ (S+8)*k)
    (hp : 1000000 * Real.log (((S:ℝ)+8)*c/8) ≤ p) :
    1000000*b*chunks lo len ≤ 1000000*(k:ℝ)/c + p*(b*len:ℝ) := by
  have hh := Real.log_le_sub_one_of_pos
    (show 0 < (k:ℝ) / (b*c*len:ℝ) by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), le_sub_iff_add_le,
    le_div_iff₀ (by positivity)] at hh
  have he : (b:ℝ) * ↑(lo+len:ℕ) ≤ ((S:ℝ)+8) * k / 8 := by
    rw [le_div_iff₀ (by norm_num),mul_comm _ (8:ℝ)]
    exact_mod_cast hend
  have hs := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity)] at hs
  rw [Real.log_div (by positivity) (by norm_num),Real.log_mul (by positivity) (by positivity)] at hp
  have hc' : (0:ℝ) < c := by positivity
  rw [← sub_le_iff_le_add,le_div_iff₀ hc']
  linear_combination
    1000000 * b * c * (upper_chunk lo len hlen) +
    1000000 * hh + 1000000 * b * c * len * hs + b * c * len * hp

private lemma tax_bound {lo len k b c S p w : ℕ} (hlen : 0 < len)
    (hk : 10000000 ≤ k) (hb : 0 < b) (hc : 0 < c)
    (hd : c ∣ 1000000) (hend : 8*(b*(lo+len)) ≤ (S+8)*k)
    (hp : 1000000 * Real.log (((S:ℝ)+8)*c/8) ≤ p) (hp' : p ≤ 10000000)
    (hw : 65536*(b*len) ≤ w*k + 65536*b) :
    1000000 * chunks lo len ≤ tax w b p c * (k:ℝ) := by
  have h := tangent hlen (by omega) hb hc hend hp
  have hq : (1000000:ℝ) / c = ↑(1000000/c:ℕ) := by
    rw [div_eq_iff (by positivity)]
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  rw [mul_div_right_comm, hq] at h
  have he : p*(b*len) + (1000000/c)*k ≤ b * tax w b p c * k := by
    have hx := Nat.lt_mul_div_succ (p*w) (by decide : 0 < 65536)
    have hy := Nat.lt_mul_div_succ (1000000/c + p*w/65536) hb
    have ht : p ≤ k := by omega
    unfold tax
    apply le_of_mul_le_mul_left _ (by decide : 0 < (65536:ℕ))
    have h1 : p*w+1 ≤ 65536*(p*w/65536+1) := hx
    have h2 : 1000000/c+p*w/65536+1 ≤ b*((1000000/c+p*w/65536)/b+1) := hy
    have hb' : 1 ≤ b := hb
    nlinarith only [Nat.mul_le_mul_left p hw, Nat.mul_le_mul_right k h1,
      Nat.mul_le_mul_right k h2, Nat.mul_le_mul_left b ht, Nat.mul_le_mul_right k hb',
      Nat.zero_le (b*k), Nat.zero_le k]
  have ht : (p:ℝ)*(b*len:ℝ) + ↑(1000000/c:ℕ)*(k:ℝ) ≤ (b:ℝ) * tax w b p c * k := by
    exact_mod_cast he
  apply le_of_mul_le_mul_left _ (show 0 < (b:ℝ) by positivity)
  linarith only [h,ht]

private lemma fee_bound {lo len k b S p w : ℕ} (hlen : 0 < len)
    (hk : 10000000 ≤ k) (hb : 0 < b)
    (hend : 8*(b*(lo+len)) ≤ (S+8)*k)
    (hp : 1000000 * Real.log (((S:ℝ)+8)/8) ≤ p) (hp' : p ≤ 7000000)
    (hw : 65536*(b*len) ≤ w*k + 65536*b) (hw' : 0 < w) :
    1000000 * chunks lo len ≤ fee w b p * (k:ℝ) := by
  have hi (c i : ℕ) (hc : c = 2^i) :
      1000000 * Real.log (((S:ℝ)+8)*c/8) ≤ (p:ℝ) + 694000*i := by
    rw [mul_div_right_comm,Real.log_mul (by positivity) (by rw [hc]; positivity),hc,
      Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    linarith only [hp,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg i),
      (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  unfold fee
  rw [if_neg (by omega),Nat.cast_min,Nat.cast_min,Nat.cast_min,
    min_mul_of_nonneg _ _ (Nat.cast_nonneg k),
    min_mul_of_nonneg _ _ (Nat.cast_nonneg k),
    min_mul_of_nonneg _ _ (Nat.cast_nonneg k)]
  refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
  · exact tax_bound hlen hk hb (by decide) (by decide) hend (by simpa using hp) (by omega) hw
  · exact tax_bound hlen hk hb (by decide) (by decide) hend
      (by push_cast; simpa using hi 2 1 rfl) (by omega) hw
  · exact tax_bound hlen hk hb (by decide) (by decide) hend
      (by push_cast; linarith [hi 4 2 rfl]) (by omega) hw
  · exact tax_bound hlen hk hb (by decide) (by decide) hend
      (by push_cast; linarith [hi 16 4 rfl]) (by omega) hw

private lemma charge_bound {m n k R S L H b p : ℕ} (h : Tile m n k R S L H)
    (hb : 2 ≤ b) (hp : 1000000 * Real.log (((S:ℝ)+8)/8) ≤ p) (hp' : p ≤ 7000000) :
    1000000 * charge m n k b ≤ fee (grade R L H b) b p * (k:ℝ) := by
  let s := (Icc 1 (m+k)).filter (Sample m n k b)
  have sub {x : ℕ} (hx : Sample m n k b x) : x ∈ s := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,(Nat.le_mul_of_pos_left _ (by omega : 0 < b)).trans hx.2.1⟩,hx⟩
    have := hx.1
    by_contra! hn
    rw [show x=0 by omega,mul_zero] at this; omega
  by_cases ht : s.Nonempty
  · let x := s.max' ht
    let y := s.min' ht
    have hx : x ∈ s := s.max'_mem ht
    have hy : y ∈ s := s.min'_mem ht
    have hx' : Sample m n k b x := (mem_filter.mp hx).2
    have hy' : Sample m n k b y := (mem_filter.mp hy).2
    have hxy : y ≤ x := s.min'_le _ hx
    have hy1 : 1 ≤ y := (mem_Icc.mp (mem_filter.mp hy).1).1
    have hx2 : x ≤ m+k := (mem_Icc.mp (mem_filter.mp hx).1).2
    have hh := grade_ok h hx' hy' hxy
    let t := x-y+1
    have he : y-1+t=x := by unfold t; omega
    have ht' : t ≤ k := by
      have hk := h.scale
      have hlen := Nat.le_mul_of_pos_left (x-y) (by omega : 0 < b)
      rw [Nat.mul_sub] at hlen
      have hhi := hx'.2.1
      have hlo := hy'.1
      unfold t
      omega
    have hu : 8*(b*(y-1+t)) ≤ (S+8)*k := by
      rw [he,Nat.add_mul]; have := h.hi; have hhi := hx'.2.1; omega
    have hw : 65536*(b*t) ≤ grade R L H b*k+65536*b := by
      unfold t; rw [Nat.mul_add,Nat.mul_one]; omega
    apply le_trans _ (fee_bound (len:=t) (by unfold t; omega) h.scale (by omega) hu hp hp' hw hh.1)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine charge_le (lo:=y-1) (by omega) ht' ?_
    intro z hz
    have h₁ : y ≤ z := s.min'_le z (sub hz)
    have h₂ : z ≤ x := s.le_max' z (sub hz)
    omega
  · have he : charge m n k b = 0 := by
      apply sum_eq_zero
      intro q _
      unfold ticket
      split
      next hq =>
        obtain ⟨_,x,hx,_⟩ := hq
        exact (ht ⟨x,sub hx⟩).elim
      exact rfl
    rw [he,mul_zero]; positivity

private def total (R L H p : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => total R L H p t + fee (grade R L H (t+2)) (t+2) p

private def ceilingFee (S t : ℕ) := 1039000*(S+8)/(8*(t+2))+251

private def lowerFee (R u : ℕ) := 693*u + R*1000000/(R+8)

private def testRow (R S u p : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | L, [] => decide (65536 ≤ L)
  | L, (H,t)::xs => decide (8*(t+2) ≤ R ∧
      ceilingFee S t + total R L H p t + 50 < lowerFee R u) &&
    testRow R S u p H xs

private def checkRow (R S u v : ℕ) (xs : List (ℕ × ℕ)) :=
  decide (95 ≤ R ∧ S ≤ 2592 ∧ 694*v ≤ 7000000 ∧
    2^u*8^1000 ≤ (R+8)^1000 ∧ (S+8)^1000 ≤ 2^v*8^1000) &&
  testRow R S u (694*v) (65536*(R-32)/R) xs

private lemma total_bound {m n k R S L H p : ℕ} (h : Tile m n k R S L H)
    (hp : 1000000 * Real.log (((S:ℝ)+8)/8) ≤ p) (hp' : p ≤ 7000000)
    (t : ℕ) : 1000000 * (∑ b ∈ Icc 2 (t+1), charge m n k b) ≤ total R L H p t * (k:ℝ) := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    have he : Icc 2 (t+1+1) = insert (t+2) (Icc 2 (t+1)) := by ext; simp; omega
    rw [he,sum_insert (by simp),mul_add,total,Nat.cast_add,add_mul,add_comm]
    exact add_le_add ih (charge_bound h (by omega) hp hp')

private lemma lower_main (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (a : ℝ) (ha : 1 ≤ a)
    (h : a*(k:ℝ) ≤ m) :
    k * (Real.log ((a:ℝ)+1) + a / ((a:ℝ)+1)) - 3 * Real.log (m+k:ℕ) - 2 ≤ chunks m k := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm0 : (0:ℝ) < m := by linarith
  have hk0 : (0:ℝ) < k := by linarith
  have h' : (a:ℝ)*k ≤ m := h
  have hx : (1:ℝ) ≤ ↑(m+k) := by push_cast; linarith
  have t (n : ℕ) : T n = F n := by simp [T,F]
  have hl := (T_bounds hx).1
  have hu := (T_bounds hm').2
  have hv := (T_bounds hk').2
  rw [t] at hl hu hv
  have h1 := Real.log_le_log hm0 (by push_cast; linarith : (m:ℝ) ≤ ↑(m+k))
  have h2 := Real.log_le_log hk0 (by push_cast; linarith : (k:ℝ) ≤ ↑(m+k))
  have hlo : (a:ℝ)+1 ≤ (m+k:ℕ) / (k:ℝ) := by
    rw [le_div_iff₀ hk0]
    push_cast
    linarith
  have ha1 := Real.log_le_log (by positivity) hlo
  rw [Real.log_div (by positivity) hk0.ne'] at ha1
  have ha2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < (m:ℝ)/↑(m+k) by positivity)
  rw [Real.log_div hm0.ne' (by positivity)] at ha2
  have he : (k:ℝ) * (a/((a:ℝ)+1)) ≤ m * (1 - (m:ℝ)/↑(m+k)) := by
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h' hk0.le]
  unfold chunks
  push_cast at *
  linear_combination hl + hu + hv + h1 + h2 + (k:ℝ) * ha1 + (m:ℝ) * ha2 + he


private lemma log_ceiling (k x : ℕ) (hk : 10000000 ≤ k) (hx : 0 < x) (hu : x ≤ 325*k) :
    51 * (Real.log (x:ℝ)+1) ≤ 0.00025*k := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < x / 4294967296 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have t : Real.log (4294967296:ℝ) = 32*Real.log 2 := by
    rw [show (4294967296:ℝ) = 2^32 by norm_num, Real.log_pow]; norm_num
  have hk' : (10000000:ℝ) ≤ k := by exact_mod_cast hk
  have hu' : (x:ℝ) ≤ 325*k := by exact_mod_cast hu
  linarith [Real.log_two_lt_d9]

private lemma small_ratio {n m k : ℕ} (h : MatchAll n m k) (hnm : n+k ≤ m) (hk : 10000000 ≤ k) :
    95*k < 8*m := by
  by_contra! hm
  apply no_after h hnm
  apply between
  have h₁ := sharpU m (by omega)
  have h₂ := sharpL (m+k) (by omega)
  have h₃ := log_ceiling k m hk (by omega) (by omega)
  have h₄ := log_ceiling k (m+k) hk (by omega) (by omega)
  have h₅ : 8*(m:ℝ) ≤ 95*k := by exact_mod_cast hm
  have h₆ : (10000000:ℝ) ≤ k := by exact_mod_cast hk
  push_cast at *
  linarith


private lemma logpow (R t u : ℕ) :
    Real.log ((2:ℝ)^u*8^t) = u*Real.log 2 + t*Real.log 8 ∧
    (0:ℝ) < 2^u * 8^t ∧
    Real.log (((R:ℝ)+8)^t) = t*Real.log ((R:ℝ)+8) ∧
    (0:ℝ) < ((R:ℝ)+8)^t := by
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  exact ⟨rfl,by positivity,rfl,by positivity⟩

private lemma log_limits {R S u v : ℕ}
    (hu : 2^u*8^1000 ≤ (R+8)^1000) (hv : (S+8)^1000 ≤ 2^v*8^1000) :
    693*(u:ℝ) ≤ 1000000*Real.log ((R:ℝ)/8+1) ∧
    1000000*Real.log (((S:ℝ)+8)/8) ≤ ↑(694*v:ℕ) := by
  have hl : (2:ℝ)^u*8^1000 ≤ ((R:ℝ)+8)^1000 := by exact_mod_cast hu
  have hr : ((S:ℝ)+8)^1000 ≤ (2:ℝ)^v*8^1000 := by exact_mod_cast hv
  have ha := Real.log_le_log (logpow R 1000 u).2.1 hl
  have hb := Real.log_le_log (logpow S 1000 v).2.2.2 hr
  rw [(logpow R 1000 u).1,(logpow R 1000 u).2.2.1] at ha
  rw [(logpow S 1000 v).1,(logpow S 1000 v).2.2.1] at hb
  clear hl hr hu hv
  rw [show (R:ℝ)/8+1 = (R+8)/8 by ring,Real.log_div (by positivity) (by norm_num),
    Real.log_div (by positivity) (by norm_num)]
  push_cast at ha hb ⊢
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg u),
      (Nat.cast_nonneg u : (0:ℝ) ≤ u)]
  · linarith only [hb,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg v),
      (Nat.cast_nonneg v : (0:ℝ) ≤ v)]

private lemma lowerTile {m n k R S L H u : ℕ} (h : Tile m n k R S L H)
    (hl : 693*(u:ℝ) ≤ 1000000*Real.log ((R:ℝ)/8+1)) :
    lowerFee R u * (k:ℝ) ≤ 1000000*chunks m k + 50*k := by
  have hk := h.scale
  have hr := h.floorR
  have hrk := Nat.mul_le_mul_right k hr
  have hm := h.lo
  have hs := (h.hi.trans (Nat.mul_le_mul_right k h.ceilS))
  have hc := log_ceiling k (m+k) hk (by omega) (by omega)
  have hr' : (95:ℝ) ≤ R := by exact_mod_cast hr
  have hm' : (R:ℝ)*k ≤ 8*m := by exact_mod_cast hm
  have hd := lower_main m k (by omega) (by omega) ((R:ℝ)/8) (by linarith) (by linarith)
  have hu : (↑(R*1000000/(R+8):ℕ):ℝ) ≤ 1000000*((R:ℝ)/8 / (R/8+1)) := by
    rw [show 1000000*((R:ℝ)/8 / (R/8+1)) = R*1000000/(R+8) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (R*1000000) (R+8)
  have hk' : (10000000:ℝ) ≤ k := by exact_mod_cast hk
  unfold lowerFee
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hd,hc,hk',mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k)]

private lemma upperTile {m n k R S L H t : ℕ} (h : Tile m n k R S L H)
    (ht : 8*(t+2) ≤ R) :
    k ≤ (m+k)/(t+2) ∧
    1000000 * ψ (↑((m+k)/(t+2)):ℝ) ≤ ceilingFee S t * (k:ℝ) := by
  have hk := h.scale
  have ht' := (Nat.mul_le_mul_right k ht).trans h.lo
  have hs := h.hi
  have hs' := hs.trans (Nat.mul_le_mul_right k h.ceilS)
  let x := (m+k)/(t+2)
  have hx : k ≤ x := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    nlinarith
  refine ⟨hx,?_⟩
  have hle : x ≤ 325*k := (Nat.div_le_self _ _).trans (by omega)
  have hc := log_ceiling k x hk (by omega) hle
  have ha := sharpU x (by omega)
  have hu : 1039000*x ≤ (1039000*(S+8)/(8*(t+2))+1) * k := by
    have hw := Nat.lt_mul_div_succ (1039000*(S+8)) (by omega : 0 < 8*(t+2))
    have he : x*(t+2) ≤ m+k := Nat.div_mul_le_self _ _
    apply le_of_mul_le_mul_left _ (by omega : 0 < 8*(t+2))
    nlinarith only [he,hs,Nat.mul_le_mul_right k hw.le]
  have hc' : 1039000*(x:ℝ) ≤ (↑(1039000*(S+8)/(8*(t+2)):ℕ)+1) * k := by exact_mod_cast hu
  unfold ceilingFee
  rw [Nat.cast_add,Nat.cast_ofNat]
  change 1000000 * ψ (x:ℝ) ≤ _
  linarith only [hc,ha,hc']

private def Slab (R S : ℕ) : Prop :=
  ∀ n m k : ℕ, 10000000 ≤ k → n+k ≤ m → MatchAll n m k → m ≤ n+4*k → R*k ≤ 8*m → 8*m ≤ S*k → False

private lemma slabOf (R S u v : ℕ) (xs : List (ℕ × ℕ)) (ht : checkRow R S u v xs = true) :
    Slab R S := by
  intro n m k hk hnm hh hd hr hs
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hR,hS,hp,hu,hv⟩,hc⟩ := ht
  obtain ⟨hl,hg⟩ := log_limits hu hv
  have left : 65536*(R-32)/R*m ≤ 65536*n := by
    apply le_of_mul_le_mul_right _ (show 0 < R by omega)
    have he := Nat.div_mul_le_self (65536*(R-32)) R
    have he' : R-32+32 = R := by omega
    nlinarith only [Nat.mul_le_mul_right m he, Nat.mul_le_mul_left R hd,hr,
      congrArg (fun z : ℕ => z*m) he']
  suffices helper : ∀ L, L*m ≤ 65536*n → testRow R S u (694*v) L xs = true → False from
    helper _ left hc
  clear hc
  induction xs with
  | nil =>
    intro L hL ht
    simp only [testRow,decide_eq_true_eq] at ht
    have := (Nat.mul_le_mul_right m ht).trans hL
    omega
  | cons w ws ih =>
    obtain ⟨H,t⟩ := w
    intro L hL ht
    rw [testRow,Bool.and_eq_true,decide_eq_true_eq] at ht
    rcases le_total (65536*n) (H*m) with hH|hH
    · have h : Tile m n k R S L H := ⟨hk,hR,hS,hr,hs,hL,hH⟩
      have hl' := lowerTile h hl
      obtain ⟨hc,hu'⟩ := upperTile h ht.1.1
      have he := budget (B:=t+1) hnm hh hc
      have hz := total_bound h hg hp t
      have hf : (ceilingFee S t:ℝ) + total R L H (694*v) t + 50 < lowerFee R u := by
        exact_mod_cast ht.1.2
      have hk' : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
      linarith only [hl',hu',he,hz,mul_lt_mul_of_pos_right hf hk']
    exact ih H hH ht.2

private lemma mergeSlabs {R S T : ℕ} (a : Slab R S) (b : Slab S T) : Slab R T := by
  intro n m k hk hnm hh hd hlo hhi
  rcases le_total (8*m) (S*k) with h|h
  · exact a n m k hk hnm hh hd hlo h
  exact b n m k hk hnm hh hd h hhi
set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab0 : Slab 95 99 :=
  slabOf 95 99 3686 3742 [
    (44149,5),(44839,5),(45529,5),(46219,5),(46909,5),(47599,5),(48979,7),(54498,2),
    (65536,4)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab1 : Slab 99 112 :=
  slabOf 99 112 3741 3907 [
    (45014,8),(45676,8),(46007,5),(46338,5),(47000,5),(47662,5),(48324,7),(48986,7),
    (49317,7),(49648,7),(49979,7),(50310,7),(50641,7),(50972,7),(51303,7),(51634,7),
    (51799,7),(51965,7),(52296,3),(54944,3),(65536,4)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab2 : Slab 112 128 :=
  slabOf 112 128 3906 4088 [
    (47981,7),(48566,7),(49151,7),(49736,7),(50321,7),(50906,7),(51492,7),(51784,7),
    (52077,9),(52369,9),(52662,9),(53832,3),(56173,4),(65536,4)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab3 : Slab 128 144 :=
  slabOf 128 144 4087 4248 [
    (49664,9),(50176,7),(50688,7),(51200,7),(51712,7),(52224,9),(53248,9),(53760,9),
    (54016,9),(54272,4),(55296,4),(57344,4),(65536,5)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab4 : Slab 144 168 :=
  slabOf 144 168 4247 4460 [
    (51427,9),(51882,9),(52792,9),(53247,9),(53702,9),(54157,9),(54613,9),(55068,11),
    (55295,11),(55523,4),(56433,5),(58254,5),(65536,6)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab5 : Slab 168 200 :=
  slabOf 168 200 4459 4701 [
    (53442,9),(53832,9),(54222,11),(54612,11),(55002,11),(55392,11),(55782,11),(56173,11),
    (56368,13),(56563,13),(56953,13),(57733,6),(59294,6),(65536,7)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab6 : Slab 200 240 :=
  slabOf 200 240 4700 4955 [
    (55705,11),(56360,13),(56687,13),(57015,13),(57671,13),(57834,15),(57998,15),(58326,7),
    (58982,7),(60293,7),(65536,9)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab7 : Slab 240 312 :=
  slabOf 240 312 4954 5322 [
    (57070,17),(57343,17),(57616,15),(57889,15),(58162,15),(58435,17),(58708,17),(58981,17),
    (59254,17),(59288,19),(59322,19),(59390,19),(59458,19),(59527,19),(60073,9),(61166,9),
    (65536,11)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab8 : Slab 312 408 :=
  slabOf 312 408 5321 5701 [
    (59234,19),(59654,19),(60074,21),(60284,21),(60494,23),(60599,23),(60704,23),(60914,11),
    (61334,11),(62175,12),(65536,15)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab9 : Slab 408 536 :=
  slabOf 408 536 5700 6088 [
    (60716,25),(61037,25),(61358,27),(61519,29),(61680,29),(62965,14),(65536,20)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab10 : Slab 536 704 :=
  slabOf 536 704 6087 6476 [
    (61867,33),(62112,33),(62356,35),(62601,18),(63579,19),(65536,26)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab11 : Slab 704 920 :=
  slabOf 704 920 6475 6858 [
    (62743,43),(62929,45),(63301,22),(64046,25),(65536,34)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab12 : Slab 920 1200 :=
  slabOf 920 1200 6857 7239 [
    (63541,55),(63826,29),(64396,33),(65536,45)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab13 : Slab 1200 1560 :=
  slabOf 1200 1560 7238 7615 [
    (64006,71),(64225,39),(64662,43),(65536,58)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab14 : Slab 1560 2032 :=
  slabOf 1560 2032 7614 7995 [
    (65536,45)] (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 25000000 in
private lemma slab15 : Slab 2032 2592 :=
  slabOf 2032 2592 7994 8345 [
    (65536,59)] (by decide +kernel)

private lemma allSlabs : Slab 95 2592 :=
  (mergeSlabs (mergeSlabs (mergeSlabs (mergeSlabs slab0 slab1) (mergeSlabs slab2 slab3)) (mergeSlabs (mergeSlabs slab4 slab5) (mergeSlabs slab6 slab7))) (mergeSlabs (mergeSlabs (mergeSlabs slab8 slab9) (mergeSlabs slab10 slab11)) (mergeSlabs (mergeSlabs slab12 slab13) (mergeSlabs slab14 slab15))))
private def wheel : ℕ := 0x2f8f48f047dac8d3fded2fa42bf28ad1eff102586ec641b8a42bdc8b7101b000e8828274a62bfb36f4aa211fbc52a1aa7b4c17d2e5f1d6a4d1fce20d14602cbcb9b4cc44c7b19e700b69def749c442eedf018438424926206c2d7d7bf8a64854d6377dbe614301792e7e8670e17aa9d9093c17ff3c01790f60b12fb7cf299bf6ed4326f53ee6b0538814202f22d2c66f382974459b5b37338164f58503bbcd4d354cbe2df4655091d9e7aefd005c16d8540db7fab850a2dd86a615a7adde55c950b87f742be354e1eabc06fe870fd4b3e978d47c0dc2237c65ffd5ba7f0f2680ecbb633ebd656770a3e4a7f212897f83ce8322cfc8b0121b3cc2449e4d198ea1750642178d6bc776bd6e077ab08bf32a0bc879b6cdb136a494c45425f63ba42966e65d7abcc6c84b87b150787c30e5ea862f267fd35f2bfe9f1a6786abbbe45184f68d2ad73984b0575ece889851e2fd42c4d1e63c5effe48c643614d9504aaab353fae1ee0b5290b0d1d53ebd26076066d7be6bf8b06d4e29e4c41c8a4788478e1fb5b2c514123d49e677104db4451a81110d75292b3c77435649716f2092ef1095b0dc0b748579011ea2f34f07320e6a3523d07a4f0c0c116eb9fff3939fceb9483e42efebcabb146e74bb530dc33f1a87717eafb95a0d6cde759a1f1bd72feca4cb57a51c1a22b0fdcf3ef2236f61fcaadd609310da4c389f744fe7a46a15a422cc8e723c9edfe07b5c970ec0b8f868b28ef113d5729186df9ef0152c6d84a03a8ca0fe83176909d6308a7382f5d6a2a174fe5dccd9f6f8c4c48bb823699677b298099550848ea1a285a41621fa0b3ff98ce9b5ff78d48fba8759531097cf345847bee2d26a02161c0006ebfcf3f438acb36275d475b08c99df685575913cce558aa15ae0ff9f52305a3adba464976167dee36c189d214e51cb596ae19e55c93cd24237c9cd01e64644f0102603aea6351a3f87e8f9a79f90ea50b3ebeac36fc2d83c731fcfd6caa3c3e9a3624ee4c5ad94eb82338369a3b2f83bc8493679d43d4ac15f85586530834aa799fc1fc653d121a5caf3221ee80231329b015c5fd6d16c94e77881a4d3f244b50665de1d436713af5eae40662437f690fa9ee359cfd0e9db48763fc561a0ef72b2021c0644d3733e38b56cf60721c2ffe3e6d19c5cc59199cce3bafd47a9fe7fd07a4f0607733308585dc8ea393b8fb23d0d7739618f275f5c98acdf0dda8a8bf1f1cd1f1a4a1c1aaa5d786a96b19150fd95dbbcc19b3dd650a8e393074083b9f28f108f2fdf21dff0c1ee4c8f15e017661e3c8f12bb019a53cfe23f3adf431543753e1a7902db8d08ccd9a1309f677c4d5fd300a2417eb81b871c2d122fa2e14213447a66500e7371dcfb21b62356c066cc95e36f09ad5ec4b7b443ea151eb0e6db7beae6402d12236281001068483d51d7cbeb0336134fb67eaeded415b7fb9e730b4ce510b09494369e98a8dcafd481987eb27ccc94754e78ca62c298c7b04a92c8f17717d7fdaa4338595e65464bd70783bfb81741279c0d449a56e73fe99b3357d86dd93edb3cba1bddefe5f9e8dc42f33cd042330ef63117a4be99d914391083d027e32af738fc9fe3990a278fc817360f01b70a3815a42c0959397bc3b970c374a760e63868242743acf57606cfa846769b544c75f9f1351e58ff99670085a7fb46fb838657e945a777741635c9bce3a51d4897f71d534101ffc5b099154f25d04700cc3bdc9ddbcbf46d1e8df84029f3b55fceb1bb96aad4f4ed6d1a15be92d13ebd93080cc191307e688b0d9f6cc7e97149016e030d5f160a4141b76817004a76cc6a6f6c2014eaad034ab504fc5314f61b0d681c7c5a024c8fa10ee27cda39191a0aa38644698b765db51c6a0379535c5cc9ac758abe861f8ae2c1059c05dc94fab2fec9e89621bd6f947a37d0198c2af82409b71a181f0840bdf11cdb903db07c9bb3e0a23104038cd2ff15df9283027fc99e8f8733fc30d591bdc3845b244852ee808cf28b7abef4562df20dc3e26d2a551270df196806e5cf710093222f65d3062e57a8ac2d85b6bc374ba1c42e973b5d491c4f1ed7ce02a7509a1ee34803551d87e3cb5ba4774bc26433b43b8cb3ab667df20240fb7fe23cf0483d30bb9a94a7c510556a48d59b377a484d853067e3d9c83b7f30f21ba38b2b03fae497215e516783e785209f8ca93fd1cfa276780cae942e9ea4e46f53788b62fcb99e8e13ba81590013541fa93ef6fee2c8f984ae79b053dcfb224c18e7e50c596ef193d4305de5f4fc33cf2d092a2857249c52f161841581acc4d49c235341e00c9ca4eaa33d8fabd05a3863f88d48a9014bffc5649e44a3e7b842da670b767d6d00c3853505cba98775613810635bcbcdea8ceb2713fb66f0c848e74efc191086db578d0949ce18466caf1aec4a61e7480e7b7895c60ee5216bd6c78ab09655d794b643fb7fc28e4d9262f6396b62f6e7eaf2965db42c38f9edd681c17d3eb224578006b4c58d6293d9ff4a2fb00ef80e20d3b43bb110efad19e2ea1d5d046926a7b8a0b3a58e1ab2b15b3e60fd802356d0b36ab94cb933596bc44514da77032339d6debac393469ddd59369da13cab230096e894f52e34ef4920e9269fff496926461e2a1f00a21ec55b0de7ef96aca60d4a928358f5bc1b5573e5964c62dc7419befa0052a873bfaa722ff0ba3eed39f2ecfa1cfe8b7b4f85ce6d475e1b92e72cf4ea18da6a0df9ed8957ec56c7ac7fb8d40655ce841ae0d92ad5e1531e7277e557a3aa20b35f25ebcc1a268346ae63a3971a8142fc740cc33c6f4a309e13aff4dfe2a4835ecab729d7cf77c3646cfe109745acbc29c180cb48dac06cc91106a18faa2271e899dad0f831408bac7c28e7131afe39f766a22f1d12e1840cdd9cbff74c9cab92047e58087d8a24168f7c3f525ea79015ec40f6c25fd8dd8f3cc190b1d73692bbd5667b1e7fed2b5b0b15262eb65a3ea2ab88d00365cc85072692f97687b686f2ffdb1347160b28e7e012da82b7b23dac131c59655a23395090a4e5c5e1b5f0eeea8ef3bdcf811d6628371aa72473a64063ff86fa7a3751ef876e62a52101f2ab0a315c6d9db487c7bd9ffc81237b6ca709b8c27bf7b0b9df24b67900005624dbd444733d951a3a82e46538acf179327c59cb6b0e90ec08dfbd51f4dc34dbe248e43e689cd3f1642f5c32150df030c892caf0a4ddb44cc35a2c9d8a11b1e5ada6a09cedf7da75f831ee6f2d6548505ec63926c5d90df3e6ee639eb3d71deb1b27066b734cd516f9f14fe42025c587c42b57b0d33e4dba7f246607779c68376e167ac4a8952de0174ee11525f2cf38c003e62f1d39ca4eab6be47010e10a93b0cc2848ab8012ce7e3dcbead0b96537aabde892b509bc372b46ac1dcb5fb1e7a2bfb75a3a29da9757bc717ec2c7f0b14ace78dde75d92f12b91de57fa72b6dc7f5e7d520a4cae9b883a2d93b3307516d25e63668da177d5833a0f584dd641905d667e6fc11f8e15e200cb578b9adc47e055b249cbef0c8f2542dd1061d05af841d53d433bc6c95384c02eb046c57c5c311a1233adcd19240c6b3e0ff385c920a1141c2a902824009ca3678ab2b135716200645b1a79c55ce65aa4144c8f8515b8e06215467e2394cb0a8bba5331b552d06ed657e592c891a513b09f1be7ddabe6456e50ec35d44b5f40f9d09b49803e862eeb95d530e08d686c87e69a6c540fc62df1e28cf38a943b389a3700c5f0eca87903e042105e5fd0b3386b7c6a424048138665f105cfcd0af3b71e8d41877a4a9d248f241394143d23c80d34a1c7dbb01e9edc350492be4b3e208eb9c9ca1152fd61857b03b9ac1add1de5691eaf387d2adce5b7f0c50804d0c0d42dd24a60137316c204d16c376d656bfdd172fd2a22e72037e132964d30d971fef91764757e8965aee20768ed65b9e0dc0cb857bfd96dd783137328247415154503466ca85160d7cafe55d3e40e45c28c0df5549409d583cbfc12aff6383d8087df409659b7db3f089fd56c61890f779fc2f60d06b32a32e8440fdd5d5d752316a65023eb091d3fdcb48a0461791e6072cc091f85830f0130e8a7a450070591f0948ba1e25ec764d5c646ce315bdb09baa391f48ba8be33252468950d77a6b375ca81496b27526dde7e40d3d87732d5ec3d9e195b8b2b230392da09509abf0e6a307b62538c0b5df0753b4c86e6d047a597d219965c5b983dc835e490a75a68148c762f105baeeca7bcef08050e02d7ee09ab25ba7707b04619d45ab7ee89a8c53654f947cb4b09301ca973dbcb1200a66b5ec67bb6e21b6f23e257890a0d9880fe44aebaacdce6d59cb1f2738af2316001841d8eb841a4d123ec28c8a00d806510cdaf97ffa3af60df87892d610afa3fb7244aa6ca42f931ddbaf7ba0db38d1e83f72ad49288d40a6680855603055a8d50c2c2744bddf751b416d7dcb62814581b7437c858f5c768390538e7c30640f58db05eccc9f38504d939b39a7cc6fee4a58126b302b9969db4248272bda8426493d0f23dfc29b392e633ba2a9542b43029badfa1eacf9530f6f718d227557c8fb0fb6c153f938281b7fc8ebfa595470dd2f48c7a45c0ef9913375782ca7a4f8872caa1a879b4a78dd911d8a0636d48aa02754de6109d3fc04ed7dd282d7ddce4a6b80b8684dc285f9a9cc68a2bd1aef419422f9f2eeb0162bbaa5a3c3e6c78701d10f99777ba1d53448bad8d0614adbc9ad6cead4558a56ea3e93d287bf317ce9b761615ac6d3945f88ecad88ab044c3a78f247132433c621f0076fd6d4f68a81e5a787170a6235cd5c39f6d78cd39ca30496cbc31f04c03263701ba3b3145f2a232a7b32718785947a11b88e6fcb02befb4350c66688063b67baa486c3df951706dcb037309e96009efb1ecf9e70bd0b58f0a9223668590b8f122d083a3d5b6758e2e63a1a0588eeb5b13f744a46039737dc733fe750447e668d5a1d7b625c5a5974002eb9fb0c8235bea16511c5bb9f84b92118a405366a35d18fe1497cd4fba63e8baecd7da0481012addbe39ab5940eabab114513ed2f5bdc92d7829bf8c15882fa128fd378b3dd20475debca7111c3b2547b38a6978b82863b96d33b7466a4d594e6fdffa6df31e40f6cc5cef9dafa02526b27eea85ab6a1879d55e9ecba2911a10459b1713b19a29709eb93a150b58a73939bc738d4b0a297ff1b49a83db18bc0b12f1c8169892f2ea56237acdcf1efcd80aeaa6bb88f53812781d9ea2fd4bebe63841aaa26ac827748e41fd5d280799b2a75d4b81d2b5b76d600f2f4fdfc84b89d4b31b144710a86cb284675fec7312b2a477eed7b297ffd9619349f83b9ab1480fc7711f3b71d8da27225eef75cc69ef6e722423d0dc3d086efcb3a2a028964146556bc052394ddcba80b58e47af23395edc993c9e595f0c593d0e322bd88615b799666f0887ac953581d0e213500d8959144a40b191b012874a985cb253c51e2b10998a22778fe564fef32caf13f1157ebcf2f97247a14554be4cb256c967e66f259ceb1bcbf8f228c60c987bf4894c03540018d5cd31feef3b6495de0e33d2fbd6f162b1823fe547215510eb42069a5dbeb727791151227a94c2f05c7db2de795b236a912d2b9bc37952d0c13f832bdc7b6b1a75ee587e34f7d7b40e8b251f380f5d849f64be28bfd6e7a192cffdfc30b7b9d2055710e7f6dbef5bb817e95abb20e49190bd735a1e786a76e3903dd13aac809183c2070752abbddd7f24684826f7750e3ab221779d0c3e8a170af862728480f7d1d36bb4f526d464892f98b99ae64410dffb5ae26eab4d73fd7f0e296bbd57d447a5c05882be82da310b904fd34c8b1e233bb62267bcbb2d48692149ec0a10843ea3a267f4a2a54b1dff9428b8632e8f8f0bba169b4e1eafccd65229c23277ad8580ff7765f21c486eb30b2c722c91452ed60f6c23d09067177b07b9cc68ff59c4716a1b8573b4cc6e7a2db6e11fcdf68471140ee54def423d8ac76d6606ecf5d7d5fc32ca88a3ce735a858c27ace4690fc8961078ddce0c9f9a6b0bb1646a2f209df1f609b3a78e1621750c63b8ef379d741614e9a1c6901e0b36a102f3f368ae7ab067401c3e3683984c1890d055feac66caa88c3733c9fc81374e02abddd6954d1af8b1d58b6e4200d33c4982a0851a1a86134704318ca299bdfbb1b8a90182ee8126eb58dfb2aa868ae36bce2933ec103ac6a2fab2d7e66de428362536dd1a73998777a19d87d7cc2203c3ced4e85f68fec4932ec34b3f90d452dd7c84f19becd64f96ca101d96afc3fe407fb8bf713e15f69969098861567ebeb30fceac635ec3f68cc1f7f365dd00c1a5a361dcf27ee034354b12e25144bcddd84fbc9d62eda21e5bdcb7ae2416063f7069837bccd0ff2eb9b590086d1de7ea48b826da1a7be596cd988e647741b951eadd4c5e4ea00599cbb93f1d4c25e1014f6cf7f4e23a8a2f26aab3d948f8d44aa31b3df569647b071e464f58e670dc726a35a1253589f9ac28b3a1ba38e9c66e394187191d6fd6aec3a368e66229449757e3807f522d36589143b83aa451dd732ae115ce7885ac14e1a0d4571dddac29153a31668196cada45b6c7612b778f5f1f9a13de832fbfafe10d193146ed970262aa41543c77fa264038dcb4cdce4351f322dd896d5b5837138726d30e175c1f2246d91199661af83d466376f0da634557dae8a78b7b3d8119af69c937ca4d904e2ed35139bf76756400c2e8d0aca128b350ae8f0e59a26a186964d0a28c27962131b59e9b47676e8af662a850c1de71aad853044a5a20ff74cc45f4b762e8004f59541702f32aaa1cd5b42ca9f5deedaf6e4d23da6ec0529c022f589565b31a720b12c8db3944252d0df8b2b89d1874000a92e5ab00ca03ec07d4d965e38473a68a38c5ffdea9c9b3916d19c07f13bb763ea8b7b6b7879018bd007fb1662545d55dc4b5f74bece9ee81deb10467a7a69a41821d2476cc51b492b09d256f1102d118c3aac735e074c1b1b273b172cd3c6b075f0d19f4498904efe2417698b17bee2803feed497f7ef564c9f4c86c2f42d9458f70ffd74255f2fa1009e8e4c94f4d81d5b49ee89726d0d58784ebae89a3187d3d5608c6f615a7343303a5efa7596f87715dae6b2ef147468c952a7db4b3f284cbb1dac6a8db78e71e714cca425b1a92e1c151783c91531e202786c35e7c4a1010af4a745eb4e2b413c85c81e6ab1ca35791443cdefd571978d3cd8d6a606df1c0181cf33ae801b95314f58c19fc55dd8592f2dfc964d219fc81b2234acbd76fafb2cfd38fe23d64a78c444f7c9035a0c834cb7012527f88648fbe8a86619375a4125ec49918f6d59d7d179bfad6bb2ac1bb88c342c60b983d9d9ae25ef9825bc24a4e3e74d6929b8e7699a2a4eefbb072e283321fb164797e1891a24256887606298776048ad5403d3736dc3d86ac33f2b2d3e65034c051bcd186d48cab48cb6190704fdbf193fb948be79bbc38fe9f24771a7a6fb0bc76e1ea9da568b24302dd674863d5ebecc11a416cd91131d0e47f7edaf46b8e4546e7fffddcd17166d52a0249a2f0b20ab43fe25cbed6893d367845a581491e5ac181389c0fdf7b81fbf53cae8a0118328e9118edf001b72dc6f453a156902eb1b08fd4b288c06ff8732aaab4f43189fbba56df4015e1d0dc3673933234bb4cd27716ba5f267960d7651ece4be099de7365d5bdf4a9ee1eea24aa99e4f1712dd08d83bf2c1b55944224fe4f0c325ac41e03a41aa33f1e2660aeb80ba60d0d531fff443206fda2f3a0b0aeb2ecf775b6ad7ff2fd0d5ffa429b6582c599a23ab9145ad52b500fabefc65790cecb8b565df6f4e392d72903b242ebf6672f3843fcbd93d882f0ceb6ebcd1ef87a6356a091a63806fd7bf275bb483594bb76d7b8705f0355f60b8c284224cc5697937e183243a53decbe9782b0a48fddf7b375b3accb027f60dac51e6913e22598e323bef545ae26449c7a6e36b6755233f809f700dd3838c2391c751eafe886379167fd9522099b8447e557b2b38756a488e3741fbc51675e8e286bac8803e09405914298d2e6a6dbc499c3f21a5afd30ea3b84e54b373c110d98dd65c41a1efe8236d5a8388d1c3297fc0fc91a3d27f4d7dfc68104ed064a57029df114b4ab4f4800c2740d326efaf7b18e22435fdb92e4d1c01beb9972ae72f13e42303bf6005cfa8886c7be0cc5d249966d9c8d2182f594a9c98249ffd248d43e037d48c1518df8e6fa1b223a762f1312a22e852f03b6d50e6b0932c292331640f1c11fbee4c9320af1efc6eaa43fc91026af4dd522922a31242f99f3a35e13cfec588c514a7d584de90a70e7a23592596b062a55e6e668c596695d211548e7ba79577d61574cdd94b5f172249417a7b49698519cd1fe9cc9c4bbdfa39e0b8ab20ab08f6d55239719f08b9c32ca7ceb2160681188c780d3d428ec3b07c0ff8cf4035f3825d4db555fe4a66c613f1c7735f9142f7d4a253459ea9ba81591b01b0ae1d4758fc02055cb4b0ee794babe63f4bc3c5354d7e4907a7f0849281a51022f126bffbf9762455b2658524db7e825310a9ded9e3f71546bc51c2a403834c525dc299487f3cbbcff1e42d565d2ba5cd952e7c86db45d2fd2a58741495027d9d7a9ecb7197e2a2dde761c182065dc8fe0087f1da1461bc6f3227fb323f17a27e4a04bb9ecde4753fd26b6942c6e906324e46d64aed94d72bc1cf81591149338c01093bea7031ef3524e2c229adec4e6688baf9833f41b7d95e80d4066f45c899a1350652b913696e64c468c4f469a17401feacc3140797f88cc8bb322eeb18bf8116538f6a9901392790cab37eadc784a8b84adc1c330e9da46f87fd56ec3e8db336dd18f30828a58795d1fa15a70a35f07cfb7f3d823717e78b8b9180e2cc1d64b815146477081d341bbaab9c0fb5cafcaa09a351d6dd7c025dade0e879382ca933f06d8315e323f88e2009bcc4d7674b01bebd9574124ebc6945a2eee44dfc307dfa727e4ccd6646b08aba6a40d26ffa907ced1ca72514912ba5c75fa9c67b3623460c730d38c97433e1fe26286caa2c6a81e99f6833013b209f4fe07cb2991ce754cc6ed88cc5ace347ab7d5e2018bf5c123e67b1021d8fe0dd67e2498a7e8efff6902096bab3f469f85c43869b528ae054f935038f49116e6ca959e8ff0db3d6997f5ba80fefeb33c1ff9e48a895544b91f7e50e0afdea37075ab2e3f654f0f52470ace330d7cff06e67bd3f1af83a1fcaacf551f42bcc4eb7d82b8cc29b7fada131cf63d1bab8a5d0f061ce70a3a8132554b5d23460d9c2fa367dba2ecceafcb463bd44d0081f46a2a37b1813b48247ec7b528324b2008892c47e5d79e1081bb4d406f589b034604587b50673162ec9545ae95200cebb0c24bfaefb946d383e0a1174cec80bc5682c893fd15c09920c19a646db24cf0693b38c54c123c63770ac361d674717686ed399988d872c8c1f79813ea978ea224531b4f7dbfab3a55fb8781466e4b269a933d33166348c66b78f9ee1441d9c2af8d1cef87c69f6120e6bf038298d42a0da0136859b16b28fd506070fc8c3119cf68beb62eeb40a81148a91166996b5e5de110e19926c8d19e7e8121418c328cef11b4579e3a8e45191ba9fc134f059b7bcde86616d3bcc14005f93f75e8aebd85428c0ca09c4ec443e17ccb3034f145149c672fe523596cce2c738474f9f1e2108de4fa85a94f5078137416121cbb7570be6a0d4a42b987e55dddaa1790d887d07c80d69295ec2bd3f0e80cd1501735615197eabde274afafbd04215df4fe290795bf1913d2ff694c9613dfd18bac8222b85a496ce6562e8a427214abc0a117a91b0792d136deaa7024b97efedafc3226aea5ffc45b08c4296a5edcd18ee694382f9ff1b2dbfb4bcd9cda8d61dc957b0801d386d3452137a3dbd7cef4e936af1d2291650834b598f9ad0b984f501782c80c387fb631872dceef904b26c25e9b5c6c35ecd42ca5e4da6a627ae51527435ffea0a8c1e28379a902b790d3c815377386b05130d04585569904857dfcfdc4b1e878fcd09760618839060246c704a86e5ac1bf926e611ee85f21c496faad3281aaa9148bfe61ceb01faae4bf79e372260d66555396d4434464b267820641107e6aae49aa42717928831ddc97e1b93ff2bfbffb08b465acf5d330fab62ceb9acbf5b95a5ff10bcd3b46bf48d0eb02f9cab333f6507b4b3f581b335fb4ba34eb8ef545252b34b43c391d3e4c9322dab5a2d40bfd5dec52413cb1e6f90939dd625df3984639dd1566d90e3b2bbf4b49d95c991b9518df6bfc67dba92b5926330488d79e512665fcc61587488c91b951811fadc5110ce0cc20e33d65ed8fabc7d6279726174d290b8d21c0b5f4c621567f0ecc1fb19a2e3ab7ad7c15be92ec2c07adc880abd7b3e03775cbf49d683c8d0b5be288d4ff5d3850800727beb6dc9bc0d99684c87ff582033c0f03141c93e3c59aa4b52a5dad9d4edbc498d408937647c2f4c60ad499b26f17079a15944fddfc4442f6d864808ceea7da630fe15b290e82280086d5fae258fce5519ba7a096090fdf1b2da9fdd3eecef8bd41808898b8a5d2fbfb79f703c3412931375e06ec13930e18fe0b6df848f09e52acb08522751a870143ebcf35965f63fad5895f59d5dfa5d747cd2b22867b567ed09ba789687a950cfbf78ce2f96ecbe63cff0d5e74178a1f0db6ac15db7a30ee6a99231e050f8d6a8aa9e2151cf00fd0ce5efaa4f355d3d08b475e0c6f6c9bee28d0d9a5e770f5d2d095c5353ba79dd112be2a56b4106c1a5d22886320e40951b6ee2e52583de055d7652b44621a55f8dc0445211f562a2521b0d2e1650463ca8e3387a7c25a7b4e77c08bc58b1453c476d8555ebdaf7b2e435dc0db0336e57f8b280952cc3261c01f33ab8d89217be4b05c08eb382d4bd718c6d6433326d1430ebdb54b4b5d7ee225d3d1ab919d038a41336b37939b80667bdf50162793738c57bc9866b918fd496ee323ad76be22cc91a131ebeef0d913bf621287299f6264fc6f7b81ed358c98955e6e39503ae91f430c280c049762bfe9949e1211d8828c38b56a35cdcf9ad60a75984d65060cd85e35268dbb406de0d0811b2f10e0ee1a21d50f445397b95ec5c2d9db6e231dc166abfe4b54253d40364bddf9a83e5fb050d794e1108027017eab47eec48863cee14d32a360dcd7ddc034ef0a06d615d4fcc8ac9b4ba4cbc5369c133b809414fcae624523ba6e738a09cabd161c2488f4ed497362c40a8467b32d9037dcc2463cb10b33041957b73e668e0662977d4330fc6ab7e48ef906b552214296e0bee6a8aba9ea7cdfc46625a5dca4da7ed38c9453dbcec7336905db26e8926d1cd27fc7ce21fe8d9fc4a51623d02dbc6032ca785bd953ae58d5fbca32b946296041f101004b103d995c2e75a27a6b7fd6607437679166c392d45a7e6b002b980cf305d682ec9114f11572fba91c8d275114fc4c18eb82b98c8dd208d008584c6e6644afc36f379218be89c7cbbf166b1513123ae652429a38c5741f2f553f70c5b1c6982ef0d3a5666707a4332518584e1e32e4b0431eaa1803e2f2ad6b867d2c44b9850ed08aa2385aece3b86736ff25bf2463826cc6f6a13babcc7e2c8609a8505b7468ffaa7773386199349ba5f33500d3d3b56f78d111628d308afb1f24383571a947602ebbf7708792da5dd3e7545be40f4daee8c425749189cd53eb05ee92aca93718581c560ee19bbcefb2da729c6cdbfeba1c09d232daacc929dea73ae576899de587cad2bfef0b130bbab91e8207517feb86ce25dcbaf7f976ee3fb7eb3bf4f59b0518895511820a05d8b9a49767eabead134a3350a0df34eee38aff2bc0c1afc2ed3346831bc2100dda083c1eb02b24c13535675cd93681f4169b6c820efbd01b1d45578cb920432c0d3abb8d1e5eb03c40c6f716d4a916517f309a392a63e1a9e3782f64a00abe85cafd820c45c66749a1d19de7f60711a5dd3ddd76da8b2518ee36f8ad1c495c28e5af42e0711b61a92f902f54ca3718313d8b647896d4cb762666bf1a6b8d99b140acae84be4adf8d66324efeb2bb812dd6cf10d87fc38193552273d7728dd24c3a5cb535fc260ca48be6377f8bb28f91638d5cbce3041cff75b8f553a5eb4580e2037ede0b19f5eb6f9537b8d880824261059107ead7ea2b265a821aec5be84c9ab450d9f9ec3fae76cc470646d4f2b4b976a95ad6027279c4eff1ea3ce5444311f345279e86072d1214af1b729ccf3225ad328abc6cbf1d69e4e3c3d438a79315266f466c9c26cd6705f4e2da71a94b0d990603319ee50799b008eac4091e664552ccad965ed2993509667832ebe4f211cecf6027d5ecd5a3b0a709f9f0d0516d581afb40440be4690d3ab3713e0e9f5879409e4b6bf4eac5506e4743a415eb820fa3eeb8e0e57f232fb2c6dc852141206bdd8278158ff1fce4fa291c1c9ba4fd2ccefc891f17cfe0b49f7b6aa471c8af3e82e334cfa8135576f5d66fd7fc7b1b6949e237e6ca8e6a556dc770e8f5b38a4be894094235e674d0879621521d9e1cff76ee6474f1b964bce3a1baa8f29e5cfac5c80f8c8aa2c8db8a3ce5448b3284282b1cde922aa813a8e16d71ee5d81844cdb31ec0cd10512f0e743668e82816436d17af3e3477c1d3938463104ea4f885e0854782856a5e906659918fc03e65e9d3b37ec0bfba7b6a42434fb128adbfb3e513cbc2a0c147c8eb07319640250402a07bead9da7b571173e8494c18df92de00356ece6ea43dd8cabe86f52cc05d709b121788effacec95dcdcb0bc7df7e269d54a1975d962d1054175a9fc789e7a67f1d8bf431bc434ce3543e66c26e83ca829fa2a6d0bc1d101dc65083e47cc4bbd65c5f6e72fb7189f9ac238d634ed6cc7642bba265ec33c9d3f08b3d2696c6c6eb061f888b56a3f717642fb58209d796ddc0c8df173b4f1343ca24e9e55eec8144b5662542d94a8ddc130164ca40e8f52365f668832c805849921cba65bb99f6b9d58af09c67e5e355bc0567f8138527e61160b43ffbe48178349a2ec21768522c6a723e182501fbe2f68d6650321a34ca967e695a8f0c8dfea9c15920edc28b8b4c0e5086260a0db1f84676394a3d0184c91cddfd28759b30a64290c366766c0b48f41d35cdd22aa918fe2e52580b07d36a4eeb2322b55fc17308bb16efd6f8c4bd5d67d765e03894cb03b48afeb17735ae60817fd78c0be8975066b57428cb71fd68ccda562b462f5df87f32f2cc211ed1723f6ccdede9262126e91afb34f15e94e863ce4d379ba7a451b9f813a1b1e4578c71cd8cc975ef7713f394dd75c5fe5d53218883f9036115c9330f63d0e884aaf4458e1aca56a639cc12d1b9a0e73f47947483577b7a59d1db038a5d14fa24e03ff6d307fe4c898a5fd5c90097aec4801bf5d9cc10def32bc66f9e30bd8bea13b34395484869e2ad830218ea1ad1150ca73ad1271330f12d2edd0d0fb27dc220da95901c917e0391df236ae1e94018ed62ae382f38755e737b47446f90d6bd58305a6ae75b3d5e45094e04b1ad9225b3b94ae7148c16208264341b9fa11d5664070d3a6e9d47fbb5474015133152dcc75feba2ffd8c2aadc6250c3a67981b4fd8fef2f8dc04ef7efacc6d269fecd418de7a15b23d6cc56d4ef6030f24f4da5f67f9ac871f646cfaadb66ab4e97f0e63005f06d0f1eccc045da80e856d07176b2320946ef53e3adb4b585051085c366f7a5131bf18e3e45b1b80840ef9168e210c53b0a2763e8c0eb214a29eddb869adb733abfcecde98dee3e1296e62da5f0399e4e04543938225d66d92ef7740452ab471f959ab5181864343110ee2bdcde48105aaa4fe00e6f0f87417964f2fd2c975cbddb2aaa75b85d84acee1691a521101b08e3fdec314ed62da6657c77c189a0552ba98b355aa44f80f9ab255402b35e89feadadbfe62dd251b6539a3446fdcdc718f2eee5d8248a4f5cc13e7adfcae9a6b2a88c1399d60322934ee96e1f36b5dc4b0cfb7a4fff41680caee3a33db8998fb491305d820bafebcaed71590ba823fb64db1e2f57d4ccb474eaf3d26f9d8f804a2b246842aec033de0cedf80ae92a5034ec4fc325f86c1d4e1f73c5768b898dd0dd0f30f981866badbdcf778e19c974e9924a7c1913abc7615be8f09755d8acb01c564ddde92ae38ef4bfcdbaae262588da7e3b17bea118d3ae45a20e8adb45279f8a781910ba03ce0fd5213ebf1cfa217bea342dc6a7d077e4e9bcc03fd55053dc571b4e3e6c915d15deffdd61cc071b02cb90edbfc341dc7bedb3f0363852431df89cdcb47446cc58c74d41f5a7d01a5fff4d45c09fb512402f6b0eafdf818dd43c554022d42e70950bb272a552674a6f2eaa6f066046c07141a390dda3976c491786c7b14b378e65a088b8bd67d01c47efdfbce8278cd5da9849a73a586e8a83bddf6ae659acaf631e4f433de3d0af5ff0462b3240c6dabd9e4e7f2ce6b309466d910c87ea73c152fae52bb0fadea14649f6625e0e919714c8580258c9ad8a8f85bafcac485dbbbfb0f96f05d8567b4a6f7e2b53d4738b82acf628805515b9d96a970a31db274c631988298cbdd764f7618c745290ca148034f172b88c0e0c91c992f9e98ad201da2fdee2868112a1ade9e13c04a875ce2bdd4f0e8f9c5dce800d302809fd47183c1fbb44c5b4c9cf300092cc0730dfc42182956986638635a265fdec95499f94ce02ca99eda6429a19a76fa6779cea47190d3a940cbc5c549b9af9464a10488d7681ef17d93937aa7924a076f413af04b5d20b5347f2519180c28f90384a93af0518320cdf277777a95a4e8a64da31dd8aeb2cfe8b45d776d6ae637be869bc3c63e7f9eac5869fa0efe4d24d066fb2e77e4f31cd6dc8883c05d0517de91406a3ff4627b0d75538347e03095fa0e9ba754e3a161a71b47a2b364a07d213ba2e6f84c5a360a326848add3af03cd8155165fbbaa0f32f18e9c41def96e4f9cecae2ec76c925d985f0ff98391ef672da0f358eb93805971c63c18093e89f4b8a2270b244fd3651be8161f1cf737fe77d472a711e547e88314d0f57d4bff90ffaf1be2977aca734ae0744322e508e92f62ab9281289e354142a1d1eed95cdd1f729f56536e3979c38843a825ba0805b3c72ad16c5aa883a7d6d924706782fc9b01df4e1e79bea9fe2544fb80c586876523acc1a77475baf8c43a1d4d980f98c6ade1f7a917962861cf4783db953007a9b9d586b8a271f7ac7870fb748b8dedcf481e0d158446132afea4048000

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

private lemma prime_of_check {q : ℕ} (hl : 2 ≤ q) (hu : q ≤ 60000^2)
    (hg : q.Coprime wheel) (ht : wide 60 1 = true) : q.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hl, ?_⟩
  intro d h₁ h₂ hd
  have t : Nat.sqrt q < 60001 := Nat.sqrt_lt.mpr (by omega)
  have hw : d ∣ wheel := wide_sound ht (by omega) (by omega)
  have := Nat.le_of_dvd (by decide : 0 < 1) (show d ∣ 1 by rw [← hg.gcd_eq_one]; exact Nat.dvd_gcd hd hw)
  omega


set_option maxHeartbeats 9000000 in
set_option maxRecDepth 5000 in
private lemma wheel_ok : wide 60 1 = true := by decide +kernel


private def primeTest (q : ℕ) :=
  if q ≤ 250 then decide q.Prime
  else if q ≤ 60000 then Nat.beq (q.gcd (Nat.factorial 250)) 1
  else decide (2 ≤ q ∧ q ≤ 60000^2 ∧ q.gcd wheel = 1)

private lemma tested {q : ℕ} (h : primeTest q = true) : IsPrimePow q := by
  unfold primeTest at h
  split at h
  · exact (of_decide_eq_true h).isPrimePow
  split at h
  next hq =>
    suffices hp : q.Prime from hp.isPrimePow
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega,?_⟩
    intro d hd hl he
    have hs : Nat.sqrt q < 251 := Nat.sqrt_lt.mpr (by omega)
    have hg : Nat.gcd q (Nat.factorial 250) = 1 := Nat.eq_of_beq_eq_true h
    have hw := Nat.dvd_gcd he (Nat.dvd_factorial (by omega : 0 < d) (by omega : d ≤ 250))
    rw [hg] at hw
    have := Nat.eq_one_of_dvd_one hw
    omega
  simp only [decide_eq_true_eq] at h
  exact (prime_of_check h.1 h.2.1 (Nat.coprime_iff_gcd_eq_one.mpr h.2.2) wheel_ok).isPrimePow

private def exceptionTest (x d q c : ℕ) :=
  let p := c%10000
  let z := c/10000%10000
  let t := c/10000/10000
  primeTest p && primeTest z &&
    decide (q ≤ 2*p+d ∧ 2*p ≤ x+d ∧ q ≤ t*z+d ∧ t*z ≤ x+d ∧
      (t/2)*z+q ≤ p+x ∧ p+q ≤ (t/2+1)*z+x)

private lemma forced {n m k p t : ℕ} (hh : MatchAll n m k) (hp : IsPrimePow p)
    (h1 : m < t*p) (h2 : t*p ≤ m+k) : ∃ u, n < u*p ∧ u*p ≤ n+k := by
  have he := (hh p hp).mpr (lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hp.pos).mpr h1)
    ((Nat.le_div_iff_mul_le hp.pos).mpr h2))
  exact ⟨_,(Nat.div_lt_iff_lt_mul hp.pos).mp he,Nat.div_mul_le_self _ _⟩

private lemma exceptional {n m k x d q c : ℕ} (hh : MatchAll n m k)
    (hm : n+k ≤ m) (hx : x ≤ m) (hk : d ≤ k) (hq : m+k < q)
    (ht : exceptionTest x d q c = true) : False := by
  simp only [exceptionTest,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hp,hz⟩,h1,h2,h3,h4,h5,h6⟩ := ht
  obtain ⟨u,hu,hv⟩ := forced (t:=2) hh (tested hp) (by omega) (by omega)
  have he : u = 1 := by
    by_cases e : u = 0
    · subst u; simp at hu
    by_contra! e'
    have := Nat.mul_le_mul_right (c%10000) (show 2 ≤ u by omega)
    omega
  rw [he,one_mul] at hu hv
  obtain ⟨v,hl,hr⟩ := forced (t:=c/10000/10000) hh (tested hz) (by omega) (by omega)
  rcases lt_or_ge (c/10000/10000/2) v with h | h
  · have := Nat.mul_le_mul_right (c/10000%10000) (show c/10000/10000/2+1 ≤ v by omega)
    omega
  · have := Nat.mul_le_mul_right (c/10000%10000) h
    omega

private def ladderTest (y : ℕ) : ℕ → List ℕ → Bool
  | x, [] => decide (y ≤ x)
  | x, a::as =>
    let q := a%2^32
    let d := max 29 (x/324+1)
    primeTest q && (decide (q ≤ x+d) || exceptionTest x d q (a/2^32)) && ladderTest y q as

private def Step (x y : ℕ) : Prop :=
  ∀ n m k : ℕ, x ≤ m → m < y → 29 ≤ k → m < 324*k → n+k ≤ m → MatchAll n m k → False

private lemma soundStep (x y : ℕ) (as : List ℕ) (ht : ladderTest y x as = true) : Step x y := by
  intro n m k hx hy hk hl hm hh
  induction as generalizing x with
  | nil => simp only [ladderTest, decide_eq_true_eq] at ht; omega
  | cons a as ih =>
    rw [ladderTest] at ht
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
    by_cases h : a%2^32 ≤ m
    · exact ih _ ht.2 h
    by_cases h' : a%2^32 ≤ m+k
    · exact no_after hh hm ⟨_,tested ht.1.1,by omega,h'⟩
    exact exceptional hh hm hx (by omega) (by omega) (ht.1.2.resolve_left (by omega))

private lemma stepJoin {x y z : ℕ} (l : Step x y) (r : Step y z) : Step x z := by
  intro n m k hx hz
  rcases lt_or_ge m y with h|h
  · exact l n m k hx h
  exact r n m k h hz
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad0 : Step 29 2843 :=
  soundStep 29 2843 [
    53,79,107,131,157,181,199,227,
    251,277,293,317,337,359,383,409,
    433,461,487,509,523,547,571,599,
    619,647,673,701,727,751,773,797,
    823,839,863,887,911,937,953,977,
    997,1021,1049,1069,1097,1123,1151,1171,
    1193,1217,1237,1259,1283,1307,1327,1307777499651900753,
    1381,1409,1433,1459,1487,1511,1531,1559,
    1583,1609,1637,1663,1669,1697,1723,1747,
    1759,1787,1811,1831,1847,1873,1901,1913,
    1933,1951,1979,2003,2029,2053,2081,2099,
    2113,2141,2161,2179,2207,2221,2243,2269,
    2297,2311,2339,2357,2383,2411,2437,2459,
    2477,2503,2531,2557,2579,2593,2621,2647,
    2671,2699,2719,2741,2767,2791,2819,2843] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad1 : Step 2843 5591 :=
  soundStep 2843 5591 [
    2861,2887,2909,2927,2953,2971,2999,3023,
    3049,3067,3089,3109,3137,3163,3191,3217,
    3229,3257,3271,3299,3323,3347,3373,3391,
    3413,3433,3461,3469,3491,3517,3541,3559,
    3583,3607,3631,3659,3677,3701,3727,3739,
    3767,3793,3821,3847,3863,3889,3917,3943,
    3967,3989,4013,4027,4051,4079,4099,4127,
    4153,4177,4201,4229,4253,4273,4297,1350304049613770983,
    4349,4373,4397,4423,4451,4463,4483,4507,
    4523,4549,4567,4591,4603,4621,4649,4673,
    4691,4703,4729,4751,4759,4787,4813,4831,
    1358036116028003069,4889,4909,4937,4957,4973,4999,5023,
    5051,5077,5101,5119,5147,5171,5197,5209,
    5237,5261,5281,5309,5333,5351,1365338702892504325,5407,
    5431,5449,5477,5503,5531,5557,5581,5591] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad2 : Step 5591 8353 :=
  soundStep 5591 8353 [
    1368946965047416311,5651,5669,5693,5717,5743,5749,2197017020493469331,
    5807,5827,5851,5879,5903,5927,5953,5981,
    6007,6029,6053,6079,6101,6121,6143,6163,
    6173,6199,6221,6247,6271,6299,6323,6343,
    6367,6389,6397,6421,6449,6473,6491,2203461069165304185,
    6547,6571,6599,6619,6637,6661,6689,6709,
    6737,6763,6791,6803,6829,6857,6883,6911,
    6917,1387761782252116771,6971,6997,7019,7043,7069,7079,
    7103,7129,7151,7177,7193,7219,7247,7253,
    1392572867178142835,7309,7333,7351,7369,7393,7417,7433,
    7459,7487,7507,7529,7549,7577,7603,7621,
    7649,7673,7699,7727,7753,7759,1399875393913101933,7817,
    7841,7867,7883,7907,7933,7951,7963,1402882300517031737,
    8017,8039,8059,8087,8111,8123,8147,8171,
    8191,8219,8243,8269,8297,8317,8329,8353] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad3 : Step 8353 11383 :=
  soundStep 8353 11383 [
    8377,8389,1408896165264498915,8447,8467,2220473365905285429,8527,8543,
    8563,8581,8609,8629,8647,8669,8693,8719,
    8747,8761,8783,8807,8831,8849,8867,8893,
    1416112809833407195,8951,8971,8999,9013,9041,9067,9091,
    9109,9137,9161,9187,9209,9227,9241,9257,
    9283,9311,9337,9349,9377,9403,9433,9463,
    9491,9521,9551,1425563163813750131,9613,9643,9661,9689,
    9719,9749,9769,9791,9817,9839,9859,9887,
    9907,9931,9949,9973,1431577019971282711,10037,10067,10099,
    10111,10141,10169,10193,10223,10253,10273,10303,
    10333,10357,10369,10399,10429,10459,10487,10513,
    10531,10559,10589,10613,10639,10667,10691,10723,
    10753,10781,10799,10831,10861,10891,10909,10939,
    10973,11003,11027,11059,11093,11119,11149,11177,
    11197,11213,11243,11273,11299,11329,11353,11383] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad4 : Step 11383 15731 :=
  soundStep 11383 15731 [
    11411,11447,11483,11519,11551,11587,11621,11657,
    11689,11719,11743,11779,11813,11839,11867,11903,
    11939,11971,12007,12043,12073,12109,12143,12163,
    12197,12227,12263,12301,12329,12347,12379,12413,
    12451,12487,12517,12553,12589,12619,12653,12689,
    12721,12757,12791,12829,12853,12893,12923,12959,
    12983,13009,13049,13063,13103,13127,13163,13187,
    13219,13259,13297,13339,13381,13421,13463,13499,
    13537,13577,13619,13649,13691,13729,13763,13799,
    13841,13883,13921,13963,13999,14033,14071,14107,
    14149,14177,14221,14251,14293,14327,14369,14411,
    14449,14489,14533,14563,14593,14639,14683,14723,
    14767,14813,14851,14897,14939,14983,15017,15061,
    15107,15149,15193,15233,15277,15319,15361,15401,
    15443,15473,15511,15559,15607,15649,15683,15731] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad5 : Step 15731 21841 :=
  soundStep 15731 21841 [
    15773,15817,15859,15907,15937,15973,16007,16057,
    16103,16141,16189,16231,16273,16319,16369,16417,
    16453,16493,16529,16573,16619,16661,16703,16747,
    16787,16831,16883,16931,16981,17033,17077,17123,
    17167,17209,17257,17299,17351,17401,17449,17497,
    17551,17599,17627,17681,17729,17783,17837,17891,
    17939,17989,18043,18097,18149,18199,18253,18307,
    18353,18401,18457,18503,18553,18593,18637,18691,
    18749,18803,18859,18917,18973,19031,19087,19141,
    19183,19237,19289,19333,19391,19447,19507,19559,
    19609,19661,19717,19777,19819,19867,19927,19979,
    20029,20089,20149,20201,20261,20323,20369,20431,
    20483,20543,20599,20663,20719,20773,20809,20873,
    20929,20983,21031,21089,21149,21211,21277,21341,
    21407,21467,21529,21589,21649,21713,21773,21841] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad6 : Step 21841 30677 :=
  soundStep 21841 30677 [
    21893,21961,22027,22093,22159,22193,22259,22307,
    22369,22433,22501,22571,22639,22709,22777,22817,
    22877,22943,23011,23081,23143,23209,23279,23339,
    23399,23459,23531,23603,23671,23743,23813,23887,
    23957,24029,24103,24169,24239,24281,24337,24413,
    24481,24551,24623,24697,24767,24841,24917,24989,
    25057,25127,25189,25261,25339,25411,25471,25541,
    25609,25679,25759,25819,25889,25969,26041,26119,
    26189,26267,26347,26423,26501,26573,26647,26729,
    26801,26881,26959,27043,27127,27211,27283,27367,
    27449,27529,27611,27697,27779,27851,27919,28001,
    28087,28163,28229,28309,28393,28477,28559,28643,
    28729,28817,28901,28979,29063,29153,29243,29333,
    29423,29501,29587,29671,29761,29851,29927,30013,
    30103,30187,30271,30347,30431,30517,30593,30677] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad7 : Step 30677 43223 :=
  soundStep 30677 43223 [
    30763,30853,30949,31039,31123,31219,31307,31397,
    31489,31583,31667,31751,31849,31907,32003,32099,
    32191,32261,32359,32443,32537,32633,32719,32803,
    32887,32987,33083,33181,33247,33349,33427,33529,
    33629,33721,33811,33911,33997,34061,34159,34261,
    34367,34471,34549,34651,34757,34849,34949,35053,
    35159,35267,35363,35461,35569,35677,35771,35879,
    35983,36083,36191,36299,36389,36497,36607,36713,
    36821,36931,37039,37139,37253,37363,37463,37579,
    37693,37799,37907,38011,38119,38237,38351,38461,
    38569,38677,38791,38903,39023,39139,39251,39373,
    39461,39581,39703,39821,39937,40039,40163,40283,
    40387,40507,40627,40751,40867,40993,41117,41243,
    41357,41479,41603,41729,41851,41981,42101,42227,
    42349,42473,42589,42719,42841,42967,43093,43223] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad8 : Step 43223 61417 :=
  soundStep 43223 61417 [
    43331,43457,43591,43721,43853,43987,44123,44257,
    44389,44519,44657,44789,44927,45061,45197,45337,
    45439,45569,45707,45841,45979,46103,46237,46351,
    46489,46633,46771,46901,47041,47161,47303,47441,
    47581,47717,47857,47981,48121,48259,48407,48541,
    48679,48823,48973,49123,49261,49411,49559,49711,
    49853,49999,50153,50291,50441,50593,50741,50893,
    51047,51203,51361,51517,51673,51829,51977,52127,
    52267,52391,52553,52711,52861,53017,53173,53327,
    53479,53639,53791,53951,54101,54251,54419,54583,
    54751,54919,55079,55249,55411,55579,55733,55903,
    56053,56209,56383,56543,56713,56873,57047,57223,
    57397,57571,57737,57901,58073,58243,58417,58579,
    58757,58937,59119,59281,59453,59629,59809,59981,
    60167,60353,60539,60719,60901,61057,61231,61417] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad9 : Step 61417 87649 :=
  soundStep 61417 87649 [
    61603,61781,61967,62143,62327,62507,62687,62873,
    63067,63247,63443,63629,63823,64019,64217,64403,
    64601,64793,64969,65167,65357,65557,65731,65929,
    66109,66301,66499,66701,66889,67079,67273,67481,
    67679,67883,68087,68281,68491,68699,68909,69119,
    69317,69499,69709,69911,70123,70327,70537,70753,
    70969,71171,71389,71597,71809,72031,72253,72469,
    72689,72911,73133,73351,73571,73783,73999,74219,
    74449,74653,74873,75083,75307,75539,75773,76003,
    76231,76463,76697,76919,77153,77383,77621,77849,
    78079,78317,78553,78791,79031,79273,79493,79699,
    79943,80177,80407,80651,80897,81131,81373,81619,
    81869,82073,82307,82561,82813,83063,83311,83563,
    83813,84067,84319,84559,84811,85061,85313,85577,
    85837,86083,86341,86599,86861,87121,87383,87649] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad10 : Step 87649 125617 :=
  soundStep 87649 125617 [
    87917,88177,88427,88681,88951,89213,89477,89753,
    90031,90289,90547,90823,91099,91381,91639,91921,
    92203,92479,92761,93047,93329,93607,93893,94169,
    94447,94727,95009,95287,95581,95873,96167,96461,
    96757,97039,97327,97613,97883,98179,98479,98779,
    99083,99377,99679,99971,100279,100559,100853,101161,
    101467,101771,102079,102367,102679,102983,103291,103591,
    103903,104207,104527,104849,105173,105491,105817,106129,
    106453,106781,107101,107377,107699,108023,108347,108677,
    109013,109331,109663,109987,110323,110651,110989,111323,
    111667,111997,112339,112663,113011,113359,113683,114031,
    114377,114713,115067,115421,115777,116131,116483,116833,
    117193,117541,117899,118259,118621,118973,119321,119689,
    120049,120413,120779,121151,121523,121889,122263,122611,
    122971,123341,123719,124097,124477,124853,125231,125617] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad11 : Step 125617 180263 :=
  soundStep 125617 180263 [
    126001,126359,126743,127133,127507,127877,128257,128629,
    129023,129419,129803,130201,130589,130987,131381,131783,
    132173,132547,132953,133351,133733,134129,134513,134923,
    135329,135743,136139,136559,136979,137399,137803,138209,
    138629,139033,139459,139883,140297,140731,141161,141587,
    142019,142453,142873,143291,143729,144173,144611,145043,
    145487,145933,146383,146833,147283,147727,148171,148627,
    149077,149533,149993,150439,150901,151357,151817,152267,
    152729,153191,153649,154111,154579,155047,155521,155921,
    156371,156841,157321,157799,158269,158749,159233,159721,
    160207,160697,161167,161659,162143,162641,163129,163633,
    164117,164623,165103,165611,166099,166609,167119,167633,
    168151,168643,169159,169681,170197,170711,171233,171761,
    172283,172807,173309,173839,174367,174901,175433,175963,
    176507,177043,177589,178127,178643,179173,179719,180263] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad12 : Step 180263 259643 :=
  soundStep 180263 259643 [
    180811,181361,181919,182473,183037,183593,184157,184721,
    185291,185849,186419,186959,187531,188107,188687,189257,
    189823,190409,190997,191579,192161,192749,193337,193891,
    194483,195077,195677,196279,196879,197479,198083,198689,
    199289,199889,200483,201101,201709,202327,202949,203569,
    204173,204803,205433,206051,206651,207287,207923,208553,
    209189,209821,210467,211097,211747,212383,213029,213659,
    214309,214967,215617,216263,216919,217579,218249,218923,
    219599,220243,220919,221587,222269,222953,223637,224327,
    224993,225683,226379,227053,227743,228443,229139,229847,
    230551,231241,231947,232663,233371,234089,234811,235523,
    236231,236947,237673,238397,239119,239857,240589,241327,
    242069,242813,243553,244303,245039,245789,246539,247279,
    248041,248797,249563,250307,251071,251843,252617,253387,
    254161,254941,255713,256499,257287,258067,258847,259643] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad13 : Step 259643 374359 :=
  soundStep 259643 374359 [
    260441,261241,262027,262819,263621,264403,265207,266023,
    266839,267661,268487,269281,270097,270931,271753,272581,
    273367,274201,275047,275881,276721,277567,278413,279269,
    280129,280979,281839,282707,283579,284447,285317,286171,
    287047,287933,288817,289669,290557,291443,292343,293221,
    294127,295033,295943,296843,297757,298667,299569,300493,
    301409,302329,303257,304193,305131,306049,306991,307939,
    308887,309823,310771,311713,312673,313639,314603,315569,
    316531,317503,318473,319453,320431,321413,322403,323383,
    324361,325349,326353,327347,328357,329347,330359,331369,
    332317,333341,334363,335383,336419,337457,338497,339539,
    340583,341629,342679,343727,344759,345823,346891,347959,
    349007,350039,351097,352181,353263,354353,355441,356533,
    357619,358723,359783,360869,361979,363067,364187,365303,
    366419,367547,368653,369791,370919,372061,373207,374359] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad14 : Step 374359 540541 :=
  soundStep 374359 540541 [
    375511,376657,377809,378967,380131,381301,382463,383633,
    384817,385997,387187,388373,389569,390763,391967,393161,
    394369,395581,396733,397951,399173,400391,401627,402863,
    404099,405347,406591,407843,409099,410359,411617,412859,
    414131,415409,416677,417961,419249,420521,421807,423109,
    424397,425701,427013,428303,429599,430921,432251,433577,
    434909,436231,437557,438899,440239,441587,442919,444287,
    445657,447019,448397,449773,451159,452549,453931,455333,
    456737,458123,459523,460937,462337,463763,465187,466619,
    468059,469501,470947,472399,473857,475301,476759,478213,
    479639,481109,482593,484079,485567,487057,488539,490033,
    491539,493049,494567,496079,497603,499139,500677,502217,
    503753,505301,506861,508393,509963,511523,513101,514681,
    516253,517831,519427,521023,522623,524231,525839,527453,
    529051,530669,532307,533927,535573,537221,538877,540541] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad15 : Step 540541 781069 :=
  soundStep 540541 781069 [
    542207,543877,545551,547229,548909,550577,552271,553963,
    555671,557377,559093,560803,562519,564251,565979,567719,
    569461,571211,572969,574733,576493,578267,580033,581821,
    583613,585413,587219,589027,590839,592663,594469,596293,
    598127,599959,601807,603641,605503,607363,609233,611113,
    612977,614863,616757,618643,620549,622423,624331,626251,
    628183,630107,632041,633991,635939,637883,639851,641821,
    643781,645763,647753,649751,651733,653743,655757,657779,
    659783,661777,663797,665843,667883,669943,671999,674071,
    676147,678229,680321,682421,684527,686639,688757,690871,
    692983,695117,697261,699401,701549,703711,705883,708061,
    710221,712409,714601,716789,718999,721219,723439,725671,
    727891,730111,732331,734567,736823,739087,741347,743609,
    745903,748199,750509,752821,755143,757457,759763,762101,
    764447,766807,769169,771527,773909,776287,778681,781069] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad16 : Step 781069 1129103 :=
  soundStep 781069 1129103 [
    783473,785879,788287,790709,793139,795581,798023,800483,
    802951,805421,807907,810401,812869,815351,817867,820367,
    822893,825421,827969,830513,833057,835609,838171,840757,
    843347,845941,848537,851153,853763,856393,859037,861659,
    864319,866969,869599,872281,874967,877661,880367,883073,
    885793,888499,891239,893989,896723,899491,902263,905011,
    907793,910583,913373,916189,919013,921841,924683,927533,
    930389,933259,936127,939011,941903,944803,947719,950639,
    953567,956503,959449,962363,965329,968299,971281,974279,
    977269,980261,983267,986287,989327,992371,995431,998497,
    1001569,1004659,1007759,1010861,1013933,1017061,1020163,1023311,
    1026457,1029617,1032793,1035977,1039169,1042373,1045573,1048799,
    1052027,1055269,1058507,1061773,1065047,1068329,1071601,1074907,
    1078219,1081541,1084871,1088209,1091561,1094923,1098301,1101691,
    1105067,1108477,1111897,1115329,1118749,1122181,1125629,1129103] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad17 : Step 1129103 1632751 :=
  soundStep 1129103 1632751 [
    1132583,1136077,1139573,1143091,1146581,1150117,1153643,1157203,
    1160771,1164343,1167937,1171529,1175143,1178767,1182403,1186051,
    1189709,1193369,1197041,1200701,1204397,1208113,1211827,1215553,
    1219303,1223059,1226831,1230599,1234393,1238201,1242001,1245833,
    1249669,1253521,1257359,1261223,1265113,1269017,1272919,1276829,
    1280767,1284713,1288657,1292633,1296623,1300613,1304627,1308649,
    1312681,1316729,1320791,1324867,1328953,1333027,1337093,1341217,
    1345349,1349473,1353629,1357801,1361963,1366163,1370377,1374601,
    1378843,1383089,1387357,1391629,1395923,1400197,1404503,1408829,
    1413173,1417523,1421867,1426247,1430647,1435061,1439447,1443859,
    1448309,1452779,1457251,1461749,1466261,1470757,1475297,1479851,
    1484419,1488989,1493581,1498153,1502771,1507379,1512029,1516693,
    1521371,1526053,1530721,1535441,1540177,1544929,1549657,1554439,
    1559227,1564037,1568771,1573613,1578469,1583339,1588211,1593071,
    1597979,1602907,1607849,1612781,1617757,1622749,1627739,1632751] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad18 : Step 1632751 2362007 :=
  soundStep 1632751 2362007 [
    1637777,1642831,1647887,1652947,1658039,1663157,1668253,1673401,
    1678553,1683733,1688927,1694129,1699349,1704589,1709837,1715107,
    1720399,1725707,1731013,1736347,1741699,1747063,1752449,1757849,
    1763273,1768709,1774159,1779623,1785109,1790611,1796131,1801673,
    1807231,1812793,1818379,1823963,1829587,1835227,1840877,1846547,
    1852247,1857959,1863683,1869433,1875191,1880971,1886777,1892599,
    1898431,1904281,1910159,1916051,1921937,1927867,1933783,1939741,
    1945721,1951721,1957729,1963769,1969831,1975901,1981997,1988113,
    1994227,2000381,2006549,2012743,2018953,2025181,2031431,2037697,
    2043971,2050277,2056603,2062943,2069267,2075641,2082037,2088451,
    2094847,2101313,2107771,2114269,2120779,2127319,2133839,2140421,
    2147023,2153647,2160293,2166961,2173649,2180357,2187077,2193827,
    2200591,2207377,2214169,2220979,2227831,2234707,2241599,2248511,
    2255447,2262409,2269361,2276357,2283377,2290423,2297483,2304563,
    2311669,2318801,2325943,2333119,2340313,2347523,2354743,2362007] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad19 : Step 2362007 3417313 :=
  soundStep 2362007 3417313 [
    2369291,2376599,2383933,2391289,2398661,2406029,2413451,2420897,
    2428369,2435863,2443373,2450911,2458459,2466041,2473633,2481253,
    2488909,2496587,2504291,2512021,2519767,2527541,2535331,2543153,
    2550991,2558861,2566757,2574661,2582581,2590547,2598523,2606519,
    2614559,2622623,2630713,2638793,2646937,2655071,2663251,2671447,
    2679673,2687899,2696189,2704469,2712811,2721167,2729563,2737981,
    2746423,2754893,2763377,2771893,2780443,2789011,2797589,2806211,
    2814863,2823529,2832223,2840951,2849713,2858503,2867321,2876171,
    2885039,2893937,2902831,2911771,2920751,2929757,2938783,2947853,
    2956939,2966059,2975209,2984389,2993597,3002833,3012101,3021377,
    3030691,3040043,3049421,3058817,3068237,3077693,3087181,3096701,
    3106237,3115813,3125387,3135031,3144707,3154409,3164143,3173903,
    3183689,3193513,3203359,3213239,3223153,3233093,3243061,3253057,
    3263083,3273139,3283237,3293363,3303523,3313699,3323923,3334171,
    3344449,3354761,3365111,3375481,3385897,3396347,3406811,3417313] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad20 : Step 3417313 4944683 :=
  soundStep 3417313 4944683 [
    3427859,3438439,3449003,3459649,3470297,3481007,3491743,3502519,
    3513329,3524161,3535033,3545929,3556853,3567803,3578807,3589853,
    3600917,3612029,3623171,3634343,3645559,3656801,3668087,3679387,
    3690737,3702119,3713533,3724993,3736477,3747979,3759527,3771091,
    3782699,3794359,3806051,3817789,3829559,3841373,3853211,3865093,
    3876997,3888931,3900931,3912959,3925037,3937147,3949291,3961469,
    3973691,3985951,3998249,4010581,4022959,4035359,4047811,4060291,
    4072819,4085383,4097987,4110611,4123297,4136023,4148759,4161559,
    4174393,4187269,4200187,4213151,4226153,4239187,4252271,4265377,
    4278539,4291717,4304941,4318213,4331513,4344881,4358287,4371701,
    4385159,4398689,4412257,4425853,4439509,4453187,4466923,4480691,
    4494521,4508341,4522253,4536179,4550179,4564207,4578289,4592389,
    4606561,4620779,4635023,4649311,4663657,4678049,4692473,4706953,
    4721477,4736041,4750651,4765249,4779953,4794683,4809479,4824317,
    4839187,4854121,4869103,4884127,4899199,4914307,4929469,4944683] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad21 : Step 4944683 7155341 :=
  soundStep 4944683 7155341 [
    4959923,4975213,4990567,5005969,5021407,5036897,5052407,5067991,
    5083619,5099309,5115023,5130809,5146639,5162513,5178419,5194381,
    5210411,5226491,5242619,5258791,5275021,5291281,5307607,5323949,
    5340359,5356817,5373341,5389907,5406539,5423207,5439943,5456729,
    5473571,5490451,5507393,5524369,5541397,5558489,5575639,5592833,
    5610089,5627393,5644741,5662159,5679623,5697127,5714701,5732329,
    5749999,5767739,5785541,5803387,5821289,5839231,5857237,5875301,
    5893423,5911589,5929817,5948119,5966459,5984857,6003323,6021839,
    6040417,6059059,6077759,6096499,6115313,6134159,6153071,6172051,
    6191083,6210167,6229319,6248521,6267803,6287137,6306529,6325987,
    6345497,6365081,6384709,6404407,6424141,6443963,6463837,6483779,
    6503771,6523843,6543973,6564169,6584411,6604733,6625117,6645557,
    6666061,6686611,6707243,6727943,6748691,6769489,6790363,6811319,
    6832321,6853409,6874531,6895739,6917021,6938359,6959767,6981229,
    7002733,7024313,7045991,7067737,7089529,7111411,7133339,7155341] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad22 : Step 7155341 10355203 :=
  soundStep 7155341 10355203 [
    7177411,7199561,7221779,7244053,7266407,7288823,7311313,7333853,
    7356469,7379171,7401943,7424789,7447703,7470689,7493747,7516871,
    7540063,7563331,7586659,7610063,7633547,7657103,7680733,7704421,
    7728199,7752047,7775969,7799951,7824023,7848167,7872367,7896631,
    7921003,7945451,7969967,7994557,8019227,8043977,8068793,8093689,
    8118661,8143687,8168819,8194007,8219269,8244631,8270077,8295589,
    8321171,8346853,8372599,8398421,8424341,8450341,8476399,8502553,
    8528789,8555051,8581429,8607913,8634481,8661119,8687827,8714639,
    8741533,8768503,8795561,8822657,8849879,8877181,8904557,8932031,
    8959537,8987183,9014921,9042743,9070643,9098627,9126703,9154841,
    9183079,9211403,9239803,9268321,9296923,9325601,9354383,9383251,
    9412187,9441227,9470347,9499573,9528881,9558281,9587741,9617303,
    9646981,9676753,9706603,9736561,9766609,9796753,9826979,9857293,
    9887711,9918217,9948797,9979471,10010257,10041131,10072123,10103147,
    10134307,10165579,10196947,10228411,10259969,10291609,10323373,10355203] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad23 : Step 10355203 14986787 :=
  soundStep 10355203 14986787 [
    10387151,10419209,10451347,10483597,10515943,10548397,10580893,10613549,
    10646297,10679101,10712059,10745113,10778269,10811531,10844893,10878359,
    10911931,10945567,10979327,11013209,11047187,11081281,11115479,11149783,
    11184193,11218699,11253323,11288023,11322859,11357807,11392861,11428009,
    11463281,11498659,11534147,11569739,11605427,11641247,11677139,11713171,
    11749307,11785559,11821913,11858387,11894983,11931691,11968507,12005423,
    12042469,12079633,12116899,12154291,12191797,12229423,12267133,12304987,
    12342949,12381041,12419243,12457537,12495971,12534539,12573221,12612001,
    12650923,12689969,12729133,12768419,12807799,12847327,12886967,12926737,
    12966617,13006627,13046767,13087027,13127407,13167919,13208561,13249321,
    13290197,13331203,13372327,13413599,13454999,13496507,13538153,13579933,
    13621831,13663873,13706027,13748311,13790741,13833293,13875989,13918787,
    13961729,14004779,14048003,14091359,14134843,14178469,14222227,14266117,
    14310091,14354251,14398547,14442949,14487523,14532227,14577019,14621969,
    14667067,14712311,14757707,14803249,14848931,14894743,14940703,14986787] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad24 : Step 14986787 21690593 :=
  soundStep 14986787 21690593 [
    15033013,15079411,15125951,15172601,15219431,15266401,15313517,15360781,
    15408181,15455731,15503381,15551231,15599219,15647329,15695623,15744067,
    15792631,15841373,15890243,15939257,15988451,16037797,16087297,16136941,
    16186741,16236691,16286747,16337003,16387409,16437961,16488679,16539569,
    16590617,16641803,16693163,16744649,16796321,16848151,16900141,16952267,
    17004587,17057063,17109691,17162471,17215439,17268569,17321833,17375273,
    17428883,17482657,17536613,17590739,17645011,17699467,17754073,17808863,
    17863829,17918963,17974259,18029729,18085373,18141191,18197177,18253331,
    18309667,18366133,18422797,18479653,18536677,18593881,18651253,18708803,
    18766523,18824401,18882499,18940759,18999209,19057847,19116667,19175669,
    19234847,19294211,19353757,19413487,19473397,19533499,19593781,19654241,
    19714901,19775747,19836767,19897987,19959389,20020943,20082737,20144671,
    20206819,20269177,20331721,20394469,20457413,20520553,20583841,20647351,
    20711077,20774959,20839051,20903369,20967883,21032593,21097487,21162551,
    21227867,21293353,21359071,21424973,21491051,21557351,21623867,21690593] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad25 : Step 21690593 31393807 :=
  soundStep 21690593 31393807 [
    21757529,21824681,21892037,21959591,22027363,22095319,22163509,22231901,
    22300517,22369343,22438379,22507627,22577089,22646761,22716643,22786747,
    22857059,22927589,22998347,23069317,23140501,23211893,23283529,23355377,
    23427461,23499761,23572279,23645023,23717957,23791153,23864573,23938217,
    24012097,24086203,24160531,24235093,24309889,24384917,24460153,24535633,
    24611333,24687293,24763489,24839879,24916537,24993421,25070543,25147919,
    25225523,25303379,25381469,25459807,25538377,25617199,25696261,25775527,
    25855031,25934827,26014843,26095081,26175607,26256379,26337413,26418701,
    26500219,26581993,26664023,26746277,26828819,26911613,26994659,27077903,
    27161473,27245299,27329377,27413699,27498287,27583151,27668189,27753581,
    27839239,27925153,28011329,28097779,28184461,28271447,28358689,28446179,
    28533959,28622003,28710343,28798937,28887823,28976977,29066407,29156117,
    29246099,29336353,29426863,29517667,29608771,29700157,29791793,29883743,
    29975971,30068477,30161279,30254369,30347701,30441347,30535259,30629497,
    30724003,30818797,30913901,31009261,31104961,31200947,31297247,31393807] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad26 : Step 31393807 45438751 :=
  soundStep 31393807 45438751 [
    31490687,31587877,31685347,31783133,31881229,31979627,32078329,32177329,
    32276641,32376259,32476183,32576407,32676929,32777761,32878927,32980399,
    33082183,33184271,33286691,33389423,33492463,33595831,33699509,33803507,
    33907823,34012471,34117403,34222691,34328317,34434269,34540523,34647103,
    34754029,34861283,34968863,35076791,35185049,35293637,35402531,35511767,
    35621363,35731303,35841551,35952167,36063127,36174433,36286073,36398057,
    36510371,36623039,36736067,36849437,36963149,37077217,37191647,37306429,
    37421543,37537033,37652869,37769057,37885591,38002519,38119811,38237453,
    38355409,38473763,38592509,38711593,38831063,38950883,39071069,39191641,
    39312599,39433921,39555631,39677717,39800171,39923003,40046219,40169797,
    40293697,40418041,40542781,40667903,40793383,40919269,41045561,41172239,
    41299261,41426689,41554549,41682803,41811433,41940473,42069913,42199757,
    42329977,42460619,42591667,42723103,42854941,42987209,43119833,43252919,
    43386403,43520299,43654619,43789349,43924501,44060063,44196001,44332369,
    44469169,44606383,44744033,44882107,45020627,45159577,45298951,45438751] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad27 : Step 45438751 65767973 :=
  soundStep 45438751 65767973 [
    45578987,45719659,45860729,46002269,46144207,46286609,46429469,46572763,
    46716503,46860679,47005303,47150371,47295893,47441833,47588251,47735101,
    47882423,48030167,48178409,48327101,48476257,48625873,48775919,48926461,
    49077467,49228931,49380853,49533259,49686127,49839479,49993271,50147563,
    50302339,50457587,50613319,50769527,50926219,51083393,51241051,51399169,
    51557791,51716911,51876511,52036577,52197181,52358269,52519849,52681939,
    52844537,53007623,53171221,53335313,53499917,53665019,53830643,53996783,
    54163429,54330599,54498263,54666463,54835169,55004413,55174177,55344451,
    55515253,55686563,55858433,56030831,56203739,56377207,56551211,56725709,
    56900773,57076381,57252541,57429161,57606379,57784169,57962501,58141379,
    58320817,58500803,58681351,58862407,59044049,59226269,59408969,59592317,
    59776243,59960731,60145769,60331399,60517591,60704321,60891673,61079587,
    61268089,61457189,61646869,61837129,62027981,62219419,62411429,62604053,
    62797253,62991037,63185443,63380441,63576053,63772259,63969071,64166507,
    64364549,64563203,64762427,64962307,65162791,65363897,65565613,65767973] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad28 : Step 65767973 95193391 :=
  soundStep 65767973 95193391 [
    65970959,66174551,66378791,66583663,66789167,66995293,67202063,67409477,
    67617521,67826197,68035529,68245483,68456081,68667343,68879269,69091853,
    69305087,69518971,69733511,69948713,70164569,70381099,70598323,70816219,
    71034781,71254019,71473937,71694523,71915803,72137743,72360389,72583669,
    72807689,73032397,73257757,73483859,73710649,73938091,74166251,74395159,
    74624773,74855093,75086101,75317839,75550271,75783439,76017313,76251899,
    76487227,76723279,76960061,77197583,77435821,77674811,77914549,78155027,
    78396247,78638201,78880903,79124363,79368559,79613503,79859189,80105617,
    80352851,80600827,80849567,81099103,81349349,81600419,81852233,82104863,
    82358267,82612459,82867427,83123189,83379731,83637067,83895199,84154127,
    84413831,84674341,84935671,85197817,85460761,85724501,85989067,86254459,
    86520677,86787683,87055547,87324233,87593749,87864083,88135219,88407227,
    88680079,88953779,89228317,89503709,89779951,90057047,90334969,90613781,
    90893431,91173967,91455323,91737571,92020703,92304697,92589587,92875351,
    93161977,93449507,93737921,94027223,94317413,94608517,94900501,95193391] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad29 : Step 95193391 137785033 :=
  soundStep 95193391 137785033 [
    95487187,95781901,96077521,96374053,96671489,96969827,97269091,97569281,
    97870417,98172469,98475457,98779391,99084233,99390019,99696761,100004461,
    100313113,100622719,100933279,101244799,101557283,101870701,102185101,102500473,
    102816829,103134137,103452431,103771729,104091983,104413247,104735507,105058727,
    105382961,105708167,106034417,106361669,106689931,107019221,107349523,107680849,
    108013193,108346507,108680879,109016279,109352713,109690213,110028761,110368303,
    110708933,111050627,111393341,111737137,112081999,112427923,112774919,113122987,
    113472131,113822351,114173629,114526003,114879463,115234027,115589687,115946431,
    116304271,116663233,117023303,117384481,117746749,118110163,118474691,118840349,
    119207141,119575063,119944051,120314231,120685541,121058027,121431659,121806437,
    122182321,122559427,122937679,123317111,123697709,124079491,124462421,124846531,
    125231857,125618359,126006059,126394903,126785011,127176319,127568839,127962559,
    128357501,128753663,129151031,129549643,129949441,130350511,130752781,131156339,
    131561107,131967133,132374423,132782977,133192751,133603837,134016191,134429803,
    134844707,135260869,135678337,136097069,136517113,136938449,137361097,137785033] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad30 : Step 137785033 199434047 :=
  soundStep 137785033 199434047 [
    138210287,138636857,139064749,139493957,139924487,140356331,140789459,141223987,
    141659857,142097077,142535629,142975541,143416817,143859413,144303421,144748759,
    145195507,145643639,146093141,146544007,146996303,147449989,147905071,148361531,
    148819427,149278741,149739449,150201607,150665171,151130183,151596617,152064481,
    152533811,153004591,153476821,153950501,154425631,154902247,155380321,155859877,
    156340909,156823421,157307431,157792933,158279923,158768431,159258457,159749977,
    160243033,160737607,161233693,161731327,162230491,162731201,163233457,163737263,
    164242583,164749463,165257933,165767981,166279579,166792739,167307529,167823889,
    168341821,168861367,169382537,169905319,170429719,170955727,171483359,172012609,
    172543411,173075953,173610127,174145919,174683393,175222529,175763339,176305813,
    176849951,177395783,177943261,178492459,179043349,179595947,180150251,180706241,
    181263977,181823431,182384611,182947517,183512167,184078553,184646689,185216587,
    185788237,186361657,186936829,187513789,188092519,188673041,189255361,189839483,
    190425383,191013077,191602577,192193943,192787079,193382099,193978949,194577629,
    195178177,195780461,196384717,196990817,197598811,198208663,198820409,199434047] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad31 : Step 199434047 288667867 :=
  soundStep 199434047 288667867 [
    200049583,200667013,201286339,201907591,202530763,203155829,203782853,204411797,
    205042693,205675531,206310331,206947087,207585803,208226483,208869137,209513789,
    210160411,210808979,211459613,212112259,212766923,213423607,214082303,214743049,
    215405837,216070669,216737537,217406479,218077441,218750507,219425641,220102879,
    220782209,221463589,222147119,222832747,223520491,224210347,224902339,225596479,
    226292761,226991183,227691773,228394519,229099441,229806509,230515787,231227239,
    231940903,232656757,233374807,234095093,234817607,235542317,236269291,236998507,
    237729983,238463671,239199659,239937917,240678461,241421291,242166409,242913829,
    243663559,244415603,245169959,245926591,246685619,247446973,248210671,248976743,
    249745189,250515989,251289187,252064741,252842699,253623023,254405797,255190997,
    255978601,256768637,257561119,258356029,259153421,259953271,260755591,261560381,
    262367659,263177429,263989703,264804487,265621751,266441569,267263903,268088783,
    268916213,269746193,270578731,271413829,272251519,273091739,273934603,274780069,
    275628149,276478849,277332119,278188081,279046681,279907933,280771807,281638373,
    282507593,283379507,284254129,285131449,286011457,286894207,287779669,288667867] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad32 : Step 288667867 417828427 :=
  soundStep 288667867 417828427 [
    289558783,290452469,291348901,292248119,293150101,294054869,294962411,295872779,
    296785967,297701969,298620797,299542459,300466967,301394287,302324513,303257597,
    304193573,305132423,306074183,307018847,307966427,308916941,309870361,310826749,
    311786081,312748361,313713613,314681863,315653089,316627319,317604509,318584759,
    319568033,320554349,321543713,322536131,323531609,324530131,325531763,326536481,
    327544309,328555219,329569271,330586447,331606771,332630231,333656867,334686647,
    335719613,336755779,337795147,338837713,339883507,340932521,341984761,343040179,
    344098933,345160967,346226261,347294851,348366749,349441943,350520421,351602269,
    352687417,353775943,354867839,355963109,357061711,358163753,359269187,360378023,
    361490299,362605993,363725143,364847701,365973767,367103263,368236289,369372761,
    370512767,371656297,372803377,373954003,375108163,376265899,377427187,378592079,
    379760519,380932597,382108271,383287603,384470579,385657201,386847497,388041469,
    389239127,390440471,391645487,392854249,394066763,395283017,396502961,397726663,
    398954203,400185523,401420653,402659573,403902329,405148901,406399361,407653651,
    408911813,410173879,411439823,412709651,413983447,415261141,416542801,417828427] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad33 : Step 417828427 604781293 :=
  soundStep 417828427 604781293 [
    419118013,420411587,421709147,423010663,424316231,425625847,426939503,428257199,
    429578977,430904827,432234779,433568831,434907007,436249273,437595701,438946297,
    440301061,441659993,443023127,444390437,445762001,447137809,448517831,449902111,
    451290673,452683541,454080709,455482189,456887989,458298109,459712597,461131459,
    462554699,463982329,465414373,466850833,468291731,469737071,471186853,472641083,
    474099823,475563091,477030847,478503143,479979991,481461377,482947363,484437917,
    485933057,487432843,488937233,490446293,491960017,493478411,495001489,496529179,
    498061673,499598867,501140821,502687547,504239017,505795273,507356329,508922221,
    510492953,512068549,513648979,515234311,516824537,518419673,520019671,521624641,
    523234531,524849441,526469329,528094219,529724137,531359077,532999069,534644081,
    536294207,537949427,539609761,541275209,542945803,544621549,546302461,547988549,
    549679849,551376389,553078159,554785171,556497467,558215033,559937897,561666089,
    563399591,565138459,566882713,568632313,570387343,572147789,573913673,575685001,
    577461791,579244073,581031863,582825167,584624003,586428391,588238327,590053859,
    591874999,593701751,595534139,597372199,599215913,601065319,602920429,604781293] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad34 : Step 604781293 875384863 :=
  soundStep 604781293 875384863 [
    606647861,608520229,610398367,612282269,614171989,616067531,617968969,619876267,
    621789439,623708473,625633483,627564439,629501357,631444259,633393149,635348057,
    637309007,639275993,641249053,643228211,645213473,647204863,649202383,651206077,
    653215951,655232023,657254317,659282867,661317649,663358753,665406121,667459817,
    669519869,671586281,673659073,675738263,677823857,679915897,682014383,684119353,
    686230813,688348753,690473263,692604337,694742003,696886213,699037049,701194531,
    703358671,705529519,707707073,709891313,712082321,714280067,716484563,718695869,
    720914027,723139051,725370949,727609747,729855457,732108061,734367653,736634219,
    738907769,741188341,743475949,745770617,748072361,750381223,752697173,755020237,
    757350497,759687983,762032699,764384623,766743833,769110323,771484117,773865227,
    776253691,778649527,781052749,783463399,785881489,788307043,790740089,793180637,
    795628721,798084359,800547551,803018371,805496767,807982841,810476609,812978041,
    815487191,818004127,820528831,823061257,825601531,828149677,830705693,833269597,
    835841417,838421167,841008881,843604547,846208261,848819989,851439803,854067631,
    856703621,859347763,862000067,864660553,867329237,870006167,872691371,875384863] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad35 : Step 875384863 1267069217 :=
  soundStep 875384863 1267069217 [
    878086667,880796789,883515293,886242191,888977497,891721253,894473449,897234157,
    900003397,902781179,905567519,908362451,911166037,913978277,916799197,919628813,
    922467163,925314277,928170181,931034899,933908441,936790867,939682193,942582409,
    945491609,948409783,951336961,954273167,957218447,960172793,963136253,966108889,
    969090701,972081713,975081959,978091469,981110219,984138317,987175757,990222557,
    993278791,996344407,999419539,1002504137,1005598277,1008701971,1011815243,1014938129,
    1018070639,1021212793,1024364681,1027526299,1030697677,1033878763,1037069731,1040270533,
    1043481239,1046701853,1049932409,1053172931,1056423457,1059684013,1062954623,1066235321,
    1069526141,1072827139,1076138317,1079459723,1082791351,1086133297,1089485549,1092848131,
    1096221107,1099604491,1102998331,1106402641,1109817463,1113242821,1116678721,1120125217,
    1123582387,1127050219,1130528767,1134018047,1137518033,1141028879,1144550549,1148083103,
    1151626547,1155180937,1158746311,1162322671,1165910069,1169508553,1173118129,1176738841,
    1180370671,1184013781,1187668103,1191333739,1195010693,1198698997,1202398579,1206109649,
    1209832207,1213566251,1217311819,1221068941,1224837673,1228618003,1232410031,1236213757,
    1240029229,1243856479,1247695543,1251546421,1255409213,1259283929,1263170591,1267069217] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad36 : Step 1267069217 1834010617 :=
  soundStep 1267069217 1834010617 [
    1270979923,1274902693,1278837473,1282784443,1286743649,1290715061,1294698749,1298694731,
    1302703027,1306723699,1310756779,1314802303,1318860271,1322930801,1327013861,1331109583,
    1335217937,1339338977,1343472733,1347619249,1351778557,1355950711,1360135723,1364333669,
    1368544561,1372768459,1377005369,1381255357,1385518457,1389794743,1394084233,1398386963,
    1402702969,1407032293,1411374971,1415731063,1420100599,1424483603,1428880133,1433290211,
    1437713933,1442151299,1446602359,1451067169,1455545761,1460038187,1464544463,1469064661,
    1473598769,1478146913,1482709093,1487285323,1491875699,1496480201,1501098967,1505731951,
    1510379251,1515040913,1519716931,1524407399,1529112341,1533831821,1538565859,1543314517,
    1548077827,1552855841,1557648593,1562456123,1567278499,1572115747,1576967893,1581835067,
    1586717273,1591614529,1596526903,1601454427,1606397173,1611355189,1616328463,1621317091,
    1626321157,1631340643,1636375619,1641426139,1646492261,1651574027,1656671441,1661784623,
    1666913587,1672058369,1677219043,1682395639,1687588163,1692796759,1698021407,1703262203,
    1708519181,1713792373,1719081853,1724387659,1729709837,1735048433,1740403517,1745775091,
    1751163257,1756568039,1761989513,1767427751,1772882773,1778354629,1783843343,1789349033,
    1794871709,1800411433,1805968253,1811542199,1817133347,1822741771,1828367509,1834010617] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad37 : Step 1834010617 2654626981 :=
  soundStep 1834010617 2654626981 [
    1839671137,1845349117,1851044617,1856757703,1862488429,1868236837,1874002987,1879786943,
    1885588753,1891408469,1897246111,1903101787,1908975553,1914867431,1920777511,1926705821,
    1932652391,1938617323,1944600673,1950602503,1956622849,1962661787,1968719383,1974795673,
    1980890701,1987004561,1993137277,1999288897,2005459541,2011649203,2017857977,2024085929,
    2030333099,2036599553,2042885321,2049190513,2055515159,2061859339,2068223083,2074606399,
    2081009501,2087432357,2093875037,2100337609,2106820099,2113322623,2119845223,2126387953,
    2132950871,2139534041,2146137527,2152761397,2159405711,2166070477,2172755863,2179461871,
    2186188579,2192936071,2199704393,2206493567,2213303723,2220134897,2226987149,2233860553,
    2240755129,2247671033,2254608259,2261566927,2268547067,2275548739,2282571983,2289616919,
    2296683617,2303772139,2310882547,2318014891,2325169243,2332345601,2339544161,2346764933,
    2354007973,2361273413,2368561219,2375871559,2383204493,2390560061,2397938329,2405339369,
    2412763247,2420210047,2427679811,2435172647,2442688609,2450227771,2457790177,2465375909,
    2472985049,2480617717,2488273943,2495953741,2503657283,2511384607,2519135791,2526910879,
    2534709977,2542533151,2550380467,2558251999,2566147819,2574068017,2582012659,2589981829,
    2597975599,2605994009,2614037159,2622105173,2630198059,2638315951,2646458897,2654626981] (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private lemma lad38 : Step 2654626981 3243366857 :=
  soundStep 2654626981 3243366857 [
    2662820249,2671038761,2679282649,2687551991,2695846897,2704167413,2712513599,2720885551,
    2729283331,2737706989,2746156661,2754632431,2763134369,2771662547,2780217019,2788797877,
    2797405241,2806039207,2814699817,2823387163,2832101309,2840842337,2849610353,2858405411,
    2867227639,2876077093,2884953853,2893858021,2902789679,2911748893,2920735759,2929750363,
    2938792799,2947863143,2956961477,2966087879,2975242421,2984425231,2993636419,3002876017,
    3012144077,3021440813,3030766229,3040120309,3049503343,3058915367,3068356457,3077826691,
    3087326111,3096854843,3106413007,3116000687,3125617973,3135264911,3144941641,3154648187,
    3164384753,3174151369,3183948109,3193775083,3203632373,3213520127,3223438397,3233387273,
    3243366857] (by decide +kernel)

private lemma ladder : Step 29 3243366857 :=
  (stepJoin (stepJoin (stepJoin (stepJoin (stepJoin lad0 lad1) (stepJoin lad2 lad3)) (stepJoin (stepJoin lad4 lad5) (stepJoin lad6 (stepJoin lad7 lad8)))) (stepJoin (stepJoin (stepJoin lad9 lad10) (stepJoin lad11 (stepJoin lad12 lad13))) (stepJoin (stepJoin lad14 lad15) (stepJoin lad16 (stepJoin lad17 lad18))))) (stepJoin (stepJoin (stepJoin (stepJoin lad19 lad20) (stepJoin lad21 (stepJoin lad22 lad23))) (stepJoin (stepJoin lad24 lad25) (stepJoin lad26 (stepJoin lad27 lad28)))) (stepJoin (stepJoin (stepJoin lad29 lad30) (stepJoin lad31 (stepJoin lad32 lad33))) (stepJoin (stepJoin lad34 lad35) (stepJoin lad36 (stepJoin lad37 lad38))))))
open OMA.R_Erdos677_erdos_677_R5_H4_R2

/-- Bound the least common multiples at multiples of five. -/
private def lcmTest : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, i, q =>
    let u := i+1
    let r := Nat.lcm q u
    decide (u < 5 ∨ u%5 ≠ 0 ∨ r ≤ 2^(8*(u/5))) && lcmTest t u r

set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem testSmall : lcmTest 6000 0 1 = true := by decide +kernel

private lemma lcm_step (i : ℕ) : Nat.lcmUpto (i+1) = Nat.lcm (Nat.lcmUpto i) (i+1) := by
  have h : Icc 1 (i+1) = insert (i+1) (Icc 1 i) := by ext; simp; omega
  simp only [Nat.lcmUpto, h, Finset.lcm_insert, id_eq]
  exact Nat.lcm_comm _ _

private lemma lcm_sound (t i k : ℕ) (hk : 1 ≤ k) (hlt : i < 5*k) (hle : 5*k ≤ i+t)
    (ht : lcmTest t i (Nat.lcmUpto i)) : Nat.lcmUpto (5*k) ≤ 2^(8*k) := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    simp only [lcmTest, Bool.and_eq_true,decide_eq_true_eq,← lcm_step] at ht
    by_cases hi : i+1 = 5*k
    · rw [hi, show 5*k/5 = k by omega] at ht
      exact ht.1.resolve_left (by omega) |>.resolve_left (by omega)
    exact ih (i+1) (by omega) (by omega) ht.2

private lemma little (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 1200) :
    ψ (↑(5*k) : ℝ) ≤ (5.7:ℝ)*k := by
  have t := lcm_sound 6000 0 k hk (by omega) (by omega) (by
    rw [show Nat.lcmUpto 0 = 1 by simp [Nat.lcmUpto]]; exact testSmall)
  rw [psi_eq_log_lcmUpto]
  have hu : ((Nat.lcmUpto (5*k)):ℝ) ≤ 2^(8*k) := by exact_mod_cast t
  have hp := Real.log_le_log (Nat.cast_pos.mpr (Nat.lcmUpto_pos _)) hu
  rw [Real.log_pow] at hp
  push_cast at hp
  nlinarith [Real.log_two_lt_d9]

private lemma log_5k {k : ℕ} (hk : 0 < k) :
    Real.log ((5*k:ℕ) : ℝ) ≤ 8 + (k:ℝ)/1200 := by
  have ht : Real.log 6000 ≤ 9 := by
    have hh : (6000:ℝ)^10 ≤ 2^129 := by norm_num
    have hl := Real.log_le_log (by norm_num) hh
    rw [Real.log_pow,Real.log_pow] at hl
    push_cast at hl
    linarith [Real.log_two_lt_d9]
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < ↑(5*k:ℕ)/6000 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hl
  push_cast at *
  linarith

private lemma whole (k : ℕ) (hk : 1 ≤ k) :
    ψ (↑(5*k) : ℝ) ≤ (5.7:ℝ)*k := by
  by_cases h : k ≤ 1200
  · exact little k hk h
  have hl := log_5k (k:=k) (by omega)
  have hk' : (1200:ℝ) ≤ k := by exact_mod_cast (show 1200 ≤ k by omega)
  have hu := sharpU (5*k) (by omega)
  push_cast at *
  linarith

private lemma initial (x : ℕ) : Finset.lcmInterval 0 x = Nat.lcmUpto x := by
  unfold Finset.lcmInterval Nat.lcmUpto
  rw [Nat.zero_add, show Ioc 0 x = Icc 1 x by ext; simp; omega]

private lemma endpoint {m n k : ℕ} (hk : 0 < k) (hmn : n+k ≤ m)
    (he : Finset.lcmInterval m k = Finset.lcmInterval n k) (hd : m ≤ n+4*k) :
    m < 324*k := by
  have hh : (m+k).choose k ∣ Finset.lcmInterval 0 (5*k) :=
    (binomial_dvd_block m k).trans (common_dvd_differences hmn he (by omega) (by omega))
  rw [initial] at hh
  have hp := Nat.lcmUpto_pos (5*k)
  have hw := whole k hk
  rw [psi_eq_log_lcmUpto] at hw
  have ht : (5.7:ℝ) < Real.log 324 := by
    have h := Real.log_le_log (show (0:ℝ) < 2^83 by positivity) (show (2:ℝ)^83 ≤ 324^10 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  have hbound : Nat.lcmUpto (5*k) < 324^k := by
    by_contra! hle
    have h := Real.log_le_log (show (0:ℝ) < 324^k by positivity)
      (show (324:ℝ)^k ≤ Nat.lcmUpto (5*k) by exact_mod_cast hle)
    rw [Real.log_pow] at h
    linarith [mul_lt_mul_of_pos_left ht (Nat.cast_pos.mpr hk)]
  by_contra! hu
  have hu' := Nat.pow_le_pow_left (show 324*k ≤ m+k by omega) k
  rw [mul_pow] at hu'
  exact (not_lt_of_ge (hu'.trans (binomial_lower m k)))
    (Nat.mul_lt_mul_of_pos_right ((Nat.le_of_dvd hp hh).trans_lt hbound) (pow_pos hk _))

private def missing (w m : ℕ) : ℕ → Bool
  | 0 => false
  | j+1 => !(Nat.beq (w%(m+(j+1))) 0) || missing w m j

private lemma missing_false {w m k : ℕ} (h : ∀ i, 1 ≤ i → i ≤ k → m+i ∣ w) :
    missing w m k = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [missing, Nat.mod_eq_zero_of_dvd (h _ (by omega) le_rfl), ih (fun i hi hi' => h i hi (by omega))]
    rfl

private def scan (w k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | t+1, m =>
    (missing w m k || decide ((m=19 ∧ k=3) ∨ (m=32 ∧ k=4))) && scan w k t (m+1)

private lemma scan_ok {w k t x m : ℕ} (ht : scan w k t x = true) (hl : x ≤ m) (hu : m < x+t)
    (h : ∀ i, 1 ≤ i → i ≤ k → m+i ∣ w) :
    (m=19 ∧ k=3) ∨ (m=32 ∧ k=4) := by
  induction t generalizing x with
  | zero => omega
  | succ t ih =>
    rw [scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
    rcases hl.eq_or_lt with rfl|hr
    · exact ht.1.resolve_left (by rw [missing_false h]; decide)
    exact ih ht.2 hr (by omega)

private def genLcm : ℕ → ℕ
  | 0 => 1
  | j+1 => Nat.lcm (genLcm j) (j+1)

private lemma genLcm_ok (j : ℕ) : genLcm j = Nat.lcmUpto j := by
  induction j with
  | zero => simp [genLcm,Nat.lcmUpto]
  | succ j ih => rw [genLcm,lcm_step,ih]

private def checkedK (k : ℕ) :=
  scan (genLcm (5*k-1)) k (319*k) (5*k+1)

private lemma tiny (m n k : ℕ) (hk : 3 ≤ k) (h5 : 5*k < m)
    (h324 : m < 324*k) (hmn : n+k ≤ m) (hd : m ≤ n+4*k)
    (hc : checkedK k = true) (he : Finset.lcmInterval m k = Finset.lcmInterval n k) : False := by
  have hw : Finset.lcmInterval m k ∣ Finset.lcmInterval 0 (5*k-1) :=
    common_dvd_differences hmn he (by omega) (by omega)
  rw [initial,← genLcm_ok] at hw
  have hv : ∀ i, 1 ≤ i → i ≤ k → m+i ∣ genLcm (5*k-1) := by
    intro i h1 h2
    exact dvd_trans (Finset.dvd_lcm (f:=id) (mem_Ioc.mpr ⟨by omega,by omega⟩)) hw
  unfold checkedK at hc
  have ha := scan_ok (m:=m) hc (by omega) (by omega) hv
  have hh := agree he
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h1 := (hh 11 (by exact (show Nat.Prime 11 by decide).isPrimePow)).mpr (by decide)
    have h2 := (hh 7 (by exact (show Nat.Prime 7 by decide).isPrimePow)).mpr (by decide)
    omega
  · have h1 := (hh 17 (by exact (show Nat.Prime 17 by decide).isPrimePow)).mpr (by decide)
    have h2 := (hh 11 (by exact (show Nat.Prime 11 by decide).isPrimePow)).mpr (by decide)
    omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny3 : checkedK 3 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny4 : checkedK 4 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny5 : checkedK 5 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny6 : checkedK 6 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny7 : checkedK 7 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny8 : checkedK 8 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny9 : checkedK 9 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny10 : checkedK 10 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny11 : checkedK 11 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny12 : checkedK 12 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny13 : checkedK 13 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny14 : checkedK 14 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny15 : checkedK 15 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny16 : checkedK 16 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny17 : checkedK 17 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny18 : checkedK 18 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny19 : checkedK 19 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny20 : checkedK 20 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny21 : checkedK 21 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny22 : checkedK 22 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny23 : checkedK 23 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny24 : checkedK 24 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny25 : checkedK 25 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny26 : checkedK 26 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny27 : checkedK 27 = true := by decide +kernel
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma tiny28 : checkedK 28 = true := by decide +kernel
private lemma checked_all (k : ℕ) (hl : 3 ≤ k) (hh : k ≤ 28) : checkedK k = true := by
  interval_cases k
  · exact tiny3
  · exact tiny4
  · exact tiny5
  · exact tiny6
  · exact tiny7
  · exact tiny8
  · exact tiny9
  · exact tiny10
  · exact tiny11
  · exact tiny12
  · exact tiny13
  · exact tiny14
  · exact tiny15
  · exact tiny16
  · exact tiny17
  · exact tiny18
  · exact tiny19
  · exact tiny20
  · exact tiny21
  · exact tiny22
  · exact tiny23
  · exact tiny24
  · exact tiny25
  · exact tiny26
  · exact tiny27
  · exact tiny28

end CellBound

open CellBound in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R5_H4_R2.H1 := by
  intro m n k hk hnm hm _ _ hcrt hd _ _ he
  have h324 := endpoint hk hnm he hd
  have hh := agree he
  by_cases hs : k ≤ 2
  · apply hcrt
    rw [initial]
    interval_cases k <;> norm_num [Nat.lcmUpto]
  by_cases ht : k ≤ 28
  · exact tiny m n k (by omega) hm h324 hnm hd (checked_all k (by omega) ht) he
  by_cases h : 10000000 ≤ k
  · exact allSlabs n m k h hnm hh hd (small_ratio hh hnm h).le (by omega)
  exact ladder n m k (by omega) (by omega) (by omega) h324 hnm hh

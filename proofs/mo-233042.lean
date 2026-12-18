import OMAStatements.S_mo_233042

-- Credit: ava (@mk1over137-source), assisted by Codex
-- Source: https://mathoverflow.net/questions/233042

open OMA.S_mo_233042

namespace GapMask

private theorem fold_bit (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (l.foldr (fun j w => f (j + 2) ||| w) 0).testBit i = true ↔
      ∃ j ∈ l, (f (j + 2)).testBit i = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.testBit_or, ih]

private theorem combine_bit (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (combine n f).testBit i = true ↔
      ∃ j, 2 ≤ j ∧ j ≤ n ∧ (f j).testBit i = true := by
  rw [combine, fold_bit]
  simp only [List.mem_range]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j + 2, by omega, by omega, h⟩
  · rintro ⟨j, hj, hn, h⟩
    exact ⟨j - 2, by omega, by rwa [Nat.sub_add_cancel hj]⟩

private theorem factors {m : ℕ} (hm : 2 ≤ m) (hp : ¬ m.Prime) :
    ∃ a d, a.Prime ∧ 2 ≤ d ∧ a * a ≤ m ∧ m = a * d := by
  have ha := Nat.minFac_prime (n := m) (by omega)
  have hs := Nat.minFac_sq_le_self (n := m) (by omega) hp
  rw [pow_two] at hs
  obtain ⟨d, he⟩ := Nat.minFac_dvd m
  refine ⟨m.minFac, d, ha, ?_, hs, he⟩
  have hd : m.minFac ≤ d :=
    Nat.le_of_mul_le_mul_left (hs.trans_eq he) ha.pos
  exact ha.two_le.trans hd

private theorem triple {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ¬ (a * b * c).Prime ∧ ¬ (a * b * c).IsSemiprime := by
  have hab : 2 ≤ a * b := by nlinarith
  refine ⟨Nat.not_prime_mul (by omega) (by omega), ?_⟩
  intro h
  have h2 := h.2
  rw [ArithmeticFunction.cardFactors_mul (by omega : a*b ≠ 0) (by omega),
      ArithmeticFunction.cardFactors_mul (by omega : a ≠ 0) (by omega)] at h2
  have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < a from ha)
  have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < b from hb)
  have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (show 1 < c from hc)
  omega

/-- Every admissible integer other than one is a product of at least three
nonunits. Peeling off the least prime factor twice justifies both square roots. -/
theorem sieve_bit (x i : ℕ) :
    (sieve x).testBit i = true ↔
      i + 1 ≤ x ∧ ¬ (i + 1).Prime ∧ ¬ (i + 1).IsSemiprime := by
  have lone : (if x = 0 then 0 else 1 : ℕ).testBit i = true ↔ 0 < x ∧ i = 0 := by
    by_cases h : x = 0
    · simp [h]
    · have bit := Nat.testBit_two_pow (n := 0) (m := i)
      rw [if_neg h, show (1 : ℕ) = 2^0 by decide, bit, decide_eq_true_eq]
      omega
  rw [sieve, Nat.testBit_or, Bool.or_eq_true, lone]
  simp only [combine_bit, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro (⟨hx, rfl⟩ | ⟨a, ha, _, b, hb, _, c, hc, hcx, eq⟩)
    · exact ⟨hx, by decide, by simp [Nat.IsSemiprime, Nat.IsAlmostPrime]⟩
    · have hab : 0 < a * b := Nat.mul_pos (by omega) (by omega)
      have hm : 0 < a * b * c := Nat.mul_pos hab (by omega)
      have hl := (Nat.le_div_iff_mul_le hab).mp hcx
      rw [Nat.mul_comm c] at hl
      rw [show i+1 = a*b*c by omega]
      exact ⟨hl, triple ha hb hc⟩
  · rintro ⟨hx, hp, hq⟩
    by_cases hi : i = 0
    · exact Or.inl ⟨by omega, hi⟩
    obtain ⟨a, d, ha, hd, haa, hda⟩ := factors (by omega) hp
    have hnd : ¬ d.Prime := fun h => hq (hda.symm ▸ ha.mul_isAlmostPrime_two h)
    obtain ⟨b, c, hb, hc, hbb, hcb⟩ := factors hd hnd
    have he : a * b * c = i + 1 := by rw [mul_assoc, ← hcb, ← hda]
    refine Or.inr ⟨a, ha.two_le, Nat.le_sqrt.mpr (haa.trans hx), b, hb.two_le,
      Nat.le_sqrt.mpr (hbb.trans ?_), c, hc, ?_, by omega⟩
    · exact (Nat.le_div_iff_mul_le ha.pos).mpr (by rwa [mul_comm, ← hda])
    · exact (Nat.le_div_iff_mul_le (Nat.mul_pos ha.pos hb.pos)).mpr
        (by rwa [mul_comm, he])


def run (w k : ℕ) : Prop :=
  ∃ s : ℕ, ∀ j < k, w.testBit (s + j) = true

private theorem first (w k : ℕ) :
    run w (k + 1) ↔ w ≠ 0 ∧ run (w &&& (w >>> 1)) k := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨?_, s, ?_⟩
    · rintro rfl
      simpa using hs 0 (by omega)
    · intro j hj
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
      rw [show 1 + (s+j) = s + (j + 1) by omega]
      exact ⟨hs j (by omega), hs (j+1) (by omega)⟩
  · rintro ⟨hw, s, hs⟩
    by_cases hk : k = 0
    · by_contra h
      apply hw
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : w.testBit i = true
      · exact (h ⟨i, fun j hj => by rw [show j = 0 by omega, Nat.add_zero]; exact hi⟩).elim
      · simp [hi]
    refine ⟨s, fun j hj => ?_⟩
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hs
    by_cases hjk : j < k
    · exact (hs j hjk).1
    · rw [show s + j = 1 + (s + (k - 1)) by omega]
      exact (hs (k-1) (by omega)).2

theorem passes_iff (t w k : ℕ) :
    k ≤ passes t w ↔ k ≤ t ∧ run w k := by
  induction t generalizing w k with
  | zero =>
    cases k with
    | zero => exact iff_of_true (by simp [passes]) ⟨le_rfl, 0, by simp⟩
    | succ k => simp [passes]
  | succ t ih =>
    cases k with
    | zero => exact iff_of_true (Nat.zero_le _) ⟨Nat.zero_le _, 0, by simp⟩
    | succ k =>
      by_cases hw : w = 0
      · simp [passes, hw, first]
      · simp [passes, hw, ih, first]


theorem exact_length (x k : ℕ) : k ≤ bound x ↔ k ∈ lengths x := by
  rw [bound, passes_iff]
  constructor
  · rintro ⟨_, s, hs⟩
    by_cases hk : k = 0
    · subst k
      exact ⟨0, by simp⟩
    refine ⟨s, ?_, fun j hj => ((sieve_bit x (s+j)).mp (hs j hj)).2⟩
    have := ((sieve_bit x (s+(k-1))).mp (hs (k-1) (by omega))).1
    omega
  · rintro ⟨s, hsk, hs⟩
    exact ⟨by omega, s, fun j hj => (sieve_bit x (s+j)).mpr ⟨by omega, hs j hj⟩⟩

theorem sharp (x : ℕ) : IsGreatest (lengths x) (bound x) :=
  ⟨(exact_length x _).mp le_rfl, fun k hk => (exact_length x k).mpr hk⟩

theorem from_block {b x n : ℕ} (hx : n + b ≤ x)
    (h : ∀ i : ℕ, b.sqrt < i → i ≤ b → ¬ (n+i).Prime ∧ ¬ (n+i).IsSemiprime) :
    b - b.sqrt ≤ bound x := by
  apply (exact_length x _).mpr
  have hs := Nat.sqrt_le_self b
  refine ⟨n + b.sqrt, by omega, fun j hj => ?_⟩
  rw [show n + b.sqrt + j + 1 = n + (b.sqrt + j + 1) by omega]
  exact h _ (by omega) (by omega)

end GapMask

namespace GapCRT

-- uses note #2233587
-- uses note #2233594
-- uses note #2233601
-- The CRT argument is adapted from ZedingZhang’s notes on MO 233042.
-- The two estimates for the primorial and the bit sieve are separate contributions.

open scoped BigOperators ArithmeticFunction.Omega

private theorem cancel_residue {m r t : ℕ} (hm : 0 < m)
    (h : r ≡ t * (m - 1) [MOD m]) : m ∣ r + t := by
  have he : t * (m - 1) + t = t * m := by
    calc
      t * (m - 1) + t = t * ((m - 1) + 1) := by ring
      _ = t * m := by rw [Nat.sub_add_cancel hm]
  exact Nat.modEq_zero_iff_dvd.mp ((h.add_right t).trans (he ▸ Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m t)))

/-- A translate on which every small prime square divides the shift and every large
prime square divides the translate of its own prime. -/
private theorem prime_square_cover (b : ℕ) :
    ∃ n : ℕ, b ^ 2 ≤ n ∧ n < b ^ 2 + primorial b ^ 2 ∧
      ∀ p, p.Prime → p ≤ b → p ^ 2 ∣ n + (if p ≤ b.sqrt then 0 else p) := by
  classical
  let t (p : ℕ) := b ^ 2 + (if p ≤ b.sqrt then 0 else p)
  let a (p : ℕ) := t p * (p ^ 2 - 1)
  have hnz : ∀ p ∈ Nat.primesLE b, p ^ 2 ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero
  have hcop : Set.Pairwise (↑(Nat.primesLE b) : Set ℕ) (fun p q => Nat.Coprime (p ^ 2) (q ^ 2)) :=
    fun _ hp _ hq hne => Nat.coprime_pow_primes 2 2
      (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq) hne
  let c := Nat.chineseRemainderOfFinset a (fun p => p ^ 2) (Nat.primesLE b) hnz hcop
  have hc : (c : ℕ) < primorial b ^ 2 := by
    simpa [c, primorial_eq_prod_primesLE, Finset.prod_pow] using
      Nat.chineseRemainderOfFinset_lt_prod a (fun p => p ^ 2) hnz hcop
  refine ⟨b ^ 2 + c, by omega, by omega, ?_⟩
  intro p hp hpb
  have h := cancel_residue (pow_pos hp.pos 2) (c.property p (Nat.mem_primesLE.mpr ⟨hpb, hp⟩))
  simpa [t, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

private theorem two_prime_divisors {i : ℕ} (hi : 2 ≤ i) (hc : ¬ i.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * q ∣ i := by
  obtain ⟨p, hp, d, he⟩ := Nat.exists_prime_and_dvd (n := i) (by omega)
  have hd : d ≠ 1 := by rintro rfl; simp_all
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd
  exact ⟨p, q, hp, hq, he ▸ Nat.mul_dvd_mul_left p hqd⟩

private theorem three_factors {p q v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : p * q ∣ v) (hlt : p * q < v) : 3 ≤ Ω v := by
  obtain ⟨c, rfl⟩ := hd
  have hc : 1 < c := by
    by_contra! h
    have he : c = 0 ∨ c = 1 := by omega
    rcases he with rfl | rfl <;> simp_all
  have hc' := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hc
  rw [ArithmeticFunction.cardFactors_mul (mul_ne_zero hp.ne_zero hq.ne_zero) (by omega),
    ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]
  omega

/-- Below `b² + b + (b#)²` there is a block of `b - sqrt b` consecutive integers,
each with at least three prime factors counted with multiplicity. -/
private theorem translated_interval (b : ℕ) (hb : 2 ≤ b) :
    ∃ n : ℕ, n + b < b ^ 2 + b + primorial b ^ 2 ∧
      ∀ i, b.sqrt < i → i ≤ b → 3 ≤ Ω (n + i) := by
  obtain ⟨n, hlo, hhi, hcover⟩ := prime_square_cover b
  refine ⟨n, by omega, ?_⟩
  have hroot : 1 ≤ b.sqrt := Nat.le_sqrt.mpr (by omega)
  have hbase (p : ℕ) (hp : p.Prime) (hle : p ≤ b) : p ∣ n := by
    by_cases hs : p ≤ b.sqrt
    · exact (dvd_pow_self p (by decide : 2 ≠ 0)).trans (by simpa [hs] using hcover p hp hle)
    · have h : p ∣ n + p := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (by simpa [hs] using hcover p hp hle)
      simpa using Nat.dvd_sub h (dvd_refl p)
  intro i ilo ihi
  by_cases hi : i.Prime
  · apply three_factors hi hi
    · simpa [pow_two, if_neg (Nat.not_le.mpr ilo)] using hcover i hi ihi
    · have h := Nat.mul_le_mul ihi ihi
      rw [sq] at hlo
      omega
  · obtain ⟨p, q, hp, hq, hd⟩ := two_prime_divisors (by omega) hi
    have hprod : p * q ≤ i := Nat.le_of_dvd (by omega) hd
    have hp_le : p ≤ b := ((Nat.le_of_dvd (by omega) ((dvd_mul_right p q).trans hd)).trans ihi)
    have hq_le : q ≤ b := ((Nat.le_of_dvd (by omega) ((dvd_mul_left q p).trans hd)).trans ihi)
    apply three_factors hp hq
    · apply dvd_add _ hd
      by_cases he : p = q
      · subst q
        have hs : p ≤ b.sqrt := Nat.le_sqrt.mpr (hprod.trans ihi)
        simpa [pow_two, hs] using hcover p hp hp_le
      · exact ((Nat.coprime_primes hp hq).mpr he).mul_dvd_of_dvd_of_dvd (hbase p hp hp_le) (hbase q hq hq_le)
    · have hpos : 0 < b ^ 2 := pow_pos (by omega) 2
      omega

-- A squared central binomial estimate retains the factor lost in C(n) ≤ 4^n.
private theorem central_sq (n : ℕ) :
    (3 * n + 1) * Nat.centralBinom n ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (n + 1) ^ 2 by positivity)
    have hs : (3 * (n + 1) + 1) * (2 * (2 * n + 1)) ^ 2 ≤
        (n + 1) ^ 2 * 16 * (3 * n + 1) := by nlinarith
    calc
      _ = (3 * (n + 1) + 1) * ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 := by ring
      _ = (3 * (n + 1) + 1) * (2 * (2 * n + 1)) ^ 2 * Nat.centralBinom n ^ 2 := by
        rw [Nat.succ_mul_centralBinom_succ, mul_pow, ← mul_assoc]
      _ ≤ ((n + 1) ^ 2 * 16 * (3 * n + 1)) * Nat.centralBinom n ^ 2 :=
        Nat.mul_le_mul_right _ hs
      _ ≤ (n + 1) ^ 2 * 16 * 16 ^ n := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ 16]; ring

-- Shift Mathlib's primorial induction by one, using P(1) = 1.
private theorem shifted (n : ℕ) : primorial (n + 1) ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases n.even_or_odd with ⟨m, rfl⟩ | ho
  · rcases m.eq_zero_or_pos with rfl | hm
    · decide
    calc
      _ = primorial (m + 1 + m) := by rw [Nat.add_right_comm]
      _ ≤ primorial (m + 1) * Nat.choose (m + 1 + m) (m + 1) :=
        primorial_add_le m.le_succ
      _ = primorial (m + 1) * Nat.choose (2 * m + 1) m := by
        rw [Nat.choose_symm_add, two_mul, Nat.add_right_comm]
      _ ≤ 4 ^ m * 4 ^ m := Nat.mul_le_mul (ih m (by omega)) (Nat.choose_middle_le_pow m)
      _ = _ := (pow_add 4 m m).symm
  · rcases eq_or_ne n 1 with rfl | hn
    · decide
    rw [primorial_succ hn ho]
    exact primorial_le_four_pow n

private theorem weighted_primorial (b : ℕ) (hb : 2 ≤ b) :
    3 * b * primorial b ^ 2 ≤ 2 * 16 ^ b := by
  let m := (b - 1) / 2
  have h₁ : b ≤ (m + 1) + (m + 1) := by unfold m; omega
  have h₂ : m + (m + 1) ≤ b := by unfold m; omega
  have hp : primorial b ≤ 4 ^ m * Nat.centralBinom (m + 1) := by
    refine (primorial_mono h₁).trans ?_
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact (primorial_add_le (le_refl (m + 1))).trans (Nat.mul_le_mul_right _ (shifted m))
  calc
    _ ≤ 2 * (3 * (m + 1) + 1) * (4 ^ m * Nat.centralBinom (m + 1)) ^ 2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hp 2)
    _ = 2 * 16 ^ m * ((3 * (m + 1) + 1) * Nat.centralBinom (m + 1) ^ 2) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul, show (4 : ℕ) ^ 2 = 16 by decide]
      ring
    _ ≤ 2 * 16 ^ m * 16 ^ (m + 1) := Nat.mul_le_mul_left _ (central_sq _)
    _ ≤ _ := by
      rw [mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h₂)

private theorem weighted_endpoint (b : ℕ) (hb : 2 ≤ b) :
    b * (b ^ 2 + b + primorial b ^ 2) ≤ 16 ^ b := by
  have hcost : 3 * b * (b ^ 2 + b) ≤ 16 ^ b := by
    induction b, hb using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ 16]
      nlinarith [Nat.mul_le_mul_right (k ^ 2) hk]
  nlinarith [weighted_primorial b hb]

theorem sharper (b : ℕ) (hb : 2 ≤ b) :
    ∃ n : ℕ, b * (n + b) ≤ 16 ^ b ∧ ∀ i : ℕ, b.sqrt < i → i ≤ b →
      ¬ (n + i).Prime ∧ ¬ (n + i).IsSemiprime := by
  obtain ⟨n, hn, h⟩ := translated_interval b hb
  refine ⟨n, (Nat.mul_le_mul_left _ hn.le).trans (weighted_endpoint b hb), ?_⟩
  intro i hlo hhi
  have ht := h i hlo hhi
  constructor
  · intro hp
    rw [ArithmeticFunction.cardFactors_apply_prime hp] at ht
    omega
  · intro hs
    have he := hs.2
    omega

open Finset

/-- A carry in k+k forces a carry in either 3k+3k or 2k+k. -/
private theorem carry_dvd (k : ℕ) :
    (2*k).choose k ∣ (6*k).choose (3*k) * (3*k).choose k := by
  have hA : (6*k).choose (3*k) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hB : (3*k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hC : (2*k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  apply (Nat.factorization_le_iff_dvd hC (mul_ne_zero hA hB)).mp
  intro p
  by_cases hp : p.Prime
  · let m := Nat.log p (6*k) + 1
    have H (a b : ℕ) (h : a + b ≤ 6*k) :=
      Nat.factorization_choose' (n := a) (k := b) (b := m) hp
        (lt_of_le_of_lt (Nat.log_mono_right h) (Nat.lt_succ_self _))
    have h₁ := H k k (by omega)
    have h₂ := H (3*k) (3*k) (by omega)
    have h₃ := H (2*k) k (by omega)
    rw [show k + k = 2*k by omega] at h₁
    rw [show 3*k + 3*k = 6*k by omega] at h₂
    rw [show 2*k + k = 3*k by omega] at h₃
    rw [Nat.factorization_mul hA hB, Finsupp.add_apply, h₁, h₂, h₃]
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro i hi
    obtain ⟨hi, hc⟩ := mem_filter.mp hi
    by_cases h : p ^ i ≤ k % p ^ i + 2*k % p ^ i
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi, h⟩))
    · refine mem_union.mpr (.inl (mem_filter.mpr ⟨hi, ?_⟩))
      have hm : 3*k % p ^ i = k % p ^ i + 2*k % p ^ i := by
        rw [show 3*k = k + 2*k by omega, Nat.add_mod, Nat.mod_eq_of_lt (lt_of_not_ge h)]
      rw [hm]
      exact hc.trans (Nat.add_le_add (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

private theorem ratio_le (k : ℕ) :
    16 ^ k * (3*k).choose k ≤ 27 ^ k * (2*k).choose k := by
  have h : 16 ^ k * ((3*k).factorial * k.factorial) ≤ 27 ^ k * (2*k).factorial ^ 2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      have step : 16 * ((3*k+3) * (3*k+2) * (3*k+1) * (k+1)) ≤
          27 * ((2*k+2) * (2*k+1)) ^ 2 := by nlinarith
      rw [Nat.mul_succ 3 k, Nat.mul_succ 2 k, pow_succ 16, pow_succ 27,
        Nat.factorial_succ (3*k+2), Nat.factorial_succ (3*k+1), Nat.factorial_succ (3*k),
        Nat.factorial_succ k, Nat.factorial_succ (2*k+1), Nat.factorial_succ (2*k)]
      convert Nat.mul_le_mul step ih using 1 <;> ring
  apply le_of_mul_le_mul_right _ (show 0 < k.factorial * (2*k).factorial * k.factorial by positivity)
  have h₃ := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3*k by omega)
  have h₂ := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)
  rw [show 3*k-k = 2*k by omega] at h₃
  rw [show 2*k-k = k by omega] at h₂
  rw [← h₃, ← h₂] at h
  rw [← h₂]
  simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using h

/-- Bound the primes in (2k,6k] by the factorial ratio (6k)! k! / ((3k)! (2k)!²). -/
private theorem six_primes (k : ℕ) :
    primorial (6*k) ≤ primorial (2*k) * 108 ^ k := by
  let S := (Ico (2*k+1) (6*k+1)).filter Nat.Prime
  have hs : primorial (6*k) = primorial (2*k) * ∏ p ∈ S, p := by
    have h := primorial_add (2*k) (4*k)
    rw [show 2*k + 4*k = 6*k by omega] at h
    exact h
  have hsmall : (2*k).choose k ∣ (2*k).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hcop : Nat.Coprime (∏ p ∈ S, p) ((2*k).choose k) := by
    apply Nat.Coprime.prod_left
    intro p hp
    rw [mem_filter, mem_Ico] at hp
    exact hp.2.coprime_iff_not_dvd.mpr fun hd =>
      (not_le_of_gt hp.1.1) (hp.2.dvd_factorial.mp (hd.trans hsmall))
  have hbig : (∏ p ∈ S, p) ∣ (6*k).choose (3*k) * (3*k).choose k := by
    apply prod_primes_dvd _ (fun _ h => (mem_filter.mp h).2.prime)
    intro p hp
    rw [mem_filter, mem_Ico] at hp
    by_cases h : 3*k < p
    · exact dvd_mul_of_dvd_left (hp.2.dvd_choose h (by omega) (by omega)) _
    · exact dvd_mul_of_dvd_right (hp.2.dvd_choose (by omega) (by omega) (by omega)) _
  rw [hs]
  apply Nat.mul_le_mul_left
  apply le_of_mul_le_mul_right _ (Nat.choose_pos (show k ≤ 2*k by omega))
  apply le_of_mul_le_mul_left _ (show 0 < 16 ^ k by positivity)
  calc
    _ ≤ 16 ^ k * ((6*k).choose (3*k) * (3*k).choose k) :=
      Nat.mul_le_mul_left _ <| Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
        (hcop.mul_dvd_of_dvd_of_dvd hbig (carry_dvd k))
    _ = (6*k).choose (3*k) * (16 ^ k * (3*k).choose k) := by ring
    _ ≤ 2 ^ (6*k) * (27 ^ k * (2*k).choose k) :=
      Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (ratio_le k)
    _ = _ := by
      rw [pow_mul, ← mul_assoc, ← mul_pow, ← mul_assoc (16^k), ← mul_pow]
      rfl


/-- Use the factorial-ratio estimate twice. The constants satisfy
4² · 108⁴ < 11⁹. The strict inequality leaves room for the translation. -/
private theorem eighteen_endpoint (k : ℕ) (hk : 0 < k) :
    (18*k)^2 + 18*k + primorial (18*k)^2 ≤ 11^(18*k) := by
  have hp : primorial (18*k) + 1 ≤ 11^(9*k) := by
    apply Nat.succ_le_of_lt
    calc
      primorial (18*k) ≤ primorial (6*k) * 108^(3*k) := by
        simpa only [show 6*(3*k) = 18*k by omega, show 2*(3*k) = 6*k by omega]
          using six_primes (3*k)
      _ ≤ primorial (2*k) * 108^k * 108^(3*k) :=
        Nat.mul_le_mul_right _ (six_primes k)
      _ < 4^(2*k) * 108^k * 108^(3*k) := by
        exact Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right (primorial_lt_four_pow _ (by omega))
            (by positivity)) (by positivity)
      _ = (4^2 * 108^4)^k := by
        rw [mul_assoc, ← pow_add, show k + 3*k = 4*k by omega, pow_mul, pow_mul 108, mul_pow]
      _ ≤ 11^(9*k) := by
        rw [pow_mul 11]
        exact Nat.pow_le_pow_left (by decide) _
  have hpoly : ∀ m : ℕ, (18*m)^2 + 18*m + 1 ≤ 11^(9*m) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.mul_succ 9, pow_add]
      nlinarith
  calc
    _ ≤ (primorial (18*k) + 1) * 11^(9*k) := by
      nlinarith [hpoly k, Nat.mul_le_mul_left (primorial (18*k)) hp]
    _ ≤ 11^(9*k) * 11^(9*k) := Nat.mul_le_mul_right _ hp
    _ = _ := by rw [← pow_add, show 9*k+9*k = 18*k by omega]

theorem logarithmic (x : ℕ) :
    let b := 18 * (Nat.log 11 x / 18)
    b - b.sqrt ≤ bound x := by
  let k := Nat.log 11 x / 18
  change 18*k - (18*k).sqrt ≤ bound x
  by_cases hk : k = 0
  · simp [hk]
  have hx : x ≠ 0 := by
    rintro rfl
    simp [k] at hk
  have hpow : 11^(18*k) ≤ x :=
    (Nat.pow_le_pow_right (by decide : 0 < 11) (by unfold k; omega : 18*k ≤ Nat.log 11 x)).trans
      (Nat.pow_log_le_self _ hx)
  obtain ⟨n, hn, h⟩ := translated_interval (18*k) (by omega)
  apply GapMask.from_block (n := n) (hn.le.trans ((eighteen_endpoint k (by omega)).trans hpow))
  intro i hi hj
  have ht := h i hi hj
  constructor
  · intro hp
    rw [ArithmeticFunction.cardFactors_apply_prime hp] at ht
    omega
  · intro hs
    have he := hs.2
    omega

end GapCRT

theorem OMA.solution : type_of% @OMA.S_mo_233042.main := by
  refine ⟨GapMask.sharp, ?_, GapCRT.logarithmic⟩
  intro b x hb hx
  obtain ⟨n, hn, h⟩ := GapCRT.sharper b hb
  exact GapMask.from_block (n := n) (Nat.le_of_mul_le_mul_left
    (hn.trans hx) (by omega : 0 < b)) h

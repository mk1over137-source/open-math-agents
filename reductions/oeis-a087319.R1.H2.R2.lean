import OMAReductions.R_oeis_a087319_R1

-- Reduction oeis-a087319.R1.H2.R2 of step oeis-a087319.R1.H2
-- Credit: @JasonZhu314

/-!
Write k = 2^s m with m odd. At an even base a = n^(2^s), an odd multiplier
m > 1 introduces a new prime. A divisor count of 6 or 10 forces a+1 to be a
prime power, so two successive nontrivial odd multipliers are impossible.
Descent excludes a square quotient. The remaining prime valuations force
m = a+1 for divisor count 6, and exclude divisor count 10 for n = 48.
The odd base 55 has five explicit divisors when m > 1.
-/

namespace OMA.R_oeis_a087319_R1_H2_R2

open OMA.S_oeis_a087319

/-- Generalized Fermat exponents. -/
def H1 : Prop :=
  ∀ n ∈ ({12, 20, 28, 48, 50, 52, 55} : Finset ℕ), ∀ s : ℕ,
    tau (n ^ (2 ^ s) + 1) ≠ tau n

/-- The only possible odd multiplier is the prime one more than the powered base.
In this case a counterexample would require the cofactor after its square to be prime. -/
def H2 : Prop :=
  ∀ n ∈ ({12, 20, 28, 50, 52} : Finset ℕ), ∀ s : ℕ,
    let a := n ^ (2 ^ s)
    (a + 1).Prime → ¬ ((a ^ (a + 1) + 1) / (a + 1) ^ 2).Prime

/-- Descent for (a+1)y² - ax² = 1. Its positive x-coordinate is always odd. -/
lemma pell {a : ℕ} (ha : 0 < a) (x y : ℕ) (hx : Even x)
    (he : a * x ^ 2 + 1 = (a + 1) * y ^ 2) : False := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    have hy : 0 < y := by
      by_contra! h
      have : y = 0 := by omega
      simp [this] at he
    have hxy : y < x := by
      by_contra! h
      have h1 : x ≤ 1 := by
        nlinarith [Nat.mul_le_mul_left a (Nat.pow_le_pow_left h 2)]
      rw [Nat.even_iff] at hx
      have : x = 0 := by omega
      subst x
      nlinarith [Nat.mul_le_mul_left (a+1) (show 1 ≤ y ^ 2 by exact Nat.pow_pos hy)]
    have hle : a * x < (a + 1) * y := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_right y h, Nat.mul_le_mul_left (a*x) hxy.le]
    let u : ℤ := (2 * (a : ℤ) + 1) * x - 2 * (a + 1) * y
    let v : ℤ := (2 * (a : ℤ) + 1) * y - 2 * a * x
    have hi : (a : ℤ) * x ^ 2 + 1 = (a + 1) * y ^ 2 := by exact_mod_cast he
    have hi' : (a : ℤ) * u ^ 2 + 1 = (a + 1) * v ^ 2 := by
      dsimp [u, v]
      linear_combination hi
    have hl : (a : ℤ) * x < (a + 1) * y := by exact_mod_cast hle
    have hr : ((a : ℤ) + 1) * y < (a + 1) * x := by
      exact_mod_cast Nat.mul_lt_mul_of_pos_left hxy (Nat.succ_pos a)
    have hu : u = x + 2 * ((a : ℤ) * x - (a + 1) * y) := by dsimp [u]; ring
    have hlt : u.natAbs < x := by
      rw [show ((a : ℤ) + 1) * x = a * (x : ℤ) + x by ring] at hr
      omega
    refine ih u.natAbs hlt v.natAbs ?_ ?_
    · rw [Nat.even_iff] at hx ⊢
      omega
    · rw [← sq_abs u, ← sq_abs v, ← Int.natCast_natAbs, ← Int.natCast_natAbs] at hi'
      exact_mod_cast hi'

private lemma nonsquare {a m : ℕ} (ha : 0 < a) (he : Even a)
    (hm : Odd m) (hl : 1 < m) (y : ℕ) (h : a ^ m + 1 = (a + 1) * y ^ 2) : False := by
  obtain ⟨r, rfl⟩ := hm
  apply pell ha (a ^ r) y (he.pow_of_ne_zero (by omega))
  rw [pow_succ, mul_comm 2, pow_mul] at h
  simpa only [mul_comm a] using h

private lemma lift {a p m : ℕ} (he : Even a) (hp : p.Prime) (hd : p ∣ a + 1)
    (hm : Odd m) :
    (a ^ m + 1).factorization p = (a + 1).factorization p + m.factorization p := by
  have ho : Odd p := by
    apply Nat.not_even_iff_odd.mp
    intro h
    have h2 := h.two_dvd.trans hd
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right he.two_dvd).mp h2)
  have hn : ¬ p ∣ a := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  let _ : Fact p.Prime := ⟨hp⟩
  simp only [Nat.factorization_def _ hp]
  simpa only [one_pow] using padicValNat.pow_add_pow ho hd hn hm

/-- The old prime factors together can contribute at most (a+1)m. -/
private lemma fresh {a m : ℕ} (ha : 4 ≤ a) (he : Even a) (hm : Odd m) (hl : 1 < m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ m + 1 ∧ ¬ p ∣ a + 1 := by
  by_contra! h
  have hd : a ^ m + 1 ∣ (a + 1) * m := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by positivity),
      Nat.factorization_mul (by omega) (by omega), Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    · by_cases hd : p ∣ a ^ m + 1
      · exact le_of_eq (lift he hp (h p hp hd) hm)
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _
  have hg : ∀ t : ℕ, 2 ≤ t → (a + 1) * t < a ^ t + 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => nlinarith
    | succ t ht ih =>
      rw [pow_succ]
      have hu : (a+1) * t ≤ a ^ t := by omega
      nlinarith [Nat.mul_le_mul ha hu,
        Nat.mul_le_mul_left (a+1) ht]
  exact (hg m hl).not_ge (Nat.le_of_dvd (by positivity) hd)

private lemma split_prime {N p : ℕ} (hn : N ≠ 0) (hp : p.Prime) (hd : p ∣ N) :
    ∃ i z : ℕ, 0 < i ∧ 0 < z ∧ N = p ^ i * z ∧ tau N = (i + 1) * tau z := by
  have hi : N.factorization p ≠ 0 := by
    simp [Ne, Nat.factorization_eq_zero_iff, hp, hd, hn]
  refine ⟨N.factorization p, N / p ^ N.factorization p, by omega,
    Nat.ordCompl_pos p hn, (Nat.ordProj_mul_ordCompl_eq_self N p).symm, ?_⟩
  have h := ((Nat.coprime_ordCompl hp hn).pow_left (N.factorization p)).card_divisors_mul
  rw [Nat.ordProj_mul_ordCompl_eq_self, Nat.divisors_prime_pow hp, Finset.card_map,
    Finset.card_range] at h
  exact h

private lemma prime_tau {z : ℕ} (hz : 1 < z) (ht : (tau z).Prime) :
    ∃ p : ℕ, p.Prime ∧ z = p ^ (tau z - 1) := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hz.ne'
  obtain ⟨i, w, hi, _, he, ht'⟩ := split_prime (by omega : z ≠ 0) hp hd
  have hi' := (ht.dvd_iff_eq (show i+1 ≠ 1 by omega)).mp
    (show i+1 ∣ tau z from ⟨tau w, ht'⟩)
  have hw : tau w = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < i+1 by omega)
    rw [mul_one, ← ht', hi']
  rw [(Nat.divisors_card_eq_one_iff w).mp hw, mul_one] at he
  exact ⟨p, hp, by rw [hi', Nat.add_sub_cancel]; exact he⟩

private lemma small_product {i t : ℕ} (hi : 0 < i) (ht : 1 < t)
    (h : (i + 1) * t = 6 ∨ (i + 1) * t = 10) :
    (i = 1 ∧ (t = 3 ∨ t = 5)) ∨ ((i = 2 ∨ i = 4) ∧ t = 2) := by
  have hu : i ≤ 4 := by nlinarith [show (i+1)*t ≤ 10 by omega]
  interval_cases i <;> omega

/-- A fresh prime and a divisor count of six or ten force the old part to
be a power of just one prime. The Pell lemma excludes an even fresh exponent. -/
private lemma shape {a m : ℕ} (ha : 4 ≤ a) (he : Even a) (hm : Odd m) (hl : 1 < m)
    (ht : tau (a ^ m + 1) = 6 ∨ tau (a ^ m + 1) = 10) :
    ∃ p q d j : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      a + 1 = p ^ d ∧ a ^ m + 1 = p ^ j * q ∧ tau (a ^ m + 1) = 2 * (j + 1) ∧
      j = d + m.factorization p := by
  obtain ⟨q, hq, hd, hq'⟩ := fresh ha he hm hl
  obtain ⟨i, z, hi, hz, hn, hc⟩ := split_prime (by omega : a^m+1 ≠ 0) hq hd
  have hdiv : a + 1 ∣ a ^ m + 1 := by simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow a 1
  rw [hn] at hdiv
  have hdz := ((hq.coprime_iff_not_dvd.mpr hq').pow_left i).symm.dvd_of_dvd_mul_left hdiv
  have hz' : 1 < z := lt_of_lt_of_le (by omega : 1 < a+1) (Nat.le_of_dvd hz hdz)
  have ht' : 1 < tau z := by
    have h0 : 0 < z.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hz.ne'⟩
    have h1 := mt (Nat.divisors_card_eq_one_iff z).mp hz'.ne'
    unfold tau
    omega
  rw [hc] at ht
  have hcases := small_product hi ht' ht
  have hprim : (tau z).Prime := by
    rcases (by omega : tau z = 2 ∨ tau z = 3 ∨ tau z = 5) with h|h|h <;> rw [h] <;> decide
  obtain ⟨p, hp, heq⟩ := prime_tau hz' hprim
  rw [heq] at hdz
  obtain ⟨d, hd', ha'⟩ := (Nat.dvd_prime_pow hp).mp hdz
  have hdp : p ∣ a + 1 := by
    have hne : d ≠ 0 := by intro h; rw [h, pow_zero] at ha'; omega
    rw [ha']
    exact dvd_pow_self p hne
  have hpq : p ≠ q := by rintro rfl; contradiction
  have hi' : i = 1 := by
    rcases hcases with h | ⟨h, ht2⟩
    · exact h.1
    · rw [ht2] at hd' heq
      have hez : z = a + 1 := by
        have hd1 : d = 1 := by
          by_contra h
          have : d = 0 := by omega
          rw [this, pow_zero] at ha'
          omega
        rw [ha', hd1, heq]
      rw [hez, mul_comm] at hn
      rcases h with rfl | rfl
      · exact (nonsquare (by omega) he hm hl q hn).elim
      · rw [show q ^ 4 = (q ^ 2) ^ 2 by ring] at hn
        exact (nonsquare (by omega) he hm hl (q^2) hn).elim
  rw [hi', pow_one, heq, mul_comm] at hn
  refine ⟨p, q, d, tau z - 1, hp, hq, hpq, ?_, hn, ?_, ?_⟩
  · exact ha'
  · rw [hc, hi', Nat.sub_add_cancel (show 1 ≤ tau z by omega)]
  · have h := lift he hp hdp hm
    rw [hn, ha', Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
      Finsupp.add_apply, hp.factorization_pow, hp.factorization_pow,
      Finsupp.single_eq_same, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq),
      add_zero] at h
    exact h

private lemma odd_part_prime {a m : ℕ} (ha : 4 ≤ a) (he : Even a) (hm : Odd m) (hl : 1 < m)
    (ht : tau (a ^ m + 1) = 6 ∨ tau (a ^ m + 1) = 10) : m.Prime := by
  by_contra h
  obtain ⟨u, hd, hu, hlt⟩ := (Nat.not_prime_iff_exists_dvd_lt hl).mp h
  obtain ⟨v, rfl⟩ := hd
  have hv : 1 < v := by
    by_contra! h
    exact hlt.not_ge (by simpa using Nat.mul_le_mul_left u h)
  have ho := Nat.not_even_iff_odd.mpr hm
  rw [Nat.even_mul, not_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at ho
  have hd : a + 1 ∣ a ^ u + 1 := by
    simpa only [one_pow] using ho.1.nat_add_dvd_pow_add_pow a 1
  rw [pow_mul] at ht
  have hu' : u ≠ 0 := by omega
  obtain ⟨p, _, d, _, hp, _, _, hpw, _⟩ :=
    shape (ha.trans (Nat.le_self_pow hu' a)) (he.pow_of_ne_zero hu') ho.2 hv ht
  obtain ⟨r, hr, hr1, hr2⟩ := fresh ha he ho.1 hu
  rw [hpw] at hr1 hd
  have hrp := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hr1)
  obtain ⟨l, _, hl'⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hne : l ≠ 0 := by intro h; rw [h, pow_zero] at hl'; omega
  apply hr2
  rw [hl', hrp]
  exact dvd_pow_self p hne

private lemma no_square_succ (x y : ℕ) (hx : 0 < x) : x ^ 2 + 1 ≠ y ^ 2 := by
  rcases le_or_gt y x with h | h
  · have := Nat.pow_le_pow_left h 2
    omega
  · have := Nat.pow_le_pow_left (show x + 1 ≤ y by omega) 2
    nlinarith

private lemma ordinary {n : ℕ} (hn : n ∈ ({12, 20, 28, 50, 52} : Finset ℕ))
    (s y : ℕ) : n ^ (2 ^ s) + 1 ≠ y ^ 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  cases s with
  | zero =>
    rw [pow_zero, pow_one]
    intro he
    have h : y ≤ 7 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 8 ≤ y by omega) 2
      omega
    interval_cases y <;> norm_num at he <;> omega
  | succ s =>
    rw [pow_succ, pow_mul]
    exact no_square_succ _ _ (Nat.pow_pos (by omega))

/-- At 48 the old exponent would have to be three or four. For a positive
index, reduction modulo seven rules out a cube and consecutive squares rule out
a fourth power. -/
private lemma special (s y : ℕ) :
    48 ^ (2 ^ s) + 1 ≠ y ^ 3 ∧ 48 ^ (2 ^ s) + 1 ≠ y ^ 4 := by
  cases s with
  | zero =>
    by_cases h : y ≤ 3
    · interval_cases y <;> norm_num
    · have h3 := Nat.pow_le_pow_left (show 4 ≤ y by omega) 3
      have h4 := Nat.pow_le_pow_left (show 4 ≤ y by omega) 4
      norm_num at h3 h4 ⊢
      omega
  | succ s =>
    constructor
    · have hmod : 48 ^ (2 ^ (s+1)) % 7 = 1 := by
        rw [pow_succ', pow_mul, Nat.pow_mod]
        norm_num
      intro h
      have h3 : y ^ 3 % 7 = 2 := by rw [← h, Nat.add_mod, hmod]
      rw [Nat.pow_mod] at h3
      have hb : y % 7 < 7 := Nat.mod_lt _ (by decide)
      interval_cases y % 7 <;> norm_num at h3
    · rw [pow_succ, pow_mul, show y ^ 4 = (y ^ 2) ^ 2 by ring]
      exact no_square_succ _ _ (by positivity)

private lemma odd_base {a m : ℕ} (ha : 55 ≤ a) (ho : Odd a) (hm : Odd m) (hl : 1 < m) :
    5 ≤ tau (a ^ m + 1) := by
  obtain ⟨w, hw⟩ := ho
  have hd : a + 1 ∣ a ^ m + 1 := by
    simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow a 1
  have hs : a + 1 = 2 * (w + 1) := by omega
  have hu : 2 ∣ a + 1 := ⟨_, hs⟩
  have hv : w + 1 ∣ a + 1 := by rw [hs]; exact Nat.dvd_mul_left _ _
  have hg : a < a ^ m := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (by omega : 1 < a) hl
  let S : Finset ℕ := {1, 2, w+1, a+1, a^m+1}
  have hcard : S.card = 5 := by
    unfold S
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
      Finset.card_singleton]
  rw [← hcard]
  apply Finset.card_le_card
  intro b hb
  rw [Nat.mem_divisors]
  refine ⟨?_, by omega⟩
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact one_dvd _
  · exact hu.trans hd
  · exact hv.trans hd
  · exact hd
  · exact dvd_refl _

private lemma even_base (h₂ : H2) {n s m : ℕ}
    (hn : n ∈ ({12, 20, 28, 48, 50, 52} : Finset ℕ)) (hm : Odd m) (hl : 1 < m) :
    tau ((n ^ (2 ^ s)) ^ m + 1) ≠ tau n := by
  have hdata : 4 ≤ n ∧ Even n ∧ (tau n = 6 ∨ tau n = 10) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Nat.even_iff] <;> decide
  intro ht
  have ha := hdata.1.trans (Nat.le_self_pow (by positivity : 2 ^ s ≠ 0) n)
  have he := hdata.2.1.pow_of_ne_zero (by positivity : 2 ^ s ≠ 0)
  have hc : tau ((n ^ (2 ^ s)) ^ m + 1) = 6 ∨ tau ((n ^ (2 ^ s)) ^ m + 1) = 10 := by
    rw [ht]
    exact hdata.2.2
  have hmp := odd_part_prime ha he hm hl hc
  obtain ⟨p, q, d, j, hp, hq, _, hd, hN, hτ, hj⟩ := shape ha he hm hl hc
  rw [ht] at hτ
  have hv : m.factorization p = 0 ∨ m.factorization p = 1 := by
    by_cases h : p = m
    · rw [h, hmp.factorization_self]; exact Or.inr rfl
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd
        (mt (Nat.prime_dvd_prime_iff_eq hp hmp).mp h))
  by_cases h48 : n = 48
  · subst n
    rw [show tau 48 = 10 by decide] at hτ
    rcases (by omega : d = 3 ∨ d = 4) with rfl | rfl
    · exact (special s p).1 hd
    · exact (special s p).2 hd
  have hset : n ∈ ({12, 20, 28, 50, 52} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
    omega
  have h6 : tau n = 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hset
    rcases hset with rfl | rfl | rfl | rfl | rfl <;> decide
  have hj2 : j = 2 := by omega
  have hd1 : d = 1 := by
    by_contra h
    have hd2 : d = 2 := by omega
    rw [hd2] at hd
    exact ordinary hset s p hd
  rw [hd1, pow_one] at hd
  have hpm : p = m := by
    by_contra h
    have := Nat.factorization_eq_zero_of_not_dvd
      (mt (Nat.prime_dvd_prime_iff_eq hp hmp).mp h)
    omega
  specialize h₂ n hset s
  dsimp only at h₂
  rw [hd] at h₂
  apply h₂ hp
  rw [← hpm] at hN
  rw [hN, hj2, Nat.mul_div_cancel_left q (show 0 < p ^ 2 from Nat.pow_pos hp.pos)]
  exact hq

theorem main : H1 → H2 → OMA.R_oeis_a087319_R1.H2 := by
  intro h₁ h₂ n hn k
  by_cases hk : k = 0
  · subst k
    rw [pow_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨s, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk
  by_cases h : m = 1
  · rw [h, mul_one]
    exact h₁ n hn s
  have hl : 1 < m := by have := hm.pos; omega
  rw [pow_mul]
  by_cases h55 : n = 55
  · subst n
    have ha := Nat.le_self_pow (by positivity : 2 ^ s ≠ 0) 55
    have h5 := odd_base ha (show Odd 55 from ⟨27, rfl⟩).pow hm hl
    rw [show tau 55 = 4 by decide]
    omega
  apply even_base h₂ _ hm hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
  omega

end OMA.R_oeis_a087319_R1_H2_R2

import OMAReductions.R_mo_461569_R3

-- Reduction mo-461569.R3.H2.R2 of step mo-461569.R3.H2
-- Credit: @MonMothma1ABY

/-!
The source https://mathoverflow.net/questions/461569 suggests stretching a
decimal gap. Here we classify every solution admitting such a gap, irrespective
of the cutoff. Write s for decimal digit sum. The three blocks contribute
s(A²) + s(2AB) + s(B²) = 9. After removing trailing zeros the square contributions
are 1, 4 or 7 modulo the budget. The only way for both to exceed one would be
4 + 1 + 4, impossible by divisibility by 5. For the remaining block x the delicate
case s(x²) = s(2x) = 4 is settled by the two leading digits of x².

Outside these separated cases and multiples of ten, a root digit sum of three
already gives the family with two powers of ten. The two remaining overlap
statements below are open.
-/

namespace OMA.R_mo_461569_R3_H2_R2

private lemma peel (n : ℕ) :
    (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  by_cases h : n = 0
  · subst n; decide
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons]

private lemma empty_sum {n : ℕ} (h : (Nat.digits 10 n).sum = 0) : n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hn
    rw [peel n] at h
    have hq := ih (n / 10) (Nat.div_lt_self (by omega) (by decide)) (by omega)
    omega

private lemma one_unit {n : ℕ} (u : n % 10 ≠ 0) (h : (Nat.digits 10 n).sum = 1) :
    n = 1 := by
  rw [peel] at h
  have := empty_sum (n := n / 10) (by omega)
  omega

private lemma one_pow {n : ℕ} (h : (Nat.digits 10 n).sum = 1) : ∃ a : ℕ, n = 10 ^ a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases u : n % 10 = 0
    · have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      rw [peel n] at h
      obtain ⟨a, ha⟩ := ih (n / 10) (Nat.div_lt_self hn (by decide)) (by omega)
      exact ⟨a + 1, by rw [pow_succ]; omega⟩
    · exact ⟨0, one_unit u h⟩

private lemma pair_pow {n : ℕ} (h : (Nat.digits 10 n).sum = 2) :
    ∃ a b : ℕ, b ≤ a ∧ n = 10 ^ a + 10 ^ b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    rw [peel n] at h
    rcases (show n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 by omega) with u | u | u
    · obtain ⟨a, b, hba, he⟩ := ih (n / 10) (Nat.div_lt_self hn (by decide)) (by omega)
      exact ⟨a + 1, b + 1, by omega, by rw [pow_succ, pow_succ]; omega⟩
    · obtain ⟨a, ha⟩ := one_pow (n := n / 10) (by omega)
      exact ⟨a + 1, 0, Nat.zero_le _, by rw [pow_succ, pow_zero]; omega⟩
    · have := empty_sum (n := n / 10) (by omega)
      exact ⟨0, 0, le_rfl, by rw [pow_zero]; omega⟩

private lemma triple {n : ℕ} (u : n % 10 ≠ 0) (h : (Nat.digits 10 n).sum = 3) :
    ∃ a b : ℕ, b ≤ a ∧ n = 10 ^ a + 10 ^ b + 1 := by
  rw [peel n] at h
  rcases (show n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 by omega) with e | e | e
  · obtain ⟨a, b, hba, he⟩ := pair_pow (n := n / 10) (by omega)
    exact ⟨a + 1, b + 1, by omega, by rw [pow_succ, pow_succ]; omega⟩
  · obtain ⟨a, ha⟩ := one_pow (n := n / 10) (by omega)
    exact ⟨a + 1, 0, Nat.zero_le _, by rw [pow_succ, pow_zero]; omega⟩
  · have := empty_sum (n := n / 10) (by omega)
    exact ⟨0, 0, le_rfl, by rw [pow_zero]; omega⟩

-- The parent R3 uses the same padding identity in its private block lemma.
private lemma blocks {k x y : ℕ} (hx : x < 10 ^ k) (hy : 0 < y) :
    (Nat.digits 10 (x + 10 ^ k * y)).sum =
      (Nat.digits 10 x).sum + (Nat.digits 10 y).sum := by
  have hl : (Nat.digits 10 x).length ≤ k :=
    le_of_not_gt fun h => hx.not_ge ((Nat.lt_digits_length_iff (by decide : 1 < 10) x).mp h)
  have hp := Nat.digits_append_zeroes_append_digits
    (k := k - (Nat.digits 10 x).length) (n := x) (by decide : 1 < 10) hy
  rw [Nat.add_sub_of_le hl] at hp
  rw [← hp]
  simp

private lemma sq_unit {x : ℕ} (u : x % 10 ≠ 0) : x ^ 2 % 10 ≠ 0 := by
  rw [Nat.pow_mod]
  have h : x % 10 < 10 := Nat.mod_lt _ (by decide)
  interval_cases x % 10 <;> first | contradiction | decide

private lemma sq_budget {x : ℕ} (u : x % 10 ≠ 0) (small : (Nat.digits 10 (x ^ 2)).sum < 9) :
    x = 1 ∨ (Nat.digits 10 (x ^ 2)).sum = 4 ∨ (Nat.digits 10 (x ^ 2)).sum = 7 := by
  have hpos := peel (x ^ 2)
  have hlast := sq_unit u
  have h : x ^ 2 % 9 = (Nat.digits 10 (x ^ 2)).sum :=
    Eq.trans (show x ^ 2 % 9 = (Nat.digits 10 (x ^ 2)).sum % 9 from
      Nat.modEq_nine_digits_sum _) (Nat.mod_eq_of_lt small)
  have hmod : x ^ 2 % 9 = 0 ∨ x ^ 2 % 9 = 1 ∨ x ^ 2 % 9 = 4 ∨ x ^ 2 % 9 = 7 := by
    rw [Nat.pow_mod]
    have hr : x % 9 < 9 := Nat.mod_lt _ (by decide)
    interval_cases x % 9 <;> decide
  by_cases s : (Nat.digits 10 (x ^ 2)).sum = 1
  · have := one_unit hlast s
    left
    nlinarith
  omega

private lemma four_last {x : ℕ} (u : x % 10 ≠ 0)
    (h : (Nat.digits 10 (x ^ 2)).sum = 4) : x % 5 ≠ 0 := by
  have hle := peel (x ^ 2)
  by_contra hm
  have hf : x % 10 = 5 := by omega
  rw [Nat.pow_mod x 2 10, hf] at hle
  norm_num at hle
  omega

private lemma unit_factor {a b : ℕ} (u : a % 10 ≠ 0) (v : b % 10 ≠ 0)
    (h : (Nat.digits 10 (a ^ 2)).sum + (Nat.digits 10 (2 * a * b)).sum +
      (Nat.digits 10 (b ^ 2)).sum = 9) : a = 1 ∨ b = 1 := by
  have hm : (Nat.digits 10 (2 * a * b)).sum ≠ 0 := by
    intro he
    have := empty_sum he
    have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    exact (by positivity : 0 < 2 * a * b).ne' this
  rcases sq_budget u (by omega) with rfl | ha | ha
  · exact Or.inl rfl
  · rcases sq_budget v (by omega) with rfl | hb | hb
    · exact Or.inr rfl
    · have hu := four_last u ha
      have hv := four_last v hb
      have h5 : ¬ 5 ∣ 2 * a * b := by
        simp only [Nat.Prime.dvd_mul (by decide : Nat.Prime 5), Nat.dvd_iff_mod_eq_zero]
        omega
      have h10 : 2 * a * b % 10 ≠ 0 := by
        rw [Ne, ← Nat.dvd_iff_mod_eq_zero]
        exact fun hh => h5 (dvd_trans (by decide : 5 ∣ 10) hh)
      have he := one_unit h10 (by omega)
      rw [mul_assoc] at he
      omega
    · omega
  · rcases sq_budget v (by omega) with rfl | hb | hb
    · exact Or.inr rfl
    · omega
    · omega

/-- Distinct nonzero positions above the units digit of 2x would put the
first two digits of the square between 25 and 31. Only 30 leaves room for
a nonzero final digit, and the gap between the positions excludes 30...01. -/
private lemma distinct_positions {x p q : ℕ} (qp : q < p)
    (hx : x = 1 + 5 * 10 ^ p + 5 * 10 ^ q) (u : x % 10 ≠ 0)
    (hs : (Nat.digits 10 (x ^ 2)).sum = 4) : False := by
  let T := 10 ^ p
  let L := 10 ^ q
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by decide)
  have ht : 10 * L ≤ T := by
    change 10 * 10 ^ q ≤ 10 ^ p
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) qp
  change x = 1 + 5 * T + 5 * L at hx
  have lo : 25 * T ^ 2 ≤ x ^ 2 := by
    nlinarith [Nat.pow_le_pow_left (show 5 * T ≤ x by omega) 2]
  have hi : x ^ 2 < 32 * T ^ 2 := by
    have hT : 0 < T := by omega
    nlinarith [Nat.pow_le_pow_left (show 10 * x ≤ 56 * T by omega) 2,
      show 0 < T ^ 2 by positivity]
  let z := 10 ^ (p + p)
  have hz : z = T ^ 2 := by simp [z, T, pow_add, sq]
  rw [← hz] at lo hi
  have zp : 0 < z := by unfold z; positivity
  let y := x ^ 2 / z
  let r := x ^ 2 % z
  have hr : r < z := Nat.mod_lt _ zp
  have dec : r + z * y = x ^ 2 := Nat.mod_add_div _ _
  have ylo : 25 ≤ y := (Nat.le_div_iff_mul_le zp).2 lo
  have yhi : y < 32 := (Nat.div_lt_iff_lt_mul zp).2 hi
  have ru : r % 10 ≠ 0 := by
    have dz : 10 ∣ z := dvd_pow_self _ (by omega : p + p ≠ 0)
    intro h
    apply sq_unit u
    rw [← dec]
    exact Nat.mod_eq_zero_of_dvd (dvd_add (Nat.dvd_of_mod_eq_zero h) (dvd_mul_of_dvd_left dz _))
  have splitSum := blocks (k := p + p) (x := r) (y := y) hr (by omega)
  change (Nat.digits 10 (r + z * y)).sum = _ at splitSum
  rw [dec, hs] at splitSum
  have rpos := peel r
  have hy : y = 30 ∧ (Nat.digits 10 r).sum = 1 := by
    have : (Nat.digits 10 y).sum ≤ 3 := by omega
    have hy' : ∀ i : ℕ, 25 ≤ i → i < 32 → (Nat.digits 10 i).sum ≤ 3 →
        i = 30 ∧ (Nat.digits 10 i).sum = 3 := by
      intro i ha hb
      interval_cases i <;> decide
    have h := hy' y ylo yhi this
    omega
  rw [one_unit ru hy.2, hy.1, hz] at dec
  by_cases near : q + 1 = p
  · have t : T = 10 * L := by unfold T L; rw [← near, pow_succ']
    rw [t] at hx dec
    rw [hx] at dec
    nlinarith
  · have far : 100 * L ≤ T := by
      change 100 * 10 ^ q ≤ 10 ^ p
      have h := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (by omega : q + 2 ≤ p)
      rw [pow_add] at h
      simpa [mul_comm] using h
    nlinarith [Nat.pow_le_pow_left (show 10 * x ≤ 51 * T by omega) 2]

private lemma partner {x : ℕ} (u : x % 10 ≠ 0)
    (h : (Nat.digits 10 (x ^ 2)).sum + (Nat.digits 10 (2 * x)).sum = 8) :
    x = 2 ∨ x = 5 ∨ ∃ a : ℕ, x = 10 ^ a + 1 := by
  have d := peel (2 * x)
  rcases sq_budget u (by omega) with rfl | hs | hs
  · exfalso; revert h; decide
  · have last := four_last u hs
    rcases (show 2 * x % 10 = 2 ∨ 2 * x % 10 = 4 by omega) with h2 | h4
    · obtain ⟨p, q, le, eq⟩ := pair_pow (n := 2 * x / 10) (by omega)
      have hx : x = 1 + 5 * 10 ^ p + 5 * 10 ^ q := by omega
      rcases le.eq_or_lt with he | hl
      · right; right
        exact ⟨p + 1, by rw [he] at hx; rw [pow_succ]; omega⟩
      · exact (distinct_positions hl hx u hs).elim
    · have := empty_sum (n := 2 * x / 10) (by omega)
      omega
  · have he : 2 * x % 10 = 0 := by omega
    have hunit : (2 * x / 10) % 10 ≠ 0 := by omega
    have := one_unit hunit (by omega)
    omega

/-- The three non-overlapping square blocks can be classified at all sizes.
In particular no counterexample can be obtained by widening such a gap. -/
lemma separated {n A B k : ℕ} (u : n % 10 ≠ 0) (hs : (Nat.digits 10 (n ^ 2)).sum = 9)
    (ha : 0 < A) (hb : 0 < B) (he : n = 10 ^ k * A + B)
    (hlo : B ^ 2 < 10 ^ k) (hmid : 2 * A * B < 10 ^ k) :
    (∃ a b : ℕ, b ≤ a ∧ n = 10 ^ a + 10 ^ b + 1) ∨
      (∃ a : ℕ, n = 5 * 10 ^ a + 1) ∨ (∃ a : ℕ, n = 10 ^ a + 5) := by
  obtain ⟨e, a, ua, hA⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' 10 (by decide)
  have ua' : a % 10 ≠ 0 := fun h => ua (Nat.dvd_of_mod_eq_zero h)
  have pa : 0 < a := by omega
  let t := k + e
  have base : 10 ^ k ≤ (10 : ℕ) ^ t := Nat.pow_le_pow_right (by decide) (by unfold t; omega)
  have eq : n = 10 ^ t * a + B := by rw [he, hA, show t = k + e from rfl, pow_add, mul_assoc]
  have hbt := hlo.trans_le base
  have ht : t ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hbt
    have : 0 < B ^ 2 := by positivity
    omega
  have ub : B % 10 ≠ 0 := by
    intro h
    apply u
    rw [eq]
    exact Nat.mod_eq_zero_of_dvd (dvd_add
      (dvd_mul_of_dvd_left (dvd_pow_self _ ht) a) (Nat.dvd_of_mod_eq_zero h))
  have le : a ≤ A := by
    rw [hA]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hmt : 2 * a * B < 10 ^ t :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 le)) (hmid.trans_le base)
  have expand : n ^ 2 = B ^ 2 + 10 ^ t * (2 * a * B + 10 ^ t * a ^ 2) := by
    rw [eq]
    ring
  rw [expand, blocks hbt (by positivity), blocks hmt (by positivity)] at hs
  rcases unit_factor ua' ub (by omega) with rfl | rfl
  · rw [mul_one] at eq
    rw [show (Nat.digits 10 (1 ^ 2)).sum = 1 by decide, mul_one] at hs
    rcases partner ub (by omega) with rfl | rfl | ⟨b, heB⟩
    · exact Or.inl ⟨t, 0, Nat.zero_le _, by rw [pow_zero]; omega⟩
    · exact Or.inr (Or.inr ⟨t, eq⟩)
    · rcases le_total b t with h | h
      · exact Or.inl ⟨t, b, h, by omega⟩
      · exact Or.inl ⟨b, t, h, by omega⟩
  · rw [show (Nat.digits 10 (1 ^ 2)).sum = 1 by decide, mul_one] at hs
    rcases partner ua' (by omega) with rfl | rfl | ⟨b, hea⟩
    · exact Or.inl ⟨t, t, le_rfl, by omega⟩
    · exact Or.inr (Or.inl ⟨t, by omega⟩)
    · exact Or.inl ⟨t + b, t, by omega, by rw [eq, hea, pow_add]; ring⟩

/-- The first possible root digit sum above three. -/
def H1 : Prop :=
  ∀ n : ℕ, 375501 < n → n % 10 ≠ 0 →
    (¬ ∃ a d : ℕ, 2 ≤ a ∧ 1 ≤ d ∧ d ≤ 9 ∧ n = 10 ^ a + d) →
    (∀ A B k : ℕ, 0 < A → 0 < B → n = 10 ^ k * A + B →
      B ^ 2 < 10 ^ k → 10 ^ k ≤ 2 * A * B) →
    (Nat.digits 10 n).sum = 6 → (Nat.digits 10 (n ^ 2)).sum ≠ 9

/-- Larger root digit sums, still only when every possible cut has overlap. -/
def H2 : Prop :=
  ∀ n : ℕ, 375501 < n → n % 10 ≠ 0 →
    (¬ ∃ a d : ℕ, 2 ≤ a ∧ 1 ≤ d ∧ d ≤ 9 ∧ n = 10 ^ a + d) →
    (∀ A B k : ℕ, 0 < A → 0 < B → n = 10 ^ k * A + B →
      B ^ 2 < 10 ^ k → 10 ^ k ≤ 2 * A * B) →
    9 ≤ (Nat.digits 10 n).sum → (Nat.digits 10 (n ^ 2)).sum ≠ 9

theorem main : H1 → H2 → OMA.R_mo_461569_R3.H2 := by
  intro h6 h9 n hn hs hshape
  by_cases u : n % 10 = 0
  · exact Or.inl ⟨n / 10, by omega, by omega⟩
  right
  by_cases gap : ∃ A B k : ℕ, 0 < A ∧ 0 < B ∧ n = 10 ^ k * A + B ∧
      B ^ 2 < 10 ^ k ∧ 2 * A * B < 10 ^ k
  · obtain ⟨A, B, k, ha, hb, he, hlo, hmid⟩ := gap
    exact separated u hs ha hb he hlo hmid
  have tight : ∀ A B k : ℕ, 0 < A → 0 < B → n = 10 ^ k * A + B →
      B ^ 2 < 10 ^ k → 10 ^ k ≤ 2 * A * B := by
    intro A B k ha hb he hlo
    exact le_of_not_gt fun hmid => gap ⟨A, B, k, ha, hb, he, hlo, hmid⟩
  have h3 : 3 ∣ (Nat.digits 10 n).sum := by
    apply (Nat.three_dvd_iff n).mp
    apply Nat.prime_three.dvd_of_dvd_pow (n := 2)
    rw [Nat.three_dvd_iff, hs]
    decide
  have hp := peel n
  rcases (show (Nat.digits 10 n).sum = 3 ∨ (Nat.digits 10 n).sum = 6 ∨
      9 ≤ (Nat.digits 10 n).sum by omega) with h | h | h
  · exact Or.inl (triple u h)
  · exact (h6 n hn u hshape tight h hs).elim
  · exact (h9 n hn u hshape tight h hs).elim

end OMA.R_mo_461569_R3_H2_R2

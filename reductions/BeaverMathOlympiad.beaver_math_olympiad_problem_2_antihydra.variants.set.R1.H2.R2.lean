import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1

-- Reduction BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R1.H2.R2 of step BeaverMathOlympiad.beaver_math_olympiad_problem_2_antihydra.variants.set.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1_H2_R2

open Finset

/-- The mean square of the odd-minus-even count in the first 2q blocks of
eight terms is at most ten. Each count uses only the low byte of the block seed. -/
def H1 : Prop :=
  let T : ℕ → ℕ := fun x => 3 * x / 2
  let W : ℕ → ℤ := fun x =>
    8 - 2 * ∑ j ∈ range 8, if Even (T^[j] (x % 256)) then (1 : ℤ) else 0
  ∀ u : ℕ → ℕ, u 0 = 8 →
    (∀ i, u (i+1) = T^[8] (u i % 256) + 6561 * (u i / 256)) →
    ∀ q : ℕ, 6250 ≤ q →
      (∑ i ∈ range q, (W (u (2*i)) ^ 2 + W (u (2*i+1)) ^ 2)) ≤ 20 * (q : ℤ)

/-- The average product of the two signed counts in disjoint adjacent
pairs of blocks is at most four. -/
def H2 : Prop :=
  let T : ℕ → ℕ := fun x => 3 * x / 2
  let W : ℕ → ℤ := fun x =>
    8 - 2 * ∑ j ∈ range 8, if Even (T^[j] (x % 256)) then (1 : ℤ) else 0
  ∀ u : ℕ → ℕ, u 0 = 8 →
    (∀ i, u (i+1) = T^[8] (u i % 256) + 6561 * (u i / 256)) →
    ∀ q : ℕ, 6250 ≤ q →
      (∑ i ∈ range q, W (u (2*i)) * W (u (2*i+1))) ≤ 4 * (q : ℤ)

/-- A shift by a multiple of 2^k preserves the first k parity bits. -/
lemma shift_iterate (x y k j : ℕ) (hj : j ≤ k) :
    let T : ℕ → ℕ := fun z => 3 * z / 2
    T^[j] (x + 2^k * y) = T^[j] x + 3^j * 2^(k-j) * y := by
  let T : ℕ → ℕ := fun z => 3 * z / 2
  change T^[j] (x + 2^k * y) = T^[j] x + 3^j * 2^(k-j) * y
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    change 3 * (T^[j] x + 3^j * 2^(k-j) * y) / 2 =
      3 * T^[j] x / 2 + 3^(j+1) * 2^(k-(j+1)) * y
    have h : 3 * (3^j * 2^(k-j) * y) = 2 * (3^(j+1) * 2^(k-(j+1)) * y) := by
      rw [show k-j = k-(j+1)+1 by omega, pow_succ 2, pow_succ 3]
      ring
    rw [mul_add, h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Summing the square of three times the pair count minus sixteen
converts the two moment bounds into a bound with a strict linear margin. -/
lemma paired_sum (v : ℕ → ℤ) (q : ℕ)
    (hs : (∑ i ∈ range q, (v (2*i) ^ 2 + v (2*i+1) ^ 2)) ≤ 20 * (q : ℤ))
    (hc : (∑ i ∈ range q, v (2*i) * v (2*i+1)) ≤ 4 * (q : ℤ)) :
    96 * (∑ i ∈ range q, (v (2*i) + v (2*i+1))) ≤ 508 * (q : ℤ) := by
  have h : (∑ i ∈ range q, 96 * (v (2*i) + v (2*i+1))) ≤
      ∑ i ∈ range q, (9 * (v (2*i) ^ 2 + v (2*i+1) ^ 2) +
        18 * (v (2*i) * v (2*i+1)) + 256) := by
    apply sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (3 * (v (2*i) + v (2*i+1)) - 16)]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul] at h
  linarith only [hs, hc, h]

theorem main : H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1.H2 := by
  intro hs hc a ha0 ha n hn
  let T : ℕ → ℕ := fun x => 3 * x / 2
  let W : ℕ → ℤ := fun x =>
    8 - 2 * ∑ j ∈ range 8, if Even (T^[j] (x % 256)) then (1 : ℤ) else 0
  let u : ℕ → ℕ := fun i => a (8*i)
  let E : ℕ → ℤ := fun k => ∑ j ∈ range k, if Even (a j) then (1 : ℤ) else 0
  have orbit (s j : ℕ) : a (s+j) = T^[j] (a s) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, ha, ih, Function.iterate_succ_apply']
  have link (i j : ℕ) (hj : j ≤ 8) :
      a (8*i+j) = T^[j] (u i % 256) + 3^j * 2^(8-j) * (u i / 256) := by
    rw [orbit]
    have h := shift_iterate (u i % 256) (u i / 256) 8 j hj
    change T^[j] (u i % 256 + 256 * (u i / 256)) = _ at h
    rw [Nat.mod_add_div] at h
    exact h
  have hu0 : u 0 = 8 := by simpa [u] using ha0
  have hu (i : ℕ) : u (i+1) = T^[8] (u i % 256) + 6561 * (u i / 256) := by
    change a (8*(i+1)) = _
    rw [Nat.mul_succ]
    exact link i 8 le_rfl
  have parity (i j : ℕ) (hj : j < 8) :
      a (8*i+j) % 2 = T^[j] (u i % 256) % 2 := by
    rw [link i j hj.le]
    have h : 3^j * 2^(8-j) * (u i / 256) =
        2 * (3^j * 2^(7-j) * (u i / 256)) := by
      rw [show 8-j = 7-j+1 by omega, pow_succ]
      ring
    rw [h, Nat.add_mul_mod_self_left]
  have weight (i : ℕ) : W (u i) = 8 - 2 * (E (8*i+8) - E (8*i)) := by
    unfold W E
    rw [sum_range_add, add_sub_cancel_left]
    congr 2
    apply sum_congr rfl
    intro j hj
    simp only [Nat.even_iff, parity i j (mem_range.mp hj)]
  have telescope (r : ℕ) :
      (∑ i ∈ range r, (W (u (2*i)) + W (u (2*i+1)))) =
        16 * (r : ℤ) - 2 * E (16*r) := by
    induction r with
    | zero => simp [E]
    | succ r ih =>
      rw [sum_range_succ, ih, weight, weight, Nat.cast_succ,
        show 8*(2*r) = 16*r by ring, show 8*(2*r+1) = 16*r+8 by ring,
        show 16*(r+1) = 16*r+8+8 by ring]
      ring
  let q := n / 16
  have hq : 6250 ≤ q := by unfold q; omega
  have h := paired_sum (fun i => W (u i)) q (hs u hu0 hu q hq) (hc u hu0 hu q hq)
  change 96 * (∑ i ∈ range q, (W (u (2*i)) + W (u (2*i+1)))) ≤ 508 * (q : ℤ) at h
  rw [telescope] at h
  have hlow : 16*q ≤ n := by unfold q; omega
  have hhigh : n ≤ 16*q + 15 := by unfold q; omega
  have heb : (n : ℤ) ≤ 3 * E (16*q) := by omega
  have mono : E (16*q) ≤ E n := by
    exact sum_le_sum_of_subset_of_nonneg (range_mono hlow) (by intros; split <;> simp)
  have hen : (n : ℤ) ≤ 3 * E n := by omega
  have he : E n = (((Ico 0 n).filter fun i => Even (a i)).card : ℤ) := by
    simp [E, ← range_eq_Ico]
  rw [he] at hen
  have total := card_filter_add_card_filter_not (s := Ico 0 n) (fun i => Even (a i))
  simp only [Nat.not_even_iff_odd, Nat.card_Ico, Nat.sub_zero] at total
  omega

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_variants_set_R1_H2_R2

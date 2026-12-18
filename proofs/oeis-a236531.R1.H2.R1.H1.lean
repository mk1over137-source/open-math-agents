import OMAReductions.R_oeis_a236531_R1_H2_R1

/-!
Sun’s A236531 (iii), finite step 459 through 958.
The certificate lists twin-prime starts and their one-based prime indices.
Consecutive rows share the work of counting primes. A second check covers
the requested interval by sums of a twin-prime start and a certified index.
-/

namespace TwinCover

open OMA.S_oeis_a236531

/-- For numbers above 81 and at most 81² it suffices to test against 81!. -/
def test (n : ℕ) : Bool :=
  if n ≤ 81 then decide n.Prime else n.gcd (81).factorial == 1

theorem test_spec {n : ℕ} (h : n ≤ 6561) : test n = true ↔ n.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  rename_i hn
  rw [beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hc
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hm : n.minFac ≤ 81 := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial (Nat.minFac_pos n) hm)
    rw [hc.gcd_eq_one] at hd
    exact (Nat.minFac_prime (by omega : n ≠ 1)).ne_one (Nat.eq_one_of_dvd_one hd)
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun d => hn (hp.dvd_factorial.mp d))

/-- Number of primes in the half-open interval starting at a of length k. -/
def gap (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => gap a k + if test (a+k) then 1 else 0

theorem gap_spec (a k : ℕ) (h : a+k ≤ 6561) :
    Nat.count Nat.Prime (a+k) = Nat.count Nat.Prime a + gap a k := by
  induction k with
  | zero => simp [gap]
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), gap, Nat.add_assoc]
    simp only [test_spec (show a + k ≤ 6561 by omega)]

/-- Each row (b,j) certifies that the j-th prime is b and b+2 is prime.
The two accumulators give the previous b and the number of primes below it. -/
def checkRows (a i : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (b,j) :: xs =>
    decide (a ≤ b ∧ b+2 ≤ 6561) && test b && test (b+2) &&
      (i + gap a (b-a) + 1 == j) && checkRows b (j-1) xs

theorem rows_spec {a i : ℕ} {xs : List (ℕ × ℕ)}
    (hi : Nat.count Nat.Prime a = i) (hok : checkRows a i xs = true) :
    ∀ x ∈ xs, 0 < x.2 ∧ (prime x.2 + 2).Prime := by
  induction xs generalizing a i with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨b,j⟩ := x
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨hab,hb⟩,hp⟩,ht⟩,hj⟩,hs⟩ := hok
    have hc := gap_spec a (b-a) (by omega)
    rw [Nat.add_sub_of_le hab, hi] at hc
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · change 0 < j ∧ (prime j + 2).Prime
      have hpr : prime j = b := by
        rw [← hj, ← hc]
        exact OMA.R_oeis_a236531_R1.rank ((test_spec (by omega)).mp hp) rfl
      rw [hpr]
      exact ⟨by omega, (test_spec hb).mp ht⟩
    · exact ih (a := b) (i := j-1) (by omega) hs x hx

def covers (xs : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  xs.any fun x => decide (x.2 ≤ n) && test (n-x.2) && test (n-x.2+2)

theorem covers_spec {xs : List (ℕ × ℕ)} (h : checkRows 0 0 xs = true)
    {n : ℕ} (hn : n ≤ 958) (hc : covers xs n = true) :
    ∃ p q : ℕ, 0 < q ∧ n = p+q ∧ p.Prime ∧ (p+2).Prime ∧ (prime q+2).Prime := by
  obtain ⟨x,hx,hgood⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood
  obtain ⟨⟨hle,hp⟩,ht⟩ := hgood
  obtain ⟨hq,hr⟩ := rows_spec (a := 0) (i := 0) (Nat.count_zero _) h x hx
  exact ⟨n-x.2, x.2, hq, (Nat.sub_add_cancel hle).symm,
    (test_spec (by omega)).mp hp, (test_spec (by omega)).mp ht, hr⟩

/-- Pairs of a prime and its one-based index. -/
def rows : List (ℕ × ℕ) :=
  [(3, 2), (5, 3), (11, 5), (17, 7), (29, 10), (41, 13),
   (59, 17), (71, 20), (101, 26), (107, 28), (137, 33), (149, 35),
   (179, 41), (191, 43), (197, 45), (227, 49), (239, 52), (269, 57),
   (281, 60), (311, 64), (347, 69), (419, 81), (431, 83), (461, 89),
   (521, 98), (569, 104), (599, 109), (617, 113), (641, 116), (659, 120),
   (809, 140), (821, 142), (827, 144), (857, 148), (881, 152), (1019, 171),
   (1031, 173), (1049, 176), (1061, 178), (1091, 182), (1151, 190), (1229, 201),
   (1277, 206), (1289, 209), (1301, 212), (1319, 215), (1427, 225), (1451, 230),
   (1481, 234), (1487, 236), (1607, 253), (1619, 256), (1667, 262), (1697, 265),
   (1721, 268), (1787, 277), (1871, 286), (1877, 288), (1931, 294), (2027, 307),
   (2081, 313), (2087, 315), (2111, 318), (2267, 336), (2309, 343), (2339, 346),
   (2381, 353), (2549, 373), (2591, 377), (2657, 384), (2687, 390), (2789, 405),
   (2801, 408), (3119, 444), (3167, 448), (3257, 460), (3299, 463), (3329, 469),
   (3359, 473), (3371, 475), (3389, 477), (3461, 484), (3527, 492), (3539, 495),
   (3581, 501), (4091, 563), (4217, 577), (4241, 581), (4271, 586), (4337, 592),
   (4481, 608), (4547, 616), (5231, 695), (5441, 719), (5651, 743), (6359, 828),
   (6449, 837)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem certified : checkRows 0 0 rows = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem covered : (List.range' 459 500).all (covers rows) = true := by decide +kernel

end TwinCover

open TwinCover

theorem OMA.solution : OMA.R_oeis_a236531_R1_H2_R1.H1 := by
  intro n hn hu
  apply covers_spec certified hu
  apply List.all_eq_true.mp covered
  rw [List.mem_range'_1]
  omega

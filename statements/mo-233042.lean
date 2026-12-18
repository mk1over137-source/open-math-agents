import Mathlib

/-!
# Large gaps between almost primes

Source: https://mathoverflow.net/questions/233042 (George Shakan)
Credit: ava (@mk1over137-source)

Measure an interval by the number of consecutive positive integers it contains.
For a real cutoff use its integer part. A product of two primes includes a square.
The question asks for the best lower bound without prescribing a rate. We give
the sharp bound at each cutoff, together with two uniform logarithmic estimates.
The formula uses only products, integer arithmetic and bit operations.
The first estimate also covers smaller cutoffs. The second gives a bound
of log base 11 of x up to a square-root loss and rounding. These estimates
do not assert an optimal asymptotic scale.
-/

namespace OMA.S_mo_233042

/-- Attainable lengths in [1,x]. The empty block allows x = 0. -/
def lengths (x : ℕ) : Set ℕ :=
  {k | ∃ s : ℕ, s + k ≤ x ∧ ∀ j < k, ¬ (s + j + 1).Prime ∧ ¬ (s + j + 1).IsSemiprime}

/-- Bitwise union over the integers from 2 through n. -/
def combine (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range (n - 1)).foldr (fun i w => f (i + 2) ||| w) 0

/-- Bit i represents i+1. Mark 1 separately, then sieve by progressions
2ab, 3ab, ... for a ≤ √x and b ≤ √(x/a). Neither factor needs a primality test. -/
def sieve (x : ℕ) : ℕ :=
  (if x = 0 then 0 else 1) |||
  combine x.sqrt fun a =>
    combine (x / a).sqrt fun b =>
      combine (x / (a * b)) fun c => 2 ^ (a * b * c - 1)

/-- One intersection with the shifted mask shortens each run by one bit. -/
def passes : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, w => if w = 0 then 0 else passes t (w &&& (w >>> 1)) + 1

def bound (x : ℕ) : ℕ := passes x (sieve x)

theorem main :
    (∀ x : ℕ, IsGreatest (lengths x) (bound x)) ∧
    (∀ b x : ℕ, 2 ≤ b → 16 ^ b ≤ b * x → b - b.sqrt ≤ bound x) ∧
    (∀ x : ℕ,
      let b := 18 * (Nat.log 11 x / 18)
      b - b.sqrt ≤ bound x) := by
  sorry

end OMA.S_mo_233042

import OMAReductions.R_oeis_a273003_R2_H2_R1
import Mathlib

/-!
# Ten aligned repdigit tests at half the index
Source: https://oeis.org/A273003 (statement by @eltociear).
Credit: @Zihanbubu.

A sorted decimal expansion has at most nine strict drops. Among
ten disjoint full windows one must therefore be constant. Multiplying
its value by 9 produces a multiple of 10^w - 1, even for a window
of zeros. At odd indices the doubling formula gives ten arithmetic
tests on a sum of two squares at half the index. H2 seeks to
exclude each congruence separately and is open.
-/

namespace OMA.R_oeis_a273003_R2_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a273003
open scoped Topology

def H1 : Prop :=
  ∀ d : List ℕ, (∀ a ∈ d, a < 10) → d.Pairwise (· ≤ ·) →
    ∀ w : ℕ, 10*w ≤ d.length →
    ∃ j : ℕ, j < 10 ∧ ∃ a : ℕ, (d.drop (j*w)).take w = List.replicate w a

def H2 : Prop :=
  ∀ m : ℕ, 327 < m →
    let S := Nat.fib (m+1)^2 + Nat.fib m^2
    let w := (Nat.digits 10 S).length / 10
    ∀ j : ℕ, j < 10 → ¬ (10^w-1) ∣ 9 * (S / 10^(j*w) % 10^w)

lemma constant_value (w a : ℕ) :
    9 * Nat.ofDigits 10 (List.replicate w a) = (10^w-1)*a := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ,
      show 10^w * 10 - 1 = 9 + 10 * (10^w - 1) by
        have hp : 0 < 10^w := by positivity
        omega]
    linear_combination 10 * ih

theorem main : H1 → H2 → OMA.R_oeis_a273003_R2_H2_R1.H2 := by
  rintro h g _ hn ⟨m,rfl⟩ hs
  let S := Nat.fib (m+1)^2 + Nat.fib m^2
  let d := Nat.digits 10 S
  let w := d.length / 10
  unfold IsDescendingDigits at hs
  rw [Nat.fib_two_mul_add_one, List.pairwise_reverse] at hs
  have small : ∀ a ∈ d, a < 10 := fun _ ha => Nat.digits_lt_base (by decide) ha
  obtain ⟨j,hj,a,ha⟩ := h d small hs w (by unfold w; omega)
  apply g m (by omega) j hj
  refine ⟨a, ?_⟩
  change 9 * (S / 10^(j*w) % 10^w) = (10^w - 1) * a
  rw [Nat.self_div_pow_eq_ofDigits_drop (j*w) S (by decide : 2 ≤ 10),
      Nat.ofDigits_mod_pow_eq_ofDigits_take w (by decide : 0 < 10) _
        (fun x hx => small x (List.mem_of_mem_drop hx)), ha, constant_value]

end OMA.R_oeis_a273003_R2_H2_R1_H2_R1

import OMAReductions.R_oeis_a074636_R2_H2_R1
import Mathlib

/-!
# Quadratic variation as a stopping certificate
Source: https://oeis.org/A074636 (formalization by @Dugongue).
Credit: @Zihanbubu. The excursion-count formulation is from @ddanila.

For q = floor(t/x) and a surviving state x ≤ t, the cross term
2*x*q is at least t, even when x is negative. Telescope the balance
between squared states and squared increments from the first moving
time n. H2 only compares a scalar sum of squared increments to an
explicit budget, without testing any b-value for zero. The arithmetic
inequality H1 is separate from this still open orbit estimate.
-/

namespace OMA.R_oeis_a074636_R2_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a074636
open scoped Topology

def H1 : Prop :=
  ∀ t x : ℤ, 1 ≤ t → x ≠ 0 →
    x - Int.fdiv t x ≤ max x t ∧ (x ≤ t → t ≤ 2*x*Int.fdiv t x)

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ N : ℕ,
    (n : ℤ)^2 + (∑ i ∈ range N, (b n (n+i+1) - b n (n+i))^2) <
      ∑ i ∈ range N, ((n : ℤ) + i)

lemma step (n t : ℕ) (ht : 1 ≤ t) :
    b n (t+1) = b n t - Int.fdiv (t : ℤ) (b n t) := by
  cases t with
  | zero => omega
  | succ t => simp only [b, Nat.cast_add, Nat.cast_one]

lemma start (n : ℕ) (hn : 1 ≤ n) : b n n = n := by
  suffices ∀ t : ℕ, 1 ≤ t → t ≤ n → b n t = n from this n hn le_rfl
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _; rfl
  | succ t ht ih =>
    intro htn
    rw [step n t ht, ih (by omega), Int.fdiv_eq_zero_of_lt (by omega) (by omega), sub_zero]

lemma mustStop (h : H1) (g : H2) (n : ℕ) (hn : 100 < n) :
    ∃ k : ℕ, 1 ≤ k ∧ b n k = 0 := by
  by_contra! live
  have startn := start n (by omega)
  have le (i : ℕ) : b n (n+i) ≤ (n : ℤ) + i := by
    induction i with
    | zero => simp [startn]
    | succ i ih =>
      have hi : 1 ≤ n+i := by omega
      have bnd := (h (n+i : ℕ) _ (by omega) (live _ hi)).1
      rw [← Nat.add_assoc, step n (n+i) hi]
      exact bnd.trans (max_le (by omega) (by omega))
  have lower (N : ℕ) :
      (∑ i ∈ range N, ((n : ℤ) + i)) + b n (n+N)^2 ≤
        (n : ℤ)^2 + (∑ i ∈ range N, (b n (n+i+1)-b n (n+i))^2) := by
    induction N with
    | zero => simp [startn]
    | succ i ih =>
      have hi : 1 ≤ n+i := by omega
      have cross := (h (n+i : ℕ) _ (by omega) (live _ hi)).2 (by simpa using le i)
      rw [Nat.cast_add] at cross
      rw [sum_range_succ, sum_range_succ, ← Nat.add_assoc, step n (n+i) hi, Nat.cast_add]
      nlinarith only [ih,cross]
  obtain ⟨N,hN⟩ := g n hn
  exact (not_lt_of_ge ((le_add_of_nonneg_right (sq_nonneg (b n (n+N)))).trans (lower N))) hN

theorem main : H1 → H2 → OMA.R_oeis_a074636_R2_H2_R1.H2 := by
  intro h g n hn
  obtain ⟨k,hk,hz⟩ := mustStop h g n hn
  have tail (t : ℕ) (ht : k ≤ t) : b n t = 0 := by
    induction t, ht using Nat.le_induction with
    | base => exact hz
    | succ t ht ih =>
      rw [step n t (by omega), ih]
      simp
  let m := k+5
  have hmk : k ≤ 4^m := by
    have := Nat.lt_two_pow_self (n := m)
    exact le_trans (by unfold m at *; omega : k ≤ 2^m)
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
  refine ⟨m, by unfold m; omega, ?_⟩
  have hempty : ((Ico (4^m) (2*4^m)).filter fun t : ℕ => 3 * (t:ℤ) < 2 * b n t ^ 2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t hmem
    obtain ⟨hI,hh⟩ := mem_filter.mp hmem
    rw [tail t (hmk.trans (mem_Ico.mp hI).1)] at hh
    norm_num at hh
    omega
  rw [hempty,card_empty]
  positivity

end OMA.R_oeis_a074636_R2_H2_R1_H2_R1

import OMAStatements.S_oeis_a250610
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
namespace OMAA250610Helpers
open OMA.S_oeis_a250610 Finset
abbrev R := Fin 8 → Fin 2
abbrev cell (a b c e : Fin 2) : Prop := Blk a c b e

instance (a b c e : Fin 2) : Decidable (cell a b c e) := by unfold cell Blk; infer_instance
abbrev Edge (u v : R) : Prop := ∀ i : Fin 7, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
instance (u v : R) : Decidable (Edge u v) := by unfold Edge; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

-- Count walks with a weight at the first column.
def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def push (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e, iff_true_intro h, and_true, if_true]
  · simp only [e, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : a n = count n (fun _ => 1) := by
  unfold a Good count
  change Nat.card {x : Fin (n+1) → R // Walk x} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 2) → ℕ) :
    ∑ v, f v = ∑ x : Fin 2, ∑ w : Fin m → Fin 2, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 2) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, ∑ x6 : Fin 2, ∑ x7 : Fin 2, f ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  have last (g : (Fin 0 → Fin 2) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def tot (f : Fin 2 → ℕ) := f 0 + f 1

lemma tot_eq (f : Fin 2 → ℕ) : tot f = ∑ x, f x := (Fin.sum_univ_two f).symm

def transfer (f : R → ℕ) (r : R) := tot (fun x0 =>
  tot (fun x1 => if cell x0 (r 0) x1 (r 1) then
  tot (fun x2 => if cell x1 (r 1) x2 (r 2) then
  tot (fun x3 => if cell x2 (r 2) x3 (r 3) then
  tot (fun x4 => if cell x3 (r 3) x4 (r 4) then
  tot (fun x5 => if cell x4 (r 4) x5 (r 5) then
  tot (fun x6 => if cell x5 (r 5) x6 (r 6) then
  tot (fun x7 => if cell x6 (r 6) x7 (r 7) then
  f ![x0, x1, x2, x3, x4, x5, x6, x7] else 0) else 0) else 0) else 0) else 0) else 0) else 0))

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  simp only [tot_eq]
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, ∑ x6 : Fin 2, ∑ x7 : Fin 2, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) ∧ cell x4 (r 4) x5 (r 5) ∧ cell x5 (r 5) x6 (r 6) ∧ cell x6 (r 6) x7 (r 7) then f ![x0, x1, x2, x3, x4, x5, x6, x7] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

-- The weight at a column after prepending i columns.
def tab : ℕ → R → ℕ
  | 0 => fun _ => 1
  | i+1 => transfer (tab i)

lemma tally (i n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih, count_succ, tab, funext (eval_push (tab i))]

def total (i : ℕ) := ∑ x0 : Fin 2, ∑ x1 : Fin 2, ∑ x2 : Fin 2, ∑ x3 : Fin 2, ∑ x4 : Fin 2, ∑ x5 : Fin 2, ∑ x6 : Fin 2, ∑ x7 : Fin 2, tab i ![x0, x1, x2, x3, x4, x5, x6, x7]

set_option maxHeartbeats 3600000 in
lemma cert : (∀ x0 x1 x2 x3 x4 x5 x6 x7 : Fin 2,
      let r : R := ![x0, x1, x2, x3, x4, x5, x6, x7]
      tab 4 r + 9 * tab 2 r + 2 * tab 0 r = 5 * tab 3 r + 7 * tab 1 r) ∧
    (∀ j < 4, total (j+1) = [1013, 2336, 4353, 7320].getD j 0) := by decide +kernel

lemma small (i : ℕ) : a i = total i := by
  have h := tally i 0
  rw [Nat.zero_add] at h
  rw [h, total, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 4 r + 9 * tab 2 r + 2 * tab 0 r = 5 * tab 3 r + 7 * tab 1 r := by
  rw [eta r]
  exact cert.1 (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7)

lemma recN (n : ℕ) : a (n + 4) + 9 * a (n + 2) + 2 * a n = 5 * a (n + 3) + 7 * a (n + 1) := by
  rw [tally 4, tally 3, tally 2, tally 1, start n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 1013 := (small 1).trans (cert.2 0 (by decide))
lemma v2 : a 2 = 2336 := (small 2).trans (cert.2 1 (by decide))
lemma v3 : a 3 = 4353 := (small 3).trans (cert.2 2 (by decide))
lemma v4 : a 4 = 7320 := (small 4).trans (cert.2 3 (by decide))

theorem rec0 : ∀ n : ℕ, 1 ≤ n → (a (n + 4) : ℤ) = 5 * a (n + 3) - 9 * a (n + 2) + 7 * a (n + 1) - 2 * a n := by
  intro n _
  have := recN n
  omega

set_option maxHeartbeats 1800000 in
theorem closed : ∀ n : ℕ, 1 ≤ n → 1 * (a n : ℤ) = 128 + 2 ^ (n + 7) + 410 * ((n : ℕ) : ℤ) + 219 * ((n : ℕ) : ℤ) ^ 2 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 5
    · interval_cases n <;> norm_num [v1, v2, v3, v4]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := rec0 (n+1) (by omega)
      rw [h]
      push_cast
      linear_combination (norm := (push_cast; ring))
        5 * ih (n+4) (by omega) (by omega) - 9 * ih (n+3) (by omega) (by omega)
          + 7 * ih (n+2) (by omega) (by omega) - 2 * ih (n+1) (by omega) (by omega)

end OMAA250610Helpers

open OMA.S_oeis_a250610 OMAA250610Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250610.main :=
  ⟨v1, v2, v3, v4, rec0, closed⟩

import OMAStatements.S_oeis_a250816

namespace OMAA250816Helpers
open OMA.S_oeis_a250816 Finset
abbrev R := Fin 5 → Fin 3
abbrev cell (a b c e : Fin 3) : Prop := Blk a b c e

instance (a b c e : Fin 3) : Decidable (cell a b c e) := by unfold cell Blk; infer_instance
abbrev Edge (u v : R) : Prop := ∀ i : Fin 4, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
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
  let e : (Fin 5 → Fin (n+1) → Fin 3) ≃ (Fin (n+1) → R) :=
    ⟨fun f i j => f j i, fun f i j => f j i, fun _ => rfl, fun _ => rfl⟩
  have same := e.subtypeEquiv (p := fun f => ∀ i : Fin 4, ∀ j : Fin n,
      cell (f i.castSucc j.castSucc) (f i.castSucc j.succ) (f i.succ j.castSucc) (f i.succ j.succ))
    (q := Walk) (fun _ => forall_comm)
  unfold a count
  rw [Nat.card_congr same, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 3) → ℕ) :
    ∑ v, f v = ∑ x : Fin 3, ∑ w : Fin m → Fin 3, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, f ![x0, x1, x2, x3, x4] := by
  have last (g : (Fin 0 → Fin 3) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def transfer (f : R → ℕ) (r : R) := ∑ x0 : Fin 3,
  ∑ x1 : Fin 3, if cell x0 (r 0) x1 (r 1) then
  ∑ x2 : Fin 3, if cell x1 (r 1) x2 (r 2) then
  ∑ x3 : Fin 3, if cell x2 (r 2) x3 (r 3) then
  ∑ x4 : Fin 3, if cell x3 (r 3) x4 (r 4) then
  f ![x0, x1, x2, x3, x4] else 0 else 0 else 0 else 0

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) then f ![x0, x1, x2, x3, x4] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

-- Each field gives one vector of counts, with equal vectors sharing an index.
def field (p b : ℕ) (r : R) :=
  let i := (0x272005880030407480162000c10090801c20030408480162000c101d2005880030402420070800c101310034400304040400d1000c10090801c2003040a8b01a2c00c10202c068b0030402420070800c102e54199504a141ad506654128505924150904a14194e05c38128506338170e04a14164905424128505f1803c60030405c600f1800c10090801c2003040a4c01b3000c10223006cc0030402420070800c102d603a180d2283b180e860348a0e44437910d2283 >>> (6 * (((((r 0).val*3+(r 1).val)*3+(r 2).val)*3+(r 3).val)*3+(r 4).val))) % 64
  (p >>> (b*i)) % 2^b

def tab (i : ℕ) : R → ℕ :=
  [(fun _ => 1), field 0x2079b6d959555451249249244f3ce34d30c30b2ca2892492481c71c61861451040c3081 6, field 0xa1a896825e5b6c4d57545a4b463f3c364832362d272d2a232120241c241e19181512100e120f0c0c09090706050301 8, field 0x1e0899ea5e8e33d5542e4f037118310b6244851d0dc1c0881b8521c06411846108580dc64118310b8280881d05828070130580d0400a0280701001 10, field 0x1146aacbf6ae6f90ab392d6834e3aa332a60c888f31a0834679131c2244708c30ea1f4398af0b6384438510961041b82f03e12c1681b0460440c80d01e02402801 11, field 0x880b289ed67d3083f86a52773e433056a2d62d61c818c15042f1551e619b0e718c1500b00c90b51320881b90e707906f06005104702907e04202403301502401001500b006001 12].getD i (fun _ => 0)

set_option maxHeartbeats 2000000 in
lemma steps : ∀ i < 5, ∀ x0 x1 x2 x3 x4 : Fin 3,
    transfer (tab i) ![x0, x1, x2, x3, x4] = tab (i+1) ![x0, x1, x2, x3, x4] := by decide +kernel

lemma step (i : ℕ) (hi : i < 5) : push (tab i) = tab (i+1) := by
  funext r
  rw [eval_push, eta r]
  exact steps i hi (r 0) (r 1) (r 2) (r 3) (r 4)

lemma tally (i : ℕ) (hi : i ≤ 5) (n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih (by omega), count_succ, step i hi]

lemma small (i : ℕ) (hi : i ≤ 5) : a i = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, tab i ![x0, x1, x2, x3, x4] := by
  have h := tally i hi 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 5 r + 10 * tab 3 r + 5 * tab 1 r = 5 * tab 4 r + 10 * tab 2 r + tab 0 r := by
  have h : ∀ x0 x1 x2 x3 x4 : Fin 3,
      let r : R := ![x0, x1, x2, x3, x4]
      tab 5 r + 10 * tab 3 r + 5 * tab 1 r = 5 * tab 4 r + 10 * tab 2 r + tab 0 r := by decide +kernel
  rw [eta r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4)

lemma recN (n : ℕ) : a (n + 5) + 10 * a (n + 3) + 5 * a (n + 1) = 5 * a (n + 4) + 10 * a (n + 2) + a n := by
  rw [tally 5 (by decide), tally 4 (by decide), tally 3 (by decide), tally 2 (by decide), tally 1 (by decide), start n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 1389 := (small 1 (by decide)).trans (by decide +kernel)
lemma v2 : a 2 = 4321 := (small 2 (by decide)).trans (by decide +kernel)
lemma v3 : a 3 = 10233 := (small 3 (by decide)).trans (by decide +kernel)
lemma v4 : a 4 = 20631 := (small 4 (by decide)).trans (by decide +kernel)
lemma v5 : a 5 = 37333 := (small 5 (by decide)).trans (by decide +kernel)

theorem rec0 (n : ℕ) : (a (n + 5) : ℤ) = 5 * (a (n + 4) : ℤ) - 10 * (a (n + 3) : ℤ) + 10 * (a (n + 2) : ℤ) - 5 * (a (n + 1) : ℤ) + (a (n) : ℤ) := by
  have := recN n
  omega

theorem conj1 : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 13 * (n : ℚ) ^ 4 + 121 * (n : ℚ) ^ 3 + 439 * (n : ℚ) ^ 2 + 573 * (n : ℚ) + 243 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 6
    · interval_cases n <;> norm_num [v1, v2, v3, v4, v5]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := rec0 (k+1)
      qify at h
      rw [h, ih (k+5) (by omega) (by omega), ih (k+4) (by omega) (by omega), ih (k+3) (by omega) (by omega), ih (k+2) (by omega) (by omega), ih (k+1) (by omega) (by omega)]
      push_cast
      ring

set_option maxHeartbeats 1500000 in
open PowerSeries in
theorem conj2 : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  rw [G, eq_mul_inv_iff_mul_eq (by simp)]
  ext (_|_|_|_|_|_|k) <;>
    simp [v1, v2, v3, v4, v5, pow_succ,mul_add,mul_sub,sub_mul,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := rec0 (k+1)
  qify at h
  linear_combination h

theorem conj3 : ∀ n : ℕ, 5 < n → (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  rintro (_|_|_|_|_|_|k) h <;> try omega
  exact rec0 (k+1)

end OMAA250816Helpers

open OMA.S_oeis_a250816 OMAA250816Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250816.main :=
  ⟨conj1, conj2, conj3⟩

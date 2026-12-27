import OMAStatements.S_oeis_a250882

namespace OMAA250882Helpers
open OMA.S_oeis_a250882 Finset
abbrev R := Fin 6 → Fin 4
abbrev cell (a b c e : Fin 4) : Prop := blk a b c e

abbrev Edge (u v : R) : Prop := ∀ i : Fin 5, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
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
  let e : (Fin 6 → Fin (n+1) → Fin 4) ≃ (Fin (n+1) → R) :=
    ⟨fun f i j => f j i, fun f i j => f j i, fun _ => rfl, fun _ => rfl⟩
  have same := e.subtypeEquiv (p := good)
    (q := Walk) (fun _ => forall_comm)
  unfold a count
  rw [← Fintype.card_subtype, Fintype.card_congr same, Fintype.card_subtype]
  simp

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 4) → ℕ) :
    ∑ v, f v = ∑ x : Fin 4, ∑ w : Fin m → Fin 4, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 4) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, ∑ x4 : Fin 4, ∑ x5 : Fin 4, f ![x0, x1, x2, x3, x4, x5] := by
  have last (g : (Fin 0 → Fin 4) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4, r 5] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def tot (f : Fin 4 → ℕ) := f 0 + f 1 + f 2 + f 3

lemma tot_eq (f : Fin 4 → ℕ) : tot f = ∑ x, f x := (Fin.sum_univ_four f).symm

def transfer (f : R → ℕ) (r : R) := tot (fun x0 =>
  tot (fun x1 => if cell x0 (r 0) x1 (r 1) then
  tot (fun x2 => if cell x1 (r 1) x2 (r 2) then
  tot (fun x3 => if cell x2 (r 2) x3 (r 3) then
  tot (fun x4 => if cell x3 (r 3) x4 (r 4) then
  tot (fun x5 => if cell x4 (r 4) x5 (r 5) then
  f ![x0, x1, x2, x3, x4, x5] else 0) else 0) else 0) else 0) else 0))

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  simp only [tot_eq]
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, ∑ x4 : Fin 4, ∑ x5 : Fin 4, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) ∧ cell x4 (r 4) x5 (r 5) then f ![x0, x1, x2, x3, x4, x5] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

-- Source: the digit extraction lemma in proofs/oeis-a250819.lean.
theorem digit_sum (B : ℕ) (hB : 0 < B) : ∀ (L : ℕ) (f : Fin L → ℕ), (∀ q, f q < B) →
    ∀ q : Fin L, (∑ i, f i * B ^ (i : ℕ)) / B ^ (q : ℕ) % B = f q
  | 0, _, _, q => q.elim0
  | L + 1, f, hf, q => by
    rw [Fin.sum_univ_succ]
    have hs : ∑ i : Fin L, f i.succ * B ^ ((i.succ : Fin (L + 1)) : ℕ) =
        B * ∑ i : Fin L, f i.succ * B ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hs]
    simp only [Fin.val_zero, pow_zero, mul_one]
    refine Fin.cases ?_ (fun q => ?_) q
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [show (f 0 + B * ∑ i : Fin L, f i.succ * B ^ (i : ℕ)) / B = ∑ i : Fin L, f i.succ * B ^ (i : ℕ) by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0), zero_add]]
      exact digit_sum B hB L (fun i => f i.succ) (fun i => hf i.succ) q


-- The index after each coordinate identifies prefixes giving identical tables on
-- all remaining coordinates. Each final entry packs the counts for lengths 1..4.
def packed (r : R) :=
  let i0 := (0x9740874065403210fda0eda0cba03210fda0eda0cba032109740874065403210 >>> (4*(((r 0).val*4+(r 1).val)*4+(r 2).val))) % 16
  let i1 := (0xeea80e6a80dea80cde80c5e80b56809c140941408c1407b5407354062d4049c8041c803148018820 >>> (5*(i0*4+(r 3).val))) % 32
  let i2 := (0xc6d8c0c2d8c0bed8c0bad8c0b298c0ae98c0aa98c0a268c09e68c09648c089e50085e50081e5007de50075a50071a5006da5006575006175005955004d02804902804502803cd28038d28030b2802471002071001851000c2040 >>> (6*(i1*4+(r 4).val))) % 64
  let i3 := (0x98bc60096bc60094bc6008cbc6007cbc6008eb06008ab060086b060076b06007ea060078a06006ea06006a846006084600466060092a448090a448088a448082a448072a4480849848080984807a984806c98480748848070884806888480627048056704803a50480666430064643005c643004e643005a5830054583004a58300484c3003c4c3002a3430040402003e40200344020036382002e38200222820024201001e20100161c1000a0c080 >>> (7*(i2*4+(r 5).val))) % 128
  (0x80b9cb84c006879a9b384860646d4988841a05c5fc959c3a60545ad948437805057a93e8366050586940436604f53492e833a04c52792ac32c04a46690142c60434488fa42b20414398f6c2a80404168eec29203e3bb8dc026803c3908d4025a03c37c8ccc23a0373618c782300372f08b001fa0343058b2c1f80322c38a581dc0312bf8a2c1cc02e25f88f01a002c25a88d819a02b21487e01720281f187581580251e4871c14a0231da86f41420221ba86901360221a6865012e0220d283d00e60221a8863c12201f199860411801e0b283400c601e16085480fe01d17b859410401c0a583040b801c09582bc0a801a12e84880da01909082a40a201911584280c801710683f00be0160c583200a401607b824408c01607082140820150e383700a80140d983480a00130d4833809e0130a782a808c01305e81c006e0120ac82a00820100a7829008001004c816c05a00f043814805400f08e823006e00e047815405400e06b81b805c00d039811804800d03a811804600c052815004600a04d814004400a02d80dc03800a048812803e00902880c403200902580b803000900e805801e00802f80c802c00701b808802400700c804c01a007016807001e006011805801800500880340120050118050014004006802800e004007802800c003004801c00a00300280100060020008004002001 >>> (52 * i3)) % 2^52

def tab (i : ℕ) (r : R) :=
  if i = 0 then 1 else (packed r >>> ((i-1)*13)) % 8192

abbrev B : ℕ := 33554433
def pack (f : ℕ → R → ℕ) (r : R) := ∑ i : Fin 4, f i r * B ^ (i : ℕ)

lemma bound (i : ℕ) (r : R) : tab i r < 8192 := by
  unfold tab
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

lemma upper (i : ℕ) (r : R) : push (tab i) r < B := by
  calc
    _ ≤ ∑ _ : R, 8192 := by
      apply sum_le_sum
      intro t _
      split
      · exact (bound _ _).le
      · simp
    _ < B := by simp [B, R]

lemma pack_push (r : R) : push (pack tab) r = pack (fun i => push (tab i)) r := by
  unfold push pack
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_irrel, sum_const_zero]

-- One weighted sum checks all 4 lengths. The bounds prevent carries.
set_option maxHeartbeats 3200000 in
lemma checks : ∀ x0 x1 x2 x3 x4 x5 : Fin 4,
    transfer (pack tab) ![x0, x1, x2, x3, x4, x5] = pack (fun i => tab (i+1)) ![x0, x1, x2, x3, x4, x5] := by
  intro x0 x1
  fin_cases x0 <;> fin_cases x1 <;> decide +kernel

lemma step (i : ℕ) (hi : i < 4) : push (tab i) = tab (i+1) := by
  funext r
  have e : push (pack tab) r = pack (fun j => tab (j+1)) r := by
    rw [eval_push, eta r]
    exact checks (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)
  rw [pack_push] at e
  let coeff (m : ℕ) := m / B ^ i % B
  calc
    _ = coeff (pack (fun j => push (tab j)) r) :=
      (digit_sum B (by decide) 4 (fun j => push (tab j) r) (fun _ => upper _ _) ⟨i,hi⟩).symm
    _ = coeff (pack (fun j => tab (j+1)) r) := congrArg coeff e
    _ = _ := digit_sum B (by decide) 4 (fun j => tab (j+1) r)
      (fun _ => lt_trans (bound _ _) (by decide : 8192 < B)) ⟨i,hi⟩

lemma tally (i : ℕ) (hi : i ≤ 4) (n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih (by omega), count_succ, step i hi]

lemma small (i : ℕ) (hi : i ≤ 4) : a i = ∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4, ∑ x4 : Fin 4, ∑ x5 : Fin 4, tab i ![x0, x1, x2, x3, x4, x5] := by
  have h := tally i hi 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 4 r + 6 * tab 2 r + tab 0 r = 4 * tab 3 r + 4 * tab 1 r := by
  have h : ∀ x0 x1 x2 x3 x4 x5 : Fin 4,
      let r : R := ![x0, x1, x2, x3, x4, x5]
      tab 4 r + 6 * tab 2 r + tab 0 r = 4 * tab 3 r + 4 * tab 1 r := by decide +kernel
  rw [eta r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4) (r 5)

lemma recN (n : ℕ) : a (n + 4) + 6 * a (n + 2) + a n = 4 * a (n + 3) + 4 * a (n + 1) := by
  rw [tally 4 (by decide), tally 3 (by decide), tally 2 (by decide), tally 1 (by decide), start n]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 37130 := (small 1 (by decide)).trans (by decide +kernel)
lemma v2 : a 2 = 131068 := (small 2 (by decide)).trans (by decide +kernel)
lemma v3 : a 3 = 317878 := (small 3 (by decide)).trans (by decide +kernel)
lemma v4 : a 4 = 629528 := (small 4 (by decide)).trans (by decide +kernel)

theorem rec0 : ∀ n : ℕ, 4 < n → (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  rintro (_|_|_|_|_|n) h <;> try omega
  have h := recN (n+1)
  simp [Nat.add_assoc] at h ⊢
  omega

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gen : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 4 =
      2 * X * (18565 - 8726 * X + 8193 * X ^ 2 - 2048 * X ^ 3) := by
  have den : (1-X : PowerSeries ℚ) ^ 4 = 1 - 4 * X + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4 := by ring
  rw [den]
  ext (_|_|_|_|_|n) <;>
    simp [v1, v2, v3, v4, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := rec0 (n+5) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA250882Helpers

open OMA.S_oeis_a250882 OMAA250882Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250882.main :=
  ⟨gen, rec0⟩

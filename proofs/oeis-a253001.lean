import OMAStatements.S_oeis_a253001


/-!
A253001: arrays with n rows of width 5 that start with 0 and increase by 0 or 1 with every step right, down or diagonally
down-right. So the value at (i, j) is at most max i j, and here at least max i j - 3. A row is described by its
distances to max i j, the digits of a number t in base 4 (g, d, K). F n t counts the arrays that end in the row t
(card_E); the rows before a given row are chosen digit by digit (z). From row 8 on nothing depends on the row number
(F_st), so the recurrence for F only needs a check at one place (rec), and the claims follow by summing over t.

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

open OMA.S_oeis_a253001 PowerSeries

private instance (u v : ℕ) : Decidable (step01 u v) := by
  unfold step01
  infer_instance

/-- Digit j of s in base 4. A number s stands for a row: the value in column j is digit j below its largest value max n j. -/
private def g (s j : ℕ) : ℕ := s / 4 ^ j % 4

/-- Row n with the code t. -/
private def d (n t j : ℕ) : ℕ := max n j - g t j

/-- The code t gives a permitted row n. -/
private def K (n t : ℕ) : Prop := ∀ j < 5, g t j ≤ max n j ∧ (j + 1 < 5 → step01 (d n t j) (d n t (j + 1)))

/-- The same as a row. -/
private abbrev r (n t : ℕ) (j : Fin 5) : ℕ := d n t j

/-- Digit e in column j of row n fits row n + 1 with the code t. -/
private def Q (n t j e : ℕ) : Prop := step01 (max n j - e) (d (n + 1) t j) ∧ (j + 1 < 5 → step01 (max n j - e) (d (n + 1) t (j + 1)))

private instance (n t : ℕ) : Decidable (K n t) := by
  unfold K
  infer_instance

private instance (n t j e : ℕ) : Decidable (Q n t j e) := by
  unfold Q
  infer_instance

private instance (n t s : ℕ) : Decidable (∀ j < 5, Q n t j (g s j)) := Nat.decidableBallLT _ _

/-- Sum of f (4 ^ k * u + s) over the k-digit numbers s whose digits satisfy c. -/
private noncomputable def z (c : ℕ → ℕ → Prop) [∀ j e, Decidable (c j e)] (f : ℕ → ℕ) (k : ℕ) : ℕ → ℕ :=
  k.rec f fun k h u => Nat.rec 0 (fun e a => Nat.add a (if c k e then h (Nat.add (Nat.mul 4 u) e) else 0)) 4

private theorem z_eq (c : ℕ → ℕ → Prop) [∀ j e, Decidable (c j e)] (f : ℕ → ℕ) (k u : ℕ) :
    z c f k u = ∑ s ∈ Finset.range (4 ^ k), if ∀ j < k, c j (g s j) then f (4 ^ k * u + s) else 0 := by
  induction k generalizing u with
  | zero => simp [z]
  | succ k ih =>
    have h1 (m : ℕ) (h : ℕ → ℕ) : Nat.rec 0 (fun e a => Nat.add a (h e)) m = ∑ e ∈ Finset.range m, h e := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl
    have h2 (m : ℕ) (h : ℕ → ℕ) : ∑ s ∈ Finset.range (4 ^ k * m), h s = ∑ e ∈ Finset.range m, ∑ s ∈ Finset.range (4 ^ k), h (4 ^ k * e + s) := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih, Nat.mul_succ, Finset.sum_range_add]
    rw [show z c f (k + 1) u = _ from h1 4 fun e => if c k e then z c f k (4 * u + e) else 0, pow_succ, h2]
    refine Finset.sum_congr rfl fun e he => ?_
    have he := Finset.mem_range.1 he
    have p : 0 < 4 ^ k := by positivity
    have h3 (s) (hs : s ∈ Finset.range (4 ^ k)) : (if ∀ j < k + 1, c j (g (4 ^ k * e + s) j) then f (4 ^ k * 4 * u + (4 ^ k * e + s)) else 0) =
        if c k e then if ∀ j < k, c j (g s j) then f (4 ^ k * (4 * u + e) + s) else 0 else 0 := by
      have hs := Finset.mem_range.1 hs
      have g1 : g (4 ^ k * e + s) k = e := by rw [g, Nat.mul_add_div p, Nat.div_eq_of_lt hs, add_zero, Nat.mod_eq_of_lt he]
      have g2 (j) (hj : j < k) : g (4 ^ k * e + s) j = g s j := by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj
        rw [g, g, show 4 ^ (j + i + 1) * e + s = 4 ^ j * (4 * (4 ^ i * e)) + s by ring, Nat.mul_add_div (by positivity), Nat.mul_add_mod]
      have : (∀ j < k, c j (g (4 ^ k * e + s) j)) ↔ ∀ j < k, c j (g s j) := forall₂_congr fun j hj => by rw [g2 j hj]
      rw [show 4 ^ k * 4 * u + (4 ^ k * e + s) = 4 ^ k * (4 * u + e) + s by ring]
      simp only [Nat.forall_lt_succ_right, g1, this]
      by_cases o : c k e <;> simp [o]
    rw [Finset.sum_congr rfl h3, ih]
    split_ifs <;> simp

/-- The number of arrays with rows 0, ..., n that end in the row with the code t. -/
private noncomputable def F (n : ℕ) : ℕ → ℕ :=
  n.rec (fun t => if K 0 t then 1 else 0) fun n f t => if K (n + 1) t then z (Q n t) f 5 0 else 0

private theorem F_succ (n t : ℕ) : F (n + 1) t =
    if K (n + 1) t then ∑ s ∈ Finset.range (4 ^ 5), if ∀ j < 5, Q n t j (g s j) then F n s else 0 else 0 := by
  change (if K (n + 1) t then z (Q n t) (F n) 5 0 else 0) = _
  simp only [z_eq, mul_zero, zero_add]

private theorem dig (s j : ℕ) (hs : s < 4 ^ 5) (hj : j < 5) : (finFunctionFinEquiv.symm (⟨s, hs⟩ : Fin (4 ^ 5)) ⟨j, hj⟩ : ℕ) = g s j :=
  finFunctionFinEquiv_symm_apply_val _ _

private theorem ext {n s t : ℕ} (hs : s < 4 ^ 5) (ht : t < 4 ^ 5) (ks : K n s) (kt : K n t)
    (h : r n s = r n t) : s = t := by
  refine congrArg Fin.val (finFunctionFinEquiv.symm.injective (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩) (funext fun j => Fin.ext ?_))
  have := congrFun h j
  have := (ks j j.2).1
  have := (kt j j.2).1
  rw [dig, dig]
  simp only [d] at *
  omega

/-- A permitted row n. -/
private def P (n : ℕ) (y : Fin 5 → ℕ) : Prop :=
  (∀ j, y j ≤ max n j.val ∧ max n j.val ≤ y j + 3) ∧ ∀ j j' : Fin 5, j'.val = j.val + 1 → step01 (y j) (y j')

private theorem P_iff (n : ℕ) (y : Fin 5 → ℕ) : P n y ↔ ∃ t < 4 ^ 5, K n t ∧ r n t = y := by
  constructor
  · intro h
    have l (j) : max n j.val - y j < 4 := by have := h.1 j; omega
    let t := finFunctionFinEquiv fun j => (⟨_, l j⟩ : Fin 4)
    have e (j : ℕ) (hj : j < 5) : g t j = max n j - y ⟨j, hj⟩ := by
      rw [← dig t j t.2 hj]
      exact congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply _) _)
    have f (j : ℕ) (hj : j < 5) : d n t j = y ⟨j, hj⟩ := by
      have : _ ≤ max n j := (h.1 ⟨j, hj⟩).1
      rw [d, e j hj]
      omega
    refine ⟨t, t.2, fun j hj => ⟨by rw [e j hj]; omega, fun hj' => ?_⟩, funext fun j => f j j.2⟩
    rw [f j hj, f _ hj']
    exact h.2 _ _ rfl
  · rintro ⟨t, -, h, rfl⟩
    refine ⟨fun j => ?_, fun j j' e => ?_⟩
    · have := (h j j.2).1
      have : g t j < 4 := Nat.mod_lt _ (by norm_num)
      simp only [d]
      omega
    · have := (h j j.2).2 (by omega)
      rwa [← e] at this

/-- Two consecutive rows that fit. -/
private def V (y y' : Fin 5 → ℕ) : Prop := ∀ j j' : Fin 5, j'.val = j.val ∨ j'.val = j.val + 1 → step01 (y j) (y' j')

private theorem V_iff (n s t : ℕ) : V (r n s) (r (n + 1) t) ↔ ∀ j < 5, Q n t j (g s j) :=
  ⟨fun h j hj => ⟨h ⟨j, hj⟩ ⟨j, hj⟩ (.inl rfl), fun hj' => h ⟨j, hj⟩ ⟨j + 1, hj'⟩ (.inr rfl)⟩, fun h j j' e => by
    have := h j j.2
    rcases e with e | e
    · obtain rfl := Fin.ext e
      exact this.1
    · have := this.2 (by omega)
      rwa [← e] at this⟩

/-- The arrays counted by F. -/
private noncomputable def E : (n : ℕ) → ℕ → Finset (Fin (n + 1) → Fin 5 → ℕ)
  | 0, t => if K 0 t then {fun _ => r 0 t} else ∅
  | n + 1, t => if K (n + 1) t then ((Finset.range (4 ^ 5)).filter fun s => ∀ j < 5, Q n t j (g s j)).biUnion fun s =>
      (E n s).image fun x => (Fin.snoc x (r (n + 1) t) : Fin (n + 2) → Fin 5 → ℕ) else ∅

private theorem mem (n t : ℕ) (x : Fin (n + 1) → Fin 5 → ℕ) (ht : t < 4 ^ 5) : x ∈ E n t ↔ K n t ∧ x (Fin.last n) = r n t ∧
    (∀ k, P k.val (x k)) ∧ ∀ k : Fin n, V (x k.castSucc) (x k.succ) := by
  induction n generalizing t with
  | zero =>
    rw [E]
    split_ifs with h
    · rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨h, rfl, fun k => (P_iff _ _).2 ⟨t, ht, by rwa [show k.val = 0 by omega], by simp only [show k.val = 0 by omega]⟩, fun k => k.elim0⟩
      · exact fun g => funext fun k => by rw [← g.2.1, show k = Fin.last 0 from Fin.ext (by rw [Fin.val_last]; omega)]
    · simp [h]
  | succ n ih =>
    rw [E]
    split_ifs with h
    · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨s, ⟨hs, c⟩, y, hy, rfl⟩
        obtain ⟨-, l, p, v⟩ := (ih s y hs).1 hy
        refine ⟨h, Fin.snoc_last _ _, Fin.forall_fin_succ'.2 ⟨fun k => ?_, ?_⟩, Fin.forall_fin_succ'.2 ⟨fun k => ?_, ?_⟩⟩
        · rw [Fin.snoc_castSucc]
          exact p k
        · rw [Fin.snoc_last]
          exact (P_iff _ _).2 ⟨t, ht, h, rfl⟩
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact v k
        · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, l]
          exact (V_iff n s t).2 c
      · rintro ⟨-, l, p, v⟩
        obtain ⟨p, -⟩ := Fin.forall_fin_succ'.1 p
        obtain ⟨v, w⟩ := Fin.forall_fin_succ'.1 v
        obtain ⟨s, hs, ks, e⟩ := (P_iff _ _).1 (p (Fin.last n))
        rw [Fin.succ_last, l, ← e] at w
        refine ⟨s, ⟨hs, (V_iff n s t).1 w⟩, Fin.init x, (ih s _ hs).2 ⟨ks, e.symm, p, fun k => ?_⟩, ?_⟩
        · have := v k
          rwa [Fin.succ_castSucc] at this
        · rw [← l]
          exact Fin.snoc_init_self x
    · simp [h]

private theorem sn {n : ℕ} (y : Fin 5 → ℕ) : Function.Injective fun x : Fin (n + 1) → Fin 5 → ℕ => (Fin.snoc x y : Fin (n + 2) → Fin 5 → ℕ) :=
  fun x x' h => by simpa only [Fin.init_snoc] using congrArg Fin.init h

private theorem disj {n s t : ℕ} (hs : s < 4 ^ 5) (ht : t < 4 ^ 5) {x} (h : x ∈ E n s) (k : x ∈ E n t) : s = t :=
  ext hs ht ((mem n s x hs).1 h).1 ((mem n t x ht).1 k).1 (((mem n s x hs).1 h).2.1.symm.trans ((mem n t x ht).1 k).2.1)

private theorem card_E (n t : ℕ) : (E n t).card = F n t := by
  induction n generalizing t with
  | zero =>
    change _ = if K 0 t then 1 else 0
    rw [E]
    split_ifs <;> rfl
  | succ n ih =>
    rw [E, F_succ]
    split_ifs with h
    · rw [Finset.card_biUnion, Finset.sum_filter]
      · refine Finset.sum_congr rfl fun s _ => if_congr Iff.rfl ?_ rfl
        rw [Finset.card_image_of_injective _ (sn _), ih]
      · intro s hs s' hs' o
        refine Finset.disjoint_left.2 fun x h k => o ?_
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨y', hy', e⟩ := Finset.mem_image.1 k
        obtain rfl := sn _ e
        exact disj (Finset.mem_range.1 (Finset.mem_filter.1 hs).1) (Finset.mem_range.1 (Finset.mem_filter.1 hs').1) hy hy'
    · rfl

/-- The condition on the last row. -/
private def l (t : ℕ) : Prop := g t 4 = 3

private instance (t : ℕ) : Decidable (l t) := by
  unfold l
  infer_instance

private theorem good_iff (n : ℕ) (x : Fin (n + 1) → Fin 5 → ℕ) : good (n + 1) x ↔ ∃ t < 4 ^ 5, l t ∧ x ∈ E n t := by
  constructor
  · rintro ⟨h0, hc, hb, h1, h2, h3⟩
    have u (i : ℕ) (hi : i < n + 1) : ∀ (j : ℕ) (hj : j < 5), x ⟨i, hi⟩ ⟨j, hj⟩ ≤ max i j := by
      induction i with
      | zero =>
        intro j hj
        induction j with
        | zero => rw [h0 _ _ rfl rfl]; exact Nat.zero_le _
        | succ j ih =>
          have := ih (by omega)
          have := h1 ⟨0, hi⟩ ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl
          unfold step01 at this
          omega
      | succ i ih =>
        rintro (_ | j) hj
        · have := ih (by omega) 0 hj
          have := h2 ⟨i, by omega⟩ ⟨i + 1, hi⟩ ⟨0, hj⟩ rfl
          unfold step01 at this
          omega
        · have := ih (by omega) j (by omega)
          have := h3 ⟨i, by omega⟩ ⟨i + 1, hi⟩ ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl rfl
          unfold step01 at this
          omega
    have p (k : Fin (n + 1)) : P k.val (x k) := ⟨fun j => ⟨u k k.2 j j.2, (hb k j).1⟩, h1 k⟩
    obtain ⟨t, ht, k, e⟩ := (P_iff _ _).1 (p (Fin.last n))
    refine ⟨t, ht, ?_, (mem n t x ht).2 ⟨k, e.symm, p, fun k j j' e => ?_⟩⟩
    · have := hc (Fin.last n) ⟨4, by omega⟩ rfl rfl
      have := congrFun e ⟨4, by omega⟩
      have := (k 4 (by omega)).1
      simp only [l, r, d, Fin.val_last] at *
      omega
    · rcases e with e | e
      · rw [Fin.ext e]
        exact h2 _ _ j rfl
      · exact h3 _ _ j j' rfl e
  · rintro ⟨t, ht, c, h⟩
    obtain ⟨k, e, p, v⟩ := (mem n t x ht).1 h
    have w (i i' : Fin (n + 1)) (h : i'.val = i.val + 1) : V (x i) (x i') := by
      have := v ⟨i, by omega⟩
      rwa [show (⟨i, by omega⟩ : Fin n).succ = i' from Fin.ext h.symm] at this
    refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_, fun i j => ?_, fun i => (p i).2, fun i i' j h => w i i' h j j (.inl rfl), fun i i' j j' h h' => w i i' h j j' (.inr h')⟩
    · have := ((p i).1 j).1
      omega
    · obtain rfl : i = Fin.last n := Fin.ext (by rw [Fin.val_last]; omega)
      obtain rfl : j = ⟨4, by decide⟩ := Fin.ext (by dsimp only; omega)
      have := congrFun e ⟨4, by omega⟩
      have := (k 4 (by omega)).1
      simp only [l, r, d, Fin.val_last] at *
      omega
    · have := (p i).1 j
      omega

/-- The count, for n + 1 rows. -/
private noncomputable def b (n : ℕ) : ℕ := z (fun _ _ => True) (fun t => if l t then F n t else 0) 5 0

private theorem b_eq (n : ℕ) : b n = ∑ t ∈ Finset.range (4 ^ 5), if l t then F n t else 0 := by
  rw [b, z_eq]
  simp

private theorem a_eq (n : ℕ) : a (n + 1) = b n := by
  have : {x | good (n + 1) x} = (((Finset.range (4 ^ 5)).filter l).biUnion (E n) : Set _) := by
    ext x
    simp [good_iff, and_assoc]
  rw [a, this, Set.ncard_coe_finset, Finset.card_biUnion, b_eq, Finset.sum_filter]
  · simp only [card_E]
  · exact fun s hs t ht o => Finset.disjoint_left.2 fun x h k =>
      o (disj (Finset.mem_range.1 (Finset.mem_filter.1 hs).1) (Finset.mem_range.1 (Finset.mem_filter.1 ht).1) h k)

/-- From row 8 on nothing depends on the row number. -/
private theorem F_st (n t : ℕ) (ht : t < 4 ^ 5) : F (n + 8 + 1) t =
    if K 8 t then ∑ s ∈ Finset.range (4 ^ 5), if ∀ j < 5, Q 8 t j (g s j) then F (n + 8) s else 0 else 0 := by
  have q (s j) : g s j < 4 := Nat.mod_lt _ (by norm_num)
  rw [F_succ]
  refine if_congr (forall₂_congr fun j hj => ?_) (Finset.sum_congr rfl fun s _ => if_congr (forall₂_congr fun j hj => ?_) rfl rfl) rfl
  · have := q t j
    have := q t (j + 1)
    simp only [step01, d]
    omega
  · have := q t j
    have := q t (j + 1)
    have := q s j
    simp only [Q, step01, d]
    omega

set_option maxHeartbeats 2000000 in
private theorem rec (n : ℕ) : ∀ t < 4 ^ 5, (F (n + 4 + 8) t - 4 * F (n + 3 + 8) t + 6 * F (n + 2 + 8) t - 4 * F (n + 1 + 8) t + F (n + 0 + 8) t : ℤ) = 0 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro t ht
    simp only [show n + 1 + 4 + 8 = n + 4 + 8 + 1 by omega, show n + 1 + 3 + 8 = n + 3 + 8 + 1 by omega, show n + 1 + 2 + 8 = n + 2 + 8 + 1 by omega, show n + 1 + 1 + 8 = n + 1 + 8 + 1 by omega, show n + 1 + 0 + 8 = n + 0 + 8 + 1 by omega, F_st _ t ht]
    by_cases h : K 8 t
    · simp only [h, if_true, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun s hs => ?_
      split_ifs
      · exact ih s (Finset.mem_range.1 hs)
      · simp
    · simp [h]

private def v : List ℤ := [0, 4, 14, 34, 69, 69, 3072, 39758, 228484, 775433, 1932763, 3965261, 7139167]

private theorem v_eq : ∀ n < 13, 0 < n → (a n : ℤ) = v[n]! := by
  have : ∀ n < 12, (b n : ℤ) = v[n + 1]! := by decide +kernel
  rintro (_ | n) h g
  · omega
  · rw [a_eq]
    exact this n (by omega)

private theorem a_rec (m : ℕ) : (a (m + 13) : ℤ) = 4 * a (m + 12) - 6 * a (m + 11) + 4 * a (m + 10) - a (m + 9) := by
  have : (b (m + 4 + 8) - 4 * b (m + 3 + 8) + 6 * b (m + 2 + 8) - 4 * b (m + 1 + 8) + b (m + 0 + 8) : ℤ) = 0 := by
    simp only [b_eq, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun t ht => ?_
    split_ifs
    · exact rec m t (Finset.mem_range.1 ht)
    · simp
  simp only [← a_eq, Nat.add_assoc, Nat.reduceAdd] at this
  linear_combination this

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem gf : mk (fun n => if n < 1 then 0 else (a n : ℤ)) * (X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 - 4 * X + 1) = 1453 * X ^ 12 + 12629 * X ^ 11 + 45975 * X ^ 10 + 87826 * X ^ 9 + 87677 * X ^ 8 + 27642 * X ^ 7 + 3088 * X ^ 6 - 55 * X ^ 5 + X ^ 4 + 2 * X ^ 3 - 2 * X ^ 2 + 4 * X := by
  have e (k n : ℕ) [k.AtLeastTwo] (φ : PowerSeries ℤ) :
      coeff n ((OfNat.ofNat k : PowerSeries ℤ) * φ) = OfNat.ofNat k * coeff n φ := by
    rw [← map_ofNat C, coeff_C_mul]
  have x (n : ℕ) (φ : PowerSeries ℤ) : coeff n (X * φ) = if 1 ≤ n then coeff (n - 1) φ else 0 := by
    simpa using coeff_X_pow_mul' φ 1 n
  ext n
  simp only [mul_comm (mk _), sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, map_neg, neg_mul, e, x, coeff_X_pow_mul', coeff_mk,
    coeff_X_pow, coeff_X, coeff_one]
  by_cases h : n < 13
  · have w (k) (hk : k < 13) : (if k < 1 then 0 else (a k : ℤ)) = v[k]! := by
      split_ifs with g
      · rw [show k = 0 by omega]; rfl
      · exact v_eq k hk (by omega)
    simp only [w _ h, w _ ((Nat.sub_le n _).trans_lt h)]
    clear w
    norm_cast
    revert n
    decide +kernel
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    simp [a_rec m] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a253001.main := by
  refine ⟨?_, fun n h => ?_⟩
  · have := gf
    simp only [Nat.lt_one_iff] at this
    linear_combination this
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact a_rec m

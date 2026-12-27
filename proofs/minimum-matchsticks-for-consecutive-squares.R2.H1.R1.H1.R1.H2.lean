import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @ddanila
-- This is the disjoint-start check for the inward projection, using
-- @S-Cassini-5895's reduction #379544 with the weights of @yi908478-oss
-- and @justinehler and the charging argument of #378892.
-- Source: https://oeis.org/A294249

open Finset
namespace StickCert


-- The functions in the statement, named for the simulation proof.
abbrev Z := ZMod 144
def W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
def span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val
def holes (A : Finset (ZMod 144)) : Finset ℕ :=
    (Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : ZMod 144) ∉ A
def gap (A : Finset (ZMod 144)) := (holes A).sup id
def oldWeight (A : Finset (ZMod 144)) : ℕ :=
    ∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)
def chargeFloor (A : Finset (ZMod 144)) (r : ℕ) : ℕ :=
    let e := oldWeight A
    let G := holes A
    ∑ t ∈ Icc 1 (gap A),
      let s := e + ∑ d ∈ G.filter (fun d => t ≤ d), W d
      max r (min 13 (Nat.sqrt ((s-1)/10000) + 1) - A.card)
def finish (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    decide (b ≤ gap A) ||
    (decide (b ≤ gap A + 3) &&
     (List.finRange 144).all (fun a => let x : ZMod 144 := a;
         decide (∃ d ∈ holes A, 3 ≤ d ∧ x + (d : ZMod 144) ∉ A ∧ x - (d : ZMod 144) ∉ A)))
def advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    let paid2 := decide (b ≤ 2*k ∨ b ≤ chargeFloor A 2)
    (List.finRange 144).all fun a =>
      let x : ZMod 144 := a
      let y : ZMod 144 := x + (k : ZMod 144)
      if x ∈ A ∨ y ∈ A then f (insert x (insert y A)) (b-k)
      else paid2 || f (insert x (insert y A)) (b-2*k)

-- One field of 32 bits for each coordinate or distance. Keep both
-- orientations of the occupied sites. Each insertion adds a rotated
-- copy of the weight row to the cost for every future insertion.
-- A missing distance d contributes W d in slot d-1. Multiplication by
-- ones and a shift give all 45 sums over missing distances at least t.
-- The top bits count the active levels and threshold crossings.
def tab : ℕ := 0x4c00000130000002aa000004b60000075200000a7800000e2000001246000016e200001be8000021500000270f00002d1b00003366000039e60000408e0000475000004e20000054ed00005bae00006255000068d600006f220000752d00007aeb000080540000855a000089f500008e1b000091c5000094ea000097860000999200009b0c00009bf000009c3c00009bf000009b0c0000999200009786000094ea000091c500008e1b000089f50000855a0000805400007aeb0000752d00006f22000068d60000625500005bae000054ed00004e20000047500000408e000039e60000336600002d1b0000270f0000215000001be8000016e20000124600000e2000000a7800000752000004b6000002aa000001300000004c000000000000004c00000130000002aa000004b60000075200000a7800000e2000001246000016e200001be8000021500000270f00002d1b00003366000039e60000408e0000475000004e20000054ed00005bae00006255000068d600006f220000752d00007aeb000080540000855a000089f500008e1b000091c5000094ea000097860000999200009b0c00009bf000009c3c00009bf000009b0c0000999200009786000094ea000091c500008e1b000089f50000855a0000805400007aeb0000752d00006f22000068d60000625500005bae000054ed00004e20000047500000408e000039e60000336600002d1b0000270f0000215000001be8000016e20000124600000e2000000a7800000752000004b6000002aa000001300000004c000000000000004c00000130000002aa000004b60000075200000a7800000e2000001246000016e200001be8000021500000270f00002d1b00003366000039e60000408e0000475000004e20000054ed00005bae00006255000068d600006f220000752d00007aeb000080540000855a000089f500008e1b000091c5000094ea000097860000999200009b0c00009bf000009c3c00009bf000009b0c0000999200009786000094ea000091c500008e1b000089f50000855a0000805400007aeb0000752d00006f22000068d60000625500005bae000054ed00004e20000047500000408e000039e60000336600002d1b0000270f0000215000001be8000016e20000124600000e2000000a7800000752000004b6000002aa000001300000004c000000000000004c00000130000002aa000004b60000075200000a7800000e2000001246000016e200001be8000021500000270f00002d1b00003366000039e60000408e0000475000004e20000054ed00005bae00006255000068d600006f220000752d00007aeb000080540000855a000089f500008e1b000091c5000094ea000097860000999200009b0c00009bf000009c3c00009bf000009b0c0000999200009786000094ea000091c500008e1b000089f50000855a0000805400007aeb0000752d00006f22000068d60000625500005bae000054ed00004e20000047500000408e000039e60000336600002d1b0000270f0000215000001be8000016e20000124600000e2000000a7800000752000004b6000002aa000001300000004c00000000
def initialH : ℕ := 0x855a000089f500008e1b000091c5000094ea000097860000999200009b0c00009bf000009c3c00009bf000009b0c0000999200009786000094ea000091c500008e1b000089f50000855a0000805400007aeb0000752d00006f22000068d60000625500005bae000054ed00004e20000047500000408e000039e60000336600002d1b0000270f0000215000001be8000016e20000124600000e2000000a7800000752000004b6000002aa000001300000004c
def ones : ℕ := 0x10000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001
def tags : ℕ := 0x800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000
def bias : ℕ := 0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
def field : ℕ := 4294967296

structure S where
  xs : List ℕ
  plus : ℕ
  minus : ℕ
  h : ℕ
  vec : ℕ
  e : ℕ

def slot (z i : ℕ) := (z >>> (32*i)) % field
def occ (s : S) (x : ℕ) : Bool := slot s.plus x != 0
def mark (x : ℕ) : ℕ := (4294967295 <<< (32*x)) ||| (4294967295 <<< (32*(144+x)))

def put (s : S) (x : ℕ) : S :=
  let hits := (s.plus >>> (32*(x+1))) ||| (s.minus >>> (32*((144-x)+1)))
  ⟨x :: s.xs, s.plus ||| mark x, s.minus ||| mark (144-x),
    s.h ^^^ (s.h &&& hits), s.vec + (tab >>> (32*(144-x))), s.e + slot s.vec x⟩

def add (s : S) (x : ℕ) : S := if occ s x then s else put s x

def suffix (h : ℕ) := (h * ones) >>> 1408
def count (v : ℕ) := (v >>> 31) % 4294967295
def extra (v z : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => count ((z + ones*(2147483647 - 10000*(12-i)*(12-i))) &&& v) + extra v z i

def bill (v z k c r : ℕ) := k*r + extra v z (13-(c+r))

def run (f : S → ℕ → Bool) (s : S) (b : ℕ) : Bool :=
  let a := suffix s.h
  let v := (a+bias) &&& tags
  let k := count v
  let z := a + ones*s.e
  if b ≤ k then true else if k = 0 then false else
  if b ≤ bill v z k s.xs.length 1 then true else
  if b ≤ 2*k ∨ b ≤ bill v z k s.xs.length 2 then
    s.xs.all fun x =>
      f (add s ((x+k)%144)) (b-k) && f (add s ((x+144-k)%144)) (b-k)
  else
    (List.range 144).all fun x =>
      let y := (x+k)%144
      f (add (add s y) x) (if occ s x || occ s y then b-k else b-2*k)

def last (s : S) (b : ℕ) := decide (b ≤ count ((suffix s.h+bias) &&& tags))

def search : ℕ → S → ℕ → Bool
  | 0 => last
  | n+1 => run (search n)

def start (x : ℕ) := add (add (add (add (add ⟨[],0,0,initialH,0,0⟩ 46) 47) 0) ((x+45)%144)) x

def free (x : ℕ) :=
  !([0,47,46].contains x || [0,47,46].contains ((x+45)%144))
def ok (x : ℕ) := !free x || search 7 (start x) 218

-- Arithmetic within the fields when no carries are possible.
theorem fp : 0 < field := by decide
theorem f2 : field = 2^32 := by decide

theorem sl (z i : ℕ) : slot z i = z / field^i % field := by
  rw [slot, Nat.shiftRight_eq_div_pow, f2, pow_mul]

theorem sl_zero (z : ℕ) : slot z 0 = z % field := by simp [sl]

theorem sl_shift (z x i : ℕ) : slot (z >>> (32*x)) i = slot z (x+i) := by
  simp only [slot, Nat.mul_add, Nat.shiftRight_add]

theorem sl_div (z i : ℕ) : slot (z / field) i = slot z (i+1) := by
  simp only [sl, Nat.div_div_eq_div_mul, pow_succ']

@[simp] theorem sl_nul (i : ℕ) : slot 0 i = 0 := by simp [sl]
theorem sl_small (x i : ℕ) (h : x < field) : slot x (i+1) = 0 := by
  rw [← sl_div, Nat.div_eq_of_lt h, sl_nul]

theorem sl_add (x y k : ℕ) (h : ∀ i ≤ k, slot x i + slot y i < field) :
    slot (x+y) k = slot x k + slot y k := by
  induction k generalizing x y with
  | zero =>
    simp only [sl_zero]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by simpa [sl_zero] using h 0 le_rfl)]
  | succ k ih =>
    rw [← sl_div, Nat.add_div fp, if_neg (by simpa [sl_zero] using not_le.mpr (h 0 (by omega))),
        Nat.add_zero, ih, sl_div, sl_div]
    intro i hi
    rw [sl_div, sl_div]
    exact h _ (by omega)

theorem sl_sum {α : Type} (s : Finset α) (f : α → ℕ) (k : ℕ)
    (h : ∀ i ≤ k, (∑ a ∈ s, slot (f a) i) < field) :
    slot (∑ a ∈ s, f a) k = ∑ a ∈ s, slot (f a) k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha] at h ⊢
    have help : ∀ i ≤ k, slot (∑ b ∈ s, f b) i = ∑ b ∈ s, slot (f b) i := by
      intro i hi
      exact ih i fun j hj => lt_of_le_of_lt (Nat.le_add_left _ _) (h j (hj.trans hi))
    rw [sl_add, help k le_rfl]
    intro i hi
    rw [help i hi]
    exact h i hi

theorem sl_or (x y i : ℕ) : slot (x ||| y) i = slot x i ||| slot y i := by
  have aux : (x ||| y) >>> (32*i) = (x >>> (32*i)) ||| (y >>> (32*i)) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp [Nat.testBit_shiftRight]
  simp only [slot, aux, f2, Nat.or_mod_two_pow]

theorem sl_and (x y i : ℕ) : slot (x &&& y) i = slot x i &&& slot y i := by
  have aux : (x &&& y) >>> (32*i) = (x >>> (32*i)) &&& (y >>> (32*i)) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp [Nat.testBit_shiftRight]
  simp only [slot, aux, f2, Nat.and_mod_two_pow]

theorem sl_xor (x y i : ℕ) : slot (x ^^^ y) i = slot x i ^^^ slot y i := by
  have aux : (x ^^^ y) >>> (32*i) = (x >>> (32*i)) ^^^ (y >>> (32*i)) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp [Nat.testBit_shiftRight]
  simp only [slot, aux, f2, Nat.xor_mod_two_pow]

theorem sl_mul_pow (x j i : ℕ) :
    slot (x * field^j) i = if j ≤ i then slot x (i-j) else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    cases i with
    | zero => simp [sl_zero]
    | succ i =>
      rw [← sl_div, Nat.mul_div_cancel _ fp, ih]
      simp

theorem sl_single (m j i : ℕ) (hm : m < field) :
    slot (m <<< (32*j)) i = if j = i then m else 0 := by
  rw [Nat.shiftLeft_eq, pow_mul, ← f2, sl_mul_pow]
  rcases lt_trichotomy j i with lt|eq|gt
  · rw [if_pos lt.le, if_neg lt.ne, show i-j = i-j-1+1 by omega, sl_small _ _ hm]
  · subst i
    simp [sl_zero, Nat.mod_eq_of_lt hm]
  · rw [if_neg (by omega), if_neg (by omega)]

-- Decode the constants. Reducing a string of 0/1 fields modulo
-- 2^32-1 adds their values, so the top-bit counts are ordinary sums.
theorem decode (x n : ℕ) :
    x % field^n = ∑ i ∈ range n, field^i * slot x i := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Nat.mod_pow_succ, ih, sum_range_succ, sl]

theorem sl_hi (x i : ℕ) (h : x < field^i) : slot x i = 0 := by
  rw [sl, Nat.div_eq_of_lt h, Nat.zero_mod]

theorem sl_ones (i : ℕ) (hi : i < 45) : slot ones i = 1 :=
  (show ∀ j : Fin 45, slot ones j.val = 1 by decide +kernel) ⟨i,hi⟩

theorem sl_tags (i : ℕ) (hi : i < 45) : slot tags i = 2^31 :=
  (show ∀ j : Fin 45, slot tags j.val = 2^31 by decide +kernel) ⟨i,hi⟩

theorem sl_bias (i : ℕ) (hi : i < 45) : slot bias i = 2147483647 :=
  (show ∀ j : Fin 45, slot bias j.val = 2147483647 by decide +kernel) ⟨i,hi⟩

theorem sl_tab (i : ℕ) (hi : i < 288) : slot tab i = W (i % 144) + W ((288-i) % 144) :=
  (show ∀ j : Fin 288, slot tab j.val = W (j.val % 144) + W ((288-j.val) % 144) by
    decide +kernel) ⟨i,hi⟩

theorem sl_init (i : ℕ) (hi : i < 45) : slot initialH i = W (i+1) :=
  (show ∀ j : Fin 45, slot initialH j.val = W (j.val + 1) by decide +kernel) ⟨i,hi⟩

theorem W_lt (i : ℕ) : W i < 65536 := Nat.mod_lt _ (by decide)

theorem W_pos (i : ℕ) (hi : i < 45) : 0 < W (i+1) :=
  (show ∀ j : Fin 45, 0 < W (j.val+1) by decide +kernel) ⟨i,hi⟩

theorem W_iff (i : ℕ) (hi : i < 144) : (if 1 ≤ i ∧ i ≤ 71 then W i else 0) = W i :=
  (show ∀ j : Fin 144, (if 1 ≤ j.val ∧ j.val ≤ 71 then W j.val else 0) = W j.val by
    decide +kernel) ⟨i,hi⟩

theorem ones_sum : ones = ∑ i ∈ range 45, field^i := by
  have h : ones < field^45 := by decide +kernel
  rw [← Nat.mod_eq_of_lt h, decode]
  exact sum_congr rfl fun i hi => by rw [sl_ones i (mem_range.mp hi), Nat.mul_one]

theorem sl_rep (x i : ℕ) (hx : x < field) (hi : i < 45) : slot (ones*x) i = x := by
  have one : ∀ t ≤ i, (∑ j ∈ range 45, slot (x * field^j) t) = x := by
    intro t ht
    have e : ∀ j : ℕ, slot (x*field^j) t = if j = t then x else 0 := by
      intro j
      rw [f2, ← pow_mul, ← Nat.shiftLeft_eq, sl_single _ _ _ hx]
    simp only [e]
    simp [lt_of_le_of_lt ht hi]
  rw [ones_sum, Nat.mul_comm, Finset.mul_sum, sl_sum, one i le_rfl]
  exact fun j hj => by rw [one j hj]; exact hx

theorem count_slots (v : ℕ) (hv : v ≤ tags) (f : ℕ → ℕ)
    (hf : ∀ i < 45, slot v i = 2^31 * f i) (hs : ∀ i < 45, f i ≤ 1) :
    count v = ∑ i ∈ range 45, f i := by
  have hv' : v < field^45 := lt_of_le_of_lt hv (by decide +kernel)
  have he : v = 2^31 * ∑ i ∈ range 45, field^i * f i := by
    rw [← Nat.mod_eq_of_lt hv', decode, Finset.mul_sum]
    exact sum_congr rfl fun i hi => by rw [hf i (mem_range.mp hi)]; ring
  have ht : (∑ i ∈ range 45, f i) ≤ 45 := by
    calc
      _ ≤ ∑ _i ∈ range 45, (1 : ℕ) := sum_le_sum fun i hi => hs i (mem_range.mp hi)
      _ = 45 := by simp
  rw [count, he, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by decide)]
  have h : (∑ i ∈ range 45, field^i * f i) ≡ ∑ i ∈ range 45, f i [MOD 4294967295] := by
    apply Nat.ModEq.sum
    intro i _
    have ha : field ≡ 1 [MOD 4294967295] := by decide
    simpa using (ha.pow i).mul_right (f i)
  unfold Nat.ModEq at h
  rw [h, Nat.mod_eq_of_lt (by omega)]

theorem sl_cmp (x : ℕ) (hx : x < 2147483648) (u : ℕ) (hu : u < 2147483648) :
    (x + (2147483647-u)) &&& 2^31 = if u < x then 2^31 else 0 := by
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : u < x
  · have hh : (x + (2147483647-u)) / 2147483648 % 2 = 1 := by omega
    simp [h, hh]
  · have hh : (x + (2147483647-u)) / 2147483648 % 2 = 0 := by omega
    simp [h, hh]

-- The active levels are exactly 1 through the greatest missing distance.
def HRep (h : ℕ) (A : Finset Z) : Prop :=
  ∀ i, slot h i = if i+1 ∈ holes A then W (i+1) else 0

def level (A : Finset Z) (t : ℕ) := ∑ d ∈ (holes A).filter (fun d => t ≤ d), W d

theorem hole_bd {A : Finset Z} {d : ℕ} (hd : d ∈ holes A) : 1 ≤ d ∧ d ≤ 45 :=
  mem_Icc.mp (mem_filter.mp hd).1

theorem gap_le (A : Finset Z) : gap A ≤ 45 :=
  Finset.sup_le fun _ h => (hole_bd h).2

theorem ht_le {A : Finset Z} {d : ℕ} (hd : d ∈ holes A) : d ≤ gap A :=
  le_sup (f := id) hd

theorem pos_level (A : Finset Z) (i : ℕ) : 0 < level A (i+1) ↔ i < gap A := by
  constructor
  · intro hp
    by_contra! h
    have : (holes A).filter (fun d => i+1 ≤ d) = ∅ := by
      ext d
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun ⟨hd,hb⟩ => by have := ht_le hd; omega
    rw [level, this, sum_empty] at hp
    exact Nat.lt_irrefl _ hp
  · intro hi
    have hne : (holes A).Nonempty := by
      by_contra! hn
      simp [gap, hn] at hi
    obtain ⟨d,hd,he⟩ := exists_mem_eq_sup (holes A) hne id
    change gap A = d at he
    have h := hole_bd hd
    have hp : 0 < W d := by
      rw [show d = d-1+1 by omega]
      exact W_pos _ (by omega)
    exact lt_of_lt_of_le hp (single_le_sum (f:=W) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hd, show i+1 ≤ d by omega⟩))

theorem sl_vec (h : ℕ) (A : Finset Z) (hh : HRep h A) (i : ℕ) :
    slot (suffix h) i = ∑ j ∈ range 45, slot h (i+j) := by
  have sm : ∀ t, (∑ j ∈ range 45, slot (h * field^j) t) ≤ 45 * 65536 := by
    intro t
    calc
      _ ≤ ∑ _j ∈ range 45, (65536 : ℕ) := by
        apply sum_le_sum
        intro j _
        rw [sl_mul_pow, hh]
        split_ifs
        · exact (W_lt _).le
        all_goals exact Nat.zero_le _
      _ = _ := by simp
  change slot ((h * ones) >>> (32*44)) i = _
  rw [sl_shift, ones_sum, Finset.mul_sum, sl_sum _ _ _ (fun j _ =>
    lt_of_le_of_lt (sm j) (by decide)), ← sum_range_reflect (fun j => slot h (i+j)) 45]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [sl_mul_pow, if_pos (by omega)]
  congr 1
  omega

theorem level_eq {h : ℕ} {A : Finset Z} (hh : HRep h A) (i : ℕ) :
    slot (suffix h) i = level A (i+1) := by
  rw [sl_vec h A hh, level]
  unfold HRep at hh
  simp only [hh]
  rw [← sum_filter]
  apply sum_bij (fun j _ => i+j+1)
  · intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).2, by omega⟩
  · intro j _ k _ he
    omega
  · intro d hd
    obtain ⟨hd,hl⟩ := mem_filter.mp hd
    have hb := hole_bd hd
    refine ⟨d-(i+1), mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    rwa [show i+(d-(i+1))+1=d by omega]
  · intros
    rfl

theorem level_small (A : Finset Z) (i : ℕ) : level A i ≤ 45*65536 := by
  let G := (holes A).filter fun d => i ≤ d
  have hc : G.card ≤ 45 := by
    have sub : G ⊆ Icc 1 45 := fun _ h => mem_Icc.mpr (hole_bd (mem_filter.mp h).1)
    exact le_trans (card_le_card sub) (by decide +kernel)
  calc
    _ ≤ ∑ _d ∈ G, (65536 : ℕ) := sum_le_sum fun d _ => (W_lt d).le
    _ = G.card * 65536 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

theorem sl_live {h : ℕ} {A : Finset Z} (hh : HRep h A) (i : ℕ) (hi : i < 45) :
    slot ((suffix h+bias) &&& tags) i = if i < gap A then 2^31 else 0 := by
  have bound : ∀ j ≤ i, slot (suffix h) j + slot bias j < field := by
    intro j hj
    rw [level_eq hh, sl_bias j (hj.trans_lt hi)]
    exact lt_of_le_of_lt (Nat.add_le_add_right (level_small A (j+1)) 2147483647) (by decide)
  have hs : slot (suffix h + bias) i = level A (i+1) + 2147483647 :=
    (sl_add (suffix h) bias i bound).trans (congrArg₂ Nat.add (level_eq hh i) (sl_bias i hi))

  have lt : level A (i+1) < 2147483648 := lt_of_le_of_lt (level_small A _) (by decide)
  have eh := sl_cmp (level A (i+1)) lt 0 (by decide)
  simp only [Nat.sub_zero, pos_level A i] at eh
  have res := (sl_and (suffix h + bias) tags i).trans
    ((congrArg₂ (fun x y : ℕ => x &&& y) hs (sl_tags i hi)).trans eh)
  exact res

theorem shorten (k : ℕ) (hk : k ≤ 45) (f : ℕ → ℕ) :
    (∑ i ∈ range 45, if i < k then f i else 0) = ∑ i ∈ range k, f i := by
  rw [← sum_filter]
  have he : (range 45).filter (fun i => i < k) = range k := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  rw [he]

theorem gap_eq {h : ℕ} {A : Finset Z} (hh : HRep h A) :
    count ((suffix h+bias) &&& tags) = gap A := by
  have ht : ((suffix h+bias) &&& tags) ≤ tags := Nat.and_le_right
  rw [count_slots ((suffix h+bias) &&& tags) ht (fun i => if i < gap A then 1 else 0)]
  · rw [shorten _ (gap_le A) (fun _ => 1)]
    simp
  · intro i hi
    rw [sl_live hh i hi]
    split <;> simp
  · intro i _
    split <;> omega

-- Recover the truncated square root by testing the integer squares
-- above the guaranteed payment. Interchange the sums by adding one
-- threshold at a time.
theorem cardZ (A : Finset Z) : A.card ≤ 144 := by
  simpa only [Z, ZMod.card] using card_le_univ A

theorem old_small (A : Finset Z) : oldWeight A ≤ 144*144*65536 := by
  let G := (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71)
  have hc : G.card ≤ 144 * 144 := by
    refine le_trans (card_filter_le _ _) ?_
    rw [card_product]
    exact Nat.mul_le_mul (cardZ A) (cardZ A)
  calc
    _ ≤ ∑ _p ∈ G, (65536 : ℕ) := sum_le_sum fun p _ => (W_lt _).le
    _ = G.card * 65536 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

def energy (A : Finset Z) (i : ℕ) := oldWeight A + level A (i+1)

theorem e_lt (A : Finset Z) (i : ℕ) : energy A i < 2147483648 :=
  lt_of_le_of_lt (Nat.add_le_add (old_small A) (level_small A (i+1))) (by decide)

theorem energy_slots {h : ℕ} {A : Finset Z} (hh : HRep h A) (i : ℕ) (hi : i < 45) :
    slot (suffix h + ones * oldWeight A) i = energy A i := by
  have he : oldWeight A < field := lt_of_le_of_lt (old_small A) (by decide)
  rw [sl_add, level_eq hh, sl_rep _ _ he hi, Nat.add_comm]
  · rfl
  · intro j hj
    rw [level_eq hh, sl_rep _ _ he (hj.trans_lt hi), Nat.add_comm]
    exact lt_trans (e_lt A j) (by decide)

theorem cut {A : Finset Z} {v z : ℕ} (hv : v ≤ tags)
    (hi : ∀ i < 45, slot v i = if i < gap A then 2^31 else 0)
    (hz : ∀ i < 45, slot z i = energy A i)
    (u : ℕ) (hu : u < 2147483648) :
    count ((z+ones*(2147483647-u)) &&& v) =
      ∑ i ∈ range (gap A), if u < energy A i then 1 else 0 := by
  have hb : 2147483647-u < field := lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  have hm : ((z + ones*(2147483647-u)) &&& v) ≤ tags :=
    le_trans Nat.and_le_right hv
  let f := fun i => if u < energy A i then 1 else 0
  rw [count_slots _ hm (fun i => if i < gap A then f i else 0)]
  · exact shorten _ (gap_le A) f
  · intro i hi'
    rw [sl_and, hi i hi', sl_add, sl_rep _ _ hb hi', hz i hi']
    · by_cases hi'' : i < gap A
      · rw [if_pos hi'', if_pos hi'', sl_cmp _ (e_lt A i) u hu]
        simp only [f]
        split <;> simp
      · rw [if_neg hi'', if_neg hi'']
        simp
    · intro j hj
      rw [sl_rep _ _ hb (hj.trans_lt hi'), hz j (hj.trans_lt hi')]
      exact lt_of_le_of_lt (Nat.add_le_add (e_lt A j).le (Nat.sub_le 2147483647 u)) (by decide)
  · intro i _
    simp only [f]
    split_ifs <;> omega

def cap (x : ℕ) := min 13 (Nat.sqrt ((x-1)/10000) + 1)

theorem cap_step (x j : ℕ) (hj : 0 < j) (hj' : j ≤ 12) :
    (if 10000*j*j < x then 1 else 0) + (cap x - (j+1)) = cap x - j := by
  have h : 10000*j*j < x ↔ j < cap x := by
    have hc : j * j * 10000 = 10000*j*j := by ring
    have hp : 0 < 10000*j*j := by positivity
    have he := Nat.le_sqrt (m:=j) (n:=(x-1)/10000)
    rw [Nat.le_div_iff_mul_le (by decide), hc] at he
    unfold cap
    omega
  split <;> omega

theorem extra_eq {A : Finset Z} {v z : ℕ} (hv : v ≤ tags)
    (hi : ∀ i < 45, slot v i = if i < gap A then 2^31 else 0)
    (hz : ∀ i < 45, slot z i = energy A i)
    (n : ℕ) (hn : n ≤ 12) :
    extra v z n = ∑ i ∈ range (gap A), (cap (energy A i) - (13-n)) := by
  induction n with
  | zero =>
    rw [extra]
    symm
    apply sum_eq_zero
    intro i _
    exact Nat.sub_eq_zero_of_le (min_le_left _ _)
  | succ n ih =>
    have hu : 10000*(12-n)*(12-n) < 2147483648 := lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_left 10000 (Nat.sub_le 12 n)) (Nat.sub_le 12 n)) (by decide)
    rw [extra, cut hv hi hz _ hu, ih (by omega), ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show 13-n = 12-n+1 by omega, show 13-(n+1)=12-n by omega]
    exact cap_step _ _ (by omega) (by omega)

theorem bill_eq {h : ℕ} {A : Finset Z} (hh : HRep h A) {r : ℕ} (hr : 1 ≤ r) :
    bill ((suffix h+bias) &&& tags) (suffix h+ones*oldWeight A) (gap A) A.card r =
      chargeFloor A r := by
  have ht : ((suffix h+bias) &&& tags) ≤ tags := Nat.and_le_right
  have he := extra_eq ht (sl_live hh) (energy_slots hh) (13-(A.card+r)) (by omega)
  have hS : Icc 1 (gap A) = Ico 1 (gap A + 1) := by
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  have hol : gap A * r = ∑ _i ∈ range (gap A), r := by simp
  rw [bill, he, hol, ← sum_add_distrib]
  unfold chargeFloor
  dsimp only
  rw [hS, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm 1 i]
  change r + (cap (energy A i) - (13-(13-(A.card+r)))) = max r (cap (energy A i) - A.card)
  have hcap : cap (energy A i) ≤ 13 := min_le_left _ _
  omega

-- The occupancy masks, rotated row, and directed-pair weights.
def full : ℕ := 4294967295

theorem sl_mark (x i : ℕ) :
    slot (mark x) i = if x = i ∨ 144+x = i then full else 0 := by
  rw [mark, sl_or, sl_single _ _ _ (by decide), sl_single _ _ _ (by decide)]
  split_ifs with h k l <;> first | decide | omega

theorem val_eq (i j : ℕ) : (i : Z) = (j : Z) ↔ i%144 = j%144 := by
  rw [← (ZMod.val_injective 144).eq_iff, ZMod.val_natCast, ZMod.val_natCast]

theorem neg_cast (x : ℕ) (hx : x < 144) : ((144-x : ℕ) : Z) = - (x:Z) := by
  rw [Nat.cast_sub hx.le, ZMod.natCast_self, zero_sub]

theorem sl_mark_plus (x i : ℕ) (hx : x < 144) (hi : i < 288) :
    slot (mark x) i = if (i:Z) = (x:Z) then full else 0 := by
  simp only [sl_mark, val_eq]
  split_ifs <;> omega

theorem sl_mark_minus (x i : ℕ) (hx : x < 144) (hi : 0 < i) (hi' : i ≤ 288) :
    slot (mark (144-x)) i = if -(i:Z) = (x:Z) then full else 0 := by
  have he : -(i:Z) = (x:Z) ↔ (i:Z) = ((144-x : ℕ) : Z) := by
    rw [neg_cast x hx, neg_eq_iff_eq_neg]
  simp only [sl_mark, he, val_eq]
  split_ifs <;> omega

theorem mask_union {P Q : Prop} [Decidable P] [Decidable Q] :
    ((if P then full else 0) ||| (if Q then full else 0)) =
    if Q ∨ P then full else 0 := by
  split_ifs <;> first | decide | tauto

theorem clear_eq {P Q : Prop} [Decidable P] [Decidable Q] (w : ℕ) (hw : w < field) :
    let x := if P then w else 0
    x ^^^ (x &&& (if Q then full else 0)) = if P ∧ ¬ Q then w else 0 := by
  have hw' : w &&& full = w := by
    rw [show full = 2^32-1 by decide, Nat.and_two_pow_sub_one_eq_mod, ← f2, Nat.mod_eq_of_lt hw]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq, hw']

theorem W_field (i : ℕ) : W i < field := lt_trans (W_lt i) (by decide)

theorem sl_weight (x i : ℕ) (hx : x < 144) (hi : i < 144) :
    slot (tab >>> (32*(144-x))) i = W ((i:Z)-x).val + W ((x:Z)-i).val := by
  rw [sl_shift, sl_tab _ (by omega)]
  have l : ((144-x+i : ℕ) : Z) = (i:Z) - x := by
    rw [Nat.cast_add, neg_cast _ hx]
    abel
  have r : ((288-(144-x+i) : ℕ) : Z) = (x:Z) - i := by
    rw [show 288-(144-x+i) = 144-i+x by omega, Nat.cast_add, neg_cast _ hi]
    abel
  rw [← l, ← r, ZMod.val_natCast, ZMod.val_natCast]

def around (A : Finset Z) (x : Z) := ∑ y ∈ A, (W (x-y).val + W (y-x).val)

theorem around_lt (A : Finset Z) (x : Z) : around A x ≤ 144 * 131072 := by
  calc
    _ ≤ ∑ _y ∈ A, (131072 : ℕ) := by
      exact sum_le_sum fun y _ => Nat.add_le_add (W_lt _).le (W_lt _).le
    _ = A.card * 131072 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (cardZ A)

theorem old_sum (A : Finset Z) :
    oldWeight A = ∑ x ∈ A, ∑ y ∈ A, W (y-x).val := by
  rw [oldWeight, sum_filter, sum_product]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  exact W_iff (y-x).val (ZMod.val_lt _)

theorem old_ins (A : Finset Z) (x : Z) (hx : x ∉ A) :
    oldWeight (insert x A) = oldWeight A + around A x := by
  rw [old_sum, old_sum, sum_insert hx]
  have hw : W 0 = 0 := by decide +kernel
  simp only [sum_insert hx, sub_self, ZMod.val_zero, hw, Nat.zero_add, around, sum_add_distrib]
  omega

-- Insertion preserves the representation, including repeated endpoints.
structure Rep (s : S) (A : Finset Z) : Prop where
  xs : s.xs.toFinset = A.image ZMod.val
  nd : s.xs.Nodup
  plus : ∀ i < 288, slot s.plus i = if (i:Z) ∈ A then full else 0
  minus : ∀ i, 0 < i → i ≤ 288 → slot s.minus i = if -(i:Z) ∈ A then full else 0
  hv : HRep s.h A
  vec : ∀ i < 144, slot s.vec i = around A (i:Z)
  old : s.e = oldWeight A

variable {s : S} {A : Finset Z}

theorem Rep.len (hs : Rep s A) : s.xs.length = A.card := by
  rw [← List.toFinset_card_of_nodup hs.nd, hs.xs, card_image_of_injective _ (ZMod.val_injective 144)]

theorem Rep.mem (hs : Rep s A) (z : Z) : z.val ∈ s.xs ↔ z ∈ A := by
  rw [← List.mem_toFinset, hs.xs, Finset.mem_image]
  exact ⟨fun ⟨y,hy,he⟩ => (ZMod.val_injective 144 he) ▸ hy, fun hz => ⟨z,hz,rfl⟩⟩

theorem Rep.has (hs : Rep s A) (x : ℕ) (hx : x < 144) :
    occ s x = true ↔ (x:Z) ∈ A := by
  unfold occ
  rw [hs.plus _ (by omega)]
  by_cases h : (x:Z) ∈ A <;> simp [h, full]

theorem hole_insert (A : Finset Z) (x : Z) (d : ℕ) :
    d ∈ holes (insert x A) ↔ d ∈ holes A ∧ ¬(x - d ∈ A ∨ x + d ∈ A) := by
  simp only [holes, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hb,ha⟩
    refine ⟨⟨hb,fun y hy hy' => ha y (mem_insert_of_mem hy) (mem_insert_of_mem hy')⟩, ?_⟩
    rintro (hl|hr)
    · apply ha (x-d) (mem_insert_of_mem hl)
      rw [sub_add_cancel]
      exact mem_insert_self _ _
    · exact ha x (mem_insert_self _ _) (mem_insert_of_mem hr)
  · rintro ⟨⟨hb,ha⟩,hn⟩
    have hne : (d:Z) ≠ 0 := by
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (by omega : d < 144), ZMod.val_zero] at hv
      omega
    refine ⟨hb, ?_⟩
    intro y hy hy'
    rcases mem_insert.mp hy with rfl|hy
    · rcases mem_insert.mp hy' with he|hr
      · exact hne (add_eq_left.mp he)
      · exact hn (Or.inr hr)
    · rcases mem_insert.mp hy' with he|hr
      · exact hn (Or.inl (by rw [← he, add_sub_cancel_right]; exact hy))
      · exact ha y hy hr

theorem Rep.holes_put (hs : Rep s A) (x : ℕ) (hx : x < 144) :
    HRep (put s x).h (insert (x:Z) A) := by
  intro i
  simp only [put, sl_xor, sl_and, hs.hv i]
  by_cases hi : i < 45
  · rw [sl_or, sl_shift, sl_shift, hs.plus _ (by omega), hs.minus _ (by omega) (by omega)]
    have he : (((x+1+i : ℕ) : Z)) = (x:Z) + ((i+1 : ℕ) : Z) := by
      rw [show x+1+i=x+(i+1) by omega, Nat.cast_add]
    have hf : -(((144-x+1+i : ℕ) : Z)) = (x:Z) - ((i+1 : ℕ) : Z) := by
      rw [show 144-x+1+i=144-x+(i+1) by omega, Nat.cast_add, neg_cast _ hx]
      abel
    rw [he, hf, mask_union]
    simp only [hole_insert]
    exact clear_eq _ (W_field _)
  · have e : ∀ S : Finset Z, i+1 ∉ holes S := fun _ h => by have := hole_bd h; omega
    rw [if_neg (e A), if_neg (e _)]
    simp

theorem Rep.vec_put (hs : Rep s A) (x : ℕ) (hx : x < 144) (hn : (x:Z) ∉ A)
    (i : ℕ) (hi : i < 144) :
    slot (put s x).vec i = around (insert (x:Z) A) (i:Z) := by
  simp only [put]
  rw [sl_add, hs.vec _ hi, sl_weight _ _ hx hi, Nat.add_comm]
  · unfold around
    rw [sum_insert hn]
  · intro j hj
    rw [hs.vec _ (hj.trans_lt hi), sl_weight _ _ hx (hj.trans_lt hi)]
    exact lt_of_le_of_lt (Nat.add_le_add (around_lt _ _)
      (Nat.add_le_add (W_lt _).le (W_lt _).le)) (by decide)

theorem Rep.put_ok (hs : Rep s A) (x : ℕ) (hx : x < 144) (hn : (x:Z) ∉ A) :
    Rep (put s x) (insert (x:Z) A) := by
  refine ⟨?_, ?_, ?_, ?_, hs.holes_put x hx, hs.vec_put x hx hn, ?_⟩
  · simp only [put, List.toFinset_cons, hs.xs, image_insert, ZMod.val_natCast_of_lt hx]
  · have hnx := not_congr (hs.mem (x:Z)) |>.mpr hn
    rw [ZMod.val_natCast_of_lt hx] at hnx
    exact List.nodup_cons.mpr ⟨hnx,hs.nd⟩
  · intro i hi
    simp only [put, sl_or, hs.plus _ hi, sl_mark_plus x i hx hi, mem_insert]
    exact mask_union
  · intro i hi hi'
    simp only [put, sl_or, hs.minus i hi hi', sl_mark_minus x i hx hi hi', mem_insert]
    exact mask_union
  · simp only [put, hs.old, hs.vec _ hx, old_ins A (x:Z) hn]

theorem Rep.add_ok (hs : Rep s A) (x : ℕ) (hx : x < 144) :
    Rep (add s x) (insert (x:Z) A) := by
  unfold add
  split
  · rename_i h
    rw [insert_eq_of_mem ((hs.has x hx).mp h)]
    exact hs
  · rename_i h
    exact hs.put_ok x hx (mt (hs.has x hx).mpr h)

theorem rep_empty : Rep ⟨[],0,0,initialH,0,0⟩ ∅ := by
  refine ⟨by simp, by simp, by simp, by simp, ?_, by simp [around], by simp [oldWeight]⟩
  intro i
  have he : i+1 ∈ holes ∅ ↔ i < 45 := by
    simp only [holes, mem_filter, mem_Icc, notMem_empty, false_implies, implies_true, and_true]
    omega
  by_cases hi : i < 45
  · rw [if_pos (he.mpr hi), sl_init _ hi]
  · rw [if_neg (mt he.mp hi)]
    exact sl_hi _ _ (lt_of_lt_of_le (show initialH < field^45 by decide +kernel)
      (Nat.pow_le_pow_right fp (by omega)))

-- Simulation of the original Boolean search. When two fresh sites
-- are already paid for, test the two directions from each old site.
-- The terminal test only needs the first disjunct on these starts.
def Sound (f : S → ℕ → Bool) (g : Finset Z → ℕ → Bool) : Prop :=
  ∀ {s A} (b : ℕ), Rep s A → f s b = true → g A b = true

variable {s : S} {A : Finset Z} {f : S → ℕ → Bool} {g : Finset Z → ℕ → Bool}

theorem plus_cast (x : Z) (k : ℕ) :
    (((x.val+k)%144 : ℕ) : Z) = x + k := by
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]

theorem minus_cast (x : Z) (k : ℕ) (hk : k < 144) :
    (((x.val+144-k)%144 : ℕ) : Z) = x - k := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
    ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]

theorem touch (hf : Sound f g) (hs : Rep s A) (b k : ℕ) (hk : k < 144)
    (ht : ∀ i ∈ s.xs, f (add s ((i+k)%144)) (b-k) = true ∧
        f (add s ((i+144-k)%144)) (b-k) = true)
    (x : Z) (hx : x ∈ A ∨ x+k ∈ A) :
    g (insert x (insert (x+k) A)) (b-k) = true := by
  rcases hx with hx|hy
  · have h := (ht x.val ((hs.mem _).mpr hx)).1
    have hr := hs.add_ok ((x.val+k)%144) (Nat.mod_lt _ (by decide))
    rw [plus_cast] at hr
    rw [Finset.insert_comm, insert_eq_of_mem hx]
    exact hf _ hr h
  · have h := (ht (x+k : Z).val ((hs.mem _).mpr hy)).2
    have hr := hs.add_ok (((x+k : Z).val+144-k)%144) (Nat.mod_lt _ (by decide))
    rw [minus_cast _ _ hk, add_sub_cancel_right] at hr
    rw [insert_eq_of_mem hy]
    exact hf _ hr h

theorem general (hf : Sound f g) (hs : Rep s A) (b k : ℕ)
    (ht : ∀ i < 144, let y := (i+k)%144
       f (add (add s y) i) (if occ s i || occ s y then b-k else b-2*k) = true) (x : Z) :
    g (insert x (insert (x+k) A)) (if x ∈ A ∨ x+k ∈ A then b-k else b-2*k) = true := by
  have h := ht x.val (ZMod.val_lt _)
  let y := (x.val+k)%144
  have hy : y < 144 := Nat.mod_lt _ (by decide)
  have he : (occ s x.val || occ s y) = true ↔ (x ∈ A ∨ x+k ∈ A) := by
    rw [Bool.or_eq_true, hs.has _ (ZMod.val_lt _), hs.has _ hy, ZMod.natCast_zmod_val]
    rw [show (y:Z) = x+k from plus_cast x k]
  have hr := (hs.add_ok y hy).add_ok x.val (ZMod.val_lt _)
  rw [ZMod.natCast_zmod_val, show (y:Z) = x+k from plus_cast x k] at hr
  apply hf _ hr
  simpa only [he, y] using h

theorem step_ok (hf : Sound f g) : Sound (run f) (advance g) := by
  intro s A b hs h
  simp only [run, gap_eq hs.hv, hs.len, hs.old, bill_eq hs.hv (le_refl 1),
    bill_eq hs.hv (show 1 ≤ 2 by decide)] at h
  unfold advance
  dsimp only
  by_cases hb : b ≤ gap A
  · exact if_pos hb
  rw [if_neg hb] at h ⊢
  by_cases hk : gap A = 0
  · simp [hk] at h
  rw [if_neg hk] at h ⊢
  by_cases hc : b ≤ chargeFloor A 1
  · exact if_pos hc
  rw [if_neg hc] at h ⊢
  apply List.all_eq_true.mpr
  intro a _
  let x : Z := a
  change (if x ∈ A ∨ x+gap A ∈ A then g (insert x (insert (x+gap A) A)) (b-gap A)
    else decide (b ≤ 2*gap A ∨ b ≤ chargeFloor A 2) ||
      g (insert x (insert (x+gap A) A)) (b-2*gap A)) = true
  by_cases hd : b ≤ 2*gap A ∨ b ≤ chargeFloor A 2
  · rw [if_pos hd, List.all_eq_true] at h
    simp only [Bool.and_eq_true] at h
    split
    · exact touch hf hs _ _ (lt_of_le_of_lt (gap_le A) (by decide)) h x (by assumption)
    · simp [hd]
  · rw [if_neg hd, List.all_eq_true] at h
    simp only [List.mem_range] at h
    have he := general hf hs _ _ h x
    by_cases hn : x ∈ A ∨ x+gap A ∈ A
    · rw [if_pos hn] at he ⊢
      exact he
    · rw [if_neg hn] at he ⊢
      simp only [decide_eq_false hd, Bool.false_or]
      exact he

theorem last_ok : Sound last finish := by
  intro s A b hs h
  unfold last at h
  rw [gap_eq hs.hv] at h
  exact Bool.or_eq_true _ _ |>.mpr (Or.inl h)

theorem search_ok (n : ℕ) : Sound (search n) (advance^[n] finish) := by
  induction n with
  | zero => exact last_ok
  | succ n ih =>
    rw [search, Function.iterate_succ_apply']
    exact step_ok ih

theorem initial_ok (x : Z) : Rep (start x.val) {x, x + 45, 0, 47, 46} := by
  have e := ((((rep_empty.add_ok 46 (by decide)).add_ok 47 (by decide)).add_ok 0 (by decide)).add_ok
    ((x.val+45)%144) (Nat.mod_lt _ (by decide))).add_ok x.val (ZMod.val_lt _)
  rw [ZMod.natCast_zmod_val, plus_cast] at e
  unfold start
  simpa only [Nat.cast_ofNat, Nat.cast_zero, insert_empty_eq] using e

-- Split the larger kernel checks into independent intervals of starts.
def All (f : ℕ → Bool) (l r : ℕ) := ∀ i, l ≤ i → i < r → f i = true

theorem single (f : ℕ → Bool) (i : ℕ) (h : f i = true) : All f i (i+1) := by
  intro j hj hk
  rwa [show j = i by omega]

theorem join {f : ℕ → Bool} {l m r : ℕ} (a : All f l m) (b : All f m r) : All f l r :=
  fun i hl hr => if h : i < m then a i hl h else b i (le_of_not_gt h) hr

def batch (f : ℕ → Bool) (l r : ℕ) :=
  (List.range (r-l)).all (fun i => f (l+i))

theorem from_batch {f : ℕ → Bool} {l r : ℕ} (h : batch f l r = true) : All f l r := by
  intro i hi hj
  have hh := List.all_eq_true.mp h (i-l) (List.mem_range.mpr (by omega))
  rwa [show l+(i-l) = i by omega] at hh

def state (x : ℕ) : S × ℕ := (start x, 218)

def check (n : ℕ) (p : S × ℕ) := search n p.1 p.2
def wide (p : S × ℕ) :=
  let a := suffix p.1.h
  let v := (a+bias) &&& tags
  let k := count v
  let z := a + ones*p.1.e
  decide (0 < k ∧ ¬(p.2 ≤ 2*k ∨ p.2 ≤ bill v z k p.1.xs.length 2))

def branch (p : S × ℕ) (x : ℕ) : S × ℕ :=
  let k := count ((suffix p.1.h+bias) &&& tags)
  let y := (x+k)%144
  (add (add p.1 y) x, if occ p.1 x || occ p.1 y then p.2-k else p.2-2*k)

def children (n : ℕ) (p : S × ℕ) (x : ℕ) := check n (branch p x)

theorem expand (n : ℕ) (p : S × ℕ) (hw : wide p = true)
    (hc : All (children n p) 0 144) : check (n+1) p = true := by
  simp only [wide, decide_eq_true_eq] at hw
  rw [check, search, run]
  dsimp only
  rw [if_neg hw.2, if_neg (Nat.ne_of_gt hw.1)]
  split
  · rfl
  split
  · rfl
  exact List.all_eq_true.mpr fun x hx => hc x (Nat.zero_le _) (List.mem_range.mp hx)

theorem fresh (x : ℕ) (h : check 7 (state x) = true) : ok x = true :=
  Bool.or_eq_true _ _ |>.mpr (Or.inr h)

theorem free_val (x : Z) :
    free x.val = true ↔ x ∉ ({0,47,46} : Finset Z) ∧ x+45 ∉ ({0,47,46} : Finset Z) := by
  have ha : (x+45).val = (x.val+45)%144 := by rw [ZMod.val_add]; rfl
  have he (z : Z) : [0,47,46].contains z.val = true ↔ z ∈ ({0,47,46} : Finset Z) := by
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, mem_insert,
      mem_singleton]
    have h0 : z.val = 0 ↔ z = 0 := by rw [← ZMod.val_zero (n:=144), (ZMod.val_injective 144).eq_iff]
    have h47 : z.val = 47 ↔ z = 47 := by
      change z.val = (47:Z).val ↔ z = 47
      exact (ZMod.val_injective 144).eq_iff
    have h46 : z.val = 46 ↔ z = 46 := by
      change z.val = (46:Z).val ↔ z = 46
      exact (ZMod.val_injective 144).eq_iff
    rw [h0,h47,h46]
  rw [free, ← ha, Bool.not_eq_true', ← Bool.not_eq_true]
  simp only [Bool.or_eq_true, he, not_or]

theorem goal (h : All ok 0 144) : OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H1_R1.H2 := by
  intro x hx hy
  have he := h x.val (Nat.zero_le _) (ZMod.val_lt _)
  have hc := (free_val x).mpr ⟨hx,hy⟩
  simp only [ok, hc, Bool.not_true, Bool.false_or] at he
  exact search_ok 7 _ (initial_ok x) he

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof1 : All ok 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof2 : All (children 6 (state 3)) 0 1 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof3 : All (children 6 (state 3)) 1 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof4 : All (children 6 (state 3)) 3 4 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof5 : All (children 6 (state 3)) 4 6 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof6 : All (children 5 (branch (state 3) 6)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof7 : All (children 5 (branch (state 3) 6)) 3 9 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof8 : All (children 4 (branch (branch (state 3) 6) 9)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof9 : All (children 4 (branch (branch (state 3) 6) 9)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof10 : All (children 4 (branch (branch (state 3) 6) 9)) 0 144 :=
  (join proof8 proof9)

private theorem proof11 : All (children 5 (branch (state 3) 6)) 9 10 :=
  single (children 5 (branch (state 3) 6)) 9 (expand 4 (branch (branch (state 3) 6) 9) (by decide +kernel) proof10)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof12 : All (children 5 (branch (state 3) 6)) 10 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof13 : All (children 5 (branch (state 3) 6)) 46 47 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof14 : All (children 5 (branch (state 3) 6)) 47 83 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof15 : All (children 5 (branch (state 3) 6)) 83 111 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof16 : All (children 5 (branch (state 3) 6)) 111 115 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof17 : All (children 5 (branch (state 3) 6)) 115 144 :=
  from_batch (by decide +kernel)

private theorem proof18 : All (children 5 (branch (state 3) 6)) 0 144 :=
  (join (join (join proof6 proof7) (join proof11 proof12)) (join (join proof13 proof14) (join proof15 (join proof16 proof17))))

private theorem proof19 : All (children 6 (state 3)) 6 7 :=
  single (children 6 (state 3)) 6 (expand 5 (branch (state 3) 6) (by decide +kernel) proof18)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof20 : All (children 6 (state 3)) 7 40 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof21 : All (children 6 (state 3)) 40 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof22 : All (children 5 (branch (state 3) 46)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof23 : All (children 5 (branch (state 3) 46)) 46 115 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof24 : All (children 5 (branch (state 3) 46)) 115 144 :=
  from_batch (by decide +kernel)

private theorem proof25 : All (children 5 (branch (state 3) 46)) 0 144 :=
  (join proof22 (join proof23 proof24))

private theorem proof26 : All (children 6 (state 3)) 46 47 :=
  single (children 6 (state 3)) 46 (expand 5 (branch (state 3) 46) (by decide +kernel) proof25)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof27 : All (children 6 (state 3)) 47 79 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof28 : All (children 6 (state 3)) 79 109 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof29 : All (children 6 (state 3)) 109 112 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof30 : All (children 6 (state 3)) 112 117 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof31 : All (children 6 (state 3)) 117 144 :=
  from_batch (by decide +kernel)

private theorem proof32 : All (children 6 (state 3)) 0 144 :=
  (join (join (join proof2 (join proof3 proof4)) (join proof5 (join proof19 proof20))) (join (join proof21 (join proof26 proof27)) (join (join proof28 proof29) (join proof30 proof31))))

private theorem proof33 : All ok 3 4 :=
  single ok 3 (fresh 3 (expand 6 (state 3) (by decide +kernel) proof32))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof34 : All (children 5 (branch (state 4) 0)) 0 8 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof35 : All (children 4 (branch (branch (state 4) 0) 8)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof36 : All (children 4 (branch (branch (state 4) 0) 8)) 44 144 :=
  from_batch (by decide +kernel)

private theorem proof37 : All (children 4 (branch (branch (state 4) 0) 8)) 0 144 :=
  (join proof35 proof36)

private theorem proof38 : All (children 5 (branch (state 4) 0)) 8 9 :=
  single (children 5 (branch (state 4) 0)) 8 (expand 4 (branch (branch (state 4) 0) 8) (by decide +kernel) proof37)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof39 : All (children 5 (branch (state 4) 0)) 9 44 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof40 : All (children 5 (branch (state 4) 0)) 44 45 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof41 : All (children 5 (branch (state 4) 0)) 45 144 :=
  from_batch (by decide +kernel)

private theorem proof42 : All (children 5 (branch (state 4) 0)) 0 144 :=
  (join (join proof34 proof38) (join proof39 (join proof40 proof41)))

private theorem proof43 : All (children 6 (state 4)) 0 1 :=
  single (children 6 (state 4)) 0 (expand 5 (branch (state 4) 0) (by decide +kernel) proof42)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof44 : All (children 6 (state 4)) 1 4 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof45 : All (children 6 (state 4)) 4 5 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof46 : All (children 6 (state 4)) 5 104 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof47 : All (children 6 (state 4)) 104 144 :=
  from_batch (by decide +kernel)

private theorem proof48 : All (children 6 (state 4)) 0 144 :=
  (join (join proof43 proof44) (join proof45 (join proof46 proof47)))

private theorem proof49 : All ok 4 5 :=
  single ok 4 (fresh 4 (expand 6 (state 4) (by decide +kernel) proof48))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof50 : All (children 6 (state 5)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof51 : All (children 6 (state 5)) 3 36 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof52 : All (children 6 (state 5)) 36 144 :=
  from_batch (by decide +kernel)

private theorem proof53 : All (children 6 (state 5)) 0 144 :=
  (join proof50 (join proof51 proof52))

private theorem proof54 : All ok 5 6 :=
  single ok 5 (fresh 5 (expand 6 (state 5) (by decide +kernel) proof53))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof55 : All (children 6 (state 6)) 0 6 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof56 : All (children 6 (state 6)) 6 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof57 : All (children 6 (state 6)) 46 120 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof58 : All (children 6 (state 6)) 120 144 :=
  from_batch (by decide +kernel)

private theorem proof59 : All (children 6 (state 6)) 0 144 :=
  (join (join proof55 proof56) (join proof57 proof58))

private theorem proof60 : All ok 6 7 :=
  single ok 6 (fresh 6 (expand 6 (state 6) (by decide +kernel) proof59))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof61 : All ok 7 8 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof62 : All (children 6 (state 8)) 0 82 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof63 : All (children 6 (state 8)) 82 144 :=
  from_batch (by decide +kernel)

private theorem proof64 : All (children 6 (state 8)) 0 144 :=
  (join proof62 proof63)

private theorem proof65 : All ok 8 9 :=
  single ok 8 (fresh 8 (expand 6 (state 8) (by decide +kernel) proof64))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof66 : All ok 9 10 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof67 : All (children 6 (state 10)) 0 50 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof68 : All (children 6 (state 10)) 50 144 :=
  from_batch (by decide +kernel)

private theorem proof69 : All (children 6 (state 10)) 0 144 :=
  (join proof67 proof68)

private theorem proof70 : All ok 10 11 :=
  single ok 10 (fresh 10 (expand 6 (state 10) (by decide +kernel) proof69))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof71 : All (children 6 (state 11)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof72 : All (children 6 (state 11)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof73 : All (children 6 (state 11)) 0 144 :=
  (join proof71 proof72)

private theorem proof74 : All ok 11 12 :=
  single ok 11 (fresh 11 (expand 6 (state 11) (by decide +kernel) proof73))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof75 : All (children 6 (state 12)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof76 : All (children 6 (state 12)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof77 : All (children 6 (state 12)) 0 144 :=
  (join proof75 proof76)

private theorem proof78 : All ok 12 13 :=
  single ok 12 (fresh 12 (expand 6 (state 12) (by decide +kernel) proof77))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof79 : All (children 6 (state 13)) 0 58 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof80 : All (children 6 (state 13)) 58 144 :=
  from_batch (by decide +kernel)

private theorem proof81 : All (children 6 (state 13)) 0 144 :=
  (join proof79 proof80)

private theorem proof82 : All ok 13 14 :=
  single ok 13 (fresh 13 (expand 6 (state 13) (by decide +kernel) proof81))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof83 : All (children 6 (state 14)) 0 100 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof84 : All (children 6 (state 14)) 100 144 :=
  from_batch (by decide +kernel)

private theorem proof85 : All (children 6 (state 14)) 0 144 :=
  (join proof83 proof84)

private theorem proof86 : All ok 14 15 :=
  single ok 14 (fresh 14 (expand 6 (state 14) (by decide +kernel) proof85))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof87 : All ok 15 16 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof88 : All ok 16 17 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof89 : All ok 17 18 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof90 : All ok 18 20 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof91 : All ok 20 22 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof92 : All ok 22 26 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof93 : All ok 26 28 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof94 : All ok 28 29 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof95 : All ok 29 30 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof96 : All ok 30 31 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof97 : All ok 31 32 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof98 : All (children 6 (state 32)) 0 32 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof99 : All (children 6 (state 32)) 32 100 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof100 : All (children 6 (state 32)) 100 144 :=
  from_batch (by decide +kernel)

private theorem proof101 : All (children 6 (state 32)) 0 144 :=
  (join proof98 (join proof99 proof100))

private theorem proof102 : All ok 32 33 :=
  single ok 32 (fresh 32 (expand 6 (state 32) (by decide +kernel) proof101))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof103 : All (children 6 (state 33)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof104 : All (children 6 (state 33)) 3 4 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof105 : All (children 6 (state 33)) 4 78 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof106 : All (children 6 (state 33)) 78 144 :=
  from_batch (by decide +kernel)

private theorem proof107 : All (children 6 (state 33)) 0 144 :=
  (join (join proof103 proof104) (join proof105 proof106))

private theorem proof108 : All ok 33 34 :=
  single ok 33 (fresh 33 (expand 6 (state 33) (by decide +kernel) proof107))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof109 : All (children 6 (state 34)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof110 : All (children 6 (state 34)) 3 4 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof111 : All (children 6 (state 34)) 4 76 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof112 : All (children 6 (state 34)) 76 144 :=
  from_batch (by decide +kernel)

private theorem proof113 : All (children 6 (state 34)) 0 144 :=
  (join (join proof109 proof110) (join proof111 proof112))

private theorem proof114 : All ok 34 35 :=
  single ok 34 (fresh 34 (expand 6 (state 34) (by decide +kernel) proof113))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof115 : All (children 6 (state 35)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof116 : All (children 5 (branch (state 35) 3)) 0 80 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof117 : All (children 5 (branch (state 35) 3)) 80 144 :=
  from_batch (by decide +kernel)

private theorem proof118 : All (children 5 (branch (state 35) 3)) 0 144 :=
  (join proof116 proof117)

private theorem proof119 : All (children 6 (state 35)) 3 4 :=
  single (children 6 (state 35)) 3 (expand 5 (branch (state 35) 3) (by decide +kernel) proof118)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof120 : All (children 6 (state 35)) 4 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof121 : All (children 6 (state 35)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof122 : All (children 6 (state 35)) 0 144 :=
  (join (join proof115 proof119) (join proof120 proof121))

private theorem proof123 : All ok 35 36 :=
  single ok 35 (fresh 35 (expand 6 (state 35) (by decide +kernel) proof122))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof124 : All (children 6 (state 36)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof125 : All (children 6 (state 36)) 3 4 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof126 : All (children 6 (state 36)) 4 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof127 : All (children 6 (state 36)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof128 : All (children 6 (state 36)) 0 144 :=
  (join (join proof124 proof125) (join proof126 proof127))

private theorem proof129 : All ok 36 37 :=
  single ok 36 (fresh 36 (expand 6 (state 36) (by decide +kernel) proof128))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof130 : All (children 6 (state 37)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof131 : All (children 5 (branch (state 37) 3)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof132 : All (children 5 (branch (state 37) 3)) 5 139 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof133 : All (children 5 (branch (state 37) 3)) 139 144 :=
  from_batch (by decide +kernel)

private theorem proof134 : All (children 5 (branch (state 37) 3)) 0 144 :=
  (join proof131 (join proof132 proof133))

private theorem proof135 : All (children 6 (state 37)) 3 4 :=
  single (children 6 (state 37)) 3 (expand 5 (branch (state 37) 3) (by decide +kernel) proof134)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof136 : All (children 6 (state 37)) 4 38 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof137 : All (children 6 (state 37)) 38 82 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof138 : All (children 6 (state 37)) 82 144 :=
  from_batch (by decide +kernel)

private theorem proof139 : All (children 6 (state 37)) 0 144 :=
  (join (join proof130 proof135) (join proof136 (join proof137 proof138)))

private theorem proof140 : All ok 37 38 :=
  single ok 37 (fresh 37 (expand 6 (state 37) (by decide +kernel) proof139))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof141 : All (children 6 (state 38)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof142 : All (children 5 (branch (state 38) 3)) 0 38 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof143 : All (children 5 (branch (state 38) 3)) 38 144 :=
  from_batch (by decide +kernel)

private theorem proof144 : All (children 5 (branch (state 38) 3)) 0 144 :=
  (join proof142 proof143)

private theorem proof145 : All (children 6 (state 38)) 3 4 :=
  single (children 6 (state 38)) 3 (expand 5 (branch (state 38) 3) (by decide +kernel) proof144)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof146 : All (children 6 (state 38)) 4 39 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof147 : All (children 5 (branch (state 38) 39)) 0 38 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof148 : All (children 5 (branch (state 38) 39)) 38 39 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof149 : All (children 5 (branch (state 38) 39)) 39 144 :=
  from_batch (by decide +kernel)

private theorem proof150 : All (children 5 (branch (state 38) 39)) 0 144 :=
  (join proof147 (join proof148 proof149))

private theorem proof151 : All (children 6 (state 38)) 39 40 :=
  single (children 6 (state 38)) 39 (expand 5 (branch (state 38) 39) (by decide +kernel) proof150)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof152 : All (children 6 (state 38)) 40 144 :=
  from_batch (by decide +kernel)

private theorem proof153 : All (children 6 (state 38)) 0 144 :=
  (join (join proof141 proof145) (join proof146 (join proof151 proof152)))

private theorem proof154 : All ok 38 39 :=
  single ok 38 (fresh 38 (expand 6 (state 38) (by decide +kernel) proof153))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof155 : All (children 6 (state 39)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof156 : All (children 6 (state 39)) 3 11 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof157 : All (children 6 (state 39)) 11 40 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof158 : All (children 6 (state 39)) 40 41 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof159 : All (children 6 (state 39)) 41 144 :=
  from_batch (by decide +kernel)

private theorem proof160 : All (children 6 (state 39)) 0 144 :=
  (join (join proof155 proof156) (join proof157 (join proof158 proof159)))

private theorem proof161 : All ok 39 40 :=
  single ok 39 (fresh 39 (expand 6 (state 39) (by decide +kernel) proof160))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof162 : All (children 4 (branch (branch (state 40) 0) 0)) 0 43 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof163 : All (children 4 (branch (branch (state 40) 0) 0)) 43 144 :=
  from_batch (by decide +kernel)

private theorem proof164 : All (children 4 (branch (branch (state 40) 0) 0)) 0 144 :=
  (join proof162 proof163)

private theorem proof165 : All (children 5 (branch (state 40) 0)) 0 1 :=
  single (children 5 (branch (state 40) 0)) 0 (expand 4 (branch (branch (state 40) 0) 0) (by decide +kernel) proof164)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof166 : All (children 5 (branch (state 40) 0)) 1 42 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof167 : All (children 4 (branch (branch (state 40) 0) 42)) 0 48 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof168 : All (children 4 (branch (branch (state 40) 0) 42)) 48 144 :=
  from_batch (by decide +kernel)

private theorem proof169 : All (children 4 (branch (branch (state 40) 0) 42)) 0 144 :=
  (join proof167 proof168)

private theorem proof170 : All (children 5 (branch (state 40) 0)) 42 43 :=
  single (children 5 (branch (state 40) 0)) 42 (expand 4 (branch (branch (state 40) 0) 42) (by decide +kernel) proof169)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof171 : All (children 5 (branch (state 40) 0)) 43 144 :=
  from_batch (by decide +kernel)

private theorem proof172 : All (children 5 (branch (state 40) 0)) 0 144 :=
  (join (join proof165 proof166) (join proof170 proof171))

private theorem proof173 : All (children 6 (state 40)) 0 1 :=
  single (children 6 (state 40)) 0 (expand 5 (branch (state 40) 0) (by decide +kernel) proof172)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof174 : All (children 6 (state 40)) 1 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof175 : All (children 5 (branch (state 40) 3)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof176 : All (children 5 (branch (state 40) 3)) 5 6 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof177 : All (children 5 (branch (state 40) 3)) 6 144 :=
  from_batch (by decide +kernel)

private theorem proof178 : All (children 5 (branch (state 40) 3)) 0 144 :=
  (join proof175 (join proof176 proof177))

private theorem proof179 : All (children 6 (state 40)) 3 4 :=
  single (children 6 (state 40)) 3 (expand 5 (branch (state 40) 3) (by decide +kernel) proof178)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof180 : All (children 6 (state 40)) 4 41 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof181 : All (children 4 (branch (branch (state 40) 41) 0)) 0 85 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof182 : All (children 4 (branch (branch (state 40) 41) 0)) 85 144 :=
  from_batch (by decide +kernel)

private theorem proof183 : All (children 4 (branch (branch (state 40) 41) 0)) 0 144 :=
  (join proof181 proof182)

private theorem proof184 : All (children 5 (branch (state 40) 41)) 0 1 :=
  single (children 5 (branch (state 40) 41)) 0 (expand 4 (branch (branch (state 40) 41) 0) (by decide +kernel) proof183)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof185 : All (children 5 (branch (state 40) 41)) 1 4 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof186 : All (children 4 (branch (branch (state 40) 41) 4)) 0 40 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof187 : All (children 4 (branch (branch (state 40) 41) 4)) 40 144 :=
  from_batch (by decide +kernel)

private theorem proof188 : All (children 4 (branch (branch (state 40) 41) 4)) 0 144 :=
  (join proof186 proof187)

private theorem proof189 : All (children 5 (branch (state 40) 41)) 4 5 :=
  single (children 5 (branch (state 40) 41)) 4 (expand 4 (branch (branch (state 40) 41) 4) (by decide +kernel) proof188)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof190 : All (children 5 (branch (state 40) 41)) 5 40 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof191 : All (children 4 (branch (branch (state 40) 41) 40)) 0 40 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof192 : All (children 4 (branch (branch (state 40) 41) 40)) 40 109 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof193 : All (children 4 (branch (branch (state 40) 41) 40)) 109 144 :=
  from_batch (by decide +kernel)

private theorem proof194 : All (children 4 (branch (branch (state 40) 41) 40)) 0 144 :=
  (join proof191 (join proof192 proof193))

private theorem proof195 : All (children 5 (branch (state 40) 41)) 40 41 :=
  single (children 5 (branch (state 40) 41)) 40 (expand 4 (branch (branch (state 40) 41) 40) (by decide +kernel) proof194)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof196 : All (children 5 (branch (state 40) 41)) 41 42 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof197 : All (children 4 (branch (branch (state 40) 41) 42)) 0 48 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof198 : All (children 4 (branch (branch (state 40) 41) 42)) 48 144 :=
  from_batch (by decide +kernel)

private theorem proof199 : All (children 4 (branch (branch (state 40) 41) 42)) 0 144 :=
  (join proof197 proof198)

private theorem proof200 : All (children 5 (branch (state 40) 41)) 42 43 :=
  single (children 5 (branch (state 40) 41)) 42 (expand 4 (branch (branch (state 40) 41) 42) (by decide +kernel) proof199)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof201 : All (children 5 (branch (state 40) 41)) 43 144 :=
  from_batch (by decide +kernel)

private theorem proof202 : All (children 5 (branch (state 40) 41)) 0 144 :=
  (join (join (join proof184 proof185) (join proof189 proof190)) (join (join proof195 proof196) (join proof200 proof201)))

private theorem proof203 : All (children 6 (state 40)) 41 42 :=
  single (children 6 (state 40)) 41 (expand 5 (branch (state 40) 41) (by decide +kernel) proof202)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof204 : All (children 6 (state 40)) 42 144 :=
  from_batch (by decide +kernel)

private theorem proof205 : All (children 6 (state 40)) 0 144 :=
  (join (join proof173 (join proof174 proof179)) (join proof180 (join proof203 proof204)))

private theorem proof206 : All ok 40 41 :=
  single ok 40 (fresh 40 (expand 6 (state 40) (by decide +kernel) proof205))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof207 : All (children 6 (state 41)) 0 1 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof208 : All (children 6 (state 41)) 1 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof209 : All (children 5 (branch (state 41) 3)) 0 41 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof210 : All (children 5 (branch (state 41) 3)) 41 86 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof211 : All (children 5 (branch (state 41) 3)) 86 144 :=
  from_batch (by decide +kernel)

private theorem proof212 : All (children 5 (branch (state 41) 3)) 0 144 :=
  (join proof209 (join proof210 proof211))

private theorem proof213 : All (children 6 (state 41)) 3 4 :=
  single (children 6 (state 41)) 3 (expand 5 (branch (state 41) 3) (by decide +kernel) proof212)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof214 : All (children 6 (state 41)) 4 42 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof215 : All (children 5 (branch (state 41) 42)) 0 41 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof216 : All (children 5 (branch (state 41) 42)) 41 113 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof217 : All (children 5 (branch (state 41) 42)) 113 144 :=
  from_batch (by decide +kernel)

private theorem proof218 : All (children 5 (branch (state 41) 42)) 0 144 :=
  (join proof215 (join proof216 proof217))

private theorem proof219 : All (children 6 (state 41)) 42 43 :=
  single (children 6 (state 41)) 42 (expand 5 (branch (state 41) 42) (by decide +kernel) proof218)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof220 : All (children 6 (state 41)) 43 110 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof221 : All (children 6 (state 41)) 110 144 :=
  from_batch (by decide +kernel)

private theorem proof222 : All (children 6 (state 41)) 0 144 :=
  (join (join proof207 (join proof208 proof213)) (join (join proof214 proof219) (join proof220 proof221)))

private theorem proof223 : All ok 41 42 :=
  single ok 41 (fresh 41 (expand 6 (state 41) (by decide +kernel) proof222))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof224 : All (children 5 (branch (state 42) 0)) 0 8 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof225 : All (children 4 (branch (branch (state 42) 0) 8)) 0 87 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof226 : All (children 4 (branch (branch (state 42) 0) 8)) 87 144 :=
  from_batch (by decide +kernel)

private theorem proof227 : All (children 4 (branch (branch (state 42) 0) 8)) 0 144 :=
  (join proof225 proof226)

private theorem proof228 : All (children 5 (branch (state 42) 0)) 8 9 :=
  single (children 5 (branch (state 42) 0)) 8 (expand 4 (branch (branch (state 42) 0) 8) (by decide +kernel) proof227)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof229 : All (children 5 (branch (state 42) 0)) 9 42 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof230 : All (children 5 (branch (state 42) 0)) 42 48 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof231 : All (children 5 (branch (state 42) 0)) 48 80 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof232 : All (children 5 (branch (state 42) 0)) 80 116 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof233 : All (children 5 (branch (state 42) 0)) 116 144 :=
  from_batch (by decide +kernel)

private theorem proof234 : All (children 5 (branch (state 42) 0)) 0 144 :=
  (join (join proof224 (join proof228 proof229)) (join (join proof230 proof231) (join proof232 proof233)))

private theorem proof235 : All (children 6 (state 42)) 0 1 :=
  single (children 6 (state 42)) 0 (expand 5 (branch (state 42) 0) (by decide +kernel) proof234)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof236 : All (children 6 (state 42)) 1 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof237 : All (children 5 (branch (state 42) 3)) 0 9 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof238 : All (children 5 (branch (state 42) 3)) 9 10 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof239 : All (children 5 (branch (state 42) 3)) 10 42 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof240 : All (children 5 (branch (state 42) 3)) 42 75 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof241 : All (children 5 (branch (state 42) 3)) 75 87 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof242 : All (children 5 (branch (state 42) 3)) 87 109 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof243 : All (children 5 (branch (state 42) 3)) 109 118 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof244 : All (children 5 (branch (state 42) 3)) 118 144 :=
  from_batch (by decide +kernel)

private theorem proof245 : All (children 5 (branch (state 42) 3)) 0 144 :=
  (join (join (join proof237 proof238) (join proof239 proof240)) (join (join proof241 proof242) (join proof243 proof244)))

private theorem proof246 : All (children 6 (state 42)) 3 4 :=
  single (children 6 (state 42)) 3 (expand 5 (branch (state 42) 3) (by decide +kernel) proof245)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof247 : All (children 6 (state 42)) 4 43 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof248 : All (children 5 (branch (state 42) 43)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof249 : All (children 5 (branch (state 42) 43)) 7 8 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof250 : All (children 4 (branch (branch (state 42) 43) 8)) 0 36 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof251 : All (children 4 (branch (branch (state 42) 43) 8)) 36 144 :=
  from_batch (by decide +kernel)

private theorem proof252 : All (children 4 (branch (branch (state 42) 43) 8)) 0 144 :=
  (join proof250 proof251)

private theorem proof253 : All (children 5 (branch (state 42) 43)) 8 9 :=
  single (children 5 (branch (state 42) 43)) 8 (expand 4 (branch (branch (state 42) 43) 8) (by decide +kernel) proof252)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof254 : All (children 5 (branch (state 42) 43)) 9 42 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof255 : All (children 4 (branch (branch (state 42) 43) 42)) 0 42 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof256 : All (children 4 (branch (branch (state 42) 43) 42)) 42 50 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof257 : All (children 4 (branch (branch (state 42) 43) 42)) 50 144 :=
  from_batch (by decide +kernel)

private theorem proof258 : All (children 4 (branch (branch (state 42) 43) 42)) 0 144 :=
  (join proof255 (join proof256 proof257))

private theorem proof259 : All (children 5 (branch (state 42) 43)) 42 43 :=
  single (children 5 (branch (state 42) 43)) 42 (expand 4 (branch (branch (state 42) 43) 42) (by decide +kernel) proof258)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof260 : All (children 5 (branch (state 42) 43)) 43 72 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof261 : All (children 5 (branch (state 42) 43)) 72 105 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof262 : All (children 5 (branch (state 42) 43)) 105 144 :=
  from_batch (by decide +kernel)

private theorem proof263 : All (children 5 (branch (state 42) 43)) 0 144 :=
  (join (join (join proof248 proof249) (join proof253 proof254)) (join (join proof259 proof260) (join proof261 proof262)))

private theorem proof264 : All (children 6 (state 42)) 43 44 :=
  single (children 6 (state 42)) 43 (expand 5 (branch (state 42) 43) (by decide +kernel) proof263)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof265 : All (children 6 (state 42)) 44 144 :=
  from_batch (by decide +kernel)

private theorem proof266 : All (children 6 (state 42)) 0 144 :=
  (join (join proof235 (join proof236 proof246)) (join proof247 (join proof264 proof265)))

private theorem proof267 : All ok 42 43 :=
  single ok 42 (fresh 42 (expand 6 (state 42) (by decide +kernel) proof266))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof268 : All (children 6 (state 43)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof269 : All (children 6 (state 43)) 3 10 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof270 : All (children 6 (state 43)) 10 43 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof271 : All (children 6 (state 43)) 43 44 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof272 : All (children 6 (state 43)) 44 76 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof273 : All (children 6 (state 43)) 76 82 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof274 : All (children 6 (state 43)) 82 110 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof275 : All (children 6 (state 43)) 110 144 :=
  from_batch (by decide +kernel)

private theorem proof276 : All (children 6 (state 43)) 0 144 :=
  (join (join (join proof268 proof269) (join proof270 proof271)) (join (join proof272 proof273) (join proof274 proof275)))

private theorem proof277 : All ok 43 44 :=
  single ok 43 (fresh 43 (expand 6 (state 43) (by decide +kernel) proof276))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof278 : All (children 6 (state 44)) 0 1 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof279 : All (children 6 (state 44)) 1 6 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof280 : All (children 5 (branch (state 44) 6)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof281 : All (children 5 (branch (state 44) 6)) 7 27 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof282 : All (children 5 (branch (state 44) 6)) 27 44 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof283 : All (children 4 (branch (branch (state 44) 6) 44)) 0 83 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof284 : All (children 4 (branch (branch (state 44) 6) 44)) 83 115 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof285 : All (children 4 (branch (branch (state 44) 6) 44)) 115 144 :=
  from_batch (by decide +kernel)

private theorem proof286 : All (children 4 (branch (branch (state 44) 6) 44)) 0 144 :=
  (join proof283 (join proof284 proof285))

private theorem proof287 : All (children 5 (branch (state 44) 6)) 44 45 :=
  single (children 5 (branch (state 44) 6)) 44 (expand 4 (branch (branch (state 44) 6) 44) (by decide +kernel) proof286)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof288 : All (children 5 (branch (state 44) 6)) 45 81 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof289 : All (children 5 (branch (state 44) 6)) 81 111 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof290 : All (children 5 (branch (state 44) 6)) 111 114 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof291 : All (children 5 (branch (state 44) 6)) 114 119 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof292 : All (children 5 (branch (state 44) 6)) 119 144 :=
  from_batch (by decide +kernel)

private theorem proof293 : All (children 5 (branch (state 44) 6)) 0 144 :=
  (join (join (join proof280 proof281) (join proof282 proof287)) (join (join proof288 proof289) (join proof290 (join proof291 proof292))))

private theorem proof294 : All (children 6 (state 44)) 6 7 :=
  single (children 6 (state 44)) 6 (expand 5 (branch (state 44) 6) (by decide +kernel) proof293)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof295 : All (children 6 (state 44)) 7 8 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof296 : All (children 6 (state 44)) 8 9 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof297 : All (children 6 (state 44)) 9 15 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof298 : All (children 6 (state 44)) 15 31 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof299 : All (children 6 (state 44)) 31 38 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof300 : All (children 6 (state 44)) 38 44 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof301 : All (children 5 (branch (state 44) 44)) 0 19 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof302 : All (children 5 (branch (state 44) 44)) 19 49 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof303 : All (children 5 (branch (state 44) 44)) 49 73 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof304 : All (children 5 (branch (state 44) 44)) 73 81 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof305 : All (children 5 (branch (state 44) 44)) 81 85 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof306 : All (children 5 (branch (state 44) 44)) 85 114 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof307 : All (children 5 (branch (state 44) 44)) 114 144 :=
  from_batch (by decide +kernel)

private theorem proof308 : All (children 5 (branch (state 44) 44)) 0 144 :=
  (join (join proof301 (join proof302 proof303)) (join (join proof304 proof305) (join proof306 proof307)))

private theorem proof309 : All (children 6 (state 44)) 44 45 :=
  single (children 6 (state 44)) 44 (expand 5 (branch (state 44) 44) (by decide +kernel) proof308)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof310 : All (children 6 (state 44)) 45 48 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof311 : All (children 5 (branch (state 44) 48)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof312 : All (children 5 (branch (state 44) 48)) 44 144 :=
  from_batch (by decide +kernel)

private theorem proof313 : All (children 5 (branch (state 44) 48)) 0 144 :=
  (join proof311 proof312)

private theorem proof314 : All (children 6 (state 44)) 48 49 :=
  single (children 6 (state 44)) 48 (expand 5 (branch (state 44) 48) (by decide +kernel) proof313)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof315 : All (children 6 (state 44)) 49 71 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof316 : All (children 6 (state 44)) 71 75 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof317 : All (children 6 (state 44)) 75 80 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof318 : All (children 6 (state 44)) 80 84 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof319 : All (children 6 (state 44)) 84 89 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof320 : All (children 6 (state 44)) 89 110 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof321 : All (children 6 (state 44)) 110 111 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof322 : All (children 6 (state 44)) 111 114 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof323 : All (children 6 (state 44)) 114 118 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof324 : All (children 6 (state 44)) 118 123 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof325 : All (children 6 (state 44)) 123 129 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof326 : All (children 6 (state 44)) 129 144 :=
  from_batch (by decide +kernel)

private theorem proof327 : All (children 6 (state 44)) 0 144 :=
  (join (join (join (join proof278 (join proof279 proof294)) (join proof295 (join proof296 proof297))) (join (join proof298 (join proof299 proof300)) (join proof309 (join proof310 proof314)))) (join (join (join proof315 (join proof316 proof317)) (join proof318 (join proof319 proof320))) (join (join proof321 (join proof322 proof323)) (join proof324 (join proof325 proof326)))))

private theorem proof328 : All ok 44 45 :=
  single ok 44 (fresh 44 (expand 6 (state 44) (by decide +kernel) proof327))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof329 : All (children 6 (state 45)) 0 5 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof330 : All (children 6 (state 45)) 5 6 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof331 : All (children 6 (state 45)) 6 45 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof332 : All (children 6 (state 45)) 45 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof333 : All (children 6 (state 45)) 46 121 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof334 : All (children 6 (state 45)) 121 144 :=
  from_batch (by decide +kernel)

private theorem proof335 : All (children 6 (state 45)) 0 144 :=
  (join (join proof329 (join proof330 proof331)) (join proof332 (join proof333 proof334)))

private theorem proof336 : All ok 45 46 :=
  single ok 45 (fresh 45 (expand 6 (state 45) (by decide +kernel) proof335))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof337 : All ok 46 58 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof338 : All ok 58 59 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof339 : All ok 59 60 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof340 : All ok 60 61 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof341 : All ok 61 62 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof342 : All (children 6 (state 62)) 0 76 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof343 : All (children 6 (state 62)) 76 144 :=
  from_batch (by decide +kernel)

private theorem proof344 : All (children 6 (state 62)) 0 144 :=
  (join proof342 proof343)

private theorem proof345 : All ok 62 63 :=
  single ok 62 (fresh 62 (expand 6 (state 62) (by decide +kernel) proof344))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof346 : All (children 6 (state 63)) 0 63 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof347 : All (children 6 (state 63)) 63 123 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof348 : All (children 6 (state 63)) 123 144 :=
  from_batch (by decide +kernel)

private theorem proof349 : All (children 6 (state 63)) 0 144 :=
  (join proof346 (join proof347 proof348))

private theorem proof350 : All ok 63 64 :=
  single ok 63 (fresh 63 (expand 6 (state 63) (by decide +kernel) proof349))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof351 : All (children 6 (state 64)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof352 : All (children 6 (state 64)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof353 : All (children 6 (state 64)) 0 144 :=
  (join proof351 proof352)

private theorem proof354 : All ok 64 65 :=
  single ok 64 (fresh 64 (expand 6 (state 64) (by decide +kernel) proof353))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof355 : All (children 6 (state 65)) 0 65 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof356 : All (children 6 (state 65)) 65 144 :=
  from_batch (by decide +kernel)

private theorem proof357 : All (children 6 (state 65)) 0 144 :=
  (join proof355 proof356)

private theorem proof358 : All ok 65 66 :=
  single ok 65 (fresh 65 (expand 6 (state 65) (by decide +kernel) proof357))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof359 : All (children 6 (state 66)) 0 66 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof360 : All (children 6 (state 66)) 66 144 :=
  from_batch (by decide +kernel)

private theorem proof361 : All (children 6 (state 66)) 0 144 :=
  (join proof359 proof360)

private theorem proof362 : All ok 66 67 :=
  single ok 66 (fresh 66 (expand 6 (state 66) (by decide +kernel) proof361))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof363 : All (children 6 (state 67)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof364 : All (children 6 (state 67)) 46 112 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof365 : All (children 6 (state 67)) 112 144 :=
  from_batch (by decide +kernel)

private theorem proof366 : All (children 6 (state 67)) 0 144 :=
  (join proof363 (join proof364 proof365))

private theorem proof367 : All ok 67 68 :=
  single ok 67 (fresh 67 (expand 6 (state 67) (by decide +kernel) proof366))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof368 : All (children 6 (state 68)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof369 : All (children 6 (state 68)) 3 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof370 : All (children 6 (state 68)) 46 104 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof371 : All (children 6 (state 68)) 104 144 :=
  from_batch (by decide +kernel)

private theorem proof372 : All (children 6 (state 68)) 0 144 :=
  (join (join proof368 proof369) (join proof370 proof371))

private theorem proof373 : All ok 68 69 :=
  single ok 68 (fresh 68 (expand 6 (state 68) (by decide +kernel) proof372))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof374 : All (children 6 (state 69)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof375 : All (children 6 (state 69)) 3 4 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof376 : All (children 6 (state 69)) 4 70 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof377 : All (children 6 (state 69)) 70 144 :=
  from_batch (by decide +kernel)

private theorem proof378 : All (children 6 (state 69)) 0 144 :=
  (join (join proof374 proof375) (join proof376 proof377))

private theorem proof379 : All ok 69 70 :=
  single ok 69 (fresh 69 (expand 6 (state 69) (by decide +kernel) proof378))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof380 : All (children 6 (state 70)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof381 : All (children 6 (state 70)) 3 25 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof382 : All (children 6 (state 70)) 25 112 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof383 : All (children 6 (state 70)) 112 144 :=
  from_batch (by decide +kernel)

private theorem proof384 : All (children 6 (state 70)) 0 144 :=
  (join (join proof380 proof381) (join proof382 proof383))

private theorem proof385 : All ok 70 71 :=
  single ok 70 (fresh 70 (expand 6 (state 70) (by decide +kernel) proof384))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof386 : All (children 6 (state 71)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof387 : All (children 6 (state 71)) 3 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof388 : All (children 6 (state 71)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof389 : All (children 6 (state 71)) 0 144 :=
  (join proof386 (join proof387 proof388))

private theorem proof390 : All ok 71 72 :=
  single ok 71 (fresh 71 (expand 6 (state 71) (by decide +kernel) proof389))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof391 : All (children 6 (state 72)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof392 : All (children 6 (state 72)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof393 : All (children 6 (state 72)) 0 144 :=
  (join proof391 proof392)

private theorem proof394 : All ok 72 73 :=
  single ok 72 (fresh 72 (expand 6 (state 72) (by decide +kernel) proof393))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof395 : All ok 73 74 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof396 : All (children 6 (state 74)) 0 74 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof397 : All (children 6 (state 74)) 74 144 :=
  from_batch (by decide +kernel)

private theorem proof398 : All (children 6 (state 74)) 0 144 :=
  (join proof396 proof397)

private theorem proof399 : All ok 74 75 :=
  single ok 74 (fresh 74 (expand 6 (state 74) (by decide +kernel) proof398))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof400 : All (children 6 (state 75)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof401 : All (children 6 (state 75)) 3 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof402 : All (children 6 (state 75)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof403 : All (children 6 (state 75)) 0 144 :=
  (join proof400 (join proof401 proof402))

private theorem proof404 : All ok 75 76 :=
  single ok 75 (fresh 75 (expand 6 (state 75) (by decide +kernel) proof403))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof405 : All (children 6 (state 76)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof406 : All (children 6 (state 76)) 3 42 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof407 : All (children 6 (state 76)) 42 77 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof408 : All (children 6 (state 76)) 77 144 :=
  from_batch (by decide +kernel)

private theorem proof409 : All (children 6 (state 76)) 0 144 :=
  (join (join proof405 proof406) (join proof407 proof408))

private theorem proof410 : All ok 76 77 :=
  single ok 76 (fresh 76 (expand 6 (state 76) (by decide +kernel) proof409))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof411 : All (children 6 (state 77)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof412 : All (children 6 (state 77)) 3 4 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof413 : All (children 6 (state 77)) 4 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof414 : All (children 6 (state 77)) 46 77 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof415 : All (children 6 (state 77)) 77 144 :=
  from_batch (by decide +kernel)

private theorem proof416 : All (children 6 (state 77)) 0 144 :=
  (join (join proof411 proof412) (join proof413 (join proof414 proof415)))

private theorem proof417 : All ok 77 78 :=
  single ok 77 (fresh 77 (expand 6 (state 77) (by decide +kernel) proof416))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof418 : All (children 6 (state 78)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof419 : All (children 6 (state 78)) 3 4 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof420 : All (children 6 (state 78)) 4 78 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof421 : All (children 6 (state 78)) 78 144 :=
  from_batch (by decide +kernel)

private theorem proof422 : All (children 6 (state 78)) 0 144 :=
  (join (join proof418 proof419) (join proof420 proof421))

private theorem proof423 : All ok 78 79 :=
  single ok 78 (fresh 78 (expand 6 (state 78) (by decide +kernel) proof422))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof424 : All (children 6 (state 79)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof425 : All (children 6 (state 79)) 3 35 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof426 : All (children 6 (state 79)) 35 79 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof427 : All (children 6 (state 79)) 79 144 :=
  from_batch (by decide +kernel)

private theorem proof428 : All (children 6 (state 79)) 0 144 :=
  (join (join proof424 proof425) (join proof426 proof427))

private theorem proof429 : All ok 79 80 :=
  single ok 79 (fresh 79 (expand 6 (state 79) (by decide +kernel) proof428))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof430 : All (children 6 (state 80)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof431 : All (children 6 (state 80)) 3 36 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof432 : All (children 6 (state 80)) 36 81 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof433 : All (children 6 (state 80)) 81 144 :=
  from_batch (by decide +kernel)

private theorem proof434 : All (children 6 (state 80)) 0 144 :=
  (join (join proof430 proof431) (join proof432 proof433))

private theorem proof435 : All ok 80 81 :=
  single ok 80 (fresh 80 (expand 6 (state 80) (by decide +kernel) proof434))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof436 : All (children 6 (state 81)) 0 37 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof437 : All (children 6 (state 81)) 37 81 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof438 : All (children 6 (state 81)) 81 144 :=
  from_batch (by decide +kernel)

private theorem proof439 : All (children 6 (state 81)) 0 144 :=
  (join proof436 (join proof437 proof438))

private theorem proof440 : All ok 81 82 :=
  single ok 81 (fresh 81 (expand 6 (state 81) (by decide +kernel) proof439))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof441 : All (children 6 (state 82)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof442 : All (children 6 (state 82)) 46 107 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof443 : All (children 6 (state 82)) 107 144 :=
  from_batch (by decide +kernel)

private theorem proof444 : All (children 6 (state 82)) 0 144 :=
  (join proof441 (join proof442 proof443))

private theorem proof445 : All ok 82 83 :=
  single ok 82 (fresh 82 (expand 6 (state 82) (by decide +kernel) proof444))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof446 : All (children 6 (state 83)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof447 : All (children 6 (state 83)) 3 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof448 : All (children 6 (state 83)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof449 : All (children 6 (state 83)) 0 144 :=
  (join proof446 (join proof447 proof448))

private theorem proof450 : All ok 83 84 :=
  single ok 83 (fresh 83 (expand 6 (state 83) (by decide +kernel) proof449))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof451 : All (children 6 (state 84)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof452 : All (children 6 (state 84)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof453 : All (children 6 (state 84)) 0 144 :=
  (join proof451 proof452)

private theorem proof454 : All ok 84 85 :=
  single ok 84 (fresh 84 (expand 6 (state 84) (by decide +kernel) proof453))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof455 : All (children 6 (state 85)) 0 41 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof456 : All (children 6 (state 85)) 41 85 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof457 : All (children 6 (state 85)) 85 144 :=
  from_batch (by decide +kernel)

private theorem proof458 : All (children 6 (state 85)) 0 144 :=
  (join proof455 (join proof456 proof457))

private theorem proof459 : All ok 85 86 :=
  single ok 85 (fresh 85 (expand 6 (state 85) (by decide +kernel) proof458))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof460 : All ok 86 87 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof461 : All ok 87 88 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof462 : All ok 88 90 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof463 : All ok 90 102 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof464 : All (children 5 (branch (state 102) 0)) 0 73 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof465 : All (children 5 (branch (state 102) 0)) 73 144 :=
  from_batch (by decide +kernel)

private theorem proof466 : All (children 5 (branch (state 102) 0)) 0 144 :=
  (join proof464 proof465)

private theorem proof467 : All (children 6 (state 102)) 0 1 :=
  single (children 6 (state 102)) 0 (expand 5 (branch (state 102) 0) (by decide +kernel) proof466)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof468 : All (children 6 (state 102)) 1 28 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof469 : All (children 6 (state 102)) 28 37 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof470 : All (children 6 (state 102)) 37 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof471 : All (children 6 (state 102)) 46 61 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof472 : All (children 6 (state 102)) 61 71 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof473 : All (children 6 (state 102)) 71 80 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof474 : All (children 6 (state 102)) 80 106 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof475 : All (children 6 (state 102)) 106 113 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof476 : All (children 6 (state 102)) 113 121 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof477 : All (children 6 (state 102)) 121 144 :=
  from_batch (by decide +kernel)

private theorem proof478 : All (children 6 (state 102)) 0 144 :=
  (join (join (join proof467 proof468) (join proof469 (join proof470 proof471))) (join (join proof472 (join proof473 proof474)) (join proof475 (join proof476 proof477))))

private theorem proof479 : All ok 102 103 :=
  single ok 102 (fresh 102 (expand 6 (state 102) (by decide +kernel) proof478))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof480 : All (children 5 (branch (state 103) 0)) 0 44 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof481 : All (children 5 (branch (state 103) 0)) 44 109 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof482 : All (children 5 (branch (state 103) 0)) 109 144 :=
  from_batch (by decide +kernel)

private theorem proof483 : All (children 5 (branch (state 103) 0)) 0 144 :=
  (join proof480 (join proof481 proof482))

private theorem proof484 : All (children 6 (state 103)) 0 1 :=
  single (children 6 (state 103)) 0 (expand 5 (branch (state 103) 0) (by decide +kernel) proof483)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof485 : All (children 6 (state 103)) 1 59 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof486 : All (children 6 (state 103)) 59 104 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof487 : All (children 6 (state 103)) 104 144 :=
  from_batch (by decide +kernel)

private theorem proof488 : All (children 6 (state 103)) 0 144 :=
  (join (join proof484 proof485) (join proof486 proof487))

private theorem proof489 : All ok 103 104 :=
  single ok 103 (fresh 103 (expand 6 (state 103) (by decide +kernel) proof488))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof490 : All (children 6 (state 104)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof491 : All (children 6 (state 104)) 3 60 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof492 : All (children 6 (state 104)) 60 114 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof493 : All (children 6 (state 104)) 114 144 :=
  from_batch (by decide +kernel)

private theorem proof494 : All (children 6 (state 104)) 0 144 :=
  (join (join proof490 proof491) (join proof492 proof493))

private theorem proof495 : All ok 104 105 :=
  single ok 104 (fresh 104 (expand 6 (state 104) (by decide +kernel) proof494))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof496 : All (children 6 (state 105)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof497 : All (children 4 (branch (branch (state 105) 3) 0)) 0 90 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof498 : All (children 4 (branch (branch (state 105) 3) 0)) 90 144 :=
  from_batch (by decide +kernel)

private theorem proof499 : All (children 4 (branch (branch (state 105) 3) 0)) 0 144 :=
  (join proof497 proof498)

private theorem proof500 : All (children 5 (branch (state 105) 3)) 0 1 :=
  single (children 5 (branch (state 105) 3)) 0 (expand 4 (branch (branch (state 105) 3) 0) (by decide +kernel) proof499)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof501 : All (children 5 (branch (state 105) 3)) 1 32 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof502 : All (children 5 (branch (state 105) 3)) 32 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof503 : All (children 5 (branch (state 105) 3)) 46 67 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof504 : All (children 5 (branch (state 105) 3)) 67 81 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof505 : All (children 5 (branch (state 105) 3)) 81 112 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof506 : All (children 4 (branch (branch (state 105) 3) 112)) 0 113 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof507 : All (children 4 (branch (branch (state 105) 3) 112)) 113 144 :=
  from_batch (by decide +kernel)

private theorem proof508 : All (children 4 (branch (branch (state 105) 3) 112)) 0 144 :=
  (join proof506 proof507)

private theorem proof509 : All (children 5 (branch (state 105) 3)) 112 113 :=
  single (children 5 (branch (state 105) 3)) 112 (expand 4 (branch (branch (state 105) 3) 112) (by decide +kernel) proof508)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof510 : All (children 5 (branch (state 105) 3)) 113 144 :=
  from_batch (by decide +kernel)

private theorem proof511 : All (children 5 (branch (state 105) 3)) 0 144 :=
  (join (join (join proof500 proof501) (join proof502 proof503)) (join (join proof504 proof505) (join proof509 proof510)))

private theorem proof512 : All (children 6 (state 105)) 3 4 :=
  single (children 6 (state 105)) 3 (expand 5 (branch (state 105) 3) (by decide +kernel) proof511)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof513 : All (children 6 (state 105)) 4 106 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof514 : All (children 6 (state 105)) 106 144 :=
  from_batch (by decide +kernel)

private theorem proof515 : All (children 6 (state 105)) 0 144 :=
  (join (join proof496 proof512) (join proof513 proof514))

private theorem proof516 : All ok 105 106 :=
  single ok 105 (fresh 105 (expand 6 (state 105) (by decide +kernel) proof515))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof517 : All (children 6 (state 106)) 0 7 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof518 : All (children 6 (state 106)) 7 107 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof519 : All (children 6 (state 106)) 107 144 :=
  from_batch (by decide +kernel)

private theorem proof520 : All (children 6 (state 106)) 0 144 :=
  (join proof517 (join proof518 proof519))

private theorem proof521 : All ok 106 107 :=
  single ok 106 (fresh 106 (expand 6 (state 106) (by decide +kernel) proof520))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof522 : All (children 5 (branch (state 107) 0)) 0 4 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof523 : All (children 5 (branch (state 107) 0)) 4 5 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof524 : All (children 5 (branch (state 107) 0)) 5 144 :=
  from_batch (by decide +kernel)

private theorem proof525 : All (children 5 (branch (state 107) 0)) 0 144 :=
  (join proof522 (join proof523 proof524))

private theorem proof526 : All (children 6 (state 107)) 0 1 :=
  single (children 6 (state 107)) 0 (expand 5 (branch (state 107) 0) (by decide +kernel) proof525)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof527 : All (children 6 (state 107)) 1 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof528 : All (children 5 (branch (state 107) 3)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof529 : All (children 5 (branch (state 107) 3)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof530 : All (children 5 (branch (state 107) 3)) 0 144 :=
  (join proof528 proof529)

private theorem proof531 : All (children 6 (state 107)) 3 4 :=
  single (children 6 (state 107)) 3 (expand 5 (branch (state 107) 3) (by decide +kernel) proof530)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof532 : All (children 6 (state 107)) 4 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof533 : All (children 6 (state 107)) 46 108 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof534 : All (children 5 (branch (state 107) 108)) 0 4 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof535 : All (children 5 (branch (state 107) 108)) 4 5 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof536 : All (children 5 (branch (state 107) 108)) 5 107 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof537 : All (children 5 (branch (state 107) 108)) 107 108 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof538 : All (children 5 (branch (state 107) 108)) 108 144 :=
  from_batch (by decide +kernel)

private theorem proof539 : All (children 5 (branch (state 107) 108)) 0 144 :=
  (join (join proof534 proof535) (join proof536 (join proof537 proof538)))

private theorem proof540 : All (children 6 (state 107)) 108 109 :=
  single (children 6 (state 107)) 108 (expand 5 (branch (state 107) 108) (by decide +kernel) proof539)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof541 : All (children 6 (state 107)) 109 144 :=
  from_batch (by decide +kernel)

private theorem proof542 : All (children 6 (state 107)) 0 144 :=
  (join (join proof526 (join proof527 proof531)) (join (join proof532 proof533) (join proof540 proof541)))

private theorem proof543 : All ok 107 108 :=
  single ok 107 (fresh 107 (expand 6 (state 107) (by decide +kernel) proof542))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof544 : All (children 6 (state 108)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof545 : All (children 5 (branch (state 108) 3)) 0 108 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof546 : All (children 4 (branch (branch (state 108) 3) 108)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof547 : All (children 4 (branch (branch (state 108) 3) 108)) 46 118 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof548 : All (children 4 (branch (branch (state 108) 3) 108)) 118 144 :=
  from_batch (by decide +kernel)

private theorem proof549 : All (children 4 (branch (branch (state 108) 3) 108)) 0 144 :=
  (join proof546 (join proof547 proof548))

private theorem proof550 : All (children 5 (branch (state 108) 3)) 108 109 :=
  single (children 5 (branch (state 108) 3)) 108 (expand 4 (branch (branch (state 108) 3) 108) (by decide +kernel) proof549)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof551 : All (children 5 (branch (state 108) 3)) 109 144 :=
  from_batch (by decide +kernel)

private theorem proof552 : All (children 5 (branch (state 108) 3)) 0 144 :=
  (join proof545 (join proof550 proof551))

private theorem proof553 : All (children 6 (state 108)) 3 4 :=
  single (children 6 (state 108)) 3 (expand 5 (branch (state 108) 3) (by decide +kernel) proof552)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof554 : All (children 6 (state 108)) 4 109 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof555 : All (children 6 (state 108)) 109 144 :=
  from_batch (by decide +kernel)

private theorem proof556 : All (children 6 (state 108)) 0 144 :=
  (join (join proof544 proof553) (join proof554 proof555))

private theorem proof557 : All ok 108 109 :=
  single ok 108 (fresh 108 (expand 6 (state 108) (by decide +kernel) proof556))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof558 : All (children 6 (state 109)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof559 : All (children 5 (branch (state 109) 3)) 0 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof560 : All (children 5 (branch (state 109) 3)) 46 144 :=
  from_batch (by decide +kernel)

private theorem proof561 : All (children 5 (branch (state 109) 3)) 0 144 :=
  (join proof559 proof560)

private theorem proof562 : All (children 6 (state 109)) 3 4 :=
  single (children 6 (state 109)) 3 (expand 5 (branch (state 109) 3) (by decide +kernel) proof561)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof563 : All (children 6 (state 109)) 4 102 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof564 : All (children 6 (state 109)) 102 110 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof565 : All (children 6 (state 109)) 110 111 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof566 : All (children 6 (state 109)) 111 144 :=
  from_batch (by decide +kernel)

private theorem proof567 : All (children 6 (state 109)) 0 144 :=
  (join (join proof558 (join proof562 proof563)) (join proof564 (join proof565 proof566)))

private theorem proof568 : All ok 109 110 :=
  single ok 109 (fresh 109 (expand 6 (state 109) (by decide +kernel) proof567))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof569 : All (children 6 (state 110)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof570 : All (children 5 (branch (state 110) 3)) 0 110 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof571 : All (children 5 (branch (state 110) 3)) 110 144 :=
  from_batch (by decide +kernel)

private theorem proof572 : All (children 5 (branch (state 110) 3)) 0 144 :=
  (join proof570 proof571)

private theorem proof573 : All (children 6 (state 110)) 3 4 :=
  single (children 6 (state 110)) 3 (expand 5 (branch (state 110) 3) (by decide +kernel) proof572)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof574 : All (children 6 (state 110)) 4 110 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof575 : All (children 6 (state 110)) 110 111 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof576 : All (children 6 (state 110)) 111 112 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof577 : All (children 6 (state 110)) 112 144 :=
  from_batch (by decide +kernel)

private theorem proof578 : All (children 6 (state 110)) 0 144 :=
  (join (join proof569 (join proof573 proof574)) (join proof575 (join proof576 proof577)))

private theorem proof579 : All ok 110 111 :=
  single ok 110 (fresh 110 (expand 6 (state 110) (by decide +kernel) proof578))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof580 : All (children 6 (state 111)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof581 : All (children 5 (branch (state 111) 3)) 0 111 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof582 : All (children 5 (branch (state 111) 3)) 111 144 :=
  from_batch (by decide +kernel)

private theorem proof583 : All (children 5 (branch (state 111) 3)) 0 144 :=
  (join proof581 proof582)

private theorem proof584 : All (children 6 (state 111)) 3 4 :=
  single (children 6 (state 111)) 3 (expand 5 (branch (state 111) 3) (by decide +kernel) proof583)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof585 : All (children 6 (state 111)) 4 67 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof586 : All (children 6 (state 111)) 67 112 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof587 : All (children 5 (branch (state 111) 112)) 0 111 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof588 : All (children 5 (branch (state 111) 112)) 111 144 :=
  from_batch (by decide +kernel)

private theorem proof589 : All (children 5 (branch (state 111) 112)) 0 144 :=
  (join proof587 proof588)

private theorem proof590 : All (children 6 (state 111)) 112 113 :=
  single (children 6 (state 111)) 112 (expand 5 (branch (state 111) 112) (by decide +kernel) proof589)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof591 : All (children 6 (state 111)) 113 144 :=
  from_batch (by decide +kernel)

private theorem proof592 : All (children 6 (state 111)) 0 144 :=
  (join (join proof580 (join proof584 proof585)) (join proof586 (join proof590 proof591)))

private theorem proof593 : All ok 111 112 :=
  single ok 111 (fresh 111 (expand 6 (state 111) (by decide +kernel) proof592))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof594 : All (children 6 (state 112)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof595 : All (children 5 (branch (state 112) 3)) 0 112 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof596 : All (children 5 (branch (state 112) 3)) 112 144 :=
  from_batch (by decide +kernel)

private theorem proof597 : All (children 5 (branch (state 112) 3)) 0 144 :=
  (join proof595 proof596)

private theorem proof598 : All (children 6 (state 112)) 3 4 :=
  single (children 6 (state 112)) 3 (expand 5 (branch (state 112) 3) (by decide +kernel) proof597)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof599 : All (children 6 (state 112)) 4 68 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof600 : All (children 6 (state 112)) 68 113 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof601 : All (children 6 (state 112)) 113 141 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof602 : All (children 6 (state 112)) 141 144 :=
  from_batch (by decide +kernel)

private theorem proof603 : All (children 6 (state 112)) 0 144 :=
  (join (join proof594 (join proof598 proof599)) (join proof600 (join proof601 proof602)))

private theorem proof604 : All ok 112 113 :=
  single ok 112 (fresh 112 (expand 6 (state 112) (by decide +kernel) proof603))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof605 : All (children 6 (state 113)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof606 : All (children 6 (state 113)) 3 4 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof607 : All (children 6 (state 113)) 4 69 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof608 : All (children 6 (state 113)) 69 114 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof609 : All (children 6 (state 113)) 114 144 :=
  from_batch (by decide +kernel)

private theorem proof610 : All (children 6 (state 113)) 0 144 :=
  (join (join proof605 proof606) (join proof607 (join proof608 proof609)))

private theorem proof611 : All ok 113 114 :=
  single ok 113 (fresh 113 (expand 6 (state 113) (by decide +kernel) proof610))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof612 : All (children 6 (state 114)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof613 : All (children 6 (state 114)) 3 15 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof614 : All (children 6 (state 114)) 15 74 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof615 : All (children 6 (state 114)) 74 115 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof616 : All (children 6 (state 114)) 115 144 :=
  from_batch (by decide +kernel)

private theorem proof617 : All (children 6 (state 114)) 0 144 :=
  (join (join proof612 proof613) (join proof614 (join proof615 proof616)))

private theorem proof618 : All ok 114 115 :=
  single ok 114 (fresh 114 (expand 6 (state 114) (by decide +kernel) proof617))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof619 : All (children 6 (state 115)) 0 3 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof620 : All (children 6 (state 115)) 3 46 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof621 : All (children 6 (state 115)) 46 116 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof622 : All (children 6 (state 115)) 116 144 :=
  from_batch (by decide +kernel)

private theorem proof623 : All (children 6 (state 115)) 0 144 :=
  (join (join proof619 proof620) (join proof621 proof622))

private theorem proof624 : All ok 115 116 :=
  single ok 115 (fresh 115 (expand 6 (state 115) (by decide +kernel) proof623))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof625 : All ok 116 117 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof626 : All ok 117 118 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof627 : All ok 118 119 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof628 : All ok 119 120 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof629 : All ok 120 121 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof630 : All ok 121 122 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof631 : All ok 122 123 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof632 : All ok 123 124 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof633 : All ok 124 125 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof634 : All ok 125 126 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof635 : All ok 126 127 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof636 : All ok 127 128 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof637 : All ok 128 129 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof638 : All ok 129 130 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof639 : All ok 130 131 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof640 : All ok 131 132 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof641 : All ok 132 133 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof642 : All ok 133 134 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof643 : All ok 134 135 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof644 : All ok 135 136 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof645 : All ok 136 137 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof646 : All ok 137 138 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof647 : All ok 138 139 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof648 : All ok 139 140 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof649 : All ok 140 141 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof650 : All ok 141 142 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof651 : All ok 142 143 :=
  from_batch (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem proof652 : All ok 143 144 :=
  from_batch (by decide +kernel)

private theorem proof653 : All ok 0 144 :=
  (join (join (join (join (join (join proof1 (join proof33 proof49)) (join (join proof54 proof60) (join proof61 proof65))) (join (join proof66 (join proof70 proof74)) (join (join proof78 proof82) (join proof86 proof87)))) (join (join (join proof88 (join proof89 proof90)) (join (join proof91 proof92) (join proof93 proof94))) (join (join proof95 (join proof96 proof97)) (join (join proof102 proof108) (join proof114 proof123))))) (join (join (join (join proof129 (join proof140 proof154)) (join (join proof161 proof206) (join proof223 proof267))) (join (join proof277 (join proof328 proof336)) (join (join proof337 proof338) (join proof339 proof340)))) (join (join (join proof341 (join proof345 proof350)) (join (join proof354 proof358) (join proof362 proof367))) (join (join proof373 (join proof379 proof385)) (join (join proof390 proof394) (join proof395 proof399)))))) (join (join (join (join (join proof404 (join proof410 proof417)) (join (join proof423 proof429) (join proof435 proof440))) (join (join proof445 (join proof450 proof454)) (join (join proof459 proof460) (join proof461 proof462)))) (join (join (join proof463 (join proof479 proof489)) (join (join proof495 proof516) (join proof521 proof543))) (join (join proof557 (join proof568 proof579)) (join (join proof593 proof604) (join proof611 proof618))))) (join (join (join (join proof624 (join proof625 proof626)) (join (join proof627 proof628) (join proof629 proof630))) (join (join proof631 (join proof632 proof633)) (join (join proof634 proof635) (join proof636 proof637)))) (join (join (join proof638 (join proof639 proof640)) (join (join proof641 proof642) (join proof643 proof644))) (join (join (join proof645 proof646) (join proof647 proof648)) (join (join proof649 proof650) (join proof651 proof652)))))))

theorem all_ok : All ok 0 144 := proof653

end StickCert

theorem OMA.solution : OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H1_R1.H2 :=
  StickCert.goal StickCert.all_ok

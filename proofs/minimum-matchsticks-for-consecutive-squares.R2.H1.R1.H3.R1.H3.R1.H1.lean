import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @ddanila
-- This verifies starts 2 through 16 with four distinct sites, using
-- @S-Cassini-5895's reduction #380048 with the weights of @yi908478-oss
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
      max r (min 12 (Nat.sqrt ((s-1)/10000) + 1) - A.card)
def finish (A : Finset Z) (b : ℕ) : Bool := decide (b ≤ gap A)
def advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    (List.finRange 144).all fun a =>
      let x : (ZMod 144) := a
      let B := insert x (insert (x + (k : (ZMod 144))) A)
      let r := (B \ A).card
      decide (b ≤ chargeFloor A r) ||
      decide (b + k ≤ chargeFloor A (r+1) + gap B) ||
      f B (b - r*k)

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
  | i+1 => count ((z + ones*(2147483647 - 10000*(11-i)*(11-i))) &&& v) + extra v z i

def bill (v z k c r : ℕ) := k*r + extra v z (12-(c+r))


def due (s : S) (k r : ℕ) :=
  let a := suffix s.h
  let v := (a+bias) &&& tags
  bill v (a + ones*s.e) k s.xs.length r

def prepaid (f : S → ℕ → Bool) (q c : ℕ) (u : S) (b : ℕ) :=
  decide (q ≤ c + count ((suffix u.h+bias) &&& tags)) || f u b

def move (f : S → ℕ → Bool) (s : S) (b k x : ℕ) :=
  let y := (x+k)%144
  let u := add (add s y) x
  if occ s x || occ s y then prepaid f (b+k) (due s k 2) u (b-k)
  else prepaid f (b+k) (due s k 3) u (b-2*k)

def run (f : S → ℕ → Bool) (s : S) (b : ℕ) : Bool :=
  let k := count ((suffix s.h+bias) &&& tags)
  if b ≤ k then true else if k = 0 then false else
  if b ≤ due s k 1 then true else
  if b ≤ due s k 2 then
    let g := prepaid f (b+k) (due s k 2)
    s.xs.all fun x =>
      g (add s ((x+k)%144)) (b-k) && g (add s ((x+144-k)%144)) (b-k)
  else
    (List.range 144).all (move f s b k)

def last (s : S) (b : ℕ) := decide (b ≤ count ((suffix s.h+bias) &&& tags))

def search : ℕ → S → ℕ → Bool
  | 0 => last
  | n+1 => run (search n)


def start (x : ℕ) := add (add (add (add ⟨[],0,0,initialH,0,0⟩ 47) 0) ((x+46)%144)) x
def ok (x : ℕ) := decide (x=47) || search 7 (start x) 263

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

def cap (x : ℕ) := min 12 (Nat.sqrt ((x-1)/10000) + 1)

theorem cap_step (x j : ℕ) (hj : 0 < j) (hj' : j ≤ 11) :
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
    (n : ℕ) (hn : n ≤ 11) :
    extra v z n = ∑ i ∈ range (gap A), (cap (energy A i) - (12-n)) := by
  induction n with
  | zero =>
    rw [extra]
    symm
    apply sum_eq_zero
    intro i _
    exact Nat.sub_eq_zero_of_le (min_le_left _ _)
  | succ n ih =>
    have hu : 10000*(11-n)*(11-n) < 2147483648 := lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_left 10000 (Nat.sub_le 11 n)) (Nat.sub_le 11 n)) (by decide)
    rw [extra, cut hv hi hz _ hu, ih (by omega), ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show 12-n = 11-n+1 by omega, show 12-(n+1)=11-n by omega]
    exact cap_step _ _ (by omega) (by omega)

theorem bill_eq {h : ℕ} {A : Finset Z} (hh : HRep h A) {r : ℕ} (hr : 1 ≤ r) :
    bill ((suffix h+bias) &&& tags) (suffix h+ones*oldWeight A) (gap A) A.card r =
      chargeFloor A r := by
  have ht : ((suffix h+bias) &&& tags) ≤ tags := Nat.and_le_right
  have he := extra_eq ht (sl_live hh) (energy_slots hh) (12-(A.card+r)) (by omega)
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
  change r + (cap (energy A i) - (12-(12-(A.card+r)))) = max r (cap (energy A i) - A.card)
  have hcap : cap (energy A i) ≤ 12 := min_le_left _ _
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
-- The second bound reserves an additional site up to the new gap.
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

theorem freshCost (hk : gap A ≠ 0) (x : Z) :
    (insert x (insert (x+gap A) A) \ A).card =
      if x ∈ A ∨ x+gap A ∈ A then 1 else 2 := by
  have hn : (holes A).Nonempty := by
    by_contra! h
    simp [gap, h] at hk
  obtain ⟨d,hd,he⟩ := exists_mem_eq_sup (holes A) hn id
  change gap A = d at he
  have hm : gap A ∈ holes A := he.symm ▸ hd
  have ha := (mem_filter.mp hm).2
  have ne : x ≠ x+gap A := by
    intro h
    have hz : (gap A : Z) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdiv
    have := gap_le A
    omega
  rw [card_sdiff_of_subset (by intro a h; exact mem_insert_of_mem (mem_insert_of_mem h))]
  by_cases hx : x ∈ A
  · rw [if_pos (Or.inl hx), Finset.insert_comm, insert_eq_of_mem hx,
      card_insert_of_notMem (ha x hx)]
    omega
  by_cases hy : x+gap A ∈ A
  · rw [if_pos (Or.inr hy), insert_eq_of_mem hy, card_insert_of_notMem hx]
    omega
  rw [if_neg (not_or.mpr ⟨hx,hy⟩), card_insert_of_notMem (by simp [ne,hx]),
    card_insert_of_notMem hy]
  omega

theorem due_eq (hs : Rep s A) {r : ℕ} (hr : 1 ≤ r) :
    due s (gap A) r = chargeFloor A r := by
  simp only [due, hs.len, hs.old, bill_eq hs.hv hr]

def credit (g : Finset Z → ℕ → Bool) (q c : ℕ) (B : Finset Z) (b : ℕ) :=
  decide (q ≤ c + gap B) || g B b

theorem prepaid_ok (hf : Sound f g) (hs : Rep s A) (q : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Sound (prepaid f q (due s (gap A) r)) (credit g q (chargeFloor A r)) := by
  intro u B b hu h
  simp only [prepaid, credit, Bool.or_eq_true, gap_eq hu.hv, due_eq hs hr] at h ⊢
  exact h.imp_right (hf b hu)

theorem general (hf : Sound f g) (hs : Rep s A) (b : ℕ)
    (ht : ∀ i < 144, move f s b (gap A) i = true) (x : Z) :
    let k := gap A
    let B := insert x (insert (x+k) A)
    (if x ∈ A ∨ x+k ∈ A then credit g (b+k) (chargeFloor A 2) B (b-k)
     else credit g (b+k) (chargeFloor A 3) B (b-2*k)) = true := by
  let k := gap A
  have h := ht x.val (ZMod.val_lt _)
  let y := (x.val+k)%144
  have hy : y < 144 := Nat.mod_lt _ (by decide)
  have he : (occ s x.val || occ s y) = true ↔ (x ∈ A ∨ x+k ∈ A) := by
    rw [Bool.or_eq_true, hs.has _ (ZMod.val_lt _), hs.has _ hy, ZMod.natCast_zmod_val]
    rw [show (y:Z) = x+k from plus_cast x k]
  have hr := (hs.add_ok y hy).add_ok x.val (ZMod.val_lt _)
  rw [ZMod.natCast_zmod_val, show (y:Z) = x+k from plus_cast x k] at hr
  simp only [move] at h
  dsimp only
  by_cases hc : x ∈ A ∨ x+k ∈ A
  · rw [if_pos (he.mpr hc)] at h; rw [if_pos hc]
    exact prepaid_ok hf hs _ (show 1 ≤ 2 by decide) _ hr h
  · rw [if_neg (mt he.mp hc)] at h; rw [if_neg hc]
    exact prepaid_ok hf hs _ (show 1 ≤ 3 by decide) _ hr h

theorem step_ok (hf : Sound f g) : Sound (run f) (advance g) := by
  intro s A b hs h
  simp only [run, gap_eq hs.hv, due_eq hs (le_refl 1)] at h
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
  let k := gap A
  let B := insert x (insert (x+k) A)
  change (decide (b ≤ chargeFloor A (B \ A).card) ||
     decide (b + k ≤ chargeFloor A ((B \ A).card+1) + gap B) ||
     g B (b - (B \ A).card*k)) = true
  have hh : (B \ A).card = if x ∈ A ∨ x+k ∈ A then 1 else 2 := freshCost hk x
  rw [hh]
  by_cases hd : b ≤ due s k 2
  · rw [if_pos hd, List.all_eq_true] at h
    simp only [Bool.and_eq_true] at h
    by_cases hx : x ∈ A ∨ x+k ∈ A
    · have hp := touch (prepaid_ok hf hs (b+k) (show 1 ≤ 2 by decide)) hs b k
        (lt_of_le_of_lt (gap_le A) (by decide)) h x hx
      rw [if_pos hx, one_mul]
      simp only [credit, Bool.or_eq_true] at hp ⊢
      exact hp.imp_left Or.inr
    · have hl : b ≤ chargeFloor A 2 :=
        hd.trans_eq (due_eq hs (show 1 ≤ 2 by decide))
      simp [hx,hl]
  · rw [if_neg hd, List.all_eq_true] at h
    simp only [List.mem_range] at h
    have hg := general hf hs b h x
    dsimp only at hg
    by_cases hx : x ∈ A ∨ x+k ∈ A
    · rw [if_pos hx] at hg ⊢
      rw [one_mul]
      simp only [credit, Bool.or_eq_true] at hg ⊢
      exact hg.imp_left Or.inr
    · rw [if_neg hx] at hg ⊢
      simp only [credit, Bool.or_eq_true] at hg ⊢
      exact hg.imp_left Or.inr

theorem last_ok : Sound last finish := by
  intro s A b hs h
  unfold last at h
  rw [gap_eq hs.hv] at h
  exact h

theorem search_ok (n : ℕ) : Sound (search n) (advance^[n] finish) := by
  induction n with
  | zero => exact last_ok
  | succ n ih =>
    rw [search, Function.iterate_succ_apply']
    exact step_ok ih

theorem initial_ok (x : Z) : Rep (start x.val) {0, 47, x, x + 46} := by
  have e := (((rep_empty.add_ok 47 (by decide)).add_ok 0 (by decide)).add_ok
    ((x.val+46)%144) (Nat.mod_lt _ (by decide))).add_ok x.val (ZMod.val_lt _)
  rw [ZMod.natCast_zmod_val, plus_cast] at e
  have eq : ({0,47,x,x+46} : Finset Z) = {x,x+46,0,47} := by
    ext z
    simp only [mem_insert, mem_singleton]
    tauto
  rw [eq]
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

def state (x : ℕ) : S × ℕ := (start x, 263)
def check (n : ℕ) (p : S × ℕ) := search n p.1 p.2
def wide (p : S × ℕ) :=
  let k := count ((suffix p.1.h+bias) &&& tags)
  decide (0 < k ∧ ¬ p.2 ≤ due p.1 k 2)

def branch (p : S × ℕ) (x : ℕ) : S × ℕ :=
  let k := count ((suffix p.1.h+bias) &&& tags)
  let y := (x+k)%144
  (add (add p.1 y) x, if occ p.1 x || occ p.1 y then p.2-k else p.2-2*k)

def children (n : ℕ) (p : S × ℕ) :=
  move (search n) p.1 p.2 (count ((suffix p.1.h+bias) &&& tags))

theorem further (n : ℕ) (p : S × ℕ) (x : ℕ)
    (h : check n (branch p x) = true) : children n p x = true := by
  simp only [check, branch] at h
  simp only [children, move]
  split
  · rename_i hq
    rw [if_pos hq] at h
    exact (Bool.or_eq_true _ _).mpr (Or.inr h)
  · rename_i hq
    rw [if_neg hq] at h
    exact (Bool.or_eq_true _ _).mpr (Or.inr h)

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

theorem apart (x : Z) (h : ({0,47,x,x+46} : Finset Z).card = 4) :
    2 ≤ x.val ∧ x.val ≠ 47 := by
  have ex (i : ℕ) (hi : x.val = i) : x = (i:Z) := hi ▸ (ZMod.natCast_zmod_val x).symm
  have h0 : x.val ≠ 0 := by
    intro he
    rw [ex 0 he] at h
    exact (by decide : ({0,47,((0:ℕ):Z),((0:ℕ):Z)+46} : Finset Z).card ≠ 4) h
  have h1 : x.val ≠ 1 := by
    intro he
    rw [ex 1 he] at h
    exact (by decide : ({0,47,((1:ℕ):Z),((1:ℕ):Z)+46} : Finset Z).card ≠ 4) h
  have h47 : x.val ≠ 47 := by
    intro he
    rw [ex 47 he] at h
    exact (by decide : ({0,47,((47:ℕ):Z),((47:ℕ):Z)+46} : Finset Z).card ≠ 4) h
  omega

theorem upper (x : Z) (hx : x.val ≤ (1-x).val) : x.val ≤ 72 := by
  have hv := ZMod.val_lt x
  have he := ZMod.val_add (1-x) x
  rw [sub_add_cancel] at he
  change 1 = ((1-x).val + x.val) % 144 at he
  have hh := ZMod.val_lt (1-x)
  omega

theorem goal (h : All ok 2 17) : OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1_H3_R1.H1 := by
  intro x hx hc hr
  obtain ⟨hl,hn⟩ := apart x hc
  have he := h x.val (by omega) (by omega)
  simp only [ok, decide_eq_false hn, Bool.false_or] at he
  exact search_ok 7 _ (initial_ok x) he

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree1 : All (children 3 (branch (branch (branch (state 2) 0) 0) 8)) 0 144 :=
  (join (m := 43)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree2 : All (children 3 (branch (branch (branch (state 2) 0) 0) 43)) 0 144 :=
  (join (m := 43)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree3 : All (children 4 (branch (branch (state 2) 0) 0)) 0 144 :=
  (join (m := 9)
    (join (m := 8)
      (from_batch (by decide +kernel))
      (single _ 8 (further 4 (branch (branch (state 2) 0) 0) 8 (expand 3 (branch (branch (branch (state 2) 0) 0) 8) (by decide +kernel) checkTree1))))
    (join (m := 43)
      (from_batch (by decide +kernel))
      (join (m := 44)
        (single _ 43 (further 4 (branch (branch (state 2) 0) 0) 43 (expand 3 (branch (branch (branch (state 2) 0) 0) 43) (by decide +kernel) checkTree2)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree4 : All (children 5 (branch (state 2) 0)) 0 144 :=
  (join (m := 44)
    (join (m := 7)
      (join (m := 1)
        (single _ 0 (further 5 (branch (state 2) 0) 0 (expand 4 (branch (branch (state 2) 0) 0) (by decide +kernel) checkTree3)))
        (from_batch (by decide +kernel)))
      (join (m := 38)
        (from_batch (by decide +kernel))
        (join (m := 41)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 108)
      (join (m := 72)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 111)
        (from_batch (by decide +kernel))
        (join (m := 115)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree5 : All (children 5 (branch (state 2) 2)) 0 144 :=
  (join (m := 5)
    (from_batch (by decide +kernel))
    (join (m := 6)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree6 : All (children 3 (branch (branch (branch (state 2) 4) 0) 0)) 0 144 :=
  (join (m := 41)
    (join (m := 12)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 112)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree7 : All (children 4 (branch (branch (state 2) 4) 0)) 0 144 :=
  (join (m := 73)
    (join (m := 1)
      (single _ 0 (further 4 (branch (branch (state 2) 4) 0) 0 (expand 3 (branch (branch (branch (state 2) 4) 0) 0) (by decide +kernel) checkTree6)))
      (from_batch (by decide +kernel)))
    (join (m := 121)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree8 : All (children 3 (branch (branch (branch (state 2) 4) 6) 0)) 0 144 :=
  (join (m := 40)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree9 : All (children 3 (branch (branch (branch (state 2) 4) 6) 8)) 0 144 :=
  (join (m := 47)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree10 : All (children 3 (branch (branch (branch (state 2) 4) 6) 110)) 0 144 :=
  (join (m := 111)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree11 : All (children 4 (branch (branch (state 2) 4) 6)) 0 144 :=
  (join (m := 9)
    (join (m := 1)
      (single _ 0 (further 4 (branch (branch (state 2) 4) 6) 0 (expand 3 (branch (branch (branch (state 2) 4) 6) 0) (by decide +kernel) checkTree8)))
      (join (m := 8)
        (from_batch (by decide +kernel))
        (single _ 8 (further 4 (branch (branch (state 2) 4) 6) 8 (expand 3 (branch (branch (branch (state 2) 4) 6) 8) (by decide +kernel) checkTree9)))))
    (join (m := 110)
      (from_batch (by decide +kernel))
      (join (m := 111)
        (single _ 110 (further 4 (branch (branch (state 2) 4) 6) 110 (expand 3 (branch (branch (branch (state 2) 4) 6) 110) (by decide +kernel) checkTree10)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree12 : All (children 4 (branch (branch (state 2) 4) 106)) 0 144 :=
  (join (m := 107)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree13 : All (children 5 (branch (state 2) 4)) 0 144 :=
  (join (m := 68)
    (join (m := 7)
      (join (m := 1)
        (single _ 0 (further 5 (branch (state 2) 4) 0 (expand 4 (branch (branch (state 2) 4) 0) (by decide +kernel) checkTree7)))
        (join (m := 6)
          (from_batch (by decide +kernel))
          (single _ 6 (further 5 (branch (state 2) 4) 6 (expand 4 (branch (branch (state 2) 4) 6) (by decide +kernel) checkTree11)))))
      (join (m := 39)
        (join (m := 37)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 41)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 106)
      (join (m := 73)
        (from_batch (by decide +kernel))
        (join (m := 81)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 111)
        (join (m := 107)
          (single _ 106 (further 5 (branch (state 2) 4) 106 (expand 4 (branch (branch (state 2) 4) 106) (by decide +kernel) checkTree12)))
          (from_batch (by decide +kernel)))
        (join (m := 115)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree14 : All (children 6 (state 2)) 0 68 :=
  (join (m := 35)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 6 (state 2) 0 (expand 5 (branch (state 2) 0) (by decide +kernel) checkTree4)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (single _ 2 (further 6 (state 2) 2 (expand 5 (branch (state 2) 2) (by decide +kernel) checkTree5)))))
      (join (m := 5)
        (join (m := 4)
          (from_batch (by decide +kernel))
          (single _ 4 (further 6 (state 2) 4 (expand 5 (branch (state 2) 4) (by decide +kernel) checkTree13))))
        (join (m := 17)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 40)
      (join (m := 37)
        (from_batch (by decide +kernel))
        (join (m := 39)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 42)
        (join (m := 41)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 63)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree15 : All (children 6 (state 2)) 68 144 :=
  (join (m := 108)
    (join (m := 81)
      (join (m := 72)
        (from_batch (by decide +kernel))
        (join (m := 77)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 105)
        (join (m := 102)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 106)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 111)
      (join (m := 109)
        (from_batch (by decide +kernel))
        (join (m := 110)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 116)
        (join (m := 113)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 135)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree16 : All (children 6 (state 2)) 0 144 :=
  (join (m := 68)
    checkTree14
    checkTree15)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree17 : All (children 3 (branch (branch (branch (state 3) 0) 0) 8)) 0 144 :=
  (join (m := 43)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree18 : All (children 4 (branch (branch (state 3) 0) 0)) 0 144 :=
  (join (m := 9)
    (join (m := 1)
      (from_batch (by decide +kernel))
      (join (m := 8)
        (from_batch (by decide +kernel))
        (single _ 8 (further 4 (branch (branch (state 3) 0) 0) 8 (expand 3 (branch (branch (branch (state 3) 0) 0) 8) (by decide +kernel) checkTree17)))))
    (join (m := 43)
      (from_batch (by decide +kernel))
      (join (m := 44)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree19 : All (children 3 (branch (branch (branch (state 3) 0) 6) 9)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree20 : All (children 4 (branch (branch (state 3) 0) 6)) 0 144 :=
  (join (m := 10)
    (join (m := 6)
      (from_batch (by decide +kernel))
      (join (m := 9)
        (from_batch (by decide +kernel))
        (single _ 9 (further 4 (branch (branch (state 3) 0) 6) 9 (expand 3 (branch (branch (branch (state 3) 0) 6) 9) (by decide +kernel) checkTree19)))))
    (join (m := 46)
      (join (m := 45)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 120)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree21 : All (children 5 (branch (state 3) 0)) 0 144 :=
  (join (m := 40)
    (join (m := 4)
      (join (m := 1)
        (single _ 0 (further 5 (branch (state 3) 0) 0 (expand 4 (branch (branch (state 3) 0) 0) (by decide +kernel) checkTree18)))
        (from_batch (by decide +kernel)))
      (join (m := 6)
        (from_batch (by decide +kernel))
        (join (m := 7)
          (single _ 6 (further 5 (branch (state 3) 0) 6 (expand 4 (branch (branch (state 3) 0) 6) (by decide +kernel) checkTree20)))
          (from_batch (by decide +kernel)))))
    (join (m := 84)
      (join (m := 45)
        (from_batch (by decide +kernel))
        (join (m := 70)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 112)
        (from_batch (by decide +kernel))
        (join (m := 117)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree22 : All (children 5 (branch (state 3) 3)) 0 144 :=
  (join (m := 6)
    (from_batch (by decide +kernel))
    (join (m := 7)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree23 : All (children 4 (branch (branch (state 3) 4) 0)) 0 144 :=
  (join (m := 107)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree24 : All (children 3 (branch (branch (branch (state 3) 4) 7) 0)) 0 144 :=
  (join (m := 48)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree25 : All (children 4 (branch (branch (state 3) 4) 7)) 0 144 :=
  (join (m := 9)
    (join (m := 1)
      (single _ 0 (further 4 (branch (branch (state 3) 4) 7) 0 (expand 3 (branch (branch (branch (state 3) 4) 7) 0) (by decide +kernel) checkTree24)))
      (join (m := 8)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 110)
      (from_batch (by decide +kernel))
      (join (m := 111)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree26 : All (children 5 (branch (state 3) 4)) 0 144 :=
  (join (m := 70)
    (join (m := 7)
      (join (m := 1)
        (single _ 0 (further 5 (branch (state 3) 4) 0 (expand 4 (branch (branch (state 3) 4) 0) (by decide +kernel) checkTree23)))
        (join (m := 5)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 8)
        (single _ 7 (further 5 (branch (state 3) 4) 7 (expand 4 (branch (branch (state 3) 4) 7) (by decide +kernel) checkTree25)))
        (join (m := 39)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 110)
      (join (m := 75)
        (from_batch (by decide +kernel))
        (join (m := 106)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 113)
        (from_batch (by decide +kernel))
        (join (m := 127)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree27 : All (children 6 (state 3)) 0 109 :=
  (join (m := 42)
    (join (m := 4)
      (join (m := 1)
        (single _ 0 (further 6 (state 3) 0 (expand 5 (branch (state 3) 0) (by decide +kernel) checkTree21)))
        (join (m := 3)
          (from_batch (by decide +kernel))
          (single _ 3 (further 6 (state 3) 3 (expand 5 (branch (state 3) 3) (by decide +kernel) checkTree22)))))
      (join (m := 34)
        (join (m := 5)
          (single _ 4 (further 6 (state 3) 4 (expand 5 (branch (state 3) 4) (by decide +kernel) checkTree26)))
          (from_batch (by decide +kernel)))
        (join (m := 39)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 73)
      (join (m := 47)
        (from_batch (by decide +kernel))
        (join (m := 67)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 85)
        (join (m := 79)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 106)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree28 : All (children 6 (state 3)) 109 144 :=
  (join (m := 113)
    (from_batch (by decide +kernel))
    (join (m := 135)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree29 : All (children 6 (state 3)) 0 144 :=
  (join (m := 109)
    checkTree27
    checkTree28)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree30 : All (children 4 (branch (branch (state 4) 0) 0)) 0 144 :=
  (join (m := 8)
    (from_batch (by decide +kernel))
    (join (m := 116)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree31 : All (children 5 (branch (state 4) 0)) 0 144 :=
  (join (m := 4)
    (join (m := 1)
      (single _ 0 (further 5 (branch (state 4) 0) 0 (expand 4 (branch (branch (state 4) 0) 0) (by decide +kernel) checkTree30)))
      (from_batch (by decide +kernel)))
    (join (m := 45)
      (from_batch (by decide +kernel))
      (join (m := 85)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree32 : All (children 5 (branch (state 4) 2)) 0 144 :=
  (join (m := 6)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree33 : All (children 4 (branch (branch (state 4) 5) 0)) 0 144 :=
  (join (m := 9)
    (join (m := 6)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 44)
      (from_batch (by decide +kernel))
      (join (m := 116)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree34 : All (children 4 (branch (branch (state 4) 5) 6)) 0 144 :=
  (join (m := 40)
    (join (m := 4)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 110)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree35 : All (children 5 (branch (state 4) 5)) 0 144 :=
  (join (m := 6)
    (join (m := 1)
      (single _ 0 (further 5 (branch (state 4) 5) 0 (expand 4 (branch (branch (state 4) 5) 0) (by decide +kernel) checkTree33)))
      (from_batch (by decide +kernel)))
    (join (m := 7)
      (single _ 6 (further 5 (branch (state 4) 5) 6 (expand 4 (branch (branch (state 4) 5) 6) (by decide +kernel) checkTree34)))
      (join (m := 110)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree36 : All (children 6 (state 4)) 0 144 :=
  (join (m := 42)
    (join (m := 5)
      (join (m := 2)
        (join (m := 1)
          (single _ 0 (further 6 (state 4) 0 (expand 5 (branch (state 4) 0) (by decide +kernel) checkTree31)))
          (from_batch (by decide +kernel)))
        (join (m := 3)
          (single _ 2 (further 6 (state 4) 2 (expand 5 (branch (state 4) 2) (by decide +kernel) checkTree32)))
          (from_batch (by decide +kernel))))
      (join (m := 35)
        (join (m := 6)
          (single _ 5 (further 6 (state 4) 5 (expand 5 (branch (state 4) 5) (by decide +kernel) checkTree35)))
          (from_batch (by decide +kernel)))
        (join (m := 40)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 82)
      (join (m := 67)
        (join (m := 47)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 74)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 110)
        (join (m := 107)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 115)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree37 : All (children 5 (branch (state 5) 0)) 0 144 :=
  (join (m := 7)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree38 : All (children 4 (branch (branch (state 5) 6) 7)) 0 144 :=
  (join (m := 8)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree39 : All (children 5 (branch (state 5) 6)) 0 144 :=
  (join (m := 7)
    (join (m := 1)
      (from_batch (by decide +kernel))
      (join (m := 5)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 8)
      (single _ 7 (further 5 (branch (state 5) 6) 7 (expand 4 (branch (branch (state 5) 6) 7) (by decide +kernel) checkTree38)))
      (join (m := 106)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree40 : All (children 6 (state 5)) 0 144 :=
  (join (m := 43)
    (join (m := 6)
      (join (m := 1)
        (single _ 0 (further 6 (state 5) 0 (expand 5 (branch (state 5) 0) (by decide +kernel) checkTree37)))
        (join (m := 5)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 7)
        (single _ 6 (further 6 (state 5) 6 (expand 5 (branch (state 5) 6) (by decide +kernel) checkTree39)))
        (join (m := 37)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 84)
      (join (m := 67)
        (from_batch (by decide +kernel))
        (join (m := 77)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 112)
        (join (m := 106)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 136)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree41 : All (children 5 (branch (state 6) 0)) 0 144 :=
  (join (m := 37)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 85)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree42 : All (children 5 (branch (state 6) 7)) 0 144 :=
  (join (m := 6)
    (from_batch (by decide +kernel))
    (join (m := 68)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree43 : All (children 6 (state 6)) 0 144 :=
  (join (m := 42)
    (join (m := 7)
      (join (m := 1)
        (single _ 0 (further 6 (state 6) 0 (expand 5 (branch (state 6) 0) (by decide +kernel) checkTree41)))
        (join (m := 6)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 8)
        (single _ 7 (further 6 (state 6) 7 (expand 5 (branch (state 6) 7) (by decide +kernel) checkTree42)))
        (join (m := 37)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 82)
      (join (m := 47)
        (from_batch (by decide +kernel))
        (join (m := 70)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 112)
        (join (m := 105)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 137)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree44 : All (children 5 (branch (state 7) 0)) 0 144 :=
  (join (m := 75)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree45 : All (children 5 (branch (state 7) 8)) 0 144 :=
  (join (m := 10)
    (join (m := 9)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 110)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree46 : All (children 6 (state 7)) 0 144 :=
  (join (m := 47)
    (join (m := 8)
      (join (m := 1)
        (single _ 0 (further 6 (state 7) 0 (expand 5 (branch (state 7) 0) (by decide +kernel) checkTree44)))
        (join (m := 7)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 9)
        (single _ 8 (further 6 (state 7) 8 (expand 5 (branch (state 7) 8) (by decide +kernel) checkTree45)))
        (join (m := 37)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 88)
      (join (m := 70)
        (from_batch (by decide +kernel))
        (join (m := 78)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 114)
        (join (m := 110)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 141)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree47 : All (children 5 (branch (state 8) 0)) 0 144 :=
  (join (m := 10)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree48 : All (children 5 (branch (state 8) 9)) 0 144 :=
  (join (m := 10)
    (from_batch (by decide +kernel))
    (join (m := 109)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree49 : All (children 6 (state 8)) 0 144 :=
  (join (m := 47)
    (join (m := 9)
      (join (m := 1)
        (single _ 0 (further 6 (state 8) 0 (expand 5 (branch (state 8) 0) (by decide +kernel) checkTree47)))
        (join (m := 8)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 10)
        (single _ 9 (further 6 (state 8) 9 (expand 5 (branch (state 8) 9) (by decide +kernel) checkTree48)))
        (join (m := 38)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 109)
      (join (m := 72)
        (from_batch (by decide +kernel))
        (join (m := 84)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 116)
        (from_batch (by decide +kernel))
        (join (m := 143)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree50 : All (children 5 (branch (state 9) 0)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree51 : All (children 5 (branch (state 9) 10)) 0 144 :=
  (join (m := 11)
    (from_batch (by decide +kernel))
    (join (m := 99)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree52 : All (children 6 (state 9)) 0 144 :=
  (join (m := 39)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 6 (state 9) 0 (expand 5 (branch (state 9) 0) (by decide +kernel) checkTree50)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 10)
        (join (m := 9)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 11)
          (single _ 10 (further 6 (state 9) 10 (expand 5 (branch (state 9) 10) (by decide +kernel) checkTree51)))
          (from_batch (by decide +kernel)))))
    (join (m := 83)
      (join (m := 47)
        (from_batch (by decide +kernel))
        (join (m := 72)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 113)
        (join (m := 108)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 141)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree53 : All (children 5 (branch (state 10) 0)) 0 144 :=
  (join (m := 43)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree54 : All (children 5 (branch (state 10) 11)) 0 144 :=
  (join (m := 12)
    (from_batch (by decide +kernel))
    (join (m := 47)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree55 : All (children 6 (state 10)) 0 144 :=
  (join (m := 12)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 6 (state 10) 0 (expand 5 (branch (state 10) 0) (by decide +kernel) checkTree53)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 10)
        (from_batch (by decide +kernel))
        (join (m := 11)
          (from_batch (by decide +kernel))
          (single _ 11 (further 6 (state 10) 11 (expand 5 (branch (state 10) 11) (by decide +kernel) checkTree54))))))
    (join (m := 79)
      (join (m := 42)
        (from_batch (by decide +kernel))
        (join (m := 56)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 113)
        (join (m := 99)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 140)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree56 : All (children 5 (branch (state 11) 0)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree57 : All (children 5 (branch (state 11) 11)) 0 144 :=
  (join (m := 13)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree58 : All (children 5 (branch (state 11) 12)) 0 144 :=
  (join (m := 12)
    (from_batch (by decide +kernel))
    (join (m := 73)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree59 : All (children 6 (state 11)) 0 144 :=
  (join (m := 13)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 6 (state 11) 0 (expand 5 (branch (state 11) 0) (by decide +kernel) checkTree56)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 11)
        (from_batch (by decide +kernel))
        (join (m := 12)
          (single _ 11 (further 6 (state 11) 11 (expand 5 (branch (state 11) 11) (by decide +kernel) checkTree57)))
          (single _ 12 (further 6 (state 11) 12 (expand 5 (branch (state 11) 12) (by decide +kernel) checkTree58))))))
    (join (m := 80)
      (join (m := 47)
        (from_batch (by decide +kernel))
        (join (m := 70)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 112)
        (join (m := 91)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 141)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree60 : All (children 5 (branch (state 12) 0)) 0 144 :=
  (join (m := 43)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree61 : All (children 5 (branch (state 12) 12)) 0 144 :=
  (join (m := 14)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree62 : All (children 5 (branch (state 12) 13)) 0 144 :=
  (join (m := 13)
    (from_batch (by decide +kernel))
    (join (m := 97)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree63 : All (children 6 (state 12)) 0 144 :=
  (join (m := 14)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 6 (state 12) 0 (expand 5 (branch (state 12) 0) (by decide +kernel) checkTree60)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 12)
        (join (m := 10)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 13)
          (single _ 12 (further 6 (state 12) 12 (expand 5 (branch (state 12) 12) (by decide +kernel) checkTree61)))
          (single _ 13 (further 6 (state 12) 13 (expand 5 (branch (state 12) 13) (by decide +kernel) checkTree62))))))
    (join (m := 83)
      (join (m := 47)
        (from_batch (by decide +kernel))
        (join (m := 58)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 111)
        (join (m := 99)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 114)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree64 : All (children 5 (branch (state 13) 0)) 0 144 :=
  (join (m := 54)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree65 : All (children 5 (branch (state 13) 2)) 0 144 :=
  (join (m := 60)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree66 : All (children 5 (branch (state 13) 13)) 0 144 :=
  (join (m := 15)
    (from_batch (by decide +kernel))
    (join (m := 113)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree67 : All (children 5 (branch (state 13) 14)) 0 144 :=
  (join (m := 15)
    (from_batch (by decide +kernel))
    (join (m := 114)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree68 : All (children 6 (state 13)) 0 144 :=
  (join (m := 14)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 6 (state 13) 0 (expand 5 (branch (state 13) 0) (by decide +kernel) checkTree64)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (single _ 2 (further 6 (state 13) 2 (expand 5 (branch (state 13) 2) (by decide +kernel) checkTree65)))))
      (join (m := 10)
        (from_batch (by decide +kernel))
        (join (m := 13)
          (from_batch (by decide +kernel))
          (single _ 13 (further 6 (state 13) 13 (expand 5 (branch (state 13) 13) (by decide +kernel) checkTree66))))))
    (join (m := 59)
      (join (m := 15)
        (single _ 14 (further 6 (state 13) 14 (expand 5 (branch (state 13) 14) (by decide +kernel) checkTree67)))
        (join (m := 47)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 102)
        (join (m := 83)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 114)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree69 : All (children 5 (branch (state 14) 0)) 0 144 :=
  (join (m := 60)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree70 : All (children 5 (branch (state 14) 14)) 0 144 :=
  (join (m := 47)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree71 : All (children 5 (branch (state 14) 15)) 0 144 :=
  (join (m := 16)
    (from_batch (by decide +kernel))
    (join (m := 115)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree72 : All (children 6 (state 14)) 0 144 :=
  (join (m := 16)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 6 (state 14) 0 (expand 5 (branch (state 14) 0) (by decide +kernel) checkTree69)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 14)
        (from_batch (by decide +kernel))
        (join (m := 15)
          (single _ 14 (further 6 (state 14) 14 (expand 5 (branch (state 14) 14) (by decide +kernel) checkTree70)))
          (single _ 15 (further 6 (state 14) 15 (expand 5 (branch (state 14) 15) (by decide +kernel) checkTree71))))))
    (join (m := 70)
      (join (m := 47)
        (from_batch (by decide +kernel))
        (join (m := 56)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 113)
        (join (m := 99)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 115)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree73 : All (children 5 (branch (state 15) 0)) 0 144 :=
  (join (m := 61)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree74 : All (children 5 (branch (state 15) 15)) 0 144 :=
  (join (m := 47)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree75 : All (children 5 (branch (state 15) 16)) 0 144 :=
  (join (m := 47)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree76 : All (children 6 (state 15)) 0 144 :=
  (join (m := 47)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 6 (state 15) 0 (expand 5 (branch (state 15) 0) (by decide +kernel) checkTree73)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 16)
        (join (m := 15)
          (from_batch (by decide +kernel))
          (single _ 15 (further 6 (state 15) 15 (expand 5 (branch (state 15) 15) (by decide +kernel) checkTree74))))
        (join (m := 17)
          (single _ 16 (further 6 (state 15) 16 (expand 5 (branch (state 15) 16) (by decide +kernel) checkTree75)))
          (from_batch (by decide +kernel)))))
    (join (m := 83)
      (join (m := 55)
        (from_batch (by decide +kernel))
        (join (m := 61)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 114)
        (join (m := 102)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 116)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree77 : All (children 5 (branch (state 16) 16)) 0 144 :=
  (join (m := 61)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree78 : All (children 5 (branch (state 16) 17)) 0 144 :=
  (join (m := 88)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree79 : All (children 6 (state 16)) 0 144 :=
  (join (m := 18)
    (join (m := 3)
      (join (m := 1)
        (from_batch (by decide +kernel))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 16)
        (from_batch (by decide +kernel))
        (join (m := 17)
          (single _ 16 (further 6 (state 16) 16 (expand 5 (branch (state 16) 16) (by decide +kernel) checkTree77)))
          (single _ 17 (further 6 (state 16) 17 (expand 5 (branch (state 16) 17) (by decide +kernel) checkTree78))))))
    (join (m := 62)
      (join (m := 47)
        (from_batch (by decide +kernel))
        (join (m := 48)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 115)
        (join (m := 99)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 141)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree80 : All ok 2 17 :=
  (join (m := 9)
    (join (m := 5)
      (join (m := 3)
        (single _ 2 (fresh 2 (expand 6 (state 2) (by decide +kernel) checkTree16)))
        (join (m := 4)
          (single _ 3 (fresh 3 (expand 6 (state 3) (by decide +kernel) checkTree29)))
          (single _ 4 (fresh 4 (expand 6 (state 4) (by decide +kernel) checkTree36)))))
      (join (m := 7)
        (join (m := 6)
          (single _ 5 (fresh 5 (expand 6 (state 5) (by decide +kernel) checkTree40)))
          (single _ 6 (fresh 6 (expand 6 (state 6) (by decide +kernel) checkTree43))))
        (join (m := 8)
          (single _ 7 (fresh 7 (expand 6 (state 7) (by decide +kernel) checkTree46)))
          (single _ 8 (fresh 8 (expand 6 (state 8) (by decide +kernel) checkTree49))))))
    (join (m := 13)
      (join (m := 11)
        (join (m := 10)
          (single _ 9 (fresh 9 (expand 6 (state 9) (by decide +kernel) checkTree52)))
          (single _ 10 (fresh 10 (expand 6 (state 10) (by decide +kernel) checkTree55))))
        (join (m := 12)
          (single _ 11 (fresh 11 (expand 6 (state 11) (by decide +kernel) checkTree59)))
          (single _ 12 (fresh 12 (expand 6 (state 12) (by decide +kernel) checkTree63)))))
      (join (m := 15)
        (join (m := 14)
          (single _ 13 (fresh 13 (expand 6 (state 13) (by decide +kernel) checkTree68)))
          (single _ 14 (fresh 14 (expand 6 (state 14) (by decide +kernel) checkTree72))))
        (join (m := 16)
          (single _ 15 (fresh 15 (expand 6 (state 15) (by decide +kernel) checkTree76)))
          (single _ 16 (fresh 16 (expand 6 (state 16) (by decide +kernel) checkTree79)))))))

theorem all_ok : All ok 2 17 := checkTree80

end StickCert

theorem OMA.solution : OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1_H3_R1.H1 :=
  StickCert.goal StickCert.all_ok

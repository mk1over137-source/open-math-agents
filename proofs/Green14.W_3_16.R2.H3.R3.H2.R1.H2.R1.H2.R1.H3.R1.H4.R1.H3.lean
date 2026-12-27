import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.lean
-- Credit: @wholien, @jmillertasirio, @bigdegenenergy, Michael Siebert

/-
Branching certificate for `Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H3.R1.H4.R1.H3`: first agreement at index two (`c 110 = true`, `c 127 = false`, `c 112 = false`, `c 125 = false`, `c 126 = !(c 111)`), extending one of 4 partial colouring(s).

The 238-cell lane-parallel compacting checker (`step`, `advance`, `pool`, `compact`, `trail`, `rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_16` certificate in the Source link above (based on Michael Siebert's lane-parallel propagation and @wholien's compacting 7-level trail).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (_M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r d2))
                   (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d2)) d))
          (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := rawR_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := rawR_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
-- For one difference, find cells in windows with two or three free
-- positions and the remainder blue. Count by doubling the window.
private def fields (u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u2 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u2 d2))
  let u8 := Nat.lor (Nat.land u4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u4 d4))
  let t2 := Nat.land u (Nat.shiftRight u d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 (Nat.shiftRight u2 d2))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 (Nat.shiftRight u4 d4))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 (Nat.shiftRight u8 d8))
  let v4 := Nat.lor (Nat.land t2 (Nat.shiftRight u2 d2)) (Nat.land u2 (Nat.shiftRight t2 d2))
  let v8 := Nat.lor
    (Nat.lor (Nat.land t4 (Nat.shiftRight u4 d4)) (Nat.land u4 (Nat.shiftRight t4 d4)))
    (Nat.lor (Nat.land v4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight v4 d4)))
  let v16 := Nat.lor
    (Nat.lor (Nat.land t8 (Nat.shiftRight u8 d8)) (Nat.land u8 (Nat.shiftRight t8 d8)))
    (Nat.lor (Nat.land v8 (Nat.shiftRight b8 d8)) (Nat.land b8 (Nat.shiftRight v8 d8)))
  let spread := fun x =>
    let p := Nat.lor x (Nat.shiftLeft x d)
    let q := Nat.lor p (Nat.shiftLeft p d2)
    let r := Nat.lor q (Nat.shiftLeft q d4)
    Nat.land u (Nat.lor r (Nat.shiftLeft r d8))
  (spread t16, spread v16)

private def gatherFields (u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := fields u b (Nat.add n 1)
    gatherFields u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 238) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 122) 58))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 74) 82))
  prefer ones M centre (prefer ones M middle best)

def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hx : x < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)

def splitCell (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 255
def nextCode (a : Nat) : Nat := Nat.shiftRight a 9

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat

private def compact : Nat → Nat → (Nat × Nat) → Lanes
  | 0, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false => ⟨1, s.1, s.2⟩
  | g + 1, a, s =>
    match Nat.beq a 0 with
    | true => ⟨0, 0, 0⟩
    | false =>
      let off := Nat.shiftLeft 480 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 480 l.count) l.red r.red,
        joinBits (Nat.mul 480 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (480 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 480 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 480 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (480*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (480*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (480*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 480*j' + x + off = 480*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (480*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (480*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)

private def width (n : Nat) : Nat :=
  match Nat.ble n 1 with
  | true => 0
  | false => Nat.succ (Nat.log2 (Nat.sub n 1))

private lemma width_ge (n : Nat) : n ≤ 2 ^ width n := by
  by_cases hn : n ≤ 1
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n-1) (by omega)).mp (Nat.lt_succ_self (n-1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n-1).log2+1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 480 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (480*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 480))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (480 * j)) : Bit (unresolved a s) (480 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (480 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (480 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (480 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_480 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 480 g')))
        (splitLanes g' (tiles g' (low 238)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 0 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (480 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (480 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 0 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast g h c s = true := by decide +kernel) : ClosedState 0 238 s :=
  rejectFast_sound hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part1L : ClosedState 0 238 (0x408c000000000000000000000000000, 0xe3210000000000000000000000000000) :=
  (br 145
(br 97
(k 8 19 0x109474c14c50f25aa2a3694a96f92f42375384a267f10f47539769769d99e284af94c844e91b52d219499e5da3f174fc9ca42a3a5257a7f2b2cc5084ca74bb29481286222565d929a1a8642454e52db2149472a4311588b1275728d1292753346c5fa36af1454eacc3faf5324551f27582515f25d97215a5d96695c54cd588f9518c14e4b990c642fc83286525d87c98258a2d2d213531469dcfcb55163e9e8834a4bf8aa1e25250c552d43e564a64243cb94851f898932944a982b12e429688a268f9246d458e63d90987a7566b713d4cced90a92226c14867220e59a56b124295a856394a628ca7e28a96a7290cec9ea97292ddf335)
(br 101
(k 8 22 0x9cc44bf2f4892ecf92b490ac40995352b58adb3d4e4bb4cc9d8794d2aa3ea43294753d838b6ca61215b2947626a905e89d4dd4560c56821338b99a72d253f29b531152fe928e976a6aaa66d851b4de2244662584bb4dd4590a722f4ad4dd2122e9fa42ed11b5ec54bb8484f97a59ac23fac51344451a7e5dc2521949474cd3f4755327212908f944d15a29474c66e132bd304147a4c557a6693390ac4a93e4599829995317478bc9594251159cfc5997e44976e545ca94ad3a515495353f4863644c95c565319252ada7aa39291fd478da7296a3a4f4ed1ca90ca6260f95651e8dcf4bb4accf2761e2742ceea608b3a595389a5e90bb45497a52cfe5da432984d0c9ea8289a423b5139c91b33d454ae621528da669c99a90c1d3194a323b53d4a5f335)
(br 93
(k 8 17 0xa2a3e90afc7c8465415fbe6b612648be47ba0c5ca52549f2b3a19193e5314b5338f94b4a52d3e6569bc5c4a64e548a34863235487146bd3e4e5122a5946b3a18a92347f2dd4e2a4a34a55b1ee51ab694a927750e6e1f259a32912e4c114a7693aa94a57e106f71827cd654b1176a9727cdd63f094746094698859d3c59d0d2b46e42152b329d1f8494546d1f7cc3c58a42b092d4e5214a4f99a9212524e9aa58d54949f458a531f2855243c909aa9491b5bd0f31e3c1fc8321eee3955e9ddec849ca9aa82aba429dc5c9dcac7ca76508f9284d69fa1c1c6a942172a7ac379555314a498ab694acd379384ed751b395394a632304a52d4f95bc442cc94afe4e5389ba8a8d93a58a3ec15b8c11668fac51b4a63315)
(br 141
(k 0 0 0x0)
(br 81
(br 138
(k 6 11 0x44cb3458f69dab69697f270994e5094a5a2908d1589425eadc5e89caf5324499a122bd2dccd58a4319)
(k 8 18 0x4fc6696733515211aa4c83acdd435e96e2f49d5989fa429120cad5f84cafcd528298922bd1cad18f850e3e939439bbe4a5a875316e549325eb94a1cfd219488c952bd15a90afdda16690c6459a429bc9c7f67c251d02dcbd8fa6ed14f44ea969bb3e721633509d2d4a94ee724fb446895758b96520cfaeaf44dd3b58dee4e9268f99ed114a5e99ee5849353353b4a45ea6a67a7694b96322aaac8754e489a9939aba86475579dbdcab8f6a1a9ea5a77291aaed33e43130bd7c8d19c91f4ce622f4ed8493b54d4b524a73b64226a93b44a4912a99064594f214259f0f21268a425889dbe52927a5ca66a5a9f219a896a1257a1e6b13f3b52d21a1856922a72244d5295ebb4932c553071214a57e4f9665889fca487d6d6e678b32fe4e3563311))
(br 89
(k 8 18 0x129588f6bf2127ba4258a52d12e453962bd35417b1528e35ca4b9a26f733d1645533b58f74cd47a5896a8a9ea6294a22cf252b1262f7456b622b732735b9dc9c9385b236b631884a2e8ea1e93a58ed51d2956d1f33e7643d4b47657432420b7b3d7260ce5292c4589db2189895a5aac9a260ce5311db21879f33502457e991e5114d53a948813b5291d4a75ea426a84750247bdca74ad1f4ec8b257152826aa6a88a758247d63444e53dd594ec7ba5276c4d215c9f22449d2e451cf94893b4535445a56c125660a666ac8563190f94250a39a524590922dee17e9927cbd2548d2b4a14ed298a8c128526354398ea4cb05622128aa3288a6ac11829ac3cf92e53ab709d8fa5290a66242c14a519255da1324ac3c914a51953899305ee13398a430f44d2946491589f2116ed274b14cd7ea9)
(k 5 10 0x2c4b524245582489aa2a5a25aabc9aa324ca86bf11d2d5a28794b90adc5aa22cf)))))))
(br 141
(br 137
(k 8 21 0x232b726cb124526a928650894a229aadcbf2967217283455365a9224a5158e96287b447b9da334b123a4765258adcbf49c848a850d6245ca50946526e50d1284f75b8863fcac4ac83476528a92223f0527b350b58fc4521474415659ca2290ccd1913aa5a3a4e52f26d4b4cd67475525a97f2945526c72f41db09569293b4995a8409364cbdc9d21294a4248a4d52485093b4ad529194856224eb522cb188b2c4e6228c96794a2a8e8c146511455ca2fa45a2329589da4a4b14657a1425e99729305114745097a57ce66a4d5114a4ed476422bf294e52d15f4f652aec8490a2a5cc6656c3)
(br 97
(br 138
(k 5 10 0x26426cb7889da5ea844d96ea88e52de52544b798ac51d0b14756e83b044ad6266a5319)
(br 88
(k 7 16 0x17687aa643d9a4cd452ec730764dc3d3a11f878ef2d4dd315b5294956af910726d76a399647d4941ccb26e1f2119a9089996af9304a391a94a93218389b32d3d4852f878b5486232b2669e91a9aa229091194c5c23c7f1dcbf32cbb3c9316096abd11f2fc8926a98a3c98a6e225ea7a11f434acb726e1ee5)
(k 8 16 0x17676a3ea5262b0ab4cd0ed4dad438a6e26c8fa8a746682d54a4ebe4bda88bd335290b75297a6692af990a2416eb51069aa74cd7cc441daad25c5bad43ca2ea520e419369d7c97a8124276a565e8ed4145daf6864e52b274cd9a8951b42557676c24cd2149d468770da408f695ab6835b845ca445bb422cf24854382aed36a126a4149d39672a4a62889434461228495425492049d5b91f2ec9d8cb042aca54463e7687cbb5365088d0f22ea4288a6c7ca85764251145d07142f94eae423245a0e939488f41d053e53a2dd1950e3e5ea644c96a3e5334986d4f48b4cc7ca66812553abf)))
(br 77
(br 161
(k 7 17 0x132509525a95a4851731c63a7e8ba0d1d19649ab468a42e5c182fe124ca3ad12045497f05486da2a4d532a5729244a3a8a9595a4896a729214a60e45d2b56cb787ac44c521225f2294439aa82a4d5231cd55c898a1ea9395622552250aec544814c50e2d52a9e8d59096282942ed0bf549424c9a215276903290e558953311ca5cc862ef7)
(br 65
(k 6 13 0x4bc5bc14489164c9528aafca88e2409228ab34f71227b913213443b5524c929294a93dda27d1292b62a769767bcc42dcb9336528aa42769ee5da0ea1)
(k 8 16 0xbb2c53d454ed2b643a56471da2c5767d111589222c4ad8a9da2c5773117676a8476a2a53c1c2c57e6391276a3c5ba2eb78b52e4b722287b347d539172e5ee1976716768cde8e839aa46509354b75d98e354bb0471f54e2a68e2a576cb2225c9528ba1f2b14e5d98f3123c539726ac1ea6631725a929414911624e9ee53b3556578a74ad1d43d6e6aa0e21e3fac42c54eb78fe7b8ce8baad962c71722d3f5f8b12e4d5294b72857610c7f252a75452b1424a9cb153b48a9a29143c529725896e50aeea6730f7489025888524481548b12dcd12fcd54c9094450f4548aa533f1965dc5c8ab1c5697648a6aa8863d7d518ad4e622949924448ad4b11db0f2ecfa21c7743c2bcb168a9d37354409622454d2151d2d5ca3e62ebf16a5fb1cd62acb52bc4cafcb143cad478c72ed424847d2fcd52860e93)))
(br 101
(br 147
(k 6 10 0xbb1ee5d91e8322a7b8a52c576a3ab695d8c7b888aeced2c547ad9113dd312a5514e65647d4c9d9ee45e0aa3a3b43)
(br 84
(k 7 16 0x2cf3322f5312f49d2c99aa747047a4cab54ca50bbb3a329797e0a27445ac61e2fc8b29c8325c6f204a524e0e84d8c58976539ee4a53311f3d4fd434247b94f31464bf7706350e8e3e4914994b8b0a7668a7829ee588529293e5264e97658c1453c3d09b1863294831f27b96229c8f50e0a93c592c53976559ee2eea652a661ee8f2fc972ee873b)
(k 8 17 0xc754d074ac58a429592c76a56a49ee731ee87082b1e7298a4294a12244792d4cd7c84eaaca76887f4c4a3a1e9da63214fca3a9aa9926d12632b5886896294c550f4257a1e4f7274813453d224b14c50952d442aca74e94a1227290aa52b5f213aab29cbd688889f2ab2f4ed2b5321e4cd12b1f517486224ca449d455628d162609a24e9311da99be47b9764e963298b8b12ed3b87856bb49d13abb296134305894a46da6426893a5a4ab88911414f71a252cec87a48c1346722c6524cc874a4bb1474cd4348ac4ed7ccd4498ab2349909156be5210914b5f290ac6f24ac94cfd3b4ce6224d334a53b51cc7479053dd212425ea569fac68719)))
(br 73
(k 7 14 0x305332d44a95b7350c439ac729822d5a28f1f28fa0c608b723483245a25aa9c45ca960a127ca525ac1c6895245b5458c732bd09688814a51950d097292a10f1f2bd297c929265093e62e17cb195f5b14c9945afc2c71f41a6e5f96ac71aa7c9214d5172c6a9a671f3b82a4a190a12c13e60e2b68718e729f34341cf7418275457ca329096a9122294aa22d5f290a32b11098bb057ebb)
(br 69
(k 7 16 0x2a5571f21ca72bc539ee5d9523fafc8f15f0717647ce519b634ac8fac6bb53857d4e0e47d272bc6099b63478d663095add4e122a73dd7e2a71f3b48929e0e29cbf14e5fd8c4acee538c15fd4c2c6a727582589f2b75d9cc1528ca42bd444b72963e839ee5f827a96d4d8e415f24453d9ac7c2f5358fd1d212bd1719a90cacf70af1ccbfa9c1d5683)
(br 65
(k 8 17 0x856388ca5298af5214acf944488a42c73fc7c7ca8649cf950e563060e222c71524cafc88932c18fa74609054f53184a228b9f251d1d4451790a563e60e5cbb466a324a4994757e838bd264ed8fc541748fa8ecd2fec6484cdbb8bd43a9c31a2a8b972f72327c8bd4fc495455ea93092929ac652928683a3ef945d11222c78294d1495e98e72c251d45d314d484a5a72a63294467a26aa2aa694a8f1f41cc595f4390848ab4e529c469aa55a743ca5448a94c10911f5214690e52aa57e2a4a12e5eebb)
(br 61
(k 6 11 0x8f12a669eea70f72e45d3b95e4d4f93dd4e83aec5cac66391f41ca72fc532f8a72fc5345d079d92b243072fd5e0ab286231f29d0711abf5dccc2ce8f98c534ac509727caed4e838bb0eca75f91e73)
(br 57
(k 7 15 0x26a82b4466be4952864aace45cb74dc9b9ee8bccc8ba665bd9c99d7d43959ac488d5252cd4f4c1486569ca3a7292b07182274952f66a5cd5347d2b5b8e520632a723e4a88aa4ea1a3e91274852549e4551d3de2ebf0c11f48972888d248d465091e489162c14a94222295234772a6a1c7d297c85290e5b9dc46512a75eaec8f)
(k 8 22 0x4ac2597a1224a84f46afc8fa6e774acbd41ca623e959dd07319fc3e4a6af0a52a6959fca61fcc6a714e1f25c952589125ac1ca536690afe86871152571f2f858cbb2b6e695a66a18304bb204c7778397cfe2770720e7b94d0e47c8fd8c8f91f4f4e5a989eabf3b2be67731534ce3e54e0e532526096a28f65224b51756258c5f163273f88290ebd4c5172c5212d4f9255db434788721417d4754cff33162438ce63976535f89a9f2a9a0e2f4c11f49d334b52dcbbb998c3f8b72b56c4794c8753aac258be9597e5395e4d5192fd1726eada3e18e0e8b98f7717e98aa28fa2e22f355460f3b20e5fa2eaf5584a98c2f4c74893a4aa1caf07ca5c85304cd2745f2d4bb2dc3713a769765b96b3b49caf318489825790a668f92ee3e630852351e669765f94c9e424ed8b884a6b1f638f995aae866b))))))))))
(br 137
(br 149
(br 101
(k 6 13 0x2a6a2d44a98e64bd7c9bad288a73351625a95b2931c4a53e4baa454a6c4a6be4a66a93901475214a5527d24288d55191358c858c668a548f733c9f2a6a62644e93237962a92d6524558eb3)
(br 97
(k 7 17 0x28aa8a9676a9a96a3aa0a6b011594098f214444d602909828ace433d15a2a6e63c6416ab18aa224d4bd9c8a12c6432905ace452ea3214b59e0b55997a72ce5219489d589dab92522af29a891d4a54545c59f17418c8b943d6753d299a8b929a4caaf29afa6f33)
(k 8 18 0xfe4892ecf2527b9da72ae49d073274d6af2d4a51724eab41d5a2adadc9ca2290b54a9172949528ab1caf9324f95e5696a09167a7c813b49d395725b89122d216a856b3d01485294558e54a841cc812a49d689aa252a9abca56798e7d13945652474a9908c72d623550b5949722651111a4c953294e879484a958a2a46499162769529c9334516f530a97b9dab9608938b74d54d3067290c042349b4655390a22ed0c155e3246a429c953332423cca5aa22a72c64b91ca9096b293557a1114e52145d229690ab920290a73532424852d42b544c9a2234b9265199c9274f53988a74a8a6a8cabe99a43292d59e14a489028c9528bc049ca4240ca446ccc8c91a5286d47536cf4558eb3)))
(br 77
(br 138
(k 6 11 0x4650724284a728cd049dd652f1a2c70a1555714658e27d39689372bd3924dca15ea115eb190ca4ed1a31d)
(br 99
(k 7 17 0x44472a5e88a72a594144454a94b793a5a2a66a9082dc814265e93a42a11f5064863b0112784a72928f2969126886d5c9012349d224b924e324666a49d4b88a42222b928c7d41896ae4ad8eb3c80a22565112deae2dc93a089390aa15055741a422b449a76a8aa63b29)
(br 144
(k 8 24 0x4dc294d52fcd15a458c65592a4b9a1cd49ad54ae9cab0aaa202aacd6873d544344a92e6871d4e476c442f665a7d554766e9cd045b539aaaa2458a92e454996afaa2652ce865ed39a0ca42c55f6a95f9aa724e682888a2a835f94c9c8b966a18eda2a829ba724a5961da80cdd17b5d5cb88e543e7a808b92c449deccb9490f76887a7248ae4cb0795149545d295554183ac4a0a5276abd9f5315e9ea82506a28e93535539809da23a9c9ec46a228ea029c99457d5d4194d2c94a826a9da4a4ed122a0b3c5fbdebeba8a92e4f733e3b3b)
(k 8 21 0x2025aa64a1444b92c4a92441966197e80cdd5b848a9334b52e5719e9624dcb349ccd56d3d2e4b52c682283278892726eb1d16320b384b3cc332cbf102a2a22cd2c4a92d652505452b519145a1aaea5ca53b7ba4a8e894ab2b9464b15065b1722e40a5a5caa292a728c8b92a45ca044caae57ac6528e9094e51d49622e513e528969e5390875faa6022c4b95150f5047bce6322e4a2a0eb1948b49e5292e472ce623350b9224b728449abc994d4a53a84c92640ca535445ca2bc7922c852a4264a9589967f2d53e444849524ca73292129ccbca0a52a6cb5352baaba72a0a6b378087d285062345797254b54814149948935414b18784b91a5a99f3943e3ad1))))
(br 101
(br 84
(k 7 12 0x2328ba4220a8bb1e0293099809fc891594dd194260a5284694b014f66a9d15a529024c9378ebdc2cdee4e9125693e2345f4cd513348b4988124c9f4cca448509464264ad4250290ca5ee4faf49493260a321f53322e42205210ca4693a45cd4a580880cd4d127721878b8c8522b1)
(k 8 19 0x3951d484bd4a4b10a524cb1b3b445065e7ba5a92a728e8e54e66633d013b64204fa055a5a967010ad7293e5997e99484bd0d29ca0a3a9324f97a4bb46524044fa67214a563430b54c899a6f2949502a892260a3a888879223c8d288a72b527c87ac5a2425294e57a2555328cb11625ea7e422b49f2f58e7f22e9089d10151afcbd6892158939484b188a3484a020b52c4a58b98f012d652b468245dda4ce22506421caa5485119c8a9aa272a4281444ed94c9cacaaa14587aaa99ac642565411a51d688a5274c115a52d66020e599a429e9e6222f47b97ac19c8cd2f4485453297ab194cd44fa1e9c851532a8ca51d273117290150491304a2a3a94a5a60accbf182bd2669ba5ab18b92963891254cd2f42766680b042669f45cb322e5ab19a8c1234cd09f9d9379aa8299ac64319))
(br 157
(br 97
(k 7 14 0x80a524a48b8ec8460a02e50b172972639012c539474b990a3517052983011831d4e64272909284c1639664862f430b9305ca8b962909db19090d660248652183338ca7335116476429a890ca5154758eb7)
(br 69
(k 6 11 0x2c5528caf44656284a72cd06b689326697ab731c4e8ea8c932bf162769214a51d3b6a22c66a8c98230529294d12b499242b15b89d2c552b3)
(k 8 20 0x4753968ae4cd2d4952b4bd3b490a1226505121a1ac5a24e468a724a923515e99a712fc2950533cbd38b1c6893a7694a66a025897e8d0f25c95a2c4d1286522e4ad9ca03351328092158c64ac8994a4b976a724a484a1ebaa3a3b6429cd0c80a2a769625c8e53b65290a668ed4435d7d1a4752d484e531e321e494a7351172e52525ca4a8c86accca59ca744a90252cb480a728cb066ab317a96a3a2f44b7b96a4f82464294af4e558a024483bac4b9245a2668ed5f98e17e6092e48bb425a74b159aa44e98e8789d4a5538f89dc1939ad89d2c4ed4049c8bd43e12ba93b1f2728ca029ad6c80a728e93ef751adc3593a5c8ed2e57a5a99a678f73b4e51d55b5f9191525b9425a982305ab011352a5a26096e9d4548ba32ae8a19ab3d667b)))
(br 69
(k 8 18 0x88c95392233715552e83214b51d11f72a965ea12509a3292cc4dd5152e5288a7a87a2a4a6428e8ed4454b4864a4a5519ca3460a1e29f294953947c51a5a4fcdd4b4750f689054451d455296397a273414051d4a54b90adc394bd94a3a19a6aa72a5ca6428baa4445291ada22f58e27329908a9a42b1d0482a7a92a5aa6a82b1c5c52d1f5ba4329272a6c4567271aa344c1334d52f552acad25a545554a9a6f5911d5eaa476d2e42a0a2229b0114d275712f58ea2c7e72284ad17ea92f45eac45793b4b94cd49c98e8ea5a94911729371ef278ba4253d2956e6b19)
(br 165
(br 97
(k 7 12 0x475391caae94143e42a9967512424a5ca474a13372963894a83332528ea832126f098bd0c4a52d4951d8ba1e4050f90929475caa9d7c2e642888a9d66022c4bd948b9394c12f673351114d5294858eb7)
(k 8 20 0x444d5254b5404d13b4bf2b676a72bd31c31c7947b3c2c59a5a8ad5044f678cf0e52b47d94ac57a6898e5f92c4a5ca33e2e68884a529c9a2bf33c961aaa354894aa46096a45d214a5524b63a4c638c72b526b71012bc916888d728e54e5092dced5e8b92f58e05bc5e6368abcad2d472b048d2dc5bb1d268b9ac5a9525b8b72bccf0d6548eebd0fa76afd467b252a0941beb1e264b92c4bd506b2768394a533d5180a5a68a43595a5112e4a29423d9726a97a52ce45e943299a8ed2c45e97e6a98e5191e4b14258a52931726aa524a58e5e9ac57932489727b46880a5a5ca1317444e5283212033521e25d4c446027295b29938639aa2b652930f69d3dced2c55226a4cce51d0ad2a67248465204b187932933dc949724e9ed6eb3))
(br 61
(k 8 19 0xd14849d1224ca3254af4cd17a27cbd41abc33502529da5e93254ad447d124e97a4d5dab90fe3a9721dc488ea72ded6b8f8b924475266aa3eafc4e9ee72a428b8e545d4f4863239480a5288a831722294c864e0f29ca336119e8cd142449d4b481679dab91824ea5ad51821995a59f393957240a5aa292d6ad6c80943299a885304b92756e184d13dc689ca9d54acc23ca1548e6354d15799e5288cb049126529354a52848d344409aa94aa566518fe2cca54a4995f88f3049945c9f2a56a2fccd355114a53720a409aa39a6ed10754a69e5ee6f215ba4c4651d2a32926e60c45ca5b8b95152990847d665e95ec1294a108d3953ab9143294de6a4cd21424c1d5c8ca6a96d6e2ec3)
(br 53
(k 8 21 0xe54d4c70b9245a22e5ca4d4e55e8b96392c3791e5b8bd264e5344761625ab3c9934468962bd4f82c632bd2d45eadcee2f4d12e51163dac5c89d9ca5213aa6a0a4cb047ba2a76a52bd16ba1b3cc78c9112aa556429c9cb6b1552b47d679628093a639aa4092a20495b5abf3593894a228ea4ed1222e512784c5d21172639aa4ecd51a17294962d120246b1c8291a5ca5288a749c97a94cd48ec856eb318c4451d2e48d90a7247427729192e5092357a14643c648d2dcee464b72356617a82a6a712344eadd8e14d555394b533b3b1c5888194a22e5101334e599a5a9ccd420cb12be664f51184a5b17adb0c9c8e53449f45cc7388ad2c51a4d4e54bd178c84f96663d0c68a332f2656e13e8b98e7118666962609aa8798f191628d18e4fa1eb7ad91131d3545e6e93)
(k 7 14 0x2a63792e531a25a9551f57a770ee46b1c3b47d47ceebf05ca44a52648d3b899254b12d4de234c74b952b30d12a6a63b93e2e58e25c95244992942e52257a2a63a34a959a0c7f1666083b13d172cd195f9192a50f6a88d2a58e930b3ca5117296628c9524c832cc8d2958e4cd2d8b9332552d4e66ac3)))))))))
(br 149
(br 97
(br 131
(k 7 13 0x3e490a2c4ce228798290a8a96a3a9522280a724a51d909728d11d2fb475245eae642a2a72484cd94863a991b431421b53a4a8a543d020975890a812d64219d2d5584ed0d3945d729b2b25ca9260a66668cda2a522e67296a6f35)
(k 8 18 0x1733348529232a8a6a464b751535968b7296722869cd051d54c8d5353599939515292de430103055659ccd3f2e5394a6a25b8559725899b334e5298c9394a4b99ac44b1a725451a58d6e31ced4ce33150ad2bd4d809765897260a629a82c545536028e97294d0c8d464c114955e33110b988cd6664cd1f968526db114c4c18ac5c2769aa671944562448ed445174d58246532544995253d4d5f2262a88cd8ca42b109d25c9b58be539242a113a50b044096e8fa668a4d49950d211024c9429ca5e66a2260a428308d4596eb3101485396789d485769ba984da6a5b90f11222a6a6b014644d63e35a66c1638874bd212329ca229096f1f0f94e9ca4c9ac4692e90962b316225d632149d678fe5da6d730f))
(br 101
(k 8 18 0xcd2c6a996399c1cf740454d3349eab152da54abe9a888a7a54d564e49e67172aa80955a298f0f1ee22aa0d151d4a4ab4dcc7b183995307152afa2317a98a910c41d0f2f6a2afa3a8b8f94e5299a9cc9f22aa0a3aa9976549576353e67674643dca759e6643d2145517a291544535a98c1464d12a58e94cc4406329a896a52adc65354ed4b8b8b122a88a7496a4a8a8b1256229ca4353282a6a729ad14c7939527c8790ee458e6b12548c952a7a4e9ad1446b1e1eb328a43a429384c68af75047bc9d4b4cc7ba67298b9278e9f233c39a6aacaec58a5a9a94a9ca745eb1e1f43)
(br 89
(br 123
(k 6 11 0x129304bb465211824d90254a531d232405414c4a099e5ec668a16b93b04bd559415caa6233452a4bd94c5c9c85ed15492ae8ea9a2e8e9192dc2dcfa8bb465315)
(br 139
(k 6 16 0x4648ca6b452d4c1176a92827c972305458c9459a91a5a953331824e84da02a98eeb54d5452a4c1a584ed1445902c12a5621629a94b014c5412e4f99ec9c76aa67ca6b2d4a46897a60a4f15)
(k 8 20 0xd52eaa08908f2cf7ca9b194d454a5a48455b3cbb3043ca724e4a590b545b94a54b1e031f4942f4c12bea4a66b1182954e480a674b0cf80a633d9a867902a69ab015d496b1655d5ba298f190a96acc5399d84ea72cf2ecb72f4b97c8cf1514f4b76a9725655da2afa54ebe4f69263cee4209616c7b9d8e6a7276399acc726c8ca86b1a6a528a52653927536cf13692aa75b97c3c0c12a556265ab27809731d0d55353931cb98c8992c51a1acc75b82749567976c7265534d88d264979629c93319242b78f8a113ac13e4990cf51cb73451f22d563caa613a60d24b72358e5c8b96ad2c5453a2ac99608ab1dc8d72ac5391622e48b26d9f2193c442653987a3213a55a8eb13b5116782c4b52dd563caa7114853d9397644539688b7464ab2429ec9d7a49cbd5663a49c8d4658f152228ea3329)))
(br 77
(k 7 14 0x24e9cb3c5cbdca71aa5a9525caec968d62c519255219394e7b917454f95d9cd0719a439ee8ba0e285768322266a2a25ea599e5490eadaae2e296cf3560f530d516aab9084854b55c04cd9393d2ec5d99b278b9ef431114e9724458f0f)
(br 69
(k 7 15 0x1cc2a64e8b921318c1334e6ab0b1aa6ab8f87387a9c538a947c7fa9ac70714a5b90f31c4394a4696e73a99dc5094a4c9a22744ea323a96e4493254aad2a31c88a827c99e445538fa0eab4a6423c893c451541d9a2dc81264a9464cd345ee830873891a5b89d41a526b)
(br 161
(k 7 16 0x474c7558ab54c9d51507011214b556949454a5214ed4b25aa296294ab29c92990a9697aae031f3dc2ec2d6b4c9d56f935876a7b274bd0620def170b92753e4a4b92950e3f89aa8f3355d514b4874752918757e828e98757e521a2a9abc7fa3c85395586797a6093a66abc8714790a72a2a52bb58d07071071cc5c9f26b438733faa62633d485070f)
(br 169
(k 7 15 0x46a427ca5212f2f9cc8725e8355c7c544b75590626aab2666610eab12a98a42772bc8393c443b9066881079f58ea29693299aae3eaf866c44bd3b49993c5418c431ccee354bd3e54e4f52141c3c4c4f9939562a55f49d060bc5f57c5c29c40ccd1f3984f8fa4a9aa5c99a539cc872a7164d4a957a7707)
(br 65
(k 7 14 0x14515248b549e94254b1c7ca228cae42a51d21d8ea2c85293dc5e947465014c64233d9a9eaaa292aac45452f53d4762a19e5b983011f2938cd3e4992e4c19993390c448e933158f9012e5ee5152d454bd0b92652d304a999cf4874bc204ed609725dbde2e33490a3e4099a4a9cc4a8fa9a952af2beaba1e0eab)
(br 177
(k 6 18 0x27aa59ee8aa8a949ec9aa3a202b3ccea29da7a97a969ca2a96a8a94aac8b9274e54b4f6228a9dc808bb4ce2a2ae22a711a1ccfe54c1d0f)
(k 8 27 0x4453e5b95e3f9ac7c90190951265198a8a6445014f5152768ea6a9ec7e4e45535464c114d578b9eeab0b54bc993049d5596e7b1571765e96a5ca5b9f62d5657833556304bb578d13353e2849f2e58f111825d89caad8e4fc0488a3b15939ee878a297a8c9525f1fd172a2a0b06a5a8a9ca6aa68435348d2a6d6404809136b3dca0ad69aa728e9ef510c788d2d454553d5555b5364e56ca9259514d53931c4451d4d6a29c9ee9eaab275154d398a69f2b39cf162a2549827bdcd5b2991d4d54da7aac4e511534e667d4b53d35515395356b2fa5e3f33055abe94cce028a868cccbb4a4e5888f987952a71494e4f9a892a4699a8f9727694e9a9aa354f95d921404bb0acaad6b889592e4f90fe53b3d39a08ab5168ea6a53511ca4e556172ab3995e94cd45592e5395ea999c1c318c739ad677))))))))))
(br 97
(br 131
(k 7 14 0x11f1769296280a1e8ea6c408a2be5425897260cd48d2f51513660a6b1717a9c92d3345d97321304bd4e66a135555f31f52539235254a4a3aaa80c86a33305da8e66ca4a996b1f25a5ac75f20b521476319829caac8094a589265a92a9b14a2ac9b4aaee421833323e5dc2425577214762e2d4c14257b43)
(br 135
(k 8 17 0x9354c9714f3da2e8f34645aa6468a9a3a9c91b5127335464538f96f3b0bd31d76a59475ed1931d1723e4b47d0c909ca63a2e4d47ca6b3b13b7c9ca90a6b438f9ac4e97a9a94a46972508a7cd53104b4991f43a5aa651d3316f1f232cf12e6796c4c4a199a0267afe8f9ec5babeab87a17cb747d8b3d9ae7628e8d5ec35adc8f11d16b3066a336b8fa2e31c45cc15094a1d4c14148d2953abb2668623d4f2856645a0c2628e97d9e2d4cf274b922e59a62b12650547498aec4f57996a2e9889d2d6028c8b3848812c4b3395172d5724c8999c99496a728e850b1c95204b990db433d668b97757a1a6c809822cc8b4ed62334c19989aac68ca5a4b5199dac45894a5197b33478c12428ca2e9d96645ac68a8a91123288c5c52a2292b9496a224ce329ccd53acb)
(br 143
(k 8 21 0x474b92429ca3a808ac94b0951d01474bd38d4422b5184a3a828e548602b745c72a7e514b18b9f24e643192728e973352425ca7229b013051d2c4b94fd210ab24cfe80be53b1f3052ccbda889fdac475f25ea2e90aad3b22e2e4b1a08e588a76b597abb515398c88ec4488a5e56a9a60ab2a2c04a7ab29da8b192325c97b399accc99a76a0a42204a52f539264a113d63b1ef92cd4554c9db953f484a2a434b09d28d125c94260929564c190a96bb84a3a204a12e2e54ec9c8c799be53526aa3a529dc849096ab326a90ab35380829493b1976a5c2460a7aa2ccd3f177214d62e2cd3f514a0ccd1d4042ad295dc860b43)
(k 8 22 0x2029b4d4988c12c53580832cab5294257983012032990894be4c19f89ba43012b249ca6124842564284a6d77430b913a60aac41529484a5536028e98258caf404c155a3cb32fccba18a6c051d2e51a19af94844ea4301304b12e632162ae92ac0a8a90942a6983012e66a1ca5cc653558e22284c12e4775dccc8ca8690a3a42460c86024b67a4666626d335d94352899a93014b4b99acec1cb114696d3067715))))
(br 153
(br 93
(br 135
(k 7 19 0x8d4658e6a9e4b90ad22519255112858e589aa5cd445ca329ad146a926a28f2850c7889625cad409f7c92a8cd458e6a972a945444522ac9425897231cd54d632088b3c9353e32b326a82a7a9cc7d0729df25488cb2d3550e2e9d1f298a032d1114666aa48938b972c1)
(br 131
(k 7 12 0x1212e460a3e968f94ea8a6a89f28c8d5c92d94cd41f2ab2e4d590a7251d4d4d5393964a94d445e94715735504f913e419f251ae642304559ab212e4f98b82ad7b21276534326aac9aa5ca5a9493529e5393ed53e4b925a50ca6423e63ea9)
(k 8 16 0x50d371632982c84b910153e425c9cb1d063c860b1911940566f9276a08f92a4c126a7cd346acee0227a9aa4a9d23298aa545142589aa54c84599195e95624d52c182c7c2d4e56395d51c8d09f20cc646dcc82aa75b598c74a5964c66e09d638c729df29ad44639669fad463a6b392a29ab1a9ca7f2130460a32e58fc443b51147458ca64f1515e359272bd2da590144531465292a4b54ecb95f89130531465292a4b90938c9019a9525cacece119247164b182448ea58a532713a63a633b11a49a327c9cc7ca8290a5298d9d96244b50f2c12e4a924ca29528c8d59098294972830c159ce693b2cbfa19212e511504f94c4a0a76a2c65438f85657f5f2e4a92225fc65431acaf32e6f17)))
(br 131
(k 6 10 0x4a539273211614dd5553e424e4f92b653511f47ca5a5562e4e54f908b12b53b2f653351f294894a6b4f90a1ea9)
(br 135
(k 8 15 0x54c64bd3053d26a549f25ea9a95152a4c1462e929ca8ea698e62d39b3cbcc1aa247ace59eeec5a628fa864442e64aa2cd69e26a9d2c4b92f4cf54e4f4b232548a9bb8a9466c6a792f57c23a72469ab11534b193927a9d6c9c8d58094551d354e63298a3e4669e19e6ac655f14a8aa9a9cc9eb73b0e69d8694647f3042c5529699a60a06c24bcaed1c58c5c566928babb3b22e9ca4eaec154d19e45d6335a28a49265662eb14e4a52028ca733508d59a6a4f4b58bc448bc153a4451915248a222a54b011526096a39a4d152f58ecb)
(br 143
(k 7 16 0x1395444752dacad27ca4a9c97288cd488a42aaa02a29aa9c9825ca2b2720a52e02609729cd0c609aa5453fb18c749e02a0a3a2e54f72975a2a7239535515399dc644b51d544812d602aca6290a329c9f223290a4c9d2b5394058e5c9aaa9)
(br 139
(k 8 20 0xa913d5249f93a6a8c9274d552ab24e9ad2c58e4f3b2be515294b4b99a847e2ccf5ad1d25b3b8c860c04912b4d554d9c4d515444b93e52925255938c119e58973454ed2d8c9192e4f94a515469012c4932d4f754d6c80a3a5a8c12a4b549eb6b192758d7723d671528ea42bf5586098e6ac05554769743262a9a9a82a5a8aa527c9453e52950490a2a8d09d2c68a60a43190be465454fdf2a6a52a92ba9491aa28e73509aa529ea748f2255651515304b54a53246952529214fc9c93a329acee022b4c12d53d3e42fcbd2d65290a8293d0d31126335114c5215591e6097e5ec6494a62a97284e99a5696248a2a8d12925a62a94d53b1355251580a9ab0a8298a42204ed4d65327aa9274d543242acaa4f94c5194a63acb111258e737)
(br 147
(k 8 19 0x4851d1194c642a993aa2a9a92a7b0528e8ea5276c54a4a52a6a0aa8a5ea38b328e96b59494154d4c525a9a4311055556b133d3931c9d5160a2ad4135545274c78088f48497a0a58a42ab5ad4b88921524a491b114762a485314e54505f4c5564ea8a5195f1d58e4fc048ec5455af623539575215988f4f8809464aa5eab4155f63c459622ac720254a4a58a924c93a23622a2a2ab35fdcc1624eaae0a274bf242828bf4eaacb1888aaa528eaae2aa589896658c445157d31d1eaab16a393e98c0488afa97929a3c54305398897d8aa0254d4d974f15327ca4a525ad534c55f4a5cab19729c91ab3888af9ca88a729dad6b38caaa444b38ad6c13b05242a094a8ec0556ada964851d2529c93aa2c15974323a82953525212c62337)
(k 6 15 0x202a197220d3b4dd3920a9c956b0a869a8a92d6530165c8412954859aad2980b2e429ba6a729731d1664a8995695620a98b2d529095e12151602cb5893e4151d166ab50537608b35e99e6697319)))))))
(br 157
(br 89
(k 8 18 0x80a3d450a3dd642ad93596ac44d68a8eb3c9d454c7145152c7354b9306422a4c12c458cd65a8a890b54b93063abb105809195898e9492958e2a5cd434d59e41535ad8575251d1725d07c9cb5b50d738ca3a8adac2feb6456fea197f4fd1c2f4a5a4541484a184a3a4860a80a9492a928eab7355dc9c2a6e6a1ab66382f8f6cf93cbc5152d56e3256e864b66a9389ac051d54a2a1425cab76d17e406b65cc9c3b55931cb9adacf192ce5ca3a96cd484ace3056790d0d771728e52820a2a8d18d192a58e4e8b15c88d6aa529a8a92e4da2e4e5305158ec7cb7)
(br 81
(k 8 21 0x2a54310527e4292a3a8a9092651547597370774d66ea183b4d5506927ca529fa43094750554d35405155f8a099e2a577091764099f21242a0c051d464809a3154d5972715b4558e5894e4f82c53e9edbd5b08b5891a4ca9c8933d152ec9aa742a4895da2ac765c3c94aa6469364a66a5489ac950f475152e577071356396e5c8de174b71bc910a620a02a54d4ee5387ca6a8ca4452aa4b94557e404e54563a2ae0f1f)
(k 8 17 0x58d3526e15531ce6bfb98c726e82a6a4f98e8ca8f6365ab72724e8ca6a59d37b1ab7170949228e98d172848fb1c1c5bd8351d0731c13a97a2e93dcd625e976639cd9632e9eadc3c3794a5391d9a8a12e4a56389d2c56e2d4c73e5394a50727e9a97e639f283dcc6a8e655a6a7ca2e53b1ab71f13190a2a9aab6137372fe4e5ed278ba1e12145541baa4b5929484a624e9ca609528092a58add358f81ef214b6da988f756cbb29553174d4c5880e2ca927d295d99e9aa6eadc9c4d9529aaa30765d4c3190ea98e663a1224e4eb3d5b8b880aaa7295b177b89f22e4f936631ccc787893a1e9f0b954cf931e4e485094dc90aaec78b8b69224ab1ca987a6cab0c6a993d56e2e7bafc2fcc1bdaa6549092fca963a2e1acbf43c7c94a3e8bc1d7743)))
(br 138
(k 0 0 0x0)
(br 131
(k 4 7 0x8ba75454dc2a29b9090e8bd4d63)
(br 135
(k 7 15 0x14531c516e6bfa3b7709d23ee663a6d8b11e3fa8c4f64292a3b4f0b331d8b97d8c6397a2eccf598bb33d47271363994a60d2659896a4f0115760d63473073db094d09f49f2e5994fb7b07012b33da29354b45e9265a9362d56256d159e3057614b2f45d0512d8099e9ecd53a12652a4f0111a9aa4ebb474bd63d0c2cd9b9392d5fc9b58c63c9e875b)
(br 139
(k 8 16 0xbd294875d99e7be2d3759c8f07d4d85923d529aa4c5ceeec5ab6af8672ed5311e63aa773366639575b93acc80a6a152559ca60c04589a2549833d0bd729a254ca6422aa5d98ba9a53212aa8c9ca5e95a5dd15ee3dcbb203212752f15a5997654a425eca494cde1231cbb4752913d56d83a298e57d8363e52b0a6d5313d5dab67b99e4c54d27529476fe3dc9d4a51d5fe2d379f849ab67b99e5da6c389363dcc6872ce961062ee8af74dc4eaa69498ec199e5da6f3f1832f55794a834b1762ecbd948939bc26ee0a582a83012d64852552bdc4e96acf14580aaaed0f73352127d0276963292031d1823a96292aee4f43)
(k 7 16 0x11d4dc28a94a9f0190a4a2f4a548612425674fe6f43202ad894c755b41566416c628ce528282a9a5da52b384860a5aa8cbd3f4748e962a2a53210ed4dcf7a0a9a94c24a2a02474bb515292725da53479093b05a1c9c9389ba524bccda1c9e12287271012a24f96694aed473353993a972182868c164a7cd4c6397631cbb5187f394bb51ea64050933cbb4a56711))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part1R : ClosedState 0 238 (0x400c000000000000000000000000000, 0xe3290000000000000000000000000000) :=
  (br 136
(br 137
(br 153
(br 139
(k 7 14 0x32d4b0b18c89b5cd044ad63a0a7f594ecafcf45994d4f5362ba58d06322e54d93963265192e46ada66ac104aacec32c5362babad053b8c94d93ad5292349a9414de329e92b3057294b3430d365e9795a6be9382f6faafd74bee64bcb534b16261da66aac8c14d4912fcbd8c8b297b4b53652e524e9495f575594a5575fd764d5291fdcb21)
(br 151
(k 6 11 0x2ce63a4f5d3348d98e2e66b514a49aa53012a29ac74ab9aa93919136b9d9d8e68941283515be6a94ce4ac9a6ab98e9aa4e466a29ca52e5)
(br 157
(k 7 14 0x1ca90abb5f0b9b0abaa7cfd3918651ab669c7c4d561465594a5ca57535304b580a3a9cd9c90a7eb39678eaba4d4c38091947e729713990a324e86aa7e7e355a234c9b52d1957d2972d5c4e66aa89cb071365a5394a4b99a8912251d26ea226d822f4bf35632c7)
(br 175
(k 7 19 0x2c59b5052b101506c294a7c1725d9dd3ea78a79dcbfbd89f658e5ada9632e7f77252d52b7970509a79732ce34fa5c5d99633499284c1356565e88f285ca4a64268cdc8ea0272a7e3953653d3f17a94ecd7360e5654529b597d4a6b6474b16c69627e9f6ad9c2ce56396d757065ac4bd4a44092ecfbbace6a85dcfd219ba4d1b)
(k 8 19 0x1354849b93a6396631cb3c1cac4f54d284b34aa52639292ce6b0127290a6b1d18e9089a91a44a84c14657abb1293b8e327529ab8aca64bd5452911e8fd366e63b942ee6a1195ca526ace51d24ebb4dd7a4094f28c9b13657963071625dc9c2c51e5da3e5094bb3cddca4dc9753c719aa5cc9cb592ec1d9e565dc69a33379f9271625d9729b6883fa3e274d5938a147e6a8caec122b9204e5478910eabb30cd550a6d8e1fc9b2d767136c7282589aaa7a9672c9d66cf23a4e51d2ee8cb04cd9a92990a7e14b3bddcc75adca1023da42729228ed449ca524ccd448c659e9324eacadeb39a69f85c9667b4fc939669a9a6bb1725d98e419a659a6ccb242728d669ace55d364fd3534d7665b0eee5451913ad34d434d7332e4e4b94d9bb3ed69f)))))
(br 141
(k 8 19 0x1354e51f3bddd672325a9a6093af8de4d90ebb34cb3bb8b12cd2e404d3126b3b3cec4edaa47ce34d529464b95eb1c5daaa63a0272cdd2b49c264af224d32fd3721d2938d7a23a5ad44cd395622f5da167392735d425aa354b52e44d63e949728caf58f2f26a8ea724ac499324e89971ce51d1a25ea3294aecda2aaa5aa64cce4a9cf53717658cac5897735274fe38c50936bb04dce5094a5424492b54d729d2144993920dc64da562cc8b26e028eb058e669534dd5f2c49da7a9ba6a94962bb4ad1d334a7ab69ba96aaa5257676a9ce64231c41a028ea4cd317a94a3258aed6ab729634d519da7a394bb31e6a277212ccbd4ace54669e2dc9ca575123e8e9625dcd4d34667e0feb32f4e52a29aa329fb1e5e31d212649e932b29629aa9ab5a5f2b474486ee9da6abb14b53e5669a77011629aa9e8cb966ec3)
(br 156
(br 103
(k 8 19 0x23dca5b98ea51aabd0bd27dc65992f1fc3fcd490adc9b337276386996e4d96b2b1373f5c4aac8493936aab966e2e32b16fb6aab2129e95a76a5cd65226a93b1c5ab94b34e859a4e3f98e4d92a9a9e463a75aaa10bb334af2cd421ca895296e4a44a8da895756b011364d49d4f93748576668aea9624b8c95a5eaacdc93b557a4ad3b464389263f9369da32bb638c75a93b49d669111949e56908914866a2d4cd2449d1d53549d192dc52e564d68248a6d8e2bcb712e4495e5bb4c4d5193c8dac35e91959cc71224793b2726c4dadd66b909b49d374fd19274915791949d6a5c8912e44896ad3253274657a5b8bd2dcb523d2a4a5669912f9b889284a5484b52e4995b94156d6d53d294dd4d9389d264b94a66ad1)
(br 91
(k 7 14 0x2af2b1424c96a344ef2f4c7555212d5121aa50cac9197e6abbca5b1d354eca42467b555aa5dd2f3452394a6e247294dd1663a962964bb1d299dc7c9589d25cc128dde2749b4f84db044d8ea82a744da3aa5638398da3ea84995e84b936c12e642e318e9d8ba8fe954d4c74e99a4a56b0117a34c63a53092d49d508b58093748c9ba53212d5a227c9b47c71a6ea113536a7582bb)
(br 94
(k 7 16 0x1ca90b4ccb2d43bd5152d354848b509a2729325aa4c51b0e54c28d633b98377978c161e9e54c77b3a424ecc32429f48eae242a1245193058e394c134d234666e32ca10a3394c12beb72f93b8cb58b9ada9626f6b2535b979352d4ef34cb39d89497271ddd574de4693c7c93a6e4989aa84c161a323552931d079d8d354c94a7f2746646bb)
(k 8 18 0x31c4f51a34a0223e4d8bb41d5d69c254a5aa4220a4fa52469675127e59a429b1c64e86d5c52153652ef0a528c8d336527186925d3b3525297a6e4eb4d422ec27636bbd3550b8c9aa7582404459374bd3b26dcaa9926599de9aca494a6f1f1de3fa6a9ba324fb8d3228491a32bb11d77a32e30ef3696a63ca42eddf1f23ea6a53352529ac84b35cb0cd113a80a4e2e447d0ea16191f38e5e4ae462ece3828e32326997f011df1f31e761234bd3ad14847913a4d96663a84909a29e8aa9aae652d5))))
(br 144
(br 148
(k 7 17 0x1714ac30d5f27ccf2dc9345cc75096268aec544d35095158abec3cec57c5aaeefeb88a12ce573d0c32dcbf19eb935454542bd2d4a896eaf96ab19b8d33bc5a9664fab6b19ed542bf37589dee5126679723a86d2e53e2a269a857627c1eaed626899a155af95eb15c5cb35)
(br 154
(k 6 12 0x11f2d218f3b45c63aa6c333d375d8688db798e8cf38d1f728adb42b1544a7a96b5ab63555baf90749d87a9de6aa790cd4f92227cc32b6a5d559e2cc3c96e61d556219e6d8e8679b576b9)
(br 158
(k 7 15 0x57c778c7c6aecafaa7550b1b79aaa99c6639a31d1de4f88fa995154d5753d1f9b8b73bcc33058e8916e8b8d55bd1767869b54a89a650b0cef5d84f8e2a8aaa959223d2aa9598655574cd2dd628fae4598b72baafe3576284b354e5619eb912ea9a8491306ab09)
(k 8 16 0x4dd3faaaba9b53c9d844ae2a121cc1618a12d4c15b8a55c8aba4e3ca7e9dd4d612b2aacdc9d96eb95885cd056f09b2ed7260d8763cfd612db3b0e5509225c858d6509b6aab3767d445caaa276d51869dae5761aa61cfc8badb3b2aab6d059f5b2a630ccf1a660af45193e95adc4f936b12aea5d451d9da4e23cb122eabaed2b24e5457284ab35529f1da095955c69d556f0bd33eeaaad466ee30ab9a65b9aabb2b32b47676939599f95727ccf2f4aba4f53162d5a08285575d96b3b2c51db089589f2eeeb590bb27d5f509225a963511425a902b3963614766eed2a22ff5356ccf53c6a96f3b34d571df3f19e6a972abab6aec9cac8c32dccf296a2ab97258cdd761ab5b31c8bcfd4f5acbdd4d2752d37aa8baced37555cb1f))))
(br 147
(k 8 19 0x1013b52b0bd9fa5668aba9a9726aa52bb26b5b0b9af9aaaa98e0bd5c9aa809c72b1765ad4b95a02c734682574a897aadd846897ab923226eeec1b1cd59f81765cd46569f146c716abd344e59ba522e4c717294d4463a56cd1c69ba5263aa2e59ab3c18e5aaf4b92c6a24c8bb56c7d355da266021db3794d4c38d06344c7275764f8c7346022835f60d4d2d4c754e561c667cad1f2a6c72125aaf4d19b9539489f405514a4cd9aadca6aa6aa95b3b5559fa027196159d55256b38bf2c6cabc99ae31695556a66c06821cacf182669cae34066a94c5c9b9414ddda71a52adc8c76aa6a89c68084d572b09c663d46aa72a532f)
(br 132
(k 8 17 0x13d0b3add5fae98bb48b725dda556b616eb69a6cf57eca18e669dab714b71976c31724ed8e59b3c2cd76bda88d328c4fd6e6797a38c9d4ba845bebb552ce7b2b2a253d76b185dadc915467e176b7544d134e6e1a661d547799e6a96e69aee771f0b75d99e38e761a25998e5eaec67d8e7a18ecf4f4e395c94a6aa6aaa6e2dcd355e829fc8c2dcd530eca3bd53aa97a2db535bc3556f2fedb572565cd454b1515a53e8baa663d566e1a2509336952d512d2a5aae63d56765569a0a12ce575758d559eca433d221a28b9ec77d6cc71aa5b98259a6ccbb1867d955b0c72cd9f51494c599659cf44dd5fabaa32995cbc69932a69365d96628d6d12fa89de4a52f2048f69a9499619374fcc71519bc7cbb4a57ae5)
(k 8 18 0x32eb71664f9a2d331c4ae7aef132519726391fb4cd4b798e80c642c67a4ca023b55b2e4bb405a68f9371aa9b9b48f936b95b8bb778d33bd1fb490163899574c72e48fa3b699a935565018cb042beb726cd3ae8c13450141d372b6ef26cf226cd318e8ede51227d01475374accb26d3218eb71668f9a2d32b695bbed2176c345ccf27d7247495a6eb4a3aed56caea77018cad45563e8095554e5e31cc38e8c72051f4bd1d4488fb1d5709b67a44c12d57230cabd7d3b2031f0c795a02a9cbc5ac76b247599257851237118335b4867976b95842449d6796e80982c705ba7cbdafaee61cde33510599469113669ae49926e63cad9e4ad628fa02cd2d29a83c977355456213695ac4d36195b2257a33d014c95156eb25bc59a44bb40632e5)))))))
(br 131
(br 145
(k 8 15 0xa0a53094cc336567c9a3393941aef24a51eaac8428ea4c866e17e6097249bb4cf9c82e672bd0bb9cbe51719e6b85cdd4d73057651997219ea762aaa7a8f214e6535f1866a8b954d291465fa53090bb4790255a52b53057a17abb0afadb3d3d1033317b55d3350973299089caec9c99b3d2729099b337c849976bd415a22eca0a3acf47dcad305594a9ca6e5caec9d1532fd5651996b13566626ee52b721678b9272f97689baa66ba732115590d253b94c9c60860972ed4f4a19c8bf52ca3938b19089d5c4d116321949caef)
(br 105
(k 8 18 0xb923d4b53976a54a5152f487a1290a525eb5423ca9a668113932cb5a9ca57a4e89d205f22f4bb6aa4c256875d92b29e7a4ea029492993a2a8f88fa528ac844e92b8aa4e87a98a9a9648af5466692949d494f539829214f4d73350524e579366ba0b531ca6bd1e66ab26e24c99474ab8a90f8f93a808ab2e45aa432928f1f28c8a96a6694687a727ca745596ab5a8f0121287a7251e42bb9582ae56909264cbe5051265d9568297e51af666c30d55855990a728e9214d66e2d4bd5564e8f8af142529025aaac4e51561a8e9d16a57ca4d513950a3eb91723f946949aabd9594715e5a9724788f5d8bb55be45d99ae512647946bd41666cf)
(br 97
(br 119
(k 6 14 0x4a97f094e49c932b4c3c425394545dc3c274993cd56b2177835185195f8351d494fca99730f58813e9ca92c12d55663aecb92c44e542589732990a7b2b)
(k 8 19 0x266959731543cbd31c28d12669730918e66ce495927210bb26e5caa7154e44e98e5caa70f959572d68e272a3cad25575f217b55932529726099a5896b2b8b93b54e7e354ab2e56d54e4213e94ad44a97f1513ecd4e48bb0494a0a67c846698290db6669b18e5892a2acb935df235d479082e6664da2aab43c872de26d56425496a98e26d72cf535294dc6a83ea54835553a2d5025ca522ac9720cb9639372ad37830b5335212c556b890e949335bd5b2ad3753156486e61429b5566f471428099a5253a2accd275625ca36560d5b4a9284a7e9ca525ccad3308d26d424cd1f5c982c72729faa65c9ae8fa3a99be677512d217f33254c1aea522665ca529da8a7e2c50f4fd9a4ed532e4c12fc9dc14cd9c8d751ccf4e64335))
(br 101
(k 7 14 0x4ea729bd1ca3946ab33c9ac5c67c9c87a129caa29a96328c5897a76d6cbb146cf9393f31d09546533b135146a5aa755559355749b98ea9a529ed567649d351569bd552967a2e54e8e54d634ed6f45c51b3d47b39291fcbb51daf2b242728ab17660a7ccf1836d24cd74d89d19a90ac4cf35d299a9531f29caad2933d3ba893b29635ea64e4d79d9caab2c2909569ca6e94b3e4f33)
(br 149
(k 8 16 0x84ab256e43415254d4d4908b14849a98f5535d6755d7c525aa60962456b26399ab3ced171292d4b911a77a6a66aad0e33d35578ab2e4c727e4e21c952ad36831151fd0e4aa426687f2bc912d54b24ea4c85626bd4c2851f679358b9ae334d74e4a697294a72a498e2736735cb9b6a6c3e4b94a569526d61ae80a9263a055da9949a3d44b39694e63e509af350b95a4c74dea2576822c4c72e4cda6a72a59395a6a6a4c9d573306352e2e2e44e94a5ca526aa0d33678634cd3d4fd8c3ea024389d14ac74a59e4f84b21d2735c2bd7a6698e6bd4c29383939839a927afb3c336a25c91f2ed514064e9aced56a3)
(k 8 14 0x2125aa72f9394c713f3f2a260a7e639ca9ccd4ef1ca8ea6e5893f45d1a4d9de4fe6a9ca529313e9fa2e7789f45cc64dd27632529b8ab23c9321d3f27d1a4a5372e4c72fe4e4e4e59a936a31a29a9ca4d5614a5265453d4a53e26e1ddec9aa92c72a27298249d4f545356391f3b24e478e5306769f1fd5647d214a47d1fc5252a285295189f58a4282c9c3ea6c9c93923e42485cb356782e4f990a53515b4d12f494cd4d74fe8e4dd5b0bd72abb6d0f25ca52a4cd62f33))))))
(br 145
(br 140
(k 8 20 0x35d3799c5cef1de5a86197abb58c3e53b4753e666bd742baa5cce2e4cc8eb8e9277b04a3a52719f21664a9866bc5ca3be666cd0cf334c1262bd2ddc65d85a946609765f97a6bd053b131505c66bd1d4f4dc93a8eaba6f4999a52e54acb09665c93e2e4b71769593e65a76ba175acb1aa6aba5ec7d4760861a6f1f66a524dd494a5cb3f0bb35cb751d6a17a77d758266a52524d74a5cb1b16672946292ccb8d3746d221868297e994e89927cb75a8996692f3347796ab74144765e82af49f6092b4fd3327daa122ef27d3327e2d65e5199ab307976b0ad0af57339)
(br 119
(br 148
(k 6 13 0x5897f3f49c2f4c35097218699186b92fd554e9a2345cb3913fac8c335d594fd625fc542b2a390aa7a96aab0cd114649add424ac9f35caab95623545091e4494669a7e52b0c8aac57321)
(br 144
(k 7 15 0xb7224ab5bc9d8b52aab7b04b9558e530566b10911b5724a9a26b9123c9825a8aa9aeab156c31565cacd633d14e5595e2c450962b96196e0aba49494590557ac4850ab4896e53ae57e15643912b924da64e53b4ad375253d27ac32569ba7a526aab12dd82e30d755966718a114755a2e9fae586488acac293a6e9e95d57d61a49aeab18650966b958c545853d619665f889608d5306922d672ed)
(br 114
(k 6 17 0x262ab4dc5648fa3a7e1a49526491a0893aad3f46e929b8bd2dcd1304bf9cc545f92a47a2e4c9122fe36498b68793e17f2743d1b52d7a618bd2fe725ecbf2c56ee32769fa6e52e731f)
(br 138
(k 8 16 0xa3254292913d9a65794e38c8f2e56614eb91cd271733723d4634ca395860cf45396a6b922939732f254a355af42554f35c95ce44aac7414feb22b659a64ab22ea497a55ae67a2d4b32749b9aeab13a3cae53f978509733735d46c32f64e8c3878ab5a875274d751adc2753f1e4a72bc6197aa35c9a26096a4889155afc24eb923c995e9ae23c5ca64d711e5caf46ba1f176189d4fc8b598a49827f274af1825257e9128cb535d56b12aa30a4eaa65fd56722ccd71aeb79ea92284d72cd631b)
(k 8 14 0x8f54d2b2e4296add767a2d4b7958c329c5ab4e769d17213b1f524b13b586274b92fd49698c314f4b71b042fcd328cd1a48536f2b2b02e335c38e92a6d1c2cae398c3d8226e55bb4b15ac9c488588832553ac313a53b4c934ecb35a848acc4eb0d833f27a768aaac73d5354935d0f6085e97260bb4bf2dcb15ac6c5b9662f4b72d4ab5386aa8c43b0c6aacc2554e5faac35547271aad716a5c97f37768ed5246aadf3d27b37a3891304619565bae4619565bdbc55a76d50bd6195555a9b378f859a965392757855cbd054f54b48af4a5843a769f22cf24eae4489322450f4e972bf15e438af5e92755b04bda6e1b68e51e1ec32f64eaddc739)))))
(br 147
(br 155
(k 4 9 0x454ed3e45e92a5899a556424c5f2e328c9f)
(br 152
(k 7 14 0xa3be549394828a3acd627696b678bf5d8b1335971716276c6c2fccf424d52de9204cdd55d60ac4a18b82fe92b17282cca76094b492657a2baa08bfb2b95477c8e52f4729f32f9c8a4ac59ae31475259a2ca35eaa4fac5cb29)
(br 167
(k 6 18 0x878cd55cb72cdc61770f4599e4fd242eb470459578b66ccba3a9697d744796e59d25c72117a7293e38e6668d34828cb38cd52ae4219659a364eb8d573965ea5b13554a472a3ab0aaaa3aa74128d3f)
(br 173
(k 7 16 0x11746d291a62957651afc87a9c484e5305621625e94b0f998b1534bd28d766245bc5d9e1625e977474ee2a94acca9a3619b17559aa4fa5251b5c948b31625ea965994ebb1ca5ea9529bcb8c38cb9236559c65cafcd54254b414558bd2dcab33dc66ac8529a39292e4cf1c694af4d13942f5292accf71c849f9c859d244e57aaed4c9f34467a72e50ab33dc7214565e20b17162e34a67755)
(br 176
(k 6 11 0x454e328e9fa13214a469976276b32ed1746ee60b54868e45e66b121ecf65a522f52155c5ea2abb43d1d7183368e51ac5095942ad625193f154a5af49)
(k 8 19 0x2eca7a4c6ced4552922ea59a7332429ca5204c94e6aac4b58d8bd8aa6694acced2765fe36ab1472de36a9a52bba4b5ca304868eab2ed5333d4b2a7554a62e0951fcb5345625ed1d394a4ed8db2c979ae9d85caa6b335e9265828e99aad3b599af4915651ea6cb8b8b154c7f4bced8ddcc5d68e0b772ced7f0e5305622acb729c5894f8b9099b474bc879174bae862d1b479765b88d8f2b12ecb7729f34752d2fb2915394f943cd545ebe57d4b1622acd329caf90976a599a8fa98bb5ed4b33d17ab93b46c46d7baeacab999c0f2915e85fa449d2548b235625b8954c8951fcb760b945e99e5ca42669826a96f39474bda970f08d4a562bb598bd3954b0bd608c12954b1dc89284991e5ca94ac45e9ca8acbca3a52a092958c5c5cd5733ef22c4b733ccb0b1a4942aba3a5ea5a529cc86aae3))))))
(br 91
(br 113
(k 7 14 0x1ca59d2c9f255052fc395423e505255125e97227a4c92abd12ab3132aa97ee560ce4575494a895285492ee7a1cb8d256a9d5e5e5fc545e9ca7c93d8ba9f1b2c44486aa12619a657d553b26ea7a7a42aeca7a6e57ca542284b35e549112a4a73554f5822cca72aa9495ea127d72149319769eaaac127d6321)
(br 141
(k 6 12 0xb12528aacc87ac6a72ec61890cf4e54a51559a7e5dd3c13a9caccbb9edcc53a2a2cd62304b15db5c53a42589212c57737)
(k 8 19 0x51977090b3354bb9cd744ee5257682344952526ad5e732b0529335d84af4112ab51cb94dcbb848509673919cbb4e9624e4b166be434c83a3a9aaa9ae506565dd4c4e8a330d3b2ee6e19a992fe5260962e50f9558f99ba52b52a69c85ecf45e976aace65619a4597eab28cbb689412c66b986a7cf53b4e5664e4b172c542526a972a351d5d1aac334e5634cc39d97b4587c94e9d4dcd54a5773f0c38f9769491f20cd71066baac4ea52bb8a97e598832acbb2fd6a4ad494ec94a56a4a77152eeae554cd5345daaf412ccbf4ed615269623e9baaebb9fc5c5d9ae5f94b59c84484cd1ae561ed7e4accd24ca1274e58f9ae20460962d527235a569d91652a744551f3599a1aca54e962b959872a127321c5397e8fcecd75185fa742ce565f9af1551c3565672aa71f61852962d525653a75770f)))
(br 105
(k 8 18 0x5dd7a72ce5152cc9eccc4cdf2a70adac33bae848cf444d24e59c8c12e555182669733d90866d24e53e52199d1c28e39acc679266aaa6a7ad843a8e8a982bd2aa27e7b21395c665c3c13e8729dc72f12f4847699e6ac3d4e0a1aeab6aac868f2b166a997e47a8e524ab4ec56672f925f2b256bd25e5fb94c1334505394a6aa51e569dc85c7570a1555499ca2a13f552ea57a8642484cd534a15266698cdc3b4bb4cea6d7063478f63f89d1fd535f92655ab661827b8cbf438b330cbf3b8f93453d156adacd4e43c90a9272cbdae1492e57b21334d128ea493ab2a6666be4e59bc6c4f59630dae1f266a4cc39bcfc5dceea39ae2ad1512f5061251e2abd336a635ca5af67e30c1bcababa8eb335c97946bd958aba6e51af49d688bd2eccd2fc4bd325fb0dcb1f)
(br 70
(k 8 17 0x45c9dacaca526db330bf24d4b57e92a6c6d294fc5d94d719460bf525172f697414a6db090bf4c9764884cd6355e2f490cb8bca56230ce55085267b172cd2f2fd7205543c794246d5d95e48af458a124c972bf28ebf15042afca13562e6888da773753d7646caf4fce559a561fc912bd9651858b8c4fa3a72cdd2b2cc5053b55d17149286ab3771a665e4b39e95528cbb4ae52bd08bacd62aaa2a84a5230ca521572bf17a8a92b58a52cb1765190ad1b6c8495986658b3285aea98afaf7554f53735e362ae8b2f45d966f93963f390ab28cd11468fb944e9ca908d78da7eb322d624cd1f7c8a12c586cd)
(k 7 13 0xbb1772b32c5d8772ceee4e4cd455093e5335394b17a6699f2bab97753e6ee3055acd4e4397ea3a6f1b08f5d8ada6ebb5f8bb27cab335c62ee562977758d2b59c5c525292b29ba53334ad1542576272a49315258284aed2b87996d7)))))))
(br 139
(br 153
(br 154
(k 7 12 0x1654f54d23e3688f93eb12fd054eda48fa569e972296a3de569176a3a7ea5c6458a5ea597eb94ed743053e879224a4a15a6569e9632bd2ba4a3e6bb344ca522acbf2f4bb8c9422c6568fb949e9ca6ba96a3a5321)
(br 140
(k 8 20 0x594274b96197558d642ecbf35eeb4108f1625dacc4e97f6735eeb492f471a968f94b4ad474156657a7e2c52f2bcb3658829f2ac962cf5d94b255054bcb1618b2996b32ad2f63858a5ecf30d722c4ab30d7e15e55b0c62d1f2ed565bdc6a5ac4b9608e35ed74b4a820abc052b43d3f3590a4fa766bb0c23d5f56ccf87a62959aecb202255f2679dab31da5f89f58a6ebbba8b135cc123e4f9ae9797ec70d76597698a83611265d8f947d56b3a5f6f17eb9aea52b51320ab234934eacccb4fcb52fd226084fa3c274d759aac13ab327e929895d23682e309f35e92a0a627ccdd621575d5ca52cd0cd5589d912c32ad6a608c15d97e17f5d5ea52e5)
(br 147
(k 8 15 0x355290cf56d3b3cac64ec5fa5eab11a5f9ab5b4e95e33c8d54cb12f501a58b12f54d6084fa64c113e579ae55aa694ac4bd28e55b3d96454cd48459b05c616255dd5831825293e55c842bd62529566aafd4b5dd2471858acccb17a72b8eea35d291974154ce538ece2a6559c672a52b12f4d55f855982b32bcbf32d9a3360b31175b49f254ca51c6b1a49725270619e72963412e557b39693e4b953457abab699749a58b48d72be9260aacb931ccb38d9b2b)
(br 175
(k 7 14 0x529aa94956d71ae4f936559735b2c66b9054dcdc27cb9294c73554b4d86698e6a9829b35d572b26295a8e9b8cd2fd05a6a431b0e55e9566a962608b16697ee314d95ac28a879264f9566621154de7d7735d3f2be7a94a42b30b12ad822c56a2c59a2c54131c952d5f2949ca4f642cb0b124ce3a6a5253458ca5ca8aa7a4f6428d)
(k 8 18 0x56cbaa0b3715935563baaba5c9af2b2a62c2addd5915755333505b4855aa6b5aeab092ab1346b2304b557532395532a6cd575f3312b23e6c22e65da0aa0de4b53e4ccd66623e5059b981664bb31d5d5a4be98f59959734d15d52ef2334e3576b234572335f33d0d752e7aacc84a58cd2869a90ca4bd9964495719eabde458d642e6b327d67588bf5c9a3490b156e6e97afb298a82bc9f659c626d6652636b1162c333c2bc9f58ae45666eb4ca59a2ea57a36bb173505625099ad79084dd62b0a03696657947c30cbdb4abb412b28fc85cb6d)))))
(br 113
(br 144
(k 7 16 0x609773d5045dcecaa963370c1aa8fa92a0ca9a3658953236b597eba937559ba5e2c51ba4872d4d2fa091b395579ddb4a0a5e30cc12fe6ea48bb937672ed559e85d92ec1396768dbbc4da924f9625dab64dd494be3618258a92bb9dadc2b7492845596e2dcbf2aeb755a3955978a49ca84d56822ece528677270b14f4f251d3b46cb15ca5335)
(br 138
(k 7 11 0x555314a4bf33495166aa8cd98a6e94d242fd49b697a4bcbf27cbb2556e25e5d98e5fd554993cecaaace5f8952fc9149e76adac66695b57d6397d044c9720f29b508c11728dbbd7a678bd2ec9527d6f3d)
(k 8 21 0x33419e6a94a5ed8e8e33692aea57310b12e4a1254bf6099b372932f09b60cf460a9229acd526c73516e65887b3d5332c13b692483eaac3e9474c51ebb26c55acc5d9673b48828e959ec635990e5dd254d4d61ec116ee5589351625bb04e54a863cec56e8ea0a6a244c79db0456c9523e8e9aa829db957e58d530adaa775aaa0287b04e597856d2b4ed2250a52b311694ae46795b4ed6695881559ca2e51694ac59b271314152f4ae929aa7a254a3a4e9da6e5a55d9aac44c9265bafd2f155ae97aa4cf5822fd3117f354bd297285c90f4d69294ac59b1b236a98bed8cbf556825569254e7a304bb2ccbf1825fbbcb79893758e3e5d5672ccacace87555494c4285866099e65cf4cd958c12e4bb5644aa7a5fadd4905b4f557618913957eef9d8cd3333d94859e9265a9a952b69da82bf3364f09)))
(br 101
(k 8 16 0x12913b2552f4f49158c548aa53211324788fb6a7e454e54254b48456c5e5d93f7ba990f35c4f94a43d62948e54cded264c44c55376a1f2b4199e2c44e8b11786d49dec58b3d869b0ed52e421da94a8f1b2a65591e95acf4b43d375f15327dda27d7a4ecad921a3d4d62169a3a2a90a1eb15982256a9091eb12f49f05b4850f5893eb35d8405674b4ad9e52e53270bda1f79ae98e162c1b49caa48a3ac59a9489e9e52990cd4ba8c331e7e938bd334c12c4af2acc30809565e97676ad6c263a52b3a5a5719)
(br 149
(br 147
(k 7 16 0x2c6a3a76a99af4919f41534292a3a8298973535d86455fa4a829aa776351d535588d973151aa55a36c159ac41df16aa85cd9e7697aad982a3aacad8c7c1aec67ae6a3d5506212aebb501a98a3d94c119ea997ab5425674b19e8d9da8ad9c59851d66a9942ab2931b31e0208daccd7a4a62b18a828e912c48b285095594151d722e54163acd9ecd)
(br 89
(k 7 12 0x2ec619aa67976add744653a58a6a5c98e31d9ecd232b50bb608b926a87ac5296696b1b0cd60d59a4a7a94866d252f4f6be172b4b3494ac4955bc547685ed5d5d52e7aaa89ba0a524f54b19ecd0c652a556f09)
(k 8 17 0x1314d54d16e730875351c7f31c8313d948b4aaeb758e3e679294dc5895f6d2a64a89b4b8fe418954f66eb78a84e97b3d5245a4e52956e5eca4cfa583fc545a5373356eb6a97011369d1366bac6362dd492db012c45c9695266ea9c545cb3e1e4545c9aa9bcf52907f2d4af9bac49ea934b0b1a492a9ec3dde9aa32c307f334c38fac69495758dda334b7678d747cef0efa4a776312f4f4b9254a17795758d375312fa9ac6831ae2c4954bc5c9633d7784a8a19e8c19da6f7b58d36c38a95323e94a9267b0e962969adbc7f292a6a6a535499e9cc509366bd4c8aa7a8316e5a99b470d7b6a6ac38daaca489d2e5375a8b96085790e9d9375318e949759b972c38a887ad3532b29ea1ec38482d67b5326ac38d84a82e5de5babeb1566929dc55094d541b184896a63a6caf23628612c364c9aa5284d8c6195e4d90f5347e96bb)))
(br 141
(k 8 17 0x4840b159da6924154baa859d54cd5265290d1c0b324d9a60c04efa4aba8acbc486aa9488aadc59c9e933f0599766bc56aa908b32ecd7a49df3b2c654e4eaf8335226bac4bd8a8cd454b122a5aace7e9d8b72669a534cd9493f7697527e9dafd77310834d976131a9ae69bad894a2a58a6cbb6b8cd4541ad3b39aca49adcb5599535cc6b9773b15daaaf66bcbd4b77cf42767ab18ada7a792e57633652a4cd45b94935d5625e82d545d5678a99a82d254752d35b184070652535b1a6c3b97e52535c1935b1aed27370b7d54cd4f5635254b949552b74958d4b978b79f8d79d93f0bf2cc83ada1e6bade62535210cd80a4219b0143d21395365f9aeb71caa6a436d9b890936a6cdc4c53b43cb16b92135c9b9badd762c52935d492ee6ac3)
(k 7 16 0x26f15404cf1639baec5f9aead949576028f884a2a90a93371aaad8d71f35d7655adc2e53d5244f4b99baee2aaba961365b9cabb90db448562395095548f2763e23e9e97f092d54b39557306a09ca4dcab2e5872158d76ef21e55a42a4cd4619571915ba9c9c8aa3e4d6020b9ad97f2752c5cbbd3546576b3))))))
(br 119
(br 141
(br 91
(k 7 14 0x6394e4d8e645963630b543cc74d8872fd0f39d4c8aaaaa9a5e5f936831219c90a8e96a72906284992fcb143d36932528f8609b4c79789794b1f4552a24e7a2e6425f8c135d62b31ca8e84aed2c12f6964aa7a5885b5f8c14a4bd9785093644a5252cbc599365291a4bd2d3d14a956391d1129ca5258cbd3b90b8c6888312ae354e969e88324ce390962bb)
(br 85
(k 8 16 0xd324c244a1638915e9a28a9315da54639674dd3b276b3d7cd63051f394c720d0f4b2de4a96f5e98e499392f4af122b92cca9a6e9db05ab3d0bd254d126259a75aa2c69717aa72d44e67625a56c721c9920c5a90a4cb5e3e4f55147448ce5552e62a396532f26e52e76a4a523b5554d529526be97c844e97a949ca2e4b38a976bf24e539ae57c9d4dd5316c8b1fc137539394e6b9f4555824eb54c6908e525cd75985aa44e52ed26b1)
(k 8 15 0x21cbf2c4599825e94b4853d5d8bb5f96757d4f29c7293a5db8c4d94f53588ed254d1354bd2cc90a529eaec4ca429ea525a976bf176b14985e858d9d274857e63b8cd722c5ea4276a529eb4d0f3b07f5e98e21ca54849d2e46a93225641b55825a9ae72a9da614e4a93a638912e49952a42e35f86aae47d35cc12d4bf4d8ed048bb4e33047f29cf6bd18e8e9066bb55660a16994ebd27469ad4bf097294a75e9aab34988e9ca909aeb3090afcb326c8948b8d632f)))
(br 149
(br 105
(k 7 20 0x29c972646f1aa8aaac28527485da9f0224814c6530912f1549d562acd52632927aa3b8d3e24eab1c68aa5268a4e9f51af48aa3eaf26e4847d455568fad424253ab355718fe93a8e97a7650a522773951d0f5e9122262a1aaab8f93ab927a90a4e0ff2155aec84a729ea421465ca7a898a8c113e5590643946a1769478f850a7b2912150aac9b142b95d8a321d3ac3)
(br 93
(k 8 16 0xe351d2a9eaf4b10849225aaf4f94a85e94ad79ea42425394f4639ae7ca84a52d49d344892e54628d214ec3ec9c90b5d62ab0b126aa5a84b92b8771fc6724251a7a6f2bc29a5ae0d3b54d425c95e6e1cc5096a5891aab16252a7f2926cc16b82d6b2428f290946a5a9aa114251ae58e4a4c72e45598e4d972284b994c8450973094fe8ec318630c89344c14aa7a30c50ca450b8e4211a7c8f69f93a61a84d15189dabe3a91a9d4a48938d62b726ea38a9a2a734c444aac9d38d2a54d2938d624c67a30ce357cb190861cdcb749d469f)
(br 97
(k 8 20 0xc176b541423d916529471f44b1c9096a6095e438c176aac5a9829ccdc9c91a44ae4991091572176d1c2e4b53063eaaa624ccf45296a47d8247d724c9fc2bc44aad8251932224995089910eab27ca15cc54c18fa272ada76b9206aa9894254d834dc9bcbe2a4e53f4d53b8f8ac92b154fd4ba38c74ed474c5372e26aa6b559ea74849154fd394dcb9ac8a8c54aace53f978b2c2539a5a7a13bb6a96aaa84b990ca44dd4747d7297939a592a2134bb493d4bd4bab89d27c95294fe25ea5a84a5638c1a2c9f21e1e27c8d2e443a5255a76a190b8c15c872bca335d561565ed24999b97216ea32be521bcaf4de7ea593b38c5a8e24a9366b942ab2e451956a5a7a57ca6420af371379daae4ca74b926e43b8e1eb1)
(k 8 17 0x344c12e49497293ac4a396e64e6e6b91f14e8f96e6bc56c6122b48ff639ca96182689726aac4a9d2e4e6302e57b154a65e5553135c4e95ed59e88aaf4d13549d4aa4e7327a72aa2a4abeaaa5e8a8ff210af908972be728796e2c43d8de438875392e3faac9e92a90962b71212c56e2c49955abd821fc1bc874893949cfeab156af182b71222bc918aa7d0f5e8b71fc5b8fea12944856e9729d8ee313e21d533445792a5a939488febd355564b88725e7353d2758ce36385a92a6d214a99ccaf1826a98e9094ae35ba0c5c90e5880bf476092aab27ca531dc68b1622c6623e9ae35c6b96293d8cc63fa4222b3d48527255293989541a6c5c93223eb7355122f4d531dda1a250902c7264af2d53a12e43c54d549cd7588bd2e42c4835ecbcfe2dc9e9229b8979e4e524672a5a1e93af45bb1dc6a3))))
(br 147
(k 8 17 0x51a5e6abb52945451c7c48afc304d15597ebb0b4a529a96a90d1ce55594758ce597d2c5f8b52f4bf768e5948ab8f8224d38292abd172b10a52849493a7d8288f51d2aa48d65895351d7eab20a7c9625ca42a3a529f5dcec2fcaf26eb62fe965e98e122bf255211aaa8aba9aa434b297631464a89d304e55f848976c1395635355853ac5214dcd3132bf2424a9ca17a9098272a45624e89d5faac609625297a272914857e8710ec79d89ca2a94aad5105194e59982bd2ad299ca8e2f5cb5b1511833948a42abcecaa9cb4b0e5274c12c5576331e5ee3)
(br 151
(k 8 17 0xc32ad6326cc12cc8729cb914e94ab7390939b90e53c553f13958dda72a528fd2c84a724e6528fa7a2c46bc7d1d27d3d61cec2ac9b61d4b608539865f96e55936c11865fa76ae2acabd6c55d8d4b3f855b5421d564a8f6c12cc9313b4f8b64196634d6355a96bd13b29d5649afd220e555eb635ac655a96bd274b32dcbf5184eac65fced4b63951394d30f64d956c1272abcec305566396e619ca58d2e4217a61e7d572af6b26c09f2ae6ebd2dcc3cf8b72ac9f26cc3abd6c559865bd8e2ae3)
(br 159
(k 4 9 0x10f416bcb637a96c325c4ed86d3)
(br 157
(k 8 19 0x34c638c724d565286b52d6ebb0b95db0c2ac9331e8e699860ab2e56f9b98ea3b0cb116a53962b752d762dec32cd7b34dae4a4d372c846396f474b5394d758d862ea9a966955d9a630cd3908b72ec5da42c334e973904dd42a4983212751976845aaa9a96ea12ccb9112849ca5aa949924caaaa69ea6a4d5559ca763e39519136b509b9baa6c12e48fa75621f23e89acdcb496e9a9af1f4c542588b15f49d609724d93ec323f5318e6bacc9888926cb52dcbd254a1638b7398b52cd1e5893a935d830cd524c9f9bc849d4649ecc44f521415862ecb54996653c7da70f)
(k 7 23 0x16301ae5196aab355a7535ae7a4f6822d3479cab71f272a0c64a9aaf1d043caba3b8e7aa0c9454d392de1e55ab7352a72957cadd3ca8a8eab85d9465cc24d3a9ab609f4ca0ac328cbd13d535764ca2ab597e519362ae9c9ec9f2fc9358c9b71d4d5b2de1f374844a986518c1394bb2ccc72dcc39094728e7ca1cc71714868ec32de722429cb0da631c2666a4492154e722c4bd9887f26e6ec357e1f4b)))))))
(br 143
(br 105
(br 104
(k 7 16 0x11217240a3489538a71ac9dafd054c95e5a9424a4812e546b70894b9422ccbf469324ed4f2f2a697a8e33489414a32fc4be36458e66b5ba4c1fc895ba0a49a9493ac6177214cca32d67614e49c8515334b5404a3a9a3a4cc9c96a99d8c4cabc5994e9996b3b97aac9d)
(br 114
(k 6 12 0x5fd1ca30b34a6425197f3b1424c91294cbc479164b926578b324ca325caf7194b22d3b9b8af2ce525db3c52ca5a76a326e94b35329086b13aa350adc8088946c773348323d32c3)
(br 89
(k 7 13 0x2a71b4eca3929339156b8bb404ed276766a9ec59ca747676a389096aa751ea62a65ec15154e5212d4cd938996baac1b4cd4694a4293a8089aa7582272a5a7694c84a3295422a7092029d455394cadc4bd3f55e5612f95a7e9aa42b9276fa276a3aae9ca5f2b4d450c85c62149d6a90948652cf)
(br 69
(k 7 19 0x26e94cece311e115204f2c338c931fd4241515559725196e5fd4c9b8c32ed7235d399486b926bd23ca38fabb1fc2f9aeab28c102d72ec7f509564891ea52e4a72dcbf16e83a9893aacbf7194714e52aecb730d3955483a5c8493ac68eab6618aa932ab2e529476762ac9da3851c25213349d4546ba8e66aaca72dea72b)
(k 8 19 0x4fd3b295295ba84d53343356e5198652956b92fc9497255ad430d3355b049113935c51a5e91306765a859d225acbd314cd274ed4d8d9332d6960af49e8e2be5e61d2c619af330bb95e9330e8e9995597c6c24d42618a3a66a14b96e43d29519af3b909292e5334e49da44991865bb066a16e4a5692d68f4b4ec2d56e2d4b92bd871b9f85094a830be4754b47ab6122a1474eea38398fea16ba4cbf0d523ce348972af17eb721ea59068e9225aa8ea61863599e9706f18d5397986af09925caf2d4d6b72a6a395823d863f8d719d4b51d261ad6e67a84849c648a9576234a50fe51a84484b9424da9ca24bdace95a3a4ae8e2cf214265e0be89424829468f35ea69109713d125091ec12d556bd)))))
(br 153
(br 147
(k 7 14 0xb931cb317ee32f6485052fd8e37ab6304cd55d6356cb3a424e9826698f5118266d36565451558c9d305660b1a899ab4a42f92fc992e6a631ccd27563166a998f5130676ab17d7ca7257962909726898e2acaf7192b56c83141534b9baa0a9088f28cd5a5e3d772433b5d8a8a96a694b58ed6bb98d66cf)
(k 8 17 0x414c7275768dd446bcd49929a5ea0a908a99fc9592e6ba721c56a72982bd416a24e4e51ae9b9ca991825a9cabd2ed058c89c972bd19a729ae991734d17690a9f059ab0c58d574dd3935e3235e6a4842e4897c97a4a8abbe4bd1f2c73892b90d44545692bd63669394ea4260cd44e52e33fa752d63538b32eeae9a9ae9bc66d60b32fd8e5387c9c5ae5cd445a54e639af35a9aac6b9ca1565c982c711ad72b64e9724e4b938ddea2394cd30ca8be46b8d155da472a64c12e4a6ab6a8ce66a4fd674e4e54d6333b1ae729013947ca4272df54b416a2071ce4d75ea975d2a2a0abaf9186e58c8619c68dce52129ee5273519acbc4b98e519265d9569b92b394c72564b9869fa8c9329cbe9c66aaae4ad3f63acc95a6e63aacbb8c8639732b56d3b2ae63a42ab2ee6acf))
(br 97
(br 154
(k 7 12 0xc766cac51ed25ca9e396baa8ceca8972575514e8b14bc8313a41afdca31d9b1b094adf6733463cbe565f84e9ca5ca8d512fccd9d95b2545cafd2f336373917e6397213b6931cbb54676abcfc559292c4b94e63616e5c9630f35ce52ee7721)
(br 140
(k 6 11 0x1ab83a5cad370bad449958e5672cec9da0a4acbd5a982669314beba72c6c4e96a4ad5d2ac9d608b555caf28d2b2ccbd4c97339272669ca31cd54a656176b531e373f)
(br 91
(k 7 14 0x274bf2c49fa62f914258973210953350541b1c5fa9a2c4e594a0a4cacc2ed2a4593a529721aa3593a892c4b93189728c8d12eb12ea35a74809624293a87a8441ae50e3e5594e4b9a685097321334e52c6522725ad2c972ccd70fe66a0d0f4ccac9c8b172a2a52e42a9a3a1ac4ca544ac84b1958a5414b15db8c4758e2c50f958a12c4c1909292d5514e5097293952cbf4a67e4fd215c9333b)
(k 8 16 0x11240a948b284b92144ecab7c92a459029d2c47c962cd0bb5094a448851e48b5c8792acb94a4815892b24d9b2112a63ad45185094a5796279224b9908b15aaf42945d21d125a97a2748f4a562e514a4e8552bc5b4b39098428caa3095f152426d21285334639669d5092b3960246d0f1ca5da1f21275624853f4e4892ecb12a25fa75722032b2f49bb95328d0959598e5e9ca2c49390897aa71b106aba525055352e5e25d29a3caea27f))))
(br 141
(br 113
(k 7 13 0x30490aeccd17a90afc509824e9dac71ca9aa42395214d576598a5304bd2858f3b07c9ca5ea43475f99a4648d53d66112a5638fe931ca7c97a0c7474ee425d8952eca5a4282a7a9bd1d8e48656b7049d45195e9829a872e344ac856e2dd6666872966a7a45214d57e12ab72f49aa958f2f)
(br 93
(k 7 14 0x83087398546e7274d6a73b1f268a6a9b98e90a76a389d95ea3d453112a5caaa94a0a5897f2718335a9aac588892c6a61635339852caf90a84c141506b713b639633b94731ea61dd4720d6e93093a35194d676b3)
(k 8 17 0x915a4b51fc5465e5f96ef914e334b14f6e64655152e5f2b14d5bb442f522b48ff354849ea6b4714e44b1c7ca6a908d72a29ab1e5e31d3527b2b4868e831f22f4c19aa424d5a2304b71fd1629cb7151b190e6b14d8e12f51c95b190ec741a4c5e9f2908a719a90a0cbf35d6e4bd3d4a53ba88aaa96a6cc5474ee4e54569484d79ad4c689726399a1519d9ec2457a6399a68a4c5392e3e4d1639ae9aaad1a3e4b1334c7296a896a9498f2f1aa58aa33b12e9aa76a398e6baae321cc51e9e31cd151ec651cd1bbaa6931bc31cd1b1a8e1ccb553ea6ab35cfe2fc2746fa99aa5f891305623faae4e07d84a329c93a5354b4fd534ed2f4ab04a53e44ee429794a9490982a84205354e5825e9055094ad113a9099ab920a94ac44f4734bcb1609ca4ea2a9ca656eb3)))
(br 149
(br 93
(k 7 17 0x1510b1b9c9ca88b1484b993d4d194d415358eea90e3e4e6ba527198e0d76aa5263972a324f5338d0e0be519c6a68439465fa9ac72726aa735c53a3250ac6c75584855652c9cd737cec2c4d54d6a629727484c771967470ab51a52b19c65653d52c7c9125ac844e916b14a6a625258d4ce3a3adc55a4e18ea3b5a76a39274ec7731d66cf)
(br 89
(k 7 12 0x54ce331d474a46f06f46a6a8ccbc6a8d1334b12751a5452731cfe334c74e66a1fd392d4c74a632ab0a3a794bb19ae13a60ac6d513ab1b1ce327f299d9274a4d722a93d3e8e43d2124e6bd945199a589cc909624ea1eacd3ea6b71726a96a639569491913a6a97271c9d4731845c8495274b1a9e9da8cb13356ecf)
(br 81
(k 7 17 0x2f497334c714b5e98e66cbc2f4892c54baba4e63a764bb3ca7a96b3aae5bd6755e5ea9a7612b3b4badc5e9aa67aa66884caaacf2c45893a4cad553344588fabd16244b54b9938a1254812f45a92a80902d122d6e20cb93548916ad1439211aa48973094b88d142b7344c1a96a9a76a6903274d519638b72d4cd2c5aeab)
(k 8 19 0x19a28e4cc9d354659ea99194d65eaf0c11fd4252b1c18d511ed57b39094e47fa593951e7a4e65e604632952a10e9395e39a529da84c0a564248562b70c74753b18ea28ca6a2f4c117c80a6ac7938a615463539276b8fe5b8c735d09485159785791639adeb74653510e3991773306adaa252aaaab8a6e0ed662e8f27418c1a9aaaa3b274d55731c52d6ea8a6a8ccbc9aa322c5555464f6b16ea8a6a8ca4f3bb18bd58cd5404b1aae5aa9690adc298c69da3a57906a5ac75117a669aa172b121d2139895484b1334a60fb2141c9c9396e4c99a5a962d719a63cd6a60b94ecb193a329ab3ccd12a40a2a90adc7f3040fe97c853948889565192dd828aaf5c6ab))))
(br 173
(k 5 10 0x12126e53a0ab1d445dc872aea7272a64e9ca9fadc72c653511ab3)
(br 165
(k 7 14 0x872accf4dc8e96290adc72a424658e9b96e932bb6306397ed3dce4e9b909305212c51d5bd4c9399eb32429ea529ba7628e67be4cd2e6729798e21c90aacb6cbd1a3f8e52ecc109d7c97a2aaa1265cb39031d1cc154d2f57a77215b8e52c4ab574f98c85f9825e99a9098e5b96747121336a6ab1f2aeace55a42cf1f263a4272cee4ee3)
(br 169
(k 8 21 0x4391e5397f732d4a12e58e588ab4a53d6b8d729c875ceee9ba0a8ed445ddaa6085dd2a588de6bdccc15e9733050e1735111e5190eaac24c158d57270db351094a90e7298231cd54a64258adc468de93acc2765dadd8e7299a11641a4d2f2ec5dcec9ba8eab1562c5762ecb99dade4226ebd26463a4272976b78a85eafc2c5765f932b71825998d5749aa53551aa5fd1e42ab16ec68c7aa9518eac62ddcb3b3364e31cbda4e1ee3)
(k 8 17 0x16293a6a59b3cbb176b72128aaac5598f2f1194d58e4fd351aabed75559392753a6e5b868b1d292e5374646f08f29cd7b9a1c63a6ecf18e94adc2dd1949d354856f2fd8eab5182ac9d51cb57c877254a123cb5639ca8ed4463a7eb71cb190db35499274756d465514d4e53e53fb18934a46f33d66063a349d7c9ca8aa3a504cd9cd4413b39255512ed8e2652f2fd292c5cab7146589825d98e18f517c8cd16ebf72c9d192a23055133673350509565b982bba8860aecb1ae8baa6aaed458749e8eacc85c73b)))))))))
(br 147
(br 135
(br 113
(k 7 17 0x4dc8499294e5176508bfada96bd31c2fd7a2f4d3728bd355664d8c7a5853af5972f4ac9a99a4e9469094b12a5194e5293226c9522d624ed25354844e49956d4dc186b1bc7fafcad66658aaa929aa5739485155e8276b645a56a5acc9b5c897d8c5c93b4b4ad8ecf)
(k 8 16 0x2c49f33c59a435b10ebf1aa47b5c5554d5e9726884f972b6d44cf908bf406929acdc356e6a9ab62c539294bd3565e2be356a75b26cadced3e07f3dacf4b13a3ea6d4d4ec3da775b6795b0a9dd69e82a6e9f07f56d669b93ecf5dccc355315397a405152ed6614e5dd4d335f9336b89fb38bb5249d27ccd2426697635add339b84bd353356690a6f3b67b4c5a8cf335215b97a5c851ced375254b34d3310e5b93e679627d0b15b9726793ea11215954ba99a75516e63a66d7296a69a7315d83eb3c4e521afb541aa7bafae44d5214e59f8353457d4d6791ac7151405aa63cec172d54f94f52d6f5359cac276b34849da429f4ad62454a35ea6e4d4a49ca9aa436126690cdd9ecb))
(br 113
(k 7 14 0x5454953c8e9cabbd2c9ca96a4a6a95166bf2c431cb75f9624d4c72ce974717e588bf5e9ca9a843afef6598b3394bd2ed6e2554b14abf63ceccd0a8a8e4e55e5096691305155e9ca3942cd225bd44adaeab9ce5f29a8a53045094a4aadcbf2f58f2f)
(k 8 18 0x689cb5b4ac35e562feb6ab0a7b98d60d6bd4d4c76b9671fe6e2a6a735d47958d729d974bc35d4f5351d364398c5b84396e82a5ea71628296e97a6c5e96ad70952f4d135ea645afd56730a7224c75b94a4e9da3f85cc89a79aeadc0529454ed262aacad56831569d835c8f4d5225a98eab0d741add2a3c90e2beb74fd3b51c8f1566bd4d6256d378281ecc7b9cec344e5a998eab5faec2c6a60e53f887538e5add4c689ca9a98f2f4ec53d5b52d2ba9d1d56cb0489a250aac9951e022a6a69a29aaae0a042b04a125602ab6aa525e86f1729a93a4a499729822459aab5884692a4ccbca3a5e9fac62a0b5455514a57f55a9c638abbfd1e765a5291830117f152c44acb9414fe9d33453a2a6d31d6e2c576b30b77c972609965e93b29ca390eab26e59ade96276f92dcbd5f84291a4ec04b7668d1828f92d4913b65ed3)))
(br 149
(br 141
(br 97
(k 8 17 0x155534b752c4398e29ae3b39af6b23254587142c5936b3add1935f073f27aaa96d9099a1aea4a54b14f4cdb2a3a2c501394cd5b69a1376d34d19b58c1394cd9acdca8a334f1ca4a99a20d212db551629ea43373354b4d8952c45c96259a53213356e2ff754a54d60ca6d9c90963551625d643373343e4b931eaa2d54259acf4ba889d394cd9a88335da615e99d9cb133633472425a8b1b499a31cb55a567a58d731cb787866ace58ade9f531664c89d3365231c7f8a8b31a65992abd465da43d3751d4b464a496751808e52d4a497294c850f5884394aa5a6f0f48452b1dc72f)
(br 91
(k 8 16 0x2aa2c54b3353626d7b0e635d56b543e5e1acfe63d8c2c4a131ec6bb22c16caf22cb921e45a9cc74d839d7d4f5dd4ca5d1c9790e578c71fe9ea394729c892853621d555cd534853d307475da0cadabe20e8e57d3727a4394f2f2f747d995e3349e99b47c5921335aed31295eccd454da8794b3fa9e5c6426392158d4f296b399a58a429baf90f58cd726d4fa98d998ec5abea9a6c5899ad71624ed3e8eb30c7af8e52cd4731d4fa5a6e51cc74aa7a4553954452b1c959796215e4a94259d1e42e3)
(k 8 18 0xd7354c728e63866a9d4735cc73dacc529663f8bd334f663b8c5796271b2c51d5ecf9aed30a3af4b12e4cd296af99aaf25c48519a3b2cc7718afd547d2d4b15d9366bae61725d99af91dce515e5daf5a6142b39ae2f4d769d1ea687166aaa5e2c466a8549297310d31fce6a5acd554843e6aa989421cd4b59ac690cbd4e34d35106b19675fc3899a96a9a6c4e5a6a9b0687266a9abcaaaa2a9a432fb38954855521ccd4bd8e2428cac5ae08d1fd554854e63acf5f18eb1cbc870484fea72bcc7af9af53a79492c75553c90a9ea4aab5f151464c7b19a72f9b8a8a6b530d52c4b5335365ea9e265aeb30a15e9ca689666b99ad306bda4b95251958a4266cce8eab)))
(br 91
(k 8 19 0x3348725e60a4221ca3486aa5c8a321d4266a9c66a0c4bd3b310c6cd9ac9b902d71323b51553c52cecb15c8ed404b16a88b101254b1336ba40a9cd753ca78816bd6ea6638b931c8131663ced9eb30cf5c98ea9a6cb89320892c481554c65ca9a4190e4c9426b0feb3132d7c18b326c87a9831942a8872e0cb9aa9ad7f53cd72ce76c31422849b344b19b98213ec1294b16a84f92ac13e454c774a9f2b12853a2858ebb)
(br 169
(k 7 13 0xaed45354faf4c7334c11aa5a99a5c89f5eb4c509361f4a126d3ebb09ab54b531ca13049b34d7699b5c4fa7637ace1629f539ae63acc286a221d3731e6a418c74d9662cca690ea12d5334d4c12a2b1265aec3)
(br 157
(k 6 14 0x4dccf31c4dc50b1cb9519372c5aebb172a6aae11b51465359b850a9a8d4d51963827d42a6aaa5dcdd31176c74d9962ecb1265aec31829b8bb2f4a36a972619aed314e0ef8b679864b9ae33d8eb3)
(br 97
(k 7 18 0x1c74b0d67192e4d967571c6a5a7298a669aa9b671623354f38d19555494c53526eae21f0e4e54d175334b135d2555485359b8cf38d514cece2349b53d314d58e6bdacb78b35c86b28cb36a8cf22a992f66e6b84da6a8c94acf2f58e21cc72953771cbc2ec8ca9a9a95cd6509196588338cb92c4a14b8534d76752d0e294a314652a354d4d519638c7599194d4b1265af83)
(k 8 19 0xed2e4d50b15eb8c4e96a51a4266b4c2427353aeccb31c9b0b13b453ae4d535cc7599a613e1ec6353af49d2c4cd304378c6a5accc771cbc5c99a122bd424852c49d3353e354a538cbd2e5a60914bd7a66b8d464b98e4593617a84b8d7334cc718c9b5d9ae870c75996729cc771a96304cd31d0f83146a598e53897ae4b129ec62f8c5a92a6ab645c64b91fd5731d666584bdc66aaccb51329794eb94dda65d96729cb11194bc774f94eb934c59ca72c5c65aa8cc72aebb43869a664fae49731c62d335ca021dca52972f63acd36cf))))))
(br 153
(br 141
(br 155
(k 6 14 0xf94842f671a6269dae92bba9ea89513e69a394f9534a131d21a3b0c2ce639774956ed6a78e5344a8c868eab16755a7f5f)
(k 8 15 0x2bf6731cafd3c538cb63b163d97e4fd3db39c615f334bf59d268d2cf19a7cecb093b4fce54d6323446acd49caf67a20272d9c97a48afa94d52f58e09c93293af91da88e52c632b338e9f2f29e6994f4fd2e47501394d3292a8a9ec1aa70fb3887d9d3f2334f63b0c544d35997e8e88caa36756d4e202b34752e46573639314652f262a8d9d5b486be090d7d3b59a9c5cd663891250a62c72a2b288f2fc8eacccbafd9cafa0a63acf53a7aac30c105b6de6d37f06197b6d4d55134ed2414bd87d9c82e2e922f37f17a5f96231cbd3955617ba5619ab67149396daaeacb8b8c866d6582861c8549b49f351242b39f35f0979865dd757a729f319a7d1c5993669887a6c4f6435134d3546586485514a49a9a7730d3a4d1c46d3c66c6556d7))
(br 107
(k 5 12 0xd549acca332c8aaec1a6b6a6b4d4bd36464d34d6765e9965da2ac3)
(br 155
(k 5 9 0xa4b1c5459e304b15454d61b94d129a9eaa2f91a6a8a0b53)
(br 173
(k 6 12 0xcb52d397ca64d54145992e6592669af47caf6394e3b392e49d7c0fe49accd32ecee0a75e92ee35bcb9356cecf232af9ab3b2ef53)
(k 8 21 0x12fb3a9aa3817d9e97abe47b1c67a8f6725d36bf84d9ab671512f4d5b3cbd832ce5ccc7415374729f1633cd50b93559f67a5acc508cf5cabe58858aa2cf72a6a6085094acf2e4d52c4bd306f631cbd306d6136b31fcb925cc72f696e3058a74e331cbd9783faa24bd314653a8aac4c7304bd4f8bd14eb367b2c53505639ca5e97717b2f2964d8994554d60c8f47136468cf23c8d25632c725d661674765b0c1c7474f8d367986bb093978bd394b961afc30d477196b52d5fb3d4c5398e31c23c9f3452e23ca54bd8eb334c18f1933cd359a9ee631d194d57e16267986cb2fefea9cec59b065f882a62598b1306be9f6589a982588c14d68e9f5da965dd4717763d2c9f32cbb6191928515575313049aabab32c29896663b2caea6a7298ec39d8a3aeca759d8b4eea74f)))))
(br 113
(br 141
(br 91
(k 7 14 0xa14392a5fa5216d2958b945258272af4264bf9ca62f92d21828296250da68e3966f3529629682d7cb39ca529aa7a394bb9b9fc395662f5150fe58b971b2f26e98a525e94b405472974f4386093a41ae4bd1f2a14a4a597a7a829374f5352f53b2952f4ab1c3951d2c6aaa8a9216355524e5978a7ab6a4b04b9285559ca6a9e95517a57d3d492c4e5948bd2cd299d94f31d7721)
(k 8 20 0xaac8426e928ca42a7ce4142bd6098e668b190cd42cda69acf45f9825099a3057a63cdc09bb4c8d529624eafca126cb92edf232cbf2eca75e82357e66a7b471369353d663343068e9bda66a4dc46d3e420e5469369aa94bd63cec1235129d311675f8aaa629ea454f5794f5d4d4c14557a0b3a9ebf2cebd48d446993a2649d2557e9a937397c857af53532cc126ccd17ab92844899a38aba4da6ab19089aaf4b1728cd13657ac69dd9c5729c8ca6a909a64dd1d4f598244a1a887f26eba72a6aa514a9aa32bd63cbc5b4cd94a720a190d54cd9aa7a1ca5b31e3252555484a1292b29195268f3528f3d4c61e26aa8d9c9089d9ad54c71f29aa85319b8bd4d4e52aa9bc84275725e94a4d542c7978e52cc909667cd469ec3))
(k 8 16 0xd3464bd19a82cd498a6b3d186c19312868eb5cdc182cb62e8eb5abf4f13531d964d9672f2ee31ec64d84dd4258973210bd9aa6f194944c97b3161921465254c4ae9514e66a90d1d0e485251624ccc4a49ca98962aea4b192724c97335678871499ca4a9ab3d4faf8cb17a631866597b8f1725f9825e986c71574d8fe31d6326c7f49986b397d2c455635454b97a8ea785ecc53d1199c982304bd59cbe9217b4b14b51d7a58cbd4f728c12fe6e4dca89a64d9672f4f469d1d4f90d6c53e72728a3cf54f90a2a928a88bd254b953ccd4f98658937214966e5a5494e4b9284999a98b1a64ddac43986a3aae9babf4b28e9bd6e5f53))
(br 141
(br 155
(k 8 16 0xab31cd110997a8ef9395352ec5ed635255559d6b57d560c6ab2fc9b4865e731ae8298e3453535ce531d3626c8b3989e96a828fe63d8d76b7115294772ecfe8c96e26cab4ed192dc5d91e98a2a5bd258e4f426d6f152750116a66ac45baeda22dcb1464cd2ceaa91f517c9471515848b3e68e9e96eb12725bbb4bb90951335219aa4c35cbb2e4769ae80d9d8ead8cd59d4b2fc28eadded365256e98ac4bb20319728952fc72aa2b1335f235d1d4e4a3ab66b9cab1147a896ebb9089093a669cab1172bb9ab0c405f2454bb5e9012f5152edca14eb72f4bb688bd2e4bb14bbba765dadc5db0ceed31265d9162425d92f77699ae4551d35ce52a28ca6a69aed873f)
(br 167
(k 8 17 0x1391da9ea2b3b2aa8acbc68a93292b694aaa97c84b9a2a4e9f25ea529097356c83539216b98e2c4f94e4b92648aa42d731d862c52121266a428e955536733d1ae4153d24cbf5ed1c5f93a7299a58ca4aaad315599212c45cd3f9092aa5ac6a75dadc4a483a3a5e508978b95255d43e8f2131c3f96ef9618c32e4f92f4d709331e5e9e986559292ef266b9fc9ca52b74fd664bcb4d1d0fb196b18ebb96e6bceee751276a5a625b92951cb4a421fc953358ea714f6723d563b4b14a458cc4bb4ed4765876a2b3b4a476cbc4bd2655a8e7f2724a53bd39153057a3b549b9add675f059ac6d731ea21865bb1cbd39672524babe4e59d8aea72ed98a524ecc356e7f19)
(br 107
(k 7 14 0x82d24599a755544c748414258d56432909941551a4ce53d1caa8a4294a7266cd494a6a669631926a525190b35d8d353cf5013b676adc3c6996e8a94e588912c55116294acea61625aaccd34a69222ab734d29575477282b69ba4ac5733b6422ccc36392929294af494b1ce58c9219acbca98e66982d519418e658aec9095ed31da8a99a90962b35b88916e5e91a9aa32b123258aed873f)
(br 185
(k 8 20 0x43c3d89e9128c91e934558e538c74390f5f987b7acf3b2629a8c759d6f9dd7c4da6a9e91613d2c4cd464e5404c7bbcfd6359c31d019fd7c53ced662a69dc053d5f976b726290a6a405515bd212ee76ab0d5598b75558e9a9965e95d3356219a9ea3463a6c4e53f5998eb7293198088cad4b92dc5556e3faccbd166c7485da2f4c78acbca985b92f395ed215dd35af826d214d56620ea6bde5d635de5e0bbd9add6b61e7f5b)
(br 173
(k 8 17 0x354ed14e5793f4dadcb1087d9cafa1eb74d8699cb67b58d3bb93560ca11f26ab4e8e9313dbb8b1106a3a1eb74d95e67caf2629b5fd4cbd10e8b0b543d6e121256a6b753854c8b43d1d7ebb05a8fe87d9c9729d4b4fd266989f91693a39314bd3f2eec3d1ea6cb09ba394e4b8af0ee9b49816ed236a424b9394c61e9b1cd6eb3147698b729cbf1365e97f472790952453acf314d45bcbcb6a6b47a99064592f12f4d529a392e4856e9b59aac544e54654b4d65e20b394bc87cf4aecd68f63292a592e5e9ca9aa422028ace555232a4ca53d48535a39214d529464e52c48ca6b479f84ad1d76c3)
(br 191
(k 8 20 0x2cebbd4c659db3b17eb38bad56dac39a666a0aa5ac25545f9a666a0b49a8a425456d948b9264f94a4e512965c84b48b15a6a28299b499a8b34850554e725b459986d324266cd67b4728e9a9679da52b1c65312524d463a2abdcc6a61cb014a5212fc5d6a7679d81976749e0cd30b3d56769c95eb3a3d7c32d2652519414ed3553d2f5a661cbf2aab3e0c41521529aa5ea2a76b4e76555314ec34d35bb95ecba989b598bf2ccc72ed873f)
(br 179
(k 8 17 0x4bd0f4eca3a7a98a2a31cb7c1afc808a39da4996ef93444bd3b5bb954ed322c224f960cbf4da765791e69aacd186998e459d49a9266991691394489167298ebf43d375315155a320c6aba3a1f630af62d0154f2e354bd454b1a394e18f51233472a28c93da3d8c9aa8e76d7c646c698aee5aabe1dd3657d4d2627b7762d634bd5f0f6a99269b1cd6e27ae3a525ed1c734bca8a324d53da3d8d560ba9cac65a98d58cb58cd1d532ea9096b5f16e909474053d53b4e760d39dadc912325a9365ba4e7eb31624d8f92be90bb433a1eb14995f4045e9f39328f530cd7c8e54f54a6097a4eb4d0e4053554497966a995e54c6b9dd7cb1aa6698d357d674755b2c39562396021ca9b234972dc72a0243d215897b4716272a02949fd664a50f4e4ed4f4a8c05314d596c3)
(k 5 9 0xbda393ad32c469abe9e8b12aa59a72f94668e9315e53966b1cbc3e53f4868ec3))))))))
(br 101
(k 6 13 0x162465869d186afa3c2c4cf618cf30ecf3713e6188cd44a8a3d09b09354e96d0c333e427ca92b1d45192a3359bcec2ed2f3e66e4eb4c1a26696b3d3045db17472cd159d93ac7)
(br 165
(k 5 10 0xbb13547501a98b7485351429891ec754d873729c2dd2623d874f1266794f33d86b3)
(k 8 20 0x494b314e59d9c4ea0260ef61dca735d4d406d627cb717a5c93aa6b0c272a15eb5cbf5d937371664dcbc296429aa628c827c93a8936679825ba8f214c5354666e54c8f1ecbb26c9325e98dcc27cb7136cf908ed8e9758ca5e45663376982944f9c6a2295a7214c5194d47c8a89635955e429aaa69b1f2465ca9aa42bf619514045ea32ed31d151514d53d524b79096a8a89b60aec2f4992d4b776a2a53976d36b8464d324d4e232bb638cf51cbf28ec35b8934bdccd7599214249d0459aad729c9f90d449098e4eadd314d5192629aa3213f2123466a024ecd5314651e1ca4edec8b54d7ec31214d49d46a628c89d4d51961ace9f3b09f3545f946bd534999b89b35e5e5dcd754d3726e4d97226ea15e4d769967210d5575a731466775b))))))))))))))
(br 138
(br 139
(br 94
(br 91
(k 6 11 0x109344c14848d9563fa824591b6088b5057290acc5089f6889f25582bb09326582948509fd3f48572e3)
(br 70
(k 7 13 0x154792466b83aab4972bc8b6185695e6f28b235d849155561e52665ac4287593c9125848956c52461c6ad2ad515899488915a5dca5421169f95f614ec61956ad4957321091d047956923256c22cccf4ad3309)
(br 119
(k 6 14 0x1c6224a191aacbb2644ac972ace3aca928d93217661cccab4ad1b26563310c324d762ac995792f290975596661ae4525295da8291932d11594a4c3252bb9593d5263709)
(k 8 16 0x1291568d932126bb2ae52b128294b442ece358e828d8c7176719572113e4995e4a9623ccc6b2c10bf265c68d89146d56b91c65248999949226464c823c79a1d654946c958478f359a1ac460a66621162b49327d762cd2323d3d55d0c3e92a4492699a062874991ac4448e33ca864238d3312624d8623d5b41cbf5592b13f4362566b194897aac26562c32cc18659a2c5691238a4aaba1c857215a4fb0c47a52ab182b327a43aee12213032ec59c6c25e6b17c83559664ccada27f15b3f93248541425292429e906848b942529599095f9aeab91884afcd72524cace361cd234a50921294a0c94a12d72628da1294acd765a4712468db4489182994a491c2596426560c4d0523285122ac95a4b04994a42aca190ae5c727))))
(br 118
(br 144
(k 7 14 0x13b21d2356aec1574349d5acb14556c0cb32dc2bcbb27c8e976aba18abaf9de23aab9396ec1112b0a4569055a6d1f2cc8ea1e57936bf819ae169a99699bac3431228d5152765827c9b99a77372cd5f43d7613e879766bd25619196eb11276789f21ce32ad27609ae5b94338d2f2de52a1)
(k 8 16 0xb16248d5855d1b5712542569fa4e9db04cb4b5ee4fd274ed2d5f8aacacbf4fd2d586b29792b0912731d372fd821aeb12052b137515532e56254d454dd8248d33566c3432575f17691a56ef0b15d997272ddb3490cb2cd5f3bc7f2dcbf4c8ab2049f276a1a92afbdc499365ba123c91d51d334cafc2c9363495d4ca66264f35928677a4e5bcbd82099aeae2c150843a3a586b3433bd272dc2651da1a4e7796ebf2072f6c8565494ed77334ad1b15d0c7492ce8650d3393b2c32cbfa1c0c8158cc4448991b24e8c259902a4d84796b5723dd375c54329))
(br 103
(br 91
(k 5 8 0xb1424d91324246696329599772b11f5591f4257723132949724ea12e3)
(br 147
(k 6 15 0x1414240ab2ec83b1a8f414756b4a5673308ea42be9b34351533a3ad694b2c2acbb9490922ee665c8c5ca4694a3ae3292a29728e9c684afb2b)
(k 8 18 0x908d672aac689c41a479a48816c972918b4a56aaa46ab2ecc332cb3ac9232045d99671a0ac46c8e2ac9622c5731d102459724e9a2508cb25cc32cd6329040b66b2a096268972949c69909ed0d628e8b1205378097210f48eb2b8ac642564af246b92c4cb1632c57665b6501a08c348c2ee86b32872b162cb0795cb8e5284a34839764a4d94065617290a3a3649d39652688204b54cd8681a3d0758a46ab18691aec5c8ab2ed55589a25f5558e92f3de5291cae867f14266969495715851d09998d6447559a1d2481159a1ccc2068741588a19666190299ac642265a226671ad7215c8b124c5897659ccc689629bcac564c32acad27562cb099494ad20d1d5cb8e521c729506129b)))
(br 91
(br 88
(k 7 17 0x15f2bd372525b13a5aa6c4a4d63e9124aa2c6ba86224b9aaa7f3b137364c6aa9725a55f4dc9794945274b92d2afca5672b1b25ca564e8e535d2b9488b1cca1234992e49d3443f93a459332959c8c8ea6216b01a486924c99b49a213701449722d46bb0c57c9351c7d28571494b9264d1a2ad2b394850acdb31b141a286cced2b9bac25255991872cac6bc8e52524893652948e364a53abb)
(k 8 17 0xa2ac2404c14eb0c9893d394956093b5fb8c409422ad3d39583232e422e12609b25ca4256cb9484ab364aa92a72b05c61c64098c9b97e8f8c171d5471cfcab27eb335e7635c5588b2ad32c128e569ae4f9429eb646088d2bd7321919a3410a16caed1b095a6455ad438ab4bb6c8cd448e348c274971ec9b5fa5e8db0c7b932b34ad721aeaacbcbb3dd421ee50a5f1b2cd4148c9f0a17baeda21ee57a84394ad61ae4d190ca42b4d7448e234895ab5b2106d92024dafd324ec6caaaa49124f4e54c92ae31126ca6ea4cacbb13231e924f5b31b60860b8c9fa3eaa9333b46d2b5c89b2932b242bb2cda31d))
(br 148
(k 7 14 0x9913246b6426c9940a462866caab61ac88da568197ae43c99a46cef4ad555c65ea112d5155a9288124aaf95f2b46d43224cb2d68e1fc9b3bd26256599cb5f0feb6a82b0d0c99bbe46b1286ada7e9989b7293e5d943a39333955a91893286b095f235888d2bdb220523234a3a7e57d8446ab54321)
(br 142
(k 7 13 0x4dcf224d12ad16f57cad0ee72a7b61ac94358692b114312f5a91640a6caf2360299242b2821d56b0d0c4ad129bac89b2864dcc458d053250e92c12365652f4f4af2d49ea644cac68646b64141524894da0499a7e8d4ee4258932b92922e642ef)
(br 88
(k 8 18 0x40561394892e6caa0d1c75282ac97457d55aca825ca04ad8b35597695a364c5015a555224e548cb912356d1622d23554aad4d3d1232251eb093a4cb9556958ab5d9735908f21c9d55499225564992a2aa9bac37b59523224934597741a19fc2e481aca822b561264798085dd0ce515a3aa028797672d657190a344c94744947a48a14947522493a0898a3c4c6ca468ea9dac9314ad011e549225021965a91249a3cbd91281909729b11e4a9364c9334ae621612d545acd0d3390972ef)
(k 8 16 0x2acd756d214cc5691e5f92a12a5fa42ab22cc65cd0ca129280912508bf5ca6c5555a206024bd23405254cd422ab4357e42095204cd4852fa1a85b24848148d728d17225eab26c95285092e502ef11f4ce024cd82b093d5fd535a6625c8d92d56958c5ccce822575913d335565689520e824797f432e56d46cfe2b4b32fc852d472b04a10b522ce580a6223c9f2052b2ace560d64b94d8919b3410793949dacc04b9468cd4bd33257090ab27533accc5de99))))))))
(br 118
(br 88
(k 8 21 0xab22c972d47d284952629d03e95ac14793143d3a6923426d27408ab2f53b49c9b2be4b9365796a5d96e950d27d19630ca332cb7249768d909034ee6349069309224eda427d4940d2b48ebe4594748ee240c8b28847ce68b2cc9549e7643831b0c9f21c59a4f3b478959866321c468e293ced021164889b60c0c5dbbd2755b64a3a5e98ab24789b49ca4c0c40d27a4a067625c9f18640ced2f5e8ef4385ed24879193a790d91e55d204bd626631b20654d13515252be6bd06422a66b8c327cbd35ccb4795721ac850d0f619966b97b21a48792d6d25ba36892928d865a76592dc959897a99087b0c9f2ee6665a2695843b0cbb27ccb2cc22d25526c2bd2664627489a3f379d8959772350ccb4cd3b559514fcb0a7f4748d694ee37190ab2864652559819762865bd26564f9668d85d956ef2cc9927c28cf2599224caf632b9)
(br 144
(k 8 19 0x32d3f276949e4ab2bc5e6464d91e2bd9e10347ca28d439032cc8f498cb23d294f91f2256e0a37522d2755ab4204894d95e4b8409363f99645ab44da9caf2ccbb49849ab4972bca71c57a1663a9cc4d97665a3c3c8e23a99447a2443a04c74f865a7e4e22671a14b522671a256e0a3d4e8699a6f03287233bd2b47c6c947475132755b04282a2e2512b08b6ac34326cef9ca44a2a82468bd33d3f35c879af3b5055f5854728e236768f0b2abac8c30ea289169d90e732768f16e5daac816c833c7facd4ce32f2814dcf22a643b4d27234b72cce31af410bd4ec8747d1cab586d230d2b05b6d29ba82a8d0e267ba5634cadaa74191891db4bdabab48998695a479d1df2f06bb0dde979237b85dd0d3389d8652a1)
(br 96
(k 8 17 0x51c9f3bcb913181a1e8fa3647c8fd66769393f46d1f4ed2b49e3a24a9dacf032871f49e828748c92a3e93a865b8a4a63474e6568d9271de93a874114392ce64634d432f676f705e936d6b32bcaba991c64e98f59366624ad47286919a6afa77455652d84959a885ca4f832aa93d7d3b2f68224c990ee4dd3158551a9af49b9ccbc0e33b22c9b81a465d96631c9b3bd272e55626c7f49c4e64697bbd325bafc4fd272f496cbc5ecee12474bb159c19534dd3f49ebe9f24cae90eb716f714ec50902625124cd2facaf68212d4fa76b92dd1d5c6a313)
(br 80
(k 7 16 0x9525a93a6e8da8ab08b3256465165e9d97b090bd9d8bd2ce5eacd4459a6e93a5e778a8b0e062ddb248d275457b410c333cbd979b3310c348dde3667e5557d605315655195ae22a2ad11348c9236d84995eca421d25a08752343caa2818497a1025ed85254ae52146879b4b51d532b9)
(br 92
(k 8 16 0x11924749514a4a5b2913a4c95a5e877a0663e148cd744c91ebd3896315394d54ad17f4743d1d40d84184714d9162aca3a182349b5f9ee51aacbb778c328cb7639672ec8d1c4ab4f88d184ab5984b7228eaea351c4a3c943093e55ab502154591846923c8725c8915a815ed040c72acb3949670a1e519aea924246114e4f9e4975e86458667ab5250e2929543f8cf2da7651a3a879e4b540d445695d1b48d20456af6125445ea7663d06324c84ad3b46dee48d462334146caf1449997af67291)
(k 8 15 0x71097a3293996c72dcaba0ab430d2f24d5a812f44bd2d8ca525ea3a17f712f479424e22f52f27c4ecf64fa5f1926d02232ad2d4bd2fc4e97a4ad5d8caab2f2869dd651d98a6551262156b092a490da4aa5f391c449862468c74092aad15a9911ba392b32d1b97a762ba55a728dc66461564fafb412653193af6129113e5589321c9f2dcab56884a32aca52ad388611c4254c2a4a52adb090346c8193eacab6621c52746cef408a34bc55a5e95488711de5ba37312442ad3b5fa0532d9))))))
(br 142
(br 94
(br 96
(k 7 16 0x41d1b44d412aa8daca4ca46276a395691dd56520689ad691957619c961112b0c8444d0531ac8aca770f4ad2346e9343048cb5584abb5ce52f15671d6686710fe8d898d4d1b31cab5848dd1cced06725d53d506b2a4d444f898d4d334f5562d4b325c8711e9ba7cab9c90743d1ba48b325c8b27d32d3090d651b448691564ba36899c8f743e9243cf744d414cadc48cb746e924ca6727)
(k 8 20 0x610c3510cf1fc83388c21851246d042668daad2fb58fea394743d4357e46910a19a6699c88d51e82a4ad2aa8baad3411a4e2b0aa2584722cd6e08d51d163d95695d54bc95695d4499a4e7ba0e9ba8f615242acda7140836dd4892b5391c483aa2ab4aeb3212aaa48710f281186c2555692ad39566a2396832913121e8fa468f24653cdc5994e91c6c48c92ab2de722a2ab4dd1b205122568d8feab44cb328c79224b72057246c91a373923761a4889a36499f48d96689a0489a2652d1282ac861a3f6b1fd4748cb756428ce24696623523619ca5624ca72cccb28c9ca92790fe916896a992924995524f6124eafac299da458686a8d65499093223695a7679565492369d8e2999893346c9308189a379d1434dd4189a666594322e36a8d844b9854688b388d225c8b3088d29c9727ca33cab499c9c32d1a3ea6652b1))
(br 103
(k 8 24 0x16655a065b89b2dd8e0b2c74692245b640e369c0c9f2cd275a96e459036ca5272a6489a06227213952b3c9613952b16a72ac2abac9322650f4dd6148e9216655c8527525b25b8b35845bc4d2741e52b10af2ad239c8393ca92524713484949c691e52a1fd271c4695a8955b931505495889b156499fcb74c84cc4d2794b442346f0d3232dc1ecaf26d2b2ac712dcd91251a5689b4296b5911a5a8e4b08699c87126eb2759090309b4295a215392b4493651b2115ab0d268211b2152451a88b0c841ca4637a3522585294ad3204fd84ea3295b21525621624c9374748cb72d5a2b9)
(br 108
(k 6 11 0x2cc891213faacaf12e4fadc9b1033f96e4dad4609434845b93685136c140ae490a344f48128d134be562dc9b59859d7e0699166205292acb990a9281921469494c532b1)
(k 8 16 0x1e55a369364f966558b741c8d27cb30849b3ac8451984a08fea891a510e54ed5389a7e8da9283a561164da462b6567f136751c64ba0eab4ec8990a045067295a644c96ea4873224b7156988f25696ab0d6425556b0d243aaea44a761aca323c6156956b990845a66779ca59c4d4941c7296b1b08b204b795a669d88b3bd2f4ae268d87959ab424cb7728fa5aa6652b113d5b642aa9332bf43584af90344ac3414c4abac84098e559c69b1fd2334cb746e9250d311645692e4f95e891e4579125b9d444aae724846996e755c88fb953f40d49206a4cc472b13414cb0411e8fab5122c856a04f256549588639c623e8955d6549608a4ab32b07faf9a68fc0d3301))))
(br 148
(br 141
(k 3 7 0x2f4e5589429ce44cd)
(br 103
(k 8 17 0x1371365dd0c23257a0d669b92e64c58a929bd8ca354d5605721d7a4f902a114298a65a72b0a9cdd2b24d764c84fc85a73b1465d956729a213f55d6669a2c50962bb4ee86285212c4d195c8c6888b2f4992b4b32ad62cb24e5b8a11324f902b12e57a2ec9727d332bc4da7618657d0d7f5da844295a5dae4d905daf5426cce64224e4da7c509724293abb4e5a24dc909a299cec909a241a6c68aed8e545554ec31e326996f4f29ea8aaa8ccbd5348d5f121aa9a2a98d14e6a337958aca57192cc4b91e59a4e5454354d594dac4d172c4c4dd273959a4e49b96e93a864217b2b49c4ad72c70a1a7a4f2139626e317250a8630d434582e503130a7589425ccaccb4ce420bb2be8693ac5092e57a2269da6657d4395a84b9638bb13320d2195aaccb49da2172bd09322c8150c85a707)
(k 7 15 0x1412129911328f6140913a0ae4d922677a8451537959ca0fe57d1d3f5153377ac410a5da355a5594613f4acea499c68725656cbd5555357e73372574755c6989f57976b75085daaa4594657add5f6c8b5b1299ac2578faef58c8458a72d7)))
(br 94
(k 8 16 0xef50d57255492249927a89a8651cd755eb2284952d49922682147415cce4af9435c8a1286b9468a14dcab524b969c8456a9292925525593c91b38c90a6e89a3cab27c3ba55824bd1328cb14c89f2c4a3265731914528d0235d432ee824bd1360851b4d42a4c249588147d534ecc729c899a653cdc40a329bcae120f3594e53749e4221e95a0495a67474e487966b75c93149d1944d6224da238cd151d96079aca6e9ca4ea12824bd224087b95e911e481177494ad631923221f212b33945a7629256c84286b33995ae43f99695902465274889babe93a3d424ac8b5cc2493b4646cf)
(br 88
(k 8 16 0x1754728293a26d9544599366591f3dca726d5647c994ed641368795b59909a2b90ab2e53795a269991351ccb9fc6434626b71033bd2b44c2ad823c972b092b590d74acc2cc9b3712ee321aeada8f030ab60972ef2ee82161a295d4cc7951495acc648ca6f4908cace7ea494756607416793372877aacbb4ec478bb4aebe28e5196a6bbbcbb55a77592eab08b7237126c8ab2ee337122623ccb53d1329cb7ac89b95f19b8b3e4216f41485a323)
(br 141
(k 0 0 0x0)
(br 70
(k 7 16 0x6791e5ca8444e124e5374fe4251d3f26d3b44d634e572658cb2bd3f6c95349c2ccbf35e32509a73f3645c98b679a7030ab2ccd32b532409425d97ee506ca4ea1244a1ae59f211325c9aeef918d90b935d666c8cf909ca77c8d6f411032dc71cfe8301)
(k 8 19 0x44d1f39438eb6458f658e7655c654317250bbc0e558c9f40d8256d5d47585718c8b34ace555e7228e28dca59a7e89c642fe064fa26d313751e3222cb360956efa08a0b052b425426ca644d9a64ace58c972161525a70925697ac255a76a391638c64d99183f94e4cc0c2e4d92ce0671987434ec40e1290a7ed3464cb26c68a6e4fc5caa2d140c4d271369da6e65a7ef711934e7ea48a3a731981823ccd2b63299285ca0e24295ab9366426897723a0b3c72972ad9163da76524e546539364b91df61212519de5ca84728a31b5df414c97613ab33945992a72c8c344c71ee267b8e54ecab22e465dd059eb7)))))))))
(br 103
(br 145
(br 140
(k 8 17 0x2f26b23d1f39476a443b48d494599770548a742b48b28c47a7caf48af4d53342d56645c978f251acce528248af48b97b3184859a568fad4ab27453a8c274ab5991ef723eb091e53b3495b56061cb451cb091ee76af33f26f3949cb789a644896613e65cdd1f4ad032ccab568ed1a5052353a30cb74096a3dd1394a3ad923e47d4781a4e4ae2e26b034a59aaca5e2acbb56d1d31643cad377b8bba185dc5c48af44bd5f53d672b898810a72cd39aea8abd4d4d524642b9292a7a8e28c8730cbb53e7e2bca3b8d4f908cb938246e256b2cab95b568f2b32e25695ea747c3c9aa9f94e57caca2a434781852ee2a397695acca19565aa3d377b85dd2c4ad59a296a669b33f1772727e7b95f2189a3ab1)
(br 105
(k 8 17 0x22539156409ab072566a95647c0c6a9c70f0a59089095ea48f251accbb10549d411dc8d59976ad488ad07740acc6a93e8f28240889a3e42895e99a40ca723d612444092244d45a0acc205668f86b47af45993e668af516065ecc5320b74c5032b23ca2a4a40a62a0b945995f0318647a6e5d95eac94755683211374c51f24293c4d1ebd50c241664393e595415ea84a5a0531959ca20ead22cbb294bd12b2ecaf838812bcb327e26a190a0a9fca49d1135993581883a1e915e95b4ac47a865da5650c1c5691252c3c5790259c4e421ee66a26b325e62d1f5568252c0c599864590e4795ebd1aaa0c861211657c84bd17a2ecb33564309243134fe52b9)
(br 132
(k 8 19 0x147619472b18671aac40d5a4891e5597acb17a72aec89a6e5c8d12f4e523d762430723d562bc7d2ec6aa8cab9594e7185e93b715841fc9128cadd68ad334a3b8976142612257a2ecad2cdcb41067564d595a065e9cb3922e9fb322e6e2284b91e57a44d032928248d2455476cad0f2ece5508a1488a123d7a6685da57295cc84355665397a5c956d1b6a34a097a6aa0a0a752e629d9ca534cd3569296a4294aceb64150f6592183a9e15b276729691ea7a96a0a429facc54ce54fe7296a42242b32f682bb252cb8985dc8465af4d1395319b8b345d131da6ac85c72708b4bcd18f94e2ac8b47c3dc6bb19172b4ec4695a49a0a98b352153d6613f21d3b95bdc948e64ea766a9571f12d959aa55a774f4dd46126519ac3589d51cae2644cab2cc873942e65224e826a95f21718d117aa127576b7)
(br 129
(k 7 16 0x13d45d075cc853947c4ae5e1552b6829ca76a28feb313aa99569ca8a8bb2c2e555aca829ccaca0a731f6c94514e55cf755ac2a9a8ad99888eac5592de9ea0eadae487a3aaa95a7bb653990cd459a0e9589aaaa6cc1ca7a5a57b2d2b9092b32e722ada35f)
(br 130
(k 7 14 0x2f4af24ea7acc26ab6ca4ed45912c3116489127b89557aac23d1a3f966bb176b7023d4f38cd53cde4a19753351a5bd264215a11aa3a8b072ccb75dc849d94ac45b853ce66a9f94949e2e1429baecc32accb29c3368650a6a5564e5b94eb353e42d905b967494a4ab49db20832848fa1a6eadaecb353ccb2ae4236522d1)
(br 135
(k 7 14 0x10f4328b3529c5954d4b6929a9cb271665396a5dadc355622a6a29c66aac6b22869396f4529ce324ea1449594f51d38e93214e4205665e9625a846accb54ea261aa989e52d1623891a9d5d9494e52165b44122b316e8b2f45bb4672256a716e89a4e9aacc89a0e95b0cbaa6a45a5abb90ae42449f2cd1f5dac6458b0cd4589da9ac85020fe2856e93acc5090e4fb0d72988b330c8b2349aa4e46b2d3ad9)
(br 137
(k 8 19 0x4b51d135554d54756204899a7196f71c4ac4ed2f51d449b53945dde4890af9aa7646a86ada5628cc32cdca7196a5bac6b25648ea25a21a2bb1eeb338d272dd732113b1a25ccae8a26b459389f2bc505552bd5a4f8af5da852b2e45da56d19088bac4509725d96f2113548576d1968b54dd272429ba5a93ac5cb292529a9aa599c65ba4e142a1abc9d26a38a86bb32cb32d53f47d2f4dc4a57665c9c9094a5a932b7688bb2f4e32cc48529ad94a4e91e5d9c7274acb75cce41ef354a8b92eda295849922a5aeccb17648d0e2e4d51d5047f14ba0986589224ca87175988e9ac1ad672b2ed6e555292ab2113a94ce64ed9)
(k 8 23 0x13b24c57a0c9a9325c96e4c4b9485479388b15ebb52e86b9acc2af6350d6d1b24ca8aaecd52d599772b04fcd65a2b29511a8f19a538e25a92257891584b51c5354a824e5d2bc73a1a253525529234a71c516ab1565d9494b55952cd623c8d21d169595e49d4ea311a9ab0c46a4e9ab2c19a5791ac32529b95ebb12d94aae8624c911fdaa1565dca429653399a84faa6ab28cd593a86421564e4e3214a52d2923c88edbd53514bd9c939909454e52194cd49a8d5908aac86528ec9c1564ece5295d94a5397a588bb294ab2c6428d68858b451711e5095b211ee28e95a3b4357d3549e4211652c867268aac14a8b9090a4e96a96b0d721fc54e5613e4aa6f214ad768b846c852d61d0c90c9db307))))))))
(br 129
(br 140
(br 130
(k 6 13 0x12552d6b47d3f52531163350bd5fcafa1a262accb99a7e9f13a84879274cb2ad629aab4579965693f4ccad274d558a122c5b3471b236c744fdb290a6339)
(br 142
(k 7 13 0x71ac3591c648a4d472acc72e45254363561be9612ae8e49d44a8ac22ad32ac9aa51c71ac279589732d1566a9355cce451916469064996a2eab1224b5559722faa3a969aab49363b64564752253255afae5)
(br 139
(k 7 21 0x29aac8e5566825e839d0c4baae47a3f45505633152432ce5a194353541396b7251ee3dce5a1ab7354b45e9aa9aa1eac9caa0cccad9973f1661668fe2c974b1094b4e55591652d264797c5591665d1c99ab69f8ad404e58f8b12b4ab27596c30d52ae3e2456627596af09d5d52d27cab5898e5e97208f5b52c274932355aaca8e3ca0367599455d4e5a1cec65872cd696424e59d86ccd67e96a6713)
(k 8 16 0x1214b42bd1f4b4f2b1089d15629d2429293347d2572a022d76729e5628a49545b389d334b5ab94f2b09d3565631e6296c3c90c0440b96b219aa8a8b314b52519a3c9ab2ba693f50d1f4048fb9465c3cabcae6a17a63972e32cea8aae63acc23d51b8a0272d3c2acb931e9ea70bd2e5c62b46b53cfd0f1ca4899a9096ba8a8a9f96f5153fb3cae764845368a90ac2b5071265c6b0a8ab10b347d1e57b3447ab4b390659a3e4b686b92c23895a58a744eb54ada862ce76c7a3be4d9))))
(br 105
(k 8 21 0x5453d2825a8612d512aca6a2bcc33552b3cbb42cca72bdc6528959e5396a9572f08f25d2b12a418e647a7c718a195abc95b0c8114248acca72accd25e9d95695ad6422ccbd30e1e23d0725d5325648956b58ebe453897ad4a78ea644884ed6a5995f210f2a996b1f16b13768c34ac4ec91514ab50986a991254ca74ad3b584ab5a95f217c895956f92652d8ec040f34b4853d8f92b47e264acd5494991571f16652c4e5e15e38a5e55a4aa1334997c89e9231f44e0b0905695652de5514f64207b2848d57986558814b94e2ccab529439ac8425cab8f9665394ab58a589c265e14397a76878892d4ab29e5721495f24b448a829696b3912ba3a6aac8794f4b552c863ab9)
(br 154
(br 92
(k 7 16 0x1435659a4ea5b1f4752523ea2ac2898a5accab97856d613fa76b347c61c4e2e8eb64a08e23ca3a5092da58d54ac9d8995623e96abe87dad4b23f2b2ae5f391066189125d569d94f41d1f56d134eea21027b56cacd2d394ecf207b41a449f0aaa10794946d5ea3a509f271a5cb1234359c64baad5e1564bd0d1f4954b43d1d4e53b4583c94255b54b5a76add84ad2965b21)
(br 108
(k 7 17 0x50ccb1474e6662c6869dc840deb9d6d3b52c7f2656627d012b54765c5ca1a76a9c3c25e3da76a14e44eec29ca74ad29499599631327650c83a987125ca7146ad2948d2646d558ad63c744cd1d55848a3a408da4692e4e94a4aaad5b272439ed8e2c661aaea62ad3956c8ba2c7c21e89cbd1d63a8b2b)
(k 8 17 0x15e79525452651d059d14d59599621e72a752d33471a2c639ab5b2c6719ab2b2a24ad414e94296aae3e394ad4b63a13b83a3ee592be42a32f5663e92a3b39256968e58984898e45ce49954d2d2c4e551496aad598f857b962e545598ec042b4a556498a3e25c8f23a8b11e7fbc91dacac41234743d01554ad2a871b4901556b2a13c832d3b29cf2234932acd51b4af48ab43c95646a7a538c22047f2ac8b2356622c97618ab57a8423ca725ce33c95ea29452bd2255ac44895ecd7c81e5557c8c2ad294bd0c780879bca867321)))
(br 139
(k 8 18 0x23e5c67a566669da83211565c942485018fb64cd274e527a9093d44e5f092424995e2349f25caf24ce3358c72d4cd0e6bbaea6758c3593e4191aaf274e5559664745295657c85256589714a479ca8393aab24d0f2ce7615ea0a762c4af38c846cc9472c75164ec9318eab22cbd1165594a65ac4af9894b294988898089d1cda290aac5593a3c93ecb2c412e4fa3e47a0e559cd628b162af296578ab1e4f722d4b90a3ab931d0c90aaa97a8e999311b32f4f533162aaa74e54855b16343e4a80a3a90d2c47572599628ba19fd2d)
(br 63
(br 137
(k 6 11 0x1331513dcd94e69665c7441e3aa698e9ccac28a4ea5d965bce395a8625cc35cd8f2f56c97a3a9ca6705)
(k 8 20 0xed57e823e6a62ae8e7bd0c28c932cc9e95152e4251962ab2eea3b2c83a8e43a2c9cb96871d15f545477c94b17258acccb38c55997438eccc565477c852e9f33162a5d0ccb8ecb4a38a998e52eaea3d0e3b3110757df22ad453e68e20e96d7d47077aa8d61ad6717c87a1966b90b35c9a243b1cafb8e3b2b14338ccb8ea669691d9894d38e570f1b24e972988d9344b13963a57ca0aa6969172141df3251a298972296a22cd53156cb6c8e332d319c9317287b962ab52c831dc17d6f41946559ef2b17a58a96688f255b2ca8a8655b8e4232e5a395510f752e5721928b19872b147a293a71b2e1f2f0719972f43d4719619d3951d57433dc2ad0fa1a2e424bc589667bd0e4a2c4d98ec1451e56a98a8aceafcac68b2e5e8286592659cbe4b09))
(br 70
(br 142
(k 6 14 0xba94a7931cd12e4ab172344aaa0a446d1215ca14991474acc322cb124d5608352556ad638589eeab22d72d91a231db23323ca92ed29573390b17191e55849aada2e5)
(br 146
(k 5 14 0x959753dcaf5652bafa1f212747c97268ce4e533482c24a48b92454968a124260a9c9db51)
(k 8 21 0x4e4b91394ceb219656d0d2b4e68227b43a385594a57acc3554759d3c57d39b39663c951aa95e7b8ab52a8f2b1625e94acb066d5549a88f2e30d651d564b94765d0e5e4ad6153ce350c57d43b58f24e54750d1ef99d85592632cd6a196647ab53d11ea5166579c647a85db211552429fdb4aaa56a3d0d01a0a9a53551554a3c867a1aa639b24ed654d51e722aca0a9aac8f22d652d054ba8c24a9c0425741b696da29012faa2a9652d46aa9cc8451e429ed0e5e27aacc25012a6ac8af516872176c7ca0a3ea1a66908256a9a9ac7418a8a7f41c392eb993d536bf0997c4c555472b2a3abea1ccd615141975550cb151df2a49b32f43e42486729ea129f8aad45412a287d14aaa8e87c84a0857c268aad2424ea7a68a8a6cd0e3e2126ccbd334e62705)))
(br 56
(br 142
(k 6 13 0x5795af934450ca53c956b1147564559174329642b92642f497a1956689435cce44c88f27c9925cab5890a5685690b515c926d9121ac9329c97232c972adb2b51517c9a2e5)
(k 8 19 0x50656a3a676728ea5d548f1554ad39a0aa6a3d0df211e2b4b12e4ab22e86f99dc8415e439ee6b081aa84b2bcab3de8683079589da5e94acb2ce52caba1b8e429ccbc979caae8a195155e9654eab2f51c556a22ab51285f258d06429f844aaaa99b2a1c849952e8a9e8274c72aea2f9514b99c8a3aa645c8539514b976c7c97a725cc4c2b247a76f990a7e142b3cad611da5295f131f65e9c856be42ae5e9fb54a58fc241ef213665e117217c855922499a2849da6ccbd39a8c94296659b34397a7628e2b6a257be555296427695143e4a84856962f915331df2bd2963ea0cc4aaa629e9425548f51ca150ca59084fc849d588a8a45212c5a250db21425295e618af56c7e129c8b1344d9878b13647ca726cd0e4a38ebe1a258a726cc8509658929a25ed45332c4d94e62705))
(k 7 16 0x32c4149d658d68f24c35abc8b25eab0d98e887a5ab3dadf213a57a0d1397a5c474ab418ab8fa2665ddc559b232c8b2bcab908ab3649d958e34e63e87d1c275629c97a7691d57c1c2c64283a26f71466c9a20ce4ea0d0755b1c20e42899da9c8af1027b9c6972948fa5840a8e719ee9741c41a7d3995897a5ced20c8e9db4741d5624248c7516b9))))))))
(br 137
(br 130
(k 8 17 0x97d14793353521e99a8a2849d9393f4756e21e5864e99a849a936a52758e4d4b34a859aed3349e2ed914a5b9352de5e1425292a4e922c716731e6a4da86136a55ae4e5bacdb244ce4235354899a13a3cacc952051d2edb31926a409128c8a12949d26ab3205b3291272dc48902a5a826a9673bd4d6656c0ea56cbd2927d255092252a6c48942bb638a0a33374bd274f62f0927e9a89396e87a66b3475176ca0294ac45048124e8fa4a9e9668ba4445cfe2cd17939295ba84cb84962bd13321e9fa67350bb93a674110f2ed8f25475b224535162d9a28d99485bcfc2bcb732e5e8fd142958f3d0a15dca612d1)
(br 142
(k 8 19 0x12d252a994a4a5435a97ab118e96c042e494ab25cad47996a6a87b44948d12e56b5116a4c972852325c9a28797a172d1464b1a8a44348ad448ac89ba1a6a5bb1c6194abd07f4ec694d4f25a9229f13e47922b35c83c8d25c95e4baf49f2dc46acc892543c95a5c92a44a4444ad56254c9712aa9962a898e5b94a5ad648911b2913652ae45ca52b368c8416669a45514b66a5b89325c544c72e4b33cd64a8ad4a509554d6ab71aa96cd5a24d4b75e5414a46996e9aae6428cce4a5aa62829c93737133291354b4a54dae5a24a499135478e63393367256a9a6a4cbdd172523d97249add6626c10a929fc8d4d5769d97518525214794053626d3595a944692e46546485014dab44994a9163b6438ac244943544a59489c92ec74dc589332968a32e5)
(br 118
(k 8 20 0x2dc8d50c25254b4b53653512f4da45191095b96a9ac0424536659b25aa049f85853aa295a4ccd6ce7b9352656e8b87bcad1f4b517848bb1a65ba5eafcac96c5c6ccd6522748d24ca32d4ad26a5aa4448a66321236745cb780acc9e8a12b49d2d68299a5a09da0a5b2b2cd721369ea7e4bc2527274b550d334b62e2a224533a0a9a96cad178ca4a24e99a3296c5c84a66a8cae529aa7c102598714e95a4ccd44ccb5b216a96cacb34d51780a54479c6599aa1b4b52ccd20da6194a429264d96ab307b428d236a7e524d4354ad4fca4f215b29408ad5d45ba851216b17505352cc81488d58c85293e9fb0caf13ebb2dc2b48524c9f26c8150ace12254b308f47d2a4d94152ca159ab44dcad0f256816cc843c84f64213f3795b4d272de121a63683cac29aab49f4ae42a12d65226e95a46322dd274648cca5354c972bd)
(br 151
(br 154
(k 7 15 0x2b2a2ae25ca57513944e98e5b95b6bd8743ce330c9718e6895556d669b34c87ae669cad73391275453f72a8a96852b1cb79cc04b89715695316656d14c7808c7aaa6e1794dea37b32e1e13246a745990e4b91ab913f4da66c79c9514e656d921e80a5a9990172a5626459a9ab93667319)
(br 149
(k 7 16 0xa893720c9714ac751951294579a2a11f5362f5968c9372e5a60a5639aa4e97a4ca8c9eb4d6e464b734d67091512c68a544d54f4d992a9a534d58cc3c5056ba88c7254d12e4a54d96613a87a8cb338d6e17a729670969a33391512de82564b78c8e3afae669cfd55)
(k 8 18 0xe54cc96901344d92c61e9fd4463a7e8b9cb1910f5ad6671c9c30ca8a4ea1a1e96dac8c9b35d6396b12e63a8c96a4da22f4a89a3292c5ca27aaaadd4349d1956e2e2e49731e7e6b1ca9fb4c6393a4f93f232774b8bd344b54992934484af5194fcc7519197191728cc743c63a2e99a1eafa35664e50f27ea32cce35b8e54fda73b109464b12525a963535e9014a5192c5ca2cc9321e5cadda2465278b9ec4994a99887ae487adcb16893f43d5349c8095a87adcd359883254d14cc41a3280a66aaa73413544ea663ca9441a6652ca58e4a5192455513784a8b018ba6c688d12cd1780a4a2ce122ce324655115ed12cd1794893c25195e92d4652940562cb)))
(br 139
(br 132
(k 7 14 0x2b3291595d9c7372972b14223c9693a9094b94a855a4a4d55d929505724a54d599414fcd14854a9b13d4d880a7a9b9ba7e5553da597b2f67654d3d2769eaa6e32cd4b958bd2949d5dadc9da565066e9f901a6a5b1914b55561a0ad69e8b79f92d244b5cf4b1aaa9ed069b27)
(br 140
(k 7 15 0x2c4d54a45c9626582451e9b32d5b7f2ba565352dd62499b2bb06ad14a5d064e909439aa6e9d9353567f011354ed25355599f9413555990dc4a58b3a094152e665064e9dcac4d5295696a5e976e52526a8ad16ebb2972b58cb44d5ee9faea52d3f49d9a5aa5b4d)
(k 8 16 0x16e93a6b2d0814d4bd1764fa6693b444eac68a4cd27669352dcad5044fac44f976d19689b2ec8d26696a4e52ac5cb2911a5ba6e4b8a520559556825e8799a9aa2964dab43d93693a7c7b95ebb9489ba967f186a1936972d4af0792d6b23554a93a6abb2dd621029aac5221aaa0a52aca6abb395a227c8341caf0af4d89b505869dd0c15f7b4d8f6b5a762b525a5cd456adca0c9c27c7fa1a4e4b49f9aaed7321127a0933166659865dd052b9a8932c4bb282a5cd5279683facc65ab496aed2b94858acccb11a5ba4e9aaee42d905a97658d0e529bada2666a28628343a5ca4a2cd5ee30ea2aab4352c2eccb94aba6aaa6a59b33d129a196f371365bceca195a9ba8a9d8afa59221ed456ccd64247d431626ac84a2a826ccd67e1b3414842eccba196ba2a832928ab5cd64f01)))
(br 148
(br 149
(k 7 18 0x272a6d9c9a93e9e9a68c8a2aa29cb279b0ee4d93ed3b3dad3b2cf53139b7a66a995354559a59077f0fe28d333dc4f9463facda623269acce32ed5528e964655341d3c9ca32adafe2336f26a69a334fb5a5c51ad69daa620cd31a76b4ed53a7adc4eea23f96e9aa3299a96c704d90699e6edaa8a6a69c1ca896e9a89b34cb74d6d68c95146677372deb186cc96965fd4b90a9a0bf9a2c6d464a6ad9e675f)
(br 114
(k 7 15 0xad294bd49c2be939364691e4b54549da6815694549d6a5984f23c8152c049396615e3fab49728c651ec1bca593ad6024cd2d515278ca644dc971fd326396a09e63e253b26c8d25d4a40b445288f2b66a2ec6b1dd1a3f89f4ccaf1fcbba1a4e27499295662cc3bccc992bcb3966a1a769995e4c99536b1)
(br 94
(k 7 16 0x4d411ad338d5a4f8206aa795444b8da54c6b30c69354f2ad0f29f1a649aa21a47b24cf2bb508790f2bb25caf12e9f5889f68c84991764193e2a27f2dd27206a6204836394114b47d5b569766ad153d90c2427c81689624ca32b5)
(k 8 16 0x8d4e54326c5dad652901535635447f2b49f40c9cb714a3d87b2146195aaaa34d524d42234a523c9b5c962294bb14a6aa843da82a8a4e4e54ab90b5b5ab25292eb14f9611895096a5894b011415c871589a69f196a5a765b91a1a44db0c9f235a62aa96a84b9a0962ad40c84284b9234cb2c55a4e4bb13a40b644793a52902b92651909d5dac44093252963015983ca84464f2b926490a32cd26e4ba3266ac49d4fcd4a996a26ccb2ccb92d672294b52c602112ac90aa12bc9b1428d4d49312693a75762745da7693a72b54fb442428ca6abba7a3e56e4e4b9359b927143545274189d584b7294de9ab0e1b5219baeea65452d4d52708325e8683a6e939aed661c9a9095554136cdc5ae4e8325d364dc90a6abb25e6613d4123e93a0d33a589b515074b55152d3346490a3268db676c7))))
(k 7 15 0x87de4ad2b30115931c8d2ce0287b442b5367197659a1eb13c84f94b7915eb14f5732115e2447f2dd214cd424c8911e499688912dd733903cac643190569e4b99098e68a72a08db2d1455898e12757ce5a29d)))))))
(br 131
(br 105
(k 8 20 0x2bcf243d7280c852b27499176a18bb2f4b529c9aad6b99588123c50d334ad46a392b1dc952ac8957976a1334a70a12468e5da1e17648a6caba18a122656b9172126d52ec45a3cb950946bd12ba3a8244a72b59082d4bd2e4df410bd2e52137d4c5052d5356a812565d9025ccd64e0b2469564594e9595322d4247ae457af4b51769d16aa392be46196a5594a5caaa2d4b9a9a6630c87504b529cb9959094e42854a53973214589d20d472bc90ad4a3a56b916a4eaedf205dd0d534ad422bd7321514990af28e57091f24cad57b29094ad5f250d4b29c90be52b47cbd5cc747c99a43d3a569025e94b05)
(br 101
(k 7 12 0x12b585054952712d55a6f1d1a249e6a99939515559597b290b3a7b2b344bd49e530926e5456d136a8a5b292a7270b1585f268a533599899ca428c7f54d5f94d551d49e57212669d9ca4e8b116299986471f5364866b172c64a4b52c52d49e766b)
(br 97
(k 8 20 0x252a3be5354752b1625c96a5ac63a6c27c8723c9355ebe9baecf22c4bb14258aacce2d6a9ca54147547a88b947547089509366692a52a0cada0239b0eb7af6abcdc5c962ab458891cc58aacd52f55e2e455d0c55a6ca19362ad37a8abf2916a589b250d375cc76572115954d6b51c5ad16669465dcd6422c499364b58e85153d90a924ea72f9494274cd7ca033595c3c21ea39f2bb5ae425153995894a83214e46393e55c74a08ab8ecad36284b9136b1264515f24c9729ccae6a8bcb48e8a8a6b1f47466c967247541355614e5354a65a8bcec8b91796863c7d7b5353b51d059ca5292820c5a962ab4dd05ba95e96d0c2e65282db4aaa8e94a0b519089683991ea7a7499335398fa5292be4b9273219accc545f2555254dd654f5395149bd465228d63a092b2567caa3295252547cbd9d84da832b4862f09)
(k 8 19 0xed1b29c9cb1d1ca68cb4a19266aafaa2c7c84936aea4f2528a9694552e725ccd424d512c5f25ea929aca484c5c8ba521f26cd54b917263a851f1ef2941a763b54723e7295f3517263c752945c4b61eafa533ba19833dc254cd579627b8fe6313557896af890aa6f95551d93a52255368324e3365a49cb99c9592e45d96af99082d4a557abf212765343558c1a7676942c7275374a41da5da6b2724e5f2ab3b26aaf7c92d4863a2be4cc25354e543484af94aad472b03964f35495f219af92967290857c84f79492709cc7d2b24e47d15f272cd54724e9ca930545c9aaa3251f32d12d7ca2e9ba0aa0ac4588f29ca82b925a92a2ed90aebe68696adaa8951a38a8be6821e4af26f5182a4e1734b2ae6b2125a2a3212750528d064155658921243059bca57733))))
(br 123
(br 139
(k 8 18 0x36531464aad2c8cd6c8c91b7350c57ac693868a128caab4524e57936b95bd012c6579372924f53a584d95f45137292d88b26d3316ee61729b15e3fa4e2e555b1a0c19a4eadd352c6c65ad3551d4593885244b11fc9d4dacc94a5a98a33330839395e29d4d572b4ec90a524e8a0a5284acca4d4c419172b1cd3b24294cce4e59d3315e98cad3b9a857acd8317c6324c56d665e95e58ccc59cae322653b24c9728eaaa5680aa69495522e8a46a42b313aaf13a40ab4bd11e4595eb1a1840a3a94aaa4eab4a52ac8f286b14db2c4052942566a99264d84eb451916ab1a18425272e6c68310142696b3296b5aaf4354cab958274b937d0d2b2ae76bb)
(k 8 13 0xab4dc95ca450ccb2c53b4dcb6afa9bcae522fa4ba76a8d0c9bcae5f210ab959a66584893258aac8f1cd671d0ab50e42a28b18ca3a2cd212b458c04bd13790b45964849d4e576335a705090a63374bea624eb32f596204b953cb358cbd167470b927553598a554ca32bd633555665cbc41a8e52ca3a5fb3296aad8d6b08d296c64c936ab598b3166ab4dccba98bd27c508ad4c94540accc59069cd553169ca656253374bc131949dda6a9cac5eb2e7709))
(br 139
(br 153
(k 8 19 0x58d14e5335f2414d1acad24ccc4b94a51d0f29f9ca579732118659866a7a72cc52147556a588338ccd2cc72ad29b9599b2522e49390a0cab2ea4ed2d765d5454fc4c55ae52d5962ba57a7e98ab2a4c8490b342ed5532d697cab257d14a2b445d966658e2d982d0cae97598a92a2a8228290ab50228a96a7521256cd2d562525451636551ced162a3d051d4892f2cd726c872a555d3352f2c532485aa5d43cb95455752f2e4b1486c319090e6d414754758d05a18f9295292ed4747482d8d555985899aab2ee5639563475474adc665c9c2849fa6eb19082c51abb32cb349db22c6336d1416c9a3350f94d4b12e4a54da764d426cd9a1a77311b25a99a96a8a3570319598b34ad371dd194d49b2628c97268a6a9d26a9ecb5764c4f913a978b358c65961674349c5c94551d2d58c65c70f)
(br 149
(k 8 19 0x49415a5d9174326ccd8096329345314d45693a66a8248a625e977192629a972928b14063213aaba76354c73668731235251b280cd46a93a45c656630c9b13661a75762c49d4dd961629ed0d35494b918672c65c70f2a6b1810c9b14c8b80d0d53559752bc8515ea2b649d27ab528257aae3cad6638b198a325ca4a9ab35664744ec64a0a334b156a293a5ccf50665949504a1295354f4b916eb1335c7271755adf2156f94ecb338d6e4f4e35247ccc54193859a3eb11c7318ca6b2d2f68c8c31376d1c659adc71c9d419eac62836d0b335add2746426d196196757a596354d190a14c5494da3252b0c8c96e52acccb978142ab4da32c338c4f96e93a32b2acd9b09)
(br 101
(k 8 29 0x4d52f4f4953440e54a55a3c96a5297a5d91e599cc5591e5f30cb122cafa184bab4b522c4fac5c650c72c06761e4a52248f3448b13d4a54b4dcf2b12bd361626ca034315a5da033b26e55d2caf8c8a5a7671c066b2112f60d735dc5891737a1aa6618a1932ad34490986b9ac536578c326e962e6599b31926e765cce39acfc9d04b923434ee4298a6a928b130c9b2d44ca7a529a2e59b89b2631914351d225aac472cd68a26a82cc427cb358c653a2b53d2d4a196ab11432d5631971c3c55ace1b28120aab20a76a7545a1822cb1a293a55d0eb62ac26a6c93701559164ed2c8f56ee64d5019d88ea0aa096255c06a62c459ad65214a589170171c9c939c628aa59c7197ccb4558a5a452925c9d569765782bc992b4bda99674b38e4e2b49d2f50538e3309)
(br 93
(k 6 12 0x4794a29535419269b8d54d972a3c842849b2c49f7ccfc4e9370f21e2129b1ae6e4791949d3511d52e4e9ad9d66464b74d63e0d580957274853713e4589d4dc3e873b)
(br 165
(k 6 13 0x2c425c41a6c934d51d3c9163e4b17289357c842d4a12c49b7ccfc3944e92d064992e2cd162e5574dace9bc3c26ca3c65359ba3f3b)
(br 161
(k 8 20 0x25c9f90a7e488deb1294b92bcb708b90a7eb1dac4c8de5894a5ca3f5b1b2abac69f972578b945a0c2c4a524ab9458a5405070f0c745c9c13e8ea93212af271ca2449925d170f12e1bd2345275626394a13af95c8aa88b4649d5894a5cc3c529124b96250972292b145b57214fd862756e57a6c26f01162509365b972e390a4e4854587cec0b198a329aa8250a525c9f2cd51439a7e37c84af4d90f27e66b0d165a88b4fd63b582d54587b0e76b32628c9a219ce516a4d9aa6694258ded9310cb922c5ec7320cce405162529ebe5caa3b0caf9082c4cdbd886b191245c064eab)
(k 8 18 0x5ed368ca6b370b19893f2c6522c6424c4932961e2ae9fa83214bc90a5e9fca52db6896a529fac458af4b98c9012e52d9a8589ca9693a9b62d6e02da04a522c9558a6ca3aad352cea3ade4e5b535494b6a6a5b9725acfc58a5e66c9c93cb4939454d6025a9730f26e98a9282ab29696e93c26c64853f23c9488b90a025893f47858ab3314dd1d19a4592a44922589732143ef69b066a6d5a5292a5e9472950f5896a4050955c9c21536b193a4a962b7a993f294b927490db4406424068b190b12e6332d2dc2633d48559bda3309101294cd4251e5596f274d676e302632d41509b1a76b71caa2c653571c7c8ca6a8789ea82c3a7e9dc848fc252d242969fc36a124c93a58adc9da3b190474bd67c5884e2ec658d479d9635ccb1294b751eb7274d456e4e51d4d516329ac3dc6b3)))))))
(br 130
(k 8 18 0x22e0256c84b3050d225bd45f266a3294a8a2ac8b15aaaa8e5ba3258d2ca8a869ad4e4231ca52ccb746612e31064d96650d392873504dab6429ac049d11d2d34790a6a4eac50971c3cbb15b50d1d4c5377c82cf474dacd434dca76c8b3515a209d335f268a8a6c8d9344e3511b268a1e5da8b3550c5d9b28ec663f3311d7ca022a6bd2cc90a6b012763ed30b129c2b68661c85399b935a29214e4a571a124eb2c4c53959a6e484d9514505f29d46468a8a6ca428cace3e09d5996ef92f5092024ea6b1f698d94e5092759727)
(br 132
(br 101
(k 3 6 0x15a5d9665ebe4e3)
(k 8 23 0x1370b790ced4b38c9ba8e04b93a51be4b320545a595690adc11a409665bd2cab5693d27573514edc62ac9d5d8bd14ba3a772169c7c4863f1949428e9e43986698c334e8e9d88d284991325193ab72e2b92cc5baec53d6354d6e5395353d55abaac51b0d3b7c8d32cc6aa6e2dc59d9d5730d37a99372ee76f987cac66a429ba3e1f31fa3abea68ab54ced34e8247c34e3eed9d822d632cc8f28e962e65655a76f943dc7272a2564d516661aa6aca72b399aa5d465652e7616b5053b2bd4754d564ed664bcac4f4a37c98e4ee4272b8d6e38e4e2f42969666a7ae52af2b1ab2169ca458e3eaf85c9326b4c4a12f44ecc346a324d98e65d6eb30b77c9a2505734eca563a325b428e9e9dadd19598a0d451961c7e564ac912a6b38579868328e569daf44a5425294690922b326e2949994b945bab65c97a59c3da654e4f2f))
(br 135
(br 113
(k 7 18 0x4846d2649d24e5e5495166a4c93652551292939364ad626a9333129b2d16232e5b35809124d6724ace54d458af4c78c8a1a4ebd26cada8ea5aa6aa887a193693ac5359089ac645e9624da6b215ccbc49c95cb53580897ae4992ccbd4d63228eb525ead29cb34d459a9630c8d49c9b2ce5e9aa8642ed0b4a4ab0a9a9b545494d49946562a989ace57250d4b26a27c4ba2cb532e8651cb5a5ac6431d)
(br 101
(k 7 13 0x1254b4d1395212326ca42f92869dcd450e5e4bd39a692d466764be8e93a6b450d1a1a96959190b14face25d174352d334adf216268d0d3d5452b15a48562f99acdc4a91a2cc9b68a3214349e6296b44a1cd5194ad629d1ca9ea8e96a671d)
(br 105
(k 8 18 0x12f2f4d551435931958f613a614c45a91a29c7722d3a812644c93a915984ecad6e6184d8ee4c4b7959669d4b4b55d9375ebe41e4916a9314093a4d976a11613b5029c9aa13e59937431475994f3b0a16aa7b2b137377ca6b211862a698cad471ed1f4ed6a5d8815995a1865697721245aa284ad244bb9ac048c86aa6b211669baf65e3349d19a45cb5354f421c8b1dd2b4dd364ed4f217cae43e4bd28656c85731d)
(br 97
(k 8 17 0x5f21c5c9aa4590f670f951976458cd9acdc1ec8b28dda2e66ac71022e63250a022864251d3718e5892ea3a6f2d0a32148b31d3725e86a3c8443a764e66f2b7c850d2b40c84519424ed392e52b52b1c3f99a42a7d339784fae45cb1e3a9b27251ca590a5a928a3a96a8c85254b5da364a525ab9254998e86b3954b2f65e2b24c9429aaa6b5be52f0b9cba5c97b1e562ec9f52d2b99a0c0e2c74dd3d5352b4cdf2a988b25e8e46863aaea9cad339a85094a49b1c8b54d2b25e764c4b18ec7ca5a623391d2e4f94c4a163a3e11d4bd8e9b0b926c8b63a5f4ba184bd31a1a32c747e76274992848b25ec795aaeb3)
(k 8 17 0x4f22c56686c727c484a34b63a4ecdc77286519263baa6a2c7c4751f2964ac658e50cc7a3aae0aa909365894a5f11d5b27e4eb314731e5e7692f3b6cebf9538f83da632724f6747e96a18978c78ea5a8ca636733649d0c8ea5aa185f63d1c47531b3a87274d896a732f29d1949cedad89ca332724f5b47e7626aafc9ca5a4f5b24f4305992ac78ea6a96d9c4753524d3b63a5b1f0f9ad8f98f9dc2f896acecf475d91d9bccc50a921464593ed5139a9a74b97c8910872ddf25c9628ca624fa7458cb4d99a8359364fc9cb731d371de76307354bc1de6b5350c4d44e902b759cd38ff572ce5ad4df24d52552501769354953155cb797d8c16ea1cbc96a9e2c5156324a9d9784ebe44ecbd6e9b06894a9b1b25c91b6397b1c4853946a324da864e519364b93349d5b8ed4d58f3b1571ab4d62c9aa42b2a669cd4d3b7cc9d672b)))))
(k 8 19 0x14b2ac4595624e90a5b47474e5a5b8d5b17249caca82a3c849aaa2a6cb5c62eb216a94d475214b55694cac71872dd5474d642948a8a8eaca6aa6b8ca79fcec4ed669a9377293b8e959475574d657330d54d4ab4a656355274867631d2755e66bb12194a6a59a3a2ca9abe5594ec99515192972910ad531c1b242d051d4eea298abaa2a6a244b5335299c92f4a53b90858a4266a969ad4caf5165aab26a8e8f94755663a8a94a76bb95818df2528b6a972990a9a96a8a76a5e8e96743282959aa8ea52a2c64959668ea3490ac69ca8a95cd44d55190ced862448b2cc5991650d399dc844e566335ca2b4a14e440ad4d590ca41e4bb245392be4335475a701))))))))))
(br 91
(br 137
(br 139
(br 144
(k 8 17 0x4749f38c63a4c5893e5ecc7619275b2829ea6a9393d50535aa93d4d6025ece330e6e27b372cd578e9ec59926609da6c929294d58096213749dae3a8b1da2c4b59498e7185c912f73349338cb5304b1aa9290972c54259cf4afab3371ab3f4d6023dcb13b55a38d3f55cf78ea6c364ed56a025895355e3b3b09ba0a3a96a7a9da7e2f4ed2c45e936769968a2f51d2c5c627e9dc25192f48d2c4a52b4a1a3eaa95a9fa76a96a8abac2a1aa649a0ca1d7cadaaf23948ab926836388fe6d694ec2c6ba475294f6c2af929aadec50d3d5057f48ebaaaab3ab2529eac28eabf932c2bfcfe6ebb1265884d994abb54c75d883aa849977293b63b4b)
(br 142
(k 6 8 0x1014f52912671b653b4d4505825a91952cbb38d3b6ccfc565b2264c158682688bb535412c2aad2e532d)
(br 128
(k 7 16 0x11f063d042bdaa4ee83459baae1ecd531ca2aae9b4ee5e2b276d14a557cb39425993341958b3554c750e7b0913628a5698e4996a359b2bb18e5aa6e6e3563e576773f1365d8c73567a415658caa61664c9065fa6c8b1a2509b2bba0c9c17e6a95268d5cc74dd69848c7668992c4ad204d1334a956e8a5a8c7334bf93ca43664e31c97b667f35)
(br 140
(k 6 12 0xd93048b26c42545505c67b9da589829f1da6ca8258ab44b527719365154b505ee76a532b05e9c5526c962275413dc5eb8d3736582bb)
(br 148
(k 7 14 0x63c245154349ed6ad8c71fcbd24e96504d5458b54d90912645aa4bdab7412d4bdaaa0c24e5a9ba826189330e962ccd530d274588b589352d536ad1092d526598f6458cd31cb54dab622c9b968aad8d2d9ba4e9f0b25e8e22f542584a13bd52137092d52d68896a84b52a4a56c8d91eeb558aecb4aaa2464baccaf26c832ee8a334d9a584bec6a9acf454f55527b5752e132b)
(k 8 16 0x92b8c24f2b52d439aaaaf747c9aa5a9baec214b5234992948ba0896a4f415689ad052d49d7627a7b95b3dd3d266832d24aa9c9e56d91254b4b57b9768f92d49c4ccac96aedb2d12b24c94b4ecbb7692d4bc719b28fab4285c69f11f595aa4ddda5eaec176c152d657698e6a9026897b2ba289d8f6abc7d374bc8f97663cb69a4ec7f4ac95aaaf7142919827ba86bb1767ba86d9142719b25da5f65276a5942aa9455a4c152c9d31cd95dc7e8218ea0d54bd17a719526393aa5aec2a49d5098e52e826897a59cae7b09))))))
(br 130
(br 104
(k 7 15 0x57e4e8f89b4ed1f97d149dabe49d3d5ad2f47d3ba2d442ec9baa6a33527eb293e63a5ea1c94929ab5925e9b8bb93d0448d255d93e27e7b092369aa4e49d2315250937095d85dc253e4d603292022869fa771ba8a8294ac31d)
(k 8 18 0x424cd404c12eca12728c9455a602b30a32ee128ea324bd1d80aa446552b112349576979628e9454953920292a731b2c4609329c94a54c7566d92028c88097649aa672509014651b1454ee03396099a20ca115156541aa91b174735649987a8a515299c88180acdb33510f0a238a6a4091a9d0fa9a936a56c897a6a92a76aca1ed917124a41d75272969dcd5b3390da9aa0241ca48f8fe47d255da530950841c6d5b0fe2948180acc9f1394a65ea7a6e8ea7e4fa4ca31b294aaeb5d2c80aec6ca528ca3b3b5484392e4590a4d9028788141a3ad926aaca3a54c04a0a3a54c7d82c70a2c7d194be12464c19c8549426397709464b194bbc9a9de17676a52a12526aa249921e818485daa63209f1cd124a942bb3b582bd))
(br 145
(k 7 17 0x60a6f394650921258ca471a7a1265d966a12e4b194c84608a6a76c13467247cbb38caf9672b8493b4ace34f44a93e5191a9e94a5495abb1525cac6420fe90b8cb38c85db44548db353bd2b0a59caaa56a565d9632194b54273356085693e49952e32ee4215250c86528c9215051f2432984af447c7f594b5585533dce39c85c966f738e428cc749488b909352c4a54a51d21e8ea6566d9)
(br 142
(k 8 17 0x8cb051b0c760c0426cb3305728d9329b88d932b309726d824694ac761b643e93e7798e6cad46c902a8a025896b29094b0cf72b4b56c9020e259ac25692ac32256226c8dacc9f254e331c816089ea529db64b127c4b8fe4fb8d73210e347d724a96a4c8c72cc992ed2127d833917e6c9762424cb04d98d8d92fe525caa427aa196656962b9126aa9764ecad7baa64211263b04a513b534897ba868f966a99ca320e22cc9390aa4b1948ac95b214d5194a602d528211b3be5aa91f452a83219489d96694aa4c18fa02d11324a5195484990255513291773d3dcb3112b938e42232f7132e30c79cc7d82bd)
(br 151
(k 7 12 0x182688c13466b39163192364fa822c29b9a2a99c8d196ca44a68a3067301112498fe28c87a4c7f808d116669a531b4ee3f0908d9369fd8d0f2a25147f28e832b848ad43c59caca96c8549b35113eb1506323bd4114184cae5213f2c946b3254a94d602ed)
(br 148
(k 8 19 0x15a508a12b4a955d766193eef236a6a8aa08b9a8a025a8c4b4d3b54cac5d9a6959864fa033515327ea22ed2b27d418496abd15a368b34dc974049f28cd35096a13e56a857a5f8ad08b56a564fb4cbf21552142a9952bb2fca0a8a9a97ead2d5b32112124c9f5e936234a5184a32157231cef344bd448ad24e9689322d5727cd3a2a1222e56711264596624e724b51b2766b47d7624d3e95a6ed10b3d151f5696623f4b4ed379ca5646c388daad3bca32cc59a4eab21548a331d372bd2b041a57454693e20d3b27d3724cb334d5a57a5a1534ad064693e38b8d372cc931a69ba24aaa925690a154210aa1346024ac9b464d352d5f3bca912680a853a4b521256aa9664eaa562d5)
(br 118
(k 8 20 0x9ec7d3727c609422ee772d49ca2aca9eaa32b09f274b31fd828fa4e9b85094560c265624d375857a07f28cb384a9b2b2f5725a963411763f8b99597b25145ac89d5c97b350c4ab34d95a4e28a5896b2b2ce8228c9916150e8a3f946a99ac045896a5e93f2a32b2f6762e4b12d6821732d5a66b192763e932495190b15d933351728fd05de2a6a2cad5547c95a4b3b13a46d42a290735264ad5993526552d905e8daa12c495ac95a2ec43ab50127cbd54a322a4ad6c8bd0ef2cd86448ad5ea845696ad912ec10d32ce362f4974acbf24cad71aa4176519168f96695926952b5522a542d50c1d092b1cebeb19d885212a99c65c4bd9b9aaa10852d55a95a251913e56ac454ce69bb668321)
(k 7 14 0x30417353d7687de5525c89baaa4daed1f2b4b943d622aaa92e67b2112a3dd3b5090f4e84a9665ede47b95ea14ee4226aca18553505654eda22cae32357339182589214e5c71924227f45486329394d4ee7301))))))))
(br 135
(br 145
(k 8 15 0x295325c91238942f95549ca6aa4b0454eb63e5312772159882ce49a9a331045ae5aa44c842a4a598a4268942f99ea9c275524c99aa49729089d22cd12e4cd7c91b274d52e68e3554626430be5210f6a1aaf4761ac49a8f672952a28a96a92b848a1cb54b4c466a62689ab3d4d5f2354d13e6731f121495354b55347502414f98d840942f924a9c94305554a54e8b15c9213e54f0731ad3a4c86549acc2649359912359068b47ca99732b27d86d90d527450be6b630c8749c7328e862c5391aa152d59ec8496aca515534b5354e53af9236d9425ae1cc60962d513d7c9829aa750936656424f954c9d3663ebb)
(br 149
(br 139
(k 7 12 0xb946d195884593b013b49292eb7a32b12ded9178b118ed93b468c04d61cd27102d73facc16250a626b6ca3220c7f18e409aaa2aae6b80b0ca2909305aa63a364d92d42501a9852a1c7326d061830136586bb)
(k 8 18 0x2fb5f5acb597b452e460d496197b37175645593365a15b75202599524ed654b334d99c951186599374552d374e5559094b8f880dd54355cbd265372aa5093b399ed4c365f2a88f92e6729ea4a544b1364cd8c82a59a9ec6c815153731e02608a5c6d3d98d342be9e98cafa1cbd151554d15da3e808d12867a2ee4353535f2d52028c8b12373d6c89d2a4619a38329aafd654b162d9334a9cf5f2232ed404b11833d6acd44f4b9344d718263bb44e8c176a022e562d52f5662624ebe4bd182ed699012e41d46351487535553582f4dcfeed265872f15f1b66a404c1284a31825c9424b8b12852ac320290a32b31524c94260b4ddb3b))
(br 105
(k 7 14 0x13d4648cc04b917aa4a4a3053d46e6a46e3214f1b2cc6094259cec46d522cd833590bb4b5abe5d8a1abea6d6cacdacadad721043c049dada8e53c9c28642bba99212cc59afd434c5350c7378dbe450c9bc6d3b76cbc277210a91fcc19ca7b1b809da305254e976277214d5312763f052769e848636a9305da4dcc1464f93457654e3f1d)
(br 93
(k 8 15 0x3bd2d26a8ea9e39abe9bdcd471de4da4c262d757c6b20c9326e2e53d83a3d0c768a9344ef364b126e3a4d4b152df250e2e3e54b8fd4c414b18f917495214151d11b82a6a9ca84639424fb644f9dec112a459deb1a1b0c2d5de50a129c8a7285b2608a71aca35497a6382a64232a93371a26c96273274549263bc6c6cb1e0a14e35946a93444f916b1225aa2b4a727d050a71aca390a32a925a4d9b2d11528c9a26aac45493e53936c18e95330c6b237430c1274b12868649b5c90a0268a3284a6e2f3b)
(br 81
(k 5 11 0x26e7696298a026bdad2f2be7798e97d2c31cd69b18e7293f3b)
(br 97
(k 8 13 0x48531265171255562f8b4750520b1f0bf3bdda6c89f80a3e4d5214c51d414b145a8f6b26a82a3a35d3731ce59789bb662e414e54763f4b23aafaa6a38b19796d485da51eae8b8934860a9b13a8ea425c9aa638d94e50125ea99ca8bd5c52db6de304811de8ba3b551df6b498a8a428cacc72a42d72428c932efc1858a026cc5c8ca42ed4768e2029aa42ed2429ac1499474e58fcec829b27689351d6651c654d88bb657e414769f266a0ab31317ca0abfa79171ecbd91663a2e829269b9b845937212cc6ca02a9c5ce56b84ee429abb4bf264e519a4ca729aa6254d7e59be47cc163f1b)
(k 8 14 0x13735c4f4ed8b87797abe9d9cc3b4d9ad94ea3a0c7ca62728778b8c1284c745e6e45d7e77a4c809176ba8e45c9cbe6b75328eaf89da42a9ada9ec062e24e0a31c9535ddb4313d9a89ea026b254b126b2f28e978a59dc85da2c430642ed8e94d4e5314d43fab6a7a8e4854f5f264809da266b72f7c93947ca4cec8fcd4b9a8eadcbc689829acf60a2c4486961ec99adaa6a1b6484bb45165e56e7aa9a87014ec9da4d478b8a7a5f4720b1f3b57ab3)))))))
(br 128
(br 123
(k 7 14 0x15b5acab1524ccec49d322a562c12ee2ee30b32eda222c812ce4225ea9cf4529773148471ca62f1b094b349ab0566559c65dcac1369aa7ec14ed2b55d1f2ee2f1d11f27c9d9d9c6d311d609461ca723490a45d1d28d1f4e5124bca334e122751b408892c516274c14f88ba829aa7246a5258aeda2d5)
(br 139
(br 149
(k 7 15 0x12e9b8c141b0cd11627caec5d9a2346ce4c44cd04a0d152a30499182c32ce7a28ac30d6a9ace5e4a59b09186b9956a9931475494a8599b35b53549574a495353167734de7a525295ed635354597868942989829b38cc32cd623e4afca59b1b2828e8adaad5757cbb1dce32ce7a14aab9b2e32cece38cb35884e98eb32ad9b27)
(br 141
(br 89
(k 6 11 0xa12c4a930499109509b2689321ae5291d65549622359a4edb4978afd1569486521c64ed164e1a2b09535b54e7a4f527a389351e767b)
(br 107
(k 6 11 0x6b18d4730eb9d0c45a8e40a0ca98e616a72d6c6b51d063544eadb47a1aac7f0951fe862873d23a6ac856341506307434f66ebb072e1e7a94a769787f22c735f93a1fc732849d1ee6ec3)
(k 8 17 0x26282a7a97b0c931492651d1bf0e414cd55898d24af4752e0b566ca531416bf4311d3452693a76c1ab773109308a1b491a72a7b372523951d4a65e354c12a5625a4815760a1126aac4d9304a9286429e9452d52149d1d28650cf52ae31294ed1d5253d25499719164bc4a9325690950cdd3b618305c630d63ad99b371ad26a9861ac649d6c718bb61ac7374d9dc4c64293899344959ea5e8286092b2f51ca3a7eaec85052b697a4ea3cf5c60bce3b991d30cd50a12048d3948b294d130536579872124260b0695416868310e5a8fe4b89d30497398a53d92a5cd454ecc155aa6264a5254ab418b13049d2544aaad264589320d362d49d16a4ea048493a9936586bf)))
(k 8 16 0x90b5d1f121a4aae9b4744693b5498e5d9824c84eac6d52c4adaa68e93d20d1d4d536224a150d7655b043589d55afc6ca3a4c8d955d8272cee4e24e5b20a6a889255829b152589826ca4ebb26a8ecee7e4f49515651676bf8488749d3f26c4d9561bd372ad774310e3d88d938439aa6092a834da935b13fa4a3a509cb3b90b8c58932a9a5e2bc8357cbba18b51fc60d6cbb0e522cc12bd3757eb630536355375dd0e421824c9164a577438486a902a2aaa5d94aabc251d176ab94a72c8676c3)))
(br 130
(k 8 21 0x27650e42d3276c331c4a49b47cd94e8d95295a4c9622744293aa79dd423645592ecd2750223f6b51c58c8516609215a55d284554e4b13049d2652a13747db2bb0873590652a7e55afccd1459ca3a29f294fd1d909219d8e3a188d4863ed35484dcec4dcdcbba8e8f9a74320d2f19b29688c126456e5ea2a3e26c939fa767719a9c93b58c7f5484c8e7454ea3429553695995d524474b124cd9285434bcb39faa4608b3548b36cb467a095548814f53a5695b4dd4f4f542e313a9c9824f5429b1494e67ea3a7ab32531f63c6c50da66384ca9e8eb4d7b364b14bc8b0a9a2ad26cacc5151f51d435997629ca3acc8950da6f9143a2a3a94b444e53f51d1f59b1e3727)
(br 141
(br 118
(k 7 15 0x16321052c851258932a6a542d96aa2a7a5a55f2d6528eaa695894a3a50e76d3276a991655b5c94b8e4258a5ea910a4e8955152157d2f4ad522a539275822553258acc2a4b56997661a3a2a4b54a8468e23e966a9262aea84a52b485356422754d58a5ef909521d6a568955293a2424aa7ae350d5320c932ad1f0beafa5eb35489b2cca927582c7)
(br 106
(k 6 11 0x263490c159c25190956093b39344a4a32aaa73211395a55d2fd3a15f30a84ad90be459a433b13d2aa57c85425f9a258ca416427aa1c850a689a551225831d)
(k 8 19 0x94ad444b045ab6459a6429d524e8fe28ea75a9b21424eb8cab639865d53f26f4709fd15695d5534d474a9a3aa6b0c5ab452a11a41aa63f95645966a93442aa8b4ca7e54b64a9a5252a744a502549a230c61d4d324dad57e4b53923411b4531ce59ca3298d34a1a9aa789d2ce722753f989314fe3f5308d2a68a638612048525d6b296688b1867f2ec4c4ba9491243ac2224924cad45f9769d2a426cb35868a5ab35625542cebf435153f2c295895e5cb359e8615d5dd0c69a9cbfa78b3575318f89b29cbf47e7f5329ea185fd7d299fc753712b4dd8620caf4dd1d4d94e26d7e29ea91fcb52bca1698af26c5fb0ebe59d1e4231cbf073ada6e5f9429b14a5a92a4ea7e10e9ba84a50c65090ea2a758ee31454e59a4c9a263942b397be42d4c1366433b)))
(k 7 14 0x12a7293a51a6ea3b1cb309c9ca8325d8e265675b1217ca3a8b173b1a8e938c126449d9af91a260b551d559393054d13af921290b54994a51d61cac156f94a51d95aec62daa4c9768ecec5192a4a53b908c1224816aa3ad3)))))
(br 130
(br 105
(k 8 19 0x8fa4a918d729d251de3671c8494a3a2acb3908262bb53cad27dc72191929354ab93909296559762b4bb9dc851d8f86112f4f5399faaa849c4af975494d52353f2ce8e38ca1bb4b4ca6721dc892355a47d77211214d53f5168e9393a4655a8147636a91664a97a54a129917a8e861a3a6acfd354263e4251d8d85992f1b1aa55c7e42c124a9187515694aee3e8e89923ea496619c7f53d1c83106a494ebb47636d1176449029085a499295c620d4e59d1c4855144933394749d053c849d449a2bb8da4ef9)
(br 113
(br 88
(k 4 7 0x4daeca33649f232a89466ca369d17e5d93ea9)
(br 76
(k 5 13 0x11747d2f13b84a7f234e51b47491a6a6c8fe94a3e97a328ea728db0cbd)
(br 108
(k 7 20 0x48cb32042ed3727ea6a6e9aa769cb1c90a528f9dd3d204b38d8c79793e27ebb1214fd354f5763da7cb32064628297a773f1072146e2e7ba8441a722368ba0d396385094b1b14252c8d175d93ea90a1504f79c93e9d)
(k 8 17 0x27447df24fa465062e408f9908615ea2427b4531c7f27294a4a6a95a618d9ee4a535494ab97a512b63e1f497a2e91a0c1dd3d50e3697a47390872152394a2e84ab4e21ef2f45d3f4d48917a20daa63d1c4b92a449de7ba47391064492f48c8d43ab4418898d9de7ba2e3548591aec418ad6a8d55dabe4222e2953d91a0c91ce4bb2b6624845b31c91a2e17d1958e368311a448da4290e4eab50248d3ea914f4dd438d841ca495176f9106851123e4c37512a4fabc2252961a8e6d908a39124f95a5d95f2109ec6cf748d064f9765695f295492926e6ac778dc8454a7b239c93a2ec90c5d3912a4f8da4e9672346c8fa4294a722b4951fc838db1e12a1))))
(br 97
(k 7 14 0x1254ed1d0bb779662c4c19f86b9772935642365090d55d9af219dc7d3913994860cfe3f2313a6099a275b213b1f2873d35612638adcdcd531e431704db64cd304ad2c458a56422c49512a9c93ac12644e92ea15984d92b1d1325092a830a14daec9fa6a9bc7df21ae5da3ad94f62e2741b27ca7a92a2f5b4da121b49d3e66e8fa848eb058f1b)
(br 141
(br 93
(k 7 13 0xd1294ad2c49d12a49b0468a8424ca4c8e6e7715f2849aa3a9ec5c23cfd271239f97e86830634fcc1a1942399263b8d9284c141c7c26d354649d60929485426c962d71a27c93a508d747d0656cd791a9c26d2647d06c7)
(k 8 17 0xa550da24a942409d463ab48b0954f4bd9c9023aa2e8e95abf0ed1f4f71831f4594263a2e8313a60942a723290b5c5897a2f499b494247c7cd3d43938a12c67a1a23b642a91f2a11ee813345094ad92324ab0468a328497a60a65065a4b12746094240c2493ad290b6519264ea2a44a4d93b553212f5611b2a12644d4594e9524a932c19c89d242a11174e92ac113a465176094246a644e94e669829092ab16b866aa4992c55a3646cc853915290ac24b92a9c932c18eacc59a860d968a7e63ca5091626aa12a3c85193a852b6509254992cca1306724e4c726e9c932c18e8b14e499284c7568264ed3e9435b1ee8b9db43418285b276962b31632145dae1a2832754e9b))
(k 8 16 0x5391a56942529624e97352d3f2750949ac64fcb12753551921274a13bd35a1a3b1f09d2ad294763ef70c72ad265a44ea3aef26e86284ab6b9b31713a548d13e59a4fd276c919608a6a8b1f28a4fbdca2a4ed94a6123de721b31728a54a52f79082a6732908b4fd062753b4fa3af71066ba3a68c7d46262a7be545304d12626cc5d270ad234d58b94e2b66a94a92f74e4609a2ef0ef2cdef21558c1354849b2d74dc53962f70d94a67e4a53f3e49d84c7d7723)))))
(br 123
(br 139
(br 93
(k 6 12 0x2c24b52347c8fc85096a9dea90af4a93a4f9264db0426c9327dda4490924d7aa1095224af27c7326c9360ac424dde0a134ca48d3550616a96cac9316246c6d36d1)
(br 141
(k 6 13 0x204b1143555023649bb085aa6c54acd6250ca4c10b54b65215296ca566d10b1a48959268eb04a54c942948b3548992cda21c72b475b3310b14bcbdaa93b728e32ad5ba3a3aa98568e79f26d6721)
(k 8 17 0x15aef1823eaaa9894217a731ab2335cac25699554a124d823047f6aa42832aa6c9271cd067295abf252ada76a094a588854863a264951ec2ac7b41a7656aa44b93a54ac57e103094853125298a42a9284b16a8951033512a90b54409524a893a7f194edca9909595ac51d608b525290aa44ab057ae30e6418265ca254a141a3ac17197e68a6c9192725d2148d564192d464ab95a8cecc90a3327155a2a4f6315a4fb8eb61c6b1d6e8649d164d96349cc155e9612e2f8d681284b122c58a3a2d2ab1c64b23ab928258a3b53b18974944c6b2a6a32992c51d52f164d9695164ec125246881274972348b26d2758b349a935ab88d2668a29549848734d65a4d9314d4a94264ed11a22649560af656b3)))
(k 7 16 0x28e40ad6aac84bd3449f15376a8e41a5e408a9254ab0a927d319788b27ca94c652d569854a62d52049f345472b26c0851ee5255a84a92e4d92749b30656b3060caddabb38c54d3f1cc8b505764093e2a494c85c6505214c6562f4d18f8d12757f23))
(br 139
(br 93
(k 8 25 0x2752d141215291855a12b412154a4e97a9ec24aaa86b517a42846ab5f24f9364254a5ac8418e87254e20956a98e9e9c612255599881455656d4a9124392655a52f96bc8d674dcef47c48d0e3ea6e4fb8d3b90aa44254b3587193a63c25354a83bdf31b286a3a129bc8d1f073236a1b0c9b2adf2e34ee42a10899092157542528a130c77a3e27cab2a5c72112b5094b3d7c8a524ca92d50ed91369e9264391b4a89ed0d370a99e90e4d92b2b4ec8fc8e12d111f4aa422849d27dda2557ac114526d213292b2249b39a36224d927ca97189b35d3ab1)
(br 113
(k 8 25 0x1f24090a9aa4ea2ab4a52753128456a324ea6a99212a93651d394bd095a76c78497b5924e6c8a996a7e14252b0c46c7f4ad3b395425293ac72a6133d27e959298d89f4ad41a28a118541969b32f16356e7e8da5a5591b4c53d506124b4408a998a83095689d0f94e90a46a76a913ab9728ea2ae3abf13a5a852c249d13a63c64852d4bd475122153254942950ad27cbd2ad1226c51d5d5253d4d636ada5c9f5c89b56d1b236c74d4ed2f4d55091b4d51d6c856e3697a6a83212abaa6adab5274fc9f548e59dc8430c99234874adca6c8449331d12eab92a5293250b944acad2726c9f5a8e52b49f4e952b10991ed1b106ed3550e1d5592653f4f52a9097ec1)
(br 77
(k 6 10 0x2248311263a4c97848b52848e9de3be12891312fce57ca76360ab30c8384a2657291666096a4c52124cc12d636ed09951d1d2b4ed8d85b2d656b1)
(br 85
(k 7 16 0x17e59c6c9391aa1a429ba36d92364aa248d9ca9d1216b9cb3d0bf35d379186bd0ccd2cd2f126bf0d746d7e97cc4ef4de5235d372f67b0927a9b9f2ed2969e8950d725682cd1aebf84c7d3b1b24a99a47cd93b65a7288525e45a969ec7c6399a2563e304a59ea74345294f4d65284c9accd8fa8ed9262ed07348cd641966439fe1251cadbe64f2b)
(k 8 16 0xa5916d955c4e89ed6d4b6cc9c22db249c844c94a9492a1b2abd2e3f091ae4ca6e47d294f4d996a7e908336529e88b8fcfd471168fa9721a197b52c94a7a505714fcd758d453063e4dc729aeb1ca4d94f6974384b0c4a4a52fc95a19ae9b85893a6cafca120df223a50a8e56b64cd27476a7b0959c6c1cac32f63e76cec2e4a2a74d509d3563e9e9b2c3968c12945068a6389d6a94b1f157a594b55c97294a14c65e2967a66ca47c89e9ae525299ad91da94929344bd354eda589d31c9f9e8c16684ec7cd53b4994aace1251c9e9a24a99b091f2c38d8d94264f2b)))))
(br 142
(k 4 10 0x16a4592b96976548a958c7d2734d23)
(br 118
(br 141
(k 7 16 0x15295d44b528e9a913214c431d2b718bb4992b284d76197a699554fc9cd349cced471b32ba594d49ca14dd2bbaaa62f4f90fe9d8f6a39262b52b51cd735acc5993163a6cc3978c70bb24d4252912bd29a9da5ea9aa67a272a6a7aa927aa12252a13659926ad1295da569e8b32f68e6ba845da7a4654353e8e9794f54e564fd294bdaea9276a9947a2969216529ea245153f4f68ec190c24b1)
(k 8 16 0x4ac4bca5a7a97ca4c195c240ab38ca325d42548c327d2f60cae132125a908508d73d1425498252c84872544bd474ecd64aacc5c9429d94154d3b55a8c638893568218ea990a624c9424f4c718e8754c9592721608f94857ee30952cd21a58c1116b1dac90a5f4ba184ea24b9304a11424ea1ca5ca6564ac4494298ab676c30c1a986b27661a8c959584aab4a329452a84959569daa4c190b4e131f494286a7aaa59555a9a8e2ae77099592b6996327))
(br 154
(k 5 10 0xa2aba66ad25d8bb58c6cb4976ada3695c7c8dab24fa5658cb45d9ae5895721)
(br 141
(br 158
(k 0 0 0x0)
(br 88
(k 3 6 0x14307f485872b2b4bb)
(k 8 19 0x1214bd371212ac8b30e564d9de8c8b326cbf3bc5499b194992b2cc485a6919674719a9097e91a7e59d374ac9b2429ca4ab3a3c254e3948d2a4952f4b55144ad525ad4531484a38a12a4a5a598630d2a2553926547514a28fea95f98e15a4a94347085aaca643097192b25690c6543147395214ae32e314268932b31324a8cd4863250b0c5989561d4e3e1c4c0a053115ab49475d6cb512344e4e347d51167472b57e6399b092853a2cd4314a8324292a62a4a9a50ab466a4297cadb22542d6a291a24a393698c84459524d93a2a49d439455a52a50c9b4a48fa9ea1d1ca1c8e43095dbe53b26e28a52cacc728abec84d18f8599871f29ae328e95ad2a2c642f68ea9abe9cc848fa72968e2989a290aedf29d85d92171c2646212a9524b925ea28874be1271232b4cc4bf25e5fb4415e45ae49329eafa46a935eab2128652d5)))
(br 147
(k 5 11 0x28e58d4725499396a6f92a250531596a6a3a72a6cacd34ec55a7e5d9620e555a725dbe61323)
(br 157
(k 5 10 0x15513e90a3e4849597e9fc7daa28d7b230a7959a32f4f4ef)
(br 145
(k 8 15 0x14b2edc6504b14a63f3f0892c5c7212a628cbb6889d12a4eaed2928e569f9292649d3644c4d16692b3448b438b95f92a9caac4e93750d530c6ab6b89d364a0a62d79588929cd94189d72a8c28d39559aa9493abb7c84ca52518f643be43fa62e5282264a54e97227f41a29aa564cd94cacbb6183fb0cd32ecaf304a93544c9a66a9829512b19ca58f6c3364bb7ca1c285866992a5c952608ab4a5ab210ab2547b234777c88d598ab7292990a7ebf71c253d)
(k 8 18 0x121294a39489d29d5671929156a29532125576514b53352d48632f9152449632bd412645f9b3092965192a51d41484d58cdac2561258aec2b5392ee12ab15784a6ea39627b0f62849d5d9564a933537c97a05694a4ac24b108b84dae86112b2a72c7c244b8fe8cb8e9622ea63d8a1275195dbe586484b3506b64c54b504aaa7ab2a52b3ac68c93f4242ecbd2ae13412429eace8cca6d6252b2d2c909a2a8ab33d2d6b4d04b7aaf4353ea621d29464bd36494a32c3212bb212b3a385ea52a0dae72f90b5a97512c65b4d95c7ca393e7293f276561aca758c4f5415586094668a24a72cdab1f8492b61cbc15652a26560bb54c8652d3))))))))))))))
(br 97
(br 145
(br 108
(br 140
(k 6 14 0x40977413b4a30b12148946c43a74b36b94da38cd4fa3b0312a304bb4f91d4e49f25567054a48ea5313)
(k 8 19 0x1468b1625195682a549308b589565d90751be482a7c89cfc90a4a27e5282c5c4852983a1e8ea2f2b2425982eca52e54ba1c242c4b930687218b8959ae5dc263e45cd78da728e8afacd21157a1c5c8b9af2b14a43ae4599969f878589474327cc12cc5295651c860a57cb32749945d2b8994b1669cb2ca5172659ecab46c4854d9ba8e6bcae067f10216240c5d034ae8a5267a45c9f4ce529c9398e8ab8f67321e41a04b92ac55cac20e4f2e5574f57655eaa87a3aa3a72173072ae5743909214e6828d090d5d370ab295965c9669f13d5853b4eaa69b91fa2a428db5d1d23f390a6a85499b9aea2a732b8187c9675527e8db5c58942bb1429f304304a5aa9766bc84aba93398285fdbd1f276ab957a1976a593195c5c27dc65fa3e872c2a9a565d8bb4ce36d787840a54b345d2b4de2735))
(br 132
(br 140
(k 6 14 0x27c814c4b348490b04b91aa5595e59a567287f1e57a5349d5ca7e1ca9da3d3fa292b394bd51c7c908ad2ac9f6093a518f25caec2cd72ed)
(br 105
(k 7 11 0xf935cbd39428b074dd4756c844860e9311e9f11ead8ee9b9ae4ae265fbb49ba262565cab694c860e4f9474ac8744e1ebb0f2988a5aaead35d0f2eea62b539514d78190735c772bcbb95840dc5414c5cb1f)
(k 8 18 0x282ad354a5296ac93e51a2682a8e9d24272a4c90a7e95bb49ba26959ae9885cc6cab4ae86395212cd2b1451af4ba1c5c5f9663b9966bc6e527f26e95a626091722ea3cac9f15e6a99a6097321296e513e5597e599726092143c9f2550e338504c15693e5c94a8b1825ca42ab46d2b8b852a2cbdaaccb46e6e7fa1b8c1732143c87459214f9534a946728a320a3b97a6a94328d4a8912a4fb0452946b93faec879aea5a561ca959668b9ae5da979f2a672d5e8245d2b608a3a2ca0a8b1708751aaeb8be492a52a2b94e31f14b44cbf335378b9669fa56728899088150495a8a4aa1ea1094d552b43d47509aa5b57321718b92845194124ca350c85da14a4fc8487883a82490ee85909464ea84792e576494224b9b6d04335128122e8197a87a863e8d)))
(br 140
(k 7 17 0x2d4e5335050cd46d05989e419b411e5f28915d396668d929a2a0499a364a481a2ae446df25992a5c91651a8a9591d4ad6a66ac4769762f4ab204b5718bb35d2b58a8e5cc85392664fe3ec128a9091751d372b23da82a3a72729f260a74b90c1485ae4868e8eac6664ad472e443b04b5256cd1414ea6ea3a969898244b942b4d73953235caf58d145c8f260ce63f030bcb05212c5372e5c676a5313)
(br 70
(k 7 16 0xaf966e513945cad19a939490a2ae9fa368bca4894ad0f51d3d71871a526d2524a8c249252855d855e0a8da8f2976846d3f56976a3a5659ca48285d23671ab4aa43d173b4e3416ea7912989a66e529294a7ab0b35632113e509662ea4a48f4f96652c84f2428819de4f966a4ce53ab9)
(br 105
(k 7 17 0x4e94a2757e257214f61e4844f52b90a4b0f50bb451d423e5ae95aed3317aa6822d2b2ae42a15d99a4f5334e903074142845796a568b53349ca8512256a15dc860e72ca47692956d771320e4393799a529947c23dda8f92b47c77a566bc861e4e4cd17643c860e4e5218293d3b49947e26c11218983cce44d62695ca63e50855c84873e4e55d9293e53ab9)
(br 63
(k 8 26 0x8e8a1c5d0398a6a1e4859ebe420692a6ef95352f4f56aa299a96d844e99a77dc41ca5ea6a95a3e5dcc4d538e1e3e56196a3a09dafbe606a2d64999da16a3bac5353957671866a8a4aac67b4904e99b314b5622c63a26b315163e4b6b271a6450e5a8ea7a8913a3099b050ef7c9128ea874113a4c5c65d9da30a3eb8912a0ce49c8cd4f52d8bca4515ca9bc4c9baae16157eaaa2ca4949aa8dd1d3da18b17793d4ac50cefa3a7a95ac458a564faece38788925266956b1828baa5a45a568d956b1818568f65d9caaba572989c8430a5a9b9034749ac3d1b7c90343e722c4bb176589c7130bb4adc70f40e42b90b990a7222e43cf54727d3347cbb10e6bce45693e5cc861e4860ac1)
(br 119
(k 8 19 0x514cd26735494b54754113338f02b8a7a41e832d4fcc11da4c92a4153543cb54cd3a718999c676d854147df244d075091343d474cd3741c9aa6e9d5cce44f4cd99899a8e9d38e1e8e899a74e382a0676851a6703414254874ad6a6092b51d3a51d1651c3c43caf4adf34558cc4225613e5497688944cad334b52adc672a7a27282a1e89bb58238cd74cd5b51c479c73d3952b28c72aad622c5732104e95b052253d5b571504cd9ca8a8fa2e968bba6e959aea3a851741c2153950a7a89112a59090747c895052d25a42a9b4545d331394ad13214fd7213f2ad5aa3a566bc856229e8b932bbac5cb29)
(k 8 19 0xbb38d3d3b427b17414a3908ed47e1e9f8a3c863643e5a28481214a3a2887a3f39515414b51b4e94143dca66be44b4e594a3e71a641ca184e54599a51956f990a4a0cd4fcb5a9a2651c849dac89e9aea39ca51c3d0598845903213952d4fd059492139682b124212b5d96321839ca1769bc86269f9295755943d615042957671963218bae441489a0b592e64298889a3eaeaf52b4fd0539672c125a9ea268299a7298122c872c469204ac9c4ad9c6bc93294cb41c53b4539438b35f21ca71a7a30be4b9a4907a082760a95a0687a3ea13354122694a0eb99c93338cb952441cd799889dbd453563e7690f71ce4996087cd75454a4e5306622524e50f71a7a4a50f4f57676a84a511d719da998ab9e8612cc871a47115b552ecd7396524aac42bdc6559764cc95589da9eb044a53d4cd7627cab71ae64335))))))))
(br 139
(br 154
(br 128
(k 8 18 0x1630f2b258ccc2943fa765695657a645673294ac4c153666294a1aae95e661e5bcc74dd29536961624fa330f31d29c0b9420493568e24c8fa0f2813542fd3d4ed5999a962cc9f87a653a508bca32acccd835d14d959576060689a76264bb284a53044cab3815366631d375369621ea5a7481286bad908b4bc7f47d325d824a65623e8e52c25693e4aa04d530232c92991853a5097f27c2ed6234a92acccce56085793a60ccdb34508b2b2795755a1c4d5529615753d2be4da962ed4b55e664595ee55892956589508a56c863a8a9bd649528a559aa72c64d94f58321)
(br 148
(k 5 9 0x1765ecd732d625cc844cd62cd4ac14b58b94cd999b227ccb52cd99685d9c6a12c4cb3664313)
(br 144
(k 7 18 0x11f5695e5593e754f4abac228e8fcdd1b38c38ef77932cf2a293347eb238cd747caf4ce32b10c2669622ed1f4f4b13c8e32c50f47eb2a104b9431b8795627ca12948d2ad762ed3b8f8559748d11b612b52558ae4669562b640b5caf4cc7951d0f2ed1350a7a2ed4743d6225cab27d721630f468b12acb92363a2354ad9)
(k 8 20 0x11d47c81ac64accb2ecb95e686a5a769bc3c57a9a2e57960ccc9bcfd2d5149b976ada669fa8a89a7696d841375156271da4d247ca138d32474475824eac6a39af332665da3f3f52c89a97454ad2d6c8bc9764f93a8fa7b1340c95a5ad95cd04e502555787a3a959766bac49f10f52f02815042e49d87b045d906959834523699a572d6cd2418e39609614ad413053a2adc62663c91a9d5ca3e09d89a3e82b05762754b17260d74177612ae668faaf2d07f2e55a43cd747d4760d1499b356228a812accd27e47d5b9b8bb35ec2a2ac44fae444cea3c8712e4754fcd7589029d1455893a66a35b31905dd0d3b4accdb48b1ac6ba9f8a3a6eb147e0643e3612b87a369fac51f464bb7291b4ae8a177435bcaea6f3b4ac9ea5f0325ea6ab71b2373f515b331))))
(br 82
(br 108
(k 7 17 0x405255053f4c4810b323c9720c812aeeaae8b92ed3351ec292c852f44c459765792eb114ba0a4298a547191b214772ad664191e899ae4c44a9130927a4ac6c2548923c812aeea429415d64b21a19fca6943287091123cc74a1ada8ea1f21ba85128461204794293a8d)
(br 70
(k 5 8 0xb9494d54243c963750bb38d7249a149d25295a9aa0a0222612e5)
(br 119
(k 7 14 0x254bf5065a5abe4959418f9265d93a3ca6238d4b27489409424f61f092965f91244e5a99ca43e54b4f5255a9725a5caa0a52b10b52ad3b8f9292ac45a864f8fe87956b95d8a1498bb2c283aea92a2caf2d56321)
(br 150
(k 6 9 0xb1afc4c4ea0e5a82d4feb1afbe457df2a11764990216a9b588bb50a3f210b132cb57c9424ccc4aa91e9894309)
(br 132
(k 7 14 0x48490d0d1f1013f8a0b9495388e3405369914d2caaa8e2a6d0e0250d314ea3e8115d2f50f9ea9a8f85ed0e82a49022ee42b909da0a52908a0a4294d0ce240a249e93d95849afc224ff3d31e5297a1e206624f5314a481406435f2524090a2ec9322536a1)
(br 78
(k 6 17 0x2ed2b55d251c51f2fc81cf4f226c26e1e81a36459fd255256958cc505224994a426e827ca52565294c54172c04b9)
(k 8 17 0x1025253d5a662a0c042048fac9122c662a4899b4a4aa0be5292e422cfe4d94228697a367f26cf257826c951eac481176b9286c21e42b3b13c894e21728fa9279204a16aa4a236929fc1c5f2a495946d494f49dbe4f2892041e4d52ac814da8446c73204f2b110255c7eea4c53f4ed6147c4d91eb120447906a11c4b9225255ac840895da6e509025c9472e5629e9478f9aa7990d7426c13e879e4a12e536bb24e423e4fe852d2999335b52b7ca9a0f2992254d55c8f60569ac830ada99564b15a6821633d8e8a18b946d3689aec3e666a38b946e7aa0ac4ba81fe869dadaf9b095a2ae65d0c9b4eeb3012831f9093d4bca69727c8af58ccc17e58d84852b686584852b53721136a0cfe520f65dabe95a6c94d0c5c541555291c54d80a3e810812d4e34ad1b4a53638c8b23d294dd41a1ac662e5)))))))
(br 119
(br 73
(k 6 12 0x9d4ecbb998bb87be416d6322e8689a76879770921292a52a116a669ca276a2cc5251c71987ac44ed5a4d8cd7c8b51e52950872ced1321ee34a56321)
(k 8 18 0xa1a2a624ad3171c243e4d5475c72d2630f112284952ace52aa72d6d134bd3b475c72121290895a62a297f0943c3e4e5236b69dc85c7470f939682b097260a42989215095f331094b5213e5c644cf44f4a13356f514bf52ca3a96a2a0450ac35984a66565472ad4b96871a66b952c56a24af334a3912a190ca47c97a9896a4b505494ab25a98c240e4b5aca8f212425e846c86b3295089b2aca6a7c8d285722551308f27d3d2ac9bacc1582bb1094a5813889935505988f92350950959608f9465093948d21299a5b2940a744ed4598a5645857ad4c12e498a7a82a766627643a570f728aaa3a6b9ca5cccd1f11e71a8a5ca8255d1e4213b4ad4587cc499c651d08b3c9825ac850239652b1))
(br 70
(br 73
(k 6 12 0x2242ecf24a5ca3959a204bb164793953ab102cc749543c45aecd75890a4f93ad912130a02486525881b51e39aedb26693aa1)
(k 8 16 0x72a8f4113d1c7472ee830911266a9aaca3329253611e44c88952559568a39ca994e99b011475699a92c84a393a51c9555823d4725aad3e90976d92125e85fc255936682224d91768f9126cd1e42b909228f2136921308bb428e318489668207054a509486b24b6c92940525224bd1c929425254ea848499a3c871185b243c4ac2525508a13551d1e4bcae53d23ad9908a1156992ccad1e4cd80856a64711e4af4951d2ed21729746c9724e880b945c52958541a1abe8c973213668e365251e5013345651d506428fb94bab113a668ab27c71484893545147132d7e8999a3c9aa9d236a4a428e9163cab6024a48b40485275255092152472a7f29184565894a642669e49d46562242e359545224b15c8949ae41aac90a5289a843352955a74b1475b281))
(br 73
(br 77
(k 7 15 0x7f4090aad2fcbb224464c225261494f290a7a1c694a3672a660240512b5094c85095d89091292a5a949c6f95a99a3353240a84569764488f254c78283ea3d3240b0423ce34a4f23891223c72994e33b87f19529598b52ec7f4a8609fc87a422d9e48940ac47c8b3205421ca94d95622c5826584abe4b13056a9d)
(k 8 19 0x60c150905d92ef92a759205622bc9f82c85254c44c94258ca4579c6b0a624088158a524c95b1d1624f99431e122b4af2fc97284b190d041e56250932485251c672d0582bd26e8ea4210140aca44ad4bd2d29890a668e29926e505653368a82b04c7998b515e5997a5ad145a91638b1e3e202a2a1eb5414cd2f4991c5c62644cbe5054e8b525c8b27505475b2365214b4404774fd6a6ca5a8f12d36521409134b4c12bcd94a97a3b917372026c9ae87d1487b8c2548b44eca82a7562089608fa9f2b4b52742f51e899163bac57650d2519b332973f4b4d994c6423c831f56a6393a20c71ab47292ab1286b327cb62268fac49d35cad9c621509304752f49527632b33d8589674327d162c492a625ea52b316a2b47d2548b588c1425664a5095ed0e3621eb1162b527d767f))
(br 77
(br 64
(k 8 19 0x2e40977ca3a41c8559243134bd0f5c92a4c8b32b483184892ad821830943d212259a3352143c8950b8c50d2b38d337299a0aaa9a7f55e66e55152d98a8239444a267f22c1755d1d6f6659e6422427952489608999c6c14863241d5994ac421272a427f0da3c9166b1191dd3184a42755686b1dc971d545509120fee54848b05d524cb909e5195883955a7f2fd3228294a428eab48930c044cc872fc99a8a3aac66260a5a3e4b18c92d43e1214309465454b65214555d3184d04f91e4a2ca4d5808c11e4b143d96305129d)
(br 88
(k 7 14 0x22c951f29492b6d25b19267432aea0883d5d41a1a325cc842768e275f25649d504b926471225ca184c10fa82a747f4a87f1e47d485663b8e4b6a023e63a9298298a82334c1a48e325c4b9ed5750549908b54f4e50e599a4a9699aa2a424861ee3ac8e525556404e3194ab8c9725d)
(k 8 18 0x12180ab4849f2356029903c9cb594751b80a5a2428ca929b9595567695a624cc05f2b51c6156e34c8d26aa0a30b0489959908f2b90da90884c04d63e50530897404eaa1072c049555880be4695a9728910156a7a44884a8e8cb550560880912f95a8a3b541850e9ea42f95c8809e46d2d45aa569f21457e5a909063b9d4566429e98284c1542bb1722424b9d5425a99a394cd4c53221c99224794c4a116b01142cd142668e35c913212fe8f290accc471224f210ef95c83c91643be54228ef9808b940443a84cb3a98230479284bf6a9014c4c14260a9d)))
(br 140
(br 93
(k 5 10 0x304b5274b14a4b912a578b14e9564fd1c2b4ab2d4e34793e2b2f93553a82a264b)
(k 8 18 0x458a3d2d3b4787f564cd1e532ad25c84a426099aab2ccaf0f944982b5132305561ca87af4814f88927e991029727cab5a889a6490a2659a5c791ca4c9665a8f29f5cb8c4a88eab49744956608611e43c982e54c8895142da5d58479aca651d5a897a7623d3b44dca308f290ab499a5e89ab2564f290a3ab540c0498a4a206729f25cd04794c6b2504ea1335913275808cd608998f230a64c11574cc7921341bec04aea4aa2a7e96be502304a2a5a60a05aa4cd712d29bc060a9d0e32af6a9993f43c9fb04cd4868a3cac25c93a156c14848b12e5691690984b915a5a9e49d408bfa1f5d26e9fac24ea5769296999c655cb4b48c29fd14a0a4b212e68eb11564f92a4e8d72665368f0f44d6227cab2bcb18ea0ad914b2f49d40a86406b2989452c4cd99a7e969b329))
(br 63
(br 163
(k 6 13 0x14b25a84cac4057e959671b13e59a625e85eded4d58e522cf299597616259a2cab404bb9092949459a03218d8ab2ecbf99898ac2b1274b327d1b4cc9b93ebb87d0c4849f2b5336b96703)
(k 8 19 0x954f4970f9474d5569211857a5aa24718f25996a1f5564792e4fa3ec10a0b945051b729760211f592f6127ca5a8fa645a92a2ad32d91164792e4ca3e849b2b91564c92e4a85c97566272965d9569592b2acb9a1ac4558f69d4a4406b29482e8e289334d930456529449b26697e5ca2d56084b95314b5035597a56973594c83ea525ead4ab1e52e2652d4ad3d425290794ad5a5ac04bb2e4d92025db04d74f86ca968797e98a0696a64754145abe4b93053a4b21287a360bf2cd165592a5ec851ba18952649f6c8f925ad94e91d4b562256aba8b414c48dc74ab8f6b6c860248498a86b11435351d5592e4a93e4cc0472a8ab68b39898296a7666286a297b0952c4eccca2c6c4792e4dcd71dd3f212c52d948a2c24b54cd1d49445c863e81))
(br 163
(k 7 16 0x1559b976b2d05571f2b0cf4409f25dcc54d354b48bf58ce3292f41c5f28e89755cab505621725795a6596a589c6523e4b155d762edaa176f95ec84a49632c4cd94a6e8ea4a2bcb12e4a1354979097b1b021c972cd626ac8490c7525c18589f26acc555475252eeaeb697b0f23a5f8b1334bf98a5220c9718e4333)
(k 8 18 0x2d4ad22480a6471a82c12e4908d9335f2366624853140682710395f28956925364792665d9ca82cc5014e96a364bb274752d54217463609722a7213945ab64b98e90113d52ce580a933347c7299ab4a1341202a0a3a712669fcc4b94c871b04f92e4995e931212909c4bd948951e4bd2cce51564850fa9a7a25d41729725d4a563590b1474d52f642a293a929012e521a088f5653f264c16066215a5e963213965247cd928a5156594d661224258ca49096639697011459490948545809ac4c5298d89790a7ee309925e02449b25c98225d621325f963314a5453053b3314552e1258a7e998ab90c7cc681))))))))))
(br 130
(br 88
(k 8 20 0x28b0f554bb476c35138d1f4cc3897b751a42555b4908b2ec9ba18bb35e36979de8fca45692e6bc6487a3a1771b14f9ac7d0f7ca2646cab47c970e68fa36d71170f81849aed2f44c9a932a495d90c3d194a89522c9759b648da3e878d74760635c97599012f43fa6aad26e4dc7444aecd713521d165e9c659c3c80976879af1f25eef0b59268b2f4efa1a670726e8f91b47dae99a3b03909e42b63647c9b8791b505311f31f44d194a84fc9b6b92f1b44c6b9321fd2e46c3d6624b515148fb5c9925ea2a37492b5411458fa4b314660647d454bd0744c6bc652977a745988dcd49350d2a8e91f4951da0a6280847a369b9e43fa241c4771fd123cab4449d49b21e44a56422f5350d78dc84274996ba3b038c9314851977b048d8c190890c7d0744c59c6c459f259a4d5a3e4ef24cb38788da628f8fe87926f92ce02cd)
(br 128
(k 8 18 0x16b47aa626e6e6a9674315a59b8c47a8a9b9aa26c972cd833b34c2b2ab2a6569173718335296862a7515b54334d3599c1c5998f2f0a5a19a7294751909d53499284d950e662a699a5297d0ca89833b9093b28721183339a9660ab60cd519639212349d265a71f2a29ba32284a54a8379269d2649c9264c93a9bab4a109b909b24ea95f211a509367735c975985da74ad0f94a5211753638a944a52f4f53729536a163c6c38c9d41d371829ba7c4eaa694ace6a274c113652d294e66aa12958f13)
(br 96
(k 8 17 0x27313226d94dc3bd359c9374d4c71de31d519ace4d989ccc7684fa6c9ccd5b226a89ce54199c0c4d672274ed2ecb098f3510a50976d992c3c6cc24274ed366266b89bce5434261f2f1074dcc734c9d226662cdda21e9b9af350fe9aa87396c9392f57650cd32ee131b099c0d2f9292a4ccc48386a9569accc50c6d0f5d82ce730350c56c6cbb236a9a8a639539bc3dda26cb32ac6ba6f1b23663a6f0f1764dc1db32118e698996c8bd4c4d9267215dc744e8af6c8ab274fe1164ac84559fc974fc9d2ce864c84788b9b9aa6390ea12ccaf07f569065daacac9dab5a62a8a7499778a9a5e9d90740d1e8d93aad13a4ca064ba3a5daada61a4790a0ab25550976579564eb64999ac7c9b98e23655a6a63ab4d74763e47d3a35d1d27db24d51f46d7719)
(br 76
(k 6 11 0x46484a3266ca444c9d949552129da8ad78fa0e8ed0494869c25454d63f31087a7aa291b1f84a842ce362ce268fa1e4fa3ad9)
(br 108
(k 8 16 0x8f224a325e8642879224fe0c51a4dc84ae8b2a187f26c8d9094421f214d90f3fa268f90f47ca0a3ef9a1a6a611565793e87b34236420f549534c2950ea7c9ae94a3e839035595e4fa1e0595995e7cd449f28828c4d0747e829d05d8da068988b266bb21e1e46e724f89520d212268fcd54327d0f3890f09baec872ad358da1e4a4a54d63ec726e2ee3e4ce0e87c846ba1f032529f4690f274ab0ab21e364d48321e2687b1c87a2643a2d0322625e1eb321e979c655a7d36a1)
(br 80
(k 8 19 0x4d5551da7194f8fa0683d6447d3f4bd3b2acbb38d33778ab4da2431e7681a7ea0ab628aa5a433f1773b4f49d97ab2a7e9e9664392f438f9212f63647e5e2ee4b0904dc6d3b43d767191b40d2f84ce4999094d63f311992f626176439aeef2ccc78f8bd8d8afd0d4f14699bbc5d845a82af97a4faec4593e93a1a670708d4d55a2b4d56b9771f90ca4639254bdde46ced3bd1f8192a9d2662ee421764993a9ba6c4ecd6362751b81a1e2869da1e9993a43bbc30cd63ef9)
(k 8 20 0x2147f3bd3194a1226d214c576177218f8712147520d1f71a944d5c68ca3e9508fa33214c57671ab42b4bb2ce36879198f82eea31f43d3998a744eb3413b518da4a8f91f4bd2523e76a7a71848276e2ef2f46d2128fbe6522f45449f4e97af98c892a72a2a742b49d294bd8fa5e3bcbd5549d3e65309a088fa1ef9668ab2549f1850f4244a4da429464985649326eabd4d8f5ac87a1943495a697a771f196a49c66ba6f1b27697c3d0384ab494a6641c9b1fc8f1dd378d9de81a1e252791863e1559b91a3b9a71f2ecaa93f2984a94949f246b364289)))))))
(br 148
(br 137
(k 8 17 0xa2a6b012e4854b422cb3959262958e5ec244f94aaf935514e324c8550c842aaa5a7b0917345958ab94150d554d4f533213454b5de4257a0b35c65ab9404bd9a856d15351574dd7628b4f4d55a1b48525d3e5a93d95a840ef6721c5ad5d3756a2642ed09f224e3909512ce725a84091b212941a7214652b40ad6024cc74042a5aa540c76428c92b2ae4b9328cc75662cd219a892a951963b6424c8129440aae5e9663ed84892b6425a845967214665ab11615f559204b5ab299a73511c644a73215c89eab3214b5334dd62e5)
(br 140
(k 6 20 0xb5264e54d4cd0a5d0df27298f2d5147c95126b4b5155a4b9565796646898be47ca1c715a843a8af94c97a27572132a29015abe57e2249966896a4aa2a74cd125a3ad5631b4bc274993365696bbcd9)
(br 119
(k 7 22 0x50c8924c5193e499129ccccd54949915513d7699aacce49e99a49a434714690ab2bba188755d3d544bf3367652ccd1475ad515554590ab29ca7a66aca5da97432a6a5a72d34ee3e52d3d142528ad5cc84cd1429cd66562b2a5cad3997c2455a5699a4aa9a76b10b92c6424c93b5665b1d)
(br 131
(br 105
(k 6 14 0x2025d9269e9469986d22444a5a40936a51459cad46aae6422d4752949d2e57e66be45f8b947c899099a4e921274cd4e6568b05794a55c8545242b52fca37c8a12b4a3849325c902bd)
(k 8 21 0x4e926bb25caf2d4ab22c4fc6f14b2b405363b4a51bd7d24d4522e8699a8c4eaa24d972a29b25aafc14184a5a9ca8b437ccf4a89035912b4393954d45274b54fd2d5267a13fa1aa6959c54699a7c102a2ab2809b25cd0d2b0a5afa02bba6ca14cd4650d1b9eb1c4db34286d91b31b4cc99cb545334b57cac41f245d1c932ed36126f90beac2429e5f2a515aa290a811f238ad4cd14a66b6463946409565f54538a845d84f956bb8eae42ec9351cb57cac6861f2ad1f280a94d915ab12868f93eb9136a14e6565455554e662aa9ea94a12e5ab2114628d494cd3e2e4a16397e476425899a8d01c57d514557c95e46d0cb92048ea8ab19088d2648124ca18496abd2a2a297223e4cce5454b54699ab25fa7a58a021e45da846b976a2ac4ad2e450972d5908a3a8a95ac49f4e59b35))
(k 8 24 0x14b7ca5e9c85a9dab5db57d5654b555395148d2bcd5909555049952d655f54d72d0c53d3990ab258a7695cd46ab4c22c7b2348128642959662fcb14842b545286424e85ad1d62a599b43147588cb4ad4790856d1d9a5fa6df24bcbf4f545143216a8b3a426697ef9395a71b13a509166397a72895d7d3fa58a39ab552569faab6d9084ebe4bd48501364d75f93f9e8cb35cbf4f4e59799a484d514590a9a6a97a4c82b4a525cbd9099ab1a7a89285f25a6562425fab266ab5632ed2b9f9667292fa58959cb41404bd28672142f9b2d0c5dd394ec51d5a6aa736d5954d7c943510a2a76ad908a595a726a9cad38fc24242a50ad90ac440912588e2b5266371d)))))
(br 142
(br 128
(br 144
(k 7 14 0x1671631b1631341c58da44de2683d645691a5285a95a795887d2c49560d245d537584814ec753c9561031b41d6a2369ba0e795690338d1b20eb558be40971fd565d2bc756089b23689a7b4320562184309c4b5204ab6254a1ad0723d3b4dc518c3435691a8910327d0726d6a9a87f4d49b5291ad9)
(k 8 19 0x4da6269a330323e69a86f941c4c9127cc6c2eaad535f24aa268c88ca6e8da7698be5491c48c8b6a9a9be0531525f2ad3c8a1a32ad44840d5347ed6b51fc59a4cabaa7474d5322f238a62b0899a4a9a7952949585032c3352cca4ac238a32b558cb41594da3ef91c56a136b558a326991b691477c91340a6a4ed49144815854d5283e4f31b47d131c47c94a895ad4495aa69aa9227698a6a8fa3cd51368ca6aab2329a9563ab1e062324c8db034d6662a2a1a242ccba589a74926636c109f40cf926d6a9a82ae365794699a3e9ebe5132cc9f13651c0d354c88fa06899fc4ca6d355285f94699544811551ad9))
(br 131
(k 8 15 0x2d423e3aa94f25a973511395cd848111f4d48d44cdb412649aa5663a868f9764c89dbb51f26672c10ef47d6a9e93550e825cac48da5655889157514f5822d62ac8d1e6a22ae8f432a245c4d2b5c895a935325aa1a6b1b584b92acba8f9b0982a4956174ab5ccf4524898dac25866e2d6a64d4ef235565cd1d632113b4956242a564b93e5c96a1f31b237214ac4592e4c94a60a0490cdc9f28e5d93e95ae5361172113654d1b25d37589325abe4137214ed2b5ca7e864ac9f47c4088190a94205415260620642b12651a12146936a53058ed9)
(br 137
(k 8 15 0x1fcc750ca8a3ea1a25351da639c68f842a052e9aae4991376085ead427c97236ceb92829971aae26ac12d576304b558858ad48576c64768bb38eb238c9b4493738cad1558dac2ab96638d61acaf27914360af2895888d2b29ad453d294584ea5e99d2e95a46912b113b4d93e4d52ee35cc849d94a9a89da6ca525dc6598bb2363e4dc49aec355368cb8d1f0bb2cea28fcd582305194cce49fa968d89baaeb1214a52e44cc9da6d721f48d5896a1127f4d54a81909350a5a892f4ed369ca329aae4305625a94a4ca6b53099b3c6e0657d19276a0a329c99c8ca77570854e572972656626c9a9369ca32a307f26c81b8a5e26e769aa944db058ed9)
(br 129
(k 8 18 0x1aa2ccbd27ca363c647f2347c93244a6cef2fc959661e442ab444ad5f2166c123572ed2564ed3f1fd2b46d332574772847a5ea994955a36e526662a089a9368da56f912eb926a778b95bd533b547a7961a485cdd5619e94735d358da567990855a6c5594990bbd6a262959e4a9a4a4da242ad37492658225b3351cab4fcb98cac495a8e9ca828d8a4ced3f4cd414e4296a6559728d98f3d12f5656260a72a0c94639218dcac63a37314d82052b46d36499564bac4890975fa565985d42ae447925535392ad36a5a894f12ea3cac2e9ae518f2a51215667a95a92b12651a1264bac48d0da9931ca50dab99a8b12d54b2a2206669ca8e9aae49331e32d90ab2d5f24e5722e52b504b5464ab589352645592658c64d3608a39621fc79529835115663a8f1918252a7335265b31f)
(br 135
(br 108
(k 7 14 0x26ca507f2e48d26d4a8b05aa6ca3a95334ecceab9ae4b94755c974cacc4dd3621d4d26d5725d622cc814c9431fc9b52be41212cece8c92ea6ae537a189b4dc71a6f35264b3a9a664dccb9da7c1b47521490a6d722053d4c48f11aa7c854ac7)
(k 8 16 0x4aaed373b51f0a3ce55554642891768f823ddb2144a945d91290af43b64244ab41e54a2255a7112d555494ccb52b5da8fa047296a4b53d395f25457129ab59c89f3bd3713ea596a5988751d364bb8e42b926a9baa615390ab44a9163faccb9112408a2908b943a6c977185a642ad25d352e49f2cdda8f8bd484b926c47a7d76c1232608c18f84b90ec171a6446d377c89da5e7952451c974dd16a59369989b9da36f9728ab90e9dbbc3f93677be56a2933b28651d499dd8451e87531472f686a7a62a4c6c54d59524bda3cdcb093ba9a6e8da933d136599de9b8bd9eae44596a4ba5ee3909492a64dc9bb48ed38d3da4c85821de9ba9271a5a5ead4c12e632b1))
(k 4 7 0xc74de7e1e45c96b3731e5a265cb1f))))))
(br 151
(br 118
(k 8 19 0x57a8f674c45ea84b335c639664e54d958b32bcb18cc053526a25624e7681182d546ce39085aa9a9b9375694b0136428c8725ea2b91364392e49b058e4b51b4044ba37212848d425392e446a873b4656650c5346321cd64192f2b2cd33142e34f8a12c4b9464a35ec3c9c9b29aa621664da6e9ac0463a36a289b9b92e514fe69cac59d1d399086ca724b9732b172bf2ce1e2ccbf21c95c853192c0c243018c92b406864ada69a93534e071f0c184a6a9ca625894731c50983094e64292a32ef02868a9ecad0f849629aa5aaa896985a8c0d2b50d35808b92c52d406322128cc3c84a6a8ccadb313)
(k 7 12 0x2965fa3ea4a57210e36097290c3c4d6728cc4ca8aa64e5459aa86544c12569d98f398785366a9bce626a48a693b398d8c18c8ad554a5284c190c048d92b8991381881909410ab294bd4495e5cd449092195d0c90c6441a4295b4e3f09))
(br 137
(k 8 21 0x3f93e5d93b3923e27651abf5d99a8a4ccc79cc044f582528afae3014f5432118e909c6182a6d153948602275332f577190c171976b9176b8a6e95aaa5054d09d54606a1cb52b15d54545accd6020bb25d012b4b534a85710d54dd4f2d4e350d641e4b5acac4aca248114258961808b1305777913712e9bc3d424096226ea9a86b0d6602b8cd49bae295d06421459ba0e9f9672b13f2d17b1f0c128669ab4bb9095f34d51959214adde28d7a59a3f3b0ef8f93e2865b4d84828a5197a3f9674195a3e40d2b2cc9f96c244d8fea1c9495aaa56cd57215a95aca92a5ab117ab916d35643011725ea028490a90d045aa128090b4d25a90cd63209726cb390a070f4fcbb4ad2514554d3795d04a0c642ccea2ccb946d534de1e5d88ca833795cd5b2ed)
(br 106
(br 154
(k 7 13 0x5453d2ed617c89d27cbb2e5821664f972c18c89eb0551988a108176b04b92ec50b8e430f14a509724c850a825ca72ed5258223e4695a935163230549266a3c653b0311f2aea22fe5aa2982182bb90c1ca889721cbb28cc79c9824ed4554451cbb4ecf3393063e23e4ca729d3063210747cc64391f9d9e48d276b8a842847aa52ac9c92a9eb064301)
(k 8 22 0x212accb428d125c932aca9b712368f8294b3ac9465fc3c5fa971b2e65b51585490817cc9414a5cd461e92ac33d0612eea2b897256ac213b30947515c5614e881a293284c642368f8892f56130be559a89333911f46cad2948fa32997ccc425aa5a630f46ce31df1f7ca840a1d2c50cf2952fdf31b9ca6213250ce63e839474ed398c9394653152613012b21d68e5d53d4067620ea38e3a9e0c76a035f20271ced5a1531dd2b24df2ad0ad7ca8c854095347c9351c3b936818fa59a3e99a033b040676a3bb49b1fdf2815291a4f51938d7a0a32ada70126d1f3bce321451d534ecf23bc712355130bb5421364faece35cc8484a929881e53fa3a84814e642c113a4ca8a1f2a4a7260973212648fa425cc6606206529725998290890d0df31f849334ed4534cc14952183884912509397cc7e0341))
(br 160
(br 131
(k 6 13 0x13b5252b4fd472c4ef5448d34d3521299a5a9c831be4bd5f4c754e8646939272f99a9a71f0294bd449425ad0d358f8bd18e55a72698ab34d12a399b13e45907475cd0c55cad455d9b321)
(k 8 20 0x63abaab8b5394cd998851737590c7c2722ce56c128e95a85da26c8d305356c92b589722569c972ef5549ca573534cb5a5aa6a725ad254e66af98f86ba7463a6e55a56a3a9b1f8cc0c284d750dda1da59cac9b92747554d78192b2569c9c4a5a06146ed95bbc6b9cab2a725c68e554d75953935747559774e5551f272a42a3aa79f61ed614aaa9ca5ec84bf33559ad95351d652a6a3acaed958c72e487295475da974317224eda4ad21a1a3456a569ca6e729764ca963956555539a184eb1d37366a2c4ceca993755686a5a729d9479589760b4e3e13a5e9b25cc7e33090994e9125a99a34d432669cb1d194d49b8a33365a99a96156aaccd395353ba8933545399a8b53953b26632f98f9c701))
(br 154
(br 131
(k 7 16 0x13a56a3ea6d444e8f2b908dd452d4ea8a5ca0426e8dcb48da5aa390e8fce5457ca853d2648fa6eb092b8d91b2de9ba369d96a8a92ac443d629e88da1eb14e63ecd11b43b04265515163e47e72276a32fcb19693d60c0407180abe5da367521d42568bb25c8daa75f65545589566697321)
(br 128
(k 7 19 0x1469d2c4274b15349960537514a17c89d38e726384ea8a4cb95398c865d9cbf1377c996b1969b21632b60a630f0f95142cd4721ea6a2a84a511e65a7aa5abe72ac45092ac73061e3423693656be55f2be6e559c62a29695e55be6672126e8ca8a9c9434dcc756cbb2ad2b59d33565514ecad97655a772113bb7ce5f31f)
(br 96
(k 5 13 0x968b1958b3a1d4b2ce721c663d0d4b18e4dd4d3b515374f6430f27287c7c43e422cd039ca631b)
(br 140
(k 6 12 0x30230a74b95a5452552d26671a3638ca32765a28e712668ab113b4cca2a374758b3451d1f4ccab589c65cc842e44e92ab09666bac65a21e55ac6429c8b1485b2ed)
(k 8 20 0x143179a7855d63a127cc72e581a1a9265a6e4dd4da8be4554e5059d9ccd52e865f9963b5519bc3df31b0b9535595261e51825c874f562106a49729da7a43a74a6b66a22754521d3d50c3df32b058a9b0f3e53f295b32501e4bd38ae61e2c250c3d25335f339151364995151b51e1f311b256855da4969766c93b2ed1bb4c3d592ae77a568d97655e04388d92761ea12068da7f312369da9a81d45f2284ed336731f21e26e8fa970fac95e568a9a969bc3d1b3ca662063f9571f04dd4baeaa2a7c3d5a55bb4272a2b4c8b46d42bb7c9c62aef92acd7565710f246ccb2a68dd7df30f58892b5d715553908b5d90e6684b916f90edb0a3692d7d62469394b54b0f6c85dc3d2538d7321)))))
(br 140
(br 124
(k 8 16 0x51c8728a4caca7d4c45e932d71779ba62968d71d44bd7cbd999370932768b012e4c725a5cbb463972bb0ad2f58f339d94550d4b2c2a197b33a3c3c15a4ea4cb38089fa4d5f7689b90f017194f9994338d760e3b3a1c5ea7eb3a545a89980afc4953a4956ab11255756a56969254b3395455e973211124c962cda3c6cada6e1739d5d6b22be55a745652157cbd6baaf3b9992b4dcb2a662768b3b80831d3756933012669d2f46696a184b54eac4b9a3c0c50d56214b1274bb5c8bb7194b50c8b56d3f639432f66e40d3f4c52b16a5c963710ad96afa4b6bb832f45b5694c55796a668e15a4ed45632b24e9db7523699d94999dc7c28eadc6d623b495ac4bb3bc2e5770f04994655a06a2989625dc7d035a84093244ad4b94288f91b55e8eb115a4491b58c059b4d)
(k 6 16 0x21d435353b2f4b387a7e17eacdc63e4ed3f2f4b38dae431d2b2fe1e8fb646cc853117a4852b4b4bd9d8efa6ac490a56a493e4852d4096247d392752b9da9b01))
(br 144
(br 157
(k 8 24 0xa196665bb4849669c9474ddf30126e53ca3769ae28c9325d5708b5896a4f94a15d47304c68f2e686546be1c4d73586cd0cb95f8d9146b124d9659876dbc932ecb92c54755d3622cc72cd1a24c35c8d4790ebb2f7470932ecc176cdc9f26cbf2e5a70f2a25891ab697ae34cca29769b98e5ccac4049f4cd474797eada566b97256c9351c51e6e95ab6ed4ccb94d8d9285394680bf3725ca51da4d4726d5b4acbf2e4d769c0c565454e4b326f0131d0930686285012eaa1c25a6236b5c3d014cc31cd751e1e51e022db0f395019bd0df31f12b3b63e2c25696a5991a11b3751542a4bb431d377cc7d3d3042b5764d90eb9878a2a9e95a3e9bbe4b958a661623cab463c3ca495b2b4e606ef)
(br 94
(k 7 19 0xa1942f9143063d1c93a1be516af82735357d47a1be57650d5f546d6a599614252947534dcb995c3ce315184ac29c895a630f7cc6d33147565f2112afbe4a3ac4812e4fe28e5fbb5a70311f4dd39a9a8e5a8a3a8a9eaecb969c1c8d)
(br 70
(k 4 5 0x23ed920687a8487ac501)
(br 88
(k 7 16 0x12b7cd1d49286a5936a4abe54d1b04be0e86a5d1c9b23695d7df30f2665c899b5d0fa98baabe9b5452b55cab2e68f032069995626f5343d1b0b5a2cb3c1ab68da565d957474ccafa1c7ca19724ccab19a3c9565ad0ea6157534d8b5566be1375116b4316b5fa3c1c2acaf818b94ccab38df2ef)
(br 82
(k 7 16 0x8f46c81a3679768c734d334aca38ee98c6d76095a966344d0cef8f881d4cc1c7d022124a9ca8955be43a84d9de8f9d5f255a842d5f2031dd5393087a5596af94494284883d7c750757cd1c813c81d5f279424e5acc04a991f41caf25d2b2ae8e20687a568dbe4ab4d94728f03147a1c7ca3c6cfed921e50d59495473be3eb9)
(k 8 20 0x2aca291254c9ba0f43143c1db4839269b5ac83936ab28e83a07710ed8da1e83907205574dd2ba3d7cef7cab45d92a7684fc04ed47c95a3926719391368392669a4a34d25a3be5124e4e211f3b50eaf95677be54940ad426d3357cab809da31d1b2ad768f9c63bc87145711a659936958d327a4bd0ee223d1baf90e8f9457798e71be447c8984aae8e38c7cd1d7140a8423687be4a3adb0341d6a3a94710ea39da55a6d5150b644ac7b544d38d95134d574ae0634c978f8a127c9787b0450ca18f9c646ce347d3340cd3a384da9e5093f474cebeb9026ead28612f9a19a652c4c53751d5fa19534dc9b57e564dd2b69be61e43c84c7ccd2d48fabea3a04c177a662fb754e56151418e4395695ad495335362d4ab69aa28fbe6061768f956a12025da6e49ab60e10abb43d0338d7359))))))
(br 128
(k 8 23 0x28aa6aa69bbe4aba6e40cec2cea5d4df22a2f99d88712a5296626cb32854316a5fb4df3471326094b4d098a6d4f34d6750df33b9c9395353b9ec6c26d6b2ae65d1e8626cb39da52d0c1675a707432fc7f7c967478d83fbe55754e6628ef9958554a156d36a1d1c2cd3d2fea70f28e87caeda0bf878569671b4cd574ae8ef9a8846e8f5f5460617659d4b2fe3616a5fc6e8ef96985153719b1ba1aa29989b97f1b69be42fcd756da7034ae7651d6b55ced295514ec2b4992854b4adf34334e9b2d145205f20bf3344daaa5f99b537c98ea6ce6364ad339d81431b4f5337c93e9b50d2b14a58ac2b3a573b17e45a7ad328669d34c796c1c95a964f53131cb34ae37092368d14d4eda629b2b52e86638b8a8f2d4e54d4ec33551a987f2869aa59592ab3b9cd0df31f)
(br 152
(k 6 13 0x40ea6a6a8e304f92c5de4ca76305a71f0e55ae8e9da06998bb4f4d963a8a9b84b9336b5f5459593b4ae3f0f0d94ae9a5895150d5f5aca1ced5334df31b)
(br 88
(k 7 16 0x4d9454dd575acad4cc9b9673b51c43a5659aaeb5d4d4da88ed15332cb3c1a92b3a9b514f5332ce9e9ca5ca6ea9d1e86f915f2d4ef7cc942ecad1fce550c274bb38d332cc81aa63b9febe4cd472665ac1e86256b69725995b4754d4da8cb5f29ec6c46d5741d4753455cb3a3a0e55d0d257c91a77a771f)
(br 96
(k 5 9 0x54d2d9ca569dc3d1f13996c6c50d4d54d3b34e3e4e51f4fd2b4f63709)
(br 143
(k 7 14 0x2e2c88d31434d96a7b094946cce44e54b308b9272613f8aca7aa596b1c6729b33b51ea3390e35dc8754d47a8cb4e221e83a8ea6d45024254250d4d5dd475c55125699a9aa3a773914d4cd3ba8cf5de2850740e4af9)
(k 8 19 0x44aaaf99c942ed2e48129666ab34926413a5cd44a17c9333d071205f2d9534e31b2055a8481959de69c1cac94a2d4a56c8fe499a676c0df3250a13652b1764f49e9774753686658a14dc81364a9cf54d95be429e95a84b3768ac92ea19e8ed4f4a1a8ac2409512954d585b33b2661e17628e9ecac9bd0ddaa158456d4487a56a1ae4811f29da5692b649983854dda92be54753499426072d16b57ea24c8d91a6a3be64a9d84aea2a4c3c57d3d50d42277594f543536a24ee4af90bfad6a6d461f0396ccc2573d84a5a0792f68ea6966b936672266719325f84aad4af295b3393342be9552d37556725f99a6c972a2d445f92a1b23baa6c8aa29521cbf554cd9c9c481081294d921cbf3354ba886c9725f99aa5d44e32d10e99876b4d2aa12965fc95f31b))))))))))))))))))
(br 94
(br 139
(br 132
(br 101
(k 5 9 0xab4a45694aa0a52bb15647bdc89091225da4acbb23def190a52467a24c894ac99949eea9)
(br 129
(k 5 9 0x141484d146a6231cb3286a0aae3224c8b1ecb1aad531f0ab5492f2a6429ea62ed)
(br 89
(k 6 14 0x27cf713f13050cad232ac817b9269da36284915da34899298dbbc55a7a5065646d295dc9c48d2b7b9269d8915d847a5e912ad2b2e5db19)
(k 8 23 0x2828f96343e62ef465271ac4650f50537479375150f77d0d072d6529a298898c9d19768a94c6527b894cdd4b0d5505654a4a547cab23c6b3992a4393f430a134491a1a6e8fa340fe8f2acd5a1a6e8fa624c652a913e46a822b54148c64419414a5af275dc8c4653176a824bd3d2a6520d6732a5237b8142ef2a55fba90eb5a4f5314a4a6828c975afa1ea5d0c2bc872e95a609aa8328294a63235dcac9e93d4a531485da49cef26290d4d634dc2a5da59561a386f21c90a0d4b43121a1a5298a6f235d89b9debb2fd271b2c69e9ca2343bc8d4892948d27689829f182a0a52ad24695a86485594dd614f529468c7939dea11192449fa8a468fa44a3ea5a7b2147a523298e6aaa4939de54a957713))))
(br 148
(k 8 17 0x7c9ee4c9c67f49c49a6319049956f7658495ee71718e31564bbdd424cccb38c9358a62a90f9264e33f89f35e4e2c4f94c63212524d7665981555f289ac4ad0e349e7aa5ab299ac689a5ea125f3154d144cc4b95e38be45292e49c4c6592e57a6424cd754a04b92aec227c0de91a6e8f10e895482ba3c8b246875693ebb0af933454ce2671a369325c225254adeeab588bba08e32ec931e455ac53398b94354ad394f71ae11aaf83a6ebb918f92bc5dc872a4af5dc1cbf0a92c556d78d8469e4b14d4d12d49fa3617deea949d962b4b52ac4993e5596ab1204558f68dae42ecaba1a847b91b56cf7b68ad356aaa2aa43954747686a4aaaadc9d35718791768fa84d12e4235273c96af95988b32d5925d611064f9966ad542ccc75095257972ad16a58542549a257aec5c9a254c745692e5cb962721)
(br 104
(k 6 12 0x92d24f94c42553111255d25762663e1fc9949b04938e28fa3a2c53d5a51f98ad41fc711628d4f49bc4d7632c89aedee1c48d4989f2ac7f23489c9d125c8bb4d63f21)
(br 92
(k 7 19 0x47ca94742266b50cab31dc641a3e2ac4f932e347dca3c820522e33b51f54c645582a556bf27dee8fa2640d062a47b02251d2590f43096a944d1949535459253da769f15a4fcf754afc9291d564a13f943465274951620489495529aaadc721095ac63297a7a4cd1b38d3f47caf23a8dbde42b3)
(br 140
(br 118
(k 6 16 0xa690244aa5c6599564895ab160537153611ee24ab1584f754967694c4aea4ab08bb38cab2ccaf49562585252b5522c62721)
(br 88
(k 8 18 0x26ecb1ccb34acd50934ad52e32b212aac819c654a44304ad998812a6c29ba567183fa4ec15592740d2287d74719034cd3fbf8ee87855b8e4e32cbb4ac4f926e3b4ad422dc68f95f5b5255055d564b52bd76524d5c693357caf50493d7525a39234cd1f2adae4ee1f211eeb18bb99a0689a564b9160931bd764fb046bc846597e6ba3ea91c64ca447f25c8b122b33b95e4cd4338c819aeb51fc9aa8649893a38ba81a44718651649149aa6d24cc5996b4728e95a1ee393d1404256a4a4c95e91a28f2496428d)
(k 8 18 0xbca8aa0c4cb32acf9182991214bd1326aa4549821024be623555d204912ae42a9091a7e97a7c935496a993049a48455b0472e31561524892a498f69f30460aacb371a8e7f266a1a76a5a56304a94aebaa2a7e728a2c0ce3396431f06592745489ca07295accaf11f4751e5692e6596695aac9f60865a56718c1559352154bdc5692a4f9f209a3decaa0b05225a89108727d8248c3c489831341448bdcbca3e7bc8552bb302899ee2ad2f5244f9aa55aeca295697bdc819064b956639aa97c7c5592ae3608c14084195e91a66bb3dcacaba5596a49552a4982e344cd72baa2c7e421767b9ae8fa0671b04b528e6bc848da08af4ca2440a5e2b7135d9561968f4ac59a42ab7ba3e1eeab719f238cab2042249f55bdcbb25d1f2bdca75)))
(br 124
(br 90
(k 6 14 0x1c693ac491225491623b55da191f2c4bb2bc872adde9f8588d443a3e995155238cbf4be4f312b2718a93bd2758a3f25125b293244d0449552938a92bd275051321)
(br 114
(k 6 13 0x16522dc69f2ecad264892c42ac55d7c9971962a38792c4875da3e7f2860b1a1b8d4790a3a4854599a3ea0a3438d1b589428f8a2a7e8da66e347cbb2c66247e3aa91434ad7614abf14aab31dc727)
(br 162
(k 7 14 0xd091a9f952a3a0aacac4aca0b811c7610ab27c549dea1cf527718a90a92be7a7127a8da848da4655a55765352526446ce24c8ca3eaa5624bddb3124e4991b4127e1ae9f97e91abea9a39da2aaa926eaad0dc608754846d0d474eccf752773f1c6a3c6d7623566578b3176a0b8e4f21)
(k 8 18 0x11f2c6d2acc94122b199a4e87a3731122959628fc7444ad23a9421123aa6639b8c9eac2ed246aaa1e2992639aed3e2eabb52876a448946d56296bb2ad621371f54b6bbb53323e76963031439990750e46bb46c8d95a2068f2ad1b5888f46d76cb09f21cbfa389f2447d226aa24d5a5d8aad0d3d4dd164ee7e55636e354959584b10ab51ddaa913e5591b5495ebbaf9662cc99aac48cb33c916438e6bb044d54b32ed1d1ce86e32b6999c6a3c6cfe2aa92a3a475479e95ac6b8c51e7ac6a3657aeca1a4a9ea24559763aa4a56922b118e579565d9671f4689e9169fa4a4cc834fe86bb16255acc2c3434f53b4fd415d85892abf27ebb2ce8e8eb8e4f21))))
(br 152
(k 8 15 0x40c87ac69fcd458922ae9ca71c9c60bbc2c49326b03196498e281c1495608b12edca4d4e51e4509627f49e425ada4608b543d6240d2b3f872c866a43cab77d6490a8a82a6a1fd273bd8276d2431249ab2bb20423c8b5db2e0a81a5e18e3fa5e509267921cacaecab7192354d3f2bd1b2f230a4ee320a9fa373304d68eaab8e073d0ad24cd781a6657a765d96b1f908bb26a9f90249b8c5f8d75d9264bc3c38d234dd3347a3e5797e6bc0c48d0f40d1e40d164888dc3d3f49b2d62a918216ab13be1e498fe818e210335c9365ac55299)
(br 144
(br 84
(k 8 15 0x2c4ed3dc6b95a9d8898f8ab4dd1f2fdda4751f43cbf35d627bc0c2c4ed35d567bc6c50cb18da462668f11f37828a19426bab3234ce0e4ccb58f9eebb02f9228da4d2340c9dccd6249d234fd3354d7640c912769aa4f1d2b4bb7bb2c11e5099d566397e41899a7e9b92c874ec9da6a9fa6f474f89332d5a11691a6eacdd53546d3f26a91bdd765e4ad584c14f4b135443a5e58d6535aa9474d4ad2ee4e4f5350439628b4f9266399693e1c5d92663b051b87b8c719ee998af9899ba96ed294afa6ec4a97350c7c6d6576585a16248111276d64d54d55a0d5bccd4ad1c63d9625dd66aa27e9dbde3b13)
(k 8 15 0xe5479aa71ac49da96a11132bd625d9da6386390ea12551d71c9c52d662b4d531d76719fc4b95e49a3a9aa342d4419d5425882be6ab13c869135294ed51cd2a11763cac4fe16655ac4e31eea19393d26ab146da42ece32acfe1c4ed9a87f22c972d432cada18fe4b9e4e5588979fc3dc793f9d47116655ac45d92e59956ed5085d9264b95e7946d649e8f74cce3ac8f746ce3b488ea4aaa8f3534f5452d4e55883d90e5293ebb25c8faac63b8cfe48cc732d1317665956e39384927c6d24c6111d72a82b146a24a1a369ea66718b12ed1d27c2ecb332d630f9394748d5923caca3a792251b49))
(k 6 11 0xe39aa3af740d0528a31d6138c71a6e595166a2ece377d645a5757ba7eaed243f926991eeaea4e3f9de89)))))))))
(br 132
(br 106
(k 8 16 0x8194669a2693113465265989354da624d472f4ec1a691304a949aac4c5265187f254a3559a3234ac69a4648d591536b3048f345568928659a3e9b823d56a38932a50e59c7e76958d72ac3ba6e932cc59cee3647d414860e8990528f4b565412f23a8c2a0c8513282989a31f28e46bb105255513d9264f9565195241454913235da9c929125d9a60bad15255da833b8f8d393869a7cd715a3dafcaf11a23d3e56952bb29c3453f1ca764cab240a561d642a0a8c505211d5224493b49d8254aae461465793f2b1dca72ad2735e5ef71125c966b08890da99a08518a32a8a336a348968a6220e6ba5691aa64329)
(br 124
(k 8 16 0x90a4703139525414c6460b351f22a8ac33925ea5957318d975125890fead584a92569b9530f909234bd4d4c4d351d1b93bb5250a7879de3be4a93cf420f3b93a62908a949e1e2969ea4a83aad479582ce8e931262b4a9a194e47a628724282aae36514484a33b557072869fa4f1b23c8dd1e46bb14b4ed272eda62ee5625f6115697a845fa5697b45312dabec863628c50a833d2fca2c860e345314845fa430791ca4a1a4e0c749967470f6a5898aa636a1cbe064bd374e54317158d3d4e6864693954c0d56242ab9d859cbd3b15249c8d2a5123f94eab95821f4749c6c6391e4984143a0f3b0879588f254c724c8741ca79daad764a49ca524ca62a90bba0a5268d0e471f)
(br 145
(k 8 21 0x16d2a659d6d49293658da269faec9fa7693a861af432868a50d255251e50ea654d0328e6e29cd74dca122556f70d12cb25b88d1496b28c8d3466631f0c0a86a1586a627d45689612054f56ca92b7455f64298ca45d97e4f95651a62122a48de4bd32b32ecbf08146c8f56a4c872bc48912ab18298a7c4c522a36993108f1b6825064294a62d3509720a12e48b5306f59976439425f9a4489565ca5250a7d310b9586baa4aa651aae90d0465cbe86252a497e27c949ee4251a3c4994e51a042449f51ae49ca9294a4240aad522a6a3d052926e55a53214c64e2441b522a4913414c42ac7d2453bb0a62a0c8632ed)
(br 148
(k 7 12 0x4ec28d532bda6599972f0a91555a32cb341dae9c9769306d509214f46d4e51254aac27a791b5425851390a629f23e2769cbbd2113e989a25da4327097ab525449a24cc7da6484d165961161a9a7e81156a108d5694254ac321346362a64198e934ecd1093509a29f10e9b98e93aee2705)
(br 151
(k 7 14 0x26e63a768dd8d47151264c128636bc98ead35c579ae89095c7c9f43da628a7b4ac5997f2181a4e24f6343ca0a329bcae2627aa287b21d5ed31422bc7f304773dacc59aa63ba4cc78d8b1a571314b1b49d96ed041d1cad27d254ec4993eed8194665a9c8f89328c9f6983db4d6646539495272a596466565cbdc6095a3f95325d3d449ae35cb340ccb7b8d12954eab)
(br 160
(k 7 16 0x13b2763b53b81a7f214c450cc751ce54e526519662d65cdc4769a74735d395597627250bb4bb396771f41c9e8a17696154c50d21524a1a7353558834f90eed2e5a6599972707ba96afc9c44cf4508fea35587b942ab2cd7240e6e17244aac9f2424fab4c14e6a6a2cac49d7628649ea68cac25ca7c95ceddb13)
(br 163
(k 7 15 0x11f35d0e50aec1824f5123fc7da6418894f4486866ba6ebb8daacb31a62a69ec7e36930932ce36a71769f0d32fe4ef727a8ca424c53f50d3d8f9ef030a1a62779428343895a1da693895a62875d9662049e9031b465315247b8f7214ac9da3727559032631f4e51b49ea649d454c52b1670341d3eed)
(k 8 20 0x5194aac98e2a4a32950ebb1765196640a06a70875257656a72f70a1699465d92b28d032e4bf31d3947d1b1375da3e8da7298a92d33bc8da629cd448da73272cb193dbb49ca921a65494e59d4c549ee4298a3229d3d4dc35d374ed7640c9531484f713b35d254dd3d4c6a64ecf6b5c7cb294e56c647ba324f63e8d82a4c4e5318f85db4ca9909392b64e8c898a8a9ead66b97610e6394ebb2ce771f23e9bc6c2b5392ce761db394c6a72782aac26e9da4a8cc0c76c3c3dea618ebb9d99727232a29db1382a7c9ca3ea4a62526329391f4dd3149ea6af93127b1b27298c7d195593140d3f4d))))))))
(br 137
(br 130
(k 6 11 0x54491976a8d1447535589275da46c10ad25481224991625dc65834113b5e5514d5522a693a6e91aed83392a258b4427d2f5c456a4b5148c91a6a4bea22a33b48d2f50ce55329)
(br 118
(k 7 19 0x2a53f5313757c79285763049787a565697e448bbbc85d92a4ba1e4495ab11769595a5991353accec57545a9ab6b0aae9a84fb049ddd45d93e40d86f3231216096a127212d51341264b925e12b48cbc9bceea25053b5a8bb935495633b16323506431904aea33b2a29f2572f48d522ec972b43c92e56a7c4faa64329)
(k 8 19 0xac95a27b5f2a699ae53e4f5339d847aa49e9eea885d9063eaa4892b6a65c9c69f1af50cbf9e962998a92c4d531ef271979449733b8ec8413f59264b98ed047ba4e63a761eec13bc99344e32e450d1f609722e5c73b8ece49995106096a9fac52b38cbba8a6f3b8ec645889d966a19ca82688a9344afa7ca2a7b3b908a5acea9aa446d33546764fb94afa96a8952449a257d3e50cb329761505519dc8450677398eca460aea5ca7223699aa527504d12c6528c8264c171963192669ba73298ecbc1825ccd5379c83aa8cbf2bc4f97ee3172549069ccf42a5eeada4cb3152bb0f25c8e393952b190a3250c5e4952cc89589724dd354f53b4e4b97b8b9225c72127b4126eb097271963193463a0c16aa6f398f939504d12723de8a2ee7a958b1162adaac865323)))
(br 148
(br 114
(k 2 2 0x4c551)
(br 140
(k 5 12 0x12728d2f2ac9347c82a6a58b0298c6c8d9262b49f82d1498a4aa6a5656c8c813dc48c9f58a82b5)
(br 90
(k 5 8 0x10e41a46bb32c8d95e519eeab0872955293049913212fca32adf2d3)
(br 162
(k 7 17 0x59b54494ac9f4e4276a8a3ebb13b49e72568e26d82a84126a182a24810ad35cbb82a56b10d332e0e2ac7d50e36a8830c1d4258be4b9139aba9ea3a7e2869fa7b3b48c698d51c4cb1f499aaa7b4717eab8d8ab32e5e4e64e989de1aa4ca0c5192697ab46a95a49aed238f84f54240a425f9626bc6d3b4ad3309c95b055096246d3f90aecb1a7ea324282b2c224939094240b4e0ea9)
(br 168
(k 6 12 0xad8d93e939e42ecad27d3549cf28fac45d956a10e2a391b225aa38cbb4cccb46d5a07a50e964aa9112d111b3bd2f4dd275558d5494339)
(k 8 19 0x46ccb27c32d3349c9f1eb1ab14c424cc246ee2266ab34ca35093324ca358c1c9da4682966568b0aab234cd2f49c3b50554c1c0934bcda63c155252c6c41d525da6671c74e28f87149d074c8369970531d122ad1b127b0b0238d2f46d53055087928572a09a3390aa91aad4e4d5549624fcbb50835e46999e41aaa4aae6635646a92469da9e99a84d17b94335e5e224569ae30ac42356655976a13445b5912869e2ec719426d29455aaaa5498d891d545f96665d0d4f9389aa7f474bcaaa6ab6a5f1b28e52d766bcec4bd52d38f92311d35d52509a2930d37c9729a9025091b48d3334c91a4d52ab0a92948b699a25892625693a66a9558a72b4569e44f5f26aaa47d2c4d12864648d3f4cd3ebb0f9919768ea56a315227e3a48d1b4cc51b4df268b2e0f21))))))
(br 131
(br 118
(k 6 13 0xa91e58949d350935d9966385754d5649d2b4fb049aa4e8fa465cd04b513e2a6a3aa527a292b46c7794b4f55354a3ea199151a452712748d0446d52a0d8672f9)
(br 124
(k 8 21 0x479aa879218d9214149546d56d350d3b08edad5634451a4e485412450528d61284959ea66ab242a092227e668f13d90a9292b551b9186ac8d2b4751b9d827e469da3c5694a5a9235494227250ac24ac86871b0ad27e42d5a3aec2eca3af8bb46ccb28c9354a66778bb2951b93956a7099a8ea93be4a3949b973478e94353d3f2a65d56191cf4a197347287339093d2d5494ac52646bb46e4eb1054a82a1c0e8e99a76133a9a83212d539559595042a4b5345573991a4f1f)
(k 8 18 0x127495491e42b2a49329d912a1a6e47e4e9f98ec1a0c74a9049a6b1b49c5d9a655aa634dde9ac8c48c9f5da7615244bdd3d5598e8fc7583390ab8d9461a260a83473dc1535355c7da611258aae663dc2a4a146aec50cccbc8a3d0d332a692b19187ba8f234cd3e152bb236b4a86bca92b115f91a5681aa64e5799a8bb1572b46d03a18a9305a74705d956a904955b06462c2b7d1e0624eab54e56246a957d358dbde3b21091a42ab28cd34adee58a8614791a77398fae4246819a64cb06825c95215a54927234a94fc8cac9272369248c24646b154aac1172347c9f549569302ad4554982a5de53d2c66a1e4a991a83030ab48d5248d4150b4c8f90653ae642d5)))
(br 130
(br 104
(k 7 13 0x126a3a768dbe6a20ab51ea30334d1291c7c5163e9ba92514d587a3691aeca8bdc2d24ca44bb8f91f29d3b4dd278e89f4be1e225352063691b0453962489235da4e24e919a6bb7b8b34f869a3691aec3cac61e0449266d4d55643aecaaa450f4be3f21)
(br 96
(br 141
(k 7 11 0x932ae869ada49b996c48871a6d2a914e29ca9658a1c8d3b106935d9a650c3fa4d6626e49a6a8f32c34acca755ce4594b13552629c9aacabb9d8d0a4e40963474ed355585994e6bac4d559646545394d65f19)
(k 8 17 0x13929e354b1162aaaae87211eeaa9473de864d54357c9cc0e4b331da58a4b311534ec4999655c86073705594259a07531de429ecbc32cab548fe598f769a869bc74a39ee29c55a86f79990350e7e116b58d4779b8ab2cd5b4cc559669b902ada9e7697c64bb1a69999623ca72855659c9c272aea7b3b4be069984f8fe97acc87224ab34e322764ec832ae33275dbbc50c499169bd1cb30ef44952505474dd358caac559672f81a7615a4ca4cb34bc1a55a465228eaada64dc225a699906ab1aa7b9ae9baa655a8e9321d771f0931deadced4e24d3e27698ccc835d881a429da7c93598932b4991269f2cda626f2131d9697c3c4d53240d52ac8d70b354def4316657bbd3732cab9c895284ab1024893423cab54bb4a1a242a489256f2b1908a7156f72c48b156bb47e3323))
(br 88
(k 8 17 0x14e4595e5092e5197693a4af91465791a3d8d24b9274928a0fe3e91b21a49257c84a8fe93c85120f4bb1448d13b525c65d91e3549c40d561ad443e853451c66906955a5e91ab5258c828cfa56c647f235329107d2cc972b4890cb97a467f15e5a55551a467109320438c8eea2aa349ba466ac9c3895e9990f554adbccd64213e5764a35ce2495aa21c9f48d3556c863212757d194d55a4990349d2347ce292c8662791762ee8a0e3514dd238ea4a1c64f9777911265a463dd554fa1e5563a7109f38e241c51ed513e225765761f25908bb27c5d9aa55a8a24c8d0f4769227db10a72253ed52ec27c91aeeba81c9491292459225193e65a651d8c91f48c4851d81a3e87a4e919c453b5443c8b49ccba2a6491c9662a9)
(br 140
(k 7 14 0x15d0daa2a4e8928a27c932b6a29115a8f92698848a4c5daac9f0e23ea733b12653cbc81a881451b9c95a8fc845793e559967108f4f97647d45368fa9123a81449250a234ce4ad1c69f4bddaa908da6aa0bdd5d28eceb02a0a62ae84dc6b8c9bbb52215a519661ca4c7f27e8a1c65191649a44ed5491299)
(br 76
(k 5 14 0x4e41433909ecc672aeaf2a9718a95754f2343c5094e54c6d2747c89)
(br 84
(br 152
(k 6 15 0x13b3093e28f752b525a889f99c851d3bc71a670f242bb15624ca34bcd34cd3b2acbb90c7d27030ce5790bf32ca72bd353093f217181849f90a6ae34dd768fc8c6a8e271a3f3d)
(k 8 19 0x1431b48d2712f51e3e93a473d2a2c0a6f1d2f2aca4eb4c9493a0629c92a6ea19aabb1125dab45dc3d1d9d9964ed0f46ca9bb5334dc6994e89276a3bdd1d2ec8da1e56b2d2647ca72fd3b296ada1e9db8c71a8a6ab4c6a589a89db1b27693b2e5e354ed071125129124e831eebb1131d5581f512e31c647bdca732cbb49c4bdc70f1c655a5eed4f8354c3790815155932d5a38cf738a24ed91c8446dc6c8a4e53b022ec9eb8d421c65d94f1b49d1da88711c78d13746dee5391b494a19995526e91a86aae85c68926aa1abe99a5e5da4e38e1e9192357eab7914549d3b439534995629d3e97a4646d2f57d2349cbb9bbb6433912f559da5d8bc922569475d4694fd2f9cb8cd59189ca6e65d0d4b4bd3b48e1e6846265e55d463749))
(k 8 21 0x2b25196691976939e4ab46c8d071e34c3390ab3f91a891229ba86245a6919de1476056948c0d3f4cd370aab1259a6256a46a2bc8ab2bd12309432120725048d949bcf43ca246128672286895e46190c8ca891226e930c2a2a6e3b89146cbc46c8d5e2454a599431b719212842729fada46b8d4335d2228e9fb8cd790c8c98943270831dd4a57a8a59a4e509571b24eef5d92754446a4e48dde79538bc9674349c2d6ab46c24d7659a373b156b594659a372f0a51edc65d96747488a32cd314753d3cd45238fbe43b4f281)))))))
(br 135
(br 145
(k 7 15 0xa912b60b5449ea6818bb27ca749d2f6ace44e63a58b44b9182aca7298a7a28693a7ab12e5c65652726a93a86e309f2fc8349e874708ea369aabab12a4a75ca733d6ac84a39c65cd245c8a2a6a9ede44ad53390b360d2642ed28e4e67a51e4272847c854927a9993d5252750d1f39a9890ac4284a990bb4458b3285a654aecb1932a7a28bb2731f29c53c85aa1dc872fca78d853c854934d72f9)
(br 118
(k 8 18 0x1526b9432cd3f530a92c5592548929ca171a066988f24a9ea6ae32b3032cd3f4715260a063048924c8769a3659cec28d4935e569d92b4ecd72fda659a372f0d340d5929c9fa391b9da5e24ca72d4972cc81a5659a7c9acbd824cce446cb39aae48d94693a564f869a3659d454549e5e4ed2f57c4ee6ed34ac9d93e95aecb312b5da5e59c6e42f913534c9549d39484545c65a9a687a3926545392db219d8a88a990b8d1b2ce5f19)
(br 124
(k 8 16 0x2a4a30734acd352a8e8d91e875d9452e4974dd1b206459728da8e5fa1d622065fd1d1b21ca553cec14b526a27294ba2cee328f852e8f1b28e7246cc7237474de3a2b6bb47c8da6e9cd1cd3908d312163966699aa9b9caa2cee7a14f214e48ea42bb2ccd30d34de3b332668f94f1ba9a4c40c1f49954922cb588cb538355459dc851918e93c75335d85dcee569f0123514f68acb58a3646c49a4f3946545999a72f)
(k 8 18 0xbb8eccd434850332d2b56c71a0699976a5a364867a0bb2552634d0ec109f4f6069b9a65f996a91caa4ac4182e332d37a1a972134413e3d907217196669ae45c887909a31b8ed1c8eab61c68fc7576819a2699210b33bd335d97258a0671c753e26ea19ae59c749e9ae5886bac4a98ec85275323e57d3147ea29ea6623672a6e6aac42e6a272c64526a24c972d115346da252d825cce432d624f54331d769b90334d434de8f218ecec8d9a610f4b2c71b71a664c4ad93e8d8e34e6569dc84d1465ab2f))))
(br 123
(k 7 16 0x1131d27655ab24f94727d2b76856aa4ed2ce5e4acd72ce465648926629cbf48e7665a5e95aa49da5e9aa8295ac63b211566a86aaaa97a7b214951f1266b94e59c8d8227b215093253c659c653a6a59a3ec18ece41caa394aab27c29d564fa5659c863a2431d919dab91390e657b16a7ccca0a9b2b558e3584b9a39612c4b991c64d1)
(br 141
(k 8 20 0x1395f49ca333548c9a92a10f4714e59ced2f48c51ca724d3b48d2f54d53394ae422724cb04b198bb495a7e4e53f4996631c8b25cb32fd379d94f2b5392a55f3b42ccc246a8a5cd465ea99562a5512ad4e09bc865f511725aaad655353f50d538f8ad4ad6229cb19182ea61a8cbd5350c7196653ced2398853ced5356d1f48e4a4845dd14e50545524c92ae329cb1a39da8f858a8b47a6a628728a133ae91ab4aa4b551447d6921cb3ae91aa2c868e72a6218ba8ced454c69a930a9524832fed65167672aaca29ca28f5d5164323029aaf175c64992e639965696655a46a24ad475aa4272cbe32f91213e4d15468e50d21276539af5127a9aa8747588a8be4b128e97c849caaa90ae5c71d)
(br 147
(k 5 9 0x515212424a96a48aece547421cb52cc9fa3a5e91bbcae85798e872ed212ce8f1f)
(br 142
(k 8 18 0x2671f395230a1b1d1e599de5f8a5c64f9255212fdae095a47474f55321152a8956f93441e47d21c89126c720552c1246ac93e55840d84c72acb9a3c654e32c4f87ba391624d3551e764c55751cef91a3c9da661a32f3bcde2fcef499219aa465384ad5256cc5213468eab0a5d46624ed5151d412252b909a2810959e4a18e2a9909a2d515951d3d48e4272a6ab91729286aa4b5151d235493324557157696096b19589394c45898e978b5ac5522c52f6096b5aaac4e4b15c9aa6bc8c6ad1c4c582545437c97268d4e3e08731d3f51d22f9264b9504a3a4a51dcb192863f9a628e9fa5e915c8998cce45398eb501ac8b579a7474989ed1cb155a5e2ac95996a1a771934d0e28f194bd4e63b041562ac9f65d1e86287479589aa974759d439d96d29ca3d2c44983554e53597c85c703)
(br 145
(k 7 12 0x27ea9266e516251d142baace74e251ec26ac846ba8e8c9f2484d14951916d2b55d90a6211e5cd1e32f9589193448cbe63e2daa95751953921495414e417f3751da653be460a6aa390228f3756d2b90aa429e72a3ae5db03)
(br 143
(k 7 15 0x24b39041b1ca72ae8e51ea64ad535665f2114760a425592f22c939ccc4152acaae429c80b148aad7254ab29ca572197b551906aabcb929cb1a9e56d4343b1e06959662964dce33da8629e570397890a4c29cd790a4a7b1268b50ea60a0962a6dad53a889321cb146a4498962a6a5e92aa6a92d497a9a5ac65565dbe47296ab1932b2a9b3b)
(k 8 18 0x4bcab0b1a99aeabab6998568ad55be66e0f9a195b9bbb493af95f29e561a64c6a24990e19687a1b8caf96657ac454a9c54545a795e11e5798f4329d0e15e895455621c9bcf4a74ad4554bb68e1666bd454716b2b6ae5454ba385fb4d519bb8ca7294afccc47966608a9568f2ac8a7a38a72ce5655d5f51cb329e72ed9d8792d64ad3737ab254b8c5547971a4ca74e4a5996a194e58d1ca54cc3094557d3729d5926ea2ab2a9224c19586157553a3a72ed9785a68e7913e27d5aa94bc2fca74bd53399a8a3cd5414bcbf4dca9821d3e57966f9a39474dd359d8a3a44a1204691e5594e4c113e9caa53597b8c2a53e568b3a39ae2a65eb16a8b2b8c90a8ab10912b424e6e9fb8d339d89b98e43b8ebe24298b8ca713326552aea42a28cb5a972b1a3be63303))))))))))))))
(br 106
(br 139
(br 99
(k 8 17 0x23ea912fa1a3ead2fc1ec87548ea5693e508c11ecbf2260294a6c27a9894a90a6c90d0d2780921769212fe52305214242953580952485db3726a60a1290c1c4d60276afc54a6b1f46606ab142949124da2c1829aa528cc048fa3298c252f55cac13660956952b44da84a5808a9305da4cd034ec84cac98a828ca5684a53654eacc5a48929602848c127c892363254a522cd3b8fc4c9093a9689f2949b13690a8af927695a27094889b27484a55a28c8912668f0f69512a48a949b21c99a569f14b13549294051942452c4d12bb)
(br 89
(br 84
(k 7 15 0x5d98319525053e53d2844b4795d94aa4b442ed3f38e0a40a5f312263cca44ed134cd1b2bc4aa948d8af44c8f919ec9b5d90255891a6a4daec9743cab2b5c68fc846ba4648d7612a479165dc3e62529a22eca522c81254d725c9b90a52b1)
(k 8 15 0x284b914a4a9014090f48c9f4fcbb47d72509a24a426d1b3f9164b9e563210e33b5725d9a246456d3590a4e8ca527958cb47ca1e2328146c991e602514794b50f3e57608d80a6296a64f94a5131629aa2696da479689429d1424e84fa46b147c12b2750c7fb4c04f227d053b49b26a46d2b6264e4dc052d4ca820b2d1e4e27ced50cfe9ac04efa490526a91a8e3bac487a46e328aa6a6b0115e4d89d4f92abb47e325cb0446a52969765c9a24c5295045d9a25c8f294d945d87f6097268c8c1e52b5da7e8621e96a6490a5e82a26c12ec76ae6324c4aaa9721504a4a4298a83010992ad7e5c8b990b8c90ca64f09))
(br 129
(k 7 14 0x297455751f4b450d352adc60f29f2ad628fc847ba46978e390a3f094644d4a94651627635c8727e4280a32b127536719470da4fa6d1f1728fcd42c642a91c68fc6556c103ca46a4ac4a52347b9c68fae64209b4cd1569484c18088fa7471c852d7c95f4eca0906b2a5e8f9ee6bd0c9b84884a430113655ccd1f48e32bf080a42c15589b2ad1f5f962d1)
(br 137
(k 8 16 0x2c496a7647a3ead274a523a48a029b12108b909a279252246e3909a2a91414853b71c2438e4228290b8e12915c90a4ea02116b12e54142519404a160a7c1bced2c5722448f4057e13eb128582af0552352207990ae491a329ab053e1093b52242ae424279424894fa32c14d86950489465093b52a50496c251913521da28c8f3294e9010794f87f4884d4f23aa7cd14d92b2125a48e43194a5624250122444a7484a446d2555a2cb612c4c148c122abd75da5154b5548d2553f9a95a5e543554ad91c8491b441c48922e5aa292568962919239095b291194852752c9dc8cf6287234f90e2452147cdf095488fd049aa3e56c852d2744892a4b52184d744d52590aa54abb)
(br 113
(k 8 19 0x1324492b22552f74750104391aad1dc9391a9d26d228ca5a06f80a7455a02954493520d1922c9526cab608828f68f2b495242418aa8d2249091a9126c489ee2ad0f25906244c148549595da9a912875487b9271f52b094054a1f49b2948921e8b4a5211219386f4da448ca544849121d1e4d91252a52a958aec46a6a968875492120d374d94a589210a922e42f7243092c556b91824aa5c488b92647ba027ca12914cd2d255561323c90309242309de914b55a3e4791094cd5643a449aa4a96a053a2924a9564cb04204774b9327923296a1e9d05d48d164092a4854177a45621319392943e870952afc1fc8d26d2290a6a1e491588872449aa6c89548569028ca6b211232053590aa44a51d20e42879e44fd3d102752c642910917ba6e50d1990c25729f)
(br 145
(k 8 20 0x91484b113d3597e7ba4258ae4d1077952f798a82848f72c6428ca56c112a46884a42d12252d4d529464c11fd564c4688f32924e87c24c14653a23c909eeab5c8849eea2a429291a9aa448925a8c8f290ae55a48449e0a35e427baac9092a465298f9219b93143e56939ed5221241d375264292a6a914b489121418831dc7b47d314a912a92e54a08f54c85412e4894a51958849c9ecec73a1a3c90c1c84a1e8ccad3ebb17e212bf4adee24e8ca6b5b1621bcab15caf1fd1e41d0c50d298494790c1c4f64294a7f372628ccad768b)
(br 93
(k 8 17 0x4d547052afd3741d1f3193e47cec7ba972b1ae3e5294c5215f96d1ccc39aea5a8e55c9c989629ea5b5f55d0f958a53b67647d4c504a94c5ee505458491f2ac9a94a8ea92a0afcd79084fc866e242849528f11ed78789ea44d12c4c110e579354f5494a57e6b86f4d9cc8497292a6a949f3652a49ea528917ef78d9012a4f92827c953272ceaac2435e6f4dbdc41d092950e6bd2c424d660c3e574325296a7eb6a7a6ba623e4f73053d0e67b9532142490ca4949527ba7a87cc6860d12ae87214a53158e6a27a52a6b0150529153313e47ba97094649acb48ca630f95a0c8c9126085cd1479294254f2559729fa37214b5f21f294a5aab26a968f29d2c49b689270c14d53f2449b2be428ca6294dec98a3268a929aa53651f2895483aab69ba5a9b13660a532b1569bc1d3f33)
(k 6 11 0x252459da7b962b91ee99b044a4a95893a1da7ba4258ae5312627ba42848a9bdd2177b05566b82adef3107b7b933294d155c84204a54dc04f913a5ca5a3ca43290ab80c257f1b))))))))
(br 145
(br 88
(k 8 17 0x4150347454a9223c9f59942152acc3d4909f5d917072566b97f03318599468189f2ce26a928eaba5653922b928e99d65499d9554b55d62441cbb1fcf35949cea26a912a45497250c1d5613348d247149caea9248aaaa982c8489935818ab4ed592ea9690281d264268d049694d1473b548b328d322a4d14854982cc45d8fe89a0a41d1f44cd74ad525552b1765394255c1d0546e422ab2126a2eca12ae43074fe5b291494d52b40cb9a290544e4319)
(br 92
(k 8 16 0x2cc9922cd6244d15193e4fd2b345ee282ab2cc9f978d32ec9128cd15f850c8fae9d579554aaa8b2990c251d03fbdd574dd274d6723452b848ef28a9bcd52b949298c8a30ad464ea9daece30bf7186b2b57659ca643130f7344174d12fe8e8f5588d2949f13e8f5da5634ca3a8aa5a5644aae8650a3f0725e5f94628c41a7cbf21241d3790a56ab17ed37b8345564c97e46a6b390a9345565997e51c24f94663f0312b29d222a582509356892d7c8f94ad4d8493b08d3a9024f9a6a738e430f)
(br 95
(k 8 18 0x1315140f6e34f51f40d22a0ce4790f32d0ad2949d29ca347cab2ec49dc6a3a3e917c8a32ce7e2ac9181c244254541d2d46c797ca6b292f27194e558e30f255bb53d4a5f32123e99a8e87884a3b3723e8ec1d474982652241a8d477b8ab5388d1c4ab11a848ea89a1e9d0a746a4e38a4576d1103525394253319031a743e9ae9923245a423f9aea3a4d662647b26a8c9169357848c84ef3454e2ccef4d477a3e8cc0d56c1)
(br 93
(br 140
(k 5 11 0x60cad3112a414d7548eb214d424eafa9eacaa4d7909468f95af9)
(br 96
(k 6 12 0x44d3142541089d4d5293b44a0cfc4e48f49d5e539274f5394f98344c7b27d5321107699523dcac83a833513e27e0f490939532184a0aab)
(k 8 25 0xaace4a987a0e82be44d507425594151b4a95a1435551a519074dd4a6335c6f22c60cd331a4c8f44c4694a4f51ea19266bcec24cd783a272927c2548f27e0eab2b64995556e5230c155321094c1d1327e429fa3e04faa60f2146d1f7c824ca51ed5527d5321849c49092b13f3b5361e24ef94dd494860b31504af91e5593e45a1e9fa26829654fc4a93154cacbca7e9da623b5471f6c2a48c24ee82aaa0a1475d3ac86120634ec756ba8e4f91e9586353c3d1f2430746c98a4e6ba0e8fa8690c15f2911494953d7cb028e8a1cad273e6828913a5254d4888fc248fa570f29299a5290c1c59a6e8fc4d5220e89a7431a0a9120e89aa53e20e89aa4632cd262729ba1e632cc90a53273a89cc3d131e54942484aa484a72a0a4448c847d121549a4398fa4fa551a20f214153d28d56d1)))
(k 8 19 0x205414643b5134ad1f504e34a533091e521242429024ad0f7193a53aa476a1e8fa2694a8422e4eaba1281a2643d1f1053daa54e14782a3aa944d434d526d1067284359544b5481ac8f2561e4e53f4660a84a2631a7490a5684b8c5091e89bb433a8218c751fcee43d216ba4d663bd07424a943d2b12187a12b320c87b8c8b0d64aa5668aa690a123bd39574d1425194860a7b9ec409424aa7a41d0f35c955490f505492466a8ca4d4e0f70540d13226e31c6928ea38d138c92245a4d5e13a8c890a0a3daa541465270329c4cd315094ed320695a1e89a12264a176acc8b4f854c844ad523ea3e53966689162a643091379ca822a61211ef724e43030285ee53ce5de68a0690c1495c6556c11523f942ad)))))
(br 151
(br 137
(k 7 11 0x4f926c14ac99a3e718e32cd73390bca64cc98359a292718ea6cd6730113f4d57131e5a38cb99cc64958992bcc12fe0250cd38fc2413eb92fc932c5de8492d203094e5376888912652a6ea9639092c65729)
(br 135
(k 6 13 0x126bf20d2b09354d3b52e663b519404b127653a7e56b32b69994aa39623f8e617d3b56d271b17e27d665cb4c1424490aa92549349d4e12d518d6875c9035f92751c17d82935993ee3)
(br 132
(k 7 15 0xa9639328c97257982ab09494ac72fc1ce3eb955853b1cbf17e9b2b52624e949bc54aa28c9369359c6c949532ac938fa4ed327c2ce022cc932fc60a8b012e6421524a9a2ab29424ca32aea2a1932bf0a55595eb9304499565caccd38f94b92c0c5789f5c881a7660c7ca71f53135c9555a4e2ac9f09b29d5281ae5a6f7)
(br 140
(k 5 10 0x3043063651b1c51cad35c9f4ac2b552b9a884fae642f92729583fa6663ce5218d93f01)
(br 128
(k 7 17 0x40d510a1d25712eb590f255d44f923545183554e49ba9e55cd6072149d291664f45fce49cb05214d81dcd12cc959ca42bf468f94e4d12ac26c7155b1cb8b04609429cacea215137902b316660b8e4f1b04e57e55c0d3b4acb3306a23e529a1859aad5b4ae6b1f)
(k 8 20 0x28aa0a3b1f1f206f63aa652152b3908bf9c9392732160c6c46d1f608b37cb4c4e5292157e54942e312d4ada234c5ccd672152a3cb42bea254ce44e557354adf22fc344a955854aac9cd2d271f4ac2bc9b27ca1aa29aaad72122ab21c579d5824e57ee313e3aaa65582a656af9063fa8d472bc9b2569da7c1d497779065aea2af94aab5cbdc549265995e508b34ec936097eed0b8ae4a548982549a23c89b52e8e13e55ae4c12cca995ac6421358fb1caf23ebf1da7bae5494f463b048f9eed12c42a539498b92ccbf718752e5ee589db218d890a927ca7e68a777158c565ee2c4b328dda71cae4a23e166abaa56351256a39597694f99aaa1565993eb9254c1718aaa56a7ae5ef21264608b93069e9e9a21ded18fce63b03))))))
(br 85
(br 132
(k 7 16 0x7d609665fbb45055381a56254bfa39432fc63be67669c7d254649597e4acbf4ecc77c9a7272428f92776c1ca594b31df228e2ee7659982ed9093b5fc6c5d98e6996621cd78da0e1525c95b554b6421a25ca4242c6ce35fca423ca725547489128c952608912a499304d1152aac84b34a636698bb2cdc628eb5c7e07050c190a4e0c195c9d217692b2fe52f7)
(br 140
(k 6 9 0xef12d8fabe545318da42f92364c9629aa72909830117e21cbf55c47e669bc153560851c75355c88ea6a90b04a32e56303)
(br 130
(k 7 16 0xa95b5438fccc224b1305532a6d637a8f274e4f7152b3091638bb5482a6728fb1d823044749b20cb354d45494a5a2545292a29496259aa64249c6f2ec90afcb37cc6c7ca8e4f9528f982304f9484a959b4c15250c84ef3e63ee324a9c81fea271aa4b1908a8a431f2c5a2242429531f46df303)
(br 128
(k 7 13 0x4ed5f54cc127695cd4d3063ce4c15466a15e5fa763fce45d98e59d44857cc7c1b5399a8719a6917cc849e92aa88b34ae72908c72cc26d274de72bf21448a7659c85f31b0a1264f72fc5fb44b18d93934e3e90ca49d859da6368f9ee31cd19994993a6a49cd32941a4e34da86939a7491ee69d65354a64213349d82892cea31d)
(k 8 19 0x15111b4b4a92c559a8c7431d1f3465699d044f5764391b47d2d4a88fc6d7ef92661514eb44b18d8d14ccc795ca42a49f9aa52a395317335163293e6362eca74a4f995c8457df22a4f95c982d30b12ea96a934334d514d63a9282a46d1d51f2fd231d4b496aaa9ba5622abb41295594d49a9669e97e1ee9ea6cd34d4a98e8a9244d34d63ec1286722a224449769423b53d5466ac11da8f895d1d351271d608ed24c7f59aa43bcd3b5a8eac8a3cf5512d6a3ab35523dee52a6ab90ea08722e6ab9524951f5221c5491949322d52b1908971522a5831f0ca4a912b16885f9da49c842a672909639a8a958ea71f26e57a3e6890e9092a5fc6df303)))))
(br 79
(br 131
(k 7 17 0x4842e54190a12c131d331216095a6395284a5299a4c236760a5afa6f3bb188ecee8643d269084d48d90a9a792e4892a50926a92a572941484cee262277343d2999887a4c90a1f334ae8ebb092a7699d043c9522a5339a9732160a127c98f03)
(br 129
(k 7 17 0xf9264a101e4a7aaaa94e6bf3590a1e09b2cdda49c868e06d54a73215267635c6b22c9b28f2b14358cec4dace3a23aa3ce47b9632182a12099cec8ba8a3a9a84de769b22e8eb126b0127632c1242485199a8918e91d44d097689da571d7b93b4ac7146423cb390a56a4cd4ed136a091623c879aa4562b904daa49d44d2b99a024addac7)
(br 137
(k 8 18 0x25a9b8d350cb384a674140519233211725986d5da9a3044f4b1609661a646de55927a588a2a95d9732115990a8a9393301464969532bafcd44f553609431a2549735f9082d29e9e4812b6bf2180a329cc74938b12b66e242b934d091a284a42bb4aebf2926692a4e8c95294a1238d29a9c14485524743ba6e87a4ca51528e8da48a7299cd5761392866b014f4284cf33204f7077b39ee87a4c8ca5a84cdd821c7214e54346471cd496ca5095c95a34c4cebe849a76755d673b17684a524a676c7)
(k 7 19 0x34cb94aca9ab69d8a7d1d534dd050f94664eb320aa70a6a3821d1cc749e8649a6617258a7b354766ead94e2e4b159ced7628d3350d534ec60a421a335a9a76b39593b4ac0fb474d4934ed534cd3747ab62254e1de56bb0f62767695976b32b5a64845ca433512242a431d415c70f25212b5dca6122ee3a24294a3a93cdc5d95ad338e0af7))))
(br 157
(br 73
(k 8 17 0x4851d46606bf12124606509a2c12a44d58256a9c5493a52a6250890a12a92fd1981b1c4657e5491963c3c4657e58a8d1f09ca53352349b464ef5f9194252963c4c90a029aa3a242a90fa8ea86d189a6644c9acdcbf8d89ab4494a3a9aa666baa63e15248c4d8e13ad125284aa4c7838a894384a729093999c7c4d5195f93631e8644c6df24c5012449ba8f21224225aea38915f91e47c8c94d5b3b92d83be45288f548f91f4a948912c787aec40d1f4848d2448da3e8cbe4ef5f952e30d1304a78291926d438089d0aa63c641dd1b6098e5fa6c50a341ee428c92e639a2a981853c6e1228aaea8690c153926690c04569764cc263e7784855284942c70c684a32c10a9234f91e5ae63a8ebb87884c3c609de57cef6723284a52c789acc4893a52a0623a29c8987aa487a8582244ef5688faa53522d0f3e576d3)
(br 99
(k 7 13 0x4d91f35c8f26cbfa18e689aec6ba3e9593689a8c17eed4da3239c0c2a4548fa53a94c641ca7344e64cd3612187a0aa909d87936d113a76b048ca4e4dc25664cc3e4953453112a43922a92261e82a32bb51827536a91dab3466067b)
(br 89
(k 8 17 0x47cd70d1a39024863f0514a938d3a3869ce5218fc0429e8e2a4bf264d34663e93c242da3b2b55c2322a51913e9c9594aadd7d4e14f2b34d5bab8f92c5194852b24335938909a646a322fc9d4f66b4f162538cf8b046aec2f538cf7356e8e6bc3c82a3a8d9275dd57879aeef0beada5623d5b4acae2428ea32a5d1d332955f2c50143c9d3394b4755f53d0f3b9af032be8f91f4cd012035f23ece2ecaecceaf13)
(br 93
(k 8 19 0x43c569368c98258c84939a68d8e2164a51c50e849362747126d824689d1a5490d29b10f1958912951ee8f83b912ad90ed3212a32b75326b2b4ce1e4848fab2a9a1e878282ae47936568d68754dda8fc8410f675552976cad390f74dd1f90a529ca673509b4dd1f90a1294a96264ce0ea90a54d50e4aaa29094e38cd6295355f9362fd35a189198a661ad2710e21d46d74c4359725fd0c43a3d474ce1e0a743eeaa514a8710e52a1e53d1d3514f338f87313a5497253ccc4a5355052da1a1e0ef913a468274729884b82d655243c4b6670713b139a91f44d071c56b17e7ba3ea4a0e4e627351750ea3936d1)
(k 7 14 0x819421625093b0343a6d1f4cc274a52548d3bc819de6b2268fa4e637193614ae322cf6bf17ea39ae439224252b3dd01475057191687a9c54a1e318ea2848f5390f5f8f9528e323c25d2b71a1e539ee875c95ad3226939094cd354744650f031294d4d147d0f1343d7243d133457ea3)))))
(br 73
(br 137
(k 6 9 0x90a529cafd090a926d5e50b042349b6892941552bb18254a1228652c7101506be4e5094a6ee4a58eb3)
(k 8 20 0x8b11f4dcd63d9228dab645d1d5ec120a21cd710e82d1d52c72b4545352655fa59163e5018dafc51d4e9a9da809378ea324851958a5210550c836397e94a6a7cd1ca3c0e6677854c851d4a60e2fd037ba6c2657e848f658a8c202849de7ca3e4169ec729c4953d4e5531956d82a125b5f2405398e8a94051953d1d358d9471094058e538f9295354768f1b8792142482a6aa7c7d1b0baa7a731d43e06b3242489ee879de43ea643d1f26d0904cc3e6b4760b8c80a5214b1b43d037ca124848fa0e7b9073dd054768ea90a3a729ba672143d1b47c999aa8582d31051365f9778fa1c82b1c18e9ed0d0646495344c15f9624d9668ed1c22e0b374d63651e661f28ec7d432ccc74ccd74dc4892a0e28f549122a53322d82589674787947116a9a6b1b7b85fa1f672528b4fc848917c916d326a94cce0ebb))
(k 8 21 0xaaa3ea1c1d1917e31cbf2e6862fcb929d064ac27287aa6a7a86a99092127ef942522608913052a63a0d771b0484835d92d4e57ef94d636212bb204c1284b13dd3547501959092430547484a3ab925cb130481076a9a86bf4d63e77858943210909628ca62bb9aa0a4baa42957eef87b8c15241686bb406424063a26abb404a12755394890aa49d20e84a4426ca7b3aaa358b2b92fcc113260a1295284814063620e3eaecc1475314650195a4e2ecb97b9de1ad3106b4c54ea18f252afc9e853a0ea7aa4a59091254d317caee1ed313626c7f2248f5c8b91726b1725291a8c9ec71a0e7ba2d0134c9d578753b519569626882452b7693a82aa4ad26d8f03))))))))
(br 130
(br 82
(br 105
(k 8 16 0x91504814e92346dc654acc46d2548dc646d2526d3a54afc9c90a2ace32764494e4a9671b1aea192b2348ac298a82bb0c4a8e1c64b51548556a2a9264b3505139cca41231b4946349d0f4f5033bc71a52939ee8fa5ea95f8a0a6449c9555931494f99193ea4a44a9598a49de9121ef923655a52a95dc244f97623694a624faec8f1c4ab205f25997e156a193eb32fc46d312ad76408bb4c4714957e47be5222ad1b21c8927c9312641936439564faec225559c93e408e32954c8428f61495755250f16491215095f93e3dca759829d22b355952d1)
(br 104
(k 8 22 0x9327c911464d93e19689c053b4749127d2626cfea904098e8dc9c9b1ec9329d0a4594609b28d279789ac6d138b93ed93f91a14645b647f248499ee630d944e2e1b27cc6d264f9167f2a27ba352210a45c9c8b93e7f2349b84897a2ed948c8d91f4cd8e933dc8d98f0110a91ca552b3087a02852464247cf743ca7848f721c7f54afc54846d134890a3d98c3292242aa5661b263544891c485202a9425964fabc7ca464c91212759a449728c8b40c8d127599127f26caf6c88b95e8321c43a4d011c47d065234991f4718d91f366067f20238a25521d4af16657b64834a52332ca722612ab0b30934a5667f25c89abca327db241d0f40d232cd131254f63a87a031b04a1eca552b1)
(br 95
(k 8 19 0x612749c9033bd071ed0f49ea22927f49c7147e3623697a067ba268fa2e8d28e3d9568b9ee4a9c498a4a89a5eef23e539ef27207238488fc25390e31b48c8bc0cf74ce429104a9674349c89a4e97a06ef26e129907b94a3a4bc55ca4f9a89294750238d1f1f2bb474a3bdc91ca5339882267b45d2384956e315146df2bb4cc93a46f74882ad25a8bdc4d4424cd2532ea2bb1235da3e979842ec7f428e29ca5f2910f48d76ed90aa42749fa9285534c4a9b515d5524c90f0954893638d3f2cd531b12f54c4e722142ce364e676a924c548e29ca4643010955d91e4d9024ba0627671a267b2431721d23575521cc2031b3dacd0344ce324d222365d936f9505014a53ab1)
(br 99
(br 80
(k 6 11 0x8d93e46a4e4db642452644d3e43957390bb2ad399984395642a6e362ac9f26e07210ab7793e3fa2e9393646861366ea40ebf09)
(br 132
(k 6 12 0x40d214fd2f4a4388911c52626ccb43a5e1c5571b2be59c5c5d8b38dc9c2bb16b195a718578da4e5da2f1f087d4cd9585412452693a5e4fa2f13)
(k 8 20 0x4393e791652745ca2d91ae238b23ea3e8b893a6abb505b2614c45da668fa5229cab2548f2368196634a0e4f9569b1fd3549db32111724eab21c9f6c8d921c9f44cad94a6232c4f95b0346e42811c447d1d49d1ba887f22727235b246d1d45d5d3be922347123683cd52744e725452745e622ac8b28cbb90a4407f3290a33a4d5721c9f288f24a8288ca349f2b3255223e87cae3251b31d408e218419e724fa3e711c6819491f38d254a51798855c0c2cd332ae9f1b26c26aaac6c79599469fa1e94a0e93ce49caec27292c6db293a525db2c6ca7e5d9da94a7e42a9097cce1e94a3a0ab909b29bcce2e8f89b53ccb13626c9554aac870b3548e24da4d178d8a913997c6d1771894a6ea924454a4e9a9224dcbc26c8f549229f45e2701)))
(br 107
(k 6 14 0x1234e46ca47290f9525226ca2e919deab1de8ba469d20e91a1e0e24da6b210796c977278b93acb22e4d4719096221c9391a94c8cab27a8e942ae962469369aa4e4ec5d771b13b03)
(br 101
(br 132
(k 5 7 0x27b173dc5d9569b22e226432713238d0f7c9c487a42a9)
(br 78
(k 5 9 0x1b2809014a69298aa491a6251c9f29d272361eb304964f416ca63170b16c8e303)
(br 156
(k 6 16 0x3e5372551348d2727cb32ac972bc254af90a0656984991c424d2548caea07431f5312cdf2792a246c791c48924c6127c8daed299091b0978da4eab80a62a9)
(k 8 27 0x1f483254ad586862ead946a4e1164aac49f4d91e55c841e6424d527234ad2cab2485254769255d442acb3baac34116190ca44d9565891b010a3a197546936f91364688d6ca2531098dd4f25195a5592e8111d5564222cb3255629491226df225d02a0a62469241368b25451ab52908d58a0489406421438da1e98aecaf7c8ad4c6062b48122501a88589124a9b321939849915e4b902559c49386c903431372adb32790ad2aca82a4822c9527c8123ca312642b12ad364489b7c93238d7453976204898089b49c4693693aec2ad1b93acdb24ca14a6832944f9a8ab2558d94d5023891b236a4c75274d6024d5494065245d0f48e6221e38e246c9124993e2aa37a6ea8c6d76850718e90611e38ac53e46e025ddd45da1f25908f95244193e87858aa31b5dc86baa9))))
(k 7 12 0x29d1341ce326a20cb3a1a4e23e9126f2154c8c20c7726df246d5d38c7d4a91b24a428fae354a1c3b850c1d06254774da2646d6693059c6ce34de86242a4dd4852551a49521565529aa4f1707f399331ce5226684c5d291632371a7c47c48491494a15068717419c62854eab)))))))
(br 88
(br 96
(br 145
(k 7 13 0xaed841fd57ae93fba8955d5b34d4742666bced5d3348b8b8bb9fd144f9766b95a5166735176459262ecd7137aea8b478c8b5a7e1dc7b5da548b24db2464559195dd151227c8b2ed0f4755236493334a9246ab214f49a9261769d057a3d766507f4857695475524cc95515214d63249c931fcef40ca928b352553331)
(br 137
(k 6 13 0x255669f95f2f24cbb47499a3a244bb475b22ed1224d1d4cd04a927e8e897a6419495a2de5899ac044bd173651d40a0223a92a9b17499760bb32d432cd6ba2ccd1b4bd3726697c066b19)
(br 141
(k 6 11 0x2cc932544d916498951d51d555b26251222c774ccb324c95b48bb47553211522a68a2a47959859926a99fa3a2554528aaaaa6430110e2069fd1d26204a92ed2755a5f19)
(k 8 18 0x54d45242ef1b254a6a8ca871725e8c92eb7a2e49c7ca8a630f12a44aa623ca926c9aa5489999353b44acec733d91911ea91d44fd0745cca892553e43839912954991f4c50126613f3398aa41371799c653abb1b24c8328eb1747e325488cbbd074cd76ab1434ce425982cd1d9da862549b2a6a72114b59aaea19571cceda9c9c40926466de5a489465315068a49ea69bcce2e8393513b4de6b31544d91524592a499672187b2c8f8e23a822e7654e8f214bc9a9af174f51f24d373c84bea32551d17045cdd434a9563ac851f6c82ae872145d4d1df1f283254dd3d449173bd1f4c8818e89f47d0f09aa7d0f3292b214755227c8724c8b9519da3a204d957521a3d8465ab68ba760f77f1868f3712299a8e30a7456ac64c4af4cc9d2b51fa3a3a9baae3303))))
(br 104
(br 84
(k 7 16 0x1c426b17243232ac9f4792e25c5b1fd260d2668fe51a4c9727cf248d4d1264a68e91c95122529ac052347451c3c9f3890f475326508b26e8e4393e2ec9f404d952523474a8a3b31a6a5221f310a3a2c044fe03294753245d1b44d0348ce27d24a5253d4d52144c9348d255d9494863a879456351d808cd5a65210f014ca3448d76545015269a8e90140d235451d38a1e4753295)
(k 8 18 0x2bc8725c8b101265474cca3a3ad98daac3f92e45932b323e8793d22c978ec0c8e99aa2a03131372ae3a9aa1ea319689a7c51d2a519564d93ebb1764fa4a4049f2659a931352347149db22678d5165298c8c2ed0fa2a7a9aa4a5d545a493d49549b491b49d33665695165298aa2612020ea4fb65290ab26c9f40c972cca36c8fa212462ad1d4052a5194249b088ea1ed95a4893881c5178ea1e5d93ed9226ea1d48d5248992c849a84cc74ca21d1748cea4f94d49cfa20e87a5ecb26f3323b03059d1d358b88d9794e495271b092468e323908989d426c979890f0f24c65a269f4059a79))
(br 93
(br 86
(k 6 16 0x24d2304a9af4990a0246c45c84958c88cc84b34d6a21c69aa67517c912910aba669b49c6921c894d47f48ca32cc77b5e42790958ca52778aba88f29d)
(br 78
(k 5 9 0x3e5292444650faeaa2a0c944394151d253e5338b8bf285564c4794a64649)
(br 84
(k 8 20 0x24c7f1bca31b2909ee7b27c7917528c31c5c4c4f6518c7231b289a7c871a9f41f57e90aac24693be68aa487d24c919090e465494d50110e49d14a2a1f23a6a358917e59901524aba6921524cb624fa3c884894a490a6255aa20f98b956a8a3ca326c9f1969348d31329121135d229193e5514c4aa9491b250f749531484ab3651e489464491748cab1fc47a1c8946924465314d69a7692147d312634d9192695)
(k 8 19 0x12aa8c649191b38c93a8a66f927c894942457e24d1e48ca324cee3e5424d855a349b45927284fa22e91a44a124c9b5989a9db1723e71a2687266ab2c25847d536928cc8c934a9231f491a1e954fb641dd2328449acc4887349943170fa9f6c9e48b956515315248d918a3a927686ca928e926463da54a328447aac9327d5d1424f9267791a79292498fa48cd78c8f24fa46c209f6c8e33bc4f9de653c88b27d2250891468d489ba8933bc499f46ca7cab244a128ea89564fa8275224659129aa364b21))))
(br 95
(br 84
(k 7 17 0x11b49ca2aba8ca4e98cccef4fc55abb2348490a4e9f9368729c299219187baac8771a7e4852524ae34fd1607d479163faac494f73e92a7b5984655763484878191b40d3689a442ac8181a8e93a669b951525694ce3689a4623681a46719087d236531d274a6aba92aa248df248e622cd1b48e430f13d53ccb4fe663191b598469224093a45c5cab7190e4d51b4fd1f2ce2701)
(k 8 18 0x237010993e60240dae465293bd5b4526292c3c7ca1f510b32668dc5e8e8184dc0c976b850d378daae8fa4e4bbe53324648d164bc0c8ca83175263a40cf92cd271499aa4f2326a93c5e1ed90f98794744c9343d0335db26109ac5d563d9262cd1723497a2e49d664dbe50113524d3f59c6636544f94947ca2e4ac64ef719252d2a2be48ea3e92d448ed04b59de5ad495a525a8cc4265374991e4ec8b26e2e23557198185925519406261756cabb493bd6149c255276c8ab2cd4744ce33e68b191333191a4429c95658954d9275995629292c3c75475014584d9d51d24cd740d0157830b8d2f40c932cd2e22d5a4649aacc9b12f77a32e315a92ccc26aad55a5e49c0ca3a660d5332b6327cc8d2321))
(br 107
(k 7 16 0x47c8c824ca7a5a864fbdc7328d3f94a42b31ee90aac908734862e0a319c959d95f212cdee1469acec9545d2322e9d87b2c9aa6e3662e4ec98d4d1792a1e28e468f8af9089293a8ea7d0f13b1727b2365c0c23294a424652191b35664847f8b8cb8187f2752b1b)
(br 108
(k 8 25 0xf948422e99db541658f63aa4e91a064ba0e8f8fa5088199c8b4d92349c81a4ecb5388ca4291a4ea099c994a89d22c972849b5347d2544ba6690a82929d49959819d1e4eaac9528492a463da4c3aacc972cd1c5394683a3e93a264953b23693aac935993516651a0f49919f214792ace2e911472766a999374cd9658ccb92a5e334959092107d6594259c0d3f9192f4dc8b2ac92933294ed5348dee102a99268f2843fa42b31dc57b2e2e93893b2d3f83a7c50c8da9e9da4735a4a42237510a79793e91a2f3526a45d2fa4c952718b97a2e919759da4f2165c3c4851738a92694556428bdd4fa50d3b4dc8b505034651710f4ddf2a0a0691a934d1c449468ea0caf952527505331d)
(br 72
(k 7 15 0x4d51949521098a6f474ce3297919928a3a4a43aacb3504a38fa1e19c8b90c0c28f25546924ca3e1f5521bc4ca4ab0d1c938c8c495b1743e0224ab095a674fc56a2e42e32921f4a35485395a4591aab2cd2728e32264492b5f222d3f41d3328e432309b2264247c54aac91a4eb38c94d224a962527466031b1668b9269aa468090313)
(br 78
(k 7 14 0x1454cca94fd27152a4a6aa0c9432e2e93da5511531f08f1472511799a4ecb4f8a3113a2aa2cb56c64102ad26566548cb4fca45693ef9226516361261c4992b6671741d1310f1b65c044d596197455d465da662a89f30f)
(br 84
(k 8 20 0x12932c8ca3e93a4a8da42949ec32a7a99a9294db465a4292a52a72648d94622e83a369b29c4cd354f62e45e3693a3ca322e8b1174a4ca9365a261f5664cc044cdee8ba42518e324ca34864648448667070524ca4ca9a98aaa3edd4af99c5c9aa0f2765827f4d1469966c652f040cc59a7cc943e4a366a7b231231c4fa9299a9dc8606405514a6269f2f2b88cb47d35b48f95367a336929298d664995a545988cb2cca7554791351fd2f56c9b2cd965390f1b9091612792c8531a8c3ca887190a925d4a8aaeb4a532148cfa4cc744659655a524c94948d218e9513348924b21878a2a3a27f455259b4d266028d1315752187a3a95)
(k 8 18 0x2a234a52a4c744594693c3c91a2e1cc9b4592a34ab41c6421fc892328da428b4a44d9264bbe43fbbc810eab31664b9668e26c930e345aac44a9c9195649a8c48cea49902b35685793b15b478c9194c64b03232f7119484fa50912409f3171472741c665554a4629fb020811cd169fab53390c8c9da6a91a53131698ca0e4653191a4e89a653e08b2bd962669722d3171a6f1741d1f1124d9614cd1aa6921604e22cd4d8ca4f1b44e022668fbe50148459c6e1ecd23e38c99d1d6323691a6aad8c881d5d274fc8ba3e91a4e8ccce6213e5b15a91927339488144c89ca4fe247312492923f31808a4b32b4a4e9acc50187841c93b0aeb0122e91c3c41d1748d3b32a7c41d0e91851e9283a6d358b96626c694fab64279))))))))))
(br 118
(br 80
(k 6 11 0x2431711a549369327cab1368194e2b49d548e2246ef2cc90aa5562ec931367303690b0344d368f246ab4f909405314cb04d7)
(br 76
(k 7 14 0x48a9298a7509214459094eafc2729d5fc0411726e8a55a72bf809224faa4b0b644e529b0a322924ac266222e9d80b2c47d3749d2f43c9f25e590daa9136a18a98ba7f458488b9674506153702a924e97cd6021de3fa869ac8c9a8ff1b49c2c8c25592327d272acdaa99c91749d3922e9fa0799266a6a8a812d2a2cd662c1)
(br 96
(br 85
(k 7 19 0x91a6e8fa4e8bb65014245924f4121291a2e32a7c8b9de4f9c49b12748c72286a69a71f45d1b48d2726e121371b47d2748d176ca440b2848929d3a8ac964a0c24e20bb0908522ad11f46d234ec8b848a0d0d2726db28511b26f4326e0650d278b89293e4de43032723dc8d1777a248ba4624f314849f23e93d06124954144a0423693a4739177211218da6a999a70127cda27c83274e24049f42902a9)
(k 8 17 0x26d355695f0315a539a68b27412e9d2b66a2748f3f8914dacc225511c4909b480a2e858d85d95e4d8e2449a653d4c36d947b479394053aa90ad246424861234c7998a04205391fc9b5989da66b34d52540c21e3683a4b3948552c71662ee4263d048b892a1287a6c8b0894d9671781a4e08190c3d3f4cc4ecbc3da7f276991749d0765893b4d0711748ccc87a2e84a7423e66a95d8cb1963db4c84acc4790a4eaec90aa64624e978a92466b0149497d06269f))
(k 8 17 0x51461544951e469a3e5f967211195053145d2747d8e808e2579a6928bb06749d1746a02c756a4448527506124693a89049a4e8bc6c8bb2d5632d232ac9f5995e24d171c438aa2ab5fb6448a0220485245015583da2eb338c8728c84a528ca7690841a6c69236724e6022149b1c52293102365194884de36939df399084e90a4892a4990e4dc6e02ab1c65391e4250f12590923034d94655a5293a0e9f6395e22e7ba47211b2914049189b4dcad48a4c2352280a0eab0d34ce4248a4689a7d761ec610e34dcd64a5393d89bc8d7645c8487aaa56a042bc9d97a7e4862e43a73011235d8e340e723890280aad7ea9))))
(br 79
(br 137
(k 0 0 0x0)
(br 99
(k 6 13 0x21e06cdd47d99aa4ad22d098bb2c9d811a9d99b2d0935c9b8bac6ab08f2853b26db22a4a153884d1d5a4e81ac956c8facb26c8ea3250a9d57030a990a328e849902a92b62ee3)
(k 8 19 0x13b1015982153a56acd034089d48932cd1192cc854ca02404cd4252238aac892840fe4da45210ba48a8556d92a412340d0150aad9aaf08ba46e34a55a38d17405075785494e4395a4ac848ea46246a9254ad29e43034042bd524a932568a0a63334e8d94f61317135205234ea13271234ec1d56cb08f0ff174a5660a94262ecb29c3facd567bb44a2891a3d4223d520d950c1e5248c91936a13bdc648ce33dc68bbd0755891be4cb4eaec4d5194cd3d81a0e1de90a6a9e9532325ea9a2f03117ad9533312345ddf3b167671354f6473741dee2732342442647032671722e9b9de81c653a2cca7a6e9294353e3a8c91991c0c277191fd6610283264891c5969b9194d51f176c91722ecb34e0245d072428c93569bbd76c1)))
(br 85
(br 93
(br 96
(k 7 14 0x45d194d453a0ed326a6ca468481bc9369c7c8741d2748d174481da2e45c9c7f50b4441d12428ca20ea1a729eaca80a3c4290693284d24eaa4615432a64e8385f9529ac9ca9952a1c7c3d9194494247c5d079d906ef)
(k 8 15 0x11a7ca6a23647d3391a2ef94ea444893b012427788fbe521424ef63a848c9124953910a9c98e69ca43dd3592d44911f246a2642106448fa69a866f4d49380869a7293a66919a66247d073bd42a922e46c46a4e42c5d2a4588d22e46c9c7f639474dd1738c45d4723862215131f0469474355527909428fc8d52d90ef508a8a8a895249a8b5a629ac9d1ba8a4af948d224cc6f21c7f51ca3a6f1b2372712146d1a3fa6a93c5c8fc8db214e43a4ea4cec93a6f1b07b49e77171a693c8e1226294a4a9ac9c872a69292731d3524c874763f3b41d1722e83a533310683a5292a6ea191249c6c90a628f8d95269a92c8d52d1))
(br 99
(br 129
(k 7 16 0xb32fd174dc59d3548aaa8ea8e41849a729acbd3751d3626c4890aa95992a4dd42d91b260a6a8c96b4d5195355325e83b190926ad9304a9aa8a9304d94668e126a9304958ec7cad26a4d67a4d62e929de2455551cad8f88d28e329d0ad4091f4751960877a44495228d255a21253390a8d1cc7f3bd42a7)
(k 8 23 0x1274d48d2749da3aa3c64468ad9da9e305212b5012a47f93a331f4e4174814892e4a90e4f53750828ebf4dc6f99a4e319066b88c974f90d68122d669125451d1741a66a117e4aa8e35ca147d17418c68d04735d474092a5091a4390642a6db22448720c41a84952349b11d2052993937013a8812842729aacd22438754d94246a6ed925e2cc83a390f1f3f9014a437a3ef92a4694648d127a2a4a2a50194a32811b28c95a7c9829ccd53a2128c9f29aa4456a0420d014892ad12128c902c10ce808fea15392f51d5359d7f4dc2ec7c8e97397a6e8ba0e9b11d2e9079ccec8fa1c122a9465669b860d45195fa0e4654f4f49c6c6095a4a9554c48095aaaccd3a84893126a91529a902c1254ad06949d29809029d182498faa78d8a92744e95240b060ecb))
(br 96
(br 119
(k 6 10 0x13d07654a7b2741d432a697953514a9a3c7c2a29151cad8fa324dca790c0c51d634be3227692bdc3aa4aaecf52f2a5439c897a769bbde4323)
(br 84
(k 7 13 0x10236a0c2428da3e69419fc26283a42692055141a4c20d0234a748913a3f93741d1949a4244ce49ea42449022053da8c7421d198ba42349555151d4c51924243ce445d26693686b46539215321a499328694e84190e6d2766b01)
(br 104
(k 7 14 0x8da46d942446d0349527505b2918d94f6129104790ed922c69939263f936a10ca41d232e92518c83a66d325e539968da0f5128e91a2f273a9274bd0729d068923e81a468da646c90346d2741ea236642b0a6214e8f8fe9ba0e91a26b249d1b4cc7427a69b48a194e4da5e9bc6d1747cd328b2744a6a46d1747ca2a3b274d53301)
(br 69
(k 6 10 0x11da1a4a9ba6b1b26a8ca4693c843fa76b311f48e42d31124ea6e2249d24ce217e41b64c66988eb4c834654f03)
(k 8 17 0x99245b24e92e631224e91b4c95a51d339ccd44e94f510bf7b9b29ba3e0734c90e4191256a829b9b4915393b1914e4e8cb2249d4f54311f1f36b4c4cd26244a1265b21b3434dd122254e4ea6c3a86948cfe1fd194992e3993651c5d24d353652305d8da0691ce44995a1fc933ac24808eb19489431232740cd323b1926d0a246d94e5094644d8a3a8292c9e2e819019a9a53a13348d063d90b270ea349fc9b5087b9315051d8bc9c8ba728dcd51f40c8fa368ea02d327297a3a80a4f1926d32b31ee1a641ad71f4dca9c6d2326691a768fc9c48eb30712346db31d908a89c42263a9b2368eb4c4ec878e94e4e8f7198186ca6698d0ca0a5e3d8891fe3b19155225ee51d1d6cc9e2e1a43a93654c6948c7b26d0648b646ca649ba5e3dc666a81)))))
(br 104
(k 8 18 0xaf0ea419428d04a53745cb35363681b64ea365069925448c24f478da2e836c85790e8349aa48da4ea3881175662ccaf34c579a7334985995292a66a3c0d172bc287515268e4d62e29247a66a7afe6f1b49c54a4f236ca4424e92a46d912759c24f9489271fd424a932a7106891522a25493299ac665967034dd172bc495434ed4fa4a5224489a8c6d2323e91c9db23652990c742369ac5d665791722d1b20491242999b424636d94689a9c54d21c49a7a9a9a48d549122cccb34c3f93749d1f6c9269aabaa94c92b01)
(br 101
(k 8 18 0x3e415aa6ab2a0a627bc5d2780a06cd42445d021d606d911784a028911749d9a35d1749db259a02992543892a5988da4e8bb650294a6245e124cca0aaa98c9d1b0469ed1b8bace029d2528eaa21c4671234bca349c8d6c8594493794ce442aa2a388938d541a48d6c89dbdd1b94aa31d90921067a39ee8ba4e83912831554ed499086b224f749d07a88fa49d0794c75020e49d4f5294766225f2146497aa654d2f55529484b3a3c6c4ee429aa37272368e8a99473593c1c93a9a49eea2ee46a5ea9ccd4b2629ac9dee14347aab3b26d278d87b09e814d53a11b3328e4c91b4357c5e02a9)
(br 105
(k 5 12 0x10313a3dd1f48a12275f223280a753251c9712290902f711d47dee37a369dc049d54acc54abc89)
(br 107
(k 5 11 0x66a4e98a7a44c5c9cacca1484ef15a84a6a8ba4220426d22d9424a1484485b3172659b1b)
(br 89
(k 7 17 0x8fa459a8ebe44e87ba433346c9d4e53548c044cd3948d2f46e324664e54d273f936135348ea910d29ac043f9368ca4e814ea42d912240a549ca8e8e88d474939091d408cd4cd19103514f434a92a885540b64934897553424637391291c90237a1602a920211b8ca727c91a9ac050948ab4232912053a42891548a926db24cc8b46d3980a64719ee538d92b4919aa4281a2ea1)
(k 8 20 0x23ce380aa48511654a64405528193aa12064de7277a3a091819de9d84a5258d3b48d0949d294e446d2227b2349d414d5295451b9ca75f24a88da0c81a3692a5e91a453312f48e073949d1d51c2453a8ec5c8fa8250d41476064762e9924693a8e8ba3e4ca55b227293a2ed9246421314e5274dd211c890a731ba8a7af7091a86aaa8f395251948aa240d23236422329120d02d92424e647291211c48141909494a3a6297c647cc8d21489214a5519cb8c4e54798aa24688340a75524851d2664593590c5c4c93a97a2e2064222e834cd531b80afc212519b49d2a28da7293a44a891640b35f240cef2544a59af91de3aa53094c8335024cc6e021330350912ad)))))))))
(k 7 16 0x10346c46d1947d26918f67188747d3a38c9b45d035789d4a4d947d03404e351afc45c8ba6294a329ac055ecb053a4458d3971cc49d0874c5a622e9fc6d3571c057e4059649aa4a11015493a4981ed22949029d50501698a950596508930c64db65a2b321254a528082a5c709658a726d2932d9aad))))))
(br 88
(br 137
(k 8 19 0x659432cca960c5d4d4bca98bf4dcc12a6ba2a559a2cd4b4c744f8cb4ae7697cb49d9369790f2ed2b9aa4a4dc878eb642866a32d0f3052b1ec879791d9dd4421d379da4e2a6a1d7c8b52c57953378ba463bc8bacc8babd232245696640a4644a7ca96088088b1263daaea5a54b35d9222049b56c5c2ec892452a4752b459673b093c5cf29f12b6cac323658a2a969b9c71712a7796645cec2ce2e23cb347e77010a9388a9b0c7424e770f23a87c8c439023ca46ad5fc8460a0213ac1ac9250c69390f2325b3b4bdb213e9db05134126e4de2e91852e6aaca4aa6a4e2ec9996c5d510912b62ea0a472125a90a7c47a5a4c93a8dacd2b6589aa6f3b48c38c9d5da0256c5c92a0256a1f215fc644ed232b3176c93eb9)
(br 139
(br 124
(br 101
(br 140
(k 6 11 0x14b48ca3aaebf9233312d2be8e5756599cdc2633f177335a947576422a52b96b8c51c95234ad2be42254992056b6116a5485d534c248aca578a9246d22a49995e9146d1499a4257a5aab25b29)
(br 70
(k 7 12 0x8b2bcab0aa91ca45b50f55c7b4592510e4ddd576404ab57c84081bcdd53d4de4291051cc2bb43e4280925265015352345087a66aa956762f8fa0de932ad222cc792adae23cab57aa44ce524050f24642cd)
(k 8 18 0x22c8124299a1e49902795149ea52a392699b344c68a8e84ed312edd55d49440956ad90a4443d2b3192a5d90e2450f2ec6721ebe24489256dab528a2ed2b96922878791ed572448b8193756d5348d474ae362b2a2a6eaac852b4b529129554e2b09671d5343292a99b691b38c9f9371e5478da1e9328a8dc0ef6156a9dd5294dd3f46e6623c9f2ac318f69ba365591b2ae66a989171a6ebe12aa38e46f13e4897695c8c4a92247a955ea90a9956b0dd43991e94a6e9da2e425a4aac8490d74cd8d9294de96185694f61e21e5dc6c66a2e8a0d6872ee5f1ccd79f87d4cc812544593d5155d48c8490a66cd0914acbb43d473192ab54d8d913d475b28b242949e4cd388d74ec9d98c9b2ecb30ae8b0a5389123c9167189b4092293122359123e9029f2ea8daad5343)))
(br 113
(k 7 20 0x1232548b1cc91a44a50de9194a872364ba7aaeaae9fa4e728b4c9d3f40d222beaca93251b3314e8488fb310a55a523254a5528c89d26476aa47d20249d192eacaa6a468a275192a65a0be398ea43a2ca3a5cbb2a47d24a56a451d90afc1228e8f696c64a946c90bbc8dc9c3d94abb5f956b527c4eae49b)
(br 104
(k 6 12 0x12a4eaed030fe4e9324b91ab30d9a195e77a4c9b1664395e5d9e44cc935d93349d5691a06b509f2ae6294b342ec4f932b340ebe918bb2ad2948e4f2d)
(br 92
(k 5 7 0x10347c8faac4091a489164eacc21e9d2457655a06bf)
(br 102
(k 7 14 0xa190711b452435313f372049d4d89b45a3e26c8b57a370326e8f89391a814f656266aad0d374ae362668fa3d2b25648ab64626c8f35d26ab2664e823e33334b5564b6a61254d4b68a4ce422b5334ae5250d2349d294b456c8636b3)
(k 8 20 0x1214b44953d729228faac8c8fe50c8f4588cd156618c6f24d21245362b491395570309395331235222a56560e3a878e52b6521cc5d29490a76b324e0224a94a5a90ace8f1b21e4589fc8e4272a5a4852d25a0cd431bc7324296a4daf3323e9995eb0adf2347848d2a5091ae505d27c932cca14648d2be472111a26cca4faa48927e57a468a29296b6490856a4eabd0dca8f8a947e5b234ae524ccb323c931cc8750c9292a98a8aae9ca529522a65a90afc2a52724f435fc8c898d848db31b1b23fccc54cb4969532122423646379266bb9491926915589da4694c9d3f0dea5a465592349ccca9a470f2622450f91a36bf2469993f2d4eaec21ca524650e363c94a24d224eafc895d854c6d034d956b5))))))
(br 92
(k 4 6 0x21e599568d859d2606d9)
(k 8 16 0x21ebb32cab23aa3c0c43d766592b5596d17e65cd6074924643a4e2065da3c81a1e5da6cef176e312254acd1f608bb0b5719662a6470f26e71956408f2ad5f8b0a8b430912d4794395e25e91494ad4dc0d960a98daedaf2112a535525988b1dc95a7cb31164fc9ca9608a92ccab38c6249954a3422dc64d957275f96952d451c43b93e459029b0ab90a8b270f28d658aeb0454c8449d8254d166a49c99a1e93a975d176a59961cd1a93d153b0117926759526ba5753546d3d90a8a0f24a93aaba92a2a6c9ea8a5a92b430ab6092b27626d2236a193695acc4ae8659b2cbf13b46e8695a46bb7b8cb1334dd6965d0cb3169574f2489325593b2849527d6a4ea8a9b1fc8ea024dafd2d81cc4b0896c3c2753787ced255d8409664a93f3350d3b4dd969592153454aea49a42ae96a4ec3c48a9acb71a4719)))
(br 148
(k 7 14 0x1365992626d4321d9a6888765976152468e287224975aca749d571b13b46d336589f16a90a4d335d8669729f2b4d74ac2b65aa296d555612b4b527e4295aec5793596a3699b2e4625a8db2cbf0ad4ae46cd1765fa744fa465dad557070a92d49590e55b34a3b2cbb8d8bf3363e5164719)
(br 145
(br 140
(k 6 12 0x1035fa66519964acbb2ac9f28d6a32c2457e6baee8a15aa3b2c8daecd7908818fe9d2ad215c8a5ab69da8cb332cab46caea622ce8b472baa3c7d9af9)
(k 8 18 0xbb21c54a3a9ac0d371524d5965f9422cd2715295a92bb276b8aa6bf28e1f2113277a5a5f94651537485973111f6692d2344b53a4795acd599728d9161327b46d7e28d2625a8f25b4526a96a745fae51b5d85868eab9ae8f08dafa869ad149aa871b65898a5a3eaa53511f5f2ac46acc98c7c4791a9888db6421db299d146bc852d9a89ea8e634c4992ad52cb14e54a8a21cab55ca76c94b8fa7a2b4e59b9aebf0bf54ad4b934606f911b2a5337c9de395595863a668a4a36f911bb8a92a9474b90a2a365cdc5497cd0d2753455953595865a334cb2932d58466d166a24ea3a4b2d6898228a9bb6435cd95d9556697265cf4afa8677d1d3390c1c3052d23abf26a9dae60741))
(br 131
(k 8 17 0x930939daecb927655926cb7c8932ae8e6092768aa3250f955865a4a95a7c65a06932ae8e1f35f1f295957431b36d34446df265c9c2e5f2938f98d9a260d44172f98798268d65619dcb412d55a8e9dc7c27d772710f51d7e2ad4743d9b1b054a4cab8db2d257c9822accb1972780cd46596a5d8ab46ebe15a5f9ae6596aaba98b91965da1c65a6681a4e8f212a26c8ef4cd3593a3f41027648a425aa5af949c0c7caad7e122519b272a825ca6f3b1f2a396aab27d7625a9ba4c9f2ada20b5a9a4c9f2ad1b2eca9608932ad3b2d49510e0b5584a99da6a92a431b4f454a4a9ed4d269b93e55be5971d)
(br 142
(k 8 20 0x4d8912d676f9498488fe4ba4cb326e5e24e3613254a66d94b49d89143aae53be5570303f946a3b655611b7ca456197898ac244a92accbc48aae429689b10e6bd0d6a2ad52364a94b53e28ea92d499cdc51d271b87b2c81a8e01c6e23c90292d45595253581b65dab910e4f84fd849da8f5310f1b2e5f2bb2424f847a365594940a6c8d8fab095b352a298ab271116a1a56a981b045a90e0a7a98a78d956d95848fad606d112d5f9961773b4bc9f244cb38e1e32e065c9b260c649d8a92465e558a98da661617ca924493238a32b5236a965a4e5d9ee8f9434d56946ca949d1f60847d27baad5a301)
(br 135
(k 8 15 0x27c8712638c54a4d4e1213da772f0ee4b94e935992f4ac9d2ecb34fb0424cb39db5c126bb9d9c69781ee4297b8d0e1434f4734ee5e8fa1e06bf09f21d036cae447c4ed474fa5e9b668a368829c53ced9a689ae7b12f29c9dccd2b6692b68a7d664588b47d7e1212fe762fea63365f0328d2625e5497e29c774ed667b22c335669321e3609d23dae99a8e8d8731ae54a8d0f3b266a184b53ad71cd1b9d93b43887a3a4c5a9b29f5d9371434cd46598a3a67454dcf72f132206a195d339b9434cca31473b47851ced4740a7c9b94e27aaaa5ea1d146ba87611512ba924ca7b379d88f20561a3a4c4dc4bd4e9ba86c7cec53b074749c6d96f9)
(br 141
(k 8 17 0x43a7b35256549474bd97212e29795a65a57312e492a429a89321c9b94e96aaccb2e45994ecd569ca4be56166a1b3457d8752d0e59b2cd1a38546e33b4bd352b4b893356b34598a74fc8b26c932b42433b3d926b35fd1d2b0919d859a6a9197a5624d6340d3350d2b2ce8ecb28e6595699aee32f92064596626c7f4bcb349c9eaa5826b97629c1756549acc4d966a9a4e53aac0ee27a5e7b21c8b719364bc975989da5f1954c9b498a749cb324d56bf153a39474988ca1e5e2d4a955b2c21d275faec38932a6b45f301)
(k 8 19 0xb8cd4244a95590f4728f2f12254ceca08f2bf043a5ecb2e53e57d374cd355688b2bc2bc814f90ecb2e68ef91474faa6a59265fa76d704dd452fd3f9dd45331339db5c11e9f2bc9d4d94e598792a4af2448765973473bdf3192ec978ab608a2a6e55b3432e8eaf9569dc85253bc59a7a77ae4bb345f2a9cac2ad2f778e2549725f82ae5e3dab26bc0c5fb8c25eab66cac49972559ae3dd4cd1207477c9769dc7c718e3a3a5eafc9c51cb34accb9097e5cbdcaf91a54a8a24cab7c97e3045f96ab0be6762ac96956cb334c19788b24455b2cc19a8a3a7cb52ac515379d88f4ad372768e4dd56cd12155e76bf8c9a240ca325ea385f96a68c0d56f94ad3b2ee3e3b541939ef01)))))))))
(br 85
(br 139
(br 124
(br 102
(k 8 23 0xc6aaead0feaba7642b026bdd527408e26893291ab254cc52d1323890b3d1a3290b349d1e20471485ae49c719592722c7f1c55a49d22d90a09a2b1d0ca94c61299a5a8ca431f26645a568d83fa3f034cd27152428e293c6cde2747f49c99a8a46a4f41267292ab214089ea9a98c0d332b521466b30112148933388aa15a4ea04b526440d3398a7a90a453640d233f89120471468714849154933123014a63293)
(br 92
(k 5 10 0xbb21252a5a9e909117214b5c60714951652932e394909465212bd2d8f8812bddabf)
(br 104
(k 6 13 0x364af49c6cccc24f31495b299a0294c6c255b3690b33595e439294f50147d7e4a8875da7495a7aaaa528f9235dc244d8bb93cb44b533515275a4d64392ab5)
(br 95
(k 7 13 0x23c95071a1a2c8d11b1acc736a02811c68ca02e51b284a428ca3e486029111d35db224238a45c612347922652548d5d91d12a71205da2046d234953b602a907f72a3e2ed015492615a9bc24e54951b40522a50e2a08ad35ce546d2940884b8c84aec84cf51f488e31cc3895b0346e029d1b2a2a3a2449d4dd3d849092029d8195e23f09464a2ca53d919964c51d4a555127018d89ea3f2340c9332e5a99)
(k 8 17 0x8f4f448d635495ad70e65794a2664f1adaf210aa4ad524cd011ae41a3e7199caf23db24851d465224493e951c647a3e4b5ae87242a593d4a49784a3699a8a1c54b2a9ca244a54f49925545468499324f254754b49729536202abb95294b63238c235b2949c6262e52bd1b809ac35c9f235b2488af8088d55491495265550171c846c9c69554b2c10135a5b2f24b21549218c9364a90e4849523c875dad4365295552b405528c91ab323a50a4a9491d4a636968bb72a4e50cd73655526f011438dca4bb2071f11ba1ccc5dc6527908a5284988e280942848bb969ca2253a6b9e87326c46eb66591c4b509659424eb5d370a9296069dc7e5e2365dd0c8c9771f35c46b2d0ec7)))))
(k 8 23 0x1c48554d531b9ea6aac9164ec052d0a99ec242cc8d52c8154cd98da5a99ca5194c447d2d8191616b4356cd74de37212622cdee2463225527204914c53d848d935c9f2464223657ad4a52649d80b2c40db22b47b8494a1fe42484d72063da528cc755220699aa602bf1094cd2717e95c04911c68493e92c84f7548464e2a4a6247922ad27db2bb24e2b259e64dab8a929a844a929a9533d176409b34b21281d650e153014b4d94257e12b98bbca4cd43bd2b32e6327166819269da6c27c9b95a3e59c24a97b8246864da4e54d4c77a6a939ec91a669f24e27a8650d271feae48c744893ebb90b04908956c9ee1de819524fa1c9893684952f70752b533479764fc858259a847b9221acf74dca48ef22c9f524b32a5833d84895bde5226647bde32424813057eb9))
(br 142
(br 124
(k 8 19 0x5aaa6cb152c7152bf2e415d2b48c8746c67658ad2657e2a48d22492a04d12958e46d6ad918e32c98a9ec72d5b25cccc28d8e3657e69a4c1fea29a93669a9c529322be9128c8b5f95e599a648448afd725ab8cb18a9a8a5a538a95a5394b58e5c951255234b5a25ac7c24e761229696acb25a51ab2c72fcb97693b4e63e2fcd34ae521cb034e67a12b9eaed532572990c1c9d9430c74392b4f29ebf8d8a1a9f2140ca335e662065390ecb15259946bf14d549369aa869e946c735e5e24243946cb34cbb95a6e4bcbf9384ad372fd5256c84529326892a5f9472d2a69b946b50d19696b3b8384d60693b1c9990ebb2fd3b8fc042d63e47e0672a4719)
(k 8 17 0x15b0314934c43aaa711f53520491819642566b23640aa68f1f5551539caaaaca934381a240f64f906499b60610a448929cb1caf28695b0448eaebf90aa4296a1ab28f917352a60626e629913211248946ad24251aa58e5a93511e8f90271112489324090ea9a6d822044291a3894ead102a92657ed9038819eeb41409222a4a49523d63575a8b6420463a1a6a1b49f2b45124499205361ec8354b06060a94d49ed45b3038dae52915230491264a9a18bf9d82674753d8e5d982a91532926636264a91529da9ea9b04bb958a92666e4ae4e4ac54d696096a5fc0c5da5651cb44ca531b838bf3053b8fc0519))
(br 145
(br 129
(k 7 17 0x6997e9aa9d3323250519669a31f056cdc875f93721d336596a598b32854e68b649084ee72a0bdc8727254a5b3d14177aaea7a569baa721608c127d6a7c8872de9cbbdb25184cd57a0a8a54a73354252d28cf95c89ac8547305961024cb65092e52108b485dec1242abaa57eed)
(k 8 21 0x4588b397793e54b045f996a09432925455cd6458fe5c9824a8c132e56060cad4969952f750c952fd662a4d72cc893649b9ee38d371f64ec12fccb90c246597e10ecb15590ae4bfab8bf538bf2866e122bf394bb1a739938d122d2b27c49a5a908bb514b9274a95f99b29122509ae244a75f972669973d0815057e659725abb41a77b5d93e29c9f65942689722759b33838ae966abd0c5499a598e35d9b25096a68ce4689b25aa8325038aa57e6696a6ca97294c53d157346865a94f2d16f9caa7354ccef8fbe4609964a8599ae65c84b984883ca4ed4dc93b65334bdf31b24224293b8d1b1cab195a5c947334a493a36bb334d719b1f7c98319))
(br 148
(k 8 16 0x34c5f9ca66b8d014bc2ccd935cbb3344853d639664c972ed84a4b2b32d33054b1ca12ec8d32e4231cb3264cb8497224e53afc53b349dc84a6a8a9594b2f0c732d0e136c73465e2864db1cd3909212a57e11a810de46aa59b017cc6c1329c9532b5995e5c97e65bdc202a3639025f932659425c8cb13b5d9a665a8c9c9766596a5cc8465cf4204ad808fe53b3454d438d996bf7cc1c276b59de49a56438b9544a95f9513965f1b1725ac7ccd7c9ef19)
(br 151
(k 8 25 0x2fd354e4544676397e66c041535554cb3296a29c8ced90a74e5965786394f512bd9a5cccc274a12a48729ca51021b493274954894a4c84192c8754afc2a58eb3152af2d480ac69aa7a2bd4f2d6aa5994ecd0fe52912b912d167392e6a2d181a763352154cb935e5626aa1ac69bafdc71f49c9aa72959665555d4c54d4b44695e5ace495a73358f89da96a4a9a98a66b194d9c92d451365390f5339416650a4c8729672a6a34b3ab6a7c9e031b3bc4acd79e90390ab69389bdc4ad2952b8d8b594a43b1cb93346399a77ce4d150d3b4acd78fc2459a9a545635acb999a629a9de18e9ac6d2b38e3f19)
(br 154
(k 8 16 0x364c74c498a5a54a835351c2a73949d4347d830714747d072e4959c8d998c6c6cab24a8c12fd52305432115156933aaa721767698e5fc9c5dc860e0c725a63d4eaab1a569cc0cbb4ee3e1372852b6cd7c58cafa9a6e9cc7c4ad392863e4857676c1e36f91518da86999398fa5a66b4426666a6f1b1c70323696a429dc7df3190bf5495a4dd3b7c92b32d2134e4e8c8a11524cb0454caf818b39da56f98f9ef01)
(br 141
(br 163
(k 6 16 0x1530c132cd715354b1f12b4cf4254d332cb32648d54e03392e4f7364a5aa62ccd754c952ecc79ec25252125c9ef1916a40d0921343545194cd5f6395e2868313754a86af4cd5f6099654d7721)
(k 8 18 0x40cb94648490998a3280cec8494b49cf72bd7c8d4ac535273650941d2a7bd4c304c735cbbbb8bb4699640ca735cf7a9c8483a6e31ccb2e4bb9d8d94053baf88094b4aca7295075db4ca12a69db1ca9a76539b24694acb2e50e99953534ed34452a32bb14e52acc8cb2d2a20e93a6f6b24c53a4e59d1922ca949cb3808935d9314663f3b23e57d1f14abec9e0283d4d7e31a4ed274dcde24f3140c049daa71f084a6f2737902d931aa71534653b80a664c52d54e3e9ba4d9a4e4a11965997f0128ad95447794ebb2e49ca971f4cc404b32358d6394e69ab676a662ccbf2ec5da1c80a9ebe31d334aca78f9014953383d4e42f9))
(br 140
(k 5 6 0x12b47cf726e4de0231cb99993b4adde2fce34dc99a42a6cee3ef9)
(br 147
(k 7 20 0x7b8faa6a447f28d21276d927c9d524a90f74e5434f5de5493ea98a1d1d3b57d531f642c10e354ca37793e54ae43bd2157dc6bf14354d472aa51ced5f95b1ccb14134c99306565fc04a9a564de7654d1f1533453b21d765c88766cac5d966d31a65fb8e12afbe429c7f334b947ea6afa766397e276a55d94328cc71012e682a69837ccad33183532024f932a6b2ddb07)
(br 146
(k 6 12 0xbbaa6c129454b1cbf9dc84b90a9d0582a6c1c9e9b24ecd34ac569426cd7e4277865bb4a9937338393b5052d4cd038fbe547)
(br 131
(k 6 10 0x287410b52e4bf96be4d34e48f93347e821965fc04a720295c7ea6404bbafc8450d334adf2a9ced47)
(br 123
(k 5 9 0xa3a6265a76197472fd3b81cdc9daa72b17f33266958bf35c5ab4d33a0895926b5b048d2fe771f)
(k 8 22 0x3e4a9aaebba7210f5355cacd7d397c8aaa7aafbe66e2bef995856a565ab64e34e4234f956854b1cc13e6565f8a0aa6c19cbb677030a1a569b9414ee7a1374329ea6c1043a2582b52a6d91376089f5488329ea6c72a22bc9b60b2e07470a9cdd2b17e52cedf2304ad54ca531ccb2368f0109e9663f952c14ad5328c9535c51e5660a6e9e952a6b1cbf848638c730657099c8a3ab695ac6a9b04d7988a1cad474e4b5286a927a50cb32a47f5168e5ad4f95aa6c135cbf908c128c57c85a612a90946a9aa4d72fc8d24251b4e0254d0112ea194d504c7d0d8e5053953896a7ab195f510aaa0cbf264af2d66296a6ea926eaba7b43a9c0c80aec54d7ee37c9212fc4ad53609462a572295554c58e5fc2429d635da6e2a4cd126c74de12f99dc7c13d3954e8e9d95f15f534ecb97c854d4f5545494da9c06a2a1be4d34ee3f33)))))))))))))
(br 82
(br 139
(br 154
(k 0 0 0x0)
(br 104
(k 3 3 0x2bc46b2c5f91ab3)
(br 92
(k 5 9 0x814bd7f09494b3364a1087285075d93d4bdc6598819367113681d048117681c857ef9)
(br 95
(k 7 17 0x2d49d09b84a6443d574be1238d0326cbb80a4a2ed0390aa49d89d0f62a5279dc24adabe49a873f4b5c612798a3a94a4a96b8e3609d549c49dcc463a468dc849dc054108fa8709475574953f7195e4c521406364ea457627690d0ca957c80c6e061c6949da710f2485228d4b44b4834ed014949171976a9658a91daa0a03031315249980c6c98879908d738a02a0aed36f9)
(br 99
(k 8 20 0x9891a38a129690e92be5031f295aa46c84da3ebb23df250cf43e501285361e66623696be52681d2ca194295a4e2ba96be52942536439ae8fcbc2b449aa5960897ca4ab507b76a4aa92853632d1650ca91ae891fc3190f52d0e998fead1f4a1050d4731c6d3b1cc93285337ca6d3741d768f884a4a6cb2c8f93c8446a4e0473d917272a43d9269b0de928924895a7f234f246cd9252b54b4bab30a990a5a8ea6224ea980a5513)
(k 8 18 0x8728641967211de4aa4e46a84914c4a1921949014ed2d287218d850cf5c62da96c6c9f38d2a4ec8da4aacaae8fa5ae343be498a5213ed924642809312452124301939094b4e22ed3624248902d94949d4689321e47ad53d212b31664490646d2a21ce5a5a1ebb0875d92e479c414390a0298a1e795d93247890a02792256a40a6caf1da499024487d23c95205b2365224a48f72a3412644904714948daee4271901495654a537224e3204f24aaa5f2cb1f29692250d5e4ea4e0f990a5a4f5cb290877ca02a0a757625676a024ea6e50aec814da361f32946c9d59a0610e4e8f6bb23c812bcb327d6ad7))))))
(br 145
(k 8 18 0x29d66274a746d7e2c29d46d765cbe429d665683cbb4915f8549f244c6d35525595d973210b949c93be576d92369e91ecb015ed7909215094329c711dca15563635d3af95d8f95c84a5215189d46c9150576f95f8396be3e9292048b6989354a6af965c1c7c89dbe51b5f890bb48d4f4714cd352a5966c8f95cc0c71a52518953dc3fa8dda14e83be44fd1f4ac9f38cb34de86484a34dd4d93b65763e572176aba1e51be424df2b309d98a8240926e54fc21c7771a3e53a6e4ea449490f2b5db2140d7e394e343cb31c6d32a52765c24948d932cbf90c4c1032f4a4a3599295f899a528da75095c96ad1)
(br 142
(br 104
(k 5 9 0xb32bd3746c5394621d3b26d6180a528fad42be369490ed9)
(k 8 21 0x6bc6d2f28cd327c5995e5fc0c81a369599617e6b996875393e27d2b3f8cb5451210e51b1cd72fccb51d261964397ea74ae7a2bea1c0ccb34d1b9989691a48b1c21d22bf2d5c640d3b4dce322d2b8f825a42ced264b50ec726698c6c63c1c9f38d76f90931fc8f38d1f2256a2d4812451f46ce35fa642a649d1c9f4edf32944c54a4e2d43f93246a44a97c85f96a81136459669aa4e9901c6a2a196653c6d072d5f29aa44839468197ea9659ae4f8438ad21c9f3cbe411c8f47d5a891844390244ad42b4877ca9a9109321d0a89a9aa963847e764fbe577011034a5f21c64d996871f29f24d5a13d2b28c51a1d5220687a5a948de65cbc276c77ca529327cf75995e26ca949d6a8993b27d3709dbe5264393e9b9c70f4049dc4d76d90871ed2d18539a8ac24f8e2a08874bc94a672127df2b9))
(br 148
(k 7 16 0x12f21d8e5d88712624ccb26d1f97b1cbb1c64d9764bd6649afcd17cc6c31d53365c61f31b5da56242f93bda66885fa7a90c6d2b28c5994e699771f9d846df277afcd131ccb57d261f2d331d1b32e5f0927c65bdc0935f942f99da66054c267699be59617e90be63614e96c84b52a69369c1c2ec9f77a5615b3b27e4313)
(br 137
(k 5 10 0x1095465b3b4bc9f1765a9725fd052525a9e91f505275fc0434c5a96648a02cb176bf9d93f21)
(br 151
(k 8 21 0xed1c751366629a8d32e35117e911c4a11b28dcc45393a32db33587be428434ccb17f1ba89430f7ccb41432d87a569c9b2b909e94e4397e9d3661ed13bc7199698c9d414942fca1b1ccb49cef1966bc6dda18e419665fc0caf46d52688cb18e5996b031665a9af1b2bcd16c97231cb92bcd12fe67210a74d48d2a5965997e9ba76579a209b21d8e5fc0c18c7563a764cb2e1e95a4e25a48a72acb1dc611226cd754966c712659936136a4b8d0e25aaa95246b8cb326d7e2629b2cca910a8d6595149d3968be637013dc0ad76b1caf344b94960687a4e166c7344832bcbf8d8ed2cca949d9627a8dafc28ddab32e5a67bc2409612d8e931ee0695a761352b4e52657e469525a9063bd66f98d820e363da56f9719a71f)
(br 79
(k 7 24 0x284b381c840fe9695253c0d8e579a26996a5993a5c8659425390ec72e5335da56719de92be46395e59a7612128d969da6695a6ef987c042ec9d2e52b256ed878cb2ccb98190392c2443df280997270c732c9351e0699828d8ebb32e76a9c1cf7)
(br 73
(k 8 21 0x4ec4b53163a02659a71b1a71f4942451f4258e5095a6b850c3cf75d97e65a03215042a4856389d5d9666583a8f66995e5f95a59c0cef4cc17e3b8fa5096653936c723cd3878bf2b5614066e77a673b909c61a73b2bc2cf3b9ca6296a1c65a6e68a5483a664e4e52b4d32ed014ce77212022ecd1485019dafc9b85fc3d3752e7299aaa1c4d12865a2ecb353caf34c53a1c6995e754ee434717e90cd63651c5da770716656c0e4a2fc8b17f1b133879a25f9ae51cec17e43b1c9d9daec4247f4d57e5ab8e3ef9)
(br 154
(k 5 12 0xc74c537584879dc3c43d039dc8495c94e327671c7c6c93a7194747cd938d0f1b)
(br 160
(k 5 11 0x3b4d94ed5192c1c2ecf7a3c853117668c9c176876395e13b8fbe5035f96665c2501)
(br 166
(k 5 9 0x13940ca492d40d1f32ca143c253115e9897e8fa7701)
(br 172
(k 6 13 0x4accb9da4a7110ea1204d14cc1030941cd3346771f1967685d9b29b87b76c3c5d9da6990f1f1666897e5cc0d333de772109da6f0f4951f38df33127701)
(br 178
(k 7 17 0x50d5b244715563650a1cd14f52b1398da5611b7c96651a1e68a067bce52b9dc041db6128571345013de76a891b284d10ed52e368794268a033b3de724ee570904a8b3a063da7ee34057e9b9da99a7b1b3de773127298a026887c973391525a9de76cc50134cd19dc7c1478dafd3d47ca341d037ca1f25)
(br 128
(k 5 11 0x6397e9b22c4b53d242aba7b434c52b7ca4ecb0f9234bf8da1ee302cd7e65c6d217c8ed8f9a33b)
(k 8 27 0x38cbb274d93467676c6c065906a5d0d76638e2a9abaaa942871c638c9b274a79dafdf268a7a7ba57394dca98a3aa6872fc5d871204a19dc3c2fca18d91b9dc1df221ca33dd2b6c89dc3da216665cece384cb47c9ee5fafb331094e676a989e94295a5b094e487a1d1b0a15dc1df32708728d634ac9dc1c439a254d7f1b4cc2d4d743a67037caa287c94849b2819766888dadea1a6650aecaaa965d942e32ccd12e4769a33d1db2534e771f050d2b5dbe6361438da56939aebb3b4f769a062569e92b5553d29e06f949cd1658879f205fb1c737cd0c7d43aec1ecbf1f5375d91ea30bb29ced87acccb28e6ca6e0b3879eccb76c6c43c875d9a71f1666897e5cc0d333de7721018e5da1cb5719b21edda9ec6d2b4ccf71da69c7e762c269a369b91f43cee1f31)))))))))))))))
(br 79
(br 137
(k 8 20 0x2849123c9d2d48b25284a46bb1179b9a677a5624cd39795328a9ba7e93c5c69c8d0121e80abb2f5665a9990f4049b953175357148e7a4cd0f4b4acd166a4fd354b63a2a6a29292f48d3f25691a5ea9cb448d435cad2acc949faa31d1454cd7228b5f54eb335a09614dd5b5145851e66d27a289eab29b2ee6f174ac26cbb4aebf1d5045d967231769591718d3659d4e42c113226491545252b48092292accbb4e85d92699a3c912b480a5a84a74812247926582cb)
(br 139
(br 93
(k 7 16 0x2865647f4b66695d7d0f48c2d5b265bb4509524693a2749348e7a2e4d932dda79049d376ccf535508e55c93d689747198e9a93324d2338caf18e57a46ed5496a5c9a3210a1245b263a624ea021cca19968c96691a3c48db2e3275f2951c63ba0e9599632dda91aa6870f24ce424393ac1256f7)
(k 8 18 0x9b1064053656b1c0f2c78093a6cad4af2e47c902388909213c90e9b5489b41d5a2628490290a5e7b90e9b608849427ba6d72ed2563da764d926919450754048d4295a9d1264ba4695ca59a5c86b4ac1ee9797284bbcf63f93695b049535ddab327eaba1e848d68189e91a9092238a4c338f6d94b48912d1c5269b999334267631d2920494a569dc049b25240a4d5a598d92cd0140d5e11292a7521304206a9c844dc25274044da4ec1638c124d02404c14eab460acddacb08b4ec485f29b4ac84a424e9dab90a11454dcbc4da77217cad47690e514ed21e5e12c873b67a13320dda9b2666b90890a9b379d97b4cd639491a95aa5352558e4bc9bcf48d13b21c8b7c92143d415151a0f24abe49924d364b49b54a6aad275965999ae3))
(br 148
(k 6 15 0x54b2cb9564cd4642ee1291bbd1d4045c92676848d5a57be5960a3486bf2b1273b4cd3714243972519963e9124793a68ab3235dc1c5da668ea32f7)
(br 142
(k 7 18 0x16ad148576659b256a6e344a31a25aaed8e5c8c12e4c776c3ce34ac5a8569663291ef96592128c8924251912ed205190a36c94e76aa44da5643a44952d58e286a7a56d94b4f95c84d9174353ccb1724ccad8303103344b5639725d81ac814ad8263c0cbb32ddb070132e35696647aa6cb2d47c92f28c874ad5226d3d2452b5ab1c6388747b053b81a4e9bc0411696ae52b81a32f7)
(br 145
(k 7 17 0xb32bca32e48b0a960aece307b1ad374ac90a9a4ca2d825a9b222ca35c997030c149d2f2567284946102c190c3c65c1d19146658cd2644eb4c204d14ad3a4989d6c9db0f24f09465662cc8b32d5e1da4eb4c83a4a49b456a344a33b57220e7313d288ea43a0e8f122448e24cda283a74b9465762b4bb2cc9790e65c653d2e5c6f9)
(br 131
(k 6 12 0x12b1773b4cd47256cb54ca993321d766584cd8e5c9a25a9355dced477cc949d9ee65c9c579722eebf21)
(br 123
(k 4 9 0x256bb28caf2cc9d047a56c12ce43032e519)
(br 147
(k 6 16 0x25e14e459364495b192e4bb4f4d99da6ef90b931d379d86697263ccc2756644976d3a3947768b32b4ed31cb997c3c2c263ced2b4dc69a5eed87cd4cb)
(br 135
(k 8 20 0x4b4e52f40c7f1ac9b13b4bda6934aca3274d913aad11e1ed3b4e9b2274d995acc4bc4ecac8f59b444788156b2c4d9269990e9d93313b54c0ca1538cb1ac7323c9b21d3b22d5a4e89d29d6a51b1c53ae465972465452746593653b1cb99d8a6cb666274b995aec24a97a42e34dd4f1094dd4c569721729b71d0c56a428b28c71a33332a6459372b639662849d0879092f8cad5a628f212072f25f3325e459a72b25e9091eb36086cc952b46450a5451ea671a572128c293474d5c695a1d76ed)
(k 8 18 0x16b2b2b4b908728d8e5c8244992e54f4757d9a32c5390ec72d4cd2e533099aa4a7639666995e5a973470ad29d8e599a63656a5ccec136c723d5a59a565ad7c0c640a6c8f21d2b608870c12a4b54dad651a9f5f2bf2b639660c643b0596ed90c0cbb12b4dd9a6595921d356394616a56a7a5995e3a8b52bc8b284c12cccb7691b4754c0ea9b4ad8e3b5596598246cbc10e9caa491254a1639166995e599833519b3b90c0406095e59c0dda5dd1e429f881bb43b6065cd7cbb4fe820a726d5f90b1ccd34cef9daa6a68d30c132cb381bb65e4ca3309))))))))))
(br 139
(br 76
(br 104
(k 4 6 0xaf364a112d2764e4d91ab3)
(br 102
(k 4 6 0x126bf26d2b048aa48d6c8a94f526cb)
(k 8 20 0x25c72a5246a329689554be41fc9724498a75c620c5ac9640a46e3548f6968d94049491b4ee02a965871a5e65c25453642b53b405c6a97683fa32969def949afc4997e3db5c7695a9b046b65194048c9f246bb5964d926af17e4d9de9e8bf405337c8a29964dbe66229a98bb4cb51632aca3a07b2be02bf46e6a1f3455a6522751b4a5ae3e65a3b454a528ea03434d47c922ef25a5793a48c9db225abf26e82b312726d962cce34c49b2624bd234ed2db0a4e949c69bb2e3238c8f40c8726d5223f0315277a4e3f8f624f314a636e326c4a4e3262a39c69497ea0d0cc63b4949cb0138c894d8a2ca52d25552cb7c8cb10171a0665be5b232daeb52845f95e458989c68dace6a4245fcc51d4b54917eaea5641a0335205362bca193889accaf778fe2bc238fb0154b040838493a5aa3ae326c275c64d982ed5f966b9)))
(br 70
(k 8 16 0x3cab2a9254a109d25c7b255024a448d274be9294a8a99a044d5c681a67011c681889a66bb22c89a667b2389baec81292ad4d50343e467bc8552bf08eab6064e95e3d830d8439a6e8dace2548747c842bd23908fa18aa4910731f6429aa8576d924295aaa7c8e3449194a481212911c68fa6ea191249c855210756a5648aec9325db24eb1c4ea32568f240ad2488816c942b90910f24996648be408d5759e4226e57c85295251935ec248b655acb)
(k 8 17 0x2ecaf039a36659845b6424114471275316c84d9c6408834cd4b26d19555f2cb48ab4428f60fe8c8f7214c4d22893a21f213c83fa323dafccb2b5021298ca06023e5193bd22b529a408aa6c89146481569de57a241c51e4884d92a43c048113643a3f210814d90e891c438a458e2da3c922bb224816b9eea91355696a3f98e4b813d6a792247d20536578e2598691e51d224711665d8f27f0b3848f244a6c63902979b280cd5220911fc9b598f257cd5091c4f6036a3c9d5d98e40a3e7193cb31ee449ed52c11521f21a47d4a9ee711223e8e65a92a7f1ae489ee5aaa41747360a6d76a1)))
(br 76
(br 142
(k 7 19 0x96be421c96cbc7f28cbf20693a46e347c897cad45fa7a8f88f46c969ae81525daa922698ca54112f34d3147d277c8146d37cad4ad969230115e5a9494a5715650217e5995ef94885fc0caf989030878db2e02a0b64e51daa0ae42730343c8b44da60e31ccb9819b471a6f492048b4da561b52f564d94b539404b99a8fe93836ce48154b0423f2d4a57e4b52959972d1)
(br 124
(br 92
(k 6 12 0xbf11f29e4648d7ea326caa90343d3a11e4192250a7a94a1d4ed30a31d57e23681c249d464bf439034f5299780ee9fa4612bf4bd3d91b8c28c9d8ca7a81a1e53acc47e1e4f51f96a52d1)
(br 104
(k 6 14 0x12340d1f23e81a0287a8c266a2a96489b2459972324e0e8fa06af23e46ca74a51f3d8a73650391926b3)
(br 102
(k 7 15 0x9d1231b0498f6cb87a0e93a569190f1ed235052b2d6062132351b6487a4e958b54be320936591e44ab49d2be3683ccc83a1293883c8d0957cf48d88183ca49aa465794e9784595e5ac8d2f51a569da371f)
(br 101
(k 7 18 0x6c91e53a322b4af2a41dd375aa5653a6243c653d71c8c598bf3b92e9b825e32b50d647aa63c92aa929c5492a53acd262cc8f2d4af2fd3729e46212b49b246522ad04e54369d1c698e635cec9b1fd2f809018ca569887f48ad50f1b069a6a53d1c5494e3ea4e362829aa5299ab4b591c1c599ae6c8b5365373d9454dc29cb38da8a9bcbc5a91656967474f526236d94f6470f)
(k 8 17 0xe329c48d2f8c92f879469d2850108724e1e84a0e13ad30d93d9264bace368f81a693a1c934fe8f1b25e49c044ed0e498ff1f13b55d4347d0e49a7e97c65c624c97c3d1f4660628c4888155ca72448d56b8c1f4a927481245470714e4987b24493598a951c3c2cdb21c5414c4919e9358f94f031454c5c641e531b27e818f68da8b1991afc49a5e13669cbc935f9de95813f80afe8e77a5ed3050e8e97b4cef8da4d0e5189326295a1d2f2fca3946afc653381898a1d274ed2b2cca34bc96a4e9893a2ce36bf8788089d96a9ad35045fa772928d2b49e0e28d072fc5fa56e34a646244af49c8728e3e26d2328ce340db2b5)))))
(k 8 22 0x1094a42b49584a5281245311024aa850102067697c3e324ed270f640a7f231de9fa272f84889aa4b380a6244d1f4c52381afc43d332cca32fd135654949d1f9da5e9590144c7b4ae324066291a52b515920d0f2b6264260640e62d908c9a7092350151d6644c5796a96c8e06cb2367ba064250121280c6d2717e4b8671dca725d670f9788191654a031b1c681a5638d0397c3c65a4f0747d0e1a657a869a96645c6cf741d1f1fc46cda42a0e7baa52621e93aba83893c3d079ace42cca121d2b698fe297494fd2b4bd533dd5293c24598d31ee97a6eaba5735818fe93cc6461ec80cbc548fe932569ba033548e26c12061fd2f20c84a6d2b212b320683cd582b9)))
(br 73
(br 96
(k 8 18 0x54c9b5061244ab447a7ea0a1ea71364b9351c4814243592e97b4c9b5683c9dd420e68790e35b4c4ec8ec6c6b699b48d8d68109acc46a449353e91e3598c409b3511ec48a1e43d0244a6d4e2866326c8957c0c4492e538e25093a40d2321d0f275a63fa2c0ee2b9ee4ba5e9d29c911f4a4a047b98e6a11e719027725cf7424fe0ba773dd36b3090a3a691c48923a9c93b4be02486126d1667ba16363dd07242849a659cec8395f231123ca9c29cd39da1c3dca79d9ed1e1012b6373b24b2f47c87a6f2344dc614347cb387a3a89c850227697c053aa9041a6ca72cc9d1c60610e9ac0525485528485252171a072f4dc97a6f3350d4f21c59a133b8787f424a91c4874ee3e4d48f47cb52a60ec7)
(br 80
(k 6 11 0x13b87c85014a49b9ee9aa4a8984dcd79dc861e3650183822e430944d079192d46d251ae8dc8d077caecb3)
(br 84
(k 7 16 0x10f245234745389dc3c9b4790e7ba3f2125e8fa467bc65292769ea3a94a3e43c04484a34793a12aa5966774de3646d0e7b8d94de0e0711ed1e59cee263dd074dcb344d2191922bb0aacbd21254870d69090e9113692c763625ea7c6c8780a3e1670f4850147e665187b23e9aa1292d355f0f653a133b21c9ca769090e51a12918189da6ca34a60e46c0f68f1dcb326e1e849233b41d76c7)
(k 8 20 0x2824e91f0308ba191f131c44aa0e7c93acb6ca0269ab4a705143c8132c614e91a80accaf2267c937878ef48e0ebb1766c902659e44244ed2f54e3683be4b31ee46a759621cf9275769110224b2f4894624576c72026b922235077ca2413697c0636534878793b21c83536068fa0e9191934c4ec874a54d20da640c87639076595af940921204ad0876998f014488121e77a0e8fa32919034eccb34e5ea68ef41d1f43be52243d514a5131ed1926ccb1f283aedb2b5))))
(k 8 22 0x254e31f27191f234040778db4c8da568328d13061406768f38d0e03dac29154e967ba7b1b44d29484e32428ca3e46a915277a269d0e66b929425013da841212128998e463da02d354913275191ee4e9ed224250f404d71bd42b3040d5ad90d73185251931a5309365024a47ba1ea394e6390aa64638c8f0ce41a044ecaa57c04f622625f2154491a5f0f405c681aa4713649b43afc2ee7691a5e4092321d2f8184ea5ef92a48126c2a48f91c0d7e59ae481a3605135a44b30b338d0328c599c68192e83946919daa4819554a65e38cbb3c9469d254f6091215c64dab448a7495a5e9288791321465294249171aa4a30e6489c62549d26e3695946bb43b1c1e423271438f940e46d904be368748ce37ca44812862448943c055acb))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part2 : ClosedState 0 238 (0x110040c001000000000000000000000000, 0xe7210002000000000000000000000000) :=
  (br 84
(k 8 16 0x16e899ce4fdfc479ce8fa5e89a0e74d4c978e35793a38cd32850e8d21e74a424388baecd340d0b2b84fd346995d29868992dcaf22657a4c8ba168715e2beca8d7189321ca2a34818d2439069f479490d24d8e3453a5034e89ba4e83a6c71abc749f556851c6479d22569fa6e83a269793f34d2b85d5c4691e3e90e4d9933b12f4acd2b8d246491243c7ce7a29544397e7393e74aa6898499ce8fa0663a1c9b27d492ab5ab29335517ea9a5e438fe8995326d0710e4b9dd2640c85b07132bd3ec5)
(br 99
(k 6 11 0x4f4ca49ceaab23c49a9c9f09fa9cb397aba5f90e9910b4993e2652b598d55590e9125681a1671a0e5fa748d956598ea71b3a1e892ad)
(br 89
(k 8 17 0x26c399c64ea92b7094a8f0d2fd494d9a69923e73aac4793a55a7c9791b45ce74bd13a2a3445cd3136b78995634d7e7489745cd32df0a4bc42ba4bfb29155513d26c8b9ce8d0e64694e525294e9ceb71cea4a7e8a27694a349127eaa551265593e2fd134bc4d9563993e86c8549468ab25ca2a34fa1cc7f20c8d1b49b40d4927d3a22e9b4cb544ad134beea6a95d46896ada8fa6313aa95e7513b4ad472dc9f9089f23486a449997a2e2149f1cd2b26e39a3a97a1e8da568d2ddd24ed2d16e4ba6c5789838a624b8aa2ca4c44d3134a657ec5)
(br 79
(k 7 15 0x552b687174b50715645d96aba5a90a1f2b04dd0c1fd0e74cad378bb4c958abca50da2a6228b174ae7a9fa6e4c53d4fd37a69ce4fc994ae5a32d2d20e5f1304dc5e6e9ca628e9132665a51c7744e563565e4ec0c0d6539ce8a14590cf44c8ea56cc52d49d1e106871cc9b5594540d3b0b)
(k 8 16 0x27298a7b1728a9688a143453142bc911967a598be1441e76a3a522ecb715a4d8b734c9b3ba1c559365798abf3a62f5d0a1cee8a2bcab3a49d2b6624dd4750e5226497274cb2b4a72ae5696dc457956539b465a16718e3558da2ad0b38d1332e573f16e5599650ca29948515457b54c58ba5f490930c545926b7225363688ba6c8924ccb38d5e38c9b1aa49a448953811a8ba2914c51d54234d1347c851d4a28eaba9228b568e321673d15751ced555c8414589a36af8b91b28b1322669a2d6e0db13142cb25665a26a4aee5ea388b38d570d11d23d0d4d9a618cd34bc96a5656a5f0b1569b156ea4688d26c277694286548aad570da97a1aa490aa7b293a23a96a6275aa849a6c5f92b53642ab275576a88b8f69688d24526af32c9097e8691e4ca9d8b03)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part3 : ClosedState 0 238 (0x110040c000000000000000000000000000, 0x10000e7210001000000000000000000000000) :=
  (br 84
(br 98
(k 7 14 0x44cb327695aa2a7c0c85a2e83a064651743e268f22ea7a7e44e572917341c9b8ba2625f459fa329593b1d289d151d81c6d8319e95aa24bca1504cf8d857e5ea999f41265296055189a922be50cbc9f33cbf44e070d2a283a36136a8cbc9f4b571474bf17d17819ae1369927c8fa4e16c7)
(br 82
(k 7 13 0x85a2e4dc0c86a4e94a8c85b8c38e8a38cfe2067151aaccf206878cf899c68da2eb315623eab38ce744c71a1e4ec2d7eb71c655a2e73a161668124d0d46cab67aed43156a8aae59849c7d3d47517819035d4bf2dc498fa94c5dc64ac439564f913275352f1271f859672ce9342d2f4a51f49e36c7)
(br 74
(k 7 17 0x2065185b1fca35b976235555f96657926e3136518a34ad5d38d27649ae698e75dc342648d1eca31fd7e649768f0d35b89b1fd0f649771b1929d11f5f9a6508af26ef651aac3d8de7391f53c7728ce342d1b39d6e1930339d1f43899475171c6872169b35ca34984d90f0335d1f39c9355b1c23e5d9d2c755a5e91)
(br 170
(k 6 12 0x2771b54d3d1d31d5252d47d294e426d9e6b90d27d4939d7646d1742ce32756e28c625292ecf4e963957514439ae6d31c4da16a364871b250f234b75f95499)
(br 42
(k 7 14 0x47d49193571c686a8c910692348167869abf3b27d2d524e75d89dc6d1742c96a92e32756e2ecb346dae4ac85cbc95a52a32a294cf4e963839cfa4dc4c95a1ca1cbc95c34d747c4d9aea36491f146869ae8fb24d315a9c9c651a343490e859c651add7f45)
(br 99
(k 4 8 0xb0a526ba5aa8cf4bf206a69cee9)
(br 186
(k 7 15 0xbf38c5f96e719a4939f4d726ea9a8240d0b97a3e9695338d0b2ad0745d1f95a934516e559c68188723d925f9ae7f0e3598995048f2ad7e649b45991e71a1757102559c64bd4d86a8c43576738ab39d6691)
(br 26
(k 7 17 0x1032b4b323c9e9d2d335c45ec256b244e91abf2c24b54d7191e50551466365589d9a71f10e34cad374b4d0cbc97de4e966425fa1b0a9ea8cf495a2f91a2897abe9bd154d25741868871f652852922fe8a11e55a93654391b6b95f95)
(br 178
(k 6 14 0xfa38d845fa7ae91665fd341467191e8eb3cab599ae1ae50a04a0c348f2ace35d91b38cab5b8a349ca3c3457a9ae323cab5f8d70d26ba04e32ac8f64a14959ae8fa5f39)
(k 8 19 0x38c8991e69aec23d9e559d2b313d6993ab7166d72fe9e91abf15ab0b2439d765f992525034fca34350e25eb3324bf4f4d2177132ad1b42dae1c6ab9b55e33d1d4f52245cd72250b1925ba1c39e768592da091f4b69a94c4c649aea30a36484115d9f2f23a47d2f4a51a21caf3b946bf176475665fba48da3a55d2d94aa33da2a1455d1ba0ae2948794f69a4a527868cf23553147506569ba866b8bf8fa5a5b54394a150d12b4b529428a7ca4a342d5b9123e5fa5a5351d42c8ae94e44b6528ecf68bb523a3fa1e5191d488bf4f51b1a142cbc5450a9ec745f67650cac4fd4f4aee31f20695cb442a9b2925e74ce68ba51766497e4bd3d5249797f4534897e9c509749f4391b6b9125785dd152395))))))))))
(br 89
(br 80
(k 6 13 0x264719569493a8d1366ba0410a6b44d591034d23696a1ea6ba68a1c655a16ca4555432cd3234d610286dd49d8994d4bd2d7488d519d440a2e659c6a511aa4a9a5b8ab27caf699769f9ae95)
(k 8 18 0x8d0c723cd2428a0a3a6946b153d10d3487145d0a4ea94528ea4692aad1464b8e22c8591851a3a8c728c9335caf26d2a12ac538d0d3e81ccc295568951dc7b44cbf28caf528752b4591f4a51e8b750ccb13639b142fdaa529646987362a550a2dc47d0d5fa368d4653a14345d3644ca32fda68cb54da995a45f936574baa626126c6b936854a8491451a2a88ba528fafcc70d273b0c9f4b4cb08fd34e76ac653a0e64f936d5474e928d7532c7513e27ce65193685049ae90abaa3a9556887a528fa8c8ea8e96a528fafca73a51725a2a9564fa554a8113e468ea8c92a44c8ea8297a271b2267328cc723c97a2e8fa82899470d13e63a558a9e8a3214c725499569994351f45c579769522e44d174e4b24ab154a91))
(br 99
(br 98
(k 6 11 0x1368b93e26c9f09230a8aa324e169487921686926a720ce927d962dce98da648593e4a83cb2ca343d0b41c955297691)
(br 82
(k 7 13 0xa4ae2869e4ab21c3eae286a8c85afc2ca1a2a8c255a541c97524e3ba743a0cebf2dcab1cc8b2c89d868a32ac934b52a9925e42d072eb2726d292569497655275461470b22f0322ee35f9756948e9552a5552d2b44daa34d46c5fa9a56cc5293ca042ecad30e5e4391e51a7a22ca31ecab2ed2a91)
(k 8 17 0x6490e38d3e45d1b47d6e5fa061d54d5183cc2c9f24d4e20649936c9558c21264daac9f0d23badca7449d2951ce13e65a057647ce326c771463b9c68da256e27d4e1c4cb1d485a06a35592b38d7e2acb774a7481926a283687b0b6a93a6590b32cd713635d1b4b49230a553d3a55632ce35f90e2756e99176538a33a481558ab38ca72ed2a4ca329ea448fa522fc98a82a1aea97c7e1613251d24ab10f4a58655c7e562632b47ca4c76062ad294bc2aeea6ac0cbb8d84ac0d294c5c623a95a5f034a487a52e712f8596f1f0ab49a28991d596ad)))
(br 129
(k 8 18 0xa51024ea7c8ea5a958368fe872b54b8fa0e8baac25e9f29ca3a2881576ea505314a88713a439369528d56c914626c7f28d56d50a14c48f47d5a4694e6ab3cd309b6494a6a88fd151d468ab6791d45d1f4b4cb4dda64aabc578a3a963c879a6cdc9bacf3b14b3d4c636294a351d572633b9584d996a4a94a32be5e354ab46e1696859d495694b2b32e3a1465148f569570b4dc51d1d56b4e3ec312f8992b2a32f071a8cec9b5b63a4dc9b4ed318ba3e14b2f52c586771d15aaa9464a89328c95528a2ac72f555aa55c7c28a3fabf67529464d956294a353cae161318ba1661ab52d21da6bf1324891f4b51d435371224292b2f4999e4f945276aca3e9792f9ca624c61a2563a9112f26c7942b249da855e154af27c2668aa8a721332f44e1a4792a915288eac2959cc89b548f2569ca6289c35462648f3a50b45d7ec5)
(br 134
(k 8 19 0x97a730f22d1f136679274a493a8caf618a0aa23ca52af2949962897a2e94aa293a627b2628b14667a6d6e4c5274fd174bc9b5f86295e315432f4dd274a5771308f8fac2ab04cb1527157438b89b50cc518a5fa87314a52789a3ecb28aafa6e32e8294aae2aca5a6ebb8b93987831489205465293aa1a4e5bb0c9396eab8fcac94a4e2dccb2ecbf8ba1ee307965a264a891275864286492a9b32ce325e9ba9ac35794e32ca730caf284cf5d86193a4aa856e18665d2ce92dd571b17e57aae5b91f45d2b10a6192aa9a96559473149d295085855f17252a12fd8ad3)
(br 139
(k 8 20 0x132c91268d936719a66789365ab438d6e65a74c517e62a944ca924499669926af03bd150f4e8febb16e1c64da76a4adcaf0b2a48febb32d0aaa8ea529315258aa117eab1c6439452759638c9d354a55b8cb1fd562ac6ab4d5e10aaa94aa15d847a84a52658a9f18a4c9964793a2baacb149d5d9855295656a446a97e558bf5790734d7613ab71c69f28450aec9592e4eaad9246d8a354a515e509cebb48a5424596254cb1ce6591ead1969d10aaa92aa15d83c90e4aaed4a7488f1fd65176458e665ab455dc665a957e14a4ad2c3f8e6bf3a556811426591a354c92555e5f88da7265abd8a6d)
(k 8 21 0xe32dcc54bc9ba9a9e85098abb2de5f1315a24ecb5d96e62c2c07d16d928d1fd36214794f9465395621c9f3a55a13ec94e89f2ad4a27c6595643a949d13a3dafd122b4ab1569f4c8ab214c5294428f2314a55165255a7d422649f18a5093e4cd74ab2b522284a72fc99116ab368262cb3553ead08b28586a529c489294faecab156bf408a48d5324a54f4e34de76bb17652a269bb14525316aa6e71afc6a9c6b70da3153138ceec3137649a662cb45f9869d26e4093aa102167751d465290e5bb5586458c34e8b769c7c2ed428fa3b1b13630d1f41d46368c347c9b48aad2b2b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
private theorem part4 : ClosedState 0 238 (0x10040c000000000000000000000000000, 0x10010e7210001040000000000000000000000) :=
  (br 156
(br 84
(k 8 21 0x1a667a3ce32747393a94946bf4acab22e18aa9acaa196e6798e4b95717506569484e97f0350d338f90347cb12de3619f1723cc54b52946d1f9da95890cf294c54fc6998a99a873b8d89db4d2f2cd3721e3e19e19e52ced8b1b47d3381869a74b733cab46e2e2069eb3cc51a66291e40d4755cd35fc5d291665fc7e8aaf1ce5f9629e8e741c6395639e1a9bcac94ced7613a94aca55c5c5fa531f698cf2dd2b31d1f2c49da3e95a5ad38d9174b4b728cab264cf41c5ba2e48b1c2962e55afcaf71c9c5ba964392925e764cd575965e63857692bb27c2a64c91a4fccd0f4d53a9ba8a94aca55b4c9aa8a5591e62cee2e27655b4c878f894cecc78388b956bb26458a5eb7083c5d3f2ad7659d2f5ba9f3b47d2d31d1931636d7)
(br 150
(k 7 16 0x1272dd194d41af655553b36a6b8134c449ae2bcd7c09624c881a64b152e6a46eaa9d11b4dc8f58a524cb1447d624ecc48da1ea1a9a9daa6536569f9438198a4fccb4ae3e94849cd7baa62b4be53a47d31315514f54ba4ac2a5)
(br 54
(k 8 22 0xaf2ecbf08fa1b599a8fa9d4c48f95e9d8bb3193645ca2a5e4aa1aaaa0647e6a82b0c8ba1a8da3e4fb5c21d76164755594ec70d2b30ca51956cb4653a9ea4429d2234863aad034ec4392a8290551b0c939366b8d28cafc65986af4ea241c5264f91ae90d740d564395e459665f8bf43cd72cdaa992768d84ee2e88a3e28b1727e4e552ad6510347e8a65093a762f056584ad94245f345554b323688a3f034158612b49ce38ba1e9d47d7e1dcd722e9b1fc8bafcb340d1f6a8e312738d866a9af0f17651596a1a06959c693c5c739568ba8a6ac7e6a29ecb354952fe32b109f08f5da3e6588f9cf0d27d864450d23e06af13e81a9c9aa568c98e81a1aa30e64798e8cacd220b3465169993e7345c652571b3548fa2e88c0c2575d81a6a7958a52c5)
(br 60
(br 154
(k 6 12 0x54d293a4a49ce9dab683a3e2c59671c9c8fa0e71a06af0839cf5338cd593a0697a522b695a76d522c5693ac74a4b18fa32c3)
(br 134
(k 6 9 0x46d1f39c9f4a4659765f8996a92b10665a3f1b528af294a728c9962c9c699962a653b2e36d7176a69468199e564a3264b762a0b31)
(k 8 19 0x1274c53b16e5f93a579ae16ea5276622bd5923d29354bf2dc939ae98ab2b108d58a649d2b6ba13ad30ada995e4e98acb11656b8e93171378ba1e618c38da3e30c9932caea62b1b2aea3a93728694a2ee3155595756196f1b5285d9a71746c23c9325d871f6a88d8c38fb548f94a3add53af904ecee3630e3e2ec57a2249c6ce38b88f89d53622c309b6a93a71ced3195a542bcb712965c9e2e839ae618aaa0abb33cad222aa91ea1926c387a7c294ad71a3e2570f41d1913a51d2f4a55a4bd4b4a54b1f6191f14ac32b636525962aa4ac5cc346d1f4166232ca72651b6b98ac72364acc508f569631b18a69c7d868b88b9624454b655551f0b155cc78bb166243d17314619aaa198a71c6e7703)))
(br 48
(k 8 17 0x51440c8b5148da48c335df286a945694a4528a5799430d3b35df2d54142af02950d246ba4b6a0aa28654648d34d05a486ba95f24c5455361a9915e83a5681cd45298a74a0a11682946a52648191a415035293651932c52ce1a0aa468ea2ed2f235aa9d4f56507149d7659986a57c95a15e435175da7463ab4c51ae55ace6a1a4c52745698e6b98a6f1742758657b551715e599d41af1b23c8b2bd8671946598511945b2bd76a510338d5e6394a870d38f9362d93545d1926d5e81aad2a91)
(br 76
(k 7 14 0x18ecb28c5393e51b4c2c51f29c8b659666aa36d711740da6559c60e71740c9f0926365846afd05599465babc938e23f96ea504593eb16298e5995a2ccc5294b2294b17c86599e629aa63c5d1f18f194ad279a8a2a950538c9d2acb32bc5d86a4495)
(br 68
(k 7 15 0x11b47d2a529ce43c5695f1b2871f7c93e26c8f41d1f29606c31f24f8ca8c95a528eacb14a2672750d034a9368cb1c2bd4b0d1366991f4651b6b887105554bc9f22ca51168195e4fa8c47caf40eeaaaa55056188d26cd30a531be47741455a2c55a557e081a8c836197ed517e73a3e5591651986a51944f911525031a5869523e3bb5d8e22f4517522d3b51692a546d05465969d)
(br 88
(k 8 17 0x29b453545da568d93351449659c61a53626ca545c5c35e2e2963e8dacc4ace38ba0e87a7c15e6921ebaa494a6ac0c2bd2746cab38e2e5998695a06952561dd431665594565b5c9b38d2b8b91727d2b9388b1dccb28cb340e3f350b213649a067395f1730c6998695c3d1b1c68aba92a43caf47e6af922e1c69ea0f17aa845d9661c9d4a329aa45d8a828568ca6a8d332c8b23d8b170c3a291723d8a6ac0c8ba1e9f28a8faea62a22b3416ba2768895e83aed1f30d03186478c327d174be0659b152a4dcc308d6598643c6d1f22e87a4f450cba299440caf275865d5a695186a57c82cd872b23cd50aba29ab1f41432cc59d9aaa5a06a1a57171968bc9e6a9113b9aa4ebe8d54d75213e718fe959864594735b68c34ec9518a61cd52319)
(k 8 19 0x2345b976a51264f9455b8bb5291a690c7558fe538938d24dc453b5d91747d5e21c57a34ab27c9339c444751a4af4a8478ea45a1c9b28c957c93e81b0c8c89321d7612a4d8cb111d49339d035594ec7126618ea18f1746e0a30cab4aacc21a69a28693291747d199ab2d3a3a50518e22e6974a0a51d748f8bb8ba32639673509ba871739d1f40d5e53905599470d10357966518c345d753a8f63791140caf4f8af29d0e956286192665be49ea4e8b90e555d447df28b91663b5422e3e8ba3263967354144d51957a0626a82b0cc73787f1bc5d6aa2e33caf31d1738d0343956955691713e71a06873a50518aafa2e71a4e2ecab31c1cb150e2cce38283ab0cbb749470d029d0e8d659aa6391f6189d9544e9947551be461976ba903a18d730ccf938fe1fd8e3a4869a4411d4819665962a554a91)))))))))
(br 150
(br 84
(br 82
(k 7 14 0x51a52718a326e0616ea39c7655991d257274a54d2671f55afc6baec9f46c29a95c3c43c6d1fa288fa1c4dd7d292ae4e0c624d0e9495659a163ac721689a369391b26d0e4fd2b49e7644e52c51465d9563153b44cab4d91e14687c4d1d2ad66cf09daa74f818b3878b38fa4e949ae33cb727529898ab22cb72cc832bcd78d8d731e1699)
(br 87
(k 6 10 0x38d2f2ccd327638c7499e94933459ac4c7199e8ec0c206d32c4bf559671f0c9a2a665981b68acf324e91e4b1316071b)
(br 107
(k 6 14 0xb74ed1f27c4994694c4c9b1134ea5224d1e8ca3a93a0ebb0932e93e4493b0b2cc24cbb85966c720e4f91d2c4951f54385aac2ad8f1b)
(k 8 16 0x19e9a92b0f42c7ca071b21e94a3695b144acc738e1e276e38393b2ac9909d5f9764f98e8785a3e50d67514d355426ce95058e58d74a1aab5314154e8b2b8d91b62c9c2cd9e5f99242895d15376293294a364a9c64e8a29545b97e854a45f96e2fe8a3f9473511e8da544fd2b28e8a94a36c54393546c4f9324db2428d6ecf08728d1b9da5ea9851a048f46d9ebb1195849967acc2068a27d1ea99468db1432499314b39aaaf293ec4c519269ba528d9a646d9e4a442d1e94a1d1b5d90b5b88323d292257e10ea310ebb24d8e33cb1204995981ad8e5b9d2698c2589763252b31d0e9512a5191e699d243a14b320674afd56154e9264852cc4287d4c96274b14a2a065998a95a671b10b4ce6a7ca9281a3c19ea32fd2fa889bc6c8397f037cb1c4a8955f96274aad371d))))
(br 82
(k 8 16 0x17e43be52944c6918e89a568185d682949c58121df2a4a24b10c76595e899165b966990811c96e0e4b2e0571275f235c989870b4ec30ecb2720650a2769888c7bc98a42e92948c72066b93a63a9f694a4a7a63494ae9a30b5128698a368ea3f7105accd55755e4514a4e231439e644c57e5099e628c7bca0485997494ed292bc6397e94996f94c9e4544a31367916e5f95651a245594e2c96e996395e898bb2dcaf4f8ab10238912bf33ca12be06102995985195643b1d2b2168fa7a57b2df285)
(br 88
(k 8 19 0x74ae21c569b0a9b4544438d3b7ca2223e81a164c9cc871769aaac99ad288966e3256599af1b8e9112644ca3781348e9444993e90b49d654ae62124748fe24a2238e0424ad2aacc5194ea5426535205193e48cd95698e87ca82a4a6ae90e3610924ba668a3a51962565444993ea625a4f92d2a4d147ccd5194e99461a2657a4e58549604c0966a4ac3454c6be2047158535466e21d2194387ce05199da22585891c46914da2aaae9445194e8f92ccc0cd4a0a92b0d14a288f22e6aaa93e598e9445969d249542be8a51531af9811315156544607699d90eb8a928cb147ca06216a1be6aa4e8e315571a6ea9954459a84eea657a369bc0d8a79)
(br 80
(k 7 15 0x32471444b34a4f93a449d111c50b4aa6a6922422936748d23a49909969a16694a8ea6d1765b93234834b0cd7264af4a8ea79206598ccd95f2a4a528527a3e54949eaa4acf9b2cc43a48a4bd134a4e91d245368bb23eaf13eb7226b342d143ca6e98885a2a52c5)
(br 98
(k 7 12 0x124525034f90e8507346d2923d0ac918459a364398e40cb3429c423d372bcb746d2a63a527905dcad134d5034d8226875da153e13685599863ea043c83c9029b35c8753885a8ac75b93e30851c4d6699)
(br 76
(k 5 11 0x51a55131d416e9b1f4734a9313a9e426d565ba14612bc42ccb2cd1b6b8b3899032ccf92dd5e9d)
(k 8 18 0x5395e5342ed25714a4f2551d444d6e8187d5595e8508735d4e518b746ca735c5194e5bba45193e712268f91e8dd34f216e98a265fa6cd72625b9ae9f28d0342850cbb8e91ec324cd70927d4c4ba9d26b90e4da1556950f244859da561575493488ca1688b0c8cabed744ca4c9f025a423689d37022ce4fa26a7b26a25453fbc8f94fd132ced2952eb711a687a4e35e1694d272a3a5292cc34d1b6ba4e4fa068989540d865796669c28c93a47913b24912308f2389d2a496781aa94d1810fa35d2731f03751a98115f89248248c381b0857924d2c91c46569e9da4e252599a79589a066a3e44ad4389ae28d8bcae28d9f255a6a4e22657a3635ba96928d275d50ac90f94289243a24449c487a368fa26e9a291b47c9f42d1314774d5474d16629d)))))))
(br 84
(br 174
(br 72
(k 7 13 0x1172aca68519d2810e4694288ba568caad2a234ab4ec9382aece724e95945556829aa324dd3549c71829410e50f136599a52acf08fa3c26a066a46c812c68235d2b44d2728e3221d2b28d272561ac513338e4ec7)
(k 8 18 0xcf4cca7913295049ea5244a9f1b1414292b42d4150d0e57ccf51d29506922aea4a8745b29458d8e32ac71a1d4346e764ac8f42d337384ed14ab1ec873149550a3e2ed0d10d85a6c42a771b2528d93656b4d1f34c9c679294344cd1467a771b6293a5f93547d0d25286c9ca291e4ea1b3f46d0f130b6a8b499989dcce7a0b32ec8fb0ccd4b4fcc75166a50535284bb28d3b2ae4e2773349e26276b745c8742cab8f91342cab8c93b47d139486931c5543463d05194a636d71298ba9e8c85d9324f98aa09ce5bccd3f89a1a4fc2252727d3b1725293c348f698d322e3e4cd662544d91ed3559c616c6d1051564cba59e5b8cf5d9626b89b2b5934516e589933329a8ca829510e58b1636af))
(br 168
(br 142
(k 7 16 0x819af3d29eb99aea1cec9d8bf54e07332762bec72cd3b33cd307f43afc5fa9467a76c581cac52557256e74ee17270ab23d92a29761757e6298f0704d97e4394ac754e065d95e6bcbc9f94540aa65b93350e1b13256b9af6a2a26b4a5e31cc934cc581926999334f5034bd5e0b72ce7ea9c4cf92ad4b4f6771b)
(k 8 19 0x21a9aadd0b26aabcece7069abe57d8e64aa70bab93d3253533d47a48d7244c5509354153f9d95e17e649230b4cd434ddce21662992a0d14e32a686a84af39d5789c9c5fc0c6392735d3b87a0657833e0662d053d18a5fab66ba165dcd6272f074c0cf986a0e2fd431f616a485090f4cdcf354f48398b41938b2c9ca53167617e62d14e354c315027193b351ceafaa685a830d4f6272b05954d9bb3d2f3267e638a294a276aaa9ecf35cc548a673f31d532cb2b18f03a094544cd71f274c9e1a2bd2f40d3b9ec6c1cf65315059391b49d5e49d1b4cc3e95ea092262cfe26315af19))
(br 186
(br 140
(k 3 6 0x27ea5d353d47561)
(br 142
(k 7 15 0x26f3f584c746d032168da2681cf44cd1b40cba24d1b21dd3552268da06a518e8d90227d7350c89434c957f022bd074dd0b39d2b55c3ec0ec221cb733ce93268250537bc8d340cb32fc8d97e51b24cf20624cb721d0350636c717e43a3c4d9222fd3240d92ab0872ad8e5f99281429615e54b9a8bb15647b3c53c9f2250e51b1c81afd4b45)
(k 8 18 0x699673319f03087264e925f05a293740d43a0a7b1b0b721cb1314bf4be8b1f02fe66aba06a199e95c5c819d258c6c2fc932ccb12be068d91667a56a1c7cc5a2a948b99ea3aa6af8e79795328d434cc9fa2ed3828c52cb45a48529224dc2c4fda652ac6a1aa71b38c73cad49a09175250757c71a1683a6e285678dda67a42d174cca4a6e50b4d1f2bc8bb8e6b2716d9fa064bd3752c62a173386aaa4fd7140d1b9e8578cf28caf46f22c90e34dc9367adcaf9369e96e8da6eb3117c8857c9d2b24d2f4dd9ebb2d2a0917c89332048f2b616d315e4ad0e52a3e5bafc54d4157e4e99a5e8db1464a7a8d89f4f5a74317e8bae64aeae31553294bf81a3e59a2c4c9eaaa52a8a14155e8b278593f838d318f0b8f93d216a9a5ea0d162615ec09934528b3d25ea9d0636d7)))
(br 162
(br 87
(k 8 17 0x99c5c99c9d1f2869da8ea59625f961534992b62ed31ce9797b27c9b4f48f2262e2661a15b172bf0d93897a2e6795a4991ebb22d3b9fc4c4153d35c935b9924153d286bb24c8b2ad9e62889b3d6635d552265e25e6498556cab52e82bcb034d25e55a97610a5a0ba4998685b8d25d9924ccf50521cb126e44a532f8b8cf4bcc92c4b77cc6c4192653936559625991f2ad7e534853a58a27b1b2ad9f0312f3e6364bd4b55d478688db3cab93a0ea4a0619f1b599625d97ee3)
(br 107
(k 6 13 0x1434bc34e92a68a1cd4894bd3d9d943170e92fda71f41c8eaae8f96b55e4e97c2c2866a27e7e2661a47ca18ba531327aa6a82a99d28990e9789ec5d414a53f9d8e98f929315431b)
(br 82
(k 7 12 0x9f9178dacc4ee36bb40c59a3e23d1f4392949d1b47e0a1673f40d46c72c44351f43c8bc0ec64ac4c9d32747d294e882a0c8f2248725c8110a8d4a67ebf11d4ece9506c62268baed3b9f8e958516948e92c636c5)
(k 8 17 0xa3236e31414a50a4ae7650a92d310324ca30b723c9f719167d649624ec870a15853b3eb3c932b5762844d4994151b3ea52b72c4ad6992946c95a1d8a55d3b4d4e740d1f5f8cf315671318a81897cad073e92f44cc920fb12268190369a3687428d344d1b16e6795663a367d7489dc6d0325681a1ec21a73f46c851922cca341d8a7d4c91331d2f2c49fac28da0644c8f69a1cd224c8b46d5b1d13e498e323c2ac34ab10a56c6c56a7592162949ecab599271429dc6d9e40ca34cc8d94699c9d8e58c42a2c9d34d7e23c226d34bd0286a654d58481a1ee931c438baa693b40e26589d31b62a6c475354159e4fc8b0aa82c6c4ed358992674a7a82b4d765887ca06c0a831b1548f8aa73aaf276388990e51a147114629f7928d2b89a645853251a9ab4a82b114f9f98e95ac29aba58a91))))
(br 142
(k 7 16 0x21699a4e638c78193f4350331e3610324a167ab092f58503a491f44d5394e14c59666b9d224e97a14e9a4d945589b237892e90d31dd2224c753d0db0d549f98e86ac28da92aa91b94b1499a4e8d90346d3b5248dcf52942ac2a504f936488c727d0f855950aad)
(k 8 21 0x5867f414653d4a51740c5355797a6ea0a668ba329ea064f5414a6769b20a89a2ebea1a6292ab2a9209b4dd2942a0a6906942db67a526ab2711b429c68ca0a8b8859ea1ab0881cf561437026051930305a6a52caaaa2ad3349d0720e89ca5194f499c0d493244795647cb394a2e24e8586a9305556da4dd294354940d8aaf10a8688da7a85606cacaaaab6919237415558a94b5c44d4ba694d2148998ea4c15278689dc14c5949f449cc70f98da3e85a4e63d950d536828c8b2a14c79e90d31e0aaa91b435652334d5558a912c281a0a35c4cdae63a1463a769a13a3166681c4c6398b1b105429c727a09131af1b31c31d1b42c9e7a2bd1f4ee52a5))))))
(br 162
(br 72
(br 124
(k 6 13 0x156b315e4c5175db5424ce745d769895e599d2551866512f6595e5994632c7f2bdd23a4d561a94659d261c7446c155698dc750f74a9a46932b1)
(k 8 19 0x29462a145d2c43ea1a638ba4ea0a52d353d0a5619625d98ed515a5293a629aaa68c7828c514a6a99e6398b1d4f70a27a63ab4b32154d416ba35561534ad0e2a68ba828c7569ab351356a8c5a6a0b5dac8829247114d45d5e4094e4690a438e2c5284a5869a48ea5e5585093aa69569f9592b474e743d6629a4dd5162cc60647ca340d5d2b49d63825e69a16c59395682a7c5895e53957032ccc71035658659a0a6798ead544a19a822d512858649d96a534c9d31e1ae91568ba2626acb4f55a6a8cb579034f49f5890a5984f91627c875390f44d673514e5996443a5659a058a3148ea054a6655d4d4d382857994b315e59a949b0825994e51b161a990ca509aa6790a5694a82a2e638a11761a89))
(br 54
(k 8 15 0xb32fc8d1565d88da3e81a348957b2426d76539566b99226cd33248d57a844f8e28193b3a529124d7409035859250b141642c955923e5694085d97e5395645d5ec91ae59936b1225aa22e8da56c91368120a8dc4c286af29d92589a46aa26c2508f9224e21765fc34b14ad0311341c715d94e6b95e9f31cb3748b1184c931c2c5968d966d740c4d52b4c48d2fd6259993130cb46d3b38cf99388ba068d924f969abd329d)
(br 48
(k 8 22 0x9e2c946949f217e679f2458723f96e772acb317e5ba6d323e8e21154941459434f944a94e90f95b87d21d565d95ec91163b8595d83bbe56e44ce959a8423d92509d222c22a254a2cd5ead10e5096e6a90d234d5448c749c35e2e5352f8fcd505176509566b95e46a4f0d64820c5c30cad448e2c72cc8110250cd5059484acb347c699a9424490a52dd463a5305a48a51a47321cb72b452accaf4c8990e793a5e8195e8da2e52dd5f210e49a626baecab40cad44caf2cc82addd29d21a47902c5)
(br 42
(k 8 22 0xb20af3e90a511865f9f242dd246ec23a4f93e90a494e8e2c902bc9f1dca7c08a754c7724b253a69059248d24d834926c244c9b42a34248ba18e61ba5353491a38ab4274d228a946056e81996579d240d7e2dd032bd920e328d493badca5234873e49f236c740ccb20686a9265b0caf4e885568ac996949f274a7492890894a4f94153a2e8b3112bf30cc91886b99231628598d261a74c524a042c8189948b13546f022c9f48d205922b561126922cdd24c5f2b110d33cb7528fa9a986628146268da74ad234716487ca751313ac93150351)
(br 36
(k 8 15 0x44d0b0af2ac57a7d92448bf2bcc54cc5c5f946438fb2b0b298abb03132b30b34ad035093244d2413ead34c99439ae8108750c34f916e8196645cb72254f434659766a9a689a7c73912f911a5fa1b03438ab2eccb17665c348b8f68da1e86acc42be42ad0d29d965b9669f6b8b71a6419126ac5c1ecbb20ce7898d3224b18ba0e71a7c4697e449a70316246be4b35786520c590d27d234a11c4810ca468e27cac489415869d)
(br 168
(k 7 16 0x1274c462869032fd0aa531413e93a5e8574a84ad525352348696681a2657a3631d1d3149394d43e568da3b0d42a64429131668da1e82a26854ca0442e4e468a12048d89a3621d3127a988fa8ea3687cacd731d4923a3ea63032bd0ac90712054a648c9434992053af9)
(br 192
(k 7 17 0x10322c7f46cfa411448d15a4d51b41592869a434aeaf94a4959f24a505434b331cd2e91032be6a11663804ca288af31ca53491a991d2414d22891aa118e7c8655d4e949e1a8909f0c4c3226ba81859a26999aa1a711a6a695a4698a2945998e869a4c5166a17489f31c529430d4485095a5590e579468b08a6b90e57a7cc7649311a489325f20053285)
(br 180
(k 8 17 0x349f34d355750b2a49f210322d5e5928d1a62a142acbb44cb328cbf529a6276c90bf528fa439866a9a426d3b42ca4f94e8b362a044289b30c1c88d49c9b34cd2235928540ab419e5697ea532481b1444e1a7ca7644ce75256647d4363a7502e915a74959236f90595993e4590228d074f5f329087234818b9f281b248190b2ad3e59ba4c542a8434cb73a63e57942a495a6aa761164fc5c579a70313a56b1c348e92fd4a50c350a8922e1aa693a566469f2b1)
(k 8 19 0x264513a44c8ee651d2589644096e8907ccd541165314a48919772710e2829d2a11022ca521f2a1224991f2811c85298ee9204892b4e220471324a128ce962a1431c694e986288c72fc2ccbf49cc7749f234a74c3409aa4147497f9914a5b93e898cb40d1347cb7cc8f94bcbf49d0326d5e61a74333294eb551233257a251a36274acc7c93e74adc34cb742abcd8b0d423a4a130d991c442a255a08a61a04591d2829a48d6648da1e899ae40cf946d5e85648949d2cca769b1f4d72bcb728c1a45128d5e8d902c92858a0cac91f4b358432a922c8fa93a56e912f4ad49749aa69564f92356231)))))))))
(br 168
(br 72
(k 8 17 0x9544d754c50d05a9d1551d27a2ae3abaa9a86a950510d4a9965791a30d3b3526e8e98e86b14959764d4812ed3a5393129a6ad650d529034d4cb46d0d509354355e564816291d26a89a0a528af4ad655a23a98a9a9eb1d032630db49e49e95d4f6064f95d4f6569398e44d2731d1b98899a562bd5f93c455931e1a49cc74366ae918a29459b153d2c90b44c5298aaec4505408539665595a812be3a315132ccaf9a8ab3151321e6baccaf86a6446d3121e6ba1503262af4a91b23639e628eaecaf10d93a1e81a3698a3ac311e53b1c8dacd4a54c30ccf9d90a57a6273c9c81a4f1d12f52e625d63b1b26a49a370f5690b12b4bcb3b6a6ea692b1143439e4e97cd48da1a9aa4eabcc53af91864aa0a468851549590a39c8546d8e5995e954155a27d1d2368ecaca331d8b19)
(k 8 16 0x1333e4c35652b10d3898e4a8d5508a54ed2b40861957272bd374ed2f7c8a52bc3fb2cd31555293e41b1d331102664f7528450b56da4a9634ed03aa97586a0b491274ad4a175aea5f59355054354240d04356da8db24284cb6050d4ec99959494ec63a1acb39c4a9968695aa19395e21e9991a56d6458666c9266273513f4d616155575352b532649d2cb2864eab955133358989535555436373113f4acb3264e72bd49b6881264f9526ea1043c8e24c967596070a35cb331d4930e0b19))
(br 152
(k 6 13 0x57a4f1742d114ec9dc4c89cfc69c0c64a9b1b1a62d7274fe164fa264cd3f8b9138db543a62e85a3e93a9e9f8e953d138da075511752d1381a5245d5738e4f35)
(br 72
(k 7 15 0x12b12a82c44d503add505356b20d28194286b0caf1950532d1224e69a068db5537195f3415541a4e24dccba68bb6a8cb2cd5a6384fb0ccb31cf2b088fb2cc73553231ce747cb37ccd4618c324ea78eec74aa0a32cc730e6b19)
(br 129
(k 5 10 0x2c69bc7e6a86a228db0c61a2e8dabcac93286a2274a8313)
(k 8 19 0x949438ca6a2869dd246aaeaaaa0b414a49d9ce8f94335438d321665a86869a69b34c9c4ad353e53b1595b50da0959a6aaa4666a9dcce3e4aca15553b4349a99686c9e16354284a327ccb93cd427d4393a532b12a8292651b1e0ec326a5546a9329da6f354364e4cd3550e2e47e5211f9acce32d7093be5432560e88a3e869664d4162cb9993351d3569a87274ee2eaf0a7ca4869aa94d355599a6ea1aa6a0a7626494ac28c84b9469d9025fb2cb32dd33339ac4c32d693696e5198ea18e3578cb2529a98f174ed2741dae175acadb415549bc6465a169d9469bcd6273f1a64a50e0e79592615b592cd375e63eb0cd55552519297292567cc458610f1f265614a5554454929274a532b45cb39d91f4349dca5196b895ca43c93e4ccd51989c3c9ba568992b88a329d889b550594aaa2aabadb6831b)))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x400c000000000000000000000000000, 0xe3210000000000000000000000000000) := (br 115 part1L part1R)
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x110040c001000000000000000000000000, 0xe7210002000000000000000000000000) := part2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, false), (132, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x110040c000000000000000000000000000, 0x10000e7210001000000000000000000000000) := part3
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, false), (132, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10040c000000000000000000000000000, 0x10010e7210001040000000000000000000000) := part4
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, false), (132, false), (90, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3.result

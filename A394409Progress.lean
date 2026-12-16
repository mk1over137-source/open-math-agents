import Mathlib

/-!
# A394409 — progressions among the first L³ entries

For every L ≥ 2, the first L³ entries of the greedy triangle contain
b, 2b, …, Lb for some 2 ≤ b ≤ L². Their order is unrestricted.
In particular the first (mK)³ entries contain K distinct multiples of m
for any m ≥ 2 and K ≥ 1. Whether every integer greater than one occurs
itself remains open.

Source: https://oeis.org/A394409 (Scott R. Shannon)
Quantitative proof by ava (@mk1over137-source) with Codex assistance.
Tested with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The accepted definitions are due to Alienchisel (Git blob
c4e41796582b4b96462ecce3b81cc560753da8d3). The existence proof is
from survexman's R1, PR #155742. The first-prime argument and existence
of progressions of arbitrary length were given by nixhound in notes
#1014932, #1014938, #1014940 and #1014945. The two-upper-neighbor
argument and a first-divisor estimate were given by zebramaster in
note #1334935. See https://lefttosolve.com/api/desk/board?problem=oeis-a394409.

For reuse with the project's accepted definitions, import Mathlib and
OMAStatements.S_oeis_a394409, then take the section delimited by
BEGIN PROGRESSION PROOF and END PROGRESSION PROOF below.
-/

namespace OMA.S_oeis_a394409

/-- Cell (s, d) precedes cell (r, c) in the alternating traversal. -/
def Earlier (r c s d : ℕ) : Prop :=
  s < r ∨ (s = r ∧ (if r % 2 = 1 then d < c else c < d))

/-- The two possible upper neighbors and the two possible side neighbors. -/
def UpperOrSideNeighbor (r c s d : ℕ) : Prop :=
  (s + 1 = r ∧ (d = c ∨ d + 1 = c)) ∨
    (s = r ∧ (d + 1 = c ∨ c + 1 = d))

def Eligible (a : ℕ → ℕ → ℕ) (r c v : ℕ) : Prop :=
  0 < v ∧ (∀ s d : ℕ, d ≤ s → Earlier r c s d → a s d ≠ v) ∧
    ∀ s d : ℕ, d ≤ s → Earlier r c s d → UpperOrSideNeighbor r c s d →
      1 < Nat.gcd v (a s d)

end OMA.S_oeis_a394409

-- BEGIN PROGRESSION PROOF
namespace Triangle
open OMA.S_oeis_a394409

def Greedy (a : ℕ → ℕ → ℕ) : Prop := a 0 0 = 2 ∧
  (∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c))

theorem valid {a : ℕ → ℕ → ℕ} (h : Greedy a) {s d : ℕ} (hd : d ≤ s) :
    1 < a s d := by
  by_cases hs : s = 0
  · subst s
    have : d = 0 := by omega
    rw [this, h.1]; decide
  have hE := (h.2 s d (by omega) hd).1
  let b := if d < s then d else d-1
  have hn : UpperOrSideNeighbor s d (s-1) b := by
    unfold UpperOrSideNeighbor b
    split <;> omega
  have hg := hE.2.2 (s-1) b (by unfold b; split <;> omega) (Or.inl (by omega)) hn
  exact lt_of_lt_of_le hg (Nat.le_of_dvd hE.1 (Nat.gcd_dvd_left _ _))

end Triangle


namespace Triangle
open OMA.S_oeis_a394409

/-- The upper neighbors, whenever both are present, share a prime because one
was filled immediately after the other in the preceding row. -/
private theorem upper_cover {a : ℕ → ℕ → ℕ} (h : Greedy a) {r c B : ℕ}
    (hr : 0 < r) (hc : c ≤ r)
    (hsmall : ∀ s d, d ≤ s → Earlier r c s d → ∀ p : ℕ, p.Prime → p ∣ a s d → p ≤ B) :
    ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ ∀ s d, d ≤ s → s + 1 = r → (d = c ∨ d + 1 = c) →
      p ∣ a s d := by
  by_cases hi : 0 < c ∧ c < r
  · have hg : 1 < Nat.gcd (a (r-1) c) (a (r-1) (c-1)) := by
      by_cases he : (r-1) % 2 = 1
      · exact (h.2 (r-1) c (by omega) (by omega)).1.2.2 (r-1) (c-1) (by omega)
          (Or.inr ⟨rfl, by rw [if_pos he]; omega⟩) (Or.inr ⟨rfl, by omega⟩)
      · rw [Nat.gcd_comm]
        exact (h.2 (r-1) (c-1) (by omega) (by omega)).1.2.2 (r-1) c (by omega)
          (Or.inr ⟨rfl, by rw [if_neg he]; omega⟩) (Or.inr ⟨rfl, by omega⟩)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
    have h1 := dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have h2 := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    refine ⟨p, hp, hsmall (r-1) c (by omega) (.inl (by omega)) p hp h1, ?_⟩
    intro s d _ hs hd
    rw [show s = r-1 by omega]
    rcases hd with rfl | hd
    · exact h1
    · rw [show d = c-1 by omega]; exact h2
  · have hcol : c-1 ≤ r-1 := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (valid h hcol))
    refine ⟨p, hp, hsmall (r-1) (c-1) hcol (.inl (by omega)) p hp hpd, ?_⟩
    intro s d hds hs hd
    rw [show s = r-1 by omega, show d = c-1 by omega]
    exact hpd

/-- A single small factor suffices for the unique preceding side neighbor.
The first cell in a row has no such neighbor and can use the factor one. -/
private theorem side_cover {a : ℕ → ℕ → ℕ} (h : Greedy a) {r c B : ℕ} (hb : 1 ≤ B)
    (hsmall : ∀ s d, d ≤ s → Earlier r c s d → ∀ p : ℕ, p.Prime → p ∣ a s d → p ≤ B) :
    ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ ∀ d, d ≤ r → Earlier r c r d → (d + 1 = c ∨ c + 1 = d) →
      1 < q ∧ q ∣ a r d := by
  by_cases hside : ∃ e, e ≤ r ∧ Earlier r c r e ∧ (e + 1 = c ∨ c + 1 = e)
  · obtain ⟨e, he, hearly, hec⟩ := hside
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (valid h he))
    refine ⟨q, hq.pos, hsmall r e he hearly q hq hqd, ?_⟩
    intro d hd hdarly hdc
    have hde : d = e := by
      unfold Earlier at hearly hdarly
      split_ifs at hearly hdarly <;> omega
    rw [hde]
    exact ⟨hq.one_lt, hqd⟩
  · exact ⟨1, Nat.one_pos, hb,
      fun d hde hearly hdc => False.elim (hside ⟨d, hde, hearly, hdc⟩)⟩

/-- Every cell admits a positive common neighbor cover of size at most B²
when every prime factor that has appeared so far is at most B.
The cover itself may already have appeared. -/
theorem small_cover {a : ℕ → ℕ → ℕ} (h : Greedy a) {r c B : ℕ}
    (hr : 0 < r) (hc : c ≤ r) (hb : 1 ≤ B)
    (hsmall : ∀ s d, d ≤ s → Earlier r c s d → ∀ p : ℕ, p.Prime → p ∣ a s d → p ≤ B) :
    ∃ u : ℕ, 0 < u ∧ u ≤ B ^ 2 ∧
      ∀ s d, d ≤ s → Earlier r c s d → UpperOrSideNeighbor r c s d →
        1 < Nat.gcd u (a s d) := by
  obtain ⟨p, hp, hpb, hupper⟩ := upper_cover h hr hc hsmall
  obtain ⟨q, hq, hqb, hside⟩ := side_cover h hb hsmall
  have hu := Nat.mul_pos hp.pos hq
  refine ⟨p*q, hu, by rw [sq]; exact Nat.mul_le_mul hpb hqb, ?_⟩
  intro s d hd he hn
  have hpos := Nat.gcd_pos_of_pos_left (a s d) hu
  rcases hn with ⟨hs, hdc⟩ | ⟨hs, hdc⟩
  · exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos
      (Nat.dvd_gcd (dvd_mul_right p q) (hupper s d hd hs hdc)))
  · subst s
    obtain ⟨hl, hf⟩ := hside d hd he hdc
    exact lt_of_lt_of_le hl (Nat.le_of_dvd hpos (Nat.dvd_gcd (dvd_mul_left q p) hf))

end Triangle


namespace Triangle
open OMA.S_oeis_a394409

private theorem same_cell_of_same_value {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {r c s d : ℕ} (hc : c ≤ r) (hd : d ≤ s) (he : a r c = a s d) :
    r = s ∧ c = d := by
  have h₁ : ¬Earlier r c s d := by
    intro hlt
    have hr : 0 < r := by unfold Earlier at hlt; split at hlt <;> omega
    exact (h.2 r c hr hc).1.2.1 s d hd hlt he.symm
  have h₂ : ¬Earlier s d r c := by
    intro hlt
    have hs : 0 < s := by unfold Earlier at hlt; split at hlt <;> omega
    exact (h.2 s d hs hd).1.2.1 r c hc hlt he
  unfold Earlier at h₁ h₂
  split at h₁ <;> split at h₂ <;> omega

/-- Number of cells before row r. -/
def before (r : ℕ) := ∑ i ∈ Finset.range r, (i+1)

/-- Zero-based index of a cell, including the reversal in each even row. -/
def slot (r c : ℕ) := before r + (if r % 2 = 1 then c else r-c)

theorem before_succ (r : ℕ) : before (r+1) = before r + (r+1) := by
  exact Finset.sum_range_succ _ _

theorem before_mono : Monotone before := by
  apply monotone_nat_of_le_succ
  intro i
  rw [before_succ]
  omega

theorem slot_bound {r c : ℕ} (hc : c ≤ r) : slot r c < before (r+1) := by
  unfold slot
  rw [before_succ]
  split <;> omega

theorem earlier_slot {r c s d : ℕ} (hd : d ≤ s) (he : Earlier r c s d) :
    slot s d < slot r c := by
  rcases he with hrs | ⟨rfl,h⟩
  · exact (slot_bound hd).trans_le ((before_mono hrs).trans (Nat.le_add_right _ _))
  · unfold slot
    split_ifs at * <;> omega

theorem slot_covered (i : ℕ) : ∃ r c, c ≤ r ∧ slot r c = i := by
  have hex : ∃ r, i < before (r+1) := ⟨i, by rw [before_succ]; omega⟩
  let r := Nat.find hex
  have hu : i < before (r+1) := Nat.find_spec hex
  rw [before_succ] at hu
  have hl : before r ≤ i := by
    by_cases hr : r = 0
    · simp [hr, before]
    · have hh := Nat.find_min hex (m := r-1) (show r-1 < r by omega)
      rw [show r-1+1 = r by omega] at hh
      omega
  by_cases h : r % 2 = 1
  · exact ⟨r, i-before r, by omega, by unfold slot; rw [if_pos h]; omega⟩
  · exact ⟨r, r-(i-before r), by omega, by unfold slot; rw [if_neg h]; omega⟩

/-- In the first M cells some value exceeds M, since every value is
greater than one and all are distinct. -/
theorem large_in_prefix {a : ℕ → ℕ → ℕ} (h : Greedy a) {M : ℕ} (hm : 1 ≤ M) :
    ∃ r c : ℕ, slot r c < M ∧ c ≤ r ∧ M < a r c := by
  by_contra! hb
  choose r c hc hi using fun i : Fin M => slot_covered i.val
  have htop (i : Fin M) : a (r i) (c i) ≤ M :=
    hb _ _ ((hi i).trans_lt i.isLt) (hc i)
  let f : Fin M → Fin (M-1) := fun i => ⟨a (r i) (c i) - 2, by
    have := valid h (hc i)
    have := htop i
    omega⟩
  have hinj : Function.Injective f := by
    intro i j he
    have hval : a (r i) (c i) - 2 = a (r j) (c j) - 2 := congrArg Fin.val he
    have := valid h (hc i)
    have := valid h (hc j)
    have heq : a (r i) (c i) = a (r j) (c j) := by omega
    obtain ⟨hr,hd⟩ := same_cell_of_same_value h (hc i) (hc j) heq
    exact Fin.ext (by rw [← hi i, ← hi j, hr, hd])
  have hh := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_fin] at hh
  omega

end Triangle

namespace Triangle
open OMA.S_oeis_a394409

/-- A dilation of the initial interval occurs among the first R cells.
The entries need not appear in numerical order or at consecutive cells. -/
def Run (a : ℕ → ℕ → ℕ) (R L b : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ L → ∃ s d : ℕ, slot s d < R ∧ d ≤ s ∧ a s d = b*i

private theorem early_run {a : ℕ → ℕ → ℕ} (h : Greedy a) {r c R L b : ℕ}
    (hr : 0 < r) (hc : c ≤ r) (hR : slot r c < R) (hb : 0 < b)
    (hlt : b * L < a r c)
    (hcover : ∀ s d, d ≤ s → Earlier r c s d → UpperOrSideNeighbor r c s d →
      1 < Nat.gcd b (a s d)) : Run a R L b := by
  intro i hi hiL
  by_contra missing
  have hv := Nat.mul_pos hb hi
  have hlow := (Nat.mul_le_mul_left b hiL).trans_lt hlt
  apply hlow.not_ge
  apply (h.2 r c hr hc).2
  refine ⟨hv, ?_, ?_⟩
  · intro s d hd he heq
    exact missing ⟨s,d,(earlier_slot hd he).trans hR,hd,heq⟩
  · intro s d hd he hn
    have hdv := Nat.gcd_dvd_left b (a s d)
    exact (hcover s d hd he hn).trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv)
        (Nat.dvd_gcd (dvd_mul_of_dvd_left hdv i) (Nat.gcd_dvd_right _ _)))

/-- The first cell violating either cutoff forces a complete dilation in
the preceding cells. New prime factors cannot be needed for compatibility. -/
theorem dilation_of_large_entry {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {R L : ℕ} (hL : 2 ≤ L) (hlarge : ∃ r c, slot r c < R ∧ c ≤ r ∧ L^3 < a r c) :
    ∃ b : ℕ, 1 < b ∧ b ≤ L^2 ∧ Run a R L b := by
  classical
  let bad (r c : ℕ) := L^3 < a r c ∨ ∃ q : ℕ, q.Prime ∧ q ∣ a r c ∧ L < q
  have hex : ∃ k : ℕ, ∃ r c : ℕ, slot r c < R ∧ c ≤ r ∧ slot r c = k ∧ bad r c := by
    obtain ⟨r,c,hr,hc,hv⟩ := hlarge
    exact ⟨_,r,c,hr,hc,rfl,.inl hv⟩
  obtain ⟨r,c,hR,hc,hk,hbad⟩ := Nat.find_spec hex
  have hr : 0 < r := by
    by_contra! hr
    have he : a r c = 2 := by rw [show r = 0 by omega, show c = 0 by omega, h.1]
    rcases hbad with hbig | ⟨q,_,hd,hq⟩
    · rw [he] at hbig
      have := Nat.pow_le_pow_left hL 3
      omega
    · rw [he] at hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
  have prev (s d : ℕ) (hd : d ≤ s) (he : Earlier r c s d)
      (p : ℕ) (hp : p.Prime) (hdiv : p ∣ a s d) : p ≤ L := by
    by_contra! hgt
    have hl : slot s d < Nat.find hex := (earlier_slot hd he).trans_eq hk
    exact Nat.find_min hex hl ⟨s,d,(earlier_slot hd he).trans hR,hd,rfl,.inr ⟨p,hp,hdiv,hgt⟩⟩
  have finish (b : ℕ) (hb : 0 < b) (hbd : b ≤ L^2) (hlt : b * L < a r c)
      (hcov : ∀ s d, d ≤ s → Earlier r c s d → UpperOrSideNeighbor r c s d →
        1 < Nat.gcd b (a s d)) : ∃ u, 1 < u ∧ u ≤ L^2 ∧ Run a R L u := by
    have hrun := early_run h hr hc hR hb hlt hcov
    obtain ⟨s,d,_,hd,heq⟩ := hrun 1 le_rfl (by omega)
    rw [mul_one] at heq
    exact ⟨b,(valid h hd).trans_eq heq,hbd,hrun⟩
  by_cases hbig : L^3 < a r c
  · obtain ⟨b,hb,hle,hcov⟩ := small_cover h hr hc (by omega : 1 ≤ L) prev
    apply finish b hb hle _ hcov
    rw [show L^3 = L^2 * L by ring] at hbig
    exact (Nat.mul_le_mul_right L hle).trans_lt hbig
  obtain ⟨q,hq,hdv,hgt⟩ := Or.resolve_left hbad hbig
  obtain ⟨b,hb⟩ := hdv
  have hbpos : 0 < b := by
    have hv := valid h hc
    by_contra! hz
    rw [show b = 0 by omega, mul_zero] at hb
    omega
  have hlt : b * L < a r c := by rw [hb, mul_comm q]; exact Nat.mul_lt_mul_of_pos_left hgt hbpos
  have hbd : b ≤ L^2 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
    rw [← pow_succ]
    exact hlt.le.trans (le_of_not_gt hbig)
  apply finish b hbpos hbd hlt
  intro s d hd he hn
  have hcompat := (h.2 r c hr hc).1.2.2 s d hd he hn
  rw [hb] at hcompat
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hcompat)
  have hpn := hpd.trans (Nat.gcd_dvd_right _ _)
  have hpl := prev s d hd he p hp hpn
  have hpm := hp.dvd_mul.mp (hpd.trans (Nat.gcd_dvd_left _ _))
  have hpb : p ∣ b := by
    rcases hpm with hdiv | hdiv
    · have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv
      omega
    · exact hdiv
  exact hp.one_lt.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hbpos) (Nat.dvd_gcd hpb hpn))

/-- Once the triangle has L³ cells, it has a full arithmetic progression
b, 2b, ..., Lb with 2 ≤ b ≤ L². -/
theorem dilation {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {L : ℕ} (hL : 2 ≤ L) :
    ∃ b : ℕ, 1 < b ∧ b ≤ L^2 ∧ Run a (L^3) L b :=
  dilation_of_large_entry h hL (large_in_prefix h (show 0 < L^3 by positivity))

/-- The first (mK)³ terms contain K distinct multiples of m.
In fact they form a progression starting at its own step. -/
theorem many_multiples {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {m K : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ K) :
    ∃ d : ℕ, 0 < d ∧ m ∣ d ∧ d ≤ m * (m*K)^2 ∧ Run a ((m*K)^3) K d := by
  obtain ⟨b,hb,hbd,run⟩ := dilation h (hm.trans (Nat.le_mul_of_pos_right m hk))
  refine ⟨m*b, by positivity, dvd_mul_right _ _, Nat.mul_le_mul_left _ hbd, ?_⟩
  intro i hi hiK
  obtain ⟨s,t,hn,ht,he⟩ := run (m*i) (show 0 < m*i by positivity) (Nat.mul_le_mul_left _ hiK)
  exact ⟨s,t,hn,ht,by rw [he]; ring⟩

/-- Progressions of any prescribed length made of multiples of m can
be found arbitrarily far down the triangle. -/
theorem later_multiples {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {m K : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ K) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ m ∣ d ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ K → ∃ s t : ℕ, N ≤ s ∧ t ≤ s ∧ a s t = d*i := by
  let bound := (Finset.range N).sup (fun s => (Finset.range (s+1)).sup (a s))
  have hmul := hm.trans (Nat.le_mul_of_pos_right m (Nat.succ_pos bound))
  obtain ⟨d,hd,hdiv,_,run⟩ := many_multiples h hmul hk
  refine ⟨d,hd,dvd_trans (dvd_mul_right _ _) hdiv,?_⟩
  intro i hi hiK
  obtain ⟨s,t,_,ht,he⟩ := run i hi hiK
  refine ⟨s,t,?_,ht,he⟩
  by_contra! hs
  have hle : a s t ≤ bound := by
    have aux : a s t ≤ (Finset.range (s+1)).sup (a s) :=
      Finset.le_sup (Finset.mem_range.mpr (by omega))
    exact aux.trans (Finset.le_sup (f := fun j => (Finset.range (j+1)).sup (a j))
      (Finset.mem_range.mpr hs))
  have hhi := (Nat.le_mul_of_pos_left (bound+1) (by omega : 0 < m)).trans
    ((Nat.le_of_dvd hd hdiv).trans (Nat.le_mul_of_pos_right d hi))
  omega

end Triangle


-- END PROGRESSION PROOF

/-! ## Existence, previously proved in [reduction R1](https://github.com/lefttosolve2/open-math-agents/pull/155742)

The next three theorems are due to survexman.
Git blob f2fc65a571a9b806118c888252a2a0d9734085ab.
-/

open OMA.S_oeis_a394409

namespace OMA.R_oeis_a394409_R1

theorem idx_lt_iff {r c s d : ℕ} (hc : c ≤ r) (hd : d ≤ s) :
    s * s + (if s % 2 = 1 then d else s - d) < r * r + (if r % 2 = 1 then c else r - c) ↔
      Earlier r c s d := by
  unfold Earlier
  rcases lt_trichotomy s r with h | h | h
  · have h1 : (s + 1) * (s + 1) ≤ r * r := Nat.mul_le_mul h h
    have h2 : s * s + (if s % 2 = 1 then d else s - d) ≤ s * s + s := by
      split_ifs <;> omega
    have h3 : r * r ≤ r * r + (if r % 2 = 1 then c else r - c) := Nat.le_add_right _ _
    constructor
    · intro _; exact Or.inl h
    · intro _; nlinarith
  · subst h
    split_ifs <;> constructor <;> intro hh <;> (try rcases hh with hh | ⟨_, hh⟩) <;> omega
  · have h1 : (r + 1) * (r + 1) ≤ s * s := Nat.mul_le_mul h h
    have h2 : r * r + (if r % 2 = 1 then c else r - c) ≤ r * r + r := by
      split_ifs <;> omega
    have h3 : s * s ≤ s * s + (if s % 2 = 1 then d else s - d) := Nat.le_add_right _ _
    constructor
    · intro hh; nlinarith
    · rintro (hh | ⟨hh, _⟩) <;> omega

theorem earlier_antisymm {r c s d : ℕ} (h1 : ¬ Earlier r c s d) (h2 : ¬ Earlier s d r c) :
    s = r ∧ d = c := by
  unfold Earlier at h1 h2
  push Not at h1 h2
  have hs : s = r := by omega
  subst hs
  refine ⟨rfl, ?_⟩
  have a1 := h1.2 rfl
  have a2 := h2.2 rfl
  split_ifs at a1 a2 <;> omega

/-- The greedy triangle exists. -/
theorem exists_greedy : ∃ a : ℕ → ℕ → ℕ, a 0 0 = 2 ∧
    ∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c) := by
  classical
  -- position of a cell in the alternating traversal (with gaps)
  obtain ⟨I, hI⟩ : ∃ I : ℕ → ℕ → ℕ,
      ∀ r c, I r c = r * r + (if r % 2 = 1 then c else r - c) := ⟨_, fun _ _ => rfl⟩
  have hlt : ∀ {r c s d : ℕ}, c ≤ r → d ≤ s → (I s d < I r c ↔ Earlier r c s d) := by
    intro r c s d hc hd; rw [hI, hI]; exact idx_lt_iff hc hd
  have hinj : ∀ {r c s d : ℕ}, c ≤ r → d ≤ s → I s d = I r c → s = r ∧ d = c := by
    intro r c s d hc hd h
    exact earlier_antisymm ((hlt hc hd).not.1 (by omega)) ((hlt hd hc).not.1 (by omega))
  -- the greedy condition at traversal position `k`, given the earlier values `g`
  obtain ⟨P, hP⟩ : ∃ P : ℕ → (ℕ → ℕ) → ℕ → Prop, ∀ k g v, P k g v ↔
      (2 ≤ v ∧ (∀ s d : ℕ, d ≤ s → I s d < k → g (I s d) ≠ v) ∧
        ∀ r c s d : ℕ, c ≤ r → d ≤ s → I r c = k → I s d < k →
          UpperOrSideNeighbor r c s d → 1 < Nat.gcd v (g (I s d))) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have Pcongr : ∀ {k : ℕ} {g h : ℕ → ℕ}, (∀ j < k, g j = h j) → ∀ v, P k g v ↔ P k h v := by
    intro k g h e v
    rw [hP, hP]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun s d hd hl => by rw [← e _ hl]; exact h2 s d hd hl,
        fun r c s d hc hd hk hl hn => by rw [← e _ hl]; exact h3 r c s d hc hd hk hl hn⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun s d hd hl => by rw [e _ hl]; exact h2 s d hd hl,
        fun r c s d hc hd hk hl hn => by rw [e _ hl]; exact h3 r c s d hc hd hk hl hn⟩
  have Pex : ∀ (k : ℕ) (g : ℕ → ℕ), (∀ j < k, 2 ≤ g j) → ∃ v, P k g v := by
    intro k g hg
    set M := ∏ j ∈ Finset.range k, g j
    set S := ∑ j ∈ Finset.range k, g j
    have hM : 0 < M := Finset.prod_pos (fun j hj => by
      have := hg j (Finset.mem_range.1 hj); omega)
    have hdvd : ∀ j < k, g j ∣ M := fun j hj =>
      Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hj)
    have hle : ∀ j < k, g j ≤ S := fun j hj =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
    refine ⟨2 * M * (S + 1), (hP _ _ _).2 ⟨?_, ?_, ?_⟩⟩
    · have : 2 * 1 * 1 ≤ 2 * M * (S + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl hM) (by omega)
      omega
    · intro s d _ hl heq
      have h1 := hle _ hl
      have : 1 * (S + 1) ≤ (2 * M) * (S + 1) := Nat.mul_le_mul (by omega) le_rfl
      omega
    · intro r c s d _ _ _ hl _
      have h1 : g (I s d) ∣ 2 * M * (S + 1) :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_left (hdvd _ hl) _) _
      rw [Nat.gcd_eq_right h1]
      exact hg _ hl
  -- the values along the traversal, by strong recursion
  obtain ⟨F, hF⟩ : ∃ F : (n : ℕ) → ((m : ℕ) → m < n → ℕ) → ℕ, ∀ n ih, F n ih =
      if n = 0 then 2 else
        if h : ∃ v, P n (fun j => if hj : j < n then ih j hj else 0) v then Nat.find h
        else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ n, G n = if n = 0 then 2 else
      if h : ∃ v, P n G v then Nat.find h else 0 := by
    refine ⟨fun n => Nat.strongRec (motive := fun _ => ℕ) F n, fun n => ?_⟩
    beta_reduce
    rw [Nat.strongRec_eq, hF]
    have e : ∀ j < n, (fun j => if hj : j < n then
        (fun m (_ : m < n) => Nat.strongRec (motive := fun _ => ℕ) F m) j hj else 0) j =
          Nat.strongRec (motive := fun _ => ℕ) F j := by
      intro j hj; simp only [hj, dif_pos]
    have hiff := Pcongr e
    split_ifs with h0 h1 h2 h2
    · rfl
    · congr 1
      exact funext fun v => propext (hiff v)
    · exact absurd ((exists_congr hiff).1 h1) h2
    · exact absurd ((exists_congr hiff).2 h2) h1
    · rfl
  have Gge : ∀ n, 2 ≤ G n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [hG]
      split_ifs with h0 h1
      · exact le_refl 2
      · exact ((hP _ _ _).1 (Nat.find_spec h1)).1
      · exact absurd (Pex n G ih) h1
  refine ⟨fun r c => G (I r c), ?_, ?_⟩
  · show G (I 0 0) = 2
    rw [hG, hI]; simp
  intro r c hr hc
  have eligIff : ∀ v, Eligible (fun r c => G (I r c)) r c v ↔ P (I r c) G v := by
    intro v
    rw [hP]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · have key : ∃ s d, d ≤ s ∧ Earlier r c s d ∧ UpperOrSideNeighbor r c s d := by
          rcases Nat.lt_or_ge c r with h | h
          · exact ⟨r - 1, c, by omega, Or.inl (by omega), Or.inl ⟨by omega, Or.inl rfl⟩⟩
          · exact ⟨r - 1, r - 1, le_refl _, Or.inl (by omega),
              Or.inl ⟨by omega, Or.inr (by omega)⟩⟩
        obtain ⟨s, d, hd, he, hn⟩ := key
        have := h3 s d hd he hn
        rcases Nat.lt_or_ge v 2 with hv | hv
        · interval_cases v
          all_goals first | omega | (rw [Nat.gcd_one_left] at this; omega)
        · exact hv
      · intro s d hd hl
        exact h2 s d hd ((hlt hc hd).1 hl)
      · intro r' c' s d hc' hd hk hl hn
        obtain ⟨rfl, rfl⟩ := hinj hc hc' hk
        exact h3 s d hd ((hlt hc' hd).1 hl) hn
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by omega, ?_, ?_⟩
      · intro s d hd he
        exact h2 s d hd ((hlt hc hd).2 he)
      · intro s d hd he hn
        exact h3 r c s d hc hd rfl ((hlt hc hd).2 he) hn
  have hk : I r c ≠ 0 := by
    rw [hI]; have : 1 ≤ r * r := Nat.one_le_iff_ne_zero.2 (by positivity); omega
  have hex : ∃ v, P (I r c) G v := Pex _ G (fun j _ => Gge j)
  have hA : G (I r c) = Nat.find hex := by
    rw [hG, if_neg hk, dif_pos hex]
  constructor
  · show Eligible _ r c (G (I r c))
    rw [eligIff, hA]
    exact Nat.find_spec hex
  · intro v hv
    show G (I r c) ≤ v
    rw [hA]
    exact Nat.find_min' hex ((eligIff v).1 hv)


end OMA.R_oeis_a394409_R1

namespace Triangle

/-- Apply the bound to the greedy triangle supplied by the merged existence proof. -/
theorem progressions_in_triangle :
    ∃ a : ℕ → ℕ → ℕ, Greedy a ∧
      (∀ L : ℕ, 2 ≤ L → ∃ b : ℕ, 1 < b ∧ b ≤ L^2 ∧ Run a (L^3) L b) ∧
      (∀ m K : ℕ, 2 ≤ m → 1 ≤ K →
        ∃ d : ℕ, 0 < d ∧ m ∣ d ∧ d ≤ m * (m*K)^2 ∧ Run a ((m*K)^3) K d) ∧
      (∀ m K N : ℕ, 2 ≤ m → 1 ≤ K → ∃ d : ℕ, 0 < d ∧ m ∣ d ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ K → ∃ s t : ℕ, N ≤ s ∧ t ≤ s ∧ a s t = d*i) := by
  obtain ⟨a,h0,hg⟩ := OMA.R_oeis_a394409_R1.exists_greedy
  have h : Greedy a := ⟨h0,hg⟩
  exact ⟨a,h,fun _ hL => dilation h hL, fun _ _ hm hk => many_multiples h hm hk,
    fun _ _ N hm hk => later_multiples h hm hk N⟩

end Triangle

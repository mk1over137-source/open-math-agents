import Mathlib

/-!
# A394409 — a quadratic bound for the first progression of length L

For every L ≥ 2 the first min(L³, 2100 L²) entries of the alternating
greedy triangle contain b, 2b, …, Lb for some 2 ≤ b ≤ L², in any order.
The step b may depend on L. The conjecture that each integer greater
than one occurs as an entry remains open.

Source: https://oeis.org/A394409 (Scott R. Shannon)
Proof by ava (@mk1over137-source) with Codex assistance, following up
on board note #2746396. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The definitions are due to Alienchisel (statement blob
c4e41796582b4b96462ecce3b81cc560753da8d3). The appended existence
proof is from survexman's R1, PR #155742. The first-prime argument
and qualitative progressions are due to nixhound in notes #1014932,
#1014938, #1014940 and #1014945. The common prime of the upper pair
was used by zebramaster in note #1334935.
https://lefttosolve.com/api/desk/board?problem=oeis-a394409

The new proof counts large entries via distinct upper neighbors.
Group them by size and a large prime divisor of the upper neighbor.
Greediness forces smaller even values in each group. A second-moment
bound controls overlaps within a group. Each even value can belong
to at most five groups. See Triangle.geometry, Triangle.Counting.count_all
and Triangle.quadratic_dilation.

For reuse with the official definitions, import Mathlib and
OMAStatements.S_oeis_a394409, then copy the section between the two
QUADRATIC PROOF markers.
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

-- BEGIN QUADRATIC PROOF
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

/-! ## Geometry for a quadratic progression bound

All prefixes below count entries in the original fill order, even
if a prefix stops strictly inside the last row.
-/

namespace Triangle.Geo
open OMA.S_oeis_a394409

-- Local forms of two private lemmas from the original progression proof.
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


/-- All multiples of a cover that are smaller than the selected value occur earlier. -/
private theorem forced {a : ℕ → ℕ → ℕ} (h : Greedy a) {r c N b : ℕ}
    (hr : 0 < r) (hc : c ≤ r) (hN : slot r c < N)
    (hcover : ∀ s d, d ≤ s → Earlier r c s d → UpperOrSideNeighbor r c s d →
      1 < Nat.gcd b (a s d)) (w : ℕ) (hw : 0 < w) (hbw : b ∣ w) (hlt : w < a r c) :
    ∃ s d, slot s d < N ∧ d ≤ s ∧ a s d = w := by
  by_contra missing
  apply hlt.not_ge
  apply (h.2 r c hr hc).2
  refine ⟨hw, ?_, ?_⟩
  · intro s d hd he heq
    exact missing ⟨s,d,(earlier_slot hd he).trans hN,hd,heq⟩
  · intro s d hd he hn
    exact (hcover s d hd he hn).trans_le
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw)
        (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hbw) (Nat.gcd_dvd_right _ _)))

private theorem cover_limit {a : ℕ → ℕ → ℕ} (h : Greedy a) {r c N L b : ℕ}
    (hL : 2 ≤ L) (hn : ¬ ∃ z, 1 < z ∧ z ≤ L^2 ∧ Run a N L z)
    (hr : 0 < r) (hc : c ≤ r) (hN : slot r c < N)
    (hb : 0 < b) (hbd : b ≤ L^2)
    (hcover : ∀ s d, d ≤ s → Earlier r c s d → UpperOrSideNeighbor r c s d →
      1 < Nat.gcd b (a s d)) : a r c ≤ b*L := by
  by_contra! hlt
  have hrun : Run a N L b := by
    intro i hi hiL
    exact forced h hr hc hN hcover _ (Nat.mul_pos hb hi) (dvd_mul_right b i)
      ((Nat.mul_le_mul_left b hiL).trans_lt hlt)
  obtain ⟨s,d,_,hd,heq⟩ := hrun 1 le_rfl (by omega)
  rw [mul_one] at heq
  exact hn ⟨b,(valid h hd).trans_eq heq,hbd,hrun⟩

/-- First introduction of a prime above L would force a progression, by
the same exchange as in the cubic bound. -/
private theorem prime_limit {a : ℕ → ℕ → ℕ} (h : Greedy a) {N L : ℕ}
    (hL : 2 ≤ L) (hn : ¬ ∃ z, 1 < z ∧ z ≤ L^2 ∧ Run a N L z)
    (r c : ℕ) (hN : slot r c < N) (hc : c ≤ r) (p : ℕ) (hp : p.Prime)
    (hdiv : p ∣ a r c) : p ≤ L := by
  classical
  by_contra! hgt
  have hex : ∃ k : ℕ, ∃ i j : ℕ, slot i j < N ∧ j ≤ i ∧ slot i j = k ∧ p ∣ a i j :=
    ⟨_,r,c,hN,hc,rfl,hdiv⟩
  obtain ⟨i,j,hi,hj,hk,hdv⟩ := Nat.find_spec hex
  have hr : 0 < i := by
    by_contra! hr
    rw [show i = 0 by omega, show j = 0 by omega, h.1] at hdv
    have := Nat.le_of_dvd (by decide : 0 < 2) hdv
    omega
  have htop : a i j ≤ L^3 := by
    by_contra! hbad
    exact hn (dilation_of_large_entry h hL ⟨i,j,hi,hj,hbad⟩)
  obtain ⟨b,hb⟩ := hdv
  have hbpos : 0 < b := by
    have hv := valid h hj
    by_contra! hz
    rw [show b = 0 by omega, mul_zero] at hb
    omega
  have hlt : b * L < a i j := by rw [hb, mul_comm p]; exact Nat.mul_lt_mul_of_pos_left hgt hbpos
  have hbd : b ≤ L^2 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
    rw [← pow_succ]
    exact hlt.le.trans htop
  apply hlt.not_ge
  apply cover_limit h hL hn hr hj hi hbpos hbd
  intro s d hd he hh
  have hcompat := (h.2 i j hr hj).1.2.2 s d hd he hh
  rw [hb] at hcompat
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hcompat)
  have hqn := hqd.trans (Nat.gcd_dvd_right _ _)
  have hqb : q ∣ b := by
    rcases hq.dvd_mul.mp (hqd.trans (Nat.gcd_dvd_left _ _)) with hqp | hqb
    · have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      have hlt' := earlier_slot hd he
      exact False.elim (Nat.find_min hex (hlt'.trans_eq hk)
        ⟨s,d,hlt'.trans hi,hd,rfl,heq ▸ hqn⟩)
    · exact hqb
  exact hq.one_lt.trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hbpos) (Nat.dvd_gcd hqb hqn))

private theorem common {b v p : ℕ} (hb : 0 < b) (hp : 1 < p) (hpb : p ∣ b) (hpv : p ∣ v) :
    1 < Nat.gcd b v :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hb) (Nat.dvd_gcd hpb hpv))

private def side (r c : ℕ) := if r % 2 = 1 then c - 1 else c + 1
private def near (r c : ℕ) := if r % 2 = 1 then c - 1 else c
private def nextCol (r c : ℕ) := if r % 2 = 1 then c + 1 else c - 1

private theorem side_unique {r c d : ℕ} (he : Earlier r c r d) (ha : d + 1 = c ∨ c + 1 = d) :
    d = side r c := by
  unfold Earlier at he
  unfold side
  split_ifs at * <;> omega

private theorem side_pair {a : ℕ → ℕ → ℕ} (h : Greedy a) {r c N L : ℕ}
    (hL : 2 ≤ L) (hn : ¬ ∃ z, 1 < z ∧ z ≤ L^2 ∧ Run a N L z)
    (hr : 0 < r) (hc : c ≤ r) (hN : slot r c < N) (hd : side r c ≤ r)
    (he : Earlier r c r (side r c)) :
    ∃ q : ℕ, q.Prime ∧ q ≤ L ∧ q ∣ a r (side r c) ∧ q ∣ a (r-1) (near r c) := by
  have hu : near r c ≤ r - 1 := by
    unfold Earlier side at he
    unfold side at hd
    unfold near
    split_ifs at * <;> omega
  have hu' : UpperOrSideNeighbor r (side r c) (r-1) (near r c) := by
    unfold UpperOrSideNeighbor near side
    split_ifs <;> omega
  have hg := (h.2 r _ hr hd).1.2.2 (r-1) _ hu (.inl (by omega)) hu'
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  have hqy := hqd.trans (Nat.gcd_dvd_left _ _)
  exact ⟨q,hq,prime_limit h hL hn _ _ ((earlier_slot hd he).trans hN) hd q hq hqy,
    hqy,hqd.trans (Nat.gcd_dvd_right _ _)⟩


/-- The two ends of any row have a cover of size at most L. -/
private theorem edge_limit {a : ℕ → ℕ → ℕ} (h : Greedy a) {r c N L : ℕ}
    (hL : 2 ≤ L) (hn : ¬ ∃ z, 1 < z ∧ z ≤ L^2 ∧ Run a N L z)
    (hc : c ≤ r) (hN : slot r c < N) (hedge : c = 0 ∨ c = r) : a r c ≤ L^2 := by
  by_cases hr : 0 < r
  · have limit (p : ℕ) (hp : p.Prime) (hpl : p ≤ L)
        (hall : ∀ s d, d ≤ s → Earlier r c s d → UpperOrSideNeighbor r c s d →
          p ∣ a s d) : a r c ≤ L^2 := by
      have hple : p ≤ L^2 := by nlinarith
      have hv := cover_limit h hL hn hr hc hN hp.pos hple (fun s d hd he ha =>
        common hp.pos hp.one_lt (dvd_refl p) (hall s d hd he ha))
      exact hv.trans (by rw [sq]; exact Nat.mul_le_mul_right L hpl)
    by_cases hs : side r c ≤ r ∧ Earlier r c r (side r c)
    · obtain ⟨q,hq,hql,hqy,hqu⟩ := side_pair h hL hn hr hc hN hs.1 hs.2
      apply limit q hq hql
      intro s d hd he ha
      rcases ha with ⟨hh,ha⟩ | ⟨rfl,ha⟩
      · have hs' := hs.1
        have hs'' := hs.2
        unfold side at hs'
        unfold Earlier side at hs''
        rw [show s = r - 1 by omega, show d = near r c by
          unfold near
          split_ifs at * <;> omega]
        exact hqu
      · rw [side_unique he ha]
        exact hqy
    · obtain ⟨p,hp,hpl,hpa⟩ := upper_cover h hr hc (B := L) (fun s d hd he =>
        prime_limit h hL hn s d ((earlier_slot hd he).trans hN) hd)
      apply limit p hp hpl
      intro s d hd he ha
      rcases ha with ⟨hh,ha⟩ | ⟨rfl,ha⟩
      · exact hpa s d hd hh ha
      · have hd' := side_unique he ha
        subst d
        exact False.elim (hs ⟨hd,he⟩)
  · rw [show r = 0 by omega, show c = 0 by omega,h.1]
    nlinarith

/-- Inside a row, an even predecessor and one upper prime give a small cover. -/
private theorem after_even {a : ℕ → ℕ → ℕ} (h : Greedy a) {r c N L : ℕ}
    (hL : 2 ≤ L) (hn : ¬ ∃ z, 1 < z ∧ z ≤ L^2 ∧ Run a N L z)
    (hr : 0 < r) (hc : c ≤ r) (hN : slot r c < N)
    (hev : 2 ∣ a r (side r c)) : a r c ≤ 2*L^2 := by
  obtain ⟨p,hp,hpl,hpa⟩ := upper_cover h hr hc (B := L) (fun s d hd he =>
    prime_limit h hL hn s d ((earlier_slot hd he).trans hN) hd)
  have hpos : 0 < 2*p := Nat.mul_pos (by decide) hp.pos
  have hple : 2*p ≤ L^2 := by rw [sq]; exact Nat.mul_le_mul hL hpl
  apply le_trans (b := 2*p*L) _ (by
    rw [mul_assoc,sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpl))
  apply cover_limit h hL hn hr hc hN hpos hple
  intro s d hd he ha
  rcases ha with ⟨hh,ha⟩ | ⟨rfl,ha⟩
  · exact common hpos hp.one_lt (dvd_mul_left p 2) (hpa s d hd hh ha)
  · rw [side_unique he ha]
    exact common hpos (by decide : 1 < 2) (dvd_mul_right 2 p) hev

private theorem interior {a : ℕ → ℕ → ℕ} (h : Greedy a) {r c N L : ℕ}
    (hL : 2 ≤ L) (hn : ¬ ∃ z, 1 < z ∧ z ≤ L^2 ∧ Run a N L z)
    (hc : c ≤ r) (hN : slot r c < N) (hbig : L^2 < a r c) : 0 < c ∧ c < r := by
  by_contra hh
  exact hbig.not_ge (edge_limit h hL hn hc hN (by omega))

private theorem near_valid {r c : ℕ} (hi : 0 < c ∧ c < r) :
    near r c ≤ r-1 ∧ (near r c = c ∨ near r c + 1 = c) := by
  unfold near
  split <;> omega

/-- The upper neighbor adjacent to the preceding side neighbor carries
both primes of a cover. The large value forces these primes to be distinct. -/
private theorem large_pair {a : ℕ → ℕ → ℕ} (h : Greedy a) {r c N L : ℕ}
    (hL : 2 ≤ L) (hn : ¬ ∃ z, 1 < z ∧ z ≤ L^2 ∧ Run a N L z)
    (hc : c ≤ r) (hN : slot r c < N) (hbig : 8*L^2 < a r c) :
    ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s < t ∧ t ≤ L ∧ L < t^2 ∧
      s*t ∣ a (r-1) (near r c) ∧
      ∀ w : ℕ, 0 < w → s*t ∣ w → w < a r c →
        ∃ i j, slot i j < N ∧ j ≤ i ∧ a i j = w := by
  have hi := interior h hL hn hc hN (by omega)
  have hr : 0 < r := by omega
  obtain ⟨p,hp,hpl,hpa⟩ := upper_cover h hr hc (B := L) (fun s d hd he =>
    prime_limit h hL hn s d ((earlier_slot hd he).trans hN) hd)
  obtain ⟨q,hq,hql,hqy,hqu⟩ := side_pair h hL hn hr hc hN
    (by unfold side; split <;> omega) (by unfold Earlier side; split_ifs <;> omega)
  obtain ⟨hu,hu'⟩ := near_valid hi
  have hpu := hpa _ _ hu (by omega) hu'
  have hcover (b : ℕ) (hb : 0 < b) (hpb : p ∣ b) (hqb : q ∣ b) :
      ∀ s d, d ≤ s → Earlier r c s d → UpperOrSideNeighbor r c s d →
        1 < Nat.gcd b (a s d) := by
    intro s d hd he ha
    rcases ha with ⟨hh,ha⟩ | ⟨rfl,ha⟩
    · exact common hb hp.one_lt hpb (hpa s d hd hh ha)
    · rw [side_unique he ha]
      exact common hb hq.one_lt hqb hqy
  have hne : p ≠ q := by
    intro he
    have hp2 : p ≤ L^2 := by nlinarith
    have hbound := cover_limit h hL hn hr hc hN hp.pos hp2
      (hcover p hp.pos (dvd_refl _) (by subst q; exact dvd_refl _))
    have hpL : p * L ≤ L^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hpl
    omega
  have hpqd := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hpu hqu
  have hpos := Nat.mul_pos hp.pos hq.pos
  have hcap : p*q ≤ L^2 := by rw [sq]; exact Nat.mul_le_mul hpl hql
  have hcov := hcover (p*q) hpos (dvd_mul_right p q) (dvd_mul_left q p)
  have hbound := cover_limit h hL hn hr hc hN hpos hcap hcov
  have hprod : L < p*q := by
    by_contra! hh
    have hle : p*q*L ≤ L^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hh
    omega
  have hforce := forced h hr hc hN hcov
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact ⟨p,q,hp,hq,hl,hql,by rw [sq]; exact hprod.trans_le (Nat.mul_le_mul_right _ hl.le),
      hpqd,hforce⟩
  · refine ⟨q,p,hq,hp,hl,hpl,?_,?_,?_⟩
    · rw [sq]
      exact hprod.trans_le (Nat.mul_le_mul_left _ hl.le)
    · rw [mul_comm]
      exact hpqd
    · rw [mul_comm q p]
      exact hforce


/-- Equality of slot indices identifies a valid cell uniquely. -/
private theorem same_slot {r c s d : ℕ} (hc : c ≤ r) (hd : d ≤ s)
    (he : slot r c = slot s d) : r = s ∧ c = d := by
  have h₁ : ¬Earlier r c s d := fun h => (earlier_slot hd h).ne he.symm
  have h₂ : ¬Earlier s d r c := fun h => (earlier_slot hc h).ne he
  unfold Earlier at h₁ h₂
  split at h₁ <;> split at h₂ <;> omega

/-- List the entries of a prefix as a set of distinct values. -/
private theorem values {a : ℕ → ℕ → ℕ} (h : Greedy a) (N : ℕ) :
    ∃ V : Finset ℕ, V.card = N ∧ ∀ x : ℕ,
      x ∈ V ↔ ∃ r c, slot r c < N ∧ c ≤ r ∧ a r c = x := by
  choose R C hc hslot using slot_covered
  let f := fun i => a (R i) (C i)
  have hf : Function.Injective f := by
    intro i j he
    obtain ⟨hr,hd⟩ := same_cell_of_same_value h (hc i) (hc j) he
    rw [← hslot i, ← hslot j, hr, hd]
  refine ⟨(Finset.range N).image f, by rw [Finset.card_image_of_injective _ hf, Finset.card_range],?_⟩
  intro x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨R i,C i,(hslot i).trans_lt (Finset.mem_range.mp hi),hc i,he⟩
  · rintro ⟨r,c,hi,hd,he⟩
    obtain ⟨hr,hc'⟩ := same_slot (hc _) hd (hslot (slot r c))
    refine ⟨slot r c, Finset.mem_range.mpr hi, ?_⟩
    unfold f
    rw [hr,hc',he]

/-- A large even entry that is not the last entry of the prefix has
a small successor. The slot determines its predecessor uniquely. -/
private theorem even_count {a : ℕ → ℕ → ℕ} (h : Greedy a) {N L : ℕ}
    (hL : 2 ≤ L) (hn : ¬ ∃ z, 1 < z ∧ z ≤ L^2 ∧ Run a N L z)
    (V : Finset ℕ) (R C : ℕ → ℕ)
    (hrc : ∀ x ∈ V, slot (R x) (C x) < N ∧ C x ≤ R x ∧ a (R x) (C x) = x) :
    (V.filter (fun n => 2 ∣ n)).card ≤ 3*L^2+1 := by
  let E := V.filter (fun n => 2 ∣ n)
  let k := fun x => slot (R x) (C x)
  let B := E.filter (fun x => ¬ x ≤ L^2)
  let T := B.filter (fun x => k x + 1 < N)
  let f := fun x => a (R x) (nextCol (R x) (C x))
  have hk (x : ℕ) (hx : x ∈ E) : k x < N := (hrc x (Finset.mem_filter.mp hx).1).1
  have hinj : Set.InjOn k (↑E : Set ℕ) := by
    intro x hx y hy he
    obtain ⟨_,hc,ex⟩ := hrc x (Finset.mem_filter.mp hx).1
    obtain ⟨_,hd,ey⟩ := hrc y (Finset.mem_filter.mp hy).1
    obtain ⟨er,ec⟩ := same_slot hc hd he
    rw [er,ec,ey] at ex
    exact ex.symm
  have tail : (B.filter (fun x => ¬ k x + 1 < N)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hnx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hny⟩ := Finset.mem_filter.mp hy
    have hx' : x ∈ E := (Finset.mem_filter.mp hx).1
    have hy' : y ∈ E := (Finset.mem_filter.mp hy).1
    exact hinj hx' hy' (by have := hk x hx'; have := hk y hy'; omega)
  have small : (E.filter (fun x => x ≤ L^2)).card ≤ L^2 := by
    have hs : E.filter (fun x => x ≤ L^2) ⊆ Finset.Icc 1 (L^2) := by
      intro x hx
      obtain ⟨hx,hs⟩ := Finset.mem_filter.mp hx
      obtain ⟨_,hc,he⟩ := hrc x (Finset.mem_filter.mp hx).1
      exact Finset.mem_Icc.mpr ⟨(valid h hc).le.trans_eq he,hs⟩
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hs
  have hnext (x : ℕ) (hx : x ∈ T) :
      x ∈ E ∧ nextCol (R x) (C x) ≤ R x ∧
      slot (R x) (nextCol (R x) (C x)) = k x + 1 ∧ f x ≤ 2*L^2 := by
    obtain ⟨hb,hN⟩ := Finset.mem_filter.mp hx
    obtain ⟨he,hx'⟩ := Finset.mem_filter.mp hb
    obtain ⟨hv,hev⟩ := Finset.mem_filter.mp he
    obtain ⟨hn',hc,heq⟩ := hrc x hv
    have hi := interior h hL hn hc hn' (by rw [heq]; omega)
    have hd : nextCol (R x) (C x) ≤ R x := by unfold nextCol; split <;> omega
    have es : slot (R x) (nextCol (R x) (C x)) = k x + 1 := by
      unfold k slot nextCol
      split_ifs <;> omega
    refine ⟨he,hd,es,?_⟩
    apply after_even h hL hn (by omega) hd (es.trans_lt hN)
    rw [show side (R x) (nextCol (R x) (C x)) = C x by
      unfold side nextCol
      split_ifs <;> omega,heq]
    exact hev
  have body : T.card ≤ 2*L^2 := by
    have hm : T.card ≤ (Finset.Icc 1 (2*L^2)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro x hx
        obtain ⟨_,hd,_,ht⟩ := hnext x hx
        exact Finset.mem_Icc.mpr ⟨(valid h hd).le,ht⟩
      · intro x hx y hy he
        obtain ⟨hx',hd,es,_⟩ := hnext x hx
        obtain ⟨hy',hd',es',_⟩ := hnext y hy
        obtain ⟨er,ec⟩ := same_cell_of_same_value h hd hd' he
        have hu := congrArg₂ slot er ec
        rw [es,es'] at hu
        exact hinj hx' hy' (Nat.succ.inj hu)
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hm
  have c1 := Finset.card_filter_add_card_filter_not (s := E) (fun x => x ≤ L^2)
  have c2 := Finset.card_filter_add_card_filter_not (s := B) (fun x => k x + 1 < N)
  change E.card ≤ 3*L^2+1
  change (E.filter (fun x => x ≤ L^2)).card + B.card = E.card at c1
  change T.card + (B.filter (fun x => ¬ k x + 1 < N)).card = B.card at c2
  omega

end Triangle.Geo

namespace Triangle

/-- If a prefix lacks a progression, the large entries can be assigned
distinct upper neighbors witnessing covers by two primes. The number of
even entries in the same prefix has a separate quadratic bound. -/
theorem geometry {a : ℕ → ℕ → ℕ} (h : Greedy a) {N L : ℕ} (hL : 2 ≤ L)
    (hn : ¬ ∃ b, 1 < b ∧ b ≤ L^2 ∧ Run a N L b) :
    ∃ (V : Finset ℕ) (u : ℕ → ℕ), V.card = N ∧ (∀ x ∈ V, 1 < x ∧ x ≤ L^3) ∧
      (V.filter (fun n => 2 ∣ n)).card ≤ 3*L^2+1 ∧
      Set.InjOn u (↑(V.filter (fun x => 8*L^2 < x)) : Set ℕ) ∧
      ∀ x ∈ V, 8*L^2 < x → u x ∈ V ∧
        ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s < t ∧ t ≤ L ∧ L < t^2 ∧ s*t ∣ u x ∧
          ∀ w : ℕ, 0 < w → s*t ∣ w → w < x → w ∈ V := by
  classical
  obtain ⟨V,hnv,hv⟩ := Geo.values h N
  choose! R C hrc using fun x hx => (hv x).mp hx
  let u := fun x => a (R x - 1) (Geo.near (R x) (C x))
  have hi (x : ℕ) (hx : x ∈ V) (hbig : 8*L^2 < x) : 0 < C x ∧ C x < R x := by
    obtain ⟨hs,hc,he⟩ := hrc x hx
    exact Geo.interior h hL hn hc hs (by rw [he]; omega)
  refine ⟨V,u,hnv,?_,Geo.even_count h hL hn V R C hrc,?_,?_⟩
  · intro x hx
    obtain ⟨hs,hc,he⟩ := hrc x hx
    refine ⟨(valid h hc).trans_eq he,?_⟩
    by_contra! hh
    exact hn (dilation_of_large_entry h hL ⟨_,_,hs,hc,by rw [he]; exact hh⟩)
  · intro x hx y hy heq
    obtain ⟨hx,hb⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hb'⟩ := Finset.mem_filter.mp hy
    have hix := hi x hx hb
    have hiy := hi y hy hb'
    obtain ⟨her,hec⟩ := Geo.same_cell_of_same_value h (Geo.near_valid hix).1
      (Geo.near_valid hiy).1 heq
    have hr : R x = R y := by omega
    rw [hr] at hec
    have hc : C x = C y := by
      unfold Geo.near at hec
      split at hec <;> omega
    have he := (hrc x hx).2.2
    rw [hr,hc,(hrc y hy).2.2] at he
    exact he.symm
  · intro x hx hb
    obtain ⟨hs,hc,he⟩ := hrc x hx
    have hix := hi x hx hb
    refine ⟨(hv _).mpr ⟨_,_,?_,(Geo.near_valid hix).1,rfl⟩,?_⟩
    · exact (earlier_slot (r := R x) (c := C x) (Geo.near_valid hix).1 (.inl (by omega))).trans hs
    · obtain ⟨s,t,hp,hq,hl,hL',hsq,hd,hforce⟩ :=
        Geo.large_pair h hL hn hc hs (by rw [he]; exact hb)
      refine ⟨s,t,hp,hq,hl,hL',hsq,hd,?_⟩
      intro w hw hdw hlt
      exact (hv w).mpr (hforce w hw hdw (hlt.trans_eq he.symm))

end Triangle

/-! Two counting steps for the proposed A394409 bound. These estimates
do not assume that the full conjecture holds. -/
namespace Triangle.Counting
open Finset

/-- Distinct positive multiples of d, with integer weights g and
u * 2^(g u) ≤ B when g is positive, have total weight at most B / d. -/
theorem dyadic_weight (S : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hs : ∀ u ∈ S, 0 < u ∧ d ∣ u) (J B : ℕ) (g : ℕ → ℕ)
    (hj : ∀ u ∈ S, g u ≤ J)
    (hg : ∀ u ∈ S, 0 < g u → u * 2 ^ g u ≤ B) :
    d * (∑ u ∈ S, g u) ≤ B := by
  induction J generalizing B g with
  | zero =>
    have hz : ∑ u ∈ S, g u = 0 := sum_eq_zero fun u hu => Nat.eq_zero_of_le_zero (hj u hu)
    simp [hz]
  | succ J ih =>
    let T := S.filter (fun u => 0 < g u)
    have hhalf (u : ℕ) (hu : u ∈ S) (hp : 0 < g u) :
        u * 2 ^ (g u - 1) ≤ B / 2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]
      exact hg u hu hp
    have hT (u : ℕ) (hu : u ∈ T) : 0 < u ∧ d ∣ u ∧ u ≤ B/2 := by
      obtain ⟨hu, hp⟩ := mem_filter.mp hu
      exact ⟨(hs u hu).1, (hs u hu).2,
        (Nat.le_mul_of_pos_right u (by positivity : 0 < 2 ^ (g u - 1))).trans (hhalf u hu hp)⟩
    have hc : T.card ≤ (Icc 1 (B/2/d)).card := by
      apply card_le_card_of_injOn (fun u => u / d)
      · intro u hu
        obtain ⟨hp, hv, hb⟩ := hT u hu
        apply mem_Icc.mpr
        constructor
        · apply (Nat.le_div_iff_mul_le hd).mpr
          simpa using Nat.le_of_dvd hp hv
        · exact Nat.div_le_div_right hb
      · intro u hu v hv huv
        change u / d = v / d at huv
        exact (Nat.mul_div_cancel' (hT u hu).2.1).symm.trans
          ((congrArg (d * ·) huv).trans (Nat.mul_div_cancel' (hT v hv).2.1))
    have ht : d * T.card ≤ B/2 := by
      rw [mul_comm]
      apply (Nat.le_div_iff_mul_le hd).mp
      simpa using hc
    have hrest : d * (∑ u ∈ S, (g u - 1)) ≤ B/2 := by
      apply ih (B/2) (fun u => g u - 1)
      · intro u hu
        have := hj u hu
        omega
      · intro u hu hp
        exact hhalf u hu (by omega)
    have hsplit : (∑ u ∈ S, g u) = T.card + ∑ u ∈ S, (g u - 1) := by
      calc
        _ = ∑ u ∈ S, ((if 0 < g u then 1 else 0) + (g u - 1)) := by
          apply sum_congr rfl
          intro u _
          split <;> omega
        _ = _ := by rw [sum_add_distrib, sum_boole]; rfl
    rw [hsplit, mul_add]
    omega

/-- A sharper version for intervals of multiples of 2st with
length D / (4st) at least 2 in the multiplier variable. -/
theorem union_count_sharp (F : Finset ℕ) (m : ℕ → ℝ) {A H : ℝ}
    (ha : 0 < A) (hh : 0 < H)
    (h1 : A / 6 ≤ ∑ n ∈ F, m n)
    (h2 : (∑ n ∈ F, m n ^ 2) ≤ 3*A/8 + A^2/(2*H)) :
    min A H ≤ 32 * (F.card : ℝ) := by
  have cs : (∑ n ∈ F, m n)^2 ≤ (F.card : ℝ) * ∑ n ∈ F, m n ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) m
  have bound := (pow_le_pow_left₀ (by positivity) h1 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have aux : min A H * (3*A/8 + A^2/(2*H)) ≤ 7*A^2/8 := by
    have h := mul_le_mul_of_nonneg_right (min_le_left A H) ha.le
    have h' := mul_le_mul_of_nonneg_right (min_le_right A H) (by positivity : 0 ≤ A^2/(2*H))
    rw [show H * (A^2/(2*H)) = A^2/2 by field_simp] at h'
    rw [mul_add]
    linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 3*A/8 + A^2/(2*H))
  linarith [sq_nonneg A]

end Triangle.Counting

namespace Triangle.Counting
open Finset

/-- Dyadic index of x relative to B. The entire initial interval
through B has index zero, including the endpoint. -/
def level (B x : ℕ) : ℕ :=
  if B < x then Nat.log 2 (x / B) + 1 else 0

/-- The positive part of the increment in dyadic index, plus one
before truncation. -/
def weight (B : ℕ) (u : ℕ → ℕ) (x : ℕ) : ℕ :=
  level B x + 1 - level B (u x)

theorem level_spec {B x : ℕ} (hB : 0 < B) (hx : B < x) :
    0 < level B x ∧ B * 2^(level B x - 1) ≤ x ∧ x < 2 * (B * 2^(level B x - 1)) := by
  rw [level, if_pos hx, Nat.add_sub_cancel]
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hB).mp
      (Nat.pow_log_le_self 2 (Nat.div_pos hx.le hB).ne')
  · have h := (Nat.div_lt_iff_lt_mul hB).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x / B))
    rw [pow_succ] at h
    exact h.trans_eq (by ring)

private theorem level_upper {B x : ℕ} (hB : 0 < B) : x ≤ B * 2 ^ level B x := by
  by_cases hx : B < x
  · obtain ⟨hp, _, hu⟩ := level_spec hB hx
    apply hu.le.trans_eq
    calc
      _ = B * (2^(level B x - 1) * 2) := by ring
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hp]
  · rw [level, if_neg hx, pow_zero, mul_one]
    exact le_of_not_gt hx

/-- Injectivity makes the decrease in dyadic index telescope over all
large entries. -/
theorem sum_weight (V : Finset ℕ) (B : ℕ) (u : ℕ → ℕ)
    (hi : Set.InjOn u (↑(V.filter (fun x => B < x)) : Set ℕ))
    (hu : ∀ x ∈ V, B < x → u x ∈ V) :
    (V.filter (fun x => B < x)).card ≤ ∑ x ∈ V.filter (fun x => B < x), weight B u x := by
  let X := V.filter (fun x => B < x)
  have him : X.image u ⊆ V := by
    intro y hy
    obtain ⟨x, h, rfl⟩ := mem_image.mp hy
    exact hu x (mem_filter.mp h).1 (mem_filter.mp h).2
  have hs : (∑ x ∈ X, level B (u x)) ≤ ∑ x ∈ X, level B x := by
    calc
      _ = ∑ y ∈ X.image u, level B y := (sum_image hi).symm
      _ ≤ ∑ y ∈ V, level B y := sum_le_sum_of_subset him
      _ = _ := by
        refine (sum_subset (filter_subset _ _) ?_).symm
        intro x hv hn
        have hx : ¬ B < x := fun h => hn (mem_filter.mpr ⟨hv, h⟩)
        exact if_neg hx
  have hsum : (∑ x ∈ X, (level B x + 1)) ≤
      ∑ x ∈ X, (weight B u x + level B (u x)) := by
    apply sum_le_sum
    intro x _
    unfold weight
    omega
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hsum
  change X.card ≤ ∑ x ∈ X, weight B u x
  omega

private theorem weight_divisor (X : Finset ℕ) (u : ℕ → ℕ) {B j d : ℕ}
    (hB : 0 < B) (hd : 0 < d) (hi : Set.InjOn u (↑X : Set ℕ))
    (hx : ∀ x ∈ X, B < x ∧ level B x = j ∧ 0 < u x ∧ d ∣ u x) :
    ((∑ x ∈ X, weight B u x : ℕ) : ℝ) ≤ 4 * (((B*2^(j-1) : ℕ) : ℝ) / d) := by
  let g (y : ℕ) := j + 1 - level B y
  have hs : ∀ y ∈ X.image u, 0 < y ∧ d ∣ y := by
    intro y hy
    obtain ⟨x, h, rfl⟩ := mem_image.mp hy
    exact (hx x h).2.2
  have hg : ∀ y ∈ X.image u, 0 < g y → y * 2 ^ g y ≤ 4 * (B * 2 ^ (j-1)) := by
    intro y hy hp
    obtain ⟨x, h, rfl⟩ := mem_image.mp hy
    have hj : 0 < j := (level_spec hB (hx x h).1).1.trans_eq (hx x h).2.1
    have he : level B (u x) + g (u x) = (j-1) + 2 := by
      unfold g at *
      omega
    calc
      _ ≤ (B * 2^level B (u x)) * 2^g (u x) :=
        Nat.mul_le_mul_right _ (level_upper hB)
      _ = 4 * (B * 2^(j-1)) := by rw [mul_assoc, ← pow_add, he, pow_add]; ring
  have hsum := dyadic_weight (X.image u) hd hs (j+1) _ g
    (fun _ _ => Nat.sub_le _ _) hg
  have heq : (∑ y ∈ X.image u, g y) = ∑ x ∈ X, weight B u x := by
    rw [sum_image hi]
    apply sum_congr rfl
    intro x h
    rw [weight, (hx x h).2.1]
  rw [heq, mul_comm d] at hsum
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ))).mpr
  exact_mod_cast hsum

/-- For each dyadic group, bound the sum once using only t and once
using each possible pair s, t separately. -/
theorem weight_group (X : Finset ℕ) (u s : ℕ → ℕ) {B j t : ℕ}
    (hB : 0 < B) (ht : 0 < t) (hi : Set.InjOn u (↑X : Set ℕ))
    (hx : ∀ x ∈ X, B < x ∧ level B x = j ∧ 0 < u x ∧ 0 < s x ∧ s x * t ∣ u x) :
    let D := B*2^(j-1)
    ((∑ x ∈ X, weight B u x : ℕ) : ℝ) ≤
      4 * min (∑ p ∈ X.image s, (D:ℝ) / ((p:ℝ)*t)) ((D:ℝ)/t) := by
  intro D
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  apply le_min
  · have hm : ∀ x ∈ X, s x ∈ X.image s := fun x h => mem_image_of_mem s h
    rw [← sum_fiberwise_of_maps_to hm (weight B u), Nat.cast_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    have hpp : 0 < p := by
      obtain ⟨x, h, rfl⟩ := mem_image.mp hp
      exact (hx x h).2.2.2.1
    let Y := X.filter (fun x => s x = p)
    have hy : ∀ x ∈ Y, B < x ∧ level B x = j ∧ 0 < u x ∧ p * t ∣ u x := by
      intro x hy
      obtain ⟨h, rfl⟩ := mem_filter.mp hy
      obtain ⟨h1, h2, h3, _, h4⟩ := hx x h
      exact ⟨h1, h2, h3, h4⟩
    have hiy : Set.InjOn u (↑Y : Set ℕ) := hi.mono (fun _ h => (mem_filter.mp h).1)
    rw [← Nat.cast_mul]
    exact weight_divisor Y u hB (Nat.mul_pos hpp ht) hiy hy
  · apply weight_divisor X u hB ht hi (j := j)
    intro x h
    obtain ⟨h1, h2, h3, _, h4⟩ := hx x h
    exact ⟨h1, h2, h3, (dvd_mul_left t (s x)).trans h4⟩

end Triangle.Counting

namespace Triangle.Counting
open Finset

/-- Multiples of d in [D/2,D), listed by their multipliers. -/
private def midMultiples (D d : ℕ) : Finset ℕ :=
  let q := (D-1) / d
  (Icc (q/2 + 1) q).image (fun k => d*k)

private theorem mem_midMultiples {D d n : ℕ} (hD : 0 < D) (hd : 0 < d) :
    n ∈ midMultiples D d ↔ d ∣ n ∧ D ≤ 2*n ∧ n < D := by
  let q := (D-1)/d
  have hl (k : ℕ) : k ≤ q ↔ d*k < D := by
    unfold q
    rw [Nat.le_div_iff_mul_le hd, mul_comm k]
    omega
  have hr (k : ℕ) : q/2 + 1 ≤ k ↔ D ≤ 2*(d*k) := by
    have he := hl (k*2)
    rw [← mul_assoc, mul_comm _ 2] at he
    have hb : k ≤ q/2 ↔ k*2 ≤ q := Nat.le_div_iff_mul_le (by decide : 0 < 2)
    omega
  constructor
  · intro hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨ha, hb⟩ := mem_Icc.mp hk
    exact ⟨dvd_mul_right _ _, (hr k).mp ha, (hl k).mp hb⟩
  · rintro ⟨⟨k,rfl⟩,ha,hb⟩
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨(hr k).mpr ha, (hl k).mpr hb⟩,rfl⟩

private theorem card_midMultiples {D d : ℕ} (hd : 0 < d) :
    (midMultiples D d).card = (D-1)/d - ((D-1)/d)/2 := by
  have hinj : Function.Injective (fun k => d*k) := fun _ _ h => Nat.mul_left_cancel hd h
  unfold midMultiples
  dsimp only
  rw [card_image_of_injective _ hinj, Nat.card_Icc]
  omega

private theorem bounds_midMultiples {D a : ℕ} (ha : 0 < a) (h : 8*a ≤ D) :
    ((D:ℝ) / a)/6 ≤ ((midMultiples D (2*a)).card : ℝ) ∧
    ((midMultiples D (2*a)).card : ℝ) ≤ 3 * ((D:ℝ) / a)/8 := by
  have hd : 0 < 2*a := by omega
  let q := (D-1)/(2*a)
  have hq : 3 ≤ q := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    omega
  have hl : D ≤ 6 * a * (q-q/2) := by
    have hc := Nat.mul_le_mul_right (2*a) (show q+1 ≤ 3*(q-q/2) by omega)
    have hh : D-1 < q*(2*a)+2*a := Nat.lt_div_mul_add hd
    have hu : D ≤ (q+1)*(2*a) := by rw [Nat.add_mul, one_mul]; omega
    exact hu.trans (hc.trans_eq (by ring))
  have hu : 8 * a * (q-q/2) ≤ 3 * D := by
    have hc := Nat.mul_le_mul_right (2*a) (show 4*(q-q/2) ≤ 3*q by omega)
    have hh : q*(2*a) ≤ D-1 := Nat.div_mul_le_self _ _
    calc
      _ = 4*(q-q/2)*(2*a) := by ring
      _ ≤ 3*q*(2*a) := hc
      _ = 3*(q*(2*a)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 3 (hh.trans (by omega))
  rw [card_midMultiples hd]
  have har : 0 < (a:ℝ) := by exact_mod_cast ha
  have hlr : (D:ℝ) ≤ 6 * a * ((q-q/2:ℕ):ℝ) := by exact_mod_cast hl
  have hur : 8 * (a:ℝ) * ((q-q/2:ℕ):ℝ) ≤ 3 * D := by exact_mod_cast hu
  change (D:ℝ) / a / 6 ≤ ((q-q/2:ℕ):ℝ) ∧ ((q-q/2:ℕ):ℝ) ≤ 3 * ((D:ℝ) / a) / 8
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

private theorem inter_midMultiples {D t s r : ℕ} (ht : 0 < t) (hD : 0 < D)
    (hs : s.Prime) (hr : r.Prime) (hne : s ≠ r) :
    ((midMultiples D (2*(s*t)) ∩ midMultiples D (2*(r*t))).card : ℝ) ≤
      (D / ((s:ℝ)*t)) * (D / ((r:ℝ)*t)) / (2 * (D / (t:ℝ))) := by
  have hs0 := hs.pos
  have hr0 := hr.pos
  let d := 2*t*(s*r)
  have hd : 0 < d := by unfold d; positivity
  have hsub : midMultiples D (2*(s*t)) ∩ midMultiples D (2*(r*t)) ⊆ midMultiples D d := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hn
    obtain ⟨ha,hb,hc⟩ := (mem_midMultiples hD (by positivity)).mp h₁
    have he := ((mem_midMultiples hD (by positivity)).mp h₂).1
    rw [show 2*(s*t) = 2*t*s by ring] at ha
    rw [show 2*(r*t) = 2*t*r by ring] at he
    obtain ⟨k,rfl⟩ := (dvd_mul_right (2*t) s).trans ha
    apply (mem_midMultiples hD hd).mpr
    refine ⟨?_, hb, hc⟩
    have hiff := @Nat.mul_dvd_mul_iff_left (2*t) s k (by positivity)
    exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2*t)).mpr
      (((Nat.coprime_primes hs hr).mpr hne).mul_dvd_of_dvd_of_dvd (hiff.mp ha)
        ((Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2*t)).mp he))
  have hcount : (midMultiples D d).card * d ≤ D := by
    rw [card_midMultiples hd]
    exact (Nat.mul_le_mul_right d (Nat.sub_le _ _)).trans
      ((Nat.div_mul_le_self _ _).trans (by omega))
  have hc := (Nat.mul_le_mul_right d (card_le_card hsub)).trans hcount
  apply le_trans _ (le_of_eq (show (D:ℝ)/d =
      (D / ((s:ℝ)*t)) * (D / ((r:ℝ)*t)) / (2 * (D / (t:ℝ))) by
    unfold d
    push_cast
    field_simp))
  apply (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mpr
  exact_mod_cast hc

/-- Convert first and second moment bounds on a finite family to an
estimate of the size of an ambient set containing it. -/
private theorem family_bound (S F : Finset ℕ) (G : ℕ → Finset ℕ) (w : ℕ → ℝ)
    {H : ℝ} (hh : 0 < H)
    (hw : ∀ s ∈ S, 0 < w s)
    (sub : ∀ s ∈ S, G s ⊆ F)
    (hc : ∀ s ∈ S, w s / 6 ≤ ((G s).card : ℝ) ∧ ((G s).card : ℝ) ≤ 3*w s/8)
    (hi : ∀ s ∈ S, ∀ r ∈ S, s ≠ r →
      ((G s ∩ G r).card : ℝ) ≤ w s * w r / (2*H)) :
    min (∑ s ∈ S, w s) H ≤ 32 * (F.card : ℝ) := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · apply (min_le_left _ _).trans
    rw [hS, sum_empty]
    positivity
  let b (s n : ℕ) : ℝ := if n ∈ G s then 1 else 0
  let m (n : ℕ) := ∑ s ∈ S, b s n
  have one (s : ℕ) (hs : s ∈ S) : (∑ n ∈ F, b s n) = ((G s).card : ℝ) := by
    unfold b
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (sub s hs)]
  have two (s r : ℕ) (hs : s ∈ S) :
      (∑ n ∈ F, b s n * b r n) = ((G s ∩ G r).card : ℝ) := by
    have hsub : (G s ∩ G r) ⊆ F :=
      fun _ hn => sub s hs (mem_inter.mp hn).1
    calc
      _ = ∑ n ∈ F, (if n ∈ G s ∩ G r then (1:ℝ) else 0) := by
        apply sum_congr rfl
        intro n _
        unfold b
        by_cases ha : n ∈ G s <;> by_cases hb : n ∈ G r <;> simp [ha,hb]
      _ = _ := by rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub]
  apply union_count_sharp F m (sum_pos hw hS) hh
  · unfold m
    rw [sum_div, sum_comm (s := F) (t := S)]
    apply sum_le_sum
    intro s hs
    rw [one s hs]
    exact (hc s hs).1
  · calc
      _ = ∑ s ∈ S, ∑ r ∈ S, ((G s ∩ G r).card : ℝ) := by
        unfold m
        simp_rw [pow_two, sum_mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro s hs
        rw [sum_comm]
        exact sum_congr rfl (fun r _ => two s r hs)
      _ ≤ ∑ s ∈ S, ∑ r ∈ S,
          ((if s = r then 3*w s/8 else 0) + w s * w r / (2*H)) := by
        apply sum_le_sum
        intro s hs
        apply sum_le_sum
        intro r hr
        by_cases h : s = r
        · subst r
          rw [if_pos rfl, inter_self]
          have hw' := hw s hs
          exact (hc s hs).2.trans (le_add_of_nonneg_right (by positivity))
        · rw [if_neg h, zero_add]
          exact hi s hs r hr h
      _ = ∑ s ∈ S, (3*w s/8 + ∑ r ∈ S, w s * w r / (2*H)) := by
        apply sum_congr rfl
        intro s hs
        rw [sum_add_distrib, sum_ite_eq _ s (fun _ => 3*w s/8), if_pos hs]
      _ = _ := by
        rw [sum_add_distrib, mul_sum, sum_div, pow_two, sum_mul_sum, sum_div]
        simp_rw [sum_div]

/-- Each s in S forces the multiples of 2st in [D/2, D) into F.
Coprimality of distinct primes gives a lower bound for the union. -/
theorem forced_union (S F : Finset ℕ) {t D : ℕ} (ht : 0 < t) (hD : 0 < D)
    (hs : ∀ s ∈ S, s.Prime ∧ 8*(s*t) ≤ D)
    (hF : ∀ s ∈ S, ∀ n : ℕ, 2*(s*t) ∣ n → D ≤ 2*n → n < D → n ∈ F) :
    min (∑ s ∈ S, (D : ℝ) / ((s:ℝ)*t)) ((D:ℝ)/t) ≤ 32 * (F.card : ℝ) := by
  apply family_bound S F (fun s => midMultiples D (2*(s*t)))
    (fun s => (D:ℝ) / ((s:ℝ)*t)) (by positivity)
  · intro s h
    have := (hs s h).1.pos
    positivity
  · intro s h n hn
    have := (hs s h).1.pos
    obtain ⟨ha,hb,hc⟩ := (mem_midMultiples hD (by positivity)).mp hn
    exact hF s h n ha hb hc
  · intro s h
    simpa only [Nat.cast_mul] using
      bounds_midMultiples (Nat.mul_pos (hs s h).1.pos ht) (hs s h).2
  · intro s h r k hn
    exact inter_midMultiples ht hD (hs s h).1 (hs r k).1 hn

end Triangle.Counting

namespace Triangle.Counting
open Finset

/-- There are at most five prime divisors above √L when 0 < n ≤ L³. -/
theorem at_most_five {L n : ℕ} (hL : 0 < L) (hn : 0 < n) (hb : n ≤ L^3)
    (T : Finset ℕ) (ht : ∀ p ∈ T, p.Prime ∧ L < p^2 ∧ p ∣ n) : T.card ≤ 5 := by
  by_contra! h
  have hs : T ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hp',_,hd⟩ := ht p hp
    exact Nat.mem_primeFactors.mpr ⟨hp',hd,hn.ne'⟩
  have hp : (∏ p ∈ T, p) ≤ n := Nat.le_of_dvd hn
    ((prod_dvd_prod_of_subset T n.primeFactors (fun p => p) hs).trans
      (Nat.prod_primeFactors_dvd n))
  have hlt : (∏ _p ∈ T, L) < ∏ p ∈ T, p^2 :=
    prod_lt_prod_of_nonempty (fun _ _ => hL) (fun p hmem => (ht p hmem).2.1)
      (card_pos.mp (by omega))
  rw [prod_const, prod_pow] at hlt
  have hi := Nat.pow_le_pow_left (hp.trans hb) 2
  rw [← pow_mul] at hi
  exact hlt.not_ge (hi.trans (Nat.pow_le_pow_right hL (by omega)))

/-- An even number in a half-open interval for the larger prime t.
The index is a pair consisting of the dyadic level and t. -/
def paid (B : ℕ) (k : ℕ × ℕ) (n : ℕ) : Prop :=
  B*2^(k.1-1) ≤ 2*n ∧ n < B*2^(k.1-1) ∧ k.2 ∣ n

instance paidDecidable (B : ℕ) (k : ℕ × ℕ) (n : ℕ) : Decidable (paid B k n) := by
  unfold paid
  infer_instance

private theorem ordered_intervals {B n : ℕ} {k l : ℕ × ℕ}
    (hl : 0 < l.1) (hkn : paid B k n) (hln : paid B l n) : k.1 ≤ l.1 := by
  by_contra! h
  unfold paid at hkn hln
  have hex : l.1 - 1 + 1 ≤ k.1 - 1 := by omega
  have he := Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide : 0 < 2) hex)
  rw [pow_succ, ← mul_assoc] at he
  omega

/-- Count memberships by the even number, then by its large prime divisors. -/
theorem paid_overlap {B L : ℕ} (hL : 0 < L) (K : Finset (ℕ × ℕ)) (E : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k.1 ∧ k.2.Prime ∧ L < k.2^2)
    (hE : ∀ n ∈ E, 0 < n ∧ n ≤ L^3) :
    (∑ k ∈ K, (E.filter (paid B k)).card) ≤ 5 * E.card := by
  have hc (n : ℕ) (hn : n ∈ E) : (K.filter (fun k => paid B k n)).card ≤ 5 := by
    let T := K.filter (fun k => paid B k n)
    have hinj : Set.InjOn Prod.snd (↑T : Set (ℕ × ℕ)) := by
      intro k hk l hl he
      obtain ⟨hk,hkn⟩ := mem_filter.mp hk
      obtain ⟨hl,hln⟩ := mem_filter.mp hl
      exact Prod.ext (le_antisymm
        (ordered_intervals (hK l hl).1 hkn hln)
        (ordered_intervals (hK k hk).1 hln hkn)) he
    change T.card ≤ 5
    rw [← card_image_of_injOn hinj]
    refine at_most_five hL (hE n hn).1 (hE n hn).2 _ ?_
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    obtain ⟨hk,hkn⟩ := mem_filter.mp hk
    exact ⟨(hK k hk).2.1,(hK k hk).2.2,hkn.2.2⟩
  calc
    _ = ∑ k ∈ K, ∑ n ∈ E, if paid B k n then 1 else 0 := by simp only [sum_boole, Nat.cast_id]
    _ = ∑ n ∈ E, ∑ k ∈ K, if paid B k n then 1 else 0 := sum_comm
    _ = ∑ n ∈ E, (K.filter (fun k => paid B k n)).card := by simp only [sum_boole, Nat.cast_id]
    _ ≤ ∑ _n ∈ E, 5 := sum_le_sum hc
    _ = _ := by simp [mul_comm]

end Triangle.Counting

namespace Triangle.Counting
open Finset

/-- Fix the level and the larger prime. Greedy minimality forces all
the smaller compatible even numbers in the preceding interval. -/
private theorem one_group {L : ℕ} (hL : 2 ≤ L) (X V : Finset ℕ)
    (u s : ℕ → ℕ) (k : ℕ × ℕ) (ht : 0 < k.2) (hi : Set.InjOn u (↑X : Set ℕ))
    (hx : ∀ x ∈ X, 8*L^2 < x ∧ level (8*L^2) x = k.1 ∧ 0 < u x ∧
      (s x).Prime ∧ s x < k.2 ∧ k.2 ≤ L ∧ s x * k.2 ∣ u x ∧
      ∀ w : ℕ, 0 < w → s x*k.2 ∣ w → w < x → w ∈ V) :
    (∑ x ∈ X, weight (8*L^2) u x) ≤
      128 * ((V.filter (fun n => 2 ∣ n)).filter (paid (8*L^2) k)).card := by
  let B := 8*L^2
  let D := B*2^(k.1-1)
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  let F := (V.filter (fun n => 2 ∣ n)).filter (paid B k)
  have hweight := weight_group X u s (B := B) (j := k.1) hB ht hi (by
    intro x h
    obtain ⟨hl,hj,hu,hp,_,_,hd,_⟩ := hx x h
    exact ⟨hl,hj,hu,hp.pos,hd⟩)
  have hs (p : ℕ) (hp : p ∈ X.image s) : p.Prime ∧ 8*(p*k.2) ≤ D := by
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hp
    obtain ⟨_,_,_,hpr,hlt,hle,_⟩ := hx x hx'
    refine ⟨hpr, ?_⟩
    have haux : s x*k.2 ≤ L^2 := by
      rw [sq]
      exact Nat.mul_le_mul (hlt.le.trans hle) hle
    exact (Nat.mul_le_mul_left 8 haux).trans (Nat.le_mul_of_pos_right B (by positivity))
  have hf (p : ℕ) (hp : p ∈ X.image s) (w : ℕ) (hd : 2*(p*k.2) ∣ w)
      (hm : D ≤ 2*w) (hw : w < D) : w ∈ F := by
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hp
    obtain ⟨hl,hj,_,_,_,_,_,hforce⟩ := hx x hx'
    have hd' := (dvd_mul_left (s x*k.2) 2).trans hd
    have hlower : D ≤ x := by
      unfold D
      rw [← hj]
      exact (level_spec hB hl).2.1
    have hmem := hforce w (by omega) hd' (hw.trans_le hlower)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hmem,(dvd_mul_right 2 _).trans hd⟩, ?_⟩
    exact ⟨hm, hw, (dvd_mul_left k.2 _).trans hd'⟩
  have hcount := forced_union (X.image s) F ht hD hs hf
  have habs : ((∑ x ∈ X, weight B u x : ℕ) : ℝ) ≤ 128 * (F.card : ℝ) := by
    have hk := hweight.trans (mul_le_mul_of_nonneg_left hcount (by norm_num : (0:ℝ) ≤ 4))
    linarith
  exact_mod_cast habs

/-- Add the estimates over the groups. Each even entry is used at most
five times. Small entries are counted separately. -/
theorem count_all {L : ℕ} (hL : 2 ≤ L) (V : Finset ℕ) (u : ℕ → ℕ)
    (hv : ∀ x ∈ V, 1 < x ∧ x ≤ L^3)
    (he : (V.filter (fun n => 2 ∣ n)).card ≤ 3*L^2+1)
    (hi : Set.InjOn u (↑(V.filter (fun x => 8*L^2 < x)) : Set ℕ))
    (hc : ∀ x ∈ V, 8*L^2 < x → u x ∈ V ∧
      ∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s < t ∧ t ≤ L ∧ L < t^2 ∧ s*t ∣ u x ∧
      ∀ w : ℕ, 0 < w → s*t ∣ w → w < x → w ∈ V) :
    V.card ≤ 2088*L^2 := by
  classical
  let B := 8*L^2
  let X := V.filter (fun x => B < x)
  let E := V.filter (fun n => 2 ∣ n)
  have hB : 0 < B := by unfold B; positivity
  have hx (x : ℕ) (h : x ∈ X) := hc x (mem_filter.mp h).1 (mem_filter.mp h).2
  have hu (x : ℕ) (h : x ∈ X) : 0 < u x := Nat.one_pos.trans (hv _ (hx x h).1).1
  have hdata (x : ℕ) (h : x ∈ X) := (hx x h).2
  choose! s t hst using hdata
  let key (x : ℕ) := (level B x, t x)
  let K := X.image key
  have hK (k : ℕ × ℕ) (hk : k ∈ K) : 0 < k.1 ∧ k.2.Prime ∧ L < k.2^2 := by
    obtain ⟨x,h,rfl⟩ := mem_image.mp hk
    obtain ⟨_,ht,_,_,hg,_⟩ := hst x h
    exact ⟨(level_spec hB (mem_filter.mp h).2).1,ht,hg⟩
  have hE (n : ℕ) (hn : n ∈ E) : 0 < n ∧ n ≤ L^3 := by
    obtain ⟨h1,h2⟩ := hv n (mem_filter.mp hn).1
    exact ⟨by omega,h2⟩
  have hsum : X.card ≤ 128 * (5 * E.card) := by
    have hh := paid_overlap (B := B) (by omega : 0 < L) K E hK hE
    calc
      X.card ≤ ∑ x ∈ X, weight B u x := sum_weight V B u hi (fun x h h' => (hc x h h').1)
      _ = ∑ k ∈ K, ∑ x ∈ X with key x = k, weight B u x :=
        (sum_fiberwise_of_maps_to (s := X) (t := K) (g := key)
          (fun _ h => mem_image_of_mem key h) (weight B u)).symm
      _ ≤ ∑ k ∈ K, 128 * (E.filter (paid B k)).card := by
        refine sum_le_sum ?_
        intro k hk
        refine one_group hL _ V u s k (hK k hk).2.1.pos ?_ ?_
        · exact hi.mono (fun _ h => (mem_filter.mp h).1)
        intro x h
        obtain ⟨hX,heq⟩ := mem_filter.mp h
        subst k
        obtain ⟨hp,_,h1,h2,_,hd,hf⟩ := hst x hX
        exact ⟨(mem_filter.mp hX).2,rfl,hu x hX,hp,h1,h2,hd,hf⟩
      _ ≤ 128 * (5 * E.card) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hh
  have hsmall : (V.filter (fun x => ¬B < x)).card ≤ B := by
    have hsub : V.filter (fun x => ¬B < x) ⊆ Icc 1 B := by
      intro x h
      obtain ⟨hx',hb⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨(hv x hx').1.le,le_of_not_gt hb⟩
    simpa using card_le_card hsub
  have hsplit := card_filter_add_card_filter_not (s := V) (fun x => B < x)
  change X.card + _ = _ at hsplit
  change E.card ≤ _ at he
  have hsq := Nat.pow_le_pow_left hL 2
  unfold B at hsmall hsplit
  omega

end Triangle.Counting

namespace Triangle

/-- If a length-L progression is missing, there can be at most 2088 L² cells. -/
theorem prefix_limit {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {N L : ℕ} (hL : 2 ≤ L) (hn : ¬ ∃ b, 1 < b ∧ b ≤ L^2 ∧ Run a N L b) :
    N ≤ 2088 * L^2 := by
  obtain ⟨V,u,hN,hv,he,hi,hc⟩ := geometry h hL hn
  exact hN ▸ Counting.count_all hL V u hv he hi hc

/-- The first 2100 L² entries contain b, 2b, ..., Lb in some order,
with 2 ≤ b ≤ L². No consecutiveness is asserted. -/
theorem quadratic_dilation {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {L : ℕ} (hL : 2 ≤ L) :
    ∃ b : ℕ, 1 < b ∧ b ≤ L^2 ∧ Run a (2100*L^2) L b := by
  by_contra hn
  have hlimit := prefix_limit h hL hn
  have := Nat.pow_le_pow_left hL 2
  omega

/-- For small L the earlier cubic estimate can be stronger. -/
theorem best_dilation {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {L : ℕ} (hL : 2 ≤ L) :
    ∃ b : ℕ, 1 < b ∧ b ≤ L^2 ∧ Run a (min (L^3) (2100*L^2)) L b := by
  rcases le_total (L^3) (2100*L^2) with hl | hr
  · rw [min_eq_left hl]
    exact dilation h hL
  · rw [min_eq_right hr]
    exact quadratic_dilation h hL

/-- K distinct multiples of m, in a progression, in a quadratic prefix. -/
theorem quadratic_multiples {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {m K : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ K) :
    ∃ d : ℕ, 0 < d ∧ m ∣ d ∧ d ≤ m * (m*K)^2 ∧
      Run a (min ((m*K)^3) (2100*(m*K)^2)) K d := by
  obtain ⟨b,hb,hbd,run⟩ := best_dilation h (hm.trans (Nat.le_mul_of_pos_right m hk))
  refine ⟨m*b, by positivity, dvd_mul_right _ _, Nat.mul_le_mul_left _ hbd, ?_⟩
  intro i hi hiK
  obtain ⟨s,t,hn,ht,he⟩ := run (m*i) (show 0 < m*i by positivity) (Nat.mul_le_mul_left _ hiK)
  exact ⟨s,t,hn,ht,by rw [he]; ring⟩

end Triangle
-- END QUADRATIC PROOF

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

/-- Apply the bound to the greedy array supplied by the merged R1 proof. -/
theorem quadratic_progressions_in_triangle :
    ∃ a : ℕ → ℕ → ℕ, Greedy a ∧
      ∀ L : ℕ, 2 ≤ L → ∃ b : ℕ, 1 < b ∧ b ≤ L^2 ∧
        Run a (min (L^3) (2100*L^2)) L b := by
  obtain ⟨a,h0,hg⟩ := OMA.R_oeis_a394409_R1.exists_greedy
  have h : Greedy a := ⟨h0,hg⟩
  exact ⟨a,h,fun _ hL => best_dilation h hL⟩

end Triangle

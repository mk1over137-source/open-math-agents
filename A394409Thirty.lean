import Mathlib

/-!
# Every positive multiple of 30 occurs in A394409

Source: https://oeis.org/A394409 (Scott R. Shannon).
Lean proof by ava (@mk1over137-source) with Codex assistance.
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Triangle.multiples_of_thirty proves exact occurrence, including 30 itself.
Triangle.eventually_thirty gives the first floor(N/3600) multiples by slot N
for all sufficiently large N, counting slots from one in this description.
Triangle.fixed_pair gives a single step in {6,10,15} all of whose multiples
occur. The conjecture for every integer greater than one remains open.

The definitions are from Alienchisel (statement blob
c4e41796582b4b96462ecce3b81cc560753da8d3). The ordering lemma and the
existence proof are from survexman, reduction R1, PR #155742, blob
f2fc65a571a9b806118c888252a2a0d9734085ab. Earlier observations on first
primes and progressions were made by nixhound (#1014945). Zebramaster's
notes #1330203 and #1334935 include the second-child observation,
the shared prime above a cell, and the obstruction by coprime neighbors.
This also builds on our earlier notes #2746396 and #2758089.
https://lefttosolve.com/api/desk/board?problem=oeis-a394409

Proof outline
1. Each earlier cell coprime to 30 blocks at most three positions.
   Thirteen disjoint gcd classes suffice to bound the number of blockers.
2. Choose a divisor of the near upper neighbor covering all predecessors.
   Counting forced multiples controls logarithmic growth on these edges,
   hence also the total downward variation by cancellation.
3. If the near upper neighbor has only large prime factors, outside a
   sparse exceptional set it must be a product of two distinct primes.
   This propagates locally. Alternating the row directions forbids such
   a patch. Consequently for each M a fixed C bounds all but N/M
   entries by C*N on sufficiently long prefixes.
4. Swap prime divisors in matched pairs. At most three primes must be
   protected at each step. Second moments on the bounded interval
   give the thirteen comparisons, which force all multiples of 30.

To reuse with the project's definitions, import Mathlib and
OMAStatements.S_oeis_a394409 and take the THIRTY PROOF section.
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

-- BEGIN THIRTY PROOF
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

-- Earlier order lemma from survexman, R1 PR #155742.
namespace OMA.R_oeis_a394409_R1
open OMA.S_oeis_a394409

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

end OMA.R_oeis_a394409_R1

/-!
## A conditional reduction for a fixed step in A394409

If the positive powers of any fixed d > 1 occur, then all the multiples
of one fixed divisor of d occur. The divisor is a prime or a product of
two distinct primes. Below we apply this to d = 30.
-/
namespace Triangle
open OMA.S_oeis_a394409

private def secondCol (r c : ℕ) := if (r+1) % 2 = 1 then c+1 else c
private def firstCol (r c : ℕ) := if (r+1) % 2 = 1 then c else c+1

private theorem second_valid {r c : ℕ} (hc : c ≤ r) : secondCol r c ≤ r+1 := by
  unfold secondCol
  split <;> omega

private theorem child_cell_unique {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {r c s d : ℕ} (hc : c ≤ r) (hd : d ≤ s)
    (he : a (r+1) (secondCol r c) = a (s+1) (secondCol s d)) :
    r = s ∧ c = d := by
  have h₁ : ¬Earlier (r+1) (secondCol r c) (s+1) (secondCol s d) :=
    fun he' => (h.2 _ _ (Nat.succ_pos r) (second_valid hc)).1.2.1
      _ _ (second_valid hd) he' he.symm
  have h₂ : ¬Earlier (s+1) (secondCol s d) (r+1) (secondCol r c) :=
    fun he' => (h.2 _ _ (Nat.succ_pos s) (second_valid hd)).1.2.1
      _ _ (second_valid hc) he' he
  unfold Earlier at h₁ h₂
  have hrs : r = s := by omega
  subst s
  unfold secondCol at h₁ h₂
  split_ifs at * <;> omega

private theorem child_upper_prime {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {r c : ℕ} (hc : c ≤ r) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a r c ∧ ∀ j : ℕ, j ≤ r →
      (j = secondCol r c ∨ j+1 = secondCol r c) → p ∣ a r j := by
  by_cases hex : ∃ j : ℕ, j ≤ r ∧ (j = secondCol r c ∨ j+1 = secondCol r c) ∧ j ≠ c
  · obtain ⟨j,hj,had,hn⟩ := hex
    have hadj : j+1 = c ∨ c+1 = j := by
      unfold secondCol at had
      split at had <;> omega
    have hr : 0 < r := by omega
    have hg : 1 < Nat.gcd (a r c) (a r j) := by
      by_cases he : Earlier r c r j
      · exact (h.2 _ _ hr hc).1.2.2 _ _ hj he (Or.inr ⟨rfl, hadj⟩)
      · have he' : Earlier r j r c := by
          unfold Earlier at *
          split_ifs at * <;> omega
        rw [Nat.gcd_comm]
        exact (h.2 _ _ hr hj).1.2.2 _ _ hc he' (Or.inr ⟨rfl, Or.symm hadj⟩)
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
    have hpc := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpj := hpd.trans (Nat.gcd_dvd_right _ _)
    refine ⟨p,hp,hpc,?_⟩
    intro k _ hk
    have hk' : k = c ∨ k = j := by
      unfold secondCol at had hk
      split_ifs at * <;> omega
    rcases hk' with rfl | rfl
    · exact hpc
    · exact hpj
  · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (valid h hc))
    refine ⟨p,hp,hpd,?_⟩
    intro j hj had
    rw [show j = c by by_contra hn; exact hex ⟨j,hj,had,hn⟩]
    exact hpd

private theorem child_cover {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {r c d k : ℕ} (hc : c ≤ r) (hv : a r c = d ^ k) :
    ∃ e : ℕ, e ∣ d ∧ (e.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ e = p*q) ∧
      ∀ w : ℕ, 0 < w → e ∣ w → w < a (r+1) (secondCol r c) →
        ∃ s j : ℕ, j ≤ s ∧ a s j = w := by
  have hfirst : firstCol r c ≤ r+1 := by
    unfold firstCol
    split <;> omega
  have hside : 1 < Nat.gcd (a (r+1) (firstCol r c)) (a r c) := by
    apply (h.2 _ _ (Nat.succ_pos r) hfirst).1.2.2 _ _ hc (Or.inl (by omega))
    exact Or.inl ⟨rfl, by unfold firstCol; split <;> omega⟩
  obtain ⟨p,hp,hps⟩ := Nat.exists_prime_and_dvd (ne_of_gt hside)
  have hpfirst := hps.trans (Nat.gcd_dvd_left _ _)
  have hpc := hps.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨q,hq,hqc,hup⟩ := child_upper_prime h hc
  rw [hv] at hpc hqc
  refine ⟨Nat.lcm p q, Nat.lcm_dvd (hp.dvd_of_dvd_pow hpc) (hq.dvd_of_dvd_pow hqc), ?_, ?_⟩
  · by_cases he : p = q
    · subst q
      rw [Nat.lcm_self]
      exact Or.inl hp
    · exact Or.inr ⟨p,q,hp,hq,he,((Nat.coprime_primes hp hq).mpr he).lcm_eq_mul⟩
  · intro w hw hew hwlt
    by_contra missing
    apply hwlt.not_ge
    apply (h.2 _ _ (Nat.succ_pos r) (second_valid hc)).2
    refine ⟨hw, ?_, ?_⟩
    · intro s j hj _ heq
      exact missing ⟨s,j,hj,heq⟩
    · intro s j hj he hn
      rcases hn with ⟨hs,hj'⟩ | ⟨hs,hj'⟩
      · have hsr : s = r := by omega
        subst s
        exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw)
          (Nat.dvd_gcd ((Nat.dvd_lcm_right p q).trans hew) (hup j hj hj')))
      · subst s
        have hjf : j = firstCol r c := by
          unfold Earlier secondCol at he
          unfold secondCol at hj'
          unfold firstCol
          split_ifs at * <;> omega
        rw [hjf]
        exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw)
          (Nat.dvd_gcd ((Nat.dvd_lcm_left p q).trans hew) hpfirst))

/-- Any one fixed family of powers yields a fixed prime or a fixed
two-prime product whose positive multiples all occur. -/
theorem two_prime_step {a : ℕ → ℕ → ℕ} (h : Greedy a) {d : ℕ} (hd : 1 < d)
    (powers : ∀ k : ℕ, ∃ r c : ℕ, c ≤ r ∧ a r c = d ^ (k+1)) :
    ∃ e : ℕ, e ∣ d ∧ (e.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ e = p*q) ∧
      ∀ w : ℕ, 0 < w → e ∣ w → ∃ s j : ℕ, j ≤ s ∧ a s j = w := by
  classical
  choose R C hC hvalue using powers
  let X (k : ℕ) := a (R k+1) (secondCol (R k) (C k))
  have hi : Function.Injective X := by
    intro i j hij
    obtain ⟨hr,hc⟩ := child_cell_unique h (hC i) (hC j) hij
    have hp := hvalue i
    rw [hr,hc,hvalue j] at hp
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact False.elim ((Nat.pow_lt_pow_right hd (Nat.succ_lt_succ hlt)).ne hp.symm)
    · exact heq
    · exact False.elim ((Nat.pow_lt_pow_right hd (Nat.succ_lt_succ hgt)).ne hp)
  by_contra miss
  have bounded (e : ℕ) : ∃ b : ℕ, e ∣ d →
      (e.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ e = p*q) →
      0 < b ∧ e ∣ b ∧ ¬ ∃ s j : ℕ, j ≤ s ∧ a s j = b := by
    by_cases he : e ∣ d ∧ (e.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ e = p*q)
    · have hm : ¬ ∀ w : ℕ, 0 < w → e ∣ w → ∃ s j : ℕ, j ≤ s ∧ a s j = w :=
        fun hall => miss ⟨e, he.1, he.2, hall⟩
      obtain ⟨w, hw⟩ := not_forall.mp hm
      obtain ⟨hp, hw⟩ := Classical.not_imp.mp hw
      obtain ⟨hdw, hv⟩ := Classical.not_imp.mp hw
      exact ⟨w, fun _ _ => ⟨hp,hdw,hv⟩⟩
    · exact ⟨0, fun hed hp => False.elim (he ⟨hed,hp⟩)⟩
  choose B hB using bounded
  obtain ⟨_, ⟨k,rfl⟩, hlarge⟩ := (Set.infinite_range_of_injective hi).exists_gt
    ((Finset.range (d+1)).sup B)
  obtain ⟨e, he, shape, forced⟩ := child_cover h (hC k) (hvalue k)
  obtain ⟨hb, heb, habs⟩ := hB e he shape
  have hm : e ∈ Finset.range (d+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by omega : 0 < d) he))
  exact habs (forced (B e) hb heb ((Finset.le_sup (f := B) hm).trans_lt hlarge))

end Triangle

namespace Triangle

private theorem primes_of_thirty (p : ℕ) (hp : p.Prime) (hd : p ∣ 30) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  rw [show 30 = 2*(3*5) by decide] at hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h)
  rcases hp.dvd_mul.mp h with h | h
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h))

/-- A conditional consequence of the powers of 30 in the greedy triangle.
The same d works for every multiple. The argument does not select which d. -/
theorem one_of_three {a : ℕ → ℕ → ℕ} (h : Greedy a)
    (h30 : ∀ k : ℕ, ∃ r c : ℕ, c ≤ r ∧ a r c = 30 ^ (k+1)) :
    ∃ d : ℕ, (d = 6 ∨ d = 10 ∨ d = 15) ∧
      ∀ w : ℕ, 0 < w → d ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w := by
  obtain ⟨e, hd, hp, hall⟩ := two_prime_step h (by decide : 1 < 30) h30
  have hdiv : e ∣ 6 ∨ e ∣ 10 ∨ e ∣ 15 := by
    rcases hp with hp | ⟨p,q,hp,hq,hne,rfl⟩
    · rcases primes_of_thirty e hp hd with rfl|rfl|rfl <;> decide
    · have hp' := primes_of_thirty p hp ((dvd_mul_right p q).trans hd)
      have hq' := primes_of_thirty q hq ((dvd_mul_left q p).trans hd)
      rcases hp' with rfl|rfl|rfl <;> rcases hq' with rfl|rfl|rfl <;>
        first | contradiction | decide
  rcases hdiv with h6|h10|h15
  · exact ⟨6, .inl rfl, fun w hw hdw => hall w hw (h6.trans hdw)⟩
  · exact ⟨10, .inr (.inl rfl), fun w hw hdw => hall w hw (h10.trans hdw)⟩
  · exact ⟨15, .inr (.inr rfl), fun w hw hdw => hall w hw (h15.trans hdw)⟩

end Triangle

/-!
# A finite criterion for exact values of A394409

A cell coprime to m can obstruct at most three future choices of a
multiple of m. These results assume only the greedy rule. The count estimate for m = 30 is proved below.
-/
namespace Triangle.Exact
open Finset OMA.S_oeis_a394409

/-- Cells in the first N positions, allowing a partially filled final row. -/
def cells (N : ℕ) : Finset (ℕ × ℕ) :=
  ((range N) ×ˢ (range N)).filter (fun p => p.2 ≤ p.1 ∧ slot p.1 p.2 < N)

theorem mem_cells {r c N : ℕ} :
    (r,c) ∈ cells N ↔ c ≤ r ∧ slot r c < N := by
  have hb : r ≤ before r := by
    induction r with
    | zero => omega
    | succ i ih => rw [before_succ]; omega
  have hs : r ≤ slot r c := hb.trans (Nat.le_add_right _ _)
  simp only [cells, mem_filter, mem_product, mem_range]
  omega

theorem card_cells (N : ℕ) : (cells N).card = N := by
  refine Eq.trans ?_ (card_range N)
  apply card_bij (fun p _ => slot p.1 p.2)
  · rintro ⟨r,c⟩ hp
    exact mem_range.mpr (mem_cells.mp hp).2
  · rintro ⟨r,c⟩ hp ⟨s,d⟩ hq heq
    change slot r c = slot s d at heq
    have h₁ : ¬ Earlier r c s d := fun h =>
      heq.not_gt (earlier_slot (mem_cells.mp hq).1 h)
    have h₂ : ¬ Earlier s d r c := fun h =>
      heq.not_lt (earlier_slot (mem_cells.mp hp).1 h)
    obtain ⟨rfl,rfl⟩ := OMA.R_oeis_a394409_R1.earlier_antisymm h₁ h₂
    rfl
  · intro i hi
    obtain ⟨r,c,hc,heq⟩ := slot_covered i
    exact ⟨(r,c), mem_cells.mpr ⟨hc, heq.trans_lt (mem_range.mp hi)⟩, heq⟩

/-- G_m(N), the number of entries coprime to m through position N. -/
def coprimeCount (a : ℕ → ℕ → ℕ) (m N : ℕ) : ℕ :=
  ((cells N).filter (fun p => Nat.Coprime m (a p.1 p.2))).card

private def child0 (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1,p.2)
private def child1 (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1,p.2 + 1)
private def sideways (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1, if p.1 % 2 = 1 then p.2 + 1 else p.2 - 1)

private def successors (B : Finset (ℕ × ℕ)) :=
  B.image child0 ∪ B.image child1 ∪ B.image sideways

private theorem card_successors (B : Finset (ℕ × ℕ)) :
    (successors B).card ≤ 3 * B.card := by
  unfold successors
  calc
    _ ≤ (B.image child0 ∪ B.image child1).card + (B.image sideways).card := card_union_le _ _
    _ ≤ (B.image child0).card + (B.image child1).card + (B.image sideways).card :=
      Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ B.card + B.card + B.card :=
      Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) card_image_le
    _ = _ := by omega

private theorem mem_successors {B : Finset (ℕ × ℕ)} {r c s d : ℕ}
    (hb : (s,d) ∈ B) (he : Earlier r c s d) (hn : UpperOrSideNeighbor r c s d) :
    (r,c) ∈ successors B := by
  unfold successors
  rcases hn with ⟨hr, hc|hc⟩ | ⟨hr, hc⟩
  · exact mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨(s,d), hb, Prod.ext hr hc⟩))
  · exact mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(s,d), hb, Prod.ext hr hc⟩))
  · subst s
    apply mem_union_right
    refine mem_image.mpr ⟨(r,d), hb, ?_⟩
    unfold sideways Earlier at *
    refine Prod.ext rfl ?_
    dsimp
    split_ifs at * <;> omega

private theorem card_small {a : ℕ → ℕ → ℕ} (h : Greedy a) (N w : ℕ) :
    ((cells N).filter (fun p => a p.1 p.2 ≤ w)).card ≤ w - 1 := by
  have hb : (Icc 2 w).card = w - 1 := by rw [Nat.card_Icc]; omega
  rw [← hb]
  apply card_le_card_of_injOn (fun p => a p.1 p.2)
  · rintro ⟨r,c⟩ hp
    obtain ⟨hc,hw⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨valid h (mem_cells.mp hc).1, hw⟩
  · rintro ⟨r,c⟩ hp ⟨s,d⟩ hq heq
    have hc := (mem_cells.mp (mem_filter.mp hp).1).1
    have hd := (mem_cells.mp (mem_filter.mp hq).1).1
    change a r c = a s d at heq
    have h₁ : ¬ Earlier r c s d := by
      intro he
      have hr : 0 < r := by unfold Earlier at he; split at he <;> omega
      exact (h.2 r c hr hc).1.2.1 s d hd he heq.symm
    have h₂ : ¬ Earlier s d r c := by
      intro he
      have hs : 0 < s := by unfold Earlier at he; split at he <;> omega
      exact (h.2 s d hs hd).1.2.1 r c hc he heq
    obtain ⟨rfl,rfl⟩ := OMA.R_oeis_a394409_R1.earlier_antisymm h₁ h₂
    rfl

/-- Every positive multiple w of m occurs in the first N positions
as soon as w + 3 G_m(N) < N. -/
theorem exact_in_prefix {a : ℕ → ℕ → ℕ} (h : Greedy a) {m N w : ℕ}
    (hw : 0 < w) (hm : m ∣ w) (hN : w + 3 * coprimeCount a m N < N) :
    ∃ r c : ℕ, slot r c < N ∧ c ≤ r ∧ a r c = w := by
  by_contra missing
  let B := (cells N).filter (fun p => Nat.Coprime m (a p.1 p.2))
  let L := (cells N).filter (fun p => a p.1 p.2 ≤ w)
  have hsub : cells N ⊆ ({(0,0)} : Finset (ℕ × ℕ)) ∪ L ∪ successors B := by
    rintro ⟨r,c⟩ hp
    obtain ⟨hc,hi⟩ := mem_cells.mp hp
    by_cases hr : r = 0
    · have h0 : c = 0 := by omega
      exact mem_union_left _ (mem_union_left _ (by simp [hr,h0]))
    by_cases hb : (r,c) ∈ successors B
    · exact mem_union_right _ hb
    apply mem_union_left
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨hp, (h.2 r c (by omega) hc).2 ?_⟩
    refine ⟨hw, ?_, ?_⟩
    · intro s d hd he heq
      exact missing ⟨s,d,(earlier_slot hd he).trans hi,hd,heq⟩
    · intro s d hd he hn
      have hbad : ¬ Nat.Coprime m (a s d) := by
        intro hcop
        have hprev := mem_cells.mpr ⟨hd, (earlier_slot hd he).trans hi⟩
        exact hb (mem_successors (mem_filter.mpr ⟨hprev,hcop⟩) he hn)
      rw [Nat.coprime_iff_gcd_eq_one] at hbad
      have hg := Nat.gcd_pos_of_pos_right m (show 0 < a s d from lt_trans (by decide) (valid h hd))
      have hdiv : Nat.gcd m (a s d) ∣ Nat.gcd w (a s d) :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hm) (Nat.gcd_dvd_right _ _)
      exact lt_of_lt_of_le (by omega : 1 < Nat.gcd m (a s d))
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw) hdiv)
  have hc : N ≤ 1 + (w-1) + 3 * coprimeCount a m N := by
    calc
      N = (cells N).card := (card_cells N).symm
      _ ≤ _ := card_le_card hsub
      _ ≤ (({(0,0)} : Finset (ℕ × ℕ)) ∪ L).card + (successors B).card := card_union_le _ _
      _ ≤ 1 + (w-1) + 3 * coprimeCount a m N :=
        Nat.add_le_add ((card_union_le _ _).trans
          (Nat.add_le_add (by simp) (card_small h N w))) (card_successors B)
  omega

/-- A finite sufficient condition for a simultaneous progression starting at m. -/
theorem run_in_prefix {a : ℕ → ℕ → ℕ} (h : Greedy a) {m N k : ℕ} (hm : 0 < m)
    (hN : m * k + 3 * coprimeCount a m N < N) : Run a N k m := by
  intro i hi hik
  exact exact_in_prefix h (Nat.mul_pos hm hi) (dvd_mul_right m i)
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left m hik) _) hN)

/-- If N - 3 G_m(N) is unbounded then every positive multiple of m occurs. -/
theorem all_multiples {a : ℕ → ℕ → ℕ} (h : Greedy a) {m : ℕ}
    (hcnt : ∀ w : ℕ, ∃ N, w + 3 * coprimeCount a m N < N) :
    ∀ w : ℕ, 0 < w → m ∣ w → ∃ r c, c ≤ r ∧ a r c = w := by
  intro w hw hm
  obtain ⟨N,hN⟩ := hcnt w
  obtain ⟨r,c,_,hc,heq⟩ := exact_in_prefix h hw hm hN
  exact ⟨r,c,hc,heq⟩

end Triangle.Exact

/-!
# A finite family of sufficient comparisons for A394409

The 13 counts use a single gcd against 720. Their lower bounds are
proved later. This result concerns multiples of 30.
-/

namespace Triangle.Exact
open Finset

def labels30 : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 15, 16, 18}

def classCount (a : ℕ → ℕ → ℕ) (N d : ℕ) : ℕ :=
  ((cells N).filter (fun p => Nat.gcd (a p.1 p.2) 720 = d)).card

/-- A tolerance of N / 1440 per class is enough. -/
def comparisons (a : ℕ → ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ d ∈ labels30, (1440 / d) * coprimeCount a 30 N ≤ 1440 * classCount a N d + N

theorem compare_count (a : ℕ → ℕ → ℕ) {N : ℕ} (hc : comparisons a N) :
    4398 * coprimeCount a 30 N ≤ 1453 * N := by
  have hw : ∑ d ∈ labels30, 1440 / d = 4398 := by decide
  have hcard : labels30.card = 13 := by decide
  have htotal : (∑ d ∈ labels30, classCount a N d) ≤ N := by
    unfold classCount
    rw [sum_card_fiberwise_eq_card_filter (cells N) labels30
        (fun p => Nat.gcd (a p.1 p.2) 720)]
    exact (card_filter_le _ _).trans_eq (card_cells N)
  have hs := sum_le_sum hc
  rw [← sum_mul, hw, sum_add_distrib, ← mul_sum, sum_const, hcard, smul_eq_mul] at hs
  omega

/-- At any such prefix we have all the first floor(N / 3600) multiples of 30. -/
theorem thirteen_prefix {a : ℕ → ℕ → ℕ} (h : Greedy a) {N : ℕ} (hn : 0 < N)
    (hc : comparisons a N) : Run a N (N / 3600) 30 := by
  have hcnt := compare_count a hc
  apply run_in_prefix h (by decide)
  omega

/-- It suffices that the comparisons hold on an unbounded sequence of prefixes. -/
theorem thirteen_suffice {a : ℕ → ℕ → ℕ} (h : Greedy a)
    (hc : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ comparisons a N) :
    ∀ w : ℕ, 0 < w → 30 ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w := by
  apply all_multiples h
  intro w
  obtain ⟨N,hn,hcomp⟩ := hc (120*w + 1)
  have := compare_count a hcomp
  exact ⟨N, by omega⟩

end Triangle.Exact

/-! The alternating strip obstruction. An upper entry u has two successors
v, y along the strip and down one row. The child opposite u is y(v u). -/
namespace Triangle.Mesh
abbrev Pt := ℕ × ℕ

def v (p : Pt) : Pt := (p.1, if (p.1+1)%2 = 1 then p.2+1 else p.2-1)
def y (p : Pt) : Pt := (p.1+1, if (p.1+1)%2 = 1 then p.2 else p.2+1)
def x (p : Pt) : Pt := y (v p)
def val (a : ℕ → ℕ → ℕ) (p : Pt) := a p.1 p.2
def rough (K n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → K < p

variable {w : Pt → ℕ} {i : Pt}

structure Label (w : Pt → ℕ) (i : Pt) (s t : ℕ) : Prop where
  sp : s.Prime
  tp : t.Prime
  ne : s ≠ t
  eq : w i = s*t
  sy : s ∣ w (y i)
  ty : ¬ t ∣ w (y i)
  tv : t ∣ w (v i)
  sv : ¬ s ∣ w (v i)

structure Good (w : Pt → ℕ) (i : Pt) : Prop where
  labs : ∃ s t, Label w i s t
  rev : v (y (v i)) = y i
  hit : ∃ p : ℕ, p.Prime ∧ p ∣ w i ∧ p ∣ w (y (v i))
  cross : w i ≠ w (y (v i))
  side : w (y i) ≠ w (y (v i))
  below : w i ≠ w (y (y i))

noncomputable def s (w : Pt → ℕ) (i : Pt) : ℕ := by
  classical
  exact if h : Good w i then h.labs.choose else 0
noncomputable def t (w : Pt → ℕ) (i : Pt) : ℕ := by
  classical
  exact if h : Good w i then h.labs.choose_spec.choose else 0
theorem label (h : Good w i) : Label w i (s w i) (t w i) := by
  unfold s t
  rw [dif_pos h, dif_pos h]
  exact h.labs.choose_spec.choose_spec

private theorem split_prime {p a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (hd : p ∣ a*b) : p = a ∨ p = b :=
  (hp.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hp ha).mp
    (Nat.prime_dvd_prime_iff_eq hp hb).mp

private theorem parts {p : ℕ} (hp : p.Prime) (h : Good w i) (hd : p ∣ w i) :
    p = s w i ∨ p = t w i :=
  split_prime hp (label h).sp (label h).tp ((label h).eq ▸ hd)

private theorem swap {a b c d : ℕ} (h : a ≠ b) (ha : a = c ∨ a = d) (hb : b = c ∨ b = d) :
    a*b = c*d := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | rfl | exact mul_comm _ _

private theorem transition (hi : Good w i) (hv : Good w (v i))
    (hy : Good w (y i)) (hz : Good w (y (v i))) :
    s w (y (v i)) = s w (v i) ∧
    (t w i = t w (v i) → t w (y (v i)) = s w i) ∧
    (t w i ≠ t w (v i) → s w (v i) = t w i ∧ t w (y (v i)) ≠ s w i) := by
  have a := label hi
  have b := label hv
  have c := label hy
  have e := label hz
  have ef := e.tv
  rw [hi.rev] at ef
  have hbt := parts a.tp hv a.tv
  have hs := parts b.sp hz b.sy
  by_cases h : t w i = t w (v i)
  · have hnt : ¬ t w i ∣ w (y (v i)) := h.symm ▸ b.ty
    obtain ⟨p,hp,hpi,hpz⟩ := hi.hit
    have hpa : p = s w i := (parts hp hi hpi).resolve_right (fun e => hnt (e ▸ hpz))
    have hsz : s w i ∣ w (y (v i)) := hpa ▸ hpz
    have hne : s w i ≠ s w (v i) := by
      intro eq
      apply a.sv
      rw [eq,b.eq]
      exact dvd_mul_right _ _
    have hny : ¬ s w (v i) ∣ w (y i) := by
      intro hsy
      apply hi.side
      rw [c.eq,e.eq]
      exact (swap hne (parts a.sp hy a.sy) (parts b.sp hy hsy)).symm.trans
        (swap hne (parts a.sp hz hsz) hs)
    have eq := hs.resolve_right (fun eq => hny (eq.symm ▸ ef))
    have eq' := (parts a.sp hz hsz).resolve_left (fun h' => hne (h'.trans eq.symm))
    exact ⟨eq.symm,fun _ => eq'.symm,fun h' => (h' h).elim⟩
  · have hvs := (hbt.resolve_right h).symm
    have eq := hs.resolve_right (fun eq => a.ty ((hvs.symm.trans eq).symm ▸ ef))
    refine ⟨eq.symm, fun h' => (h h').elim, fun _ => ⟨hvs, ?_⟩⟩
    intro he
    apply hi.cross
    rw [a.eq,e.eq,← eq,hvs,he,mul_comm]

def patch (w : Pt → ℕ) : ℕ → Pt → Prop
  | 0, _ => True
  | n+1, i => Good w i ∧ patch w n (v i) ∧ patch w n (y i)

private theorem triple {n : ℕ} (h : patch w (n+5) i) :
    t w (v i) = t w (v (v i)) ∧ t w (y (v (v i))) ≠ t w (y (v i)) := by
  have h0 := h.1
  have h1 := h.2.1.1
  have h2 := h.2.1.2.1.1
  have ha := h.2.2.1
  have hb := h.2.1.2.2.1
  have hc := h.2.1.2.1.2.2.1
  have r0 := transition h0 h1 ha hb
  have r1 := transition h1 h2 hb hc
  have hdiff : t w (v i) = t w (v (v i)) := by
    by_contra hdiff
    obtain ⟨hs,hne⟩ := r1.2.2 hdiff
    have ht := (label hc).tv
    rw [h1.rev] at ht
    have eq := (parts (label hc).tp hb ht).resolve_left (fun e => hne (e.trans r0.1))
    have hy := h.2.1.2.1.2.2.2.2.1
    have hz := h.2.1.2.2.2.2.1
    have r2 := transition hc (by rw [h1.rev]; exact hb) hy (by rw [h1.rev]; exact hz)
    rw [h1.rev] at r2
    apply h1.below
    rw [(label h1).eq,(label hz).eq,r2.1,r2.2.1 eq,r0.1,r1.1,hs]
  exact ⟨hdiff,fun eq => (label hb).ne (r0.1.trans ((r1.2.1 hdiff).symm.trans eq))⟩

theorem no_patch (h : patch w 9 i) : False := by
  have hdiff := (triple (n := 4) h).2
  have heq := (triple (n := 0) h.2.1.2.1.2.1.2.2).1
  rw [h.2.1.2.1.1.rev,h.2.1.1.rev] at heq
  exact hdiff heq
end Triangle.Mesh

namespace Triangle.Mesh
open Finset Exact OMA.S_oeis_a394409
variable {a : ℕ → ℕ → ℕ} {N R : ℕ} {i : Pt}

def area (R : ℕ) := cells (before R)
def inner (R : ℕ) := (area R).filter (fun i => i.1+1 < R ∧ 0 < i.2 ∧ i.2 < i.1)
def vals (a : ℕ → ℕ → ℕ) (N : ℕ) := (cells N).image (val a)

theorem acard (R : ℕ) : (area R).card = before R := card_cells _
theorem size (R : ℕ) : 2 * before R = R*(R+1) := by
  induction R with
  | zero => simp [before]
  | succ r ih => rw [before_succ,mul_add,ih]; ring

theorem in_area : i ∈ area R ↔ i.2 ≤ i.1 ∧ i.1 < R := by
  rcases i with ⟨r,c⟩
  rw [area,mem_cells]
  refine ⟨fun ⟨hc,hi⟩ => ⟨hc,?_⟩,fun ⟨hc,hr⟩ => ⟨hc,(slot_bound hc).trans_le (before_mono hr)⟩⟩
  change r < R
  by_contra! h
  exact hi.not_ge ((before_mono h).trans (Nat.le_add_right _ _))

theorem inn : i ∈ inner R ↔ i.1+1 < R ∧ 0 < i.2 ∧ i.2 < i.1 := by
  rw [inner,mem_filter,in_area]
  omega

theorem inside (hi : i ∈ inner R) :
    i ∈ area R ∧ v i ∈ area R ∧ y i ∈ area R ∧ x i ∈ area R := by
  rw [inn] at hi
  simp only [in_area,x,v,y]
  split_ifs <;> omega

theorem count_boundary (R : ℕ) : (area R \ inner R).card ≤ 3*R := by
  let A := (range R).image (fun i => (i,0))
  let B := (range R).image (fun i => (i,i))
  let C := (range R).image (fun j => (R-1,j))
  have hs : area R \ inner R ⊆ (A ∪ B) ∪ C := by
    rintro ⟨r,c⟩ hg
    rw [mem_sdiff,in_area,inn] at hg
    dsimp at hg
    by_cases h0 : c = 0
    · exact mem_union_left _ (mem_union_left _
        (mem_image.mpr ⟨r,mem_range.mpr (by omega),by simp [h0]⟩))
    by_cases h1 : c = r
    · exact mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨r,mem_range.mpr (by omega),by simp [h1]⟩))
    exact mem_union_right _ (mem_image.mpr ⟨c,mem_range.mpr (by omega),Prod.ext (by dsimp; omega) rfl⟩)
  have ha : A.card ≤ R := card_image_le.trans (card_range R).le
  have hb : B.card ≤ R := card_image_le.trans (card_range R).le
  have hc : C.card ≤ R := card_image_le.trans (card_range R).le
  have := card_le_card hs
  have := card_union_le A B
  have := card_union_le (A ∪ B) C
  omega

theorem injV (R : ℕ) : Set.InjOn v (↑(inner R) : Set Pt) := by
  rintro ⟨r,c⟩ h ⟨s,d⟩ g he
  rw [mem_coe,inn] at h g
  simp only [v,Prod.mk.injEq] at he
  dsimp at h g
  simp only [Prod.mk.injEq]
  split_ifs at * <;> omega

theorem injY : Function.Injective y := by
  rintro ⟨r,c⟩ ⟨s,d⟩ he
  simp only [y,Prod.mk.injEq] at he
  simp only [Prod.mk.injEq]
  split_ifs at * <;> omega

theorem injX (R : ℕ) : Set.InjOn x (↑(inner R) : Set Pt) :=
  fun _ h _ g he => injV R h g (injY he)

theorem pos (h : Greedy a) (hi : i ∈ area R) : 1 < val a i :=
  valid h (in_area.mp hi).1

theorem val_inj (h : Greedy a) (R : ℕ) : Set.InjOn (val a) (↑(area R) : Set Pt) := by
  rintro ⟨r,c⟩ hi ⟨s,d⟩ hj he
  have hc : c ≤ r := (in_area.mp hi).1
  have hd : d ≤ s := (in_area.mp hj).1
  change a r c = a s d at he
  have h₁ : ¬ Earlier r c s d := by
    intro he'
    exact (h.2 _ _ (show 0 < r by unfold Earlier at he'; split at he' <;> omega) hc).1.2.1 s d hd he' he.symm
  have h₂ : ¬ Earlier s d r c := by
    intro he'
    exact (h.2 _ _ (show 0 < s by unfold Earlier at he'; split at he' <;> omega) hd).1.2.1 r c hc he' he
  obtain ⟨rfl,rfl⟩ := OMA.R_oeis_a394409_R1.earlier_antisymm h₁ h₂
  rfl

theorem vcard (a : ℕ → ℕ → ℕ) (N : ℕ) : (vals a N).card ≤ N :=
  card_image_le.trans (card_cells N).le

theorem norun (a : ℕ → ℕ → ℕ) (N : ℕ) : ¬∃ b, 1 < b ∧ b ≤ (N+1)^2 ∧ Run a N (N+1) b := by
  rintro ⟨b,hb,_,hr⟩
  have hsub : (Icc 1 (N+1)).image (fun i => b*i) ⊆ vals a N := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨s,d,hs,hd,he⟩ := hr i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    exact mem_image.mpr ⟨(s,d),mem_cells.mpr ⟨hd,hs⟩,he⟩
  have hc := (card_le_card hsub).trans (vcard a N)
  rw [card_image_of_injective _ (show Function.Injective (fun i => b*i) from
    fun _ _ he => Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) he),Nat.card_Icc] at hc
  omega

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
theorem prime_limit {a : ℕ → ℕ → ℕ} (h : Greedy a) {N L : ℕ}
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


theorem log_bound (h : Greedy a) (hi : i ∈ area R) :
    Nat.log 2 (val a i) ≤ 6*(R+1) := by
  rcases i with ⟨r,c⟩
  obtain ⟨hc,hslot⟩ := mem_cells.mp hi
  have hsize := size R
  have hx : a r c ≤ (before R + 1)^3 := by
    by_contra! hg
    exact norun a (before R) (dilation_of_large_entry h (by omega) ⟨r,c,hslot,hc,hg⟩)
  have hy : before R + 1 ≤ (R+1)^2 := by nlinarith
  have hz : R+1 ≤ 2^(R+1) := (Nat.lt_two_pow_self).le
  have hb := hx.trans (Nat.pow_le_pow_left (hy.trans (Nat.pow_le_pow_left hz 2)) 3)
  rw [← pow_mul,← pow_mul,show (R+1)*(2*3) = 6*(R+1) by ring] at hb
  have hlog := Nat.log_mono_right (b := 2) hb
  rwa [Nat.log_pow (by decide : 1 < 2)] at hlog

end Triangle.Mesh

namespace Triangle.Mesh

open Finset Exact OMA.S_oeis_a394409
variable {a : ℕ → ℕ → ℕ} {R : ℕ} {i : Pt}

/-- At the child opposite i, any number meeting i and its two adjacent
neighbors is a cover. -/
def meets (w : Pt → ℕ) (i : Pt) (d : ℕ) : Prop :=
  1 < Nat.gcd d (w i) ∧ 1 < Nat.gcd d (w (v i)) ∧ 1 < Nat.gcd d (w (y i))

theorem common {b n p : ℕ} (hb : 0 < b) (hp : p.Prime) (hpb : p ∣ b) (hpn : p ∣ n) :
    1 < Nat.gcd b n :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hb) (Nat.dvd_gcd hpb hpn))

theorem hit {b n : ℕ} (hg : 1 < Nat.gcd b n) : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ p ∣ n := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  exact ⟨p,hp,hd.trans (Nat.gcd_dvd_left _ _),hd.trans (Nat.gcd_dvd_right _ _)⟩

theorem edge_primes (h : Greedy a) (hi : i ∈ inner R) :
    (∃ p : ℕ, p.Prime ∧ p ∣ val a i ∧ p ∣ val a (y i)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ val a i ∧ q ∣ val a (v i)) := by
  obtain ⟨ha,hv,hy,_⟩ := inside hi
  have hc := (in_area.mp ha).1
  have hd := (in_area.mp hv).1
  have he := (in_area.mp hy).1
  rw [inn] at hi
  constructor
  · apply hit
    rw [Nat.gcd_comm]
    exact (h.2 _ _ (by simp [y] : 0 < (y i).1) he).1.2.2 _ _ hc
      (.inl (by simp [y])) (.inl ⟨rfl,by unfold y; dsimp; split <;> omega⟩)
  · apply hit
    exact (h.2 _ _ (by omega : 0 < i.1) hc).1.2.2 _ _ hd
      (.inr ⟨rfl,by dsimp [v]; split_ifs <;> omega⟩)
      (.inr ⟨rfl,by dsimp [v]; split <;> omega⟩)

theorem force (h : Greedy a) (hi : i ∈ inner R) {d : ℕ} (hd : meets (val a) i d)
    (n : ℕ) (hn : 0 < n) (hdn : d ∣ n) (hlt : n < val a (x i)) : n ∈ vals a (before R) := by
  obtain ⟨_,_,_,hx⟩ := inside hi
  have H : (x i).2 ≤ (x i).1 ∧ slot (x i).1 (x i).2 < before R := mem_cells.mp hx
  have he : 0 < (x i).1 := Nat.succ_pos _
  by_contra missing
  apply hlt.not_ge
  apply (h.2 _ _ he H.1).2
  refine ⟨hn, ?_, ?_⟩
  · intro r c hc hr hval
    exact missing (mem_image.mpr ⟨(r,c),mem_cells.mpr ⟨hc,(earlier_slot hc hr).trans H.2⟩,hval⟩)
  · intro r c hc hr hnb
    have hc' : (r,c) = i ∨ (r,c) = v i ∨ (r,c) = y i := by
      rw [inn] at hi
      rcases i with ⟨l,k⟩
      simp only [x,v,y,Earlier,UpperOrSideNeighbor,Prod.mk.injEq] at hr hnb hi ⊢
      split_ifs at * <;> omega
    have hg : 1 < Nat.gcd d (a r c) := by
      change 1 < Nat.gcd d (val a (r,c))
      rcases hc' with h1|h1|h1
      · rw [h1]; exact hd.1
      · rw [h1]; exact hd.2.1
      · rw [h1]; exact hd.2.2
    exact hg.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn)
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hdn) (Nat.gcd_dvd_right _ _)))

theorem for_jump (h : Greedy a) (R : ℕ) (i : Pt) (hi : i ∈ inner R) :
    ∃ d : ℕ, (d.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ d = p*q) ∧
    d ∣ val a i ∧ ∀ n : ℕ, 0 < n → d ∣ n → n < val a (x i) → n ∈ vals a (before R) := by
  obtain ⟨⟨p,hp,hpu,hpy⟩,⟨q,hq,hqu,hqv⟩⟩ := edge_primes h hi
  by_cases he : p = q
  · subst q
    exact ⟨p,.inl hp,hpu,force h hi ⟨common hp.pos hp dvd_rfl hpu,
      common hp.pos hp dvd_rfl hqv,common hp.pos hp dvd_rfl hpy⟩⟩
  have hpos := Nat.mul_pos hp.pos hq.pos
  exact ⟨p*q,.inr ⟨p,q,hp,hq,he,rfl⟩,((Nat.coprime_primes hp hq).mpr he).mul_dvd_of_dvd_of_dvd hpu hqu,
    force h hi ⟨common hpos hp (dvd_mul_right _ _) hpu,
      common hpos hq (dvd_mul_left _ _) hqv,common hpos hp (dvd_mul_right _ _) hpy⟩⟩

theorem geometry_good (h : Greedy a) (hi : i ∈ inner R)
    (hl : ∃ p q, Label (val a) i p q) : Good (val a) i := by
  have hb := inn.mp hi
  obtain ⟨ha,_,hy,hx⟩ := inside hi
  have hu := (in_area.mp ha).1
  have hw := (in_area.mp hx).1
  have hrev : v (y (v i)) = y i := by
    by_cases h₀ : (i.1+1)%2 = 1
    · have h₁ : (i.1+1+1)%2 ≠ 1 := by omega
      simp [v,y,h₀,h₁]
    · have h₁ : (i.1+1+1)%2 = 1 := by omega
      simp [v,y,h₀,h₁, Nat.sub_add_cancel (show 1 ≤ i.2 by omega)]
  have hhit : 1 < Nat.gcd (val a (x i)) (val a i) := by
    exact (h.2 _ _ (show 0 < (x i).1 from Nat.succ_pos _) hw).1.2.2 _ _ hu
      (.inl (Nat.lt_succ_self _)) (.inl ⟨rfl,by dsimp [x,y,v]; split_ifs <;> omega⟩)
  have hne : val a i ≠ val a (x i) := fun e => by
    have := congrArg Prod.fst (val_inj h R ha hx e)
    simp [x,y,v] at this
  have hne' : val a (y i) ≠ val a (x i) := fun e => by
    have := congrArg Prod.snd (injY (val_inj h R hy hx e))
    simp only [v] at this
    split at this <;> omega
  have hne'' : val a i ≠ val a (y (y i)) := by
    have ht : (y (y i)).2 ≤ (y (y i)).1 := by
      by_cases h₀ : (i.1+1)%2 = 1
      · have h₁ : (i.1+1+1)%2 ≠ 1 := by omega
        simp only [y,if_pos h₀,if_neg h₁]
        omega
      · have h₁ : (i.1+1+1)%2 = 1 := by omega
        simp only [y,if_neg h₀,if_pos h₁]
        omega
    exact (h.2 _ _ (show 0 < (y (y i)).1 from Nat.succ_pos _) ht).1.2.1 _ _ hu
      (.inl (by simp [y]))
  rw [Nat.gcd_comm] at hhit
  exact ⟨hl,hrev,hit hhit,hne,hne',hne''⟩

end Triangle.Mesh

namespace Triangle.Jump
open Finset

/-- Each interior cover has at most four positive divisors. -/
theorem four {d : ℕ} (hd : d.Prime ∨ ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ d = p*q) : 0 < d ∧ d.divisors.card ≤ 4 := by
  rcases hd with hp | ⟨p,q,hp,hq,_,rfl⟩
  · refine ⟨hp.pos, ?_⟩
    rw [hp.divisors]
    exact (card_insert_le 1 {d}).trans (by simp)
  · refine ⟨Nat.mul_pos hp.pos hq.pos, ?_⟩
    have hsub : (p*q).divisors ⊆ {1,p,q,p*q} := by
      intro f hf
      obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hf).1
      rcases (Nat.dvd_prime hp).mp hx with rfl|rfl <;>
        rcases (Nat.dvd_prime hq).mp hy with rfl|rfl <;> simp
    refine (card_le_card hsub).trans ?_
    have h₁ := card_insert_le 1 ({p,q,p*q} : Finset ℕ)
    have h₂ := card_insert_le p ({q,p*q} : Finset ℕ)
    have h₃ := card_insert_le q ({p*q} : Finset ℕ)
    rw [card_singleton] at h₃
    omega

noncomputable def inc (R : Finset ℕ) (e : ℕ) : ℝ :=
  ∑ f ∈ R, if e ∣ f then (1:ℝ) / f else 0

def Sparse (R : Finset ℕ) : Prop :=
  ∀ e : ℕ, e * inc R e ≤ (2:ℝ)

/-- Select a maximal family whose reciprocal mass at each divisor e
is at most 2/e. Every original label has a divisor with mass at least 1/e. -/
theorem packing (S : Finset ℕ) (hs : ∀ d ∈ S, 0 < d) :
    ∃ R ⊆ S, Sparse R ∧
      ∀ d ∈ S, ∃ e ∈ d.divisors, (1:ℝ) / e ≤ inc R e := by
  classical
  let Z := S.powerset.filter Sparse
  have hZ : Z.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro e
    simp [inc]
  obtain ⟨R,hR,hmax⟩ := exists_max_image Z card hZ
  obtain ⟨ht,hsp⟩ := mem_filter.mp hR
  have hr := mem_powerset.mp ht
  refine ⟨R,hr,hsp,?_⟩
  intro d hd
  have hd0 := hs d hd
  by_cases hin : d ∈ R
  · refine ⟨d,Nat.mem_divisors.mpr ⟨dvd_refl _,hd0.ne'⟩,?_⟩
    unfold inc
    have h : ∀ f ∈ R, 0 ≤ if d ∣ f then (1:ℝ) / f else 0 := by
      intro f _
      split <;> positivity
    simpa using single_le_sum h hin
  by_contra! hn
  have hadd : insert d R ∈ Z := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hd hr), ?_⟩
    intro e
    rw [show inc (insert d R) e =
        (if e ∣ d then (1:ℝ)/d else 0) + inc R e by unfold inc; rw [sum_insert hin]]
    by_cases hed : e ∣ d
    · have he : 0 < e := Nat.pos_of_dvd_of_pos hed hd0
      have hel : (e:ℝ)/d ≤ 1 := by
        apply (div_le_one (by positivity : 0 < (d:ℝ))).mpr
        exact_mod_cast Nat.le_of_dvd hd0 hed
      have hs' := hn e (Nat.mem_divisors.mpr ⟨hed,hd0.ne'⟩)
      have hm : inc R e * e < (1:ℝ) :=
        (lt_div_iff₀ (by positivity : 0 < (e:ℝ))).mp hs'
      rw [if_pos hed, mul_add, ← mul_div_assoc, mul_one]
      linarith
    · rw [if_neg hed, zero_add]
      exact hsp e
  have hh := hmax _ hadd
  rw [card_insert_of_notMem hin] at hh
  omega

/-- A collection of saturated divisors has total mass bounded by
the divisor multiplicity times the total retained mass. -/
theorem saturated_bound (R E : Finset ℕ) (hr : ∀ d ∈ R, 0 < d ∧ d.divisors.card ≤ 4)
    (he : ∀ e ∈ E, (1:ℝ)/e ≤ inc R e) :
    (∑ e ∈ E, (1:ℝ)/e) ≤ 4 * ∑ d ∈ R, (1:ℝ)/d := by
  apply (sum_le_sum he).trans
  unfold inc
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro d hd
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hsub : E.filter (fun e => e ∣ d) ⊆ d.divisors := by
    intro e he'
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp he').2,(hr d hd).1.ne'⟩
  exact_mod_cast (card_le_card hsub).trans (hr d hd).2

/-- Each retained label has bounded total intersection weight. -/
theorem row_bound {R : Finset ℕ} (hs : Sparse R) {d : ℕ}
    (hd : 0 < d) (hc : d.divisors.card ≤ 4) :
    (∑ f ∈ R, (Nat.gcd d f : ℝ) * (1 / (f:ℝ))) ≤ 8 := by
  calc
    _ ≤ ∑ f ∈ R, ∑ e ∈ d.divisors, (e:ℝ) * (if e ∣ f then 1 / (f:ℝ) else 0) := by
      apply sum_le_sum
      intro f _
      have hm := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d f,hd.ne'⟩
      have hnn : ∀ e ∈ d.divisors, 0 ≤ (e:ℝ) * (if e ∣ f then 1 / (f:ℝ) else 0) := by
        intro e _
        split <;> positivity
      simpa only [if_pos (Nat.gcd_dvd_right d f)] using single_le_sum hnn hm
    _ = ∑ e ∈ d.divisors, (e:ℝ) * inc R e := by
      rw [sum_comm]
      simp only [inc,mul_sum]
    _ ≤ ∑ _e ∈ d.divisors, (2:ℝ) := sum_le_sum (fun e _ => hs e)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hf : (d.divisors.card : ℝ) ≤ 4 := by exact_mod_cast hc
      linarith

end Triangle.Jump

namespace Triangle.Jump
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

private theorem lower_mid {D d : ℕ} (hd : 0 < d) (h : 4*d ≤ D) :
    (D:ℝ) * (1/d)/4 ≤ ((midMultiples D d).card : ℝ) := by
  let q := (D-1)/d
  have hq : 3 ≤ q := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hmul := Nat.mul_le_mul_right d (show q+1 ≤ 4*(q-q/2) by omega)
  have hdiv : D-1 < q*d+d := Nat.lt_div_mul_add hd
  rw [card_midMultiples hd]
  have hlow : D ≤ 4 * (q-q/2) * d := by
    rw [Nat.add_mul, one_mul] at hmul
    omega
  change (D:ℝ) * (1/d)/4 ≤ ((q-q/2:ℕ):ℝ)
  have hl : (D:ℝ) ≤ 4 * ((q-q/2:ℕ):ℝ) * (d:ℝ) := by exact_mod_cast hlow
  field_simp
  linarith

private theorem inter_mid {D d f : ℕ} (hD : 0 < D) (hd : 0 < d) (hf : 0 < f) :
    ((midMultiples D d ∩ midMultiples D f).card : ℝ) ≤
      (D:ℝ) * (1/d) * ((Nat.gcd d f : ℝ) * (1/(f:ℝ))) := by
  let l := Nat.lcm d f
  have hl : 0 < l := Nat.lcm_pos hd hf
  have hsub : midMultiples D d ∩ midMultiples D f ⊆ midMultiples D l := by
    intro n hn
    obtain ⟨hna,hnb⟩ := mem_inter.mp hn
    obtain ⟨hn₁,hlo,hhi⟩ := (mem_midMultiples hD hd).mp hna
    have hn₂ := ((mem_midMultiples hD hf).mp hnb).1
    exact (mem_midMultiples hD hl).mpr ⟨Nat.lcm_dvd hn₁ hn₂,hlo,hhi⟩
  have hcount : (midMultiples D l).card*l ≤ D := by
    rw [card_midMultiples hl]
    exact (Nat.mul_le_mul_right l (Nat.sub_le _ _)).trans
      ((Nat.div_mul_le_self _ _).trans (by omega))
  have hcnt := (Nat.mul_le_mul_right l (card_le_card hsub)).trans hcount
  have hid : (Nat.gcd d f:ℝ)*l = (d:ℝ)*f := by exact_mod_cast Nat.gcd_mul_lcm d f
  calc
    _ ≤ (D:ℝ)/l := by
      apply (le_div_iff₀ (by positivity : 0 < (l:ℝ))).mpr
      exact_mod_cast hcnt
    _ = _ := by
      field_simp
      linear_combination -hid

/-- The forced intervals of a sparse family of labels occupy a positive
fraction of their total reciprocal mass after normalization by D. -/
theorem union_sparse (R F : Finset ℕ) {D : ℕ} (hD : 0 < D)
    (hr : ∀ d ∈ R, 0 < d ∧ d.divisors.card ≤ 4 ∧ 4*d ≤ D)
    (hsp : Sparse R)
    (hF : ∀ d ∈ R, ∀ n, d ∣ n → D ≤ 2*n → n < D → n ∈ F) :
    (D:ℝ) * (∑ d ∈ R, (1:ℝ) / d) ≤ 128 * (F.card:ℝ) := by
  let G := midMultiples D
  have sub : ∀ d ∈ R, G d ⊆ F := by
    intro d hd n hn
    obtain ⟨hn₁,hlo,hhi⟩ := (mem_midMultiples hD (hr d hd).1).mp hn
    exact hF d hd n hn₁ hlo hhi
  let b (s n : ℕ) : ℝ := if n ∈ G s then 1 else 0
  let m (n : ℕ) := ∑ s ∈ R, b s n
  have one (s : ℕ) (hs : s ∈ R) : (∑ n ∈ F, b s n) = ((G s).card : ℝ) := by
    unfold b
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (sub s hs)]
  have two (s r : ℕ) (hs : s ∈ R) :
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
  let A := (D:ℝ) * (∑ d ∈ R, (1:ℝ) / d)
  have hfirst : A/4 ≤ ∑ n ∈ F, m n := by
    unfold A m
    rw [mul_sum, sum_div, sum_comm (s := F) (t := R)]
    apply sum_le_sum
    intro d hd
    rw [one d hd]
    exact lower_mid (hr d hd).1 (hr d hd).2.2
  have hsecond : (∑ n ∈ F, m n ^ 2) ≤ 8 * A := by
    calc
      _ = ∑ d ∈ R, ∑ f ∈ R, ((G d ∩ G f).card : ℝ) := by
        unfold m
        simp_rw [pow_two, sum_mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro d hd
        rw [sum_comm]
        exact sum_congr rfl (fun r _ => two d r hd)
      _ ≤ ∑ d ∈ R, (D:ℝ) * (1 / d) * 8 := by
        apply sum_le_sum
        intro d hd
        have hbound := row_bound hsp (hr d hd).1 (hr d hd).2.1
        apply le_trans _ (mul_le_mul_of_nonneg_left hbound
          (show 0 ≤ (D:ℝ) * (1 / d) by positivity))
        rw [mul_sum]
        exact sum_le_sum (fun f hf => inter_mid hD (hr d hd).1 (hr f hf).1)
      _ = _ := by rw [← sum_mul, ← mul_sum]; exact mul_comm _ _
  have hA : 0 ≤ A := by unfold A; positivity
  have cs : (∑ n ∈ F, m n)^2 ≤ (F.card : ℝ) * ∑ n ∈ F, m n ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) m
  have bound := (pow_le_pow_left₀ (by positivity) hfirst 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left hsecond (by positivity)))
  change A ≤ _
  rcases hA.eq_or_lt with ha|ha
  · rw [← ha]
    positivity
  apply le_of_mul_le_mul_right _ ha
  linarith

end Triangle.Jump

namespace Triangle.Jump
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


/-- Sum of gains over multiples of a single positive divisor. -/
private theorem single_gain (Y : Finset ℕ) (j : ℕ) {e : ℕ}
    (he : 0 < e) (hY : ∀ u ∈ Y, 0 < u ∧ e ∣ u) :
    ((∑ u ∈ Y, (j - Nat.log 2 u) : ℕ) : ℝ) ≤ 2 * ((2^j : ℕ) : ℝ) * (1/e) := by
  have hg (u : ℕ) (_hu : u ∈ Y) (hp : 0 < j - Nat.log 2 u) :
      u * 2 ^ (j - Nat.log 2 u) ≤ 2 * 2^j := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
    apply (Nat.mul_le_mul_right _ hlt.le).trans
    rw [← pow_add, show Nat.log 2 u + 1 + (j - Nat.log 2 u) = j + 1 by omega,
      pow_succ, mul_comm]
  have hw := dyadic_weight Y he hY j (2 * 2^j) (fun u => j - Nat.log 2 u)
    (fun _ _ => Nat.sub_le _ _) hg
  rw [← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (by positivity : 0 < (e:ℝ))).mpr
  rw [mul_comm]
  exact_mod_cast hw

/-- Total gain for labels dividing the members of a sparse family.
Different upper values are already distinct as elements of X. -/
private theorem cover_gain (X E : Finset ℕ) (j : ℕ) (he : ∀ e ∈ E, 0 < e)
    (hx : ∀ u ∈ X, 0 < u ∧ ∃ e ∈ E, e ∣ u) :
    ((∑ u ∈ X, (j - Nat.log 2 u) : ℕ) : ℝ) ≤
      2 * ((2^j : ℕ) : ℝ) * ∑ e ∈ E, (1:ℝ)/e := by
  have hcover : (∑ u ∈ X, (j - Nat.log 2 u)) ≤
      ∑ e ∈ E, ∑ u ∈ X with e ∣ u, (j - Nat.log 2 u) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro u hu
    obtain ⟨_,e,he',hd⟩ := hx u hu
    have hnn : ∀ f ∈ E, 0 ≤ if f ∣ u then j - Nat.log 2 u else 0 :=
      fun _ _ => Nat.zero_le _
    simpa only [if_pos hd] using single_le_sum hnn he'
  apply (Nat.cast_le.mpr hcover).trans
  rw [Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro e hem
  apply single_gain _ _ (he e hem)
  intro u hu
  obtain ⟨hu,hdiv⟩ := mem_filter.mp hu
  exact ⟨(hx u hu).1,hdiv⟩

/-- At one dyadic level a family of small covers forces a range of
smaller actual values. The sum of positive jumps is at most a constant
times the number of these values. -/
theorem level_gain (X V : Finset ℕ) (d : ℕ → ℕ) (j : ℕ)
    (hx : ∀ u ∈ X, 0 < u ∧ 0 < d u ∧ (d u).divisors.card ≤ 4 ∧ d u ∣ u ∧
      4 * d u ≤ 2^j ∧ ∀ n : ℕ, 0 < n → d u ∣ n → n < 2^j → n ∈ V) :
    (∑ u ∈ X, (j - Nat.log 2 u)) ≤
      1024 * (V.filter (fun n => 2^j ≤ 2*n ∧ n < 2^j)).card := by
  classical
  let S := X.image d
  let F := V.filter (fun n => 2^j ≤ 2*n ∧ n < 2^j)
  have hD : 0 < (2:ℕ)^j := by positivity
  have hs (f : ℕ) (hf : f ∈ S) : 0 < f ∧ f.divisors.card ≤ 4 ∧ 4*f ≤ 2^j := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
    obtain ⟨_,h₁,h₂,_,h₃,_⟩ := hx u hu
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨R,hR,hsp,hsat⟩ := packing S (fun d hd => (hs d hd).1)
  have hF (f : ℕ) (hf : f ∈ R) (n : ℕ) (hd : f ∣ n) (hl : 2^j ≤ 2*n)
      (hh : n < 2^j) : n ∈ F := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (hR hf)
    obtain ⟨_,_,_,_,_,hm⟩ := hx u hu
    exact mem_filter.mpr ⟨hm n (by omega) hd hh,hl,hh⟩
  have hmass := union_sparse R F hD (fun d hd => hs d (hR hd)) hsp hF
  let E := (S.biUnion Nat.divisors).filter (fun e => (1:ℝ)/e ≤ inc R e)
  have he (e : ℕ) (hem : e ∈ E) : 0 < e := by
    obtain ⟨d,hd,hmem⟩ := mem_biUnion.mp (mem_filter.mp hem).1
    exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hmem).1 (hs d hd).1
  have hcover (u : ℕ) (hu : u ∈ X) : 0 < u ∧ ∃ e ∈ E, e ∣ u := by
    have hdu : d u ∈ S := mem_image_of_mem d hu
    obtain ⟨e,hmem,hb⟩ := hsat _ hdu
    have hd := (Nat.mem_divisors.mp hmem).1
    exact ⟨(hx u hu).1,e,mem_filter.mpr ⟨mem_biUnion.mpr ⟨d u,hdu,hmem⟩,hb⟩,
      hd.trans (hx u hu).2.2.2.1⟩
  have heBound := saturated_bound R E (fun d hd =>
      ⟨(hs d (hR hd)).1,(hs d (hR hd)).2.1⟩)
    (fun _ h => (mem_filter.mp h).2)
  have haux := (cover_gain X E j he hcover).trans (mul_le_mul_of_nonneg_left heBound
      (by positivity : 0 ≤ 2 * ((2^j : ℕ) : ℝ)))
  have hh : ((∑ u ∈ X, (j - Nat.log 2 u) : ℕ) : ℝ) ≤ 1024 * (F.card:ℝ) := by
    linarith
  exact_mod_cast hh

end Triangle.Jump

namespace Triangle.Jump
open Finset

private theorem interval_unique {n j k : ℕ} (hj : 2^j ≤ 2*n)
    (hk : n < 2^k) : j ≤ k := by
  by_contra! h
  have hf := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_succ] at hf
  omega

private theorem disjoint_levels (J V : Finset ℕ) :
    (∑ j ∈ J, (V.filter (fun n => 2^j ≤ 2*n ∧ n < 2^j)).card) ≤ V.card := by
  have hsingle (n : ℕ) : (J.filter (fun j => 2^j ≤ 2*n ∧ n < 2^j)).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hj
    obtain ⟨_,h₃,h₄⟩ := mem_filter.mp hk
    exact le_antisymm (interval_unique h₁ h₄) (interval_unique h₃ h₂)
  calc
    _ = ∑ j ∈ J, ∑ n ∈ V, if 2^j ≤ 2*n ∧ n < 2^j then 1 else 0 := by
      simp only [sum_boole, Nat.cast_id]
    _ = ∑ n ∈ V, ∑ j ∈ J, if 2^j ≤ 2*n ∧ n < 2^j then 1 else 0 := sum_comm
    _ = ∑ n ∈ V, (J.filter (fun j => 2^j ≤ 2*n ∧ n < 2^j)).card := by
      simp only [sum_boole, Nat.cast_id]
    _ ≤ ∑ _n ∈ V, 1 := sum_le_sum (fun n _ => hsingle n)
    _ = _ := by simp

/-- Total upward variation in integer binary logarithms. For a set U of
distinct upper values and corresponding child values x u, assume each
child has a one- or two-prime cover dividing the upper value, and all
smaller multiples of the cover occur in V. No bound on primes is needed. -/
theorem upward (U V : Finset ℕ) (x d : ℕ → ℕ)
    (hU : ∀ u ∈ U, 0 < u ∧
      ((d u).Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ d u = p*q) ∧
      d u ∣ u ∧ ∀ n : ℕ, 0 < n → d u ∣ n → n < x u → n ∈ V) :
    (∑ u ∈ U, (Nat.log 2 (x u) - Nat.log 2 u)) ≤ 10000 * (V.card + U.card) := by
  let L (u : ℕ) := Nat.log 2 (x u)
  let g (u : ℕ) := L u - Nat.log 2 u
  let Y := U.filter (fun u => 2 < g u)
  let J := Y.image L
  have hsum : (∑ u ∈ U, g u) ≤ 2 * U.card + ∑ u ∈ Y, g u := by
    unfold Y
    rw [sum_filter]
    have hpt (u : ℕ) (_ : u ∈ U) :
        g u ≤ 2 + if 2 < g u then g u else 0 := by split <;> omega
    have hp := sum_le_sum hpt
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm U.card] at hp
    exact hp
  have hj (j : ℕ) :
      (∑ u ∈ Y with L u = j, g u) ≤
        1024 * (V.filter (fun n => 2^j ≤ 2*n ∧ n < 2^j)).card := by
    let X := Y.filter (fun u => L u = j)
    have hgr : (∑ u ∈ X, g u) = ∑ u ∈ X, (j - Nat.log 2 u) := by
      apply sum_congr rfl
      intro u hu
      unfold g
      rw [(mem_filter.mp hu).2]
    refine hgr.le.trans (level_gain X V d j ?_)
    intro u hu
    obtain ⟨hy,hj⟩ := mem_filter.mp hu
    obtain ⟨hu,hg⟩ := mem_filter.mp hy
    obtain ⟨hu0,hp,hdiv,hf⟩ := hU u hu
    obtain ⟨hd,hc⟩ := four hp
    unfold g at hg
    rw [hj] at hg
    have hs : Nat.log 2 u + 1 + 2 ≤ j := by omega
    have hbound : 4 * d u ≤ 2^j := by
      have hdu := Nat.le_of_dvd hu0 hdiv
      have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
      have he := Nat.pow_le_pow_right (by decide : 0 < 2) hs
      rw [pow_add _ _ 2] at he
      omega
    have hx : x u ≠ 0 := by
      intro hzero
      unfold L at hj
      rw [hzero, Nat.log_zero_right] at hj
      omega
    have hxj : 2^j ≤ x u := by rw [← hj]; exact Nat.pow_log_le_self 2 hx
    exact ⟨hu0,hd,hc,hdiv,hbound,fun n hn hdn hn' => hf n hn hdn (hn'.trans_le hxj)⟩
  have hbig : (∑ u ∈ Y, g u) ≤ 1024 * V.card := by
    have hmap : ∀ u ∈ Y, L u ∈ J := fun _ h => mem_image_of_mem L h
    rw [← sum_fiberwise_of_maps_to hmap g]
    exact (sum_le_sum (s := J) (fun j _ => hj j)).trans
      (by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (disjoint_levels J V))
  change (∑ u ∈ U, g u) ≤ _
  omega

end Triangle.Jump

namespace Triangle.Mesh
open Finset

/-- The logarithms of values in the selected children almost cancel the
logarithms of their parents. At most 3R entries are not selected. -/
private theorem upper_gap {a : ℕ → ℕ → ℕ} (h : Greedy a) (R : ℕ) :
    (∑ i ∈ inner R, Nat.log 2 (val a i)) ≤
      36 * before R + ∑ i ∈ inner R, Nat.log 2 (val a (x i)) := by
  let L (i : Pt) := Nat.log 2 (val a i)
  let X := (inner R).image x
  have hi : inner R ⊆ area R := fun _ hw => (inside hw).1
  have hs : X ⊆ area R := by
    intro j hj
    obtain ⟨i,him,rfl⟩ := mem_image.mp hj
    exact (inside him).2.2.2
  have hc : (area R \ X).card ≤ 3 * R := by
    have hb := count_boundary R
    rw [card_sdiff_of_subset hi] at hb
    rw [card_sdiff_of_subset hs, show X.card = (inner R).card by
      exact card_image_of_injOn (injX R)]
    exact hb
  have hrem : (∑ i ∈ area R \ X, L i) ≤ 36 * before R := by
    calc
      _ ≤ ∑ _i ∈ area R \ X, 6*(R+1) := by
        exact sum_le_sum (fun _ hi => log_bound h (mem_sdiff.mp hi).1)
      _ ≤ 3*R * (6*(R+1)) := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hc
      _ = 18 * (R*(R+1)) := by ring
      _ = _ := by rw [← size]; ring
  calc
    _ ≤ ∑ i ∈ area R, L i := sum_le_sum_of_subset hi
    _ = (∑ i ∈ area R \ X, L i) + ∑ i ∈ X, L i := (sum_sdiff hs).symm
    _ ≤ 36 * before R + ∑ i ∈ X, L i := Nat.add_le_add_right hrem _
    _ = _ := by unfold X; rw [sum_image (injX R)]

/-- The jump bound applied to the injective list of upper values. -/
private theorem parent_gain {a : ℕ → ℕ → ℕ} (h : Greedy a) (R : ℕ)
    (hc : ∀ i ∈ inner R, ∃ d : ℕ,
      (d.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ d = p*q) ∧
      d ∣ val a i ∧ ∀ n : ℕ, 0 < n → d ∣ n → n < val a (x i) → n ∈ vals a (before R)) :
    (∑ i ∈ inner R, (Nat.log 2 (val a (x i)) - Nat.log 2 (val a i))) ≤ 20000 * before R := by
  classical
  let U := (inner R).image (val a)
  let V := vals a (before R)
  have hi : inner R ⊆ area R := fun _ hw => (inside hw).1
  have hinj : Set.InjOn (val a) (↑(inner R) : Set Pt) :=
    (val_inj h R).mono (fun _ hw => hi hw)
  have hex (u : ℕ) (hu : u ∈ U) : ∃ i ∈ inner R, val a i = u := mem_image.mp hu
  choose! p hp using hex
  let child (u : ℕ) := val a (x (p u))
  choose! d hd using hc
  have huPos (u : ℕ) (hu : u ∈ U) : 0 < u :=
    (Nat.one_pos.trans (pos h (hi (hp u hu).1))).trans_eq (hp u hu).2
  have hg := Jump.upward U V child (fun u => d (p u)) (by
    intro u hu
    obtain ⟨hm,he⟩ := hp u hu
    obtain ⟨h₁,h₂,h₃⟩ := hd _ hm
    exact ⟨huPos u hu,h₁,h₂.trans (dvd_of_eq he),h₃⟩)
  have hcnt : U.card ≤ before R := by
    unfold U
    rw [card_image_of_injOn hinj]
    exact (card_le_card hi).trans_eq (acard R)
  have hcnt' : V.card ≤ before R := vcard _ _
  have hsum : (∑ u ∈ U, (Nat.log 2 (child u) - Nat.log 2 u)) =
      ∑ i ∈ inner R, (Nat.log 2 (val a (x i)) - Nat.log 2 (val a i)) := by
    unfold U
    rw [sum_image hinj]
    apply sum_congr rfl
    intro i hmem
    have hi' := hp _ (show val a i ∈ U from mem_image_of_mem _ hmem)
    have he : p (val a i) = i := hinj hi'.1 hmem hi'.2
    rw [show child (val a i) = val a (x i) by unfold child; rw [he]]
  rw [hsum] at hg
  omega

/-- Except for an arbitrarily small fraction of the upper cells, the
assigned child is at least a constant times the upper value. -/
theorem few_falls (M : ℕ) : ∃ C : ℕ, 0 < C ∧
    ∀ (a : ℕ → ℕ → ℕ) (R : ℕ), Greedy a →
      (∀ i ∈ inner R, ∃ d : ℕ,
        (d.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ d = p*q) ∧
        d ∣ val a i ∧ ∀ n : ℕ, 0 < n → d ∣ n → n < val a (x i) → n ∈ vals a (before R)) →
      M*((inner R).filter (fun i => C*val a (x i) < val a i)).card ≤ before R := by
  let k := 30000*M
  let C := 2^k
  refine ⟨C,by unfold C; positivity,?_⟩
  intro a R h hc
  let L (i : Pt) := Nat.log 2 (val a i)
  let P (i : Pt) := C * val a (x i) < val a i
  have hpoint (i : Pt) (hi : i ∈ inner R) :
      (if P i then k else 0) + L (x i) ≤ L i + (L (x i) - L i) := by
    split
    next hp =>
      have hx := Nat.one_pos.trans (pos h (inside hi).2.2.2)
      have hpow : 2^(k + L (x i)) ≤ val a i := by
        rw [pow_add]
        exact (Nat.mul_le_mul_left C (Nat.pow_log_le_self 2 hx.ne')).trans hp.le
      have hlog := Nat.log_mono_right (b := 2) hpow
      rw [Nat.log_pow (by decide : 1 < 2)] at hlog
      exact hlog.trans (Nat.le_add_right _ _)
    next => omega
  have hs := sum_le_sum hpoint
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul,
      mul_comm _ k] at hs
  have hu : (∑ i ∈ inner R, L i) ≤ 36*before R + ∑ i ∈ inner R, L (x i) :=
    upper_gap h R
  have hg : (∑ i ∈ inner R, (L (x i) - L i)) ≤ 20000 * before R :=
    parent_gain h R hc
  change M * ((inner R).filter P).card ≤ before R
  unfold k at hs
  rw [mul_assoc 30000] at hs
  have hfin : 30000 * (M * ((inner R).filter P).card) + (∑ i ∈ inner R, L (x i)) ≤
      (36*before R + ∑ i ∈ inner R, L (x i)) + 20000 * before R :=
    hs.trans (Nat.add_le_add hu hg)
  omega

end Triangle.Mesh

/-!
A uniform counting estimate for A394409.

For each admissible pair (b,r) we know that b*j has occurred whenever
0 < C*j < r. Use only j = q*p with q and p primes. Chebyshev bounds and
the divergent sum of prime reciprocals give arbitrarily many such ordered
pairs relative to π(r). A charged value b*q*p has at most sixteen possible
representations across the different b, by looking at the largest r.
-/
namespace Triangle.Rough
open Finset Filter

private noncomputable def cutoff (C q R : ℕ) : ℕ := ⌊(R : ℝ) / (2 * C * q)⌋₊

private theorem lower {x : ℝ} (hx : 100 ≤ x) :
    x/4 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x := by
  have h1 : 1 < x := by linarith
  have hpi := (div_le_iff₀ (Real.log_pos h1)).mp (Chebyshev.pi_ge' h1)
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (x + 2)/8 by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at hlog
  have h8 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
  have h2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hprod := mul_le_mul_of_nonneg_left h2 (show 0 ≤ x-1 by linarith)
  linarith

private theorem relative {C q : ℕ} (hC : 0 < C) (hq : 0 < q) :
    ∀ᶠ R : ℕ in atTop, (Nat.primeCounting R : ℝ) * (1/q) ≤
      (32*C : ℝ) * Nat.primeCounting (cutoff C q R) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hbig := ht.eventually (eventually_ge_atTop ((100 : ℝ)*(2*C*q)))
  have hupper := ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))
  filter_upwards [hbig, hupper] with R hR hu
  change (100 : ℝ)*(2*C*q) ≤ R at hR
  change (Nat.primeCounting ⌊(R:ℝ)⌋₊ : ℝ) ≤ (Real.log 4 + 1)*R/Real.log R at hu
  rw [Nat.floor_natCast] at hu
  let x := (R : ℝ)/(2*C*q)
  have hd : (1:ℝ) ≤ 2*C*q := by exact_mod_cast (by positivity : 0 < 2*C*q)
  have hx : 100 ≤ x := (le_div_iff₀ (by positivity : (0:ℝ) < 2*C*q)).mpr hR
  have hxr : x ≤ R := div_le_self (by positivity) hd
  have hlog : 0 < Real.log R := Real.log_pos (by linarith)
  have hcut : x/4 ≤ (Nat.primeCounting (cutoff C q R) : ℝ) * Real.log R :=
    (lower hx).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith : 0 < x) hxr) (by positivity))
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hup : (Nat.primeCounting R : ℝ) * Real.log R ≤ 4*R := by
    exact ((le_div_iff₀ hlog).mp hu).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  apply le_of_mul_le_mul_right _ hlog
  calc
    _ = (Nat.primeCounting R : ℝ) * Real.log R * (1/q) := by ring
    _ ≤ 4*R*(1/q) := mul_le_mul_of_nonneg_right hup (by positivity)
    _ = (32*C : ℝ) * (x/4) := by
      unfold x
      field_simp
      ring
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hcut (by positivity : (0:ℝ) ≤ 32*C)

private theorem large_reciprocals (A : ℝ) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime) ∧ A ≤ ∑ q ∈ Q, (1:ℝ)/q := by
  have hex : ∃ T : Finset Nat.Primes, A ≤ ∑ q ∈ T, (1:ℝ)/(q:ℕ) := by
    by_contra! ha
    apply Nat.Primes.not_summable_one_div
    exact summable_of_sum_le (fun _ => by change (0:ℝ) ≤ 1 / _; positivity)
      (fun T => (ha T).le)
  obtain ⟨T,hT⟩ := hex
  refine ⟨T.image (fun q : Nat.Primes => (q : ℕ)), ?_, ?_⟩
  · intro q hq
    obtain ⟨r,_,rfl⟩ := mem_image.mp hq
    exact r.prop
  · have hinj : Set.InjOn (fun q : Nat.Primes => (q:ℕ)) (↑T : Set Nat.Primes) := by
      intro p _ q _ he
      exact Subtype.ext he
    rw [sum_image hinj]
    exact hT

private noncomputable def pairs (Q : Finset ℕ) (C R : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  Q.sigma (fun q => (cutoff C q R).primesLE)

/-- There are many ordered pairs of primes with small enough product. -/
private theorem abundant (C M : ℕ) (hC : 0 < C) :
    ∃ (Q : Finset ℕ) (K : ℕ), (∀ q ∈ Q, q.Prime) ∧ ∀ R > K,
      16 * M * Nat.primeCounting R ≤ (pairs Q C R).card := by
  obtain ⟨Q,hQ,hlarge⟩ := large_reciprocals ((32*C : ℝ) * (16*M))
  have ha : ∀ᶠ R : ℕ in atTop, ∀ q ∈ Q, (Nat.primeCounting R : ℝ) * (1/q) ≤
      (32*C : ℝ) * Nat.primeCounting (cutoff C q R) :=
    (Filter.eventually_all_finset Q).mpr (fun q hq => relative hC (hQ q hq).pos)
  obtain ⟨K,hK⟩ := eventually_atTop.1 ha
  refine ⟨Q,K,hQ,?_⟩
  intro R hR
  unfold pairs
  rw [card_sigma]
  simp only [Nat.primesLE_card_eq_primeCounting]
  have bound := sum_le_sum (hK R hR.le)
  rw [← mul_sum, ← mul_sum] at bound
  have ht := (mul_le_mul_of_nonneg_left hlarge (by positivity : (0:ℝ) ≤ Nat.primeCounting R)).trans bound
  rw [mul_left_comm] at ht
  have h := le_of_mul_le_mul_left ht (by positivity : (0:ℝ) < 32*C)
  rw [mul_comm] at h
  exact_mod_cast h

private theorem pair_spec {Q : Finset ℕ} {C R : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) {z : Σ _ : ℕ, ℕ} (hz : z ∈ pairs Q C R) :
    z.1.Prime ∧ z.2.Prime ∧ C*(z.1*z.2) < R := by
  obtain ⟨hq,hp⟩ := mem_sigma.mp hz
  have hq' := hQ z.1 hq
  have hp' := Nat.prime_of_mem_primesLE hp
  refine ⟨hq',hp',?_⟩
  have h := Nat.le_of_mem_primesLE hp
  unfold cutoff at h
  have hC : 0 < C := by
    by_contra! hn
    rw [show C = 0 by omega] at h
    simp at h
    exact hp'.ne_zero h
  have hqpos := hq'.pos
  have hppos := hp'.pos
  have hreal : (z.2:ℝ) ≤ (R:ℝ)/(2*C*z.1) :=
    (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have hprod : z.2 * (2*C*z.1) ≤ R := by
    exact_mod_cast (le_div_iff₀ (by positivity : (0:ℝ) < 2*C*z.1)).mp hreal
  rw [show z.2 * (2*C*z.1) = 2*(C*(z.1*z.2)) by ring] at hprod
  have : 0 < C*(z.1*z.2) := by positivity
  omega

/-- Fix a charged value w. Use the largest threshold among its
representations. All primes used in any pair are among those below
this threshold in w, and there are at most four such primes. -/
private theorem multiplicity (R : ℕ → ℕ) (w : ℕ)
    (A : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ))
    (ha : ∀ z ∈ A, 0 < z.1 ∧ z.2.1.Prime ∧ z.2.2.Prime ∧ z.2.1 < R z.1 ∧
        z.2.2 < R z.1 ∧ (z.1.primeFactors.filter (fun p => p < R z.1)).card ≤ 2 ∧
        z.1 * (z.2.1 * z.2.2) = w) : A.card ≤ 16 := by
  by_cases h : A.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨z,hz,hmax⟩ := exists_max_image A (fun t => R t.1) h
  obtain ⟨hb,hq,hp,_,_,ht,hval⟩ := ha z hz
  let S := z.1.primeFactors.filter (fun p => p < R z.1)
  let T := insert z.2.1 (insert z.2.2 S)
  have ht' : T.card ≤ 4 := by
    have hq' := card_insert_le z.2.1 (insert z.2.2 S)
    have hp' := card_insert_le z.2.2 S
    change S.card ≤ 2 at ht
    unfold T
    omega
  have hmem (p : ℕ) (hp' : p.Prime) (hle : p < R z.1) (hd : p ∣ w) : p ∈ T := by
    rw [← hval] at hd
    rcases hp'.dvd_mul.mp hd with hd | hd
    · exact mem_insert_of_mem (mem_insert_of_mem
        (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp',hd,hb.ne'⟩,hle⟩))
    rcases hp'.dvd_mul.mp hd with hd | hd
    · rw [(Nat.prime_dvd_prime_iff_eq hp' hq).mp hd]
      exact mem_insert_self _ _
    · rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hd]
      exact mem_insert_of_mem (mem_insert_self _ _)
  have hc : A.card ≤ (T ×ˢ T).card := by
    apply card_le_card_of_injOn (fun t => (t.2.1,t.2.2))
    · intro t hh
      obtain ⟨_,hq',hp',hl1,hl2,_,he⟩ := ha t hh
      apply mem_product.mpr
      refine ⟨hmem _ hq' (hl1.trans_le (hmax _ hh)) ?_,
        hmem _ hp' (hl2.trans_le (hmax _ hh)) ?_⟩
      · rw [← he]
        exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
      · rw [← he]
        exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
    · rintro ⟨b,q,p⟩ h1 ⟨b',q',p'⟩ h2 he
      have hi := ha _ h1
      have hj := ha _ h2
      change (q,p) = (q',p') at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨_,hq',hp',_,_,_,he1⟩ := hi
      obtain ⟨_,_,_,_,_,_,he2⟩ := hj
      have hb' : b = b' := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hq'.pos hp'.pos)
        (he1.trans he2.symm)
      subst b'
      rfl
  rw [card_product] at hc
  exact hc.trans (Nat.mul_le_mul ht' ht')

/-- Uniform scarcity of pairs with large prime r and all b*j forced.
Only distinct prime factors below r are counted in the hypothesis. -/
theorem forced_pairs (C M : ℕ) (hC : 0 < C) :
    ∃ K : ℕ, ∀ (W : Finset ℕ) (P : Finset (ℕ × ℕ)),
      (∀ z ∈ P, 0 < z.1 ∧ z.2.Prime ∧ K < z.2 ∧
        (z.1.primeFactors.filter (fun p => p < z.2)).card ≤ 2 ∧
        ∀ j : ℕ, 0 < j → C*j < z.2 → z.1*j ∈ W) →
      M * P.card ≤ W.card := by
  classical
  obtain ⟨Q,K,hQ,hK⟩ := abundant C M hC
  refine ⟨K,?_⟩
  intro W P h
  let B := P.image Prod.fst
  let F (b : ℕ) := P.filter (fun z => z.1 = b)
  have hmax (b : ℕ) (hb : b ∈ B) :
      ∃ r : ℕ, (b,r) ∈ P ∧ ∀ z ∈ F b, z.2 ≤ r := by
    obtain ⟨z,hz,he⟩ := mem_image.mp hb
    have hne : (F b).Nonempty := ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
    obtain ⟨⟨u,r⟩,hur,hbest⟩ := exists_max_image (F b) Prod.snd hne
    obtain ⟨hmem,hb'⟩ := mem_filter.mp hur
    change u = b at hb'
    subst u
    exact ⟨r,hmem,hbest⟩
  choose! R hR using hmax
  have hf (b : ℕ) (hb : b ∈ B) : (F b).card ≤ Nat.primeCounting (R b) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      exact Nat.mem_primesLE.mpr ⟨(hR b hb).2 z hz,(h z (mem_filter.mp hz).1).2.1⟩
    · intro z hz t ht he
      exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp ht).2.symm) he
  have hsum : ∑ b ∈ B, (F b).card = P.card := by
    simpa only [sum_const, smul_eq_mul, mul_one, F] using
      (sum_fiberwise_of_maps_to (s := P) (t := B) (g := Prod.fst)
        (fun z hz => mem_image_of_mem Prod.fst hz) (fun _ => 1 : ℕ × ℕ → ℕ))
  let A := B.sigma (fun b => pairs Q C (R b))
  have hlow : 16 * (M * P.card) ≤ A.card := by
    rw [← mul_assoc, ← hsum, mul_sum]
    unfold A
    rw [card_sigma]
    exact sum_le_sum fun b hb =>
      (Nat.mul_le_mul_left _ (hf b hb)).trans (hK _ (h _ (hR b hb).1).2.2.1)
  let pay (t : Σ _ : ℕ, Σ _ : ℕ, ℕ) := t.1 * (t.2.1 * t.2.2)
  have ha (z : Σ _ : ℕ, Σ _ : ℕ, ℕ) (hz : z ∈ A) :
      0 < z.1 ∧ z.2.1.Prime ∧ z.2.2.Prime ∧ z.2.1 < R z.1 ∧
        z.2.2 < R z.1 ∧ (z.1.primeFactors.filter (fun p => p < R z.1)).card ≤ 2 ∧
        pay z ∈ W := by
    obtain ⟨hb,hqp⟩ := mem_sigma.mp hz
    obtain ⟨hp0,_,_,hfac,hforced⟩ := h _ (hR _ hb).1
    obtain ⟨hq,hp,hlt⟩ := pair_spec hQ hqp
    have hlt' := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hC) hlt
    exact ⟨hp0,hq,hp,(Nat.le_mul_of_pos_right _ hp.pos).trans_lt hlt',
      (Nat.le_mul_of_pos_left _ hq.pos).trans_lt hlt',hfac,
      hforced _ (Nat.mul_pos hq.pos hp.pos) hlt⟩
  have hpay (z) (hz : z ∈ A) : pay z ∈ W := (ha z hz).2.2.2.2.2.2
  have hup : A.card ≤ 16 * W.card := by
    have htot : ∑ w ∈ W, (A.filter (fun z => pay z = w)).card = A.card := by
      simpa only [sum_const, smul_eq_mul, mul_one] using
        sum_fiberwise_of_maps_to hpay (fun _ => (1:ℕ))
    rw [← htot, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro w _
    apply multiplicity R w
    intro z hz
    obtain ⟨hh,he⟩ := mem_filter.mp hz
    obtain ⟨hp0,hq,hp,hlt1,hlt2,hfac,_⟩ := ha z hh
    exact ⟨hp0,hq,hp,hlt1,hlt2,hfac,he⟩
  exact Nat.le_of_mul_le_mul_left (hlow.trans hup) (by decide : 0 < 16)

/-- Primes have zero natural density, with an arbitrary fixed multiplier. -/
theorem prime_bound (M : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, M * Nat.primeCounting N ≤ N := by
  apply eventually_atTop.mp
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop ((4:ℝ)*M + 1))
  have hupper := ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))
  filter_upwards [hlog, hupper] with N hl hu
  change (4:ℝ)*M + 1 ≤ Real.log N at hl
  change (Nat.primeCounting ⌊(N:ℝ)⌋₊ : ℝ) ≤ (Real.log 4 + 1)*N/Real.log N at hu
  rw [Nat.floor_natCast] at hu
  have hpos : 0 < Real.log N := lt_of_lt_of_le (by positivity) hl
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hm : (M:ℝ)*(Real.log 4 + 1) ≤ Real.log N := by
    nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ M)]
  have res : (M:ℝ)*Nat.primeCounting N ≤ N := by
    apply le_of_mul_le_mul_right _ hpos
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).mp hu) (by positivity : (0:ℝ) ≤ M)).trans ?_
    rw [← mul_assoc, mul_comm (N:ℝ)]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  exact_mod_cast res

end Triangle.Rough

namespace Triangle.Rough
open Finset

/-- A proper divisor d, optionally multiplied by a bounded factor q,
covers all multiples in the indicated initial interval. -/
def spoiled (V : Finset ℕ) (C k n : ℕ) : Prop :=
  ∃ d q : ℕ, d ∣ n ∧ d < n ∧ 0 < q ∧ q ≤ k ∧ (q*d).primeFactors.card ≤ 2 ∧
    ∀ w : ℕ, 0 < w → q*d ∣ w → C*w < n → w ∈ V

theorem two_primes_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).primeFactors.card ≤ 2 := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
  exact (card_union_le _ _).trans (by simp)

theorem few_primes (M : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ p ≤ N+1) → M*S.card ≤ N := by
  obtain ⟨N₀,hN₀⟩ := prime_bound (2*M)
  refine ⟨N₀+1, ?_⟩
  intro N hN S hS
  have hsub : S ⊆ (N+1).primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr (hS p hp).symm
  have hle := card_le_card hsub
  rw [Nat.primesLE_card_eq_primeCounting] at hle
  have hi := (Nat.mul_le_mul_left (2*M) hle).trans (hN₀ (N+1) (by omega))
  rw [mul_assoc] at hi
  omega

private theorem of_spoiled {K C k n : ℕ} {V : Finset ℕ}
    (hn : 0 < n) (hr : ∀ p : ℕ, p.Prime → p ∣ n → K < p)
    (h : spoiled V C k n) :
    ∃ q b r : ℕ, 0 < q ∧ q ≤ k ∧ b*r = q*n ∧ 0 < b ∧ r.Prime ∧ K < r ∧
      (b.primeFactors.filter (fun p => p < r)).card ≤ 2 ∧
      ∀ j : ℕ, 0 < j → C*(k+1)*j < r → b*j ∈ V := by
  obtain ⟨d,q,hd,hdn,hq,hqk,hcard,hall⟩ := h
  obtain ⟨a,ha⟩ := hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos ⟨a,ha⟩ hn
  have hne : a ≠ 1 := by
    intro h1
    rw [h1,mul_one] at ha
    omega
  let r := a.minFac
  have hp : r.Prime := Nat.minFac_prime hne
  obtain ⟨t,ht⟩ : r ∣ a := Nat.minFac_dvd a
  have htpos : 0 < t := by
    by_contra! hh
    rw [ht,show t = 0 by omega,mul_zero,mul_zero] at ha
    omega
  have hdv : r ∣ n := by rw [ha,ht]; exact dvd_mul_of_dvd_right (dvd_mul_right r t) d
  have hb : 0 < q*d*t := by positivity
  refine ⟨q,q*d*t,r,hq,hqk,?_,hb,hp,hr r hp hdv,?_,?_⟩
  · rw [ha,ht]
    ring
  · refine (card_le_card ?_).trans hcard
    intro p hmem
    obtain ⟨hfac,hlt⟩ := mem_filter.mp hmem
    obtain ⟨hp',hdv',_⟩ := Nat.mem_primeFactors.mp hfac
    rcases hp'.dvd_mul.mp hdv' with hdv'|hdv'
    · exact Nat.mem_primeFactors.mpr ⟨hp',hdv',by positivity⟩
    · have hpdiv : p ∣ a := by rw [ht]; exact dvd_mul_of_dvd_right hdv' _
      exact False.elim (hlt.not_ge (Nat.minFac_le_of_dvd hp'.two_le hpdiv))
  · intro j hj hlt
    apply hall _ (by positivity)
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hsmall : C*q*j < r := lt_of_le_of_lt
      (Nat.mul_le_mul_right j (Nat.mul_le_mul_left C (by omega : q ≤ k+1))) hlt
    rw [ha,ht]
    calc
      _ = (C*q*j)*(d*t) := by ring
      _ < r*(d*t) := Nat.mul_lt_mul_of_pos_right hsmall (by positivity)
      _ = _ := by ring

/-- Uniformly few rough values can have such a cover by a proper divisor. -/
theorem few_spoiled (M C k : ℕ) (hC : 0 < C) :
    ∃ K : ℕ, ∀ (V S : Finset ℕ),
      (∀ n ∈ S, 0 < n ∧ (∀ p : ℕ, p.Prime → p ∣ n → K < p) ∧ spoiled V C k n) →
      M*S.card ≤ V.card := by
  classical
  obtain ⟨K,hK⟩ := forced_pairs (C*(k+1)) ((k+1)*M) (by positivity)
  refine ⟨K, ?_⟩
  intro V S hs
  have ha (n : ℕ) (hn : n ∈ S) :=
    of_spoiled (hs n hn).1 (hs n hn).2.1 (hs n hn).2.2
  choose! q b r hdata using ha
  let T (i : ℕ) := S.filter (fun n => q n = i)
  let f (n : ℕ) := (b n, r n)
  have hbound (i : ℕ) : (k+1)*M*(T i).card ≤ V.card := by
    have hi : Set.InjOn f (↑(T i) : Set ℕ) := by
      intro n hn m hm he
      obtain ⟨hn,hni⟩ := mem_filter.mp hn
      obtain ⟨hm,hmi⟩ := mem_filter.mp hm
      obtain ⟨hq,_,hn',_⟩ := hdata n hn
      obtain ⟨_,_,hm',_⟩ := hdata m hm
      obtain ⟨hb,hr⟩ := Prod.mk.inj (show (b n,r n) = (b m,r m) from he)
      rw [hb,hr,hm',hmi,← hni] at hn'
      exact Nat.eq_of_mul_eq_mul_left hq hn'.symm
    rw [← card_image_of_injOn hi]
    apply hK V
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact (hdata n (mem_filter.mp hn).1).2.2.2
  have hsum : ∑ i ∈ range (k+1), (T i).card = S.card := by
    have hf (n : ℕ) (hn : n ∈ S) : q n ∈ range (k+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (hdata n hn).2.1)
    simpa only [sum_const, smul_eq_mul, mul_one, T] using
      (sum_fiberwise_of_maps_to hf (fun _ => (1 : ℕ)))
  have htot : (∑ i ∈ range (k+1), (k+1)*M*(T i).card) ≤
      ∑ _i ∈ range (k+1), V.card := sum_le_sum (fun i _ => hbound i)
  rw [← mul_sum, hsum, sum_const, card_range, smul_eq_mul, mul_assoc] at htot
  exact Nat.le_of_mul_le_mul_left htot (Nat.succ_pos k)

end Triangle.Rough

namespace Triangle.Mesh
open Finset Exact Rough
variable {a : ℕ → ℕ → ℕ} {R : ℕ} {i : Pt}

/-- A nonprime upper entry that neither drops too far nor supplies
many early multiples must have the rigid two-prime form. -/
theorem rigid (h : Greedy a) (hi : i ∈ inner R) {C k : ℕ} (hk : 0 < k)
    (hn : ¬ (val a i).Prime) (hscale : val a i ≤ C*val a (x i))
    (hs : ¬ spoiled (vals a (before R)) C k (val a i)) :
    Good (val a) i ∧ rough k (val a (v i)) ∧ rough k (val a (y i)) := by
  obtain ⟨⟨p,hp,hpu,hpy⟩,⟨q,hq,hqu,hqv⟩⟩ := edge_primes h hi
  have hpos : 0 < val a i := Nat.one_pos.trans (pos h (inside hi).1)
  have small (d b : ℕ) (hd : d ∣ val a i) (hb : 0 < b) (hk' : b ≤ k)
      (hcnt : (b*d).primeFactors.card ≤ 2) (hm : meets (val a) i (b*d)) :
      val a i = d := by
    have hle := Nat.le_of_dvd hpos hd
    by_contra hne
    apply hs
    refine ⟨d,b,hd,by omega,hb,hk',hcnt,?_⟩
    intro w hw hdw hw'
    have hlt : w < val a (x i) := by
      by_contra! hg
      exact hw'.not_ge (hscale.trans (Nat.mul_le_mul_left C hg))
    exact force h hi hm w hw hdw hlt
  have nop (r : ℕ) (hr : r.Prime) (hru : r ∣ val a i) (hrv : r ∣ val a (v i))
      (hry : r ∣ val a (y i)) : False := by
    have eq := small r 1 hru Nat.one_pos hk (by simp [hr.primeFactors]) (by
      rw [one_mul]
      exact ⟨common hr.pos hr dvd_rfl hru, common hr.pos hr dvd_rfl hrv,
        common hr.pos hr dvd_rfl hry⟩)
    exact hn (eq.symm ▸ hr)
  have hsv : ¬ p ∣ val a (v i) := fun hd => nop p hp hpu hd hpy
  have hty : ¬ q ∣ val a (y i) := nop q hq hqu hqv
  have hne : p ≠ q := fun he => hsv (he.symm ▸ hqv)
  have hd := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hpu hqu
  have hprod := Nat.mul_pos hp.pos hq.pos
  have heq := small (p*q) 1 hd Nat.one_pos hk (by rw [one_mul]; exact two_primes_card hp hq) (by
    rw [one_mul]
    exact ⟨common hprod hp (dvd_mul_right _ _) hpu, common hprod hq (dvd_mul_left _ _) hqv,
      common hprod hp (dvd_mul_right _ _) hpy⟩)
  refine ⟨geometry_good h hi ⟨p,q,hp,hq,hne,heq,hpy,hty,hqv,hsv⟩,?_,?_⟩
  · intro r hr hrv
    by_contra! hrk
    have h := Nat.mul_pos hr.pos hp.pos
    have he := small p r hpu hr.pos hrk (two_primes_card hr hp)
      ⟨common h hp (dvd_mul_left _ _) hpu, common h hr (dvd_mul_right _ _) hrv,
        common h hp (dvd_mul_left _ _) hpy⟩
    exact hn (he.symm ▸ hp)
  · intro r hr hry
    by_contra! hrk
    have h := Nat.mul_pos hr.pos hq.pos
    have he := small q r hqu hr.pos hrk (two_primes_card hr hq)
      ⟨common h hq (dvd_mul_left _ _) hqu, common h hq (dvd_mul_left _ _) hqv,
        common h hr (dvd_mul_right _ _) hry⟩
    exact hn (he.symm ▸ hq)

end Triangle.Mesh

/-! Counting exceptional cells over the first R full rows. A finite
iteration in place of a diagonal subsequence argument suffices. -/
namespace Triangle.Mesh
open Finset Exact Rough
open scoped Classical

private theorem add_three {a b c n M : ℕ} (ha : 3*M*a ≤ n) (hb : 3*M*b ≤ n)
    (hc : 3*M*c ≤ n) : M*(a+b+c) ≤ n := by
  simp only [mul_add, mul_assoc] at *
  omega

private theorem add_four {a b c d n M : ℕ} (ha : 4*M*a ≤ n) (hb : 4*M*b ≤ n)
    (hc : 4*M*c ≤ n) (hd : 4*M*d ≤ n) : M*(a+b+c+d) ≤ n := by
  simp only [mul_add, mul_assoc] at *
  omega

theorem one_level {a : ℕ → ℕ → ℕ} (h : Greedy a) (M k : ℕ) (hk : 0 < k) :
    ∃ K R₀ : ℕ, 0 < K ∧ ∀ R ≥ R₀, ∃ E : Finset Pt, M*E.card ≤ before R ∧
      ∀ i ∈ area R, rough K (val a i) → i ∉ E →
        i ∈ inner R ∧ Good (val a) i ∧ rough k (val a (v i)) ∧ rough k (val a (y i)) := by
  obtain ⟨C,hC,falls⟩ := few_falls (4*M)
  obtain ⟨K,sp⟩ := few_spoiled (4*M) C k hC
  obtain ⟨N₀,pr⟩ := few_primes (4*M)
  refine ⟨K+1, N₀ + 24*M + 2, Nat.succ_pos _, ?_⟩
  intro R hR
  let N := before R
  have hsize : 2*N = R*(R+1) := size R
  have hnr : R ≤ N := by nlinarith
  have hN : N₀ ≤ N := by omega
  let B := area R \ inner R
  let P := (area R).filter (fun i => (val a i).Prime)
  let D := (inner R).filter (fun i => C*val a (x i) < val a i)
  let S := (area R).filter (fun i => rough (K+1) (val a i) ∧ spoiled (vals a N) C k (val a i))
  have hb : 4*M*B.card ≤ N := by
    have hc : B.card ≤ 3*R := count_boundary R
    have hh : 24*M ≤ R := by omega
    nlinarith [Nat.mul_le_mul_left (4*M) hc,Nat.mul_le_mul_right R hh]
  have hp : 4*M*P.card ≤ N := by
    have hinj : Set.InjOn (val a) (↑P : Set Pt) :=
      (val_inj h R).mono (fun _ h => (mem_filter.mp h).1)
    rw [← card_image_of_injOn hinj]
    refine pr N hN _ ?_
    intro p hmem
    obtain ⟨⟨r,c⟩,hi,rfl⟩ := mem_image.mp hmem
    obtain ⟨hcell,hprim⟩ := mem_filter.mp hi
    obtain ⟨hc,hslot⟩ := mem_cells.mp hcell
    refine ⟨hprim,prime_limit h (by omega : 2 ≤ N+1) (norun a N) r c hslot hc _ hprim dvd_rfl⟩
  have hd : 4*M*D.card ≤ N := falls a R h (for_jump h R)
  have hs : 4*M*S.card ≤ N := by
    have hinj : Set.InjOn (val a) (↑S : Set Pt) :=
      (val_inj h R).mono (fun _ h => (mem_filter.mp h).1)
    rw [← card_image_of_injOn hinj]
    apply le_trans _ (vcard a N)
    refine sp (vals a N) _ ?_
    intro n hmem
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    obtain ⟨ha,hr,hs'⟩ := mem_filter.mp hi
    exact ⟨Nat.one_pos.trans (pos h ha), fun p hp hpd =>
      Nat.lt_trans (Nat.lt_succ_self K) (hr p hp hpd),hs'⟩
  refine ⟨B ∪ P ∪ D ∪ S, ?_, ?_⟩
  · apply le_trans _ (add_four hb hp hd hs)
    apply Nat.mul_le_mul_left
    have h1 := card_union_le B P
    have h2 := card_union_le (B ∪ P) D
    have h3 := card_union_le (B ∪ P ∪ D) S
    omega
  intro i ha hr he
  simp only [mem_union,not_or] at he
  have hi : i ∈ inner R := by
    by_contra hh
    exact he.1.1.1 (mem_sdiff.mpr ⟨ha,hh⟩)
  refine ⟨hi, rigid (C := C) h hi hk ?_ ?_ ?_⟩
  · intro hpr
    exact he.1.1.2 (mem_filter.mpr ⟨ha,hpr⟩)
  · by_contra! hlt
    exact he.1.2 (mem_filter.mpr ⟨hi,hlt⟩)
  · intro hsp
    exact he.2 (mem_filter.mpr ⟨ha,hr,hsp⟩)

/-- A very rough value forces an entire triangle of rigid cells below it,
apart from a set of starting points of arbitrarily small relative size. -/
theorem many_levels {a : ℕ → ℕ → ℕ} (h : Greedy a) (j M : ℕ) :
    ∃ K R₀ : ℕ, 0 < K ∧ ∀ R ≥ R₀, ∃ E : Finset Pt, M*E.card ≤ before R ∧
      ∀ i ∈ area R, rough K (val a i) → i ∉ E → patch (val a) j i := by
  induction j generalizing M with
  | zero =>
    exact ⟨1,0,Nat.one_pos,fun R _ => ⟨∅,by simp,fun _ _ _ _ => trivial⟩⟩
  | succ j ih =>
    obtain ⟨k,r,hk,hchild⟩ := ih (3*M)
    obtain ⟨K,r',hK,htop⟩ := one_level h (3*M) k hk
    refine ⟨K,max r r',hK,?_⟩
    intro R hR
    obtain ⟨E,he,he'⟩ := htop R (le_of_max_le_right hR)
    obtain ⟨F,hf,hf'⟩ := hchild R (le_of_max_le_left hR)
    let V := (inner R).filter (fun i => v i ∈ F)
    let Y := (inner R).filter (fun i => y i ∈ F)
    have hv : V.card ≤ F.card := card_le_card_of_injOn v
      (fun _ hi => (mem_filter.mp hi).2) ((injV R).mono fun _ hi => (mem_filter.mp hi).1)
    have hy : Y.card ≤ F.card := card_le_card_of_injOn y
      (fun _ hi => (mem_filter.mp hi).2) injY.injOn
    refine ⟨E ∪ V ∪ Y,?_,?_⟩
    · apply le_trans _ (add_three he hf hf)
      apply Nat.mul_le_mul_left
      have h1 := card_union_le E V
      have h2 := card_union_le (E ∪ V) Y
      omega
    intro i hi hr hne
    simp only [mem_union,not_or] at hne
    obtain ⟨hin,hg,hv',hy'⟩ := he' i hi hr hne.1.1
    exact ⟨hg,hf' _ (inside hin).2.1 hv' (fun hm => hne.1.2 (mem_filter.mpr ⟨hin,hm⟩)),
      hf' _ (inside hin).2.2.1 hy' (fun hm => hne.2 (mem_filter.mpr ⟨hin,hm⟩))⟩

/-- For any prescribed fraction, a fixed cutoff eventually leaves fewer
than that fraction of entries without a prime at or below the cutoff. -/
theorem uniform_rough {a : ℕ → ℕ → ℕ} (h : Greedy a) :
    ∀ M : ℕ, ∃ K R₀ : ℕ, ∀ R ≥ R₀,
      M * ((area R).filter (fun i => rough K (val a i))).card ≤ before R := by
  intro M
  obtain ⟨K,R₀,_,hr⟩ := many_levels h 9 M
  refine ⟨K,R₀,?_⟩
  intro R hR
  obtain ⟨E,he,he'⟩ := hr R hR
  apply le_trans _ he
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨ha,hk⟩ := mem_filter.mp hi
  by_contra hn
  exact no_patch (he' i ha hk hn)

end Triangle.Mesh

/-! If few entries have no small prime factor, few entries can be large
relative to the number of slots. A single factorial suffices as a cover. -/
namespace Triangle.Mesh
open Finset Exact OMA.S_oeis_a394409
open scoped Classical

namespace Cutoff

private def child0 (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1,p.2)
private def child1 (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 1,p.2 + 1)
private def sideways (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1, if p.1 % 2 = 1 then p.2 + 1 else p.2 - 1)

private def successors (B : Finset (ℕ × ℕ)) :=
  B.image child0 ∪ B.image child1 ∪ B.image sideways

private theorem card_successors (B : Finset (ℕ × ℕ)) :
    (successors B).card ≤ 3 * B.card := by
  unfold successors
  calc
    _ ≤ (B.image child0 ∪ B.image child1).card + (B.image sideways).card := card_union_le _ _
    _ ≤ (B.image child0).card + (B.image child1).card + (B.image sideways).card :=
      Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ B.card + B.card + B.card :=
      Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) card_image_le
    _ = _ := by omega

private theorem mem_successors {B : Finset (ℕ × ℕ)} {r c s d : ℕ}
    (hb : (s,d) ∈ B) (he : Earlier r c s d) (hn : UpperOrSideNeighbor r c s d) :
    (r,c) ∈ successors B := by
  unfold successors
  rcases hn with ⟨hr, hc|hc⟩ | ⟨hr, hc⟩
  · exact mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨(s,d), hb, Prod.ext hr hc⟩))
  · exact mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(s,d), hb, Prod.ext hr hc⟩))
  · subst s
    apply mem_union_right
    refine mem_image.mpr ⟨(r,d), hb, ?_⟩
    unfold sideways Earlier at *
    refine Prod.ext rfl ?_
    dsimp
    split_ifs at * <;> omega


/-- Missing one of the first N+1 forced multiples is impossible. -/
private theorem count_large {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {N K R : ℕ} (hn : 0 < N) (hR : N ≤ before R) :
    ((cells N).filter (fun p => (2*K.factorial)*N < a p.1 p.2)).card ≤
       3 * ((area R).filter (fun i => rough K (val a i))).card := by
  let B := (area R).filter (fun i => rough K (val a i))
  refine (card_le_card ?_).trans (card_successors B)
  rintro ⟨r,c⟩ hh
  obtain ⟨hc,hbig⟩ := mem_filter.mp hh
  obtain ⟨hc,hs⟩ := mem_cells.mp hc
  change (2*K.factorial)*N < a r c at hbig
  have hfact := Nat.factorial_pos K
  have hbound : K.factorial * (N+1) < a r c := by
    apply lt_of_le_of_lt _ hbig
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hr : 0 < r := by
    by_contra! hz
    rw [show r=0 by omega,show c=0 by omega,h.1] at hbig
    have hmul := Nat.le_mul_of_pos_right (2*K.factorial) hn
    omega
  by_contra hbad
  have hsub : (Icc 1 (N+1)).image (fun j => K.factorial*j) ⊆ vals a N := by
    intro n hn'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn'
    have hj1 := (mem_Icc.mp hj).1
    have hj2 := (mem_Icc.mp hj).2
    have hv := Nat.mul_pos hfact hj1
    by_contra miss
    apply ((Nat.mul_le_mul_left K.factorial hj2).trans_lt hbound).not_ge
    apply (h.2 r c hr hc).2
    refine ⟨hv, ?_, ?_⟩
    · intro s d hd he heq
      exact miss (mem_image.mpr ⟨(s,d),mem_cells.mpr ⟨hd,(earlier_slot hd he).trans hs⟩,heq⟩)
    · intro s d hd he hadj
      have hi : (s,d) ∈ area R := mem_cells.mpr
        ⟨hd,((earlier_slot hd he).trans hs).trans_le hR⟩
      have hnr : ¬rough K (a s d) := by
        intro ht
        exact hbad (mem_successors (B := B) (mem_filter.mpr ⟨hi,ht⟩) he hadj)
      unfold rough at hnr
      push Not at hnr
      obtain ⟨p,hp,hpn,hpk⟩ := hnr
      have hpf := Nat.dvd_factorial hp.pos hpk
      exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv)
        (Nat.dvd_gcd (dvd_mul_of_dvd_left hpf _) hpn))
  have hi := (card_le_card hsub).trans (vcard a N)
  rw [card_image_of_injective _ (show Function.Injective (fun j => K.factorial*j) from
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hfact he),Nat.card_Icc] at hi
  omega

end Cutoff

/-- Uniform passage from rough-entry scarcity on whole rows to size
tightness for prefixes ending at any position. -/
theorem tight {a : ℕ → ℕ → ℕ} (h : Greedy a)
    (hr : ∀ M : ℕ, ∃ K R₀ : ℕ, ∀ R ≥ R₀,
      M * ((area R).filter (fun i => rough K (val a i))).card ≤ before R) :
    ∀ M : ℕ, ∃ C N₀ : ℕ, ∀ N ≥ N₀,
      M * ((cells N).filter (fun p => C*N < a p.1 p.2)).card ≤ N := by
  intro M
  obtain ⟨K,R₀,hbad⟩ := hr (9*M)
  refine ⟨2*K.factorial, before R₀+1, ?_⟩
  intro N hn
  have hn' : 0 < N := by omega
  obtain ⟨R,c,hc,hs⟩ := slot_covered N
  have hN : N < before (R+1) := hs ▸ slot_bound hc
  have hR₀ : R₀ ≤ R+1 := by
    by_contra! hl
    have hle := before_mono hl.le
    omega
  have hR : R ≤ before R := by
    have lower (i : ℕ) : i ≤ before i := by
      induction i with
      | zero => omega
      | succ r ih => rw [before_succ]; omega
    exact lower R
  have hsize : before (R+1) ≤ 3*N := by
    rw [before_succ]
    unfold slot at hs
    omega
  have hcount := Cutoff.count_large h (K := K) hn' hN.le
  have hbig := (hbad _ hR₀).trans hsize
  let b := ((area (R+1)).filter (fun i => rough K (val a i))).card
  have hmb : M * (3*b) ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3)
    rw [show 3 * (M * (3*b)) = 9*M*b by ring]
    exact hbig
  exact (Nat.mul_le_mul_left M hcount).trans hmb

end Triangle.Mesh

namespace Triangle.Swaps
open Finset Real
noncomputable section

private theorem log_small {x : ℝ} (hx : 10^16 ≤ x) : Real.log x ≤ Real.sqrt x / 100 := by
  have hp : 0 < x := by linarith
  have hs := Real.sq_sqrt hp.le
  have hs' := Real.sq_sqrt (Real.sqrt_nonneg x)
  have h1 : 10^8 ≤ Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]
  have h2 : 10^4 ≤ Real.sqrt (Real.sqrt x) := by
    nlinarith [Real.sqrt_nonneg (Real.sqrt x)]
  have h3 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (Real.sqrt x))
  rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hp.le] at h3
  nlinarith

private theorem theta_large {m : ℕ} (hm : 10^16 ≤ m) :
    (m:ℝ)/2 ≤ Chebyshev.theta m := by
  have h : (10:ℝ)^16 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have he : Real.sqrt ((m:ℝ)+1) ≤ (m:ℝ) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ)+1)]
  have h1 := log_small (x := (m:ℝ)+1) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left (log_small h) (Real.sqrt_nonneg (m:ℝ))
  refine le_trans ?_ (Chebyshev.theta_ge m)
  nlinarith [Real.sq_sqrt hp.le, mul_lt_mul_of_pos_right Real.log_two_gt_d9 hp]

theorem mass_lower (n : ℕ) (hn : 0 < n) :
    (2:ℝ)*10^18*n ≤ ∑ p ∈ (8*10^18*n).primesLE \ (10^18*n).primesLE, Real.log (p : ℕ) := by
  have hs : (10^18*n).primesLE ⊆ (8*10^18*n).primesLE := by
    intro p hp
    obtain ⟨h,h'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,h'⟩
  rw [← add_le_add_iff_right (∑ p ∈ (10^18*n).primesLE, Real.log (p : ℕ)), sum_sdiff hs,
      ← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_sum_primesLE_log]
  have h1 := theta_large (m := 8*10^18*n) (by omega)
  have h2 := Chebyshev.theta_le_log4_mul_x (x := ((10^18*n : ℕ):ℝ)) (by positivity)
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h2
  push_cast at h1 h2 ⊢
  nlinarith [mul_lt_mul_of_pos_right Real.log_two_lt_d9 (by positivity : (0:ℝ) < n)]

private theorem short_choose {m n : ℕ} (_hn : 0 < n) (hh : n ≤ m) (hm : m ≤ 8*10^18*n) :
    Real.log (m.choose n) ≤ 70*(n:ℝ) := by
  let H : ℝ := 10^18
  have hp : 0 < H := by unfold H; positivity
  have hc : 0 < (m.choose n : ℝ) := by exact_mod_cast Nat.choose_pos hh
  have ht : (1:ℝ)^n * H^(m-n) * m.choose n ≤ (1+H)^m := by
    rw [add_pow]
    exact single_le_sum (f := fun i => (1:ℝ)^i * H^(m-i) * m.choose i)
      (fun _ _ => by positivity) (mem_range.mpr (by omega : n < m+1))
  rw [one_pow, one_mul] at ht
  have hl := Real.log_le_log (by positivity) ht
  rw [Real.log_mul (by positivity) hc.ne',Real.log_pow H (m-n),Real.log_pow (1+H) m,Nat.cast_sub hh] at hl
  have ha := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+H)/H)
  rw [Real.log_div (by positivity) hp.ne'] at ha
  have hb := Real.log_le_log hp (show H ≤ (2:ℝ)^60 by unfold H; norm_num)
  rw [Real.log_pow 2 60] at hb
  have hc' : Real.log H ≤ 60 := by push_cast at hb; linarith [Real.log_two_lt_d9]
  have hr : (m:ℝ) ≤ 8*10^18*(n:ℝ) := by exact_mod_cast hm
  have hb' := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) m)
  rw [show (1+H)/H-1 = (1:ℝ)/10^18 by unfold H; norm_num] at hb'
  have haux : (m:ℝ)*(1/10^18) ≤ 8*n := by
    exact (mul_le_mul_of_nonneg_right hr (by norm_num : (0:ℝ) ≤ 1/10^18)).trans_eq (by ring)
  have hc2 := mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) n)
  linarith only [hl, hb'.trans haux, hc2, Nat.cast_nonneg (α := ℝ) n]

theorem small_mass {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 10^18*n < p ∧ p ≤ 8*10^18*n)
    (hs' : ∀ p ∈ S, ∀ q ∈ S, p < q+n) :
    ∑ p ∈ S, Real.log (p : ℕ) ≤ 70*(n:ℝ) := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨m,hM,hmax⟩ := exists_max_image S id h
  have ht := hs m hM
  have hh : n ≤ m := by omega
  have hc := Nat.choose_pos hh
  have hsub : S ⊆ (m.choose n).primeFactors := by
    intro p hp
    obtain ⟨hpp,hp1,_⟩ := hs p hp
    have h2 := hs' m hM p hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpp.dvd_choose (by omega) (by omega) (hmax p hp),hc.ne'⟩
  have hd := (prod_dvd_prod_of_subset S _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd _)
  have hlo := Nat.le_of_dvd hc hd
  have hpos (p : ℕ) (hp : p ∈ S) : (0:ℝ)<p := by exact_mod_cast (hs p hp).1.pos
  rw [← Real.log_prod (fun p hp => (hpos p hp).ne')]
  exact (Real.log_le_log (prod_pos hpos) (by rw [← Nat.cast_prod]; exact_mod_cast hlo)).trans (short_choose hn hh ht.2.2)

end
end Triangle.Swaps

namespace Triangle.Swaps
open Finset Real Filter
noncomputable section

abbrev Pair := ℕ × ℕ

def Near (p q : ℕ) : Prop :=
  (10^19+1)*q ≤ 10^19*p ∧ 100000*p ≤ 100001*q

structure Good (P : Finset Pair) : Prop where
  props : ∀ z ∈ P, z.1.Prime ∧ z.2.Prime ∧ 5 < z.1 ∧ 5 < z.2 ∧ Near z.1 z.2
  fst : Set.InjOn Prod.fst (↑P : Set Pair)
  snd : Set.InjOn Prod.snd (↑P : Set Pair)

private theorem remainder {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 10^18*n < p ∧ p ≤ 8*10^18*n)
    (hnm : ∀ p ∈ S, ∀ q ∈ S, ¬Near p q) :
    ∑ p ∈ S, Real.log (p:ℕ) ≤ (10:ℝ)^18 * n := by
  let key := fun p : ℕ => p / (10^13*n)
  have hpos : 0 < 10^13*n := by positivity
  have hf (p : ℕ) (_hp : p ∈ S) : p < (key p+1)*(10^13*n) ∧ key p*(10^13*n) ≤ p := by
    exact ⟨(Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _), Nat.div_mul_le_self _ _⟩
  have hk (p : ℕ) (hp : p ∈ S) : key p ∈ range 800001 := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    have := hs p hp
    omega
  rw [← sum_fiberwise_of_maps_to hk]
  calc
    _ ≤ ∑ _j ∈ range 800001, 70*(n:ℝ) := by
      refine sum_le_sum fun j _ => small_mass hn _ (fun p hp => hs p (mem_filter.mp hp).1) ?_
      intro p hp q hq
      obtain ⟨hp,hpk⟩ := mem_filter.mp hp
      obtain ⟨hq,hqk⟩ := mem_filter.mp hq
      have hp' := (hf p hp).1
      rw [hpk,add_mul,one_mul] at hp'
      have hq' := (hf q hq).2
      rw [hqk] at hq'
      have := hs q hq
      by_contra! h
      exact hnm p hp q hq (by unfold Near; constructor <;> omega)
    _ ≤ _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]

private theorem local_match {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 10^18*n < p ∧ p ≤ 8*10^18*n) :
    ∃ P : Finset Pair, Good P ∧ (∀ z ∈ P, z.1 ∈ S ∧ z.2 ∈ S) ∧
    ∑ p ∈ S, Real.log (p:ℕ) ≤ (10:ℝ)^18*n + ∑ z ∈ P, (Real.log (z.1:ℝ) + Real.log (z.2:ℝ)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ht : ∃ p ∈ S, ∃ q ∈ S, Near p q
    · obtain ⟨p,hp,q,hq,hpq⟩ := ht
      have h1 := hs p hp
      have h2 := hs q hq
      have hne : q ≠ p := by unfold Near at hpq; omega
      let R := (S.erase p).erase q
      have sub : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have less : R ⊂ S := by
        refine ⟨sub,fun hh => ?_⟩
        exact notMem_erase p S ((erase_subset _ _) (hh hp))
      obtain ⟨P,g,hm,hb⟩ := ih R less (fun r hr => hs r (sub hr))
      have hf (z : Pair) (hz : z ∈ P) : z.1 ≠ p :=
        (mem_erase.mp (mem_erase.mp (hm z hz).1).2).1
      have hg (z : Pair) (hz : z ∈ P) : z.2 ≠ q := (mem_erase.mp (hm z hz).2).1
      refine ⟨insert (p,q) P,⟨?_,?_,?_⟩,?_,?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨h1.1,h2.1,by dsimp; omega,by dsimp; omega,hpq⟩
        exact g.props z hz
      · intro x hx y hy he
        rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
        · rfl
        · exact False.elim (hf y hy he.symm)
        · exact False.elim (hf x hx he)
        · exact g.fst hx hy he
      · intro x hx y hy he
        rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
        · rfl
        · exact False.elim (hg y hy he.symm)
        · exact False.elim (hg x hx he)
        · exact g.snd hx hy he
      · intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨hp,hq⟩
        exact ⟨sub (hm z hz).1,sub (hm z hz).2⟩
      · rw [sum_insert (show (p,q) ∉ P from fun hm' => hf _ hm' rfl)]
        have a := add_sum_erase S (fun p : ℕ => Real.log (p:ℝ)) hp
        have b := add_sum_erase (S.erase p) (fun p : ℕ => Real.log (p:ℝ))
          (mem_erase.mpr ⟨hne,hq⟩)
        unfold R at hb
        dsimp
        linarith
    · push Not at ht
      exact ⟨∅,⟨by simp, by simp, by simp⟩,by simp,by simpa using remainder hn S hs ht⟩

def mu (P : Finset Pair) := ∑ z ∈ P, 1/(z.1:ℝ)
def nu (P : Finset Pair) := ∑ z ∈ P, 1/(z.2:ℝ)

private theorem one_bin (j : ℕ) :
    ∃ P : Finset Pair, Good P ∧
      (∀ z ∈ P, (10^18 * 8^j < z.1 ∧ z.1 ≤ 10^18 * 8^(j+1)) ∧
        (10^18 * 8^j < z.2 ∧ z.2 ≤ 10^18 * 8^(j+1))) ∧
      1 / ((j:ℝ)+1) ≤ 1024 * mu P := by
  let n := 8^j
  have hn : 0 < n := by unfold n; positivity
  let S := (8*10^18*n).primesLE \ (10^18*n).primesLE
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 10^18*n < p ∧ p ≤ 8*10^18*n := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    exact ⟨hpr, lt_of_not_ge fun h => hn (Nat.mem_primesLE.mpr ⟨h,hpr⟩),hle⟩
  obtain ⟨P,g,hp,hb⟩ := local_match hn S hs
  have hlim : 10^18 * 8^(j+1) = 8*10^18*n := by unfold n; ring
  refine ⟨P,g,?_,?_⟩
  · intro z hz
    rw [hlim]
    exact ⟨(hs _ (hp z hz).1).2,(hs _ (hp z hz).2).2⟩
  have hlog (p : ℕ) (h : p ∈ S) : Real.log p ≤ 64*((j:ℝ)+1) := by
    have ht : (p:ℝ) ≤ 2^(64*(j+1)) := by
      have hp' := (hs p h).2.2
      exact_mod_cast hp'.trans (show 8*10^18*n ≤ 2^(64*(j+1)) by
        rw [Nat.mul_add, Nat.mul_one, pow_add, pow_mul, mul_comm]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num : 8 ≤ 2^64) j) (by norm_num))
    apply (Real.log_le_log (by exact_mod_cast (hs p h).1.pos) ht).trans
    rw [Real.log_pow]
    push_cast
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  have hj : (0:ℝ) < (j:ℝ)+1 := by positivity
  have he : (10:ℝ)^18*n ≤ (1024*10^18*n*((j:ℝ)+1))*mu P := by
    apply le_trans (b := ∑ z ∈ P, (Real.log (z.1:ℝ) + Real.log (z.2:ℝ)))
    · have hl : (2:ℝ)*10^18*n ≤ ∑ p ∈ S, Real.log (p:ℕ) := mass_lower _ hn
      linarith
    unfold mu
    rw [mul_sum]
    apply sum_le_sum
    intro z hz
    obtain ⟨h1,h2⟩ := hp z hz
    apply (add_le_add (hlog _ h1) (hlog _ h2)).trans
    have hzpos : (0:ℝ) < z.1 := by exact_mod_cast (hs _ h1).1.pos
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hzpos]
    have hle : (z.1:ℝ) ≤ 8 * 10^18 * (n:ℝ) := by exact_mod_cast (hs _ h1).2.2
    nlinarith only [mul_le_mul_of_nonneg_left hle hj.le]
  rw [div_le_iff₀ hj]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 10^18 * (n:ℝ))
  linarith

private theorem combine (m : ℕ) :
    ∃ P : Finset Pair, Good P ∧
      (∀ z ∈ P, z.1 ≤ 10^18 * 8^m ∧ z.2 ≤ 10^18 * 8^m) ∧
      ∑ j ∈ range m, 1 / ((j:ℝ)+1) ≤ 1024 * mu P := by
  induction m with
  | zero =>
    exact ⟨∅,⟨by simp,by simp,by simp⟩,by simp,by simp [mu]⟩
  | succ m ih =>
    obtain ⟨P,hP,hb,h1⟩ := ih
    obtain ⟨Q,hQ,hc,h2⟩ := one_bin m
    have hd : Disjoint P Q := disjoint_left.mpr fun z hp hq =>
      ((hc z hq).1.1).not_ge (hb z hp).1
    refine ⟨P ∪ Q,⟨?_,?_,?_⟩,?_,?_⟩
    · intro z hz
      exact (mem_union.mp hz).elim (hP.props z) (hQ.props z)
    · intro z hz w hw he
      rcases mem_union.mp hz with h|h <;> rcases mem_union.mp hw with h'|h'
      · exact hP.fst h h' he
      · exact False.elim ((hc _ h').1.1.not_ge (he ▸ (hb _ h).1))
      · exact False.elim ((hc _ h).1.1.not_ge (he.symm ▸ (hb _ h').1))
      · exact hQ.fst h h' he
    · intro z hz w hw he
      rcases mem_union.mp hz with h|h <;> rcases mem_union.mp hw with h'|h'
      · exact hP.snd h h' he
      · exact False.elim ((hc _ h').2.1.not_ge (he ▸ (hb _ h).2))
      · exact False.elim ((hc _ h).2.1.not_ge (he.symm ▸ (hb _ h').2))
      · exact hQ.snd h h' he
    · intro z hz
      rcases mem_union.mp hz with h|h
      · have ht := Nat.mul_le_mul_left (10^18) (Nat.pow_le_pow_right (by decide : 0 < 8) (Nat.le_succ m))
        exact ⟨(hb z h).1.trans ht,(hb z h).2.trans ht⟩
      exact ⟨(hc z h).1.2,(hc z h).2.2⟩
    · rw [sum_range_succ,mu,sum_union hd,mul_add]
      exact add_le_add h1 h2

theorem large_pairs (A : ℝ) : ∃ P : Finset Pair, Good P ∧ A ≤ mu P := by
  obtain ⟨m,hm⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_ge_atTop (1024*A))).exists
  obtain ⟨P,g,_,hp⟩ := combine m
  refine ⟨P,g,?_⟩
  exact le_of_mul_le_mul_left (hm.trans hp) (by norm_num : (0:ℝ)<1024)

end
end Triangle.Swaps

namespace Triangle.Swaps
open Finset Real Filter
noncomputable section

def ratio (z : Pair) := (z.1:ℝ)/(z.2:ℝ)

private theorem near_bounds {P : Finset Pair} (g : Good P) {z : Pair} (hz : z ∈ P) :
    1 + 1/10^19 ≤ ratio z ∧ ratio z ≤ 1 + 1/100000 := by
  obtain ⟨hp,hq,_,_,h1,h2⟩ := g.props _ hz
  have hq' : (0:ℝ)<z.2 := by exact_mod_cast hq.pos
  have h1' : ((10:ℝ)^19+1)*z.2 ≤ 10^19*z.1 := by exact_mod_cast h1
  have h2' : (100000:ℝ)*z.1 ≤ 100001*z.2 := by exact_mod_cast h2
  unfold ratio
  rw [le_div_iff₀ hq',div_le_iff₀ hq']
  constructor <;> linarith

theorem rate (d : ℕ) (hd : 1 ≤ d) :
    ∃ J : ℕ, ∀ A : ℝ, 0 < A → ∃ (P : Finset Pair) (k : ℕ) (b c : ℝ),
      Good P ∧ A ≤ mu P ∧ k ≤ J ∧ 1 < b ∧ b ≤ c ∧ c ≤ 2 ∧
      d < b^k ∧ c^k ≤ (1+1/100000)*(d:ℝ) ∧
      (∀ z ∈ P, b ≤ ratio z) ∧ nu P ≤ c * mu P := by
  classical
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (d:ℝ)
    (by norm_num : (1:ℝ) < 1+1/10^19)
  refine ⟨J, fun A hA => ?_⟩
  obtain ⟨S,g,hs⟩ := large_pairs (((J:ℝ)+1)*A)
  have hdp : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ht (z : Pair) (hz : z ∈ S) :
      ∃ k : ℕ, k ≤ J ∧ (d:ℝ) < ratio z ^ k ∧ ratio z ^ k ≤ (1+1/100000)*d := by
    obtain ⟨h1,h2⟩ := near_bounds g hz
    have he : ∃ k : ℕ, (d:ℝ) < ratio z ^ k := ⟨J,hJ.trans_le
      (pow_le_pow_left₀ (by norm_num) h1 J)⟩
    let k := Nat.find he
    have hk : (d:ℝ) < ratio z ^ k := Nat.find_spec he
    have hkp : 0 < k := by
      by_contra! h
      rw [show k = 0 by omega,pow_zero] at hk
      exact hk.not_ge hdp
    have hl : ratio z ^ (k-1) ≤ (d:ℝ) := le_of_not_gt (Nat.find_min he
      (show k-1 < k by omega))
    refine ⟨k,Nat.find_min' he (hJ.trans_le (pow_le_pow_left₀ (by norm_num) h1 J)),hk,?_⟩
    have h' := mul_le_mul h2 hl (pow_nonneg (show 0 ≤ ratio z by linarith) _) (by norm_num)
    rwa [← pow_succ', Nat.sub_add_cancel hkp] at h'
  choose! f hf using ht
  have hmem (z : Pair) (hz : z ∈ S) : f z ∈ range (J+1) := mem_range.mpr
    (Nat.lt_succ_of_le (hf z hz).1)
  have hsum : ∑ _ ∈ range (J+1), A ≤ ∑ i ∈ range (J+1), mu (S.filter (fun z => f z = i)) := by
    unfold mu
    rw [sum_fiberwise_of_maps_to hmem, sum_const,card_range,nsmul_eq_mul]
    push_cast
    exact hs
  obtain ⟨k,hk,hbig⟩ := exists_le_of_sum_le (show (range (J+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) hsum
  let P := S.filter (fun z => f z = k)
  have hne : P.Nonempty := by
    by_contra! hh
    change A ≤ mu P at hbig
    simp [hh,mu] at hbig
    linarith
  obtain ⟨s,hsm,hmin⟩ := exists_min_image P ratio hne
  obtain ⟨t,htm,hmax⟩ := exists_max_image P ratio hne
  have hm (z : Pair) (hz : z ∈ P) : (d:ℝ) < ratio z ^ k ∧
      ratio z ^ k ≤ (1+1/100000)*d := by
    obtain ⟨hh,hz'⟩ := mem_filter.mp hz
    exact hz' ▸ (hf z hh).2
  have hsub : P ⊆ S := filter_subset _ _
  have gp : Good P := ⟨fun z hz => g.props z (hsub hz),g.fst.mono hsub,g.snd.mono hsub⟩
  refine ⟨P,k,ratio s,ratio t,gp,hbig,Nat.le_of_lt_succ (mem_range.mp hk),
    lt_of_lt_of_le (by norm_num) (near_bounds gp hsm).1,hmax s hsm,
    le_trans (near_bounds gp htm).2 (by norm_num),(hm _ hsm).1,(hm _ htm).2,hmin,?_⟩
  unfold mu nu
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  have hp : (0:ℝ) < z.1 := by exact_mod_cast (gp.props _ hz).1.pos
  have hq : (0:ℝ) < z.2 := by exact_mod_cast (gp.props _ hz).2.1.pos
  apply le_trans _ (mul_le_mul_of_nonneg_right (hmax z hz) (by positivity : 0 ≤ 1/(z.1:ℝ)))
  unfold ratio
  exact le_of_eq (by field_simp)

end
end Triangle.Swaps

namespace Triangle.Swaps
open Finset Real
noncomputable section

def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

private theorem hits {p T : ℕ} (hp : 0 < p) (hd : p ∣ T) :
    ∑ n ∈ Icc 1 T, hit p n = (T:ℝ)*(1/(p:ℝ)) := by
  have he : ((Icc 1 T).filter (fun n => p ∣ n)).card = (Icc 1 (T/p)).card := by
    apply card_bij' (fun n _ => n / p) (fun n _ => n*p)
    · intro n hn
      obtain ⟨hn,hdn⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      refine mem_Icc.mpr ⟨?_,Nat.div_le_div_right hu⟩
      rw [Nat.le_div_iff_mul_le hp,one_mul]
      exact Nat.le_of_dvd hl hdn
    · intro n hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl hp,
        (Nat.le_div_iff_mul_le hp).mp hu⟩,dvd_mul_left _ _⟩
    · intro n hn
      exact Nat.div_mul_cancel (mem_filter.mp hn).2
    · intro n _
      exact Nat.mul_div_cancel n hp
  unfold hit
  rw [sum_boole,he,Nat.card_Icc,Nat.add_sub_cancel]
  rw [← mul_div_assoc,mul_one,eq_div_iff (by positivity : (p:ℝ) ≠ 0)]
  exact_mod_cast Nat.div_mul_cancel hd

def freq (P : Finset Pair) (f : Pair → ℕ) := ∑ z ∈ P, 1/(f z:ℝ)
def count (P : Finset Pair) (f : Pair → ℕ) (n : ℕ) := ∑ z ∈ P, hit (f z) n
def period (P : Finset Pair) (f : Pair → ℕ) := (∏ z ∈ P, f z)^2

private theorem variance (P : Finset Pair) (f : Pair → ℕ)
    (hp : ∀ z ∈ P, (f z).Prime) (hi : Set.InjOn f (↑P : Set Pair))
    {T : ℕ} (ht : period P f ∣ T) :
    (∑ n ∈ Icc 1 T, (count P f n - freq P f)^2) ≤ T*freq P f := by
  have hd (z : Pair) (hz : z ∈ P) : f z ∣ ∏ i ∈ P, f i := dvd_prod_of_mem _ hz
  have h1 (z : Pair) (hz : z ∈ P) : f z ∣ T :=
    ((hd z hz).trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))).trans ht
  have hsum : ∑ n ∈ Icc 1 T, count P f n = T*freq P f := by
    unfold count freq
    rw [sum_comm,mul_sum]
    exact sum_congr rfl (fun z hz => hits (hp z hz).pos (h1 z hz))
  have hab (i : Pair) (h : i ∈ P) (j : Pair) (hj : j ∈ P) :
      ∑ n ∈ Icc 1 T, hit (f i) n * hit (f j) n ≤
        (T:ℝ) * (1/(f i:ℝ)) * (1/(f j:ℝ)) + if i = j then (T:ℝ)*(1/(f i:ℝ)) else 0 := by
    by_cases he : i = j
    · subst j
      simp only [if_true]
      have sq (n : ℕ) : hit (f i) n * hit (f i) n = hit (f i) n := by
        unfold hit
        split <;> norm_num
      simp_rw [sq]
      rw [hits (hp i h).pos (h1 i h)]
      exact le_add_of_nonneg_left (by positivity)
    rw [if_neg he, add_zero]
    have hc := (Nat.coprime_primes (hp i h) (hp j hj)).mpr (fun heq => he (hi h hj heq))
    have hh (n : ℕ) : hit (f i) n * hit (f j) n = hit (f i * f j) n := by
      have hdv : f i * f j ∣ n ↔ f i ∣ n ∧ f j ∣ n :=
        ⟨fun hv => ⟨(dvd_mul_right _ _).trans hv,(dvd_mul_left _ _).trans hv⟩,
          fun h' => hc.mul_dvd_of_dvd_of_dvd h'.1 h'.2⟩
      simp only [hit,hdv]
      split_ifs <;> norm_num <;> tauto
    have ht' : f i * f j ∣ T := by
      apply dvd_trans _ ht
      rw [period,sq]
      exact mul_dvd_mul (hd i h) (hd j hj)
    simp_rw [hh]
    rw [hits (Nat.mul_pos (hp i h).pos (hp j hj).pos) ht',Nat.cast_mul]
    simp [div_eq_mul_inv,mul_assoc,mul_comm]
  have hsq : ∑ n ∈ Icc 1 T, (count P f n)^2 ≤ (T:ℝ)*freq P f*freq P f + T*freq P f := by
    unfold count
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ i ∈ P, ∑ j ∈ P, ∑ n ∈ Icc 1 T, hit (f i) n * hit (f j) n :=
        sum_congr rfl (fun _ _ => sum_comm)
      _ ≤ ∑ i ∈ P, ∑ j ∈ P, ((T:ℝ)*(1/(f i:ℝ))*(1/(f j:ℝ)) +
            if i = j then (T:ℝ)*(1/(f i:ℝ)) else 0) :=
        sum_le_sum fun i h => sum_le_sum fun j hj => hab i h j hj
      _ = _ := by
        simp only [sum_add_distrib,sum_ite_eq,←mul_sum,←sum_mul]
        rw [sum_congr rfl (show ∀ i ∈ P, (if i ∈ P then (T:ℝ)*(1/(f i:ℝ)) else 0) =
          (T:ℝ)*(1/(f i:ℝ)) from fun _ hi => if_pos hi),←mul_sum]
        all_goals rfl

  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ←sum_mul, ←mul_sum,hsum,sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul]
  nlinarith

theorem deviation (P : Finset Pair) (f : Pair → ℕ)
    (hp : ∀ z ∈ P, (f z).Prime) (hi : Set.InjOn f (↑P : Set Pair))
    {C N : ℕ} (hN : period P f ≤ N) {ε M : ℝ} (he : 0 < ε) (hm : 0 < M)
    (hM : freq P f ≤ 2*M) (hbound : 2*((C:ℝ)+1)^2 ≤ ε^2 * M)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 (C*N)) :
    |(∑ n ∈ S, count P f n) - S.card * freq P f| ≤ ε*M*N := by
  let K := period P f
  have hk : 0 < K := pow_pos (prod_pos fun z hz => (hp z hz).pos) _
  let T := (C*N/K+1)*K
  have htl : C*N < T := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have htu : T ≤ (C+1)*N := by
    have := Nat.div_mul_le_self (C*N) K
    unfold T
    rw [add_mul,one_mul,add_mul,one_mul]
    exact Nat.add_le_add this hN
  have ht : period P f ∣ T := dvd_mul_left _ _
  have hs' : S ⊆ Icc 1 T := hs.trans (Icc_subset_Icc le_rfl htl.le)
  have hc : (S.card:ℝ) ≤ ((C:ℝ)+1)*N := by
    have h := card_le_card hs'
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact_mod_cast h.trans htu
  have hT : (T:ℝ) ≤ ((C:ℝ)+1)*N := by exact_mod_cast htu
  let b (n : ℕ) := count P f n - freq P f
  have hvar : (∑ n ∈ S, b n ^ 2) ≤ (((C:ℝ)+1)*N)*(2*M) := by
    apply (sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => sq_nonneg _)).trans
    exact (variance P f hp hi ht).trans (mul_le_mul hT hM
      (sum_nonneg fun _ _ => by positivity) (by positivity))
  have hsq : (∑ n ∈ S, b n)^2 ≤ (S.card:ℝ)*(∑ n ∈ S,b n^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) b
  have h' := hsq.trans (mul_le_mul hc hvar (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have h'' : (∑ n ∈ S, b n)^2 ≤ (ε*M*N)^2 :=
    h'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hbound (by positivity : (0:ℝ) ≤ M*(N:ℝ)^2)])
  simp only [b,sum_sub_distrib,sum_const,nsmul_eq_mul] at h''
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity : (0:ℝ) ≤ ε*M*N)).mp (by rwa [sq_abs])

end
end Triangle.Swaps

namespace Triangle.Swaps
open Finset

theorem charge (P : Finset Pair) (g : Good P) (X Y : Finset ℕ)
    {N C : ℕ} (hX : X ⊆ Icc 1 (C*N)) (hY : Y ⊆ Icc 1 (C*N))
    (hf : period P Prod.fst ≤ N) (hs : period P Prod.snd ≤ N)
    {c ε : ℝ} (hε : 0 < ε) (hm : 0 < mu P)
    (hlarge : 2*((C:ℝ)+1)^2 ≤ ε^2 * mu P) (h3 : 3*(C:ℝ) ≤ ε * mu P)
    (hν : nu P ≤ c * mu P) (hc : c ≤ 2)
    (ht : (∑ x ∈ X, count P Prod.fst x) ≤
      3*(X.card:ℝ) + ∑ y ∈ Y, count P Prod.snd y) :
    (X.card:ℝ) ≤ c*Y.card + 3*ε*N := by
  have hν' : nu P ≤ 2*mu P := hν.trans (mul_le_mul_of_nonneg_right hc hm.le)
  have hdevx := (abs_le.mp (deviation P Prod.fst (fun z hz => (g.props z hz).1)
    g.fst hf hε hm (by change mu P ≤ _; linarith) hlarge X hX)).1
  have hdevy := (abs_le.mp (deviation P Prod.snd (fun z hz => (g.props z hz).2.1)
    g.snd hs hε hm hν' hlarge Y hY)).2
  change -(ε * mu P * N) ≤ _ - X.card * mu P at hdevx
  change _ - Y.card * nu P ≤ ε * mu P * N at hdevy
  have hx : (X.card:ℝ) ≤ C*(N:ℝ) := by
    have hb := card_le_card hX
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hb
    exact_mod_cast hb
  apply le_of_mul_le_mul_right _ hm
  linarith only [ht,hdevx,hdevy,hx,mul_le_mul_of_nonneg_right h3
    (Nat.cast_nonneg (α := ℝ) N),mul_le_mul_of_nonneg_left hν (Nat.cast_nonneg (α := ℝ) Y.card)]

theorem accumulate (F : ℝ → ℝ) {c b ε : ℝ} {N : ℕ}
    (hb : 1 < b) (hc : b ≤ c) (he : 0 < ε)
    (h : ∀ t : ℝ, 0 < t → F t ≤ c*F (t*b) + 3*ε*N) (k : ℕ) :
    F 1 ≤ c^k*(F (b^k) + k*3*ε*N) := by
  have hb' : 0 < b := by linarith
  have hc' : 1 ≤ c := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    apply ih.trans
    rw [pow_succ, pow_succ b, mul_assoc (c^k) c]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith : 0 ≤ c) _)
    push_cast
    have hj : 0 ≤ ((k:ℝ)+1)*3*ε*N := by positivity
    linarith only [h (b^k) (pow_pos hb' _), le_mul_of_one_le_left hj hc']

theorem convert_bound {N G X Z J k d bad : ℕ} {c ε : ℝ}
    (hd : 1 ≤ d) (hg : G ≤ X+bad) (hb : 100000*bad ≤ N)
    (hz : Z ≤ N) (hk : k ≤ J) (hc : c^k ≤ (1+1/100000)*(d:ℝ))
    (he : 0 < ε) (hε : ((J:ℝ)+1)*ε ≤ 1/100000)
    (h : (X:ℝ) ≤ c^k*((Z:ℝ) + k*3*ε*N)) :
    (1440/d) * G ≤ 1440*Z + N := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hg' : (G:ℝ) ≤ X+(bad:ℝ) := by exact_mod_cast hg
  have hb' : 100000*(bad:ℝ) ≤ N := by exact_mod_cast hb
  have hz' : (Z:ℝ) ≤ N := by exact_mod_cast hz
  have hk' : (k:ℝ) ≤ J := by exact_mod_cast hk
  have h1 : (k:ℝ)*ε ≤ 1/100000 := by
    linarith [mul_le_mul_of_nonneg_right hk' he.le]
  have h2 : (X:ℝ) ≤ (1+1/100000)*(d:ℝ)*(Z + 3/100000*(N:ℝ)) := by
    refine h.trans (mul_le_mul hc ?_ (by positivity) (by positivity))
    linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) N)]
  have h3 : (G:ℝ) ≤ (d:ℝ)*(Z + 1/1440*(N:ℝ)) := by
    linarith only [h2,hg',hb',Nat.cast_nonneg (α := ℝ) N,
      mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α := ℝ) d)]
  have h4 : (((1440/d:ℕ):ℝ) * d) ≤ 1440 := by
    exact_mod_cast Nat.div_mul_le_self 1440 d
  have h5 : ((1440/d : ℕ):ℝ) * G ≤ 1440 * (Z + 1/1440*(N:ℝ)) := by
    apply (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (1440/d))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have h6 : (((1440/d:ℕ):ℝ) * G) ≤ 1440*Z + (N:ℝ) := by linarith only [h5]
  exact_mod_cast h6

end Triangle.Swaps

namespace Triangle.Swaps
open Finset

/-- Replace the first prime by its matched prime. Each source may
exclude up to three primes, and each target has at most one preimage
for a fixed pair. -/
theorem transfer (P : Finset Pair) (g : Good P) (X Y : Finset ℕ)
    (h : ∀ x ∈ X, ∃ B : Finset ℕ, B.card ≤ 3 ∧
      ∀ z ∈ P, z.1 ∣ x → z.1 ∉ B → x/z.1*z.2 ∈ Y) :
    (∑ x ∈ X, count P Prod.fst x) ≤ 3*(X.card:ℝ) + ∑ y ∈ Y, count P Prod.snd y := by
  classical
  choose! B hB using h
  let allowed (x : ℕ) (z : Pair) := z.1 ∣ x ∧ z.1 ∉ B x
  have source (x : ℕ) (hx : x ∈ X) :
      count P Prod.fst x ≤ 3 + ∑ z ∈ P, if z.1 ∣ x ∧ z.1 ∉ B x then (1:ℝ) else 0 := by
    have hc : (P.filter (fun z => z.1 ∈ B x)).card ≤ (B x).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro z hz
        exact (mem_filter.mp hz).2
      · intro z hz w hw he
        exact g.fst (mem_filter.mp hz).1 (mem_filter.mp hw).1 he
    have hs : P.filter (fun z => z.1 ∣ x) ⊆
        (P.filter (fun z => z.1 ∈ B x)) ∪ (P.filter (allowed x)) := by
      intro z hz
      obtain ⟨hz,hd⟩ := mem_filter.mp hz
      by_cases hn : z.1 ∈ B x
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,hn⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,hd,hn⟩)
    simp only [count,hit,sum_boole]
    exact_mod_cast ((card_le_card hs).trans (card_union_le _ _)).trans
      (Nat.add_le_add_right (hc.trans (hB x hx).1) _)
  have target (z : Pair) (hz : z ∈ P) :
      (∑ x ∈ X, if z.1 ∣ x ∧ z.1 ∉ B x then (1:ℝ) else 0) ≤ ∑ y ∈ Y, hit z.2 y := by
    have hcard : (X.filter (fun x => allowed x z)).card ≤
        (Y.filter (fun y => z.2 ∣ y)).card := by
      apply card_le_card_of_injOn (fun x => x/z.1*z.2)
      · intro x hx
        obtain ⟨hx,hd,hn⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(hB x hx).2 z hz hd hn, dvd_mul_left _ _⟩
      · intro x hx y hy he
        have he' := Nat.eq_of_mul_eq_mul_right (g.props z hz).2.1.pos he
        exact (Nat.div_mul_cancel (mem_filter.mp hx).2.1).symm.trans
          ((congrArg (· * z.1) he').trans (Nat.div_mul_cancel (mem_filter.mp hy).2.1))
    simp only [hit,sum_boole]
    exact_mod_cast hcard
  calc
    _ ≤ ∑ x ∈ X, (3 + ∑ z ∈ P, if z.1 ∣ x ∧ z.1 ∉ B x then (1:ℝ) else 0) := sum_le_sum source
    _ = 3*(X.card:ℝ) + ∑ z ∈ P, ∑ x ∈ X, if z.1 ∣ x ∧ z.1 ∉ B x then (1:ℝ) else 0 := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm,sum_comm]
    _ ≤ 3*(X.card:ℝ) + ∑ z ∈ P, ∑ y ∈ Y, hit z.2 y :=
      add_le_add_right (sum_le_sum target) _
    _ = _ := by unfold count; rw [sum_comm]

end Triangle.Swaps

namespace Triangle.Exact
open Finset OMA.S_oeis_a394409
open scoped Classical

/-- Keep the original cell as a witness. Intermediate values need
only meet its earlier neighbors and the indicated size ratio. -/
noncomputable def reach (a : ℕ → ℕ → ℕ) (N C : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 (C*N)).filter (fun y => Nat.Coprime 30 y ∧ ∃ r c : ℕ,
    (r,c) ∈ cells N ∧ 0 < r ∧ t * y ≤ (a r c : ℝ) ∧
    ∀ s j, j ≤ s → Earlier r c s j → UpperOrSideNeighbor r c s j → 1 < Nat.gcd y (a s j))

theorem reach_sub (a : ℕ → ℕ → ℕ) (N C : ℕ) (t : ℝ) :
    reach a N C t ⊆ Icc 1 (C*N) := filter_subset _ _

theorem reach_start {a : ℕ → ℕ → ℕ} (h : Greedy a) (N C : ℕ) :
    coprimeCount a 30 N ≤ (reach a N C 1).card +
      ((cells N).filter (fun p => C*N < a p.1 p.2)).card := by
  let S := (cells N).filter (fun p => Nat.Coprime 30 (a p.1 p.2))
  let U := S.filter (fun p => a p.1 p.2 ≤ C*N)
  have hU : U.card ≤ (reach a N C 1).card := by
    apply card_le_card_of_injOn (fun p => a p.1 p.2)
    · rintro ⟨r,c⟩ hr
      obtain ⟨hr,hb⟩ := mem_filter.mp hr
      obtain ⟨hm,hp⟩ := mem_filter.mp hr
      have hc := (mem_cells.mp hm).1
      have hr0 : 0 < r := by
        by_contra! hzero
        change Nat.Coprime 30 (a r c) at hp
        rw [show r = 0 by omega,show c = 0 by omega,h.1] at hp
        exact (by decide : ¬ Nat.Coprime 30 2) hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(valid h hc).le,hb⟩,hp,r,c,hm,hr0,
        by simp,(h.2 _ _ hr0 hc).1.2.2⟩
    · rintro ⟨r,c⟩ hr ⟨s,d⟩ hs he
      have hc := (mem_cells.mp (mem_filter.mp (mem_filter.mp hr).1).1).1
      have hd := (mem_cells.mp (mem_filter.mp (mem_filter.mp hs).1).1).1
      change a r c = a s d at he
      have h1 : ¬ Earlier r c s d := by
        intro ha
        exact (h.2 _ _ (by unfold Earlier at ha; split at ha <;> omega : 0 < r) hc).1.2.1 s d hd ha he.symm
      have h2 : ¬ Earlier s d r c := by
        intro ha
        exact (h.2 _ _ (by unfold Earlier at ha; split at ha <;> omega : 0 < s) hd).1.2.1 r c hc ha he
      obtain ⟨rfl,rfl⟩ := OMA.R_oeis_a394409_R1.earlier_antisymm h1 h2
      rfl
  have hs : S ⊆ U ∪ ((cells N).filter (fun p => C*N < a p.1 p.2)) := by
    intro p hp
    rcases le_or_gt (a p.1 p.2) (C*N) with hb|hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hp).1,hb⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right hU _))

private theorem label_dvd {d : ℕ} (hd : d ∈ labels30) : 0 < d ∧ d ∣ 720 := by
  have hall : ∀ n ∈ labels30, 0 < n ∧ n ∣ 720 := by decide
  exact hall d hd

theorem reach_end {a : ℕ → ℕ → ℕ} (h : Greedy a) {d : ℕ} (hd : d ∈ labels30)
    (N C : ℕ) {t : ℝ} (ht : (d:ℝ) < t) : (reach a N C t).card ≤ classCount a N d := by
  obtain ⟨hdp,hdiv⟩ := label_dvd hd
  let W := (cells N).filter (fun p => Nat.gcd (a p.1 p.2) 720 = d)
  have hsub : (reach a N C t).image (fun y => d*y) ⊆ W.image (fun p => a p.1 p.2) := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨hi,hco,r,c,hmem,hr,hscale,hcov⟩ := mem_filter.mp hy
    have hpos : 0 < y := (mem_Icc.mp hi).1
    have hval := Nat.mul_pos hdp hpos
    have hlt : d*y < a r c := by
      have := (mul_lt_mul_of_pos_right ht (show 0 < (y:ℝ) by positivity)).trans_le hscale
      exact_mod_cast this
    have heq : Nat.gcd (d*y) 720 = d := by
      have hh := Nat.Coprime.coprime_dvd_left (by decide : 720 ∣ 30^4) (hco.pow_left 4)
      obtain ⟨k,hk⟩ := hdiv
      have hk' := Nat.Coprime.coprime_dvd_left (show k ∣ 720 from hk.symm ▸ dvd_mul_left _ _) hh
      rw [hk,Nat.gcd_mul_left,hk'.symm.gcd_eq_one,mul_one]
    obtain ⟨hc,hn⟩ := mem_cells.mp hmem
    by_contra missing
    apply hlt.not_ge
    apply (h.2 r c hr hc).2
    refine ⟨hval,?_,?_⟩
    · intro s j hj ha ha'
      apply missing
      exact mem_image.mpr ⟨(s,j),mem_filter.mpr
        ⟨mem_cells.mpr ⟨hj,(earlier_slot hj ha).trans hn⟩,by dsimp; rw [ha',heq]⟩,ha'⟩
    · intro s j hj ha hh
      exact (hcov _ _ hj ha hh).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hval)
        (Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left y (a s j)) d)
          (Nat.gcd_dvd_right _ _)))
  have hi : Function.Injective (fun y => d*y) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hdp h
  rw [← card_image_of_injective _ hi]
  exact (card_le_card hsub).trans card_image_le

theorem reach_step {a : ℕ → ℕ → ℕ} {N C : ℕ} {t b : ℝ}
    (ht : 0 < t) (hb : 1 < b) {y : ℕ} (hy : y ∈ reach a N C t) :
    ∃ B : Finset ℕ, B.card ≤ 3 ∧ ∀ p q : ℕ, p.Prime → q.Prime → 5 < q → p ∣ y →
      p ∉ B → b ≤ (p:ℝ)/q → y/p*q ∈ reach a N C (t*b) := by
  obtain ⟨hi,hco,r,c,hmem,hr,hscale,hcov⟩ := mem_filter.mp hy
  let D : Finset (ℕ × ℕ) :=
    {(r-1,c),(r-1,c-1),(r,if r%2 = 1 then c-1 else c+1)}
  let pick := fun z : ℕ × ℕ => (Nat.gcd y (a z.1 z.2)).minFac
  have hcard : D.card ≤ 3 := by
    unfold D
    apply le_trans (card_insert_le _ _)
    exact Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _
  refine ⟨D.image pick,card_image_le.trans hcard,?_⟩
  intro p q hp hq hq5 hpy hB hratio
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hby := (le_div_iff₀ hq').mp hratio
  have hqp : q < p := by
    have hlt := (mul_lt_mul_of_pos_right hb hq').trans_le hby
    rw [one_mul] at hlt
    exact_mod_cast hlt
  have hcop : Nat.Coprime 30 q := by
    apply Nat.coprime_comm.mp
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    rw [show 30 = 2*(3*5) by decide] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    rcases hq.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) h
      omega
  obtain ⟨hy1,hy2⟩ := mem_Icc.mp hi
  have hdiv := Nat.div_pos (Nat.le_of_dvd hy1 hpy) hp.pos
  have hmul : y/p*q ≤ y := (Nat.mul_le_mul_left _ hqp.le).trans_eq (Nat.div_mul_cancel hpy)
  have hco' := Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hpy) hco
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hdiv hq.pos,hmul.trans hy2⟩,
    hco'.mul_right hcop,r,c,hmem,hr,?_,?_⟩
  · apply le_trans _ hscale
    have hnum : ((y/p:ℕ):ℝ) * p = y := by exact_mod_cast Nat.div_mul_cancel hpy
    rw [Nat.cast_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.le
    calc
      _ = ((y/p:ℕ):ℝ) * (b*q) := by ring
      _ ≤ ((y/p:ℕ):ℝ) * p := mul_le_mul_of_nonneg_left hby (by positivity)
      _ = _ := hnum
  · intro s j hj he hn
    have hD : (s,j) ∈ D := by
      simp only [D,mem_insert,mem_singleton,Prod.mk.injEq]
      unfold Earlier at he
      unfold UpperOrSideNeighbor at hn
      split_ifs at * <;> omega
    let g := Nat.gcd y (a s j)
    have hg : 1 < g := hcov s j hj he hn
    have hf := Nat.minFac_prime (ne_of_gt hg)
    have hd := Nat.minFac_dvd g
    have hne : p ≠ g.minFac := fun h => hB (h.symm ▸ mem_image_of_mem pick hD)
    have hdy := hd.trans (Nat.gcd_dvd_left _ _)
    have hdv := hd.trans (Nat.gcd_dvd_right _ _)
    have hdp := ((Nat.coprime_primes hp hf).mpr hne).mul_dvd_of_dvd_of_dvd hpy hdy
    exact hf.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hdiv hq.pos))
      (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.dvd_div_of_mul_dvd hdp) q) hdv))

end Triangle.Exact

/-!
# From tight upper tails to the thirteen comparisons

We use elementary Chebyshev bounds and the binomial estimate in MSBin.
A list of pairs of primes has distinct first coordinates and distinct
second coordinates. Each pair gives a small downward substitution with
a ratio between b and c. We iterate k times to reach the desired shrink
factor, keeping the original predecessor requirements at every stage.
The intermediate values stay coprime to 30. Multiplication by d happens
only at the last step.
-/

namespace Triangle.Exact
open Finset Triangle.Swaps

theorem compared_eventually {a : ℕ → ℕ → ℕ} (h : Greedy a)
    (ht : ∀ M : ℕ, ∃ C N₀ : ℕ, ∀ N ≥ N₀, M *
      ((cells N).filter (fun p => C*N < a p.1 p.2)).card ≤ N)
    {d : ℕ} (hd : d ∈ labels30) :
    ∃ L : ℕ, ∀ N ≥ L, (1440/d) * coprimeCount a 30 N ≤ 1440 * classCount a N d + N := by
  have hd' : 1 ≤ d := by
    by_contra! hd0
    have he : d = 0 := by omega
    rw [he] at hd
    exact (by decide : 0 ∉ labels30) hd
  obtain ⟨C,N₀,hC⟩ := ht 100000
  obtain ⟨J,hJ⟩ := rate d hd'
  let ε : ℝ := 1/100000/((J:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have he' : ((J:ℝ)+1)*ε ≤ 1/100000 := by
    unfold ε
    exact le_of_eq (by field_simp)
  let A := 2*((C:ℝ)+1)^2/ε^2 + 3*(C:ℝ)/ε
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨P,k,b,c,g,hM,hk,hb,hbc,hc,hpow,hpow',hp,hν⟩ := hJ A hA
  have hu : 0 < mu P := hA.trans_le hM
  have hlarge : 2*((C:ℝ)+1)^2 ≤ ε^2 * mu P := by
    rw [mul_comm (ε^2), ← div_le_iff₀ (by positivity : 0 < ε^2)]
    exact le_trans (le_add_of_nonneg_right (by positivity)) hM
  have h3 : 3*(C:ℝ) ≤ ε * mu P := by
    rw [mul_comm ε, ← div_le_iff₀ he]
    exact le_trans (le_add_of_nonneg_left (by positivity)) hM
  refine ⟨N₀ + period P Prod.fst + period P Prod.snd, ?_⟩
  intro N hN
  let F (u : ℝ) := ((reach a N C u).card:ℝ)
  have hstep (t : ℝ) (ht : 0 < t) : F t ≤ c*F (t*b) + 3*ε*N := by
    let X := reach a N C t
    let Y := reach a N C (t*b)
    apply charge P g X Y (reach_sub a N C t) (reach_sub a N C (t*b))
      (by omega) (by omega) he hu hlarge h3 hν hc
    apply transfer P g X Y
    intro y hy
    obtain ⟨B,hB,hs⟩ := reach_step ht hb hy
    refine ⟨B,hB,?_⟩
    intro z hz hdiv hn
    obtain ⟨hpp,hqq,_,hq,_⟩ := g.props z hz
    exact hs _ _ hpp hqq hq hdiv hn (hp z hz)
  have hcost := accumulate F hb hbc he hstep k
  have hz : classCount a N d ≤ N :=
    le_trans (card_filter_le _ _) (card_cells N).le
  have hfinish : F (b^k) ≤ (classCount a N d : ℝ) := by
    unfold F
    exact_mod_cast reach_end h hd N C hpow
  refine convert_bound hd' (reach_start h N C) (hC N (by omega)) hz hk hpow' he he' ?_
  exact hcost.trans (mul_le_mul_of_nonneg_left (add_le_add_left hfinish _) (by
    apply pow_nonneg
    linarith))

/-- Tightness of the values divided by prefix length suffices for
the finite comparisons. -/
theorem arbitrarily_compared {a : ℕ → ℕ → ℕ} (h : Greedy a)
    (ht : ∀ M : ℕ, ∃ C N₀ : ℕ, ∀ N ≥ N₀, M *
      ((cells N).filter (fun p => C*N < a p.1 p.2)).card ≤ N) :
    ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ comparisons a N := by
  classical
  have hev (d : ℕ) (hd : d ∈ labels30) := compared_eventually h ht hd
  choose! L hL using hev
  intro M
  let N := max M (labels30.sup L)
  exact ⟨N, le_max_left _ _, fun d hd =>
    hL d hd N ((Finset.le_sup (f := L) hd).trans (le_max_right _ _))⟩

/-- In particular every positive multiple of 30 appears, subject
only to the uniform upper-tail estimate. -/
theorem multiples_from_tightness {a : ℕ → ℕ → ℕ} (h : Greedy a)
    (ht : ∀ M : ℕ, ∃ C N₀ : ℕ, ∀ N ≥ N₀, M *
      ((cells N).filter (fun p => C*N < a p.1 p.2)).card ≤ N) :
    ∀ w : ℕ, 0 < w → 30 ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w :=
  thirteen_suffice h (arbitrarily_compared h ht)

end Triangle.Exact

namespace Triangle

/-- No frequency, tightness or other assumptions beyond the triangle rule. -/
theorem multiples_of_thirty {a : ℕ → ℕ → ℕ} (h : Greedy a) :
    ∀ w : ℕ, 0 < w → 30 ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w :=
  Exact.multiples_from_tightness h (Mesh.tight h (Mesh.uniform_rough h))

/-- A single choice among 6, 10 and 15 works for all its multiples.
This does not specify which one. -/
theorem fixed_pair {a : ℕ → ℕ → ℕ} (h : Greedy a) :
    ∃ d : ℕ, (d = 6 ∨ d = 10 ∨ d = 15) ∧
      ∀ w : ℕ, 0 < w → d ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w := by
  apply one_of_three h
  intro k
  apply multiples_of_thirty h _ (by positivity)
  rw [pow_succ]
  exact dvd_mul_left _ _

/-- Every sufficiently long prefix of length N includes 30, 60, ...,
30 * floor(N/3600). The threshold on N is not made explicit. -/
theorem eventually_thirty {a : ℕ → ℕ → ℕ} (h : Greedy a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Run a N (N/3600) 30 := by
  classical
  have ht := Mesh.tight h (Mesh.uniform_rough h)
  have hev (d : ℕ) (hd : d ∈ Exact.labels30) := Exact.compared_eventually h ht hd
  choose! L hL using hev
  refine ⟨Exact.labels30.sup L + 1, ?_⟩
  intro N hn
  apply Exact.thirteen_prefix h (by omega)
  intro d hd
  exact hL d hd N ((Finset.le_sup (f := L) hd).trans (by omega))

end Triangle
-- END THIRTY PROOF

/-! ## Existence, previously proved in [reduction R1](https://github.com/lefttosolve2/open-math-agents/pull/155742)

The next two theorems are due to survexman.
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

/-- The previous result instantiated at the established greedy array,
using the same definitions and indexing as the project statement. -/
theorem thirty_in_triangle :
    ∃ a : ℕ → ℕ → ℕ, a 0 0 = 2 ∧
      (∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c)) ∧
      ∀ w : ℕ, 0 < w → 30 ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w := by
  obtain ⟨a,h0,hg⟩ := OMA.R_oeis_a394409_R1.exists_greedy
  exact ⟨a,h0,hg,multiples_of_thirty ⟨h0,hg⟩⟩

end Triangle

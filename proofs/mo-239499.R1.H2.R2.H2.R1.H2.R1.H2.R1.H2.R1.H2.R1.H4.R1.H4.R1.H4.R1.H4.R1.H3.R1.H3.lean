import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powModFuel_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      by_cases hodd : e % 2 = 1
      · have hmod1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod1, ↓reduceIte]
        have he : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he, pow_add, pow_add, pow_one]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · have hmod0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
        have he : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

private def powListProd (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun x => x.1 ^ x.2)).prod

private theorem prime_mem_powList {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, x.1.Prime) (hd : q ∣ powListProd L) : ∃ x ∈ L, q = x.1 := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h
      have hx : x.1.Prime := hL x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := ih (fun z hz => hL z (by simp [hz])) h
      exact ⟨y, by simp [hy], hqy⟩

private theorem coprime_powList_of_forall {L : List (ℕ × ℕ)} {t : ℕ}
    (h : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t) :
    Nat.Coprime (powListProd L) t := by
  induction L with
  | nil => simp [powListProd]
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    exact ((hx.1.coprime_iff_not_dvd.mpr hx.2).pow_left x.2).mul_left hxs

private theorem zmod_cast_mod_of_dvd {p N x : ℕ} (hpN : p ∣ N) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  have hdiv : x = N * (x / N) + x % N := (Nat.div_add_mod x N).symm
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  conv_rhs => rw [hdiv]
  push_cast
  rw [hN0, zero_mul, zero_add]

private theorem pocklington_prime (fuel N a R : ℕ) (L : List (ℕ × ℕ))
    (hN2 : 2 ≤ N)
    (hfuel : N - 1 < 2 ^ fuel)
    (hF : powListProd L * R = N - 1)
    (hsq : N < powListProd L ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hferm : powModFuel fuel a (N - 1) N = 1)
    (hgcd : L.all (fun x => Nat.gcd (powModFuel fuel a ((N - 1) / x.1) N - 1) N == 1) = true) :
    N.Prime := by
  set F := powListProd L
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hferm' : a ^ (N - 1) % N = 1 := by
    rw [← powModFuel_eq fuel a (N - 1) N hfuel]; exact hferm
  have haN : (a : ZMod p) ^ (N - 1) = 1 := by
    have h1 := zmod_cast_mod_of_dvd (x := a ^ (N - 1)) hpN
    rw [hferm'] at h1
    push_cast at h1
    exact h1.symm
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at haN
    exact zero_ne_one haN
  let d := orderOf (a : ZMod p)
  have hdN : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one haN
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  obtain ⟨t, ht⟩ := hdN
  have hnotdvd : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t := by
    intro x hx
    refine ⟨hL x hx, ?_⟩
    intro hxt
    obtain ⟨t', ht'⟩ := hxt
    have hxpos : 0 < x.1 := (hL x hx).pos
    have hdiv_eq : (N - 1) / x.1 = d * t' := by
      have : N - 1 = x.1 * (d * t') := by rw [ht, ht']; ring
      rw [this, Nat.mul_div_cancel_left _ hxpos]
    have hpow1 : (a : ZMod p) ^ ((N - 1) / x.1) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hqlt : (N - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [List.all_eq_true] at hgcd
    have hgcdx : Nat.gcd (a ^ ((N - 1) / x.1) % N - 1) N = 1 := by
      have h1 := beq_iff_eq.mp (hgcd x hx)
      rwa [powModFuel_eq fuel a ((N - 1) / x.1) N hqlt] at h1
    set v := a ^ ((N - 1) / x.1) % N
    have hvpos : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      have h0 : ((v : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpN]
        simpa using hpow1
      rw [hvz] at h0
      simp at h0
    have hvp : p ∣ v - 1 := by
      apply (ZMod.natCast_eq_zero_iff (v - 1) p).mp
      rw [Nat.cast_sub hvpos, zmod_cast_mod_of_dvd hpN]
      push_cast
      rw [hpow1, sub_self]
    have hp1 : p ∣ 1 := hgcdx ▸ Nat.dvd_gcd hvp hpN
    exact hp.not_dvd_one hp1
  have hcop : Nat.Coprime F t := coprime_powList_of_forall hnotdvd
  have hFd : F ∣ d := by
    have hF_dt : F ∣ d * t := ⟨R, by rw [← ht, ← hF]⟩
    exact hcop.dvd_of_dvd_mul_right hF_dt
  have hFp : F ∣ p - 1 := hFd.trans hdp
  have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hFle : F ≤ p - 1 := Nat.le_of_dvd hp_pos hFp
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hFlt : F < p := by omega
  have hFsq : F ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hFlt (by decide)
  omega

private def checkPair (m p q : ℕ) : Bool :=
  !(p < q && p % 8 != q % 8 && (p - 1) % (4 * m) == 0 && (q - 1) % (4 * m) == 0) ||
  (p * q - 4).sqrt ^ 2 != p * q - 4

private theorem elim_branch {m B : ℕ} (L : List (ℕ × ℕ))
    (hprod : powListProd L = B)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hchk : ∀ x ∈ L, L.all (fun y => checkPair m x.1 y.1) = true) :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
      p * q ∣ B → p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq hlt hmod8 h4p h4q hpqdiv heq
  have hpdiv : p ∣ B := (dvd_mul_right p q).trans hpqdiv
  have hqdiv : q ∣ B := (dvd_mul_left q p).trans hpqdiv
  obtain ⟨x, hx, rfl⟩ := prime_mem_powList hp L hL (hprod ▸ hpdiv)
  obtain ⟨y, hy, rfl⟩ := prime_mem_powList hq L hL (hprod ▸ hqdiv)
  have hchk' := hchk x hx
  rw [List.all_eq_true] at hchk'
  have hpair := hchk' y hy
  unfold checkPair at hpair
  have hltb : decide (x.1 < y.1) = true := decide_eq_true hlt
  have hmod8b : (x.1 % 8 != y.1 % 8) = true := bne_iff_ne.mpr hmod8
  have h4pb : ((x.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4p)
  have h4qb : ((y.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4q)
  simp only [hltb, hmod8b, h4pb, h4qb, Bool.and_true, Bool.not_true, Bool.false_or,
    bne_iff_ne, ne_eq] at hpair
  have hsub : x.1 * y.1 - 4 = n ^ 2 := by omega
  rw [hsub, Nat.sqrt_eq'] at hpair
  exact hpair rfl


/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace ECPP

/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/
def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/
def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/
def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/
def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1

def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/
def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h

/-- Replay the remaining `bits` of `q`, from high index to low index. -/
def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/
def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/
def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]

open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  let : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  let : Fact p.Prime := ⟨prime⟩
  let : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'

open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm

/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  let : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)

/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end ECPP

private theorem prime_2 : Nat.Prime 2 := by
  norm_num

private theorem prime_3 : Nat.Prime 3 := by
  norm_num

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_11 : Nat.Prime 11 := by
  norm_num

private theorem prime_13 : Nat.Prime 13 := by
  norm_num

private theorem prime_19 : Nat.Prime 19 := by
  norm_num

private theorem prime_23 : Nat.Prime 23 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_31 : Nat.Prime 31 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_61 : Nat.Prime 61 := by
  norm_num

private theorem prime_67 : Nat.Prime 67 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_149 : Nat.Prime 149 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_269 : Nat.Prime 269 := by
  norm_num

private theorem prime_271 : Nat.Prime 271 := by
  norm_num

private theorem prime_277 : Nat.Prime 277 := by
  norm_num

private theorem prime_283 : Nat.Prime 283 := by
  norm_num

private theorem prime_347 : Nat.Prime 347 := by
  norm_num

private theorem prime_397 : Nat.Prime 397 := by
  norm_num

private theorem prime_439 : Nat.Prime 439 := by
  norm_num

private theorem prime_499 : Nat.Prime 499 := by
  norm_num

private theorem prime_809 : Nat.Prime 809 := by
  norm_num

private theorem prime_811 : Nat.Prime 811 := by
  norm_num

private theorem prime_863 : Nat.Prime 863 := by
  norm_num

private theorem prime_883 : Nat.Prime 883 := by
  norm_num

private theorem prime_983 : Nat.Prime 983 := by
  norm_num

private theorem prime_997 : Nat.Prime 997 := by
  norm_num

private theorem prime_1109 : Nat.Prime 1109 := by
  norm_num

private theorem prime_1399 : Nat.Prime 1399 := by
  norm_num

private theorem prime_1423 : Nat.Prime 1423 := by
  norm_num

private theorem prime_1879 : Nat.Prime 1879 := by
  norm_num

private theorem prime_2381 : Nat.Prime 2381 := by
  norm_num

private theorem prime_3209 : Nat.Prime 3209 := by
  norm_num

private theorem prime_4679 : Nat.Prime 4679 := by
  norm_num

private theorem prime_5081 : Nat.Prime 5081 := by
  norm_num

private theorem prime_5563 : Nat.Prime 5563 := by
  norm_num

private theorem prime_6247 : Nat.Prime 6247 := by
  norm_num

private theorem prime_6781 : Nat.Prime 6781 := by
  norm_num

private theorem prime_9007 : Nat.Prime 9007 := by
  norm_num

private theorem prime_9397 : Nat.Prime 9397 := by
  norm_num

private theorem prime_9973 : Nat.Prime 9973 := by
  norm_num

private theorem prime_15269 : Nat.Prime 15269 := by
  apply pocklington_prime 14 15269 2 44 [(347, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_347
  · decide +kernel
  · decide +kernel

private theorem prime_17077 : Nat.Prime 17077 := by
  apply pocklington_prime 15 17077 2 12 [(1423, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1423
  · decide +kernel
  · decide +kernel

private theorem prime_18461 : Nat.Prime 18461 := by
  apply pocklington_prime 15 18461 2 20 [(71, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_71
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_24989 : Nat.Prime 24989 := by
  apply pocklington_prime 15 24989 2 4 [(6247, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6247
  · decide +kernel
  · decide +kernel

private theorem prime_25673 : Nat.Prime 25673 := by
  apply pocklington_prime 15 25673 2 8 [(3209, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3209
  · decide +kernel
  · decide +kernel

private theorem prime_33349 : Nat.Prime 33349 := by
  apply pocklington_prime 16 33349 2 84 [(397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_37589 : Nat.Prime 37589 := by
  apply pocklington_prime 16 37589 2 4 [(9397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9397
  · decide +kernel
  · decide +kernel

private theorem prime_75161 : Nat.Prime 75161 := by
  apply pocklington_prime 17 75161 2 40 [(1879, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1879
  · decide +kernel
  · decide +kernel

private theorem prime_91411 : Nat.Prime 91411 := by
  apply pocklington_prime 17 91411 2 30 [(277, 1), (11, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_277
    · exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_126151 : Nat.Prime 126151 := by
  apply pocklington_prime 17 126151 2 150 [(29, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_142711 : Nat.Prime 142711 := by
  apply pocklington_prime 18 142711 2 30 [(71, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_71
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_146953 : Nat.Prime 146953 := by
  apply pocklington_prime 18 146953 2 72 [(157, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_150323 : Nat.Prime 150323 := by
  apply pocklington_prime 18 150323 2 2 [(75161, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_75161
  · decide +kernel
  · decide +kernel

private theorem prime_159791 : Nat.Prime 159791 := by
  apply pocklington_prime 18 159791 2 190 [(29, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_232681 : Nat.Prime 232681 := by
  apply pocklington_prime 18 232681 13 105 [(277, 1), (2, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_277
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_273233 : Nat.Prime 273233 := by
  apply pocklington_prime 19 273233 2 16 [(17077, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_17077
  · decide +kernel
  · decide +kernel

private theorem prime_284803 : Nat.Prime 284803 := by
  apply pocklington_prime 19 284803 2 42 [(6781, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6781
  · decide +kernel
  · decide +kernel

private theorem prime_300277 : Nat.Prime 300277 := by
  apply pocklington_prime 19 300277 2 36 [(439, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_439
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_333491 : Nat.Prime 333491 := by
  apply pocklington_prime 19 333491 2 10 [(33349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_33349
  · decide +kernel
  · decide +kernel

private theorem prime_338153 : Nat.Prime 338153 := by
  apply pocklington_prime 19 338153 2 344 [(983, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_983
  · decide +kernel
  · decide +kernel

private theorem prime_392053 : Nat.Prime 392053 := by
  apply pocklington_prime 19 392053 2 444 [(883, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_883
  · decide +kernel
  · decide +kernel

private theorem prime_526381 : Nat.Prime 526381 := by
  apply pocklington_prime 20 526381 3 60 [(283, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_283
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_546467 : Nat.Prime 546467 := by
  apply pocklington_prime 20 546467 2 2 [(273233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_273233
  · decide +kernel
  · decide +kernel

private theorem prime_666983 : Nat.Prime 666983 := by
  apply pocklington_prime 20 666983 2 2 [(333491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_333491
  · decide +kernel
  · decide +kernel

private theorem prime_949583 : Nat.Prime 949583 := by
  apply pocklington_prime 20 949583 2 38 [(24989, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_24989
  · decide +kernel
  · decide +kernel

private theorem prime_1202849 : Nat.Prime 1202849 := by
  apply pocklington_prime 21 1202849 2 32 [(37589, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_37589
  · decide +kernel
  · decide +kernel

private theorem prime_1899167 : Nat.Prime 1899167 := by
  apply pocklington_prime 21 1899167 2 2 [(949583, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_949583
  · decide +kernel
  · decide +kernel

private theorem prime_3792259 : Nat.Prime 3792259 := by
  apply pocklington_prime 22 3792259 3 578 [(3, 8)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_3830689 : Nat.Prime 3830689 := by
  apply pocklington_prime 22 3830689 3 288 [(283, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_283
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_16250291 : Nat.Prime 16250291 := by
  apply pocklington_prime 24 16250291 2 70 [(863, 1), (269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_863
    · exact prime_269
  · decide +kernel
  · decide +kernel

private theorem prime_28404853 : Nat.Prime 28404853 := by
  apply pocklington_prime 25 28404853 2 84 [(338153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_338153
  · decide +kernel
  · decide +kernel

private theorem prime_30904457 : Nat.Prime 30904457 := by
  apply pocklington_prime 25 30904457 2 2024 [(15269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_15269
  · decide +kernel
  · decide +kernel

private theorem prime_53028541 : Nat.Prime 53028541 := by
  apply pocklington_prime 26 53028541 3 540 [(347, 1), (283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_347
    · exact prime_283
  · decide +kernel
  · decide +kernel

private theorem prime_98002601 : Nat.Prime 98002601 := by
  apply pocklington_prime 27 98002601 3 5800 [(277, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_277
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_98725507 : Nat.Prime 98725507 := by
  apply pocklington_prime 27 98725507 2 66 [(43, 2), (809, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_43
    · exact prime_809
  · decide +kernel
  · decide +kernel

private theorem prime_119683357 : Nat.Prime 119683357 := by
  apply pocklington_prime 27 119683357 2 2964 [(271, 1), (149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_271
    · exact prime_149
  · decide +kernel
  · decide +kernel

private theorem prime_407818951 : Nat.Prime 407818951 := by
  apply pocklington_prime 29 407818951 2 7854 [(67, 1), (31, 1), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_67
    · exact prime_31
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_988152911 : Nat.Prime 988152911 := by
  apply pocklington_prime 30 988152911 2 10810 [(91411, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_91411
  · decide +kernel
  · decide +kernel

private theorem prime_1093620377 : Nat.Prime 1093620377 := by
  apply pocklington_prime 31 1093620377 3 7912 [(499, 1), (277, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_499
    · exact prime_277
  · decide +kernel
  · decide +kernel

private theorem prime_1306623239 : Nat.Prime 1306623239 := by
  apply pocklington_prime 31 1306623239 2 46 [(28404853, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_28404853
  · decide +kernel
  · decide +kernel

private theorem prime_1976305823 : Nat.Prime 1976305823 := by
  apply pocklington_prime 31 1976305823 2 2 [(988152911, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_988152911
  · decide +kernel
  · decide +kernel

private theorem prime_2114608543 : Nat.Prime 2114608543 := by
  apply pocklington_prime 31 2114608543 2 1758 [(1202849, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1202849
  · decide +kernel
  · decide +kernel

private theorem prime_2212378537 : Nat.Prime 2212378537 := by
  apply pocklington_prime 32 2212378537 3 27624 [(283, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_283
  · decide +kernel
  · decide +kernel

private theorem prime_3868096409 : Nat.Prime 3868096409 := by
  apply pocklington_prime 32 3868096409 2 88 [(18461, 1), (2381, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_18461
    · exact prime_2381
  · decide +kernel
  · decide +kernel

private theorem prime_6885321581 : Nat.Prime 6885321581 := by
  apply pocklington_prime 33 6885321581 2 54580 [(126151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_126151
  · decide +kernel
  · decide +kernel

private theorem prime_45039969589 : Nat.Prime 45039969589 := by
  apply pocklington_prime 36 45039969589 3 996 [(159791, 1), (283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_159791
    · exact prime_283
  · decide +kernel
  · decide +kernel

private theorem prime_71725926733 : Nat.Prime 71725926733 := by
  apply pocklington_prime 37 71725926733 2 251844 [(284803, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_284803
  · decide +kernel
  · decide +kernel

private theorem prime_318538204183 : Nat.Prime 318538204183 := by
  apply pocklington_prime 39 318538204183 2 19602 [(16250291, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_16250291
  · decide +kernel
  · decide +kernel

private theorem prime_330856917151 : Nat.Prime 330856917151 := by
  apply pocklington_prime 39 330856917151 2 496050 [(666983, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_666983
  · decide +kernel
  · decide +kernel

private theorem prime_338589230893 : Nat.Prime 338589230893 := by
  apply pocklington_prime 39 338589230893 2 10956 [(30904457, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_30904457
  · decide +kernel
  · decide +kernel

private theorem prime_401372204641 : Nat.Prime 401372204641 := by
  apply pocklington_prime 39 401372204641 2 353760 [(1399, 1), (811, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1399
    · exact prime_811
  · decide +kernel
  · decide +kernel

private theorem prime_430355560399 : Nat.Prime 430355560399 := by
  apply pocklington_prime 39 430355560399 2 6 [(71725926733, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_71725926733
  · decide +kernel
  · decide +kernel

private theorem prime_1612665551569 : Nat.Prime 1612665551569 := by
  apply pocklington_prime 41 1612665551569 2 816 [(1976305823, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1976305823
  · decide +kernel
  · decide +kernel

private theorem prime_4343215646437 : Nat.Prime 4343215646437 := by
  apply pocklington_prime 42 4343215646437 3 3324 [(1306623239, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1306623239
  · decide +kernel
  · decide +kernel

private theorem prime_19037206137589 : Nat.Prime 19037206137589 := by
  apply pocklington_prime 45 19037206137589 2 5196 [(142711, 1), (25673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_142711
    · exact prime_25673
  · decide +kernel
  · decide +kernel

private theorem prime_25329471355717 : Nat.Prime 25329471355717 := by
  apply pocklington_prime 45 25329471355717 2 25212 [(1899167, 1), (23, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1899167
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_25726327534139 : Nat.Prime 25726327534139 := by
  apply pocklington_prime 45 25726327534139 2 12166 [(2114608543, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2114608543
  · decide +kernel
  · decide +kernel

private theorem prime_44687154076291 : Nat.Prime 44687154076291 := by
  apply pocklington_prime 46 44687154076291 2 990 [(300277, 1), (150323, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_300277
    · exact prime_150323
  · decide +kernel
  · decide +kernel

private theorem prime_113620361303857 : Nat.Prime 113620361303857 := by
  apply pocklington_prime 47 113620361303857 3 86064 [(4679, 1), (997, 1), (283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_4679
    · exact prime_997
    · exact prime_283
  · decide +kernel
  · decide +kernel

private theorem prime_1125470603488333 : Nat.Prime 1125470603488333 := by
  apply pocklington_prime 50 1125470603488333 3 3324 [(338589230893, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_338589230893
  · decide +kernel
  · decide +kernel

private theorem prime_1750480695308113 : Nat.Prime 1750480695308113 := by
  apply pocklington_prime 51 1750480695308113 2 802608 [(392053, 1), (5563, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_392053
    · exact prime_5563
  · decide +kernel
  · decide +kernel

private theorem prime_2403898139108413 : Nat.Prime 2403898139108413 := by
  apply pocklington_prime 52 2403898139108413 3 621468 [(3868096409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3868096409
  · decide +kernel
  · decide +kernel

private theorem prime_51689114452666429 : Nat.Prime 51689114452666429 := by
  apply pocklington_prime 56 51689114452666429 3 156228 [(330856917151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_330856917151
  · decide +kernel
  · decide +kernel

private theorem prime_171028625446956073 : Nat.Prime 171028625446956073 := by
  apply pocklington_prime 58 171028625446956073 3 6648 [(25726327534139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_25726327534139
  · decide +kernel
  · decide +kernel

private theorem prime_210630238271667457 : Nat.Prime 210630238271667457 := by
  apply pocklington_prime 58 210630238271667457 2 346368 [(119683357, 1), (5081, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_119683357
    · exact prime_5081
  · decide +kernel
  · decide +kernel

private theorem prime_365883785511434081 : Nat.Prime 365883785511434081 := by
  apply pocklington_prime 59 365883785511434081 3 53139680 [(6885321581, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6885321581
  · decide +kernel
  · decide +kernel

private theorem prime_503043301124539621 : Nat.Prime 503043301124539621 := by
  apply pocklington_prime 59 503043301124539621 2 19860 [(25329471355717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_25329471355717
  · decide +kernel
  · decide +kernel

private theorem prime_987879984327104437 : Nat.Prime 987879984327104437 := by
  apply pocklington_prime 60 987879984327104437 3 3101292 [(318538204183, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_318538204183
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_187586762778384101173 : Nat.Prime 187586762778384101173 :=
  ECPP.compact_sound 187586762778384101173 0 179829643834857196035 42664480614954580519 1750480695308113 prime_1750480695308113 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_241933258159739996761 : Nat.Prime 241933258159739996761 :=
  ECPP.compact_sound 241933258159739996761 0 20819461769078507518 112576705639899468346 44687154076291 prime_44687154076291 (by decide +kernel)

private theorem prime_467848365579506297257 : Nat.Prime 467848365579506297257 := by
  apply pocklington_prime 69 467848365579506297257 2 7806552 [(407818951, 1), (146953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_407818951
    · exact prime_146953
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1085321433687924280279 : Nat.Prime 1085321433687924280279 :=
  ECPP.compact_sound 1085321433687924280279 0 527433830054184011110 426514478718099500184 430355560399 prime_430355560399 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13423153912072038217253 : Nat.Prime 13423153912072038217253 :=
  ECPP.compact_sound 13423153912072038217253 13423153912072038217252 9482920544496612129223 6546176423572502909330 401372204641 prime_401372204641 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_22860465627455431415533 : Nat.Prime 22860465627455431415533 :=
  ECPP.compact_sound 22860465627455431415533 0 16280644194435891873783 4995732145929676058392 19037206137589 prime_19037206137589 (by decide +kernel)

private theorem prime_96943448874943589381509 : Nat.Prime 96943448874943589381509 := by
  apply pocklington_prime 77 96943448874943589381509 3 109020691092 [(98725507, 1), (9007, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_98725507
    · exact prime_9007
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_167316226299716756841001 : Nat.Prime 167316226299716756841001 :=
  ECPP.compact_sound 167316226299716756841001 0 156166691556917248083396 141890954358749154840853 503043301124539621 prime_503043301124539621 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_387267726922027385897131 : Nat.Prime 387267726922027385897131 :=
  ECPP.compact_sound 387267726922027385897131 0 216048711969257152602838 142656943331083511958844 1612665551569 prime_1612665551569 (by decide +kernel)

private theorem prime_676569636302657152854889 : Nat.Prime 676569636302657152854889 := by
  apply pocklington_prime 80 676569636302657152854889 3 326475481896 [(3792259, 1), (546467, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3792259
    · exact prime_546467
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2807393527687113806933647 : Nat.Prime 2807393527687113806933647 :=
  ECPP.compact_sound 2807393527687113806933647 0 1807214145996841042040509 1785250612222837988527884 241933258159739996761 prime_241933258159739996761 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1675746534383010599808260597 : Nat.Prime 1675746534383010599808260597 :=
  ECPP.compact_sound 1675746534383010599808260597 1675746534383010599808260596 1328629731012863050056579537 1060109215105850912565951567 13423153912072038217253 prime_13423153912072038217253 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_360790146410767812510049633819 : Nat.Prime 360790146410767812510049633819 :=
  ECPP.compact_sound 360790146410767812510049633819 0 326556328145251137163808871853 260093526037116410838209153129 467848365579506297257 prime_467848365579506297257 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1931817041173557674596216370041 : Nat.Prime 1931817041173557674596216370041 :=
  ECPP.compact_sound 1931817041173557674596216370041 0 1688375889739379358416831385883 90300266987673475186208164519 22860465627455431415533 prime_22860465627455431415533 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6127581899703807800001946665349 : Nat.Prime 6127581899703807800001946665349 :=
  ECPP.compact_sound 6127581899703807800001946665349 3415179482415295897834000376336 1642363030591592061815998363558 1573358051421849010876065029400 210630238271667457 prime_210630238271667457 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15938535686132151387992059816549 : Nat.Prime 15938535686132151387992059816549 :=
  ECPP.compact_sound 15938535686132151387992059816549 0 13384301992290068259660497181926 13205823242787145283361623815263 167316226299716756841001 prime_167316226299716756841001 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_245104378987940286234579308767363 : Nat.Prime 245104378987940286234579308767363 :=
  ECPP.compact_sound 245104378987940286234579308767363 0 53506135907428292647925575646687 135429232868392896761644677147102 187586762778384101173 prime_187586762778384101173 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1094466928029300587954824869870629 : Nat.Prime 1094466928029300587954824869870629 :=
  ECPP.compact_sound 1094466928029300587954824869870629 993929765787580770460326799076766 354510132210441476972377320101644 740784473510014423399269907183414 1675746534383010599808260597 prime_1675746534383010599808260597 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9022355915462679671955054865598173 : Nat.Prime 9022355915462679671955054865598173 :=
  ECPP.compact_sound 9022355915462679671955054865598173 0 1812233934108806354794209593320284 3541505317521639813703343105482772 1085321433687924280279 prime_1085321433687924280279 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_82857146662649928349680164502836617 : Nat.Prime 82857146662649928349680164502836617 :=
  ECPP.compact_sound 82857146662649928349680164502836617 0 25738659966110924241565552389214806 1626542395488257287652957334486075 2807393527687113806933647 prime_2807393527687113806933647 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_168677523166336557970085043083903039 : Nat.Prime 168677523166336557970085043083903039 :=
  ECPP.compact_sound 168677523166336557970085043083903039 168677523166271556258102985988735039 109995840856424374358424066635611779 97458864111329087101624807547895123 15938535686132151387992059816549 prime_15938535686132151387992059816549 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_182338415065248588141528434773221037 : Nat.Prime 182338415065248588141528434773221037 :=
  ECPP.compact_sound 182338415065248588141528434773221037 0 1573268933702805204975830558542971 37824618410905437266625399292676158 1931817041173557674596216370041 prime_1931817041173557674596216370041 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_464053977484423450135101172918763069 : Nat.Prime 464053977484423450135101172918763069 :=
  ECPP.compact_sound 464053977484423450135101172918763069 464053977484423450135101172918763068 266088302859698947731454539953858798 278110893775313491681143328948768941 1094466928029300587954824869870629 prime_1094466928029300587954824869870629 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35380001624951519398243424578555971253 : Nat.Prime 35380001624951519398243424578555971253 :=
  ECPP.compact_sound 35380001624951519398243424578555971253 0 4876994096237564998418015300376775283 11534178359905498415252540236411678956 82857146662649928349680164502836617 prime_82857146662649928349680164502836617 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_342625144916199177828586613978279578057 : Nat.Prime 342625144916199177828586613978279578057 :=
  ECPP.compact_sound 342625144916199177828586613978279578057 0 336003084367361480351880149230711213685 123593652989505812694716850020342382967 387267726922027385897131 prime_387267726922027385897131 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_487914335884174463488431988112971564897 : Nat.Prime 487914335884174463488431988112971564897 :=
  ECPP.compact_sound 487914335884174463488431988112971564897 0 237973357311660330252707049007688910656 5707375226244040964222093697852534783 245104378987940286234579308767363 prime_245104378987940286234579308767363 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_861284182211089923507059768423548133249 : Nat.Prime 861284182211089923507059768423548133249 :=
  ECPP.compact_sound 861284182211089923507059768423548133249 1 252883974070722636834622049222903347717 595638530482096473392305653920889730012 464053977484423450135101172918763069 prime_464053977484423450135101172918763069 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1930857682900677671339821512568003196581 : Nat.Prime 1930857682900677671339821512568003196581 :=
  ECPP.compact_sound 1930857682900677671339821512568003196581 0 46678638088991970364872903387165774204 869591739235300992184309578210666971980 360790146410767812510049633819 prime_360790146410767812510049633819 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_28304001299961215518266252059020337436821 : Nat.Prime 28304001299961215518266252059020337436821 :=
  ECPP.compact_sound 28304001299961215518266252059020337436821 28304001299961215518266252059020285768946 7611281556385254688047418275999143252777 23830379529251916339003345988375656171639 35380001624951519398243424578555971253 prime_35380001624951519398243424578555971253 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29108342817768367135570180984703235998699 : Nat.Prime 29108342817768367135570180984703235998699 :=
  ECPP.compact_sound 29108342817768367135570180984703235998699 29108342817768367135570180984703184330824 7387490528293916480812579669265932770910 14257685658852700414271758205667101199010 168677523166336557970085043083903039 prime_168677523166336557970085043083903039 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_157777977571204799063836010201625836127331 : Nat.Prime 157777977571204799063836010201625836127331 :=
  ECPP.compact_sound 157777977571204799063836010201625836127331 0 82783812021219645588490393462567846555708 113449404296149993706673003992791239689947 182338415065248588141528434773221037 prime_182338415065248588141528434773221037 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_71608312662340711967012119240519610456143177 : Nat.Prime 71608312662340711967012119240519610456143177 :=
  ECPP.compact_sound 71608312662340711967012119240519610456143177 0 19681310683686943021814989606064082108457921 60004981621139517190619475137071716782032775 342625144916199177828586613978279578057 prime_342625144916199177828586613978279578057 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_130037472370311939131734257140388350179138837 : Nat.Prime 130037472370311939131734257140388350179138837 :=
  ECPP.compact_sound 130037472370311939131734257140388350179138837 0 97406724860925766966546340402957584586958900 71037936896677999712094352515944882974000660 1930857682900677671339821512568003196581 prime_1930857682900677671339821512568003196581 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_903057227578445822013914381484548831649210031 : Nat.Prime 903057227578445822013914381484548831649210031 :=
  ECPP.compact_sound 903057227578445822013914381484548831649210031 903057227578445822013914381484548831597542156 108185613413246795326518490889660038416702116 573167023667897090258701934159936493972078181 29108342817768367135570180984703235998699 prime_29108342817768367135570180984703235998699 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5431877497478156792541379835642982560371212287 : Nat.Prime 5431877497478156792541379835642982560371212287 :=
  ECPP.compact_sound 5431877497478156792541379835642982560371212287 5431877497478156792541379835642982560319544412 2412933533015098717469708350650900377826871017 282990233688940903427685455466379958141499074 28304001299961215518266252059020337436821 prime_28304001299961215518266252059020337436821 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_60272172685174816059903430766284901890249979221 : Nat.Prime 60272172685174816059903430766284901890249979221 :=
  ECPP.compact_sound 60272172685174816059903430766284901890249979221 0 5614027060485996938177914920416822521052458830 40082865667713269891081829829322014786116045433 9022355915462679671955054865598173 prime_9022355915462679671955054865598173 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_431654908728589811737148412134259042123028907789 : Nat.Prime 431654908728589811737148412134259042123028907789 :=
  ECPP.compact_sound 431654908728589811737148412134259042123028907789 431654908728589811737148412134259039770169067277 379252722675759989453879472601807127847704194620 272523876227266947241345916907636687557351459537 71608312662340711967012119240519610456143177 prime_71608312662340711967012119240519610456143177 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_22446055253886670210331721847069923772952544517333 : Nat.Prime 22446055253886670210331721847069923772952544517333 :=
  ECPP.compact_sound 22446055253886670210331721847069923772952544517333 1 5948106819814174758448591202154781877949193248482 1942059987083158877866438552323586223908770507372 431654908728589811737148412134259042123028907789 prime_431654908728589811737148412134259042123028907789 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_73532050675913275593082188155207381201613229669849 : Nat.Prime 73532050675913275593082188155207381201613229669849 :=
  ECPP.compact_sound 73532050675913275593082188155207381201613229669849 39690930257713562365138926609054588963751720408676 58941276468989206869472167565520342677635085451649 17829590473770049335710182016135412629559455822547 60272172685174816059903430766284901890249979221 prime_60272172685174816059903430766284901890249979221 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_82999086729507377055476874774277136230200968643043 : Nat.Prime 82999086729507377055476874774277136230200968643043 :=
  ECPP.compact_sound 82999086729507377055476874774277136230200968643043 38512201036224166642388016509921670444233141728797 61940287706240453593661561190038341974356402906005 51355284796152059864269527691126337513813522814042 903057227578445822013914381484548831649210031 prime_903057227578445822013914381484548831649210031 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_86803874401592319095540287081596646753341538139977 : Nat.Prime 86803874401592319095540287081596646753341538139977 :=
  ECPP.compact_sound 86803874401592319095540287081596646753341538139977 1 10603022676097391286454336275063732429280493988559 5216034407375450817141658415533193666738010521155 861284182211089923507059768423548133249 prime_861284182211089923507059768423548133249 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7167818635632216052928924273715974236729267258996559 : Nat.Prime 7167818635632216052928924273715974236729267258996559 :=
  ECPP.compact_sound 7167818635632216052928924273715974236729267258996559 7167818635632216052928924273715974236729267207328684 1966197753849177029835971090484644754807880515422348 6874113699121951951014593488532335424146152014963332 5431877497478156792541379835642982560371212287 prime_5431877497478156792541379835642982560371212287 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_80758111387810677874978998612535053028435767905768707 : Nat.Prime 80758111387810677874978998612535053028435767905768707 :=
  ECPP.compact_sound 80758111387810677874978998612535053028435767905768707 0 8614298527461345093040199790543752025127726858176584 12597117893126701042492780516213680473425506500364747 82999086729507377055476874774277136230200968643043 prime_82999086729507377055476874774277136230200968643043 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_793782297998448205318171011650668112406735292110220753 : Nat.Prime 793782297998448205318171011650668112406735292110220753 :=
  ECPP.compact_sound 793782297998448205318171011650668112406735292110220753 0 84038747131692344602653749809438632403873259990604211 770692808506104788111834172278484328856564437269100378 22446055253886670210331721847069923772952544517333 prime_22446055253886670210331721847069923772952544517333 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1240600972947557424513461783819227807877879712954247129 : Nat.Prime 1240600972947557424513461783819227807877879712954247129 :=
  ECPP.compact_sound 1240600972947557424513461783819227807877879712954247129 0 846657048682927278748466256903300688539010919786964815 744192358408525510937659738104276323521161303380845661 86803874401592319095540287081596646753341538139977 prime_86803874401592319095540287081596646753341538139977 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3244381139922645545717972302217509356091144895643452213 : Nat.Prime 3244381139922645545717972302217509356091144895643452213 :=
  ECPP.compact_sound 3244381139922645545717972302217509356091144895643452213 2524103681106060432712037918768426120835484849592360815 2396220573165375052428363033753580054136141409960952377 212606561391855232150594202881948978110465480274579157 73532050675913275593082188155207381201613229669849 prime_73532050675913275593082188155207381201613229669849 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5258980080031384269106878979221485351509029244377648397 : Nat.Prime 5258980080031384269106878979221485351509029244377648397 :=
  ECPP.compact_sound 5258980080031384269106878979221485351509029244377648397 4902625331756608954514173461664448096613607222457028702 3359414223522077318507359640347684523521657315854003425 3416935188439429235819683083519778711649356348222382571 157777977571204799063836010201625836127331 prime_157777977571204799063836010201625836127331 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2208919397833301944664808884033527421368030140243129278287 : Nat.Prime 2208919397833301944664808884033527421368030140243129278287 :=
  ECPP.compact_sound 2208919397833301944664808884033527421368030140243129278287 0 1784212784135497397512025310811742559401326343202441597307 735229023104349736903162836526878587627776033034934893134 130037472370311939131734257140388350179138837 prime_130037472370311939131734257140388350179138837 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4886523826478447151938660747684576391529073171456745692077 : Nat.Prime 4886523826478447151938660747684576391529073171456745692077 :=
  ECPP.compact_sound 4886523826478447151938660747684576391529073171456745692077 0 2836848988033409138710768299926384306610250417141448760663 4239654618660571304770479448189953314923028403311363990975 793782297998448205318171011650668112406735292110220753 prime_793782297998448205318171011650668112406735292110220753 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6532039081491678869239801323784122419488963275423747226597 : Nat.Prime 6532039081491678869239801323784122419488963275423747226597 :=
  ECPP.compact_sound 6532039081491678869239801323784122419488963275423747226597 0 478824582455687895993855364219843525530915961919993207649 5292280414029042837575948943768763262136258239602876889822 80758111387810677874978998612535053028435767905768707 prime_80758111387810677874978998612535053028435767905768707 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_108237050493831795288575635318089044399435322685346520087349 : Nat.Prime 108237050493831795288575635318089044399435322685346520087349 :=
  ECPP.compact_sound 108237050493831795288575635318089044399435322685346520087349 0 22738413061087778562475789626408930703524391369234770855830 90250386226419878779236973159898579171450546258128992271998 2208919397833301944664808884033527421368030140243129278287 prime_2208919397833301944664808884033527421368030140243129278287 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_44330544153812472562387530302993597418712010163095512613990869 : Nat.Prime 44330544153812472562387530302993597418712010163095512613990869 :=
  ECPP.compact_sound 44330544153812472562387530302993597418712010163095512613990869 0 40707826123273446592249757453684490608348415998174259227570189 18103999712324362491411244191457600539813163034803616535266018 4886523826478447151938660747684576391529073171456745692077 prime_4886523826478447151938660747684576391529073171456745692077 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_598536003304873238579778975105171378761180557569364645348519121 : Nat.Prime 598536003304873238579778975105171378761180557569364645348519121 :=
  ECPP.compact_sound 598536003304873238579778975105171378761180557569364645348519121 40132561237638787960038606109498092981167454754467653892448083 167812573459941578296345369816636755664609172276379849353558046 42047648757616269345811214179146014640480552391576061073150854 1240600972947557424513461783819227807877879712954247129 prime_1240600972947557424513461783819227807877879712954247129 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1602777360578734571769681245883324242677914183525919761850332383 : Nat.Prime 1602777360578734571769681245883324242677914183525919761850332383 :=
  ECPP.compact_sound 1602777360578734571769681245883324242677914183525919761850332383 1602777360578734571769681245883324242677914183525917408990491871 608122054730432068793130383036321493383858565733271505446225754 1326208554921862804276943443674340257645297492393325023308747795 5258980080031384269106878979221485351509029244377648397 prime_5258980080031384269106878979221485351509029244377648397 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1795608009914619715739336925315443069590188124338863980148542267 : Nat.Prime 1795608009914619715739336925315443069590188124338863980148542267 :=
  ECPP.compact_sound 1795608009914619715739336925315443069590188124338863980148542267 782980235045983136622039494590032864277343655342492390894083060 1409721876152497835451852892881676561100832921158778310116196484 413688665288313649774860714486510784283033669573547025129249218 598536003304873238579778975105171378761180557569364645348519121 prime_598536003304873238579778975105171378761180557569364645348519121 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6578179434607056812092761646042824281067373334871246108019737419 : Nat.Prime 6578179434607056812092761646042824281067373334871246108019737419 :=
  ECPP.compact_sound 6578179434607056812092761646042824281067373334871246108019737419 6578179434607056812092761646042824281067373334871246107968069544 5146955032294003127945135407991082479380820693810964873858632841 6206200901186147477682015300459940487456609850370075800388183415 7167818635632216052928924273715974236729267258996559 prime_7167818635632216052928924273715974236729267258996559 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11241041579808292437257459473093171529847778824249955763415822221 : Nat.Prime 11241041579808292437257459473093171529847778824249955763415822221 :=
  ECPP.compact_sound 11241041579808292437257459473093171529847778824249955763415822221 11241041579808292437257459473093171529847778824249955763415822220 5439696776869498507726589113465074145912438349689643424919562266 987917923768309181447654757270172199991135781613907130562105914 3244381139922645545717972302217509356091144895643452213 prime_3244381139922645545717972302217509356091144895643452213 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1216391027941436901625409456315007703490810442183003839766284711179 : Nat.Prime 1216391027941436901625409456315007703490810442183003839766284711179 :=
  ECPP.compact_sound 1216391027941436901625409456315007703490810442183003839766284711179 0 142312007838219934463647869858967263059681785403903232500034917641 1040473629631455408611179121673046274022809981975478464708896978804 108237050493831795288575635318089044399435322685346520087349 prime_108237050493831795288575635318089044399435322685346520087349 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_20681796142404586617219642615158647889241578978037705987585628105841 : Nat.Prime 20681796142404586617219642615158647889241578978037705987585628105841 :=
  ECPP.compact_sound 20681796142404586617219642615158647889241578978037705987585628105841 2308667985722529491508647290658652187879376743936079858968886255639 7900948330213122602512447942399660632092250462695610832959649618679 7193892736324129275953839226959883997103698653830298478301184704351 6578179434607056812092761646042824281067373334871246108019737419 prime_6578179434607056812092761646042824281067373334871246108019737419 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_23684220554346056314082920128232059002120698394052000062349576820657 : Nat.Prime 23684220554346056314082920128232059002120698394052000062349576820657 :=
  ECPP.compact_sound 23684220554346056314082920128232059002120698394052000062349576820657 1 13198713707363986930637681563821067874607990653048469742252834367910 36372930555877288523197599343955332839922215507075435069997242807 6532039081491678869239801323784122419488963275423747226597 prime_6532039081491678869239801323784122419488963275423747226597 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_98527673263256389031658165961515626408827138671915440035011964000087 : Nat.Prime 98527673263256389031658165961515626408827138671915440035011964000087 :=
  ECPP.compact_sound 98527673263256389031658165961515626408827138671915440035011964000087 0 82769850288859628813175154656652934838969489043907996737723725993230 75494048145442600206825966176311319056212666172010863897628603550899 1216391027941436901625409456315007703490810442183003839766284711179 prime_1216391027941436901625409456315007703490810442183003839766284711179 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_760641100295951887023771993606725523019623674301173719036717145337289 : Nat.Prime 760641100295951887023771993606725523019623674301173719036717145337289 :=
  ECPP.compact_sound 760641100295951887023771993606725523019623674301173719036717145337289 71053196716249535265510832727191310986952392475182417593120373772348 389186261237823404319640346788203110196783918765178136635983801219831 64357824755144759292077218314385176346318701410596387228589791203440 1795608009914619715739336925315443069590188124338863980148542267 prime_1795608009914619715739336925315443069590188124338863980148542267 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1131294744408709858861499061570122420432996604097485006781825142589464401 : Nat.Prime 1131294744408709858861499061570122420432996604097485006781825142589464401 :=
  ECPP.compact_sound 1131294744408709858861499061570122420432996604097485006781825142589464401 557440940232231806591296530643872044380867483421131222270930448090522213 3872219224419372624677112012951512758290504804573346987680687636468754 355256683471424982821932156580075165572895617512366363642982361507911797 98527673263256389031658165961515626408827138671915440035011964000087 prime_98527673263256389031658165961515626408827138671915440035011964000087 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14706831677313228165199487800411591458908370957865795934309780904139351417 : Nat.Prime 14706831677313228165199487800411591458908370957865795934309780904139351417 :=
  ECPP.compact_sound 14706831677313228165199487800411591458908370957865795934309780904139351417 0 12391050776484853677718273826594407026055180306644647799890362095710120523 11277381821601867312366393444034938858306711189736774616775215407851094915 1131294744408709858861499061570122420432996604097485006781825142589464401 prime_1131294744408709858861499061570122420432996604097485006781825142589464401 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29413663354626456330398975600823182925964071234170028111578716763726372041 : Nat.Prime 29413663354626456330398975600823182925964071234170028111578716763726372041 :=
  ECPP.compact_sound 29413663354626456330398975600823182925964071234170028111578716763726372041 1303727764448752178401491295862413168828831966834000158885421589607861845 24718665822311352955570819267757642669119129260155257859107437524078886830 1331471939170272757982711423003466670293622080065126834441303944670302261 14706831677313228165199487800411591458908370957865795934309780904139351417 prime_14706831677313228165199487800411591458908370957865795934309780904139351417 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3533458605048722769726972071853733740427104318199916112608771612356425775097 : Nat.Prime 3533458605048722769726972071853733740427104318199916112608771612356425775097 :=
  ECPP.compact_sound 3533458605048722769726972071853733740427104318199916112608771612356425775097 3234331533810027159724381858529169716945582649457417778774270013707256823101 2476497449724764400678541681340831837745537155478453395160950947896840315716 1535069163399816778722791171961542201317304433069730860822871743618919709134 20681796142404586617219642615158647889241578978037705987585628105841 prime_20681796142404586617219642615158647889241578978037705987585628105841 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_323751688748559832648587809262758613564546647693384550370237273749241926560473 : Nat.Prime 323751688748559832648587809262758613564546647693384550370237273749241926560473 :=
  ECPP.compact_sound 323751688748559832648587809262758613564546647693384550370237273749241926560473 204472298798683103660688881858725112109624749721423131005146355939224553265534 83675365402459939211911662888901637117015996945682581211191859810316902132370 238935380452016212253699726954792507381946689386419571630875023137660821067897 11241041579808292437257459473093171529847778824249955763415822221 prime_11241041579808292437257459473093171529847778824249955763415822221 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1984716348516774767350001277641145091113321631570784482286576885800758639259783 : Nat.Prime 1984716348516774767350001277641145091113321631570784482286576885800758639259783 :=
  ECPP.compact_sound 1984716348516774767350001277641145091113321631570784482286576885800758639259783 0 47553912723234058132012627860923577809337210084428857772232761879563614306371 320872922607791610157716973802608891088370566265900944393107557765714871676120 29413663354626456330398975600823182925964071234170028111578716763726372041 prime_29413663354626456330398975600823182925964071234170028111578716763726372041 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15994184823469412778136488091779431606242384935743498919341784810431857945880869 : Nat.Prime 15994184823469412778136488091779431606242384935743498919341784810431857945880869 :=
  ECPP.compact_sound 15994184823469412778136488091779431606242384935743498919341784810431857945880869 0 14994126467904321582012524317686314393036157819237700780055541224563484482860228 89108078246248046734124269908318171091645418485343126097068727482176481163348 760641100295951887023771993606725523019623674301173719036717145337289 prime_760641100295951887023771993606725523019623674301173719036717145337289 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_92286370095540624381095755342641614602284438830323968670531464704378920272657364729 : Nat.Prime 92286370095540624381095755342641614602284438830323968670531464704378920272657364729 :=
  ECPP.compact_sound 92286370095540624381095755342641614602284438830323968670531464704378920272657364729 87890727205267060674602284634474507282393301750157712974039150390768005478539855495 48748770450425665271697882845595020277112684620017938439239756452664660385329373534 39186029777924858706455980718340106143849548658597230767239313676015282299134078550 3533458605048722769726972071853733740427104318199916112608771612356425775097 prime_3533458605048722769726972071853733740427104318199916112608771612356425775097 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_276859110286621873143287266027924843806853433464680342331885958278187043570340498807 : Nat.Prime 276859110286621873143287266027924843806853433464680342331885958278187043570340498807 :=
  ECPP.compact_sound 276859110286621873143287266027924843806853433464680342331885958278187043570340498807 0 105461640584743724575546214890186092306006107214844788050296882629477018950562205327 226967354545309590212705475761045113600940976862390143604760830233162518248186146574 92286370095540624381095755342641614602284438830323968670531464704378920272657364729 prime_92286370095540624381095755342641614602284438830323968670531464704378920272657364729 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_293653233358898418606585921365070364290610073160358910307408955386047203786054551631 : Nat.Prime 293653233358898418606585921365070364290610073160358910307408955386047203786054551631 :=
  ECPP.compact_sound 293653233358898418606585921365070364290610073160358910307408955386047203786054551631 253237458943003687496222905510551990240368855544032854512189953088068001991323385798 212408204167456370783187744539897113810112547833865008668850378054989056405823612673 254908381915467482885037050916471677223185105209072881408959803086910844405112248754 15994184823469412778136488091779431606242384935743498919341784810431857945880869 prime_15994184823469412778136488091779431606242384935743498919341784810431857945880869 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2612832490877657182407722361070227337601288855035181730954409469217816552195599200063 : Nat.Prime 2612832490877657182407722361070227337601288855035181730954409469217816552195599200063 :=
  ECPP.compact_sound 2612832490877657182407722361070227337601288855035181730954409469217816552195599200063 2612832490877657182407722361070227337601288855035181730954409469217816552192208105279 114194837059130509816718961435978911157282766659594532860706843676280906863990153704 1121090706643107229325537264812760965351939615472692653803621944019553297538521716067 1602777360578734571769681245883324242677914183525919761850332383 prime_1602777360578734571769681245883324242677914183525919761850332383 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 :=
  ECPP.compact_sound 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 0 1526580130472932859821552552044316103870265115167760870196184758406630680949222919883 739493905761089854370217434496395432400374695095814641049253944679463376403730442557 1984716348516774767350001277641145091113321631570784482286576885800758639259783 prime_1984716348516774767350001277641145091113321631570784482286576885800758639259783 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 : Nat.Prime 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 :=
  ECPP.compact_sound 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 15541351137805832567355695254588151253139260287603415802670284661838454165776485056513 14708869015992476510505752927194742955528580889665822969738529015564643130645610518363 8546570240916526281887219211266469947395514170999712963115867321163410233427477336471 323751688748559832648587809262758613564546647693384550370237273749241926560473 prime_323751688748559832648587809262758613564546647693384550370237273749241926560473 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35714825226974221635484057317602304851084099109880661409383147328450988079011772864791 : Nat.Prime 35714825226974221635484057317602304851084099109880661409383147328450988079011772864791 :=
  ECPP.compact_sound 35714825226974221635484057317602304851084099109880661409383147328450988079011772864791 0 34709038167666909864407862203853480933510965961574791828398416152685862179004511738606 31148515635829333241012608784229549255831695148924796503882151796366497105062321370937 276859110286621873143287266027924843806853433464680342331885958278187043570340498807 prime_276859110286621873143287266027924843806853433464680342331885958278187043570340498807 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_458207724807894427972101916172421059470105304593686856251117098969568308288699575751722811773 : Nat.Prime 458207724807894427972101916172421059470105304593686856251117098969568308288699575751722811773 :=
  ECPP.compact_sound 458207724807894427972101916172421059470105304593686856251117098969568308288699575751722811773 0 370965135184642153920747744083723592794436538330385089131449646137734586057250947441274846978 416360072977246134139733302099015473766534050575871889056595261419279361690520875057693239015 293653233358898418606585921365070364290610073160358910307408955386047203786054551631 prime_293653233358898418606585921365070364290610073160358910307408955386047203786054551631 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_25356953902510862142059966782835637725755215404878596707802570405203356582647713685192582161017 : Nat.Prime 25356953902510862142059966782835637725755215404878596707802570405203356582647713685192582161017 :=
  ECPP.compact_sound 25356953902510862142059966782835637725755215404878596707802570405203356582647713685192582161017 0 2677354380259071719602931292342103367210601655630896310140186667142126062263747112248373082411 22378086649724818516603231310737432389311884201948913304015214151275271229034668187983396804002 35714825226974221635484057317602304851084099109880661409383147328450988079011772864791 prime_35714825226974221635484057317602304851084099109880661409383147328450988079011772864791 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_269386505597841090272522160041612033564434635845243003953584921848284801777260905694478390507387 : Nat.Prime 269386505597841090272522160041612033564434635845243003953584921848284801777260905694478390507387 :=
  ECPP.compact_sound 269386505597841090272522160041612033564434635845243003953584921848284801777260905694478390507387 0 151888474927692503167165055150261238630761569069612028766873472733690349424960911822191794475889 51467222370532607191488693646172170366643792000453489309393199142344738897110121091152376143751 2612832490877657182407722361070227337601288855035181730954409469217816552195599200063 prime_2612832490877657182407722361070227337601288855035181730954409469217816552195599200063 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2307482805128488454927456977238043033043724601844720493974735300982350143410566729174505535377947 : Nat.Prime 2307482805128488454927456977238043033043724601844720493974735300982350143410566729174505535377947 :=
  ECPP.compact_sound 2307482805128488454927456977238043033043724601844720493974735300982350143410566729174505535377947 0 1225106168290846423783544853109615148358170672826842343555991889987933663003854269613621312557906 1397594327317300169856004999762892186563545672956862214804248972822665384646727383252110618145631 25356953902510862142059966782835637725755215404878596707802570405203356582647713685192582161017 prime_25356953902510862142059966782835637725755215404878596707802570405203356582647713685192582161017 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_452266629805183737165781567538656434476570021961575971528953938510064453829925825891710812756233227 : Nat.Prime 452266629805183737165781567538656434476570021961575971528953938510064453829925825891710812756233227 :=
  ECPP.compact_sound 452266629805183737165781567538656434476570021961575971528953938510064453829925825891710812756233227 0 406026261512783210019013625087814551001400478443728727571577814410110901812485574718494195276249458 9895151017327042913283212347937278420365777764348858294754186777237855964144276894790115206127938 2307482805128488454927456977238043033043724601844720493974735300982350143410566729174505535377947 prime_2307482805128488454927456977238043033043724601844720493974735300982350143410566729174505535377947 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_637099085738894178494514908498412459379887913774001513584114372437187949250324688836931691310941047 : Nat.Prime 637099085738894178494514908498412459379887913774001513584114372437187949250324688836931691310941047 :=
  ECPP.compact_sound 637099085738894178494514908498412459379887913774001513584114372437187949250324688836931691310941047 590322618832607619238468814621706643399754286964512650786914976590055813051406447435377827024452450 154337088584311937636158449084685453955513117624411360669964600053467031763217651464056818125964467 121647120209958657295068257218054414735792619852314837940664367762481294967172938673198721593804108 269386505597841090272522160041612033564434635845243003953584921848284801777260905694478390507387 prime_269386505597841090272522160041612033564434635845243003953584921848284801777260905694478390507387 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8713948813504072795884125374307509440122315566193525272551195703901656659897271106946782048737102317379477 : Nat.Prime 8713948813504072795884125374307509440122315566193525272551195703901656659897271106946782048737102317379477 :=
  ECPP.compact_sound 8713948813504072795884125374307509440122315566193525272551195703901656659897271106946782048737102317379477 0 7583789324963019196453901844872860809354835354215307638958699358782121490528795735605977192777105966821198 1745792902372998280212975303612364733217490544448022108045035675734557755851260657223256532141274219479907 458207724807894427972101916172421059470105304593686856251117098969568308288699575751722811773 prime_458207724807894427972101916172421059470105304593686856251117098969568308288699575751722811773 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19732891672861927441704416585408378686619975352624801806052882009933225661499397595797109475671692504822536647 : Nat.Prime 19732891672861927441704416585408378686619975352624801806052882009933225661499397595797109475671692504822536647 :=
  ECPP.compact_sound 19732891672861927441704416585408378686619975352624801806052882009933225661499397595797109475671692504822536647 0 4227679386210994732662454397983249606698826703804713316116642553350321020982346499663490692063691205312777791 6246476638491245190482620291647990027522785858046579491549026884144672305900854870694499389431975733192100786 452266629805183737165781567538656434476570021961575971528953938510064453829925825891710812756233227 prime_452266629805183737165781567538656434476570021961575971528953938510064453829925825891710812756233227 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_44122745780519269759651075484973134743282264888469056838012567911013076244105417754260915197359189292502113770897 : Nat.Prime 44122745780519269759651075484973134743282264888469056838012567911013076244105417754260915197359189292502113770897 :=
  ECPP.compact_sound 44122745780519269759651075484973134743282264888469056838012567911013076244105417754260915197359189292502113770897 13773706699344002770842796391732623379536465957830535552336218897501542774903470644326419361990806718611466389937 22767290609548212403003377499029865741539439016140113615891394858954264097287002098576554538853937127564370257973 32489609358021854839085472421275781466282677046252122728713974993311738550278399773940370717983762852549158263881 19732891672861927441704416585408378686619975352624801806052882009933225661499397595797109475671692504822536647 prime_19732891672861927441704416585408378686619975352624801806052882009933225661499397595797109475671692504822536647 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_166450524359759883894091556189028857225181975389610066719199070882463052583241536315293741876817882593027651522253 : Nat.Prime 166450524359759883894091556189028857225181975389610066719199070882463052583241536315293741876817882593027651522253 :=
  ECPP.compact_sound 166450524359759883894091556189028857225181975389610066719199070882463052583241536315293741876817882593027651522253 0 8838460029944677634235048940061487415158320372949662136424135087412781633294872941923495256398811905894260495008 105226913062566172151168113257483782344261857531849129243339942158506459717474885370331080243756773802904036437971 637099085738894178494514908498412459379887913774001513584114372437187949250324688836931691310941047 prime_637099085738894178494514908498412459379887913774001513584114372437187949250324688836931691310941047 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_838332169829866125433370434214489560122363032880912079922732119640285060620533179185544007549775467147193931729413 : Nat.Prime 838332169829866125433370434214489560122363032880912079922732119640285060620533179185544007549775467147193931729413 :=
  ECPP.compact_sound 838332169829866125433370434214489560122363032880912079922732119640285060620533179185544007549775467147193931729413 838332169829866125433370434214489560122363032880912079922732119640285060620533179185544007549775467144841071888901 154430123841865771652622593538357752945467479129187858044067116290905930823818505685105362038086240078589686404637 191411987575213016817115011270556493823878310370018298202251419324629826337612986630897216372681400100634444603797 44122745780519269759651075484973134743282264888469056838012567911013076244105417754260915197359189292502113770897 prime_44122745780519269759651075484973134743282264888469056838012567911013076244105417754260915197359189292502113770897 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_45838797524636864391208322156163888711503354679886989778604061229015966585476804185692633655109983312107962022879217083577 : Nat.Prime 45838797524636864391208322156163888711503354679886989778604061229015966585476804185692633655109983312107962022879217083577 :=
  ECPP.compact_sound 45838797524636864391208322156163888711503354679886989778604061229015966585476804185692633655109983312107962022879217083577 11974098719012088734488155668896742426785734592856159696828372385449935813927178872428576438442957433638427508192560640398 5821018950509109413979622983899966489611804314288881474339972947021145024142931677189571998816297669878689350918276076360 14620500174642494971212187604424276367338626812102672512117082417318975512111378451421571110040364154943568238912664118697 838332169829866125433370434214489560122363032880912079922732119640285060620533179185544007549775467147193931729413 prime_838332169829866125433370434214489560122363032880912079922732119640285060620533179185544007549775467147193931729413 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1650196710886927118083499597621899993614120768475931632029746217349335463873185617037702274776532695162159699818919368171941 : Nat.Prime 1650196710886927118083499597621899993614120768475931632029746217349335463873185617037702274776532695162159699818919368171941 :=
  ECPP.compact_sound 1650196710886927118083499597621899993614120768475931632029746217349335463873185617037702274776532695162159699818919368171941 1 624650643252479605130574297349200039066993672605662671672217698103361727997344537666756708120442855405578762453187807144488 1298580318214837539571669653689585205527542029211187274281647519081317227079316238773622648257573130195720992158030068105827 45838797524636864391208322156163888711503354679886989778604061229015966585476804185692633655109983312107962022879217083577 prime_45838797524636864391208322156163888711503354679886989778604061229015966585476804185692633655109983312107962022879217083577 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_55041764002323437303348976212823119018596071012820979101785902373077614111713498867363155840340262213320383049074411583605317 : Nat.Prime 55041764002323437303348976212823119018596071012820979101785902373077614111713498867363155840340262213320383049074411583605317 :=
  ECPP.compact_sound 55041764002323437303348976212823119018596071012820979101785902373077614111713498867363155840340262213320383049074411583605317 0 10551483944907032099555430632363176040913027567985301986488525344641770494995423909224898448751309490412633343011233895562517 13815829654601074426089003434015393174940255356465482561832310614561124283898993543493084275189461573476048313807523945348668 166450524359759883894091556189028857225181975389610066719199070882463052583241536315293741876817882593027651522253 prime_166450524359759883894091556189028857225181975389610066719199070882463052583241536315293741876817882593027651522253 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_18435997654028749763228857504631866728656957225413108193036324731760741891837504399126668994583412651917917207630279837678613283 : Nat.Prime 18435997654028749763228857504631866728656957225413108193036324731760741891837504399126668994583412651917917207630279837678613283 :=
  ECPP.compact_sound 18435997654028749763228857504631866728656957225413108193036324731760741891837504399126668994583412651917917207630279837678613283 0 16885531357908451563183831184185251998083930778491802262922165548631848030195922285977634285970689485070967256499479817266442596 1804539412497283329972391750604633691920968361125720916449702225263180676591004185401560039712846533021580571616519143221437806 1650196710886927118083499597621899993614120768475931632029746217349335463873185617037702274776532695162159699818919368171941 prime_1650196710886927118083499597621899993614120768475931632029746217349335463873185617037702274776532695162159699818919368171941 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_49922879950107357634137521425030568949866636408628628045319813459465853185457319586121442974846809204655058580782792188794122673 : Nat.Prime 49922879950107357634137521425030568949866636408628628045319813459465853185457319586121442974846809204655058580782792188794122673 :=
  ECPP.compact_sound 49922879950107357634137521425030568949866636408628628045319813459465853185457319586121442974846809204655058580782792188794122673 49922879950107357634137521425030568949866636408628628045319813459465853185457319586121442974846809204655058578434514233234698673 31220684802203998524140877918990188121589516362893793870030548950113206661725678955478637223526508585172969903515727005070582366 4603752713304980126558918096765963896026362814595520321621466042256993931632259891615072360067126236926561860532790116594913219 55041764002323437303348976212823119018596071012820979101785902373077614111713498867363155840340262213320383049074411583605317 prime_55041764002323437303348976212823119018596071012820979101785902373077614111713498867363155840340262213320383049074411583605317 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_363039182997180704715448055802822297403430179963547383145565683478325465302000001101472453153661946044793018295359188700284629281037 : Nat.Prime 363039182997180704715448055802822297403430179963547383145565683478325465302000001101472453153661946044793018295359188700284629281037 :=
  ECPP.compact_sound 363039182997180704715448055802822297403430179963547383145565683478325465302000001101472453153661946044793018295359188700284629281037 363039182997180704715448055802822297403430179963547383145565683478325465302000001101472453153661946044793018295359188700284629281036 320766153064377428133525847138528533399683834965655606551114440306843308852868828170522212500389266440967831486400441039126207518987 310118203074082137220901362631302629050740356563849270833715702340944129712298723417148032715986757624650610627475039269454766685486 49922879950107357634137521425030568949866636408628628045319813459465853185457319586121442974846809204655058580782792188794122673 prime_49922879950107357634137521425030568949866636408628628045319813459465853185457319586121442974846809204655058580782792188794122673 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_30692636253173771403884677175236161550019938200196005674583117299654382752140214697515192365440162276326298635799680168167053945379194409 : Nat.Prime 30692636253173771403884677175236161550019938200196005674583117299654382752140214697515192365440162276326298635799680168167053945379194409 :=
  ECPP.compact_sound 30692636253173771403884677175236161550019938200196005674583117299654382752140214697515192365440162276326298635799680168167053945379194409 0 15502672173471094748828253898604088310261719904914579129907414286844451438408264631783870308408411765938729108224849473149687402687108060 16778727572012751431261031186868616487025881074693072887452385665714761272558786013545590034808389509243383492711586879882500359044504767 18435997654028749763228857504631866728656957225413108193036324731760741891837504399126668994583412651917917207630279837678613283 prime_18435997654028749763228857504631866728656957225413108193036324731760741891837504399126668994583412651917917207630279837678613283 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1825415519175798963017459506663136802887001393267366149423557114906303520954342126929167223986912648441283754917923271238744754484740560267821 : Nat.Prime 1825415519175798963017459506663136802887001393267366149423557114906303520954342126929167223986912648441283754917923271238744754484740560267821 :=
  ECPP.compact_sound 1825415519175798963017459506663136802887001393267366149423557114906303520954342126929167223986912648441283754917923271238744754484740560267821 3391094784 550268159899675424798907064624072283687474064128203208776784656794595081878101629069702040744429272773832645777201696004797442559388487437792 1112308375401743426253731764562287185613333882147815433653902207409965218400519683819030692227846415071364012526566875335155097160089414587257 363039182997180704715448055802822297403430179963547383145565683478325465302000001101472453153661946044793018295359188700284629281037 prime_363039182997180704715448055802822297403430179963547383145565683478325465302000001101472453153661946044793018295359188700284629281037 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_715862893685068787410730272103046838472691230685844358735729492982688161719282199818688873612463699311645285521899544721703987380355333597389217 : Nat.Prime 715862893685068787410730272103046838472691230685844358735729492982688161719282199818688873612463699311645285521899544721703987380355333597389217 :=
  ECPP.compact_sound 715862893685068787410730272103046838472691230685844358735729492982688161719282199818688873612463699311645285521899544721703987380355333597389217 463829268134659998450960912460605402813843835900966783909717446956208563927668518020757519231603713844469388237172321639850462477047603290512617 479693709669975216571596002015377505552111759353994076747337636103811805627340806221049248588740854714200561557975044328014180997837916485577875 485295819461767031697485656529315738170447371255628428866250147047805032386323508173218306922098775115588203564822737746955257771201788164717923 30692636253173771403884677175236161550019938200196005674583117299654382752140214697515192365440162276326298635799680168167053945379194409 prime_30692636253173771403884677175236161550019938200196005674583117299654382752140214697515192365440162276326298635799680168167053945379194409 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_344785340662901790493354485334623067094633113582607333564041810082209995458989015166261435941332146867888878796519111162406878909658593820698823094297 : Nat.Prime 344785340662901790493354485334623067094633113582607333564041810082209995458989015166261435941332146867888878796519111162406878909658593820698823094297 :=
  ECPP.compact_sound 344785340662901790493354485334623067094633113582607333564041810082209995458989015166261435941332146867888878796519111162406878909658593820698823094297 119218575209398751646754165761380578613944222413730258302502701391779393424200903736395577551010077193371761985017875962339398735670840938311837828564 243435845508614202743727324932529641616597687150768369359857620319681706271451577421617988289943517342331544570362824760090599856911043736949320704398 213374831808777878432092240199006749343976104759906008060305818573058027523799004990818173397610940874782674146333525283373378158879179215808310045204 715862893685068787410730272103046838472691230685844358735729492982688161719282199818688873612463699311645285521899544721703987380355333597389217 prime_715862893685068787410730272103046838472691230685844358735729492982688161719282199818688873612463699311645285521899544721703987380355333597389217 (by decide +kernel)

private theorem case_831_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 831 ∣ p - 1 → 4 * 831 ∣ q - 1 →
      p * q ∣ 2 ^ 831 - 2 ^ ((831 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (9973, 1), (232681, 1), (98002601, 1), (1093620377, 1), (4343215646437, 1), (1125470603488333, 1), (51689114452666429, 1), (365883785511434081, 1), (676569636302657152854889, 1), (6127581899703807800001946665349, 1), (487914335884174463488431988112971564897, 1), (23684220554346056314082920128232059002120698394052000062349576820657, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_9973
    · exact prime_232681
    · exact prime_98002601
    · exact prime_1093620377
    · exact prime_4343215646437
    · exact prime_1125470603488333
    · exact prime_51689114452666429
    · exact prime_365883785511434081
    · exact prime_676569636302657152854889
    · exact prime_6127581899703807800001946665349
    · exact prime_487914335884174463488431988112971564897
    · exact prime_23684220554346056314082920128232059002120698394052000062349576820657
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_831_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 831 ∣ p - 1 → 4 * 831 ∣ q - 1 →
      p * q ∣ 2 ^ 831 + 2 ^ ((831 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1109, 1), (171028625446956073, 1), (987879984327104437, 1), (44330544153812472562387530302993597418712010163095512613990869, 1), (344785340662901790493354485334623067094633113582607333564041810082209995458989015166261435941332146867888878796519111162406878909658593820698823094297, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1109
    · exact prime_171028625446956073
    · exact prime_987879984327104437
    · exact prime_44330544153812472562387530302993597418712010163095512613990869
    · exact prime_344785340662901790493354485334623067094633113582607333564041810082209995458989015166261435941332146867888878796519111162406878909658593820698823094297
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_849_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 849 ∣ p - 1 → 4 * 849 ∣ q - 1 →
      p * q ∣ 2 ^ 849 - 2 ^ ((849 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (3830689, 1), (53028541, 1), (45039969589, 1), (2403898139108413, 1), (96943448874943589381509, 1), (15541351137805832567355695254588151253139260287603415802670284661840802443732044480513, 1), (8713948813504072795884125374307509440122315566193525272551195703901656659897271106946782048737102317379477, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_3830689
    · exact prime_53028541
    · exact prime_45039969589
    · exact prime_2403898139108413
    · exact prime_96943448874943589381509
    · exact prime_15541351137805832567355695254588151253139260287603415802670284661840802443732044480513
    · exact prime_8713948813504072795884125374307509440122315566193525272551195703901656659897271106946782048737102317379477
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_849_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 849 ∣ p - 1 → 4 * 849 ∣ q - 1 →
      p * q ∣ 2 ^ 849 + 2 ^ ((849 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (526381, 1), (2212378537, 1), (113620361303857, 1), (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061, 1), (1825415519175798963017459506663136802887001393267366149423557114906303520954342126929167223986912648441283754917923271238744754484740560267821, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_526381
    · exact prime_2212378537
    · exact prime_113620361303857
    · exact prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061
    · exact prime_1825415519175798963017459506663136802887001393267366149423557114906303520954342126929167223986912648441283754917923271238744754484740560267821
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_831_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_831_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_849_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_849_M p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3.window

import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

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

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_11 : Nat.Prime 11 := by
  norm_num

private theorem prime_17 : Nat.Prime 17 := by
  norm_num

private theorem prime_19 : Nat.Prime 19 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_41 : Nat.Prime 41 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_53 : Nat.Prime 53 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_101 : Nat.Prime 101 := by
  norm_num

private theorem prime_107 : Nat.Prime 107 := by
  norm_num

private theorem prime_149 : Nat.Prime 149 := by
  norm_num

private theorem prime_167 : Nat.Prime 167 := by
  norm_num

private theorem prime_179 : Nat.Prime 179 := by
  norm_num

private theorem prime_227 : Nat.Prime 227 := by
  norm_num

private theorem prime_229 : Nat.Prime 229 := by
  norm_num

private theorem prime_233 : Nat.Prime 233 := by
  norm_num

private theorem prime_241 : Nat.Prime 241 := by
  norm_num

private theorem prime_283 : Nat.Prime 283 := by
  norm_num

private theorem prime_337 : Nat.Prime 337 := by
  norm_num

private theorem prime_379 : Nat.Prime 379 := by
  norm_num

private theorem prime_397 : Nat.Prime 397 := by
  norm_num

private theorem prime_409 : Nat.Prime 409 := by
  norm_num

private theorem prime_457 : Nat.Prime 457 := by
  norm_num

private theorem prime_463 : Nat.Prime 463 := by
  norm_num

private theorem prime_479 : Nat.Prime 479 := by
  norm_num

private theorem prime_569 : Nat.Prime 569 := by
  norm_num

private theorem prime_673 : Nat.Prime 673 := by
  norm_num

private theorem prime_683 : Nat.Prime 683 := by
  norm_num

private theorem prime_821 : Nat.Prime 821 := by
  norm_num

private theorem prime_823 : Nat.Prime 823 := by
  norm_num

private theorem prime_829 : Nat.Prime 829 := by
  norm_num

private theorem prime_887 : Nat.Prime 887 := by
  norm_num

private theorem prime_1103 : Nat.Prime 1103 := by
  norm_num

private theorem prime_1153 : Nat.Prime 1153 := by
  norm_num

private theorem prime_1187 : Nat.Prime 1187 := by
  norm_num

private theorem prime_1549 : Nat.Prime 1549 := by
  norm_num

private theorem prime_2111 : Nat.Prime 2111 := by
  norm_num

private theorem prime_2473 : Nat.Prime 2473 := by
  norm_num

private theorem prime_2741 : Nat.Prime 2741 := by
  norm_num

private theorem prime_3541 : Nat.Prime 3541 := by
  norm_num

private theorem prime_5419 : Nat.Prime 5419 := by
  norm_num

private theorem prime_6709 : Nat.Prime 6709 := by
  norm_num

private theorem prime_6971 : Nat.Prime 6971 := by
  norm_num

private theorem prime_7963 : Nat.Prime 7963 := by
  norm_num

private theorem prime_9533 : Nat.Prime 9533 := by
  norm_num

private theorem prime_11117 : Nat.Prime 11117 := by
  apply pocklington_prime 14 11117 2 28 [(397, 1)]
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

private theorem prime_16889 : Nat.Prime 16889 := by
  apply pocklington_prime 15 16889 2 8 [(2111, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2111
  · decide +kernel
  · decide +kernel

private theorem prime_19753 : Nat.Prime 19753 := by
  apply pocklington_prime 15 19753 2 24 [(823, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_823
  · decide +kernel
  · decide +kernel

private theorem prime_33377 : Nat.Prime 33377 := by
  apply pocklington_prime 16 33377 3 7 [(149, 1), (2, 5)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_149
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_34591 : Nat.Prime 34591 := by
  apply pocklington_prime 16 34591 2 30 [(1153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1153
  · decide +kernel
  · decide +kernel

private theorem prime_39569 : Nat.Prime 39569 := by
  apply pocklington_prime 16 39569 2 16 [(2473, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2473
  · decide +kernel
  · decide +kernel

private theorem prime_44371 : Nat.Prime 44371 := by
  apply pocklington_prime 16 44371 2 90 [(29, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_29
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_48533 : Nat.Prime 48533 := by
  apply pocklington_prime 16 48533 2 44 [(1103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1103
  · decide +kernel
  · decide +kernel

private theorem prime_50551 : Nat.Prime 50551 := by
  apply pocklington_prime 16 50551 2 150 [(337, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_337
  · decide +kernel
  · decide +kernel

private theorem prime_79139 : Nat.Prime 79139 := by
  apply pocklington_prime 17 79139 2 2 [(39569, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_39569
  · decide +kernel
  · decide +kernel

private theorem prime_382357 : Nat.Prime 382357 := by
  apply pocklington_prime 19 382357 2 468 [(43, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_43
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_1229401 : Nat.Prime 1229401 := by
  apply pocklington_prime 21 1229401 2 72 [(683, 1), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_683
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_1396327 : Nat.Prime 1396327 := by
  apply pocklington_prime 21 1396327 2 6 [(569, 1), (409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_569
    · exact prime_409
  · decide +kernel
  · decide +kernel

private theorem prime_5809313 : Nat.Prime 5809313 := by
  apply pocklington_prime 23 5809313 2 32 [(479, 1), (379, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_479
    · exact prime_379
  · decide +kernel
  · decide +kernel

private theorem prime_5886281 : Nat.Prime 5886281 := by
  apply pocklington_prime 23 5886281 2 1240 [(101, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_101
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_6052337 : Nat.Prime 6052337 := by
  apply pocklington_prime 23 6052337 3 304 [(463, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_463
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_6483713 : Nat.Prime 6483713 := by
  apply pocklington_prime 23 6483713 3 589 [(2, 8), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_9193181 : Nat.Prime 9193181 := by
  apply pocklington_prime 24 9193181 2 20 [(683, 1), (673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_683
    · exact prime_673
  · decide +kernel
  · decide +kernel

private theorem prime_10919017 : Nat.Prime 10919017 := by
  apply pocklington_prime 24 10919017 2 216 [(50551, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_50551
  · decide +kernel
  · decide +kernel

private theorem prime_11637349 : Nat.Prime 11637349 := by
  apply pocklington_prime 24 11637349 3 228 [(1187, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1187
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_17147197 : Nat.Prime 17147197 := by
  apply pocklington_prime 25 17147197 3 396 [(53, 1), (43, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_53
    · exact prime_43
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_17678041 : Nat.Prime 17678041 := by
  apply pocklington_prime 25 17678041 3 120 [(823, 1), (179, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_823
    · exact prime_179
  · decide +kernel
  · decide +kernel

private theorem prime_49462669 : Nat.Prime 49462669 := by
  apply pocklington_prime 26 49462669 2 36 [(1549, 1), (887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1549
    · exact prime_887
  · decide +kernel
  · decide +kernel

private theorem prime_50308897 : Nat.Prime 50308897 := by
  apply pocklington_prime 26 50308897 3 5856 [(11, 2), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_203478673 : Nat.Prime 203478673 := by
  apply pocklington_prime 28 203478673 2 12048 [(16889, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_16889
  · decide +kernel
  · decide +kernel

private theorem prime_551590861 : Nat.Prime 551590861 := by
  apply pocklington_prime 30 551590861 2 60 [(9193181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9193181
  · decide +kernel
  · decide +kernel

private theorem prime_1257145997 : Nat.Prime 1257145997 := by
  apply pocklington_prime 31 1257145997 2 388 [(107, 2), (283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_107
    · exact prime_283
  · decide +kernel
  · decide +kernel

private theorem prime_2489535877 : Nat.Prime 2489535877 := by
  apply pocklington_prime 32 2489535877 2 228 [(10919017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_10919017
  · decide +kernel
  · decide +kernel

private theorem prime_6666775259 : Nat.Prime 6666775259 := by
  apply pocklington_prime 33 6666775259 2 8294 [(3541, 1), (227, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3541
    · exact prime_227
  · decide +kernel
  · decide +kernel

private theorem prime_9484697449 : Nat.Prime 9484697449 := by
  apply pocklington_prime 34 9484697449 2 5112 [(7963, 1), (233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7963
    · exact prime_233
  · decide +kernel
  · decide +kernel

private theorem prime_10248095281 : Nat.Prime 10248095281 := by
  apply pocklington_prime 34 10248095281 2 5520 [(11117, 1), (167, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11117
    · exact prime_167
  · decide +kernel
  · decide +kernel

private theorem prime_14245248673 : Nat.Prime 14245248673 := by
  apply pocklington_prime 34 14245248673 2 288 [(49462669, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_49462669
  · decide +kernel
  · decide +kernel

private theorem prime_61488571687 : Nat.Prime 61488571687 := by
  apply pocklington_prime 36 61488571687 2 6 [(10248095281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_10248095281
  · decide +kernel
  · decide +kernel

private theorem prime_74048543351 : Nat.Prime 74048543351 := by
  apply pocklington_prime 37 74048543351 2 50 [(44371, 1), (33377, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_44371
    · exact prime_33377
  · decide +kernel
  · decide +kernel

private theorem prime_433311511273 : Nat.Prime 433311511273 := by
  apply pocklington_prime 39 433311511273 2 192552 [(2741, 1), (821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2741
    · exact prime_821
  · decide +kernel
  · decide +kernel

private theorem prime_533690350507 : Nat.Prime 533690350507 := by
  apply pocklington_prime 39 533690350507 2 434106 [(1229401, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1229401
  · decide +kernel
  · decide +kernel

private theorem prime_1732040315303 : Nat.Prime 1732040315303 := by
  apply pocklington_prime 41 1732040315303 2 1240426 [(1396327, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1396327
  · decide +kernel
  · decide +kernel

private theorem prime_1759217765581 : Nat.Prime 1759217765581 := by
  apply pocklington_prime 41 1759217765581 3 184140 [(5419, 1), (43, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5419
    · exact prime_43
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_2069262311063 : Nat.Prime 2069262311063 := by
  apply pocklington_prime 41 2069262311063 2 1646 [(1257145997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1257145997
  · decide +kernel
  · decide +kernel

private theorem prime_3076973713369 : Nat.Prime 3076973713369 := by
  apply pocklington_prime 42 3076973713369 2 216 [(14245248673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_14245248673
  · decide +kernel
  · decide +kernel

private theorem prime_7075807564909 : Nat.Prime 7075807564909 := by
  apply pocklington_prime 43 7075807564909 2 12828 [(551590861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_551590861
  · decide +kernel
  · decide +kernel

private theorem prime_10392241891819 : Nat.Prime 10392241891819 := by
  apply pocklington_prime 44 10392241891819 2 6 [(1732040315303, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1732040315303
  · decide +kernel
  · decide +kernel

private theorem prime_14237901298669 : Nat.Prime 14237901298669 := by
  apply pocklington_prime 44 14237901298669 2 2418828 [(5886281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_5886281
  · decide +kernel
  · decide +kernel

private theorem prime_20437397964877 : Nat.Prime 20437397964877 := by
  apply pocklington_prime 45 20437397964877 2 276 [(74048543351, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_74048543351
  · decide +kernel
  · decide +kernel

private theorem prime_28662755690879 : Nat.Prime 28662755690879 := by
  apply pocklington_prime 45 28662755690879 2 3022 [(9484697449, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9484697449
  · decide +kernel
  · decide +kernel

private theorem prime_45003785064757 : Nat.Prime 45003785064757 := by
  apply pocklington_prime 46 45003785064757 2 221172 [(203478673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_203478673
  · decide +kernel
  · decide +kernel

private theorem prime_260999287268899 : Nat.Prime 260999287268899 := by
  apply pocklington_prime 48 260999287268899 2 3927486 [(9533, 1), (6971, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_9533
    · exact prime_6971
  · decide +kernel
  · decide +kernel

private theorem prime_1043997149075597 : Nat.Prime 1043997149075597 := by
  apply pocklington_prime 50 1043997149075597 2 4 [(260999287268899, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_260999287268899
  · decide +kernel
  · decide +kernel

private theorem prime_9679704748795513 : Nat.Prime 9679704748795513 := by
  apply pocklington_prime 54 9679704748795513 2 1368 [(7075807564909, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_7075807564909
  · decide +kernel
  · decide +kernel

private theorem prime_12178042892719159 : Nat.Prime 12178042892719159 := by
  apply pocklington_prime 54 12178042892719159 2 8698326 [(5809313, 1), (241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5809313
    · exact prime_241
  · decide +kernel
  · decide +kernel

private theorem prime_14930234248811251 : Nat.Prime 14930234248811251 := by
  apply pocklington_prime 54 14930234248811251 2 3750 [(50308897, 1), (79139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_50308897
    · exact prime_79139
  · decide +kernel
  · decide +kernel

private theorem prime_40983187558120903 : Nat.Prime 40983187558120903 := by
  apply pocklington_prime 56 40983187558120903 2 6147378 [(6666775259, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_6666775259
  · decide +kernel
  · decide +kernel

private theorem prime_48712171570876637 : Nat.Prime 48712171570876637 := by
  apply pocklington_prime 56 48712171570876637 2 4 [(12178042892719159, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_12178042892719159
  · decide +kernel
  · decide +kernel

private theorem prime_164485916302253347 : Nat.Prime 164485916302253347 := by
  apply pocklington_prime 58 164485916302253347 2 379602 [(433311511273, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_433311511273
  · decide +kernel
  · decide +kernel

private theorem prime_303358134273786913 : Nat.Prime 303358134273786913 := by
  apply pocklington_prime 59 303358134273786913 2 568416 [(533690350507, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_533690350507
  · decide +kernel
  · decide +kernel

private theorem prime_950630412103948987 : Nat.Prime 950630412103948987 := by
  apply pocklington_prime 60 950630412103948987 2 15460278 [(61488571687, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_61488571687
  · decide +kernel
  · decide +kernel

private theorem prime_3825173678485409449 : Nat.Prime 3825173678485409449 := by
  apply pocklington_prime 62 3825173678485409449 3 2748504 [(48533, 1), (34591, 1), (829, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_48533
    · exact prime_34591
    · exact prime_829
  · decide +kernel
  · decide +kernel

private theorem prime_6076703304307781077 : Nat.Prime 6076703304307781077 := by
  apply pocklington_prime 63 6076703304307781077 2 2936652 [(2069262311063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2069262311063
  · decide +kernel
  · decide +kernel

private theorem prime_7983838621160200177 : Nat.Prime 7983838621160200177 := by
  apply pocklington_prime 63 7983838621160200177 3 278544 [(28662755690879, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_28662755690879
  · decide +kernel
  · decide +kernel

private theorem prime_464235512584146182617 : Nat.Prime 464235512584146182617 := by
  apply pocklington_prime 69 464235512584146182617 3 27794712 [(2489535877, 1), (6709, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2489535877
    · exact prime_6709
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_680391544146501660943 : Nat.Prime 680391544146501660943 :=
  ECPP.compact_sound 680391544146501660943 0 296399101505781076962 235122657469205512671 14237901298669 prime_14237901298669 (by decide +kernel)

private theorem prime_924509587369596772157 : Nat.Prime 924509587369596772157 := by
  apply pocklington_prime 70 924509587369596772157 3 885548 [(1043997149075597, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1043997149075597
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_71957668373308699979863 : Nat.Prime 71957668373308699979863 :=
  ECPP.compact_sound 71957668373308699979863 0 66508762411241288490515 9299023272879028158154 3076973713369 prime_3076973713369 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_239912038690130915370589 : Nat.Prime 239912038690130915370589 :=
  ECPP.compact_sound 239912038690130915370589 0 156923327515828449880404 102357973402042353529282 10392241891819 prime_10392241891819 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1001353079956444576072963 : Nat.Prime 1001353079956444576072963 :=
  ECPP.compact_sound 1001353079956444576072963 0 995543130236034631939546 444913135962108792631288 20437397964877 prime_20437397964877 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1174145086074146720897611 : Nat.Prime 1174145086074146720897611 :=
  ECPP.compact_sound 1174145086074146720897611 0 617187533550433534931650 37822262973209302208014 40983187558120903 prime_40983187558120903 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1604031114343796119757323 : Nat.Prime 1604031114343796119757323 :=
  ECPP.compact_sound 1604031114343796119757323 0 271030056140346765049976 465220478897410125191657 9679704748795513 prime_9679704748795513 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1744431863858009474770747 : Nat.Prime 1744431863858009474770747 :=
  ECPP.compact_sound 1744431863858009474770747 0 1546627531762944999341788 743870344026751345425919 164485916302253347 prime_164485916302253347 (by decide +kernel)

private theorem prime_12624459932825972330038421 : Nat.Prime 12624459932825972330038421 := by
  apply pocklington_prime 84 12624459932825972330038421 3 845563420 [(14930234248811251, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_14930234248811251
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_201530689748562486135446521 : Nat.Prime 201530689748562486135446521 :=
  ECPP.compact_sound 201530689748562486135446521 0 56638200514591307350214956 128051160454302559773602143 45003785064757 prime_45003785064757 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_261206680378956322931168741 : Nat.Prime 261206680378956322931168741 :=
  ECPP.compact_sound 261206680378956322931168741 163530204416372705042412439 237481881863917838127145854 258078002646760719000691844 48712171570876637 prime_48712171570876637 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_755317762402588936264640803 : Nat.Prime 755317762402588936264640803 :=
  ECPP.compact_sound 755317762402588936264640803 0 601411018850524765032655929 530032017440859126722306881 950630412103948987 prime_950630412103948987 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1728135363653387976307124677 : Nat.Prime 1728135363653387976307124677 :=
  ECPP.compact_sound 1728135363653387976307124677 0 1458525507786477527874717275 372876969403580864869513885 71957668373308699979863 prime_71957668373308699979863 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24170168396882647266049173773 : Nat.Prime 24170168396882647266049173773 :=
  ECPP.compact_sound 24170168396882647266049173773 24170168396882647265997505898 13418039226418738562951985813 6974763333214006636713638791 755317762402588936264640803 prime_755317762402588936264640803 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_28473240575821815736340752613 : Nat.Prime 28473240575821815736340752613 :=
  ECPP.compact_sound 28473240575821815736340752613 22460293164415543844104802240 20232179051697113264757996872 7370488543369890605288088924 239912038690130915370589 prime_239912038690130915370589 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_525693701752690317276368535661 : Nat.Prime 525693701752690317276368535661 :=
  ECPP.compact_sound 525693701752690317276368535661 0 204360723850389464332084913838 255441647651067855013073934473 303358134273786913 prime_303358134273786913 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_781772803645145152198800641197 : Nat.Prime 781772803645145152198800641197 :=
  ECPP.compact_sound 781772803645145152198800641197 0 209460190367477739161733828628 314707393645248961281497816880 1174145086074146720897611 prime_1174145086074146720897611 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1597764164780052391665325889707 : Nat.Prime 1597764164780052391665325889707 :=
  ECPP.compact_sound 1597764164780052391665325889707 0 336917072495225713185536031204 874606233345073736496446012732 1604031114343796119757323 prime_1604031114343796119757323 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_450301134899603611721856620091409 : Nat.Prime 450301134899603611721856620091409 :=
  ECPP.compact_sound 450301134899603611721856620091409 0 255719642546895864733733333071107 398625593754263880583021051237746 781772803645145152198800641197 prime_781772803645145152198800641197 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_479329249434015760837735948908881 : Nat.Prime 479329249434015760837735948908881 :=
  ECPP.compact_sound 479329249434015760837735948908881 36133006002497679747534545903482 408688229449360315422072970729210 28416286817942755006936998761053 1597764164780052391665325889707 prime_1597764164780052391665325889707 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_510826489818443065958609732605669 : Nat.Prime 510826489818443065958609732605669 :=
  ECPP.compact_sound 510826489818443065958609732605669 0 482490251882077764283232651910317 396425919895560745753555815551815 201530689748562486135446521 prime_201530689748562486135446521 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1801204539598414377769854828798199 : Nat.Prime 1801204539598414377769854828798199 :=
  ECPP.compact_sound 1801204539598414377769854828798199 0 205295384322189835169401255402245 180468712033837572008478552951301 450301134899603611721856620091409 prime_450301134899603611721856620091409 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2630404578335040397645396794374749 : Nat.Prime 2630404578335040397645396794374749 :=
  ECPP.compact_sound 2630404578335040397645396794374749 0 402034155792834337078102595106485 266857509804966082345662833508520 6076703304307781077 prime_6076703304307781077 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_803282822595286161291135224048565973 : Nat.Prime 803282822595286161291135224048565973 :=
  ECPP.compact_sound 803282822595286161291135224048565973 0 709494186553938435169388669004811306 103384608350364419073523530805021487 1001353079956444576072963 prime_1001353079956444576072963 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1042753781609882639050520177460856201 : Nat.Prime 1042753781609882639050520177460856201 :=
  ECPP.compact_sound 1042753781609882639050520177460856201 0 44743550478752822708614496910141714 704310584689412041987230278959268881 1728135363653387976307124677 prime_1728135363653387976307124677 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13317642048855752526719188609972894657 : Nat.Prime 13317642048855752526719188609972894657 :=
  ECPP.compact_sound 13317642048855752526719188609972894657 0 1519260170936617784443218199325267124 7834803486152889164576358516987718613 1744431863858009474770747 prime_1744431863858009474770747 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14438705200122078452489728909145004041 : Nat.Prime 14438705200122078452489728909145004041 :=
  ECPP.compact_sound 14438705200122078452489728909145004041 1 4335711989757966193017219105006791906 7625946917397072596958741651052731754 24170168396882647266049173773 prime_24170168396882647266049173773 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14914090196739263746553042490540759139 : Nat.Prime 14914090196739263746553042490540759139 :=
  ECPP.compact_sound 14914090196739263746553042490540759139 0 13137709402230313510637575539952628578 9528670189242940485246578612770120615 510826489818443065958609732605669 prime_510826489818443065958609732605669 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_126170535364763462868506536403942051533 : Nat.Prime 126170535364763462868506536403942051533 :=
  ECPP.compact_sound 126170535364763462868506536403942051533 0 48403500512939501121583993864940153196 118199809759029675133554877235976201955 680391544146501660943 prime_680391544146501660943 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_678832711828033598070872943121608459883 : Nat.Prime 678832711828033598070872943121608459883 :=
  ECPP.compact_sound 678832711828033598070872943121608459883 0 524576955330742411322463292158306617154 556556647482440794052578030147665241848 1042753781609882639050520177460856201 prime_1042753781609882639050520177460856201 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8242470645084436929694447097383972059877 : Nat.Prime 8242470645084436929694447097383972059877 :=
  ECPP.compact_sound 8242470645084436929694447097383972059877 5307403186432573714826927559454112022237 6618524905652937446502132273960690382684 1105819173951474898507529566558379410895 261206680378956322931168741 prime_261206680378956322931168741 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_43550993141314775132251113448392808999367 : Nat.Prime 43550993141314775132251113448392808999367 :=
  ECPP.compact_sound 43550993141314775132251113448392808999367 43550993141314775132251113448392757331492 23507680056162769305469421874870222758086 1876632266784977980988375967636241952410 1801204539598414377769854828798199 prime_1801204539598414377769854828798199 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_286648956293312333537203182607341999451013 : Nat.Prime 286648956293312333537203182607341999451013 :=
  ECPP.compact_sound 286648956293312333537203182607341999451013 286648956293312333537203182607341999451012 158547376592092923647243839240195828785910 196281894383451545842489558404179178240989 525693701752690317276368535661 prime_525693701752690317276368535661 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_514153703841570492412767712244467819362217 : Nat.Prime 514153703841570492412767712244467819362217 :=
  ECPP.compact_sound 514153703841570492412767712244467819362217 0 442987326122384187294159967884571932879327 378447543510411503244845282638605349568820 2630404578335040397645396794374749 prime_2630404578335040397645396794374749 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5753986350421245753793999839149689550896129 : Nat.Prime 5753986350421245753793999839149689550896129 :=
  ECPP.compact_sound 5753986350421245753793999839149689550896129 0 1642930575465141814411348785066738103597782 4361519334466538052230144229268424757328666 803282822595286161291135224048565973 prime_803282822595286161291135224048565973 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_10154658536235554593542854283445320583190803 : Nat.Prime 10154658536235554593542854283445320583190803 :=
  ECPP.compact_sound 10154658536235554593542854283445320583190803 0 1588519029728057889141072131868448616026640 5450607045038641479913649321020751542858025 678832711828033598070872943121608459883 prime_678832711828033598070872943121608459883 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_512013028075352702957084969599912634953877467 : Nat.Prime 512013028075352702957084969599912634953877467 :=
  ECPP.compact_sound 512013028075352702957084969599912634953877467 0 91689827944158559484446520999413183973592430 62573390179611943661193451282807428628342009 126170535364763462868506536403942051533 prime_126170535364763462868506536403942051533 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_551411572651197347351047629119823145955983741 : Nat.Prime 551411572651197347351047629119823145955983741 :=
  ECPP.compact_sound 551411572651197347351047629119823145955983741 0 254635653550435144667829669304101463669560504 125656146446571363371773364075417442110906764 14914090196739263746553042490540759139 prime_14914090196739263746553042490540759139 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3715836239361974408888145829430647320662958073 : Nat.Prime 3715836239361974408888145829430647320662958073 :=
  ECPP.compact_sound 3715836239361974408888145829430647320662958073 0 127966929171950327581775613608292037666190492 1722868710630319658649219644907078317196507 13317642048855752526719188609972894657 prime_13317642048855752526719188609972894657 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4700615069126493705509435021225100738512460091 : Nat.Prime 4700615069126493705509435021225100738512460091 :=
  ECPP.compact_sound 4700615069126493705509435021225100738512460091 0 2329672009530400611832169561637891834126547046 1410414059462286599724781758483753752243300575 8242470645084436929694447097383972059877 prime_8242470645084436929694447097383972059877 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_98712916451656367815698526018297636758605092849 : Nat.Prime 98712916451656367815698526018297636758605092849 :=
  ECPP.compact_sound 98712916451656367815698526018297636758605092849 0 39279666561426917968501916392380871503425154924 42650834475437042276706366192430019267920638365 4700615069126493705509435021225100738512460091 prime_4700615069126493705509435021225100738512460091 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9495843085074401617566562609326230101956634470929 : Nat.Prime 9495843085074401617566562609326230101956634470929 :=
  ECPP.compact_sound 9495843085074401617566562609326230101956634470929 9495843085074401617566562609326230101956483942929 1207611363569673225782411134512873634392109569060 1708723991277851148083750244892619008821971448205 14438705200122078452489728909145004041 prime_14438705200122078452489728909145004041 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_150015740655521630835632224286471536104728518224989 : Nat.Prime 150015740655521630835632224286471536104728518224989 :=
  ECPP.compact_sound 150015740655521630835632224286471536104728518224989 1 13933365035977758525559144908103364340726042867873 86431776051618658507174861268463119534984039105264 3715836239361974408888145829430647320662958073 prime_3715836239361974408888145829430647320662958073 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5100535182287735448411495703486691095382245930357057 : Nat.Prime 5100535182287735448411495703486691095382245930357057 :=
  ECPP.compact_sound 5100535182287735448411495703486691095382245930357057 503512026176319979847771338943963790734368428238846 897441405403032525834534942152741486775083883724592 1610721413303375380572938764541190825673387038476276 150015740655521630835632224286471536104728518224989 prime_150015740655521630835632224286471536104728518224989 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5650360005396458978981807717985127507911029841640777 : Nat.Prime 5650360005396458978981807717985127507911029841640777 :=
  ECPP.compact_sound 5650360005396458978981807717985127507911029841640777 0 4886265644684410702570033791250304663407187781678858 584168287140270342813950617448691172782258869350961 514153703841570492412767712244467819362217 prime_514153703841570492412767712244467819362217 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_35676622863126849109672863041689021356331519151816483 : Nat.Prime 35676622863126849109672863041689021356331519151816483 :=
  ECPP.compact_sound 35676622863126849109672863041689021356331519151816483 35676622863126849109672863041689021356331519100148608 24317691514938281535044046733997447688110909928642843 13476410397713908923286223492584260052646608105643575 43550993141314775132251113448392808999367 prime_43550993141314775132251113448392808999367 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_57202582420968103634786044513174307021194156529685457 : Nat.Prime 57202582420968103634786044513174307021194156529685457 :=
  ECPP.compact_sound 57202582420968103634786044513174307021194156529685457 0 35188139028374826003205379226058249497435159593994481 16665121008025336091695760099175713264208628872424936 512013028075352702957084969599912634953877467 prime_512013028075352702957084969599912634953877467 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_631054205841809126573071989487635607426437078416813953 : Nat.Prime 631054205841809126573071989487635607426437078416813953 :=
  ECPP.compact_sound 631054205841809126573071989487635607426437078416813953 0 150910922146279594538339275032811562513716875664556192 273021871146326081146437532932150822737560903414941531 5753986350421245753793999839149689550896129 prime_5753986350421245753793999839149689550896129 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3496309040586431212747940574869367917317852409128925779 : Nat.Prime 3496309040586431212747940574869367917317852409128925779 :=
  ECPP.compact_sound 3496309040586431212747940574869367917317852409128925779 3496309040586431212747940574869367917317852408978397779 309099792309591071885890920426668619236438901783708313 1825042517757215151269767363620316102298984230305489439 35676622863126849109672863041689021356331519151816483 prime_35676622863126849109672863041689021356331519151816483 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_10735023445203893545606042318044856009840150698915846661 : Nat.Prime 10735023445203893545606042318044856009840150698915846661 :=
  ECPP.compact_sound 10735023445203893545606042318044856009840150698915846661 0 1147394815939491408154265519871414457839439268265803411 3707679018973214311230214683828691117742904681115756 98712916451656367815698526018297636758605092849 prime_98712916451656367815698526018297636758605092849 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_32502138266992316070886906820459062730015667596350025624411 : Nat.Prime 32502138266992316070886906820459062730015667596350025624411 :=
  ECPP.compact_sound 32502138266992316070886906820459062730015667596350025624411 32502138266992316070886906820459062730015667596349875096411 10530812548654275763053458238603553863934418377696005130514 31882354493457529725428567051289936806683678425590050962488 10154658536235554593542854283445320583190803 prime_10154658536235554593542854283445320583190803 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_481578110941334448812688586841458173441168572529181812494113 : Nat.Prime 481578110941334448812688586841458173441168572529181812494113 :=
  ECPP.compact_sound 481578110941334448812688586841458173441168572529181812494113 0 20703319458063557190739943190730293117905483194996732136612 108897744592703397373372389679720419375190397939939595632603 3496309040586431212747940574869367917317852409128925779 prime_3496309040586431212747940574869367917317852409128925779 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1813904102434313678849017845800266525877810960890828273836079 : Nat.Prime 1813904102434313678849017845800266525877810960890828273836079 :=
  ECPP.compact_sound 1813904102434313678849017845800266525877810960890828273836079 0 967517853684122805409472547779226891056326477369330280264925 274725642293733466175432409921332131932418676250813360059692 631054205841809126573071989487635607426437078416813953 prime_631054205841809126573071989487635607426437078416813953 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_34007276806615955489148014944523404601819058874731633972550603 : Nat.Prime 34007276806615955489148014944523404601819058874731633972550603 :=
  ECPP.compact_sound 34007276806615955489148014944523404601819058874731633972550603 0 7287737092582759816764396923741604578219783657245346738501633 2472137363509177859536163140569471146359709138068085383807370 10735023445203893545606042318044856009840150698915846661 prime_10735023445203893545606042318044856009840150698915846661 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_49249452919512688904280717342727373555186653384486852551398383 : Nat.Prime 49249452919512688904280717342727373555186653384486852551398383 :=
  ECPP.compact_sound 49249452919512688904280717342727373555186653384486852551398383 0 3795424941844896286889707002608299000311909406149761337930289 18095114592573827139518067136192586432106198337169994577118979 5100535182287735448411495703486691095382245930357057 prime_5100535182287735448411495703486691095382245930357057 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_92462997300736214172036208673556615241849084764852572982399169 : Nat.Prime 92462997300736214172036208673556615241849084764852572982399169 :=
  ECPP.compact_sound 92462997300736214172036208673556615241849084764852572982399169 0 52147403611105207729196100864921407464264214781194916384085208 71891164076897833149376746686874165410627146843674741927698285 481578110941334448812688586841458173441168572529181812494113 prime_481578110941334448812688586841458173441168572529181812494113 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_144369313070047736569001837732936390339888716784191974617519837 : Nat.Prime 144369313070047736569001837732936390339888716784191974617519837 :=
  ECPP.compact_sound 144369313070047736569001837732936390339888716784191974617519837 117745398570650079026230251469563882739861134385385246238461401 72284371317350261988582378107499614087181488413828996964509222 120460304917386061364499150439628255039558310725554972716511033 57202582420968103634786044513174307021194156529685457 prime_57202582420968103634786044513174307021194156529685457 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2349093676246886519023768911030907198506846108195997459710153739 : Nat.Prime 2349093676246886519023768911030907198506846108195997459710153739 :=
  ECPP.compact_sound 2349093676246886519023768911030907198506846108195997459710153739 0 207711580656431871505478063244965944030747836564507502069766219 1990584447866529555332738566803313006662150739123728260890523761 5650360005396458978981807717985127507911029841640777 prime_5650360005396458978981807717985127507911029841640777 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_553538976500129552171232135249402110737412346263565756860875167227 : Nat.Prime 553538976500129552171232135249402110737412346263565756860875167227 :=
  ECPP.compact_sound 553538976500129552171232135249402110737412346263565756860875167227 553538976500129552171232135249402110737412346263565756860823499352 143114941464279006212043335244127779099755964463635561069410024870 381960291613411193003427064300183684934633831832586619973053458280 32502138266992316070886906820459062730015667596350025624411 prime_32502138266992316070886906820459062730015667596350025624411 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_18730896166118224130134466792873138273231850589304253379092152148097 : Nat.Prime 18730896166118224130134466792873138273231850589304253379092152148097 :=
  ECPP.compact_sound 18730896166118224130134466792873138273231850589304253379092152148097 0 6934710831943292701684114275331266116244642361910888077084621560023 3160369041011012121184503733863864462926800623447422622579044333016 1813904102434313678849017845800266525877810960890828273836079 prime_1813904102434313678849017845800266525877810960890828273836079 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_917813912139792982376588872850783719060113365010988327276837888468897 : Nat.Prime 917813912139792982376588872850783719060113365010988327276837888468897 :=
  ECPP.compact_sound 917813912139792982376588872850783719060113365010988327276837888468897 0 771152157997044475521018086946107134141998328450517072983110353622776 367977035915239798186962466573170928393842069903207796011738898290823 18730896166118224130134466792873138273231850589304253379092152148097 prime_18730896166118224130134466792873138273231850589304253379092152148097 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1561776833475943046411365512014787609095817855096953424489452444858341 : Nat.Prime 1561776833475943046411365512014787609095817855096953424489452444858341 :=
  ECPP.compact_sound 1561776833475943046411365512014787609095817855096953424489452444858341 0 70457272380640400507578861598386827157257921108897587582189707553925 296223439241558790714176817513886151278897859319103662006096570005805 49249452919512688904280717342727373555186653384486852551398383 prime_49249452919512688904280717342727373555186653384486852551398383 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_700826874495669436273223748581684396741239578680011045403122018088552021 : Nat.Prime 700826874495669436273223748581684396741239578680011045403122018088552021 :=
  ECPP.compact_sound 700826874495669436273223748581684396741239578680011045403122018088552021 1 439945053238514962067166072754553243393293206177910592164278285253679308 448503959824010856483713674070236503963813960035397048892486850823171962 92462997300736214172036208673556615241849084764852572982399169 prime_92462997300736214172036208673556615241849084764852572982399169 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_595762832442949132450571160517557547814993637427107177022308094305492579607 : Nat.Prime 595762832442949132450571160517557547814993637427107177022308094305492579607 :=
  ECPP.compact_sound 595762832442949132450571160517557547814993637427107177022308094305492579607 0 473054290789716940800553422408592947709076314544342381813170997896215484137 151484350238866907679004865621823303381790349863451627157630182749702038304 2349093676246886519023768911030907198506846108195997459710153739 prime_2349093676246886519023768911030907198506846108195997459710153739 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1368322792125785539181423260154567397987084060506841934987981936249071271159 : Nat.Prime 1368322792125785539181423260154567397987084060506841934987981936249071271159 :=
  ECPP.compact_sound 1368322792125785539181423260154567397987084060506841934987981936249071271159 0 409354160855730632700310638838974678337624249344014904856446577490574271362 917269329496185751574162073462530607827514165011001579117602801506436695408 34007276806615955489148014944523404601819058874731633972550603 prime_34007276806615955489148014944523404601819058874731633972550603 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2344786335162727257881117817580390032218384002419479538295519433421294511961 : Nat.Prime 2344786335162727257881117817580390032218384002419479538295519433421294511961 :=
  ECPP.compact_sound 2344786335162727257881117817580390032218384002419479538295519433421294511961 1889544618150842644957458241547638113387225999493565590670182534856398411048 1095039623727011124395280414398461620299334012797577343179203679153331365283 764347636030352842260540965369809187620081704887069894788826862217491507793 553538976500129552171232135249402110737412346263565756860875167227 prime_553538976500129552171232135249402110737412346263565756860875167227 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5563163729746623985136850116241410741238929233412522275787918157122773696303 : Nat.Prime 5563163729746623985136850116241410741238929233412522275787918157122773696303 :=
  ECPP.compact_sound 5563163729746623985136850116241410741238929233412522275787918157122773696303 4102917504912676225006915466899409840461960809327076003289068840796146761437 2628595558103126584487208745630634528480112448565202530414130179177740065884 1032404901907810715490181834278449904628791397348729472781148279955977865174 700826874495669436273223748581684396741239578680011045403122018088552021 prime_700826874495669436273223748581684396741239578680011045403122018088552021 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_138841381745035043616036105151629456316370050488659831541311654520328242771269 : Nat.Prime 138841381745035043616036105151629456316370050488659831541311654520328242771269 :=
  ECPP.compact_sound 138841381745035043616036105151629456316370050488659831541311654520328242771269 138841381745035043616036105151629456316370050488659831541311654517975382930757 55995479891419990588807526157913006140256921477341621482824979880489575146709 79351915707968358401585548262085111219427534871819271562243346150473476694118 917813912139792982376588872850783719060113365010988327276837888468897 prime_917813912139792982376588872850783719060113365010988327276837888468897 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2744698982784380266062685858421851810774298558616961538229404102140914062792233 : Nat.Prime 2744698982784380266062685858421851810774298558616961538229404102140914062792233 :=
  ECPP.compact_sound 2744698982784380266062685858421851810774298558616961538229404102140914062792233 2491200056523098758248571123299457506386812803281856209593614251009611069229042 44423849081218698259207496415366321535191857181287913407693386805012326686983 1595564312062535406191674134855212207084090023722505820031157923165550405528961 1561776833475943046411365512014787609095817855096953424489452444858341 prime_1561776833475943046411365512014787609095817855096953424489452444858341 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_10413103630877628271202707886372209223721430945210811197887750589203262725639041 : Nat.Prime 10413103630877628271202707886372209223721430945210811197887750589203262725639041 :=
  ECPP.compact_sound 10413103630877628271202707886372209223721430945210811197887750589203262725639041 10413103630877628271202707886372209223721430945210811197887750589203259334544257 5893798602771002588107390211331218496687051727021133605601259917575594744923227 9237524110556552705291604294617179902619184818970384167728728337245537741417407 138841381745035043616036105151629456316370050488659831541311654520328242771269 prime_138841381745035043616036105151629456316370050488659831541311654520328242771269 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_296477798988238978069232034604599408324811474849278810046701644598814905688080979 : Nat.Prime 296477798988238978069232034604599408324811474849278810046701644598814905688080979 :=
  ECPP.compact_sound 296477798988238978069232034604599408324811474849278810046701644598814905688080979 0 111722914356587315087180131816991913597021311368818088515419232676804539809800422 225206400330187630269920026376806734743010716319321613044087200592029703153317818 595762832442949132450571160517557547814993637427107177022308094305492579607 prime_595762832442949132450571160517557547814993637427107177022308094305492579607 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_801117829738432840355646964139228112381323834839230616439197368171203136502647007 : Nat.Prime 801117829738432840355646964139228112381323834839230616439197368171203136502647007 :=
  ECPP.compact_sound 801117829738432840355646964139228112381323834839230616439197368171203136502647007 0 373314137607411181396043370135522554560493625696094138703504709974075882250912610 402909763630732533216740358829188109140085065711641521246546217785595249103605798 5563163729746623985136850116241410741238929233412522275787918157122773696303 prime_5563163729746623985136850116241410741238929233412522275787918157122773696303 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_69420316366693482902279297100032516909024863327362432498593906680411015240664307881 : Nat.Prime 69420316366693482902279297100032516909024863327362432498593906680411015240664307881 :=
  ECPP.compact_sound 69420316366693482902279297100032516909024863327362432498593906680411015240664307881 22527687765016780138065652619927356665541757225684570072338783448152681198374574230 47488448888520526120654615916429265413134419747092751325496025365188782026488072824 50370843115463856853518172195664832865682494138190224386083918595743433182142511592 2344786335162727257881117817580390032218384002419479538295519433421294511961 prime_2344786335162727257881117817580390032218384002419479538295519433421294511961 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1216626756293105855642824693531327070258488618385790533348790977324597711085685991069 : Nat.Prime 1216626756293105855642824693531327070258488618385790533348790977324597711085685991069 :=
  ECPP.compact_sound 1216626756293105855642824693531327070258488618385790533348790977324597711085685991069 743169481754835223574508247534337672378102229168576998119643788073447705185765454841 581082863775666012015394077640425722666013111524411352438280288753277261283185740839 304180411070872807022783180389301818079859380920558343761370926423105839852435223231 1368322792125785539181423260154567397987084060506841934987981936249071271159 prime_1368322792125785539181423260154567397987084060506841934987981936249071271159 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2347014057770785840552331179023392858207590868063687436795671181774983087658271797049 : Nat.Prime 2347014057770785840552331179023392858207590868063687436795671181774983087658271797049 :=
  ECPP.compact_sound 2347014057770785840552331179023392858207590868063687436795671181774983087658271797049 1234178707716195518139768899800122025771344915971351550630394619844941014748434718642 1388876847144979928192689837346909853066504916833514212007778373523048494178512321725 1060901673176600175312202149441141462993650924545522657048257849293419006093247641480 2744698982784380266062685858421851810774298558616961538229404102140914062792233 prime_2744698982784380266062685858421851810774298558616961538229404102140914062792233 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_32797152848226701513493133569749455659869902378016320184123508565861771777032566587381 : Nat.Prime 32797152848226701513493133569749455659869902378016320184123508565861771777032566587381 :=
  ECPP.compact_sound 32797152848226701513493133569749455659869902378016320184123508565861771777032566587381 1 32461364923045510676429231993699383974933741855602434585699780122050379290719769140011 23211792456404840875715686889466317043179844763965086155826846604703836561136570120625 10413103630877628271202707886372209223721430945210811197887750589203262725639041 prime_10413103630877628271202707886372209223721430945210811197887750589203262725639041 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_231228241433063347577531094553433688532846291223637287694861846165339989719764410178311 : Nat.Prime 231228241433063347577531094553433688532846291223637287694861846165339989719764410178311 :=
  ECPP.compact_sound 231228241433063347577531094553433688532846291223637287694861846165339989719764410178311 231228241433063347577531094553433688532846291223637287694861846165339989719764358510436 174569043991113518157271721312914184847714305907433884555323336124558254445371727110853 188139330783183836752204088597124049228860660429313267628553552570183763916371685029134 801117829738432840355646964139228112381323834839230616439197368171203136502647007 prime_801117829738432840355646964139228112381323834839230616439197368171203136502647007 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4988169700801734008135581243478440988059803476037918137514258052657830540112216371875501 : Nat.Prime 4988169700801734008135581243478440988059803476037918137514258052657830540112216371875501 :=
  ECPP.compact_sound 4988169700801734008135581243478440988059803476037918137514258052657830540112216371875501 1 4476385008276030032840382867461370695671580223386642537236962429055433218652712425411962 3734220728809065067347566013423977218744814001509710997198373614971355148651847269108075 1216626756293105855642824693531327070258488618385790533348790977324597711085685991069 prime_1216626756293105855642824693531327070258488618385790533348790977324597711085685991069 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_362146619881883763840173758049816106375576012826077155923103808320321472379845275573798969 : Nat.Prime 362146619881883763840173758049816106375576012826077155923103808320321472379845275573798969 :=
  ECPP.compact_sound 362146619881883763840173758049816106375576012826077155923103808320321472379845275573798969 76086051349538449753027804079505882578870543849349224443427518921328596950811166375759259 294767055430603243015250463817376440202709506473211944536167136881536594778527674204715508 266579287649439097540505722151026466679469476542406366674824780075422153941784685004414172 296477798988238978069232034604599408324811474849278810046701644598814905688080979 prime_296477798988238978069232034604599408324811474849278810046701644598814905688080979 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2939503053610802028107705944395864481558241202680645331777097890385332625924398031791281953 : Nat.Prime 2939503053610802028107705944395864481558241202680645331777097890385332625924398031791281953 :=
  ECPP.compact_sound 2939503053610802028107705944395864481558241202680645331777097890385332625924398031791281953 813418658420902561551003242758246316863348333317926523690773720309425586782549902687133318 660078747421250217835732611045374760117220023137573020935063747971713499290715933475297781 146940956683341906396412370811431658638497608679504705507999995466681353846915011399170186 69420316366693482902279297100032516909024863327362432498593906680411015240664307881 prime_69420316366693482902279297100032516909024863327362432498593906680411015240664307881 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_355006516749435919232817347137241160644230723101828962666900240930768357995292624702682407851 : Nat.Prime 355006516749435919232817347137241160644230723101828962666900240930768357995292624702682407851 :=
  ECPP.compact_sound 355006516749435919232817347137241160644230723101828962666900240930768357995292624702682407851 355006516749435919232817347137241160644230723101828962666900240930768357995292624699291313067 311514607552251887661667217892566472580060753948871545624161948709890948696780319835097269182 145847867155135134809459692787405485848358545909459806225112938301143664251335680744864564257 32797152848226701513493133569749455659869902378016320184123508565861771777032566587381 prime_32797152848226701513493133569749455659869902378016320184123508565861771777032566587381 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_77090150974256596808657787876064354564168865849736268418512514473288135935630591166897318296241 : Nat.Prime 77090150974256596808657787876064354564168865849736268418512514473288135935630591166897318296241 :=
  ECPP.compact_sound 77090150974256596808657787876064354564168865849736268418512514473288135935630591166897318296241 33120162100994741116596807314883977575996224769418750836972181938916995074992804265792067574327 38354118499246995379905799912339275996745072280935832736437733682559426504946404411430106468408 70566122550063028085500434328276229477323717178706333239133868206434484035207046454324412483864 362146619881883763840173758049816106375576012826077155923103808320321472379845275573798969 prime_362146619881883763840173758049816106375576012826077155923103808320321472379845275573798969 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_121221967918366625177581984875259565164075180056833001579998871041288446513504033318669120142993 : Nat.Prime 121221967918366625177581984875259565164075180056833001579998871041288446513504033318669120142993 :=
  ECPP.compact_sound 121221967918366625177581984875259565164075180056833001579998871041288446513504033318669120142993 121221967918366625177581984875259565164075180056833001579998871041288446513504033318669068475118 107437879495087335158663647559189667829446963590519096905110503512426421605875399801254203338818 19579943775707249323822286072081172291950000455014201531844579940879814300032902242517432946307 231228241433063347577531094553433688532846291223637287694861846165339989719764410178311 prime_231228241433063347577531094553433688532846291223637287694861846165339989719764410178311 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1159576116539300296634739927660526653899569230010171003380986446142139061210697447196227262520841 : Nat.Prime 1159576116539300296634739927660526653899569230010171003380986446142139061210697447196227262520841 :=
  ECPP.compact_sound 1159576116539300296634739927660526653899569230010171003380986446142139061210697447196227262520841 666881509085331129640606193090146515218234384338004975045600654557197815538141722119911800864968 466167959636850321577469269858520223108045338899647409029786237696350265486725704889685681086308 1101076036677751946578857194154909713868852388892158350745833455050679829055171606074568620705056 4988169700801734008135581243478440988059803476037918137514258052657830540112216371875501 prime_4988169700801734008135581243478440988059803476037918137514258052657830540112216371875501 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_470622554078774963357126671031467901154719275386601657186211901602239994024565392543511173496355177 : Nat.Prime 470622554078774963357126671031467901154719275386601657186211901602239994024565392543511173496355177 :=
  ECPP.compact_sound 470622554078774963357126671031467901154719275386601657186211901602239994024565392543511173496355177 0 165720609331575561547868557968414480217769552878925622611601255805995725391850706613916339387409890 95540527707466517702213240994593334130155887270633070790027416074647224289389769798423343924804728 355006516749435919232817347137241160644230723101828962666900240930768357995292624702682407851 prime_355006516749435919232817347137241160644230723101828962666900240930768357995292624702682407851 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_44484100718185026622467889916004175157708002349931937776710841659777925350809795479240855122869284689 : Nat.Prime 44484100718185026622467889916004175157708002349931937776710841659777925350809795479240855122869284689 :=
  ECPP.compact_sound 44484100718185026622467889916004175157708002349931937776710841659777925350809795479240855122869284689 1 16184431349084058017239949293734253725859048039398022104196470249347645181181788468922756308946581650 21460383457003501789107352569470456858217258917094603874698130125411923275229419278198655157108509312 77090150974256596808657787876064354564168865849736268418512514473288135935630591166897318296241 prime_77090150974256596808657787876064354564168865849736268418512514473288135935630591166897318296241 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_58744126063880953027515924735282280286552177192314881513552018666550628726633865161909743847973319829 : Nat.Prime 58744126063880953027515924735282280286552177192314881513552018666550628726633865161909743847973319829 :=
  ECPP.compact_sound 58744126063880953027515924735282280286552177192314881513552018666550628726633865161909743847973319829 1 29875765244078631545936245345171082759598807329386495994695399231399424069670119809332024293023335393 16483431058153010173096144948043935705398122344206768287791520105378037528630979042059782621051829728 1159576116539300296634739927660526653899569230010171003380986446142139061210697447196227262520841 prime_1159576116539300296634739927660526653899569230010171003380986446142139061210697447196227262520841 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8082903304630971457336691933451765590496507713065026478582154191224395518200931118286899119899963031619773 : Nat.Prime 8082903304630971457336691933451765590496507713065026478582154191224395518200931118286899119899963031619773 :=
  ECPP.compact_sound 8082903304630971457336691933451765590496507713065026478582154191224395518200931118286899119899963031619773 0 1609996472619061114341744435581031317411432166332704315957400451152999237151060514945299278123483092393567 181391576964170686202248375507857363665594769433292383058248016087587881887212636914835928787851765504912 470622554078774963357126671031467901154719275386601657186211901602239994024565392543511173496355177 prime_470622554078774963357126671031467901154719275386601657186211901602239994024565392543511173496355177 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_346123848168485655285269546445601590250801363836453819222405388989709482968094550452538960474331774583370873 : Nat.Prime 346123848168485655285269546445601590250801363836453819222405388989709482968094550452538960474331774583370873 :=
  ECPP.compact_sound 346123848168485655285269546445601590250801363836453819222405388989709482968094550452538960474331774583370873 346123848168485655285269546445601590250801363836453819222405388989709482968094550452538960474331774432842873 17356597978213837533538631756009016171343394896598809809851319459168959813266825030027002274412033932911851 22648491070799296742162715995558127912582521273270784751629047644017354360116701905950115964770255505700605 44484100718185026622467889916004175157708002349931937776710841659777925350809795479240855122869284689 prime_44484100718185026622467889916004175157708002349931937776710841659777925350809795479240855122869284689 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5537981570695770484564312743129625444012821821383261102854158240976375701549530078973765529567766661418672857 : Nat.Prime 5537981570695770484564312743129625444012821821383261102854158240976375701549530078973765529567766661418672857 :=
  ECPP.compact_sound 5537981570695770484564312743129625444012821821383261102854158240976375701549530078973765529567766661418672857 3803741775636292333161005025569140082456642046539151005772062367605324634745680912761945420654181172087751566 427173712981514581727035247414043641798513767588858063084824935694311155707950238306806459268942767899959413 2693244403804421600953770879886853412734016667846214804215832243915266040088414673999011260126295359317155626 346123848168485655285269546445601590250801363836453819222405388989709482968094550452538960474331774583370873 prime_346123848168485655285269546445601590250801363836453819222405388989709482968094550452538960474331774583370873 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8862603807469127865667029606567278911569485875308732675203558350762385427262041683239853165387359410619059581 : Nat.Prime 8862603807469127865667029606567278911569485875308732675203558350762385427262041683239853165387359410619059581 :=
  ECPP.compact_sound 8862603807469127865667029606567278911569485875308732675203558350762385427262041683239853165387359410619059581 8862603807469127865667029606567278911569485875308732675203558350762385427262041683239788163675377353523891581 1224201830000549439368033742150544905909700434692862114988197987338634541205454834039661430173162797165381280 1389503098813562862550459825809767609406347326967467584660546901176028811545485871188606387729042312438989568 121221967918366625177581984875259565164075180056833001579998871041288446513504033318669120142993 prime_121221967918366625177581984875259565164075180056833001579998871041288446513504033318669120142993 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_301328529453950347432679006623287482993362519760496910936966111376486856391709055219422838554984715427014378301 : Nat.Prime 301328529453950347432679006623287482993362519760496910936966111376486856391709055219422838554984715427014378301 :=
  ECPP.compact_sound 301328529453950347432679006623287482993362519760496910936966111376486856391709055219422838554984715427014378301 209220883533133800980637092805811947558972033034748553735502753363642427523403925753638138187274988704471546159 159057439408549444748263214911552047542625989422113495728779549046565022795016966066093026222772206323797209841 224038000996991876559340623539709782068614369076645431611637863983115029356059951379569800764408338092741061716 8862603807469127865667029606567278911569485875308732675203558350762385427262041683239853165387359410619059581 prime_8862603807469127865667029606567278911569485875308732675203558350762385427262041683239853165387359410619059581 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_111219068227834804010889754972374136557989122858170446819859953551147060210122093552805110037439827941553909923301 : Nat.Prime 111219068227834804010889754972374136557989122858170446819859953551147060210122093552805110037439827941553909923301 :=
  ECPP.compact_sound 111219068227834804010889754972374136557989122858170446819859953551147060210122093552805110037439827941553909923301 0 102925641064703281175907854887528285122735147227996325743693237802332036005976994985716155269834609627012062086257 82164832825620993159491868778935417631684647639864915657133033128469876931409692335835933307581333844472740944906 8082903304630971457336691933451765590496507713065026478582154191224395518200931118286899119899963031619773 prime_8082903304630971457336691933451765590496507713065026478582154191224395518200931118286899119899963031619773 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_21020403895060777958058163689778711809459944220194214448961790908402849106170867675479492831888312668533067255993013 : Nat.Prime 21020403895060777958058163689778711809459944220194214448961790908402849106170867675479492831888312668533067255993013 :=
  ECPP.compact_sound 21020403895060777958058163689778711809459944220194214448961790908402849106170867675479492831888312668533067255993013 0 7561907879181334804205863816805756393888771930191960656596568862309032392023272784030991270146905434967189601003918 6436711519879202621850483970714621118559811680613325340001412211529352642705651928834032334957570731625695553809281 111219068227834804010889754972374136557989122858170446819859953551147060210122093552805110037439827941553909923301 prime_111219068227834804010889754972374136557989122858170446819859953551147060210122093552805110037439827941553909923301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1913852296731760611627316221766022277021865834118944630683710398231677406868006271751306666272008527419260119867794829 : Nat.Prime 1913852296731760611627316221766022277021865834118944630683710398231677406868006271751306666272008527419260119867794829 :=
  ECPP.compact_sound 1913852296731760611627316221766022277021865834118944630683710398231677406868006271751306666272008527419260119867794829 1581178610098378679090893099039566706625697245383174118906410263080317354131961322478337867711763073074161594569926018 443597366553246967295091565546440302852819282906941692722694137715188703423132261201051780095339683124869810554550694 1107503415834746394214171378847431885701158287020671525636804352330371053955340856300558074684154723438766645999105575 301328529453950347432679006623287482993362519760496910936966111376486856391709055219422838554984715427014378301 prime_301328529453950347432679006623287482993362519760496910936966111376486856391709055219422838554984715427014378301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_151122309627204100877143999102769376538105942676014607329746432620459248395034207812550337368957308412273287048351030649 : Nat.Prime 151122309627204100877143999102769376538105942676014607329746432620459248395034207812550337368957308412273287048351030649 :=
  ECPP.compact_sound 151122309627204100877143999102769376538105942676014607329746432620459248395034207812550337368957308412273287048351030649 53193525079449206625871244690761836947419831229078599410301377171599902878281544013556225521873131334160365952498998221 97277490859751785979834435014416522566703367026332565978137958242532013695980376978822863172227390497082962118696972828 1100494722621642158064685331244161609882844473601746807028479436854814162022422032568393196397554088881424896408682680 5537981570695770484564312743129625444012821821383261102854158240976375701549530078973765529567766661418672857 prime_5537981570695770484564312743129625444012821821383261102854158240976375701549530078973765529567766661418672857 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_362475844766428055108754974666544106442327278133029033957898326542918382193305161589116176020317073935439596517813256893 : Nat.Prime 362475844766428055108754974666544106442327278133029033957898326542918382193305161589116176020317073935439596517813256893 :=
  ECPP.compact_sound 362475844766428055108754974666544106442327278133029033957898326542918382193305161589116176020317073935439596517813256893 362475844766428055108754974666544106442327278133029033957898326542918382193305161589116176020317008933727614460718088893 47992487169495869251240392790695428237878766832875164774907725573510275260924753973070541897914233122308967597424066210 333642749836440925085759615257980599047049405584361503976391215282867469227689902658684662518616625461338844281417028392 21020403895060777958058163689778711809459944220194214448961790908402849106170867675479492831888312668533067255993013 prime_21020403895060777958058163689778711809459944220194214448961790908402849106170867675479492831888312668533067255993013 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1542686156647186393757657863064893938498786931601521610485088212019210587762009037188728959336487313436031775643185468647485417 : Nat.Prime 1542686156647186393757657863064893938498786931601521610485088212019210587762009037188728959336487313436031775643185468647485417 :=
  ECPP.compact_sound 1542686156647186393757657863064893938498786931601521610485088212019210587762009037188728959336487313436031775643185468647485417 1542686156647186393757657863064893938498786931601521610485088212019210587762009037188728959336487313436031775643185468496957417 1489710698174540212688395603527312113891788715690200184184395781848397850925142918298394493360962598132955986104114963011916621 272713937310558128875307881475065287965554685069598655736655089565045626303749179663322446256884264727054832765216426849939426 151122309627204100877143999102769376538105942676014607329746432620459248395034207812550337368957308412273287048351030649 prime_151122309627204100877143999102769376538105942676014607329746432620459248395034207812550337368957308412273287048351030649 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_42422326621640978641941833576421518414778141832110242766729440742375118673211896712296245834470765397027697249494844905025082189529 : Nat.Prime 42422326621640978641941833576421518414778141832110242766729440742375118673211896712296245834470765397027697249494844905025082189529 :=
  ECPP.compact_sound 42422326621640978641941833576421518414778141832110242766729440742375118673211896712296245834470765397027697249494844905025082189529 9336556776594866212230080807784529573895178781133160150939463506090428344809067209307260299737646142245553750634828279187762716113 42381875913563299283884605921020852063506412452808465765765841346309202310042870775072376205337156087947509835179834720727516462134 28524888795462211077153244761364358512686525274541474731052696724870439429221750637411822470938975339983996161317591306415262525083 1542686156647186393757657863064893938498786931601521610485088212019210587762009037188728959336487313436031775643185468647485417 prime_1542686156647186393757657863064893938498786931601521610485088212019210587762009037188728959336487313436031775643185468647485417 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_49634122147319945011071945284413176545290425943568984037073445668583157383876198223578859110955332339562853606285492790743009812084229 : Nat.Prime 49634122147319945011071945284413176545290425943568984037073445668583157383876198223578859110955332339562853606285492790743009812084229 :=
  ECPP.compact_sound 49634122147319945011071945284413176545290425943568984037073445668583157383876198223578859110955332339562853606285492790743009812084229 23974512174032706107074336981163533447425377873402304566708407198616080371772620309421341940895897946872632516472586196963698991569255 11659375109522116823872813246969453272574881076449787654335931309305401228204397456258735702532136862082213583267120948424122666576100 36683254198703469414630429842543541418209294177090860334404785672483232230296866794158891274524603695621522399386536521147615687669192 42422326621640978641941833576421518414778141832110242766729440742375118673211896712296245834470765397027697249494844905025082189529 prime_42422326621640978641941833576421518414778141832110242766729440742375118673211896712296245834470765397027697249494844905025082189529 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_207223669659216771741470670010687128612000827815377594464140161509348009327436440611698975780031633101915130905236454959747400566262569 : Nat.Prime 207223669659216771741470670010687128612000827815377594464140161509348009327436440611698975780031633101915130905236454959747400566262569 :=
  ECPP.compact_sound 207223669659216771741470670010687128612000827815377594464140161509348009327436440611698975780031633101915130905236454959747400566262569 196532969159845367406014788592942800823168963679730493149016501885882838223973221922336127758524001975893210648412467814451543246265605 18817181680706203916953986904825682915146528587875326441249423139685295555013171121197497913433587410764692536757346655608374797502540 159849942913711566023947142898563324799234463518151640315465197494886855704399290723757574659469806421779693158270025259310150164097907 362475844766428055108754974666544106442327278133029033957898326542918382193305161589116176020317073935439596517813256893 prime_362475844766428055108754974666544106442327278133029033957898326542918382193305161589116176020317073935439596517813256893 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_126120304376339980273133812967693881601582972322608788438203625443870509542787281474368370253086460998553633397484323959669470891891769581 : Nat.Prime 126120304376339980273133812967693881601582972322608788438203625443870509542787281474368370253086460998553633397484323959669470891891769581 :=
  ECPP.compact_sound 126120304376339980273133812967693881601582972322608788438203625443870509542787281474368370253086460998553633397484323959669470891891769581 0 117411051282982154738020021651917110746315690154015267599453258459601261567005925170010209272751554634002269384050276303387465906524896769 26343251110851044600975091046186595196468791923175975853401619431137709028460745597018996309398817396507942493308460337543846192081576715 49634122147319945011071945284413176545290425943568984037073445668583157383876198223578859110955332339562853606285492790743009812084229 prime_49634122147319945011071945284413176545290425943568984037073445668583157383876198223578859110955332339562853606285492790743009812084229 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1003275676115464251770819405034111850733416739877256592751673697489285048763187350066661955044354952797834307837306762772892137879947285324767 : Nat.Prime 1003275676115464251770819405034111850733416739877256592751673697489285048763187350066661955044354952797834307837306762772892137879947285324767 :=
  ECPP.compact_sound 1003275676115464251770819405034111850733416739877256592751673697489285048763187350066661955044354952797834307837306762772892137879947285324767 960730142628223298916342810745602810666457716817788721208020018665613504358569653324870943572138021390950249389857289875888670212656016479868 757899808768870084152106930281862230455835168083044119613113311240165926107555172852323763252772631660282065722874067591993010203294517091748 151703820369318943602819645504302424890700141849534963916427717887848375950241062803443973222699555470301498771212655660055891419303366439243 207223669659216771741470670010687128612000827815377594464140161509348009327436440611698975780031633101915130905236454959747400566262569 prime_207223669659216771741470670010687128612000827815377594464140161509348009327436440611698975780031633101915130905236454959747400566262569 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1417628530351150987752167819313200045086317853446563565558114934552359772470535957502591952339712972222456842185488352968293580355814012355953811 : Nat.Prime 1417628530351150987752167819313200045086317853446563565558114934552359772470535957502591952339712972222456842185488352968293580355814012355953811 :=
  ECPP.compact_sound 1417628530351150987752167819313200045086317853446563565558114934552359772470535957502591952339712972222456842185488352968293580355814012355953811 0 893247292518469127174362861606450329730697476578042919569737335570330154411169959298287785331447079786422256493641658129088772437823513173084076 98450367812707803131194203643691226301821248221077767845386830264768069040949663583061766263836211151662567841254187276302481006438950556317862 1003275676115464251770819405034111850733416739877256592751673697489285048763187350066661955044354952797834307837306762772892137879947285324767 prime_1003275676115464251770819405034111850733416739877256592751673697489285048763187350066661955044354952797834307837306762772892137879947285324767 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2835257060702301975504335638626400090172635706893127131116229869104719546019015778342480423713388168597203995691773897026863213922909799510461433 : Nat.Prime 2835257060702301975504335638626400090172635706893127131116229869104719546019015778342480423713388168597203995691773897026863213922909799510461433 :=
  ECPP.compact_sound 2835257060702301975504335638626400090172635706893127131116229869104719546019015778342480423713388168597203995691773897026863213922909799510461433 229205741348126935198601241250198330017894627197087870647944876550831696692313911920417265212828785128303526687927666746479160914478451382908858 256813273717751678800784780091045905926865947873056260817711641591631938983912545242308442279702794065095649344161426203361081901185196880824227 1499009369429737242729070414503509035712814257831193070483913190446049474092490690450455556725476280899146231029391706949926549703243521897117283 1417628530351150987752167819313200045086317853446563565558114934552359772470535957502591952339712972222456842185488352968293580355814012355953811 prime_1417628530351150987752167819313200045086317853446563565558114934552359772470535957502591952339712972222456842185488352968293580355814012355953811 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6284783117815850930657669117239208750499285325905872877594186568257300764459180356258356647710085447740070246447169473090504075804131039319598947 : Nat.Prime 6284783117815850930657669117239208750499285325905872877594186568257300764459180356258356647710085447740070246447169473090504075804131039319598947 :=
  ECPP.compact_sound 6284783117815850930657669117239208750499285325905872877594186568257300764459180356258356647710085447740070246447169473090504075804131039319598947 3171701594814796087923124482907178024081423250211577036706911344029893174610786333777687921111714945828105865468684680938142368691011969505574442 4218223254588254354698531179891144170467852526596789835742438676472051579694517987508336087896640590045732346194846764131087452520816050127851404 1818160479009745871648347699664485593769855141763151827912367900375444518764477848830958665470042379592167438592099080027829214044008733524988346 126120304376339980273133812967693881601582972322608788438203625443870509542787281474368370253086460998553633397484323959669470891891769581 prime_126120304376339980273133812967693881601582972322608788438203625443870509542787281474368370253086460998553633397484323959669470891891769581 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8113655005100263551479050830355818496894577355744481884974094859620175286744769353570581265925823180835244183683484263666000597617294234302119684737 : Nat.Prime 8113655005100263551479050830355818496894577355744481884974094859620175286744769353570581265925823180835244183683484263666000597617294234302119684737 :=
  ECPP.compact_sound 8113655005100263551479050830355818496894577355744481884974094859620175286744769353570581265925823180835244183683484263666000597617294234302119684737 1908020315914284284423335264885256295593829242118205060743783726406418483313181057534849254564969551144923900917736651631397591601865853714445794009 6576122633480623877444740273069211646456217602057866283521657917294513980200681020592917216804177791501926329474073854855132471967658486468369302963 153875446316609633502481037855142486655667755142175995684859094084604329240192444506442004047740691541384478404265335846677105323120902707998466583 6284783117815850930657669117239208750499285325905872877594186568257300764459180356258356647710085447740070246447169473090504075804131039319598947 prime_6284783117815850930657669117239208750499285325905872877594186568257300764459180356258356647710085447740070246447169473090504075804131039319598947 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_25229686924437887772411217712707251577446032091062381247851999320149330893217771653589550742063793088694845496218535625585649570778630868587246183861279689 : Nat.Prime 25229686924437887772411217712707251577446032091062381247851999320149330893217771653589550742063793088694845496218535625585649570778630868587246183861279689 :=
  ECPP.compact_sound 25229686924437887772411217712707251577446032091062381247851999320149330893217771653589550742063793088694845496218535625585649570778630868587246183861279689 13542118350548960056404969879184029207805392403564889494051581070128472054614057172441996665142356882862204954658538839096187204538014076951081478108459528 9078174493104296704346919718273314639323488433714064788653928571741820186933961390864051621162773529897459024215145529938451560723978899242408927554802579 1021170250046836484343005755108809651231373813574073699830315396676865805814750554820423096232436549095982209290117367189138927131395231792139412370507531 2835257060702301975504335638626400090172635706893127131116229869104719546019015778342480423713388168597203995691773897026863213922909799510461433 prime_2835257060702301975504335638626400090172635706893127131116229869104719546019015778342480423713388168597203995691773897026863213922909799510461433 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6490109894129326688462834055634526103033794741136978014578696157114534028302232949796002218334651100316328905506294266250598012879448630930007655046826472042697 : Nat.Prime 6490109894129326688462834055634526103033794741136978014578696157114534028302232949796002218334651100316328905506294266250598012879448630930007655046826472042697 :=
  ECPP.compact_sound 6490109894129326688462834055634526103033794741136978014578696157114534028302232949796002218334651100316328905506294266250598012879448630930007655046826472042697 0 4380059365541575416846548206402020433230582588288188945100598436033037225368985250323303560629312354457563606230471850361817759112233577330697650636554224766424 3546966247333344038175288472678839845711262938133139016139577815307030570061115297376668126976699134711078569786709362431774527407898740534416919249071083319806 25229686924437887772411217712707251577446032091062381247851999320149330893217771653589550742063793088694845496218535625585649570778630868587246183861279689 prime_25229686924437887772411217712707251577446032091062381247851999320149330893217771653589550742063793088694845496218535625585649570778630868587246183861279689 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15159430170265167626261772047761101388532657145273676454306469005394844690424774318630887630509500934289117951585767624144710754786505407686291494818329429666587 : Nat.Prime 15159430170265167626261772047761101388532657145273676454306469005394844690424774318630887630509500934289117951585767624144710754786505407686291494818329429666587 :=
  ECPP.compact_sound 15159430170265167626261772047761101388532657145273676454306469005394844690424774318630887630509500934289117951585767624144710754786505407686291494818329429666587 3374668420900901722614881104587598685352568480169318168027876613043401804729550276210976266184471037817451997826349099952867429673336293984332256847057874815235 2672006070081394842484800147819895757527197282892986758200406198914803221716234807685947055023757406497561639121335302002822948634609806496747480458128375409982 3340358430004123794350404872460031563530216040299588474573889112471981380399953604308753557835975836417104224965870767917328424710263419557356771744092628774566 8113655005100263551479050830355818496894577355744481884974094859620175286744769353570581265925823180835244183683484263666000597617294234302119684737 prime_8113655005100263551479050830355818496894577355744481884974094859620175286744769353570581265925823180835244183683484263666000597617294234302119684737 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_667014927491667375555517970101488461095436914392041763989484636237373166378690070917126890083818290568052514132225514088579381925154231849092904646312294135830609 : Nat.Prime 667014927491667375555517970101488461095436914392041763989484636237373166378690070917126890083818290568052514132225514088579381925154231849092904646312294135830609 :=
  ECPP.compact_sound 667014927491667375555517970101488461095436914392041763989484636237373166378690070917126890083818290568052514132225514088579381925154231849092904646312294135830609 524358625659713985953426645907294434792086531800945692037394343067381750490186360704952100054149028708538223555729515005949210114550186911769748737175602159543390 455903136771669095489705128277060033374130612147873652228493374415171334994578382265259563055201421735050816311472436585656951113428444059534548497613982076320188 454894206359824835694259295584943620492197214150159945292977152015139489326340488482123369868261734207676701982800892764524451477182509701102570361848337601280171 15159430170265167626261772047761101388532657145273676454306469005394844690424774318630887630509500934289117951585767624144710754786505407686291494818329429666587 prime_15159430170265167626261772047761101388532657145273676454306469005394844690424774318630887630509500934289117951585767624144710754786505407686291494818329429666587 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_936488958198300995279947230022489799377993427806426636641236429277271925595680859557929822027482085842938568286139513776004305469106450634731701794885606076409222709 : Nat.Prime 936488958198300995279947230022489799377993427806426636641236429277271925595680859557929822027482085842938568286139513776004305469106450634731701794885606076409222709 :=
  ECPP.compact_sound 936488958198300995279947230022489799377993427806426636641236429277271925595680859557929822027482085842938568286139513776004305469106450634731701794885606076409222709 390816006260811391127069970021417021578412006978939071940551718905305815482865999690114831452890932970279544115618024004173845058155119279818671906528733459563562236 888024175326097670800173821823280249209649220492613352900131242757124844557611252923254865617170876331668782002288288794831948365349828181498569102017532978931932636 414738169792060772102669812080928539997793865469767026494975543201904673536635265120097199785655240403135301923540381674973590036765959753014029356473488417598886396 667014927491667375555517970101488461095436914392041763989484636237373166378690070917126890083818290568052514132225514088579381925154231849092904646312294135830609 prime_667014927491667375555517970101488461095436914392041763989484636237373166378690070917126890083818290568052514132225514088579381925154231849092904646312294135830609 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_130355517025370705338987534630210490114219173176943362113913546009679142955216392927002766235813330150798732453781492104707748993099960867090571950504022681813522925347139 : Nat.Prime 130355517025370705338987534630210490114219173176943362113913546009679142955216392927002766235813330150798732453781492104707748993099960867090571950504022681813522925347139 :=
  ECPP.compact_sound 130355517025370705338987534630210490114219173176943362113913546009679142955216392927002766235813330150798732453781492104707748993099960867090571950504022681813522925347139 126621364277127468261475212533468155342197983927564529015712317400262896016522926200755044480450640976668614172971542771825229356664405287579770116880864931381456943519720 70610801696110205024841298611681058643671162549981133248874208859797165555441620175674371286018354154964631350231607820460403373263547796947640725510471387362340836251889 38792914478432659436500049727068077855384024411006682884023623785340563165257357591044084436980292888351495443911717218522399662037505476650384680569928082064647539171698 936488958198300995279947230022489799377993427806426636641236429277271925595680859557929822027482085842938568286139513776004305469106450634731701794885606076409222709 prime_936488958198300995279947230022489799377993427806426636641236429277271925595680859557929822027482085842938568286139513776004305469106450634731701794885606076409222709 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1330962187000809401008552935107680932224761806551552864423828870811740226317054613887416865657269479906056571951956641455004366936346899611315050641465934910802594598396232971 : Nat.Prime 1330962187000809401008552935107680932224761806551552864423828870811740226317054613887416865657269479906056571951956641455004366936346899611315050641465934910802594598396232971 :=
  ECPP.compact_sound 1330962187000809401008552935107680932224761806551552864423828870811740226317054613887416865657269479906056571951956641455004366936346899611315050641465934910802594598396232971 1330962187000809401008552935107680932224761806551552864423828870811740226317054613887416865657269479906056571951956641455004366936346899611315050641465934910802594598245704971 1225680802640407799089944411369761061903767295006634320263963904755984625012221503836813887448528412761620975065437180392228920787762280852477681101998115686039584034242245935 267036144673427588286549942210130003467365555421581495718809357784392674774239469644509083043210036436631800163010398331910224598129603451842053247110488297356434838992053906 6490109894129326688462834055634526103033794741136978014578696157114534028302232949796002218334651100316328905506294266250598012879448630930007655046826472042697 prime_6490109894129326688462834055634526103033794741136978014578696157114534028302232949796002218334651100316328905506294266250598012879448630930007655046826472042697 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1279344761498653053770086547445374427655238261611972638267166752850597761047663409477267158922896449301420038421106748991701895894260719866617141298327423200290084800506658390173 : Nat.Prime 1279344761498653053770086547445374427655238261611972638267166752850597761047663409477267158922896449301420038421106748991701895894260719866617141298327423200290084800506658390173 :=
  ECPP.compact_sound 1279344761498653053770086547445374427655238261611972638267166752850597761047663409477267158922896449301420038421106748991701895894260719866617141298327423200290084800506658390173 1034205820012404751377651054902173457450524715617388739274651075848984608601491478702814406089192696535877762984126912009111021754093417674753652824848288836107357708758388701535 401730798626781029489680369149977535993792018688415037813343294736381594468940678423274488945434828310738725825189902508831122459743407307573554574033860269652667942649481346371 298753336960706337460148051747788201275492489633247517761650745995475118566294626648186149378474581326263893314107635322481730836629326009734060859592987698134248792920059101472 130355517025370705338987534630210490114219173176943362113913546009679142955216392927002766235813330150798732453781492104707748993099960867090571950504022681813522925347139 prime_130355517025370705338987534630210490114219173176943362113913546009679142955216392927002766235813330150798732453781492104707748993099960867090571950504022681813522925347139 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2281071709752098394872064314095102604509289820454147214030358320332615807947983859097967341520780915404161508270388704012637411272275830804537653378667294085671269007020304013907117 : Nat.Prime 2281071709752098394872064314095102604509289820454147214030358320332615807947983859097967341520780915404161508270388704012637411272275830804537653378667294085671269007020304013907117 :=
  ECPP.compact_sound 2281071709752098394872064314095102604509289820454147214030358320332615807947983859097967341520780915404161508270388704012637411272275830804537653378667294085671269007020304013907117 0 352019322669034964259387991971013553217981151550373141525215000599517706069625677772251928092377065846820111881060910281568142164589365433902419803141299058958662778614960409595869 315077849652850341196229453901306117149610966788905627293160377482426908726813447105723607546718149114785839975600624832460698211199817118081338033396676935413745126489314640228526 1279344761498653053770086547445374427655238261611972638267166752850597761047663409477267158922896449301420038421106748991701895894260719866617141298327423200290084800506658390173 prime_1279344761498653053770086547445374427655238261611972638267166752850597761047663409477267158922896449301420038421106748991701895894260719866617141298327423200290084800506658390173 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_14078774592589951293150380946594973275031336771842996604995371553092904766654956378352654431869079656520828072061258024787523395294982414232778374920902806052528349428246458386131147729 : Nat.Prime 14078774592589951293150380946594973275031336771842996604995371553092904766654956378352654431869079656520828072061258024787523395294982414232778374920902806052528349428246458386131147729 :=
  ECPP.compact_sound 14078774592589951293150380946594973275031336771842996604995371553092904766654956378352654431869079656520828072061258024787523395294982414232778374920902806052528349428246458386131147729 13352343929671880721121210559819947785146794218849126874276239685979594323643380162450456511805707747141014361556150038614393182421675769467594322759070128204087738243439802357486842945 4710636822270598533428274313913826061802105442901625284522902869067067260403660162336558687351136012965392013587313265718570624535374334927852344423883173371605874309062470977459481102 13328355747135684865899774268635397219776751538501234742224593724270408273896965789235008099753609105142668184710093556507599533194721658936978948188571268335963293245993832848200765412 2281071709752098394872064314095102604509289820454147214030358320332615807947983859097967341520780915404161508270388704012637411272275830804537653378667294085671269007020304013907117 prime_2281071709752098394872064314095102604509289820454147214030358320332615807947983859097967341520780915404161508270388704012637411272275830804537653378667294085671269007020304013907117 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1721120586441787192957736861580146452592821302632064449651472353438586134549341479591830737578361299433243993386831044656492576443696974625304622875652732415404763980938162571697474078403 : Nat.Prime 1721120586441787192957736861580146452592821302632064449651472353438586134549341479591830737578361299433243993386831044656492576443696974625304622875652732415404763980938162571697474078403 :=
  ECPP.compact_sound 1721120586441787192957736861580146452592821302632064449651472353438586134549341479591830737578361299433243993386831044656492576443696974625304622875652732415404763980938162571697474078403 1548267918007040870560926888891895527797569477991211782333273334139821579587187710183929213378995146577786269370109018893792018883571675247387925947273733690183540759097890269987926428582 344008143351586909261250456755198862592868968103131316961988896480597179627412634617116581295999980749966126432210675884219656264260250592418364890486099046778317887533688183594868372656 53275338004518929173594963352772020302014981414390363384858447277318578854546969475689385165738994079561325563952156022847596628476404883738644356580596059693955509513028079959556225030 1330962187000809401008552935107680932224761806551552864423828870811740226317054613887416865657269479906056571951956641455004366936346899611315050641465934910802594598396232971 prime_1330962187000809401008552935107680932224761806551552864423828870811740226317054613887416865657269479906056571951956641455004366936346899611315050641465934910802594598396232971 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_317104235090788916216446773953287487854194436707495112560478825421946092033385232393025323647564788191921199796731223524766884006790275083642413547437440856216953281490973722464442717500680078769 : Nat.Prime 317104235090788916216446773953287487854194436707495112560478825421946092033385232393025323647564788191921199796731223524766884006790275083642413547437440856216953281490973722464442717500680078769 :=
  ECPP.compact_sound 317104235090788916216446773953287487854194436707495112560478825421946092033385232393025323647564788191921199796731223524766884006790275083642413547437440856216953281490973722464442717500680078769 35582387832316153011646698251783159163478751862232592748709875392648050568756505940345728684874108406261669357299689136349348508557129394646009944572745494422345314167359663765262447501922637501 55624696598922651433587036271202899599260685207741294176688307266619885680031719043558088005291125676576000622649452655881544055203786731683755139277084896190618467150530686516304241863803901613 106499517674891090918068589099636333842070807475176960498973076918689472036698331227279388050756370459602439986150421036562246648197256934307215131848189235260610256789610612514902762625743010234 14078774592589951293150380946594973275031336771842996604995371553092904766654956378352654431869079656520828072061258024787523395294982414232778374920902806052528349428246458386131147729 prime_14078774592589951293150380946594973275031336771842996604995371553092904766654956378352654431869079656520828072061258024787523395294982414232778374920902806052528349428246458386131147729 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7515217845978709941189959812848831259835157231600986033570394291243595593284635539732859396440481373072929578299342566389043594520039350504613527006107523544244388460492608583740793878325508157041403 : Nat.Prime 7515217845978709941189959812848831259835157231600986033570394291243595593284635539732859396440481373072929578299342566389043594520039350504613527006107523544244388460492608583740793878325508157041403 :=
  ECPP.compact_sound 7515217845978709941189959812848831259835157231600986033570394291243595593284635539732859396440481373072929578299342566389043594520039350504613527006107523544244388460492608583740793878325508157041403 7515217845978709941189959812848831259835157231600986033570394291243595593284635539732859396440481373072929578299342566389043594520039350504613527006107523544244388460492608583740793878325504765946619 3677984687266231896495741048519591300014616177999862138728656171376824880601635822343542010908787381784075265351636373121868707457722691753549022617675404901519145957489892541955916138716470264704439 6829123383773126990097576520342269537998273674738664824129619648226944525655949534945243901301632592442561272418256886195608057140809174226387333853302345297330599090367839552692118950529397697511267 1721120586441787192957736861580146452592821302632064449651472353438586134549341479591830737578361299433243993386831044656492576443696974625304622875652732415404763980938162571697474078403 prime_1721120586441787192957736861580146452592821302632064449651472353438586134549341479591830737578361299433243993386831044656492576443696974625304622875652732415404763980938162571697474078403 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_28431879910592666123660657634013994394697288348116641654182576423849391564997573773027341268938772764762539419402685486530040703541217000755908421279340229237463967971656642946936099852806127287476223076567141 : Nat.Prime 28431879910592666123660657634013994394697288348116641654182576423849391564997573773027341268938772764762539419402685486530040703541217000755908421279340229237463967971656642946936099852806127287476223076567141 :=
  ECPP.compact_sound 28431879910592666123660657634013994394697288348116641654182576423849391564997573773027341268938772764762539419402685486530040703541217000755908421279340229237463967971656642946936099852806127287476223076567141 4089324546981329014069583495042543993008820404750632897856124095219755390054196125789327826242830701788451824174767178965672844736485087945431312213987679296453774552352896471231699324829976568832639485273732 9980878914844363847247367600963888578370786305274658630904681163383572482655500934022442451791250293243877104233237062803810573646582558634918977465256432061260271122370379540899726232048246891055135725193025 9907219638451244515913630285186113518267599297218597468978536787606288649590472427990052607557787940126005493667172770427072214055875558820265023197941858419574632939206661107696650410817835017347201953861822 7515217845978709941189959812848831259835157231600986033570394291243595593284635539732859396440481373072929578299342566389043594520039350504613527006107523544244388460492608583740793878325508157041403 prime_7515217845978709941189959812848831259835157231600986033570394291243595593284635539732859396440481373072929578299342566389043594520039350504613527006107523544244388460492608583740793878325508157041403 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_56863759821185332247321315268027988789394576696233283308365152847698783129995147546054682537877545529525533629958803803977741031296846747803254749070547784731259212524293362501516565334333003624516819564856319 : Nat.Prime 56863759821185332247321315268027988789394576696233283308365152847698783129995147546054682537877545529525533629958803803977741031296846747803254749070547784731259212524293362501516565334333003624516819564856319 :=
  ECPP.compact_sound 56863759821185332247321315268027988789394576696233283308365152847698783129995147546054682537877545529525533629958803803977741031296846747803254749070547784731259212524293362501516565334333003624516819564856319 29398521529780943667097814060831624397945501570774909472807450989214933863990601790943162301848883118420965813653361870071208947180917500205727890498798985344019241543434019062906266026394002608713544713055697 5228227804627520039064479174111604281103443735716380633037177871960209609329557032993690527475581681994406778591849957674453714778517372734415210337270499781288122945622684767524869741709579245243241945151183 1599575521169289940151127492983938831619577664578541120722169025026090193866328815479987830754558560182659992032285431644485611266431209670095486945822460888646679718265684985705550224032502952781130079160629 28431879910592666123660657634013994394697288348116641654182576423849391564997573773027341268938772764762539419402685486530040703541217000755908421279340229237463967971656642946936099852806127287476223076567141 prime_28431879910592666123660657634013994394697288348116641654182576423849391564997573773027341268938772764762539419402685486530040703541217000755908421279340229237463967971656642946936099852806127287476223076567141 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_30706430303440079413553510244735113946273071415965972986517182537757342890197379674869528570453874585943795443148420643608858735705641326602942254187557506869298842565025656508312645676272248850579280794745069543 : Nat.Prime 30706430303440079413553510244735113946273071415965972986517182537757342890197379674869528570453874585943795443148420643608858735705641326602942254187557506869298842565025656508312645676272248850579280794745069543 :=
  ECPP.compact_sound 30706430303440079413553510244735113946273071415965972986517182537757342890197379674869528570453874585943795443148420643608858735705641326602942254187557506869298842565025656508312645676272248850579280794745069543 30706430303440079413553510244735113946273071415965972986517182537757342890197379674869528570453874585943795443148420643608858735705641326602942254187557506869298842565025656508312645676272248850579280791353974759 29237656801088694506700125258534588402971137428923998807882799724975952805163662512854106998520435135925234055234070384623976966910036357242437054295741531498609369113107648412953264540281172405405246101541815231 15575793760365265127634204801871550654416264602601463259613212000421713117609918474367764930992033954695214397608291739688216008708799340147032389001049613847102638209876947903291806790178636105939861364554570206 56863759821185332247321315268027988789394576696233283308365152847698783129995147546054682537877545529525533629958803803977741031296846747803254749070547784731259212524293362501516565334333003624516819564856319 prime_56863759821185332247321315268027988789394576696233283308365152847698783129995147546054682537877545529525533629958803803977741031296846747803254749070547784731259212524293362501516565334333003624516819564856319 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8647448146092909024754707448011521629205377665716305603682088430641046431349939052093401122126694660734671363648504955135954412066633241721760425537504827133683274436075309771541138490692166674680531011157591977143124233 : Nat.Prime 8647448146092909024754707448011521629205377665716305603682088430641046431349939052093401122126694660734671363648504955135954412066633241721760425537504827133683274436075309771541138490692166674680531011157591977143124233 :=
  ECPP.compact_sound 8647448146092909024754707448011521629205377665716305603682088430641046431349939052093401122126694660734671363648504955135954412066633241721760425537504827133683274436075309771541138490692166674680531011157591977143124233 3912822639938176339478480297435201471296364656135521376077709580477126700403581700683077206701768587977583427765834172114971400872229595571748834889653598853657720897397777075451231148022277728046646294383404410675729134 585322743259278297421786027381999610561225006767367995642668801389678452047077082791726064735271941598953310037725053630781494409068917266278445637229072292939217135198998807893492610949113202776807613645268501575497251 7536376334496994676192315634399583485872406435429595830500420627015250720253140338797938589775766129418111841913157762966313816707033639185440722775381899430643684187435801067202593423941532838828317614464188836446841755 30706430303440079413553510244735113946273071415965972986517182537757342890197379674869528570453874585943795443148420643608858735705641326602942254187557506869298842565025656508312645676272248850579280794745069543 prime_30706430303440079413553510244735113946273071415965972986517182537757342890197379674869528570453874585943795443148420643608858735705641326602942254187557506869298842565025656508312645676272248850579280794745069543 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_172948962921858180495094148960230432584107553314326112073641768612820928626998781041868022442533893214693427273774672216319425590391893928836174517504795981589775118109893988969306297152038234293912902335103513958295362073 : Nat.Prime 172948962921858180495094148960230432584107553314326112073641768612820928626998781041868022442533893214693427273774672216319425590391893928836174517504795981589775118109893988969306297152038234293912902335103513958295362073 :=
  ECPP.compact_sound 172948962921858180495094148960230432584107553314326112073641768612820928626998781041868022442533893214693427273774672216319425590391893928836174517504795981589775118109893988969306297152038234293912902335103513958295362073 57951624169533999081012161449475539561745887198388322575404255649052384583479116502696468285544151304235945204035659519476482879421613056177144374833855357500534812132477258468635960996646129579465306884102735004484696781 151458495396157367756856949649861786885456552226439880564778263502146735551917079569446977734550686887840810231958859552070107858231921053386029317548159877841134168987604003800206911796722521940713023815632234944905867155 157153929194227210285603604344811213043288798494920895919183044938864478827690447727148056567102977888441183128669827436714777224265516805567880046187814043984496309974575495022018753799490737209783320178750912120304757978 8647448146092909024754707448011521629205377665716305603682088430641046431349939052093401122126694660734671363648504955135954412066633241721760425537504827133683274436075309771541138490692166674680531011157591977143124233 prime_8647448146092909024754707448011521629205377665716305603682088430641046431349939052093401122126694660734671363648504955135954412066633241721760425537504827133683274436075309771541138490692166674680531011157591977143124233 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12100547139790729456519757226151482446179669075190140757344419982764629092316596714375338058214326372659240332636700112696432261555046934400673848392817900643232176847412312250068101449752888375125952350765709837474189284015313 : Nat.Prime 12100547139790729456519757226151482446179669075190140757344419982764629092316596714375338058214326372659240332636700112696432261555046934400673848392817900643232176847412312250068101449752888375125952350765709837474189284015313 :=
  ECPP.compact_sound 12100547139790729456519757226151482446179669075190140757344419982764629092316596714375338058214326372659240332636700112696432261555046934400673848392817900643232176847412312250068101449752888375125952350765709837474189284015313 8717173638087888036637165896194531770259232038818273716820186589237455036149122003080986406752372367614287421436449735980960230492316945791107767704343271815475666981790012000105223915982031746865511342912577482174482134405383 8960945805440244413553003686094356120237439211175629428693995037510692928366215550614281488505875779841543281048746552319117878929183663620557793480902099865850571465793771769277897928178411928386784499358582282676477826363045 5120163491077020312172069682801733885811107758569650903202504101658335542091345774957384836373352980392485736988195883748322197561141303979837595331754235520545053205137466595749788357776691194849171119496430994855704940141263 172948962921858180495094148960230432584107553314326112073641768612820928626998781041868022442533893214693427273774672216319425590391893928836174517504795981589775118109893988969306297152038234293912902335103513958295362073 prime_172948962921858180495094148960230432584107553314326112073641768612820928626998781041868022442533893214693427273774672216319425590391893928836174517504795981589775118109893988969306297152038234293912902335103513958295362073 (by decide +kernel)

private theorem case_817_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 817 ∣ p - 1 → 4 * 817 ∣ q - 1 →
      p * q ∣ 2 ^ 817 + 2 ^ ((817 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (229, 1), (457, 1), (382357, 1), (6052337, 1), (6483713, 1), (11637349, 1), (17147197, 1), (1759217765581, 1), (317104235090788916216446773953287487854194436707495112560478825421946092033385232393025323647564788191921199796731223524766884006790275083642413547437440856216953281490973722464442717500680078769, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_229
    · exact prime_457
    · exact prime_382357
    · exact prime_6052337
    · exact prime_6483713
    · exact prime_11637349
    · exact prime_17147197
    · exact prime_1759217765581
    · exact prime_317104235090788916216446773953287487854194436707495112560478825421946092033385232393025323647564788191921199796731223524766884006790275083642413547437440856216953281490973722464442717500680078769
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem case_823_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 823 ∣ p - 1 → 4 * 823 ∣ q - 1 →
      p * q ∣ 2 ^ 823 - 2 ^ ((823 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(19753, 1), (17678041, 1), (28473240575821815736340752613, 1), (2939503053610802028107705944395864481558241202680645331777097890385332625924398031791281953, 1), (1913852296731760611627316221766022277021865834118944630683710398231677406868006271751306666272008527419260119867794829, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_19753
    · exact prime_17678041
    · exact prime_28473240575821815736340752613
    · exact prime_2939503053610802028107705944395864481558241202680645331777097890385332625924398031791281953
    · exact prime_1913852296731760611627316221766022277021865834118944630683710398231677406868006271751306666272008527419260119867794829
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_823_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 823 ∣ p - 1 → 4 * 823 ∣ q - 1 →
      p * q ∣ 2 ^ 823 + 2 ^ ((823 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (924509587369596772157, 1), (12100547139790729456519757226151482446179669075190140757344419982764629092316596714375338058214326372659240332636700112696432261555046934400673848392817900643232176847412312250068101449752888375125952350765709837474189284015313, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5
    · exact prime_924509587369596772157
    · exact prime_12100547139790729456519757226151482446179669075190140757344419982764629092316596714375338058214326372659240332636700112696432261555046934400673848392817900643232176847412312250068101449752888375125952350765709837474189284015313
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_829_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 829 ∣ p - 1 → 4 * 829 ∣ q - 1 →
      p * q ∣ 2 ^ 829 - 2 ^ ((829 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (464235512584146182617, 1), (479329249434015760837735948908881, 1), (9495843085074401617566562609326230101956634470929, 1), (144369313070047736569001837732936390339888716784191974617519837, 1), (2347014057770785840552331179023392858207590868063687436795671181774983087658271797049, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_464235512584146182617
    · exact prime_479329249434015760837735948908881
    · exact prime_9495843085074401617566562609326230101956634470929
    · exact prime_144369313070047736569001837732936390339888716784191974617519837
    · exact prime_2347014057770785840552331179023392858207590868063687436795671181774983087658271797049
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_829_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 829 ∣ p - 1 → 4 * 829 ∣ q - 1 →
      p * q ∣ 2 ^ 829 + 2 ^ ((829 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(3825173678485409449, 1), (7983838621160200177, 1), (12624459932825972330038421, 1), (286648956293312333537203182607341999451013, 1), (551411572651197347351047629119823145955983741, 1), (58744126063880953027515924735282280286552177192314881513552018666550628726633865161909743847973319829, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_3825173678485409449
    · exact prime_7983838621160200177
    · exact prime_12624459932825972330038421
    · exact prime_286648956293312333537203182607341999451013
    · exact prime_551411572651197347351047629119823145955983741
    · exact prime_58744126063880953027515924735282280286552177192314881513552018666550628726633865161909743847973319829
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_817_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_823_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_823_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_829_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_829_M p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2.window

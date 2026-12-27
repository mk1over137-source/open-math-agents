import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Branch factors from the Cunningham Project tables. Lean checks each product, prime, and pair exclusion.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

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

private theorem prime_7 : Nat.Prime 7 := by
  norm_num

private theorem prime_13 : Nat.Prime 13 := by
  norm_num

private theorem prime_17 : Nat.Prime 17 := by
  norm_num

private theorem prime_19 : Nat.Prime 19 := by
  norm_num

private theorem prime_31 : Nat.Prime 31 := by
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

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_83 : Nat.Prime 83 := by
  norm_num

private theorem prime_109 : Nat.Prime 109 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_167 : Nat.Prime 167 := by
  norm_num

private theorem prime_173 : Nat.Prime 173 := by
  norm_num

private theorem prime_197 : Nat.Prime 197 := by
  norm_num

private theorem prime_229 : Nat.Prime 229 := by
  norm_num

private theorem prime_233 : Nat.Prime 233 := by
  norm_num

private theorem prime_241 : Nat.Prime 241 := by
  norm_num

private theorem prime_263 : Nat.Prime 263 := by
  norm_num

private theorem prime_271 : Nat.Prime 271 := by
  norm_num

private theorem prime_359 : Nat.Prime 359 := by
  norm_num

private theorem prime_397 : Nat.Prime 397 := by
  norm_num

private theorem prime_419 : Nat.Prime 419 := by
  norm_num

private theorem prime_421 : Nat.Prime 421 := by
  norm_num

private theorem prime_503 : Nat.Prime 503 := by
  norm_num

private theorem prime_577 : Nat.Prime 577 := by
  norm_num

private theorem prime_601 : Nat.Prime 601 := by
  norm_num

private theorem prime_631 : Nat.Prime 631 := by
  norm_num

private theorem prime_727 : Nat.Prime 727 := by
  norm_num

private theorem prime_811 : Nat.Prime 811 := by
  norm_num

private theorem prime_881 : Nat.Prime 881 := by
  norm_num

private theorem prime_1097 : Nat.Prime 1097 := by
  norm_num

private theorem prime_1129 : Nat.Prime 1129 := by
  norm_num

private theorem prime_1277 : Nat.Prime 1277 := by
  norm_num

private theorem prime_1697 : Nat.Prime 1697 := by
  norm_num

private theorem prime_1783 : Nat.Prime 1783 := by
  norm_num

private theorem prime_2393 : Nat.Prime 2393 := by
  norm_num

private theorem prime_2861 : Nat.Prime 2861 := by
  norm_num

private theorem prime_3109 : Nat.Prime 3109 := by
  norm_num

private theorem prime_3187 : Nat.Prime 3187 := by
  norm_num

private theorem prime_3221 : Nat.Prime 3221 := by
  norm_num

private theorem prime_3253 : Nat.Prime 3253 := by
  norm_num

private theorem prime_3469 : Nat.Prime 3469 := by
  norm_num

private theorem prime_3637 : Nat.Prime 3637 := by
  norm_num

private theorem prime_3769 : Nat.Prime 3769 := by
  norm_num

private theorem prime_4007 : Nat.Prime 4007 := by
  norm_num

private theorem prime_5051 : Nat.Prime 5051 := by
  norm_num

private theorem prime_5099 : Nat.Prime 5099 := by
  norm_num

private theorem prime_16829 : Nat.Prime 16829 := by
  apply pocklington_prime 15 16829 2 28 [(601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_601
  · decide +kernel
  · decide +kernel

private theorem prime_17041 : Nat.Prime 17041 := by
  apply pocklington_prime 15 17041 7 15 [(71, 1), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_71
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_18089 : Nat.Prime 18089 := by
  apply pocklington_prime 15 18089 2 56 [(19, 1), (17, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_23671 : Nat.Prime 23671 := by
  apply pocklington_prime 15 23671 2 90 [(263, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_263
  · decide +kernel
  · decide +kernel

private theorem prime_26573 : Nat.Prime 26573 := by
  apply pocklington_prime 15 26573 2 28 [(73, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_73
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_30367 : Nat.Prime 30367 := by
  apply pocklington_prime 15 30367 2 126 [(241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_241
  · decide +kernel
  · decide +kernel

private theorem prime_42641 : Nat.Prime 42641 := by
  apply pocklington_prime 16 42641 3 65 [(41, 1), (2, 4)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_41
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_45433 : Nat.Prime 45433 := by
  apply pocklington_prime 16 45433 2 72 [(631, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_631
  · decide +kernel
  · decide +kernel

private theorem prime_46091 : Nat.Prime 46091 := by
  apply pocklington_prime 16 46091 2 110 [(419, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_419
  · decide +kernel
  · decide +kernel

private theorem prime_74597 : Nat.Prime 74597 := by
  apply pocklington_prime 17 74597 2 68 [(1097, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1097
  · decide +kernel
  · decide +kernel

private theorem prime_78049 : Nat.Prime 78049 := by
  apply pocklington_prime 17 78049 7 9 [(271, 1), (2, 5)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_271
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_84827 : Nat.Prime 84827 := by
  apply pocklington_prime 17 84827 2 14 [(83, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_83
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_95401 : Nat.Prime 95401 := by
  apply pocklington_prime 17 95401 2 72 [(53, 1), (5, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_53
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_97561 : Nat.Prime 97561 := by
  apply pocklington_prime 17 97561 7 40 [(271, 1), (3, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_271
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_101653 : Nat.Prime 101653 := by
  apply pocklington_prime 17 101653 3 12 [(197, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_197
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_117881 : Nat.Prime 117881 := by
  apply pocklington_prime 17 117881 2 280 [(421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_421
  · decide +kernel
  · decide +kernel

private theorem prime_146603 : Nat.Prime 146603 := by
  apply pocklington_prime 18 146603 2 46 [(3187, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3187
  · decide +kernel
  · decide +kernel

private theorem prime_156419 : Nat.Prime 156419 := by
  apply pocklington_prime 18 156419 2 394 [(397, 1)]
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

private theorem prime_157243 : Nat.Prime 157243 := by
  apply pocklington_prime 18 157243 2 6 [(359, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_359
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_172027 : Nat.Prime 172027 := by
  apply pocklington_prime 18 172027 2 342 [(503, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_503
  · decide +kernel
  · decide +kernel

private theorem prime_186707 : Nat.Prime 186707 := by
  apply pocklington_prime 18 186707 2 26 [(167, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_167
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_191551 : Nat.Prime 191551 := by
  apply pocklington_prime 18 191551 2 150 [(1277, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1277
  · decide +kernel
  · decide +kernel

private theorem prime_191903 : Nat.Prime 191903 := by
  apply pocklington_prime 18 191903 2 2 [(419, 1), (229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_419
    · exact prime_229
  · decide +kernel
  · decide +kernel

private theorem prime_293207 : Nat.Prime 293207 := by
  apply pocklington_prime 19 293207 2 2 [(146603, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_146603
  · decide +kernel
  · decide +kernel

private theorem prime_374653 : Nat.Prime 374653 := by
  apply pocklington_prime 19 374653 2 108 [(3469, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3469
  · decide +kernel
  · decide +kernel

private theorem prime_374903 : Nat.Prime 374903 := by
  apply pocklington_prime 19 374903 2 22 [(17041, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_17041
  · decide +kernel
  · decide +kernel

private theorem prime_383807 : Nat.Prime 383807 := by
  apply pocklington_prime 19 383807 2 2 [(191903, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_191903
  · decide +kernel
  · decide +kernel

private theorem prime_500177 : Nat.Prime 500177 := by
  apply pocklington_prime 19 500177 3 688 [(727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_727
  · decide +kernel
  · decide +kernel

private theorem prime_525313 : Nat.Prime 525313 := by
  apply pocklington_prime 20 525313 5 513 [(2, 10)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_670409 : Nat.Prime 670409 := by
  apply pocklington_prime 20 670409 2 376 [(1783, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1783
  · decide +kernel
  · decide +kernel

private theorem prime_829639 : Nat.Prime 829639 := by
  apply pocklington_prime 20 829639 2 18 [(46091, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_46091
  · decide +kernel
  · decide +kernel

private theorem prime_994183 : Nat.Prime 994183 := by
  apply pocklington_prime 20 994183 2 42 [(23671, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_23671
  · decide +kernel
  · decide +kernel

private theorem prime_1301147 : Nat.Prime 1301147 := by
  apply pocklington_prime 21 1301147 2 374 [(71, 1), (7, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_71
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_1301939 : Nat.Prime 1301939 := by
  apply pocklington_prime 21 1301939 2 506 [(83, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_83
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_1414573 : Nat.Prime 1414573 := by
  apply pocklington_prime 21 1414573 2 12 [(117881, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_117881
  · decide +kernel
  · decide +kernel

private theorem prime_1593481 : Nat.Prime 1593481 := by
  apply pocklington_prime 21 1593481 3 120 [(271, 1), (7, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_271
    · exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_2091521 : Nat.Prime 2091521 := by
  apply pocklington_prime 21 2091521 3 95 [(2, 9), (43, 1)]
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

private theorem prime_2603879 : Nat.Prime 2603879 := by
  apply pocklington_prime 22 2603879 2 2 [(1301939, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1301939
  · decide +kernel
  · decide +kernel

private theorem prime_2952553 : Nat.Prime 2952553 := by
  apply pocklington_prime 22 2952553 2 1032 [(2861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2861
  · decide +kernel
  · decide +kernel

private theorem prime_4760251 : Nat.Prime 4760251 := by
  apply pocklington_prime 23 4760251 3 66 [(577, 1), (5, 3)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_577
    · exact prime_5
  · decide +kernel
  · decide +kernel

private theorem prime_5336381 : Nat.Prime 5336381 := by
  apply pocklington_prime 23 5336381 3 140 [(811, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_811
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_7540717 : Nat.Prime 7540717 := by
  apply pocklington_prime 23 7540717 2 804 [(113, 1), (83, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_113
    · exact prime_83
  · decide +kernel
  · decide +kernel

private theorem prime_9943559 : Nat.Prime 9943559 := by
  apply pocklington_prime 24 9943559 2 2734 [(3637, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_3637
  · decide +kernel
  · decide +kernel

private theorem prime_10474693 : Nat.Prime 10474693 := by
  apply pocklington_prime 24 10474693 3 12 [(3221, 1), (271, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3221
    · exact prime_271
  · decide +kernel
  · decide +kernel

private theorem prime_11514211 : Nat.Prime 11514211 := by
  apply pocklington_prime 24 11514211 2 30 [(383807, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_383807
  · decide +kernel
  · decide +kernel

private theorem prime_21872027 : Nat.Prime 21872027 := by
  apply pocklington_prime 25 21872027 2 22 [(994183, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_994183
  · decide +kernel
  · decide +kernel

private theorem prime_52981021 : Nat.Prime 52981021 := by
  apply pocklington_prime 26 52981021 2 540 [(2393, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2393
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_78068821 : Nat.Prime 78068821 := by
  apply pocklington_prime 27 78068821 2 60 [(1301147, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1301147
  · decide +kernel
  · decide +kernel

private theorem prime_158432177 : Nat.Prime 158432177 := by
  apply pocklington_prime 28 158432177 2 112 [(1414573, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1414573
  · decide +kernel
  · decide +kernel

private theorem prime_184227377 : Nat.Prime 184227377 := by
  apply pocklington_prime 28 184227377 2 16 [(11514211, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_11514211
  · decide +kernel
  · decide +kernel

private theorem prime_251847529 : Nat.Prime 251847529 := by
  apply pocklington_prime 28 251847529 2 1464 [(172027, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_172027
  · decide +kernel
  · decide +kernel

private theorem prime_346120121 : Nat.Prime 346120121 := by
  apply pocklington_prime 29 346120121 2 40 [(5099, 1), (1697, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5099
    · exact prime_1697
  · decide +kernel
  · decide +kernel

private theorem prime_656160811 : Nat.Prime 656160811 := by
  apply pocklington_prime 30 656160811 2 30 [(21872027, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_21872027
  · decide +kernel
  · decide +kernel

private theorem prime_1475273053 : Nat.Prime 1475273053 := by
  apply pocklington_prime 31 1475273053 3 23364 [(271, 1), (233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_271
    · exact prime_233
  · decide +kernel
  · decide +kernel

private theorem prime_1929040363 : Nat.Prime 1929040363 := by
  apply pocklington_prime 31 1929040363 2 666 [(26573, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_26573
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_3443001851 : Nat.Prime 3443001851 := by
  apply pocklington_prime 32 3443001851 2 4150 [(829639, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_829639
  · decide +kernel
  · decide +kernel

private theorem prime_8969090219 : Nat.Prime 8969090219 := by
  apply pocklington_prime 34 8969090219 2 902 [(9943559, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_9943559
  · decide +kernel
  · decide +kernel

private theorem prime_22486034693 : Nat.Prime 22486034693 := by
  apply pocklington_prime 35 22486034693 2 44 [(30367, 1), (16829, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_30367
    · exact prime_16829
  · decide +kernel
  · decide +kernel

private theorem prime_23559717481 : Nat.Prime 23559717481 := by
  apply pocklington_prime 35 23559717481 2 1560 [(4007, 1), (3769, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4007
    · exact prime_3769
  · decide +kernel
  · decide +kernel

private theorem prime_41534414521 : Nat.Prime 41534414521 := by
  apply pocklington_prime 36 41534414521 2 120 [(346120121, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_346120121
  · decide +kernel
  · decide +kernel

private theorem prime_71667177679 : Nat.Prime 71667177679 := by
  apply pocklington_prime 37 71667177679 2 918 [(78068821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_78068821
  · decide +kernel
  · decide +kernel

private theorem prime_226993790701 : Nat.Prime 226993790701 := by
  apply pocklington_prime 38 226993790701 3 317700 [(881, 1), (811, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_881
    · exact prime_811
  · decide +kernel
  · decide +kernel

private theorem prime_273883482277 : Nat.Prime 273883482277 := by
  apply pocklington_prime 38 273883482277 3 3252 [(74597, 1), (1129, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_74597
    · exact prime_1129
  · decide +kernel
  · decide +kernel

private theorem prime_441396273397 : Nat.Prime 441396273397 := by
  apply pocklington_prime 39 441396273397 2 156 [(156419, 1), (18089, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_156419
    · exact prime_18089
  · decide +kernel
  · decide +kernel

private theorem prime_7397580205759 : Nat.Prime 7397580205759 := by
  apply pocklington_prime 43 7397580205759 2 2505486 [(2952553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_2952553
  · decide +kernel
  · decide +kernel

private theorem prime_15886294883461 : Nat.Prime 15886294883461 := by
  apply pocklington_prime 44 15886294883461 3 441180 [(157243, 1), (229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157243
    · exact prime_229
  · decide +kernel
  · decide +kernel

private theorem prime_18122183921209 : Nat.Prime 18122183921209 := by
  apply pocklington_prime 45 18122183921209 2 37608 [(95401, 1), (5051, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_95401
    · exact prime_5051
  · decide +kernel
  · decide +kernel

private theorem prime_34077262717499 : Nat.Prime 34077262717499 := by
  apply pocklington_prime 45 34077262717499 2 2002 [(374653, 1), (45433, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_374653
    · exact prime_45433
  · decide +kernel
  · decide +kernel

private theorem prime_108171027351943 : Nat.Prime 108171027351943 := by
  apply pocklington_prime 47 108171027351943 2 4614 [(7540717, 1), (3109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7540717
    · exact prime_3109
  · decide +kernel
  · decide +kernel

private theorem prime_542001953102221 : Nat.Prime 542001953102221 := by
  apply pocklington_prime 49 542001953102221 2 826020 [(656160811, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_656160811
  · decide +kernel
  · decide +kernel

private theorem prime_720991576988833 : Nat.Prime 720991576988833 := by
  apply pocklington_prime 50 720991576988833 2 3552 [(4760251, 1), (42641, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4760251
    · exact prime_42641
  · decide +kernel
  · decide +kernel

private theorem prime_762825439215277 : Nat.Prime 762825439215277 := by
  apply pocklington_prime 50 762825439215277 2 10644 [(71667177679, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_71667177679
  · decide +kernel
  · decide +kernel

private theorem prime_1547201992872559 : Nat.Prime 1547201992872559 := by
  apply pocklington_prime 51 1547201992872559 2 3102 [(2603879, 1), (191551, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2603879
    · exact prime_191551
  · decide +kernel
  · decide +kernel

private theorem prime_2486873948884993 : Nat.Prime 2486873948884993 := by
  apply pocklington_prime 52 2486873948884993 5 2070711 [(293207, 1), (2, 12)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_293207
    · exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_7205335012886149 : Nat.Prime 7205335012886149 := by
  apply pocklington_prime 53 7205335012886149 2 320436 [(22486034693, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_22486034693
  · decide +kernel
  · decide +kernel

private theorem prime_11288891589603037 : Nat.Prime 11288891589603037 := by
  apply pocklington_prime 54 11288891589603037 2 1258644 [(8969090219, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_8969090219
  · decide +kernel
  · decide +kernel

private theorem prime_30389573321642539 : Nat.Prime 30389573321642539 := by
  apply pocklington_prime 55 30389573321642539 2 15753726 [(1929040363, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_1929040363
  · decide +kernel
  · decide +kernel

private theorem prime_120375361925202961 : Nat.Prime 120375361925202961 := by
  apply pocklington_prime 57 120375361925202961 3 805680 [(184227377, 1), (811, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_184227377
    · exact prime_811
  · decide +kernel
  · decide +kernel

private theorem prime_2566974179920624709 : Nat.Prime 2566974179920624709 := by
  apply pocklington_prime 62 2566974179920624709 2 108956068 [(23559717481, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_23559717481
  · decide +kernel
  · decide +kernel

private theorem prime_3426815593058336641 : Nat.Prime 3426815593058336641 := by
  apply pocklington_prime 62 3426815593058336641 2 27377280 [(670409, 1), (186707, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_670409
    · exact prime_186707
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_19947857575708496323 : Nat.Prime 19947857575708496323 :=
  ECPP.compact_sound 19947857575708496323 0 4584745982352414578 14843860863781247820 441396273397 prime_441396273397 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_29283483553686340369 : Nat.Prime 29283483553686340369 :=
  ECPP.compact_sound 29283483553686340369 0 3574794870704675342 2866984379646640900 41534414521 prime_41534414521 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_50345392220427255109 : Nat.Prime 50345392220427255109 :=
  ECPP.compact_sound 50345392220427255109 0 31263327607367241925 27767404184015548347 108171027351943 prime_108171027351943 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_114159555907577084167 : Nat.Prime 114159555907577084167 :=
  ECPP.compact_sound 114159555907577084167 0 1473895518406852883 3279677819511988084 18122183921209 prime_18122183921209 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_149668116451623254179 : Nat.Prime 149668116451623254179 :=
  ECPP.compact_sound 149668116451623254179 0 103800894120198940187 49835904901634879675 7397580205759 prime_7397580205759 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_497558450266283867311 : Nat.Prime 497558450266283867311 :=
  ECPP.compact_sound 497558450266283867311 0 113147622273101197393 112492271595674798486 720991576988833 prime_720991576988833 (by decide +kernel)

private theorem prime_672373972480294059133 : Nat.Prime 672373972480294059133 := by
  apply pocklington_prime 70 672373972480294059133 2 19730868 [(34077262717499, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst x
    exact prime_34077262717499
  · decide +kernel
  · decide +kernel

private theorem prime_1178063188140768549097 : Nat.Prime 1178063188140768549097 := by
  apply pocklington_prime 70 1178063188140768549097 3 19833816 [(158432177, 1), (374903, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_158432177
    · exact prime_374903
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_17819441083872759141593 : Nat.Prime 17819441083872759141593 :=
  ECPP.compact_sound 17819441083872759141593 1 5319709858696081721067 12495055666623396864850 3426815593058336641 prime_3426815593058336641 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_68017244047959760246039 : Nat.Prime 68017244047959760246039 :=
  ECPP.compact_sound 68017244047959760246039 0 22072835596578727705227 7701460703777747694134 30389573321642539 prime_30389573321642539 (by decide +kernel)

private theorem prime_83478798429270328887973 : Nat.Prime 83478798429270328887973 := by
  apply pocklington_prime 77 83478798429270328887973 3 285828036 [(3443001851, 1), (84827, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3443001851
    · exact prime_84827
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4722036897464911301968423 : Nat.Prime 4722036897464911301968423 :=
  ECPP.compact_sound 4722036897464911301968423 0 2933408528102974735709931 4177444927956232788458770 19947857575708496323 prime_19947857575708496323 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_9685551881483282892363967 : Nat.Prime 9685551881483282892363967 :=
  ECPP.compact_sound 9685551881483282892363967 0 2218921266638108955301301 6522206118602806525174393 542001953102221 prime_542001953102221 (by decide +kernel)

private theorem prime_198779717698841035284255913 : Nat.Prime 198779717698841035284255913 := by
  apply pocklington_prime 88 198779717698841035284255913 3 14897522568 [(251847529, 1), (52981021, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_251847529
    · exact prime_52981021
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_248158229157525255107343781 : Nat.Prime 248158229157525255107343781 :=
  ECPP.compact_sound 248158229157525255107343781 0 151154507675965363850180454 231100670703118435253386108 762825439215277 prime_762825439215277 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2573568463042754424018854197 : Nat.Prime 2573568463042754424018854197 :=
  ECPP.compact_sound 2573568463042754424018854197 0 1234044885370818247039399542 18323614724987038727095625 68017244047959760246039 prime_68017244047959760246039 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5285748520741386282105949513 : Nat.Prime 5285748520741386282105949513 :=
  ECPP.compact_sound 5285748520741386282105949513 0 3814687718259012290138951689 212800765825521663348279659 7205335012886149 prime_7205335012886149 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_25271051903362933163955058177 : Nat.Prime 25271051903362933163955058177 :=
  ECPP.compact_sound 25271051903362933163955058177 0 9970621103561417604825882082 24366060761923571569148975501 497558450266283867311 prime_497558450266283867311 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_25961010463286742921124111159 : Nat.Prime 25961010463286742921124111159 :=
  ECPP.compact_sound 25961010463286742921124111159 0 14468651553188705962990247517 4421793495735539931855102737 149668116451623254179 prime_149668116451623254179 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_73044219855003574103778189733 : Nat.Prime 73044219855003574103778189733 :=
  ECPP.compact_sound 73044219855003574103778189733 0 22654817405998756974420387787 18386678625755643787968205819 11288891589603037 prime_11288891589603037 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_76530687504715737728660770417 : Nat.Prime 76530687504715737728660770417 :=
  ECPP.compact_sound 76530687504715737728660770417 0 64606162913264308343757549791 30863259178578110337405609290 1547201992872559 prime_1547201992872559 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_107322640329554593473993513469 : Nat.Prime 107322640329554593473993513469 :=
  ECPP.compact_sound 107322640329554593473993513469 0 91346844477453827486030117310 8713809333884471006989906639 50345392220427255109 prime_50345392220427255109 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_176897363323540912719528032581 : Nat.Prime 176897363323540912719528032581 :=
  ECPP.compact_sound 176897363323540912719528032581 0 15286825250693646893851682440 110062955143758401520797914550 25271051903362933163955058177 prime_25271051903362933163955058177 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_234600384698637477561602877781 : Nat.Prime 234600384698637477561602877781 :=
  ECPP.compact_sound 234600384698637477561602877781 0 93445248998439382065057350106 72757641838363125728784279675 29283483553686340369 prime_29283483553686340369 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1158487753586435540551945690969 : Nat.Prime 1158487753586435540551945690969 :=
  ECPP.compact_sound 1158487753586435540551945690969 0 638068550655037789830212973974 482169714109244879178519890720 114159555907577084167 prime_114159555907577084167 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_643010836414621583315527006373441 : Nat.Prime 643010836414621583315527006373441 :=
  ECPP.compact_sound 643010836414621583315527006373441 105479322922299472408075672386177 293342810348440130617333489995824 614542353027771181557484230026559 76530687504715737728660770417 prime_76530687504715737728660770417 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_666687483515814169594935465195553 : Nat.Prime 666687483515814169594935465195553 :=
  ECPP.compact_sound 666687483515814169594935465195553 511160321883519943855533127020135 539000206046110128375532881823971 507719503929414437853946607864750 2566974179920624709 prime_2566974179920624709 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1021282245376041456426650221313413 : Nat.Prime 1021282245376041456426650221313413 :=
  ECPP.compact_sound 1021282245376041456426650221313413 0 895815799907814195954576975167987 800487914185368787900386373226281 107322640329554593473993513469 prime_107322640329554593473993513469 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3289442560996579110116846277927473 : Nat.Prime 3289442560996579110116846277927473 :=
  ECPP.compact_sound 3289442560996579110116846277927473 2187234084891521652029540198509962 728630909946743530615378509520691 768778524572380318874885488288709 2573568463042754424018854197 prime_2573568463042754424018854197 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_30032636523974755250603221836265963 : Nat.Prime 30032636523974755250603221836265963 :=
  ECPP.compact_sound 30032636523974755250603221836265963 0 10979384053544935152493148640386474 21177490075839720636502107173921942 1158487753586435540551945690969 prime_1158487753586435540551945690969 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_32136059508171060258827118181251559 : Nat.Prime 32136059508171060258827118181251559 :=
  ECPP.compact_sound 32136059508171060258827118181251559 32136059508171060258824765321411047 20784404643261897852289762086860014 4914379818059833956734490794857944 176897363323540912719528032581 prime_176897363323540912719528032581 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_45639749603041222275496057558874983 : Nat.Prime 45639749603041222275496057558874983 :=
  ECPP.compact_sound 45639749603041222275496057558874983 0 15958728167026324855915047655632626 33734457696594028955394166297776406 4722036897464911301968423 prime_4722036897464911301968423 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_104167755499168696693743867494211841 : Nat.Prime 104167755499168696693743867494211841 :=
  ECPP.compact_sound 104167755499168696693743867494211841 57523128782975857532315932932684093 25586098357996338034580301588499925 57132336020400393268454293392865471 643010836414621583315527006373441 prime_643010836414621583315527006373441 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_353035179729919749400355375354824489 : Nat.Prime 353035179729919749400355375354824489 :=
  ECPP.compact_sound 353035179729919749400355375354824489 12611600015863880930070687753760501 23746720084709280507831120801299830 790685817478330056161605833125319 17819441083872759141593 prime_17819441083872759141593 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1661993671243438017256281256149910093 : Nat.Prime 1661993671243438017256281256149910093 :=
  ECPP.compact_sound 1661993671243438017256281256149910093 0 1245385850831121816485928583743368720 505317725710763598614523004525313201 25961010463286742921124111159 prime_25961010463286742921124111159 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11811951218548871673638976031338702013 : Nat.Prime 11811951218548871673638976031338702013 :=
  ECPP.compact_sound 11811951218548871673638976031338702013 0 8608277343921274519771376816160899995 3367563050027384608028561598344732100 248158229157525255107343781 prime_248158229157525255107343781 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_231243832409270186795599752488840499031 : Nat.Prime 231243832409270186795599752488840499031 :=
  ECPP.compact_sound 231243832409270186795599752488840499031 0 204194522271358722018673011725160781913 203080279356612184707698906609515343663 1021282245376041456426650221313413 prime_1021282245376041456426650221313413 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3477396520339709531699943780276325113101 : Nat.Prime 3477396520339709531699943780276325113101 :=
  ECPP.compact_sound 3477396520339709531699943780276325113101 3300023597072201177574638784651790807891 3236886092467721846468225471192835750436 492349970700875515923027596398188385279 353035179729919749400355375354824489 prime_353035179729919749400355375354824489 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4713405292661216398984672353497652737173 : Nat.Prime 4713405292661216398984672353497652737173 :=
  ECPP.compact_sound 4713405292661216398984672353497652737173 0 1686122968270334746952268214660348885784 4114188554725321173475949360343299623212 234600384698637477561602877781 prime_234600384698637477561602877781 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6621004114662793156854299712360059006809 : Nat.Prime 6621004114662793156854299712360059006809 :=
  ECPP.compact_sound 6621004114662793156854299712360059006809 0 5751411392950856446350167889323963394149 4214571280980714677681346417264287882769 45639749603041222275496057558874983 prime_45639749603041222275496057558874983 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_40528490766147238500527375503080010571287 : Nat.Prime 40528490766147238500527375503080010571287 :=
  ECPP.compact_sound 40528490766147238500527375503080010571287 0 5268645395962748445660346337943697028704 32655608055708546070636384209353691498571 672373972480294059133 prime_672373972480294059133 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_155993516049715935315734115302975044254349 : Nat.Prime 155993516049715935315734115302975044254349 :=
  ECPP.compact_sound 155993516049715935315734115302975044254349 0 131694872131638353020763616083943553832872 88473050503608315713701731132679160146380 9685551881483282892363967 prime_9685551881483282892363967 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3129998118649687702129603015245424605708646849 : Nat.Prime 3129998118649687702129603015245424605708646849 :=
  ECPP.compact_sound 3129998118649687702129603015245424605708646849 0 33661782169377168609024649216804795828738573 399589899077112569057295233105093101046863989 231243832409270186795599752488840499031 prime_231243832409270186795599752488840499031 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_5245343984761542677712745008913438167629651497 : Nat.Prime 5245343984761542677712745008913438167629651497 :=
  ECPP.compact_sound 5245343984761542677712745008913438167629651497 0 1023677079923741449491994339312939214472875876 4974999264210409841152695206530438710019308259 666687483515814169594935465195553 prime_666687483515814169594935465195553 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_24971514278697604158665345770260534864561276517 : Nat.Prime 24971514278697604158665345770260534864561276517 :=
  ECPP.compact_sound 24971514278697604158665345770260534864561276517 24971514278697604158665345770260534864561276516 15101783499437322986163261727899342222568842665 18406151556378485765462838484013347715549969203 6621004114662793156854299712360059006809 prime_6621004114662793156854299712360059006809 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_28793157186709248454180625679688331870450622977 : Nat.Prime 28793157186709248454180625679688331870450622977 :=
  ECPP.compact_sound 28793157186709248454180625679688331870450622977 18530628218338486324195793772214988216499779656 10353237242744743133367365060879693613660951204 28485907947397437435486971344420717751417764247 3289442560996579110116846277927473 prime_3289442560996579110116846277927473 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_64557508713469807029582526886444077496627720497 : Nat.Prime 64557508713469807029582526886444077496627720497 :=
  ECPP.compact_sound 64557508713469807029582526886444077496627720497 0 41340758897712818041234167407622919395231163263 56339091348701245007808242727536836914307461815 40528490766147238500527375503080010571287 prime_40528490766147238500527375503080010571287 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_30890770571344886987883894554901941225284859774551 : Nat.Prime 30890770571344886987883894554901941225284859774551 :=
  ECPP.compact_sound 30890770571344886987883894554901941225284859774551 30890770571344886987883894554899592947329300350551 26912038311244939053220227707372062302064062629256 11692905872255279378315869546477939602275398255705 30032636523974755250603221836265963 prime_30032636523974755250603221836265963 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_114392796279603641193508743247844319419889421851361 : Nat.Prime 114392796279603641193508743247844319419889421851361 :=
  ECPP.compact_sound 114392796279603641193508743247844319419889421851361 0 9915981883857786257700123656254498140586038645093 28240130671725008794466373900157252636287322993501 32136059508171060258827118181251559 prime_32136059508171060258827118181251559 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_37954803868535177303255266742573560043645904853629121 : Nat.Prime 37954803868535177303255266742573560043645904853629121 :=
  ECPP.compact_sound 37954803868535177303255266742573560043645904853629121 0 1067687467500485085976019461496976215910630531115853 8232225572676357971664049044821729730012938329251408 24971514278697604158665345770260534864561276517 prime_24971514278697604158665345770260534864561276517 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_87196484529050026572597555340693547291990562243571717 : Nat.Prime 87196484529050026572597555340693547291990562243571717 :=
  ECPP.compact_sound 87196484529050026572597555340693547291990562243571717 0 3863408567385270893249309927963568837445148499329980 47309500176435942019644638842917583126155251630333459 5245343984761542677712745008913438167629651497 prime_5245343984761542677712745008913438167629651497 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3188203524956954893473442408234060605762611996166640231 : Nat.Prime 3188203524956954893473442408234060605762611996166640231 :=
  ECPP.compact_sound 3188203524956954893473442408234060605762611996166640231 0 1816247239118301860409226718133093645833352032000042559 2561052581138702924931963624935644426502159071949171874 37954803868535177303255266742573560043645904853629121 prime_37954803868535177303255266742573560043645904853629121 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7900626095422545589371272784733264086865508685709727149 : Nat.Prime 7900626095422545589371272784733264086865508685709727149 :=
  ECPP.compact_sound 7900626095422545589371272784733264086865508685709727149 7797266637324067785008509260060397993613260163544910750 1638074441863914346595005414275491308607412213894986524 7890691858901169238659714705372890849082158958785209054 28793157186709248454180625679688331870450622977 prime_28793157186709248454180625679688331870450622977 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_196139060039548352045648597098312094603210003328621160921 : Nat.Prime 196139060039548352045648597098312094603210003328621160921 :=
  ECPP.compact_sound 196139060039548352045648597098312094603210003328621160921 196139060039548352045648597098312094603210003328569493046 125403853705046554398567743740832637736501831257772168016 113121034740902836758221266528551548993279978121121258436 3129998118649687702129603015245424605708646849 prime_3129998118649687702129603015245424605708646849 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1065366647975933224663996931163413257914344234914315989977 : Nat.Prime 1065366647975933224663996931163413257914344234914315989977 :=
  ECPP.compact_sound 1065366647975933224663996931163413257914344234914315989977 525686553548850378152300567997939844482564748925622503826 163883881249740855397072040427099242105504938465184654291 62532900117344652468719576022919511283617362332728697080 87196484529050026572597555340693547291990562243571717 prime_87196484529050026572597555340693547291990562243571717 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_323989678752870207586643795877604144027193577863665288804459 : Nat.Prime 323989678752870207586643795877604144027193577863665288804459 :=
  ECPP.compact_sound 323989678752870207586643795877604144027193577863665288804459 323989678752870207586643589099925035699164877669646075492459 253553363296249728971172023759153949475137053950196102559998 92712779008761680549046978225650071592801104139094778390673 30890770571344886987883894554901941225284859774551 prime_30890770571344886987883894554901941225284859774551 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_390781766111620611877257543489171039548145908749611299364935497 : Nat.Prime 390781766111620611877257543489171039548145908749611299364935497 :=
  ECPP.compact_sound 390781766111620611877257543489171039548145908749611299364935497 0 230002730577747365190070604420626417452001257820654784833128167 65795188651173009511371908916966167933506860511213806048753950 3188203524956954893473442408234060605762611996166640231 prime_3188203524956954893473442408234060605762611996166640231 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3621880618778336050611090994115722339145625807480343716573851461 : Nat.Prime 3621880618778336050611090994115722339145625807480343716573851461 :=
  ECPP.compact_sound 3621880618778336050611090994115722339145625807480343716573851461 0 195302732378723298038374340752403898396304500349610068045619084 2115270709991900944360776775238514213750758974080985811750161353 323989678752870207586643795877604144027193577863665288804459 prime_323989678752870207586643795877604144027193577863665288804459 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4178809041117880436875504420853940328658848857682181695253914603 : Nat.Prime 4178809041117880436875504420853940328658848857682181695253914603 :=
  ECPP.compact_sound 4178809041117880436875504420853940328658848857682181695253914603 0 1057446435091069096555864461191842998585220366926039311238892883 1030243088936161957241540677192678513688974608203879352402589016 114392796279603641193508743247844319419889421851361 prime_114392796279603641193508743247844319419889421851361 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_170228389082581794378721276723439050968453601390190371233448552591 : Nat.Prime 170228389082581794378721276723439050968453601390190371233448552591 :=
  ECPP.compact_sound 170228389082581794378721276723439050968453601390190371233448552591 170228389082581794378721276723439050968453601390190368880588712079 151053282876173551414267179812852764239157996658444707996969815928 2220637297086973586767052552047406973829336566276485071832602149 3621880618778336050611090994115722339145625807480343716573851461 prime_3621880618778336050611090994115722339145625807480343716573851461 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_63978875222506427608716802091258437885650976672667287118359990904341338361 : Nat.Prime 63978875222506427608716802091258437885650976672667287118359990904341338361 :=
  ECPP.compact_sound 63978875222506427608716802091258437885650976672667287118359990904341338361 0 14745043861205976731817888655540935773053795583945066410125843804369631445 2245721916813625122835568185020424491938217728246664457959401757459225464 4178809041117880436875504420853940328658848857682181695253914603 prime_4178809041117880436875504420853940328658848857682181695253914603 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_301851717272961572311815868836354835913147726802908244166365565625949797893 : Nat.Prime 301851717272961572311815868836354835913147726802908244166365565625949797893 :=
  ECPP.compact_sound 301851717272961572311815868836354835913147726802908244166365565625949797893 0 245723581419991512457106865657725181711894519986321854442720925532818755074 140432431108578673220195606770561495170345426747180899572250795972306959933 390781766111620611877257543489171039548145908749611299364935497 prime_390781766111620611877257543489171039548145908749611299364935497 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3651330661179901464670723156165029385925638706378421332986204196257207540849 : Nat.Prime 3651330661179901464670723156165029385925638706378421332986204196257207540849 :=
  ECPP.compact_sound 3651330661179901464670723156165029385925638706378421332986204196257207540849 3651330661179901464670723156165029385925638706378421332986204196257057012849 150970749240375981381024232118148920501053617990984790602746184806992076585 3535916010656104209124604076172789900724720576263371293817945601789898023117 1065366647975933224663996931163413257914344234914315989977 prime_1065366647975933224663996931163413257914344234914315989977 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_7778262174697629363453785911921127017017123583828869656300351035087381155797 : Nat.Prime 7778262174697629363453785911921127017017123583828869656300351035087381155797 :=
  ECPP.compact_sound 7778262174697629363453785911921127017017123583828869656300351035087381155797 87112285931760246646623899502532662132737 3938134609655410688065914469688556285149552529016621816967672652596013945094 569794650968440245118850481268609756733582494351453937550923028049529628355 196139060039548352045648597098312094603210003328621160921 prime_196139060039548352045648597098312094603210003328621160921 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_297901009393635872672923233392665684685380804639428982469745380405095345528589 : Nat.Prime 297901009393635872672923233392665684685380804639428982469745380405095345528589 :=
  ECPP.compact_sound 297901009393635872672923233392665684685380804639428982469745380405095345528589 169470334240352238904864684944012764378282732753751146413923687243758701848544 197334258489310676029854477678350265587496037923234768088861754880944858059398 72879143251291386867212653948512894115412877582737957712805179743334414001913 170228389082581794378721276723439050968453601390190371233448552591 prime_170228389082581794378721276723439050968453601390190371233448552591 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2013810823500978499268961057734420028473168961776331656036034701098876988943652109 : Nat.Prime 2013810823500978499268961057734420028473168961776331656036034701098876988943652109 :=
  ECPP.compact_sound 2013810823500978499268961057734420028473168961776331656036034701098876988943652109 2013810823500978499268961057734420028473168961776331656036034701098876988943652108 557493261188462138870985276087317846818589108022515079089425153962155315960937782 1356892163941695677937462552839956840902250441896905111676588466751494142428838494 297901009393635872672923233392665684685380804639428982469745380405095345528589 prime_297901009393635872672923233392665684685380804639428982469745380405095345528589 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2169250722399176041511041797052354664174605840737370865020749153616008219991665056821 : Nat.Prime 2169250722399176041511041797052354664174605840737370865020749153616008219991665056821 :=
  ECPP.compact_sound 2169250722399176041511041797052354664174605840737370865020749153616008219991665056821 0 1036000615558135287142448003158162772472046262096504678891654068841829358646639594328 507376716617013672319588531422300776490843855324511881842270621211953590169157451561 3651330661179901464670723156165029385925638706378421332986204196257207540849 prime_3651330661179901464670723156165029385925638706378421332986204196257207540849 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_12195638347121925791572828165639647692433513909340404364855372497872028557018866867301 : Nat.Prime 12195638347121925791572828165639647692433513909340404364855372497872028557018866867301 :=
  ECPP.compact_sound 12195638347121925791572828165639647692433513909340404364855372497872028557018866867301 12195638347121925791572828165639647692433513909340404364855372497872028557018866867300 1257357267373871566307422386504946586391498931534100400541425809113783150662626954546 10066858881468795083417800074790451204846555739199461997245543693288878404891542191646 2013810823500978499268961057734420028473168961776331656036034701098876988943652109 prime_2013810823500978499268961057734420028473168961776331656036034701098876988943652109 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_360639930171782340283391949523959522238457740169949706609557721750701583711464949472143 : Nat.Prime 360639930171782340283391949523959522238457740169949706609557721750701583711464949472143 :=
  ECPP.compact_sound 360639930171782340283391949523959522238457740169949706609557721750701583711464949472143 360639930171782340283391949523959522238457740169949706609557721750701583711464897804268 221313223632460653668871771416151110547308619673354357826917241158020521859061930438400 304327646842489834724966632724241887345152595709013148397599910546809053275089514770721 301851717272961572311815868836354835913147726802908244166365565625949797893 prime_301851717272961572311815868836354835913147726802908244166365565625949797893 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11540477765497034889068542384766704711630647898057552288557051288530426873587360766137229 : Nat.Prime 11540477765497034889068542384766704711630647898057552288557051288530426873587360766137229 :=
  ECPP.compact_sound 11540477765497034889068542384766704711630647898057552288557051288530426873587360766137229 11540477765497034889068542384766704711630647898057552288557051288530426873587360714469354 4565869851583970881354528544303865739005110597413257937147333502463395962111473051825285 8486626239683487186467190878389097016352143752898596037692713989801547021069187826133561 360639930171782340283391949523959522238457740169949706609557721750701583711464949472143 prime_360639930171782340283391949523959522238457740169949706609557721750701583711464949472143 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4336134823042506471342135908636845457749351005216470964965222265928286224252445666974042507 : Nat.Prime 4336134823042506471342135908636845457749351005216470964965222265928286224252445666974042507 :=
  ECPP.compact_sound 4336134823042506471342135908636845457749351005216470964965222265928286224252445666974042507 3301689640854727750199735015448939729173111487607607450389727185615170998527482246675193042 620951705110143083299150372920321012342648580478103445742925132992819470420079239173704788 4146021138659279481114462084169582619619484370204831396352041558332503263591013742859189632 12195638347121925791572828165639647692433513909340404364855372497872028557018866867301 prime_12195638347121925791572828165639647692433513909340404364855372497872028557018866867301 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_52882598385783216083142650377465970738855872994612002620148718852351274030780161994065208523094113 : Nat.Prime 52882598385783216083142650377465970738855872994612002620148718852351274030780161994065208523094113 :=
  ECPP.compact_sound 52882598385783216083142650377465970738855872994612002620148718852351274030780161994065208523094113 0 52086682474857191480351506818000040877111572209807954524109219715388026655355747002668697537722171 41164587481878323958490073366699579271274699525264878458338005678168608277354209703435551614042282 4336134823042506471342135908636845457749351005216470964965222265928286224252445666974042507 prime_4336134823042506471342135908636845457749351005216470964965222265928286224252445666974042507 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_11808842867340549501014003257239283663898733007315844972381165357443189417057376463326004741295190212751 : Nat.Prime 11808842867340549501014003257239283663898733007315844972381165357443189417057376463326004741295190212751 :=
  ECPP.compact_sound 11808842867340549501014003257239283663898733007315844972381165357443189417057376463326004741295190212751 11578445613715935402863276019258042104090943775442889799431765167737470732049639625082410868945051613315 4972981052036173681389773732456672168340625836676357969553498319482225779012827977849369241459831376137 2578428638449923916694909107680831605257333753532498429548138504938224751697456829071402273082752292593 52882598385783216083142650377465970738855872994612002620148718852351274030780161994065208523094113 prime_52882598385783216083142650377465970738855872994612002620148718852351274030780161994065208523094113 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_27017353207004356260680788197133999914291368450023840073737321138900537541213472767518693142266840791973 : Nat.Prime 27017353207004356260680788197133999914291368450023840073737321138900537541213472767518693142266840791973 :=
  ECPP.compact_sound 27017353207004356260680788197133999914291368450023840073737321138900537541213472767518693142266840791973 0 14948591650469941395688268463859256121653856781282461871153621854505928339791540327344085763096011422086 16651615673855487681089339313373761578885707589529840574598236010179280350493079925577832859880124199140 2169250722399176041511041797052354664174605840737370865020749153616008219991665056821 prime_2169250722399176041511041797052354664174605840737370865020749153616008219991665056821 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_485204646244591234085566275232329504460758685993978142504363104399188707858195108476390436718757915215003517 : Nat.Prime 485204646244591234085566275232329504460758685993978142504363104399188707858195108476390436718757915215003517 :=
  ECPP.compact_sound 485204646244591234085566275232329504460758685993978142504363104399188707858195108476390436718757915215003517 0 207418279314154730929800441806281314013040724065969893279362485498626787582209965149175246070093328435504141 116219735322008541850489175417353668529470009232319634481450907310988114792904692431045417481081273080629286 27017353207004356260680788197133999914291368450023840073737321138900537541213472767518693142266840791973 prime_27017353207004356260680788197133999914291368450023840073737321138900537541213472767518693142266840791973 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_3512984323382258453737853395388297122892440725387173162704669851471552473629503104132957306384192480773892763833 : Nat.Prime 3512984323382258453737853395388297122892440725387173162704669851471552473629503104132957306384192480773892763833 :=
  ECPP.compact_sound 3512984323382258453737853395388297122892440725387173162704669851471552473629503104132957306384192480773892763833 1454834283502542730568427924336264911420644765493809536362870485884551502283645664304509523424161336325882539946 3305242122272429996209585065436879460017606899316212531910568012228402221118729550959909281625547753690814096491 1258263464612770228496086452934727333083372613572282306652251649610123350212685281609710677297619916742135449696 11808842867340549501014003257239283663898733007315844972381165357443189417057376463326004741295190212751 prime_11808842867340549501014003257239283663898733007315844972381165357443189417057376463326004741295190212751 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_157344103502781023754203773997440741024552669728871207964560206642219412665625743313692500663402641208870327612627 : Nat.Prime 157344103502781023754203773997440741024552669728871207964560206642219412665625743313692500663402641208870327612627 :=
  ECPP.compact_sound 157344103502781023754203773997440741024552669728871207964560206642219412665625743313692500663402641208870327612627 157344103502781023754203773997440741024552669728871207964560206642219412665625536536013392335373941014851114300627 3337320613893298283190993840493370567732977490551856427152477114686251272519502127750565486956963475662403088877 117152182187963314095661798222313320888124510557051012393993940691397407404687371323493879853417616851742011937379 485204646244591234085566275232329504460758685993978142504363104399188707858195108476390436718757915215003517 prime_485204646244591234085566275232329504460758685993978142504363104399188707858195108476390436718757915215003517 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_2273152218282627866925272997702375061947146349244283939284061028677658221606904609045116706002419404520310721032715325751 : Nat.Prime 2273152218282627866925272997702375061947146349244283939284061028677658221606904609045116706002419404520310721032715325751 :=
  ECPP.compact_sound 2273152218282627866925272997702375061947146349244283939284061028677658221606904609045116706002419404520310721032715325751 2273152218282627866925272997702375061947146349244283939284061028677658221606904609045116706002419404520310721032663657876 2176470258024343306711089628723593913871410729435123186667645874337405839917036695030486419802674148107898576834642973962 402743939301194487340644122172260195635147537817908880886782887962974458511315126378034409301781345456695953998881245066 3512984323382258453737853395388297122892440725387173162704669851471552473629503104132957306384192480773892763833 prime_3512984323382258453737853395388297122892440725387173162704669851471552473629503104132957306384192480773892763833 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_4546304436565255733850545995404750123894292698488567878568124749312924996965686915349126894554315077771567873490079031383 : Nat.Prime 4546304436565255733850545995404750123894292698488567878568124749312924996965686915349126894554315077771567873490079031383 :=
  ECPP.compact_sound 4546304436565255733850545995404750123894292698488567878568124749312924996965686915349126894554315077771567873490079031383 2911000267537950919161219855093627989024863190039861733162693376159979137801116888195821750641929740644570852491784449768 2881911301979332973012122019187245644916569790665106121732579815402585778924012563021781111939847317564940916266398657388 4384605275831747605651338795832812344243984883928651862566467387231925576862654507929277409094211101339621402158472940897 2273152218282627866925272997702375061947146349244283939284061028677658221606904609045116706002419404520310721032715325751 prime_2273152218282627866925272997702375061947146349244283939284061028677658221606904609045116706002419404520310721032715325751 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_37671891805017665268419695378326132376897004224399090666471312638975200181292405216163975888510097898098204848955328299099348143621 : Nat.Prime 37671891805017665268419695378326132376897004224399090666471312638975200181292405216163975888510097898098204848955328299099348143621 :=
  ECPP.compact_sound 37671891805017665268419695378326132376897004224399090666471312638975200181292405216163975888510097898098204848955328299099348143621 7066832228802345268908868480053347851883194760639548953932207853700731805098709093555435937137064737826780928800741655353827151814 10906615595924969968474987331330579538645189605239560489472480352397850067785983134841022231477676805009057555004811556535182342322 32233264058607059820717281246092357038451564166563247876401038167342707406230130725807067790593636720583240455365472336966841386077 157344103502781023754203773997440741024552669728871207964560206642219412665625743313692500663402641208870327612627 prime_157344103502781023754203773997440741024552669728871207964560206642219412665625743313692500663402641208870327612627 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_995027494938966560645826977034597701251707275622477155471852648217628344852009901646759174990770991191001730004634066735576123411071 : Nat.Prime 995027494938966560645826977034597701251707275622477155471852648217628344852009901646759174990770991191001730004634066735576123411071 :=
  ECPP.compact_sound 995027494938966560645826977034597701251707275622477155471852648217628344852009901646759174990770991191001730004634066735576123411071 0 560091279872331568506583872766923225000882963270784085734522262631375887804023099839355273000766279272172365367959920784221485672156 839277642397872682711035718691824293136294001351292668914025354669794289975960305455521399548504967132959047522249464637197799263519 4546304436565255733850545995404750123894292698488567878568124749312924996965686915349126894554315077771567873490079031383 prime_4546304436565255733850545995404750123894292698488567878568124749312924996965686915349126894554315077771567873490079031383 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_221891131371389543024019415878715287379130722463812405670223140552501343220388958158394386378266582734874283108387675612510192332200847 : Nat.Prime 221891131371389543024019415878715287379130722463812405670223140552501343220388958158394386378266582734874283108387675612510192332200847 :=
  ECPP.compact_sound 221891131371389543024019415878715287379130722463812405670223140552501343220388958158394386378266582734874283108387675612510192332200847 221891131371389543024019415878715287379130722463812405670223140552501343220388958158394386378266582528096604000059646912316173118888847 62564918262202598355390155153825472790356508376245390510989080606151667489589880785749433056372983747470055084540814734809901251274549 141099322997055113259758255211532954238148748581649818903966519401522033224150553936633454883206802457811442703836257197439435159113960 995027494938966560645826977034597701251707275622477155471852648217628344852009901646759174990770991191001730004634066735576123411071 prime_995027494938966560645826977034597701251707275622477155471852648217628344852009901646759174990770991191001730004634066735576123411071 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_328461224647949023475351324003625548194164979832535671520963374899190162630069844359568694383361858451962386038759298470169356579129023 : Nat.Prime 328461224647949023475351324003625548194164979832535671520963374899190162630069844359568694383361858451962386038759298470169356579129023 :=
  ECPP.compact_sound 328461224647949023475351324003625548194164979832535671520963374899190162630069844359568694383361858451962386038759298470169356579129023 234095637979729668156620378379015128930226707776061413289078018688511373994256654287715821385704636125412317896454394905676973021496364 160168132038295095235236768282159530984933080881240154594450635434068267974282661796375800116392084771032334808093853269669544360348439 174204210324835866109107853578334164962293223859674622280484188796248602573851704944425749056471885148758740027938158103737503791394512 37671891805017665268419695378326132376897004224399090666471312638975200181292405216163975888510097898098204848955328299099348143621 prime_37671891805017665268419695378326132376897004224399090666471312638975200181292405216163975888510097898098204848955328299099348143621 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_8539991840846674610359134424094264253048289475645927459545047747378901611377348196874622728843105262987346782422895068201510674090490841 : Nat.Prime 8539991840846674610359134424094264253048289475645927459545047747378901611377348196874622728843105262987346782422895068201510674090490841 :=
  ECPP.compact_sound 8539991840846674610359134424094264253048289475645927459545047747378901611377348196874622728843105262987346782422895068201510674090490841 1386636147816295390581503105105458053589862189982714759667323796718874795827780495055721018520537470340812129864683760900823436416598393 923778240858721313984335582136990827518365902655456267452080490093219938911331996907933189227457613642053740320671836206758441697299868 4917821676360316525828379663698738716167300982059575802769560490966315367336556030306251398531839654897436309288171679241165701392243724 328461224647949023475351324003625548194164979832535671520963374899190162630069844359568694383361858451962386038759298470169356579129023 prime_328461224647949023475351324003625548194164979832535671520963374899190162630069844359568694383361858451962386038759298470169356579129023 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_175580011451735460109933299571252741034944970247667654670385198664648228013053393705525594658668219890587899522999967307535756477561522840219 : Nat.Prime 175580011451735460109933299571252741034944970247667654670385198664648228013053393705525594658668219890587899522999967307535756477561522840219 :=
  ECPP.compact_sound 175580011451735460109933299571252741034944970247667654670385198664648228013053393705525594658668219890587899522999967307535756477561522840219 175580011451735460109933299571252741034944970247667654670385198664648228013053393705525594658668219890587692745320858979507056283542309528219 85547705436518016743046940497570297472657916712877370290430741454778990169313460638963582335672176713717220952641663784214002352908779152142 33218720587748416840951154270905649213920154858918954440926240046687067917651789131044181611535399452424218009826228019354687125391532013691 221891131371389543024019415878715287379130722463812405670223140552501343220388958158394386378266582734874283108387675612510192332200847 prime_221891131371389543024019415878715287379130722463812405670223140552501343220388958158394386378266582734874283108387675612510192332200847 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6133285500226628158366164597233715078311232728777294766605900571403569208383939413633992517839089714675472119280002212022013089182457093703547 : Nat.Prime 6133285500226628158366164597233715078311232728777294766605900571403569208383939413633992517839089714675472119280002212022013089182457093703547 :=
  ECPP.compact_sound 6133285500226628158366164597233715078311232728777294766605900571403569208383939413633992517839089714675472119280002212022013089182457093703547 3350565533309550161716717297771349949879334861400114661926737479861872657712541660207983633813109251874601276850485084531438542305338261337751 79843275292779702805703297906951853091105697125584623219258415423562120892073189120499085702940969699237137428105566321455375868443213688203 3910345201435150431042027092838373144841960728885761948227859469807766280741103314497681622510159931959181040736126072749739050512129178285012 8539991840846674610359134424094264253048289475645927459545047747378901611377348196874622728843105262987346782422895068201510674090490841 prime_8539991840846674610359134424094264253048289475645927459545047747378901611377348196874622728843105262987346782422895068201510674090490841 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_490423641883621414171116887359405091376844480225761266832574415590000797512337388050343816079371823409495043555823451739784453787430912618196457151 : Nat.Prime 490423641883621414171116887359405091376844480225761266832574415590000797512337388050343816079371823409495043555823451739784453787430912618196457151 :=
  ECPP.compact_sound 490423641883621414171116887359405091376844480225761266832574415590000797512337388050343816079371823409495043555823451739784453787430912618196457151 425205112755969854980602694826071235978219850454642142142023781320905458598682956480290525778416119702780319027148771761189470002789990431492011227 317230135689616008278099837175446296645226609253740349929643739082195133639665300694051368755854738821690498286452941837476688811580938221275936779 182708880521897747300130984178209738725088518091879441800668648556814435549347773837041186766955472346798488811605667501631798239099295233318177920 6133285500226628158366164597233715078311232728777294766605900571403569208383939413633992517839089714675472119280002212022013089182457093703547 prime_6133285500226628158366164597233715078311232728777294766605900571403569208383939413633992517839089714675472119280002212022013089182457093703547 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1638204032147885441702380850735010931698662495047588232932987416165899346500434332122314229739244487930831113226540519823303323829190780589100535682339 : Nat.Prime 1638204032147885441702380850735010931698662495047588232932987416165899346500434332122314229739244487930831113226540519823303323829190780589100535682339 :=
  ECPP.compact_sound 1638204032147885441702380850735010931698662495047588232932987416165899346500434332122314229739244487930831113226540519823303323829190780589100535682339 1638204032147885441702380850735010931698662495047588232932987416165899346500434332122314229739244487930831113226540519823303323829190780589097144587555 790259364216861870377676419603605220661242752473169102037399044752916856817421778863688509700306989370435608731980273081334805968186642241953642394675 956115619582202584148925799077146381408242311216697474337758809352528405784605715030746730953861801516377838697529613287630187139589346367758850627862 175580011451735460109933299571252741034944970247667654670385198664648228013053393705525594658668219890587899522999967307535756477561522840219 prime_175580011451735460109933299571252741034944970247667654670385198664648228013053393705525594658668219890587899522999967307535756477561522840219 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_1146742822503519809191666595514507652189063746533311763053091191316129542550339319248915316360886893181637792825719677119103463809786784018662233229295711 : Nat.Prime 1146742822503519809191666595514507652189063746533311763053091191316129542550339319248915316360886893181637792825719677119103463809786784018662233229295711 :=
  ECPP.compact_sound 1146742822503519809191666595514507652189063746533311763053091191316129542550339319248915316360886893181637792825719677119103463809786784018662233229295711 1146742822503519809191666595514507652189063746533311763053091191316129542550339319248915316360886893181637792825719677119103463809786784018659880369455199 559010864253158138669063330762869772660114485202065565382568132150876184751057620937546589567450274299758204910831701662423156171943206380050812005942900 1140563584484819825810928695187303299829712147298678730275170799764773507765016034970245900864640406713252966769204778777191291331321835932003036940467122 1638204032147885441702380850735010931698662495047588232932987416165899346500434332122314229739244487930831113226540519823303323829190780589100535682339 prime_1638204032147885441702380850735010931698662495047588232932987416165899346500434332122314229739244487930831113226540519823303323829190780589100535682339 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_460779437782393396611856219222078001212191684748497435222186303302902608660814492793402585465975234924150662804732760165784768263013682765262256963754035708331 : Nat.Prime 460779437782393396611856219222078001212191684748497435222186303302902608660814492793402585465975234924150662804732760165784768263013682765262256963754035708331 :=
  ECPP.compact_sound 460779437782393396611856219222078001212191684748497435222186303302902608660814492793402585465975234924150662804732760165784768263013682765262256963754035708331 460779437782393396611856219222078001212191684748497435222186303302902608660814492793402585465975234924150662804732760165784768263013682765262256961401175867819 447145230694962914555532175632222799113821077381538492797652807425366323352688584060440861342210867465846253251651049442165740048818679801690180857548281272422 382264996177802021018914740637376722301308251627189819413437407972507923471115042651765575065065109039197469962378924953161431285141617102656575340693372747010 490423641883621414171116887359405091376844480225761266832574415590000797512337388050343816079371823409495043555823451739784453787430912618196457151 prime_490423641883621414171116887359405091376844480225761266832574415590000797512337388050343816079371823409495043555823451739784453787430912618196457151 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_22031326776676641421386973176468055203455683208263996592476070383061360299101935602429458519863137026018322210217793127432084690694980767557826252199615170272432341217 : Nat.Prime 22031326776676641421386973176468055203455683208263996592476070383061360299101935602429458519863137026018322210217793127432084690694980767557826252199615170272432341217 :=
  ECPP.compact_sound 22031326776676641421386973176468055203455683208263996592476070383061360299101935602429458519863137026018322210217793127432084690694980767557826252199615170272432341217 22031326776676641421386973176468055203455683208263996592476070383061360299101935602429458519863137026018322210217793127432084690694980767557826187197903188215337173217 2170074403681397551237681116270197659238890486593185862574647337419124962793509826864791345105775277635586643843346638703473849264925947658091634361403870270318852816 4256338514484888152227330489689805719444364467808242727493652834936375968200479706087835600433496375239727180694813184012046223636896557407490957171237314861065571608 1146742822503519809191666595514507652189063746533311763053091191316129542550339319248915316360886893181637792825719677119103463809786784018662233229295711 prime_1146742822503519809191666595514507652189063746533311763053091191316129542550339319248915316360886893181637792825719677119103463809786784018662233229295711 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_6799462289105381811958397370533806473276917141516892476346112174113078445030933079170923892009760170559141572175886492263561578683757226219259438309340807593216668603377433 : Nat.Prime 6799462289105381811958397370533806473276917141516892476346112174113078445030933079170923892009760170559141572175886492263561578683757226219259438309340807593216668603377433 :=
  ECPP.compact_sound 6799462289105381811958397370533806473276917141516892476346112174113078445030933079170923892009760170559141572175886492263561578683757226219259438309340807593216668603377433 5076210767575196122898005593151641749377855046233148562592731957593647096838951280104903552627580031268047023608158872476727543690220177441833270320210558347504545175808287 4328779348485958643194025620749157129002349686869880022531169919464702546101139907981000103033639295320034369789695487549258131144548106625588751456093931006404757859459548 4234785533075769931240274254957202372653973661278016944867917639659479353585496355001668713953259086420845477970766291088306150159327804056629879425697313253884788807505353 22031326776676641421386973176468055203455683208263996592476070383061360299101935602429458519863137026018322210217793127432084690694980767557826252199615170272432341217 prime_22031326776676641421386973176468055203455683208263996592476070383061360299101935602429458519863137026018322210217793127432084690694980767557826252199615170272432341217 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_111829903021974853243659250292937222407683340844922032852728196030420833747174400761513273587924518942980586557266825262680257351846891930994227143187456122000657022185650841 : Nat.Prime 111829903021974853243659250292937222407683340844922032852728196030420833747174400761513273587924518942980586557266825262680257351846891930994227143187456122000657022185650841 :=
  ECPP.compact_sound 111829903021974853243659250292937222407683340844922032852728196030420833747174400761513273587924518942980586557266825262680257351846891930994227143187456122000657022185650841 111829903021974853243659250292937222407683340844922032852728196030420833747174400761513273587924518942980586557266825262680257351846891930994227143187456122000657022035122841 61440009069912045393443421043744755577856478656894911443216253138514685780144390249786699087579052701976051802538036592012703694812696760463984956401293704690717106454843389 106015235993866373794806777838627096094562650079977654111277923349377070937369841927061967575510660231897712967334104014592903801306480645265519512616429621559268615389395629 460779437782393396611856219222078001212191684748497435222186303302902608660814492793402585465975234924150662804732760165784768263013682765262256963754035708331 prime_460779437782393396611856219222078001212191684748497435222186303302902608660814492793402585465975234924150662804732760165784768263013682765262256963754035708331 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_13925298768087821950890797814853235657271126305826595791556837732583584655423350946142057805283487034008038485228818412542076625500804749957473556844694622175517248307365531841 : Nat.Prime 13925298768087821950890797814853235657271126305826595791556837732583584655423350946142057805283487034008038485228818412542076625500804749957473556844694622175517248307365531841 :=
  ECPP.compact_sound 13925298768087821950890797814853235657271126305826595791556837732583584655423350946142057805283487034008038485228818412542076625500804749957473556844694622175517248307365531841 1 1098519116363922802442835895799098653383155000955072392367031371155708047504531404982666508555940397118031489028815536938474884834214774575571815799767623014199720393470642169 5504104184514100202485721869227700108343413809672512491847554900751722151050648983830939546580355888362019160998728981753185173190524845925797944893268302485777142154119908801 6799462289105381811958397370533806473276917141516892476346112174113078445030933079170923892009760170559141572175886492263561578683757226219259438309340807593216668603377433 prime_6799462289105381811958397370533806473276917141516892476346112174113078445030933079170923892009760170559141572175886492263561578683757226219259438309340807593216668603377433 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_34667269936812204505534367590810538946381835661925830184345740769430458461624064236069122687695984199557804796650191990982994236209025591443577482819859885506040957915898024141 : Nat.Prime 34667269936812204505534367590810538946381835661925830184345740769430458461624064236069122687695984199557804796650191990982994236209025591443577482819859885506040957915898024141 :=
  ECPP.compact_sound 34667269936812204505534367590810538946381835661925830184345740769430458461624064236069122687695984199557804796650191990982994236209025591443577482819859885506040957915898024141 15022934379446620060407213461925709805873846829622249019264810344442418297576445372033771200560197802763995257051752695877676510405011403755597714011971721450259146339158391778 18156113714151274289749542928452784225181796157304077440430531573174613271265013805289602634955758890122307463029696740063721965838136531251063233418296165525920226625820709349 25020774876203716574977627766804157867746857678179572220834286762637663285827937340509558778158095286133614721774136901609655907318378443870227748772826055564746423764249327752 111829903021974853243659250292937222407683340844922032852728196030420833747174400761513273587924518942980586557266825262680257351846891930994227143187456122000657022185650841 prime_111829903021974853243659250292937222407683340844922032852728196030420833747174400761513273587924518942980586557266825262680257351846891930994227143187456122000657022185650841 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_76614666560354971957230952375691291071503856812856084707404087100441313200189181961712761621085876086904591909327336608995146159035326799894058707112069619848965552914636723162417 : Nat.Prime 76614666560354971957230952375691291071503856812856084707404087100441313200189181961712761621085876086904591909327336608995146159035326799894058707112069619848965552914636723162417 :=
  ECPP.compact_sound 76614666560354971957230952375691291071503856812856084707404087100441313200189181961712761621085876086904591909327336608995146159035326799894058707112069619848965552914636723162417 58215557199186516787956094099916816129606368752203252002991223997678511737891685935804433755687842270337259135014693763169838652387576578941859932938004966711811142943174831568742 32361355027399251858558752243455249259912147420416590339590863499518968720196448303124644632356688092781780183123145424959790104509265517955332533221136466540826151827990681503438 35374160548270608303447579802367690617543452878160366818052094130497380222611063259356184864812730123609747496676150176496973465222294199274707495732966646026291161848461997641556 34667269936812204505534367590810538946381835661925830184345740769430458461624064236069122687695984199557804796650191990982994236209025591443577482819859885506040957915898024141 prime_34667269936812204505534367590810538946381835661925830184345740769430458461624064236069122687695984199557804796650191990982994236209025591443577482819859885506040957915898024141 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_718520230741636896224704303445897679298513196594844242000869023915643195829379017299176341928681477111302415048672857553091321495043368886412536331859561341696232876039847621756575724683 : Nat.Prime 718520230741636896224704303445897679298513196594844242000869023915643195829379017299176341928681477111302415048672857553091321495043368886412536331859561341696232876039847621756575724683 :=
  ECPP.compact_sound 718520230741636896224704303445897679298513196594844242000869023915643195829379017299176341928681477111302415048672857553091321495043368886412536331859561341696232876039847621756575724683 501844068761171785403013669096930686934441711387116372061029781061827944209911129006674691652180454640467452158298449387659800325955815699792422342646824520990937012770871091125678432288 528962216936727833414835801215062967077697117475987389289700344152143920979379870619352165882245522133776793208825746732704537284314620545376457128298428268245591965768108866720630564204 340676446309053464249620595835495895885150805066230456849670707110958933211182022129964769794133273359837659618680271378705396065616346305146766011456093400157854479016045372179752641198 76614666560354971957230952375691291071503856812856084707404087100441313200189181961712761621085876086904591909327336608995146159035326799894058707112069619848965552914636723162417 prime_76614666560354971957230952375691291071503856812856084707404087100441313200189181961712761621085876086904591909327336608995146159035326799894058707112069619848965552914636723162417 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_102730429990285535237727097785177220697704924283147855500074248694339085923705464998349737487253334813259881762456624095338951381984777276022063861908526215163001230228379526441546333466495163 : Nat.Prime 102730429990285535237727097785177220697704924283147855500074248694339085923705464998349737487253334813259881762456624095338951381984777276022063861908526215163001230228379526441546333466495163 :=
  ECPP.compact_sound 102730429990285535237727097785177220697704924283147855500074248694339085923705464998349737487253334813259881762456624095338951381984777276022063861908526215163001230228379526441546333466495163 102730429990285535237727097785177220697704924283147855500074248694339085923705464998349737487253334813259881762456624095338951381984777276022063861908526215163001230228379526441543980606654651 14661963412659756930795743179628006731184893084302167852513237937094253875533652582941151679694113132081948964011084626371350614886356358009514228157577284223056490157308288693097140839838448 64127669870143151078472743239795068535152136050661889556083773514942632069442874268203600024519462823019587030997226193034480069103664430266427834565436169120050429400028422139987854826359624 718520230741636896224704303445897679298513196594844242000869023915643195829379017299176341928681477111302415048672857553091321495043368886412536331859561341696232876039847621756575724683 prime_718520230741636896224704303445897679298513196594844242000869023915643195829379017299176341928681477111302415048672857553091321495043368886412536331859561341696232876039847621756575724683 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_185200980960466898929081083707748500992732669628718989825556854506672783356053280422514929845695490070470756900502977127583715196721314064143933852941915359346662711963634676208704399499160030603963 : Nat.Prime 185200980960466898929081083707748500992732669628718989825556854506672783356053280422514929845695490070470756900502977127583715196721314064143933852941915359346662711963634676208704399499160030603963 :=
  ECPP.compact_sound 185200980960466898929081083707748500992732669628718989825556854506672783356053280422514929845695490070470756900502977127583715196721314064143933852941915359346662711963634676208704399499160030603963 172806100895154733560439100223727929179134454824757458823241583179411740082600162650978694402304622868289204109947072241209305390786147349368609589412588720709110356065592862951378233777141267031878 165499626689167153081190741884868110021354257855737244655099477556401842839995728652084954662409444043610244827667688097813459315935448757770923379510110134007617524524070294406168513837126293406494 89648944626416270850236211420820537226688090063002365950612500350923408749883068170300672873636282684399200405915592384109225435358911227223214441097390032859995673855699069283066521953928831330779 102730429990285535237727097785177220697704924283147855500074248694339085923705464998349737487253334813259881762456624095338951381984777276022063861908526215163001230228379526441546333466495163 prime_102730429990285535237727097785177220697704924283147855500074248694339085923705464998349737487253334813259881762456624095338951381984777276022063861908526215163001230228379526441546333466495163 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_277515335925116427034776195287294280055065232468502113899054796419796365583794818315519609201931635574595382700701802351450023822921285117969026227902105412630346556900920521121952688077318933450492251111 : Nat.Prime 277515335925116427034776195287294280055065232468502113899054796419796365583794818315519609201931635574595382700701802351450023822921285117969026227902105412630346556900920521121952688077318933450492251111 :=
  ECPP.compact_sound 277515335925116427034776195287294280055065232468502113899054796419796365583794818315519609201931635574595382700701802351450023822921285117969026227902105412630346556900920521121952688077318933450492251111 43389072030778072401554328421203300442127590104995237396775160632140969486820147894845811120357866662319076225698924021764872762237337975747965999557063643698175377983333082262738233837934411930627591567 55270705608510790258400042734325690488715650745628696327032905455252773308177270187086303326857632895496307183038071699736160483480558383843935877965201699816352823060725793926850349371649468248506376879 236928268688749270475500157068684518555610077951780777003458429578348540389057352323723474196400631924533931163158977438727922548195118321856513948042333720917616992171356371411204934819105218374433594687 185200980960466898929081083707748500992732669628718989825556854506672783356053280422514929845695490070470756900502977127583715196721314064143933852941915359346662711963634676208704399499160030603963 prime_185200980960466898929081083707748500992732669628718989825556854506672783356053280422514929845695490070470756900502977127583715196721314064143933852941915359346662711963634676208704399499160030603963 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_15896165026575477576877215316229145997369513696148331256797395244022418797105829337096277657204715088383125439918063422543409951237102942068819860260676497633146875891616555853511125730847494657961729155770494871 : Nat.Prime 15896165026575477576877215316229145997369513696148331256797395244022418797105829337096277657204715088383125439918063422543409951237102942068819860260676497633146875891616555853511125730847494657961729155770494871 :=
  ECPP.compact_sound 15896165026575477576877215316229145997369513696148331256797395244022418797105829337096277657204715088383125439918063422543409951237102942068819860260676497633146875891616555853511125730847494657961729155770494871 427365725456204052651390944349333955900271198151466301021406061448355108752823367531413986071933652639763110688030086265554514497635595666376372358115251231105705967964887743817852341281968546823586239744117811 4688679852650751217749427779673429599045419855411287468837598767398459199032257561601639757160146732541234506460715006543483602113180963480687159061946579985091812976106342481523803525998817343774486293805476769 7413994311357316343826491635394762541201244458858984796131135437313431638405213043537053111310969594438091774921861304663291118688895338423272633492812246262953385203243655625877996890534353491041069386397777434 277515335925116427034776195287294280055065232468502113899054796419796365583794818315519609201931635574595382700701802351450023822921285117969026227902105412630346556900920521121952688077318933450492251111 prime_277515335925116427034776195287294280055065232468502113899054796419796365583794818315519609201931635574595382700701802351450023822921285117969026227902105412630346556900920521121952688077318933450492251111 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_47688495079726432730631645948687437992108541088444993770392185732067256391317488011288832971614145265149373119258055419348939177505894325178369177725716385261259485762558839308476296131728778428016355573656949993 : Nat.Prime 47688495079726432730631645948687437992108541088444993770392185732067256391317488011288832971614145265149373119258055419348939177505894325178369177725716385261259485762558839308476296131728778428016355573656949993 :=
  ECPP.compact_sound 47688495079726432730631645948687437992108541088444993770392185732067256391317488011288832971614145265149373119258055419348939177505894325178369177725716385261259485762558839308476296131728778428016355573656949993 44737938927119387240444106682155985340934236049099016168523639922975704624773662177750013899264735141952078104537860764712451482158383669882718756964524765334087424136174683919653087255705954918512972147077050004 15377108795520377364616039803921662967605329962279301037374292656406697565934355281707423312807794540266956066892132843236540842382123819912042234008265859483145883972118451846129284454254368601257654466119480612 21840790165905769391860840853925479725930677747850015973672531048559003417635462077108636202132410886088781689598829537752904614216552771212424809990645185548091804538696979172652108124068633423389576749429935493 15896165026575477576877215316229145997369513696148331256797395244022418797105829337096277657204715088383125439918063422543409951237102942068819860260676497633146875891616555853511125730847494657961729155770494871 prime_15896165026575477576877215316229145997369513696148331256797395244022418797105829337096277657204715088383125439918063422543409951237102942068819860260676497633146875891616555853511125730847494657961729155770494871 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem prime_99955085687106603003403929908448870031459502121380706942742021294412969396201454871661393908503248475753086110501277317526222520842273814561517118368958832054864955852739875183051440726404840162030683861132764676177 : Nat.Prime 99955085687106603003403929908448870031459502121380706942742021294412969396201454871661393908503248475753086110501277317526222520842273814561517118368958832054864955852739875183051440726404840162030683861132764676177 :=
  ECPP.compact_sound 99955085687106603003403929908448870031459502121380706942742021294412969396201454871661393908503248475753086110501277317526222520842273814561517118368958832054864955852739875183051440726404840162030683861132764676177 72276196969133420022570426128486066296676347998973454907303660909841936670109513399911875012663165823627693894712573285655666223490012864531034715735703383745186671447301569107560156480810627784011208778449301878292 35861711528925507099924367205826063481952147953482562478431942994276979611980066522485392898149742635095284637413006637754266780588761202053705475377555593026459775866581736879387212311498358535118382564502525486919 2417883632803099037983062970453529756123612170187617034836789676629991520397851011310692543334301771581730680552585166916183579959471917147506721601366216573689460469601152632450175094001564604220738217553862098424 47688495079726432730631645948687437992108541088444993770392185732067256391317488011288832971614145265149373119258055419348939177505894325178369177725716385261259485762558839308476296131728778428016355573656949993 prime_47688495079726432730631645948687437992108541088444993770392185732067256391317488011288832971614145265149373119258055419348939177505894325178369177725716385261259485762558839308476296131728778428016355573656949993 (by decide +kernel)

private theorem case_811_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 811 ∣ p - 1 → 4 * 811 ∣ q - 1 →
      p * q ∣ 2 ^ 811 - 2 ^ ((811 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (226993790701, 1), (120375361925202961, 1), (99955085687106603003403929908448870031459502121380706942742021294412969396201454871661393908503248475753086110501277317526222520842273814561517118368958832054864955852739875183051440726404840162030683861132764676177, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_226993790701
    · exact prime_120375361925202961
    · exact prime_99955085687106603003403929908448870031459502121380706942742021294412969396201454871661393908503248475753086110501277317526222520842273814561517118368958832054864955852739875183051440726404840162030683861132764676177
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_811_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 811 ∣ p - 1 → 4 * 811 ∣ q - 1 →
      p * q ∣ 2 ^ 811 + 2 ^ ((811 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5336381, 1), (1178063188140768549097, 1), (155993516049715935315734115302975044254349, 1), (13925298768087821950890797814853235657271126305826595791556837732583584655423350946142057805283487034008038485228818412542076625500804749957473556844694622175517248307365531841, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5336381
    · exact prime_1178063188140768549097
    · exact prime_155993516049715935315734115302975044254349
    · exact prime_13925298768087821950890797814853235657271126305826595791556837732583584655423350946142057805283487034008038485228818412542076625500804749957473556844694622175517248307365531841
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_813_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 813 ∣ p - 1 → 4 * 813 ∣ q - 1 →
      p * q ∣ 2 ^ 813 - 2 ^ ((813 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (97561, 1), (273883482277, 1), (2486873948884993, 1), (198779717698841035284255913, 1), (1661993671243438017256281256149910093, 1), (63978875222506427608716802091258437885650976672667287118359990904341338361, 1), (7778262174697629363453785911921127017017123583828869656300351035087381155797, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_97561
    · exact prime_273883482277
    · exact prime_2486873948884993
    · exact prime_198779717698841035284255913
    · exact prime_1661993671243438017256281256149910093
    · exact prime_63978875222506427608716802091258437885650976672667287118359990904341338361
    · exact prime_7778262174697629363453785911921127017017123583828869656300351035087381155797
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

private theorem case_813_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 813 ∣ p - 1 → 4 * 813 ∣ q - 1 →
      p * q ∣ 2 ^ 813 + 2 ^ ((813 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (3253, 1), (78049, 1), (1593481, 1), (10474693, 1), (1475273053, 1), (83478798429270328887973, 1), (73044219855003574103778189733, 1), (104167755499168696693743867494211841, 1), (3477396520339709531699943780276325113101, 1), (4713405292661216398984672353497652737173, 1), (64557508713469807029582526886444077496627720497, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_3253
    · exact prime_78049
    · exact prime_1593481
    · exact prime_10474693
    · exact prime_1475273053
    · exact prime_83478798429270328887973
    · exact prime_73044219855003574103778189733
    · exact prime_104167755499168696693743867494211841
    · exact prime_3477396520339709531699943780276325113101
    · exact prime_4713405292661216398984672353497652737173
    · exact prime_64557508713469807029582526886444077496627720497
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem case_817_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 817 ∣ p - 1 → 4 * 817 ∣ q - 1 →
      p * q ∣ 2 ^ 817 - 2 ^ ((817 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(173, 1), (101653, 1), (500177, 1), (525313, 1), (2091521, 1), (15886294883461, 1), (5285748520741386282105949513, 1), (11811951218548871673638976031338702013, 1), (7900626095422545589371272784733264086865508685709727149, 1), (11540477765497034889068542384766704711630647898057552288557051288530426873587360766137229, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_173
    · exact prime_101653
    · exact prime_500177
    · exact prime_525313
    · exact prime_2091521
    · exact prime_15886294883461
    · exact prime_5285748520741386282105949513
    · exact prime_11811951218548871673638976031338702013
    · exact prime_7900626095422545589371272784733264086865508685709727149
    · exact prime_11540477765497034889068542384766704711630647898057552288557051288530426873587360766137229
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

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro m p q n plus hg hp hq hlt hmod8 h4p h4q hbranch
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with hg | hg | hg | hg | hg
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_811_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_811_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_813_L p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_813_M p q n hp hq hlt hmod8 h4p h4q hbranch
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hg
    exact case_817_L p q n hp hq hlt hmod8 h4p h4q hbranch

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1.window

import Mathlib

/-!
# Semantic equivalence between mathematical proofs

Source: safsom, MathOverflow 481616 and the author's reply to Christopher King
https://mathoverflow.net/questions/481616/semantic-equivalence-between-mathematical-proofs
Credit: @mk1over137-source

The question allows a particular logic. We give a semantics for the
infinitude arguments in the post. A finite list claims to exhaust the
target X. An instance supplies the domain-specific way w of getting a
counterexample to such a claim. A proof procedure is interpreted as a
transformation of this operation. Soundness expresses successful refutation,
and uniformity expresses invariance under renaming the objects. We compare
the transformations by observing their outputs on all instances.

Direct contradiction uses the entire proposed list. Induction instead
generates a sample of distinct witnesses, taking the first absent from the
list. The two interpretations of the local witness operation here are a
prime divisor of one plus a product and a time past a proposed last time.
On a fixed run, P t is truth at t. We use the post's always-eventually
quantifiers over all times at or after m in both directions.
-/

noncomputable section
open scoped Classical

namespace OMA.S_mo_481616

abbrev Oracle (X : Type) := Finset X → X
abbrev Rule := (X : Type) → Oracle X → Oracle X

def Fresh {X : Type} (w : Oracle X) : Prop := ∀ s, w s ∉ s

def Sound (p : Rule) : Prop :=
  ∀ (X : Type) (w : Oracle X), Fresh w → Fresh (p X w)

def Uniform (p : Rule) : Prop :=
  ∀ (X Y : Type) (e : X ≃ Y) (w : Oracle X) (v : Oracle Y),
    Fresh w → Fresh v →
    (∀ s, e (w s) = v (s.map e.toEmbedding)) →
    ∀ s, e (p X w s) = p Y v (s.map e.toEmbedding)

def Same (p q : Rule) : Prop :=
  ∀ (X : Type) (w : Oracle X), Fresh w → ∀ s, p X w s = q X w s

def LocalAtChallenge (p : Rule) : Prop :=
  ∀ (X : Type) (w v : Oracle X), Fresh w → Fresh v →
    ∀ s, w s = v s → p X w s = p X v s

def direct : Rule := fun _ w s => w s

def compose (p q : Rule) : Rule := fun X w => p X (q X w)

def seek {X : Type} (w : Oracle X) (s t : Finset X) : ℕ → X
  | 0 => w t
  | n + 1 => if w t ∈ s then seek w s (insert (w t) t) n else w t

def byStages : Rule := fun _ w s => seek w s ∅ s.card

abbrev Primes := {n : ℕ // Nat.Prime n}

def Euclid (w : Oracle Primes) : Prop :=
  ∀ s, (w s).val = Nat.minFac ((∏ p ∈ s, p.val) + 1)

/-- The finite samples used by the inductive argument. -/
def sample {X : Type} (w : Oracle X) : ℕ → Finset X
  | 0 => ∅
  | k + 1 => insert (w (sample w k)) (sample w k)

def AlwaysEventually (P : ℕ → Prop) (m : ℕ) : Prop :=
  ∀ k, m ≤ k → ∃ t, k ≤ t ∧ P t

abbrev Times (P : ℕ → Prop) (m : ℕ) := {t : ℕ // m ≤ t ∧ P t}

def Later {P : ℕ → Prop} {m : ℕ} (w : Oracle (Times P m)) : Prop :=
  ∀ s : Finset (Times P m), ∀ t ∈ s, t.val < (w s).val

/-- Replacing the local witness procedure by another proof is substitution.
The quotient admits this operation and has a nonidentity idempotent. -/
def SubstitutionLaws : Prop :=
  Equivalence Same ∧ Sound direct ∧ Uniform direct ∧
  (∀ p q, Sound p → Uniform p → Sound q → Uniform q →
    Sound (compose p q) ∧ Uniform (compose p q)) ∧
  (∀ p p' q q', Same p p' → Same q q' → Sound q →
    Same (compose p q) (compose p' q')) ∧
  (∀ p, Same (compose direct p) p ∧ Same (compose p direct) p) ∧
  ∀ p q r, Same (compose p (compose q r)) (compose (compose p q) r)

/-- Finite proof expressions. Substitution replaces the procedure that
supplies witnesses in the first argument by the second proof. -/
inductive Derivation where
  | refute
  | enumerate
  | subst (outer inner : Derivation)

def interpret : Derivation → Rule
  | .refute => direct
  | .enumerate => byStages
  | .subst d e => compose (interpret d) (interpret e)

/-- One concrete observation decides semantic equivalence on all expressions. -/
def CompleteTest {X : Type} (w : Oracle X) (s : Finset X) : Prop :=
  ∀ d e, Same (interpret d) (interpret e) ↔ interpret d X w s = interpret e X w s

theorem main :
    (∀ X : Type, Infinite X ↔ ∃ w : Oracle X, Fresh w) ∧
    SubstitutionLaws ∧
    (∀ p : Rule, Sound p → Uniform p → (Same p direct ↔ LocalAtChallenge p)) ∧
    (Sound byStages ∧ Uniform byStages ∧ Same (compose byStages byStages) byStages) ∧
    (∀ (X : Type) (w : Oracle X), Fresh w → ∀ s : Finset X,
      (∀ n, (sample w n).card = n) ∧
      ∃ k ≤ s.card, sample w k ⊆ s ∧
        byStages X w s = w (sample w k) ∧ w (sample w k) ∉ s) ∧
    (¬ Same byStages direct) ∧
    (∀ d, Sound (interpret d) ∧ Uniform (interpret d) ∧
      (Same (interpret d) direct ∨ Same (interpret d) byStages)) ∧
    (Set.Infinite {p : ℕ | Nat.Prime p} ∧
      ∃ w : Oracle Primes, Euclid w ∧ Fresh w ∧
        ∃ s : Finset Primes, s.image Subtype.val = {2, 5} ∧ (direct Primes w s).val = 11 ∧ (byStages Primes w s).val = 3 ∧
          CompleteTest w s) ∧
    ∀ (P : ℕ → Prop) (m : ℕ),
      (AlwaysEventually P m ↔ Set.Infinite {t : ℕ | m ≤ t ∧ P t}) ∧
      (AlwaysEventually P m →
        (∃ w : Oracle (Times P m), Later w) ∧
        ∀ w : Oracle (Times P m), Later w → Fresh w ∧
          ∃ s : Finset (Times P m), s.card = 1 ∧
            (byStages _ w s).val < (direct _ w s).val ∧ CompleteTest w s) := by
  sorry

end OMA.S_mo_481616

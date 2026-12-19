import Mathlib

/-!
# A directed geometry for lambda calculus

Source: Siddharth Bhat, https://mathoverflow.net/questions/353572
Credit: @mk1over137-source

The question asks for a geometric analogue of minimizing circuit cost by
finding shortest paths. Here the cost is the number of contextual beta
contractions in the untyped calculus. We give a smooth path geometry on
finite probability simplices of terms. Term x is represented by the point
mass at x. At each point the allowed velocities of speed at most L are
nonnegative combinations of elementary beta displacements with total
coefficient at most L. This is a directed control geometry. Reversal of
a contraction need not be a computation. The question does not prescribe
a Riemannian metric or a particular evaluation strategy.

For every pair of terms, the least speed budget for a smooth unit-time
trip is exactly the shortest reduction length, with no trip at all if
the destination is unreachable. Moreover the affine segment attains
the bound on every forward subinterval with the corresponding scaling.
Take u = 0 and v = 1 for the original point masses.
-/

noncomputable section
open scoped ContDiff

namespace OMA.S_mo_353572

/-- De Bruijn indices start at zero. Free variables are allowed. -/
inductive Term where
  | var (i : ℕ)
  | app (fn arg : Term)
  | lam (body : Term)

/-- Shift indices at or above a cutoff when moving under a binder. -/
def liftFrom (d : ℕ) : Term → Term
  | .var i => .var (if d ≤ i then i + 1 else i)
  | .app f a => .app (liftFrom d f) (liftFrom d a)
  | .lam b => .lam (liftFrom (d + 1) b)

/-- Eliminate binder d by capture-avoiding substitution of a. -/
def replaceAt (d : ℕ) (a : Term) : Term → Term
  | .var i => if i = d then a else .var (if d < i then i - 1 else i)
  | .app f b => .app (replaceAt d a f) (replaceAt d a b)
  | .lam b => .lam (replaceAt (d + 1) (liftFrom 0 a) b)

inductive Beta : Term → Term → Prop where
  | contract (b a : Term) : Beta (.app (.lam b) a) (replaceAt 0 a b)
  | left {f g : Term} (a : Term) : Beta f g → Beta (.app f a) (.app g a)
  | right (f : Term) {a b : Term} : Beta a b → Beta (.app f a) (.app f b)
  | under {a b : Term} : Beta a b → Beta (.lam a) (.lam b)

inductive Steps (x : Term) : Term → ℕ → Prop where
  | refl : Steps x x 0
  | snoc {y z : Term} {n : ℕ} : Steps x y n → Beta y z → Steps x z (n + 1)

/-- A state is specified by the expected value of each real observable.
Indicator observables in particular recover each individual coordinate. -/
abbrev State := (Term → ℝ) → ℝ

def mix (x y : Term) (s : ℝ) : State :=
  fun f => (1 - s) * f x + s * f y

def chord (x y : Term) (u v : ℝ) : ℝ → State :=
  fun t => mix x y (u + t * (v - u))

/-- A smooth curve lying in a single finite face over the unit interval. -/
def SmoothPath (g : ℝ → State) : Prop :=
  (∀ f : Term → ℝ, ContDiff ℝ ∞ (fun t => g t f)) ∧
  ∃ (k : ℕ) (a : Fin k → Term), ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ w : Fin k → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ f, g t f = ∑ i, w i * f (a i)

/-- A finite control lists source, target and rate. The terms in a
control may be intermediate terms outside the support of the state. -/
abbrev Control := List (Term × Term × ℝ)

def Legal (q : Control) : Prop :=
  ∀ e ∈ q, Beta e.1 e.2.1 ∧ 0 ≤ e.2.2

def cost (q : Control) : ℝ := (q.map fun e => e.2.2).sum

def velocity (q : Control) (f : Term → ℝ) : ℝ :=
  (q.map fun e => e.2.2 * (f e.2.1 - f e.1)).sum

/-- All observables must see the same instantaneous control.
Only the one-step relation enters the velocity constraint. -/
def Feasible (g : ℝ → State) (L : ℝ) : Prop :=
  SmoothPath g ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    ∃ q : Control, Legal q ∧ cost q ≤ L ∧
      ∀ f, HasDerivAt (fun s => g s f) (velocity q f) t

def Trip (p r : State) (L : ℝ) : Prop :=
  ∃ g : ℝ → State, g 0 = p ∧ g 1 = r ∧ Feasible g L

theorem main :
    ∀ (x y : Term) (u v L : ℝ), 0 ≤ u → u < v → v ≤ 1 →
      (Trip (mix x y u) (mix x y v) L ↔
        ∃ n : ℕ, Steps x y n ∧ (v - u) * (n : ℝ) ≤ L) ∧
      (Trip (mix x y u) (mix x y v) L → Feasible (chord x y u v) L) := by
  sorry

end OMA.S_mo_353572

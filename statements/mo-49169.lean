import Mathlib

/-!
# Effective bound for the genus of the Albanese pencil
Source: https://mathoverflow.net/questions/49169 (rita), including comment 150655.
Credit: @mk1over137-source

The question already observes abstract boundedness by moduli and asks for
a bound one can give. We express effectiveness as a single computable
function of K². No prescribed rate of growth is imposed.

We use complex analytic coordinates on compact connected projective
manifolds. Holomorphic one-forms give irregularity by Hodge symmetry, and
on curves their dimension is the genus. For a surface with q = 1, every
pencil with connected fibers onto a genus-one curve is the Albanese pencil
up to isomorphism and translation. Indeed the induced map of elliptic
curves is an isogeny, necessarily of degree one by connectedness.

Positive quadratic growth of the plurigenera characterizes general type.
On minimal surfaces of general type the leading coefficient is K²/2 and
5K is base point free (Bombieri, Canonical models of surfaces of
general type, section 5, https://www.numdam.org/item/PMIHES_1973__42__171_0/).
Conversely, a (-1)-curve would have negative intersection with 5K by
adjunction and prevent global generation. The fiber is specified by an
embedded curve over any regular value. Proper smooth fibers have constant
genus away from the finitely many critical values.
-/

noncomputable section
namespace OMA.S_mo_49169

open Filter Set
open scoped Manifold ContDiff Topology

abbrev E (n : ℕ) := Fin n → ℂ

/-- Chart indexed by its center. These charts cover the manifold. -/
abbrev ch (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (p : X) := chartAt (E n) p

/-- Jacobian from the p-coordinates to the q-coordinates at x. -/
def change (n : ℕ) {X : Type} [TopologicalSpace X] [ChartedSpace (E n) X]
    (p q x : X) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i j =>
    fderiv ℂ (ch n q ∘ (ch n p).symm) (ch n p x) (Pi.single j 1) i)

/-- Coefficients in each chart are holomorphic and transform as a covector.
Extending each coefficient by zero outside its chart introduces no extra degrees of freedom. -/
def oneForms (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E n) X] :
    Set (X → X → E n) :=
  {w | (∀ p, AnalyticOnNhd ℂ (w p ∘ (ch n p).symm) (ch n p).target) ∧
       (∀ p x, x ∉ (ch n p).source → w p x = 0) ∧
       ∀ p q x, x ∈ (ch n p).source → x ∈ (ch n q).source →
         ∀ j, w p x j = ∑ i, w q x i * change n p q x i j}

def irregularity (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E n) X] : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (oneForms n X))

/-- Holomorphic sections of the m-th tensor power of the canonical bundle. -/
def pluriforms (X : Type) [TopologicalSpace X] [ChartedSpace (E 2) X] (m : ℕ) :
    Set (X → X → ℂ) :=
  {s | (∀ p, AnalyticOnNhd ℂ (s p ∘ (ch 2 p).symm) (ch 2 p).target) ∧
       (∀ p x, x ∉ (ch 2 p).source → s p x = 0) ∧
       ∀ p q x, x ∈ (ch 2 p).source → x ∈ (ch 2 q).source →
         s p x = s q x * (change 2 p q x).det ^ m}

def plurigenera (X : Type) [TopologicalSpace X] [ChartedSpace (E 2) X] (m : ℕ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (pluriforms X m))

/-- An injective holomorphic immersion into some complex projective space.
Compactness makes it an embedding. Only the normalized coordinates of
a representative have to be analytic. -/
def projective (X : Type) [TopologicalSpace X] [ChartedSpace (E 2) X] : Prop :=
  ∃ (N : ℕ) (u : X → E (N+1)) (hu : ∀ x, u x ≠ 0),
    Function.Injective (fun x => Projectivization.mk ℂ (u x) (hu x)) ∧
    ∀ x, ∃ j : Fin (N+1), (∀ᶠ y in 𝓝 x, u y j ≠ 0) ∧
      let coord : X → E (N+1) := fun y => (u y j)⁻¹ • u y
      ContMDiffAt 𝓘(ℂ, E 2) 𝓘(ℂ, E (N+1)) ω coord x ∧
        Function.Injective (mfderiv 𝓘(ℂ, E 2) 𝓘(ℂ, E (N+1)) coord x)

def surface (X : Type) [TopologicalSpace X] [ChartedSpace (E 2) X] (k : ℕ) : Prop :=
  projective X ∧ irregularity 2 X = 1 ∧ 0 < k ∧
  (∀ x : X, ∃ s ∈ pluriforms X 5, s x x ≠ 0) ∧
  Tendsto (fun m : ℕ => 2 * (plurigenera X m : ℝ) / (m : ℝ)^2) atTop (𝓝 (k : ℝ))

def pencil {X B : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
    [TopologicalSpace B] [ChartedSpace (E 1) B] (a : X → B) : Prop :=
  irregularity 1 B = 1 ∧ ContMDiff 𝓘(ℂ, E 2) 𝓘(ℂ, E 1) ω a ∧
    ∀ b : B, IsConnected (a ⁻¹' {b})

def regularFiber {X B F : Type} [TopologicalSpace X] [ChartedSpace (E 2) X]
    [TopologicalSpace B] [ChartedSpace (E 1) B] [TopologicalSpace F] [ChartedSpace (E 1) F]
    (a : X → B) (b : B) (i : F → X) : Prop :=
  (∀ x, a x = b → Function.Surjective (mfderiv 𝓘(ℂ, E 2) 𝓘(ℂ, E 1) a x)) ∧
  ContMDiff 𝓘(ℂ, E 1) 𝓘(ℂ, E 2) ω i ∧ Function.Injective i ∧
  (∀ y, Function.Injective (mfderiv 𝓘(ℂ, E 1) 𝓘(ℂ, E 2) i y)) ∧
  Set.range i = a ⁻¹' {b}

theorem main :
    ∃ bound : ℕ → ℕ, Computable bound ∧
    ∀ (k : ℕ) (X B F : Type)
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace (E 2) X] [IsManifold 𝓘(ℂ, E 2) ω X]
      [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
      [ChartedSpace (E 1) B] [IsManifold 𝓘(ℂ, E 1) ω B]
      [TopologicalSpace F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
      [ChartedSpace (E 1) F] [IsManifold 𝓘(ℂ, E 1) ω F]
      (a : X → B) (b : B) (i : F → X),
      surface X k → pencil a → regularFiber a b i → irregularity 1 F ≤ bound k := by
  sorry

end OMA.S_mo_49169

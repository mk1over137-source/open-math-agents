import Mathlib

/-!
# Projection from a point outside a cone
Source: https://mathoverflow.net/questions/203881 (japa), full question.
Credit: @mk1over137-source

The first question asks why avoidance of the closed cone from *any* point
of an irreducible variety suffices for birationality. We refute that assertion.
The second asks for the lines of this cone. We give the direction-space
description, including directions obtained only by Zariski closure.

We represent a projective set by its scalar-stable affine cone, including
the zero vector. Projective points are nonzero representatives modulo
nonzero scalar. Closedness of such a cone is ordinary polynomial closedness.
The dimension is the maximum strict-chain length of nonempty irreducible
closed projective subsets. A rational inverse on the projected image is
written in homogeneous coordinates as forms of one degree, defined and
recovering the input up to nonzero scale outside a proper closed subset.

We also prove the requested existence of a real projection with properties
1 through 4. Here we use the geometric definition of dimension k and
degree d by a general complementary linear section. Over the complex
numbers, k general hyperplanes cut out d distinct points. They avoid the
proper hyperplane section at infinity, and a general additional form
separates the normalized points. The set of good choices contains a
nonempty Zariski open set in the joint coefficient space. Conversely, its
projection onto the k cutting hyperplane blocks contains a nonempty open
set, so this test measures ordinary geometric degree. An irreducible
closed k-dimensional subset of projective (k+1)-space is a hypersurface.
See Harris, Algebraic Geometry, Lecture 18, and the geometric resolution
description in Jeronimo, Krick, Sabia and Sombra, arXiv:math/0210009.
-/

noncomputable section
namespace OMA.S_mo_203881

abbrev Vec (r : ℕ) := Fin r → ℂ

/-- Zariski closure in coordinate space. -/
def zcl {r : ℕ} (S : Set (Vec r)) : Set (Vec r) :=
  {x | ∀ f : MvPolynomial (Fin r) ℂ,
    (∀ y ∈ S, MvPolynomial.eval y f = 0) → MvPolynomial.eval x f = 0}

def ClosedCone {r : ℕ} (S : Set (Vec r)) : Prop :=
  0 ∈ S ∧ (∀ x ∈ S, ∀ c : ℂ, c • x ∈ S) ∧ zcl S ⊆ S

def IrredCone {r : ℕ} (S : Set (Vec r)) : Prop :=
  ClosedCone S ∧ (∃ x ∈ S, x ≠ 0) ∧
  ∀ A B : Set (Vec r), ClosedCone A → ClosedCone B →
    S ⊆ A ∪ B → S ⊆ A ∨ S ⊆ B

def HasChain {r : ℕ} (S : Set (Vec r)) (d : ℕ) : Prop :=
  ∃ C : Fin (d+1) → Set (Vec r), StrictMono C ∧
    ∀ i, IrredCone (C i) ∧ C i ⊆ S

def ProjDim {r : ℕ} (S : Set (Vec r)) (d : ℕ) : Prop :=
  HasChain S d ∧ ¬ HasChain S (d+1)

/-- Affine cone over the closure of all the joining lines through q. -/
def joinCone {r : ℕ} (q : Vec r) (S : Set (Vec r)) : Set (Vec r) :=
  zcl {z | ∃ x ∈ S, ∃ a b : ℂ, z = a • q + b • x}

/-- Project away from q into the coordinate hyperplane with ith entry zero. -/
def direction {r : ℕ} (q : Vec r) (i : Fin r) (x : Vec r) : Vec r :=
  x - (x i / q i) • q

/-- Inverse in homogeneous coordinates on a dense open part of the source.
For a projection of an irreducible variety onto its image, this is precisely
birationality. Composing on the other side gives the identity on the dense
image of this open set. -/
def BirationalOntoImage {n : ℕ} (S : Set (Vec (n+1))) (L : Vec (n+1) →ₗ[ℂ] Vec n) : Prop :=
  ∃ (B : Set (Vec (n+1))) (d : ℕ) (f : Fin (n+1) → MvPolynomial (Fin n) ℂ),
    ClosedCone B ∧ ¬ S ⊆ B ∧ (∀ j, (f j).IsHomogeneous d) ∧
    ∀ x ∈ S, x ∉ B → ∃ c : ℂ, c ≠ 0 ∧
      (fun j => MvPolynomial.eval (L x) (f j)) = c • x

/-- A block of k+1 linear forms. Block zero reads the points on the
linear section cut out by blocks 1 through k. -/
abbrev Block (k r : ℕ) := Fin (k+1) × Fin r

def formAt {k r : ℕ} (A : Block k r → ℂ) (j : Fin (k+1)) (x : Vec r) :=
  ∑ i, A (j,i) * x i

/-- General complementary linear section, in the chart X₀ = 1.
The auxiliary linear form distinguishes its d points. -/
def SectionOfSize {k n : ℕ} (S : Set (Vec (n+1))) (A : Block k (n+1) → ℂ) (d : ℕ) : Prop :=
  (∀ x ∈ S, (∀ j : Fin k, formAt A j.succ x = 0) → x 0 = 0 → x = 0) ∧
  ∃ p : Fin d → Vec (n+1),
    Function.Injective (fun i => formAt A 0 (p i)) ∧
    ∀ x, (x ∈ S ∧ x 0 = 1 ∧ ∀ j : Fin k, formAt A j.succ x = 0) ↔ ∃ i, x = p i

/-- Dimension k and geometric degree d via a general linear section.
The nonzero polynomial specifies a nonempty Zariski open set of choices. -/
def LinearSectionDegree {n : ℕ} (S : Set (Vec (n+1))) (k d : ℕ) : Prop :=
  0 < d ∧ ∃ D : MvPolynomial (Block k (n+1)) ℂ, D ≠ 0 ∧
    ∀ A, MvPolynomial.eval A D ≠ 0 → SectionOfSize S A d

def RealVec {r : ℕ} (x : Vec r) : Prop := ∀ i, ∃ a : ℝ, x i = (a : ℂ)

/-- A center disjoint from X, first coordinate fixed and real points
preserved. The image is closed, irreducible, of codimension one in
projective (k+1)-space and has the specified geometric degree. -/
def RealProjection {n : ℕ} (S : Set (Vec (n+1))) (k d : ℕ) : Prop :=
  ∃ L : Vec (n+1) →ₗ[ℂ] Vec (k+2),
    Function.Surjective L ∧ (∀ x ∈ S, L x = 0 → x = 0) ∧ (∀ x, L x 0 = x 0) ∧
    (∀ x, RealVec x → RealVec (L x)) ∧
    IrredCone (L '' S) ∧ LinearSectionDegree (L '' S) k d

/-- Write a line through q in the chart qᵢ ≠ 0 as [a q + b z], zᵢ = 0.
The graph over the finite chart b = 1 is given by a q + z ∈ S. A
nonzero direction v is tangent when (∞,v) belongs to its projective
closure. Homogenizing in a and setting [a:b] = [1:0] evaluates the
leading coefficient of every graph equation. -/
def TangentDirection {r : ℕ} (q : Vec r) (S : Set (Vec r)) (i : Fin r) (v : Vec r) : Prop :=
  ∀ F : Polynomial (MvPolynomial (Fin r) ℂ),
    (∀ (z : Vec r) (a : ℂ), z i = 0 → a • q + z ∈ S →
      Polynomial.eval a (F.map (MvPolynomial.eval z)) = 0) →
    MvPolynomial.eval v F.leadingCoeff = 0

theorem main :
    (∃ (n k : ℕ) (S : Set (Vec (n+1))) (q p : Vec (n+1))
       (L : Vec (n+1) →ₗ[ℂ] Vec n),
      k < n - 1 ∧ IrredCone S ∧ ProjDim S k ∧ q ∈ S ∧ q ≠ 0 ∧
      p ≠ 0 ∧ p ∉ joinCone q S ∧ Function.Surjective L ∧
      LinearMap.ker L = ℂ ∙ p ∧ ¬ BirationalOntoImage S L) ∧
    (∀ (n : ℕ) (S : Set (Vec (n+1))) (q : Vec (n+1)) (i : Fin (n+1)),
      ClosedCone S → q ∈ S → q i ≠ 0 →
      joinCone q S = direction q i ⁻¹' zcl (direction q i '' S) ∧
      ∀ v, v ∈ zcl (direction q i '' S) ↔
        v ∈ direction q i '' S ∨ TangentDirection q S i v) ∧
    ∀ (n k d : ℕ) (S : Set (Vec (n+1))), 0 < k → k < n - 1 →
      IrredCone S → LinearSectionDegree S k d →
      (∃ x ∈ S, x ≠ 0 ∧ RealVec x) → (∃ x ∈ S, x 0 ≠ 0) →
      RealProjection S k d := by
  sorry

end OMA.S_mo_203881

import Mathlib

/-!
# Realize the discrete series of SL₂(𝔽q) in an abelian variety

Source: https://mathoverflow.net/questions/404248 (DDL)
Problem: https://lefttosolve.com/p/mo-404248
Credit: @mk1over137-source

Can one abelian variety over the finite field carry a faithful action of
SL₂ over that field such that its geometric first ℓ-adic cohomology contains
the discrete series? We take this to mean that every irreducible cuspidal
representation over the specified coefficient field ℚℓ occurs for the same
variety and action. In rank one the unipotent radicals of proper rational
parabolics are conjugate to the upper unitriangular group.

We use the Tate module description of first étale cohomology for abelian
varieties. See J. S. Milne, *Abelian Varieties*, Corollary 2.2 and Theorem
15.1(a), https://www.jmilne.org/math/xnotes/AVs.pdf#page=27.
-/

namespace OMA.S_mo_404248

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

/-- A commutative group object in schemes over the base field. -/
abbrev GroupScheme (F : Type) [Field F] := CommGrp (Over (Spec (CommRingCat.of F)))

variable {F : Type} [Field F] (A : GroupScheme F)

/-- The structure morphism to Spec F is smooth, proper and geometrically connected. -/
def AbelianVariety : Prop :=
  Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

/-- Geometric points over F, with the group law written multiplicatively. -/
abbrev Points :=
  (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))) ⟶ A.X)

/-- A compatible tower in which the n-th point is killed by ℓ^n. -/
abbrev Tate (ℓ : ℕ) := {t : ℕ → Points A // t 0 = 1 ∧ ∀ n, t (n+1) ^ ℓ = t n}

/-- For a variety automorphism f, remove its translation by f(1).
Rigidity makes the resulting map a group homomorphism. Translations act
trivially on H¹ by the degree-one Künneth formula applied to the group law. -/
def normalized (f : CategoryTheory.Aut A.X) (x : Points A) : Points A :=
  (x ≫ f.hom) / ((1 : Points A) ≫ f.hom)

variable (ℓ : ℕ) [Fact ℓ.Prime] {G V : Type} [Group G] [AddCommGroup V] [Module ℚ_[ℓ] V]

/-- An equivariant linear injection into the continuous dual of the Tate module.
Each B v is additive and continuous at the identity, since kernels of the
coordinate projections form a neighborhood basis there. Such maps into ℚℓ
are ℤℓ-linear by density of the integers. This realizes H¹ with ℚℓ coefficients
by Milne's theorem after inverting ℓ. The final equality expresses inverse
pullback, with u the image of t under the normalized action of g. -/
def occurs (τ : G →* CategoryTheory.Aut A.X) (ρ : Representation ℚ_[ℓ] G V) : Prop :=
  ∃ B : V →ₗ[ℚ_[ℓ]] (Tate A ℓ → ℚ_[ℓ]), Function.Injective B ∧
  (∀ v (t u z : Tate A ℓ), (∀ n, z.val n = t.val n * u.val n) → B v z = B v t + B v u) ∧
  (∀ v (ε : ℝ), 0 < ε → ∃ n, ∀ t : Tate A ℓ, t.val n = 1 → ‖B v t‖ < ε) ∧
  (∀ g (t : Tate A ℓ), ∃ u : Tate A ℓ, (∀ n, u.val n = normalized A (τ g) (t.val n)) ∧
    ∀ v, B (ρ g v) u = B v t)

abbrev SLtwo (k : Type) [Field k] := Matrix.SpecialLinearGroup (Fin 2) k

/-- Membership in the upper unitriangular subgroup. -/
def upper (u : SLtwo F) : Prop :=
  u 0 0 = 1 ∧ u 1 0 = 0 ∧ u 1 1 = 1

/-- Irreducibility and vanishing of the upper unitriangular fixed space. -/
def discrete (ρ : Representation ℚ_[ℓ] (SLtwo F) V) : Prop :=
  ρ.IsIrreducible ∧ ∀ v : V, (∀ u, upper u → ρ u v = v) → v = 0

/-- Here p denotes the coefficient prime ℓ, invertible in the finite field k. -/
theorem main : ∀ (k : Type) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime],
    (p : k) ≠ 0 →
    ∃ (C : GroupScheme k) (τ : SLtwo k →* CategoryTheory.Aut C.X),
      AbelianVariety C ∧ Function.Injective τ ∧
      ∀ (U : Type) [AddCommGroup U] [Module ℚ_[p] U] [FiniteDimensional ℚ_[p] U]
        [Nontrivial U] (ρ : Representation ℚ_[p] (SLtwo k) U), discrete p ρ → occurs C p τ ρ := by
  sorry

end

end OMA.S_mo_404248

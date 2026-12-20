import Mathlib

/-!
# Expressing knot polynomials as Casimirs

Source: Hauke Reddmann, https://mathoverflow.net/questions/240231
Credit: @mk1over137-source

Test the proposed bound on the author's two-crossing Hopf link, zero
framing, the same irreducible representation on both components. Use
the full invariant, with an expression uniform in the colour. The
question mentions both ordinary and quantum Casimirs. We separate them.

Ordinary Casimirs. In type A₉ represent λ+ρ by a strictly increasing
integer list x, read in reverse order and centered by subtracting its
mean. Adjacent differences at least one ensure dominance of λ.
By the filtered Harish–Chandra isomorphism, central elements of
degree at most four act by symmetric polynomials of degree at most
four in these shifted coordinates. Matching the first four power sums
therefore suffices, by Newton's identities. See Etingof, MIT 18.757,
Lecture 14, Theorem 14.1, https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/mit18_757_f23_lec14.pdf .

The quantum dimension is determined by the pairwise positive gaps.
The equal-colour Hopf value is det(q^(xᵢ xⱼ)) times
q^(-(∑ xᵢ)²/10) divided by the Weyl denominator. Both factors outside
the determinant agree when the sums agree and are nonzero at q=12.
Thus a pair as below rules out even arbitrary dependence on these
ordinary Casimirs and the full quantum dimension.

Quantum Casimirs. In sl₂, with q=v² and colour m (highest weight m−1),
the dimension and Hopf value are [m] and [m²]. The generic quantum
center is polynomial in the rescaled Casimir with eigenvalue v^m+v^(-m).
The proposed finite linear combinations of products belong to Expr,
which even allows m itself. Specializing at real v ≥ 2 away from any
poles suffices to rule out a generic polynomial identity. Allowing
an arbitrary function of the quantum eigenvalue changes this test,
since the eigenvalue alone separates these colours.

The representation-theoretic inputs are the standard formulas in
T. Lê, https://arxiv.org/pdf/math/0004099#page=5 (1.1)–(1.5) and
A. Beliakova et al., https://arxiv.org/pdf/1008.0370#page=8 (2.6)–(2.10).
The theorem below proves the two numerical obstructions and makes
the distinction about arbitrary functions explicit.
-/

namespace OMA.S_mo_240231

abbrev Weight := Fin 10 → ℕ

def moment (x : Weight) (k : ℕ) : ℕ := ∑ i, (x i) ^ k

/-- Positive root pairings with multiplicities, in increasing order. -/
def gaps (x : Weight) : List ℕ :=
  ((List.finRange 10).flatMap fun j =>
    ((List.finRange 10).filter fun i => i < j).map fun i => x j - x i).mergeSort

/-- Equal-colour type A Hopf alternant before division by the universal
Weyl denominator and removal of the common coordinate mean. -/
def altMatrix {R : Type} [CommRing R] (x : Weight) (q : R) : Matrix (Fin 10) (Fin 10) R :=
  Matrix.of fun i j => q ^ (x i * x j)

def OrdinaryObstruction : Prop :=
  ∃ x y : Weight, StrictMono x ∧ StrictMono y ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 → moment x k = moment y k) ∧
    gaps x = gaps y ∧
    (altMatrix x (12 : ℝ)).det ≠ (altMatrix y (12 : ℝ)).det

/-- Dimension and unnormalized Hopf value at sl₂ are [m] and [m²]. -/
noncomputable def qInt (v : ℝ) (m : ℕ) : ℝ :=
  (v ^ m - (v ^ m)⁻¹) / (v - v⁻¹)

/-- Finite polynomial expressions in the colour, v^m and v^(-m).
Real scalar coefficients may depend on the fixed parameter v. -/
inductive Expr (v : ℝ) : (ℕ → ℝ) → Prop
  | const (c : ℝ) : Expr v (fun _ => c)
  | index : Expr v (fun m => (m : ℝ))
  | pos : Expr v (fun m => v ^ m)
  | neg : Expr v (fun m => (v ^ m)⁻¹)
  | add {f g} : Expr v f → Expr v g → Expr v (fun m => f m + g m)
  | mul {f g} : Expr v f → Expr v g → Expr v (fun m => f m * g m)

def QuantumObstruction : Prop :=
  ∀ v : ℝ, 2 ≤ v →
    ¬ ∃ f : ℕ → ℝ, Expr v f ∧ ∀ m : ℕ, 1 ≤ m → f m = qInt v (m ^ 2)

noncomputable def qCas (v : ℝ) (m : ℕ) := v ^ m + (v ^ m)⁻¹

def QuantumScope : Prop :=
  ∀ v : ℝ, 2 ≤ v →
    Expr v (qInt v) ∧ Expr v (qCas v) ∧
    ∀ g : ℕ → ℝ, ∃ F : ℝ → ℝ, ∀ m, F (qCas v m) = g m

theorem main : OrdinaryObstruction ∧ QuantumObstruction ∧ QuantumScope := by
  sorry

end OMA.S_mo_240231

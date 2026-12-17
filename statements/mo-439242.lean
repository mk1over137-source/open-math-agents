import Mathlib

/-!
# Complete geodesics in an almost flat plane

Source: https://mathoverflow.net/questions/439242 (C M)
Credit: @mk1over137-source

Use the standard global smooth coordinates on R². The metric is a smooth
field of symmetric positive definite 2 by 2 matrices. The Christoffel
symbols and curvature below are the Levi-Civita formulas in this chart.
Length is the integral of the metric speed. The distance is the infimum
over C¹ paths, and completeness is the Cauchy sequence condition.

A complete geodesic here is a regular affinely parametrized geodesic
defined on all of R. Two geodesics are parallel if transport along a
connecting path in the complement preserves the unoriented tangent line.
The original question points out the trivial linear holonomy. One may use
arbitrary endpoints on the two geodesics. The scalar may have either sign.
For bounded distance we allow a witness point on the second geodesic
depending on the point on the first, which is equivalent to bounding the
infimal distance by increasing a uniform bound by one.
-/

noncomputable section

namespace OMA.S_mo_439242

open MeasureTheory Set Filter
open scoped ContDiff Topology

abbrev Axis := Fin 2
abbrev Plane := Axis → ℝ
abbrev MetricField := Plane → Matrix Axis Axis ℝ
abbrev Curve := ℝ → Plane

def form (g : MetricField) (p u v : Plane) : ℝ :=
  ∑ i, ∑ j, g p i j * u i * v j

def riemannian (g : MetricField) : Prop :=
  (∀ i j, ContDiff ℝ ∞ (fun p => g p i j)) ∧
  (∀ p i j, g p i j = g p j i) ∧
  (∀ p v, v ≠ 0 → 0 < form g p v v)

def pathLength (g : MetricField) (c : Curve) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (form g (c t) (deriv c t) (deriv c t))

def distance (g : MetricField) (p q : Plane) : ℝ :=
  sInf {r | ∃ c : Curve, ContDiff ℝ 1 c ∧ c 0 = p ∧ c 1 = q ∧ pathLength g c = r}

def complete (g : MetricField) : Prop :=
  ∀ x : ℕ → Plane,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → distance g (x i) (x j) < ε) →
    ∃ p : Plane, Tendsto (fun i => distance g (x i) p) atTop (𝓝 0)

def coordDeriv (i : Axis) (f : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ f p (Pi.single i 1)

/-- Γᵏᵢⱼ in the global coordinate basis. -/
def christoffel (g : MetricField) (k i j : Axis) (p : Plane) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (g p)⁻¹ k l *
    (coordDeriv i (fun z => g z j l) p + coordDeriv j (fun z => g z i l) p -
      coordDeriv l (fun z => g z i j) p)

/-- The k-th component of R(e₀,e₁)e₁. -/
def curvatureComponent (g : MetricField) (p : Plane) (k : Axis) : ℝ :=
  coordDeriv 0 (christoffel g k 1 1) p - coordDeriv 1 (christoffel g k 0 1) p +
    ∑ l, (christoffel g l 1 1 p * christoffel g k 0 l p -
            christoffel g l 0 1 p * christoffel g k 1 l p)

def gaussian (g : MetricField) (p : Plane) : ℝ :=
  (∑ k, g p k 0 * curvatureComponent g p k) / (g p).det

def connection (g : MetricField) (p u v : Plane) : Plane :=
  fun k => ∑ i, ∑ j, christoffel g k i j p * u i * v j

def completeGeodesic (g : MetricField) (K : Set Plane) (c : Curve) : Prop :=
  ContDiff ℝ 2 c ∧ ∀ t, c t ∉ K ∧ deriv c t ≠ 0 ∧
    deriv (deriv c) t + connection g (c t) (deriv c t) (deriv c t) = 0

def parallel (g : MetricField) (K : Set Plane) (c d : Curve) : Prop :=
  ∃ (s t : ℝ) (u V : Curve) (a : ℝ),
    ContDiff ℝ 1 u ∧ ContDiff ℝ 1 V ∧ u 0 = c s ∧ u 1 = d t ∧
    a ≠ 0 ∧ V 0 = deriv c s ∧ V 1 = a • deriv d t ∧
    ∀ z ∈ Icc (0 : ℝ) 1, u z ∉ K ∧
      deriv V z + connection g (u z) (deriv u z) (V z) = 0

def hypotheses (g : MetricField) (K : Set Plane) : Prop :=
  riemannian g ∧ complete g ∧ IsCompact K ∧ IsPreconnected K ∧
  (∀ p ∉ K, gaussian g p = 0) ∧
  (∫ p in K, gaussian g p * Real.sqrt (g p).det) = 0

def conclusions (g : MetricField) (K : Set Plane) (c d : Curve) : Prop :=
  (¬ parallel g K c d → ∃ s t, c s = d t) ∧
  (parallel g K c d → ∃ A : ℝ, ∀ s : ℝ, ∃ t : ℝ, distance g (c s) (d t) ≤ A)

theorem main :
    ∀ (g : MetricField) (K : Set Plane) (c d : Curve),
      hypotheses g K → completeGeodesic g K c → completeGeodesic g K d →
      conclusions g K c d := by
  sorry

end OMA.S_mo_439242

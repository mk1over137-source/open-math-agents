import Mathlib

/-!
# Tail bounds for suprema of random processes
Source: https://mathoverflow.net/questions/209849 (Roy Han)
Credit: @mk1over137-source

The question asks both for positive non-Gaussian results and whether
marginal moment conditions can imply a uniform polynomial bound.
A common upper bound and a finite second moment below it for one fixed
coordinate suffice, even for dependent variables. The first conjunct
uses n+1 coordinates to cover all nonempty finite maxima.

For the obstruction, even one fixed law sampled independently can have
variance at most one and every exponential square moment finite while
its centered maximum defeats every decaying bound. The law lives on
the natural numbers and the measured value at k is k squared. All
squares have positive probability. At an appropriate positive sample
size, every outcome misses the closed interval around the mean.

Related proposals: https://github.com/lefttosolve2/open-math-agents/pull/165645
and https://github.com/lefttosolve2/open-math-agents/pull/265145.
The obstruction here uses the product measure in every dimension.
-/

noncomputable section
namespace OMA.S_mo_209849
open MeasureTheory

/-- The maximum of n nonnegative observations, with the empty maximum set to zero. -/
def peak (X : ℕ → ℝ) (n : ℕ) (v : Fin n → ℕ) : ℝ :=
  (Finset.univ.sup (fun i => (Real.toNNReal (X (v i)))) : NNReal)

/-- Independent sampling with replacement from a single fixed law. -/
def draws (μ : Measure ℕ) (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.pi (fun _ => μ)

/-- Expected sample maximum. -/
def avgMax (μ : Measure ℕ) (X : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∫ v, peak X n v ∂draws μ n

/-- Tail probability for the maximum of n independent square-valued observations. -/
def squareTail (μ : Measure ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  (draws μ n).real {v |
    t < |peak (fun k => (k : ℝ)^2) n v - avgMax μ (fun k => (k : ℝ)^2) n|}

/-- Maximum for the positive result. Here observations can have either sign. -/
def maximum {Ω : Type*} {n : ℕ} (V : Fin (n+1) → Ω → ℝ) : Ω → ℝ :=
  Finset.univ.sup' Finset.univ_nonempty V

theorem main :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ) (V : Fin (n+1) → Ω → ℝ) (B : ℝ),
      (∀ i, Measurable (V i)) → (∀ i, ∀ᵐ ω ∂P, V i ω ≤ B) →
      Integrable (fun ω => (B - V 0 ω)^2) P →
      ∀ t : ℝ, 0 < t →
        P.real {ω | t < |maximum V ω - ∫ x, maximum V x ∂P|} ≤
          min 1 ((∫ ω, (B - V 0 ω)^2 ∂P) / t^2)) ∧
    (∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      (∀ k : ℕ, 0 < μ {k}) ∧
      Integrable (fun k : ℕ => (k : ℝ)^2) μ ∧
      Integrable (fun k : ℕ => ((k : ℝ)^2)^2) μ ∧
      (∫ k : ℕ, ((k : ℝ)^2)^2 ∂μ) ≤ 1 ∧
      ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)^2) μ ≤ 1 ∧
      (∀ a : ℝ, Integrable (fun k : ℕ => Real.exp (a * ((k : ℝ)^2)^2)) μ) ∧
      (∀ n, Integrable (peak (fun k => (k : ℝ)^2) n) (draws μ n)) ∧
      (∀ t : ℝ, 0 < t → ∃ n : ℕ, 0 < n ∧ squareTail μ n t = 1) ∧
      (∀ C α : ℝ, 0 < C → 0 < α → ∃ (t : ℝ) (n : ℕ), 0 < t ∧ 0 < n ∧
        min 1 (C * t ^ (-α)) < squareTail μ n t)) := by
  sorry

end OMA.S_mo_209849
end

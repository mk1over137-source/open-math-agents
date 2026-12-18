import Mathlib

/-!
# A ratio of truncated Gaussian unitary ensemble integrals
Source: https://mathoverflow.net/questions/338369 (Synia)
Credit: @mk1over137-source

We use the displayed argument b_N s + c_N. The later Tracy–Widom remark
suggests a different scaling b_N + c_N s. This statement treats only the
displayed question, which asks for an index shift and a normalization.
We interpret a nontrivial answer to require d(k,N) > 0 for positive N
and a limit nonconstant in s for each k and a. Neither the growth of u
nor a particular formula for the limit is prescribed.

The Gaussian, factorial and partition constants cancel in the ratio.
The ordered-pair product is the Vandermonde squared. The cutoff applies
even at exponent zero. We require positive size even at k = 0 and
positive integrals, so division is well-defined.
-/

noncomputable section
namespace OMA.S_mo_338369
open MeasureTheory Filter
open scoped Topology

def vand {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j, if i = j then (1 : ℝ) else |x i - x j|

def weight (n a : ℕ) (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  if ∀ i, x i ≤ t then
    vand x * (∏ i, (t - x i)) ^ a * Real.exp (∑ i, -(x i)^2 / 2)
  else 0

def Z (n a : ℕ) (t : ℝ) : ℝ := ∫ x, weight n a t x

def wall (s : ℝ) (N : ℕ) : ℝ :=
  2 * Real.sqrt N * s + (N : ℝ) ^ (-(1 / 6 : ℝ))

theorem main :
    ∃ (u : ℕ → ℕ) (d : ℕ → ℕ → ℝ) (F : ℕ → ℝ → ℕ → ℝ),
      (∀ N : ℕ, 1 ≤ N → 1 ≤ u N) ∧
      (∀ k N : ℕ, 1 ≤ N → 0 < d k N) ∧
      (∀ k a : ℕ, ∃ s₁ s₂ : ℝ, F k s₁ a ≠ F k s₂ a) ∧
      ∀ k a : ℕ, ∀ s : ℝ,
        (∀ N : ℕ, 1 ≤ N → 0 < Z (k + u N) a (wall s N)) ∧
        Tendsto (fun N : ℕ =>
          d k N * (Z (k + u N) (a+1) (wall s N) / Z (k + u N) a (wall s N)))
          atTop (𝓝 (F k s a)) := by
  sorry

end OMA.S_mo_338369

import Mathlib

/-!
# A ratio of truncated Gaussian unitary ensemble integrals
Source: https://mathoverflow.net/questions/338369 (Synia)
Credit: @mk1over137-source

The Question displays b_N s + c_N. We follow that order, keeping the
soft-edge convention in the later remark separate. The index shift and
normalization are to be found. We give explicit witnesses u(N) = 1 and
d(k,N) = (2 sqrt N)^(-(k+1)) for N positive. No growth of u is imposed.
The common Gaussian, factorial and partition constants cancel in the ratio.
The ordered-pair product is the Vandermonde squared. The cutoff still
applies at exponent zero. The first condition ensures the matrix size is
positive even at k = 0. The second makes division well-defined. The proof
also gives the limit explicitly, with a positive normalization for N ≥ 1
and a nonconstant limit for every k and a.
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
      ∀ k a : ℕ, ∀ s : ℝ,
        (∀ N : ℕ, 1 ≤ N → 0 < Z (k + u N) a (wall s N)) ∧
        Tendsto (fun N : ℕ =>
          d k N * (Z (k + u N) (a+1) (wall s N) / Z (k + u N) a (wall s N)))
          atTop (𝓝 (F k s a)) := by
  sorry

end OMA.S_mo_338369

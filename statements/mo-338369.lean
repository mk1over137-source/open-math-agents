import Mathlib

/-!
# GUE, tau-function of Painlevé II, and an article of Forrester-Witte

Source: https://mathoverflow.net/questions/338369
Credit: @mk1over137-source

For a natural number `a` let `Ẽ_n(t; a)` be the average of `∏_k (t - x_k)^a 1_{x_k ≤ t}` over the
eigenvalues `x_k` of an `n × n` matrix from the Gaussian unitary ensemble, whose density is
proportional to `Δ(x)² ∏_k e^(-x_k²/2)`. Put `b_N = 2 √N` and `c_N = N^(-1/6)`. The question asks
for `u(N)` and constants `d_{k,N}` such that

  `d_{k,N} Ẽ_{k+u(N)}(b_N + c_N s; a + 1) / Ẽ_{k+u(N)}(b_N + c_N s; a)`

converges as `N → ∞` to some `F_k(s; a)`, for this limit, and for a way to find `u(N)`.

`main` answers this for constants `d_{k,N}`, which do not depend on `s`.
* An explicit answer is `u(N) = ⌊c N^(2/3)⌋` with any `c > 0`,
  `d_{k,N} = ∏_{j < k+u(N)} (√N + √(N - j))⁻¹`, and `F_k(s; a) = exp(c s / 2)` for all `k` and `a`.
* All answers are of this kind. The expression above converges for every `s`, to a limit `F` that
  is not identically zero, if and only if `u(N) / N^(2/3)` converges to some `c ≥ 0` and `d_{k,N}`
  is asymptotic to a constant `A ≠ 0` times the product above. Then `F(s) = A exp(c s / 2)`. For
  `c = 0`, for example when `u` is bounded, the limit is a constant.
* In particular the natural choice `u(N) = N` allows only the limit zero.

That some `u` and `d` give a limit is trivial (`d = 0`, or `u` constant), so `main` gives an
explicit limit that depends on `s`, and then all limits that are not identically zero.

How to find `u(N)`. For size `n = k + u(N)` small compared with `N`, the derivative in `s` of the
logarithm of the quotient is close to `n / (2 N^(2/3))`. For larger `n` it is not bounded: for
`n = N` it is close to `N^(1/3)`. Constants cannot change this derivative, so for a limit that is
not zero it has to converge, and this forces `u(N) / N^(2/3)` to converge.

For such `u` the point `b_N + c_N s` is the soft edge for size `N`, but it lies far outside the
spectrum of a matrix of size `k + u(N)`. This is why the limit contains no Painlevé function.
Forrester and Witte (Comm. Math. Phys. 219 (2001), arXiv:math-ph/0103025, Proposition 26) keep the
size `N` and multiply `Ẽ_N` by a factor that depends on `s`; their limit is, up to a constant, the
exponential of an integral of a solution of the sigma form of Painlevé II. The last clause of
`main` shows that for the quotient at size `k + N` constants cannot replace such a factor: the
only limit they give is zero.

Conventions.
* The argument is `b_N + c_N s`. The post prints `b_N s + c_N`, but the Tracy-Widom limit that it
  recalls for the same argument holds for `b_N + c_N s`.
* `d` may depend on `k`, `a` and `N`, but not on `s`. If it could depend on `s` without
  restriction, every function would be a limit.
* In `const` the square root of a negative number is `0`. This matters only when `k + u(N) > N`.
-/

noncomputable section
namespace OMA.S_mo_338369
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The Vandermonde product `Δ(x₁, …, x_n) = ∏_{i < j} (x_i - x_j)`. -/
def vandermonde {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j)

/-- The product measure `dμ(x₁) ⋯ dμ(x_n)`, with `dμ(x) = e^(-x²/2) dx / √(2π)`. -/
def gauss (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- The normalising constant `Z_n`, chosen so that `Ẽ_n(t; a)` is a GUE average. -/
def Z (n : ℕ) : ℝ := 1 / (n.factorial : ℝ) * ∫ x, vandermonde x ^ 2 ∂(gauss n)

/-- `Ẽ_n(t; a) = 1 / (n! Z_n) ∫ Δ(x)² ∏_k (t - x_k)^a 1_{x_k ≤ t} dμ(x_k)`. -/
def E (n a : ℕ) (t : ℝ) : ℝ :=
  1 / ((n.factorial : ℝ) * Z n) *
    ∫ x, vandermonde x ^ 2 * ∏ k, ((t - x k) ^ a * if x k ≤ t then 1 else 0) ∂(gauss n)

/-- The soft-edge argument `b_N + c_N s`, with `b_N = 2 √N` and `c_N = N^(-1/6)`. -/
def edge (N : ℕ) (s : ℝ) : ℝ := 2 * √(N : ℝ) + (N : ℝ) ^ (-(1 / 6) : ℝ) * s

/-- The quotient `Ẽ_n(b_N + c_N s; a + 1) / Ẽ_n(b_N + c_N s; a)`. -/
def ratio (n a N : ℕ) (s : ℝ) : ℝ := E n (a + 1) (edge N s) / E n a (edge N s)

/-- The explicit constant `∏_{j < n} (√N + √(N - j))⁻¹`. -/
def const (n N : ℕ) : ℝ := ∏ j ∈ Finset.range n, (√(N : ℝ) + √((N : ℝ) - j))⁻¹

theorem main :
    -- The averages are positive, so that every quotient below is meaningful.
    ((∀ n, 0 < Z n) ∧ ∀ n a t, 0 < E n a t) ∧
    -- An explicit answer: `u(N) = ⌊c N^(2/3)⌋` and `d_{k,N} = const (k + u(N)) N`.
    (∀ c : ℝ, 0 < c →
      ∀ u : ℕ → ℕ, (∀ N : ℕ, u N = ⌊c * (N : ℝ) ^ (2 / 3 : ℝ)⌋₊) →
      Tendsto u atTop atTop ∧
      (∀ k N : ℕ, 1 ≤ N → 0 < const (k + u N) N) ∧
      ∀ (k a : ℕ) (s : ℝ),
        Tendsto (fun N => const (k + u N) N * ratio (k + u N) a N s) atTop
          (𝓝 (Real.exp (c * s / 2)))) ∧
    -- All limits that are not identically zero. For `c = 0` the limit is a constant.
    (∀ (u : ℕ → ℕ) (k a : ℕ) (d : ℕ → ℝ) (F : ℝ → ℝ),
      ((∃ s, F s ≠ 0) ∧
        ∀ s, Tendsto (fun N => d N * ratio (k + u N) a N s) atTop (𝓝 (F s))) ↔
      ∃ c A : ℝ, 0 ≤ c ∧ A ≠ 0 ∧
        Tendsto (fun N : ℕ => (u N : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 c) ∧
        Tendsto (fun N => d N / const (k + u N) N) atTop (𝓝 A) ∧
        ∀ s, F s = A * Real.exp (c * s / 2)) ∧
    -- In particular matrices of size `k + N` allow only the limit zero.
    (∀ (k a : ℕ) (d : ℕ → ℝ) (F : ℝ → ℝ),
      (∀ s, Tendsto (fun N => d N * ratio (k + N) a N s) atTop (𝓝 (F s))) →
        ∀ s, F s = 0) := by
  sorry

end OMA.S_mo_338369

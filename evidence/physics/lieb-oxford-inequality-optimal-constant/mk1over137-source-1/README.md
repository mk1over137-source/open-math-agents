# An upper bound for the three-dimensional Lieb–Oxford constant, proved in Lean

For the [fixed-particle-number problem](https://lefttosolve.com/physics/p/lieb-oxford-inequality-optimal-constant), the claimed enclosure in atomic units is

$$
1.4442\le C_{\rm LO}\le 1.450791776106 .
$$

Only the **upper endpoint** is new here. The lower endpoint is the known bound allowed in the problem brief. The exact constant remains open.

This replaces the earlier version of this proposal, whose upper endpoint was $1.4507927586138\ldots$ and whose analytic argument had to be reviewed by hand. The present upper bound has a complete Lean 4 proof, including the analysis.

## What is proved

Let $P$ be a probability law of $N$ points in $\mathbb R^3$, with $N$ fixed, whose summed one-particle marginals have a nonnegative integrable density $\rho$. No symmetry or independence is assumed. Then

$$
\frac12\iint\frac{\rho(x)\rho(y)}{|x-y|}\,dx\,dy\;\le\;\mathbb E_P\sum_{i<j}\frac1{|X_i-X_j|}+C\int\rho^{4/3}\,dx,
\qquad
C=\Bigl(\frac9{10}-\frac{6095}{10^{10}}\Bigr)\Bigl(\frac{4\pi}3\Bigr)^{1/3}<1.450791776106 .
$$

$C_{\rm LO}$ is the least such constant valid for all $N$ and $P$, so $C_{\rm LO}\le C$.

* **Paper.** [A Lean proof of Yong Li's Lieb–Oxford bound and a numerical refinement](https://hexagonmath.org/2612.05146v1), Theorem 1 and Corollary 2.
* **Lean proof.** [Release lieb-oxford-li-v1.0.0](https://github.com/mk1over137-source/atemporal-math/releases/tag/lieb-oxford-li-v1.0.0), also at [doi:10.5281/zenodo.25466960](https://doi.org/10.5281/zenodo.25466960). SHA-256 of the ZIP: `9683062b59c6bb250f00eeb1fd95665cc70e72628e5f590de8b9c75792d63003`. Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
* **Theorem to read.** `YongLi.lieb_oxford` in `lieb-oxford-li/lean/LiUnconditional.lean` is the displayed inequality with $C$ replaced by $1.450791776106$. `YongLi.unconditional` gives the exact coefficient. `lieb-oxford-li/lean/tools/CheckEndpoint.lean` restates both in Mathlib terms.
* **Axioms.** `propext`, `Classical.choice` and `Quot.sound` only. There is no `sorry`, no added axiom and no `native_decide`.

The statement in Lean is

```lean
theorem lieb_oxford {N : ℕ}
    (law : Measure (Fin N → R3)) [IsProbabilityMeasure law] (ρ : R3 → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x) (h1 : Integrable ρ volume)
    (hm : (∑ i : Fin N, law.map (fun X => X i)) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    (1/2 : ℝ≥0∞) * (∫⁻ p : R3 × R3, ENNReal.ofReal (ρ p.1) * ENNReal.ofReal (ρ p.2) *
      (edist p.1 p.2)⁻¹ ∂(volume.prod volume)) ≤
    (∫⁻ X : Fin N → R3, ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, (edist (X i) (X j))⁻¹ ∂law) +
      ENNReal.ofReal 1.450791776106 * ∫⁻ x : R3, ENNReal.ofReal (ρ x ^ (4/3:ℝ))
```

A reviewer therefore needs to check that this statement is the inequality of the problem, and that the release builds. The commands are in the README of the ZIP. On an Apple silicon Mac with the Mathlib cache the proof build takes about six minutes.

## What `run.py` checks

Run `python3 -I run.py` with Python 3.12. It uses the standard library, exact fractions and no floating point, and takes about a second. It recomputes the finite arithmetic of the proof independently of Lean:

1. **Variance comparison (paper §3).** The two polynomials in the layer inequality are positive, with least Bernstein coefficients $13137/5378240$ and $10470966581/696019013536000$.
2. **Packing (§6).** The rational quartic bounds the simplex fraction by $715340388831268199953/917492768547137742960<0.78$.
3. **Truncated mass (§5).** The lower sum over $96\times96$ rectangles has integer totals $15260826731$ and $53903994420$, which give $10^{-6}(15.25-54z)$, and the quadratic that follows is positive.
4. **Assembly (§8).** The two tangent inequalities hold. The oscillation cost is $21019443061323357/328478720000<64000$. The final margin is $113/71812500>0$ at the decrement $6095/10^{10}$.
5. **Endpoint.** Machin's formula with alternating remainders bounds $\pi$ from above, and cubing gives $C<1.450791776106$.

The script fails if any comparison fails, and prints the interval last. It does not prove the analytic steps. Those are the subject of the paper and the Lean proof.

## Argument in brief

Write $D$ for the double integral with its factor $\tfrac12$, $V_{ee}$ for the expected pair energy, $I=\int\rho^{4/3}\,dx$ and $c=(3/4\pi)^{1/3}$. For regular densities, Pálsson's screening estimate gives

$$
c(D-V_{ee})\le \tfrac9{10}I-\mathcal R-\mathbb E\sum_iL_i ,
$$

where $\mathcal R\ge0$ is a Jensen deficit after a field variance is subtracted, and $L_i\ge0$ is the overlap energy of the $i$th screened charge. Li's idea is that both cannot be small. If the density is nearly constant around every site at the local scale, the sites cannot all be far apart, because balls of the local radius would pack space with density above $0.78$. A close neighbour then forces $L_i>0$. Deviations from constant density are paid for by $\mathcal R$. Quantitatively, with $64000$ as the common price,

$$
\Bigl(\frac{11}{150}-0.025-0.008-\frac{0.78^2}{12\cdot38.3}\Bigr)I\le 64000\Bigl(\mathcal R+\mathbb E\sum_iL_i\Bigr),
$$

which gives $\mathcal R+\mathbb E\sum_i L_i\ge\frac{6095}{10^{10}}I$. Pálsson's closure theorem extends the bound from regular densities to all laws above.

## Credit

* **Gunnar K. Pálsson** proved the first strict improvement on the ion-sphere value, with a Lean archive: [arXiv:2612.12980](https://arxiv.org/abs/2612.12980v1), [code](https://github.com/scatterer/lieb-oxford-lean-archive). Screening and closure are his, and 60 modules are ported from his archive under Apache 2.0.
* **Yong Li** found the argument for the decrement $6/10^7$: [Hexagon 2612.02335v1](https://hexagonmath.org/2612.02335v1), adapted under CC BY 4.0. The strategy and the estimates are Li's.
* This proposal contributes the Lean proof of Li's bound and the small gain from $6/10^7$ to $6095/10^{10}$. The gain comes from keeping one constant exact and moving one tangent.
* The lower endpoint is the rounded known value for the body-centred cubic floating crystal, from [Lewin, Lieb and Seiringer](https://doi.org/10.1103/PhysRevB.100.035127).

OpenAI Codex helped develop the adapted argument, the Lean proof and the paper. Claude helped prepare this script and README. The paper has not been peer reviewed.

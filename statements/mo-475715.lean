import Mathlib

/-!
# A link invariant on a thickened surface

Source: AW., https://mathoverflow.net/questions/475715
Credit: @mk1over137-source

The question asks for examples of invariants in a fixed thickened
oriented surface. We give a lifting invariant. It uses no choice of
orientation, numbering or basepoint on the components. We ask for
invariance under every ambient homeomorphism carrying one link onto
the other. This includes ambient isotopy. The argument works for any
base space, in particular every oriented surface. Stabilization is
a different equivalence mentioned in the comments.

Test positive m by asking whether every continuous circle-valued
function on the thickening admits a continuous m-th root on the
link. Functions on an embedded link are represented on its source,
a disjoint union of circles. The target includes a way to calculate
the invariant on the thickened open annulus and exact values on
explicit links, giving infinitely many values already for knots.
The request for related open problems is expository.
-/

namespace OMA.S_mo_475715

open Topology unitInterval

abbrev Strands (c : ℕ) := Fin c × Circle

def orders {S : Type} [TopologicalSpace S] {c : ℕ}
    (K : Strands c → S × I) : Set ℕ :=
  {m | 0 < m ∧ ∀ f : C(S × I, Circle),
    ∃ g : C(Strands c, Circle), ∀ x, (g x) ^ m = f (K x)}

abbrev Annulus := Circle × ℝ

theorem main :
    (∀ (S T : Type) [TopologicalSpace S] [TopologicalSpace T]
        (c d : ℕ) (K : Strands c → S × I) (L : Strands d → T × I),
        IsEmbedding K → IsEmbedding L →
        ∀ e : (S × I) ≃ₜ (T × I), e '' Set.range K = Set.range L →
          orders K = orders L) ∧
    (∀ (c : ℕ) (K : Strands c → Annulus × I), IsEmbedding K →
        ∀ m : ℕ, m ∈ orders K ↔ 0 < m ∧
          ∃ g : C(Strands c, Circle), ∀ x, (g x) ^ m = (K x).1.1) ∧
    (∀ (c : ℕ) (n : Fin c → ℕ), ∃ K : Strands c → Annulus × I,
        IsEmbedding K ∧
        (∀ (i : Fin c) (z : Circle),
          (K (i, z)).1 = (z ^ n i, 4 * (i.val : ℝ) + (z : ℂ).re) ∧
          ((K (i, z)).2 : ℝ) = 1 / 2 + (z : ℂ).im / 4) ∧
        orders K = {m | 0 < m ∧ ∀ i, m ∣ n i}) := by
  sorry

end OMA.S_mo_475715

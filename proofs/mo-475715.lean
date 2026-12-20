import OMAStatements.S_mo_475715

-- Credit: @mk1over137-source
-- Root orders of links in thickened surfaces.

noncomputable section
namespace OMA.S_mo_475715
open Topology unitInterval

/-- Pull a root back to another parametrization. Only containment
of the images in one direction is needed for this inclusion. -/
theorem transport {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {c d : ℕ} {K : Strands c → S × I} {L : Strands d → T × I}
    (hK : IsEmbedding K) (hL : IsEmbedding L)
    (e : (S × I) ≃ₜ (T × I)) (h : e '' Set.range K ⊆ Set.range L) :
    orders L ⊆ orders K := by
  have lift (x : Strands c) : ∃ y, L y = e (K x) :=
    h ⟨K x, ⟨x, rfl⟩, rfl⟩
  choose j hj using lift
  have cj : Continuous j := by
    apply hL.continuous_iff.mpr
    rw [show L ∘ j = e ∘ K from funext hj]
    exact e.continuous.comp hK.continuous
  rintro m ⟨hm, hroots⟩
  refine ⟨hm, fun f => ?_⟩
  obtain ⟨r, hr⟩ := hroots (f.comp ⟨e.symm, e.symm.continuous⟩)
  refine ⟨r.comp ⟨j, cj⟩, fun x => ?_⟩
  change r (j x) ^ m = f (K x)
  rw [hr]
  change f (e.symm (L (j x))) = _
  rw [hj, e.symm_apply_apply]

/-- Precomposing any circle map by the m-fold covering makes an
m-th root possible. Lift first on the real line, then descend. -/
theorem root_pull (m : ℕ) (hm : 0 < m) (f : C(Circle, Circle)) :
    ∃ r : C(Circle, Circle), ∀ z : Circle, (r z)^m = f (z^m) := by
  let : NeZero m := ⟨hm.ne'⟩
  have cov : IsCoveringMap (fun z : Circle => z ^ m) :=
    (Circle.isQuotientCoveringMap_npow m).isCoveringMap
  obtain ⟨b, hb⟩ := (Circle.isQuotientCoveringMap_npow m).surjective ((f.comp Circle.exp) 0)
  obtain ⟨g, ⟨_, hg⟩, _⟩ :=
    cov.existsUnique_continuousMap_lifts (f.comp Circle.exp) 0 b hb
  have hg' (x : ℝ) : g x ^ m = f (Circle.exp x) := congr_fun hg x
  -- A shift by any period of exp multiplies g by a fixed mth root of unity.
  have shift (d : ℝ) (hd : Circle.exp d = 1) (x : ℝ) :
      g (x + (m : ℝ) * d) = g x := by
    let a := g d / g 0
    have ha : a ^ m = 1 := by
      simp only [a, div_pow, hg', hd, Circle.exp_zero, div_self']
    have step : (fun y : ℝ => g (y + d)) = (fun y : ℝ => a * g y) := by
      refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 ?_
      · funext y
        change g (y + d) ^ m = (a * g y) ^ m
        rw [mul_pow, ha, one_mul, hg', hg', Circle.exp_add, hd, mul_one]
      · simp [a]
    have iter (k : ℕ) : g (x + (k : ℝ) * d) = a ^ k * g x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          show g (x + (k : ℝ) * d + d) = a * g (x + (k : ℝ) * d) from
            congr_fun step (x + (k : ℝ) * d), ih, ← mul_assoc, pow_succ']
    rw [iter, ha, one_mul]
  -- The rescaled lift descends through the quotient map, even across the cut of arg.
  let r : Circle → Circle := fun z => g ((m : ℝ) * Complex.arg z)
  have hr : Continuous r := by
    apply (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.mpr
    have desc : r ∘ Circle.exp = (fun x : ℝ => g ((m : ℝ) * x)) := by
      funext x
      let d := Complex.arg (Circle.exp x) - x
      have hd : Circle.exp d = 1 := by
        rw [show d = Complex.arg (Circle.exp x) - x from rfl,
          Circle.exp_sub, Circle.exp_arg, div_self']
      change g ((m : ℝ) * Complex.arg (Circle.exp x)) = g ((m : ℝ) * x)
      rw [show (m : ℝ) * Complex.arg (Circle.exp x) = (m : ℝ) * x + (m : ℝ) * d by
        dsimp [d]; ring]
      exact shift d hd _
    rw [desc]
    fun_prop
  refine ⟨⟨r, hr⟩, fun z => ?_⟩
  change g ((m : ℝ) * Complex.arg z) ^ m = f (z ^ m)
  rw [hg', Circle.exp_natCast_mul, Circle.exp_arg]

/-- A continuous choice of an m-th root of the n-th power forces divisibility. -/
theorem root_obstruction (m n : ℕ) (hm : 0 < m) (g : C(Circle, Circle))
    (hg : ∀ z : Circle, (g z)^m = z^n) : m ∣ n := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Circle m
  let f : Circle → Circle := fun z => g (z ^ m) / z ^ n
  have hc : Continuous f := by unfold f; fun_prop
  have hf (z : Circle) : f z ^ m = 1 := by
    unfold f
    rw [div_pow, hg, pow_right_comm z m n, div_self']
  -- The quotient maps the connected circle into a single fiber of the power map.
  have cov := (Circle.isQuotientCoveringMap_npow m).isCoveringMap
  have he : f ζ = f 1 :=
    cov.const_of_comp hc (fun x y => (hf x).trans (hf y).symm) ζ 1
  apply hζ.dvd_of_pow_eq_one n
  simpa only [f, hζ.pow_eq_one, one_pow, div_right_inj] using he

/-- Testing the angular coordinate suffices on the thickened annulus.
Collapse the two contractible coordinates, then lift the homotopy
from the collapsed map back to the original one. -/
theorem angular {c : ℕ} (K : Strands c → Annulus × I) (hK : IsEmbedding K)
    (m : ℕ) : m ∈ orders K ↔ 0 < m ∧
      ∃ g : C(Strands c, Circle), ∀ x, g x ^ m = (K x).1.1 := by
  constructor
  · rintro ⟨hm, h⟩
    exact ⟨hm, h ⟨fun p => p.1.1, by fun_prop⟩⟩
  rintro ⟨hm, u, hu⟩
  refine ⟨hm, fun f => ?_⟩
  let axis : C(Circle, Circle) := ⟨fun z => f ((z, 0), 0), by fun_prop⟩
  obtain ⟨r, hr⟩ := root_pull m hm axis
  have ck := hK.continuous
  let H : C(I × Strands c, Circle) :=
    ⟨fun p => f (((K p.2).1.1, (p.1 : ℝ) * (K p.2).1.2), p.1 * (K p.2).2),
      by fun_prop⟩
  have h0 (x : Strands c) : H (0, x) = r.comp u x ^ m := by
    change f (((K x).1.1, ((0 : I) : ℝ) * (K x).1.2), 0 * (K x).2) = r (u x) ^ m
    rw [hr, hu]
    simp [axis]
  let : NeZero m := ⟨hm.ne'⟩
  have cov : IsCoveringMap (fun z : Circle => z ^ m) :=
    (Circle.isQuotientCoveringMap_npow m).isCoveringMap
  let R := cov.liftHomotopy H (r.comp u) h0
  refine ⟨⟨fun x => R (1, x), by fun_prop⟩, fun x => ?_⟩
  have h1 : R (1, x) ^ m = H (1, x) :=
    congr_fun (cov.liftHomotopy_lifts H (r.comp u) h0) (1, x)
  change R (1, x) ^ m = _
  rw [h1]
  simp [H]

def height (z : Circle) : I :=
  ⟨1 / 2 + (z : ℂ).im / 4, by
    have h := abs_le.mp ((Complex.abs_im_le_norm z).trans_eq z.norm_coe)
    constructor <;> linarith⟩

def helix {c : ℕ} (n : Fin c → ℕ) (p : Strands c) : Annulus × I :=
  ((p.2 ^ n p.1, 4 * (p.1.val : ℝ) + (p.2 : ℂ).re), height p.2)

/-- Components occupy disjoint strips. Within one strip the real
coordinate and the height determine both Cartesian coordinates of z. -/
theorem helix_emb {c : ℕ} (n : Fin c → ℕ) : IsEmbedding (helix n) := by
  have hc : Continuous (helix n) := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    dsimp only [helix, height]
    fun_prop
  apply (hc.isClosedEmbedding _).isEmbedding
  rintro ⟨i, z⟩ ⟨j, w⟩ he
  have hr : 4 * (i.val : ℝ) + (z : ℂ).re = 4 * (j.val : ℝ) + (w : ℂ).re :=
    congrArg (fun a => a.1.2) he
  have hi : 1 / 2 + (z : ℂ).im / 4 = 1 / 2 + (w : ℂ).im / 4 :=
    congrArg (fun a => (a.2 : ℝ)) he
  have hz := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq z.norm_coe)
  have hw := abs_le.mp ((Complex.abs_re_le_norm w).trans_eq w.norm_coe)
  have ij : i = j := by
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
    · exact h
    · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
      linarith
  subst j
  have zw : z = w := by
    apply Subtype.ext
    apply Complex.ext <;> linarith
  rw [zw]

theorem helix_orders {c : ℕ} (n : Fin c → ℕ) :
    orders (helix n) = {m | 0 < m ∧ ∀ i, m ∣ n i} := by
  ext m
  rw [angular _ (helix_emb n)]
  constructor
  · rintro ⟨hm, g, hg⟩
    refine ⟨hm, fun i => ?_⟩
    exact root_obstruction m (n i) hm ⟨fun z => g (i, z), by fun_prop⟩
      (fun z => hg (i, z))
  · rintro ⟨hm, hd⟩
    choose k hk using hd
    let g : Strands c → Circle := fun p => p.2 ^ k p.1
    have cg : Continuous g := by
      apply continuous_prod_of_discrete_left.mpr
      intro i
      change Continuous (fun z : Circle => z ^ k i)
      fun_prop
    refine ⟨hm, ⟨g, cg⟩, ?_⟩
    rintro ⟨i, z⟩
    change (z ^ k i) ^ m = z ^ n i
    rw [← pow_mul, Nat.mul_comm, ← hk i]

end OMA.S_mo_475715

open OMA.S_mo_475715 in
theorem OMA.solution : type_of% @OMA.S_mo_475715.main := by
  refine ⟨?_, fun _ K hK => angular K hK, ?_⟩
  · intro S T _ _ c d K L hK hL e h
    apply Set.Subset.antisymm _ (transport hK hL e h.subset)
    apply transport hL hK e.symm
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h.symm.subset hy
    simpa using hx
  · intro c n
    exact ⟨helix n, helix_emb n, fun _ _ => ⟨rfl, rfl⟩, helix_orders n⟩

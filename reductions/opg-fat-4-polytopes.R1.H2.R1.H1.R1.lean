import OMAReductions.R_opg_fat_4_polytopes_R1_H2_R1

-- Reduction opg-fat-4-polytopes.R1.H2.R1.H1.R1 of step opg-fat-4-polytopes.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

/-!
Count vertex-facet incidences in two orders. The two local inequalities are the
3-dimensional bounds on vertices versus faces and conversely, applied at a
vertex figure and a facet (see https://www.openproblemgarden.org/op/fat_4_polytopes).
Their geometric formalizations remain assumptions here. Together with the parent
double counts they bound each middle face number by the number of incidences.

For the global step, maximize the number of surviving incidences minus D times
the number of remaining vertices and facets. If there are too many incidences,
the optimizer retains a strict majority and every degree is at least D.
The open obstruction H3 concerns only such concentrated incidence graphs.
-/

namespace OMA.R_opg_fat_4_polytopes_R1_H2_R1_H1_R1

open OMA.S_opg_fat_4_polytopes
open scoped Classical

private lemma swap_flags (V : Finset E) (T : Finset (Set E)) :
    (∑ v ∈ V, (T.filter fun H => v ∈ H).card) =
      ∑ H ∈ T, (V.filter fun v => v ∈ H).card := by
  have cnt {α : Type} (A : Finset α) (p : α → Prop) [DecidablePred p] :
      (A.filter p).card = ∑ a ∈ A, if p a then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  simp only [cnt]
  rw [Finset.sum_comm]

/-- If every induced part carrying a strict majority of the flags has a
degree below D, the full incidence count is at most twice D times the size.
The maximum is taken over all induced parts, without the majority constraint. -/
private lemma flag_bound (S : Finset E) (F : Finset (Set E)) (D : ℕ)
    (low : ∀ U ⊆ S, ∀ W ⊆ F,
      (∑ v ∈ S, (F.filter fun H => v ∈ H).card) <
        2 * (∑ v ∈ U, (W.filter fun H => v ∈ H).card) →
      (∃ v ∈ U, (W.filter fun H => v ∈ H).card < D) ∨
      (∃ H ∈ W, (U.filter fun v => v ∈ H).card < D)) :
    (∑ v ∈ S, (F.filter fun H => v ∈ H).card) ≤ 2 * D * (S.card + F.card) := by
  let I := fun (U : Finset E) (W : Finset (Set E)) =>
    ∑ v ∈ U, (W.filter fun H => v ∈ H).card
  let gain := fun p : Finset E × Finset (Set E) =>
    I p.1 p.2 - D * (p.1.card + p.2.card)
  let pairs := S.powerset ×ˢ F.powerset
  have mem (U : Finset E) (W : Finset (Set E)) :
      (U, W) ∈ pairs ↔ U ⊆ S ∧ W ⊆ F := by simp [pairs]
  have full : (S, F) ∈ pairs := (mem S F).2 ⟨le_rfl, le_rfl⟩
  obtain ⟨⟨U, W⟩, hp, hmax⟩ := Finset.exists_max_image pairs gain ⟨_, full⟩
  obtain ⟨hu, hw⟩ := (mem U W).1 hp
  by_contra! big
  change 2 * D * (S.card + F.card) < I S F at big
  rw [mul_assoc] at big
  have compare := hmax _ full
  change I S F - D * (S.card + F.card) ≤ I U W - D * (U.card + W.card) at compare
  have majority : I S F < 2 * I U W := by omega
  rcases low U hu W hw majority with ⟨v, hv, hdeg⟩ | ⟨H, hH, hdeg⟩
  · have hd := hmax (U.erase v, W) ((mem _ _).2 ⟨(Finset.erase_subset _ _).trans hu, hw⟩)
    change I (U.erase v) W - D * ((U.erase v).card + W.card) ≤
      I U W - D * (U.card + W.card) at hd
    have hi : I (U.erase v) W + (W.filter fun H => v ∈ H).card = I U W :=
      Finset.sum_erase_add _ (fun u => (W.filter fun H => u ∈ H).card) hv
    have hc : D * (U.card + W.card) = D * ((U.erase v).card + W.card) + D := by
      rw [← Finset.card_erase_add_one hv]
      ring
    omega
  · have hd := hmax (U, W.erase H) ((mem _ _).2 ⟨hu, (Finset.erase_subset _ _).trans hw⟩)
    change I U (W.erase H) - D * (U.card + (W.erase H).card) ≤
      I U W - D * (U.card + W.card) at hd
    have hi : I U (W.erase H) + (U.filter fun v => v ∈ H).card = I U W := by
      unfold I
      rw [swap_flags, swap_flags U W]
      exact Finset.sum_erase_add _ (fun K : Set E => (U.filter fun v => v ∈ K).card) hH
    have hc : D * (U.card + W.card) = D * (U.card + (W.erase H).card) + D := by
      rw [← Finset.card_erase_add_one hH]
      ring
    omega

/-- At a vertex, the local bound on vertices versus faces of its 3D vertex figure. -/
def H1 : Prop :=
  ∀ S : Finset E, let P := convexHull ℝ (S : Set E)
    affineSpan ℝ (S : Set E) = ⊤ →
    (∀ v : E, IsExposed ℝ P {v} ↔ v ∈ S) →
    ¬ ((∀ H : Set E, IsExposed ℝ P H → H.Nonempty →
          Module.finrank ℝ (affineSpan ℝ H).direction = 3 →
          {v : E | v ∈ H ∧ IsExposed ℝ P {v}}.ncard ≤ 8) ∨
       (∀ v : E, IsExposed ℝ P {v} →
          {H : Set E | IsExposed ℝ P H ∧ H.Nonempty ∧
            Module.finrank ℝ (affineSpan ℝ H).direction = 3 ∧ v ∈ H}.ncard ≤ 8) ∨
       faceCount P 0 ≤ 12 ∨ faceCount P 3 ≤ 12) →
    20 < S.card →
    32 * (faceCount P 0 + faceCount P 3) < 2 * faceCount P 1 →
    ∀ F : Finset (Set E), (∀ H, H ∈ F ↔ IsExposed ℝ P H ∧ H.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ H).direction = 3) →
    ∀ v ∈ S, {e : Set E | (IsExposed ℝ P e ∧ e.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ e).direction = 1) ∧ v ∈ e}.ncard ≤
      2 * (F.filter fun H => v ∈ H).card

/-- At a facet, the local bound on faces versus vertices of a 3D polytope. -/
def H2 : Prop :=
  ∀ S : Finset E, let P := convexHull ℝ (S : Set E)
    affineSpan ℝ (S : Set E) = ⊤ →
    (∀ v : E, IsExposed ℝ P {v} ↔ v ∈ S) →
    ¬ ((∀ H : Set E, IsExposed ℝ P H → H.Nonempty →
          Module.finrank ℝ (affineSpan ℝ H).direction = 3 →
          {v : E | v ∈ H ∧ IsExposed ℝ P {v}}.ncard ≤ 8) ∨
       (∀ v : E, IsExposed ℝ P {v} →
          {H : Set E | IsExposed ℝ P H ∧ H.Nonempty ∧
            Module.finrank ℝ (affineSpan ℝ H).direction = 3 ∧ v ∈ H}.ncard ≤ 8) ∨
       faceCount P 0 ≤ 12 ∨ faceCount P 3 ≤ 12) →
    20 < S.card →
    32 * (faceCount P 0 + faceCount P 3) < 2 * faceCount P 1 →
    ∀ F : Finset (Set E), (∀ H, H ∈ F ↔ IsExposed ℝ P H ∧ H.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ H).direction = 3) →
    ∀ H ∈ F, {R : Set E | (IsExposed ℝ P R ∧ R.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ R).direction = 2) ∧ R ⊆ H}.ncard ≤
      2 * (S.filter fun v => v ∈ H).card

/-- Only induced subgraphs retaining a strict majority of vertex-facet flags
need a low-degree witness, on either side of the incidence graph. -/
def H3 : Prop :=
  ∃ D : ℕ, ∀ S : Finset E, let P := convexHull ℝ (S : Set E)
    affineSpan ℝ (S : Set E) = ⊤ →
    (∀ v : E, IsExposed ℝ P {v} ↔ v ∈ S) →
    ¬ ((∀ H : Set E, IsExposed ℝ P H → H.Nonempty →
          Module.finrank ℝ (affineSpan ℝ H).direction = 3 →
          {v : E | v ∈ H ∧ IsExposed ℝ P {v}}.ncard ≤ 8) ∨
       (∀ v : E, IsExposed ℝ P {v} →
          {H : Set E | IsExposed ℝ P H ∧ H.Nonempty ∧
            Module.finrank ℝ (affineSpan ℝ H).direction = 3 ∧ v ∈ H}.ncard ≤ 8) ∨
       faceCount P 0 ≤ 12 ∨ faceCount P 3 ≤ 12) →
    20 < S.card →
    32 * (faceCount P 0 + faceCount P 3) < 2 * faceCount P 1 →
    ∀ F : Finset (Set E), (∀ H, H ∈ F ↔ IsExposed ℝ P H ∧ H.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ H).direction = 3) →
    ∀ U ⊆ S, ∀ W ⊆ F,
      (∑ v ∈ S, (F.filter fun H => v ∈ H).card) <
        2 * (∑ v ∈ U, (W.filter fun H => v ∈ H).card) →
      (∃ v ∈ U, (W.filter fun H => v ∈ H).card < D) ∨
      (∃ H ∈ W, (U.filter fun v => v ∈ H).card < D)

theorem main : H1 → H2 → H3 → OMA.R_opg_fat_4_polytopes_R1_H2_R1.H1 := by
  rintro hvertex hfacet ⟨D, hlow⟩
  refine ⟨4 * (D : ℝ), ?_⟩
  intro S hspan hmin hcore hsize hhigh
  let P := convexHull ℝ (S : Set E)
  have h0 : 12 < faceCount P 0 :=
    lt_of_not_ge fun h => hcore (Or.inr (Or.inr (Or.inl h)))
  have h3 : 12 < faceCount P 3 :=
    lt_of_not_ge fun h => hcore (Or.inr (Or.inr (Or.inr h)))
  have hv : S.card ≤ faceCount P 0 := by
    let f : E → Set E := fun v => {v}
    have hf : Function.Injective f := fun _ _ h => Set.singleton_eq_singleton_iff.mp h
    rw [← Set.ncard_coe_finset S, ← Set.ncard_image_of_injective _ hf]
    apply Set.ncard_le_ncard _ (Set.finite_of_ncard_ne_zero (ne_of_gt (by
      change 0 < faceCount P 0
      omega)))
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(hmin v).mpr hv, Set.singleton_nonempty v, by simp [f, direction_affineSpan]⟩
  let facets := {H : Set E | IsExposed ℝ P H ∧ H.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ H).direction = 3}
  have hfin : facets.Finite := Set.finite_of_ncard_ne_zero (by
    change faceCount P 3 ≠ 0
    omega)
  let F := hfin.toFinset
  have mem (H : Set E) : H ∈ F ↔ H ∈ facets := hfin.mem_toFinset
  have hcard : F.card = faceCount P 3 := by
    change F.card = facets.ncard
    rw [← Set.ncard_coe_finset, show (F : Set (Set E)) = facets by ext H; exact mem H]
  have hed := OMA.R_opg_fat_4_polytopes_R1_H2_R1.two_mul_faceCount_one_eq_sum_edgeDeg hmin
  have large : 32 * (faceCount P 0 + faceCount P 3) < 2 * faceCount P 1 := by
    rw [hed]
    exact hhigh
  have rc := OMA.R_opg_fat_4_polytopes_R1_H2_R1.two_mul_faceCount_two_le_sum_ridgeCount hspan
  let I := ∑ v ∈ S, (F.filter fun H => v ∈ H).card
  have edge : 2 * faceCount P 1 ≤ 2 * I := by
    rw [hed]
    unfold I
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (hvertex S hspan hmin hcore hsize large F mem)
  have ridge : 2 * faceCount P 2 ≤ 2 * I := by
    apply le_trans rc
    unfold I
    rw [swap_flags, Finset.mul_sum]
    exact Finset.sum_le_sum (hfacet S hspan hmin hcore hsize large F mem)
  have cap : I ≤ 2 * D * (S.card + F.card) :=
    flag_bound S F D (hlow S hspan hmin hcore hsize large F mem)
  have bound : faceCount P 1 + faceCount P 2 ≤ 4 * D * (faceCount P 0 + faceCount P 3) := calc
    _ ≤ 2 * I := by omega
    _ ≤ 2 * (2 * D * (S.card + F.card)) := Nat.mul_le_mul_left _ cap
    _ = 4 * D * (S.card + faceCount P 3) := by rw [hcard]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right hv _)
  change fatness P ≤ _
  unfold fatness
  have hpos : 0 < faceCount P 0 + faceCount P 3 := by omega
  apply (div_le_iff₀ (by exact_mod_cast hpos : (0 : ℝ) <
    ((faceCount P 0 + faceCount P 3 : ℕ) : ℝ))).mpr
  exact_mod_cast bound

end OMA.R_opg_fat_4_polytopes_R1_H2_R1_H1_R1

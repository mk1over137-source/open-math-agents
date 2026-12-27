import OMAReductions.R_mo_393085_R1
import Mathlib

namespace WhiteheadH1

open OMA.S_mo_393085
open scoped ContDiff InnerProductSpace Topology

/-! #### Module 0: Standard-basis simplicial complex and edge cases -/

noncomputable def stdBasis {d : ℕ} (k : Fin d) : E d :=
  EuclideanSpace.single k (1 : ℝ)

lemma stdBasis_injective {d : ℕ} : Function.Injective (@stdBasis d) := by
  intro i j hij
  have h1 : (stdBasis i).ofLp i = (stdBasis j).ofLp i := congrArg (fun v => v.ofLp i) hij
  simp only [stdBasis, PiLp.single_apply] at h1
  by_contra hne
  have : (1 : ℝ) = 0 := by simp [hne] at h1
  norm_num at this

lemma stdBasis_orthonormal {d : ℕ} : Orthonormal ℝ (@stdBasis d) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [stdBasis, EuclideanSpace.inner_single_left, PiLp.single_apply, conj_trivial]
  split_ifs <;> simp

lemma stdBasis_linearIndependent {d : ℕ} : LinearIndependent ℝ (@stdBasis d) :=
  stdBasis_orthonormal.linearIndependent

lemma stdBasis_affineIndependent {d : ℕ} (s : Finset (E d))
    (hs : ∀ x ∈ s, ∃ k : Fin d, x = stdBasis k) :
    AffineIndependent ℝ ((↑) : s → E d) := by
  classical
  have hli : LinearIndependent ℝ ((↑) : s → E d) := by
    let g : s → Fin d := fun x => Classical.choose (hs x.1 x.2)
    have hg : ∀ x : s, stdBasis (g x) = x.1 := fun x => (Classical.choose_spec (hs x.1 x.2)).symm
    have hginj : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      rw [← hg x, ← hg y, hxy]
    have hcomp := stdBasis_linearIndependent.comp g hginj
    convert hcomp using 1
    funext x
    exact (hg x).symm
  exact hli.affineIndependent

lemma ofLp_sum_eq {d : ℕ} {α : Type*} (s : Finset α) (g : α → E d) (k : Fin d) :
    (∑ a ∈ s, g a).ofLp k = ∑ a ∈ s, (g a).ofLp k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma mem_convexHull_stdBasis_iff {d : ℕ} (I : Finset (Fin d)) (x : E d) :
    x ∈ convexHull ℝ ((I.image stdBasis : Finset (E d)) : Set (E d)) ↔
      (∀ k : Fin d, 0 ≤ x.ofLp k) ∧ (∑ k : Fin d, x.ofLp k = 1) ∧
      (∀ k : Fin d, x.ofLp k ≠ 0 → k ∈ I) := by
  classical
  rw [Finset.convexHull_eq]
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    have hval : ∀ k : Fin d,
        ((I.image stdBasis).centerMass w id).ofLp k =
          if k ∈ I then w (stdBasis k) else 0 := by
      intro k
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      simp only [id_eq, Finset.sum_image (fun a _ b _ h => stdBasis_injective h)]
      rw [ofLp_sum_eq]
      have hterm : ∀ b : Fin d, (w (stdBasis b) • stdBasis b).ofLp k =
          if k = b then w (stdBasis b) else 0 := by
        intro b
        change w (stdBasis b) * (stdBasis b).ofLp k = _
        simp only [stdBasis, PiLp.single_apply]
        split_ifs <;> ring
      simp_rw [hterm]
      by_cases hk : k ∈ I
      · rw [if_pos hk, Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Ne.symm hbk]
        · intro hkn; exact (hkn hk).elim
      · rw [if_neg hk]
        apply Finset.sum_eq_zero
        intro b hb
        have hkb : k ≠ b := fun h => hk (h ▸ hb)
        simp [hkb]
    refine ⟨?_, ?_, ?_⟩
    · intro k
      rw [hval k]
      split_ifs with hk
      · exact hw0 _ (Finset.mem_image_of_mem _ hk)
      · exact le_refl 0
    · simp_rw [hval]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [← Finset.sum_image (f := w) (g := stdBasis) (fun a _ b _ h => stdBasis_injective h)]
      exact hw1
    · intro k hk
      rw [hval k] at hk
      by_contra hkn
      simp [hkn] at hk
  · rintro ⟨hx0, hx1, hsupp⟩
    let w : E d → ℝ := fun v => if h : ∃ k : Fin d, v = stdBasis k then x.ofLp (Classical.choose h) else 0
    have hw_std : ∀ k : Fin d, w (stdBasis k) = x.ofLp k := by
      intro k
      have hex : ∃ j : Fin d, stdBasis k = stdBasis j := ⟨k, rfl⟩
      simp only [w, dif_pos hex]
      have hEq : Classical.choose hex = k := stdBasis_injective (Classical.choose_spec hex).symm
      rw [hEq]
    have hsumI : ∑ k ∈ I, x.ofLp k = 1 := by
      rw [← hx1]
      apply Finset.sum_subset (Finset.subset_univ I)
      intro k _ hkn
      by_contra hne
      exact hkn (hsupp k hne)
    have hw1 : ∑ v ∈ I.image stdBasis, w v = 1 := by
      rw [Finset.sum_image (fun a _ b _ h => stdBasis_injective h)]
      simp_rw [hw_std]
      exact hsumI
    refine ⟨w, ?_, hw1, ?_⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
      rw [hw_std k]
      exact hx0 k
    · rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      ext k
      simp only [id_eq, Finset.sum_image (fun a _ b _ h => stdBasis_injective h)]
      rw [ofLp_sum_eq]
      have hterm : ∀ b : Fin d, (w (stdBasis b) • stdBasis b).ofLp k =
          if k = b then x.ofLp b else 0 := by
        intro b
        change w (stdBasis b) * (stdBasis b).ofLp k = _
        rw [hw_std b]
        simp only [stdBasis, PiLp.single_apply]
        split_ifs <;> ring
      simp_rw [hterm]
      by_cases hk : k ∈ I
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Ne.symm hbk]
        · intro hkn; exact (hkn hk).elim
      · have hxk0 : x.ofLp k = 0 := by
          by_contra hne
          exact hk (hsupp k hne)
        rw [hxk0]
        apply Finset.sum_eq_zero
        intro b hb
        have hkb : k ≠ b := fun h => hk (h ▸ hb)
        simp [hkb]

noncomputable def stdBasisComplex {d : ℕ} (F : Set (Finset (Fin d)))
    (h_ne : ∀ I ∈ F, I.Nonempty)
    (h_down : ∀ I ∈ F, ∀ J ⊆ I, J.Nonempty → J ∈ F) :
    Geometry.SimplicialComplex ℝ (E d) where
  faces := (fun I : Finset (Fin d) => I.image stdBasis) '' F
  indep := by
    rintro s ⟨I, _, rfl⟩
    exact stdBasis_affineIndependent _ (fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩)
  isRelLowerSet_faces := by
    rintro s ⟨I, hI, rfl⟩
    refine ⟨(h_ne I hI).image stdBasis, ?_⟩
    intro t hts htne
    classical
    let J : Finset (Fin d) := I.filter (fun k => stdBasis k ∈ t)
    have hJsub : J ⊆ I := Finset.filter_subset _ _
    have hJimg : J.image stdBasis = t := by
      ext v
      simp only [J, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨k, ⟨_, hk⟩, rfl⟩; exact hk
      · intro hv
        rcases Finset.mem_image.mp (hts hv) with ⟨k, hkI, rfl⟩
        exact ⟨k, ⟨hkI, hv⟩, rfl⟩
    have hJne : J.Nonempty := by
      rcases htne with ⟨v, hv⟩
      rcases Finset.mem_image.mp (hts hv) with ⟨k, hkI, rfl⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨hkI, hv⟩⟩
    exact ⟨J, h_down I hI J hJsub hJne, hJimg⟩
  inter_subset_convexHull := by
    classical
    rintro s t ⟨I, _, rfl⟩ ⟨J, _, rfl⟩ x ⟨hxI, hxJ⟩
    rw [mem_convexHull_stdBasis_iff] at hxI hxJ
    have hEq : ((I.image stdBasis : Finset (E d)) : Set (E d)) ∩
        ((J.image stdBasis : Finset (E d)) : Set (E d)) =
        (((I ∩ J).image stdBasis : Finset (E d)) : Set (E d)) := by
      ext v
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
        exact ⟨a, ⟨ha, stdBasis_injective hba ▸ hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
    rw [hEq, mem_convexHull_stdBasis_iff]
    exact ⟨hxI.1, hxI.2.1, fun k hk => Finset.mem_inter.mpr ⟨hxI.2.2 k hk, hxJ.2.2 k hk⟩⟩

lemma stdBasisComplex_faces_finite {d : ℕ} (F : Set (Finset (Fin d)))
    (h_ne : ∀ I ∈ F, I.Nonempty)
    (h_down : ∀ I ∈ F, ∀ J ⊆ I, J.Nonempty → J ∈ F) :
    (stdBasisComplex F h_ne h_down).faces.Finite :=
  (Set.toFinite F).image _

lemma stdBasisComplex_mem_space_iff {d : ℕ} (F : Set (Finset (Fin d)))
    (h_ne : ∀ I ∈ F, I.Nonempty)
    (h_down : ∀ I ∈ F, ∀ J ⊆ I, J.Nonempty → J ∈ F)
    (x : E d) :
    x ∈ (stdBasisComplex F h_ne h_down).space ↔
      (∀ k : Fin d, 0 ≤ x.ofLp k) ∧ (∑ k : Fin d, x.ofLp k = 1) ∧
      ∃ I ∈ F, ∀ k : Fin d, x.ofLp k ≠ 0 → k ∈ I := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨I, hI, rfl⟩, hx⟩
    rw [mem_convexHull_stdBasis_iff] at hx
    exact ⟨hx.1, hx.2.1, I, hI, hx.2.2⟩
  · rintro ⟨hx0, hx1, I, hI, hsupp⟩
    exact ⟨I.image stdBasis, ⟨I, hI, rfl⟩, (mem_convexHull_stdBasis_iff I x).mpr ⟨hx0, hx1, hsupp⟩⟩

lemma stdBasisComplex_isCompact_space {d : ℕ} (F : Set (Finset (Fin d)))
    (h_ne : ∀ I ∈ F, I.Nonempty)
    (h_down : ∀ I ∈ F, ∀ J ⊆ I, J.Nonempty → J ∈ F) :
    IsCompact (stdBasisComplex F h_ne h_down).space := by
  unfold Geometry.SimplicialComplex.space
  exact (stdBasisComplex_faces_finite F h_ne h_down).isCompact_biUnion fun s _ =>
    Set.Finite.isCompact_convexHull ℝ s.finite_toSet

lemma stdBasisComplex_mem_facets_iff {d : ℕ} (F : Set (Finset (Fin d)))
    (h_ne : ∀ I ∈ F, I.Nonempty)
    (h_down : ∀ I ∈ F, ∀ J ⊆ I, J.Nonempty → J ∈ F)
    (s : Finset (E d)) :
    s ∈ (stdBasisComplex F h_ne h_down).facets ↔
      ∃ I ∈ F, s = I.image stdBasis ∧ ∀ J ∈ F, I ⊆ J → I = J := by
  rw [Geometry.SimplicialComplex.mem_facets]
  constructor
  · rintro ⟨⟨I, hI, rfl⟩, hmax⟩
    refine ⟨I, hI, rfl, fun J hJ hIJ => ?_⟩
    have hEq : I.image stdBasis = J.image stdBasis :=
      hmax (J.image stdBasis) ⟨J, hJ, rfl⟩ (Finset.image_subset_image hIJ)
    ext k
    constructor
    · intro hk; exact hIJ hk
    · intro hk
      have hmem : stdBasis k ∈ I.image stdBasis := by
        rw [hEq]
        exact Finset.mem_image_of_mem stdBasis hk
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hjk⟩
      exact stdBasis_injective hjk ▸ hj
  · rintro ⟨I, hI, rfl, hmax⟩
    refine ⟨⟨I, hI, rfl⟩, ?_⟩
    rintro t ⟨J, hJ, rfl⟩ hsub
    have hIJ : I ⊆ J := by
      intro k hk
      have := hsub (Finset.mem_image_of_mem stdBasis hk)
      rcases Finset.mem_image.mp this with ⟨j, hj, hjk⟩
      exact stdBasis_injective hjk ▸ hj
    rw [hmax J hJ hIJ]

lemma H1_empty (n m : ℕ) :
    ∃ (d : ℕ) (K : Geometry.SimplicialComplex ℝ (E d)) (_h : K.space ≃ₜ (∅ : Set (E m))),
      K.faces.Finite ∧ (∀ s ∈ K.facets, s.card = n + 1) := by
  have hbot : (⊥ : Geometry.SimplicialComplex ℝ (E 0)).space = ∅ :=
    Geometry.SimplicialComplex.space_bot
  refine ⟨0, ⊥, ?_, ?_, ?_⟩
  · exact
      { toFun := fun ⟨x, hx⟩ => by rw [hbot] at hx; exact hx.elim
        invFun := fun ⟨_, hx⟩ => hx.elim
        left_inv := fun ⟨x, hx⟩ => by rw [hbot] at hx; exact hx.elim
        right_inv := fun ⟨_, hx⟩ => hx.elim
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
  · simp [Geometry.SimplicialComplex.faces_bot]
  · simp [Geometry.SimplicialComplex.facets_bot]

lemma H1_zero (m : ℕ) (M : Set (E m)) (hcomp : IsCompact M)
    (hpatch : ∀ x ∈ M, ∃ f : E 0 → E m, OrthonormalPatch M x f) :
    ∃ (d : ℕ) (K : Geometry.SimplicialComplex ℝ (E d)) (_h : K.space ≃ₜ M),
      K.faces.Finite ∧ (∀ s ∈ K.facets, s.card = 0 + 1) := by
  classical
  have hdisc : ∀ x ∈ M, ∃ W : Set (E m), IsOpen W ∧ x ∈ W ∧ W ∩ M ⊆ {x} := by
    intro x hx
    rcases hpatch x hx with ⟨f, hf0, _, U, _, _, _, _, _, hnhds⟩
    have hsub : f '' U ⊆ {x} := by
      rintro y ⟨u, _, rfl⟩
      have hu : u = 0 := Subsingleton.elim u 0
      simp [hu, hf0]
    have hmem : ({x} : Set (E m)) ∈ 𝓝[M] x := Filter.mem_of_superset hnhds hsub
    rw [mem_nhdsWithin] at hmem
    rcases hmem with ⟨W, hWopen, hxW, hWsub⟩
    exact ⟨W, hWopen, hxW, hWsub⟩
  have hfin : M.Finite := by
    let W : M → Set (E m) := fun x => Classical.choose (hdisc x.1 x.2)
    have hWopen : ∀ x : M, IsOpen (W x) := fun x => (Classical.choose_spec (hdisc x.1 x.2)).1
    have hWx : ∀ x : M, x.1 ∈ W x := fun x => (Classical.choose_spec (hdisc x.1 x.2)).2.1
    have hWsub : ∀ x : M, W x ∩ M ⊆ {x.1} := fun x => (Classical.choose_spec (hdisc x.1 x.2)).2.2
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover W hWopen (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hWx ⟨y, hy⟩⟩)
    apply Set.Finite.subset (t.finite_toSet.image Subtype.val)
    intro y hy
    have hycov := ht hy
    simp only [Set.mem_iUnion] at hycov
    rcases hycov with ⟨a, hat, hyW⟩
    have hya : y = a.1 := Set.mem_singleton_iff.mp (hWsub a ⟨hyW, hy⟩)
    exact ⟨a, hat, hya.symm⟩
  let eM : Fin hfin.toFinset.card ≃ M :=
    (hfin.toFinset.equivFin.symm).trans
      { toFun := fun x => ⟨x.1, hfin.mem_toFinset.mp x.2⟩
        invFun := fun x => ⟨x.1, hfin.mem_toFinset.mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let d := hfin.toFinset.card
  let F : Set (Finset (Fin d)) := { I | ∃ k : Fin d, I = {k} }
  have h_ne : ∀ I ∈ F, I.Nonempty := by
    rintro I ⟨k, rfl⟩; exact Finset.singleton_nonempty k
  have h_down : ∀ I ∈ F, ∀ J ⊆ I, J.Nonempty → J ∈ F := by
    rintro I ⟨k, rfl⟩ J hJI hJne
    rcases hJne with ⟨j, hj⟩
    have hjk : j = k := Finset.mem_singleton.mp (hJI hj)
    refine ⟨k, Finset.Subset.antisymm hJI ?_⟩
    rw [Finset.singleton_subset_iff, ← hjk]
    exact hj
  let K := stdBasisComplex F h_ne h_down
  have hKspace : ∀ x : E d, x ∈ K.space ↔ ∃ k : Fin d, x = stdBasis k := by
    intro x
    rw [stdBasisComplex_mem_space_iff]
    constructor
    · rintro ⟨_, hx1, I, ⟨k, rfl⟩, hsupp⟩
      refine ⟨k, ?_⟩
      have hxk : x.ofLp k = 1 := by
        rw [← hx1]
        symm
        apply Finset.sum_eq_single k
        · intro j _ hjk
          by_contra hne
          exact hjk (Finset.mem_singleton.mp (hsupp j hne))
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      ext j
      simp only [stdBasis, PiLp.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp [hxk]
      · simp only [if_neg hjk]
        by_contra hne
        exact hjk (Finset.mem_singleton.mp (hsupp j hne))
    · rintro ⟨k, rfl⟩
      refine ⟨?_, ?_, {k}, ⟨k, rfl⟩, ?_⟩
      · intro j; simp only [stdBasis, PiLp.single_apply]; split_ifs <;> norm_num
      · simp [stdBasis]
      · intro j hj
        simp only [stdBasis, PiLp.single_apply] at hj
        by_contra hjk
        have : j ≠ k := fun h => hjk (Finset.mem_singleton.mpr h)
        simp [this] at hj
  let eK : Fin d ≃ K.space :=
    { toFun := fun k => ⟨stdBasis k, (hKspace _).mpr ⟨k, rfl⟩⟩
      invFun := fun x => Classical.choose ((hKspace x.1).mp x.2)
      left_inv := fun k => stdBasis_injective (Classical.choose_spec ((hKspace _).mp ((hKspace _).mpr ⟨k, rfl⟩))).symm
      right_inv := fun x => Subtype.ext (Classical.choose_spec ((hKspace x.1).mp x.2)).symm }
  let g : K.space ≃ M := eK.symm.trans eM
  have : DiscreteTopology K.space := by
    have hfinK : K.space.Finite := by
      have : K.space = Set.range (@stdBasis d) := by
        ext x; exact (hKspace x).trans (by simp [Set.mem_range, eq_comm])
      rw [this]
      exact Set.finite_range _
    have : Finite K.space := Set.finite_coe_iff.mpr hfinK
    exact Finite.instDiscreteTopology
  have : DiscreteTopology M := by
    have : Finite M := Set.finite_coe_iff.mpr hfin
    exact Finite.instDiscreteTopology
  refine ⟨d, K,
    { toEquiv := g
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology },
    stdBasisComplex_faces_finite F h_ne h_down, ?_⟩
  intro s hs
  rw [stdBasisComplex_mem_facets_iff] at hs
  rcases hs with ⟨I, ⟨k, rfl⟩, rfl, _⟩
  simp

/-! #### Module 1: Uniform Local Graph Representation -/

structure LocalGraph (n : ℕ) {m : ℕ} (M : Set (E m)) (x : E m) (r K : ℝ) where
  L : E n →ₗᵢ[ℝ] E m
  φ : E n → E m
  ortho : ∀ z w, ⟪L w, φ z⟫_ℝ = 0
  φ_zero : φ 0 = 0
  φ_bound : ∀ z ∈ Metric.ball (0 : E n) r, ‖φ z‖ ≤ K * ‖z‖ ^ 2
  φ_lip : ∀ z₁ ∈ Metric.ball (0 : E n) r, ∀ z₂ ∈ Metric.ball (0 : E n) r,
    ‖φ z₁ - φ z₂‖ ≤ K * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖
  mem_M : ∀ z ∈ Metric.ball (0 : E n) r, x + L z + φ z ∈ M
  repr : ∀ y ∈ M, ‖y - x‖ < r →
    y = x + L (L.toContinuousLinearMap.adjoint (y - x)) +
        φ (L.toContinuousLinearMap.adjoint (y - x))

lemma linearIsometry_adjoint_comp_self {n m : ℕ} (L : E n →ₗᵢ[ℝ] E m) (z : E n) :
    L.toContinuousLinearMap.adjoint (L z) = z := by
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact L.inner_map_map w z

lemma linearIsometry_norm_adjoint_le {n m : ℕ} (L : E n →ₗᵢ[ℝ] E m) (v : E m) :
    ‖L.toContinuousLinearMap.adjoint v‖ ≤ ‖v‖ := by
  have h1 : ‖L.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have h2 : ‖L.toContinuousLinearMap.adjoint‖ = ‖L.toContinuousLinearMap‖ :=
    ContinuousLinearMap.adjoint.norm_map L.toContinuousLinearMap
  calc ‖L.toContinuousLinearMap.adjoint v‖
      ≤ ‖L.toContinuousLinearMap.adjoint‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖v‖ := by rw [h2]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
    _ = ‖v‖ := one_mul _

lemma linearIsometry_adjoint_sub_self_ortho {n m : ℕ} (L : E n →ₗᵢ[ℝ] E m) (v : E m) (w : E n) :
    ⟪L w, v - L (L.toContinuousLinearMap.adjoint v)⟫_ℝ = 0 := by
  rw [inner_sub_right, L.inner_map_map, ContinuousLinearMap.adjoint_inner_right]
  exact sub_self _

lemma linearIsometry_norm_sub_proj_le {n m : ℕ} (L : E n →ₗᵢ[ℝ] E m) (v : E m) :
    ‖v - L (L.toContinuousLinearMap.adjoint v)‖ ≤ ‖v‖ := by
  have hpyth : ‖v‖ ^ 2 = ‖L (L.toContinuousLinearMap.adjoint v)‖ ^ 2 +
      ‖v - L (L.toContinuousLinearMap.adjoint v)‖ ^ 2 := by
    have hadd : L (L.toContinuousLinearMap.adjoint v) + (v - L (L.toContinuousLinearMap.adjoint v)) = v :=
      add_sub_cancel _ _
    have horth : ⟪L (L.toContinuousLinearMap.adjoint v), v - L (L.toContinuousLinearMap.adjoint v)⟫_ℝ = 0 :=
      linearIsometry_adjoint_sub_self_ortho L v _
    calc ‖v‖ ^ 2
        = ‖L (L.toContinuousLinearMap.adjoint v) + (v - L (L.toContinuousLinearMap.adjoint v))‖ ^ 2 := by rw [hadd]
      _ = ‖L (L.toContinuousLinearMap.adjoint v)‖ ^ 2 + 2 * ⟪L (L.toContinuousLinearMap.adjoint v), v - L (L.toContinuousLinearMap.adjoint v)⟫_ℝ +
          ‖v - L (L.toContinuousLinearMap.adjoint v)‖ ^ 2 := norm_add_sq_real _ _
      _ = ‖L (L.toContinuousLinearMap.adjoint v)‖ ^ 2 + ‖v - L (L.toContinuousLinearMap.adjoint v)‖ ^ 2 := by
          rw [horth]; ring
  nlinarith [norm_nonneg v, norm_nonneg (v - L (L.toContinuousLinearMap.adjoint v)),
    norm_nonneg (L (L.toContinuousLinearMap.adjoint v))]

lemma linearIsometry_adjoint_of_mem_range {n m : ℕ} (L : E n →ₗᵢ[ℝ] E m) {v : E m}
    (hv : v ∈ LinearMap.range L.toLinearMap) :
    L (L.toContinuousLinearMap.adjoint v) = v := by
  rcases hv with ⟨z, rfl⟩
  exact congrArg L (linearIsometry_adjoint_comp_self L z)

lemma exists_linearIsometry_range_eq {n m : ℕ} (A : E n →L[ℝ] E m)
    (hinj : Function.Injective A) :
    ∃ L : E n →ₗᵢ[ℝ] E m, LinearMap.range L.toLinearMap = LinearMap.range A.toLinearMap := by
  let S : Submodule ℝ (E m) := LinearMap.range A.toLinearMap
  have hdim : Module.finrank ℝ S = n := by
    have h1 : Module.finrank ℝ S = Module.finrank ℝ (E n) :=
      LinearMap.finrank_range_of_inj hinj
    rw [h1, finrank_euclideanSpace_fin]
  let b := stdOrthonormalBasis ℝ S
  let eFin : Fin n ≃ Fin (Module.finrank ℝ S) := finCongr hdim.symm
  let eEuc : E n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) :=
    LinearIsometryEquiv.piLpCongrLeft (p := 2) ℝ ℝ eFin
  let L0 : E n →ₗᵢ[ℝ] S := b.repr.symm.toLinearIsometry.comp eEuc.toLinearIsometry
  let L : E n →ₗᵢ[ℝ] E m := S.subtypeₗᵢ.comp L0
  refine ⟨L, ?_⟩
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact (L0 z).2
  · intro v hv
    let s : S := ⟨v, hv⟩
    let w : E n := eEuc.symm (b.repr s)
    refine ⟨w, ?_⟩
    change ((b.repr.symm (eEuc w) : S) : E m) = v
    simp [w, s]

private lemma local_graph_contraction_aux {n m : ℕ}
    (f : E n → E m) (u₀ : E n) (ρ r₁ C₂ : ℝ)
    (hr₁pos : 0 < r₁) (hC₂_pos : 0 < C₂)
    (hr₁ρ : r₁ ≤ ρ / 4) (hr₁C₂ : r₁ ≤ 1 / (8 * C₂))
    (hu₀norm : ‖u₀‖ < ρ / 2)
    (hdiff_on_cb : ∀ u ∈ Metric.closedBall (0 : E n) ρ, DifferentiableAt ℝ f u)
    (hfd_shift_lip : ∀ v ∈ Metric.closedBall (0 : E n) r₁,
      ‖fderiv ℝ f (u₀ + v) - fderiv ℝ f u₀‖ ≤ C₂ * ‖v‖)
    (L : E n →ₗᵢ[ℝ] E m)
    (B : E n ≃L[ℝ] E n)
    (hB_apply : ∀ v, B v = L.toContinuousLinearMap.adjoint (fderiv ℝ f u₀ v))
    (hBsymm_norm : ∀ w : E n, ‖B.symm w‖ ≤ (4 / 3 : ℝ) * ‖w‖) :
    ∃ H : E n → E n,
      (∀ z ∈ Metric.closedBall (0 : E n) (r₁ / 4), H z ∈ Metric.closedBall (0 : E n) r₁) ∧
      (∀ z ∈ Metric.closedBall (0 : E n) (r₁ / 4),
        L.toContinuousLinearMap.adjoint (f (u₀ + H z) - f u₀) = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E n) (r₁ / 4), ∀ v ∈ Metric.closedBall (0 : E n) r₁,
        L.toContinuousLinearMap.adjoint (f (u₀ + v) - f u₀) = z → v = H z) ∧
      H 0 = 0 ∧
      (∀ z₁ ∈ Metric.closedBall (0 : E n) (r₁ / 4), ∀ z₂ ∈ Metric.closedBall (0 : E n) (r₁ / 4),
        ‖H z₁ - H z₂‖ ≤ 2 * ‖z₁ - z₂‖) := by
  let P : E m →L[ℝ] E n := L.toContinuousLinearMap.adjoint
  let A₀ : E n →L[ℝ] E m := fderiv ℝ f u₀
  let S_ball := Metric.closedBall (0 : E n) r₁
  have hcb_shift : ∀ v ∈ S_ball, u₀ + v ∈ Metric.closedBall (0 : E n) ρ := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    have hρnn : 0 ≤ ρ := by linarith [norm_nonneg u₀]
    calc ‖u₀ + v‖ ≤ ‖u₀‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ρ / 2 + ρ / 4 := by linarith
      _ ≤ ρ := by linarith
  let G : E n → E n := fun v => P (f (u₀ + v) - f u₀)
  have hG_fderiv : ∀ v ∈ S_ball, HasFDerivAt G (P.comp (fderiv ℝ f (u₀ + v))) v := by
    intro v hv
    have h1 : HasFDerivAt (fun w => u₀ + w) (ContinuousLinearMap.id ℝ (E n)) v :=
      (hasFDerivAt_id v).const_add u₀
    have h2 : HasFDerivAt f (fderiv ℝ f (u₀ + v)) (u₀ + v) :=
      (hdiff_on_cb (u₀ + v) (hcb_shift v hv)).hasFDerivAt
    have h3 : HasFDerivAt (fun w => f (u₀ + w) - f u₀) (fderiv ℝ f (u₀ + v)) v := by
      simpa using (h2.comp v h1).sub_const (f u₀)
    exact P.hasFDerivAt.comp v h3
  have hT₀_lip : ∀ v₁ ∈ S_ball, ∀ v₂ ∈ S_ball,
      ‖(v₁ - B.symm (G v₁)) - (v₂ - B.symm (G v₂))‖ ≤ (1 / 6 : ℝ) * ‖v₁ - v₂‖ := by
    intro v₁ hv₁ v₂ hv₂
    let T₀ : E n → E n := fun v => v - B.symm (G v)
    have hfdT₀ : ∀ v ∈ S_ball,
        HasFDerivAt T₀ (ContinuousLinearMap.id ℝ (E n) -
          (B.symm : E n →L[ℝ] E n).comp (P.comp (fderiv ℝ f (u₀ + v)))) v := fun v hv =>
      (hasFDerivAt_id v).sub ((B.symm : E n →L[ℝ] E n).hasFDerivAt.comp v (hG_fderiv v hv))
    have hC₂r₁ : C₂ * r₁ ≤ 1 / 8 := by
      have h1 : C₂ * r₁ ≤ C₂ * (1 / (8 * C₂)) := mul_le_mul_of_nonneg_left hr₁C₂ hC₂_pos.le
      have h2 : C₂ * (1 / (8 * C₂)) = 1 / 8 := by field_simp
      linarith
    exact (convex_closedBall (0 : E n) r₁).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := T₀)
      (fun v hv => (hfdT₀ v hv).differentiableAt)
      (fun v hv => by
        rw [(hfdT₀ v hv).fderiv]
        have heq : ContinuousLinearMap.id ℝ (E n) -
            (B.symm : E n →L[ℝ] E n).comp (P.comp (fderiv ℝ f (u₀ + v))) =
            (B.symm : E n →L[ℝ] E n).comp (P.comp (A₀ - fderiv ℝ f (u₀ + v))) := by
          ext1 w
          simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.comp_apply, map_sub]
          have hBA : B.symm (P (A₀ w)) = w := by
            rw [← hB_apply w]
            exact B.symm_apply_apply w
          change w - B.symm (P ((fderiv ℝ f (u₀ + v)) w)) =
            B.symm (P (A₀ w)) - B.symm (P ((fderiv ℝ f (u₀ + v)) w))
          rw [hBA]
        rw [heq]
        apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro w
        have hvle : ‖v‖ ≤ r₁ := by simpa [S_ball, Metric.mem_closedBall, dist_zero_right] using hv
        calc ‖B.symm (P ((A₀ - fderiv ℝ f (u₀ + v)) w))‖
            ≤ (4 / 3 : ℝ) * ‖P ((A₀ - fderiv ℝ f (u₀ + v)) w)‖ := hBsymm_norm _
          _ ≤ (4 / 3 : ℝ) * ‖(A₀ - fderiv ℝ f (u₀ + v)) w‖ :=
              mul_le_mul_of_nonneg_left (linearIsometry_norm_adjoint_le L _) (by norm_num)
          _ ≤ (4 / 3 : ℝ) * (‖fderiv ℝ f (u₀ + v) - A₀‖ * ‖w‖) := by
              have hsub : ‖(A₀ - fderiv ℝ f (u₀ + v)) w‖ ≤ ‖A₀ - fderiv ℝ f (u₀ + v)‖ * ‖w‖ :=
                ContinuousLinearMap.le_opNorm _ _
              rw [norm_sub_rev] at hsub
              exact mul_le_mul_of_nonneg_left hsub (by norm_num)
          _ ≤ (4 / 3 : ℝ) * (C₂ * ‖v‖ * ‖w‖) := by gcongr; exact hfd_shift_lip v hv
          _ ≤ (4 / 3 : ℝ) * (C₂ * r₁ * ‖w‖) := by gcongr
          _ ≤ (4 / 3 : ℝ) * ((1 / 8 : ℝ) * ‖w‖) := by gcongr
          _ = (1 / 6 : ℝ) * ‖w‖ := by ring)
      hv₂ hv₁
  have hT_contr : ∀ z ∈ Metric.closedBall (0 : E n) (r₁ / 4),
      ∃ H_z ∈ S_ball, G H_z = z ∧ ∀ v ∈ S_ball, G v = z → v = H_z := by
    intro z hz
    have hznorm : ‖z‖ ≤ r₁ / 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    let T : E n → E n := fun v => v - B.symm (G v) + B.symm z
    have hT_lip : ∀ v₁ ∈ S_ball, ∀ v₂ ∈ S_ball, ‖T v₁ - T v₂‖ ≤ (1 / 6 : ℝ) * ‖v₁ - v₂‖ := by
      intro v₁ hv₁ v₂ hv₂
      have heq : T v₁ - T v₂ = (v₁ - B.symm (G v₁)) - (v₂ - B.symm (G v₂)) := by
        simp only [T]; abel
      rw [heq]
      exact hT₀_lip v₁ hv₁ v₂ hv₂
    have hT_maps : ∀ v ∈ S_ball, T v ∈ S_ball := by
      intro v hv
      have hG0 : G 0 = 0 := by simp [G]
      have hT0 : ‖T 0‖ ≤ r₁ / 3 := by
        have : T 0 = B.symm z := by simp [T, hG0]
        rw [this]
        calc ‖B.symm z‖ ≤ (4 / 3 : ℝ) * ‖z‖ := hBsymm_norm z
          _ ≤ (4 / 3 : ℝ) * (r₁ / 4) := by linarith
          _ = r₁ / 3 := by ring
      have hdiff := hT_lip v hv 0 (Metric.mem_closedBall_self hr₁pos.le)
      have hvle : ‖v‖ ≤ r₁ := by simpa [S_ball, Metric.mem_closedBall, dist_zero_right] using hv
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖T v‖ = ‖(T v - T 0) + T 0‖ := by abel_nf
        _ ≤ ‖T v - T 0‖ + ‖T 0‖ := norm_add_le _ _
        _ ≤ (1 / 6 : ℝ) * ‖v - 0‖ + r₁ / 3 := by linarith
        _ ≤ (1 / 6 : ℝ) * r₁ + r₁ / 3 := by rw [sub_zero]; linarith
        _ ≤ r₁ := by linarith
    let Tsub : S_ball → S_ball := fun v => ⟨T v.1, hT_maps v.1 v.2⟩
    have : Nonempty S_ball := ⟨⟨0, Metric.mem_closedBall_self hr₁pos.le⟩⟩
    have : CompleteSpace S_ball := (Metric.isClosed_closedBall).completeSpace_coe
    have hcontr : ContractingWith (⟨1 / 6, by norm_num⟩ : NNReal) Tsub := by
      refine ⟨by exact_mod_cast (by norm_num : (1 / 6 : ℝ) < 1), ?_⟩
      apply LipschitzWith.of_dist_le_mul
      intro v₁ v₂
      change ‖T v₁.1 - T v₂.1‖ ≤ (1 / 6 : ℝ) * ‖v₁.1 - v₂.1‖
      exact hT_lip v₁.1 v₁.2 v₂.1 v₂.2
    let fp := ContractingWith.fixedPoint Tsub hcontr
    have hfp_eq : T fp.1 = fp.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
    have hG_fp : G fp.1 = z := by
      have h0 : B.symm z - B.symm (G fp.1) = 0 := by
        have hsub : T fp.1 - fp.1 = 0 := sub_eq_zero.mpr hfp_eq
        have heq : T fp.1 - fp.1 = B.symm z - B.symm (G fp.1) := by simp only [T]; abel
        rwa [heq] at hsub
      have h1 : B.symm (z - G fp.1) = 0 := by rw [map_sub]; exact h0
      have h2 : z - G fp.1 = 0 := by simpa using congrArg B h1
      exact (sub_eq_zero.mp h2).symm
    refine ⟨fp.1, fp.2, hG_fp, fun v hv hGv => ?_⟩
    have hv_fix : Function.IsFixedPt Tsub ⟨v, hv⟩ := by
      apply Subtype.ext
      change v - B.symm (G v) + B.symm z = v
      rw [hGv, sub_add_cancel]
    exact congrArg Subtype.val (hcontr.fixedPoint_unique hv_fix)
  classical
  let H : E n → E n := fun z =>
    if hz : z ∈ Metric.closedBall (0 : E n) (r₁ / 4) then Classical.choose (hT_contr z hz) else 0
  have hH_mem : ∀ z ∈ Metric.closedBall (0 : E n) (r₁ / 4), H z ∈ S_ball := fun z hz => by
    simp only [H, dif_pos hz]; exact (Classical.choose_spec (hT_contr z hz)).1
  have hH_G : ∀ z ∈ Metric.closedBall (0 : E n) (r₁ / 4), G (H z) = z := fun z hz => by
    simp only [H, dif_pos hz]; exact (Classical.choose_spec (hT_contr z hz)).2.1
  have hH_uniq : ∀ z ∈ Metric.closedBall (0 : E n) (r₁ / 4), ∀ v ∈ S_ball, G v = z → v = H z :=
    fun z hz v hv hGv => by
      simp only [H, dif_pos hz]; exact (Classical.choose_spec (hT_contr z hz)).2.2 v hv hGv
  have hH_zero : H 0 = 0 :=
    (hH_uniq 0 (Metric.mem_closedBall_self (by positivity)) 0
      (Metric.mem_closedBall_self hr₁pos.le) (by simp [G])).symm
  refine ⟨H, hH_mem, hH_G, hH_uniq, hH_zero, ?_⟩
  intro z₁ hz₁ z₂ hz₂
  let v₁ := H z₁
  let v₂ := H z₂
  have hEq : v₁ - v₂ = ((v₁ - B.symm (G v₁)) - (v₂ - B.symm (G v₂))) + B.symm (z₁ - z₂) := by
    simp only [v₁, v₂, hH_G z₁ hz₁, hH_G z₂ hz₂, map_sub]
    abel
  have hnorm : ‖v₁ - v₂‖ ≤ (1 / 6 : ℝ) * ‖v₁ - v₂‖ + (4 / 3 : ℝ) * ‖z₁ - z₂‖ := by
    calc ‖v₁ - v₂‖
        = ‖((v₁ - B.symm (G v₁)) - (v₂ - B.symm (G v₂))) + B.symm (z₁ - z₂)‖ := by rw [hEq]
      _ ≤ ‖(v₁ - B.symm (G v₁)) - (v₂ - B.symm (G v₂))‖ + ‖B.symm (z₁ - z₂)‖ := norm_add_le _ _
      _ ≤ (1 / 6 : ℝ) * ‖v₁ - v₂‖ + (4 / 3 : ℝ) * ‖z₁ - z₂‖ :=
          add_le_add (hT₀_lip v₁ (hH_mem z₁ hz₁) v₂ (hH_mem z₂ hz₂)) (hBsymm_norm _)
  change ‖v₁ - v₂‖ ≤ 2 * ‖z₁ - z₂‖
  linarith [norm_nonneg (z₁ - z₂)]

private lemma local_graph_psi_lip_aux {n m : ℕ}
    (f : E n → E m) (u₀ : E n) (ρ r₁ C₂ : ℝ)
    (hC₂_pos : 0 < C₂) (hr₁ρ : r₁ ≤ ρ / 4) (hu₀norm : ‖u₀‖ < ρ / 2)
    (hdiff_on_cb : ∀ u ∈ Metric.closedBall (0 : E n) ρ, DifferentiableAt ℝ f u)
    (hfd_shift_lip : ∀ v ∈ Metric.closedBall (0 : E n) r₁,
      ‖fderiv ℝ f (u₀ + v) - fderiv ℝ f u₀‖ ≤ C₂ * ‖v‖)
    (L : E n →ₗᵢ[ℝ] E m)
    (hQA₀ : (ContinuousLinearMap.id ℝ (E m) -
      L.toContinuousLinearMap.comp L.toContinuousLinearMap.adjoint).comp (fderiv ℝ f u₀) = 0)
    (v₁ : E n) (hv₁ : v₁ ∈ Metric.closedBall (0 : E n) r₁)
    (v₂ : E n) (hv₂ : v₂ ∈ Metric.closedBall (0 : E n) r₁) :
    let Q := ContinuousLinearMap.id ℝ (E m) -
      L.toContinuousLinearMap.comp L.toContinuousLinearMap.adjoint
    ‖Q (f (u₀ + v₁) - f u₀) - Q (f (u₀ + v₂) - f u₀)‖ ≤
      C₂ * (‖v₁‖ + ‖v₂‖) * ‖v₁ - v₂‖ := by
  intro Q
  let S_ball := Metric.closedBall (0 : E n) r₁
  have hcb_shift : ∀ v ∈ S_ball, u₀ + v ∈ Metric.closedBall (0 : E n) ρ := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    have hρnn : 0 ≤ ρ := by linarith [norm_nonneg u₀]
    calc ‖u₀ + v‖ ≤ ‖u₀‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ρ / 2 + ρ / 4 := by linarith
      _ ≤ ρ := by linarith
  let ψ : E n → E m := fun v => Q (f (u₀ + v) - f u₀)
  have hψ_fderiv : ∀ v ∈ S_ball, HasFDerivAt ψ (Q.comp (fderiv ℝ f (u₀ + v))) v := by
    intro v hv
    have h1 : HasFDerivAt (fun w => u₀ + w) (ContinuousLinearMap.id ℝ (E n)) v :=
      (hasFDerivAt_id v).const_add u₀
    have h2 : HasFDerivAt f (fderiv ℝ f (u₀ + v)) (u₀ + v) :=
      (hdiff_on_cb (u₀ + v) (hcb_shift v hv)).hasFDerivAt
    have h3 : HasFDerivAt (fun w => f (u₀ + w) - f u₀) (fderiv ℝ f (u₀ + v)) v := by
      simpa using (h2.comp v h1).sub_const (f u₀)
    exact Q.hasFDerivAt.comp v h3
  let R := ‖v₁‖ + ‖v₂‖
  have hRnn : 0 ≤ R := add_nonneg (norm_nonneg v₁) (norm_nonneg v₂)
  have hseg_sub : segment ℝ v₂ v₁ ⊆ S_ball :=
    (convex_closedBall (0 : E n) r₁).segment_subset hv₂ hv₁
  have hseg_norm : ∀ v ∈ segment ℝ v₂ v₁, ‖v‖ ≤ R := by
    intro v hv
    rw [segment_eq_image'] at hv
    rcases hv with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    dsimp only
    have hcomb : v₂ + t • (v₁ - v₂) = (1 - t) • v₂ + t • v₁ := by module
    rw [hcomb]
    calc ‖(1 - t) • v₂ + t • v₁‖
        ≤ ‖(1 - t) • v₂‖ + ‖t • v₁‖ := norm_add_le _ _
      _ = (1 - t) * ‖v₂‖ + t * ‖v₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ ≤ 1 * ‖v₂‖ + 1 * ‖v₁‖ := by nlinarith [norm_nonneg v₁, norm_nonneg v₂]
      _ = R := by simp [R]; ring
  exact (convex_segment v₂ v₁).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ψ)
    (fun v hv => (hψ_fderiv v (hseg_sub hv)).differentiableAt)
    (fun v hv => by
      rw [(hψ_fderiv v (hseg_sub hv)).fderiv]
      have heq : Q.comp (fderiv ℝ f (u₀ + v)) = Q.comp (fderiv ℝ f (u₀ + v) - fderiv ℝ f u₀) := by
        rw [ContinuousLinearMap.comp_sub, hQA₀, sub_zero]
      rw [heq]
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₂_pos.le hRnn)
      intro w
      calc ‖Q ((fderiv ℝ f (u₀ + v) - fderiv ℝ f u₀) w)‖
          ≤ ‖(fderiv ℝ f (u₀ + v) - fderiv ℝ f u₀) w‖ := linearIsometry_norm_sub_proj_le L _
        _ ≤ ‖fderiv ℝ f (u₀ + v) - fderiv ℝ f u₀‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₂ * ‖v‖ * ‖w‖ := by gcongr; exact hfd_shift_lip v (hseg_sub hv)
        _ ≤ C₂ * R * ‖w‖ := by gcongr; exact hseg_norm v hv)
    (left_mem_segment ℝ v₂ v₁) (right_mem_segment ℝ v₂ v₁)

lemma local_graph_near_patch {n m : ℕ} {M : Set (E m)} {x₀ : E m} {f : E n → E m}
    (hf : OrthonormalPatch M x₀ f) :
    ∃ (ε r K : ℝ), 0 < ε ∧ 0 < r ∧ 1 ≤ K ∧
      ∀ y ∈ M ∩ Metric.ball x₀ ε, Nonempty (LocalGraph n M y r K) := by
  rcases hf with ⟨hf0, hisom, U, hUopen, h0U, hsmooth, hemb, hfsub, hfnhds⟩
  have hC2 : ContDiffOn ℝ 2 f U := hsmooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfderiv_cont : ContinuousOn (fderiv ℝ f) U :=
    hC2.continuousOn_fderiv_of_isOpen hUopen (by norm_num)
  have hfderiv2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hC2.fderiv_of_isOpen hUopen (by norm_num)
    exact h1.continuousOn_fderiv_of_isOpen hUopen (by norm_num)
  have hfd_at0 : ContinuousAt (fderiv ℝ f) 0 := hfderiv_cont.continuousAt (hUopen.mem_nhds h0U)
  obtain ⟨ρ₁, hρ₁pos, hρ₁sub⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
  obtain ⟨ρ₂, hρ₂pos, hρ₂ball⟩ := Metric.continuousAt_iff.mp hfd_at0 (1 / 4) (by norm_num)
  let ρ : ℝ := min (ρ₁ / 2) (ρ₂ / 2)
  have hρpos : 0 < ρ := lt_min (half_pos hρ₁pos) (half_pos hρ₂pos)
  have hcb_sub_U : Metric.closedBall (0 : E n) ρ ⊆ U := fun u hu => hρ₁sub (by
    rw [Metric.mem_ball]
    calc dist u 0 ≤ ρ := Metric.mem_closedBall.mp hu
      _ ≤ ρ₁ / 2 := min_le_left _ _
      _ < ρ₁ := half_lt_self hρ₁pos)
  have hfd_close : ∀ u ∈ Metric.closedBall (0 : E n) ρ, ‖fderiv ℝ f u - fderiv ℝ f 0‖ ≤ 1 / 4 := by
    intro u hu
    have hlt : dist u 0 < ρ₂ := calc
      dist u 0 ≤ ρ := Metric.mem_closedBall.mp hu
      _ ≤ ρ₂ / 2 := min_le_right _ _
      _ < ρ₂ := half_lt_self hρ₂pos
    exact le_of_lt (by simpa [dist_eq_norm] using hρ₂ball hlt)
  have hnorm2_cont : ContinuousOn (fun u => ‖fderiv ℝ (fderiv ℝ f) u‖) (Metric.closedBall (0 : E n) ρ) :=
    (continuous_norm (E := E n →L[ℝ] E n →L[ℝ] E m)).comp_continuousOn (hfderiv2_cont.mono hcb_sub_U)
  obtain ⟨u_max, _, hu_max⟩ := (isCompact_closedBall (0 : E n) ρ).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hρpos.le) hnorm2_cont
  let C₂ : ℝ := max (‖fderiv ℝ (fderiv ℝ f) u_max‖) 1
  have hC₂_ge1 : 1 ≤ C₂ := le_max_right _ _
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one hC₂_ge1
  have hfd2_bound : ∀ u ∈ Metric.closedBall (0 : E n) ρ, ‖fderiv ℝ (fderiv ℝ f) u‖ ≤ C₂ :=
    fun u hu => le_trans (hu_max hu) (le_max_left _ _)
  have hnhds_ball : f '' Metric.ball (0 : E n) (ρ / 2) ∈ 𝓝[M] x₀ := by
    have hsubU : Metric.ball (0 : E n) (ρ / 2) ⊆ U := fun u hu => hcb_sub_U (Metric.mem_closedBall.mpr
      (le_trans (le_of_lt (Metric.mem_ball.mp hu)) (half_le_self hρpos.le)))
    let S_sub : Set U := (↑) ⁻¹' Metric.ball (0 : E n) (ρ / 2)
    have hSopen : IsOpen S_sub := Metric.isOpen_ball.preimage continuous_subtype_val
    obtain ⟨W, hWopen, hWeq⟩ := hemb.isInducing.isOpen_iff.mp hSopen
    have himg_eq : f '' Metric.ball (0 : E n) (ρ / 2) = W ∩ (f '' U) := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        have huU : u ∈ U := hsubU hu
        have huS : (⟨u, huU⟩ : U) ∈ S_sub := hu
        rw [← hWeq] at huS
        exact ⟨huS, u, huU, rfl⟩
      · rintro ⟨hyW, u, huU, rfl⟩
        have huS : (⟨u, huU⟩ : U) ∈ S_sub := by rw [← hWeq]; exact hyW
        exact ⟨u, huS, rfl⟩
    have hxW : x₀ ∈ W := by
      have : x₀ ∈ f '' Metric.ball (0 : E n) (ρ / 2) :=
        ⟨0, Metric.mem_ball_self (half_pos hρpos), hf0⟩
      rw [himg_eq] at this
      exact this.1
    rw [himg_eq]
    exact Filter.inter_mem (nhdsWithin_le_nhds (hWopen.mem_nhds hxW)) hfnhds
  rw [Metric.mem_nhdsWithin_iff] at hnhds_ball
  obtain ⟨ε₀, hε₀pos, hε₀sub⟩ := hnhds_ball
  let r₁ : ℝ := min (ρ / 4) (1 / (8 * C₂))
  have hr₁pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  let r : ℝ := min (ε₀ / 2) (r₁ / 4)
  have hrpos : 0 < r := lt_min (half_pos hε₀pos) (by positivity)
  let K : ℝ := 4 * C₂
  refine ⟨ε₀ / 2, r, K, half_pos hε₀pos, hrpos, by linarith, ?_⟩
  intro y hy
  have hyM : y ∈ M := hy.1
  have hyball : y ∈ Metric.ball x₀ (ε₀ / 2) := hy.2
  obtain ⟨u₀, hu₀ball, hfu₀⟩ := hε₀sub
    ⟨Metric.ball_subset_ball (half_le_self hε₀pos.le) hyball, hyM⟩
  have hu₀norm : ‖u₀‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₀ball
  have hu₀_cb : u₀ ∈ Metric.closedBall (0 : E n) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hdiff_on_cb : ∀ u ∈ Metric.closedBall (0 : E n) ρ, DifferentiableAt ℝ f u :=
    fun u hu => (hC2.differentiableOn (by norm_num)).differentiableAt (hUopen.mem_nhds (hcb_sub_U hu))
  have hdiff_fd_on_cb : ∀ u ∈ Metric.closedBall (0 : E n) ρ, DifferentiableAt ℝ (fderiv ℝ f) u := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hC2.fderiv_of_isOpen hUopen (by norm_num)
    exact fun u hu => (h1.differentiableOn (by norm_num)).differentiableAt (hUopen.mem_nhds (hcb_sub_U hu))
  have hf_lower : ∀ u₁ ∈ Metric.closedBall (0 : E n) ρ, ∀ u₂ ∈ Metric.closedBall (0 : E n) ρ,
      (3 / 4 : ℝ) * ‖u₁ - u₂‖ ≤ ‖f u₁ - f u₂‖ := by
    intro u₁ hu₁ u₂ hu₂
    let g : E n → E m := fun u => f u - fderiv ℝ f 0 u
    have hg_lip : ‖g u₁ - g u₂‖ ≤ (1 / 4 : ℝ) * ‖u₁ - u₂‖ :=
      (convex_closedBall (0 : E n) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g)
        (fun u hu => (hdiff_on_cb u hu).sub (fderiv ℝ f 0).differentiableAt)
        (fun u hu => by
          have hfdg : fderiv ℝ g u = fderiv ℝ f u - fderiv ℝ f 0 :=
            ((hdiff_on_cb u hu).hasFDerivAt.sub (fderiv ℝ f 0).hasFDerivAt).fderiv
          rw [hfdg]
          exact hfd_close u hu)
        hu₂ hu₁
    have hisom_norm : ‖fderiv ℝ f 0 (u₁ - u₂)‖ = ‖u₁ - u₂‖ := by
      simpa [dist_eq_norm] using hisom.dist_eq (u₁ - u₂) 0
    have htri : ‖fderiv ℝ f 0 (u₁ - u₂)‖ ≤ ‖f u₁ - f u₂‖ + ‖g u₁ - g u₂‖ := by
      have heq : fderiv ℝ f 0 (u₁ - u₂) = (f u₁ - f u₂) - (g u₁ - g u₂) := by
        simp only [g, map_sub]; abel
      rw [heq]
      exact norm_sub_le _ _
    linarith
  let A₀ : E n →L[ℝ] E m := fderiv ℝ f u₀
  have hA₀_lower : ∀ v : E n, (3 / 4 : ℝ) * ‖v‖ ≤ ‖A₀ v‖ := by
    intro v
    have h1 : ‖(A₀ - fderiv ℝ f 0) v‖ ≤ (1 / 4 : ℝ) * ‖v‖ :=
      le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul_of_nonneg_right (hfd_close u₀ hu₀_cb) (norm_nonneg v))
    have h2 : ‖fderiv ℝ f 0 v‖ = ‖v‖ := by simpa [dist_eq_norm] using hisom.dist_eq v 0
    have h3 : ‖fderiv ℝ f 0 v‖ ≤ ‖A₀ v‖ + ‖(A₀ - fderiv ℝ f 0) v‖ := by
      have heq : fderiv ℝ f 0 v = A₀ v - (A₀ - fderiv ℝ f 0) v := by
        simp only [FunLike.coe_sub, Pi.sub_apply]; abel
      rw [heq]
      exact norm_sub_le _ _
    linarith
  have hA₀_inj : Function.Injective A₀ := fun v₁ v₂ hv => by
    have h0 : A₀ (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    have hle := hA₀_lower (v₁ - v₂)
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  obtain ⟨L, hLrange⟩ := exists_linearIsometry_range_eq A₀ hA₀_inj
  let P : E m →L[ℝ] E n := L.toContinuousLinearMap.adjoint
  let Q : E m →L[ℝ] E m := ContinuousLinearMap.id ℝ (E m) - L.toContinuousLinearMap.comp P
  have hQA₀ : Q.comp A₀ = 0 := by
    ext1 v
    simp only [Q, ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply]
    have hmem : A₀ v ∈ LinearMap.range L.toLinearMap := hLrange ▸ ⟨v, rfl⟩
    change A₀ v - L (L.toContinuousLinearMap.adjoint (A₀ v)) = 0
    rw [linearIsometry_adjoint_of_mem_range L hmem, sub_self]
  let B_clm : E n →L[ℝ] E n := P.comp A₀
  have hB_lower : ∀ v : E n, (3 / 4 : ℝ) * ‖v‖ ≤ ‖B_clm v‖ := fun v => by
    have hmem : A₀ v ∈ LinearMap.range L.toLinearMap := hLrange ▸ ⟨v, rfl⟩
    have hLP : L (B_clm v) = A₀ v := linearIsometry_adjoint_of_mem_range L hmem
    have hnorm : ‖B_clm v‖ = ‖A₀ v‖ := by rw [← L.norm_map, hLP]
    rw [hnorm]; exact hA₀_lower v
  have hB_inj : Function.Injective B_clm := fun v₁ v₂ hv => by
    have h0 : B_clm (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    have hle := hB_lower (v₁ - v₂)
    rw [h0, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  let B : E n ≃L[ℝ] E n :=
    (LinearEquiv.ofBijective B_clm.toLinearMap ⟨hB_inj, LinearMap.injective_iff_surjective.mp hB_inj⟩).toContinuousLinearEquiv
  have hBsymm_norm : ∀ w : E n, ‖B.symm w‖ ≤ (4 / 3 : ℝ) * ‖w‖ := fun w => by
    have h1 := hB_lower (B.symm w)
    have h2 : B_clm (B.symm w) = w := B.apply_symm_apply w
    rw [h2] at h1; linarith
  have hcb_shift : ∀ v ∈ Metric.closedBall (0 : E n) r₁, u₀ + v ∈ Metric.closedBall (0 : E n) ρ := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
    have hr₁le : r₁ ≤ ρ / 4 := min_le_left _ _
    calc ‖u₀ + v‖ ≤ ‖u₀‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ρ / 2 + ρ / 4 := by linarith
      _ ≤ ρ := by linarith
  have hfd_shift_lip : ∀ v ∈ Metric.closedBall (0 : E n) r₁,
      ‖fderiv ℝ f (u₀ + v) - A₀‖ ≤ C₂ * ‖v‖ := fun v hv => by
    simpa [A₀] using (convex_closedBall (0 : E n) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      hdiff_fd_on_cb hfd2_bound hu₀_cb (hcb_shift v hv)
  obtain ⟨H, hH_mem, hH_G, hH_uniq, hH_zero, hH_lip⟩ :=
    local_graph_contraction_aux f u₀ ρ r₁ C₂ hr₁pos hC₂_pos (min_le_left _ _) (min_le_right _ _)
      hu₀norm hdiff_on_cb hfd_shift_lip L B (fun _ => rfl) hBsymm_norm
  let ψ : E n → E m := fun v => Q (f (u₀ + v) - f u₀)
  let φ : E n → E m := fun z => ψ (H z)
  have hr_le_r14 : r ≤ r₁ / 4 := min_le_right _ _
  have hball_sub_cb : Metric.ball (0 : E n) r ⊆ Metric.closedBall (0 : E n) (r₁ / 4) := fun z hz =>
    Metric.mem_closedBall.mpr (le_trans (le_of_lt (Metric.mem_ball.mp hz)) hr_le_r14)
  refine ⟨⟨L, φ, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z w
    exact linearIsometry_adjoint_sub_self_ortho L _ w
  · simp [φ, ψ, hH_zero]
  · intro z hz
    have hzcb := hball_sub_cb hz
    have h0cb : (0 : E n) ∈ Metric.closedBall (0 : E n) (r₁ / 4) := Metric.mem_closedBall_self (by positivity)
    have hHz : ‖H z‖ ≤ 2 * ‖z‖ := by simpa [hH_zero] using hH_lip z hzcb 0 h0cb
    have h1 := local_graph_psi_lip_aux f u₀ ρ r₁ C₂ hC₂_pos (min_le_left _ _) hu₀norm
      hdiff_on_cb hfd_shift_lip L hQA₀ (H z) (hH_mem z hzcb) 0 (Metric.mem_closedBall_self hr₁pos.le)
    simp only [add_zero, sub_self, map_zero, norm_zero, add_zero, sub_zero] at h1
    calc ‖φ z‖ ≤ C₂ * ‖H z‖ * ‖H z‖ := h1
      _ ≤ C₂ * (2 * ‖z‖) * (2 * ‖z‖) := by gcongr
      _ = K * ‖z‖ ^ 2 := by simp [K]; ring
  · intro z₁ hz₁ z₂ hz₂
    have hz₁cb := hball_sub_cb hz₁
    have hz₂cb := hball_sub_cb hz₂
    have h0cb : (0 : E n) ∈ Metric.closedBall (0 : E n) (r₁ / 4) := Metric.mem_closedBall_self (by positivity)
    have hHz₁ : ‖H z₁‖ ≤ 2 * ‖z₁‖ := by simpa [hH_zero] using hH_lip z₁ hz₁cb 0 h0cb
    have hHz₂ : ‖H z₂‖ ≤ 2 * ‖z₂‖ := by simpa [hH_zero] using hH_lip z₂ hz₂cb 0 h0cb
    have h1 := local_graph_psi_lip_aux f u₀ ρ r₁ C₂ hC₂_pos (min_le_left _ _) hu₀norm
      hdiff_on_cb hfd_shift_lip L hQA₀ (H z₁) (hH_mem z₁ hz₁cb) (H z₂) (hH_mem z₂ hz₂cb)
    have h2 := hH_lip z₁ hz₁cb z₂ hz₂cb
    calc ‖φ z₁ - φ z₂‖ ≤ C₂ * (‖H z₁‖ + ‖H z₂‖) * ‖H z₁ - H z₂‖ := h1
      _ ≤ C₂ * (2 * ‖z₁‖ + 2 * ‖z₂‖) * (2 * ‖z₁ - z₂‖) := by gcongr
      _ = K * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ := by simp [K]; ring
  · intro z hz
    have hzcb := hball_sub_cb hz
    have hGz : P (f (u₀ + H z) - f u₀) = z := hH_G z hzcb
    have hdecomp : y + L z + φ z = f (u₀ + H z) := by
      have hGzy : P (f (u₀ + H z) - y) = z := by rw [← hfu₀]; exact hGz
      calc y + L z + φ z
          = y + L (P (f (u₀ + H z) - y)) +
              ((f (u₀ + H z) - y) - L (P (f (u₀ + H z) - y))) := by
            simp only [φ, ψ, Q, FunLike.coe_sub, Pi.sub_apply,
              ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, hfu₀]
            rw [hGzy]
            rfl
        _ = f (u₀ + H z) := by abel
    rw [hdecomp]
    exact hfsub ⟨u₀ + H z, hcb_sub_U (hcb_shift (H z) (hH_mem z hzcb)), rfl⟩
  · intro y' hy'M hy'dist
    have hy'ball : y' ∈ Metric.ball x₀ ε₀ := by
      rw [Metric.mem_ball, dist_eq_norm] at hyball ⊢
      have hrle : r ≤ ε₀ / 2 := min_le_left _ _
      calc ‖y' - x₀‖ = ‖(y' - y) + (y - x₀)‖ := by abel_nf
        _ ≤ ‖y' - y‖ + ‖y - x₀‖ := norm_add_le _ _
        _ < r + ε₀ / 2 := add_lt_add hy'dist hyball
        _ ≤ ε₀ := by linarith
    obtain ⟨u', hu'ball, hfu'⟩ := hε₀sub ⟨hy'ball, hy'M⟩
    have hu'_cb : u' ∈ Metric.closedBall (0 : E n) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have : ‖u'‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu'ball
      linarith
    let v := u' - u₀
    have hv_norm : ‖v‖ ≤ r₁ := by
      have h1 := hf_lower u' hu'_cb u₀ hu₀_cb
      rw [hfu', hfu₀] at h1
      linarith
    have hv_mem : v ∈ Metric.closedBall (0 : E n) r₁ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv_norm
    let z := P (y' - y)
    have hz_mem : z ∈ Metric.closedBall (0 : E n) (r₁ / 4) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖P (y' - y)‖ ≤ ‖y' - y‖ := linearIsometry_norm_adjoint_le L _
        _ ≤ r := hy'dist.le
        _ ≤ r₁ / 4 := hr_le_r14
    have hGv : P (f (u₀ + v) - f u₀) = z := by simp only [v, z, add_sub_cancel, hfu', hfu₀]
    have hv_eq : v = H z := hH_uniq z hz_mem v hv_mem hGv
    have hu'_eq : u' = u₀ + H z := by rw [← hv_eq]; simp [v]
    have hHz : u₀ + H (P (y' - y)) = u' := hu'_eq.symm
    calc y' = y + L (P (y' - y)) + ((y' - y) - L (P (y' - y))) := by abel
      _ = y + L (L.toContinuousLinearMap.adjoint (y' - y)) +
            φ (L.toContinuousLinearMap.adjoint (y' - y)) := by
          simp only [φ, ψ, Q, FunLike.coe_sub, Pi.sub_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
          change y + L (P (y' - y)) + (y' - y - L (P (y' - y))) =
            y + L (P (y' - y)) + (f (u₀ + H (P (y' - y))) - f u₀ -
              L (P (f (u₀ + H (P (y' - y))) - f u₀)))
          rw [hHz, hfu', hfu₀]

theorem exists_uniform_local_graph {n m : ℕ} {M : Set (E m)}
    (hcomp : IsCompact M)
    (hpatch : ∀ x ∈ M, ∃ f : E n → E m, OrthonormalPatch M x f) :
    ∃ (r₀ K : ℝ), 0 < r₀ ∧ 1 ≤ K ∧ ∀ x ∈ M, Nonempty (LocalGraph n M x r₀ K) := by
  classical
  by_cases hM : M = ∅
  · subst hM
    exact ⟨1, 1, zero_lt_one, le_refl 1, fun x hx => hx.elim⟩
  have hMne : M.Nonempty := Set.nonempty_iff_ne_empty.mpr hM
  have hloc : ∀ x : M, ∃ (ε r K : ℝ), 0 < ε ∧ 0 < r ∧ 1 ≤ K ∧
      ∀ y ∈ M ∩ Metric.ball x.1 ε, Nonempty (LocalGraph n M y r K) := fun x => by
    rcases hpatch x.1 x.2 with ⟨f, hf⟩
    exact local_graph_near_patch hf
  let ε : M → ℝ := fun x => Classical.choose (hloc x)
  let r : M → ℝ := fun x => Classical.choose (Classical.choose_spec (hloc x))
  let K : M → ℝ := fun x => Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc x)))
  have hεpos : ∀ x, 0 < ε x := fun x => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc x)))).1
  have hrpos : ∀ x, 0 < r x := fun x => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc x)))).2.1
  have hKge1 : ∀ x, 1 ≤ K x := fun x => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc x)))).2.2.1
  have hgraph : ∀ x, ∀ y ∈ M ∩ Metric.ball x.1 (ε x), Nonempty (LocalGraph n M y (r x) (K x)) :=
    fun x => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc x)))).2.2.2
  have hcover : M ⊆ ⋃ x : M, Metric.ball x.1 (ε x) := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hεpos ⟨y, hy⟩)⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun x : M => Metric.ball x.1 (ε x))
    (fun _ => Metric.isOpen_ball) hcover
  have htne : t.Nonempty := by
    rcases hMne with ⟨x, hx⟩
    have := ht hx
    simp only [Set.mem_iUnion] at this
    rcases this with ⟨a, hat, _⟩
    exact ⟨a, hat⟩
  let r₀ : ℝ := t.inf' htne r
  let K₀ : ℝ := t.sup' htne K
  have hr₀pos : 0 < r₀ := (Finset.lt_inf'_iff htne).mpr fun a _ => hrpos a
  have hK₀ge1 : 1 ≤ K₀ := by
    rcases htne with ⟨a, ha⟩
    exact le_trans (hKge1 a) (Finset.le_sup' K ha)
  refine ⟨r₀, K₀, hr₀pos, hK₀ge1, ?_⟩
  intro y hy
  have hycov := ht hy
  simp only [Set.mem_iUnion] at hycov
  rcases hycov with ⟨a, hat, hyball⟩
  rcases hgraph a y ⟨hy, hyball⟩ with ⟨G⟩
  have hrle : r₀ ≤ r a := Finset.inf'_le r hat
  have hKle : K a ≤ K₀ := Finset.le_sup' K hat
  refine ⟨⟨G.L, G.φ, G.ortho, G.φ_zero, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    calc ‖G.φ z‖ ≤ K a * ‖z‖ ^ 2 := G.φ_bound z (Metric.ball_subset_ball hrle hz)
      _ ≤ K₀ * ‖z‖ ^ 2 := by gcongr
  · intro z₁ hz₁ z₂ hz₂
    calc ‖G.φ z₁ - G.φ z₂‖ ≤ K a * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ :=
          G.φ_lip z₁ (Metric.ball_subset_ball hrle hz₁) z₂ (Metric.ball_subset_ball hrle hz₂)
      _ ≤ K₀ * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖ := by gcongr
  · intro z hz
    exact G.mem_M z (Metric.ball_subset_ball hrle hz)
  · intro y' hy' hdist
    exact G.repr y' hy' (lt_of_lt_of_le hdist hrle)

lemma localGraph_dist_sq {n m : ℕ} {M : Set (E m)} {x : E m} {r K : ℝ}
    (G : LocalGraph n M x r K) (z₁ z₂ : E n) :
    ‖(x + G.L z₁ + G.φ z₁) - (x + G.L z₂ + G.φ z₂)‖ ^ 2 =
      ‖z₁ - z₂‖ ^ 2 + ‖G.φ z₁ - G.φ z₂‖ ^ 2 := by
  have heq : (x + G.L z₁ + G.φ z₁) - (x + G.L z₂ + G.φ z₂) =
      G.L (z₁ - z₂) + (G.φ z₁ - G.φ z₂) := by rw [map_sub]; abel
  have horth : ⟪G.L (z₁ - z₂), G.φ z₁ - G.φ z₂⟫_ℝ = 0 := by
    rw [inner_sub_right, G.ortho, G.ortho, sub_self]
  rw [heq, norm_add_sq_real, horth, G.L.norm_map]
  ring

lemma localGraph_bisector_eq {n m : ℕ} {M : Set (E m)} {x : E m} {r K : ℝ}
    (G : LocalGraph n M x r K) (z q : E n) :
    let y := x + G.L z + G.φ z
    let p := x + G.L q + G.φ q
    (1 / 2 : ℝ) * (‖y - x‖ ^ 2 - ‖y - p‖ ^ 2) =
      ⟪z, q⟫_ℝ + ⟪G.φ z, G.φ q⟫_ℝ - (1 / 2 : ℝ) * ‖p - x‖ ^ 2 := by
  intro y p
  have hyx : ‖y - x‖ ^ 2 = ‖z‖ ^ 2 + ‖G.φ z‖ ^ 2 := by
    have := localGraph_dist_sq G z 0
    simp only [map_zero, add_zero, G.φ_zero, sub_zero] at this
    exact this
  have hpx : ‖p - x‖ ^ 2 = ‖q‖ ^ 2 + ‖G.φ q‖ ^ 2 := by
    have := localGraph_dist_sq G q 0
    simp only [map_zero, add_zero, G.φ_zero, sub_zero] at this
    exact this
  have hyp : ‖y - p‖ ^ 2 = ‖z - q‖ ^ 2 + ‖G.φ z - G.φ q‖ ^ 2 :=
    localGraph_dist_sq G z q
  rw [hyx, hpx, hyp, norm_sub_sq_real, norm_sub_sq_real]
  ring

lemma localGraph_tangent_close {n m : ℕ} {M : Set (E m)} {x y : E m} {r K : ℝ}
    (Gx : LocalGraph n M x r K) (Gy : LocalGraph n M y r K)
    (hKnn : 0 ≤ K) (hxy : ‖y - x‖ < r / 2) (hKr : K * r ≤ 1 / 4) (w : E n) :
    ‖Gx.L (Gx.L.toContinuousLinearMap.adjoint (Gy.L w)) - Gy.L w‖ ≤
      4 * K * ‖y - x‖ * ‖w‖ := by
  by_cases hw : w = 0
  · simp [hw]
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hbound : ∀ t : ℝ, 0 < t → t < r / 4 → t * ‖w‖ < r / 4 →
      ‖Gx.L (Gx.L.toContinuousLinearMap.adjoint (Gy.L w)) - Gy.L w‖ ≤
        4 * K * (‖y - x‖ + t * ‖w‖) * ‖w‖ + 2 * K * t * ‖w‖ ^ 2 := by
    intro t htpos htr htwr
    have htw_ball : t • w ∈ Metric.ball (0 : E n) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg htpos.le]
      linarith
    have hy_mem : y ∈ M := by
      have := Gy.mem_M 0 (Metric.mem_ball_self (by linarith))
      simpa [Gy.φ_zero] using this
    let yt := y + Gy.L (t • w) + Gy.φ (t • w)
    have hyt_mem : yt ∈ M := Gy.mem_M (t • w) htw_ball
    have hφt : ‖Gy.φ (t • w)‖ ≤ K * (t * ‖w‖) ^ 2 := by
      have := Gy.φ_bound (t • w) htw_ball
      rwa [norm_smul, Real.norm_of_nonneg htpos.le] at this
    have hyt_y : ‖yt - y‖ ≤ 2 * (t * ‖w‖) := by
      have heq : yt - y = Gy.L (t • w) + Gy.φ (t • w) := by simp only [yt]; abel
      rw [heq]
      calc ‖Gy.L (t • w) + Gy.φ (t • w)‖
          ≤ ‖Gy.L (t • w)‖ + ‖Gy.φ (t • w)‖ := norm_add_le _ _
        _ = t * ‖w‖ + ‖Gy.φ (t • w)‖ := by rw [Gy.L.norm_map, norm_smul, Real.norm_of_nonneg htpos.le]
        _ ≤ t * ‖w‖ + K * (t * ‖w‖) ^ 2 := by linarith
        _ ≤ 2 * (t * ‖w‖) := by nlinarith [mul_nonneg htpos.le (norm_nonneg w)]
    have hyt_x : ‖yt - x‖ < r := by
      calc ‖yt - x‖ = ‖(yt - y) + (y - x)‖ := by abel_nf
        _ ≤ ‖yt - y‖ + ‖y - x‖ := norm_add_le _ _
        _ < 2 * (r / 4) + r / 2 := by linarith
        _ = r := by ring
    let P := Gx.L.toContinuousLinearMap.adjoint
    let z0 := P (y - x)
    let zt := P (yt - x)
    have hy_repr := Gx.repr y hy_mem (by linarith)
    have hyt_repr := Gx.repr yt hyt_mem hyt_x
    have hz0_norm : ‖z0‖ ≤ ‖y - x‖ := linearIsometry_norm_adjoint_le Gx.L _
    have hzt_norm : ‖zt‖ ≤ ‖yt - x‖ := linearIsometry_norm_adjoint_le Gx.L _
    have hz0_ball : z0 ∈ Metric.ball (0 : E n) r := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hzt_ball : zt ∈ Metric.ball (0 : E n) r := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hdiff_y : yt - y = Gx.L (zt - z0) + (Gx.φ zt - Gx.φ z0) := by
      have hsub := congrArg₂ (· - ·) hyt_repr hy_repr
      rw [map_sub]
      convert hsub using 1
      abel
    have hzt_z0 : ‖zt - z0‖ ≤ 2 * (t * ‖w‖) := by
      have heq : zt - z0 = P (yt - y) := by simp only [zt, z0, ← map_sub]; congr 1; abel
      rw [heq]
      exact le_trans (linearIsometry_norm_adjoint_le Gx.L _) hyt_y
    have hφ_diff : ‖Gx.φ zt - Gx.φ z0‖ ≤ 4 * K * (‖y - x‖ + t * ‖w‖) * (t * ‖w‖) := by
      have h1 := Gx.φ_lip zt hzt_ball z0 hz0_ball
      have hsum : ‖zt‖ + ‖z0‖ ≤ 2 * (‖y - x‖ + t * ‖w‖) := by
        have hytx_le : ‖yt - x‖ ≤ ‖y - x‖ + 2 * (t * ‖w‖) := by
          calc ‖yt - x‖ = ‖(yt - y) + (y - x)‖ := by abel_nf
            _ ≤ ‖yt - y‖ + ‖y - x‖ := norm_add_le _ _
            _ ≤ 2 * (t * ‖w‖) + ‖y - x‖ := by linarith
            _ = ‖y - x‖ + 2 * (t * ‖w‖) := by ring
        linarith
      calc ‖Gx.φ zt - Gx.φ z0‖
          ≤ K * (‖zt‖ + ‖z0‖) * ‖zt - z0‖ := h1
        _ ≤ K * (2 * (‖y - x‖ + t * ‖w‖)) * (2 * (t * ‖w‖)) := by gcongr
        _ = 4 * K * (‖y - x‖ + t * ‖w‖) * (t * ‖w‖) := by ring
    have hQdiff : Gx.L (P (yt - y)) - (yt - y) = -(Gx.φ zt - Gx.φ z0) := by
      have h1 : P (yt - y) = zt - z0 := by simp only [zt, z0, ← map_sub]; congr 1; abel
      rw [h1, hdiff_y]
      abel
    have hmain : t • (Gx.L (P (Gy.L w)) - Gy.L w) =
        (Gx.L (P (yt - y)) - (yt - y)) - (Gx.L (P (Gy.φ (t • w))) - Gy.φ (t • w)) := by
      have hyty : yt - y = t • Gy.L w + Gy.φ (t • w) := by
        simp only [yt, map_smul]; abel
      rw [hyty, map_add, map_add, map_smul, map_smul, smul_sub]
      abel
    have hnorm_t : t * ‖Gx.L (P (Gy.L w)) - Gy.L w‖ ≤
        4 * K * (‖y - x‖ + t * ‖w‖) * (t * ‖w‖) + 2 * K * (t * ‖w‖) ^ 2 := by
      have h1 : ‖t • (Gx.L (P (Gy.L w)) - Gy.L w)‖ =
          t * ‖Gx.L (P (Gy.L w)) - Gy.L w‖ := by
        rw [norm_smul, Real.norm_of_nonneg htpos.le]
      rw [← h1, hmain]
      have h2 : ‖Gx.L (P (Gy.φ (t • w))) - Gy.φ (t • w)‖ ≤ 2 * ‖Gy.φ (t • w)‖ := by
        calc ‖Gx.L (P (Gy.φ (t • w))) - Gy.φ (t • w)‖
            ≤ ‖Gx.L (P (Gy.φ (t • w)))‖ + ‖Gy.φ (t • w)‖ := norm_sub_le _ _
          _ ≤ ‖Gy.φ (t • w)‖ + ‖Gy.φ (t • w)‖ := by
              rw [Gx.L.norm_map]; linarith [linearIsometry_norm_adjoint_le Gx.L (Gy.φ (t • w))]
          _ = 2 * ‖Gy.φ (t • w)‖ := by ring
      calc ‖(Gx.L (P (yt - y)) - (yt - y)) - (Gx.L (P (Gy.φ (t • w))) - Gy.φ (t • w))‖
          ≤ ‖Gx.L (P (yt - y)) - (yt - y)‖ + ‖Gx.L (P (Gy.φ (t • w))) - Gy.φ (t • w)‖ := norm_sub_le _ _
        _ ≤ ‖Gx.φ zt - Gx.φ z0‖ + 2 * ‖Gy.φ (t • w)‖ := by rw [hQdiff, norm_neg]; linarith
        _ ≤ 4 * K * (‖y - x‖ + t * ‖w‖) * (t * ‖w‖) + 2 * (K * (t * ‖w‖) ^ 2) := by linarith
        _ = 4 * K * (‖y - x‖ + t * ‖w‖) * (t * ‖w‖) + 2 * K * (t * ‖w‖) ^ 2 := by ring
    have hdiv : t * ‖Gx.L (P (Gy.L w)) - Gy.L w‖ ≤
        t * (4 * K * (‖y - x‖ + t * ‖w‖) * ‖w‖ + 2 * K * t * ‖w‖ ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hdiv htpos
  -- Let t → 0+
  by_contra hlt
  push Not at hlt
  set diff := ‖Gx.L (Gx.L.toContinuousLinearMap.adjoint (Gy.L w)) - Gy.L w‖ -
    4 * K * ‖y - x‖ * ‖w‖
  have hdiffpos : 0 < diff := sub_pos.mpr hlt
  have hrpos : 0 < r := by linarith [norm_nonneg (y - x)]
  let Cw := max (6 * |K| * ‖w‖ ^ 2) 1
  have hCwpos : 0 < Cw := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let t := min (min (r / 8) (r / (8 * ‖w‖))) (diff / (2 * Cw))
  have htpos : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have htr : t < r / 4 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have htwr : t * ‖w‖ < r / 4 := by
    have htle : t ≤ r / (8 * ‖w‖) := le_trans (min_le_left _ _) (min_le_right _ _)
    calc t * ‖w‖ ≤ (r / (8 * ‖w‖)) * ‖w‖ := mul_le_mul_of_nonneg_right htle hwnorm.le
      _ = r / 8 := by field_simp
      _ < r / 4 := by linarith
  have hb := hbound t htpos htr htwr
  have htle2 : t ≤ diff / (2 * Cw) := min_le_right _ _
  have hKbound : 6 * K * ‖w‖ ^ 2 ≤ Cw := by
    calc 6 * K * ‖w‖ ^ 2 ≤ 6 * |K| * ‖w‖ ^ 2 := by
          have := le_abs_self K; nlinarith [sq_nonneg ‖w‖]
      _ ≤ Cw := le_max_left _ _
  have hprod : t * (6 * K * ‖w‖ ^ 2) ≤ diff / 2 := by
    calc t * (6 * K * ‖w‖ ^ 2) ≤ t * Cw := mul_le_mul_of_nonneg_left hKbound htpos.le
      _ ≤ (diff / (2 * Cw)) * Cw := mul_le_mul_of_nonneg_right htle2 hCwpos.le
      _ = diff / 2 := by field_simp
  linarith

/-! #### Module 2: Volume Bounds, Packing, Gram Determinant, and Dual Norm -/

lemma nontrivial_E_of_pos {n : ℕ} (hn : 0 < n) : Nontrivial (E n) := by
  refine ⟨⟨stdBasis ⟨0, hn⟩, 0, ?_⟩⟩
  intro h
  have h1 : (stdBasis ⟨0, hn⟩).ofLp ⟨0, hn⟩ = (0 : E n).ofLp ⟨0, hn⟩ :=
    congrArg (fun v : E n => v.ofLp ⟨0, hn⟩) h
  simp [stdBasis] at h1

lemma volume_slab_le {n : ℕ} (hn : 0 < n) (v : E n) (hv : ‖v‖ = 1) (c ε R : ℝ)
    (hε : 0 < ε) (hR : 0 < R) :
    MeasureTheory.volume {u : E n | u ∈ Metric.ball (0 : E n) R ∧ |⟪u, v⟫_ℝ - c| < ε} ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * (ε / R)) * MeasureTheory.volume (Metric.ball (0 : E n) R) := by
  have : Nontrivial (E n) := nontrivial_E_of_pos hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ : MeasureTheory.Measure (E n) := MeasureTheory.volume
  let S : Set (E n) := {u | u ∈ Metric.ball (0 : E n) R ∧ |⟪u, v⟫_ℝ - c| < ε}
  let S' : Set (E n) := (fun w => w + c • v) ⁻¹' S
  have hS'_vol : μ S' = μ S := by
    have heq : (fun w : E n => w + c • v) = (fun w : E n => c • v + w) := by
      ext w; abel
    rw [show S' = (fun w : E n => c • v + w) ⁻¹' S by simp [S', heq]]
    exact MeasureTheory.measure_preimage_add μ (c • v) S
  -- Linear map stretching along v by factor R / ε
  let lam : ℝ := R / ε
  let T : E n →ₗ[ℝ] E n :=
    LinearMap.id + (lam - 1) • (LinearMap.toSpanSingleton ℝ (E n) v).comp (innerSL ℝ v).toLinearMap
  have hT_apply : ∀ w : E n, T w = w + (lam - 1) • (⟪v, w⟫_ℝ • v) := fun w => by
    simp [T, LinearMap.toSpanSingleton_apply]
  have hinner_vv : ⟪v, v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  -- Compute det T = R / ε via an orthonormal basis starting with v
  have hdetT : LinearMap.det T = lam := by
    let K : Submodule ℝ (E n) := (Submodule.span ℝ ({v} : Set (E n)))ᗮ
    have hvne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
    have hdim_span : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (E n))) = 1 :=
      finrank_span_singleton hvne
    have hdim_sum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v} : Set (E n)))
    rw [hdim_span, finrank_euclideanSpace_fin] at hdim_sum
    have hdimK : Module.finrank ℝ K = n - 1 := by
      change 1 + Module.finrank ℝ K = n at hdim_sum
      omega
    let bK := stdOrthonormalBasis ℝ K
    let eK : Fin (n - 1) ≃ Fin (Module.finrank ℝ K) := finCongr hdimK.symm
    let eN : Fin n ≃ Option (Fin (n - 1)) :=
      (finCongr (by omega : n = (n - 1) + 1)).trans (finSuccEquiv (n - 1))
    let bVec : Fin n → E n := fun i =>
      match eN i with
      | none => v
      | some j => (bK (eK j)).1
    have hbK_ortho : ∀ j : Fin (n - 1), ⟪v, (bK (eK j)).1⟫_ℝ = 0 := by
      intro j
      have hmem : (bK (eK j)).1 ∈ K := (bK (eK j)).2
      exact (Submodule.mem_orthogonal _ _).mp hmem v (Submodule.subset_span (Set.mem_singleton v))
    have hb_ortho : Orthonormal ℝ bVec := by
      rw [orthonormal_iff_ite]
      intro i j
      simp only [bVec]
      cases hi : eN i with
      | none =>
        cases hj : eN j with
        | none =>
          have hij : i = j := eN.injective (by rw [hi, hj])
          simp [hij, hv]
        | some b =>
          have hij : i ≠ j := fun h => by rw [h, hj] at hi; exact absurd hi (by simp)
          simp [hij, hbK_ortho b]
      | some a =>
        cases hj : eN j with
        | none =>
          have hij : i ≠ j := fun h => by rw [h, hj] at hi; exact absurd hi (by simp)
          rw [real_inner_comm, hbK_ortho a]
          simp [hij]
        | some b =>
          have h1 : ⟪(bK (eK a)).1, (bK (eK b)).1⟫_ℝ = ⟪bK (eK a), bK (eK b)⟫_ℝ := rfl
          rw [h1, (orthonormal_iff_ite.mp bK.orthonormal) (eK a) (eK b)]
          have hiff : eK a = eK b ↔ i = j := by
            constructor
            · intro h
              have hab : a = b := eK.injective h
              exact eN.injective (by rw [hi, hj, hab])
            · intro h
              have : some a = some b := by rw [← hi, ← hj, h]
              exact congrArg eK (Option.some.inj this)
          simp [hiff]
    let B : Module.Basis (Fin n) ℝ (E n) :=
      basisOfLinearIndependentOfCardEqFinrank hb_ortho.linearIndependent
        (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    have hB_apply : ∀ i, B i = bVec i := fun i => by
      simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
    let i0 : Fin n := eN.symm none
    have hT_on_B : ∀ i : Fin n, T (B i) = (if i = i0 then lam else 1) • B i := by
      intro i
      rw [hB_apply i, hT_apply]
      simp only [bVec]
      by_cases hi : i = i0
      · subst hi
        simp only [i0, Equiv.apply_symm_apply, ↓reduceIte, hinner_vv, one_smul]
        rw [sub_smul, one_smul]
        abel
      · have hne : eN i ≠ none := fun h => hi (eN.injective (by simp [i0, h]))
        rcases Option.ne_none_iff_exists'.mp hne with ⟨a, ha⟩
        simp only [ha, hi, ↓reduceIte, hbK_ortho a, zero_smul, smul_zero, add_zero, one_smul]
    have hmat : LinearMap.toMatrix B B T = Matrix.diagonal (fun i => if i = i0 then lam else 1) := by
      ext j i
      rw [LinearMap.toMatrix_apply, hT_on_B i, map_smul, Finsupp.smul_apply, B.repr_self,
        Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    rw [← LinearMap.det_toMatrix B T, hmat, Matrix.det_diagonal]
    rw [Finset.prod_eq_single i0]
    · simp
    · intro b _ hbi; simp [hbi]
    · intro h; exact (h (Finset.mem_univ i0)).elim
  -- Image T '' S' is contained in ball 0 (2 * R)
  have himg_sub : T '' S' ⊆ Metric.ball (0 : E n) (2 * R) := by
    rintro _ ⟨w, hw, rfl⟩
    have hwS : w + c • v ∈ S := hw
    have hu_ball : ‖w + c • v‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hwS.1
    have hu_slab : |⟪w + c • v, v⟫_ℝ - c| < ε := hwS.2
    have hinner_wv : ⟪w, v⟫_ℝ = ⟪w + c • v, v⟫_ℝ - c := by
      rw [inner_add_left, real_inner_smul_left, hinner_vv]
      ring
    have hwv_abs : |⟪w, v⟫_ℝ| < ε := by rwa [hinner_wv]
    let w_perp : E n := w - ⟪v, w⟫_ℝ • v
    have hw_perp_ortho : ⟪w_perp, v⟫_ℝ = 0 := by
      simp only [w_perp, inner_sub_left, real_inner_smul_left, hinner_vv, real_inner_comm v w]
      ring
    have hw_perp_eq : w_perp = (w + c • v) - ⟪v, w + c • v⟫_ℝ • v := by
      simp only [w_perp, inner_add_right, real_inner_smul_right, hinner_vv]
      module
    have hw_perp_norm : ‖w_perp‖ ≤ ‖w + c • v‖ := by
      have hdecomp : w + c • v = w_perp + ⟪v, w + c • v⟫_ℝ • v := by
        rw [hw_perp_eq]; abel
      have hsq : ‖w + c • v‖ ^ 2 = ‖w_perp‖ ^ 2 + (⟪v, w + c • v⟫_ℝ) ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [norm_add_sq_real, inner_smul_right, hw_perp_ortho, mul_zero, mul_zero, add_zero,
          norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg w_perp, norm_nonneg (w + c • v), sq_nonneg ⟪v, w + c • v⟫_ℝ]
    have hTw_decomp : T w = w_perp + (lam * ⟪v, w⟫_ℝ) • v := by
      rw [hT_apply]
      simp only [w_perp, smul_smul]
      module
    have hTw_sq : ‖T w‖ ^ 2 = ‖w_perp‖ ^ 2 + (lam * ⟪v, w⟫_ℝ) ^ 2 := by
      rw [hTw_decomp, norm_add_sq_real, inner_smul_right, hw_perp_ortho, mul_zero, mul_zero,
        add_zero, norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
    have hlam_w : |lam * ⟪v, w⟫_ℝ| < R := by
      rw [abs_mul, abs_of_pos (div_pos hR hε), real_inner_comm]
      calc (R / ε) * |⟪w, v⟫_ℝ| < (R / ε) * ε := mul_lt_mul_of_pos_left hwv_abs (div_pos hR hε)
        _ = R := div_mul_cancel₀ R hε.ne'
    have hTw_sq_lt : ‖T w‖ ^ 2 < (2 * R) ^ 2 := by
      have h1 : ‖w_perp‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg w_perp]
      have h2 : (lam * ⟪v, w⟫_ℝ) ^ 2 < R ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (lam * ⟪v, w⟫_ℝ)]
      nlinarith
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg (T w)]
  -- Compare volumes via addHaar_image_linearMap and addHaar_ball
  have h1 : ENNReal.ofReal |lam| * μ S ≤ μ (Metric.ball (0 : E n) (2 * R)) := by
    rw [← hS'_vol, ← hdetT, ← MeasureTheory.Measure.addHaar_image_linearMap μ T S']
    exact MeasureTheory.measure_mono himg_sub
  have h2 : μ (Metric.ball (0 : E n) (2 * R)) =
      ENNReal.ofReal ((2 : ℝ) ^ n) * μ (Metric.ball (0 : E n) R) := by
    rw [MeasureTheory.Measure.addHaar_ball μ (0 : E n) (by positivity : (0 : ℝ) ≤ 2 * R),
      MeasureTheory.Measure.addHaar_ball μ (0 : E n) hR.le, finrank_euclideanSpace_fin,
      mul_pow, ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [h2, abs_of_pos (div_pos hR hε)] at h1
  have hlam_pos : (0 : ENNReal) < ENNReal.ofReal (R / ε) :=
    ENNReal.ofReal_pos.mpr (div_pos hR hε)
  have hlam_ne_top : ENNReal.ofReal (R / ε) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc μ S
      = ENNReal.ofReal (ε / R) * (ENNReal.ofReal (R / ε) * μ S) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          have hmul : (ε / R) * (R / ε) = 1 := by field_simp
          rw [hmul, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (ε / R) * (ENNReal.ofReal ((2 : ℝ) ^ n) * μ (Metric.ball (0 : E n) R)) :=
          by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * (ε / R)) * μ (Metric.ball (0 : E n) R) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (ε / R)]

lemma volume_shell_le {n : ℕ} (hn : 0 < n) (z : E n) (r₁ r₂ R : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hR : 0 < R) :
    MeasureTheory.volume (Metric.closedBall z r₂ \ Metric.ball z r₁) ≤
      ENNReal.ofReal ((r₂ ^ n - r₁ ^ n) / R ^ n) *
        MeasureTheory.volume (Metric.ball (0 : E n) R) := by
  have : Nontrivial (E n) := nontrivial_E_of_pos hn
  let μ : MeasureTheory.Measure (E n) := MeasureTheory.volume
  have hsub : Metric.ball z r₁ ⊆ Metric.closedBall z r₂ :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₁₂)
  have hdiff : μ (Metric.closedBall z r₂ \ Metric.ball z r₁) =
      μ (Metric.closedBall z r₂) - μ (Metric.ball z r₁) :=
    MeasureTheory.measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet
      (MeasureTheory.measure_ball_lt_top.ne)
  rw [hdiff, MeasureTheory.Measure.addHaar_closedBall μ z (le_trans hr₁ hr₁₂),
    MeasureTheory.Measure.addHaar_ball μ z hr₁,
    MeasureTheory.Measure.addHaar_ball μ (0 : E n) hR.le,
    finrank_euclideanSpace_fin]
  have hpow : r₁ ^ n ≤ r₂ ^ n := pow_le_pow_left₀ hr₁ hr₁₂ n
  rw [← ENNReal.sub_mul (fun _ _ => MeasureTheory.measure_ball_lt_top.ne),
    ← ENNReal.ofReal_sub _ (pow_nonneg hr₁ n)]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr hpow) (pow_nonneg hR.le n))]
  have hcancel : (r₂ ^ n - r₁ ^ n) / R ^ n * R ^ n = r₂ ^ n - r₁ ^ n :=
    div_mul_cancel₀ _ (pow_ne_zero n hR.ne')
  rw [hcancel]

lemma packing_card_le {n : ℕ} (hn : 0 < n) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (S : Finset (E n)) (hS_ball : ∀ x ∈ S, ‖x‖ ≤ b - a)
    (hS_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * a ≤ ‖x - y‖) :
    (S.card : ℝ) ≤ (b / a) ^ n := by
  have : Nontrivial (E n) := nontrivial_E_of_pos hn
  let μ : MeasureTheory.Measure (E n) := MeasureTheory.volume
  have hdisj : (S : Set (E n)).PairwiseDisjoint (fun x => Metric.ball x a) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
    have hsep := hS_sep x hx y hy hxy
    have htri : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      have : x - y = (z - y) - (z - x) := by abel
      rw [this]
      calc ‖(z - y) - (z - x)‖ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
        _ = ‖z - x‖ + ‖z - y‖ := add_comm _ _
    linarith
  have hsub : (⋃ x ∈ S, Metric.ball x a) ⊆ Metric.ball (0 : E n) b := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨x, hx, hzx⟩
    rw [Metric.mem_ball, dist_eq_norm] at hzx
    rw [Metric.mem_ball, dist_zero_right]
    have hxnorm := hS_ball x hx
    calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ < a + (b - a) := by linarith
      _ = b := by ring
  have hmeas : ∑ x ∈ S, μ (Metric.ball x a) ≤ μ (Metric.ball (0 : E n) b) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)]
    exact MeasureTheory.measure_mono hsub
  have hball_eq : ∀ x : E n, μ (Metric.ball x a) =
      ENNReal.ofReal (a ^ n) * μ (Metric.ball (0 : E n) 1) := fun x => by
    rw [MeasureTheory.Measure.addHaar_ball μ x ha.le, finrank_euclideanSpace_fin]
  simp_rw [hball_eq] at hmeas
  rw [Finset.sum_const, nsmul_eq_mul,
    MeasureTheory.Measure.addHaar_ball μ (0 : E n) (le_trans ha.le hab),
    finrank_euclideanSpace_fin, ← mul_assoc] at hmeas
  have hvol1_pos : (0 : ENNReal) < μ (Metric.ball (0 : E n) 1) :=
    Metric.measure_ball_pos μ 0 zero_lt_one
  have hvol1_ne_top : μ (Metric.ball (0 : E n) 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
  have hmul_le : (S.card : ENNReal) * ENNReal.ofReal (a ^ n) ≤ ENNReal.ofReal (b ^ n) :=
    (ENNReal.mul_le_mul_iff_left hvol1_pos.ne' hvol1_ne_top).mp hmeas
  have hcast : (S.card : ENNReal) * ENNReal.ofReal (a ^ n) =
      ENNReal.ofReal ((S.card : ℝ) * a ^ n) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hcast] at hmul_le
  have hreal : (S.card : ℝ) * a ^ n ≤ b ^ n :=
    (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (le_trans ha.le hab) n)).mp hmul_le
  rw [div_pow, le_div_iff₀ (pow_pos ha n)]
  exact hreal

/-! ##### Gram Determinant, Simplex Heights, and Dual Norm -/

noncomputable def gramMat {n r : ℕ} (v : Fin r → E n) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => ⟪v i, v j⟫_ℝ

noncomputable def gramDet {n r : ℕ} (v : Fin r → E n) : ℝ :=
  (gramMat v).det

lemma gramDet_zero {n : ℕ} (v : Fin 0 → E n) : gramDet v = 1 := by
  simp [gramDet, gramMat]

lemma gramMat_mul_transpose {n r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → E n) :
    A * gramMat v * A.transpose = gramMat (fun i => ∑ k : Fin r, A i k • v k) := by
  ext i j
  simp only [gramMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma gramDet_linear_transform {n r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → E n) :
    gramDet (fun i => ∑ k : Fin r, A i k • v k) = A.det ^ 2 * gramDet v := by
  unfold gramDet
  rw [← gramMat_mul_transpose, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

lemma gramDet_perm {n r : ℕ} (e : Fin r ≃ Fin r) (v : Fin r → E n) :
    gramDet (v ∘ e) = gramDet v := by
  unfold gramDet
  have hEq : gramMat (v ∘ e) = Matrix.reindex e.symm e.symm (gramMat v) := by
    ext i j
    simp [gramMat, Matrix.reindex_apply]
  rw [hEq, Matrix.det_reindex_self]

lemma gramDet_succ_eq {n r : ℕ} (v : Fin (r + 1) → E n) :
    let S : Submodule ℝ (E n) := Submodule.span ℝ (Set.range (v ∘ Fin.castSucc))
    let h : E n := v (Fin.last r) - (S.starProjection (v (Fin.last r)))
    gramDet v = ‖h‖ ^ 2 * gramDet (v ∘ Fin.castSucc) := by
  intro S h
  have hmem : (S.starProjection (v (Fin.last r))) ∈ S := Submodule.starProjection_apply_mem S _
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of fun i j =>
    if i = j then 1
    else if hi : i = Fin.last r then
      if hj : j.val < r then -c ⟨j.val, hj⟩ else 0
    else 0
  have hA_tri : A.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hnotlast : i ≠ Fin.last r := by
      intro hlast
      subst hlast
      exact not_lt_of_ge (Fin.le_last j) hij
    simp [A, hne, hnotlast]
  have hA_det : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A hA_tri]
    apply Finset.prod_eq_one
    intro i _
    simp [A]
  let w : Fin (r + 1) → E n := fun i => ∑ k : Fin (r + 1), A i k • v k
  have hw_cast : ∀ i : Fin r, w i.castSucc = v i.castSucc := by
    intro i
    simp only [w]
    rw [Finset.sum_eq_single i.castSucc]
    · simp [A]
    · intro k _ hki
      have hne : i.castSucc ≠ k := Ne.symm hki
      have hnotlast : i.castSucc ≠ Fin.last r := Fin.castSucc_ne_last i
      simp [A, hne, hnotlast]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  have hw_last : w (Fin.last r) = h := by
    simp only [w, Fin.sum_univ_castSucc]
    have hfirst : ∑ k : Fin r, A (Fin.last r) k.castSucc • v k.castSucc =
        -(S.starProjection (v (Fin.last r))) := by
      rw [← hc, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have hne : Fin.last r ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
      simp [A, hne, k.isLt]
    rw [hfirst]
    simp [A, h, sub_eq_add_neg, add_comm]
  have horth : ∀ i : Fin r, ⟪h, v i.castSucc⟫_ℝ = 0 := by
    intro i
    have hmem_orth : h ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal (v (Fin.last r))
    have hvi : v i.castSucc ∈ S := Submodule.subset_span ⟨i, rfl⟩
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal S h).mp hmem_orth (v i.castSucc) hvi
  have hdet_eq : gramDet v = gramDet w := by
    have := gramDet_linear_transform A v
    rw [hA_det, one_pow, one_mul] at this
    exact this.symm
  rw [hdet_eq]
  -- Reindex Fin (r + 1) to put Fin.last r at 0, then expand along row 0
  let e : Fin (r + 1) ≃ Fin (r + 1) :=
    { toFun := fun i => Fin.cases (Fin.last r) Fin.castSucc i
      invFun := fun i => Fin.lastCases 0 Fin.succ i
      left_inv := fun i => by cases i using Fin.cases <;> simp
      right_inv := fun i => by cases i using Fin.lastCases <;> simp }
  rw [← gramDet_perm e w]
  unfold gramDet
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (r + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, Function.comp_apply]
    have h00 : gramMat (w ∘ e) 0 0 = ‖h‖ ^ 2 := by
      simp only [gramMat, Matrix.of_apply, Function.comp_apply]
      have he0 : e 0 = Fin.last r := rfl
      rw [he0, hw_last, real_inner_self_eq_norm_sq]
    rw [h00]
    congr 1
    have hsub : (gramMat (w ∘ e)).submatrix Fin.succ (0 : Fin (r + 1)).succAbove =
        gramMat (v ∘ Fin.castSucc) := by
      ext i j
      simp only [Matrix.submatrix_apply, gramMat, Matrix.of_apply, Function.comp_apply,
        Fin.succAbove_zero]
      change ⟪w (e i.succ), w (e j.succ)⟫_ℝ = ⟪v i.castSucc, v j.castSucc⟫_ℝ
      have hei : e i.succ = i.castSucc := rfl
      have hej : e j.succ = j.castSucc := rfl
      rw [hei, hej, hw_cast i, hw_cast j]
    exact congrArg Matrix.det hsub
  · intro j _ hj0
    cases j using Fin.cases with
    | zero => exact (hj0 rfl).elim
    | succ k =>
      simp only [gramMat, Matrix.of_apply, Function.comp_apply]
      have he0 : e 0 = Fin.last r := rfl
      have hek : e k.succ = k.castSucc := rfl
      rw [he0, hek, hw_last, hw_cast k, horth k, mul_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ 0)).elim

lemma gramDet_nonneg {n r : ℕ} (v : Fin r → E n) : 0 ≤ gramDet v := by
  induction r with
  | zero => rw [gramDet_zero]; exact zero_le_one
  | succ r ih =>
    rw [gramDet_succ_eq]
    exact mul_nonneg (sq_nonneg _) (ih _)

lemma gramDet_le_prod_norm_sq {n r : ℕ} (v : Fin r → E n) :
    gramDet v ≤ ∏ i : Fin r, ‖v i‖ ^ 2 := by
  induction r with
  | zero => simp [gramDet_zero]
  | succ r ih =>
    rw [gramDet_succ_eq, Fin.prod_univ_castSucc]
    let S : Submodule ℝ (E n) := Submodule.span ℝ (Set.range (v ∘ Fin.castSucc))
    have hnorm : ‖v (Fin.last r) - S.starProjection (v (Fin.last r))‖ ≤ ‖v (Fin.last r)‖ := by
      have hdecomp : v (Fin.last r) =
          (v (Fin.last r) - S.starProjection (v (Fin.last r))) +
          S.starProjection (v (Fin.last r)) := by abel
      have horth : ⟪v (Fin.last r) - S.starProjection (v (Fin.last r)),
          S.starProjection (v (Fin.last r))⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal S _).mp
          (Submodule.sub_starProjection_mem_orthogonal (v (Fin.last r)))
          _ (Submodule.starProjection_apply_mem S _)
      have hsq : ‖v (Fin.last r)‖ ^ 2 =
          ‖v (Fin.last r) - S.starProjection (v (Fin.last r))‖ ^ 2 +
          ‖S.starProjection (v (Fin.last r))‖ ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [norm_add_sq_real, horth]; ring
      nlinarith [norm_nonneg (v (Fin.last r)),
        norm_nonneg (v (Fin.last r) - S.starProjection (v (Fin.last r)))]
    have hsq_le : ‖v (Fin.last r) - S.starProjection (v (Fin.last r))‖ ^ 2 ≤ ‖v (Fin.last r)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    calc ‖v (Fin.last r) - S.starProjection (v (Fin.last r))‖ ^ 2 * gramDet (v ∘ Fin.castSucc)
        ≤ ‖v (Fin.last r)‖ ^ 2 * ∏ i : Fin r, ‖v i.castSucc‖ ^ 2 :=
          mul_le_mul hsq_le (ih (v ∘ Fin.castSucc)) (gramDet_nonneg _) (sq_nonneg _)
      _ = (∏ i : Fin r, ‖v i.castSucc‖ ^ 2) * ‖v (Fin.last r)‖ ^ 2 := mul_comm _ _

lemma gramDet_shift_base {n r : ℕ} (q : Fin (r + 1) → E n) (a : Fin (r + 1)) :
    gramDet (fun j : Fin r => q (a.succAbove j) - q a) =
      gramDet (fun j : Fin r => q j.succ - q 0) := by
  by_cases ha : a = 0
  · subst ha
    congr 1
  -- Write a = k.succ for some k : Fin r
  cases a using Fin.cases with
  | zero => exact (ha rfl).elim
  | succ k =>
    let v : Fin r → E n := fun j => q j.succ - q 0
    let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j =>
      if i = k then (if j = k then -1 else 0)
      else (if j = i then 1 else if j = k then -1 else 0)
    have hA_sq : A * A = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hik : i = k
      · subst hik
        rw [Finset.sum_eq_single i]
        · simp [A, eq_comm]
        · intro l _ hli; simp [A, hli]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · by_cases hjk : j = k
        · subst hjk
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            Finset.sum_eq_single j]
          · simp [A, hik, Ne.symm hik]
          · intro l hl hlj
            have hli : l ≠ i := (Finset.mem_erase.mp hl).1
            simp [A, hik, hli, hlj]
          · intro h; exact (h (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ j⟩)).elim
        · rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij; simp [A, hik]
            · simp [A, hik, hjk, hij, Ne.symm hij]
          · intro l _ hli
            by_cases hlk : l = k
            · subst hlk; simp [A, hik, hjk]
            · simp [A, hik, hli, hlk]
          · intro h; exact (h (Finset.mem_univ i)).elim
    have hAdet_sq : A.det ^ 2 = 1 := by
      have h1 : A.det * A.det = 1 := by rw [← Matrix.det_mul, hA_sq, Matrix.det_one]
      linarith [sq A.det]
    let w : Fin r → E n := fun i => ∑ j : Fin r, A i j • v j
    have hw_k : w k = q 0 - q k.succ := by
      simp only [w]
      rw [Finset.sum_eq_single k]
      · simp [A, v]
      · intro l _ hlk; simp [A, hlk]
      · intro h; exact (h (Finset.mem_univ k)).elim
    have hw_ne : ∀ i : Fin r, i ≠ k → w i = q i.succ - q k.succ := by
      intro i hik
      simp only [w]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sum_eq_single k]
      · simp [A, hik, Ne.symm hik, v]
      · intro l hl hlk
        have hli : l ≠ i := (Finset.mem_erase.mp hl).1
        simp [A, hik, hli, hlk]
      · intro h; exact (h (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩)).elim
    -- Permute w to match k.succ.succAbove
    let e : Fin r ≃ Fin r :=
      { toFun := fun j => if hj : j.val = 0 then k
          else if hjk : j.val ≤ k.val then ⟨j.val - 1, by omega⟩
          else j
        invFun := fun i => if hik : i = k then ⟨0, Nat.zero_lt_of_lt k.isLt⟩
          else if hil : i.val < k.val then ⟨i.val + 1, by omega⟩
          else i
        left_inv := fun j => by
          ext; dsimp only
          have hjlt := j.isLt
          have hklt := k.isLt
          by_cases h1 : j.val = 0
          · simp [h1]
          · by_cases h2 : j.val ≤ k.val
            · have hne : (⟨j.val - 1, by omega⟩ : Fin r) ≠ k := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              have hlt : j.val - 1 < k.val := by omega
              simp [h1, h2, hne, hlt]
              omega
            · have hne : j ≠ k := by intro h; subst h; omega
              have hlt : ¬ j.val < k.val := by omega
              simp [h1, h2, hne, hlt]
        right_inv := fun i => by
          ext; dsimp only
          have hilt := i.isLt
          have hklt := k.isLt
          by_cases h1 : i = k
          · subst h1; simp
          · have hvalne : i.val ≠ k.val := fun h => h1 (Fin.ext h)
            by_cases h2 : i.val < k.val
            · have hle : i.val + 1 ≤ k.val := by omega
              simp [h1, h2, hle]
            · have hne0 : i.val ≠ 0 := by omega
              have hle : ¬ i.val ≤ k.val := by omega
              simp [h1, h2, hne0, hle] }
    have hmatch : (fun j : Fin r => q (k.succ.succAbove j) - q k.succ) = w ∘ e := by
      funext j
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
      split_ifs with hj0 hjk
      · rw [hw_k]
        have hlt : j.castSucc < k.succ := by rw [Fin.lt_def]; simp; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
        have hj0' : j.castSucc = 0 := Fin.ext (by simp [hj0])
        rw [hj0']
      · have hne : (⟨j.val - 1, by omega⟩ : Fin r) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hw_ne _ hne]
        have hlt : j.castSucc < k.succ := by rw [Fin.lt_def]; simp; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
        have heq : j.castSucc = (⟨j.val - 1, by omega⟩ : Fin r).succ := Fin.ext (by simp; omega)
        rw [heq]
      · have hne : j ≠ k := by intro h; subst h; omega
        rw [hw_ne j hne]
        have hle : k.succ ≤ j.castSucc := by rw [Fin.le_def]; simp; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
    rw [hmatch, gramDet_perm e w]
    have htr := gramDet_linear_transform A v
    rw [hAdet_sq, one_mul] at htr
    exact htr

lemma simplex_height_of_gramDet {n r : ℕ} (q : Fin (r + 1) → E n) (C γ : ℝ)
    (hγ : 0 < γ) (hC : 0 < C)
    (hdiam : ∀ a b : Fin (r + 1), ‖q a - q b‖ ≤ C)
    (hstep : ∀ s : Fin r,
      let S : Submodule ℝ (E n) := Submodule.span ℝ (Set.range fun j : Fin s.val => q ⟨j.val + 1, by omega⟩ - q 0)
      γ ≤ ‖(q s.succ - q 0) - S.starProjection (q s.succ - q 0)‖) :
    ∀ (a : Fin (r + 1)) (b : Fin r),
      γ ^ r / C ^ (r - 1) ≤
        ‖(q (a.succAbove b) - q a) -
          (Submodule.span ℝ {u | ∃ j : Fin r, j ≠ b ∧ u = q (a.succAbove j) - q a}).starProjection
            (q (a.succAbove b) - q a)‖ := by
  -- First prove gramDet (fun j : Fin r => q j.succ - q 0) ≥ γ^(2r)
  have hdet_lower : ∀ (k : ℕ) (hk : k ≤ r),
      γ ^ (2 * k) ≤ gramDet (fun j : Fin k => q ⟨j.val + 1, by omega⟩ - q 0) := by
    intro k
    induction k with
    | zero => intro _; simp [gramDet_zero]
    | succ k ih =>
      intro hk
      rw [gramDet_succ_eq]
      have hih := ih (by omega)
      have hst := hstep ⟨k, by omega⟩
      dsimp only at hst
      have hsub_eq : (fun j : Fin k => q ⟨j.val + 1, by omega⟩ - q 0) =
          (fun j : Fin (k + 1) => q ⟨j.val + 1, by omega⟩ - q 0) ∘ Fin.castSucc := by
        ext j; rfl
      have hlast_eq : (⟨(Fin.last k).val + 1, by omega⟩ : Fin (r + 1)) = (⟨k, by omega⟩ : Fin r).succ := rfl
      rw [← hsub_eq, hlast_eq]
      have hsq : γ ^ 2 ≤ ‖(q (⟨k, by omega⟩ : Fin r).succ - q 0) -
          (Submodule.span ℝ (Set.range fun j : Fin k => q ⟨j.val + 1, by omega⟩ - q 0)).starProjection
            (q (⟨k, by omega⟩ : Fin r).succ - q 0)‖ ^ 2 :=
        pow_le_pow_left₀ hγ.le hst 2
      calc γ ^ (2 * (k + 1)) = γ ^ 2 * γ ^ (2 * k) := by ring
        _ ≤ _ := mul_le_mul hsq hih (by positivity) (sq_nonneg _)
  have hdet_all : γ ^ (2 * r) ≤ gramDet (fun j : Fin r => q j.succ - q 0) := by
    have hfun : (fun j : Fin r => q j.succ - q 0) = (fun j : Fin r => q ⟨j.val + 1, by omega⟩ - q 0) := by
      ext j; rfl
    rw [hfun]
    exact hdet_lower r le_rfl
  intro a b
  -- Handle r = 0 vacuously (Fin 0 is empty)
  cases r with
  | zero => exact b.elim0
  | succ r' =>
    let v : Fin (r' + 1) → E n := fun j => q (a.succAbove j) - q a
    have hdet_v : γ ^ (2 * (r' + 1)) ≤ gramDet v := by
      rw [gramDet_shift_base q a]
      exact hdet_all
    -- Swap b to Fin.last r'
    let e : Fin (r' + 1) ≃ Fin (r' + 1) := Equiv.swap b (Fin.last r')
    have hdet_ve : gramDet (v ∘ e) = gramDet v := gramDet_perm e v
    rw [gramDet_succ_eq (v ∘ e)] at hdet_ve
    have hlast : (v ∘ e) (Fin.last r') = v b := by simp [e]
    have hrange : Set.range ((v ∘ e) ∘ Fin.castSucc) =
        {u | ∃ j : Fin (r' + 1), j ≠ b ∧ u = v j} := by
      ext u
      simp only [Set.mem_range, Function.comp_apply, Set.mem_setOf_eq]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨e j.castSucc, ?_, rfl⟩
        intro h
        have h1 : e j.castSucc = e (Fin.last r') := by rw [h]; simp [e]
        exact Fin.castSucc_ne_last j (e.injective h1)
      · rintro ⟨j, hjb, rfl⟩
        have hne : e.symm j ≠ Fin.last r' := by
          intro h
          have : j = e (Fin.last r') := by rw [← h, Equiv.apply_symm_apply]
          simp [e] at this
          exact hjb this
        obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hne
        refine ⟨k, ?_⟩
        rw [hk, Equiv.apply_symm_apply]
    -- Upper bound on gramDet ((v ∘ e) ∘ Fin.castSucc)
    have hdet_sub_le : gramDet ((v ∘ e) ∘ Fin.castSucc) ≤ C ^ (2 * r') := by
      calc gramDet ((v ∘ e) ∘ Fin.castSucc)
          ≤ ∏ j : Fin r', ‖((v ∘ e) ∘ Fin.castSucc) j‖ ^ 2 := gramDet_le_prod_norm_sq _
        _ ≤ ∏ _j : Fin r', C ^ 2 := by
            apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
            intro j _
            exact pow_le_pow_left₀ (norm_nonneg _) (hdiam _ _) 2
        _ = C ^ (2 * r') := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    let H := ‖v b - (Submodule.span ℝ {u | ∃ j : Fin (r' + 1), j ≠ b ∧ u = v j}).starProjection (v b)‖
    have hHsq : γ ^ (2 * (r' + 1)) ≤ H ^ 2 * C ^ (2 * r') := by
      have he_last : e (Fin.last r') = b := Equiv.swap_apply_right b (Fin.last r')
      have h1 : γ ^ (2 * (r' + 1)) ≤ H ^ 2 * gramDet ((v ∘ e) ∘ Fin.castSucc) := by
        rw [← hdet_ve] at hdet_v
        simpa [H, he_last, hrange] using hdet_v
      exact le_trans h1 (mul_le_mul_of_nonneg_left hdet_sub_le (sq_nonneg _))
    have hHsq2 : (γ ^ (r' + 1) / C ^ r') ^ 2 ≤ H ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have hpow1 : (γ ^ (r' + 1)) ^ 2 = γ ^ (2 * (r' + 1)) := by ring
      have hpow2 : (C ^ r') ^ 2 = C ^ (2 * r') := by ring
      rw [hpow1, hpow2]
      exact hHsq
    have hHnn : 0 ≤ H := norm_nonneg _
    have hlhs_nn : 0 ≤ γ ^ (r' + 1) / C ^ r' := by positivity
    simpa [H, v] using le_of_sq_le_sq hHsq2 hHnn

lemma span_coeff_le_of_height {n r : ℕ} (v : Fin r → E n) (γ₁ : ℝ) (hγ₁ : 0 < γ₁)
    (hheight : ∀ b : Fin r,
      γ₁ ≤ ‖v b - (Submodule.span ℝ {u | ∃ j : Fin r, j ≠ b ∧ u = v j}).starProjection (v b)‖) :
    (∀ c : Fin r → ℝ, ∀ b : Fin r, |c b| * γ₁ ≤ ‖∑ i : Fin r, c i • v i‖) ∧
    (∀ z ∈ Submodule.span ℝ (Set.range v),
      ‖z‖ ≤ (1 / γ₁) * ∑ i : Fin r, |⟪z, v i⟫_ℝ|) ∧
    (∀ b : Fin r → ℝ, ∃! z : Submodule.span ℝ (Set.range v),
      (∀ i : Fin r, ⟪z.1, v i⟫_ℝ = b i) ∧ ‖z.1‖ ≤ (1 / γ₁) * ∑ i : Fin r, |b i|) := by
  have hcoeff : ∀ c : Fin r → ℝ, ∀ b : Fin r, |c b| * γ₁ ≤ ‖∑ i : Fin r, c i • v i‖ := by
    intro c b
    let Sb : Submodule ℝ (E n) := Submodule.span ℝ {u | ∃ j : Fin r, j ≠ b ∧ u = v j}
    let hb : E n := v b - Sb.starProjection (v b)
    have hhb_orth : hb ∈ Sbᗮ := Submodule.sub_starProjection_mem_orthogonal (v b)
    have hhb_norm : γ₁ ≤ ‖hb‖ := hheight b
    have hinner : ⟪∑ i : Fin r, c i • v i, hb⟫_ℝ = c b * ‖hb‖ ^ 2 := by
      rw [sum_inner, Finset.sum_eq_single b]
      · rw [real_inner_smul_left]
        have h1 : ⟪v b, hb⟫_ℝ = ‖hb‖ ^ 2 := by
          have hvdecomp : v b = hb + Sb.starProjection (v b) := by simp [hb]
          conv_lhs => rw [hvdecomp]
          rw [inner_add_left, real_inner_self_eq_norm_sq,
            (Submodule.mem_orthogonal Sb hb).mp hhb_orth _ (Submodule.starProjection_apply_mem Sb _),
            add_zero]
        rw [h1]
      · intro i _ hib
        rw [real_inner_smul_left]
        have hvi : v i ∈ Sb := Submodule.subset_span ⟨i, hib, rfl⟩
        rw [(Submodule.mem_orthogonal Sb hb).mp hhb_orth (v i) hvi, mul_zero]
      · intro h; exact (h (Finset.mem_univ b)).elim
    have hcs : |c b| * ‖hb‖ ^ 2 ≤ ‖∑ i : Fin r, c i • v i‖ * ‖hb‖ := by
      have h1 := abs_real_inner_le_norm (∑ i : Fin r, c i • v i) hb
      rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖hb‖)] at h1
      exact h1
    have hhb_pos : 0 < ‖hb‖ := lt_of_lt_of_le hγ₁ hhb_norm
    have hle : |c b| * ‖hb‖ ≤ ‖∑ i : Fin r, c i • v i‖ := by
      nlinarith
    calc |c b| * γ₁ ≤ |c b| * ‖hb‖ := mul_le_mul_of_nonneg_left hhb_norm (abs_nonneg _)
      _ ≤ ‖∑ i : Fin r, c i • v i‖ := hle
  have hdual : ∀ z ∈ Submodule.span ℝ (Set.range v),
      ‖z‖ ≤ (1 / γ₁) * ∑ i : Fin r, |⟪z, v i⟫_ℝ| := by
    intro z hz
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    rcases hz with ⟨c, rfl⟩
    have hsq : ‖∑ i : Fin r, c i • v i‖ ^ 2 ≤
        (‖∑ i : Fin r, c i • v i‖ / γ₁) * ∑ i : Fin r, |⟪∑ j : Fin r, c j • v j, v i⟫_ℝ| := by
      calc ‖∑ i : Fin r, c i • v i‖ ^ 2
          = ⟪∑ j : Fin r, c j • v j, ∑ i : Fin r, c i • v i⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ∑ i : Fin r, c i * ⟪∑ j : Fin r, c j • v j, v i⟫_ℝ := by
            rw [inner_sum]; apply Finset.sum_congr rfl; intro i _; rw [real_inner_smul_right]
        _ ≤ ∑ i : Fin r, |c i| * |⟪∑ j : Fin r, c j • v j, v i⟫_ℝ| := by
            apply Finset.sum_le_sum; intro i _
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ ∑ i : Fin r, (‖∑ j : Fin r, c j • v j‖ / γ₁) * |⟪∑ j : Fin r, c j • v j, v i⟫_ℝ| := by
            apply Finset.sum_le_sum; intro i _
            have hci : |c i| ≤ ‖∑ j : Fin r, c j • v j‖ / γ₁ :=
              (le_div_iff₀ hγ₁).mpr (hcoeff c i)
            exact mul_le_mul_of_nonneg_right hci (abs_nonneg _)
        _ = (‖∑ j : Fin r, c j • v j‖ / γ₁) * ∑ i : Fin r, |⟪∑ j : Fin r, c j • v j, v i⟫_ℝ| := by
            rw [← Finset.mul_sum]
    by_cases hz0 : ‖∑ i : Fin r, c i • v i‖ = 0
    · rw [hz0]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · have hzpos : 0 < ‖∑ i : Fin r, c i • v i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
      have hdiv : ‖∑ i : Fin r, c i • v i‖ * ‖∑ i : Fin r, c i • v i‖ ≤
          ‖∑ i : Fin r, c i • v i‖ * ((1 / γ₁) * ∑ i : Fin r, |⟪∑ j : Fin r, c j • v j, v i⟫_ℝ|) := by
        calc _ = ‖∑ i : Fin r, c i • v i‖ ^ 2 := (sq _).symm
          _ ≤ (‖∑ i : Fin r, c i • v i‖ / γ₁) * ∑ i : Fin r, |⟪∑ j : Fin r, c j • v j, v i⟫_ℝ| := hsq
          _ = ‖∑ i : Fin r, c i • v i‖ * ((1 / γ₁) * ∑ i : Fin r, |⟪∑ j : Fin r, c j • v j, v i⟫_ℝ|) := by ring
      exact le_of_mul_le_mul_left hdiv hzpos
  refine ⟨hcoeff, hdual, ?_⟩
  let S : Submodule ℝ (E n) := Submodule.span ℝ (Set.range v)
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := hcoeff c i
    rw [hc, norm_zero] at h1
    have : |c i| = 0 := le_antisymm (by nlinarith) (abs_nonneg _)
    exact abs_eq_zero.mp this
  have hdimS : Module.finrank ℝ S = r := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  let Φ : S →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun z i => ⟪z.1, v i⟫_ℝ
      map_add' := fun z₁ z₂ => by ext i; exact inner_add_left z₁.1 z₂.1 (v i)
      map_smul' := fun a z => by ext i; exact real_inner_smul_left z.1 (v i) a }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hnorm := hdual z.1 z.2
    have hsum0 : ∑ i : Fin r, |⟪z.1, v i⟫_ℝ| = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : ⟪z.1, v i⟫_ℝ = 0 := congrFun hz i
      simp [hi]
    rw [hsum0, mul_zero] at hnorm
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  have hΦ_surj : Function.Surjective Φ := by
    have hdim_eq : Module.finrank ℝ S = Module.finrank ℝ (Fin r → ℝ) := by
      rw [hdimS, Module.finrank_fin_fun]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hΦ_inj
  intro b
  obtain ⟨z, hz⟩ := hΦ_surj b
  have hzi : ∀ i : Fin r, ⟪z.1, v i⟫_ℝ = b i := fun i => congrFun hz i
  refine ⟨z, ⟨hzi, ?_⟩, ?_⟩
  · have hnorm := hdual z.1 z.2
    simp_rw [hzi] at hnorm
    exact hnorm
  · rintro z' ⟨hz', _⟩
    apply hΦ_inj
    ext i
    change ⟪z'.1, v i⟫_ℝ = ⟪z.1, v i⟫_ℝ
    rw [hz' i, hzi i]

/-! #### Module 3: Maximal Net, Sequential Generic Perturbation, and Uniform Non-Sliver -/

lemma starProjection_dist_le {n : ℕ} (S : Submodule ℝ (E n)) (x w : E n) (hw : w ∈ S) :
    ‖x - S.starProjection x‖ ≤ ‖x - w‖ := by
  have hdiff : S.starProjection x - w ∈ S := S.sub_mem (Submodule.starProjection_apply_mem S x) hw
  have horth : ⟪x - S.starProjection x, S.starProjection x - w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal S _).mp (Submodule.sub_starProjection_mem_orthogonal x) _ hdiff
  have hdecomp : x - w = (x - S.starProjection x) + (S.starProjection x - w) := by abel
  have hsq : ‖x - w‖ ^ 2 = ‖x - S.starProjection x‖ ^ 2 + ‖S.starProjection x - w‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth]; ring
  nlinarith [norm_nonneg (x - w), norm_nonneg (x - S.starProjection x)]

lemma exists_maximal_net {m : ℕ} {M : Set (E m)} (hcomp : IsCompact M) (hMne : M.Nonempty)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N : ℕ) (p₀ : Fin N → E m),
      0 < N ∧
      (∀ i, p₀ i ∈ M) ∧
      (∀ i j, i ≠ j → δ ≤ ‖p₀ i - p₀ j‖) ∧
      (∀ x ∈ M, ∃ i, ‖x - p₀ i‖ < δ) := by
  classical
  have hcov : M ⊆ ⋃ x : M, Metric.ball x.1 (δ / 2) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos hδ)⟩
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun x : M => Metric.ball x.1 (δ / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have hcard_bound : ∀ S : Finset (E m), (∀ x ∈ S, x ∈ M) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖x - y‖) → S.card ≤ t.card := by
    intro S hSM hSsep
    have hex : ∀ x ∈ S, ∃ a ∈ t, x ∈ Metric.ball a.1 (δ / 2) := by
      intro x hx
      have hmem := ht (hSM x hx)
      simp only [Set.mem_iUnion] at hmem
      rcases hmem with ⟨a, ha, hb⟩
      exact ⟨a, ha, hb⟩
    let f : E m → M := fun x => if hx : x ∈ S then Classical.choose (hex x hx) else
      ⟨Classical.choose hMne, Classical.choose_spec hMne⟩
    have hf_mem : ∀ x ∈ S, f x ∈ t := fun x hx => by
      simp only [f, dif_pos hx]; exact (Classical.choose_spec (hex x hx)).1
    have hf_ball : ∀ x ∈ S, x ∈ Metric.ball (f x).1 (δ / 2) := fun x hx => by
      simp only [f, dif_pos hx]; exact (Classical.choose_spec (hex x hx)).2
    have hf_inj : Set.InjOn f S := by
      intro x hx y hy hxy
      by_contra hne
      have h1 : ‖x - (f x).1‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hf_ball x hx
      have h2 : ‖y - (f y).1‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hf_ball y hy
      rw [← hxy] at h2
      have hsep := hSsep x hx y hy hne
      have htri : ‖x - y‖ ≤ ‖x - (f x).1‖ + ‖y - (f x).1‖ := by
        have heq : x - y = (x - (f x).1) - (y - (f x).1) := by abel
        rw [heq]; exact norm_sub_le _ _
      linarith
    exact Finset.card_le_card_of_injOn f hf_mem hf_inj
  let Good : ℕ → Prop := fun k => ∃ S : Finset (E m), S.card = k ∧
    (∀ x ∈ S, x ∈ M) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖x - y‖)
  have hGood1 : Good 1 := by
    rcases hMne with ⟨x, hx⟩
    exact ⟨{x}, Finset.card_singleton x, fun y hy => (Finset.mem_singleton.mp hy) ▸ hx,
      fun a ha b hb hab => (hab (by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb])).elim⟩
  let N := Nat.findGreatest Good t.card
  have hGoodN : Good N := Nat.findGreatest_spec (P := Good) (m := 1)
    (by
      rcases hGood1 with ⟨S, hSc, hSM, hSsep⟩
      rw [← hSc]; exact hcard_bound S hSM hSsep) hGood1
  have hNpos : 0 < N := by
    have h1le : 1 ≤ N := Nat.le_findGreatest (by
      rcases hGood1 with ⟨S, hSc, hSM, hSsep⟩
      rw [← hSc]; exact hcard_bound S hSM hSsep) hGood1
    omega
  rcases hGoodN with ⟨S, hScard, hSM, hSsep⟩
  have hmax : ∀ x ∈ M, ∃ p ∈ S, ‖x - p‖ < δ := by
    intro x hx
    by_contra hfar
    push Not at hfar
    have hxnot : x ∉ S := fun hxS => by
      have := hfar x hxS
      rw [sub_self, norm_zero] at this
      linarith
    let S' := insert x S
    have hS'M : ∀ y ∈ S', y ∈ M := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact hx
      · exact hSM y hyS
    have hS'sep : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → δ ≤ ‖a - b‖ := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haS <;>
        rcases Finset.mem_insert.mp hb with rfl | hbS
      · exact (hab rfl).elim
      · exact hfar b hbS
      · rw [norm_sub_rev]; exact hfar a haS
      · exact hSsep a haS b hbS hab
    have hS'card : S'.card = N + 1 := by rw [Finset.card_insert_of_notMem hxnot, hScard]
    have hle : N + 1 ≤ t.card := hS'card ▸ hcard_bound S' hS'M hS'sep
    have hGoodN1 : Good (N + 1) := ⟨S', hS'card, hS'M, hS'sep⟩
    have hleN := Nat.le_findGreatest hle hGoodN1
    omega
  let e : Fin N ≃ S := (finCongr hScard.symm).trans S.equivFin.symm
  refine ⟨N, fun i => (e i).1, hNpos, fun i => hSM _ (e i).2, ?_, ?_⟩
  · intro i j hij
    exact hSsep _ (e i).2 _ (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
  · intro x hx
    rcases hmax x hx with ⟨p, hp, hlt⟩
    refine ⟨e.symm ⟨p, hp⟩, ?_⟩
    simpa using hlt

lemma local_packing_bound {n m N : ℕ} (hn : 0 < n) {M : Set (E m)} {r₀ K δ : ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hr₀ : 16 * δ < r₀) (hKδ : K * (16 * δ) ≤ 1 / 4)
    (G : ∀ x ∈ M, LocalGraph n M x r₀ K)
    (p₀ : Fin N → E m) (hpM : ∀ i, p₀ i ∈ M) (hpsep : ∀ i j, i ≠ j → δ ≤ ‖p₀ i - p₀ j‖)
    (x : E m) (hx : x ∈ M) :
    ((Finset.univ.filter (fun j : Fin N => ‖p₀ j - x‖ < 7 * δ)).card : ℝ) ≤ (24 : ℝ) ^ n := by
  classical
  let Gx := G x hx
  let P := Gx.L.toContinuousLinearMap.adjoint
  let Nbr : Finset (Fin N) := Finset.univ.filter (fun j => ‖p₀ j - x‖ < 7 * δ)
  let q : Fin N → E n := fun j => P (p₀ j - x)
  have hq_norm : ∀ j ∈ Nbr, ‖q j‖ < 7 * δ := fun j hj =>
    lt_of_le_of_lt (linearIsometry_norm_adjoint_le Gx.L _) (Finset.mem_filter.mp hj).2
  have hq_sep : ∀ i ∈ Nbr, ∀ j ∈ Nbr, i ≠ j → 2 * (δ / 3) ≤ ‖q i - q j‖ := by
    intro i hi j hj hij
    have hi_lt : ‖p₀ i - x‖ < r₀ := lt_trans (Finset.mem_filter.mp hi).2 (by linarith)
    have hj_lt : ‖p₀ j - x‖ < r₀ := lt_trans (Finset.mem_filter.mp hj).2 (by linarith)
    have hi_repr := Gx.repr (p₀ i) (hpM i) hi_lt
    have hj_repr := Gx.repr (p₀ j) (hpM j) hj_lt
    have hdsq : ‖p₀ i - p₀ j‖ ^ 2 = ‖q i - q j‖ ^ 2 + ‖Gx.φ (q i) - Gx.φ (q j)‖ ^ 2 := by
      conv_lhs => rw [hi_repr, hj_repr]
      exact localGraph_dist_sq Gx (q i) (q j)
    have hqi_ball : q i ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hq_norm i hi]
    have hqj_ball : q j ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hq_norm j hj]
    have hφlip : ‖Gx.φ (q i) - Gx.φ (q j)‖ ≤ (1 / 4 : ℝ) * ‖q i - q j‖ := by
      have h1 := Gx.φ_lip (q i) hqi_ball (q j) hqj_ball
      have hsum : ‖q i‖ + ‖q j‖ ≤ 16 * δ := by linarith [hq_norm i hi, hq_norm j hj]
      have hKsum : K * (‖q i‖ + ‖q j‖) ≤ 1 / 4 := by
        calc K * (‖q i‖ + ‖q j‖) ≤ K * (16 * δ) := by gcongr
          _ ≤ 1 / 4 := hKδ
      exact le_trans h1 (mul_le_mul_of_nonneg_right hKsum (norm_nonneg _))
    have hsep := hpsep i j hij
    have hsq1 : δ ^ 2 ≤ ‖p₀ i - p₀ j‖ ^ 2 := pow_le_pow_left₀ hδ.le hsep 2
    have hsq2 : ‖Gx.φ (q i) - Gx.φ (q j)‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖q i - q j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hφlip 2
    nlinarith [norm_nonneg (q i - q j)]
  have hq_inj : Set.InjOn q Nbr := by
    intro i hi j hj hqeq
    by_contra hne
    have h1 := hq_sep i hi j hj hne
    rw [hqeq, sub_self, norm_zero] at h1
    linarith
  have hcard_eq : (Nbr.image q).card = Nbr.card := Finset.card_image_of_injOn hq_inj
  have hpack := packing_card_le hn (δ / 3) (8 * δ) (by positivity) (by linarith) (Nbr.image q)
    (fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      linarith [hq_norm j hj])
    (fun u hu v hv huv => by
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      exact hq_sep i hi j hj (fun hij => huv (congrArg q hij)))
  rw [hcard_eq] at hpack
  have hratio : 8 * δ / (δ / 3) = 24 := by field_simp; ring
  rw [hratio] at hpack
  exact hpack

/-! ##### Dimensionless constants for generic perturbation -/

noncomputable def packD (n : ℕ) : ℕ := 24 ^ n

noncomputable def gammaSeq (n : ℕ) : ℝ := 1 / (32 * (2 : ℝ) ^ (packD n + n))

noncomputable def gammaUnif (n : ℕ) : ℝ := (gammaSeq n / 2) ^ n / (16 : ℝ) ^ n

noncomputable def tauCocirc (n : ℕ) : ℝ :=
  (1 / (4 * (2 : ℝ) ^ (packD n) * (n : ℝ) * (32 : ℝ) ^ n)) ^ 2

lemma gammaSeq_pos (n : ℕ) : 0 < gammaSeq n := by
  unfold gammaSeq; positivity

lemma gammaSeq_le_one (n : ℕ) : gammaSeq n ≤ 1 := by
  unfold gammaSeq
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (packD n + n) := one_le_pow₀ (by norm_num)
  rw [div_le_one (by positivity)]
  linarith

lemma gammaUnif_pos (n : ℕ) : 0 < gammaUnif n := by
  unfold gammaUnif
  have := gammaSeq_pos n
  positivity

lemma gammaUnif_le_gammaSeq_half (n : ℕ) (hn : 0 < n) : gammaUnif n ≤ gammaSeq n / 2 := by
  unfold gammaUnif
  have hgs : 0 < gammaSeq n := gammaSeq_pos n
  have hle1 : gammaSeq n / 2 ≤ 1 := by linarith [gammaSeq_le_one n]
  have hpow_le : (gammaSeq n / 2) ^ n ≤ gammaSeq n / 2 := by
    have hpow_eq : ∀ x : ℝ, x ^ n = x * x ^ (n - 1) := fun x => by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [hpow_eq (gammaSeq n / 2)]
    calc (gammaSeq n / 2) * (gammaSeq n / 2) ^ (n - 1)
        ≤ (gammaSeq n / 2) * 1 := by
          gcongr; exact pow_le_one₀ (by positivity) hle1
      _ = gammaSeq n / 2 := mul_one _
  have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  calc (gammaSeq n / 2) ^ n / (16 : ℝ) ^ n
      ≤ (gammaSeq n / 2) ^ n / 1 := by gcongr
    _ = (gammaSeq n / 2) ^ n := div_one _
    _ ≤ gammaSeq n / 2 := hpow_le

lemma tauCocirc_pos (n : ℕ) (hn : 0 < n) : 0 < tauCocirc n := by
  unfold tauCocirc
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

lemma tauCocirc_le_one (n : ℕ) (hn : 0 < n) : tauCocirc n ≤ 1 := by
  unfold tauCocirc
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (packD n) := one_le_pow₀ (by norm_num)
  have h32 : (1 : ℝ) ≤ (32 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hden : 1 ≤ 4 * (2 : ℝ) ^ (packD n) * (n : ℝ) * (32 : ℝ) ^ n := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (packD n) * (n : ℝ) * (32 : ℝ) ^ n := by
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (packD n) * (n : ℝ) * (32 : ℝ) ^ n := by gcongr
    linarith
  have hfrac : 1 / (4 * (2 : ℝ) ^ (packD n) * (n : ℝ) * (32 : ℝ) ^ n) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hden
  nlinarith [div_nonneg zero_le_one (by linarith : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (packD n) * (n : ℝ) * (32 : ℝ) ^ n)]

private lemma uniform_nonsliver_step {n m r k : ℕ} (hn : 0 < n) (hr : r ≤ n) (hk : k + 1 ≤ r)
    {M : Set (E m)} {r₀ K δ : ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hr₀ : 16 * δ < r₀)
    (hKδ : (1 + (n : ℝ) * 16 / gammaUnif n) * 128 * K * δ ≤ gammaSeq n / 2)
    (G : ∀ x ∈ M, LocalGraph n M x r₀ K)
    (p p₀ : Fin (r + 1) → E m) (hpM : ∀ a, p a ∈ M) (hp₀M : ∀ a, p₀ a ∈ M)
    (hseq_k :
      let s_fin : Fin r := ⟨k, by omega⟩
      let Gs := G (p₀ s_fin.succ) (hp₀M s_fin.succ)
      let Ps := Gs.L.toContinuousLinearMap.adjoint
      let qs : Fin (r + 1) → E n := fun a => Ps (p a - p₀ s_fin.succ)
      let Ss : Submodule ℝ (E n) :=
        Submodule.span ℝ (Set.range fun j : Fin k => qs ⟨j.val + 1, by omega⟩ - qs 0)
      gammaSeq n * δ ≤ ‖(qs s_fin.succ - qs 0) - Ss.starProjection (qs s_fin.succ - qs 0)‖)
    (y : E m) (hy : y ∈ M) (hpy : ∀ a, ‖p a - y‖ < 8 * δ)
    (hstep_prev :
      let Gy := G y hy
      let q : Fin (r + 1) → E n := fun a => Gy.L.toContinuousLinearMap.adjoint (p a - y)
      ∀ s' : Fin k,
        let S' : Submodule ℝ (E n) :=
          Submodule.span ℝ (Set.range fun j : Fin s'.val => q ⟨j.val + 1, by omega⟩ - q 0)
        (gammaSeq n / 2) * δ ≤ ‖(q ⟨s'.val + 1, by omega⟩ - q 0) - S'.starProjection (q ⟨s'.val + 1, by omega⟩ - q 0)‖) :
    let Gy := G y hy
    let q : Fin (r + 1) → E n := fun a => Gy.L.toContinuousLinearMap.adjoint (p a - y)
    let Sk : Submodule ℝ (E n) :=
      Submodule.span ℝ (Set.range fun j : Fin k => q ⟨j.val + 1, by omega⟩ - q 0)
    (gammaSeq n / 2) * δ ≤ ‖(q ⟨k + 1, by omega⟩ - q 0) - Sk.starProjection (q ⟨k + 1, by omega⟩ - q 0)‖ := by
  intro Gy q Sk
  have hq_norm : ∀ a, ‖q a‖ < 8 * δ := fun a =>
    lt_of_le_of_lt (linearIsometry_norm_adjoint_le Gy.L _) (hpy a)
  have hdiam : ∀ a b, ‖q a - q b‖ ≤ 16 * δ := fun a b => by
    calc ‖q a - q b‖ ≤ ‖q a‖ + ‖q b‖ := norm_sub_le _ _
      _ ≤ 8 * δ + 8 * δ := by linarith [hq_norm a, hq_norm b]
      _ = 16 * δ := by ring
  let qk : Fin (k + 1) → E n := fun a => q ⟨a.val, by omega⟩
  have hheight_k : ∀ b : Fin k,
      gammaUnif n * δ ≤
        ‖(qk b.succ - qk 0) -
          (Submodule.span ℝ {u | ∃ j : Fin k, j ≠ b ∧ u = qk j.succ - qk 0}).starProjection
            (qk b.succ - qk 0)‖ := by
    intro b
    have h1 := simplex_height_of_gramDet qk (16 * δ) ((gammaSeq n / 2) * δ)
      (mul_pos (half_pos (gammaSeq_pos n)) hδ) (by positivity)
      (fun a b => hdiam _ _) hstep_prev 0 b
    have hge : gammaUnif n * δ ≤ ((gammaSeq n / 2) * δ) ^ k / (16 * δ) ^ (k - 1) := by
      have hgs : 0 < gammaSeq n := gammaSeq_pos n
      have hfrac_le1 : (gammaSeq n / 2) / 16 ≤ 1 := by linarith [gammaSeq_le_one n]
      have hpow : ((gammaSeq n / 2) / 16) ^ n ≤ ((gammaSeq n / 2) / 16) ^ k :=
        pow_le_pow_of_le_one (by positivity) hfrac_le1 (by omega)
      have hpow2 : (gammaSeq n / 2) ^ k / (16 : ℝ) ^ k ≤
          (gammaSeq n / 2) ^ k / (16 : ℝ) ^ (k - 1) := by
        have hle : (16 : ℝ) ^ (k - 1) ≤ (16 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
        gcongr
      have hdelta : ((gammaSeq n / 2) * δ) ^ k / (16 * δ) ^ (k - 1) =
          ((gammaSeq n / 2) ^ k / (16 : ℝ) ^ (k - 1)) * δ := by
        have hkpos : 1 ≤ k := by have := b.isLt; omega
        rw [mul_pow, mul_pow]
        have hdk : δ ^ k = δ ^ (k - 1) * δ := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        rw [hdk]
        have hne : δ ^ (k - 1) ≠ 0 := pow_ne_zero _ hδ.ne'
        field_simp
      rw [hdelta]
      unfold gammaUnif
      rw [← div_pow]
      have : ((gammaSeq n / 2) / 16) ^ k ≤ (gammaSeq n / 2) ^ k / (16 : ℝ) ^ (k - 1) := by
        rw [div_pow]; exact hpow2
      exact mul_le_mul_of_nonneg_right (le_trans hpow this) hδ.le
    exact le_trans hge (by simpa [Fin.succAbove_zero] using h1)
  let v : Fin k → E n := fun j => q ⟨j.val + 1, by omega⟩ - q 0
  let w : E n := Sk.starProjection (q ⟨k + 1, by omega⟩ - q 0)
  have hw_mem : w ∈ Sk := Submodule.starProjection_apply_mem Sk _
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
  rcases hw_mem with ⟨c, hc⟩
  have hw_norm : ‖w‖ ≤ 16 * δ := by
    have h1 : ‖w‖ ≤ ‖q ⟨k + 1, by omega⟩ - q 0‖ := by
      have hdecomp : q ⟨k + 1, by omega⟩ - q 0 =
          (q ⟨k + 1, by omega⟩ - q 0 - w) + w := by abel
      have horth : ⟪q ⟨k + 1, by omega⟩ - q 0 - w, w⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal Sk _).mp
          (Submodule.sub_starProjection_mem_orthogonal _) w (Submodule.starProjection_apply_mem Sk _)
      have hsq : ‖q ⟨k + 1, by omega⟩ - q 0‖ ^ 2 =
          ‖q ⟨k + 1, by omega⟩ - q 0 - w‖ ^ 2 + ‖w‖ ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [norm_add_sq_real, horth, mul_zero, add_zero]
      nlinarith [norm_nonneg w, norm_nonneg (q ⟨k + 1, by omega⟩ - q 0)]
    exact le_trans h1 (hdiam _ _)
  have hc_bound : ∀ j : Fin k, |c j| ≤ 16 / gammaUnif n := by
    intro j
    have h1 := (span_coeff_le_of_height v (gammaUnif n * δ) (mul_pos (gammaUnif_pos n) hδ)
      (fun b => by simpa [v, qk] using hheight_k b)).1 c j
    rw [hc] at h1
    have h2 : |c j| * (gammaUnif n * δ) ≤ 16 * δ := le_trans h1 hw_norm
    have h3 : |c j| * gammaUnif n ≤ 16 := by nlinarith
    exact (le_div_iff₀ (gammaUnif_pos n)).mpr h3
  let s_fin : Fin r := ⟨k, by omega⟩
  let Gs := G (p₀ s_fin.succ) (hp₀M s_fin.succ)
  let Ps := Gs.L.toContinuousLinearMap.adjoint
  let qs : Fin (r + 1) → E n := fun a => Ps (p a - p₀ s_fin.succ)
  let Ss : Submodule ℝ (E n) :=
    Submodule.span ℝ (Set.range fun j : Fin k => qs ⟨j.val + 1, by omega⟩ - qs 0)
  have hcomb_mem : ∑ j : Fin k, c j • (qs ⟨j.val + 1, by omega⟩ - qs 0) ∈ Ss :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hdist_le : gammaSeq n * δ ≤
      ‖(qs s_fin.succ - qs 0) - ∑ j : Fin k, c j • (qs ⟨j.val + 1, by omega⟩ - qs 0)‖ :=
    le_trans hseq_k (starProjection_dist_le Ss _ _ hcomb_mem)
  have hqs_diff : ∀ a : Fin (r + 1),
      qs a - qs 0 = Ps (Gy.L (q a - q 0)) + Ps (Gy.φ (q a) - Gy.φ (q 0)) := by
    intro a
    have ha_repr := Gy.repr (p a) (hpM a) (lt_trans (hpy a) (by linarith))
    have h0_repr := Gy.repr (p 0) (hpM 0) (lt_trans (hpy 0) (by linarith))
    have hpdiff : p a - p 0 = Gy.L (q a - q 0) + (Gy.φ (q a) - Gy.φ (q 0)) := by
      have hqa : Gy.L.toContinuousLinearMap.adjoint (p a - y) = q a := rfl
      have hq0 : Gy.L.toContinuousLinearMap.adjoint (p 0 - y) = q 0 := rfl
      rw [hqa] at ha_repr
      rw [hq0] at h0_repr
      rw [ha_repr, h0_repr, map_sub]
      abel
    have hqs_eq : qs a - qs 0 = Ps (p a - p 0) := by
      simp only [qs, ← map_sub]; congr 1; abel
    rw [hqs_eq, hpdiff, map_add]
  have hφ_err : ∀ a : Fin (r + 1), ‖Ps (Gy.φ (q a) - Gy.φ (q 0))‖ ≤ 128 * K * δ ^ 2 := by
    intro a
    have ha_ball : q a ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hq_norm a]
    have h0_ball : q 0 ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hq_norm 0]
    calc ‖Ps (Gy.φ (q a) - Gy.φ (q 0))‖
        ≤ ‖Gy.φ (q a) - Gy.φ (q 0)‖ := linearIsometry_norm_adjoint_le Gs.L _
      _ ≤ ‖Gy.φ (q a)‖ + ‖Gy.φ (q 0)‖ := norm_sub_le _ _
      _ ≤ K * ‖q a‖ ^ 2 + K * ‖q 0‖ ^ 2 :=
          add_le_add (Gy.φ_bound _ ha_ball) (Gy.φ_bound _ h0_ball)
      _ ≤ K * (8 * δ) ^ 2 + K * (8 * δ) ^ 2 := by
          have h1 : ‖q a‖ ^ 2 ≤ (8 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hq_norm a).le 2
          have h2 : ‖q 0‖ ^ 2 ≤ (8 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hq_norm 0).le 2
          nlinarith
      _ = 128 * K * δ ^ 2 := by ring
  let err : E n := Ps (Gy.φ (q s_fin.succ) - Gy.φ (q 0)) -
      ∑ j : Fin k, c j • Ps (Gy.φ (q ⟨j.val + 1, by omega⟩) - Gy.φ (q 0))
  have hdecomp : (qs s_fin.succ - qs 0) - ∑ j : Fin k, c j • (qs ⟨j.val + 1, by omega⟩ - qs 0) =
      Ps (Gy.L ((q s_fin.succ - q 0) - w)) + err := by
    have hlin_sum : ∑ j : Fin k, c j • Ps (Gy.L (q ⟨j.val + 1, by omega⟩ - q 0)) =
        Ps (Gy.L w) := by
      rw [← hc, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, map_smul]
    have hsub_lin : Ps (Gy.L ((q s_fin.succ - q 0) - w)) =
        Ps (Gy.L (q s_fin.succ - q 0)) - Ps (Gy.L w) := by
      rw [map_sub, map_sub]
    rw [hsub_lin, ← hlin_sum, hqs_diff s_fin.succ]
    simp_rw [hqs_diff, smul_add, Finset.sum_add_distrib]
    simp only [err]
    abel
  have herr_norm : ‖err‖ ≤ (1 + (n : ℝ) * 16 / gammaUnif n) * 128 * K * δ ^ 2 := by
    have hgu_pos : 0 < gammaUnif n := gammaUnif_pos n
    calc ‖err‖
        ≤ ‖Ps (Gy.φ (q s_fin.succ) - Gy.φ (q 0))‖ +
            ‖∑ j : Fin k, c j • Ps (Gy.φ (q ⟨j.val + 1, by omega⟩) - Gy.φ (q 0))‖ :=
          norm_sub_le _ _
      _ ≤ 128 * K * δ ^ 2 +
            ∑ j : Fin k, ‖c j • Ps (Gy.φ (q ⟨j.val + 1, by omega⟩) - Gy.φ (q 0))‖ :=
          add_le_add (hφ_err _) (norm_sum_le _ _)
      _ ≤ 128 * K * δ ^ 2 + ∑ _j : Fin k, (16 / gammaUnif n) * (128 * K * δ ^ 2) := by
          gcongr with j _
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hc_bound j) (hφ_err _) (norm_nonneg _) (by positivity)
      _ = (1 + (k : ℝ) * 16 / gammaUnif n) * (128 * K * δ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (1 + (n : ℝ) * 16 / gammaUnif n) * 128 * K * δ ^ 2 := by
          have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
          have hpos : 0 ≤ 128 * K * δ ^ 2 := by positivity
          have hfrac : (k : ℝ) * 16 / gammaUnif n ≤ (n : ℝ) * 16 / gammaUnif n := by gcongr
          nlinarith
  have hlin_norm : ‖Ps (Gy.L ((q s_fin.succ - q 0) - w))‖ ≤ ‖(q s_fin.succ - q 0) - w‖ := by
    calc ‖Ps (Gy.L ((q s_fin.succ - q 0) - w))‖
        ≤ ‖Gy.L ((q s_fin.succ - q 0) - w)‖ := linearIsometry_norm_adjoint_le Gs.L _
      _ = ‖(q s_fin.succ - q 0) - w‖ := Gy.L.norm_map _
  have herr_le : ‖err‖ ≤ (gammaSeq n / 2) * δ := by
    calc ‖err‖ ≤ ((1 + (n : ℝ) * 16 / gammaUnif n) * 128 * K * δ) * δ := by linarith
      _ ≤ (gammaSeq n / 2) * δ := mul_le_mul_of_nonneg_right hKδ hδ.le
  have htri : gammaSeq n * δ ≤ ‖(q s_fin.succ - q 0) - w‖ + ‖err‖ := by
    rw [hdecomp] at hdist_le
    have hna := norm_add_le (Ps (Gy.L ((q s_fin.succ - q 0) - w))) err
    linarith
  have hs_val : s_fin.succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
  rw [hs_val] at htri
  dsimp only [w] at htri
  linarith

/-- Uniform non-sliver property in any nearby chart, deduced from sequential non-sliverness. -/
lemma uniform_nonsliver_of_sequential {n m r : ℕ} (hn : 0 < n) (hr : r ≤ n)
    {M : Set (E m)} {r₀ K δ : ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hr₀ : 16 * δ < r₀)
    (hKδ : (1 + (n : ℝ) * 16 / gammaUnif n) * 128 * K * δ ≤ gammaSeq n / 2)
    (G : ∀ x ∈ M, LocalGraph n M x r₀ K)
    (p p₀ : Fin (r + 1) → E m) (hpM : ∀ a, p a ∈ M) (hp₀M : ∀ a, p₀ a ∈ M)
    (hseq : ∀ s : Fin r,
      let Gs := G (p₀ s.succ) (hp₀M s.succ)
      let Ps := Gs.L.toContinuousLinearMap.adjoint
      let qs : Fin (r + 1) → E n := fun a => Ps (p a - p₀ s.succ)
      let Ss : Submodule ℝ (E n) :=
        Submodule.span ℝ (Set.range fun j : Fin s.val => qs ⟨j.val + 1, by omega⟩ - qs 0)
      gammaSeq n * δ ≤ ‖(qs s.succ - qs 0) - Ss.starProjection (qs s.succ - qs 0)‖)
    (y : E m) (hy : y ∈ M) (hpy : ∀ a, ‖p a - y‖ < 8 * δ) :
    let Gy := G y hy
    let q : Fin (r + 1) → E n := fun a => Gy.L.toContinuousLinearMap.adjoint (p a - y)
    ∀ (a : Fin (r + 1)) (b : Fin r),
      gammaUnif n * δ ≤
        ‖(q (a.succAbove b) - q a) -
          (Submodule.span ℝ {u | ∃ j : Fin r, j ≠ b ∧ u = q (a.succAbove j) - q a}).starProjection
            (q (a.succAbove b) - q a)‖ := by
  intro Gy q
  have hq_norm : ∀ a, ‖q a‖ < 8 * δ := fun a =>
    lt_of_le_of_lt (linearIsometry_norm_adjoint_le Gy.L _) (hpy a)
  have hdiam : ∀ a b, ‖q a - q b‖ ≤ 16 * δ := fun a b => by
    calc ‖q a - q b‖ ≤ ‖q a‖ + ‖q b‖ := norm_sub_le _ _
      _ ≤ 8 * δ + 8 * δ := by linarith [hq_norm a, hq_norm b]
      _ = 16 * δ := by ring
  have hstep_ind : ∀ (k : ℕ) (hk : k ≤ r),
      ∀ s : Fin k,
        let Sk : Submodule ℝ (E n) :=
          Submodule.span ℝ (Set.range fun j : Fin s.val => q ⟨j.val + 1, by omega⟩ - q 0)
        (gammaSeq n / 2) * δ ≤ ‖(q ⟨s.val + 1, by omega⟩ - q 0) - Sk.starProjection (q ⟨s.val + 1, by omega⟩ - q 0)‖ := by
    intro k
    induction k with
    | zero => intro _ s; exact s.elim0
    | succ k ih =>
      intro hk s
      by_cases hsk : s.val < k
      · exact ih (by omega) ⟨s.val, hsk⟩
      · have hseqk : s.val = k := by omega
        have hstep := uniform_nonsliver_step hn hr hk hδ hK hr₀ hKδ G p p₀ hpM hp₀M
          (hseq ⟨k, by omega⟩) y hy hpy (ih (by omega))
        rcases s with ⟨sv, hsv⟩
        dsimp only at hseqk ⊢
        subst hseqk
        exact hstep
  -- Apply simplex_height_of_gramDet to the full (r + 1)-simplex q
  intro a b
  have h1 := simplex_height_of_gramDet q (16 * δ) ((gammaSeq n / 2) * δ)
    (mul_pos (half_pos (gammaSeq_pos n)) hδ) (by positivity) hdiam
    (fun s => hstep_ind r le_rfl s) a b
  cases r with
  | zero => exact b.elim0
  | succ r' =>
    have hge : gammaUnif n * δ ≤ ((gammaSeq n / 2) * δ) ^ (r' + 1) / (16 * δ) ^ r' := by
      have hgs : 0 < gammaSeq n := gammaSeq_pos n
      have hfrac_le1 : (gammaSeq n / 2) / 16 ≤ 1 := by linarith [gammaSeq_le_one n]
      have hpow : ((gammaSeq n / 2) / 16) ^ n ≤ ((gammaSeq n / 2) / 16) ^ (r' + 1) :=
        pow_le_pow_of_le_one (by positivity) hfrac_le1 hr
      have hpow2 : (gammaSeq n / 2) ^ (r' + 1) / (16 : ℝ) ^ (r' + 1) ≤
          (gammaSeq n / 2) ^ (r' + 1) / (16 : ℝ) ^ r' := by
        have hle : (16 : ℝ) ^ r' ≤ (16 : ℝ) ^ (r' + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ r')
        gcongr
      have hdelta : ((gammaSeq n / 2) * δ) ^ (r' + 1) / (16 * δ) ^ r' =
          ((gammaSeq n / 2) ^ (r' + 1) / (16 : ℝ) ^ r') * δ := by
        rw [mul_pow, mul_pow, pow_succ δ r']
        have hne : δ ^ r' ≠ 0 := pow_ne_zero _ hδ.ne'
        field_simp
      rw [hdelta]
      unfold gammaUnif
      rw [← div_pow]
      have : ((gammaSeq n / 2) / 16) ^ (r' + 1) ≤ (gammaSeq n / 2) ^ (r' + 1) / (16 : ℝ) ^ r' := by
        rw [div_pow]; exact hpow2
      exact mul_le_mul_of_nonneg_right (le_trans hpow this) hδ.le
    exact le_trans hge h1

/-- Uniqueness of an equidistant point in M for a non-sliver (n + 1)-tuple. -/
lemma equidistant_unique_of_nonsliver {n m : ℕ} (hn : 0 < n)
    {M : Set (E m)} {r₀ K δ : ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hr₀ : 16 * δ < r₀)
    (hKδ : (n : ℝ) * 512 * K ^ 2 * δ ^ 2 < gammaUnif n)
    (G : ∀ x ∈ M, LocalGraph n M x r₀ K)
    (p : Fin (n + 1) → E m) (hpM : ∀ a, p a ∈ M) (hp_diam : ∀ a b, ‖p a - p b‖ < 8 * δ)
    (hns : let G0 := G (p 0) (hpM 0)
      let v : Fin n → E n := fun i => G0.L.toContinuousLinearMap.adjoint (p i.succ - p 0)
      ∀ b : Fin n, gammaUnif n * δ ≤
        ‖v b - (Submodule.span ℝ {u | ∃ j : Fin n, j ≠ b ∧ u = v j}).starProjection (v b)‖)
    (x₁ x₂ : E m) (hx₁M : x₁ ∈ M) (hx₂M : x₂ ∈ M)
    (hx₁_dist : ‖x₁ - p 0‖ < 4 * δ) (hx₂_dist : ‖x₂ - p 0‖ < 4 * δ)
    (heq₁ : ∀ i : Fin n, ‖x₁ - p i.succ‖ = ‖x₁ - p 0‖)
    (heq₂ : ∀ i : Fin n, ‖x₂ - p i.succ‖ = ‖x₂ - p 0‖) :
    x₁ = x₂ := by
  let G0 := G (p 0) (hpM 0)
  let P0 := G0.L.toContinuousLinearMap.adjoint
  let v : Fin n → E n := fun i => P0 (p i.succ - p 0)
  let z₁ := P0 (x₁ - p 0)
  let z₂ := P0 (x₂ - p 0)
  have hx₁_repr := G0.repr x₁ hx₁M (lt_trans hx₁_dist (by linarith))
  have hx₂_repr := G0.repr x₂ hx₂M (lt_trans hx₂_dist (by linarith))
  have hv_norm : ∀ i : Fin n, ‖v i‖ < 8 * δ := fun i =>
    lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _) (hp_diam i.succ 0)
  have hz₁_norm : ‖z₁‖ < 4 * δ := lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _) hx₁_dist
  have hz₂_norm : ‖z₂‖ < 4 * δ := lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _) hx₂_dist
  -- Every vector in E n is in span (range v) since v has size n and is linearly independent
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := (span_coeff_le_of_height v (gammaUnif n * δ) (mul_pos (gammaUnif_pos n) hδ) hns).1 c i
    rw [hc, norm_zero] at h1
    exact abs_eq_zero.mp (le_antisymm (by nlinarith [mul_pos (gammaUnif_pos n) hδ]) (abs_nonneg _))
  have hspan_top : Submodule.span ℝ (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  have hinner_bound : ∀ i : Fin n, |⟪z₁ - z₂, v i⟫_ℝ| ≤ 512 * K ^ 2 * δ ^ 3 * ‖z₁ - z₂‖ := by
    intro i
    have hpi_repr := G0.repr (p i.succ) (hpM i.succ) (lt_trans (hp_diam i.succ 0) (by linarith))
    have hb1 := localGraph_bisector_eq G0 z₁ (v i)
    have hb2 := localGraph_bisector_eq G0 z₂ (v i)
    dsimp only at hb1 hb2
    rw [← hx₁_repr, ← hpi_repr, heq₁ i, sub_self, mul_zero] at hb1
    rw [← hx₂_repr, ← hpi_repr, heq₂ i, sub_self, mul_zero] at hb2
    have hdiff : ⟪z₁ - z₂, v i⟫_ℝ = -⟪G0.φ z₁ - G0.φ z₂, G0.φ (v i)⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]
      linarith
    have hz₁_ball : z₁ ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hz₂_ball : z₂ ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hvi_ball : v i ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hv_norm i]
    have hφlip := G0.φ_lip z₁ hz₁_ball z₂ hz₂_ball
    have hφvi := G0.φ_bound (v i) hvi_ball
    rw [hdiff, abs_neg]
    calc |⟪G0.φ z₁ - G0.φ z₂, G0.φ (v i)⟫_ℝ|
        ≤ ‖G0.φ z₁ - G0.φ z₂‖ * ‖G0.φ (v i)‖ := abs_real_inner_le_norm _ _
      _ ≤ (K * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖) * (K * ‖v i‖ ^ 2) :=
          mul_le_mul hφlip hφvi (norm_nonneg _) (by positivity)
      _ ≤ (K * (8 * δ) * ‖z₁ - z₂‖) * (K * (8 * δ) ^ 2) := by
          have hsum : ‖z₁‖ + ‖z₂‖ ≤ 8 * δ := by linarith
          have hvi2 : ‖v i‖ ^ 2 ≤ (8 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hv_norm i).le 2
          gcongr
      _ = 512 * K ^ 2 * δ ^ 3 * ‖z₁ - z₂‖ := by ring
  have hdual := (span_coeff_le_of_height v (gammaUnif n * δ) (mul_pos (gammaUnif_pos n) hδ) hns).2.1
    (z₁ - z₂) (hspan_top.symm ▸ Submodule.mem_top)
  have hnorm_le : ‖z₁ - z₂‖ ≤ ((n : ℝ) * 512 * K ^ 2 * δ ^ 2 / gammaUnif n) * ‖z₁ - z₂‖ := by
    calc ‖z₁ - z₂‖
        ≤ (1 / (gammaUnif n * δ)) * ∑ i : Fin n, |⟪z₁ - z₂, v i⟫_ℝ| := hdual
      _ ≤ (1 / (gammaUnif n * δ)) * ∑ _i : Fin n, (512 * K ^ 2 * δ ^ 3 * ‖z₁ - z₂‖) := by
          apply mul_le_mul_of_nonneg_left _ (by have := gammaUnif_pos n; positivity)
          exact Finset.sum_le_sum fun i _ => hinner_bound i
      _ = ((n : ℝ) * 512 * K ^ 2 * δ ^ 2 / gammaUnif n) * ‖z₁ - z₂‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hne : δ ≠ 0 := hδ.ne'
          field_simp
  have hlt1 : (n : ℝ) * 512 * K ^ 2 * δ ^ 2 / gammaUnif n < 1 :=
    (div_lt_one (gammaUnif_pos n)).mpr hKδ
  have hz_eq : z₁ = z₂ := by
    have h0 : ‖z₁ - z₂‖ = 0 := by nlinarith [norm_nonneg (z₁ - z₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  rw [hx₁_repr, hx₂_repr, show P0 (x₁ - p 0) = z₁ from rfl, show P0 (x₂ - p 0) = z₂ from rfl, hz_eq]

private lemma generic_net_choose_uk {n m N k : ℕ} (hn : 0 < n) (hk : k + 1 ≤ N)
    {M : Set (E m)} {r₀ K δ : ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hr₀ : 16 * δ < r₀) (hKδ1 : K * (16 * δ) ≤ 1 / 4)
    (G : ∀ x ∈ M, LocalGraph n M x r₀ K)
    (p₀ : Fin N → E m) (hp₀M : ∀ i, p₀ i ∈ M) (hp₀sep : ∀ i j, i ≠ j → δ ≤ ‖p₀ i - p₀ j‖)
    (p_prev : Fin k → E m) :
    let kN : Fin N := ⟨k, hk⟩
    let Gk := G (p₀ kN) (hp₀M kN)
    let Pk := Gk.L.toContinuousLinearMap.adjoint
    let Nbr : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => ‖p₀ ⟨j.val, by omega⟩ - p₀ kN‖ < 7 * δ)
    ∃ uk : E n,
      ‖uk‖ < δ / 8 ∧
      (∀ S ∈ Nbr.powerset.filter (fun S => S.Nonempty ∧ S.card ≤ n),
        ∀ j₀ ∈ S,
          let sub : Submodule ℝ (E n) :=
            Submodule.span ℝ {w | ∃ j ∈ S, w = Pk (p_prev j - p₀ kN) - Pk (p_prev j₀ - p₀ kN)}
          gammaSeq n * δ ≤ ‖(uk - Pk (p_prev j₀ - p₀ kN)) - sub.starProjection (uk - Pk (p_prev j₀ - p₀ kN))‖) ∧
      (∀ S ∈ Nbr.powerset.filter (fun S => S.card = n + 1),
        ∀ (h : ∃ x ∈ M, ‖x - p₀ kN‖ < 4 * δ ∧
          ∃ j₀ ∈ S, (∀ j ∈ S, ‖x - p_prev j‖ = ‖x - p_prev j₀‖) ∧ ‖x - p_prev j₀‖ ≤ 3 * δ),
          let xS := Classical.choose h
          let j₀ := Classical.choose (Classical.choose_spec h).2.2
          let RS := ‖xS - p_prev j₀‖
          let zS := Pk (xS - p₀ kN)
          2 * tauCocirc n * δ ^ 2 ≤ |‖uk - zS‖ ^ 2 - RS ^ 2|) := by
  classical
  have : Nontrivial (E n) := nontrivial_E_of_pos hn
  intro kN Gk Pk Nbr
  have hNbr_card : Nbr.card ≤ packD n := by
    let NbrN : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => ‖p₀ j - p₀ kN‖ < 7 * δ)
    have hle1 : Nbr.card ≤ NbrN.card := by
      apply Finset.card_le_card_of_injOn (fun j : Fin k => (⟨j.val, by omega⟩ : Fin N))
      · intro j hj
        rw [Finset.mem_coe] at hj ⊢
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      · intro a _ b _ hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
    have hpack := local_packing_bound hn hδ hK hr₀ hKδ1 G p₀ hp₀M hp₀sep (p₀ kN) (hp₀M kN)
    have hle2 : (Nbr.card : ℝ) ≤ (packD n : ℝ) := by
      calc (Nbr.card : ℝ) ≤ (NbrN.card : ℝ) := Nat.cast_le.mpr hle1
        _ ≤ (24 : ℝ) ^ n := hpack
        _ = (packD n : ℝ) := by unfold packD; norm_cast
    exact Nat.cast_le.mp hle2
  let R : ℝ := δ / 8
  have hRpos : 0 < R := by positivity
  let μ : MeasureTheory.Measure (E n) := MeasureTheory.volume
  let S_slabs : Finset (Finset (Fin k)) := Nbr.powerset.filter (fun S => S.Nonempty ∧ S.card ≤ n)
  have hslab_vec : ∀ S ∈ S_slabs, ∃ (v : E n) (c : ℝ), ‖v‖ = 1 ∧
      ∀ (j₀ : Fin k), j₀ ∈ S → ∀ u : E n,
        let sub : Submodule ℝ (E n) :=
          Submodule.span ℝ {w | ∃ j ∈ S, w = Pk (p_prev j - p₀ kN) - Pk (p_prev j₀ - p₀ kN)}
        ‖(u - Pk (p_prev j₀ - p₀ kN)) - sub.starProjection (u - Pk (p_prev j₀ - p₀ kN))‖ < gammaSeq n * δ →
        |⟪u, v⟫_ℝ - c| < gammaSeq n * δ := by
    intro S hS
    have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2.1
    have hScard : S.card ≤ n := (Finset.mem_filter.mp hS).2.2
    rcases hSne with ⟨a₀, ha₀⟩
    let sub₀ : Submodule ℝ (E n) :=
      Submodule.span ℝ {w | ∃ j ∈ S.erase a₀, w = Pk (p_prev j - p₀ kN) - Pk (p_prev a₀ - p₀ kN)}
    have hdim_lt : Module.finrank ℝ sub₀ < n := by
      let imgs : Finset (E n) := (S.erase a₀).image (fun j => Pk (p_prev j - p₀ kN) - Pk (p_prev a₀ - p₀ kN))
      have hset_eq : {w | ∃ j ∈ S.erase a₀, w = Pk (p_prev j - p₀ kN) - Pk (p_prev a₀ - p₀ kN)} = (imgs : Set (E n)) := by
        ext w
        simp only [imgs, Finset.mem_coe, Finset.mem_image, Set.mem_setOf_eq, eq_comm]
      have h1 : Module.finrank ℝ sub₀ ≤ imgs.card := by
        have hsub : sub₀ = Submodule.span ℝ (imgs : Set (E n)) := congrArg (Submodule.span ℝ) hset_eq
        rw [hsub]
        simpa using finrank_span_le_card (imgs : Set (E n))
      have h2 : imgs.card ≤ (S.erase a₀).card := Finset.card_image_le
      have h3 : (S.erase a₀).card = S.card - 1 := Finset.card_erase_of_mem ha₀
      have h4 : 1 ≤ S.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
      omega
    have horth_pos : 0 < Module.finrank ℝ sub₀ᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal sub₀
      rw [finrank_euclideanSpace_fin] at hsum
      omega
    have horth_nontriv : Nontrivial sub₀ᗮ := Module.nontrivial_of_finrank_pos horth_pos
    obtain ⟨v₀, hv₀ne⟩ := exists_ne (0 : sub₀ᗮ)
    have hv₀_val_ne : (v₀.1 : E n) ≠ 0 := fun h => hv₀ne (Subtype.ext h)
    let v : E n := ‖v₀.1‖⁻¹ • v₀.1
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_val_ne)]
    have hv_orth : ∀ j ∈ S, ⟪Pk (p_prev j - p₀ kN) - Pk (p_prev a₀ - p₀ kN), v⟫_ℝ = 0 := by
      intro j hj
      by_cases hja : j = a₀
      · subst hja; simp
      · have hmem : Pk (p_prev j - p₀ kN) - Pk (p_prev a₀ - p₀ kN) ∈ sub₀ :=
          Submodule.subset_span ⟨j, Finset.mem_erase.mpr ⟨hja, hj⟩, rfl⟩
        have h0 := (Submodule.mem_orthogonal sub₀ v₀.1).mp v₀.2 _ hmem
        rw [real_inner_smul_right, h0, mul_zero]
    refine ⟨v, ⟪Pk (p_prev a₀ - p₀ kN), v⟫_ℝ, hv_norm, ?_⟩
    intro j₀ hj₀ u sub hlt
    have hv_sub : ∀ w ∈ sub, ⟪w, v⟫_ℝ = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, hj, rfl⟩
        have heq : Pk (p_prev j - p₀ kN) - Pk (p_prev j₀ - p₀ kN) =
            (Pk (p_prev j - p₀ kN) - Pk (p_prev a₀ - p₀ kN)) -
            (Pk (p_prev j₀ - p₀ kN) - Pk (p_prev a₀ - p₀ kN)) := by abel
        rw [heq, inner_sub_left, hv_orth j hj, hv_orth j₀ hj₀, sub_self]
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro a x _ hx; rw [real_inner_smul_left, hx, mul_zero]
    have hproj_orth : ⟪sub.starProjection (u - Pk (p_prev j₀ - p₀ kN)), v⟫_ℝ = 0 :=
      hv_sub _ (Submodule.starProjection_apply_mem sub _)
    have hj₀_eq : ⟪Pk (p_prev j₀ - p₀ kN), v⟫_ℝ = ⟪Pk (p_prev a₀ - p₀ kN), v⟫_ℝ := by
      have := hv_orth j₀ hj₀
      rw [inner_sub_left] at this
      linarith
    have hinner_eq : ⟪u, v⟫_ℝ - ⟪Pk (p_prev a₀ - p₀ kN), v⟫_ℝ =
        ⟪(u - Pk (p_prev j₀ - p₀ kN)) - sub.starProjection (u - Pk (p_prev j₀ - p₀ kN)), v⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left, hproj_orth, hj₀_eq]
      ring
    rw [hinner_eq]
    calc |⟪(u - Pk (p_prev j₀ - p₀ kN)) - sub.starProjection (u - Pk (p_prev j₀ - p₀ kN)), v⟫_ℝ|
        ≤ ‖(u - Pk (p_prev j₀ - p₀ kN)) - sub.starProjection (u - Pk (p_prev j₀ - p₀ kN))‖ * ‖v‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖(u - Pk (p_prev j₀ - p₀ kN)) - sub.starProjection (u - Pk (p_prev j₀ - p₀ kN))‖ := by
          rw [hv_norm, mul_one]
      _ < gammaSeq n * δ := hlt
  let badSlab : Finset (Fin k) → Set (E n) := fun S =>
    if hS : S ∈ S_slabs then
      let v := Classical.choose (hslab_vec S hS)
      let c := Classical.choose (Classical.choose_spec (hslab_vec S hS))
      {u : E n | u ∈ Metric.ball (0 : E n) R ∧ |⟪u, v⟫_ℝ - c| < gammaSeq n * δ}
    else ∅
  have hbadSlab_vol : ∀ S ∈ S_slabs,
      μ (badSlab S) ≤ ENNReal.ofReal ((2 : ℝ) ^ n * (8 * gammaSeq n)) * μ (Metric.ball (0 : E n) R) := by
    intro S hS
    simp only [badSlab, dif_pos hS]
    have hv : ‖Classical.choose (hslab_vec S hS)‖ = 1 :=
      (Classical.choose_spec (Classical.choose_spec (hslab_vec S hS))).1
    have hvol := volume_slab_le hn (Classical.choose (hslab_vec S hS)) hv
      (Classical.choose (Classical.choose_spec (hslab_vec S hS))) (gammaSeq n * δ) R
      (mul_pos (gammaSeq_pos n) hδ) hRpos
    have hratio : gammaSeq n * δ / R = 8 * gammaSeq n := by
      simp only [R]; field_simp
    rwa [hratio] at hvol
  let S_shells : Finset (Finset (Fin k)) := Nbr.powerset.filter (fun S => S.card = n + 1)
  let HasEqui : Finset (Fin k) → Prop := fun S =>
    ∃ x ∈ M, ‖x - p₀ kN‖ < 4 * δ ∧
      ∃ j₀ ∈ S, (∀ j ∈ S, ‖x - p_prev j‖ = ‖x - p_prev j₀‖) ∧ ‖x - p_prev j₀‖ ≤ 3 * δ
  let badShell : Finset (Fin k) → Set (E n) := fun S =>
    if h : HasEqui S then
      let xS := Classical.choose h
      let j₀ := Classical.choose (Classical.choose_spec h).2.2
      let RS := ‖xS - p_prev j₀‖
      let zS := Pk (xS - p₀ kN)
      let r₁ := Real.sqrt (max 0 (RS ^ 2 - 2 * tauCocirc n * δ ^ 2))
      let r₂ := Real.sqrt (RS ^ 2 + 2 * tauCocirc n * δ ^ 2)
      Metric.closedBall zS r₂ \ Metric.ball zS r₁
    else ∅
  have hbadShell_vol : ∀ S ∈ S_shells,
      μ (badShell S) ≤
        ENNReal.ofReal ((n : ℝ) * (32 : ℝ) ^ n * Real.sqrt (tauCocirc n)) * μ (Metric.ball (0 : E n) R) := by
    intro S _
    by_cases h : HasEqui S
    · simp only [badShell, dif_pos h]
      let xS := Classical.choose h
      let hspec := Classical.choose_spec h
      let j₀ := Classical.choose hspec.2.2
      let hj₀ := Classical.choose_spec hspec.2.2
      let RS := ‖xS - p_prev j₀‖
      let zS := Pk (xS - p₀ kN)
      let r₁ := Real.sqrt (max 0 (RS ^ 2 - 2 * tauCocirc n * δ ^ 2))
      let r₂ := Real.sqrt (RS ^ 2 + 2 * tauCocirc n * δ ^ 2)
      have hRS_le : RS ≤ 3 * δ := hj₀.2.2
      have hτpos : 0 < tauCocirc n := tauCocirc_pos n hn
      have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
      have hr₁₂ : r₁ ≤ r₂ := Real.sqrt_le_sqrt (by
        apply max_le
        · positivity
        · nlinarith [sq_nonneg δ])
      have hr₂_le : r₂ ≤ 4 * δ := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        have hτ1 : tauCocirc n ≤ 1 := tauCocirc_le_one n hn
        have hRS2 : RS ^ 2 ≤ (3 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hRS_le 2
        nlinarith [sq_nonneg δ]
      have hsq_diff : r₂ ^ 2 - r₁ ^ 2 ≤ 4 * tauCocirc n * δ ^ 2 := by
        have h1 : r₂ ^ 2 = RS ^ 2 + 2 * tauCocirc n * δ ^ 2 := Real.sq_sqrt (by positivity)
        have h2 : RS ^ 2 - 2 * tauCocirc n * δ ^ 2 ≤ r₁ ^ 2 := by
          rw [Real.sq_sqrt (le_max_left _ _)]; exact le_max_right _ _
        linarith
      have hdiff_le : r₂ - r₁ ≤ 2 * Real.sqrt (tauCocirc n) * δ := by
        have hsq : (r₂ - r₁) ^ 2 ≤ (2 * Real.sqrt (tauCocirc n) * δ) ^ 2 := by
          have h1 : (r₂ - r₁) ^ 2 ≤ r₂ ^ 2 - r₁ ^ 2 := by nlinarith
          have h2 : (2 * Real.sqrt (tauCocirc n) * δ) ^ 2 = 4 * tauCocirc n * δ ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hτpos.le]; ring
          linarith
        exact le_of_sq_le_sq hsq (by positivity)
      have hpow_diff : r₂ ^ n - r₁ ^ n ≤ (r₂ - r₁) * ((n : ℝ) * (4 * δ) ^ (n - 1)) := by
        have hgeom : r₂ ^ n - r₁ ^ n = (r₂ - r₁) * ∑ j ∈ Finset.range n, r₂ ^ j * r₁ ^ (n - 1 - j) := by
          rw [mul_comm, geom_sum₂_mul]
        rw [hgeom]
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hr₁₂)
        calc ∑ j ∈ Finset.range n, r₂ ^ j * r₁ ^ (n - 1 - j)
            ≤ ∑ _j ∈ Finset.range n, (4 * δ) ^ (n - 1) := by
              apply Finset.sum_le_sum
              intro j hj
              have hjlt : j < n := Finset.mem_range.mp hj
              calc r₂ ^ j * r₁ ^ (n - 1 - j)
                  ≤ (4 * δ) ^ j * (4 * δ) ^ (n - 1 - j) :=
                    mul_le_mul (pow_le_pow_left₀ (le_trans hr₁_nn hr₁₂) hr₂_le j)
                      (pow_le_pow_left₀ hr₁_nn (le_trans hr₁₂ hr₂_le) _) (by positivity) (by positivity)
                _ = (4 * δ) ^ (j + (n - 1 - j)) := (pow_add _ _ _).symm
                _ = (4 * δ) ^ (n - 1) := by congr 1; omega
          _ = (n : ℝ) * (4 * δ) ^ (n - 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hratio : (r₂ ^ n - r₁ ^ n) / R ^ n ≤ (n : ℝ) * (32 : ℝ) ^ n * Real.sqrt (tauCocirc n) := by
        rw [div_le_iff₀ (pow_pos hRpos n)]
        have h4n : (4 * δ) ^ (n - 1) * δ = (4 : ℝ) ^ (n - 1) * δ ^ n := by
          rw [mul_pow, mul_assoc, ← pow_succ, show n - 1 + 1 = n by omega]
        have hRpow : R ^ n = δ ^ n / (8 : ℝ) ^ n := by simp only [R, div_pow]
        have h24 : 2 * (4 : ℝ) ^ (n - 1) * (8 : ℝ) ^ n ≤ (32 : ℝ) ^ n := by
          have h4le : 2 * (4 : ℝ) ^ (n - 1) ≤ (4 : ℝ) ^ n := by
            conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (n - 1)]
          calc 2 * (4 : ℝ) ^ (n - 1) * (8 : ℝ) ^ n
              ≤ (4 : ℝ) ^ n * (8 : ℝ) ^ n := mul_le_mul_of_nonneg_right h4le (by positivity)
            _ = (32 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        calc r₂ ^ n - r₁ ^ n
            ≤ (2 * Real.sqrt (tauCocirc n) * δ) * ((n : ℝ) * (4 * δ) ^ (n - 1)) :=
              le_trans hpow_diff (mul_le_mul_of_nonneg_right hdiff_le (by positivity))
          _ = (n : ℝ) * (2 * (4 : ℝ) ^ (n - 1)) * Real.sqrt (tauCocirc n) * δ ^ n := by
              have : (2 * Real.sqrt (tauCocirc n) * δ) * ((n : ℝ) * (4 * δ) ^ (n - 1)) =
                  (n : ℝ) * 2 * Real.sqrt (tauCocirc n) * ((4 * δ) ^ (n - 1) * δ) := by ring
              rw [this, h4n]; ring
          _ = (n : ℝ) * (2 * (4 : ℝ) ^ (n - 1) * (8 : ℝ) ^ n) * Real.sqrt (tauCocirc n) * (δ ^ n / (8 : ℝ) ^ n) := by
              field_simp
          _ ≤ (n : ℝ) * (32 : ℝ) ^ n * Real.sqrt (tauCocirc n) * R ^ n := by
              rw [hRpow]; gcongr
      exact le_trans (volume_shell_le hn zS r₁ r₂ R hr₁_nn hr₁₂ hRpos) (by gcongr)
    · simp [badShell, h]
  let Bad : Set (E n) := (⋃ S ∈ S_slabs, badSlab S) ∪ (⋃ S ∈ S_shells, badShell S)
  have hS_slabs_card : (S_slabs.card : ℝ) ≤ (2 : ℝ) ^ (packD n) := by
    have h1 : S_slabs.card ≤ Nbr.powerset.card := Finset.card_filter_le _ _
    rw [Finset.card_powerset] at h1
    exact le_trans (Nat.cast_le.mpr h1) (by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hNbr_card)
  have hS_shells_card : (S_shells.card : ℝ) ≤ (2 : ℝ) ^ (packD n) := by
    have h1 : S_shells.card ≤ Nbr.powerset.card := Finset.card_filter_le _ _
    rw [Finset.card_powerset] at h1
    exact le_trans (Nat.cast_le.mpr h1) (by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hNbr_card)
  have hslab_sum : μ (⋃ S ∈ S_slabs, badSlab S) ≤
      ENNReal.ofReal (1 / 4 : ℝ) * μ (Metric.ball (0 : E n) R) := by
    have h1 : μ (⋃ S ∈ S_slabs, badSlab S) ≤ ∑ S ∈ S_slabs, μ (badSlab S) :=
      MeasureTheory.measure_biUnion_finset_le S_slabs badSlab
    have h2 : ∑ S ∈ S_slabs, μ (badSlab S) ≤
        (S_slabs.card : ENNReal) * (ENNReal.ofReal ((2 : ℝ) ^ n * (8 * gammaSeq n)) * μ (Metric.ball (0 : E n) R)) := by
      calc ∑ S ∈ S_slabs, μ (badSlab S)
          ≤ ∑ _S ∈ S_slabs, ENNReal.ofReal ((2 : ℝ) ^ n * (8 * gammaSeq n)) * μ (Metric.ball (0 : E n) R) :=
            Finset.sum_le_sum hbadSlab_vol
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (S_slabs.card : ℝ) * ((2 : ℝ) ^ n * (8 * gammaSeq n)) ≤ 1 / 4 := by
      unfold gammaSeq
      calc (S_slabs.card : ℝ) * ((2 : ℝ) ^ n * (8 * (1 / (32 * (2 : ℝ) ^ (packD n + n)))))
          ≤ (2 : ℝ) ^ (packD n) * ((2 : ℝ) ^ n * (8 * (1 / (32 * (2 : ℝ) ^ (packD n + n))))) := by gcongr
        _ = 1 / 4 := by rw [pow_add]; field_simp; ring
    calc μ (⋃ S ∈ S_slabs, badSlab S)
        ≤ (S_slabs.card : ENNReal) * ENNReal.ofReal ((2 : ℝ) ^ n * (8 * gammaSeq n)) *
            μ (Metric.ball (0 : E n) R) := by rw [mul_assoc]; exact le_trans h1 h2
      _ = ENNReal.ofReal ((S_slabs.card : ℝ) * ((2 : ℝ) ^ n * (8 * gammaSeq n))) *
            μ (Metric.ball (0 : E n) R) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 4 : ℝ) * μ (Metric.ball (0 : E n) R) := by gcongr
  have hshell_sum : μ (⋃ S ∈ S_shells, badShell S) ≤
      ENNReal.ofReal (1 / 4 : ℝ) * μ (Metric.ball (0 : E n) R) := by
    have h1 : μ (⋃ S ∈ S_shells, badShell S) ≤ ∑ S ∈ S_shells, μ (badShell S) :=
      MeasureTheory.measure_biUnion_finset_le S_shells badShell
    have h2 : ∑ S ∈ S_shells, μ (badShell S) ≤
        (S_shells.card : ENNReal) *
          (ENNReal.ofReal ((n : ℝ) * (32 : ℝ) ^ n * Real.sqrt (tauCocirc n)) * μ (Metric.ball (0 : E n) R)) := by
      calc ∑ S ∈ S_shells, μ (badShell S)
          ≤ ∑ _S ∈ S_shells, ENNReal.ofReal ((n : ℝ) * (32 : ℝ) ^ n * Real.sqrt (tauCocirc n)) *
              μ (Metric.ball (0 : E n) R) := Finset.sum_le_sum hbadShell_vol
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (S_shells.card : ℝ) * ((n : ℝ) * (32 : ℝ) ^ n * Real.sqrt (tauCocirc n)) ≤ 1 / 4 := by
      have hsqrt : Real.sqrt (tauCocirc n) = 1 / (4 * (2 : ℝ) ^ (packD n) * (n : ℝ) * (32 : ℝ) ^ n) := by
        unfold tauCocirc
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        exact Real.sqrt_sq (by positivity)
      rw [hsqrt]
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc (S_shells.card : ℝ) * ((n : ℝ) * (32 : ℝ) ^ n * (1 / (4 * (2 : ℝ) ^ (packD n) * (n : ℝ) * (32 : ℝ) ^ n)))
          ≤ (2 : ℝ) ^ (packD n) * ((n : ℝ) * (32 : ℝ) ^ n * (1 / (4 * (2 : ℝ) ^ (packD n) * (n : ℝ) * (32 : ℝ) ^ n))) := by
            gcongr
        _ = 1 / 4 := by field_simp
    calc μ (⋃ S ∈ S_shells, badShell S)
        ≤ (S_shells.card : ENNReal) * ENNReal.ofReal ((n : ℝ) * (32 : ℝ) ^ n * Real.sqrt (tauCocirc n)) *
            μ (Metric.ball (0 : E n) R) := by rw [mul_assoc]; exact le_trans h1 h2
      _ = ENNReal.ofReal ((S_shells.card : ℝ) * ((n : ℝ) * (32 : ℝ) ^ n * Real.sqrt (tauCocirc n))) *
            μ (Metric.ball (0 : E n) R) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 4 : ℝ) * μ (Metric.ball (0 : E n) R) := by gcongr
  have hBad_lt : μ Bad < μ (Metric.ball (0 : E n) R) := by
    have h1 : μ Bad ≤ ENNReal.ofReal (1 / 2 : ℝ) * μ (Metric.ball (0 : E n) R) := by
      calc μ Bad
          ≤ μ (⋃ S ∈ S_slabs, badSlab S) + μ (⋃ S ∈ S_shells, badShell S) :=
            MeasureTheory.measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / 4 : ℝ) * μ (Metric.ball (0 : E n) R) +
            ENNReal.ofReal (1 / 4 : ℝ) * μ (Metric.ball (0 : E n) R) :=
            add_le_add hslab_sum hshell_sum
        _ = ENNReal.ofReal (1 / 2 : ℝ) * μ (Metric.ball (0 : E n) R) := by
            rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    have hvol_pos : (0 : ENNReal) < μ (Metric.ball (0 : E n) R) :=
      Metric.measure_ball_pos μ 0 hRpos
    have hvol_ne_top : μ (Metric.ball (0 : E n) R) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
    have hlt : ENNReal.ofReal (1 / 2 : ℝ) * μ (Metric.ball (0 : E n) R) <
        1 * μ (Metric.ball (0 : E n) R) := by
      refine (ENNReal.mul_lt_mul_iff_left hvol_pos.ne' hvol_ne_top).mpr ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
    rw [one_mul] at hlt
    exact lt_of_le_of_lt h1 hlt
  have hex_uk : ∃ u ∈ Metric.ball (0 : E n) R, u ∉ Bad := by
    by_contra hnone
    push Not at hnone
    have hle : μ (Metric.ball (0 : E n) R) ≤ μ Bad := MeasureTheory.measure_mono hnone
    exact not_lt_of_ge hle hBad_lt
  obtain ⟨uk, huk_ball, huk_good⟩ := hex_uk
  refine ⟨uk, by simpa [Metric.mem_ball, dist_zero_right, R] using huk_ball, ?_, ?_⟩
  · intro S hS j₀ hj₀ sub
    have hS' : S ∈ S_slabs := hS
    have huk_notslab : uk ∉ badSlab S := fun h => huk_good (Or.inl (Set.mem_biUnion hS' h))
    simp only [badSlab, dif_pos hS', Set.mem_setOf_eq, not_and, not_lt] at huk_notslab
    have hspec := (Classical.choose_spec (Classical.choose_spec (hslab_vec S hS'))).2 j₀ hj₀ uk
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge (huk_notslab huk_ball) (hspec hlt)
  · intro S hS hHas
    have hS' : S ∈ S_shells := hS
    have hHas' : HasEqui S := hHas
    have huk_notshell : uk ∉ badShell S := fun h => huk_good (Or.inr (Set.mem_biUnion hS' h))
    simp only [badShell, dif_pos hHas'] at huk_notshell
    dsimp only
    by_contra hlt
    push Not at hlt
    rw [abs_lt] at hlt
    apply huk_notshell
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      exact Real.le_sqrt_of_sq_le (by linarith)
    · rw [Metric.mem_ball, dist_eq_norm, not_lt]
      apply Real.sqrt_le_iff.mpr
      refine ⟨norm_nonneg _, max_le (sq_nonneg _) (by linarith)⟩

private lemma generic_net_equidistant_unique {n m N k : ℕ} (hn : 0 < n) (hk : k + 1 ≤ N)
    {M : Set (E m)} {r₀ K δ : ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hr₀ : 16 * δ < r₀)
    (hKδ2 : (1 + (n : ℝ) * 16 / gammaUnif n) * 128 * K * δ ≤ gammaSeq n / 2)
    (hKδ3 : (n : ℝ) * 512 * K ^ 2 * δ ^ 2 < gammaUnif n)
    (G : ∀ x ∈ M, LocalGraph n M x r₀ K)
    (p₀ : Fin N → E m) (hp₀M : ∀ i, p₀ i ∈ M)
    (p_prev : Fin k → E m) (hpM : ∀ i : Fin k, p_prev i ∈ M)
    (hp_close : ∀ i : Fin k, ‖p_prev i - p₀ ⟨i.val, by omega⟩‖ < δ / 6)
    (hp_ns : ∀ (i : Fin k) (S : Finset (Fin k)),
      (∀ j ∈ S, j < i ∧ ‖p₀ ⟨j.val, by omega⟩ - p₀ ⟨i.val, by omega⟩‖ < 7 * δ) →
      S.Nonempty → S.card ≤ n →
      let Gi := G (p₀ ⟨i.val, by omega⟩) (hp₀M _)
      let Pi := Gi.L.toContinuousLinearMap.adjoint
      ∀ (j₀ : Fin k), j₀ ∈ S →
        let sub : Submodule ℝ (E n) :=
          Submodule.span ℝ {u | ∃ j ∈ S, u = Pi (p_prev j - p₀ ⟨i.val, by omega⟩) - Pi (p_prev j₀ - p₀ ⟨i.val, by omega⟩)}
        gammaSeq n * δ ≤ ‖(Pi (p_prev i - p₀ ⟨i.val, by omega⟩) - Pi (p_prev j₀ - p₀ ⟨i.val, by omega⟩)) -
          sub.starProjection (Pi (p_prev i - p₀ ⟨i.val, by omega⟩) - Pi (p_prev j₀ - p₀ ⟨i.val, by omega⟩))‖)
    (S' : Finset (Fin k)) (hS'card : S'.card = n + 1)
    (x xS : E m) (hxM : x ∈ M) (hxSM : xS ∈ M)
    (j₀' jS : Fin k) (hj₀' : j₀' ∈ S') (hjS : jS ∈ S')
    (hequi' : ∀ j ∈ S', ‖x - p_prev j‖ = ‖x - p_prev j₀'‖) (hRS' : ‖x - p_prev j₀'‖ ≤ 3 * δ)
    (hequiS : ∀ j ∈ S', ‖xS - p_prev j‖ = ‖xS - p_prev jS‖) (hRSS : ‖xS - p_prev jS‖ ≤ 3 * δ) :
    x = xS := by
  classical
  let eS : Fin (n + 1) ≃o S' := S'.orderIsoOfFin hS'card
  let idx : Fin (n + 1) → Fin k := fun a => (eS a).1
  have hidx_mono : StrictMono idx := fun a b hab => eS.strictMono hab
  have hpS_diam : ∀ a b : Fin (n + 1), ‖p_prev (idx a) - p_prev (idx b)‖ < 8 * δ := by
    intro a b
    have ha := hequi' (idx a) (eS a).2
    have hb := hequi' (idx b) (eS b).2
    calc ‖p_prev (idx a) - p_prev (idx b)‖
        = ‖(x - p_prev (idx b)) - (x - p_prev (idx a))‖ := by abel_nf
      _ ≤ ‖x - p_prev (idx b)‖ + ‖x - p_prev (idx a)‖ := norm_sub_le _ _
      _ = ‖x - p_prev j₀'‖ + ‖x - p_prev j₀'‖ := by rw [ha, hb]
      _ ≤ 6 * δ := by linarith
      _ < 8 * δ := by linarith
  have hseq_S : ∀ s : Fin n,
      let Gs := G (p₀ ⟨(idx s.succ).val, by omega⟩) (hp₀M _)
      let Ps := Gs.L.toContinuousLinearMap.adjoint
      let qs : Fin (n + 1) → E n := fun a => Ps (p_prev (idx a) - p₀ ⟨(idx s.succ).val, by omega⟩)
      let Ss : Submodule ℝ (E n) :=
        Submodule.span ℝ (Set.range fun j : Fin s.val => qs ⟨j.val + 1, by omega⟩ - qs 0)
      gammaSeq n * δ ≤ ‖(qs s.succ - qs 0) - Ss.starProjection (qs s.succ - qs 0)‖ := by
    intro s
    let T : Finset (Fin k) := Finset.univ.image (fun j : Fin (s.val + 1) => idx ⟨j.val, by omega⟩)
    have hT_lt : ∀ j ∈ T, j < idx s.succ ∧
        ‖p₀ ⟨j.val, by omega⟩ - p₀ ⟨(idx s.succ).val, by omega⟩‖ < 7 * δ := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨a, _, rfl⟩
      refine ⟨hidx_mono (by simp [Fin.lt_def]; omega), ?_⟩
      have ha_close := hp_close (idx ⟨a.val, by omega⟩)
      have hs_close := hp_close (idx s.succ)
      have hdiam6 : ‖p_prev (idx ⟨a.val, by omega⟩) - p_prev (idx s.succ)‖ ≤ 6 * δ := by
        have ha1 := hequi' (idx ⟨a.val, by omega⟩) (eS _).2
        have hs1 := hequi' (idx s.succ) (eS _).2
        calc ‖p_prev (idx ⟨a.val, by omega⟩) - p_prev (idx s.succ)‖
            = ‖(x - p_prev (idx s.succ)) - (x - p_prev (idx ⟨a.val, by omega⟩))‖ := by abel_nf
          _ ≤ ‖x - p_prev (idx s.succ)‖ + ‖x - p_prev (idx ⟨a.val, by omega⟩)‖ := norm_sub_le _ _
          _ ≤ 6 * δ := by linarith
      have htri : ‖p₀ ⟨(idx ⟨a.val, by omega⟩).val, by omega⟩ - p₀ ⟨(idx s.succ).val, by omega⟩‖ ≤
          ‖p_prev (idx ⟨a.val, by omega⟩) - p₀ ⟨(idx ⟨a.val, by omega⟩).val, by omega⟩‖ +
          ‖p_prev (idx ⟨a.val, by omega⟩) - p_prev (idx s.succ)‖ +
          ‖p_prev (idx s.succ) - p₀ ⟨(idx s.succ).val, by omega⟩‖ := by
        have h1 := norm_add_le (-(p_prev (idx ⟨a.val, by omega⟩) - p₀ ⟨(idx ⟨a.val, by omega⟩).val, by omega⟩))
          (p_prev (idx ⟨a.val, by omega⟩) - p_prev (idx s.succ))
        have h2 := norm_add_le (-(p_prev (idx ⟨a.val, by omega⟩) - p₀ ⟨(idx ⟨a.val, by omega⟩).val, by omega⟩) +
          (p_prev (idx ⟨a.val, by omega⟩) - p_prev (idx s.succ)))
          (p_prev (idx s.succ) - p₀ ⟨(idx s.succ).val, by omega⟩)
        have heq : p₀ ⟨(idx ⟨a.val, by omega⟩).val, by omega⟩ - p₀ ⟨(idx s.succ).val, by omega⟩ =
            -(p_prev (idx ⟨a.val, by omega⟩) - p₀ ⟨(idx ⟨a.val, by omega⟩).val, by omega⟩) +
            (p_prev (idx ⟨a.val, by omega⟩) - p_prev (idx s.succ)) +
            (p_prev (idx s.succ) - p₀ ⟨(idx s.succ).val, by omega⟩) := by abel
        rw [norm_neg] at h1
        rw [heq]
        linarith
      linarith
    have h0T : idx 0 ∈ T := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have hTcard : T.card ≤ n := by
      calc T.card ≤ (Finset.univ : Finset (Fin (s.val + 1))).card := Finset.card_image_le
        _ = s.val + 1 := by simp
        _ ≤ n := s.isLt
    have hnsT := hp_ns (idx s.succ) T hT_lt ⟨idx 0, h0T⟩ hTcard (idx 0) h0T
    have hspan_eq : Submodule.span ℝ {u | ∃ j ∈ T,
        u = (G (p₀ ⟨(idx s.succ).val, by omega⟩) (hp₀M _)).L.toContinuousLinearMap.adjoint
          (p_prev j - p₀ ⟨(idx s.succ).val, by omega⟩) -
          (G (p₀ ⟨(idx s.succ).val, by omega⟩) (hp₀M _)).L.toContinuousLinearMap.adjoint
          (p_prev (idx 0) - p₀ ⟨(idx s.succ).val, by omega⟩)} =
      Submodule.span ℝ (Set.range fun j : Fin s.val =>
        (G (p₀ ⟨(idx s.succ).val, by omega⟩) (hp₀M _)).L.toContinuousLinearMap.adjoint
          (p_prev (idx ⟨j.val + 1, by omega⟩) - p₀ ⟨(idx s.succ).val, by omega⟩) -
        (G (p₀ ⟨(idx s.succ).val, by omega⟩) (hp₀M _)).L.toContinuousLinearMap.adjoint
          (p_prev (idx 0) - p₀ ⟨(idx s.succ).val, by omega⟩)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro u ⟨j, hjT, rfl⟩
        rcases Finset.mem_image.mp hjT with ⟨a, _, rfl⟩
        cases a using Fin.cases with
        | zero => simp
        | succ j' => exact Submodule.subset_span ⟨j', rfl⟩
      · rw [Submodule.span_le]
        rintro u ⟨j', rfl⟩
        exact Submodule.subset_span ⟨idx ⟨j'.val + 1, by omega⟩,
          Finset.mem_image.mpr ⟨j'.succ, Finset.mem_univ _, rfl⟩, rfl⟩
    have hproj_congr : ∀ (S₁ S₂ : Submodule ℝ (E n)), S₁ = S₂ →
        ∀ w : E n, S₁.starProjection w = S₂.starProjection w := by
      rintro S₁ S₂ rfl w; rfl
    dsimp only at hnsT ⊢
    rw [hproj_congr _ _ hspan_eq] at hnsT
    exact hnsT
  have hns_0 := uniform_nonsliver_of_sequential hn le_rfl hδ hK hr₀ hKδ2 G
    (fun a => p_prev (idx a)) (fun a => p₀ ⟨(idx a).val, by omega⟩)
    (fun a => hpM (idx a)) (fun a => hp₀M _) hseq_S
    (p_prev (idx 0)) (hpM (idx 0)) (fun a => hpS_diam a 0) 0
  exact equidistant_unique_of_nonsliver hn hδ hK hr₀ hKδ3 G
    (fun a => p_prev (idx a)) (fun a => hpM (idx a)) hpS_diam
    (fun b => by simpa [Fin.succAbove_zero] using hns_0 b)
    x xS hxM hxSM
    (by have := hequi' (idx 0) (eS 0).2; linarith)
    (by have := hequiS (idx 0) (eS 0).2; linarith)
    (fun i => by rw [hequi' (idx i.succ) (eS _).2, hequi' (idx 0) (eS _).2])
    (fun i => by rw [hequiS (idx i.succ) (eS _).2, hequiS (idx 0) (eS _).2])

/-- Existence of a sequentially perturbed δ-net satisfying non-sliver and non-cocircularity. -/
theorem exists_generic_net {n m : ℕ} (hn : 0 < n) {M : Set (E m)} (hcomp : IsCompact M)
    (hMne : M.Nonempty) {r₀ K δ : ℝ}
    (hδ : 0 < δ) (hK : 1 ≤ K) (hr₀ : 16 * δ < r₀)
    (hKδ1 : K * (16 * δ) ≤ 1 / 4)
    (hKδ2 : (1 + (n : ℝ) * 16 / gammaUnif n) * 128 * K * δ ≤ gammaSeq n / 2)
    (hKδ3 : (n : ℝ) * 512 * K ^ 2 * δ ^ 2 < gammaUnif n)
    (hKδ4 : 625 * K ^ 2 * δ ^ 2 < tauCocirc n)
    (G : ∀ x ∈ M, LocalGraph n M x r₀ K) :
    ∃ (N : ℕ) (p₀ p : Fin N → E m),
      0 < N ∧
      (∀ i, p₀ i ∈ M) ∧
      (∀ i, p i ∈ M) ∧
      (∀ i, ‖p i - p₀ i‖ < δ / 6) ∧
      (∀ i j, i ≠ j → δ ≤ ‖p₀ i - p₀ j‖) ∧
      (∀ x ∈ M, ∃ i, ‖x - p i‖ < (7 / 6 : ℝ) * δ) ∧
      (∀ i j, i ≠ j → (2 / 3 : ℝ) * δ ≤ ‖p i - p j‖) ∧
      (∀ (k : Fin N) (hkM : p₀ k ∈ M) (S : Finset (Fin N)),
        (∀ j ∈ S, j < k ∧ ‖p₀ j - p₀ k‖ < 7 * δ) →
        S.Nonempty → S.card ≤ n →
        let Gk := G (p₀ k) hkM
        let Pk := Gk.L.toContinuousLinearMap.adjoint
        ∀ (j₀ : Fin N), j₀ ∈ S →
          let sub : Submodule ℝ (E n) :=
            Submodule.span ℝ {u | ∃ j ∈ S, u = Pk (p j - p₀ k) - Pk (p j₀ - p₀ k)}
          gammaSeq n * δ ≤ ‖(Pk (p k - p₀ k) - Pk (p j₀ - p₀ k)) -
            sub.starProjection (Pk (p k - p₀ k) - Pk (p j₀ - p₀ k))‖) ∧
      (∀ (k : Fin N) (S : Finset (Fin N)),
        (∀ j ∈ S, j < k ∧ ‖p₀ j - p₀ k‖ < 7 * δ) →
        S.card = n + 1 →
        ∀ (x : E m), x ∈ M → ‖x - p₀ k‖ < 4 * δ →
        ∀ (j₀ : Fin N), j₀ ∈ S →
        (∀ j ∈ S, ‖x - p j‖ = ‖x - p j₀‖) →
        ‖x - p j₀‖ ≤ 3 * δ →
        tauCocirc n * δ ^ 2 ≤ |‖p k - x‖ ^ 2 - ‖x - p j₀‖ ^ 2|) := by
  classical
  obtain ⟨N, p₀, hNpos, hp₀M, hp₀sep, hp₀cov⟩ := exists_maximal_net hcomp hMne δ hδ
  have hbuild : ∀ (k : ℕ) (hk : k ≤ N),
      ∃ p : Fin k → E m,
        (∀ i : Fin k, p i ∈ M) ∧
        (∀ i : Fin k, ‖p i - p₀ ⟨i.val, by omega⟩‖ < δ / 6) ∧
        (∀ (i : Fin k) (S : Finset (Fin k)),
          (∀ j ∈ S, j < i ∧ ‖p₀ ⟨j.val, by omega⟩ - p₀ ⟨i.val, by omega⟩‖ < 7 * δ) →
          S.Nonempty → S.card ≤ n →
          let Gi := G (p₀ ⟨i.val, by omega⟩) (hp₀M _)
          let Pi := Gi.L.toContinuousLinearMap.adjoint
          ∀ (j₀ : Fin k), j₀ ∈ S →
            let sub : Submodule ℝ (E n) :=
              Submodule.span ℝ {u | ∃ j ∈ S, u = Pi (p j - p₀ ⟨i.val, by omega⟩) - Pi (p j₀ - p₀ ⟨i.val, by omega⟩)}
            gammaSeq n * δ ≤ ‖(Pi (p i - p₀ ⟨i.val, by omega⟩) - Pi (p j₀ - p₀ ⟨i.val, by omega⟩)) -
              sub.starProjection (Pi (p i - p₀ ⟨i.val, by omega⟩) - Pi (p j₀ - p₀ ⟨i.val, by omega⟩))‖) ∧
        (∀ (i : Fin k) (S : Finset (Fin k)),
          (∀ j ∈ S, j < i ∧ ‖p₀ ⟨j.val, by omega⟩ - p₀ ⟨i.val, by omega⟩‖ < 7 * δ) →
          S.card = n + 1 →
          ∀ (x : E m), x ∈ M → ‖x - p₀ ⟨i.val, by omega⟩‖ < 4 * δ →
          ∀ (j₀ : Fin k), j₀ ∈ S →
          (∀ j ∈ S, ‖x - p j‖ = ‖x - p j₀‖) →
          ‖x - p j₀‖ ≤ 3 * δ →
          tauCocirc n * δ ^ 2 ≤ |‖p i - x‖ ^ 2 - ‖x - p j₀‖ ^ 2|) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨p_prev, hpM, hp_close, hp_ns, hp_nc⟩ := ih (by omega)
      let kN : Fin N := ⟨k, hk⟩
      let Gk := G (p₀ kN) (hp₀M kN)
      let Pk := Gk.L.toContinuousLinearMap.adjoint
      let Nbr : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => ‖p₀ ⟨j.val, by omega⟩ - p₀ kN‖ < 7 * δ)
      obtain ⟨uk, huk_norm, huk_slab, huk_shell⟩ :=
        generic_net_choose_uk hn hk hδ hK hr₀ hKδ1 G p₀ hp₀M hp₀sep p_prev
      have huk_r0 : uk ∈ Metric.ball (0 : E n) r₀ := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      let pk : E m := p₀ kN + Gk.L uk + Gk.φ uk
      have hpkM : pk ∈ M := Gk.mem_M uk huk_r0
      have hpk_close : ‖pk - p₀ kN‖ < δ / 6 := by
        have hdiff : pk - p₀ kN = Gk.L uk + Gk.φ uk := by simp only [pk]; abel
        have hφ := Gk.φ_bound uk huk_r0
        have hφ_le : ‖Gk.φ uk‖ ≤ (1 / 4 : ℝ) * ‖uk‖ := by
          have hKuk : K * ‖uk‖ ≤ 1 / 4 := by
            calc K * ‖uk‖ ≤ K * (16 * δ) := by gcongr; linarith
              _ ≤ 1 / 4 := hKδ1
          calc ‖Gk.φ uk‖ ≤ K * ‖uk‖ ^ 2 := hφ
            _ = (K * ‖uk‖) * ‖uk‖ := by ring
            _ ≤ (1 / 4 : ℝ) * ‖uk‖ := mul_le_mul_of_nonneg_right hKuk (norm_nonneg _)
        rw [hdiff]
        calc ‖Gk.L uk + Gk.φ uk‖ ≤ ‖Gk.L uk‖ + ‖Gk.φ uk‖ := norm_add_le _ _
          _ = ‖uk‖ + ‖Gk.φ uk‖ := by rw [Gk.L.norm_map]
          _ ≤ (5 / 4 : ℝ) * ‖uk‖ := by linarith
          _ < (5 / 4 : ℝ) * (δ / 8) := by linarith
          _ < δ / 6 := by linarith
      have hPk_pk : Pk (pk - p₀ kN) = uk := by
        have hdiff : pk - p₀ kN = Gk.L uk + Gk.φ uk := by simp only [pk]; abel
        rw [hdiff, map_add, linearIsometry_adjoint_comp_self]
        have hφ0 : Pk (Gk.φ uk) = 0 := by
          apply ext_inner_left ℝ
          intro w
          rw [ContinuousLinearMap.adjoint_inner_right]
          change ⟪Gk.L w, Gk.φ uk⟫_ℝ = ⟪w, 0⟫_ℝ
          rw [Gk.ortho, inner_zero_right]
        rw [hφ0, add_zero]
      let p_next : Fin (k + 1) → E m := Fin.snoc p_prev pk
      have hp_next_cast : ∀ j : Fin k, p_next j.castSucc = p_prev j := fun j => by simp [p_next]
      have hp_next_last : p_next (Fin.last k) = pk := by simp [p_next]
      have hp_next_lt : ∀ (j : Fin (k + 1)) (hjk : j.val < k), p_next j = p_prev ⟨j.val, hjk⟩ := by
        intro j hjk
        have h1 := hp_next_cast ⟨j.val, hjk⟩
        have h2 : (⟨j.val, hjk⟩ : Fin k).castSucc = j := Fin.ext rfl
        rwa [h2] at h1
      have hproj_congr : ∀ {S₁ S₂ : Submodule ℝ (E n)}, S₁ = S₂ →
          ∀ w : E n, S₁.starProjection w = S₂.starProjection w := by
        rintro _ _ rfl _; rfl
      refine ⟨p_next, ?_, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases with
        | last => rw [hp_next_last]; exact hpkM
        | cast j => rw [hp_next_cast]; exact hpM j
      · intro i
        cases i using Fin.lastCases with
        | last => rw [hp_next_last]; exact hpk_close
        | cast j => rw [hp_next_cast]; exact hp_close j
      · -- Sequential non-sliver for Fin (k + 1)
        intro i S hS_lt hSne hScard Gi Pi j₀ hj₀
        cases i using Fin.lastCases with
        | cast i' =>
          let S' : Finset (Fin k) := S.attach.image fun j => ⟨j.1.val, by
            have : j.1.val < i'.val := (hS_lt j.1 j.2).1; omega⟩
          have hS'lt : ∀ j ∈ S', j < i' ∧ ‖p₀ ⟨j.val, by omega⟩ - p₀ ⟨i'.val, by omega⟩‖ < 7 * δ := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨⟨a, ha⟩, _, rfl⟩
            exact hS_lt a ha
          have hj₀'lt : j₀.val < k := by have : j₀.val < i'.val := (hS_lt j₀ hj₀).1; omega
          let j₀' : Fin k := ⟨j₀.val, hj₀'lt⟩
          have hj₀'_mem : j₀' ∈ S' := Finset.mem_image.mpr ⟨⟨j₀, hj₀⟩, Finset.mem_attach _ _, rfl⟩
          have hS'card : S'.card = S.card := by
            rw [Finset.card_image_of_injective _ (fun a b hab => by
              apply Subtype.ext; apply Fin.ext; simpa using congrArg Fin.val hab), Finset.card_attach]
          have hprev := hp_ns i' S' hS'lt ⟨j₀', hj₀'_mem⟩ (hS'card ▸ hScard) j₀' hj₀'_mem
          have hset_eq : {u | ∃ j ∈ S, u = (G (p₀ ⟨i'.val, by omega⟩) (hp₀M _)).L.toContinuousLinearMap.adjoint
              (p_next j - p₀ ⟨i'.val, by omega⟩) -
              (G (p₀ ⟨i'.val, by omega⟩) (hp₀M _)).L.toContinuousLinearMap.adjoint
              (p_next j₀ - p₀ ⟨i'.val, by omega⟩)} =
            {u | ∃ j ∈ S', u = (G (p₀ ⟨i'.val, by omega⟩) (hp₀M _)).L.toContinuousLinearMap.adjoint
              (p_prev j - p₀ ⟨i'.val, by omega⟩) -
              (G (p₀ ⟨i'.val, by omega⟩) (hp₀M _)).L.toContinuousLinearMap.adjoint
              (p_prev j₀' - p₀ ⟨i'.val, by omega⟩)} := by
            ext u; constructor
            · rintro ⟨j, hj, rfl⟩
              have hjlt : j.val < k := by have : j.val < i'.val := (hS_lt j hj).1; omega
              let j' : Fin k := ⟨j.val, hjlt⟩
              refine ⟨j', Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
              have hjeq : p_next j = p_prev j' := hp_next_lt j hjlt
              have hj0eq : p_next j₀ = p_prev j₀' := hp_next_lt j₀ hj₀'lt
              rw [hjeq, hj0eq]
            · rintro ⟨j', hj', rfl⟩
              rcases Finset.mem_image.mp hj' with ⟨⟨j, hj⟩, _, rfl⟩
              refine ⟨j, hj, ?_⟩
              have hjlt : j.val < k := by have : j.val < i'.val := (hS_lt j hj).1; omega
              have hjeq : p_next j = p_prev ⟨j.val, hjlt⟩ := hp_next_lt j hjlt
              have hj0eq : p_next j₀ = p_prev j₀' := hp_next_lt j₀ hj₀'lt
              rw [hjeq, hj0eq]
          have hj0eq : p_next j₀ = p_prev j₀' := hp_next_lt j₀ hj₀'lt
          dsimp only [Pi, Gi]
          simp only [Fin.val_castSucc]
          rw [hproj_congr (congrArg (Submodule.span ℝ) hset_eq), hp_next_cast i', hj0eq]
          exact hprev
        | last =>
          let S' : Finset (Fin k) := S.attach.image fun j => ⟨j.1.val, (hS_lt j.1 j.2).1⟩
          have hS'sub : S' ⊆ Nbr := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨⟨a, ha⟩, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS_lt a ha).2⟩
          have hS'card : S'.card = S.card := by
            rw [Finset.card_image_of_injective _ (fun a b hab => by
              apply Subtype.ext; apply Fin.ext; simpa using congrArg Fin.val hab), Finset.card_attach]
          have hj₀'lt : j₀.val < k := (hS_lt j₀ hj₀).1
          let j₀' : Fin k := ⟨j₀.val, hj₀'lt⟩
          have hj₀'_mem : j₀' ∈ S' := Finset.mem_image.mpr ⟨⟨j₀, hj₀⟩, Finset.mem_attach _ _, rfl⟩
          have hS'mem : S' ∈ Nbr.powerset.filter (fun S => S.Nonempty ∧ S.card ≤ n) :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'sub, ⟨j₀', hj₀'_mem⟩, hS'card ▸ hScard⟩
          have hgood := huk_slab S' hS'mem j₀' hj₀'_mem
          have hset_eq : {u | ∃ j ∈ S, u = Pk (p_next j - p₀ kN) - Pk (p_next j₀ - p₀ kN)} =
              {u | ∃ j ∈ S', u = Pk (p_prev j - p₀ kN) - Pk (p_prev j₀' - p₀ kN)} := by
            ext u; constructor
            · rintro ⟨j, hj, rfl⟩
              let j' : Fin k := ⟨j.val, (hS_lt j hj).1⟩
              refine ⟨j', Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
              have hjeq : p_next j = p_prev j' := hp_next_lt j (hS_lt j hj).1
              have hj0eq : p_next j₀ = p_prev j₀' := hp_next_lt j₀ hj₀'lt
              rw [hjeq, hj0eq]
            · rintro ⟨j', hj', rfl⟩
              rcases Finset.mem_image.mp hj' with ⟨⟨j, hj⟩, _, rfl⟩
              refine ⟨j, hj, ?_⟩
              have hjeq : p_next j = p_prev ⟨j.val, (hS_lt j hj).1⟩ := hp_next_lt j (hS_lt j hj).1
              have hj0eq : p_next j₀ = p_prev j₀' := hp_next_lt j₀ hj₀'lt
              rw [hjeq, hj0eq]
          have hj0eq : p_next j₀ = p_prev j₀' := hp_next_lt j₀ hj₀'lt
          dsimp only [Pi, Gi]
          have hgoal_eq : (G (p₀ ⟨(Fin.last k).val, by omega⟩) (hp₀M _)) = Gk := rfl
          change gammaSeq n * δ ≤ ‖(Pk (p_next (Fin.last k) - p₀ kN) - Pk (p_next j₀ - p₀ kN)) -
            (Submodule.span ℝ {u | ∃ j ∈ S, u = Pk (p_next j - p₀ kN) - Pk (p_next j₀ - p₀ kN)}).starProjection
              (Pk (p_next (Fin.last k) - p₀ kN) - Pk (p_next j₀ - p₀ kN))‖
          rw [hproj_congr (congrArg (Submodule.span ℝ) hset_eq), hp_next_last, hPk_pk, hj0eq]
          exact hgood
      · -- Sequential non-cocircularity for Fin (k + 1)
        intro i S hS_lt hScard x hxM hxk j₀ hj₀ hequi hRS
        cases i using Fin.lastCases with
        | cast i' =>
          let S' : Finset (Fin k) := S.attach.image fun j => ⟨j.1.val, by
            have : j.1.val < i'.val := (hS_lt j.1 j.2).1; omega⟩
          have hS'lt : ∀ j ∈ S', j < i' ∧ ‖p₀ ⟨j.val, by omega⟩ - p₀ ⟨i'.val, by omega⟩‖ < 7 * δ := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨⟨a, ha⟩, _, rfl⟩
            exact hS_lt a ha
          have hS'card : S'.card = n + 1 := by
            rw [Finset.card_image_of_injective _ (fun a b hab => by
              apply Subtype.ext; apply Fin.ext; simpa using congrArg Fin.val hab), Finset.card_attach]
            exact hScard
          have hj₀'lt : j₀.val < k := by have : j₀.val < i'.val := (hS_lt j₀ hj₀).1; omega
          let j₀' : Fin k := ⟨j₀.val, hj₀'lt⟩
          have hj₀'_mem : j₀' ∈ S' := Finset.mem_image.mpr ⟨⟨j₀, hj₀⟩, Finset.mem_attach _ _, rfl⟩
          have hj0eq : p_next j₀ = p_prev j₀' := hp_next_lt j₀ hj₀'lt
          have hprev := hp_nc i' S' hS'lt hS'card x hxM hxk j₀' hj₀'_mem
            (fun j hj => by
              rcases Finset.mem_image.mp hj with ⟨⟨a, ha⟩, _, rfl⟩
              have haeq : p_next a = p_prev ⟨a.val, by have : a.val < i'.val := (hS_lt a ha).1; omega⟩ :=
                hp_next_lt a (by have : a.val < i'.val := (hS_lt a ha).1; omega)
              have h1 := hequi a ha
              rwa [haeq, hj0eq] at h1)
            (by rwa [hj0eq] at hRS)
          rw [hp_next_cast i', hj0eq]
          exact hprev
        | last =>
          let S' : Finset (Fin k) := S.attach.image fun j => ⟨j.1.val, (hS_lt j.1 j.2).1⟩
          have hS'sub : S' ⊆ Nbr := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨⟨a, ha⟩, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS_lt a ha).2⟩
          have hS'card : S'.card = n + 1 := by
            rw [Finset.card_image_of_injective _ (fun a b hab => by
              apply Subtype.ext; apply Fin.ext; simpa using congrArg Fin.val hab), Finset.card_attach]
            exact hScard
          have hj₀'lt : j₀.val < k := (hS_lt j₀ hj₀).1
          let j₀' : Fin k := ⟨j₀.val, hj₀'lt⟩
          have hj₀'_mem : j₀' ∈ S' := Finset.mem_image.mpr ⟨⟨j₀, hj₀⟩, Finset.mem_attach _ _, rfl⟩
          have hj0eq : p_next j₀ = p_prev j₀' := hp_next_lt j₀ hj₀'lt
          have hequi' : ∀ j ∈ S', ‖x - p_prev j‖ = ‖x - p_prev j₀'‖ := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨⟨a, ha⟩, _, rfl⟩
            have haeq : p_next a = p_prev ⟨a.val, (hS_lt a ha).1⟩ := hp_next_lt a (hS_lt a ha).1
            have h1 := hequi a ha
            rwa [haeq, hj0eq] at h1
          have hRS' : ‖x - p_prev j₀'‖ ≤ 3 * δ := by rwa [hj0eq] at hRS
          have hHas : ∃ x ∈ M, ‖x - p₀ kN‖ < 4 * δ ∧
              ∃ j₀ ∈ S', (∀ j ∈ S', ‖x - p_prev j‖ = ‖x - p_prev j₀‖) ∧ ‖x - p_prev j₀‖ ≤ 3 * δ :=
            ⟨x, hxM, hxk, j₀', hj₀'_mem, hequi', hRS'⟩
          have hS'mem : S' ∈ Nbr.powerset.filter (fun S => S.card = n + 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'sub, hS'card⟩
          let xS := Classical.choose hHas
          have hxS_spec := Classical.choose_spec hHas
          let jS := Classical.choose hxS_spec.2.2
          have hjS_spec := Classical.choose_spec hxS_spec.2.2
          have hx_eq_xS : x = xS :=
            generic_net_equidistant_unique hn hk hδ hK hr₀ hKδ2 hKδ3 G p₀ hp₀M p_prev hpM hp_close hp_ns
              S' hS'card x xS hxM hxS_spec.1 j₀' jS hj₀'_mem hjS_spec.1 hequi' hRS' hjS_spec.2.1 hjS_spec.2.2
          have hshell_out := huk_shell S' hS'mem hHas
          have hRS_eq : ‖x - p_prev j₀'‖ = ‖xS - p_prev jS‖ := by
            rw [hx_eq_xS, hjS_spec.2.1 j₀' hj₀'_mem]
          let RS := ‖xS - p_prev jS‖
          let zS := Pk (xS - p₀ kN)
          have hzS_norm : ‖zS‖ < 4 * δ := lt_of_le_of_lt (linearIsometry_norm_adjoint_le Gk.L _) hxS_spec.2.1
          have hxS_repr := Gk.repr xS hxS_spec.1 (lt_trans hxS_spec.2.1 (by linarith))
          have hpk_xS_sq : ‖pk - xS‖ ^ 2 = ‖uk - zS‖ ^ 2 + ‖Gk.φ uk - Gk.φ zS‖ ^ 2 := by
            conv_lhs => rw [hxS_repr]
            exact localGraph_dist_sq Gk uk zS
          have hφ_sq : ‖Gk.φ uk - Gk.φ zS‖ ^ 2 < tauCocirc n * δ ^ 2 := by
            have hzS_ball : zS ∈ Metric.ball (0 : E n) r₀ := by
              rw [Metric.mem_ball, dist_zero_right]; linarith
            have hlip := Gk.φ_lip uk huk_r0 zS hzS_ball
            have h1 : ‖uk‖ + ‖zS‖ ≤ 5 * δ := by linarith
            have h2 : ‖uk - zS‖ ≤ 5 * δ := by
              calc ‖uk - zS‖ ≤ ‖uk‖ + ‖zS‖ := norm_sub_le _ _
                _ ≤ 5 * δ := h1
            have h3 : ‖Gk.φ uk - Gk.φ zS‖ ≤ 25 * K * δ ^ 2 := by
              calc ‖Gk.φ uk - Gk.φ zS‖ ≤ K * (‖uk‖ + ‖zS‖) * ‖uk - zS‖ := hlip
                _ ≤ K * (5 * δ) * (5 * δ) := by gcongr
                _ = 25 * K * δ ^ 2 := by ring
            have h4 : ‖Gk.φ uk - Gk.φ zS‖ ^ 2 ≤ 625 * K ^ 2 * δ ^ 4 := by
              have := pow_le_pow_left₀ (norm_nonneg _) h3 2
              linarith
            calc ‖Gk.φ uk - Gk.φ zS‖ ^ 2 ≤ (625 * K ^ 2 * δ ^ 2) * δ ^ 2 := by linarith
              _ < tauCocirc n * δ ^ 2 := mul_lt_mul_of_pos_right hKδ4 (sq_pos_of_pos hδ)
          have hgoal : tauCocirc n * δ ^ 2 ≤ |‖pk - xS‖ ^ 2 - RS ^ 2| := by
            rw [hpk_xS_sq]
            have htri : |‖uk - zS‖ ^ 2 - RS ^ 2| ≤
                |‖uk - zS‖ ^ 2 + ‖Gk.φ uk - Gk.φ zS‖ ^ 2 - RS ^ 2| + ‖Gk.φ uk - Gk.φ zS‖ ^ 2 := by
              have h1 := abs_add_le (‖uk - zS‖ ^ 2 + ‖Gk.φ uk - Gk.φ zS‖ ^ 2 - RS ^ 2) (-(‖Gk.φ uk - Gk.φ zS‖ ^ 2))
              have heq : (‖uk - zS‖ ^ 2 + ‖Gk.φ uk - Gk.φ zS‖ ^ 2 - RS ^ 2) + -(‖Gk.φ uk - Gk.φ zS‖ ^ 2) =
                  ‖uk - zS‖ ^ 2 - RS ^ 2 := by ring
              rw [heq, abs_neg, abs_of_nonneg (sq_nonneg ‖Gk.φ uk - Gk.φ zS‖)] at h1
              exact h1
            linarith
          rw [hp_next_last, hj0eq, hRS_eq, hx_eq_xS]
          exact hgoal
  obtain ⟨p, hpM, hp_close, hp_ns, hp_nc⟩ := hbuild N le_rfl
  refine ⟨N, p₀, p, hNpos, hp₀M, hpM, hp_close, hp₀sep, ?_, ?_, fun k _ => hp_ns k, hp_nc⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hp₀cov x hx
    refine ⟨i, ?_⟩
    have htri : ‖x - p i‖ ≤ ‖x - p₀ i‖ + ‖p i - p₀ i‖ := by
      have heq : x - p i = (x - p₀ i) - (p i - p₀ i) := by abel
      rw [heq]; exact norm_sub_le _ _
    linarith [hp_close i]
  · intro i j hij
    have hsep := hp₀sep i j hij
    have hi := hp_close i
    have hj := hp_close j
    have htri : ‖p₀ i - p₀ j‖ ≤ ‖p i - p₀ i‖ + ‖p i - p j‖ + ‖p j - p₀ j‖ := by
      have heq : p₀ i - p₀ j = -(p i - p₀ i) + (p i - p j) + (p j - p₀ j) := by abel
      rw [heq]
      calc ‖-(p i - p₀ i) + (p i - p j) + (p j - p₀ j)‖
          ≤ ‖-(p i - p₀ i) + (p i - p j)‖ + ‖p j - p₀ j‖ := norm_add_le _ _
        _ ≤ ‖-(p i - p₀ i)‖ + ‖p i - p j‖ + ‖p j - p₀ j‖ := by
            linarith [norm_add_le (-(p i - p₀ i)) (p i - p j)]
        _ = ‖p i - p₀ i‖ + ‖p i - p j‖ + ‖p j - p₀ j‖ := by rw [norm_neg]
    linarith

/-! #### Module 4: Voronoi Cells, Curved Bisector Graph, Positive Clearance, and Star-Shaped Coning -/

noncomputable def etaClear (n : ℕ) : ℝ :=
  min (1 / 4) (tauCocirc n * gammaUnif n / (200 * (n : ℝ)))

lemma etaClear_pos (n : ℕ) (hn : 0 < n) : 0 < etaClear n := by
  unfold etaClear
  have hτ := tauCocirc_pos n hn
  have hγ := gammaUnif_pos n
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact lt_min (by norm_num) (by positivity)

lemma etaClear_le_quarter (n : ℕ) : etaClear n ≤ 1 / 4 := min_le_left _ _

lemma etaClear_le_ratio (n : ℕ) : etaClear n ≤ tauCocirc n * gammaUnif n / (200 * (n : ℝ)) :=
  min_le_right _ _

structure SmallDelta (n : ℕ) (K r₀ δ : ℝ) : Prop where
  hδ : 0 < δ
  hK : 1 ≤ K
  hr₀ : 16 * δ < r₀
  h1 : K * (16 * δ) ≤ 1 / 4
  h2 : (1 + (n : ℝ) * 16 / gammaUnif n) * 128 * K * δ ≤ gammaSeq n / 2
  h3 : (n : ℝ) * 2048 * K ^ 2 * δ ^ 2 < gammaUnif n
  h4 : 625 * K ^ 2 * δ ^ 2 < tauCocirc n
  h5 : (n : ℝ) * 100000 * K ^ 2 * δ ^ 2 / gammaUnif n < etaClear n / 40
  h6 : (n : ℝ) * 100000 * K ^ 2 * δ ^ 2 / gammaUnif n < gammaUnif n / (8 * (n : ℝ))

lemma exists_smallDelta {n : ℕ} (hn : 0 < n) {K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) :
    ∃ δ : ℝ, SmallDelta n K r₀ δ := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hgs := gammaSeq_pos n
  have hgu := gammaUnif_pos n
  have hτ := tauCocirc_pos n hn
  have hη := etaClear_pos n hn
  let c1 : ℝ := r₀ / 32
  let c2 : ℝ := 1 / (64 * K)
  let c3 : ℝ := (gammaSeq n / 2) / ((1 + (n : ℝ) * 16 / gammaUnif n) * 128 * K)
  let c4 : ℝ := Real.sqrt (gammaUnif n / ((n : ℝ) * 4096 * K ^ 2))
  let c5 : ℝ := Real.sqrt (tauCocirc n / (1250 * K ^ 2))
  let c6 : ℝ := Real.sqrt ((etaClear n / 40) * gammaUnif n / ((n : ℝ) * 200000 * K ^ 2))
  let c7 : ℝ := Real.sqrt ((gammaUnif n / (8 * (n : ℝ))) * gammaUnif n / ((n : ℝ) * 200000 * K ^ 2))
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  have hc3 : 0 < c3 := by positivity
  have hc4 : 0 < c4 := Real.sqrt_pos.mpr (by positivity)
  have hc5 : 0 < c5 := Real.sqrt_pos.mpr (by positivity)
  have hc6 : 0 < c6 := Real.sqrt_pos.mpr (by positivity)
  have hc7 : 0 < c7 := Real.sqrt_pos.mpr (by positivity)
  let δ : ℝ := min (min (min c1 c2) (min c3 c4)) (min (min c5 c6) c7)
  have hδ : 0 < δ := lt_min (lt_min (lt_min hc1 hc2) (lt_min hc3 hc4)) (lt_min (lt_min hc5 hc6) hc7)
  have hδ1 : δ ≤ c1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ2 : δ ≤ c2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ3 : δ ≤ c3 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ4 : δ ≤ c4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδ5 : δ ≤ c5 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ6 : δ ≤ c6 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ7 : δ ≤ c7 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨δ, hδ, hK, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 16 * δ ≤ 16 * c1 := by linarith
      _ = r₀ / 2 := by simp only [c1]; ring
      _ < r₀ := half_lt_self hr₀
  · calc K * (16 * δ) ≤ K * (16 * c2) := by gcongr
      _ = 1 / 4 := by simp only [c2]; field_simp; ring
  · have hApos : 0 < (1 + (n : ℝ) * 16 / gammaUnif n) * 128 * K := by positivity
    calc (1 + (n : ℝ) * 16 / gammaUnif n) * 128 * K * δ
        ≤ (1 + (n : ℝ) * 16 / gammaUnif n) * 128 * K * c3 :=
          mul_le_mul_of_nonneg_left hδ3 hApos.le
      _ = gammaSeq n / 2 := by simp only [c3]; field_simp
  · have hsq : δ ^ 2 ≤ gammaUnif n / ((n : ℝ) * 4096 * K ^ 2) := by
      have h1 := pow_le_pow_left₀ hδ.le hδ4 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul : (n : ℝ) * 2048 * K ^ 2 * δ ^ 2 ≤ gammaUnif n / 2 := by
      calc (n : ℝ) * 2048 * K ^ 2 * δ ^ 2
          ≤ (n : ℝ) * 2048 * K ^ 2 * (gammaUnif n / ((n : ℝ) * 4096 * K ^ 2)) := by gcongr
        _ = gammaUnif n / 2 := by field_simp; ring
    linarith
  · have hsq : δ ^ 2 ≤ tauCocirc n / (1250 * K ^ 2) := by
      have h1 := pow_le_pow_left₀ hδ.le hδ5 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul : 625 * K ^ 2 * δ ^ 2 ≤ tauCocirc n / 2 := by
      calc 625 * K ^ 2 * δ ^ 2 ≤ 625 * K ^ 2 * (tauCocirc n / (1250 * K ^ 2)) := by gcongr
        _ = tauCocirc n / 2 := by field_simp; ring
    linarith
  · have hsq : δ ^ 2 ≤ (etaClear n / 40) * gammaUnif n / ((n : ℝ) * 200000 * K ^ 2) := by
      have h1 := pow_le_pow_left₀ hδ.le hδ6 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul : (n : ℝ) * 100000 * K ^ 2 * δ ^ 2 / gammaUnif n ≤ (etaClear n / 40) / 2 := by
      calc (n : ℝ) * 100000 * K ^ 2 * δ ^ 2 / gammaUnif n
          ≤ (n : ℝ) * 100000 * K ^ 2 *
              ((etaClear n / 40) * gammaUnif n / ((n : ℝ) * 200000 * K ^ 2)) / gammaUnif n := by gcongr
        _ = (etaClear n / 40) / 2 := by field_simp; ring
    linarith
  · have hsq : δ ^ 2 ≤ (gammaUnif n / (8 * (n : ℝ))) * gammaUnif n / ((n : ℝ) * 200000 * K ^ 2) := by
      have h1 := pow_le_pow_left₀ hδ.le hδ7 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hmul : (n : ℝ) * 100000 * K ^ 2 * δ ^ 2 / gammaUnif n ≤ (gammaUnif n / (8 * (n : ℝ))) / 2 := by
      calc (n : ℝ) * 100000 * K ^ 2 * δ ^ 2 / gammaUnif n
          ≤ (n : ℝ) * 100000 * K ^ 2 *
              ((gammaUnif n / (8 * (n : ℝ))) * gammaUnif n / ((n : ℝ) * 200000 * K ^ 2)) / gammaUnif n := by gcongr
        _ = (gammaUnif n / (8 * (n : ℝ))) / 2 := by field_simp; ring
    have hpos : 0 < gammaUnif n / (8 * (n : ℝ)) := by positivity
    linarith

structure GenericNet (n m : ℕ) (M : Set (E m)) (r₀ K δ : ℝ)
    (G : ∀ x ∈ M, LocalGraph n M x r₀ K) where
  N : ℕ
  hN : 0 < N
  p₀ : Fin N → E m
  p : Fin N → E m
  hp₀M : ∀ i, p₀ i ∈ M
  hpM : ∀ i, p i ∈ M
  hclose : ∀ i, ‖p i - p₀ i‖ < δ / 6
  hp₀sep : ∀ i j, i ≠ j → δ ≤ ‖p₀ i - p₀ j‖
  hcov : ∀ x ∈ M, ∃ i, ‖x - p i‖ < (7 / 6 : ℝ) * δ
  hsep : ∀ i j, i ≠ j → (2 / 3 : ℝ) * δ ≤ ‖p i - p j‖
  hns : ∀ (k : Fin N) (hkM : p₀ k ∈ M) (S : Finset (Fin N)),
    (∀ j ∈ S, j < k ∧ ‖p₀ j - p₀ k‖ < 7 * δ) →
    S.Nonempty → S.card ≤ n →
    let Gk := G (p₀ k) hkM
    let Pk := Gk.L.toContinuousLinearMap.adjoint
    ∀ (j₀ : Fin N), j₀ ∈ S →
      let sub : Submodule ℝ (E n) :=
        Submodule.span ℝ {u | ∃ j ∈ S, u = Pk (p j - p₀ k) - Pk (p j₀ - p₀ k)}
      gammaSeq n * δ ≤ ‖(Pk (p k - p₀ k) - Pk (p j₀ - p₀ k)) -
        sub.starProjection (Pk (p k - p₀ k) - Pk (p j₀ - p₀ k))‖
  hnc : ∀ (k : Fin N) (S : Finset (Fin N)),
    (∀ j ∈ S, j < k ∧ ‖p₀ j - p₀ k‖ < 7 * δ) →
    S.card = n + 1 →
    ∀ (x : E m), x ∈ M → ‖x - p₀ k‖ < 4 * δ →
    ∀ (j₀ : Fin N), j₀ ∈ S →
    (∀ j ∈ S, ‖x - p j‖ = ‖x - p j₀‖) →
    ‖x - p j₀‖ ≤ 3 * δ →
    tauCocirc n * δ ^ 2 ≤ |‖p k - x‖ ^ 2 - ‖x - p j₀‖ ^ 2|

lemma exists_genericNet {n m : ℕ} (hn : 0 < n) {M : Set (E m)} (hcomp : IsCompact M)
    (hMne : M.Nonempty) {r₀ K δ : ℝ} (hS : SmallDelta n K r₀ δ)
    (G : ∀ x ∈ M, LocalGraph n M x r₀ K) :
    Nonempty (GenericNet n m M r₀ K δ G) := by
  have hKδ3 : (n : ℝ) * 512 * K ^ 2 * δ ^ 2 < gammaUnif n := by
    have hnn : 0 ≤ (n : ℝ) * K ^ 2 * δ ^ 2 := by positivity
    linarith [hS.h3]
  obtain ⟨N, p₀, p, hN, hp₀M, hpM, hclose, hp₀sep, hcov, hsep, hns, hnc⟩ :=
    exists_generic_net hn hcomp hMne hS.hδ hS.hK hS.hr₀ hS.h1 hS.h2 hKδ3 hS.h4 G
  exact ⟨⟨N, hN, p₀, p, hp₀M, hpM, hclose, hp₀sep, hcov, hsep, hns, hnc⟩⟩

def voronoiCell {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) (I : Finset (Fin GN.N)) : Set (E m) :=
  {x ∈ M | ∀ i ∈ I, ∀ j : Fin GN.N, ‖x - GN.p i‖ ≤ ‖x - GN.p j‖}

lemma voronoiCell_subset_M {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) (I : Finset (Fin GN.N)) :
    voronoiCell GN I ⊆ M := fun _ hx => hx.1

lemma voronoiCell_mono {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) {I J : Finset (Fin GN.N)} (hIJ : I ⊆ J) :
    voronoiCell GN J ⊆ voronoiCell GN I :=
  fun _ hx => ⟨hx.1, fun i hi => hx.2 i (hIJ hi)⟩

lemma voronoiCell_union {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) (I J : Finset (Fin GN.N)) :
    voronoiCell GN (I ∪ J) = voronoiCell GN I ∩ voronoiCell GN J := by
  ext x
  simp only [voronoiCell, Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_union]
  constructor
  · rintro ⟨hxM, h⟩
    exact ⟨⟨hxM, fun i hi => h i (Or.inl hi)⟩, ⟨hxM, fun i hi => h i (Or.inr hi)⟩⟩
  · rintro ⟨⟨hxM, hI⟩, ⟨_, hJ⟩⟩
    exact ⟨hxM, fun i hi => hi.elim (hI i) (hJ i)⟩

lemma voronoiCell_isCompact {n m : ℕ} {M : Set (E m)} (hcomp : IsCompact M) {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) (I : Finset (Fin GN.N)) :
    IsCompact (voronoiCell GN I) := by
  have hclosed : IsClosed (voronoiCell GN I) := by
    have heq : voronoiCell GN I =
        M ∩ ⋂ (i ∈ I) (j : Fin GN.N), {x : E m | ‖x - GN.p i‖ ≤ ‖x - GN.p j‖} := by
      ext x; simp [voronoiCell]
    rw [heq]
    refine hcomp.isClosed.inter (isClosed_biInter fun i _ => isClosed_iInter fun j => ?_)
    exact isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
      (continuous_norm.comp (continuous_id.sub continuous_const))
  exact hcomp.of_isClosed_subset hclosed (voronoiCell_subset_M GN I)

lemma voronoiCell_dist_lt {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) {I : Finset (Fin GN.N)} {x : E m}
    (hx : x ∈ voronoiCell GN I) {i : Fin GN.N} (hi : i ∈ I) :
    ‖x - GN.p i‖ < (7 / 6 : ℝ) * δ := by
  obtain ⟨j, hj⟩ := GN.hcov x hx.1
  exact lt_of_le_of_lt (hx.2 i hi j) hj

lemma voronoiCell_equidistant {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) {I : Finset (Fin GN.N)} {x : E m}
    (hx : x ∈ voronoiCell GN I) {i j : Fin GN.N} (hi : i ∈ I) (hj : j ∈ I) :
    ‖x - GN.p i‖ = ‖x - GN.p j‖ :=
  le_antisymm (hx.2 i hi j) (hx.2 j hj i)

lemma voronoiCell_diam_lt {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) {I : Finset (Fin GN.N)} {x : E m}
    (hx : x ∈ voronoiCell GN I) {i j : Fin GN.N} (hi : i ∈ I) (hj : j ∈ I) :
    ‖GN.p i - GN.p j‖ < (7 / 3 : ℝ) * δ := by
  have h1 := voronoiCell_dist_lt GN hx hi
  have h2 := voronoiCell_dist_lt GN hx hj
  have htri : ‖GN.p i - GN.p j‖ ≤ ‖x - GN.p j‖ + ‖x - GN.p i‖ := by
    have heq : GN.p i - GN.p j = (x - GN.p j) - (x - GN.p i) := by abel
    rw [heq]; exact norm_sub_le _ _
  linarith

lemma voronoiCell_card_le {n m : ℕ} (hn : 0 < n) {M : Set (E m)} {r₀ K δ : ℝ}
    (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) {I : Finset (Fin GN.N)}
    (hne : (voronoiCell GN I).Nonempty) :
    I.card ≤ n + 1 := by
  classical
  by_contra hgt
  have hle : n + 2 ≤ I.card := by omega
  obtain ⟨T, hTI, hTcard⟩ := Finset.exists_subset_card_eq hle
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  let k := T.max' hTne
  have hkT : k ∈ T := Finset.max'_mem T hTne
  let S := T.erase k
  have hScard : S.card = n + 1 := by rw [Finset.card_erase_of_mem hkT, hTcard]; omega
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hSne with ⟨j₀, hj₀⟩
  rcases hne with ⟨x, hx⟩
  have hS_lt : ∀ j ∈ S, j < k ∧ ‖GN.p₀ j - GN.p₀ k‖ < 7 * δ := by
    intro j hj
    have hjT : j ∈ T := Finset.mem_of_mem_erase hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    refine ⟨lt_of_le_of_ne (Finset.le_max' T j hjT) hjk, ?_⟩
    have hdiam := voronoiCell_diam_lt GN hx (hTI hjT) (hTI hkT)
    have hcj := GN.hclose j
    have hck := GN.hclose k
    have htri : ‖GN.p₀ j - GN.p₀ k‖ ≤ ‖GN.p j - GN.p₀ j‖ + ‖GN.p j - GN.p k‖ + ‖GN.p k - GN.p₀ k‖ := by
      have heq : GN.p₀ j - GN.p₀ k = -(GN.p j - GN.p₀ j) + (GN.p j - GN.p k) + (GN.p k - GN.p₀ k) := by abel
      have h1 := norm_add_le (-(GN.p j - GN.p₀ j)) (GN.p j - GN.p k)
      have h2 := norm_add_le (-(GN.p j - GN.p₀ j) + (GN.p j - GN.p k)) (GN.p k - GN.p₀ k)
      rw [norm_neg] at h1
      rw [heq]; linarith
    linarith [hS.hδ]
  have hxk : ‖x - GN.p₀ k‖ < 4 * δ := by
    have h1 := voronoiCell_dist_lt GN hx (hTI hkT)
    have h2 := GN.hclose k
    have htri : ‖x - GN.p₀ k‖ ≤ ‖x - GN.p k‖ + ‖GN.p k - GN.p₀ k‖ := by
      have heq : x - GN.p₀ k = (x - GN.p k) + (GN.p k - GN.p₀ k) := by abel
      rw [heq]; exact norm_add_le _ _
    linarith [hS.hδ]
  have hequi : ∀ j ∈ S, ‖x - GN.p j‖ = ‖x - GN.p j₀‖ := fun j hj =>
    voronoiCell_equidistant GN hx (hTI (Finset.mem_of_mem_erase hj)) (hTI (Finset.mem_of_mem_erase hj₀))
  have hRS : ‖x - GN.p j₀‖ ≤ 3 * δ :=
    le_trans (voronoiCell_dist_lt GN hx (hTI (Finset.mem_of_mem_erase hj₀))).le (by linarith [hS.hδ])
  have hnc := GN.hnc k S hS_lt hScard x hx.1 hxk j₀ hj₀ hequi hRS
  have hpk_eq : ‖GN.p k - x‖ = ‖x - GN.p j₀‖ := by
    rw [norm_sub_rev]
    exact voronoiCell_equidistant GN hx (hTI hkT) (hTI (Finset.mem_of_mem_erase hj₀))
  rw [hpk_eq, sub_self, abs_zero] at hnc
  have hpos : 0 < tauCocirc n * δ ^ 2 := mul_pos (tauCocirc_pos n hn) (sq_pos_of_pos hS.hδ)
  linarith

/-- Uniform non-sliver property for any small-diameter subset T of size ≤ n + 1 in any nearby chart. -/
lemma voronoi_nonsliver {n m : ℕ} (hn : 0 < n) {M : Set (E m)} {r₀ K δ : ℝ}
    (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (T : Finset (Fin GN.N)) (hTne : T.Nonempty) (hTcard : T.card ≤ n + 1)
    (hTdiam : ∀ a ∈ T, ∀ b ∈ T, ‖GN.p a - GN.p b‖ < 6 * δ)
    (y : E m) (hy : y ∈ M) (hTy : ∀ a ∈ T, ‖GN.p a - y‖ < 8 * δ) :
    let Gy := G y hy
    let q : Fin GN.N → E n := fun a => Gy.L.toContinuousLinearMap.adjoint (GN.p a - y)
    ∀ a₀ ∈ T, ∀ b ∈ T.erase a₀,
      gammaUnif n * δ ≤
        ‖(q b - q a₀) -
          (Submodule.span ℝ {u | ∃ j ∈ T.erase a₀, j ≠ b ∧ u = q j - q a₀}).starProjection
            (q b - q a₀)‖ := by
  classical
  intro Gy q a₀ ha₀ b hb
  have hcard_pos : 1 ≤ T.card := Finset.card_pos.mpr hTne
  let r : ℕ := T.card - 1
  have hr_eq : T.card = r + 1 := by omega
  have hr_le : r ≤ n := by omega
  let eT : Fin (r + 1) ≃o T := T.orderIsoOfFin hr_eq
  let idx : Fin (r + 1) → Fin GN.N := fun a => (eT a).1
  have hidx_mono : StrictMono idx := fun a c hac => eT.strictMono hac
  have hseq : ∀ s : Fin r,
      let Gs := G (GN.p₀ (idx s.succ)) (GN.hp₀M _)
      let Ps := Gs.L.toContinuousLinearMap.adjoint
      let qs : Fin (r + 1) → E n := fun a => Ps (GN.p (idx a) - GN.p₀ (idx s.succ))
      let Ss : Submodule ℝ (E n) :=
        Submodule.span ℝ (Set.range fun j : Fin s.val => qs ⟨j.val + 1, by omega⟩ - qs 0)
      gammaSeq n * δ ≤ ‖(qs s.succ - qs 0) - Ss.starProjection (qs s.succ - qs 0)‖ := by
    intro s
    let U : Finset (Fin GN.N) := Finset.univ.image (fun j : Fin (s.val + 1) => idx ⟨j.val, by omega⟩)
    have hU_lt : ∀ j ∈ U, j < idx s.succ ∧ ‖GN.p₀ j - GN.p₀ (idx s.succ)‖ < 7 * δ := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨a, _, rfl⟩
      refine ⟨hidx_mono (by simp [Fin.lt_def]; omega), ?_⟩
      have hd := hTdiam (idx ⟨a.val, by omega⟩) (eT _).2 (idx s.succ) (eT _).2
      have hca := GN.hclose (idx ⟨a.val, by omega⟩)
      have hcs := GN.hclose (idx s.succ)
      have htri : ‖GN.p₀ (idx ⟨a.val, by omega⟩) - GN.p₀ (idx s.succ)‖ ≤
          ‖GN.p (idx ⟨a.val, by omega⟩) - GN.p₀ (idx ⟨a.val, by omega⟩)‖ +
          ‖GN.p (idx ⟨a.val, by omega⟩) - GN.p (idx s.succ)‖ +
          ‖GN.p (idx s.succ) - GN.p₀ (idx s.succ)‖ := by
        have heq : GN.p₀ (idx ⟨a.val, by omega⟩) - GN.p₀ (idx s.succ) =
            -(GN.p (idx ⟨a.val, by omega⟩) - GN.p₀ (idx ⟨a.val, by omega⟩)) +
            (GN.p (idx ⟨a.val, by omega⟩) - GN.p (idx s.succ)) +
            (GN.p (idx s.succ) - GN.p₀ (idx s.succ)) := by abel
        have h1 := norm_add_le (-(GN.p (idx ⟨a.val, by omega⟩) - GN.p₀ (idx ⟨a.val, by omega⟩)))
          (GN.p (idx ⟨a.val, by omega⟩) - GN.p (idx s.succ))
        have h2 := norm_add_le (-(GN.p (idx ⟨a.val, by omega⟩) - GN.p₀ (idx ⟨a.val, by omega⟩)) +
          (GN.p (idx ⟨a.val, by omega⟩) - GN.p (idx s.succ)))
          (GN.p (idx s.succ) - GN.p₀ (idx s.succ))
        rw [norm_neg] at h1
        rw [heq]; linarith
      linarith [hS.hδ]
    have h0U : idx 0 ∈ U := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have hUcard : U.card ≤ n := by
      calc U.card ≤ (Finset.univ : Finset (Fin (s.val + 1))).card := Finset.card_image_le
        _ = s.val + 1 := by simp
        _ ≤ n := by omega
    have hnsU := GN.hns (idx s.succ) (GN.hp₀M _) U hU_lt ⟨idx 0, h0U⟩ hUcard (idx 0) h0U
    have hspan_eq : Submodule.span ℝ {u | ∃ j ∈ U,
        u = (G (GN.p₀ (idx s.succ)) (GN.hp₀M _)).L.toContinuousLinearMap.adjoint
          (GN.p j - GN.p₀ (idx s.succ)) -
          (G (GN.p₀ (idx s.succ)) (GN.hp₀M _)).L.toContinuousLinearMap.adjoint
          (GN.p (idx 0) - GN.p₀ (idx s.succ))} =
      Submodule.span ℝ (Set.range fun j : Fin s.val =>
        (G (GN.p₀ (idx s.succ)) (GN.hp₀M _)).L.toContinuousLinearMap.adjoint
          (GN.p (idx ⟨j.val + 1, by omega⟩) - GN.p₀ (idx s.succ)) -
        (G (GN.p₀ (idx s.succ)) (GN.hp₀M _)).L.toContinuousLinearMap.adjoint
          (GN.p (idx 0) - GN.p₀ (idx s.succ))) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro u ⟨j, hjU, rfl⟩
        rcases Finset.mem_image.mp hjU with ⟨a, _, rfl⟩
        cases a using Fin.cases with
        | zero => simp
        | succ j' => exact Submodule.subset_span ⟨j', rfl⟩
      · rw [Submodule.span_le]
        rintro u ⟨j', rfl⟩
        exact Submodule.subset_span ⟨idx ⟨j'.val + 1, by omega⟩,
          Finset.mem_image.mpr ⟨j'.succ, Finset.mem_univ _, rfl⟩, rfl⟩
    have hproj_congr : ∀ {S₁ S₂ : Submodule ℝ (E n)}, S₁ = S₂ →
        ∀ w : E n, S₁.starProjection w = S₂.starProjection w := by
      rintro _ _ rfl _; rfl
    dsimp only at hnsU ⊢
    rw [hproj_congr hspan_eq] at hnsU
    exact hnsU
  have hunif := uniform_nonsliver_of_sequential hn hr_le hS.hδ hS.hK hS.hr₀ hS.h2 G
    (fun a => GN.p (idx a)) (fun a => GN.p₀ (idx a))
    (fun a => GN.hpM _) (fun a => GN.hp₀M _) hseq y hy (fun a => hTy _ (eT a).2)
  let ia : Fin (r + 1) := eT.symm ⟨a₀, ha₀⟩
  let ib' : Fin (r + 1) := eT.symm ⟨b, Finset.mem_of_mem_erase hb⟩
  have hib_ne : ib' ≠ ia := fun h => (Finset.mem_erase.mp hb).1
    (congrArg Subtype.val (eT.symm.injective h))
  obtain ⟨ib, hib_eq⟩ := Fin.exists_succAbove_eq hib_ne
  have hres := hunif ia ib
  have hia_idx : idx ia = a₀ := by simp [idx, ia]
  have hib_idx : idx (ia.succAbove ib) = b := by rw [hib_eq]; simp [idx, ib']
  have hset_eq : {u | ∃ j : Fin r, j ≠ ib ∧ u = q (idx (ia.succAbove j)) - q (idx ia)} =
      {u | ∃ j ∈ T.erase a₀, j ≠ b ∧ u = q j - q a₀} := by
    ext u; constructor
    · rintro ⟨j, hjb, rfl⟩
      refine ⟨idx (ia.succAbove j), Finset.mem_erase.mpr ⟨?_, (eT _).2⟩, ?_, by rw [hia_idx]⟩
      · intro h
        have h1 : ia.succAbove j = ia := eT.injective (Subtype.ext (h.trans hia_idx.symm))
        exact Fin.succAbove_ne ia j h1
      · intro h
        have h1 : ia.succAbove j = ia.succAbove ib :=
          eT.injective (Subtype.ext (h.trans hib_idx.symm))
        exact hjb (Fin.succAbove_right_injective h1)
    · rintro ⟨j, hj, hjb, rfl⟩
      let ij : Fin (r + 1) := eT.symm ⟨j, Finset.mem_of_mem_erase hj⟩
      have hij_ne : ij ≠ ia := fun h => (Finset.mem_erase.mp hj).1
        (congrArg Subtype.val (eT.symm.injective h))
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij_ne
      refine ⟨j', ?_, ?_⟩
      · intro h
        have : ij = ib' := by rw [← hj', h, hib_eq]
        exact hjb (congrArg Subtype.val (eT.symm.injective this))
      · rw [hj', hia_idx]; simp [idx, ij]
  have hproj_congr : ∀ {S₁ S₂ : Submodule ℝ (E n)}, S₁ = S₂ →
      ∀ w : E n, S₁.starProjection w = S₂.starProjection w := by
    rintro _ _ rfl _; rfl
  dsimp only at hres
  rw [hproj_congr (congrArg (Submodule.span ℝ) hset_eq), hib_idx, hia_idx] at hres
  exact hres

/-- Helper: construct the bounded inverse Φ_inv : (Fin r → ℝ) → S_I for the dual system on I \ {i₀}. -/
private lemma curved_bisector_dual {n m : ℕ} (hn : 0 < n) {M : Set (E m)} {r₀ K δ : ℝ}
    (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (I : Finset (Fin GN.N)) (i₀ : Fin GN.N) (hi₀ : i₀ ∈ I)
    (x_ref : E m) (hx_ref : x_ref ∈ voronoiCell GN I) :
    let G0 := G (GN.p i₀) (GN.hpM i₀)
    let P0 := G0.L.toContinuousLinearMap.adjoint
    let q : Fin GN.N → E n := fun j => P0 (GN.p j - GN.p i₀)
    let S_I : Submodule ℝ (E n) := Submodule.span ℝ {u | ∃ i ∈ I.erase i₀, u = q i}
    let r : ℕ := (I.erase i₀).card
    let eE : Fin r ≃ I.erase i₀ := (I.erase i₀).equivFin.symm
    let vVec : Fin r → E n := fun a => q (eE a).1
    ∃ Φ_inv : (Fin r → ℝ) → E n,
      (∀ b, Φ_inv b ∈ S_I) ∧
      (∀ b (a : Fin r), ⟪Φ_inv b, vVec a⟫_ℝ = b a) ∧
      (∀ (v : E n), v ∈ S_I → ∀ b, (∀ a : Fin r, ⟪v, vVec a⟫_ℝ = b a) → v = Φ_inv b) ∧
      (∀ b₁ b₂ : Fin r → ℝ, ‖Φ_inv b₁ - Φ_inv b₂‖ ≤ (1 / (gammaUnif n * δ)) * ∑ a : Fin r, |b₁ a - b₂ a|) := by
  classical
  intro G0 P0 q S_I r eE vVec
  have hIcard : I.card ≤ n + 1 := voronoiCell_card_le hn hS GN ⟨x_ref, hx_ref⟩
  have hIdiam : ∀ a ∈ I, ∀ b ∈ I, ‖GN.p a - GN.p b‖ < 6 * δ := fun a ha b hb =>
    lt_trans (voronoiCell_diam_lt GN hx_ref ha hb) (by linarith [hS.hδ])
  have hns := voronoi_nonsliver hn hS GN I ⟨i₀, hi₀⟩ hIcard hIdiam (GN.p i₀) (GN.hpM i₀)
    (fun a ha => lt_trans (hIdiam a ha i₀ hi₀) (by linarith [hS.hδ])) i₀ hi₀
  have hqi₀ : q i₀ = 0 := by simp [q]
  have hS_eq : S_I = Submodule.span ℝ (Set.range vVec) := by
    apply congrArg (Submodule.span ℝ)
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_range, vVec]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨eE.symm ⟨i, hi⟩, by simp⟩
    · rintro ⟨a, rfl⟩; exact ⟨(eE a).1, (eE a).2, rfl⟩
  have hv_height : ∀ b : Fin r,
      gammaUnif n * δ ≤
        ‖vVec b - (Submodule.span ℝ {u | ∃ j : Fin r, j ≠ b ∧ u = vVec j}).starProjection (vVec b)‖ := by
    intro b
    have h1 := hns (eE b).1 (eE b).2
    have hset : {u | ∃ j ∈ I.erase i₀, j ≠ (eE b).1 ∧ u = q j - q i₀} =
        {u | ∃ j : Fin r, j ≠ b ∧ u = vVec j} := by
      ext u; simp only [Set.mem_setOf_eq, hqi₀, sub_zero, vVec]
      constructor
      · rintro ⟨j, hj, hjb, rfl⟩
        exact ⟨eE.symm ⟨j, hj⟩, fun h => hjb (by rw [← h]; simp), by simp⟩
      · rintro ⟨j, hjb, rfl⟩
        exact ⟨(eE j).1, (eE j).2, fun h => hjb (eE.injective (Subtype.ext h)), rfl⟩
    have hproj_congr : ∀ {S₁ S₂ : Submodule ℝ (E n)}, S₁ = S₂ →
        ∀ w : E n, S₁.starProjection w = S₂.starProjection w := by
      rintro _ _ rfl _; rfl
    change gammaUnif n * δ ≤ ‖(q (eE b).1 - q i₀) -
      (Submodule.span ℝ {u | ∃ j ∈ I.erase i₀, j ≠ (eE b).1 ∧ u = q j - q i₀}).starProjection
        (q (eE b).1 - q i₀)‖ at h1
    rw [hproj_congr (congrArg (Submodule.span ℝ) hset), hqi₀, sub_zero] at h1
    exact h1
  have hdual := span_coeff_le_of_height vVec (gammaUnif n * δ) (mul_pos (gammaUnif_pos n) hS.hδ) hv_height
  let Φ_inv : (Fin r → ℝ) → E n := fun b => (Classical.choose (hdual.2.2 b)).1
  have hΦ_mem : ∀ b, Φ_inv b ∈ S_I := fun b => hS_eq.symm ▸ (Classical.choose (hdual.2.2 b)).2
  have hΦ_inner : ∀ b (a : Fin r), ⟪Φ_inv b, vVec a⟫_ℝ = b a :=
    fun b => (Classical.choose_spec (hdual.2.2 b)).1.1
  refine ⟨Φ_inv, hΦ_mem, hΦ_inner, ?_, ?_⟩
  · intro v hv b hbv
    have huniq := (Classical.choose_spec (hdual.2.2 b)).2 ⟨v, hS_eq ▸ hv⟩
      ⟨hbv, by
        have h1 := hdual.2.1 v (hS_eq ▸ hv)
        simp_rw [hbv] at h1
        exact h1⟩
    exact congrArg Subtype.val huniq
  · intro b₁ b₂
    have hmem : Φ_inv b₁ - Φ_inv b₂ ∈ Submodule.span ℝ (Set.range vVec) :=
      hS_eq ▸ S_I.sub_mem (hΦ_mem b₁) (hΦ_mem b₂)
    have h1 := hdual.2.1 _ hmem
    have h2 : ∀ a : Fin r, ⟪Φ_inv b₁ - Φ_inv b₂, vVec a⟫_ℝ = b₁ a - b₂ a := fun a => by
      rw [inner_sub_left, hΦ_inner, hΦ_inner]
    simpa only [h2] using h1

/-- Curved bisector graph representation Ψ_I : W_I → M near x_ref ∈ voronoiCell GN I. -/
lemma curved_bisector_graph {n m : ℕ} (hn : 0 < n) {M : Set (E m)} {r₀ K δ : ℝ}
    (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (I : Finset (Fin GN.N)) (i₀ : Fin GN.N) (hi₀ : i₀ ∈ I)
    (x_ref : E m) (hx_ref : x_ref ∈ voronoiCell GN I) :
    let G0 := G (GN.p i₀) (GN.hpM i₀)
    let P0 := G0.L.toContinuousLinearMap.adjoint
    let q : Fin GN.N → E n := fun j => P0 (GN.p j - GN.p i₀)
    let S_I : Submodule ℝ (E n) := Submodule.span ℝ {u | ∃ i ∈ I.erase i₀, u = q i}
    let W_I : Submodule ℝ (E n) := S_Iᗮ
    let u_ref : E n := W_I.starProjection (P0 (x_ref - GN.p i₀))
    let v_ref : E n := S_I.starProjection (P0 (x_ref - GN.p i₀))
    let L_bi : ℝ := (n : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n
    ∃ ψ : E n → E n,
      (∀ u, ψ u ∈ S_I) ∧
      ψ u_ref = v_ref ∧
      (∀ u ∈ W_I, ‖u - u_ref‖ ≤ 3 * δ →
        ‖ψ u - v_ref‖ ≤ 3 * δ ∧
        ‖u + ψ u‖ < 9 * δ ∧
        GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u) ∈ M ∧
        ∀ i ∈ I, ‖(GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u)) - GN.p i‖ =
          ‖(GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u)) - GN.p i₀‖) ∧
      (∀ u₁ ∈ W_I, ‖u₁ - u_ref‖ ≤ 3 * δ → ∀ u₂ ∈ W_I, ‖u₂ - u_ref‖ ≤ 3 * δ →
        ‖ψ u₁ - ψ u₂‖ ≤ 2 * L_bi * ‖u₁ - u₂‖) ∧
      (∀ x ∈ voronoiCell GN I,
        let z := P0 (x - GN.p i₀)
        ‖W_I.starProjection z - u_ref‖ < 3 * δ ∧
        S_I.starProjection z = ψ (W_I.starProjection z) ∧
        x = GN.p i₀ + G0.L (W_I.starProjection z + ψ (W_I.starProjection z)) +
          G0.φ (W_I.starProjection z + ψ (W_I.starProjection z))) := by
  classical
  intro G0 P0 q S_I W_I u_ref v_ref L_bi
  have hIcard : I.card ≤ n + 1 := voronoiCell_card_le hn hS GN ⟨x_ref, hx_ref⟩
  let r : ℕ := (I.erase i₀).card
  have hr_le : r ≤ n := by
    have := Finset.card_erase_of_mem hi₀
    omega
  let eE : Fin r ≃ I.erase i₀ := (I.erase i₀).equivFin.symm
  let vVec : Fin r → E n := fun a => q (eE a).1
  obtain ⟨Φ_inv, hΦ_mem, hΦ_inner, hΦ_uniq, hΦ_sub⟩ :=
    curved_bisector_dual hn hS GN I i₀ hi₀ x_ref hx_ref
  -- Norms of z_ref, u_ref, v_ref, q i
  have hz_ref_norm : ‖P0 (x_ref - GN.p i₀)‖ < (7 / 6 : ℝ) * δ :=
    lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _) (voronoiCell_dist_lt GN hx_ref hi₀)
  have hu_ref_norm : ‖u_ref‖ < (7 / 6 : ℝ) * δ :=
    lt_of_le_of_lt (Submodule.norm_starProjection_apply_le W_I (P0 (x_ref - GN.p i₀))) hz_ref_norm
  have hv_ref_norm : ‖v_ref‖ < (7 / 6 : ℝ) * δ :=
    lt_of_le_of_lt (Submodule.norm_starProjection_apply_le S_I (P0 (x_ref - GN.p i₀))) hz_ref_norm
  have hq_norm : ∀ a : Fin r, ‖vVec a‖ < 3 * δ := fun a =>
    lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _)
      (lt_trans (voronoiCell_diam_lt GN hx_ref (Finset.mem_of_mem_erase (eE a).2) hi₀) (by linarith [hS.hδ]))
  -- Define contraction operator T(u, v) on Ball_S := {v : S_I | ‖v - v_ref‖ ≤ 3 * δ}
  let rhs : E n → E n → Fin r → ℝ := fun u v a =>
    (1 / 2 : ℝ) * ‖GN.p (eE a).1 - GN.p i₀‖ ^ 2 - ⟪G0.φ (u + v), G0.φ (vVec a)⟫_ℝ
  let T : E n → E n → E n := fun u v => Φ_inv (rhs u v)
  have hLbi_lt : L_bi < 1 / 10 := by
    have h1 : (n : ℝ) * 162 * K ^ 2 * δ ^ 2 < gammaUnif n / 10 := by
      have hnn : 0 ≤ (n : ℝ) * K ^ 2 * δ ^ 2 := by positivity
      linarith [hS.h3]
    exact (div_lt_iff₀ (gammaUnif_pos n)).mpr (by linarith)
  have hsum_norm : ∀ u v : E n, ‖u - u_ref‖ ≤ 3 * δ → ‖v - v_ref‖ ≤ 3 * δ → ‖u + v‖ < 9 * δ := by
    intro u v hu hv
    have hu1 : ‖u‖ ≤ ‖u - u_ref‖ + ‖u_ref‖ := by
      have : u = (u - u_ref) + u_ref := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have hv1 : ‖v‖ ≤ ‖v - v_ref‖ + ‖v_ref‖ := by
      have : v = (v - v_ref) + v_ref := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le _ _
      _ < (3 * δ + (7 / 6 : ℝ) * δ) + (3 * δ + (7 / 6 : ℝ) * δ) := by linarith
      _ < 9 * δ := by linarith [hS.hδ]
  have hT_lip : ∀ u₁ v₁ u₂ v₂ : E n,
      ‖u₁ - u_ref‖ ≤ 3 * δ → ‖v₁ - v_ref‖ ≤ 3 * δ →
      ‖u₂ - u_ref‖ ≤ 3 * δ → ‖v₂ - v_ref‖ ≤ 3 * δ →
      ‖T u₁ v₁ - T u₂ v₂‖ ≤ L_bi * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂
    have hz₁_lt := hsum_norm u₁ v₁ hu₁ hv₁
    have hz₂_lt := hsum_norm u₂ v₂ hu₂ hv₂
    have hz₁_ball : u₁ + v₁ ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hS.hr₀, hS.hδ]
    have hz₂_ball : u₂ + v₂ ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hS.hr₀, hS.hδ]
    have hterm : ∀ a : Fin r,
        |rhs u₁ v₁ a - rhs u₂ v₂ a| ≤ 162 * K ^ 2 * δ ^ 3 * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by
      intro a
      have ha_ball : vVec a ∈ Metric.ball (0 : E n) r₀ := by
        rw [Metric.mem_ball, dist_zero_right]; linarith [hq_norm a, hS.hr₀, hS.hδ]
      have hsub : rhs u₁ v₁ a - rhs u₂ v₂ a = -⟪G0.φ (u₁ + v₁) - G0.φ (u₂ + v₂), G0.φ (vVec a)⟫_ℝ := by
        simp only [rhs, inner_sub_left]; ring
      rw [hsub, abs_neg]
      have hlip := G0.φ_lip (u₁ + v₁) hz₁_ball (u₂ + v₂) hz₂_ball
      have hφa := G0.φ_bound (vVec a) ha_ball
      have hdiff_le : ‖(u₁ + v₁) - (u₂ + v₂)‖ ≤ ‖u₁ - u₂‖ + ‖v₁ - v₂‖ := by
        have heq : (u₁ + v₁) - (u₂ + v₂) = (u₁ - u₂) + (v₁ - v₂) := by abel
        rw [heq]; exact norm_add_le _ _
      have hKpos : 0 ≤ K := le_trans zero_le_one hS.hK
      calc |⟪G0.φ (u₁ + v₁) - G0.φ (u₂ + v₂), G0.φ (vVec a)⟫_ℝ|
          ≤ ‖G0.φ (u₁ + v₁) - G0.φ (u₂ + v₂)‖ * ‖G0.φ (vVec a)‖ := abs_real_inner_le_norm _ _
        _ ≤ (K * (‖u₁ + v₁‖ + ‖u₂ + v₂‖) * ‖(u₁ + v₁) - (u₂ + v₂)‖) * (K * ‖vVec a‖ ^ 2) :=
            mul_le_mul hlip hφa (norm_nonneg _) (by positivity)
        _ ≤ (K * (18 * δ) * (‖u₁ - u₂‖ + ‖v₁ - v₂‖)) * (K * (3 * δ) ^ 2) := by
            have hsum18 : ‖u₁ + v₁‖ + ‖u₂ + v₂‖ ≤ 18 * δ := by linarith
            have hva2 : ‖vVec a‖ ^ 2 ≤ (3 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hq_norm a).le 2
            have hδnn : 0 ≤ δ := hS.hδ.le
            exact mul_le_mul (by gcongr) (by gcongr) (by positivity) (by positivity)
        _ = 162 * K ^ 2 * δ ^ 3 * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by ring
    calc ‖T u₁ v₁ - T u₂ v₂‖
        ≤ (1 / (gammaUnif n * δ)) * ∑ a : Fin r, |rhs u₁ v₁ a - rhs u₂ v₂ a| := hΦ_sub _ _
      _ ≤ (1 / (gammaUnif n * δ)) * ∑ _a : Fin r, (162 * K ^ 2 * δ ^ 3 * (‖u₁ - u₂‖ + ‖v₁ - v₂‖)) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a)
            (by have := gammaUnif_pos n; have := hS.hδ; positivity)
      _ = ((r : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n) * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hne : δ ≠ 0 := hS.hδ.ne'
          field_simp
      _ ≤ L_bi * (‖u₁ - u₂‖ + ‖v₁ - v₂‖) := by
          have hrn : (r : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hr_le
          have hgu := gammaUnif_pos n
          have hKnn : 0 ≤ K := le_trans zero_le_one hS.hK
          have hδnn : 0 ≤ δ := hS.hδ.le
          have hnn : 0 ≤ ‖u₁ - u₂‖ + ‖v₁ - v₂‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
          dsimp only [L_bi]
          gcongr
  -- Show any x ∈ voronoiCell GN I is a fixed point of T
  have hcell_fixed : ∀ x ∈ voronoiCell GN I,
      let z := P0 (x - GN.p i₀)
      T (W_I.starProjection z) (S_I.starProjection z) = S_I.starProjection z := by
    intro x hx z
    have hdecomp : W_I.starProjection z + S_I.starProjection z = z := by
      rw [add_comm]
      exact Submodule.starProjection_add_starProjection_orthogonal (K := S_I) z
    symm
    apply hΦ_uniq (S_I.starProjection z) (Submodule.starProjection_apply_mem S_I z)
    intro a
    have hx_repr := G0.repr x hx.1 (lt_trans (voronoiCell_dist_lt GN hx hi₀) (by linarith [hS.hr₀, hS.hδ]))
    have hpa_repr := G0.repr (GN.p (eE a).1) (GN.hpM _)
      (lt_trans (voronoiCell_diam_lt GN hx_ref (Finset.mem_of_mem_erase (eE a).2) hi₀) (by linarith [hS.hr₀, hS.hδ]))
    have hbis := localGraph_bisector_eq G0 z (vVec a)
    dsimp only at hbis
    rw [← hx_repr, ← hpa_repr,
      voronoiCell_equidistant GN hx hi₀ (Finset.mem_of_mem_erase (eE a).2),
      sub_self, mul_zero] at hbis
    have hu_orth : ⟪W_I.starProjection z, vVec a⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal S_I _).mp (Submodule.starProjection_apply_mem W_I z)
        (vVec a) (Submodule.subset_span ⟨(eE a).1, (eE a).2, rfl⟩)
    have hinner_eq : ⟪S_I.starProjection z, vVec a⟫_ℝ = ⟪z, vVec a⟫_ℝ := by
      conv_rhs => rw [← hdecomp]
      rw [inner_add_left, hu_orth, zero_add]
    rw [hinner_eq]
    simp only [rhs, hdecomp]
    linarith
  have hT_ref : T u_ref v_ref = v_ref := hcell_fixed x_ref hx_ref
  -- Fixed point construction for each u ∈ W_I with ‖u - u_ref‖ ≤ 3 * δ
  let BallS : Set (E n) := {v : E n | v ∈ S_I ∧ ‖v - v_ref‖ ≤ 3 * δ}
  have hBallS_closed : IsClosed BallS :=
    (S_I.closed_of_finiteDimensional).inter
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  have hu_ref_self : ‖u_ref - u_ref‖ ≤ 3 * δ := by rw [sub_self, norm_zero]; linarith [hS.hδ]
  have hv_ref_self : ‖v_ref - v_ref‖ ≤ 3 * δ := by rw [sub_self, norm_zero]; linarith [hS.hδ]
  have hfixed : ∀ u : E n, ‖u - u_ref‖ ≤ 3 * δ →
      ∃ v ∈ BallS, T u v = v ∧ ∀ v' ∈ BallS, T u v' = v' → v' = v := by
    intro u hu
    have hmaps : ∀ v ∈ BallS, T u v ∈ BallS := by
      intro v hv
      refine ⟨hΦ_mem _, ?_⟩
      rw [← hT_ref]
      have h1 := hT_lip u v u_ref v_ref hu hv.2 hu_ref_self hv_ref_self
      calc ‖T u v - T u_ref v_ref‖ ≤ L_bi * (‖u - u_ref‖ + ‖v - v_ref‖) := h1
        _ ≤ (1 / 10 : ℝ) * (3 * δ + 3 * δ) :=
            mul_le_mul hLbi_lt.le (add_le_add hu hv.2) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
        _ ≤ 3 * δ := by linarith [hS.hδ]
    let Tu : BallS → BallS := fun v => ⟨T u v.1, hmaps v.1 v.2⟩
    have : Nonempty BallS := ⟨⟨v_ref, Submodule.starProjection_apply_mem S_I _, hv_ref_self⟩⟩
    have : CompleteSpace BallS := hBallS_closed.completeSpace_coe
    have hcontr : ContractingWith (⟨1 / 10, by norm_num⟩ : NNReal) Tu := by
      refine ⟨by exact_mod_cast (by norm_num : (1 / 10 : ℝ) < 1), ?_⟩
      apply LipschitzWith.of_dist_le_mul
      intro v₁ v₂
      change ‖T u v₁.1 - T u v₂.1‖ ≤ (1 / 10 : ℝ) * ‖v₁.1 - v₂.1‖
      have h1 := hT_lip u v₁.1 u v₂.1 hu v₁.2.2 hu v₂.2.2
      rw [sub_self, norm_zero, zero_add] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right hLbi_lt.le (norm_nonneg _))
    let fp := ContractingWith.fixedPoint Tu hcontr
    refine ⟨fp.1, fp.2, congrArg Subtype.val hcontr.fixedPoint_isFixedPt, fun v' hv' hTv' => ?_⟩
    exact congrArg Subtype.val (hcontr.fixedPoint_unique (x := ⟨v', hv'⟩) (Subtype.ext hTv'))
  obtain ⟨ψ, hψ_def⟩ : ∃ ψ : E n → E n,
      ψ = (fun u => if hu : ‖u - u_ref‖ ≤ 3 * δ then Classical.choose (hfixed u hu) else v_ref) := ⟨_, rfl⟩
  have hψ_mem : ∀ u, ψ u ∈ S_I := fun u => by
    rw [hψ_def]
    by_cases hu : ‖u - u_ref‖ ≤ 3 * δ
    · simp only [dif_pos hu]; exact (Classical.choose_spec (hfixed u hu)).1.1
    · simp only [dif_neg hu]; exact Submodule.starProjection_apply_mem S_I _
  have hψ_ball : ∀ u, ‖u - u_ref‖ ≤ 3 * δ → ‖ψ u - v_ref‖ ≤ 3 * δ := fun u hu => by
    rw [hψ_def]; simp only [dif_pos hu]; exact (Classical.choose_spec (hfixed u hu)).1.2
  have hψ_fix : ∀ u, ‖u - u_ref‖ ≤ 3 * δ → T u (ψ u) = ψ u := fun u hu => by
    rw [hψ_def]; simp only [dif_pos hu]; exact (Classical.choose_spec (hfixed u hu)).2.1
  have hψ_uniq : ∀ u, ‖u - u_ref‖ ≤ 3 * δ → ∀ v ∈ BallS, T u v = v → v = ψ u := fun u hu v hv hTv => by
    rw [hψ_def]; simp only [dif_pos hu]; exact (Classical.choose_spec (hfixed u hu)).2.2 v hv hTv
  have hψ_ref : ψ u_ref = v_ref :=
    (hψ_uniq u_ref hu_ref_self v_ref ⟨Submodule.starProjection_apply_mem S_I _, hv_ref_self⟩ hT_ref).symm
  refine ⟨ψ, hψ_mem, hψ_ref, ?_, ?_, ?_⟩
  · intro u huW hu
    have hvle := hψ_ball u hu
    have hnorm9 := hsum_norm u (ψ u) hu hvle
    have hball_r0 : u + ψ u ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hS.hr₀, hS.hδ]
    refine ⟨hvle, hnorm9, G0.mem_M _ hball_r0, ?_⟩
    intro i hi
    by_cases hii0 : i = i₀
    · subst hii0; rfl
    · have hiE : i ∈ I.erase i₀ := Finset.mem_erase.mpr ⟨hii0, hi⟩
      let a : Fin r := eE.symm ⟨i, hiE⟩
      have ha_val : (eE a).1 = i := by simp [a]
      have hpa_repr := G0.repr (GN.p i) (GN.hpM i)
        (lt_trans (voronoiCell_diam_lt GN hx_ref hi hi₀) (by linarith [hS.hr₀, hS.hδ]))
      have hbis := localGraph_bisector_eq G0 (u + ψ u) (q i)
      dsimp only at hbis
      rw [← hpa_repr] at hbis
      have hinner_u : ⟪u, q i⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal S_I u).mp huW (q i) (Submodule.subset_span ⟨i, hiE, rfl⟩)
      have hinner_ψ : ⟪ψ u, q i⟫_ℝ = (1 / 2 : ℝ) * ‖GN.p i - GN.p i₀‖ ^ 2 - ⟪G0.φ (u + ψ u), G0.φ (q i)⟫_ℝ := by
        have h1 := hΦ_inner (rhs u (ψ u)) a
        rw [show Φ_inv (rhs u (ψ u)) = T u (ψ u) from rfl, hψ_fix u hu] at h1
        change ⟪ψ u, vVec a⟫_ℝ = rhs u (ψ u) a at h1
        simpa only [vVec, rhs, ha_val] using h1
      have hzero : (1 / 2 : ℝ) * (‖(GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u)) - GN.p i₀‖ ^ 2 -
          ‖(GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u)) - GN.p i‖ ^ 2) = 0 := by
        rw [hbis, inner_add_left, hinner_u, zero_add, hinner_ψ]
        ring
      have hsq_eq : ‖(GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u)) - GN.p i‖ ^ 2 =
          ‖(GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u)) - GN.p i₀‖ ^ 2 := by linarith
      nlinarith [norm_nonneg ((GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u)) - GN.p i),
        norm_nonneg ((GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u)) - GN.p i₀)]
  · intro u₁ _ hu₁ u₂ _ hu₂
    have h1 := hT_lip u₁ (ψ u₁) u₂ (ψ u₂) hu₁ (hψ_ball u₁ hu₁) hu₂ (hψ_ball u₂ hu₂)
    rw [hψ_fix u₁ hu₁, hψ_fix u₂ hu₂] at h1
    have h2 : (1 - L_bi) * ‖ψ u₁ - ψ u₂‖ ≤ L_bi * ‖u₁ - u₂‖ := by linarith only [h1]
    have h3 : (1 / 2 : ℝ) * ‖ψ u₁ - ψ u₂‖ ≤ (1 - L_bi) * ‖ψ u₁ - ψ u₂‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [hLbi_lt]) (norm_nonneg _)
    linarith only [h2, h3]
  · intro x hx z
    have hz_norm : ‖z‖ < (7 / 6 : ℝ) * δ :=
      lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _) (voronoiCell_dist_lt GN hx hi₀)
    have hdiff_z : ‖z - P0 (x_ref - GN.p i₀)‖ < (7 / 3 : ℝ) * δ := by
      calc ‖z - P0 (x_ref - GN.p i₀)‖ ≤ ‖z‖ + ‖P0 (x_ref - GN.p i₀)‖ := norm_sub_le _ _
        _ < (7 / 6 : ℝ) * δ + (7 / 6 : ℝ) * δ := add_lt_add hz_norm hz_ref_norm
        _ = (7 / 3 : ℝ) * δ := by ring
    have hu_diff : ‖W_I.starProjection z - u_ref‖ < 3 * δ := by
      have h1 : W_I.starProjection z - u_ref = W_I.starProjection (z - P0 (x_ref - GN.p i₀)) :=
        (map_sub W_I.starProjection z (P0 (x_ref - GN.p i₀))).symm
      rw [h1]
      exact lt_of_le_of_lt (Submodule.norm_starProjection_apply_le W_I _) (lt_trans hdiff_z (by linarith only [hS.hδ]))
    have hv_diff : ‖S_I.starProjection z - v_ref‖ ≤ 3 * δ := by
      have h1 : S_I.starProjection z - v_ref = S_I.starProjection (z - P0 (x_ref - GN.p i₀)) :=
        (map_sub S_I.starProjection z (P0 (x_ref - GN.p i₀))).symm
      rw [h1]
      exact le_trans (Submodule.norm_starProjection_apply_le S_I _) (by linarith only [hdiff_z, hS.hδ])
    have hv_eq : S_I.starProjection z = ψ (W_I.starProjection z) :=
      hψ_uniq _ hu_diff.le _ ⟨Submodule.starProjection_apply_mem S_I z, hv_diff⟩ (hcell_fixed x hx)
    have hdecomp : W_I.starProjection z + ψ (W_I.starProjection z) = z := by
      rw [← hv_eq, add_comm]
      exact Submodule.starProjection_add_starProjection_orthogonal (K := S_I) z
    refine ⟨hu_diff, hv_eq, ?_⟩
    rw [hdecomp]
    exact G0.repr x hx.1 (lt_trans (voronoiCell_dist_lt GN hx hi₀) (by linarith [hS.hr₀, hS.hδ]))

lemma voronoiCell_subsingleton_of_card_eq {n m : ℕ} (hn : 0 < n) {M : Set (E m)} {r₀ K δ : ℝ}
    (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    {I : Finset (Fin GN.N)} (hcard : I.card = n + 1) :
    (voronoiCell GN I).Subsingleton := by
  intro x₁ hx₁ x₂ hx₂
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  rcases hIne with ⟨i₀, hi₀⟩
  let G0 := G (GN.p i₀) (GN.hpM i₀)
  let P0 := G0.L.toContinuousLinearMap.adjoint
  have hIdiam : ∀ a ∈ I, ∀ b ∈ I, ‖GN.p a - GN.p b‖ < 6 * δ := fun a ha b hb =>
    lt_trans (voronoiCell_diam_lt GN hx₁ ha hb) (by linarith [hS.hδ])
  have hns := voronoi_nonsliver hn hS GN I ⟨i₀, hi₀⟩ (le_of_eq hcard) hIdiam (GN.p i₀) (GN.hpM i₀)
    (fun a ha => lt_trans (hIdiam a ha i₀ hi₀) (by linarith [hS.hδ])) i₀ hi₀
  have hcardE : (I.erase i₀).card = n := by rw [Finset.card_erase_of_mem hi₀, hcard]; omega
  let eE : Fin n ≃ I.erase i₀ := (finCongr hcardE.symm).trans (I.erase i₀).equivFin.symm
  let p_sub : Fin (n + 1) → E m := fun a => Fin.cases (GN.p i₀) (fun j => GN.p (eE j).1) a
  have hp_diam : ∀ a b : Fin (n + 1), ‖p_sub a - p_sub b‖ < 8 * δ := by
    intro a b
    have hmem : ∀ c : Fin (n + 1), ∃ j ∈ I, p_sub c = GN.p j := fun c => by
      cases c using Fin.cases with
      | zero => exact ⟨i₀, hi₀, rfl⟩
      | succ j => exact ⟨(eE j).1, Finset.mem_of_mem_erase (eE j).2, rfl⟩
    rcases hmem a with ⟨ja, hja, haeq⟩
    rcases hmem b with ⟨jb, hjb, hbeq⟩
    rw [haeq, hbeq]
    exact lt_trans (hIdiam ja hja jb hjb) (by linarith [hS.hδ])
  have hKδ3 : (n : ℝ) * 512 * K ^ 2 * δ ^ 2 < gammaUnif n := by
    have hnn : 0 ≤ (n : ℝ) * K ^ 2 * δ ^ 2 := by positivity
    linarith [hS.h3]
  have hns_sub : ∀ b : Fin n, gammaUnif n * δ ≤
      ‖P0 (p_sub b.succ - p_sub 0) -
        (Submodule.span ℝ {u | ∃ j : Fin n, j ≠ b ∧ u = P0 (p_sub j.succ - p_sub 0)}).starProjection
          (P0 (p_sub b.succ - p_sub 0))‖ := by
    intro b
    have h1 := hns (eE b).1 (eE b).2
    have hqi₀ : P0 (GN.p i₀ - GN.p i₀) = 0 := by simp
    have hset : {u | ∃ j ∈ I.erase i₀, j ≠ (eE b).1 ∧ u = P0 (GN.p j - GN.p i₀) - P0 (GN.p i₀ - GN.p i₀)} =
        {u | ∃ j : Fin n, j ≠ b ∧ u = P0 (p_sub j.succ - p_sub 0)} := by
      ext u; simp only [Set.mem_setOf_eq, hqi₀, sub_zero, p_sub, Fin.cases_zero, Fin.cases_succ]
      constructor
      · rintro ⟨j, hj, hjb, rfl⟩; exact ⟨eE.symm ⟨j, hj⟩, fun h => hjb (by rw [← h]; simp), by simp⟩
      · rintro ⟨j, hjb, rfl⟩; exact ⟨(eE j).1, (eE j).2, fun h => hjb (eE.injective (Subtype.ext h)), rfl⟩
    have hproj_congr : ∀ {S₁ S₂ : Submodule ℝ (E n)}, S₁ = S₂ →
        ∀ w : E n, S₁.starProjection w = S₂.starProjection w := by
      rintro _ _ rfl _; rfl
    change gammaUnif n * δ ≤ ‖(P0 (GN.p (eE b).1 - GN.p i₀) - P0 (GN.p i₀ - GN.p i₀)) -
      (Submodule.span ℝ {u | ∃ j ∈ I.erase i₀, j ≠ (eE b).1 ∧ u = P0 (GN.p j - GN.p i₀) - P0 (GN.p i₀ - GN.p i₀)}).starProjection
        (P0 (GN.p (eE b).1 - GN.p i₀) - P0 (GN.p i₀ - GN.p i₀))‖ at h1
    rw [hproj_congr (congrArg (Submodule.span ℝ) hset), hqi₀, sub_zero] at h1
    simpa [p_sub] using h1
  exact equidistant_unique_of_nonsliver hn hS.hδ hS.hK hS.hr₀ hKδ3 G p_sub
    (fun a => by cases a using Fin.cases <;> exact GN.hpM _) hp_diam hns_sub
    x₁ x₂ hx₁.1 hx₂.1
    (lt_trans (voronoiCell_dist_lt GN hx₁ hi₀) (by linarith [hS.hδ]))
    (lt_trans (voronoiCell_dist_lt GN hx₂ hi₀) (by linarith [hS.hδ]))
    (fun j => voronoiCell_equidistant GN hx₁ (Finset.mem_of_mem_erase (eE j).2) hi₀)
    (fun j => voronoiCell_equidistant GN hx₂ (Finset.mem_of_mem_erase (eE j).2) hi₀)

/-- Helper: given a nearly-equidistant point x* for a non-sliver (n + 1)-tuple S,
    construct the exact equidistant point xS ∈ M close to x*. -/
private lemma exists_equidistant_near {n m : ℕ} (hn : 0 < n) {M : Set (E m)} {r₀ K δ : ℝ}
    (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (S : Finset (Fin GN.N)) (hScard : S.card = n + 1) (s₀ : Fin GN.N) (hs₀ : s₀ ∈ S)
    (x_star : E m) (hxM : x_star ∈ M)
    (hx_dist : ∀ s ∈ S, ‖x_star - GN.p s‖ < 2 * δ)
    (hx_near : ∀ s ∈ S, |(1 / 2 : ℝ) * (‖x_star - GN.p s₀‖ ^ 2 - ‖x_star - GN.p s‖ ^ 2)| ≤ 2 * etaClear n * δ ^ 2) :
    ∃ xS ∈ M,
      ‖xS - x_star‖ ≤ (8 * (n : ℝ) * etaClear n / gammaUnif n) * δ ∧
      (∀ s ∈ S, ‖xS - GN.p s‖ = ‖xS - GN.p s₀‖) := by
  classical
  let G0 := G (GN.p s₀) (GN.hpM s₀)
  let P0 := G0.L.toContinuousLinearMap.adjoint
  let q : Fin GN.N → E n := fun j => P0 (GN.p j - GN.p s₀)
  have hSdiam : ∀ a ∈ S, ∀ b ∈ S, ‖GN.p a - GN.p b‖ < 6 * δ := fun a ha b hb => by
    have htri : ‖GN.p a - GN.p b‖ ≤ ‖x_star - GN.p b‖ + ‖x_star - GN.p a‖ := by
      have heq : GN.p a - GN.p b = (x_star - GN.p b) - (x_star - GN.p a) := by abel
      rw [heq]; exact norm_sub_le _ _
    linarith [hx_dist a ha, hx_dist b hb, hS.hδ]
  have hns := voronoi_nonsliver hn hS GN S ⟨s₀, hs₀⟩ (le_of_eq hScard) hSdiam (GN.p s₀) (GN.hpM s₀)
    (fun a ha => lt_trans (hSdiam a ha s₀ hs₀) (by linarith [hS.hδ])) s₀ hs₀
  have hcardE : (S.erase s₀).card = n := by rw [Finset.card_erase_of_mem hs₀, hScard]; omega
  let eE : Fin n ≃ S.erase s₀ := (finCongr hcardE.symm).trans (S.erase s₀).equivFin.symm
  let vVec : Fin n → E n := fun a => q (eE a).1
  have hv_height : ∀ b : Fin n,
      gammaUnif n * δ ≤
        ‖vVec b - (Submodule.span ℝ {u | ∃ j : Fin n, j ≠ b ∧ u = vVec j}).starProjection (vVec b)‖ := by
    intro b
    have h1 := hns (eE b).1 (eE b).2
    have hqs₀ : q s₀ = 0 := by simp [q]
    have hset : {u | ∃ j ∈ S.erase s₀, j ≠ (eE b).1 ∧ u = q j - q s₀} =
        {u | ∃ j : Fin n, j ≠ b ∧ u = vVec j} := by
      ext u; simp only [Set.mem_setOf_eq, hqs₀, sub_zero, vVec]
      constructor
      · rintro ⟨j, hj, hjb, rfl⟩; exact ⟨eE.symm ⟨j, hj⟩, fun h => hjb (by rw [← h]; simp), by simp⟩
      · rintro ⟨j, hjb, rfl⟩; exact ⟨(eE j).1, (eE j).2, fun h => hjb (eE.injective (Subtype.ext h)), rfl⟩
    have hproj_congr : ∀ {S₁ S₂ : Submodule ℝ (E n)}, S₁ = S₂ →
        ∀ w : E n, S₁.starProjection w = S₂.starProjection w := by
      rintro _ _ rfl _; rfl
    change gammaUnif n * δ ≤ ‖(q (eE b).1 - q s₀) -
      (Submodule.span ℝ {u | ∃ j ∈ S.erase s₀, j ≠ (eE b).1 ∧ u = q j - q s₀}).starProjection
        (q (eE b).1 - q s₀)‖ at h1
    rw [hproj_congr (congrArg (Submodule.span ℝ) hset), hqs₀, sub_zero] at h1
    exact h1
  have hdual := span_coeff_le_of_height vVec (gammaUnif n * δ) (mul_pos (gammaUnif_pos n) hS.hδ) hv_height
  have hspan_top : Submodule.span ℝ (Set.range vVec) = ⊤ := by
    have hli : LinearIndependent ℝ vVec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h1 := hdual.1 c i
      rw [hc, norm_zero] at h1
      exact abs_eq_zero.mp (le_antisymm (by nlinarith [mul_pos (gammaUnif_pos n) hS.hδ]) (abs_nonneg _))
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  let Φ_inv : (Fin n → ℝ) → E n := fun b => (Classical.choose (hdual.2.2 b)).1
  have hΦ_inner : ∀ b (a : Fin n), ⟪Φ_inv b, vVec a⟫_ℝ = b a :=
    fun b => (Classical.choose_spec (hdual.2.2 b)).1.1
  have hΦ_sub_any : ∀ (z₁ z₂ : E n),
      ‖z₁ - z₂‖ ≤ (1 / (gammaUnif n * δ)) * ∑ a : Fin n, |⟪z₁ - z₂, vVec a⟫_ℝ| := fun z₁ z₂ =>
    hdual.2.1 (z₁ - z₂) (hspan_top.symm ▸ Submodule.mem_top)
  let z_star : E n := P0 (x_star - GN.p s₀)
  have hz_star_norm : ‖z_star‖ < 2 * δ :=
    lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _) (hx_dist s₀ hs₀)
  have hv_norm : ∀ a : Fin n, ‖vVec a‖ < 6 * δ := fun a =>
    lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _)
      (hSdiam (eE a).1 (Finset.mem_of_mem_erase (eE a).2) s₀ hs₀)
  let rhs : E n → Fin n → ℝ := fun z a =>
    (1 / 2 : ℝ) * ‖GN.p (eE a).1 - GN.p s₀‖ ^ 2 - ⟪G0.φ z, G0.φ (vVec a)⟫_ℝ
  let T : E n → E n := fun z => Φ_inv (rhs z)
  let rad : ℝ := (4 * (n : ℝ) * etaClear n / gammaUnif n) * δ
  have hrad_pos : 0 < rad := by
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have := etaClear_pos n hn; have := gammaUnif_pos n; have := hS.hδ; positivity
  have hrad_le : rad ≤ δ / 2 := by
    have h1 : etaClear n ≤ tauCocirc n * gammaUnif n / (200 * (n : ℝ)) := etaClear_le_ratio n
    have hτ1 : tauCocirc n ≤ 1 := tauCocirc_le_one n hn
    have hgu := gammaUnif_pos n
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2 : 4 * (n : ℝ) * etaClear n / gammaUnif n ≤ tauCocirc n / 50 := by
      calc 4 * (n : ℝ) * etaClear n / gammaUnif n
          ≤ 4 * (n : ℝ) * (tauCocirc n * gammaUnif n / (200 * (n : ℝ))) / gammaUnif n := by gcongr
        _ = tauCocirc n / 50 := by field_simp; ring
    have h3 : 4 * (n : ℝ) * etaClear n / gammaUnif n ≤ 1 / 2 := by linarith
    calc rad = (4 * (n : ℝ) * etaClear n / gammaUnif n) * δ := rfl
      _ ≤ (1 / 2 : ℝ) * δ := mul_le_mul_of_nonneg_right h3 hS.hδ.le
      _ = δ / 2 := by ring
  let BallZ : Set (E n) := Metric.closedBall z_star rad
  have hBallZ_norm : ∀ z ∈ BallZ, ‖z‖ < 3 * δ := by
    intro z hz
    have h1 : ‖z - z_star‖ ≤ rad := by simpa [BallZ, Metric.mem_closedBall, dist_eq_norm] using hz
    calc ‖z‖ = ‖(z - z_star) + z_star‖ := by abel_nf
      _ ≤ ‖z - z_star‖ + ‖z_star‖ := norm_add_le _ _
      _ < δ / 2 + 2 * δ := by linarith
      _ < 3 * δ := by linarith [hS.hδ]
  have hT_lip : ∀ z₁ ∈ BallZ, ∀ z₂ ∈ BallZ, ‖T z₁ - T z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hz₁_ball : z₁ ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hBallZ_norm z₁ hz₁, hS.hr₀]
    have hz₂_ball : z₂ ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hBallZ_norm z₂ hz₂, hS.hr₀]
    have hterm : ∀ a : Fin n, |⟪T z₁ - T z₂, vVec a⟫_ℝ| ≤ 216 * K ^ 2 * δ ^ 3 * ‖z₁ - z₂‖ := by
      intro a
      have ha_ball : vVec a ∈ Metric.ball (0 : E n) r₀ := by
        rw [Metric.mem_ball, dist_zero_right]; linarith [hv_norm a, hS.hr₀]
      rw [inner_sub_left, hΦ_inner, hΦ_inner]
      have hsub : rhs z₁ a - rhs z₂ a = -⟪G0.φ z₁ - G0.φ z₂, G0.φ (vVec a)⟫_ℝ := by
        simp only [rhs, inner_sub_left]; ring
      rw [hsub, abs_neg]
      have hKnn : 0 ≤ K := le_trans zero_le_one hS.hK
      calc |⟪G0.φ z₁ - G0.φ z₂, G0.φ (vVec a)⟫_ℝ|
          ≤ ‖G0.φ z₁ - G0.φ z₂‖ * ‖G0.φ (vVec a)‖ := abs_real_inner_le_norm _ _
        _ ≤ (K * (‖z₁‖ + ‖z₂‖) * ‖z₁ - z₂‖) * (K * ‖vVec a‖ ^ 2) :=
            mul_le_mul (G0.φ_lip z₁ hz₁_ball z₂ hz₂_ball) (G0.φ_bound _ ha_ball) (norm_nonneg _) (by positivity)
        _ ≤ (K * (6 * δ) * ‖z₁ - z₂‖) * (K * (6 * δ) ^ 2) := by
            have hsum6 : ‖z₁‖ + ‖z₂‖ ≤ 6 * δ := by linarith [hBallZ_norm z₁ hz₁, hBallZ_norm z₂ hz₂]
            have hva2 : ‖vVec a‖ ^ 2 ≤ (6 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hv_norm a).le 2
            have hδnn : 0 ≤ δ := hS.hδ.le
            exact mul_le_mul (by gcongr) (by gcongr) (by positivity) (by positivity)
        _ = 216 * K ^ 2 * δ ^ 3 * ‖z₁ - z₂‖ := by ring
    have hcoeff_lt : (n : ℝ) * 216 * K ^ 2 * δ ^ 2 / gammaUnif n ≤ 1 / 2 := by
      have h1 : (n : ℝ) * 216 * K ^ 2 * δ ^ 2 ≤ gammaUnif n / 2 := by
        have hnn : 0 ≤ (n : ℝ) * K ^ 2 * δ ^ 2 := by positivity
        linarith [hS.h3]
      exact (div_le_iff₀ (gammaUnif_pos n)).mpr (by linarith)
    calc ‖T z₁ - T z₂‖
        ≤ (1 / (gammaUnif n * δ)) * ∑ a : Fin n, |⟪T z₁ - T z₂, vVec a⟫_ℝ| := hΦ_sub_any _ _
      _ ≤ (1 / (gammaUnif n * δ)) * ∑ _a : Fin n, (216 * K ^ 2 * δ ^ 3 * ‖z₁ - z₂‖) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a)
            (by have := gammaUnif_pos n; have := hS.hδ; positivity)
      _ = ((n : ℝ) * 216 * K ^ 2 * δ ^ 2 / gammaUnif n) * ‖z₁ - z₂‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hne : δ ≠ 0 := hS.hδ.ne'
          field_simp
      _ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hcoeff_lt (norm_nonneg _)
  have hT_zstar : ‖T z_star - z_star‖ ≤ rad / 2 := by
    have hterm : ∀ a : Fin n, |⟪T z_star - z_star, vVec a⟫_ℝ| ≤ 2 * etaClear n * δ ^ 2 := by
      intro a
      have hx_repr := G0.repr x_star hxM (lt_trans (hx_dist s₀ hs₀) (by linarith [hS.hr₀]))
      have hpa_repr := G0.repr (GN.p (eE a).1) (GN.hpM _)
        (lt_trans (hSdiam (eE a).1 (Finset.mem_of_mem_erase (eE a).2) s₀ hs₀) (by linarith [hS.hr₀]))
      have hbis := localGraph_bisector_eq G0 z_star (vVec a)
      dsimp only at hbis
      rw [← hx_repr, ← hpa_repr] at hbis
      rw [inner_sub_left, hΦ_inner]
      have heq : rhs z_star a - ⟪z_star, vVec a⟫_ℝ =
          -((1 / 2 : ℝ) * (‖x_star - GN.p s₀‖ ^ 2 - ‖x_star - GN.p (eE a).1‖ ^ 2)) := by
        simp only [rhs]; linarith
      rw [heq, abs_neg]
      exact hx_near (eE a).1 (Finset.mem_of_mem_erase (eE a).2)
    calc ‖T z_star - z_star‖
        ≤ (1 / (gammaUnif n * δ)) * ∑ a : Fin n, |⟪T z_star - z_star, vVec a⟫_ℝ| := hΦ_sub_any _ _
      _ ≤ (1 / (gammaUnif n * δ)) * ∑ _a : Fin n, (2 * etaClear n * δ ^ 2) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm a)
            (by have := gammaUnif_pos n; have := hS.hδ; positivity)
      _ = rad / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [rad]
          have hne : δ ≠ 0 := hS.hδ.ne'
          have hgu : gammaUnif n ≠ 0 := (gammaUnif_pos n).ne'
          field_simp; ring
  have hmaps : ∀ z ∈ BallZ, T z ∈ BallZ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have hlip := hT_lip z hz z_star (Metric.mem_closedBall_self hrad_pos.le)
    calc ‖T z - z_star‖ = ‖(T z - T z_star) + (T z_star - z_star)‖ := by abel_nf
      _ ≤ ‖T z - T z_star‖ + ‖T z_star - z_star‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖z - z_star‖ + rad / 2 := add_le_add hlip hT_zstar
      _ ≤ rad := by linarith
  let Tsub : BallZ → BallZ := fun z => ⟨T z.1, hmaps z.1 z.2⟩
  have : Nonempty BallZ := ⟨⟨z_star, Metric.mem_closedBall_self hrad_pos.le⟩⟩
  have : CompleteSpace BallZ := Metric.isClosed_closedBall.completeSpace_coe
  have hcontr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) Tsub := by
    refine ⟨by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro z₁ z₂
    change ‖T z₁.1 - T z₂.1‖ ≤ (1 / 2 : ℝ) * ‖z₁.1 - z₂.1‖
    exact hT_lip z₁.1 z₁.2 z₂.1 z₂.2
  let fp := ContractingWith.fixedPoint Tsub hcontr
  have hfp_eq : T fp.1 = fp.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  have hfp_ball : fp.1 ∈ Metric.ball (0 : E n) r₀ := by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hBallZ_norm fp.1 fp.2, hS.hr₀]
  let xS : E m := GN.p s₀ + G0.L fp.1 + G0.φ fp.1
  refine ⟨xS, G0.mem_M fp.1 hfp_ball, ?_, ?_⟩
  · have hx_repr := G0.repr x_star hxM (lt_trans (hx_dist s₀ hs₀) (by linarith [hS.hr₀]))
    have hdsq : ‖xS - x_star‖ ^ 2 = ‖fp.1 - z_star‖ ^ 2 + ‖G0.φ fp.1 - G0.φ z_star‖ ^ 2 := by
      conv_lhs => rw [hx_repr]
      exact localGraph_dist_sq G0 fp.1 z_star
    have hz_ball : z_star ∈ Metric.ball (0 : E n) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [hS.hr₀]
    have hφlip : ‖G0.φ fp.1 - G0.φ z_star‖ ≤ ‖fp.1 - z_star‖ := by
      have h1 := G0.φ_lip fp.1 hfp_ball z_star hz_ball
      have hKsum : K * (‖fp.1‖ + ‖z_star‖) ≤ 1 := by
        have hsum5 : ‖fp.1‖ + ‖z_star‖ ≤ 16 * δ := by linarith [hBallZ_norm fp.1 fp.2]
        have hKnn : 0 ≤ K := le_trans zero_le_one hS.hK
        calc K * (‖fp.1‖ + ‖z_star‖) ≤ K * (16 * δ) := by gcongr
          _ ≤ 1 / 4 := hS.h1
          _ ≤ 1 := by norm_num
      calc ‖G0.φ fp.1 - G0.φ z_star‖ ≤ K * (‖fp.1‖ + ‖z_star‖) * ‖fp.1 - z_star‖ := h1
        _ ≤ 1 * ‖fp.1 - z_star‖ := mul_le_mul_of_nonneg_right hKsum (norm_nonneg _)
        _ = ‖fp.1 - z_star‖ := one_mul _
    have hfp_dist : ‖fp.1 - z_star‖ ≤ rad := by
      have h : fp.1 ∈ Metric.closedBall z_star rad := fp.2
      rwa [Metric.mem_closedBall, dist_eq_norm] at h
    have hxS_le : ‖xS - x_star‖ ≤ 2 * rad := by
      have h1 : ‖G0.φ fp.1 - G0.φ z_star‖ ^ 2 ≤ ‖fp.1 - z_star‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hφlip 2
      have h2 : ‖xS - x_star‖ ^ 2 ≤ (2 * ‖fp.1 - z_star‖) ^ 2 := by nlinarith
      have h3 : ‖xS - x_star‖ ≤ 2 * ‖fp.1 - z_star‖ := le_of_sq_le_sq h2 (by positivity)
      linarith
    calc ‖xS - x_star‖ ≤ 2 * rad := hxS_le
      _ = (8 * (n : ℝ) * etaClear n / gammaUnif n) * δ := by simp only [rad]; ring
  · intro s hs
    by_cases hss0 : s = s₀
    · subst hss0; rfl
    · have hsE : s ∈ S.erase s₀ := Finset.mem_erase.mpr ⟨hss0, hs⟩
      let a : Fin n := eE.symm ⟨s, hsE⟩
      have ha_val : (eE a).1 = s := by simp [a]
      have hps_repr := G0.repr (GN.p s) (GN.hpM s)
        (lt_trans (hSdiam s hs s₀ hs₀) (by linarith [hS.hr₀]))
      have hbis := localGraph_bisector_eq G0 fp.1 (q s)
      dsimp only at hbis
      rw [← hps_repr] at hbis
      have hinner : ⟪fp.1, q s⟫_ℝ = (1 / 2 : ℝ) * ‖GN.p s - GN.p s₀‖ ^ 2 - ⟪G0.φ fp.1, G0.φ (q s)⟫_ℝ := by
        have h1 := hΦ_inner (rhs fp.1) a
        rw [show Φ_inv (rhs fp.1) = T fp.1 from rfl, hfp_eq] at h1
        simpa only [vVec, rhs, ha_val] using h1
      have hzero : (1 / 2 : ℝ) * (‖xS - GN.p s₀‖ ^ 2 - ‖xS - GN.p s‖ ^ 2) = 0 := by
        rw [show xS = GN.p s₀ + G0.L fp.1 + G0.φ fp.1 from rfl, hbis, hinner]; ring
      nlinarith [norm_nonneg (xS - GN.p s), norm_nonneg (xS - GN.p s₀)]

lemma voronoiCell_outside_nonempty {n m : ℕ} (hn : 0 < n) {M : Set (E m)} {r₀ K δ : ℝ}
    (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (I : Finset (Fin GN.N)) (hIne : I.Nonempty) (hIcard : I.card ≤ n)
    (hne : (voronoiCell GN I).Nonempty) :
    (Finset.univ \ I).Nonempty := by
  classical
  rcases hIne with ⟨i₀, hi₀⟩
  rcases hne with ⟨x_ref, hx_ref⟩
  let G0 := G (GN.p i₀) (GN.hpM i₀)
  let P0 := G0.L.toContinuousLinearMap.adjoint
  let q : Fin GN.N → E n := fun j => P0 (GN.p j - GN.p i₀)
  let S_I : Submodule ℝ (E n) := Submodule.span ℝ {u | ∃ i ∈ I.erase i₀, u = q i}
  let W_I : Submodule ℝ (E n) := S_Iᗮ
  let u_ref : E n := W_I.starProjection (P0 (x_ref - GN.p i₀))
  obtain ⟨ψ, _, _, hψ_prop, _, _⟩ := curved_bisector_graph hn hS GN I i₀ hi₀ x_ref hx_ref
  have hdim_lt : Module.finrank ℝ S_I < n := by
    let imgs : Finset (E n) := (I.erase i₀).image q
    have hset : {u | ∃ i ∈ I.erase i₀, u = q i} = (imgs : Set (E n)) := by
      ext u; simp only [imgs, Finset.mem_coe, Finset.mem_image, Set.mem_setOf_eq, eq_comm]
    have h1 : Module.finrank ℝ S_I ≤ imgs.card := by
      rw [show S_I = Submodule.span ℝ (imgs : Set (E n)) from congrArg (Submodule.span ℝ) hset]
      simpa using finrank_span_le_card (imgs : Set (E n))
    have h2 : imgs.card ≤ (I.erase i₀).card := Finset.card_image_le
    have h3 : (I.erase i₀).card = I.card - 1 := Finset.card_erase_of_mem hi₀
    have h4 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
    omega
  have hW_pos : 0 < Module.finrank ℝ W_I := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S_I
    rw [finrank_euclideanSpace_fin] at hsum
    change 0 < Module.finrank ℝ S_Iᗮ
    omega
  have hW_nontriv : Nontrivial W_I := Module.nontrivial_of_finrank_pos hW_pos
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W_I)
  have hw₀_ne : (w₀.1 : E n) ≠ 0 := fun h => hw₀ (Subtype.ext h)
  let w : E n := ‖w₀.1‖⁻¹ • w₀.1
  have hw_mem : w ∈ W_I := W_I.smul_mem _ w₀.2
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  let u : E n := u_ref + (2.5 * δ) • w
  have hu_mem : u ∈ W_I := W_I.add_mem (Submodule.starProjection_apply_mem W_I _) (W_I.smul_mem _ hw_mem)
  have hu_dist : ‖u - u_ref‖ ≤ 3 * δ := by
    have h1 : u - u_ref = (2.5 * δ) • w := by simp only [u]; abel
    rw [h1, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (by linarith [hS.hδ])]
    linarith [hS.hδ]
  have ⟨_, _, hyM, hy_equi⟩ := hψ_prop u hu_mem hu_dist
  let y := GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u)
  obtain ⟨j, hj⟩ := GN.hcov y hyM
  have hu_norm : (4 / 3 : ℝ) * δ ≤ ‖u‖ := by
    have huref : ‖u_ref‖ < (7 / 6 : ℝ) * δ :=
      lt_of_le_of_lt (Submodule.norm_starProjection_apply_le W_I _)
        (lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _) (voronoiCell_dist_lt GN hx_ref hi₀))
    have h1 : ‖(2.5 * δ) • w‖ = 2.5 * δ := by
      rw [norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (by linarith [hS.hδ])]
    have htri : ‖(2.5 * δ) • w‖ ≤ ‖u‖ + ‖u_ref‖ := by
      have heq : (2.5 * δ) • w = u - u_ref := by simp only [u]; abel
      rw [heq]; exact norm_sub_le _ _
    linarith
  have hy_dist : (4 / 3 : ℝ) * δ ≤ ‖y - GN.p i₀‖ := by
    have h1 : ‖u‖ ≤ ‖u + ψ u‖ := by
      have horth : ⟪u, ψ u⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal S_I u).mp hu_mem (ψ u) (by
          -- ψ u ∈ S_I
          exact ‹∀ u, ψ u ∈ S_I› u)
      have hsq : ‖u + ψ u‖ ^ 2 = ‖u‖ ^ 2 + ‖ψ u‖ ^ 2 := by
        rw [norm_add_sq_real, horth]; ring
      nlinarith [norm_nonneg u, norm_nonneg (u + ψ u)]
    have h2 : ‖u + ψ u‖ ≤ ‖y - GN.p i₀‖ := by
      have hsq := localGraph_dist_sq G0 (u + ψ u) 0
      simp only [map_zero, add_zero, G0.φ_zero, sub_zero] at hsq
      nlinarith [norm_nonneg (u + ψ u), norm_nonneg (y - GN.p i₀)]
    linarith
  refine ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, ?_⟩⟩
  intro hjI
  have heq := hy_equi j hjI
  linarith [hS.hδ]

private lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace β]
    (s : Finset α) (hs : s.Nonempty) (f : α → β → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x => s.sup' hs (fun a => f a x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have heq : (fun x => (Finset.cons a t ha).sup' ⟨a, Finset.mem_cons_self a t⟩ (fun b => f b x)) =
        (fun x => f a x ⊔ t.sup' ht (fun b => f b x)) := by
      ext x; exact Finset.sup'_cons ht (f := fun b => f b x)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).sup (ih (fun b hb => hf b (Finset.mem_cons.mpr (Or.inr hb))))

/-- Helper: from a minimum-norm point c₀ in conv(W_I-projections of Jact) with ‖c₀‖ ≥ ρ*δ,
    construct unit descent vector w ∈ W_I with ⟪w, q j⟫ ≤ -ρ*δ for all j ∈ Jact. -/
private lemma voronoiCell_descent_vec {n : ℕ} (S_I : Submodule ℝ (E n))
    {α : Type*} (Jact : Finset α) (q : α → E n)
    (ρ δ : ℝ) (hρδ : 0 < ρ * δ) (c₀ : E n)
    (hc₀C : c₀ ∈ convexHull ℝ ((Jact.image (fun j => S_Iᗮ.starProjection (q j))) : Set (E n)))
    (hc₀_min : IsMinOn norm (convexHull ℝ ((Jact.image (fun j => S_Iᗮ.starProjection (q j))) : Set (E n))) c₀)
    (hc₀_ge : ρ * δ ≤ ‖c₀‖) :
    ∃ w ∈ S_Iᗮ, ‖w‖ = 1 ∧ ∀ j ∈ Jact, ⟪w, q j⟫_ℝ ≤ -ρ * δ := by
  let W_I := S_Iᗮ
  let v_proj : α → E n := fun j => W_I.starProjection (q j)
  let C : Set (E n) := convexHull ℝ ((Jact.image v_proj) : Set (E n))
  have hC_sub_W : C ⊆ (W_I : Set (E n)) := by
    apply convexHull_min _ W_I.convex
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, _, rfl⟩
    exact Submodule.starProjection_apply_mem W_I _
  have hc₀_pos : 0 < ‖c₀‖ := lt_of_lt_of_le hρδ hc₀_ge
  let w : E n := -(‖c₀‖⁻¹ • c₀)
  have hw_mem : w ∈ W_I := W_I.neg_mem (W_I.smul_mem _ (hC_sub_W hc₀C))
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc₀_pos.ne']
  refine ⟨w, hw_mem, hw_norm, fun j hj => ?_⟩
  have hvjC : v_proj j ∈ C :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj))
  have hconv : Convex ℝ C := convex_convexHull ℝ _
  have hdot_ge : ‖c₀‖ ^ 2 ≤ ⟪c₀, v_proj j⟫_ℝ := by
    by_contra hlt
    push Not at hlt
    let diff := ‖c₀‖ ^ 2 - ⟪c₀, v_proj j⟫_ℝ
    have hdiff_pos : 0 < diff := sub_pos.mpr hlt
    let D2 := ‖v_proj j - c₀‖ ^ 2 + 1
    have hD2_pos : 0 < D2 := by positivity
    let t := min (1 / 2) (diff / D2)
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have hmem : (1 - t) • c₀ + t • v_proj j ∈ C := hconv hc₀C hvjC (by linarith) ht0.le (by ring)
    have hle := hc₀_min hmem
    have hsq : ‖c₀‖ ^ 2 ≤ ‖(1 - t) • c₀ + t • v_proj j‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hexp : (1 - t) • c₀ + t • v_proj j = c₀ + t • (v_proj j - c₀) := by module
    rw [hexp, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le,
      inner_sub_right, real_inner_self_eq_norm_sq] at hsq
    have htd : t * D2 ≤ diff := by
      have : t ≤ diff / D2 := min_le_right _ _
      calc t * D2 ≤ (diff / D2) * D2 := mul_le_mul_of_nonneg_right this hD2_pos.le
        _ = diff := div_mul_cancel₀ _ hD2_pos.ne'
    have hsq_lt : 2 * t * (⟪c₀, v_proj j⟫_ℝ - ‖c₀‖ ^ 2) + t ^ 2 * ‖v_proj j - c₀‖ ^ 2 < 0 := by
      have : t * ‖v_proj j - c₀‖ ^ 2 < diff := by nlinarith [sq_nonneg ‖v_proj j - c₀‖]
      nlinarith [sq_nonneg ‖v_proj j - c₀‖]
    linarith
  have hproj_eq : ⟪w, q j⟫_ℝ = ⟪w, v_proj j⟫_ℝ := by
    have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := S_I) (q j)
    have horth : ⟪w, S_I.starProjection (q j)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal S_I w).mp hw_mem _ (Submodule.starProjection_apply_mem S_I _)
    conv_lhs => rw [← hdecomp]
    rw [inner_add_right, horth, zero_add]
  rw [hproj_eq]
  simp only [w, inner_neg_left, real_inner_smul_left]
  have hdiv : ‖c₀‖ ≤ ‖c₀‖⁻¹ * ⟪c₀, v_proj j⟫_ℝ := by
    rw [inv_mul_eq_div, le_div_iff₀ hc₀_pos]
    nlinarith
  rw [neg_mul]; linarith

/-- Case 1 of positive clearance: if closest point c₀ to 0 in conv(W_I-projections of Jact) has
    ‖c₀‖ ≥ (gammaUnif n / (2n)) * δ, then moving along -c₀/‖c₀‖ strictly decreases F, contradicting minimality. -/
private lemma voronoiCell_clearance_descent {n m : ℕ} (hn : 0 < n) {M : Set (E m)}
    {r₀ K δ : ℝ} (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (I : Finset (Fin GN.N)) (i₀ : Fin GN.N) (hi₀ : i₀ ∈ I)
    (hJout_ne : (Finset.univ \ I).Nonempty)
    (x_star : E m) (hx_star : x_star ∈ voronoiCell GN I)
    (hx_min : IsMinOn (fun x => (Finset.univ \ I).sup' hJout_ne
      (fun j => (1 / 2 : ℝ) * (‖x - GN.p i₀‖ ^ 2 - ‖x - GN.p j‖ ^ 2))) (voronoiCell GN I) x_star)
    (hclear : -etaClear n * δ ^ 2 < (Finset.univ \ I).sup' hJout_ne
      (fun j => (1 / 2 : ℝ) * (‖x_star - GN.p i₀‖ ^ 2 - ‖x_star - GN.p j‖ ^ 2)))
    (c₀ : E n)
    (hc₀C : c₀ ∈ convexHull ℝ (((Finset.univ \ I).filter (fun j =>
      (Finset.univ \ I).sup' hJout_ne (fun k => (1 / 2 : ℝ) * (‖x_star - GN.p i₀‖ ^ 2 - ‖x_star - GN.p k‖ ^ 2)) -
      etaClear n * δ ^ 2 ≤ (1 / 2 : ℝ) * (‖x_star - GN.p i₀‖ ^ 2 - ‖x_star - GN.p j‖ ^ 2))).image
        (fun j => (Submodule.span ℝ {u | ∃ i ∈ I.erase i₀, u =
          (G (GN.p i₀) (GN.hpM i₀)).L.toContinuousLinearMap.adjoint (GN.p i - GN.p i₀)})ᗮ.starProjection
            ((G (GN.p i₀) (GN.hpM i₀)).L.toContinuousLinearMap.adjoint (GN.p j - GN.p i₀))) : Set (E n)))
    (hc₀_min : IsMinOn norm (convexHull ℝ (((Finset.univ \ I).filter (fun j =>
      (Finset.univ \ I).sup' hJout_ne (fun k => (1 / 2 : ℝ) * (‖x_star - GN.p i₀‖ ^ 2 - ‖x_star - GN.p k‖ ^ 2)) -
      etaClear n * δ ^ 2 ≤ (1 / 2 : ℝ) * (‖x_star - GN.p i₀‖ ^ 2 - ‖x_star - GN.p j‖ ^ 2))).image
        (fun j => (Submodule.span ℝ {u | ∃ i ∈ I.erase i₀, u =
          (G (GN.p i₀) (GN.hpM i₀)).L.toContinuousLinearMap.adjoint (GN.p i - GN.p i₀)})ᗮ.starProjection
            ((G (GN.p i₀) (GN.hpM i₀)).L.toContinuousLinearMap.adjoint (GN.p j - GN.p i₀))) : Set (E n))) c₀)
    (hc₀_ge : (gammaUnif n / (2 * (n : ℝ))) * δ ≤ ‖c₀‖) : False := by
  classical
  let Jout := Finset.univ \ I
  let g : Fin GN.N → E m → ℝ := fun j x => (1 / 2 : ℝ) * (‖x - GN.p i₀‖ ^ 2 - ‖x - GN.p j‖ ^ 2)
  let F : E m → ℝ := fun x => Jout.sup' hJout_ne (fun j => g j x)
  let m_star : ℝ := F x_star
  have hm_le0 : m_star ≤ 0 := by
    rw [show m_star = Jout.sup' hJout_ne (fun j => g j x_star) from rfl, Finset.sup'_le_iff]
    intro j _
    have hle := hx_star.2 i₀ hi₀ j
    have hsq : ‖x_star - GN.p i₀‖ ^ 2 ≤ ‖x_star - GN.p j‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    dsimp only [g]; linarith only [hsq]
  let Jact : Finset (Fin GN.N) := Jout.filter (fun j => m_star - etaClear n * δ ^ 2 ≤ g j x_star)
  let G0 := G (GN.p i₀) (GN.hpM i₀)
  let P0 := G0.L.toContinuousLinearMap.adjoint
  let q : Fin GN.N → E n := fun j => P0 (GN.p j - GN.p i₀)
  let S_I : Submodule ℝ (E n) := Submodule.span ℝ {u | ∃ i ∈ I.erase i₀, u = q i}
  let W_I : Submodule ℝ (E n) := S_Iᗮ
  let u_star : E n := W_I.starProjection (P0 (x_star - GN.p i₀))
  obtain ⟨ψ, _, _, hψ_prop, hψ_lip, hψ_repr⟩ :=
    curved_bisector_graph hn hS GN I i₀ hi₀ x_star hx_star
  let ρ : ℝ := gammaUnif n / (2 * (n : ℝ))
  have hρ_pos : 0 < ρ := by have := gammaUnif_pos n; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity
  obtain ⟨w, hw_mem, hw_norm, hw_inner⟩ :=
    voronoiCell_descent_vec S_I Jact q ρ δ (mul_pos hρ_pos hS.hδ) c₀ hc₀C hc₀_min hc₀_ge
  let t : ℝ := (etaClear n / 20) * δ
  have ht_pos : 0 < t := mul_pos (div_pos (etaClear_pos n hn) (by norm_num)) hS.hδ
  have ht_le : t ≤ δ / 80 := by dsimp only [t]; nlinarith [etaClear_le_quarter n, hS.hδ]
  let u_new : E n := u_star + t • w
  have hu_new_mem : u_new ∈ W_I :=
    W_I.add_mem (Submodule.starProjection_apply_mem W_I _) (W_I.smul_mem _ hw_mem)
  have hu_new_dist : ‖u_new - u_star‖ ≤ 3 * δ := by
    have : u_new - u_star = t • w := by simp only [u_new]; abel
    rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg ht_pos.le]; linarith [hS.hδ]
  have hu_star_dist : ‖u_star - u_star‖ ≤ 3 * δ := by rw [sub_self, norm_zero]; linarith [hS.hδ]
  have ⟨_, hnorm9, hyM, hy_equi⟩ := hψ_prop u_new hu_new_mem hu_new_dist
  let y_new : E m := GN.p i₀ + G0.L (u_new + ψ u_new) + G0.φ (u_new + ψ u_new)
  have hψ_diff : ‖ψ u_new - ψ u_star‖ ≤
      2 * ((n : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n) * t := by
    have h1 := hψ_lip u_new hu_new_mem hu_new_dist u_star (Submodule.starProjection_apply_mem W_I _)
      hu_star_dist
    have h2 : ‖u_new - u_star‖ = t := by
      have : u_new - u_star = t • w := by simp only [u_new]; abel
      rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg ht_pos.le]
    rwa [h2] at h1
  have hx_star_eq : x_star = GN.p i₀ + G0.L (u_star + ψ u_star) + G0.φ (u_star + ψ u_star) :=
    (hψ_repr x_star hx_star).2.2
  have hnorm_star : ‖u_star + ψ u_star‖ < 9 * δ :=
    (hψ_prop u_star (Submodule.starProjection_apply_mem W_I _) hu_star_dist).2.1
  have hL1 : 2 * ((n : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n) ≤ 1 := by
    have hnn : 0 ≤ (n : ℝ) * K ^ 2 * δ ^ 2 := by positivity
    rw [← mul_div_assoc, div_le_iff₀ (gammaUnif_pos n)]
    linarith [hS.h3]
  have hdz : ‖(u_new + ψ u_new) - (u_star + ψ u_star)‖ ≤ 2 * t := by
    have heq : (u_new + ψ u_new) - (u_star + ψ u_star) = (u_new - u_star) + (ψ u_new - ψ u_star) := by abel
    have hu_d : ‖u_new - u_star‖ = t := by
      have : u_new - u_star = t • w := by simp only [u_new]; abel
      rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg ht_pos.le]
    rw [heq]
    calc ‖(u_new - u_star) + (ψ u_new - ψ u_star)‖
        ≤ ‖u_new - u_star‖ + ‖ψ u_new - ψ u_star‖ := norm_add_le _ _
      _ ≤ t + 1 * t := by nlinarith
      _ = 2 * t := by ring
  have hF_lt : F y_new < m_star := by
    rw [show F y_new = Jout.sup' hJout_ne (fun j => g j y_new) from rfl, Finset.sup'_lt_iff]
    intro j hj
    by_cases hj_far : 6 * δ ≤ ‖GN.p j - GN.p i₀‖
    · have hy_i0 : ‖y_new - GN.p i₀‖ < 2 * δ := by
        have hz_star_n : ‖u_star + ψ u_star‖ < (7 / 6 : ℝ) * δ := by
          have h1 := (hψ_repr x_star hx_star).2.1
          have hdecomp : u_star + ψ u_star = P0 (x_star - GN.p i₀) := by
            rw [← h1, add_comm]
            exact Submodule.starProjection_add_starProjection_orthogonal (K := S_I) (P0 (x_star - GN.p i₀))
          rw [hdecomp]
          exact lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _) (voronoiCell_dist_lt GN hx_star hi₀)
        have hz_new : ‖u_new + ψ u_new‖ < (3 / 2 : ℝ) * δ := by
          calc ‖u_new + ψ u_new‖ = ‖((u_new + ψ u_new) - (u_star + ψ u_star)) + (u_star + ψ u_star)‖ := by abel_nf
            _ ≤ ‖(u_new + ψ u_new) - (u_star + ψ u_star)‖ + ‖u_star + ψ u_star‖ := norm_add_le _ _
            _ < 2 * (δ / 80) + (7 / 6 : ℝ) * δ := by linarith
            _ < (3 / 2 : ℝ) * δ := by linarith [hS.hδ]
        have hφ_new : ‖G0.φ (u_new + ψ u_new)‖ ≤ (1 / 4 : ℝ) * ‖u_new + ψ u_new‖ := by
          have hball : u_new + ψ u_new ∈ Metric.ball (0 : E n) r₀ := by
            rw [Metric.mem_ball, dist_zero_right]; linarith [hS.hr₀, hS.hδ]
          have hK1 : K * ‖u_new + ψ u_new‖ ≤ 1 / 4 := by
            have hKnn : 0 ≤ K := le_trans zero_le_one hS.hK
            calc K * ‖u_new + ψ u_new‖ ≤ K * (16 * δ) := by gcongr; linarith
              _ ≤ 1 / 4 := hS.h1
          calc ‖G0.φ (u_new + ψ u_new)‖ ≤ K * ‖u_new + ψ u_new‖ ^ 2 := G0.φ_bound _ hball
            _ = (K * ‖u_new + ψ u_new‖) * ‖u_new + ψ u_new‖ := by ring
            _ ≤ (1 / 4 : ℝ) * ‖u_new + ψ u_new‖ := mul_le_mul_of_nonneg_right hK1 (norm_nonneg _)
        have hsq := localGraph_dist_sq G0 (u_new + ψ u_new) 0
        simp only [map_zero, add_zero, G0.φ_zero, sub_zero] at hsq
        change ‖y_new - GN.p i₀‖ ^ 2 = ‖u_new + ψ u_new‖ ^ 2 + ‖G0.φ (u_new + ψ u_new)‖ ^ 2 at hsq
        have hsq1 : ‖u_new + ψ u_new‖ ^ 2 < ((3 / 2 : ℝ) * δ) ^ 2 :=
          pow_lt_pow_left₀ hz_new (norm_nonneg _) (by norm_num)
        have hsq2 : ‖G0.φ (u_new + ψ u_new)‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖u_new + ψ u_new‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hφ_new 2
        have hsq3 : ‖y_new - GN.p i₀‖ ^ 2 < (2 * δ) ^ 2 := by
          have h16 : ((1 / 4 : ℝ) * ‖u_new + ψ u_new‖) ^ 2 = (1 / 16 : ℝ) * ‖u_new + ψ u_new‖ ^ 2 := by ring
          have h94 : ((3 / 2 : ℝ) * δ) ^ 2 = (9 / 4 : ℝ) * δ ^ 2 := by ring
          have h4 : (2 * δ) ^ 2 = 4 * δ ^ 2 := by ring
          linarith only [hsq, hsq1, hsq2, h16, h94, h4, sq_pos_of_pos hS.hδ]
        exact lt_of_pow_lt_pow_left₀ 2 (by linarith only [hS.hδ]) hsq3
      have hy_j : 4 * δ < ‖y_new - GN.p j‖ := by
        have htri : ‖GN.p j - GN.p i₀‖ ≤ ‖y_new - GN.p i₀‖ + ‖y_new - GN.p j‖ := by
          have heq : GN.p j - GN.p i₀ = (y_new - GN.p i₀) - (y_new - GN.p j) := by abel
          rw [heq]; exact norm_sub_le _ _
        linarith only [htri, hj_far, hy_i0]
      have hg_neg : g j y_new < -6 * δ ^ 2 := by
        dsimp only [g]
        have h1 : ‖y_new - GN.p i₀‖ ^ 2 < (2 * δ) ^ 2 := pow_lt_pow_left₀ hy_i0 (norm_nonneg _) (by norm_num)
        have h2 : (4 * δ) ^ 2 < ‖y_new - GN.p j‖ ^ 2 :=
          pow_lt_pow_left₀ hy_j (by linarith only [hS.hδ]) (by norm_num)
        have h4 : (2 * δ) ^ 2 = 4 * δ ^ 2 := by ring
        have h16 : (4 * δ) ^ 2 = 16 * δ ^ 2 := by ring
        linarith only [h1, h2, h4, h16]
      have hηq := etaClear_le_quarter n
      have hηd : -etaClear n * δ ^ 2 ≥ -(1 / 4 : ℝ) * δ ^ 2 := by nlinarith only [hηq, sq_pos_of_pos hS.hδ]
      linarith only [hg_neg, hηd, hclear, sq_pos_of_pos hS.hδ]
    · push Not at hj_far
      have hqj_norm : ‖q j‖ < 6 * δ := lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _) hj_far
      have hpj_repr := G0.repr (GN.p j) (GN.hpM j) (lt_trans hj_far (by linarith [hS.hr₀, hS.hδ]))
      have hbis_new := localGraph_bisector_eq G0 (u_new + ψ u_new) (q j)
      have hbis_star := localGraph_bisector_eq G0 (u_star + ψ u_star) (q j)
      dsimp only at hbis_new hbis_star
      rw [← hpj_repr] at hbis_new hbis_star
      rw [← hx_star_eq] at hbis_star
      have hg_diff : g j y_new - g j x_star =
          t * ⟪w, q j⟫_ℝ + ⟪ψ u_new - ψ u_star, q j⟫_ℝ +
            ⟪G0.φ (u_new + ψ u_new) - G0.φ (u_star + ψ u_star), G0.φ (q j)⟫_ℝ := by
        have h1 : g j y_new = ⟪u_new + ψ u_new, q j⟫_ℝ + ⟪G0.φ (u_new + ψ u_new), G0.φ (q j)⟫_ℝ -
            (1 / 2 : ℝ) * ‖GN.p j - GN.p i₀‖ ^ 2 := hbis_new
        have h2 : g j x_star = ⟪u_star + ψ u_star, q j⟫_ℝ + ⟪G0.φ (u_star + ψ u_star), G0.φ (q j)⟫_ℝ -
            (1 / 2 : ℝ) * ‖GN.p j - GN.p i₀‖ ^ 2 := hbis_star
        rw [h1, h2, inner_add_left, inner_add_left, inner_sub_left, inner_sub_left]
        have hu_eq : u_new = u_star + t • w := rfl
        rw [hu_eq, inner_add_left, real_inner_smul_left]
        ring
      have herr : |⟪ψ u_new - ψ u_star, q j⟫_ℝ +
          ⟪G0.φ (u_new + ψ u_new) - G0.φ (u_star + ψ u_star), G0.φ (q j)⟫_ℝ| ≤
          (ρ / 4) * δ * t := by
        have hKnn : 0 ≤ K := le_trans zero_le_one hS.hK
        have hgu := gammaUnif_pos n
        have h1 : |⟪ψ u_new - ψ u_star, q j⟫_ℝ| ≤
            ((n : ℝ) * 1944 * K ^ 2 * δ ^ 2 / gammaUnif n) * δ * t := by
          calc |⟪ψ u_new - ψ u_star, q j⟫_ℝ|
              ≤ ‖ψ u_new - ψ u_star‖ * ‖q j‖ := abs_real_inner_le_norm _ _
            _ ≤ (2 * ((n : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n) * t) * (6 * δ) :=
                mul_le_mul hψ_diff hqj_norm.le (norm_nonneg _) (by positivity)
            _ = ((n : ℝ) * 1944 * K ^ 2 * δ ^ 2 / gammaUnif n) * δ * t := by ring
        have h2 : |⟪G0.φ (u_new + ψ u_new) - G0.φ (u_star + ψ u_star), G0.φ (q j)⟫_ℝ| ≤
            (1296 * K ^ 2 * δ ^ 2) * δ * t := by
          have hb1 : u_new + ψ u_new ∈ Metric.ball (0 : E n) r₀ := by
            rw [Metric.mem_ball, dist_zero_right]; linarith [hS.hr₀, hS.hδ]
          have hb2 : u_star + ψ u_star ∈ Metric.ball (0 : E n) r₀ := by
            rw [Metric.mem_ball, dist_zero_right]; linarith [hS.hr₀, hS.hδ]
          have hbq : q j ∈ Metric.ball (0 : E n) r₀ := by
            rw [Metric.mem_ball, dist_zero_right]; linarith [hS.hr₀, hS.hδ]
          calc |⟪G0.φ (u_new + ψ u_new) - G0.φ (u_star + ψ u_star), G0.φ (q j)⟫_ℝ|
              ≤ ‖G0.φ (u_new + ψ u_new) - G0.φ (u_star + ψ u_star)‖ * ‖G0.φ (q j)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ (K * (‖u_new + ψ u_new‖ + ‖u_star + ψ u_star‖) *
                  ‖(u_new + ψ u_new) - (u_star + ψ u_star)‖) * (K * ‖q j‖ ^ 2) :=
                mul_le_mul (G0.φ_lip _ hb1 _ hb2) (G0.φ_bound _ hbq) (norm_nonneg _) (by positivity)
            _ ≤ (K * (18 * δ) * (2 * t)) * (K * (6 * δ) ^ 2) := by
                have hsum18 : ‖u_new + ψ u_new‖ + ‖u_star + ψ u_star‖ ≤ 18 * δ := by linarith
                have hqj2 : ‖q j‖ ^ 2 ≤ (6 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqj_norm.le 2
                have hδnn : 0 ≤ δ := hS.hδ.le
                exact mul_le_mul (by gcongr) (by gcongr) (by positivity) (by positivity)
            _ = (1296 * K ^ 2 * δ ^ 2) * δ * t := by ring
        have hgu_le1 : gammaUnif n ≤ 1 := by
          have h1 := gammaUnif_le_gammaSeq_half n hn
          linarith [gammaSeq_le_one n]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        have h1296 : 1296 * K ^ 2 * δ ^ 2 ≤ (n : ℝ) * 1296 * K ^ 2 * δ ^ 2 / gammaUnif n := by
          rw [le_div_iff₀ hgu]
          have hnn : 0 ≤ K ^ 2 * δ ^ 2 := by positivity
          nlinarith only [hgu_le1, hn1, hnn]
        have hsum_le : (n : ℝ) * 1944 * K ^ 2 * δ ^ 2 / gammaUnif n + 1296 * K ^ 2 * δ ^ 2 ≤ ρ / 4 := by
          have hρ4 : ρ / 4 = gammaUnif n / (8 * (n : ℝ)) := by simp only [ρ]; ring
          rw [hρ4]
          have hnn : 0 ≤ (n : ℝ) * K ^ 2 * δ ^ 2 / gammaUnif n := by positivity
          have h6 := hS.h6
          have h3240 : (n : ℝ) * 1944 * K ^ 2 * δ ^ 2 / gammaUnif n +
              (n : ℝ) * 1296 * K ^ 2 * δ ^ 2 / gammaUnif n =
              3240 * ((n : ℝ) * K ^ 2 * δ ^ 2 / gammaUnif n) := by ring
          have h100k : (n : ℝ) * 100000 * K ^ 2 * δ ^ 2 / gammaUnif n =
              100000 * ((n : ℝ) * K ^ 2 * δ ^ 2 / gammaUnif n) := by ring
          linarith only [h1296, hnn, h6, h3240, h100k]
        calc |⟪ψ u_new - ψ u_star, q j⟫_ℝ +
              ⟪G0.φ (u_new + ψ u_new) - G0.φ (u_star + ψ u_star), G0.φ (q j)⟫_ℝ|
            ≤ |⟪ψ u_new - ψ u_star, q j⟫_ℝ| +
              |⟪G0.φ (u_new + ψ u_new) - G0.φ (u_star + ψ u_star), G0.φ (q j)⟫_ℝ| := abs_add_le _ _
          _ ≤ ((n : ℝ) * 1944 * K ^ 2 * δ ^ 2 / gammaUnif n + 1296 * K ^ 2 * δ ^ 2) * δ * t := by
              linarith only [h1, h2]
          _ ≤ (ρ / 4) * δ * t := by nlinarith only [hsum_le, mul_pos hS.hδ ht_pos]
      have herr_up : ⟪ψ u_new - ψ u_star, q j⟫_ℝ +
          ⟪G0.φ (u_new + ψ u_new) - G0.φ (u_star + ψ u_star), G0.φ (q j)⟫_ℝ ≤ (ρ / 4) * δ * t :=
        (abs_le.mp herr).2
      by_cases hj_act : j ∈ Jact
      · have hgj_le : g j x_star ≤ m_star := Finset.le_sup' (fun k => g k x_star) hj
        have hwq := hw_inner j hj_act
        have hmul : t * ⟪w, q j⟫_ℝ ≤ t * (-ρ * δ) := mul_le_mul_of_nonneg_left hwq ht_pos.le
        have hneg : t * (-ρ * δ) = -(ρ * δ * t) := by ring
        have hpos3 : 0 < ρ * δ * t := mul_pos (mul_pos hρ_pos hS.hδ) ht_pos
        linarith only [hg_diff, herr_up, hgj_le, hmul, hneg, hpos3]
      · have hgj_lt : g j x_star < m_star - etaClear n * δ ^ 2 := by
          have hnot := Finset.mem_filter.not.mp hj_act
          push Not at hnot
          exact hnot hj
        have hwq_le : ⟪w, q j⟫_ℝ ≤ 6 * δ := by
          calc ⟪w, q j⟫_ℝ ≤ |⟪w, q j⟫_ℝ| := le_abs_self _
            _ ≤ ‖w‖ * ‖q j‖ := abs_real_inner_le_norm _ _
            _ = ‖q j‖ := by rw [hw_norm, one_mul]
            _ ≤ 6 * δ := hqj_norm.le
        have hρ_le1 : ρ ≤ 1 := by
          have h1 := gammaUnif_le_gammaSeq_half n hn
          have h2 := gammaSeq_le_one n
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
          simp only [ρ]
          rw [div_le_one (by linarith only [hn1])]
          linarith only [h1, h2, hn1]
        have hinc : t * ⟪w, q j⟫_ℝ + (ρ / 4) * δ * t < etaClear n * δ ^ 2 := by
          have h1 : t * ⟪w, q j⟫_ℝ ≤ t * (6 * δ) := mul_le_mul_of_nonneg_left hwq_le ht_pos.le
          have h2 : (ρ / 4) * δ * t ≤ (1 / 4 : ℝ) * δ * t := by nlinarith only [hρ_le1, mul_pos hS.hδ ht_pos]
          have h3 : (6 + 1 / 4 : ℝ) * δ * t = (25 / 80 : ℝ) * etaClear n * δ ^ 2 := by
            simp only [t]; ring
          have h4 : 0 < etaClear n * δ ^ 2 := mul_pos (etaClear_pos n hn) (sq_pos_of_pos hS.hδ)
          linarith only [h1, h2, h3, h4]
        linarith only [hg_diff, herr_up, hgj_lt, hinc]
  have hy_cell : y_new ∈ voronoiCell GN I := by
    refine ⟨hyM, fun i hi j => ?_⟩
    rw [hy_equi i hi]
    by_cases hjI : j ∈ I
    · rw [hy_equi j hjI]
    · have hjout : j ∈ Jout := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjI⟩
      have hgj : g j y_new ≤ 0 := le_trans (Finset.le_sup' (fun k => g k y_new) hjout) (le_trans hF_lt.le hm_le0)
      dsimp only [g] at hgj
      nlinarith [norm_nonneg (y_new - GN.p i₀), norm_nonneg (y_new - GN.p j)]
  exact not_lt_of_ge (hx_min hy_cell) hF_lt

/-- Subcase 2b of positive clearance: |I ∪ J₀| = n + 2 contradicts non-cocircularity of GN. -/
private lemma voronoiCell_clearance_cocirc {n m : ℕ} (hn : 0 < n) {M : Set (E m)}
    {r₀ K δ : ℝ} (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (I : Finset (Fin GN.N)) (i₀ : Fin GN.N) (hi₀ : i₀ ∈ I)
    (hJout_ne : (Finset.univ \ I).Nonempty)
    (x_star : E m) (hx_star : x_star ∈ voronoiCell GN I)
    (hclear : -etaClear n * δ ^ 2 < (Finset.univ \ I).sup' hJout_ne
      (fun j => (1 / 2 : ℝ) * (‖x_star - GN.p i₀‖ ^ 2 - ‖x_star - GN.p j‖ ^ 2)))
    (J₀ : Finset (Fin GN.N))
    (hJ₀_sub : J₀ ⊆ (Finset.univ \ I).filter (fun j =>
      (Finset.univ \ I).sup' hJout_ne (fun k => (1 / 2 : ℝ) * (‖x_star - GN.p i₀‖ ^ 2 - ‖x_star - GN.p k‖ ^ 2)) -
      etaClear n * δ ^ 2 ≤ (1 / 2 : ℝ) * (‖x_star - GN.p i₀‖ ^ 2 - ‖x_star - GN.p j‖ ^ 2)))
    (hT_eq : (I ∪ J₀).card = n + 2)
    (hT_dist : ∀ s ∈ I ∪ J₀, ‖x_star - GN.p s‖ < 2 * δ)
    (hT_diam : ∀ a ∈ I ∪ J₀, ∀ b ∈ I ∪ J₀, ‖GN.p a - GN.p b‖ < 6 * δ) : False := by
  classical
  let Jout := Finset.univ \ I
  let g : Fin GN.N → E m → ℝ := fun j x => (1 / 2 : ℝ) * (‖x - GN.p i₀‖ ^ 2 - ‖x - GN.p j‖ ^ 2)
  let m_star : ℝ := Jout.sup' hJout_ne (fun j => g j x_star)
  have hm_le0 : m_star ≤ 0 := by
    rw [show m_star = Jout.sup' hJout_ne (fun j => g j x_star) from rfl, Finset.sup'_le_iff]
    intro j _
    have hle := hx_star.2 i₀ hi₀ j
    have hsq : ‖x_star - GN.p i₀‖ ^ 2 ≤ ‖x_star - GN.p j‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    dsimp only [g]; linarith
  let T := I ∪ J₀
  have hTne : T.Nonempty := Finset.card_pos.mp (by change 0 < (I ∪ J₀).card; omega)
  let kmax := T.max' hTne
  have hkmaxT : kmax ∈ T := Finset.max'_mem T hTne
  let S := T.erase kmax
  have hScard : S.card = n + 1 := by
    change (T.erase kmax).card = n + 1
    rw [Finset.card_erase_of_mem hkmaxT]
    change (I ∪ J₀).card - 1 = n + 1; omega
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hSne with ⟨s₀, hs₀⟩
  have hx_near_s0_tight : ∀ s ∈ T, |(1 / 2 : ℝ) * (‖x_star - GN.p s₀‖ ^ 2 - ‖x_star - GN.p s‖ ^ 2)| ≤
      2 * etaClear n * δ ^ 2 := by
    intro s hs
    have hbounds : ∀ t ∈ T, -2 * etaClear n * δ ^ 2 ≤ g t x_star ∧ g t x_star ≤ 0 := by
      intro t ht
      rcases Finset.mem_union.mp ht with htI | htJ
      · have h0 : g t x_star = 0 := by
          simp only [g, voronoiCell_equidistant GN hx_star hi₀ htI, sub_self, mul_zero]
        rw [h0]
        exact ⟨by have := etaClear_pos n hn; nlinarith [sq_pos_of_pos hS.hδ], le_rfl⟩
      · have hjact := hJ₀_sub htJ
        have h1 := (Finset.mem_filter.mp hjact).2
        have h2 := le_trans (Finset.le_sup' (fun k => g k x_star) (Finset.mem_filter.mp hjact).1) hm_le0
        exact ⟨by dsimp only [g]; linarith only [h1, hclear], h2⟩
    have hb1 := hbounds s₀ (Finset.mem_of_mem_erase hs₀)
    have hb2 := hbounds s hs
    have heq : (1 / 2 : ℝ) * (‖x_star - GN.p s₀‖ ^ 2 - ‖x_star - GN.p s‖ ^ 2) = g s x_star - g s₀ x_star := by
      simp only [g]; ring
    rw [heq, abs_le]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨xS, hxSM, hxS_close, hxS_equi⟩ := exists_equidistant_near hn hS GN S hScard s₀ hs₀
    x_star hx_star.1 (fun s hs => hT_dist s (Finset.mem_of_mem_erase hs))
    (fun s hs => hx_near_s0_tight s (Finset.mem_of_mem_erase hs))
  have hclose_half : ‖xS - x_star‖ ≤ δ / 2 := by
    have h1 := etaClear_le_ratio n
    have hτ1 := tauCocirc_le_one n hn
    have hgu := gammaUnif_pos n
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2 : 8 * (n : ℝ) * etaClear n / gammaUnif n ≤ tauCocirc n / 25 := by
      calc 8 * (n : ℝ) * etaClear n / gammaUnif n
          ≤ 8 * (n : ℝ) * (tauCocirc n * gammaUnif n / (200 * (n : ℝ))) / gammaUnif n := by gcongr
        _ = tauCocirc n / 25 := by field_simp; ring
    have h3 : 8 * (n : ℝ) * etaClear n / gammaUnif n ≤ 1 / 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right h3 hS.hδ.le]
  have hS_lt : ∀ j ∈ S, j < kmax ∧ ‖GN.p₀ j - GN.p₀ kmax‖ < 7 * δ := by
    intro j hj
    have hjT := Finset.mem_of_mem_erase hj
    refine ⟨lt_of_le_of_ne (Finset.le_max' T j hjT) (Finset.mem_erase.mp hj).1, ?_⟩
    have hd := hT_diam j hjT kmax hkmaxT
    have hcj := GN.hclose j; have hck := GN.hclose kmax
    have htri : ‖GN.p₀ j - GN.p₀ kmax‖ ≤ ‖GN.p j - GN.p₀ j‖ + ‖GN.p j - GN.p kmax‖ + ‖GN.p kmax - GN.p₀ kmax‖ := by
      have heq : GN.p₀ j - GN.p₀ kmax = -(GN.p j - GN.p₀ j) + (GN.p j - GN.p kmax) + (GN.p kmax - GN.p₀ kmax) := by abel
      have h1 := norm_add_le (-(GN.p j - GN.p₀ j)) (GN.p j - GN.p kmax)
      have h2 := norm_add_le (-(GN.p j - GN.p₀ j) + (GN.p j - GN.p kmax)) (GN.p kmax - GN.p₀ kmax)
      rw [norm_neg] at h1; rw [heq]; linarith
    linarith [hS.hδ]
  have hxS_kmax : ‖xS - GN.p₀ kmax‖ < 4 * δ := by
    have h1 := hT_dist kmax hkmaxT
    have h2 := GN.hclose kmax
    have htri : ‖xS - GN.p₀ kmax‖ ≤ ‖xS - x_star‖ + ‖x_star - GN.p kmax‖ + ‖GN.p kmax - GN.p₀ kmax‖ := by
      have heq : xS - GN.p₀ kmax = (xS - x_star) + (x_star - GN.p kmax) + (GN.p kmax - GN.p₀ kmax) := by abel
      have ha := norm_add_le (xS - x_star) (x_star - GN.p kmax)
      have hb := norm_add_le ((xS - x_star) + (x_star - GN.p kmax)) (GN.p kmax - GN.p₀ kmax)
      rw [heq]; linarith
    linarith [hS.hδ]
  have hxS_s0 : ‖xS - GN.p s₀‖ ≤ 3 * δ := by
    have h1 := hT_dist s₀ (Finset.mem_of_mem_erase hs₀)
    have htri : ‖xS - GN.p s₀‖ ≤ ‖xS - x_star‖ + ‖x_star - GN.p s₀‖ := by
      have heq : xS - GN.p s₀ = (xS - x_star) + (x_star - GN.p s₀) := by abel
      rw [heq]; exact norm_add_le _ _
    linarith [hS.hδ]
  have hnc := GN.hnc kmax S hS_lt hScard xS hxSM hxS_kmax s₀ hs₀ hxS_equi hxS_s0
  have halg : (‖GN.p kmax - xS‖ ^ 2 - ‖xS - GN.p s₀‖ ^ 2) -
      (‖x_star - GN.p kmax‖ ^ 2 - ‖x_star - GN.p s₀‖ ^ 2) =
      2 * ⟪xS - x_star, GN.p s₀ - GN.p kmax⟫_ℝ := by
    rw [norm_sub_rev (GN.p kmax) xS]
    have h1 : xS - GN.p kmax = (xS - x_star) + (x_star - GN.p kmax) := by abel
    have h2 : xS - GN.p s₀ = (xS - x_star) + (x_star - GN.p s₀) := by abel
    rw [h1, h2, norm_add_sq_real, norm_add_sq_real]
    have hsub : ⟪xS - x_star, x_star - GN.p kmax⟫_ℝ - ⟪xS - x_star, x_star - GN.p s₀⟫_ℝ =
        ⟪xS - x_star, GN.p s₀ - GN.p kmax⟫_ℝ := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  have hterm1 : |‖x_star - GN.p kmax‖ ^ 2 - ‖x_star - GN.p s₀‖ ^ 2| ≤ 4 * etaClear n * δ ^ 2 := by
    have h1 := hx_near_s0_tight kmax hkmaxT
    have heq : ‖x_star - GN.p kmax‖ ^ 2 - ‖x_star - GN.p s₀‖ ^ 2 =
        -2 * ((1 / 2 : ℝ) * (‖x_star - GN.p s₀‖ ^ 2 - ‖x_star - GN.p kmax‖ ^ 2)) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hterm2 : |2 * ⟪xS - x_star, GN.p s₀ - GN.p kmax⟫_ℝ| ≤
      (96 * (n : ℝ) * etaClear n / gammaUnif n) * δ ^ 2 := by
    have hd := hT_diam s₀ (Finset.mem_of_mem_erase hs₀) kmax hkmaxT
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |⟪xS - x_star, GN.p s₀ - GN.p kmax⟫_ℝ|
        ≤ 2 * (‖xS - x_star‖ * ‖GN.p s₀ - GN.p kmax‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * (((8 * (n : ℝ) * etaClear n / gammaUnif n) * δ) * (6 * δ)) := by
          have hgu := gammaUnif_pos n; have hη := etaClear_pos n hn; have hδ := hS.hδ
          have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          exact mul_le_mul_of_nonneg_left (mul_le_mul hxS_close hd.le (norm_nonneg _) (by positivity)) (by norm_num)
      _ = (96 * (n : ℝ) * etaClear n / gammaUnif n) * δ ^ 2 := by ring
  have hupper : |‖GN.p kmax - xS‖ ^ 2 - ‖xS - GN.p s₀‖ ^ 2| ≤
      (4 * etaClear n + 96 * (n : ℝ) * etaClear n / gammaUnif n) * δ ^ 2 := by
    have htri : |‖GN.p kmax - xS‖ ^ 2 - ‖xS - GN.p s₀‖ ^ 2| ≤
        |‖x_star - GN.p kmax‖ ^ 2 - ‖x_star - GN.p s₀‖ ^ 2| +
        |2 * ⟪xS - x_star, GN.p s₀ - GN.p kmax⟫_ℝ| := by
      have heq : ‖GN.p kmax - xS‖ ^ 2 - ‖xS - GN.p s₀‖ ^ 2 =
          (‖x_star - GN.p kmax‖ ^ 2 - ‖x_star - GN.p s₀‖ ^ 2) +
          2 * ⟪xS - x_star, GN.p s₀ - GN.p kmax⟫_ℝ := by linarith
      rw [heq]; exact abs_add_le _ _
    linarith
  have hlt_tau : 4 * etaClear n + 96 * (n : ℝ) * etaClear n / gammaUnif n < tauCocirc n := by
    have hgu := gammaUnif_pos n
    have hgu1 : gammaUnif n ≤ 1 := le_trans (gammaUnif_le_gammaSeq_half n hn) (by linarith [gammaSeq_le_one n])
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hη := etaClear_pos n hn
    have h4 : 4 * etaClear n ≤ 4 * (n : ℝ) * etaClear n / gammaUnif n := by
      rw [le_div_iff₀ hgu]; nlinarith
    have hratio := etaClear_le_ratio n
    have h100 : 100 * (n : ℝ) * etaClear n / gammaUnif n ≤ tauCocirc n / 2 := by
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc 100 * (n : ℝ) * etaClear n / gammaUnif n
          ≤ 100 * (n : ℝ) * (tauCocirc n * gammaUnif n / (200 * (n : ℝ))) / gammaUnif n := by gcongr
        _ = tauCocirc n / 2 := by field_simp; ring
    have hτpos := tauCocirc_pos n hn
    have hsum : 4 * (n : ℝ) * etaClear n / gammaUnif n + 96 * (n : ℝ) * etaClear n / gammaUnif n =
        100 * (n : ℝ) * etaClear n / gammaUnif n := by ring
    linarith only [h4, h100, hsum, hτpos]
  have hcontr : |‖GN.p kmax - xS‖ ^ 2 - ‖xS - GN.p s₀‖ ^ 2| < tauCocirc n * δ ^ 2 :=
    lt_of_le_of_lt hupper (mul_lt_mul_of_pos_right hlt_tau (sq_pos_of_pos hS.hδ))
  linarith

/-- Case 2 of positive clearance: if ‖c₀‖ < (gammaUnif n / (2n)) * δ, Carathéodory produces
    J₀ ⊆ Jact contradicting either non-sliver (|I ∪ J₀| ≤ n + 1) or non-cocircularity (|I ∪ J₀| = n + 2). -/
private lemma voronoiCell_clearance_caratheodory {n m : ℕ} (hn : 0 < n) {M : Set (E m)}
    {r₀ K δ : ℝ} (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (I : Finset (Fin GN.N)) (i₀ : Fin GN.N) (hi₀ : i₀ ∈ I) (hIcard : I.card ≤ n)
    (hJout_ne : (Finset.univ \ I).Nonempty)
    (x_star : E m) (hx_star : x_star ∈ voronoiCell GN I)
    (hclear : -etaClear n * δ ^ 2 < (Finset.univ \ I).sup' hJout_ne
      (fun j => (1 / 2 : ℝ) * (‖x_star - GN.p i₀‖ ^ 2 - ‖x_star - GN.p j‖ ^ 2)))
    (c₀ : E n)
    (hc₀C : c₀ ∈ convexHull ℝ (((Finset.univ \ I).filter (fun j =>
      (Finset.univ \ I).sup' hJout_ne (fun k => (1 / 2 : ℝ) * (‖x_star - GN.p i₀‖ ^ 2 - ‖x_star - GN.p k‖ ^ 2)) -
      etaClear n * δ ^ 2 ≤ (1 / 2 : ℝ) * (‖x_star - GN.p i₀‖ ^ 2 - ‖x_star - GN.p j‖ ^ 2))).image
        (fun j => (Submodule.span ℝ {u | ∃ i ∈ I.erase i₀, u =
          (G (GN.p i₀) (GN.hpM i₀)).L.toContinuousLinearMap.adjoint (GN.p i - GN.p i₀)})ᗮ.starProjection
            ((G (GN.p i₀) (GN.hpM i₀)).L.toContinuousLinearMap.adjoint (GN.p j - GN.p i₀))) : Set (E n)))
    (hc₀_lt : ‖c₀‖ < (gammaUnif n / (2 * (n : ℝ))) * δ) : False := by
  classical
  let Jout := Finset.univ \ I
  let g : Fin GN.N → E m → ℝ := fun j x => (1 / 2 : ℝ) * (‖x - GN.p i₀‖ ^ 2 - ‖x - GN.p j‖ ^ 2)
  let F : E m → ℝ := fun x => Jout.sup' hJout_ne (fun j => g j x)
  let m_star : ℝ := F x_star
  have hm_le0 : m_star ≤ 0 := by
    rw [show m_star = Jout.sup' hJout_ne (fun j => g j x_star) from rfl, Finset.sup'_le_iff]
    intro j _
    have hle := hx_star.2 i₀ hi₀ j
    have hsq : ‖x_star - GN.p i₀‖ ^ 2 ≤ ‖x_star - GN.p j‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    dsimp only [g]; linarith
  let Jact : Finset (Fin GN.N) := Jout.filter (fun j => m_star - etaClear n * δ ^ 2 ≤ g j x_star)
  have hJact_dist : ∀ j ∈ Jact, ‖x_star - GN.p j‖ < 2 * δ := by
    intro j hj
    have hgj : -2 * etaClear n * δ ^ 2 < g j x_star := by
      linarith [(Finset.mem_filter.mp hj).2]
    have hxi0 := voronoiCell_dist_lt GN hx_star hi₀
    have hηq := etaClear_le_quarter n
    have hsq1 : ‖x_star - GN.p i₀‖ ^ 2 < ((7 / 6 : ℝ) * δ) ^ 2 :=
      pow_lt_pow_left₀ hxi0 (norm_nonneg _) (by norm_num)
    have hsq2 : ‖x_star - GN.p j‖ ^ 2 < (2 * δ) ^ 2 := by
      dsimp only [g] at hgj
      nlinarith [sq_pos_of_pos hS.hδ]
    nlinarith [norm_nonneg (x_star - GN.p j), hS.hδ]
  let G0 := G (GN.p i₀) (GN.hpM i₀)
  let P0 := G0.L.toContinuousLinearMap.adjoint
  let q : Fin GN.N → E n := fun j => P0 (GN.p j - GN.p i₀)
  let S_I : Submodule ℝ (E n) := Submodule.span ℝ {u | ∃ i ∈ I.erase i₀, u = q i}
  let W_I : Submodule ℝ (E n) := S_Iᗮ
  let v_proj : Fin GN.N → E n := fun j => W_I.starProjection (q j)
  let ρ : ℝ := gammaUnif n / (2 * (n : ℝ))
  rw [convexHull_eq_union] at hc₀C
  simp only [Set.mem_iUnion] at hc₀C
  rcases hc₀C with ⟨A, hAsub, hAind, hc₀A⟩
  have hA_sub_W : (A : Set (E n)) ⊆ (W_I : Set (E n)) := fun y hy => by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (hAsub hy)) with ⟨j, _, rfl⟩
    exact Submodule.starProjection_apply_mem W_I _
  have hpull : ∀ y ∈ A, ∃ j ∈ Jact, v_proj j = y := fun y hy =>
    Finset.mem_image.mp (Finset.mem_coe.mp (hAsub hy))
  let pick : E n → Fin GN.N := fun y =>
    if hy : y ∈ A then Classical.choose (hpull y hy) else i₀
  let J₀ : Finset (Fin GN.N) := A.image pick
  have hJ₀_sub : J₀ ⊆ Jact := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨y, hy, rfl⟩
    simp only [pick, dif_pos hy]
    exact (Classical.choose_spec (hpull y hy)).1
  have hpick_v : ∀ y ∈ A, v_proj (pick y) = y := fun y hy => by
    simp only [pick, dif_pos hy]
    exact (Classical.choose_spec (hpull y hy)).2
  have hpick_inj : Set.InjOn pick A := fun y₁ hy₁ y₂ hy₂ h => by
    rw [← hpick_v y₁ hy₁, ← hpick_v y₂ hy₂, h]
  have hJ₀_card : J₀.card = A.card := Finset.card_image_of_injOn hpick_inj
  have hJ₀_disj : Disjoint I J₀ := by
    rw [Finset.disjoint_left]
    intro j hjI hj0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hJ₀_sub hj0)).1).2 hjI
  have hdimS : Module.finrank ℝ S_I = I.card - 1 := by
    have hIdiam : ∀ a ∈ I, ∀ b ∈ I, ‖GN.p a - GN.p b‖ < 6 * δ := fun a ha b hb =>
      lt_trans (voronoiCell_diam_lt GN hx_star ha hb) (by linarith [hS.hδ])
    have hns := voronoi_nonsliver hn hS GN I ⟨i₀, hi₀⟩ (le_trans hIcard (Nat.le_succ n)) hIdiam
      (GN.p i₀) (GN.hpM i₀) (fun a ha => lt_trans (hIdiam a ha i₀ hi₀) (by linarith [hS.hδ])) i₀ hi₀
    let r := (I.erase i₀).card
    let eE : Fin r ≃ I.erase i₀ := (I.erase i₀).equivFin.symm
    let vVec : Fin r → E n := fun a => q (eE a).1
    have hS_eq : S_I = Submodule.span ℝ (Set.range vVec) := by
      apply congrArg (Submodule.span ℝ); ext u; simp only [Set.mem_setOf_eq, Set.mem_range, vVec]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨eE.symm ⟨i, hi⟩, by simp⟩
      · rintro ⟨a, rfl⟩; exact ⟨(eE a).1, (eE a).2, rfl⟩
    have hv_li : LinearIndependent ℝ vVec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      have hqi₀ : q i₀ = 0 := by simp [q]
      have hproj_congr : ∀ {S₁ S₂ : Submodule ℝ (E n)}, S₁ = S₂ →
          ∀ w : E n, S₁.starProjection w = S₂.starProjection w := by rintro _ _ rfl _; rfl
      have hv_h : ∀ b : Fin r,
          gammaUnif n * δ ≤
            ‖vVec b - (Submodule.span ℝ {u | ∃ j : Fin r, j ≠ b ∧ u = vVec j}).starProjection (vVec b)‖ := by
        intro b
        have hb1 := hns (eE b).1 (eE b).2
        have hsetb : {u | ∃ j ∈ I.erase i₀, j ≠ (eE b).1 ∧ u = q j - q i₀} =
            {u | ∃ j : Fin r, j ≠ b ∧ u = vVec j} := by
          ext u; simp only [Set.mem_setOf_eq, hqi₀, sub_zero, vVec]
          constructor
          · rintro ⟨j, hj, hjb, rfl⟩; exact ⟨eE.symm ⟨j, hj⟩, fun h => hjb (by rw [← h]; simp), by simp⟩
          · rintro ⟨j, hjb, rfl⟩; exact ⟨(eE j).1, (eE j).2, fun h => hjb (eE.injective (Subtype.ext h)), rfl⟩
        change gammaUnif n * δ ≤ ‖(q (eE b).1 - q i₀) -
          (Submodule.span ℝ {u | ∃ j ∈ I.erase i₀, j ≠ (eE b).1 ∧ u = q j - q i₀}).starProjection
            (q (eE b).1 - q i₀)‖ at hb1
        rw [hproj_congr (congrArg (Submodule.span ℝ) hsetb), hqi₀, sub_zero] at hb1
        exact hb1
      have hcoeff := (span_coeff_le_of_height vVec (gammaUnif n * δ) (mul_pos (gammaUnif_pos n) hS.hδ) hv_h).1 c a
      rw [hc, norm_zero] at hcoeff
      exact abs_eq_zero.mp (le_antisymm (by nlinarith [mul_pos (gammaUnif_pos n) hS.hδ]) (abs_nonneg _))
    rw [hS_eq, finrank_span_eq_card hv_li, Fintype.card_fin]
    exact Finset.card_erase_of_mem hi₀
  have hdimW : Module.finrank ℝ W_I = n - (I.card - 1) := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S_I
    rw [hdimS, finrank_euclideanSpace_fin] at hsum
    change Module.finrank ℝ S_Iᗮ = n - (I.card - 1)
    omega
  have hA_card_le : A.card ≤ Module.finrank ℝ W_I + 1 := by
    have h1 := hAind.card_le_finrank_succ
    rw [Fintype.card_coe] at h1
    have hvsub : vectorSpan ℝ (Set.range ((↑) : A → E n)) ≤ W_I := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      exact W_I.sub_mem (hA_sub_W a.2) (hA_sub_W b.2)
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : A → E n))) ≤ Module.finrank ℝ W_I :=
      Submodule.finrank_mono hvsub
    omega
  have hT_card_le : (I ∪ J₀).card ≤ n + 2 := by
    rw [Finset.card_union_of_disjoint hJ₀_disj, hJ₀_card]
    have h1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
    omega
  have hT_dist : ∀ s ∈ I ∪ J₀, ‖x_star - GN.p s‖ < 2 * δ := by
    intro s hs
    rcases Finset.mem_union.mp hs with hsI | hsJ
    · exact lt_trans (voronoiCell_dist_lt GN hx_star hsI) (by linarith [hS.hδ])
    · exact hJact_dist s (hJ₀_sub hsJ)
  have hT_diam : ∀ a ∈ I ∪ J₀, ∀ b ∈ I ∪ J₀, ‖GN.p a - GN.p b‖ < 6 * δ := fun a ha b hb => by
    have htri : ‖GN.p a - GN.p b‖ ≤ ‖x_star - GN.p b‖ + ‖x_star - GN.p a‖ := by
      have heq : GN.p a - GN.p b = (x_star - GN.p b) - (x_star - GN.p a) := by abel
      rw [heq]; exact norm_sub_le _ _
    linarith [hT_dist a ha, hT_dist b hb, hS.hδ]
  by_cases hT_small : (I ∪ J₀).card ≤ n + 1
  · rw [Finset.convexHull_eq] at hc₀A
    rcases hc₀A with ⟨wA, hwA0, hwA1, hwAeq⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwA1] at hwAeq
    have hAne : A.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hwA1
      norm_num at hwA1
    obtain ⟨y₁, hy₁A, hy₁max⟩ := A.exists_max_image wA hAne
    have hwA_ge : 1 / (n : ℝ) ≤ wA y₁ := by
      have hsum_le : ∑ y ∈ A, wA y ≤ (A.card : ℝ) * wA y₁ := by
        calc ∑ y ∈ A, wA y ≤ ∑ _y ∈ A, wA y₁ := Finset.sum_le_sum hy₁max
          _ = (A.card : ℝ) * wA y₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hwA1] at hsum_le
      have hAle : A.card ≤ n := by
        rw [Finset.card_union_of_disjoint hJ₀_disj, hJ₀_card] at hT_small
        have h1 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        omega
      have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
      have hAn : (A.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hAle
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hwy_nn : 0 ≤ wA y₁ := hwA0 y₁ hy₁A
      rw [div_le_iff₀ hnpos]
      nlinarith
    let j₁ := pick y₁
    have hj₁J₀ : j₁ ∈ J₀ := Finset.mem_image_of_mem pick hy₁A
    have hj₁_ne_i₀ : j₁ ≠ i₀ := fun h =>
      (Finset.disjoint_left.mp hJ₀_disj) hi₀ (h ▸ hj₁J₀)
    have hj₁_erase : j₁ ∈ (I ∪ J₀).erase i₀ :=
      Finset.mem_erase.mpr ⟨hj₁_ne_i₀, Finset.mem_union_right I hj₁J₀⟩
    have hns_T := voronoi_nonsliver hn hS GN (I ∪ J₀) ⟨i₀, Finset.mem_union_left J₀ hi₀⟩ hT_small
      hT_diam (GN.p i₀) (GN.hpM i₀)
      (fun a ha => lt_trans (hT_diam a ha i₀ (Finset.mem_union_left J₀ hi₀)) (by linarith [hS.hδ]))
      i₀ (Finset.mem_union_left J₀ hi₀) j₁ hj₁_erase
    let Sub_other : Submodule ℝ (E n) :=
      Submodule.span ℝ {u | ∃ j ∈ (I ∪ J₀).erase i₀, j ≠ j₁ ∧ u = q j}
    have hqi₀ : q i₀ = 0 := by simp [q]
    have hS_sub : S_I ≤ Sub_other := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      refine Submodule.subset_span ⟨i, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,
        Finset.mem_union_left J₀ (Finset.mem_of_mem_erase hi)⟩, ?_, rfl⟩
      intro h
      exact (Finset.disjoint_left.mp hJ₀_disj) (Finset.mem_of_mem_erase hi) (h ▸ hj₁J₀)
    have hrem_mem : ∑ y ∈ A, wA y • q (pick y) - c₀ ∈ S_I := by
      rw [← hwAeq]
      simp only [id_eq]
      rw [← Finset.sum_sub_distrib]
      apply Submodule.sum_mem
      intro y hy
      have heq : q (pick y) - y = S_I.starProjection (q (pick y)) := by
        conv_lhs => arg 2; rw [← hpick_v y hy]
        exact (eq_sub_of_add_eq (Submodule.starProjection_add_starProjection_orthogonal (K := S_I) (q (pick y)))).symm
      rw [← smul_sub, heq]
      exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem S_I _)
    have hother_sum : ∑ y ∈ A.erase y₁, wA y • q (pick y) ∈ Sub_other := by
      apply Submodule.sum_mem
      intro y hy
      apply Submodule.smul_mem
      have hyA : y ∈ A := Finset.mem_of_mem_erase hy
      have hyne : y ≠ y₁ := (Finset.mem_erase.mp hy).1
      have hpy_J₀ : pick y ∈ J₀ := Finset.mem_image_of_mem pick hyA
      have hpy_ne_i₀ : pick y ≠ i₀ := fun h =>
        (Finset.disjoint_left.mp hJ₀_disj) hi₀ (h ▸ hpy_J₀)
      have hpy_ne_j₁ : pick y ≠ j₁ := fun h => hyne (hpick_inj hyA hy₁A h)
      exact Submodule.subset_span ⟨pick y,
        Finset.mem_erase.mpr ⟨hpy_ne_i₀, Finset.mem_union_right I hpy_J₀⟩, hpy_ne_j₁, rfl⟩
    have hdecomp_c₀ : wA y₁ • q j₁ - c₀ ∈ Sub_other := by
      have hsum_split : ∑ y ∈ A, wA y • q (pick y) =
          wA y₁ • q j₁ + ∑ y ∈ A.erase y₁, wA y • q (pick y) := by
        rw [← Finset.add_sum_erase _ _ hy₁A]
      have heq : wA y₁ • q j₁ - c₀ =
          (∑ y ∈ A, wA y • q (pick y) - c₀) - ∑ y ∈ A.erase y₁, wA y • q (pick y) := by
        rw [hsum_split]; abel
      rw [heq]
      exact Sub_other.sub_mem (hS_sub hrem_mem) hother_sum
    have hwA_pos : 0 < wA y₁ := lt_of_lt_of_le (by have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; positivity) hwA_ge
    have hdist_c₀ : wA y₁ * (gammaUnif n * δ) ≤ ‖c₀‖ := by
      have hmem_div : q j₁ - (wA y₁)⁻¹ • c₀ ∈ Sub_other := by
        have heq : q j₁ - (wA y₁)⁻¹ • c₀ = (wA y₁)⁻¹ • (wA y₁ • q j₁ - c₀) := by
          rw [smul_sub, inv_smul_smul₀ hwA_pos.ne']
        rw [heq]
        exact Sub_other.smul_mem _ hdecomp_c₀
      have h1 : gammaUnif n * δ ≤ ‖q j₁ - (q j₁ - (wA y₁)⁻¹ • c₀)‖ := by
        have hns' : gammaUnif n * δ ≤ ‖q j₁ - Sub_other.starProjection (q j₁)‖ := by
          have hset_eq : {u | ∃ j ∈ (I ∪ J₀).erase i₀, j ≠ j₁ ∧ u = q j - q i₀} =
              {u | ∃ j ∈ (I ∪ J₀).erase i₀, j ≠ j₁ ∧ u = q j} := by
            ext u; simp only [Set.mem_setOf_eq, hqi₀, sub_zero]
          have hproj_congr : ∀ {S₁ S₂ : Submodule ℝ (E n)}, S₁ = S₂ →
              ∀ w : E n, S₁.starProjection w = S₂.starProjection w := by rintro _ _ rfl _; rfl
          change gammaUnif n * δ ≤ ‖(q j₁ - q i₀) -
            (Submodule.span ℝ {u | ∃ j ∈ (I ∪ J₀).erase i₀, j ≠ j₁ ∧ u = q j - q i₀}).starProjection
              (q j₁ - q i₀)‖ at hns_T
          rw [hproj_congr (congrArg (Submodule.span ℝ) hset_eq), hqi₀, sub_zero] at hns_T
          exact hns_T
        exact le_trans hns' (starProjection_dist_le Sub_other (q j₁) _ hmem_div)
      have hsimp : q j₁ - (q j₁ - (wA y₁)⁻¹ • c₀) = (wA y₁)⁻¹ • c₀ := by abel
      rw [hsimp, norm_smul, norm_inv, Real.norm_of_nonneg hwA_pos.le] at h1
      rw [inv_mul_eq_div, le_div_iff₀ hwA_pos] at h1
      linarith
    have hcontr : (gammaUnif n / (n : ℝ)) * δ ≤ ‖c₀‖ := by
      calc (gammaUnif n / (n : ℝ)) * δ = (1 / (n : ℝ)) * (gammaUnif n * δ) := by ring
        _ ≤ wA y₁ * (gammaUnif n * δ) :=
            mul_le_mul_of_nonneg_right hwA_ge (mul_pos (gammaUnif_pos n) hS.hδ).le
        _ ≤ ‖c₀‖ := hdist_c₀
    have hρ_lt : ρ * δ < (gammaUnif n / (n : ℝ)) * δ := by
      have hpos : 0 < gammaUnif n / (n : ℝ) * δ := by
        have := gammaUnif_pos n; have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; have := hS.hδ; positivity
      have hhalf : ρ * δ = (1 / 2 : ℝ) * ((gammaUnif n / (n : ℝ)) * δ) := by simp only [ρ]; ring
      linarith
    linarith
  · have hT_eq : (I ∪ J₀).card = n + 2 := by omega
    exact voronoiCell_clearance_cocirc hn hS GN I i₀ hi₀ hJout_ne x_star hx_star hclear J₀
      hJ₀_sub hT_eq hT_dist hT_diam

/-- Positive clearance: every nonempty face V_I with 1 ≤ |I| ≤ n has an interior point
    with clearance ≥ etaClear n * δ^2 from all sites outside I. -/
lemma voronoiCell_positive_clearance {n m : ℕ} (hn : 0 < n) {M : Set (E m)} (hcomp : IsCompact M)
    {r₀ K δ : ℝ} (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (I : Finset (Fin GN.N)) (i₀ : Fin GN.N) (hi₀ : i₀ ∈ I) (hIcard : I.card ≤ n)
    (hne : (voronoiCell GN I).Nonempty) :
    ∃ x_I ∈ voronoiCell GN I, ∀ j : Fin GN.N, j ∉ I →
      (1 / 2 : ℝ) * (‖x_I - GN.p i₀‖ ^ 2 - ‖x_I - GN.p j‖ ^ 2) ≤ -etaClear n * δ ^ 2 := by
  classical
  have hJout_ne : (Finset.univ \ I).Nonempty :=
    voronoiCell_outside_nonempty hn hS GN I ⟨i₀, hi₀⟩ hIcard hne
  let Jout := Finset.univ \ I
  let g : Fin GN.N → E m → ℝ := fun j x => (1 / 2 : ℝ) * (‖x - GN.p i₀‖ ^ 2 - ‖x - GN.p j‖ ^ 2)
  let F : E m → ℝ := fun x => Jout.sup' hJout_ne (fun j => g j x)
  have hF_cont : Continuous F :=
    continuous_finset_sup' Jout hJout_ne g (fun j _ =>
      continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2 |>.sub
        ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2)))
  obtain ⟨x_star, hx_star, hx_min⟩ :=
    (voronoiCell_isCompact hcomp GN I).exists_isMinOn hne hF_cont.continuousOn
  by_cases hclear : F x_star ≤ -etaClear n * δ ^ 2
  · refine ⟨x_star, hx_star, fun j hj => ?_⟩
    have hj_mem : j ∈ Jout := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    exact le_trans (Finset.le_sup' (fun k => g k x_star) hj_mem) hclear
  exfalso
  push Not at hclear
  let m_star : ℝ := F x_star
  let Jact : Finset (Fin GN.N) := Jout.filter (fun j => m_star - etaClear n * δ ^ 2 ≤ g j x_star)
  have hJact_ne : Jact.Nonempty := by
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hJout_ne (fun j => g j x_star)
    refine ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩⟩
    have hη := etaClear_pos n hn
    have : g j x_star = m_star := hjeq.symm
    nlinarith [sq_pos_of_pos hS.hδ]
  let G0 := G (GN.p i₀) (GN.hpM i₀)
  let P0 := G0.L.toContinuousLinearMap.adjoint
  let q : Fin GN.N → E n := fun j => P0 (GN.p j - GN.p i₀)
  let S_I : Submodule ℝ (E n) := Submodule.span ℝ {u | ∃ i ∈ I.erase i₀, u = q i}
  let W_I : Submodule ℝ (E n) := S_Iᗮ
  let v_proj : Fin GN.N → E n := fun j => W_I.starProjection (q j)
  let Vfin : Finset (E n) := Jact.image v_proj
  let C : Set (E n) := convexHull ℝ (Vfin : Set (E n))
  have hC_comp : IsCompact C := Set.Finite.isCompact_convexHull ℝ Vfin.finite_toSet
  have hC_ne : C.Nonempty := by
    rcases hJact_ne with ⟨j, hj⟩
    exact ⟨v_proj j, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hj))⟩
  obtain ⟨c₀, hc₀C, hc₀_min⟩ := hC_comp.exists_isMinOn hC_ne continuous_norm.continuousOn
  by_cases hc₀_ge : (gammaUnif n / (2 * (n : ℝ))) * δ ≤ ‖c₀‖
  · exact voronoiCell_clearance_descent hn hS GN I i₀ hi₀ hJout_ne x_star hx_star hx_min hclear c₀ hc₀C hc₀_min hc₀_ge
  · push Not at hc₀_ge
    exact voronoiCell_clearance_caratheodory hn hS GN I i₀ hi₀ hIcard hJout_ne x_star hx_star hclear c₀ hc₀C hc₀_ge

/-- Boundary of a Voronoi face V_I: points in V_I lying in some strictly larger face. -/
def voronoiCellBdry {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) (I : Finset (Fin GN.N)) : Set (E m) :=
  {y ∈ voronoiCell GN I | ∃ J : Finset (Fin GN.N), I ⊂ J ∧ y ∈ voronoiCell GN J}

def voronoiCellInt {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) (I : Finset (Fin GN.N)) : Set (E m) :=
  voronoiCell GN I \ voronoiCellBdry GN I

lemma mem_voronoiCellBdry_iff {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) {I : Finset (Fin GN.N)} {i₀ : Fin GN.N} (hi₀ : i₀ ∈ I) {y : E m}
    (hy : y ∈ voronoiCell GN I) :
    y ∈ voronoiCellBdry GN I ↔ ∃ j : Fin GN.N, j ∉ I ∧ ‖y - GN.p j‖ = ‖y - GN.p i₀‖ := by
  classical
  constructor
  · rintro ⟨_, J, hIJ, hyJ⟩
    obtain ⟨j, hjJ, hjI⟩ := Finset.exists_of_ssubset hIJ
    exact ⟨j, hjI, voronoiCell_equidistant GN hyJ hjJ (hIJ.subset hi₀)⟩
  · rintro ⟨j, hjI, hjeq⟩
    refine ⟨hy, insert j I, Finset.ssubset_insert hjI, ⟨hy.1, fun i hi k => ?_⟩⟩
    rcases Finset.mem_insert.mp hi with rfl | hiI
    · rw [hjeq]; exact hy.2 i₀ hi₀ k
    · exact hy.2 i hiI k

lemma mem_voronoiCellInt_iff {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) {I : Finset (Fin GN.N)} {i₀ : Fin GN.N} (hi₀ : i₀ ∈ I) {y : E m}
    (hy : y ∈ voronoiCell GN I) :
    y ∈ voronoiCellInt GN I ↔ ∀ j : Fin GN.N, j ∉ I → ‖y - GN.p i₀‖ < ‖y - GN.p j‖ := by
  simp only [voronoiCellInt, Set.mem_diff, hy, true_and, mem_voronoiCellBdry_iff GN hi₀ hy]
  constructor
  · intro h j hjI
    push Not at h
    exact lt_of_le_of_ne (hy.2 i₀ hi₀ j) (Ne.symm (h j hjI))
  · rintro h ⟨j, hjI, hjeq⟩
    exact ne_of_lt (h j hjI) hjeq.symm

/-- Radial slope helper: along a unit ray u_I + t • w in W_I, for any site j ∉ I,
    either g_j stays below -(1/3)*etaClear*δ^2 on [0, 2.5*δ] or g_j is strictly increasing. -/
private lemma voronoiCell_radial_slope {n m : ℕ} (hn : 0 < n) {M : Set (E m)}
    {r₀ K δ : ℝ} (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (I : Finset (Fin GN.N)) (i₀ : Fin GN.N) (hi₀ : i₀ ∈ I)
    (c_I : E m) (hc_cell : c_I ∈ voronoiCell GN I)
    (hc_clear : ∀ j : Fin GN.N, j ∉ I →
      (1 / 2 : ℝ) * (‖c_I - GN.p i₀‖ ^ 2 - ‖c_I - GN.p j‖ ^ 2) ≤ -etaClear n * δ ^ 2)
    (S_I W_I : Submodule ℝ (E n)) (hW : W_I = S_Iᗮ)
    (u_I : E n) (huI : u_I = W_I.starProjection ((G (GN.p i₀) (GN.hpM i₀)).L.toContinuousLinearMap.adjoint (c_I - GN.p i₀)))
    (ψ : E n → E n)
    (hψ_norm9 : ∀ u ∈ W_I, ‖u - u_I‖ ≤ 3 * δ → ‖u + ψ u‖ < 9 * δ)
    (hψ_lip : ∀ u₁ ∈ W_I, ‖u₁ - u_I‖ ≤ 3 * δ → ∀ u₂ ∈ W_I, ‖u₂ - u_I‖ ≤ 3 * δ →
      ‖ψ u₁ - ψ u₂‖ ≤ 2 * ((n : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n) * ‖u₁ - u₂‖)
    (hψ_c1 : S_I.starProjection ((G (GN.p i₀) (GN.hpM i₀)).L.toContinuousLinearMap.adjoint (c_I - GN.p i₀)) = ψ u_I)
    (hψ_c2 : c_I = GN.p i₀ + (G (GN.p i₀) (GN.hpM i₀)).L (u_I + ψ u_I) + (G (GN.p i₀) (GN.hpM i₀)).φ (u_I + ψ u_I))
    (w : E n) (hwW : w ∈ W_I) (hw_norm : ‖w‖ = 1)
    (j : Fin GN.N) (hj : j ∉ I) :
    let G0 := G (GN.p i₀) (GN.hpM i₀)
    let ΨM := fun u => GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u)
    let g := fun x => (1 / 2 : ℝ) * (‖x - GN.p i₀‖ ^ 2 - ‖x - GN.p j‖ ^ 2)
    (∀ t ∈ Set.Icc (0 : ℝ) (2.5 * δ), g (ΨM (u_I + t • w)) < -(1 / 3 : ℝ) * etaClear n * δ ^ 2) ∨
    (∀ t₁ ∈ Set.Icc (0 : ℝ) (2.5 * δ), ∀ t₂ ∈ Set.Icc (0 : ℝ) (2.5 * δ), t₁ < t₂ →
      g (ΨM (u_I + t₁ • w)) < g (ΨM (u_I + t₂ • w))) := by
  classical
  intro G0 ΨM g
  let P0 := G0.L.toContinuousLinearMap.adjoint
  let q : Fin GN.N → E n := fun k => P0 (GN.p k - GN.p i₀)
  have huI_mem : u_I ∈ W_I := huI ▸ Submodule.starProjection_apply_mem W_I _
  have hΨ_uI : ΨM u_I = c_I := hψ_c2.symm
  have hu_in : ∀ t ∈ Set.Icc (0 : ℝ) (2.5 * δ), u_I + t • w ∈ W_I ∧ ‖(u_I + t • w) - u_I‖ ≤ 3 * δ := by
    intro t ht
    refine ⟨W_I.add_mem huI_mem (W_I.smul_mem _ hwW), ?_⟩
    have : (u_I + t • w) - u_I = t • w := by abel
    rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg ht.1]; linarith only [ht.2, hS.hδ]
  have hL_small : 2 * ((n : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n) ≤ 1 / 10 := by
    have hnn : 0 ≤ (n : ℝ) * K ^ 2 * δ ^ 2 / gammaUnif n := by have := gammaUnif_pos n; positivity
    have hηq := etaClear_le_quarter n
    have h5 := hS.h5
    have h1 : 2 * ((n : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n) = 324 * ((n : ℝ) * K ^ 2 * δ ^ 2 / gammaUnif n) := by ring
    have h2 : (n : ℝ) * 100000 * K ^ 2 * δ ^ 2 / gammaUnif n = 100000 * ((n : ℝ) * K ^ 2 * δ ^ 2 / gammaUnif n) := by ring
    linarith only [hnn, hηq, h5, h1, h2]
  by_cases hfar : 9 * δ ≤ ‖GN.p j - GN.p i₀‖
  · left
    intro t ht
    have ⟨huW, hud⟩ := hu_in t ht
    have hz_le : ‖(u_I + t • w) + ψ (u_I + t • w)‖ < 4 * δ := by
      have hzI : ‖u_I + ψ u_I‖ < (7 / 6 : ℝ) * δ := by
        have hdecomp : u_I + ψ u_I = P0 (c_I - GN.p i₀) := by
          rw [← hψ_c1, huI, add_comm]
          subst hW
          exact Submodule.starProjection_add_starProjection_orthogonal (K := S_I) (P0 (c_I - GN.p i₀))
        rw [hdecomp]
        exact lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _) (voronoiCell_dist_lt GN hc_cell hi₀)
      have hψd : ‖ψ (u_I + t • w) - ψ u_I‖ ≤ (1 / 10 : ℝ) * t := by
        have huI_d : ‖u_I - u_I‖ ≤ 3 * δ := by rw [sub_self, norm_zero]; linarith only [hS.hδ]
        have h1 := hψ_lip (u_I + t • w) huW hud u_I huI_mem huI_d
        have h2 : ‖(u_I + t • w) - u_I‖ = t := by
          have : (u_I + t • w) - u_I = t • w := by abel
          rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg ht.1]
        rw [h2] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right hL_small ht.1)
      have htri : ‖(u_I + t • w) + ψ (u_I + t • w)‖ ≤ ‖u_I + ψ u_I‖ + ‖t • w‖ + ‖ψ (u_I + t • w) - ψ u_I‖ := by
        have heq : (u_I + t • w) + ψ (u_I + t • w) = (u_I + ψ u_I) + t • w + (ψ (u_I + t • w) - ψ u_I) := by abel
        have ha := norm_add_le (u_I + ψ u_I) (t • w)
        have hb := norm_add_le ((u_I + ψ u_I) + t • w) (ψ (u_I + t • w) - ψ u_I)
        rw [heq]; linarith only [ha, hb]
      have htw : ‖t • w‖ = t := by rw [norm_smul, hw_norm, mul_one, Real.norm_of_nonneg ht.1]
      linarith only [htri, hzI, htw, hψd, ht.2, hS.hδ]
    have hΨ_i0_tight : ‖ΨM (u_I + t • w) - GN.p i₀‖ < (42 / 10 : ℝ) * δ := by
      have hball : (u_I + t • w) + ψ (u_I + t • w) ∈ Metric.ball (0 : E n) r₀ := by
        rw [Metric.mem_ball, dist_zero_right]; linarith only [hz_le, hS.hr₀, hS.hδ]
      have hφ : ‖G0.φ ((u_I + t • w) + ψ (u_I + t • w))‖ ≤ (1 / 4 : ℝ) * ‖(u_I + t • w) + ψ (u_I + t • w)‖ := by
        have hKnn : 0 ≤ K := le_trans zero_le_one hS.hK
        have hK1 : K * ‖(u_I + t • w) + ψ (u_I + t • w)‖ ≤ 1 / 4 := by
          calc K * ‖(u_I + t • w) + ψ (u_I + t • w)‖ ≤ K * (16 * δ) := by gcongr; linarith only [hz_le, hS.hδ]
            _ ≤ 1 / 4 := hS.h1
        calc ‖G0.φ _‖ ≤ K * ‖(u_I + t • w) + ψ (u_I + t • w)‖ ^ 2 := G0.φ_bound _ hball
          _ = (K * ‖(u_I + t • w) + ψ (u_I + t • w)‖) * ‖(u_I + t • w) + ψ (u_I + t • w)‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hK1 (norm_nonneg _)
      have hsq := localGraph_dist_sq G0 ((u_I + t • w) + ψ (u_I + t • w)) 0
      simp only [map_zero, add_zero, G0.φ_zero, sub_zero] at hsq
      change ‖ΨM (u_I + t • w) - GN.p i₀‖ ^ 2 =
        ‖(u_I + t • w) + ψ (u_I + t • w)‖ ^ 2 + ‖G0.φ ((u_I + t • w) + ψ (u_I + t • w))‖ ^ 2 at hsq
      have hsq1 : ‖(u_I + t • w) + ψ (u_I + t • w)‖ ^ 2 < (4 * δ) ^ 2 :=
        pow_lt_pow_left₀ hz_le (norm_nonneg _) (by norm_num)
      have hsq2 : ‖G0.φ ((u_I + t • w) + ψ (u_I + t • w))‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖(u_I + t • w) + ψ (u_I + t • w)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hφ 2
      have hsq3 : ‖ΨM (u_I + t • w) - GN.p i₀‖ ^ 2 < ((42 / 10 : ℝ) * δ) ^ 2 := by
        have h16 : ((1 / 4 : ℝ) * ‖(u_I + t • w) + ψ (u_I + t • w)‖) ^ 2 =
            (1 / 16 : ℝ) * ‖(u_I + t • w) + ψ (u_I + t • w)‖ ^ 2 := by ring
        have h4sq : (4 * δ) ^ 2 = 16 * δ ^ 2 := by ring
        have h42sq : ((42 / 10 : ℝ) * δ) ^ 2 = (1764 / 100 : ℝ) * δ ^ 2 := by ring
        linarith only [hsq, hsq1, hsq2, h16, h4sq, h42sq, sq_pos_of_pos hS.hδ]
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith only [hS.hδ]) hsq3
    have hΨ_j_tight : (48 / 10 : ℝ) * δ < ‖ΨM (u_I + t • w) - GN.p j‖ := by
      have htri : ‖GN.p j - GN.p i₀‖ ≤ ‖ΨM (u_I + t • w) - GN.p i₀‖ + ‖ΨM (u_I + t • w) - GN.p j‖ := by
        have heq : GN.p j - GN.p i₀ = (ΨM (u_I + t • w) - GN.p i₀) - (ΨM (u_I + t • w) - GN.p j) := by abel
        rw [heq]; exact norm_sub_le _ _
      linarith only [htri, hfar, hΨ_i0_tight]
    dsimp only [g]
    have h1 : ‖ΨM (u_I + t • w) - GN.p i₀‖ ^ 2 < ((42 / 10 : ℝ) * δ) ^ 2 :=
      pow_lt_pow_left₀ hΨ_i0_tight (norm_nonneg _) (by norm_num)
    have h2 : ((48 / 10 : ℝ) * δ) ^ 2 < ‖ΨM (u_I + t • w) - GN.p j‖ ^ 2 :=
      pow_lt_pow_left₀ hΨ_j_tight (by linarith only [hS.hδ]) (by norm_num)
    have hηq := etaClear_le_quarter n
    have h42sq : ((42 / 10 : ℝ) * δ) ^ 2 = (1764 / 100 : ℝ) * δ ^ 2 := by ring
    have h48sq : ((48 / 10 : ℝ) * δ) ^ 2 = (2304 / 100 : ℝ) * δ ^ 2 := by ring
    have hηd : -(1 / 12 : ℝ) * δ ^ 2 ≤ -(1 / 3 : ℝ) * etaClear n * δ ^ 2 := by
      nlinarith only [hηq, sq_pos_of_pos hS.hδ]
    linarith only [h1, h2, h42sq, h48sq, hηd, sq_pos_of_pos hS.hδ]
  · push Not at hfar
    have hqj_norm : ‖q j‖ < 9 * δ := lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _) hfar
    have hpj_repr := G0.repr (GN.p j) (GN.hpM j) (lt_trans hfar (by linarith only [hS.hr₀, hS.hδ]))
    have hdiff_err : ∀ t₁ ∈ Set.Icc (0 : ℝ) (2.5 * δ), ∀ t₂ ∈ Set.Icc (0 : ℝ) (2.5 * δ), t₁ ≤ t₂ →
        |g (ΨM (u_I + t₂ • w)) - g (ΨM (u_I + t₁ • w)) - (t₂ - t₁) * ⟪w, q j⟫_ℝ| ≤
          (etaClear n / 40) * δ * (t₂ - t₁) := by
      intro t₁ ht₁ t₂ ht₂ ht₁₂
      have ⟨hu₁W, hu₁d⟩ := hu_in t₁ ht₁
      have ⟨hu₂W, hu₂d⟩ := hu_in t₂ ht₂
      have hbis₁ := localGraph_bisector_eq G0 ((u_I + t₁ • w) + ψ (u_I + t₁ • w)) (q j)
      have hbis₂ := localGraph_bisector_eq G0 ((u_I + t₂ • w) + ψ (u_I + t₂ • w)) (q j)
      dsimp only at hbis₁ hbis₂
      rw [← hpj_repr] at hbis₁ hbis₂
      have heq_d : g (ΨM (u_I + t₂ • w)) - g (ΨM (u_I + t₁ • w)) - (t₂ - t₁) * ⟪w, q j⟫_ℝ =
          ⟪ψ (u_I + t₂ • w) - ψ (u_I + t₁ • w), q j⟫_ℝ +
          ⟪G0.φ ((u_I + t₂ • w) + ψ (u_I + t₂ • w)) - G0.φ ((u_I + t₁ • w) + ψ (u_I + t₁ • w)), G0.φ (q j)⟫_ℝ := by
        have h1 : g (ΨM (u_I + t₂ • w)) = ⟪(u_I + t₂ • w) + ψ (u_I + t₂ • w), q j⟫_ℝ +
            ⟪G0.φ ((u_I + t₂ • w) + ψ (u_I + t₂ • w)), G0.φ (q j)⟫_ℝ - (1 / 2 : ℝ) * ‖GN.p j - GN.p i₀‖ ^ 2 := hbis₂
        have h2 : g (ΨM (u_I + t₁ • w)) = ⟪(u_I + t₁ • w) + ψ (u_I + t₁ • w), q j⟫_ℝ +
            ⟪G0.φ ((u_I + t₁ • w) + ψ (u_I + t₁ • w)), G0.φ (q j)⟫_ℝ - (1 / 2 : ℝ) * ‖GN.p j - GN.p i₀‖ ^ 2 := hbis₁
        rw [h1, h2, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left]
        ring
      rw [heq_d]
      have hψd : ‖ψ (u_I + t₂ • w) - ψ (u_I + t₁ • w)‖ ≤
          2 * ((n : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n) * (t₂ - t₁) := by
        have h1 := hψ_lip (u_I + t₂ • w) hu₂W hu₂d (u_I + t₁ • w) hu₁W hu₁d
        have h2 : ‖(u_I + t₂ • w) - (u_I + t₁ • w)‖ = t₂ - t₁ := by
          have : (u_I + t₂ • w) - (u_I + t₁ • w) = (t₂ - t₁) • w := by module
          rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr ht₁₂)]
        rwa [h2] at h1
      have hKnn : 0 ≤ K := le_trans zero_le_one hS.hK
      have hgu := gammaUnif_pos n
      have h1 : |⟪ψ (u_I + t₂ • w) - ψ (u_I + t₁ • w), q j⟫_ℝ| ≤
          ((n : ℝ) * 2916 * K ^ 2 * δ ^ 2 / gammaUnif n) * δ * (t₂ - t₁) := by
        calc |⟪ψ (u_I + t₂ • w) - ψ (u_I + t₁ • w), q j⟫_ℝ|
            ≤ ‖ψ (u_I + t₂ • w) - ψ (u_I + t₁ • w)‖ * ‖q j‖ := abs_real_inner_le_norm _ _
          _ ≤ (2 * ((n : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n) * (t₂ - t₁)) * (9 * δ) :=
              mul_le_mul hψd hqj_norm.le (norm_nonneg _) (by have := sub_nonneg.mpr ht₁₂; positivity)
          _ = ((n : ℝ) * 2916 * K ^ 2 * δ ^ 2 / gammaUnif n) * δ * (t₂ - t₁) := by ring
      have hdz : ‖((u_I + t₂ • w) + ψ (u_I + t₂ • w)) - ((u_I + t₁ • w) + ψ (u_I + t₁ • w))‖ ≤
          2 * (t₂ - t₁) := by
        have heq : ((u_I + t₂ • w) + ψ (u_I + t₂ • w)) - ((u_I + t₁ • w) + ψ (u_I + t₁ • w)) =
            (t₂ - t₁) • w + (ψ (u_I + t₂ • w) - ψ (u_I + t₁ • w)) := by module
        rw [heq]
        have htw : ‖(t₂ - t₁) • w‖ = t₂ - t₁ := by
          rw [norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr ht₁₂)]
        have hψd' : ‖ψ (u_I + t₂ • w) - ψ (u_I + t₁ • w)‖ ≤ (1 / 10 : ℝ) * (t₂ - t₁) :=
          le_trans hψd (mul_le_mul_of_nonneg_right hL_small (sub_nonneg.mpr ht₁₂))
        have hna := norm_add_le ((t₂ - t₁) • w) (ψ (u_I + t₂ • w) - ψ (u_I + t₁ • w))
        linarith only [hna, htw, hψd', sub_nonneg.mpr ht₁₂]
      have h2 : |⟪G0.φ ((u_I + t₂ • w) + ψ (u_I + t₂ • w)) - G0.φ ((u_I + t₁ • w) + ψ (u_I + t₁ • w)), G0.φ (q j)⟫_ℝ| ≤
          (2916 * K ^ 2 * δ ^ 2) * δ * (t₂ - t₁) := by
        obtain ⟨z₁, hz₁_eq⟩ : ∃ z₁ : E n, z₁ = (u_I + t₁ • w) + ψ (u_I + t₁ • w) := ⟨_, rfl⟩
        obtain ⟨z₂, hz₂_eq⟩ : ∃ z₂ : E n, z₂ = (u_I + t₂ • w) + ψ (u_I + t₂ • w) := ⟨_, rfl⟩
        rw [← hz₁_eq, ← hz₂_eq] at hdz ⊢
        have hz₁_lt : ‖z₁‖ < 9 * δ := hz₁_eq ▸ hψ_norm9 _ hu₁W hu₁d
        have hz₂_lt : ‖z₂‖ < 9 * δ := hz₂_eq ▸ hψ_norm9 _ hu₂W hu₂d
        have hb1 : z₁ ∈ Metric.ball (0 : E n) r₀ := by
          rw [Metric.mem_ball, dist_zero_right]; linarith only [hz₁_lt, hS.hr₀, hS.hδ]
        have hb2 : z₂ ∈ Metric.ball (0 : E n) r₀ := by
          rw [Metric.mem_ball, dist_zero_right]; linarith only [hz₂_lt, hS.hr₀, hS.hδ]
        have hbq : q j ∈ Metric.ball (0 : E n) r₀ := by
          rw [Metric.mem_ball, dist_zero_right]; linarith only [hqj_norm, hS.hr₀, hS.hδ]
        calc |⟪G0.φ z₂ - G0.φ z₁, G0.φ (q j)⟫_ℝ|
            ≤ ‖G0.φ z₂ - G0.φ z₁‖ * ‖G0.φ (q j)‖ := abs_real_inner_le_norm _ _
          _ ≤ (K * (‖z₂‖ + ‖z₁‖) * ‖z₂ - z₁‖) * (K * ‖q j‖ ^ 2) :=
              mul_le_mul (G0.φ_lip _ hb2 _ hb1) (G0.φ_bound _ hbq) (norm_nonneg _) (by positivity)
          _ ≤ (K * (18 * δ) * (2 * (t₂ - t₁))) * (K * (9 * δ) ^ 2) := by
              have hsum18 : ‖z₂‖ + ‖z₁‖ ≤ 18 * δ := by linarith only [hz₁_lt, hz₂_lt]
              have hqj2 : ‖q j‖ ^ 2 ≤ (9 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqj_norm.le 2
              have htdiff : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
              have hδnn : 0 ≤ δ := hS.hδ.le
              exact mul_le_mul (by gcongr) (by gcongr) (by positivity) (by positivity)
          _ = (2916 * K ^ 2 * δ ^ 2) * δ * (t₂ - t₁) := by ring
      have hgu1 : gammaUnif n ≤ 1 := le_trans (gammaUnif_le_gammaSeq_half n hn) (by linarith only [gammaSeq_le_one n])
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      have h2916 : 2916 * K ^ 2 * δ ^ 2 ≤ (n : ℝ) * 2916 * K ^ 2 * δ ^ 2 / gammaUnif n := by
        have hKδ : 0 ≤ K ^ 2 * δ ^ 2 := mul_nonneg (sq_nonneg K) (sq_nonneg δ)
        rw [le_div_iff₀ hgu]; nlinarith only [hgu1, hn1, hKδ]
      have hsum_le : (n : ℝ) * 2916 * K ^ 2 * δ ^ 2 / gammaUnif n + 2916 * K ^ 2 * δ ^ 2 ≤ etaClear n / 40 := by
        have hnn : 0 ≤ (n : ℝ) * K ^ 2 * δ ^ 2 / gammaUnif n := by positivity
        have h5 := hS.h5
        have h5832 : (n : ℝ) * 2916 * K ^ 2 * δ ^ 2 / gammaUnif n +
            (n : ℝ) * 2916 * K ^ 2 * δ ^ 2 / gammaUnif n =
            5832 * ((n : ℝ) * K ^ 2 * δ ^ 2 / gammaUnif n) := by ring
        have h100k : (n : ℝ) * 100000 * K ^ 2 * δ ^ 2 / gammaUnif n =
            100000 * ((n : ℝ) * K ^ 2 * δ ^ 2 / gammaUnif n) := by ring
        linarith only [h2916, hnn, h5, h5832, h100k]
      calc |⟪ψ (u_I + t₂ • w) - ψ (u_I + t₁ • w), q j⟫_ℝ +
            ⟪G0.φ _ - G0.φ _, G0.φ (q j)⟫_ℝ|
          ≤ |⟪ψ (u_I + t₂ • w) - ψ (u_I + t₁ • w), q j⟫_ℝ| + |⟪G0.φ _ - G0.φ _, G0.φ (q j)⟫_ℝ| := abs_add_le _ _
        _ ≤ ((n : ℝ) * 2916 * K ^ 2 * δ ^ 2 / gammaUnif n + 2916 * K ^ 2 * δ ^ 2) * δ * (t₂ - t₁) := by
            linarith only [h1, h2]
        _ ≤ (etaClear n / 40) * δ * (t₂ - t₁) := by
            have hnn : 0 ≤ δ * (t₂ - t₁) := mul_nonneg hS.hδ.le (sub_nonneg.mpr ht₁₂)
            nlinarith only [hsum_le, hnn]
    by_cases hwq : ⟪w, q j⟫_ℝ ≤ (etaClear n / 5) * δ
    · left
      intro t ht
      have h0 : g c_I ≤ -etaClear n * δ ^ 2 := hc_clear j hj
      have hd := (abs_le.mp (hdiff_err 0 ⟨le_rfl, by linarith only [hS.hδ]⟩ t ht ht.1)).2
      simp only [zero_smul, add_zero, hΨ_uI, sub_zero] at hd
      have h1 : t * ⟪w, q j⟫_ℝ ≤ t * ((etaClear n / 5) * δ) := mul_le_mul_of_nonneg_left hwq ht.1
      have h2 : t * ((etaClear n / 5) * δ) + (etaClear n / 40) * δ * t ≤ (2.5 * δ) * ((9 / 40 : ℝ) * etaClear n * δ) := by
        have hη := etaClear_pos n hn
        have hδ := hS.hδ
        have heq : t * ((etaClear n / 5) * δ) + (etaClear n / 40) * δ * t = t * ((9 / 40 : ℝ) * etaClear n * δ) := by ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
      have h3 : (2.5 * δ) * ((9 / 40 : ℝ) * etaClear n * δ) = (9 / 16 : ℝ) * etaClear n * δ ^ 2 := by ring
      have hpos : 0 < etaClear n * δ ^ 2 := mul_pos (etaClear_pos n hn) (sq_pos_of_pos hS.hδ)
      linarith only [h0, hd, h1, h2, h3, hpos]
    · right
      push Not at hwq
      intro t₁ ht₁ t₂ ht₂ ht₁₂
      have hd := (abs_le.mp (hdiff_err t₁ ht₁ t₂ ht₂ ht₁₂.le)).1
      have hpos : 0 < (t₂ - t₁) * (⟪w, q j⟫_ℝ - (etaClear n / 40) * δ) := by
        apply mul_pos (sub_pos.mpr ht₁₂)
        have hη := etaClear_pos n hn
        nlinarith only [hwq, hη, hS.hδ]
      linarith only [hd, hpos]

/-- Radial crossing helper: along any unit vector w ∈ W_I starting from a well-cleared
    center c_I ∈ voronoiCell GN I, the boundary function F(ΨM(u_I + t • w)) has a unique root R ∈ (0, 2.5*δ). -/
private lemma voronoiCell_radial_root {n m : ℕ} (hn : 0 < n) {M : Set (E m)}
    {r₀ K δ : ℝ} (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (I : Finset (Fin GN.N)) (i₀ : Fin GN.N) (hi₀ : i₀ ∈ I)
    (hJout_ne : (Finset.univ \ I).Nonempty)
    (c_I : E m) (hc_cell : c_I ∈ voronoiCell GN I)
    (hc_clear : ∀ j : Fin GN.N, j ∉ I →
      (1 / 2 : ℝ) * (‖c_I - GN.p i₀‖ ^ 2 - ‖c_I - GN.p j‖ ^ 2) ≤ -etaClear n * δ ^ 2)
    (S_I W_I : Submodule ℝ (E n)) (hW : W_I = S_Iᗮ)
    (u_I : E n) (huI : u_I = W_I.starProjection ((G (GN.p i₀) (GN.hpM i₀)).L.toContinuousLinearMap.adjoint (c_I - GN.p i₀)))
    (ψ : E n → E n)
    (hψ_mem : ∀ u, ψ u ∈ S_I)
    (hψ_prop : ∀ u ∈ W_I, ‖u - u_I‖ ≤ 3 * δ →
      ‖u + ψ u‖ < 9 * δ ∧
      GN.p i₀ + (G (GN.p i₀) (GN.hpM i₀)).L (u + ψ u) + (G (GN.p i₀) (GN.hpM i₀)).φ (u + ψ u) ∈ M ∧
      ∀ i ∈ I, ‖(GN.p i₀ + (G (GN.p i₀) (GN.hpM i₀)).L (u + ψ u) + (G (GN.p i₀) (GN.hpM i₀)).φ (u + ψ u)) - GN.p i‖ =
        ‖(GN.p i₀ + (G (GN.p i₀) (GN.hpM i₀)).L (u + ψ u) + (G (GN.p i₀) (GN.hpM i₀)).φ (u + ψ u)) - GN.p i₀‖)
    (hψ_lip : ∀ u₁ ∈ W_I, ‖u₁ - u_I‖ ≤ 3 * δ → ∀ u₂ ∈ W_I, ‖u₂ - u_I‖ ≤ 3 * δ →
      ‖ψ u₁ - ψ u₂‖ ≤ 2 * ((n : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n) * ‖u₁ - u₂‖)
    (hψ_c1 : S_I.starProjection ((G (GN.p i₀) (GN.hpM i₀)).L.toContinuousLinearMap.adjoint (c_I - GN.p i₀)) = ψ u_I)
    (hψ_c2 : c_I = GN.p i₀ + (G (GN.p i₀) (GN.hpM i₀)).L (u_I + ψ u_I) + (G (GN.p i₀) (GN.hpM i₀)).φ (u_I + ψ u_I))
    (hΨM_cont : ContinuousOn (fun u => GN.p i₀ + (G (GN.p i₀) (GN.hpM i₀)).L (u + ψ u) +
      (G (GN.p i₀) (GN.hpM i₀)).φ (u + ψ u)) {u ∈ (W_I : Set (E n)) | ‖u - u_I‖ ≤ 3 * δ})
    (w : E n) (hwW : w ∈ W_I) (hw_norm : ‖w‖ = 1) :
    let G0 := G (GN.p i₀) (GN.hpM i₀)
    let ΨM := fun u => GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u)
    let F := fun x => (Finset.univ \ I).sup' hJout_ne (fun j => (1 / 2 : ℝ) * (‖x - GN.p i₀‖ ^ 2 - ‖x - GN.p j‖ ^ 2))
    ∃ R : ℝ, 0 < R ∧ R < 2.5 * δ ∧
      F (ΨM (u_I + R • w)) = 0 ∧
      (∀ t ∈ Set.Ico (0 : ℝ) R, F (ΨM (u_I + t • w)) < 0) ∧
      (∀ t ∈ Set.Ioc R (2.5 * δ), 0 < F (ΨM (u_I + t • w))) := by
  classical
  intro G0 ΨM F
  let P0 := G0.L.toContinuousLinearMap.adjoint
  let Jout := Finset.univ \ I
  let g : Fin GN.N → E m → ℝ := fun j x => (1 / 2 : ℝ) * (‖x - GN.p i₀‖ ^ 2 - ‖x - GN.p j‖ ^ 2)
  have huI_mem : u_I ∈ W_I := huI ▸ Submodule.starProjection_apply_mem W_I _
  have hc_F : F c_I ≤ -etaClear n * δ ^ 2 := by
    rw [show F c_I = Jout.sup' hJout_ne (fun j => g j c_I) from rfl, Finset.sup'_le_iff]
    intro j hj; exact hc_clear j (Finset.mem_sdiff.mp hj).2
  have hΨ_uI : ΨM u_I = c_I := hψ_c2.symm
  have hu_in : ∀ t ∈ Set.Icc (0 : ℝ) (2.5 * δ), u_I + t • w ∈ W_I ∧ ‖(u_I + t • w) - u_I‖ ≤ 3 * δ := by
    intro t ht
    refine ⟨W_I.add_mem huI_mem (W_I.smul_mem _ hwW), ?_⟩
    have : (u_I + t • w) - u_I = t • w := by abel
    rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg ht.1]; linarith only [ht.2, hS.hδ]
  have hslope : ∀ j ∈ Jout,
      (∀ t ∈ Set.Icc (0 : ℝ) (2.5 * δ), g j (ΨM (u_I + t • w)) < -(1 / 3 : ℝ) * etaClear n * δ ^ 2) ∨
      (∀ t₁ ∈ Set.Icc (0 : ℝ) (2.5 * δ), ∀ t₂ ∈ Set.Icc (0 : ℝ) (2.5 * δ), t₁ < t₂ →
        g j (ΨM (u_I + t₁ • w)) < g j (ΨM (u_I + t₂ • w))) :=
    fun j hj => voronoiCell_radial_slope hn hS GN I i₀ hi₀ c_I hc_cell hc_clear
      S_I W_I hW u_I huI ψ (fun u huW hud => (hψ_prop u huW hud).1) hψ_lip hψ_c1 hψ_c2
      w hwW hw_norm j (Finset.mem_sdiff.mp hj).2
  have hF_mono : ∀ t₁ ∈ Set.Icc (0 : ℝ) (2.5 * δ), ∀ t₂ ∈ Set.Icc (0 : ℝ) (2.5 * δ),
      t₁ < t₂ → -(1 / 3 : ℝ) * etaClear n * δ ^ 2 ≤ F (ΨM (u_I + t₂ • w)) →
      F (ΨM (u_I + t₁ • w)) < F (ΨM (u_I + t₂ • w)) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂ hF2
    rw [show F (ΨM (u_I + t₁ • w)) = Jout.sup' hJout_ne (fun j => g j (ΨM (u_I + t₁ • w))) from rfl,
      Finset.sup'_lt_iff]
    intro j hj
    rcases hslope j hj with hsmall | hinc
    · exact lt_of_lt_of_le (hsmall t₁ ht₁) hF2
    · exact lt_of_lt_of_le (hinc t₁ ht₁ t₂ ht₂ ht₁₂)
        (Finset.le_sup' (fun k => g k (ΨM (u_I + t₂ • w))) hj)
  have hF0 : F (ΨM (u_I + (0 : ℝ) • w)) < 0 := by
    simp only [zero_smul, add_zero, hΨ_uI]
    have hpos : 0 < etaClear n * δ ^ 2 := mul_pos (etaClear_pos n hn) (sq_pos_of_pos hS.hδ)
    linarith only [hc_F, hpos]
  have hF_end : 0 < F (ΨM (u_I + (2.5 * δ) • w)) := by
    have ⟨huW, hud⟩ := hu_in (2.5 * δ) ⟨by linarith only [hS.hδ], le_rfl⟩
    have ⟨_, hyM, hy_equi⟩ := hψ_prop _ huW hud
    obtain ⟨j, hj⟩ := GN.hcov (ΨM (u_I + (2.5 * δ) • w)) hyM
    have hu_norm : (4 / 3 : ℝ) * δ ≤ ‖u_I + (2.5 * δ) • w‖ := by
      have huI_norm : ‖u_I‖ < (7 / 6 : ℝ) * δ := by
        rw [huI]
        exact lt_of_le_of_lt (Submodule.norm_starProjection_apply_le W_I _)
          (lt_of_le_of_lt (linearIsometry_norm_adjoint_le G0.L _) (voronoiCell_dist_lt GN hc_cell hi₀))
      have h1 : ‖(2.5 * δ) • w‖ = 2.5 * δ := by
        rw [norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (by linarith only [hS.hδ])]
      have htri : ‖(2.5 * δ) • w‖ ≤ ‖u_I + (2.5 * δ) • w‖ + ‖u_I‖ := by
        have heq : (2.5 * δ) • w = (u_I + (2.5 * δ) • w) - u_I := by abel
        conv_lhs => rw [heq]
        exact norm_sub_le (u_I + (2.5 * δ) • w) u_I
      linarith only [huI_norm, h1, htri, hS.hδ]
    have hy_dist : (4 / 3 : ℝ) * δ ≤ ‖ΨM (u_I + (2.5 * δ) • w) - GN.p i₀‖ := by
      have h1 : ‖u_I + (2.5 * δ) • w‖ ≤ ‖(u_I + (2.5 * δ) • w) + ψ (u_I + (2.5 * δ) • w)‖ := by
        have horth : ⟪u_I + (2.5 * δ) • w, ψ (u_I + (2.5 * δ) • w)⟫_ℝ = 0 := by
          rw [real_inner_comm]
          have huW' : u_I + (2.5 * δ) • w ∈ S_Iᗮ := hW ▸ huW
          exact (Submodule.mem_orthogonal S_I _).mp huW' _ (hψ_mem _)
        have hsq : ‖(u_I + (2.5 * δ) • w) + ψ (u_I + (2.5 * δ) • w)‖ ^ 2 =
            ‖u_I + (2.5 * δ) • w‖ ^ 2 + ‖ψ (u_I + (2.5 * δ) • w)‖ ^ 2 := by
          rw [norm_add_sq_real, horth]; ring
        exact le_of_sq_le_sq (by linarith only [hsq, sq_nonneg ‖ψ (u_I + (2.5 * δ) • w)‖]) (norm_nonneg _)
      have h2 : ‖(u_I + (2.5 * δ) • w) + ψ (u_I + (2.5 * δ) • w)‖ ≤ ‖ΨM (u_I + (2.5 * δ) • w) - GN.p i₀‖ := by
        have hsq := localGraph_dist_sq G0 ((u_I + (2.5 * δ) • w) + ψ (u_I + (2.5 * δ) • w)) 0
        simp only [map_zero, add_zero, G0.φ_zero, sub_zero] at hsq
        change ‖ΨM (u_I + (2.5 * δ) • w) - GN.p i₀‖ ^ 2 =
          ‖(u_I + (2.5 * δ) • w) + ψ (u_I + (2.5 * δ) • w)‖ ^ 2 + ‖G0.φ ((u_I + (2.5 * δ) • w) + ψ (u_I + (2.5 * δ) • w))‖ ^ 2 at hsq
        exact le_of_sq_le_sq (by linarith only [hsq, sq_nonneg ‖G0.φ ((u_I + (2.5 * δ) • w) + ψ (u_I + (2.5 * δ) • w))‖]) (norm_nonneg _)
      linarith only [hu_norm, h1, h2]
    have hj_notI : j ∉ I := by
      intro hjI; rw [hy_equi j hjI] at hj; linarith only [hj, hy_dist, hS.hδ]
    have hjout : j ∈ Jout := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_notI⟩
    have hgj_pos : 0 < g j (ΨM (u_I + (2.5 * δ) • w)) := by
      dsimp only [g]
      have h1 : ‖ΨM (u_I + (2.5 * δ) • w) - GN.p j‖ ^ 2 < ‖ΨM (u_I + (2.5 * δ) • w) - GN.p i₀‖ ^ 2 :=
        pow_lt_pow_left₀ (lt_of_lt_of_le hj (by linarith only [hy_dist, hS.hδ])) (norm_nonneg _) (by norm_num)
      linarith only [h1]
    exact lt_of_lt_of_le hgj_pos (Finset.le_sup' (fun k => g k (ΨM (u_I + (2.5 * δ) • w))) hjout)
  have hF_cont : Continuous F :=
    continuous_finset_sup' Jout hJout_ne g (fun j _ =>
      continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2 |>.sub
        ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2)))
  have hray_cont : ContinuousOn (fun t : ℝ => F (ΨM (u_I + t • w))) (Set.Icc 0 (2.5 * δ)) := by
    have hlin : Continuous (fun t : ℝ => u_I + t • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmaps : Set.MapsTo (fun t : ℝ => u_I + t • w) (Set.Icc 0 (2.5 * δ))
        {u ∈ (W_I : Set (E n)) | ‖u - u_I‖ ≤ 3 * δ} := fun t ht => hu_in t ht
    exact hF_cont.comp_continuousOn (hΨM_cont.comp hlin.continuousOn hmaps)
  have h0_in : (0 : ℝ) ∈ Set.Icc (F (ΨM (u_I + (0 : ℝ) • w))) (F (ΨM (u_I + (2.5 * δ) • w))) :=
    ⟨hF0.le, hF_end.le⟩
  obtain ⟨R, hR_icc, hFR⟩ := intermediate_value_Icc (by linarith only [hS.hδ]) hray_cont h0_in
  dsimp only at hFR
  have hR_pos : 0 < R := lt_of_le_of_ne hR_icc.1 (fun h => by rw [← h] at hFR; linarith only [hF0, hFR])
  have hR_lt : R < 2.5 * δ := lt_of_le_of_ne hR_icc.2 (fun h => by rw [h] at hFR; linarith only [hF_end, hFR])
  refine ⟨R, hR_pos, hR_lt, hFR, ?_, ?_⟩
  · intro t ht
    have h1 := hF_mono t ⟨ht.1, le_trans ht.2.le hR_icc.2⟩ R hR_icc ht.2 (by
      rw [hFR]; have hpos := mul_pos (etaClear_pos n hn) (sq_pos_of_pos hS.hδ); linarith only [hpos])
    rwa [hFR] at h1
  · intro t ht
    by_contra hle
    push Not at hle
    obtain ⟨jR, hjR, hjReq⟩ := Finset.exists_mem_eq_sup' hJout_ne (fun j => g j (ΨM (u_I + R • w)))
    have hgR : g jR (ΨM (u_I + R • w)) = 0 := by rw [← hjReq]; exact hFR
    rcases hslope jR hjR with hsmall | hinc
    · have hs := hsmall R hR_icc
      have hpos := mul_pos (etaClear_pos n hn) (sq_pos_of_pos hS.hδ)
      linarith only [hs, hgR, hpos]
    · have hgt : 0 < g jR (ΨM (u_I + t • w)) := by
        rw [← hgR]
        exact hinc R hR_icc t ⟨le_trans hR_icc.1 ht.1.le, ht.2⟩ ht.1
      have hFge : g jR (ΨM (u_I + t • w)) ≤ F (ΨM (u_I + t • w)) :=
        Finset.le_sup' (fun k => g k (ΨM (u_I + t • w))) hjR
      linarith only [hle, hgt, hFge]

/-- Helper: given radial root existence on W_I and ΨM graph properties, prove that cone_I
    maps [0,1) × bdry into int, and maps (0,1) × bdry bijectively onto int \ {c_I}. -/
private lemma voronoiCell_cone_bij {n m : ℕ} (hn : 0 < n) {M : Set (E m)}
    {r₀ K δ : ℝ} (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (I : Finset (Fin GN.N)) (i₀ : Fin GN.N) (hi₀ : i₀ ∈ I)
    (hJout_ne : (Finset.univ \ I).Nonempty)
    (c_I : E m) (hc_cell : c_I ∈ voronoiCell GN I) (hc_int : c_I ∈ voronoiCellInt GN I)
    (W_I : Submodule ℝ (E n)) (P0 : E m →L[ℝ] E n)
    (hP0 : ∀ x, ‖P0 x‖ ≤ ‖x‖)
    (u_I : E n) (huI_def : u_I = W_I.starProjection (P0 (c_I - GN.p i₀)))
    (ΨM : E n → E m) (F : E m → ℝ)
    (hF_def : F = fun x => (Finset.univ \ I).sup' hJout_ne
      (fun j => (1 / 2 : ℝ) * (‖x - GN.p i₀‖ ^ 2 - ‖x - GN.p j‖ ^ 2)))
    (hc_F : F c_I ≤ -etaClear n * δ ^ 2)
    (hΨ_uI : ΨM u_I = c_I)
    (hproj_ΨM : ∀ u ∈ W_I, ‖u - u_I‖ ≤ 3 * δ → W_I.starProjection (P0 (ΨM u - GN.p i₀)) = u)
    (hrepr : ∀ x ∈ voronoiCell GN I,
      ‖W_I.starProjection (P0 (x - GN.p i₀)) - u_I‖ < 3 * δ ∧
      x = ΨM (W_I.starProjection (P0 (x - GN.p i₀))))
    (hΨ_mem_int : ∀ u ∈ W_I, ‖u - u_I‖ ≤ 3 * δ → F (ΨM u) < 0 → ΨM u ∈ voronoiCellInt GN I)
    (hΨ_mem_bdry : ∀ u ∈ W_I, ‖u - u_I‖ ≤ 3 * δ → F (ΨM u) = 0 → ΨM u ∈ voronoiCellBdry GN I)
    (hbdry_F0 : ∀ y ∈ voronoiCellBdry GN I, F y = 0)
    (hradio : ∀ w ∈ W_I, ‖w‖ = 1 →
      ∃ R : ℝ, 0 < R ∧ R < 2.5 * δ ∧
        F (ΨM (u_I + R • w)) = 0 ∧
        (∀ t ∈ Set.Ico (0 : ℝ) R, F (ΨM (u_I + t • w)) < 0) ∧
        (∀ t ∈ Set.Ioc R (2.5 * δ), 0 < F (ΨM (u_I + t • w)))) :
    let cone_I : ℝ → E m → E m := fun t y =>
      ΨM ((1 - t) • u_I + t • W_I.starProjection (P0 (y - GN.p i₀)))
    (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ y ∈ voronoiCellBdry GN I, cone_I t y ∈ voronoiCellInt GN I) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ voronoiCellBdry GN I, cone_I t y ≠ c_I) ∧
    (∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ y₁ ∈ voronoiCellBdry GN I,
      ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ y₂ ∈ voronoiCellBdry GN I,
      cone_I t₁ y₁ = cone_I t₂ y₂ → t₁ = t₂ ∧ y₁ = y₂) ∧
    (∀ x ∈ voronoiCellInt GN I, x ≠ c_I →
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ voronoiCellBdry GN I, cone_I t y = x) := by
  intro cone_I
  have huI_mem : u_I ∈ W_I := huI_def ▸ Submodule.starProjection_apply_mem W_I _
  have hdist_u : ∀ x ∈ voronoiCell GN I, ‖W_I.starProjection (P0 (x - GN.p i₀)) - u_I‖ < 2.5 * δ := by
    intro x hx
    have h1 : W_I.starProjection (P0 (x - GN.p i₀)) - u_I =
        W_I.starProjection (P0 (x - GN.p i₀) - P0 (c_I - GN.p i₀)) := by
      rw [huI_def, ← map_sub]
    have h2 : ‖W_I.starProjection (P0 (x - GN.p i₀)) - u_I‖ ≤ ‖P0 (x - GN.p i₀) - P0 (c_I - GN.p i₀)‖ := by
      rw [h1]; exact Submodule.norm_starProjection_apply_le W_I _
    have h3 : ‖P0 (x - GN.p i₀)‖ < (7 / 6 : ℝ) * δ := lt_of_le_of_lt (hP0 _) (voronoiCell_dist_lt GN hx hi₀)
    have h4 : ‖P0 (c_I - GN.p i₀)‖ < (7 / 6 : ℝ) * δ := lt_of_le_of_lt (hP0 _) (voronoiCell_dist_lt GN hc_cell hi₀)
    have h5 : ‖P0 (x - GN.p i₀) - P0 (c_I - GN.p i₀)‖ ≤ ‖P0 (x - GN.p i₀)‖ + ‖P0 (c_I - GN.p i₀)‖ :=
      norm_sub_le _ _
    linarith only [h2, h3, h4, h5, hS.hδ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht y hy
    by_cases ht0 : t = 0
    · subst ht0
      simp only [cone_I, sub_zero, one_smul, zero_smul, add_zero, hΨ_uI]
      exact hc_int
    · let u_y := W_I.starProjection (P0 (y - GN.p i₀))
      have huy_ne : u_y ≠ u_I := by
        intro heq
        have h1 : y = c_I := by rw [(hrepr y hy.1).2, show W_I.starProjection (P0 (y - GN.p i₀)) = u_y from rfl, heq, hΨ_uI]
        have h2 := hbdry_F0 y hy
        rw [h1] at h2
        linarith only [h2, hc_F, mul_pos (etaClear_pos n hn) (sq_pos_of_pos hS.hδ)]
      let r_y := ‖u_y - u_I‖
      have hry_pos : 0 < r_y := norm_pos_iff.mpr (sub_ne_zero.mpr huy_ne)
      have hry_lt : r_y < 2.5 * δ := hdist_u y hy.1
      let w := r_y⁻¹ • (u_y - u_I)
      have hwW : w ∈ W_I := W_I.smul_mem _ (W_I.sub_mem (Submodule.starProjection_apply_mem W_I _) huI_mem)
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hry_pos.le, inv_mul_cancel₀ hry_pos.ne']
      obtain ⟨R, hRpos, hRlt, hFR, hFneg, hFpos⟩ := hradio w hwW hw_norm
      have huy_eq : u_I + r_y • w = u_y := by
        dsimp only [w]; rw [smul_inv_smul₀ hry_pos.ne']; abel
      have hR_eq : R = r_y := by
        have hFy : F (ΨM (u_I + r_y • w)) = 0 := by
          rw [huy_eq, ← (hrepr y hy.1).2]; exact hbdry_F0 y hy
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith only [hFy, hFpos r_y ⟨hlt, hry_lt.le⟩]
        · linarith only [hFy, hFneg r_y ⟨hry_pos.le, hgt⟩]
      have harg_eq : (1 - t) • u_I + t • u_y = u_I + (t * R) • w := by
        rw [hR_eq, ← huy_eq]; module
      have htR_mem : t * R ∈ Set.Ico (0 : ℝ) R :=
        ⟨mul_nonneg ht.1 hRpos.le, (mul_lt_iff_lt_one_left hRpos).mpr ht.2⟩
      have hFt : F (ΨM (u_I + (t * R) • w)) < 0 := hFneg (t * R) htR_mem
      have hcone_eq : cone_I t y = ΨM (u_I + (t * R) • w) := by
        change ΨM ((1 - t) • u_I + t • u_y) = _; rw [harg_eq]
      rw [hcone_eq]
      apply hΨ_mem_int _ (W_I.add_mem huI_mem (W_I.smul_mem _ hwW)) _ hFt
      have : (u_I + (t * R) • w) - u_I = (t * R) • w := by abel
      rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg (mul_nonneg ht.1 hRpos.le)]
      linarith only [htR_mem.2, hRlt, hS.hδ]
  · intro t ht y hy heq
    let u_y := W_I.starProjection (P0 (y - GN.p i₀))
    have h1_dist : ‖((1 - t) • u_I + t • u_y) - u_I‖ ≤ 3 * δ := by
      have : ((1 - t) • u_I + t • u_y) - u_I = t • (u_y - u_I) := by module
      rw [this, norm_smul, Real.norm_of_nonneg ht.1.le]
      calc t * ‖u_y - u_I‖ ≤ 1 * (3 * δ) := mul_le_mul ht.2.le (hrepr y hy.1).1.le (norm_nonneg _) zero_le_one
        _ = 3 * δ := one_mul _
    have h1W : (1 - t) • u_I + t • u_y ∈ W_I :=
      W_I.add_mem (W_I.smul_mem _ huI_mem) (W_I.smul_mem _ (Submodule.starProjection_apply_mem W_I _))
    have hproj_eq : (1 - t) • u_I + t • u_y = u_I := by
      calc (1 - t) • u_I + t • u_y
          = W_I.starProjection (P0 (ΨM ((1 - t) • u_I + t • u_y) - GN.p i₀)) := (hproj_ΨM _ h1W h1_dist).symm
        _ = W_I.starProjection (P0 (ΨM u_I - GN.p i₀)) :=
            congrArg (fun z => W_I.starProjection (P0 (z - GN.p i₀))) (heq.trans hΨ_uI.symm)
        _ = u_I := hproj_ΨM u_I huI_mem (by rw [sub_self, norm_zero]; linarith only [hS.hδ])
    have hty : t • (u_y - u_I) = 0 := by
      have : t • (u_y - u_I) = ((1 - t) • u_I + t • u_y) - u_I := by module
      rw [this, hproj_eq, sub_self]
    have huy_eq : u_y = u_I := sub_eq_zero.mp ((smul_eq_zero.mp hty).resolve_left ht.1.ne')
    have hyc : y = c_I := by
      rw [(hrepr y hy.1).2, show W_I.starProjection (P0 (y - GN.p i₀)) = u_y from rfl, huy_eq, hΨ_uI]
    have hFy := hbdry_F0 y hy
    rw [hyc] at hFy
    linarith only [hFy, hc_F, mul_pos (etaClear_pos n hn) (sq_pos_of_pos hS.hδ)]
  · intro t₁ ht₁ y₁ hy₁ t₂ ht₂ y₂ hy₂ heq
    let u₁ := W_I.starProjection (P0 (y₁ - GN.p i₀))
    let u₂ := W_I.starProjection (P0 (y₂ - GN.p i₀))
    have h1_dist : ‖((1 - t₁) • u_I + t₁ • u₁) - u_I‖ ≤ 3 * δ := by
      have : ((1 - t₁) • u_I + t₁ • u₁) - u_I = t₁ • (u₁ - u_I) := by module
      rw [this, norm_smul, Real.norm_of_nonneg ht₁.1.le]
      calc t₁ * ‖u₁ - u_I‖ ≤ 1 * (3 * δ) := mul_le_mul ht₁.2.le (hrepr y₁ hy₁.1).1.le (norm_nonneg _) zero_le_one
        _ = 3 * δ := one_mul _
    have h2_dist : ‖((1 - t₂) • u_I + t₂ • u₂) - u_I‖ ≤ 3 * δ := by
      have : ((1 - t₂) • u_I + t₂ • u₂) - u_I = t₂ • (u₂ - u_I) := by module
      rw [this, norm_smul, Real.norm_of_nonneg ht₂.1.le]
      calc t₂ * ‖u₂ - u_I‖ ≤ 1 * (3 * δ) := mul_le_mul ht₂.2.le (hrepr y₂ hy₂.1).1.le (norm_nonneg _) zero_le_one
        _ = 3 * δ := one_mul _
    have h1W : (1 - t₁) • u_I + t₁ • u₁ ∈ W_I :=
      W_I.add_mem (W_I.smul_mem _ huI_mem) (W_I.smul_mem _ (Submodule.starProjection_apply_mem W_I _))
    have h2W : (1 - t₂) • u_I + t₂ • u₂ ∈ W_I :=
      W_I.add_mem (W_I.smul_mem _ huI_mem) (W_I.smul_mem _ (Submodule.starProjection_apply_mem W_I _))
    have hproj_eq : (1 - t₁) • u_I + t₁ • u₁ = (1 - t₂) • u_I + t₂ • u₂ := by
      have hp := congrArg (fun x => W_I.starProjection (P0 (x - GN.p i₀))) heq
      dsimp only [cone_I] at hp
      rw [hproj_ΨM _ h1W h1_dist, hproj_ΨM _ h2W h2_dist] at hp
      exact hp
    have hscaled : t₁ • (u₁ - u_I) = t₂ • (u₂ - u_I) := by
      have h1 : t₁ • (u₁ - u_I) = ((1 - t₁) • u_I + t₁ • u₁) - u_I := by module
      have h2 : t₂ • (u₂ - u_I) = ((1 - t₂) • u_I + t₂ • u₂) - u_I := by module
      rw [h1, h2, hproj_eq]
    have hu₁_ne : u₁ ≠ u_I := by
      intro h; have : y₁ = c_I := by rw [(hrepr y₁ hy₁.1).2, show W_I.starProjection (P0 (y₁ - GN.p i₀)) = u₁ from rfl, h, hΨ_uI]
      have h0 := hbdry_F0 y₁ hy₁; rw [this] at h0; linarith only [h0, hc_F, mul_pos (etaClear_pos n hn) (sq_pos_of_pos hS.hδ)]
    have hu₂_ne : u₂ ≠ u_I := by
      intro h; have : y₂ = c_I := by rw [(hrepr y₂ hy₂.1).2, show W_I.starProjection (P0 (y₂ - GN.p i₀)) = u₂ from rfl, h, hΨ_uI]
      have h0 := hbdry_F0 y₂ hy₂; rw [this] at h0; linarith only [h0, hc_F, mul_pos (etaClear_pos n hn) (sq_pos_of_pos hS.hδ)]
    let r₁ := ‖u₁ - u_I‖
    let r₂ := ‖u₂ - u_I‖
    have hr₁_pos : 0 < r₁ := norm_pos_iff.mpr (sub_ne_zero.mpr hu₁_ne)
    have hr₂_pos : 0 < r₂ := norm_pos_iff.mpr (sub_ne_zero.mpr hu₂_ne)
    have hnorm_eq : t₁ * r₁ = t₂ * r₂ := by
      have h := congrArg norm hscaled
      rwa [norm_smul, norm_smul, Real.norm_of_nonneg ht₁.1.le, Real.norm_of_nonneg ht₂.1.le] at h
    let w := r₁⁻¹ • (u₁ - u_I)
    have hwW : w ∈ W_I := W_I.smul_mem _ (W_I.sub_mem (Submodule.starProjection_apply_mem W_I _) huI_mem)
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr₁_pos.le, inv_mul_cancel₀ hr₁_pos.ne']
    have hu₁_w : u_I + r₁ • w = u₁ := by dsimp only [w]; rw [smul_inv_smul₀ hr₁_pos.ne']; abel
    have hu₂_w : u_I + r₂ • w = u₂ := by
      have h1 : u₂ - u_I = (t₂⁻¹ * t₁) • (u₁ - u_I) := by
        rw [mul_smul, hscaled, inv_smul_smul₀ ht₂.1.ne']
      have h2 : t₂⁻¹ * t₁ = r₂ * r₁⁻¹ := by
        have ht2ne : t₂ ≠ 0 := ht₂.1.ne'
        have hr1ne : r₁ ≠ 0 := hr₁_pos.ne'
        field_simp; linarith only [hnorm_eq]
      have h3 : r₂ • w = u₂ - u_I := by rw [h1, h2]; dsimp only [w]; rw [smul_smul]
      rw [h3]; abel
    obtain ⟨R, _, _, _, hFneg, hFpos⟩ := hradio w hwW hw_norm
    have hr₁_lt : r₁ < 2.5 * δ := hdist_u y₁ hy₁.1
    have hr₂_lt : r₂ < 2.5 * δ := hdist_u y₂ hy₂.1
    have hR1 : R = r₁ := by
      have hF1 : F (ΨM (u_I + r₁ • w)) = 0 := by rw [hu₁_w, ← (hrepr y₁ hy₁.1).2]; exact hbdry_F0 y₁ hy₁
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith only [hF1, hFpos r₁ ⟨hlt, hr₁_lt.le⟩]
      · linarith only [hF1, hFneg r₁ ⟨hr₁_pos.le, hgt⟩]
    have hR2 : R = r₂ := by
      have hF2 : F (ΨM (u_I + r₂ • w)) = 0 := by rw [hu₂_w, ← (hrepr y₂ hy₂.1).2]; exact hbdry_F0 y₂ hy₂
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith only [hF2, hFpos r₂ ⟨hlt, hr₂_lt.le⟩]
      · linarith only [hF2, hFneg r₂ ⟨hr₂_pos.le, hgt⟩]
    have hr12 : r₁ = r₂ := hR1.symm.trans hR2
    have ht12 : t₁ = t₂ := mul_right_cancel₀ hr₂_pos.ne' (hr12 ▸ hnorm_eq)
    have hu12 : u₁ = u₂ := by rw [← hu₁_w, ← hu₂_w, hr12]
    have hy12 : y₁ = y₂ := by rw [(hrepr y₁ hy₁.1).2, (hrepr y₂ hy₂.1).2]; exact congrArg ΨM hu12
    exact ⟨ht12, hy12⟩
  · intro x hx hxne
    let u_x := W_I.starProjection (P0 (x - GN.p i₀))
    have hux_ne : u_x ≠ u_I := by
      intro h; apply hxne
      rw [(hrepr x hx.1).2, show W_I.starProjection (P0 (x - GN.p i₀)) = u_x from rfl, h, hΨ_uI]
    let r_x := ‖u_x - u_I‖
    have hrx_pos : 0 < r_x := norm_pos_iff.mpr (sub_ne_zero.mpr hux_ne)
    have hrx_lt : r_x < 2.5 * δ := hdist_u x hx.1
    let w := r_x⁻¹ • (u_x - u_I)
    have hwW : w ∈ W_I := W_I.smul_mem _ (W_I.sub_mem (Submodule.starProjection_apply_mem W_I _) huI_mem)
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hrx_pos.le, inv_mul_cancel₀ hrx_pos.ne']
    obtain ⟨R, hRpos, hRlt, hFR, _, hFpos⟩ := hradio w hwW hw_norm
    have hux_w : u_I + r_x • w = u_x := by dsimp only [w]; rw [smul_inv_smul₀ hrx_pos.ne']; abel
    have hFx_neg : F x < 0 := by
      rw [hF_def, Finset.sup'_lt_iff]
      intro j hj
      have hlt := (mem_voronoiCellInt_iff GN hi₀ hx.1).mp hx j (Finset.mem_sdiff.mp hj).2
      have hsq : ‖x - GN.p i₀‖ ^ 2 < ‖x - GN.p j‖ ^ 2 :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
      linarith only [hsq]
    have hrx_lt_R : r_x < R := by
      by_contra hge
      push Not at hge
      have hFge : 0 ≤ F (ΨM (u_I + r_x • w)) := by
        rcases eq_or_lt_of_le hge with rfl | hgt
        · rw [hFR]
        · exact (hFpos r_x ⟨hgt, hrx_lt.le⟩).le
      rw [hux_w, ← (hrepr x hx.1).2] at hFge
      linarith only [hFx_neg, hFge]
    let y := ΨM (u_I + R • w)
    have huR_W : u_I + R • w ∈ W_I := W_I.add_mem huI_mem (W_I.smul_mem _ hwW)
    have huR_d : ‖(u_I + R • w) - u_I‖ ≤ 3 * δ := by
      have : (u_I + R • w) - u_I = R • w := by abel
      rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg hRpos.le]; linarith only [hRlt, hS.hδ]
    have hy_bdry : y ∈ voronoiCellBdry GN I := hΨ_mem_bdry _ huR_W huR_d hFR
    refine ⟨r_x / R, ⟨div_pos hrx_pos hRpos, (div_lt_one hRpos).mpr hrx_lt_R⟩, y, hy_bdry, ?_⟩
    have hproj_y : W_I.starProjection (P0 (y - GN.p i₀)) = u_I + R • w := hproj_ΨM _ huR_W huR_d
    have hcomb : (1 - r_x / R) • u_I + (r_x / R) • (u_I + R • w) = u_x := by
      rw [← hux_w, smul_add, smul_smul, div_mul_cancel₀ _ hRpos.ne']
      module
    change ΨM ((1 - r_x / R) • u_I + (r_x / R) • W_I.starProjection (P0 (y - GN.p i₀))) = x
    rw [hproj_y, hcomb]
    exact (hrepr x hx.1).2.symm

/-- Star-shaped radial coning of every nonempty Voronoi face V_I with 1 ≤ |I| ≤ n. -/
theorem voronoiCell_star_coning {n m : ℕ} (hn : 0 < n) {M : Set (E m)} (hcomp : IsCompact M)
    {r₀ K δ : ℝ} (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (I : Finset (Fin GN.N)) (hIne : I.Nonempty) (hIcard : I.card ≤ n)
    (hne : (voronoiCell GN I).Nonempty) :
    ∃ (c_I : E m) (cone_I : ℝ → E m → E m),
      c_I ∈ voronoiCellInt GN I ∧
      (voronoiCellBdry GN I).Nonempty ∧
      ContinuousOn (fun p : ℝ × E m => cone_I p.1 p.2) (Set.Icc 0 1 ×ˢ voronoiCellBdry GN I) ∧
      (∀ y ∈ voronoiCellBdry GN I, cone_I 0 y = c_I ∧ cone_I 1 y = y) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ y ∈ voronoiCellBdry GN I, cone_I t y ∈ voronoiCellInt GN I) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ voronoiCellBdry GN I, cone_I t y ≠ c_I) ∧
      (∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ y₁ ∈ voronoiCellBdry GN I,
        ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ y₂ ∈ voronoiCellBdry GN I,
        cone_I t₁ y₁ = cone_I t₂ y₂ → t₁ = t₂ ∧ y₁ = y₂) ∧
      (∀ x ∈ voronoiCellInt GN I, x ≠ c_I →
        ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ voronoiCellBdry GN I, cone_I t y = x) := by
  classical
  rcases hIne with ⟨i₀, hi₀⟩
  obtain ⟨c_I, hc_cell, hc_clear⟩ := voronoiCell_positive_clearance hn hcomp hS GN I i₀ hi₀ hIcard hne
  let G0 := G (GN.p i₀) (GN.hpM i₀)
  let P0 := G0.L.toContinuousLinearMap.adjoint
  let q : Fin GN.N → E n := fun j => P0 (GN.p j - GN.p i₀)
  let S_I : Submodule ℝ (E n) := Submodule.span ℝ {u | ∃ i ∈ I.erase i₀, u = q i}
  let W_I : Submodule ℝ (E n) := S_Iᗮ
  let u_I : E n := W_I.starProjection (P0 (c_I - GN.p i₀))
  obtain ⟨ψ, hψ_mem, hψ_ref, hψ_prop, hψ_lip, hψ_repr⟩ :=
    curved_bisector_graph hn hS GN I i₀ hi₀ c_I hc_cell
  let ΨM : E n → E m := fun u => GN.p i₀ + G0.L (u + ψ u) + G0.φ (u + ψ u)
  let g : Fin GN.N → E m → ℝ := fun j x => (1 / 2 : ℝ) * (‖x - GN.p i₀‖ ^ 2 - ‖x - GN.p j‖ ^ 2)
  have hJout_ne : (Finset.univ \ I).Nonempty :=
    voronoiCell_outside_nonempty hn hS GN I ⟨i₀, hi₀⟩ hIcard hne
  let Jout := Finset.univ \ I
  let F : E m → ℝ := fun x => Jout.sup' hJout_ne (fun j => g j x)
  have hc_int : c_I ∈ voronoiCellInt GN I := by
    rw [mem_voronoiCellInt_iff GN hi₀ hc_cell]
    intro j hjI
    have hgj := hc_clear j hjI
    have hpos : 0 < etaClear n * δ ^ 2 := mul_pos (etaClear_pos n hn) (sq_pos_of_pos hS.hδ)
    nlinarith [norm_nonneg (c_I - GN.p i₀), norm_nonneg (c_I - GN.p j)]
  have hc_F : F c_I ≤ -etaClear n * δ ^ 2 := by
    rw [show F c_I = Jout.sup' hJout_ne (fun j => g j c_I) from rfl, Finset.sup'_le_iff]
    intro j hj; exact hc_clear j (Finset.mem_sdiff.mp hj).2
  have hΨ_uI : ΨM u_I = c_I := by
    have h1 := (hψ_repr c_I hc_cell).2.2
    exact h1.symm
  -- Helper: projection recovers u from ΨM u
  have hproj_ΨM : ∀ u ∈ W_I, ‖u - u_I‖ ≤ 3 * δ → W_I.starProjection (P0 (ΨM u - GN.p i₀)) = u := by
    intro u huW hu
    have hdiff : ΨM u - GN.p i₀ = G0.L (u + ψ u) + G0.φ (u + ψ u) := by simp only [ΨM]; abel
    have hP0 : P0 (ΨM u - GN.p i₀) = u + ψ u := by
      rw [hdiff, map_add, linearIsometry_adjoint_comp_self]
      have hφ0 : P0 (G0.φ (u + ψ u)) = 0 := by
        apply ext_inner_left ℝ; intro w
        rw [ContinuousLinearMap.adjoint_inner_right]
        change ⟪G0.L w, G0.φ (u + ψ u)⟫_ℝ = ⟪w, 0⟫_ℝ
        rw [G0.ortho, inner_zero_right]
      rw [hφ0, add_zero]
    rw [hP0, map_add]
    have h1 : W_I.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr huW
    have h2 : W_I.starProjection (ψ u) = 0 := by
      have hdecomp := Submodule.starProjection_add_starProjection_orthogonal (K := S_I) (ψ u)
      rw [Submodule.starProjection_eq_self_iff.mpr (hψ_mem u)] at hdecomp
      exact add_left_cancel (hdecomp.trans (add_zero (ψ u)).symm)
    rw [h1, h2, add_zero]
  -- Continuity of ΨM on {u ∈ W_I | ‖u - u_I‖ ≤ 3 * δ}
  have hΨM_cont : ContinuousOn ΨM {u ∈ (W_I : Set (E n)) | ‖u - u_I‖ ≤ 3 * δ} := by
    have hψ_cont : ContinuousOn ψ {u ∈ (W_I : Set (E n)) | ‖u - u_I‖ ≤ 3 * δ} := by
      rw [Metric.continuousOn_iff]
      intro u₁ hu₁ ε hε
      let Lc := 2 * ((n : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n) + 1
      have hLc : 0 < Lc := by have := gammaUnif_pos n; positivity
      refine ⟨ε / Lc, by positivity, fun u₂ hu₂ hd => ?_⟩
      rw [dist_eq_norm] at hd ⊢
      have hlip := hψ_lip u₂ hu₂.1 hu₂.2 u₁ hu₁.1 hu₁.2
      have hle : 2 * ((n : ℝ) * 162 * K ^ 2 * δ ^ 2 / gammaUnif n) * ‖u₂ - u₁‖ < Lc * (ε / Lc) := by
        have hnn : 0 ≤ ‖u₂ - u₁‖ := norm_nonneg _
        nlinarith [div_pos hε hLc]
      rw [mul_div_cancel₀ _ hLc.ne'] at hle
      exact lt_of_le_of_lt hlip hle
    have hsum_cont : ContinuousOn (fun u => u + ψ u) {u ∈ (W_I : Set (E n)) | ‖u - u_I‖ ≤ 3 * δ} :=
      continuousOn_id.add hψ_cont
    have hφ_cont : ContinuousOn G0.φ (Metric.ball (0 : E n) r₀) := by
      rw [Metric.continuousOn_iff]
      intro z₁ hz₁ ε hε
      let Lφ := K * (2 * r₀) + 1
      have hLφ : 0 < Lφ := by
        have hr₀_pos : 0 < r₀ := by linarith [hS.hr₀, hS.hδ]
        have hK_pos : 0 < K := by linarith [hS.hK]
        positivity
      refine ⟨ε / Lφ, by positivity, fun z₂ hz₂ hd => ?_⟩
      rw [dist_eq_norm] at hd ⊢
      have h1 := G0.φ_lip z₂ hz₂ z₁ hz₁
      have hz₁r : ‖z₁‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz₁
      have hz₂r : ‖z₂‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz₂
      have hKnn : 0 ≤ K := le_trans zero_le_one hS.hK
      have h2 : K * (‖z₂‖ + ‖z₁‖) * ‖z₂ - z₁‖ ≤ K * (2 * r₀) * ‖z₂ - z₁‖ := by gcongr; linarith
      have h3 : K * (2 * r₀) * ‖z₂ - z₁‖ < Lφ * (ε / Lφ) := by nlinarith [norm_nonneg (z₂ - z₁), div_pos hε hLφ]
      rw [mul_div_cancel₀ _ hLφ.ne'] at h3
      exact lt_of_le_of_lt (le_trans h1 h2) h3
    have hmaps : Set.MapsTo (fun u => u + ψ u) {u ∈ (W_I : Set (E n)) | ‖u - u_I‖ ≤ 3 * δ}
        (Metric.ball (0 : E n) r₀) := fun u hu => by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only
      linarith [(hψ_prop u hu.1 hu.2).2.1, hS.hr₀, hS.hδ]
    exact (continuousOn_const.add (G0.L.continuous.comp_continuousOn hsum_cont)).add
      (hφ_cont.comp hsum_cont hmaps)
  -- Radial analysis along any unit vector w ∈ W_I
  have hradial : ∀ w ∈ W_I, ‖w‖ = 1 →
      ∃ R : ℝ, 0 < R ∧ R < 2.5 * δ ∧
        F (ΨM (u_I + R • w)) = 0 ∧
        (∀ t ∈ Set.Ico (0 : ℝ) R, F (ΨM (u_I + t • w)) < 0) ∧
        (∀ t ∈ Set.Ioc R (2.5 * δ), 0 < F (ΨM (u_I + t • w))) :=
    fun w hwW hw_norm =>
      voronoiCell_radial_root hn hS GN I i₀ hi₀ hJout_ne c_I hc_cell hc_clear
        S_I W_I rfl u_I rfl ψ hψ_mem (fun u huW hud => (hψ_prop u huW hud).2) hψ_lip
        (hψ_repr c_I hc_cell).2.1 (hψ_repr c_I hc_cell).2.2 hΨM_cont w hwW hw_norm
  -- Helper: F(ΨM u) characterization of voronoiCell / Int / Bdry
  have hΨ_mem_cell : ∀ u ∈ W_I, ‖u - u_I‖ ≤ 3 * δ → F (ΨM u) ≤ 0 → ΨM u ∈ voronoiCell GN I := by
    intro u huW hud hFu
    have ⟨_, _, hyM, hy_equi⟩ := hψ_prop u huW hud
    refine ⟨hyM, fun i hi j => ?_⟩
    rw [hy_equi i hi]
    by_cases hjI : j ∈ I
    · rw [hy_equi j hjI]
    · have hgj : g j (ΨM u) ≤ 0 := le_trans (Finset.le_sup' (fun k => g k (ΨM u))
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjI⟩)) hFu
      dsimp only [g] at hgj
      nlinarith [norm_nonneg (ΨM u - GN.p i₀), norm_nonneg (ΨM u - GN.p j)]
  have hΨ_mem_int : ∀ u ∈ W_I, ‖u - u_I‖ ≤ 3 * δ → F (ΨM u) < 0 → ΨM u ∈ voronoiCellInt GN I := by
    intro u huW hud hFu
    have hcell := hΨ_mem_cell u huW hud hFu.le
    rw [mem_voronoiCellInt_iff GN hi₀ hcell]
    intro j hjI
    have hgj : g j (ΨM u) < 0 := lt_of_le_of_lt (Finset.le_sup' (fun k => g k (ΨM u))
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjI⟩)) hFu
    dsimp only [g] at hgj
    nlinarith [norm_nonneg (ΨM u - GN.p i₀), norm_nonneg (ΨM u - GN.p j)]
  have hΨ_mem_bdry : ∀ u ∈ W_I, ‖u - u_I‖ ≤ 3 * δ → F (ΨM u) = 0 → ΨM u ∈ voronoiCellBdry GN I := by
    intro u huW hud hFu
    have hcell := hΨ_mem_cell u huW hud hFu.le
    rw [mem_voronoiCellBdry_iff GN hi₀ hcell]
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hJout_ne (fun j => g j (ΨM u))
    refine ⟨j, (Finset.mem_sdiff.mp hj).2, ?_⟩
    have hgj : g j (ΨM u) = 0 := by rw [← hjeq]; exact hFu
    dsimp only [g] at hgj
    nlinarith [norm_nonneg (ΨM u - GN.p i₀), norm_nonneg (ΨM u - GN.p j)]
  have hbdry_F0 : ∀ y ∈ voronoiCellBdry GN I, F y = 0 := by
    intro y hy
    have hle : F y ≤ 0 := by
      rw [show F y = Jout.sup' hJout_ne (fun j => g j y) from rfl, Finset.sup'_le_iff]
      intro j _
      have h1 := hy.1.2 i₀ hi₀ j
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      dsimp only [g]; linarith
    obtain ⟨j, hjI, hjeq⟩ := (mem_voronoiCellBdry_iff GN hi₀ hy.1).mp hy
    have hge : 0 ≤ F y := by
      have hgj : g j y = 0 := by simp only [g, hjeq, sub_self, mul_zero]
      rw [← hgj]
      exact Finset.le_sup' (fun k => g k y) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjI⟩)
    exact le_antisymm hle hge
  have hbij := voronoiCell_cone_bij hn hS GN I i₀ hi₀ hJout_ne c_I hc_cell hc_int
    W_I P0 (linearIsometry_norm_adjoint_le G0.L) u_I rfl ΨM F rfl hc_F hΨ_uI hproj_ΨM
    (fun x hx => ⟨(hψ_repr x hx).1, (hψ_repr x hx).2.2⟩)
    hΨ_mem_int hΨ_mem_bdry hbdry_F0 hradial
  -- Define cone_I
  let cone_I : ℝ → E m → E m := fun t y =>
    ΨM ((1 - t) • u_I + t • W_I.starProjection (P0 (y - GN.p i₀)))
  refine ⟨c_I, cone_I, hc_int, ?_, ?_, ?_, hbij.1, hbij.2.1, hbij.2.2.1, hbij.2.2.2⟩
  · -- (voronoiCellBdry GN I).Nonempty
    have hdim_lt : Module.finrank ℝ S_I < n := by
      let imgs : Finset (E n) := (I.erase i₀).image q
      have hset : {u | ∃ i ∈ I.erase i₀, u = q i} = (imgs : Set (E n)) := by
        ext u; simp only [imgs, Finset.mem_coe, Finset.mem_image, Set.mem_setOf_eq, eq_comm]
      have h1 : Module.finrank ℝ S_I ≤ imgs.card := by
        rw [show S_I = Submodule.span ℝ (imgs : Set (E n)) from congrArg (Submodule.span ℝ) hset]
        simpa using finrank_span_le_card (imgs : Set (E n))
      have h2 : imgs.card ≤ (I.erase i₀).card := Finset.card_image_le
      have h3 : (I.erase i₀).card = I.card - 1 := Finset.card_erase_of_mem hi₀
      have h4 : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
      omega
    have hW_pos : 0 < Module.finrank ℝ W_I := by
      have hsum := Submodule.finrank_add_finrank_orthogonal S_I
      rw [finrank_euclideanSpace_fin] at hsum
      change 0 < Module.finrank ℝ S_Iᗮ
      omega
    have : Nontrivial W_I := Module.nontrivial_of_finrank_pos hW_pos
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W_I)
    let w : E n := ‖w₀.1‖⁻¹ • w₀.1
    have hw_mem : w ∈ W_I := W_I.smul_mem _ w₀.2
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (fun h => hw₀ (Subtype.ext h)))]
    obtain ⟨R, hRpos, hRlt, hFR, _, _⟩ := hradial w hw_mem hw_norm
    refine ⟨ΨM (u_I + R • w), hΨ_mem_bdry _ (W_I.add_mem (Submodule.starProjection_apply_mem W_I _)
      (W_I.smul_mem _ hw_mem)) ?_ hFR⟩
    have : (u_I + R • w) - u_I = R • w := by abel
    rw [this, norm_smul, hw_norm, mul_one, Real.norm_of_nonneg hRpos.le]; linarith only [hRlt, hS.hδ]
  · -- ContinuousOn cone_I (Icc 0 1 × bdry)
    let f_arg : ℝ × E m → E n := fun p => (1 - p.1) • u_I + p.1 • W_I.starProjection (P0 (p.2 - GN.p i₀))
    have hf_cont : Continuous f_arg :=
      ((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul (W_I.starProjection.continuous.comp
          (P0.continuous.comp (continuous_snd.sub continuous_const))))
    have hmaps : Set.MapsTo f_arg (Set.Icc 0 1 ×ˢ voronoiCellBdry GN I)
        {u ∈ (W_I : Set (E n)) | ‖u - u_I‖ ≤ 3 * δ} := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      refine ⟨W_I.add_mem (W_I.smul_mem _ (Submodule.starProjection_apply_mem W_I _))
        (W_I.smul_mem _ (Submodule.starProjection_apply_mem W_I _)), ?_⟩
      have hdiff : f_arg (t, y) - u_I = t • (W_I.starProjection (P0 (y - GN.p i₀)) - u_I) := by
        simp only [f_arg]; module
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht.1]
      have hy_dist := (hψ_repr y hy.1).1
      calc t * ‖W_I.starProjection (P0 (y - GN.p i₀)) - u_I‖
          ≤ 1 * (3 * δ) := mul_le_mul ht.2 hy_dist.le (norm_nonneg _) zero_le_one
        _ = 3 * δ := one_mul _
    exact hΨM_cont.comp hf_cont.continuousOn hmaps
  · -- cone_I 0 y = c_I ∧ cone_I 1 y = y
    intro y hy
    constructor
    · simp only [cone_I, sub_zero, one_smul, zero_smul, add_zero, hΨ_uI]
    · simp only [cone_I, sub_self, zero_smul, one_smul, zero_add]
      exact (hψ_repr y hy.1).2.2.symm

/-! #### Module 5: Barycentric Subdivision and Downward Coning Homeomorphism -/

private lemma ofLp_eq_inner_stdBasis {d : ℕ} (x : E d) (a : Fin d) :
    x.ofLp a = ⟪stdBasis a, x⟫_ℝ := by
  simp [stdBasis, EuclideanSpace.inner_single_left]

private lemma abs_ofLp_sub_le_norm {d : ℕ} (x y : E d) (a : Fin d) :
    |x.ofLp a - y.ofLp a| ≤ ‖x - y‖ := by
  have h1 : x.ofLp a - y.ofLp a = ⟪stdBasis a, x - y⟫_ℝ := by
    rw [ofLp_eq_inner_stdBasis, ofLp_eq_inner_stdBasis, inner_sub_right]
  rw [h1]
  exact le_trans (abs_real_inner_le_norm _ _) (by rw [stdBasis_orthonormal.1 a, one_mul])

private lemma continuous_ofLp {d : ℕ} (a : Fin d) :
    Continuous (fun x : E d => x.ofLp a) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  exact ⟨ε, hε, fun y hy => lt_of_le_of_lt (by simpa [Real.dist_eq, dist_eq_norm] using abs_ofLp_sub_le_norm y x a) hy⟩

private lemma continuousOn_of_finite {α β : Type*} [TopologicalSpace α] [T1Space α]
    [TopologicalSpace β] {f : α → β} {s : Set α} (hs : s.Finite) :
    ContinuousOn f s := by
  intro x _
  have hcl : IsClosed (s \ {x}) := hs.diff.isClosed
  have hmem : (s \ {x})ᶜ ∈ 𝓝 x := hcl.isOpen_compl.mem_nhds (by simp)
  have heq : f =ᶠ[𝓝[s] x] fun _ => f x := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hmem] with y hy hys
    have hyx : y = x := by
      by_contra hne
      exact hy ⟨hys, hne⟩
    rw [hyx]
  exact continuousWithinAt_const.congr_of_eventuallyEq heq rfl

private lemma continuousOn_union_isClosed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s t : Set α} (hs : IsClosed s) (ht : IsClosed t)
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) :
    ContinuousOn f (s ∪ t) := by
  intro x _
  rw [ContinuousWithinAt, nhdsWithin_union, Filter.tendsto_sup]
  constructor
  · by_cases hxs : x ∈ s
    · exact hfs x hxs
    · have hbot : 𝓝[s] x = ⊥ := Filter.inf_principal_eq_bot.mpr (hs.isOpen_compl.mem_nhds hxs)
      rw [hbot]; exact Filter.tendsto_bot
  · by_cases hxt : x ∈ t
    · exact hft x hxt
    · have hbot : 𝓝[t] x = ⊥ := Filter.inf_principal_eq_bot.mpr (ht.isOpen_compl.mem_nhds hxt)
      rw [hbot]; exact Filter.tendsto_bot

private lemma continuousOn_finset_biUnion_isClosed {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (T : Finset ι) (A : ι → Set α)
    (hclosed : ∀ i ∈ T, IsClosed (A i)) (hcont : ∀ i ∈ T, ContinuousOn f (A i)) :
    ContinuousOn f (⋃ i ∈ T, A i) := by
  classical
  induction T using Finset.induction with
  | empty => simp [continuousOn_empty]
  | insert a s ha ih =>
    have hEq : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext x; simp
    rw [hEq]
    have hcs : IsClosed (⋃ i ∈ s, A i) :=
      s.finite_toSet.isClosed_biUnion fun i hi => hclosed i (Finset.mem_insert_of_mem hi)
    exact continuousOn_union_isClosed (hclosed a (Finset.mem_insert_self a s)) hcs
      (hcont a (Finset.mem_insert_self a s))
      (ih (fun i hi => hclosed i (Finset.mem_insert_of_mem hi))
          (fun i hi => hcont i (Finset.mem_insert_of_mem hi)))

private lemma voronoiCell_cover {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) {x : E m} (hx : x ∈ M) :
    ∃ I : Finset (Fin GN.N), I.Nonempty ∧ x ∈ voronoiCellInt GN I := by
  classical
  have huniv : (Finset.univ : Finset (Fin GN.N)).Nonempty :=
    ⟨⟨0, GN.hN⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun j => ‖x - GN.p j‖) huniv
  let I : Finset (Fin GN.N) := Finset.univ.filter (fun j => ‖x - GN.p j‖ = ‖x - GN.p i₀‖)
  have hi₀I : i₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hxcell : x ∈ voronoiCell GN I := by
    refine ⟨hx, fun i hi j => ?_⟩
    have hi_eq : ‖x - GN.p i‖ = ‖x - GN.p i₀‖ := (Finset.mem_filter.mp hi).2
    rw [hi_eq]
    exact hi₀_min j (Finset.mem_univ j)
  refine ⟨I, ⟨i₀, hi₀I⟩, ?_⟩
  rw [mem_voronoiCellInt_iff GN hi₀I hxcell]
  intro j hjI
  have hne : ‖x - GN.p j‖ ≠ ‖x - GN.p i₀‖ := fun h => hjI (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
  exact lt_of_le_of_ne (hi₀_min j (Finset.mem_univ j)) (Ne.symm hne)

private lemma voronoiCellInt_disjoint {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) {I J : Finset (Fin GN.N)}
    (hI : I.Nonempty) (hJ : J.Nonempty) {x : E m}
    (hxI : x ∈ voronoiCellInt GN I) (hxJ : x ∈ voronoiCellInt GN J) :
    I = J := by
  rcases hI with ⟨i₀, hi₀⟩
  rcases hJ with ⟨j₀, hj₀⟩
  have hIJ : I ⊆ J := by
    intro i hi
    by_contra hiJ
    have hlt := (mem_voronoiCellInt_iff GN hj₀ hxJ.1).mp hxJ i hiJ
    have hle := hxI.1.2 i hi j₀
    linarith
  have hJI : J ⊆ I := by
    intro j hj
    by_contra hjI
    have hlt := (mem_voronoiCellInt_iff GN hi₀ hxI.1).mp hxI j hjI
    have hle := hxJ.1.2 j hj i₀
    linarith
  exact Finset.Subset.antisymm hIJ hJI

private lemma voronoiCellBdry_eq_biUnion {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) (I : Finset (Fin GN.N)) :
    voronoiCellBdry GN I =
      ⋃ J ∈ Finset.univ.filter (fun J : Finset (Fin GN.N) => I ⊂ J), voronoiCell GN J := by
  ext y
  simp only [voronoiCellBdry, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, J, hIJ, hyJ⟩; exact ⟨J, hIJ, hyJ⟩
  · rintro ⟨J, hIJ, hyJ⟩; exact ⟨voronoiCell_mono GN hIJ.subset hyJ, J, hIJ, hyJ⟩

private lemma voronoiCellBdry_isCompact {n m : ℕ} {M : Set (E m)} (hcomp : IsCompact M)
    {r₀ K δ : ℝ} {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) (I : Finset (Fin GN.N)) :
    IsCompact (voronoiCellBdry GN I) := by
  rw [voronoiCellBdry_eq_biUnion]
  exact (Finset.finite_toSet _).isCompact_biUnion fun J _ => voronoiCell_isCompact hcomp GN J

private noncomputable def validFaces {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) : Finset (Finset (Fin GN.N)) :=
  letI := Classical.decPred (fun I : Finset (Fin GN.N) => I.Nonempty ∧ (voronoiCell GN I).Nonempty)
  Finset.univ.filter (fun I : Finset (Fin GN.N) => I.Nonempty ∧ (voronoiCell GN I).Nonempty)

private lemma mem_validFaces_iff {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) (I : Finset (Fin GN.N)) :
    I ∈ validFaces GN ↔ I.Nonempty ∧ (voronoiCell GN I).Nonempty := by
  simp [validFaces]

private def baryChainFaces {d : ℕ} {α : Type*} {F : Finset (Finset α)}
    (e : Fin d ≃ {I : Finset α // I ∈ F}) :
    Set (Finset (Fin d)) :=
  {s | s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, (e a).1 ⊆ (e b).1 ∨ (e b).1 ⊆ (e a).1}

private lemma baryChainFaces_ne {d : ℕ} {α : Type*} {F : Finset (Finset α)}
    (e : Fin d ≃ {I : Finset α // I ∈ F}) :
    ∀ s ∈ baryChainFaces e, s.Nonempty := fun _ hs => hs.1

private lemma baryChainFaces_down {d : ℕ} {α : Type*} {F : Finset (Finset α)}
    (e : Fin d ≃ {I : Finset α // I ∈ F}) :
    ∀ s ∈ baryChainFaces e, ∀ t ⊆ s, t.Nonempty → t ∈ baryChainFaces e :=
  fun _ hs _ hts htne => ⟨htne, fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩

private lemma baryComplex_facets_card {n m : ℕ} (hn : 0 < n) {M : Set (E m)} (hcomp : IsCompact M)
    {r₀ K δ : ℝ} (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) :
    let e : Fin (validFaces GN).card ≃ validFaces GN := (validFaces GN).equivFin.symm
    let K_c := stdBasisComplex (baryChainFaces e) (baryChainFaces_ne e) (baryChainFaces_down e)
    ∀ s ∈ K_c.facets, s.card = n + 1 := by
  classical
  intro e K_c s_img hs_facet
  rw [stdBasisComplex_mem_facets_iff] at hs_facet
  rcases hs_facet with ⟨s, hs_chain, rfl, hs_max⟩
  rw [Finset.card_image_of_injective s stdBasis_injective]
  let valOf : Fin (validFaces GN).card → Finset (Fin GN.N) := fun a => (e a).1
  have hval_inj : Function.Injective valOf := fun a b hab => e.injective (Subtype.ext hab)
  let C : Finset (Finset (Fin GN.N)) := s.image valOf
  have hC_card : C.card = s.card := Finset.card_image_of_injective s hval_inj
  have hC_ne : C.Nonempty := hs_chain.1.image valOf
  have hC_valid : ∀ I ∈ C, I ∈ validFaces GN := by
    intro I hI
    rcases Finset.mem_image.mp hI with ⟨a, _, rfl⟩
    exact (e a).2
  have hC_comp : ∀ I ∈ C, ∀ J ∈ C, I ⊆ J ∨ J ⊆ I := by
    intro I hI J hJ
    rcases Finset.mem_image.mp hI with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hJ with ⟨b, hb, rfl⟩
    exact hs_chain.2 a ha b hb
  have hcard_inj : Set.InjOn Finset.card (C : Set (Finset (Fin GN.N))) := by
    intro I hI J hJ hEq
    rcases hC_comp I hI J hJ with hsub | hsub
    · exact Finset.eq_of_subset_of_card_le hsub hEq.ge
    · exact (Finset.eq_of_subset_of_card_le hsub hEq.le).symm
  have hcards_eq : C.image Finset.card = Finset.Icc 1 (n + 1) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨I, hIC, rfl⟩
      have hIv := (mem_validFaces_iff GN I).mp (hC_valid I hIC)
      exact ⟨Finset.card_pos.mpr hIv.1, voronoiCell_card_le hn hS GN hIv.2⟩
    · rintro ⟨hk1, hkn⟩
      by_contra hnot
      have hne_k : ∀ I ∈ C, I.card ≠ k := fun I hIC hEq => hnot ⟨I, hIC, hEq⟩
      let C_lt := C.filter (fun I => I.card < k)
      let C_gt := C.filter (fun I => k < I.card)
      have hadd_contra : ∀ T : Finset (Fin GN.N), T ∈ validFaces GN → T ∉ C →
          (∀ J ∈ C, T ⊆ J ∨ J ⊆ T) → False := by
        intro T hTv hTnot hTcomp
        let aT : Fin (validFaces GN).card := e.symm ⟨T, hTv⟩
        have haT_val : (e aT).1 = T := by simp [aT]
        have haT_not : aT ∉ s := fun h => hTnot (haT_val ▸ Finset.mem_image_of_mem valOf h)
        have hins_mem : insert aT s ∈ baryChainFaces e := by
          refine ⟨Finset.insert_nonempty _ _, fun a ha b hb => ?_⟩
          rcases Finset.mem_insert.mp ha with rfl | has <;>
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact Or.inl Finset.Subset.rfl
          · rw [haT_val]; exact hTcomp _ (Finset.mem_image_of_mem valOf hbs)
          · rw [haT_val]; exact (hTcomp _ (Finset.mem_image_of_mem valOf has)).symm
          · exact hs_chain.2 a has b hbs
        have hEq := hs_max (insert aT s) hins_mem (Finset.subset_insert aT s)
        exact haT_not (hEq ▸ Finset.mem_insert_self aT s)
      by_cases hgt : C_gt.Nonempty
      · obtain ⟨I_min, hImin_mem, hImin_le⟩ := Finset.exists_min_image C_gt Finset.card hgt
        have hIminC : I_min ∈ C := (Finset.mem_filter.mp hImin_mem).1
        have hImin_gt : k < I_min.card := (Finset.mem_filter.mp hImin_mem).2
        have hImin_v := (mem_validFaces_iff GN I_min).mp (hC_valid I_min hIminC)
        by_cases hlt : C_lt.Nonempty
        · obtain ⟨I_max, hImax_mem, hImax_ge⟩ := Finset.exists_max_image C_lt Finset.card hlt
          have hImaxC : I_max ∈ C := (Finset.mem_filter.mp hImax_mem).1
          have hImax_lt : I_max.card < k := (Finset.mem_filter.mp hImax_mem).2
          have hsub_mm : I_max ⊆ I_min := by
            rcases hC_comp I_max hImaxC I_min hIminC with h | h
            · exact h
            · have := Finset.card_le_card h; omega
          have hdiff_card : k - I_max.card ≤ (I_min \ I_max).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_mm]; omega
          obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hdiff_card
          let T := I_max ∪ D
          have hdisj : Disjoint I_max D :=
            Disjoint.mono_right hDsub disjoint_sdiff_self_right
          have hTcard : T.card = k := by
            rw [Finset.card_union_of_disjoint hdisj, hDcard]; omega
          have hTsub : T ⊆ I_min := Finset.union_subset hsub_mm (hDsub.trans Finset.sdiff_subset)
          have hTv : T ∈ validFaces GN := (mem_validFaces_iff GN T).mpr
            ⟨Finset.card_pos.mp (by omega), hImin_v.2.mono (voronoiCell_mono GN hTsub)⟩
          have hTnot : T ∉ C := fun hTC => hne_k T hTC hTcard
          apply hadd_contra T hTv hTnot
          intro J hJC
          rcases lt_or_gt_of_ne (hne_k J hJC) with hJlt | hJgt
          · right
            have hJmem : J ∈ C_lt := Finset.mem_filter.mpr ⟨hJC, hJlt⟩
            have hJle := hImax_ge J hJmem
            have hJImax : J ⊆ I_max := by
              rcases hC_comp J hJC I_max hImaxC with h | h
              · exact h
              · exact (Finset.eq_of_subset_of_card_le h hJle).symm.subset
            exact hJImax.trans Finset.subset_union_left
          · left
            have hJmem : J ∈ C_gt := Finset.mem_filter.mpr ⟨hJC, hJgt⟩
            have hJge := hImin_le J hJmem
            have hIminJ : I_min ⊆ J := by
              rcases hC_comp I_min hIminC J hJC with h | h
              · exact h
              · exact (Finset.eq_of_subset_of_card_le h hJge).symm.subset
            exact hTsub.trans hIminJ
        · rw [Finset.not_nonempty_iff_eq_empty] at hlt
          obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (le_of_lt hImin_gt)
          have hTv : T ∈ validFaces GN := (mem_validFaces_iff GN T).mpr
            ⟨Finset.card_pos.mp (by omega), hImin_v.2.mono (voronoiCell_mono GN hTsub)⟩
          have hTnot : T ∉ C := fun hTC => hne_k T hTC hTcard
          apply hadd_contra T hTv hTnot
          intro J hJC
          left
          have hJgt : k < J.card := by
            rcases lt_or_gt_of_ne (hne_k J hJC) with hJlt | hJgt
            · exfalso
              have : J ∈ C_lt := Finset.mem_filter.mpr ⟨hJC, hJlt⟩
              rw [hlt] at this; exact Finset.notMem_empty J this
            · exact hJgt
          have hJge := hImin_le J (Finset.mem_filter.mpr ⟨hJC, hJgt⟩)
          have hIminJ : I_min ⊆ J := by
            rcases hC_comp I_min hIminC J hJC with h | h
            · exact h
            · exact (Finset.eq_of_subset_of_card_le h hJge).symm.subset
          exact hTsub.trans hIminJ
      · rw [Finset.not_nonempty_iff_eq_empty] at hgt
        have hlt : C_lt.Nonempty := by
          rcases hC_ne with ⟨I₀, hI₀⟩
          refine ⟨I₀, Finset.mem_filter.mpr ⟨hI₀, ?_⟩⟩
          rcases lt_or_gt_of_ne (hne_k I₀ hI₀) with h | h
          · exact h
          · exfalso
            have : I₀ ∈ C_gt := Finset.mem_filter.mpr ⟨hI₀, h⟩
            rw [hgt] at this; exact Finset.notMem_empty I₀ this
        obtain ⟨I_max, hImax_mem, hImax_ge⟩ := Finset.exists_max_image C_lt Finset.card hlt
        have hImaxC : I_max ∈ C := (Finset.mem_filter.mp hImax_mem).1
        have hImax_lt : I_max.card < k := (Finset.mem_filter.mp hImax_mem).2
        have hImax_v := (mem_validFaces_iff GN I_max).mp (hC_valid I_max hImaxC)
        obtain ⟨_, _, _, hbdry_ne, _⟩ :=
          voronoiCell_star_coning hn hcomp hS GN I_max hImax_v.1 (by omega) hImax_v.2
        rcases hbdry_ne with ⟨y, _, J₀, hImaxJ₀, hyJ₀⟩
        obtain ⟨j₀, hj₀J₀, hj₀not⟩ := Finset.exists_of_ssubset hImaxJ₀
        let T := insert j₀ I_max
        have hTsub : T ⊆ J₀ := Finset.insert_subset_iff.mpr ⟨hj₀J₀, hImaxJ₀.subset⟩
        have hTv : T ∈ validFaces GN := (mem_validFaces_iff GN T).mpr
          ⟨Finset.insert_nonempty _ _, ⟨y, voronoiCell_mono GN hTsub hyJ₀⟩⟩
        have hTcard : T.card = I_max.card + 1 := Finset.card_insert_of_notMem hj₀not
        have hTnot : T ∉ C := by
          intro hTC
          have hTlt : T.card < k := by
            rcases lt_or_gt_of_ne (hne_k T hTC) with h | h
            · exact h
            · exfalso
              have : T ∈ C_gt := Finset.mem_filter.mpr ⟨hTC, h⟩
              rw [hgt] at this; exact Finset.notMem_empty T this
          have hTle := hImax_ge T (Finset.mem_filter.mpr ⟨hTC, hTlt⟩)
          omega
        apply hadd_contra T hTv hTnot
        intro J hJC
        right
        have hJlt : J.card < k := by
          rcases lt_or_gt_of_ne (hne_k J hJC) with h | h
          · exact h
          · exfalso
            have : J ∈ C_gt := Finset.mem_filter.mpr ⟨hJC, h⟩
            rw [hgt] at this; exact Finset.notMem_empty J this
        have hJle := hImax_ge J (Finset.mem_filter.mpr ⟨hJC, hJlt⟩)
        have hJImax : J ⊆ I_max := by
          rcases hC_comp J hJC I_max hImaxC with h | h
          · exact h
          · exact (Finset.eq_of_subset_of_card_le h hJle).symm.subset
        exact hJImax.trans (Finset.subset_insert j₀ I_max)
  rw [← hC_card, ← Finset.card_image_of_injOn hcard_inj, hcards_eq, Nat.card_Icc]
  omega

private def baryKGe {d : ℕ} {α : Type*} {F : Finset (Finset α)}
    (e : Fin d ≃ {I : Finset α // I ∈ F}) (k : ℕ) : Set (E d) :=
  {x ∈ (stdBasisComplex (baryChainFaces e) (baryChainFaces_ne e) (baryChainFaces_down e)).space |
    ∀ a : Fin d, x.ofLp a ≠ 0 → k ≤ (e a).1.card}

private def baryKCell {d : ℕ} {α : Type*} {F : Finset (Finset α)}
    (e : Fin d ≃ {I : Finset α // I ∈ F}) (I : Finset α) : Set (E d) :=
  {x ∈ (stdBasisComplex (baryChainFaces e) (baryChainFaces_ne e) (baryChainFaces_down e)).space |
    ∀ a : Fin d, x.ofLp a ≠ 0 → I ⊆ (e a).1}

private def baryMGe {n m : ℕ} {M : Set (E m)} {r₀ K δ : ℝ}
    {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) (k : ℕ) : Set (E m) :=
  ⋃ I ∈ (validFaces GN).filter (fun I => k ≤ I.card), voronoiCell GN I

private lemma baryKGe_isClosed {d : ℕ} {α : Type*} {F : Finset (Finset α)}
    (e : Fin d ≃ {I : Finset α // I ∈ F}) (k : ℕ) :
    IsClosed (baryKGe e k) := by
  have hEq : baryKGe e k =
      (stdBasisComplex (baryChainFaces e) (baryChainFaces_ne e) (baryChainFaces_down e)).space ∩
      ⋂ (a : Fin d) (_ : (e a).1.card < k), {x : E d | x.ofLp a = 0} := by
    ext x
    simp only [baryKGe, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun a ha => ?_⟩
      by_contra hne
      have := h a hne; omega
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun a hne => ?_⟩
      by_contra hlt
      exact hne (h a (by omega))
  rw [hEq]
  refine (stdBasisComplex_isCompact_space _ _ _).isClosed.inter
    (isClosed_iInter fun a => isClosed_iInter fun _ => ?_)
  exact isClosed_eq (continuous_ofLp a) continuous_const

private lemma baryKCell_isClosed {d : ℕ} {α : Type*} {F : Finset (Finset α)}
    (e : Fin d ≃ {I : Finset α // I ∈ F}) (I : Finset α) :
    IsClosed (baryKCell e I) := by
  have hEq : baryKCell e I =
      (stdBasisComplex (baryChainFaces e) (baryChainFaces_ne e) (baryChainFaces_down e)).space ∩
      ⋂ (a : Fin d) (_ : ¬ I ⊆ (e a).1), {x : E d | x.ofLp a = 0} := by
    ext x
    simp only [baryKCell, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun a ha => ?_⟩
      by_contra hne
      exact ha (h a hne)
    · rintro ⟨hx, h⟩
      refine ⟨hx, fun a hne => ?_⟩
      by_contra hnot
      exact hne (h a hnot)
  rw [hEq]
  refine (stdBasisComplex_isCompact_space _ _ _).isClosed.inter
    (isClosed_iInter fun a => isClosed_iInter fun _ => ?_)
  exact isClosed_eq (continuous_ofLp a) continuous_const

private lemma baryKGe_eq_union {d : ℕ} {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (e : Fin d ≃ {I : Finset α // I ∈ F}) (k : ℕ) :
    baryKGe e k = baryKGe e (k + 1) ∪
      ⋃ a ∈ Finset.univ.filter (fun a : Fin d => (e a).1.card = k), baryKCell e (e a).1 := by
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    by_cases hx1 : x ∈ baryKGe e (k + 1)
    · exact Or.inl hx1
    · right
      simp only [baryKGe, Set.mem_setOf_eq, hx.1, true_and, not_forall] at hx1
      rcases hx1 with ⟨a₀, hne₀, hnot⟩
      have hcard₀ : (e a₀).1.card = k := by have := hx.2 a₀ hne₀; omega
      refine ⟨a₀, hcard₀, hx.1, fun a hne => ?_⟩
      obtain ⟨_, _, s, hs_chain, hsupp⟩ := (stdBasisComplex_mem_space_iff _ _ _ x).mp hx.1
      rcases hs_chain.2 a₀ (hsupp a₀ hne₀) a (hsupp a hne) with hsub | hsub
      · exact hsub
      · have hle : k ≤ (e a).1.card := hx.2 a hne
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm.subset
  · rintro (hx1 | ⟨a₀, hcard₀, hxcell⟩)
    · exact ⟨hx1.1, fun a hne => Nat.le_of_succ_le (hx1.2 a hne)⟩
    · exact ⟨hxcell.1, fun a hne => hcard₀ ▸ Finset.card_le_card (hxcell.2 a hne)⟩

private noncomputable def baryProj {d : ℕ} (a₀ : Fin d) (x : E d) : E d :=
  (1 - x.ofLp a₀)⁻¹ • (x - (x.ofLp a₀) • stdBasis a₀)

private lemma baryProj_ofLp {d : ℕ} (a₀ : Fin d) (x : E d) (a : Fin d) :
    (baryProj a₀ x).ofLp a =
      if a = a₀ then 0 else (1 - x.ofLp a₀)⁻¹ * x.ofLp a := by
  change (1 - x.ofLp a₀)⁻¹ * (x.ofLp a - x.ofLp a₀ * (stdBasis a₀).ofLp a) = _
  simp only [stdBasis, PiLp.single_apply]
  split_ifs with h
  · subst h; ring
  · ring

private lemma baryProj_of_zero {d : ℕ} (a₀ : Fin d) (x : E d) (hx : x.ofLp a₀ = 0) :
    baryProj a₀ x = x := by
  simp [baryProj, hx]

private lemma baryProj_reconstruct {d : ℕ} (a₀ : Fin d) (x : E d) (hx : x.ofLp a₀ ≠ 1) :
    (x.ofLp a₀) • stdBasis a₀ + (1 - x.ofLp a₀) • baryProj a₀ x = x := by
  have hne : 1 - x.ofLp a₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  simp only [baryProj, smul_inv_smul₀ hne]
  abel

private lemma baryProj_mem {d : ℕ} {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (e : Fin d ≃ {I : Finset α // I ∈ F}) (a₀ : Fin d) {k : ℕ} (hcard : (e a₀).1.card = k)
    {x : E d} (hx : x ∈ baryKCell e (e a₀).1) (hxlt : x.ofLp a₀ < 1) :
    baryProj a₀ x ∈ baryKCell e (e a₀).1 ∩ baryKGe e (k + 1) := by
  classical
  obtain ⟨hx0, hx1, s, hs_chain, hsupp⟩ := (stdBasisComplex_mem_space_iff _ _ _ x).mp hx.1
  have hpos : 0 < 1 - x.ofLp a₀ := by linarith
  have hp_nonneg : ∀ a : Fin d, 0 ≤ (baryProj a₀ x).ofLp a := by
    intro a; rw [baryProj_ofLp]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr hpos.le) (hx0 a)
  have hp_sum : ∑ a : Fin d, (baryProj a₀ x).ofLp a = 1 := by
    simp_rw [baryProj_ofLp]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.mul_sum]
    have hsum_rest : ∑ a ∈ Finset.univ.filter (fun a : Fin d => a ≠ a₀), x.ofLp a = 1 - x.ofLp a₀ := by
      have h1 := Finset.add_sum_erase Finset.univ (fun a : Fin d => x.ofLp a) (Finset.mem_univ a₀)
      have hfilt : Finset.univ.filter (fun a : Fin d => a ≠ a₀) = Finset.univ.erase a₀ := by
        ext a; simp [Finset.mem_erase]
      rw [hfilt]; linarith
    rw [hsum_rest, inv_mul_cancel₀ hpos.ne']
  have hp_supp : ∀ a : Fin d, (baryProj a₀ x).ofLp a ≠ 0 → a ≠ a₀ ∧ x.ofLp a ≠ 0 := by
    intro a hne
    rw [baryProj_ofLp] at hne
    by_cases ha : a = a₀
    · simp [ha] at hne
    · rw [if_neg ha] at hne
      exact ⟨ha, right_ne_zero_of_mul hne⟩
  have hp_space : baryProj a₀ x ∈
      (stdBasisComplex (baryChainFaces e) (baryChainFaces_ne e) (baryChainFaces_down e)).space := by
    rw [stdBasisComplex_mem_space_iff]
    exact ⟨hp_nonneg, hp_sum, s, hs_chain, fun a hne => hsupp a (hp_supp a hne).2⟩
  refine ⟨⟨hp_space, fun a hne => hx.2 a (hp_supp a hne).2⟩, hp_space, fun a hne => ?_⟩
  have ⟨hana, hxne⟩ := hp_supp a hne
  have hsub : (e a₀).1 ⊆ (e a).1 := hx.2 a hxne
  have hneq : (e a₀).1 ≠ (e a).1 := fun hEq => hana (e.injective (Subtype.ext hEq)).symm
  have hssub : (e a₀).1 ⊂ (e a).1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩
  have hlt := Finset.card_lt_card hssub
  omega

private lemma bary_base_case {n m : ℕ} (hn : 0 < n) {M : Set (E m)}
    {r₀ K δ : ℝ} (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G) :
    let e : Fin (validFaces GN).card ≃ validFaces GN := (validFaces GN).equivFin.symm
    ∃ h : E (validFaces GN).card → E m,
      ContinuousOn h (baryKGe e (n + 1)) ∧
      Set.BijOn h (baryKGe e (n + 1)) (baryMGe GN (n + 1)) ∧
      ∀ x ∈ baryKGe e (n + 1), ∀ I ∈ validFaces GN, n + 1 ≤ I.card →
        (h x ∈ voronoiCell GN I ↔ x ∈ baryKCell e I) := by
  classical
  intro e
  let pt : Fin (validFaces GN).card → E m := fun a =>
    Classical.choose ((mem_validFaces_iff GN (e a).1).mp (e a).2).2
  have hpt_mem : ∀ a, pt a ∈ voronoiCell GN (e a).1 := fun a =>
    Classical.choose_spec ((mem_validFaces_iff GN (e a).1).mp (e a).2).2
  let h : E (validFaces GN).card → E m := fun x =>
    if hx : ∃ a, x = stdBasis a then pt (Classical.choose hx) else 0
  have hh_std : ∀ a, h (stdBasis a) = pt a := by
    intro a
    have hex : ∃ b, stdBasis a = stdBasis b := ⟨a, rfl⟩
    simp only [h, dif_pos hex]
    have hEq : Classical.choose hex = a := stdBasis_injective (Classical.choose_spec hex).symm
    rw [hEq]
  have hKge_char : ∀ x, x ∈ baryKGe e (n + 1) ↔
      ∃ a : Fin (validFaces GN).card, (e a).1.card = n + 1 ∧ x = stdBasis a := by
    intro x
    constructor
    · intro hx
      obtain ⟨hx0, hx1, s, hs_chain, hsupp⟩ := (stdBasisComplex_mem_space_iff _ _ _ x).mp hx.1
      have hex : ∃ a, x.ofLp a ≠ 0 := by
        by_contra hall
        push Not at hall
        have : ∑ a, x.ofLp a = 0 := Finset.sum_eq_zero (fun a _ => hall a)
        linarith
      rcases hex with ⟨a₀, ha₀⟩
      have hcard₀ : (e a₀).1.card = n + 1 :=
        le_antisymm (voronoiCell_card_le hn hS GN ((mem_validFaces_iff GN _).mp (e a₀).2).2)
          (hx.2 a₀ ha₀)
      have hall0 : ∀ a, a ≠ a₀ → x.ofLp a = 0 := by
        intro a hne
        by_contra hxa
        have hcard_a : (e a).1.card = n + 1 :=
          le_antisymm (voronoiCell_card_le hn hS GN ((mem_validFaces_iff GN _).mp (e a).2).2)
            (hx.2 a hxa)
        have hEq : (e a).1 = (e a₀).1 := by
          rcases hs_chain.2 a (hsupp a hxa) a₀ (hsupp a₀ ha₀) with hsub | hsub
          · exact Finset.eq_of_subset_of_card_le hsub (by omega)
          · exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        exact hne (e.injective (Subtype.ext hEq))
      have hxa₀ : x.ofLp a₀ = 1 := by
        rw [← hx1]
        symm
        exact Finset.sum_eq_single a₀ (fun a _ hne => hall0 a hne) (fun h => (h (Finset.mem_univ _)).elim)
      refine ⟨a₀, hcard₀, ?_⟩
      ext a
      simp only [stdBasis, PiLp.single_apply]
      split_ifs with h
      · subst h; exact hxa₀
      · exact hall0 a h
    · rintro ⟨a₀, hcard₀, rfl⟩
      have hmem_space : stdBasis a₀ ∈
          (stdBasisComplex (baryChainFaces e) (baryChainFaces_ne e) (baryChainFaces_down e)).space := by
        rw [stdBasisComplex_mem_space_iff]
        refine ⟨fun a => ?_, by simp [stdBasis], {a₀},
          ⟨Finset.singleton_nonempty a₀, fun a ha b hb => by
            rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact Or.inl Finset.Subset.rfl⟩,
          fun a hne => ?_⟩
        · simp only [stdBasis, PiLp.single_apply]; split_ifs <;> norm_num
        · simp only [stdBasis, PiLp.single_apply] at hne
          by_contra hnot
          have : a ≠ a₀ := fun h => hnot (Finset.mem_singleton.mpr h)
          simp [this] at hne
      refine ⟨hmem_space, fun a hne => ?_⟩
      simp only [stdBasis, PiLp.single_apply] at hne
      by_cases ha : a = a₀
      · subst ha; omega
      · simp [ha] at hne
  have hfin : (baryKGe e (n + 1)).Finite := by
    apply (Set.finite_range (@stdBasis (validFaces GN).card)).subset
    intro x hx
    rcases (hKge_char x).mp hx with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  refine ⟨h, continuousOn_of_finite hfin, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases (hKge_char x).mp hx with ⟨a, hcard, rfl⟩
    rw [hh_std a]
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨(e a).2, hcard.ge⟩) (hpt_mem a)
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases (hKge_char x₁).mp hx₁ with ⟨a₁, hcard₁, rfl⟩
    rcases (hKge_char x₂).mp hx₂ with ⟨a₂, hcard₂, rfl⟩
    rw [hh_std a₁, hh_std a₂] at heq
    have hu : pt a₁ ∈ voronoiCell GN ((e a₁).1 ∪ (e a₂).1) := by
      rw [voronoiCell_union]; exact ⟨hpt_mem a₁, heq ▸ hpt_mem a₂⟩
    have hucard := voronoiCell_card_le hn hS GN ⟨pt a₁, hu⟩
    have hEq1 : (e a₁).1 = (e a₁).1 ∪ (e a₂).1 :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have hsub : (e a₂).1 ⊆ (e a₁).1 := hEq1 ▸ Finset.subset_union_right
    have hEq : (e a₂).1 = (e a₁).1 := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [e.injective (Subtype.ext hEq)]
  · intro y hy
    simp only [baryMGe, Set.mem_iUnion, Finset.mem_filter] at hy
    rcases hy with ⟨I, ⟨hIv, hIge⟩, hyI⟩
    have hIcard : I.card = n + 1 :=
      le_antisymm (voronoiCell_card_le hn hS GN ⟨y, hyI⟩) hIge
    let a : Fin (validFaces GN).card := e.symm ⟨I, hIv⟩
    have ha_val : (e a).1 = I := by simp [a]
    refine ⟨stdBasis a, (hKge_char _).mpr ⟨a, by rw [ha_val]; exact hIcard, rfl⟩, ?_⟩
    rw [hh_std a]
    have hptI : pt a ∈ voronoiCell GN I := ha_val ▸ hpt_mem a
    exact voronoiCell_subsingleton_of_card_eq hn hS GN hIcard hptI hyI
  · intro x hx I hIv hIge
    rcases (hKge_char x).mp hx with ⟨a, hcard, rfl⟩
    have hIcard : I.card = n + 1 :=
      le_antisymm (voronoiCell_card_le hn hS GN ((mem_validFaces_iff GN I).mp hIv).2) hIge
    rw [hh_std a]
    constructor
    · intro hptI
      have hu : pt a ∈ voronoiCell GN (I ∪ (e a).1) := by
        rw [voronoiCell_union]; exact ⟨hptI, hpt_mem a⟩
      have hucard := voronoiCell_card_le hn hS GN ⟨pt a, hu⟩
      have hEq1 : I = I ∪ (e a).1 :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have hEq : (e a).1 = I :=
        Finset.eq_of_subset_of_card_le (hEq1 ▸ Finset.subset_union_right) (by omega)
      refine ⟨hx.1, fun b hne => ?_⟩
      simp only [stdBasis, PiLp.single_apply] at hne
      have hba : b = a := by by_contra h; simp [h] at hne
      subst hba; rw [hEq]
    · intro hcell
      have hsub : I ⊆ (e a).1 := hcell.2 a (by simp [stdBasis])
      have hEq : I = (e a).1 := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hEq]; exact hpt_mem a

private lemma bary_step_cell {n m : ℕ} {M : Set (E m)} (hcomp : IsCompact M)
    {r₀ K δ : ℝ} {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (e : Fin (validFaces GN).card ≃ validFaces GN)
    (k : ℕ) (a₀ : Fin (validFaces GN).card) (hcard : (e a₀).1.card = k)
    (h_next : E (validFaces GN).card → E m)
    (hnext_cont : ContinuousOn h_next (baryKGe e (k + 1)))
    (hnext_bij_bdry : Set.BijOn h_next (baryKCell e (e a₀).1 ∩ baryKGe e (k + 1))
      (voronoiCellBdry GN (e a₀).1))
    (c_I : E m) (cone_I : ℝ → E m → E m)
    (hc_int : c_I ∈ voronoiCellInt GN (e a₀).1)
    (hcone_cont : ContinuousOn (fun p : ℝ × E m => cone_I p.1 p.2)
      (Set.Icc 0 1 ×ˢ voronoiCellBdry GN (e a₀).1))
    (hcone_01 : ∀ y ∈ voronoiCellBdry GN (e a₀).1, cone_I 0 y = c_I ∧ cone_I 1 y = y)
    (hcone_into : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ y ∈ voronoiCellBdry GN (e a₀).1,
      cone_I t y ∈ voronoiCellInt GN (e a₀).1)
    (hcone_ne_c : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ voronoiCellBdry GN (e a₀).1,
      cone_I t y ≠ c_I)
    (hcone_inj : ∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ y₁ ∈ voronoiCellBdry GN (e a₀).1,
      ∀ t₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ y₂ ∈ voronoiCellBdry GN (e a₀).1,
      cone_I t₁ y₁ = cone_I t₂ y₂ → t₁ = t₂ ∧ y₁ = y₂)
    (hcone_surj : ∀ x ∈ voronoiCellInt GN (e a₀).1, x ≠ c_I →
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ y ∈ voronoiCellBdry GN (e a₀).1, cone_I t y = x) :
    let h_I : E (validFaces GN).card → E m := fun x =>
      if x.ofLp a₀ = 1 then c_I else cone_I (1 - x.ofLp a₀) (h_next (baryProj a₀ x))
    ContinuousOn h_I (baryKCell e (e a₀).1) ∧
    (∀ x ∈ baryKCell e (e a₀).1 ∩ baryKGe e (k + 1), h_I x = h_next x) ∧
    Set.BijOn h_I {x ∈ baryKCell e (e a₀).1 | x.ofLp a₀ ≠ 0} (voronoiCellInt GN (e a₀).1) := by
  classical
  intro h_I
  have hofLp_le_one : ∀ x ∈ baryKCell e (e a₀).1, 0 ≤ x.ofLp a₀ ∧ x.ofLp a₀ ≤ 1 := by
    intro x hx
    obtain ⟨hx0, hx1, _⟩ := (stdBasisComplex_mem_space_iff _ _ _ x).mp hx.1
    refine ⟨hx0 a₀, ?_⟩
    rw [← hx1]
    exact Finset.single_le_sum (fun b _ => hx0 b) (Finset.mem_univ a₀)
  have hofLp_eq_one_iff : ∀ x ∈ baryKCell e (e a₀).1, x.ofLp a₀ = 1 ↔ x = stdBasis a₀ := by
    intro x hx
    constructor
    · intro h1
      obtain ⟨hx0, hx1, _⟩ := (stdBasisComplex_mem_space_iff _ _ _ x).mp hx.1
      have hrest : ∑ b ∈ Finset.univ.erase a₀, x.ofLp b = 0 := by
        have hsum := Finset.add_sum_erase Finset.univ (fun b => x.ofLp b) (Finset.mem_univ a₀)
        linarith
      have hzero : ∀ b, b ≠ a₀ → x.ofLp b = 0 := by
        intro b hne
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hx0 c)).mp hrest b
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩)
      ext b
      simp only [stdBasis, PiLp.single_apply]
      split_ifs with h
      · subst h; exact h1
      · exact hzero b h
    · rintro rfl; simp [stdBasis]
  have hbdry_zero : ∀ x ∈ baryKCell e (e a₀).1 ∩ baryKGe e (k + 1), x.ofLp a₀ = 0 := by
    intro x ⟨_, hx1⟩
    by_contra hne
    have := hx1.2 a₀ hne; omega
  have hstd_mem : stdBasis a₀ ∈ baryKCell e (e a₀).1 := by
    have hsp : stdBasis a₀ ∈
        (stdBasisComplex (baryChainFaces e) (baryChainFaces_ne e) (baryChainFaces_down e)).space := by
      rw [stdBasisComplex_mem_space_iff]
      refine ⟨fun b => ?_, by simp [stdBasis], {a₀},
        ⟨Finset.singleton_nonempty a₀, fun a ha b hb => by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact Or.inl Finset.Subset.rfl⟩,
        fun b hne => ?_⟩
      · simp only [stdBasis, PiLp.single_apply]; split_ifs <;> norm_num
      · simp only [stdBasis, PiLp.single_apply] at hne
        by_contra hnot
        have : b ≠ a₀ := fun h => hnot (Finset.mem_singleton.mpr h)
        simp [this] at hne
    refine ⟨hsp, fun b hne => ?_⟩
    simp only [stdBasis, PiLp.single_apply] at hne
    have : b = a₀ := by by_contra h; simp [h] at hne
    subst this; exact Finset.Subset.rfl
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · -- ContinuousOn h_I (baryKCell e (e a₀).1)
    intro x hx
    by_cases hx1 : x.ofLp a₀ = 1
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hcomp_dom : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ voronoiCellBdry GN (e a₀).1) :=
        isCompact_Icc.prod (voronoiCellBdry_isCompact hcomp GN (e a₀).1)
      have hunif := hcomp_dom.uniformContinuousOn_of_continuous hcone_cont
      rw [Metric.uniformContinuousOn_iff] at hunif
      obtain ⟨η, hη_pos, hη⟩ := hunif ε hε
      refine ⟨η, hη_pos, fun z hz hdz => ?_⟩
      have hhx : h_I x = c_I := if_pos hx1
      rw [hhx]
      by_cases hz1 : z.ofLp a₀ = 1
      · rw [show h_I z = c_I from if_pos hz1, dist_self]; exact hε
      · have hz_lt : z.ofLp a₀ < 1 := lt_of_le_of_ne (hofLp_le_one z hz).2 hz1
        have hz_nn : 0 ≤ z.ofLp a₀ := (hofLp_le_one z hz).1
        have hpm := baryProj_mem e a₀ hcard hz hz_lt
        have hy_bdry : h_next (baryProj a₀ z) ∈ voronoiCellBdry GN (e a₀).1 :=
          hnext_bij_bdry.mapsTo hpm
        have hhz : h_I z = cone_I (1 - z.ofLp a₀) (h_next (baryProj a₀ z)) := if_neg hz1
        have hc_eq : c_I = cone_I 0 (h_next (baryProj a₀ z)) := (hcone_01 _ hy_bdry).1.symm
        rw [hhz, hc_eq]
        apply hη (1 - z.ofLp a₀, h_next (baryProj a₀ z))
          ⟨⟨by linarith, by linarith⟩, hy_bdry⟩
          (0, h_next (baryProj a₀ z)) ⟨⟨le_rfl, zero_le_one⟩, hy_bdry⟩
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
          abs_of_nonneg (by linarith)]
        have hle : |z.ofLp a₀ - x.ofLp a₀| ≤ ‖z - x‖ := abs_ofLp_sub_le_norm z x a₀
        rw [hx1, abs_sub_comm, abs_of_nonneg (by linarith)] at hle
        rw [dist_eq_norm] at hdz
        linarith
    · have hx_lt : x.ofLp a₀ < 1 := lt_of_le_of_ne (hofLp_le_one x hx).2 hx1
      let U : Set (E (validFaces GN).card) := {z | z.ofLp a₀ < 1}
      have hU_open : IsOpen U := isOpen_lt (continuous_ofLp a₀) continuous_const
      have hU_mem : U ∈ 𝓝 x := hU_open.mem_nhds hx_lt
      let g : E (validFaces GN).card → E m := fun z => cone_I (1 - z.ofLp a₀) (h_next (baryProj a₀ z))
      have hg_cont : ContinuousOn g (baryKCell e (e a₀).1 ∩ U) := by
        have hproj_cont : ContinuousOn (baryProj a₀) (baryKCell e (e a₀).1 ∩ U) := by
          unfold baryProj
          have h1 : ContinuousOn (fun z : E (validFaces GN).card => (1 - z.ofLp a₀)⁻¹)
              (baryKCell e (e a₀).1 ∩ U) :=
            (continuousOn_const.sub (continuous_ofLp a₀).continuousOn).inv₀
              (fun z hz => by
                have hlt : z.ofLp a₀ < 1 := hz.2
                change (1 : ℝ) - z.ofLp a₀ ≠ 0
                linarith)
          have h2 : ContinuousOn (fun z : E (validFaces GN).card => z - z.ofLp a₀ • stdBasis a₀)
              (baryKCell e (e a₀).1 ∩ U) :=
            continuousOn_id.sub ((continuous_ofLp a₀).continuousOn.smul continuousOn_const)
          exact h1.smul h2
        have hproj_maps : Set.MapsTo (baryProj a₀) (baryKCell e (e a₀).1 ∩ U) (baryKGe e (k + 1)) :=
          fun z hz => (baryProj_mem e a₀ hcard hz.1 hz.2).2
        have hnext_proj : ContinuousOn (fun z => h_next (baryProj a₀ z)) (baryKCell e (e a₀).1 ∩ U) :=
          hnext_cont.comp hproj_cont hproj_maps
        have hpair_cont : ContinuousOn (fun z => (1 - z.ofLp a₀, h_next (baryProj a₀ z)))
            (baryKCell e (e a₀).1 ∩ U) :=
          (continuousOn_const.sub (continuous_ofLp a₀).continuousOn).prodMk hnext_proj
        have hpair_maps : Set.MapsTo (fun z => (1 - z.ofLp a₀, h_next (baryProj a₀ z)))
            (baryKCell e (e a₀).1 ∩ U) (Set.Icc 0 1 ×ˢ voronoiCellBdry GN (e a₀).1) := by
          intro z hz
          have ⟨h0, h1⟩ := hofLp_le_one z hz.1
          exact ⟨⟨by linarith, by linarith⟩,
            hnext_bij_bdry.mapsTo (baryProj_mem e a₀ hcard hz.1 hz.2)⟩
        exact hcone_cont.comp hpair_cont hpair_maps
      have heq : h_I =ᶠ[𝓝[baryKCell e (e a₀).1] x] g := by
        rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
        filter_upwards [hU_mem] with z hz _
        exact if_neg (ne_of_lt hz)
      have hg_at : ContinuousWithinAt g (baryKCell e (e a₀).1) x := by
        have h1 := hg_cont x ⟨hx, hx_lt⟩
        rw [ContinuousWithinAt, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hU_mem)] at h1
        exact h1
      exact hg_at.congr_of_eventuallyEq heq (if_neg hx1)
  · -- Agreement with h_next on baryKCell ∩ baryKGe (k + 1)
    intro x hx
    have hx0 : x.ofLp a₀ = 0 := hbdry_zero x hx
    have hne1 : x.ofLp a₀ ≠ 1 := by rw [hx0]; norm_num
    simp only [h_I, if_neg hne1, hx0, sub_zero, baryProj_of_zero a₀ x hx0]
    exact (hcone_01 (h_next x) (hnext_bij_bdry.mapsTo hx)).2
  · -- MapsTo on {x ∈ baryKCell | x.ofLp a₀ ≠ 0} → voronoiCellInt
    rintro x ⟨hxcell, hxne0⟩
    by_cases hx1 : x.ofLp a₀ = 1
    · rw [show h_I x = c_I from if_pos hx1]; exact hc_int
    · have ⟨hx_nn, hx_le⟩ := hofLp_le_one x hxcell
      have hx_pos : 0 < x.ofLp a₀ := lt_of_le_of_ne hx_nn (Ne.symm hxne0)
      have hx_lt : x.ofLp a₀ < 1 := lt_of_le_of_ne hx_le hx1
      rw [show h_I x = cone_I (1 - x.ofLp a₀) (h_next (baryProj a₀ x)) from if_neg hx1]
      exact hcone_into (1 - x.ofLp a₀) ⟨by linarith, by linarith⟩ _
        (hnext_bij_bdry.mapsTo (baryProj_mem e a₀ hcard hxcell hx_lt))
  · -- InjOn on {x ∈ baryKCell | x.ofLp a₀ ≠ 0}
    rintro x₁ ⟨hx1, hx1ne0⟩ x₂ ⟨hx2, hx2ne0⟩ heq
    by_cases h1 : x₁.ofLp a₀ = 1 <;> by_cases h2 : x₂.ofLp a₀ = 1
    · rw [(hofLp_eq_one_iff x₁ hx1).mp h1, (hofLp_eq_one_iff x₂ hx2).mp h2]
    · exfalso
      have ⟨h2nn, h2le⟩ := hofLp_le_one x₂ hx2
      have h2pos : 0 < x₂.ofLp a₀ := lt_of_le_of_ne h2nn (Ne.symm hx2ne0)
      have h2lt : x₂.ofLp a₀ < 1 := lt_of_le_of_ne h2le h2
      rw [show h_I x₁ = c_I from if_pos h1,
          show h_I x₂ = cone_I (1 - x₂.ofLp a₀) (h_next (baryProj a₀ x₂)) from if_neg h2] at heq
      exact hcone_ne_c (1 - x₂.ofLp a₀) ⟨by linarith, by linarith⟩ _
        (hnext_bij_bdry.mapsTo (baryProj_mem e a₀ hcard hx2 h2lt)) heq.symm
    · exfalso
      have ⟨h1nn, h1le⟩ := hofLp_le_one x₁ hx1
      have h1pos : 0 < x₁.ofLp a₀ := lt_of_le_of_ne h1nn (Ne.symm hx1ne0)
      have h1lt : x₁.ofLp a₀ < 1 := lt_of_le_of_ne h1le h1
      rw [show h_I x₁ = cone_I (1 - x₁.ofLp a₀) (h_next (baryProj a₀ x₁)) from if_neg h1,
          show h_I x₂ = c_I from if_pos h2] at heq
      exact hcone_ne_c (1 - x₁.ofLp a₀) ⟨by linarith, by linarith⟩ _
        (hnext_bij_bdry.mapsTo (baryProj_mem e a₀ hcard hx1 h1lt)) heq
    · have ⟨h1nn, h1le⟩ := hofLp_le_one x₁ hx1
      have ⟨h2nn, h2le⟩ := hofLp_le_one x₂ hx2
      have h1pos : 0 < x₁.ofLp a₀ := lt_of_le_of_ne h1nn (Ne.symm hx1ne0)
      have h2pos : 0 < x₂.ofLp a₀ := lt_of_le_of_ne h2nn (Ne.symm hx2ne0)
      have h1lt : x₁.ofLp a₀ < 1 := lt_of_le_of_ne h1le h1
      have h2lt : x₂.ofLp a₀ < 1 := lt_of_le_of_ne h2le h2
      have hp1 := baryProj_mem e a₀ hcard hx1 h1lt
      have hp2 := baryProj_mem e a₀ hcard hx2 h2lt
      rw [show h_I x₁ = cone_I (1 - x₁.ofLp a₀) (h_next (baryProj a₀ x₁)) from if_neg h1,
          show h_I x₂ = cone_I (1 - x₂.ofLp a₀) (h_next (baryProj a₀ x₂)) from if_neg h2] at heq
      obtain ⟨ht_eq, hy_eq⟩ := hcone_inj (1 - x₁.ofLp a₀) ⟨by linarith, by linarith⟩ _
        (hnext_bij_bdry.mapsTo hp1) (1 - x₂.ofLp a₀) ⟨by linarith, by linarith⟩ _
        (hnext_bij_bdry.mapsTo hp2) heq
      have hcoord : x₁.ofLp a₀ = x₂.ofLp a₀ := by linarith
      have hp_eq : baryProj a₀ x₁ = baryProj a₀ x₂ := hnext_bij_bdry.injOn hp1 hp2 hy_eq
      rw [← baryProj_reconstruct a₀ x₁ h1, ← baryProj_reconstruct a₀ x₂ h2, hcoord, hp_eq]
  · -- SurjOn onto voronoiCellInt
    intro y hy
    by_cases hyc : y = c_I
    · subst hyc
      refine ⟨stdBasis a₀, ⟨hstd_mem, by simp [stdBasis]⟩, ?_⟩
      simp [h_I, stdBasis]
    · obtain ⟨t, ht, yb, hyb, rfl⟩ := hcone_surj y hy hyc
      obtain ⟨z, hz_mem, hzeq⟩ := hnext_bij_bdry.surjOn hyb
      have hz0 : z.ofLp a₀ = 0 := hbdry_zero z hz_mem
      let x : E (validFaces GN).card := (1 - t) • stdBasis a₀ + t • z
      have hx_ofLp : ∀ b, x.ofLp b = if b = a₀ then 1 - t else t * z.ofLp b := by
        intro b
        change (1 - t) * (stdBasis a₀).ofLp b + t * z.ofLp b = _
        simp only [stdBasis, PiLp.single_apply]
        split_ifs with h
        · subst h; rw [hz0]; ring
        · ring
      obtain ⟨hz_nn, hz_sum, sz, hsz_chain, hsz_supp⟩ := (stdBasisComplex_mem_space_iff _ _ _ z).mp hz_mem.1.1
      let supp_z : Finset (Fin (validFaces GN).card) := Finset.univ.filter (fun b => z.ofLp b ≠ 0)
      have hx_space : x ∈
          (stdBasisComplex (baryChainFaces e) (baryChainFaces_ne e) (baryChainFaces_down e)).space := by
        rw [stdBasisComplex_mem_space_iff]
        refine ⟨fun b => ?_, ?_, insert a₀ supp_z, ⟨Finset.insert_nonempty _ _, ?_⟩, fun b hne => ?_⟩
        · rw [hx_ofLp]; split_ifs
          · linarith [ht.2]
          · exact mul_nonneg ht.1.le (hz_nn b)
        · simp_rw [hx_ofLp]
          rw [Finset.sum_ite]
          have h1 : (Finset.univ.filter (fun b => b = a₀)).card = 1 := by
            rw [Finset.filter_eq', if_pos (Finset.mem_univ a₀), Finset.card_singleton]
          rw [Finset.sum_const, h1, nsmul_eq_mul, Nat.cast_one, one_mul, ← Finset.mul_sum]
          have h2 : ∑ b ∈ Finset.univ.filter (fun b => ¬ b = a₀), z.ofLp b = 1 := by
            have hsum := Finset.add_sum_erase Finset.univ (fun b => z.ofLp b) (Finset.mem_univ a₀)
            have hfilt : Finset.univ.filter (fun b => ¬ b = a₀) = Finset.univ.erase a₀ := by
              ext b; simp [Finset.mem_erase]
            rw [hfilt]; linarith
          rw [h2]; ring
        · intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | has <;>
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact Or.inl Finset.Subset.rfl
          · exact Or.inl (hz_mem.1.2 b (Finset.mem_filter.mp hbs).2)
          · exact Or.inr (hz_mem.1.2 a (Finset.mem_filter.mp has).2)
          · exact hsz_chain.2 a (hsz_supp a (Finset.mem_filter.mp has).2)
              b (hsz_supp b (Finset.mem_filter.mp hbs).2)
        · rw [hx_ofLp] at hne
          by_cases hba : b = a₀
          · subst hba; exact Finset.mem_insert_self _ _
          · rw [if_neg hba] at hne
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hne⟩)
      have hx_cell : x ∈ baryKCell e (e a₀).1 := by
        refine ⟨hx_space, fun b hne => ?_⟩
        rw [hx_ofLp] at hne
        by_cases hba : b = a₀
        · subst hba; exact Finset.Subset.rfl
        · rw [if_neg hba] at hne
          exact hz_mem.1.2 b (right_ne_zero_of_mul hne)
      have hxa₀ : x.ofLp a₀ = 1 - t := by rw [hx_ofLp, if_pos rfl]
      have hxa₀_ne0 : x.ofLp a₀ ≠ 0 := by rw [hxa₀]; linarith [ht.2]
      have hxa₀_ne1 : x.ofLp a₀ ≠ 1 := by rw [hxa₀]; linarith [ht.1]
      have hproj_x : baryProj a₀ x = z := by
        unfold baryProj
        have h1 : 1 - x.ofLp a₀ = t := by rw [hxa₀]; ring
        have h2 : x - (x.ofLp a₀) • stdBasis a₀ = t • z := by
          simp only [x, hxa₀]; abel
        rw [h1, h2, inv_smul_smul₀ ht.1.ne']
      refine ⟨x, ⟨hx_cell, hxa₀_ne0⟩, ?_⟩
      simp only [h_I, if_neg hxa₀_ne1, hxa₀, sub_sub_cancel, hproj_x, hzeq]

private lemma bary_inductive_step {n m : ℕ} (hn : 0 < n) {M : Set (E m)} (hcomp : IsCompact M)
    {r₀ K δ : ℝ} (hS : SmallDelta n K r₀ δ) {G : ∀ x ∈ M, LocalGraph n M x r₀ K}
    (GN : GenericNet n m M r₀ K δ G)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    let e : Fin (validFaces GN).card ≃ validFaces GN := (validFaces GN).equivFin.symm
    (∃ h_next : E (validFaces GN).card → E m,
      ContinuousOn h_next (baryKGe e (k + 1)) ∧
      Set.BijOn h_next (baryKGe e (k + 1)) (baryMGe GN (k + 1)) ∧
      ∀ x ∈ baryKGe e (k + 1), ∀ I ∈ validFaces GN, k + 1 ≤ I.card →
        (h_next x ∈ voronoiCell GN I ↔ x ∈ baryKCell e I)) →
    ∃ h : E (validFaces GN).card → E m,
      ContinuousOn h (baryKGe e k) ∧
      Set.BijOn h (baryKGe e k) (baryMGe GN k) ∧
      ∀ x ∈ baryKGe e k, ∀ I ∈ validFaces GN, k ≤ I.card →
        (h x ∈ voronoiCell GN I ↔ x ∈ baryKCell e I) := by
  classical
  intro e ⟨h_next, hnext_cont, hnext_bij, hnext_supp⟩
  -- For each a with |(e a).1| = k, h_next maps baryKCell (e a).1 ∩ baryKGe (k+1) bijectively to bdry
  have hnext_bij_bdry : ∀ a : Fin (validFaces GN).card, (e a).1.card = k →
      Set.BijOn h_next (baryKCell e (e a).1 ∩ baryKGe e (k + 1)) (voronoiCellBdry GN (e a).1) := by
    intro a hcard
    refine ⟨?_, hnext_bij.injOn.mono Set.inter_subset_right, ?_⟩
    · rintro z ⟨hzcell, hzge⟩
      obtain ⟨_, hz1, sz, hsz_chain, hsz_supp⟩ := (stdBasisComplex_mem_space_iff _ _ _ z).mp hzge.1
      let supp_z : Finset (Fin (validFaces GN).card) := Finset.univ.filter (fun b => z.ofLp b ≠ 0)
      have hsupp_ne : supp_z.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hall0 : ∀ b, z.ofLp b = 0 := by
          intro b; by_contra hne
          have : b ∈ supp_z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hempty] at this; exact Finset.notMem_empty b this
        have : ∑ b, z.ofLp b = 0 := Finset.sum_eq_zero (fun b _ => hall0 b)
        linarith
      obtain ⟨b_min, hbmin_mem, hbmin_le⟩ :=
        Finset.exists_min_image supp_z (fun b => (e b).1.card) hsupp_ne
      have hbmin_ne : z.ofLp b_min ≠ 0 := (Finset.mem_filter.mp hbmin_mem).2
      have hz_in_bmin : z ∈ baryKCell e (e b_min).1 := by
        refine ⟨hzge.1, fun b hne => ?_⟩
        have hb_mem : b ∈ supp_z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hle := hbmin_le b hb_mem
        rcases hsz_chain.2 b_min (hsz_supp b_min hbmin_ne) b (hsz_supp b hne) with hsub | hsub
        · exact hsub
        · exact (Finset.eq_of_subset_of_card_le hsub hle).symm.subset
      have hbmin_ge : k + 1 ≤ (e b_min).1.card := hzge.2 b_min hbmin_ne
      have hh_mem : h_next z ∈ voronoiCell GN (e b_min).1 :=
        (hnext_supp z hzge (e b_min).1 (e b_min).2 hbmin_ge).mpr hz_in_bmin
      have hsub_ab : (e a).1 ⊆ (e b_min).1 := hzcell.2 b_min hbmin_ne
      have hssub : (e a).1 ⊂ (e b_min).1 :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ab, fun hEq => by rw [hEq] at hcard; omega⟩
      exact ⟨voronoiCell_mono GN hsub_ab hh_mem, (e b_min).1, hssub, hh_mem⟩
    · intro y hy
      rcases hy with ⟨_, J, hIJ, hyJ⟩
      have hJv : J ∈ validFaces GN := (mem_validFaces_iff GN J).mpr
        ⟨((mem_validFaces_iff GN _).mp (e a).2).1.mono hIJ.subset, ⟨y, hyJ⟩⟩
      have hJge : k + 1 ≤ J.card := by have := Finset.card_lt_card hIJ; omega
      have hyM : y ∈ baryMGe GN (k + 1) :=
        Set.mem_biUnion (Finset.mem_filter.mpr ⟨hJv, hJge⟩) hyJ
      obtain ⟨z, hzge, hzeq⟩ := hnext_bij.surjOn hyM
      have hzJ : z ∈ baryKCell e J := (hnext_supp z hzge J hJv hJge).mp (hzeq.symm ▸ hyJ)
      have hzI : z ∈ baryKCell e (e a).1 := ⟨hzJ.1, fun b hne => hIJ.subset.trans (hzJ.2 b hne)⟩
      exact ⟨z, ⟨hzI, hzge⟩, hzeq⟩
  -- For each a with |(e a).1| = k, obtain coned extension h_cell a
  have hcell_exists : ∀ a : Fin (validFaces GN).card, (e a).1.card = k →
      ∃ h_a : E (validFaces GN).card → E m,
        ContinuousOn h_a (baryKCell e (e a).1) ∧
        (∀ x ∈ baryKCell e (e a).1 ∩ baryKGe e (k + 1), h_a x = h_next x) ∧
        Set.BijOn h_a {x ∈ baryKCell e (e a).1 | x.ofLp a ≠ 0} (voronoiCellInt GN (e a).1) := by
    intro a hcard
    have hav := (mem_validFaces_iff GN (e a).1).mp (e a).2
    obtain ⟨c_I, cone_I, hc_int, _, hcone_cont, hcone_01, hcone_into, hcone_ne_c, hcone_inj, hcone_surj⟩ :=
      voronoiCell_star_coning hn hcomp hS GN (e a).1 hav.1 (by omega) hav.2
    exact ⟨_, bary_step_cell hcomp GN e k a hcard h_next hnext_cont (hnext_bij_bdry a hcard)
      c_I cone_I hc_int hcone_cont hcone_01 hcone_into hcone_ne_c hcone_inj hcone_surj⟩
  let h_cell : ∀ a : Fin (validFaces GN).card, (e a).1.card = k → E (validFaces GN).card → E m :=
    fun a ha => Classical.choose (hcell_exists a ha)
  have h_cell_spec : ∀ a (ha : (e a).1.card = k),
      ContinuousOn (h_cell a ha) (baryKCell e (e a).1) ∧
      (∀ x ∈ baryKCell e (e a).1 ∩ baryKGe e (k + 1), h_cell a ha x = h_next x) ∧
      Set.BijOn (h_cell a ha) {x ∈ baryKCell e (e a).1 | x.ofLp a ≠ 0} (voronoiCellInt GN (e a).1) :=
    fun a ha => Classical.choose_spec (hcell_exists a ha)
  -- Glue h_next and h_cell into h
  let h : E (validFaces GN).card → E m := fun x =>
    if hx : ∃ a : Fin (validFaces GN).card, (e a).1.card = k ∧ x ∈ baryKCell e (e a).1 ∧ x.ofLp a ≠ 0 then
      h_cell (Classical.choose hx) (Classical.choose_spec hx).1 x
    else h_next x
  have hh_on_next : ∀ x ∈ baryKGe e (k + 1), h x = h_next x := by
    intro x hx
    have hnot : ¬ ∃ a : Fin (validFaces GN).card, (e a).1.card = k ∧ x ∈ baryKCell e (e a).1 ∧ x.ofLp a ≠ 0 := by
      rintro ⟨a, hcard, _, hne⟩
      have := hx.2 a hne; omega
    exact dif_neg hnot
  have hh_on_cell : ∀ a (ha : (e a).1.card = k), ∀ x ∈ baryKCell e (e a).1,
      h x = h_cell a ha x := by
    intro a ha x hx
    by_cases hxa : x.ofLp a = 0
    · have hxge : x ∈ baryKGe e (k + 1) := by
        refine ⟨hx.1, fun b hne => ?_⟩
        have hba : b ≠ a := fun hEq => hne (hEq ▸ hxa)
        have hsub : (e a).1 ⊆ (e b).1 := hx.2 b hne
        have hneq : (e a).1 ≠ (e b).1 := fun hEq => hba (e.injective (Subtype.ext hEq)).symm
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩)
        omega
      rw [hh_on_next x hxge, (h_cell_spec a ha).2.1 x ⟨hx, hxge⟩]
    · have hex : ∃ b : Fin (validFaces GN).card, (e b).1.card = k ∧ x ∈ baryKCell e (e b).1 ∧ x.ofLp b ≠ 0 :=
        ⟨a, ha, hx, hxa⟩
      have hch_eq : Classical.choose hex = a := by
        have hsp := Classical.choose_spec hex
        have hsub : (e a).1 ⊆ (e (Classical.choose hex)).1 := hx.2 _ hsp.2.2
        have hEq : (e a).1 = (e (Classical.choose hex)).1 :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        exact (e.injective (Subtype.ext hEq)).symm
      simp only [h, dif_pos hex]
      generalize_proofs hpf
      subst hch_eq
      rfl
  -- Helper: voronoiCellInt GN I (with |I| = k) is disjoint from baryMGe GN (k + 1)
  have hint_disj_Mnext : ∀ a : Fin (validFaces GN).card, (e a).1.card = k →
      ∀ y ∈ voronoiCellInt GN (e a).1, y ∉ baryMGe GN (k + 1) := by
    intro a ha y hy hyM
    simp only [baryMGe, Set.mem_iUnion, Finset.mem_filter] at hyM
    rcases hyM with ⟨J, ⟨_, hJge⟩, hyJ⟩
    have hyU : y ∈ voronoiCell GN ((e a).1 ∪ J) := by
      rw [voronoiCell_union]; exact ⟨hy.1, hyJ⟩
    have hcard_le : J.card ≤ ((e a).1 ∪ J).card := Finset.card_le_card Finset.subset_union_right
    have hssub : (e a).1 ⊂ (e a).1 ∪ J :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun hEq => by
        rw [← hEq] at hcard_le; omega⟩
    exact hy.2 ⟨hy.1, (e a).1 ∪ J, hssub, hyU⟩
  -- Helper: baryKCell (e a).1 ∩ baryKCell (e b).1 ⊆ baryKGe (k + 1) for a ≠ b of card k
  have hcell_inter : ∀ a b : Fin (validFaces GN).card, (e a).1.card = k → (e b).1.card = k →
      a ≠ b → ∀ x ∈ baryKCell e (e a).1, x ∈ baryKCell e (e b).1 → x.ofLp a = 0 := by
    intro a b ha hb hab x hxa hxb
    by_contra hne
    have hsub : (e b).1 ⊆ (e a).1 := hxb.2 a hne
    have hEq : (e b).1 = (e a).1 := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hab (e.injective (Subtype.ext hEq)).symm
  -- Continuity of h on baryKGe e k
  have hh_cont : ContinuousOn h (baryKGe e k) := by
    rw [baryKGe_eq_union e k]
    refine continuousOn_union_isClosed (baryKGe_isClosed e (k + 1)) ?_ ?_ ?_
    · exact (Finset.finite_toSet _).isClosed_biUnion fun a _ => baryKCell_isClosed e (e a).1
    · exact hnext_cont.congr hh_on_next
    · refine continuousOn_finset_biUnion_isClosed _ _ (fun a _ => baryKCell_isClosed e (e a).1) ?_
      intro a ha
      have hcard : (e a).1.card = k := (Finset.mem_filter.mp ha).2
      exact (h_cell_spec a hcard).1.congr (hh_on_cell a hcard)
  -- Bijectivity of h on baryKGe e k → baryMGe GN k
  have hh_maps : Set.MapsTo h (baryKGe e k) (baryMGe GN k) := by
    intro x hx
    rw [baryKGe_eq_union e k] at hx
    rcases hx with hx1 | hx2
    · rw [hh_on_next x hx1]
      have hy := hnext_bij.mapsTo hx1
      simp only [baryMGe, Set.mem_iUnion, Finset.mem_filter] at hy ⊢
      rcases hy with ⟨I, ⟨hIv, hIge⟩, hyI⟩
      exact ⟨I, ⟨hIv, by omega⟩, hyI⟩
    · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
      rcases hx2 with ⟨a, hcard, hxcell⟩
      by_cases hxa : x.ofLp a = 0
      · have hx1 : x ∈ baryKGe e (k + 1) := by
          refine ⟨hxcell.1, fun b hne => ?_⟩
          have hba : b ≠ a := fun hEq => hne (hEq ▸ hxa)
          have hssub : (e a).1 ⊂ (e b).1 := Finset.ssubset_iff_subset_ne.mpr
            ⟨hxcell.2 b hne, fun hEq => hba (e.injective (Subtype.ext hEq)).symm⟩
          have := Finset.card_lt_card hssub; omega
        rw [hh_on_next x hx1]
        have hy := hnext_bij.mapsTo hx1
        simp only [baryMGe, Set.mem_iUnion, Finset.mem_filter] at hy ⊢
        rcases hy with ⟨I, ⟨hIv, hIge⟩, hyI⟩
        exact ⟨I, ⟨hIv, by omega⟩, hyI⟩
      · rw [hh_on_cell a hcard x hxcell]
        have hyint := (h_cell_spec a hcard).2.2.mapsTo ⟨hxcell, hxa⟩
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨(e a).2, hcard.ge⟩) hyint.1
  have hh_inj : Set.InjOn h (baryKGe e k) := by
    intro x₁ hx₁ x₂ hx₂ heq
    by_cases h1 : x₁ ∈ baryKGe e (k + 1) <;> by_cases h2 : x₂ ∈ baryKGe e (k + 1)
    · rw [hh_on_next x₁ h1, hh_on_next x₂ h2] at heq
      exact hnext_bij.injOn h1 h2 heq
    · exfalso
      rw [baryKGe_eq_union e k] at hx₂
      rcases hx₂ with hx2' | hx2'
      · exact h2 hx2'
      · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx2'
        rcases hx2' with ⟨a₂, hcard₂, hx2cell⟩
        have hxa₂ : x₂.ofLp a₂ ≠ 0 := by
          intro hz
          apply h2
          refine ⟨hx2cell.1, fun b hne => ?_⟩
          have hba : b ≠ a₂ := fun hEq => hne (hEq ▸ hz)
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hx2cell.2 b hne, fun hEq => hba (e.injective (Subtype.ext hEq)).symm⟩)
          omega
        rw [hh_on_next x₁ h1, hh_on_cell a₂ hcard₂ x₂ hx2cell] at heq
        have hyint := (h_cell_spec a₂ hcard₂).2.2.mapsTo ⟨hx2cell, hxa₂⟩
        exact hint_disj_Mnext a₂ hcard₂ _ hyint (heq ▸ hnext_bij.mapsTo h1)
    · exfalso
      rw [baryKGe_eq_union e k] at hx₁
      rcases hx₁ with hx1' | hx1'
      · exact h1 hx1'
      · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx1'
        rcases hx1' with ⟨a₁, hcard₁, hx1cell⟩
        have hxa₁ : x₁.ofLp a₁ ≠ 0 := by
          intro hz
          apply h1
          refine ⟨hx1cell.1, fun b hne => ?_⟩
          have hba : b ≠ a₁ := fun hEq => hne (hEq ▸ hz)
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hx1cell.2 b hne, fun hEq => hba (e.injective (Subtype.ext hEq)).symm⟩)
          omega
        rw [hh_on_cell a₁ hcard₁ x₁ hx1cell, hh_on_next x₂ h2] at heq
        have hyint := (h_cell_spec a₁ hcard₁).2.2.mapsTo ⟨hx1cell, hxa₁⟩
        exact hint_disj_Mnext a₁ hcard₁ _ hyint (heq ▸ hnext_bij.mapsTo h2)
    · rw [baryKGe_eq_union e k] at hx₁ hx₂
      rcases hx₁ with hx1' | hx1'; · exact (h1 hx1').elim
      rcases hx₂ with hx2' | hx2'; · exact (h2 hx2').elim
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx1' hx2'
      rcases hx1' with ⟨a₁, hcard₁, hx1cell⟩
      rcases hx2' with ⟨a₂, hcard₂, hx2cell⟩
      have hxa₁ : x₁.ofLp a₁ ≠ 0 := by
        intro hz; apply h1; refine ⟨hx1cell.1, fun b hne => ?_⟩
        have hba : b ≠ a₁ := fun hEq => hne (hEq ▸ hz)
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hx1cell.2 b hne, fun hEq => hba (e.injective (Subtype.ext hEq)).symm⟩); omega
      have hxa₂ : x₂.ofLp a₂ ≠ 0 := by
        intro hz; apply h2; refine ⟨hx2cell.1, fun b hne => ?_⟩
        have hba : b ≠ a₂ := fun hEq => hne (hEq ▸ hz)
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hx2cell.2 b hne, fun hEq => hba (e.injective (Subtype.ext hEq)).symm⟩); omega
      rw [hh_on_cell a₁ hcard₁ x₁ hx1cell, hh_on_cell a₂ hcard₂ x₂ hx2cell] at heq
      have hy1 := (h_cell_spec a₁ hcard₁).2.2.mapsTo ⟨hx1cell, hxa₁⟩
      have hy2 := (h_cell_spec a₂ hcard₂).2.2.mapsTo ⟨hx2cell, hxa₂⟩
      have hIeq : (e a₁).1 = (e a₂).1 :=
        voronoiCellInt_disjoint GN ((mem_validFaces_iff GN _).mp (e a₁).2).1
          ((mem_validFaces_iff GN _).mp (e a₂).2).1 hy1 (heq ▸ hy2)
      have haeq : a₁ = a₂ := e.injective (Subtype.ext hIeq)
      subst haeq
      exact (h_cell_spec a₁ hcard₁).2.2.injOn ⟨hx1cell, hxa₁⟩ ⟨hx2cell, hxa₂⟩ heq
  have hh_surj : Set.SurjOn h (baryKGe e k) (baryMGe GN k) := by
    intro y hy
    by_cases hyM : y ∈ baryMGe GN (k + 1)
    · obtain ⟨x, hxge, hxeq⟩ := hnext_bij.surjOn hyM
      have hxk : x ∈ baryKGe e k := by
        rw [baryKGe_eq_union e k]; exact Or.inl hxge
      exact ⟨x, hxk, by rw [hh_on_next x hxge]; exact hxeq⟩
    · simp only [baryMGe, Set.mem_iUnion, Finset.mem_filter] at hy
      rcases hy with ⟨I, ⟨hIv, hIge⟩, hyI⟩
      have hIcard : I.card = k := by
        by_contra hne
        have : k + 1 ≤ I.card := by omega
        exact hyM (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hIv, this⟩) hyI)
      have hy_int : y ∈ voronoiCellInt GN I := by
        refine ⟨hyI, ?_⟩
        rintro ⟨_, J, hIJ, hyJ⟩
        have hJv : J ∈ validFaces GN := (mem_validFaces_iff GN J).mpr
          ⟨((mem_validFaces_iff GN I).mp hIv).1.mono hIJ.subset, ⟨y, hyJ⟩⟩
        have hJge : k + 1 ≤ J.card := by have := Finset.card_lt_card hIJ; omega
        exact hyM (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hJv, hJge⟩) hyJ)
      let a : Fin (validFaces GN).card := e.symm ⟨I, hIv⟩
      have ha_val : (e a).1 = I := by simp [a]
      have hcard : (e a).1.card = k := by rw [ha_val]; exact hIcard
      obtain ⟨x, ⟨hxcell, _⟩, hxeq⟩ :=
        (h_cell_spec a hcard).2.2.surjOn (by rw [ha_val]; exact hy_int)
      have hxk : x ∈ baryKGe e k := by
        rw [baryKGe_eq_union e k]
        right
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hcard⟩) hxcell
      exact ⟨x, hxk, by rw [hh_on_cell a hcard x hxcell]; exact hxeq⟩
  -- Support preservation on baryKGe e k
  refine ⟨h, hh_cont, ⟨hh_maps, hh_inj, hh_surj⟩, ?_⟩
  intro x hx J hJv hJge
  by_cases hx1 : x ∈ baryKGe e (k + 1)
  · rw [hh_on_next x hx1]
    by_cases hJ1 : k + 1 ≤ J.card
    · exact hnext_supp x hx1 J hJv hJ1
    · have hJcard : J.card = k := by omega
      let aJ : Fin (validFaces GN).card := e.symm ⟨J, hJv⟩
      have haJ_val : (e aJ).1 = J := by simp [aJ]
      have haJ_card : (e aJ).1.card = k := by rw [haJ_val]; exact hJcard
      constructor
      · intro hhJ
        have hbdry : h_next x ∈ voronoiCellBdry GN (e aJ).1 := by
          rw [haJ_val]
          by_contra hnot
          have hint : h_next x ∈ voronoiCellInt GN (e aJ).1 :=
            haJ_val.symm ▸ ⟨hhJ, hnot⟩
          exact hint_disj_Mnext aJ haJ_card _ hint (hnext_bij.mapsTo hx1)
        obtain ⟨z, hz, hzeq⟩ := (hnext_bij_bdry aJ haJ_card).surjOn hbdry
        have hxz : x = z := hnext_bij.injOn hx1 hz.2 hzeq.symm
        rw [hxz, ← haJ_val]; exact hz.1
      · intro hxJ
        have hz : x ∈ baryKCell e (e aJ).1 ∩ baryKGe e (k + 1) := ⟨haJ_val.symm ▸ hxJ, hx1⟩
        have hbdry := (hnext_bij_bdry aJ haJ_card).mapsTo hz
        rw [haJ_val] at hbdry
        exact hbdry.1
  · rw [baryKGe_eq_union e k] at hx
    rcases hx with hx' | hx'; · exact (hx1 hx').elim
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    rcases hx' with ⟨a, hcard, hxcell⟩
    have hxa : x.ofLp a ≠ 0 := by
      intro hz; apply hx1; refine ⟨hxcell.1, fun b hne => ?_⟩
      have hba : b ≠ a := fun hEq => hne (hEq ▸ hz)
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hxcell.2 b hne, fun hEq => hba (e.injective (Subtype.ext hEq)).symm⟩); omega
    rw [hh_on_cell a hcard x hxcell]
    have hyint := (h_cell_spec a hcard).2.2.mapsTo ⟨hxcell, hxa⟩
    constructor
    · intro hhJ
      have hu : h_cell a hcard x ∈ voronoiCell GN ((e a).1 ∪ J) := by
        rw [voronoiCell_union]; exact ⟨hyint.1, hhJ⟩
      have hJI : J ⊆ (e a).1 := by
        by_contra hnot
        have hssub : (e a).1 ⊂ (e a).1 ∪ J :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun hEq =>
            hnot (hEq ▸ Finset.subset_union_right)⟩
        exact hyint.2 ⟨hyint.1, (e a).1 ∪ J, hssub, hu⟩
      have hEq : J = (e a).1 := Finset.eq_of_subset_of_card_le hJI (by omega)
      rw [hEq]; exact hxcell
    · intro hxJ
      have hJI : J ⊆ (e a).1 := hxJ.2 a hxa
      have hEq : J = (e a).1 := Finset.eq_of_subset_of_card_le hJI (by omega)
      rw [hEq]; exact hyint.1

private lemma H1_pos {n m : ℕ} (hn : 0 < n) (M : Set (E m)) (hcomp : IsCompact M)
    (hMne : M.Nonempty) (hpatch : ∀ x ∈ M, ∃ f : E n → E m, OrthonormalPatch M x f) :
    ∃ (d : ℕ) (K : Geometry.SimplicialComplex ℝ (E d)) (_h : K.space ≃ₜ M),
      K.faces.Finite ∧ (∀ s ∈ K.facets, s.card = n + 1) := by
  classical
  obtain ⟨r₀, K_g, hr₀, hK_g, hG⟩ := exists_uniform_local_graph hcomp hpatch
  obtain ⟨δ, hS⟩ := exists_smallDelta hn hK_g hr₀
  let G : ∀ x ∈ M, LocalGraph n M x r₀ K_g := fun x hx => Classical.choice (hG x hx)
  obtain ⟨GN⟩ := exists_genericNet hn hcomp hMne hS G
  let d := (validFaces GN).card
  let e : Fin d ≃ validFaces GN := (validFaces GN).equivFin.symm
  let K_c := stdBasisComplex (baryChainFaces e) (baryChainFaces_ne e) (baryChainFaces_down e)
  -- Downward induction from k = n + 1 down to k = 1
  have hdown : ∀ r : ℕ, r ≤ n →
      ∃ h : E d → E m,
        ContinuousOn h (baryKGe e (n + 1 - r)) ∧
        Set.BijOn h (baryKGe e (n + 1 - r)) (baryMGe GN (n + 1 - r)) ∧
        ∀ x ∈ baryKGe e (n + 1 - r), ∀ I ∈ validFaces GN, n + 1 - r ≤ I.card →
          (h x ∈ voronoiCell GN I ↔ x ∈ baryKCell e I) := by
    intro r
    induction r with
    | zero =>
      intro _
      simpa using bary_base_case hn hS GN
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have heq : n + 1 - r = (n + 1 - (r + 1)) + 1 := by omega
      rw [heq] at hprev
      exact bary_inductive_step hn hcomp hS GN (n + 1 - (r + 1)) (by omega) (by omega) hprev
  obtain ⟨h, hcont, hbij, _⟩ := hdown n le_rfl
  have hn1 : n + 1 - n = 1 := by omega
  rw [hn1] at hcont hbij
  have hK1 : baryKGe e 1 = K_c.space := by
    ext x
    simp only [baryKGe, K_c, Set.mem_setOf_eq, and_iff_left_iff_imp]
    intro _ a _
    exact Finset.card_pos.mpr ((mem_validFaces_iff GN _).mp (e a).2).1
  have hM1 : baryMGe GN 1 = M := by
    ext y
    simp only [baryMGe, Set.mem_iUnion, Finset.mem_filter]
    constructor
    · rintro ⟨I, _, hyI⟩; exact voronoiCell_subset_M GN I hyI
    · intro hyM
      obtain ⟨I, hIne, hyint⟩ := voronoiCell_cover GN hyM
      exact ⟨I, ⟨(mem_validFaces_iff GN I).mpr ⟨hIne, ⟨y, hyint.1⟩⟩, Finset.card_pos.mpr hIne⟩, hyint.1⟩
  rw [hK1] at hcont hbij
  rw [hM1] at hbij
  let f : K_c.space → M := fun x => ⟨h x.1, hbij.mapsTo x.2⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp hcont) _
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ heq
      exact Subtype.ext (hbij.injOn x₁.2 x₂.2 (congrArg Subtype.val heq))
    · intro y
      obtain ⟨x, hx, hxeq⟩ := hbij.surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxeq⟩
  haveI : CompactSpace K_c.space :=
    isCompact_iff_compactSpace.mp (stdBasisComplex_isCompact_space _ _ _)
  let homeo : K_c.space ≃ₜ M :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont
  exact ⟨d, K_c, homeo, stdBasisComplex_faces_finite _ _ _, baryComplex_facets_card hn hcomp hS GN⟩

end WhiteheadH1

theorem OMA.solution : OMA.R_mo_393085_R1.H1 := by
  intro n m M hcomp hpatch
  by_cases hM : M.Nonempty
  · by_cases hn : n = 0
    · subst hn
      exact WhiteheadH1.H1_zero m M hcomp hpatch
    · exact WhiteheadH1.H1_pos (Nat.pos_of_ne_zero hn) M hcomp hM hpatch
  · rw [Set.not_nonempty_iff_eq_empty] at hM
    subst hM
    exact WhiteheadH1.H1_empty n m

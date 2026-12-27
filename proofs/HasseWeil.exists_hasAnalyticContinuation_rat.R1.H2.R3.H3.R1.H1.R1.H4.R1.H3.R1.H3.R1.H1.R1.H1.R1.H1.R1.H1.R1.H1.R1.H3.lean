import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Descent of a finite family of spaces of expansions

For each nonzero space take the vector of maximal initial vanishing,
normalised by its first nonzero coefficient. Coefficient automorphisms
preserve this rule. A finite orbit of complex numbers consists of
algebraic numbers. A finite set of separating coefficients then suffices
to descend the entire family to one finite Galois extension.
-/

namespace KummerFiniteDescent

private def Normalised (V : Submodule ℂ (ℕ → ℂ)) (f : ℕ → ℂ) : Prop :=
  f ∈ V ∧ ∃ n : ℕ, (∀ i < n, f i = 0) ∧ f n = 1 ∧
    ∀ g ∈ V, (∀ i ≤ n, g i = 0) → g = 0

private lemma finite_bound (V : Submodule ℂ (ℕ → ℂ)) [FiniteDimensional ℂ V] :
    ∃ n : ℕ, ∀ f ∈ V, (∀ i < n, f i = 0) → f = 0 := by
  classical
  let K (n : ℕ) : Submodule ℂ V :=
    { carrier := {f | ∀ i < n, (f : ℕ → ℂ) i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := by
        intro f g hf hg i hi
        change (f : ℕ → ℂ) i + (g : ℕ → ℂ) i = 0
        rw [hf i hi, hg i hi, add_zero]
      smul_mem' := by
        intro c f hf i hi
        change c • (f : ℕ → ℂ) i = 0
        rw [hf i hi, smul_zero] }
  have ex : ∃ d : ℕ, ∃ n : ℕ, Module.finrank ℂ (K n) = d := ⟨_, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec ex
  refine ⟨n, ?_⟩
  intro f hf hzero
  funext i
  have le : K (n+i+1) ≤ K n := fun _ hx j hj => hx j (by omega)
  have eq : K (n+i+1) = K n := by
    by_contra ne
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le ne)
    exact Nat.find_min ex (lt.trans_eq hn) ⟨n+i+1, rfl⟩
  have hm : (⟨f, hf⟩ : V) ∈ K (n+i+1) := by
    rw [eq]
    exact hzero
  exact hm i (by omega)

private lemma normalised_exists (V : Submodule ℂ (ℕ → ℂ)) [FiniteDimensional ℂ V]
    (hV : V ≠ ⊥) : ∃ f, Normalised V f := by
  classical
  let P (n : ℕ) := ∀ f ∈ V, (∀ i < n, f i = 0) → f = 0
  have ex : ∃ n, P n := finite_bound V
  have pos : 0 < Nat.find ex := by
    by_contra! hn
    obtain ⟨f, hf, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    exact ne (Nat.find_spec ex f hf (fun i hi => by omega))
  let n := Nat.find ex - 1
  have hn : n + 1 = Nat.find ex := by dsimp only [n]; omega
  have last : ¬ P n := Nat.find_min ex (show n < Nat.find ex by omega)
  unfold P at last
  push Not at last
  obtain ⟨f, hf, hz, ne⟩ := last
  have nonzero : f n ≠ 0 := by
    intro he
    apply ne
    apply Nat.find_spec ex f hf
    intro i hi
    rcases lt_or_eq_of_le (show i ≤ n by omega) with h|h
    · exact hz i h
    · exact h.symm ▸ he
  refine ⟨(f n)⁻¹ • f, V.smul_mem _ hf, n, ?_, ?_, ?_⟩
  · intro i hi
    rw [Pi.smul_apply, hz i hi, smul_zero]
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ nonzero]
  · exact fun g hg h => Nat.find_spec ex g hg fun i hi => h i (by omega)

private lemma Normalised.ne_zero {V : Submodule ℂ (ℕ → ℂ)} {f : ℕ → ℂ}
    (h : Normalised V f) : f ≠ 0 := by
  obtain ⟨_, n, _, hn, _⟩ := h
  intro he
  simpa [he] using hn

private lemma Normalised.unique {V : Submodule ℂ (ℕ → ℂ)} {f g : ℕ → ℂ}
    (hf : Normalised V f) (hg : Normalised V g) : f = g := by
  have fn := hf.ne_zero
  have gn := hg.ne_zero
  obtain ⟨fm, n, fz, fo, fu⟩ := hf
  obtain ⟨gm, m, gz, go, gu⟩ := hg
  rcases lt_trichotomy n m with h|h|h
  · exact (gn (fu g gm (fun i hi => gz i (hi.trans_lt h)))).elim
  · subst m
    apply sub_eq_zero.mp
    apply fu _ (V.sub_mem fm gm)
    intro i hi
    rw [Pi.sub_apply]
    rcases lt_or_eq_of_le hi with lt|rfl
    · rw [fz i lt, gz i lt, sub_self]
    · rw [fo, go, sub_self]
  · exact (fn (gu f fm (fun i hi => fz i (hi.trans_lt h)))).elim

private lemma Normalised.transform {V W : Submodule ℂ (ℕ → ℂ)} {f : ℕ → ℂ}
    (hf : Normalised V f) (σ : ℂ ≃ₐ[ℚ] ℂ) (h : ∀ g, g ∈ V ↔ σ ∘ g ∈ W) :
    Normalised W (σ ∘ f) := by
  obtain ⟨fm, n, fz, fo, fu⟩ := hf
  refine ⟨(h f).mp fm, n, ?_, ?_, ?_⟩
  · exact fun i hi => (congrArg σ (fz i hi)).trans (map_zero σ)
  · exact (congrArg σ fo).trans (map_one σ)
  · intro g hg hz
    have hcomp : σ ∘ (σ.symm ∘ g) = g := by funext i; simp
    have hm : σ.symm ∘ g ∈ V := (h _).mpr (by rw [hcomp]; exact hg)
    have he := fu _ hm fun i hi => (congrArg σ.symm (hz i hi)).trans (map_zero σ.symm)
    rw [he] at hcomp
    exact hcomp.symm.trans (by funext i; simp)

/-- A polynomial-ring automorphism in a transcendence basis extends to
an automorphism of the full algebraically closed field. -/
private lemma extend_poly {K ι : Type} [Field K] [Algebra K ℂ] {v : ι → ℂ}
    (h : IsTranscendenceBasis K v)
    (π : MvPolynomial ι K ≃+* MvPolynomial ι K) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ p : MvPolynomial ι K,
      σ (MvPolynomial.aeval v p) = MvPolynomial.aeval v (π p) := by
  let A := Algebra.adjoin K (Set.range v)
  letI : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v h
  let E := h.1.aevalEquiv.toRingEquiv
  let e : A ≃+* A := E.symm.trans (π.trans E)
  let τ := IsAlgClosure.equivOfEquiv ℂ ℂ e
  refine ⟨τ.toRatAlgEquiv, fun p => ?_⟩
  change τ (algebraMap A ℂ (E p)) = algebraMap A ℂ (E (π p))
  have eq : e (E p) = E (π p) := by simp [e]
  exact (IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e (E p)).trans
    (congrArg (algebraMap A ℂ) eq)

private lemma prolong {K : Type} [Field K] [Algebra K ℂ] (τ : K ≃+* K) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ a, σ (algebraMap K ℂ a) = algebraMap K ℂ (τ a) := by
  obtain ⟨ι, v, h⟩ := exists_isTranscendenceBasis' K ℂ
  obtain ⟨σ, hσ⟩ := extend_poly h (MvPolynomial.mapEquiv ι τ)
  refine ⟨σ, fun a => ?_⟩
  simpa only [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, MvPolynomial.aeval_C]
    using! hσ (MvPolynomial.C a)

private lemma algebraic_orbit (z : ℂ) (S : Set ℂ) (hs : S.Finite)
    (ho : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ z ∈ S) : IsAlgebraic ℚ z := by
  classical
  by_contra hz
  have h : AlgebraicIndepOn ℚ id ({z} : Set ℂ) := by
    change AlgebraicIndependent ℚ ((↑) : ({z} : Set ℂ) → ℂ)
    exact (algebraicIndependent_singleton_iff (R := ℚ)
      (x := ((↑) : ({z} : Set ℂ) → ℂ)) ⟨z, rfl⟩).mpr hz
  obtain ⟨t, ht, basis⟩ := exists_isTranscendenceBasis_superset h
  let i : t := ⟨z, ht rfl⟩
  have sub : t ⊆ S := by
    intro y hy
    let j : t := ⟨y, hy⟩
    let π := Equiv.swap i j
    obtain ⟨σ, hσ⟩ := extend_poly basis (MvPolynomial.renameEquiv ℚ π).toRingEquiv
    have he : σ z = y := by
      have hf := hσ (MvPolynomial.X i)
      change σ (MvPolynomial.aeval ((↑) : t → ℂ) (MvPolynomial.X i : MvPolynomial t ℚ)) =
        MvPolynomial.aeval ((↑) : t → ℂ)
          (MvPolynomial.rename π (MvPolynomial.X i : MvPolynomial t ℚ)) at hf
      rw [MvPolynomial.aeval_X, MvPolynomial.rename_X, MvPolynomial.aeval_X,
        show π i = j from Equiv.swap_apply_left i j] at hf
      exact hf
    exact he ▸ ho σ
  haveI : Finite t := (hs.subset sub).to_subtype
  have hc : Cardinal.mk ℂ ≤ Cardinal.aleph0 :=
    (IsAlgClosed.cardinal_le_max_transcendence_basis' _ basis).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  rw [Cardinal.mk_complex] at hc
  exact Cardinal.aleph0_lt_continuum.not_ge hc

private abbrev Cbar := ↥(algebraicClosure ℚ ℂ)

/-- One separating coefficient for each pair of labels generates a
sufficient field, once we take the normal closure. -/
private lemma field_of_coordinates {X : Type} [Finite X] (a : X → ℕ → Cbar)
    (ha : Function.Injective a)
    (h : ∀ τ : Cbar ≃ₐ[ℚ] Cbar, ∀ x, ∃ y, ∀ n, a y n = τ (a x n))
    (l : ℕ) (hl : 0 < l) (D : Type) [Field D] [NumberField D] :
    ∃ E : IntermediateField ℚ Cbar, FiniteDimensional ℚ E ∧ IsGalois ℚ E ∧
      Nonempty (Algebra D E) ∧ (∃ ζ : E, IsPrimitiveRoot ζ l) ∧
      ∀ x n, a x n ∈ E := by
  classical
  have sep (t : X × X) : ∃ i, a t.1 i = a t.2 i → t.1 = t.2 := by
    by_cases eq : t.1 = t.2
    · exact ⟨0, fun _ => eq⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (ha.ne eq)
    exact ⟨i, fun he => (hi he).elim⟩
  choose j hj using sep
  haveI : IsAlgClosure ℚ Cbar := by
    exact algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsAlgClosed Cbar := IsAlgClosure.isAlgClosed ℚ
  haveI : IsGalois ℚ Cbar := ⟨⟩
  haveI : NeZero (l : Cbar) := ⟨Nat.cast_ne_zero.mpr hl.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Cbar l
  let δ : D →ₐ[ℚ] Cbar := IsAlgClosed.lift
  obtain ⟨d, hd⟩ := Field.exists_primitive_element ℚ D
  let S := insert ζ (insert (δ d) (Set.range (fun t : X × X => a t.1 (j t))))
  haveI : Finite S := (((Set.finite_range (fun t : X × X => a t.1 (j t))).insert
    (δ d)).insert ζ).to_subtype
  let L := FiniteGaloisIntermediateField.adjoin ℚ S
  let E := L.toIntermediateField
  have hs : S ⊆ E := FiniteGaloisIntermediateField.subset_adjoin ℚ S
  have hdE : δ d ∈ E := hs (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hδ : ∀ u : D, δ u ∈ E := by
    have hm : IntermediateField.adjoin ℚ {d} ≤ IntermediateField.comap δ E :=
      IntermediateField.adjoin_simple_le_iff.mpr hdE
    rw [hd] at hm
    exact fun u => hm (show u ∈ (⊤ : IntermediateField ℚ D) from trivial)
  let δ' : D →ₐ[ℚ] E := δ.codRestrict E.toSubalgebra hδ
  have hζE : ζ ∈ E := hs (Set.mem_insert _ _)
  refine ⟨E, L.finiteDimensional, L.isGalois, ⟨δ'.toRingHom.toAlgebra⟩,
    ⟨⟨ζ, hζE⟩, IsPrimitiveRoot.of_map_of_injective (f := E.val) hζ E.val.injective⟩, ?_⟩
  intro x n
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro τ hτ
  obtain ⟨y, hy⟩ := h τ x
  have hs' : a x (j (x, y)) ∈ E := hs <| Set.mem_insert_of_mem _ <|
    Set.mem_insert_of_mem _ ⟨(x, y), rfl⟩
  have fix := (IntermediateField.mem_fixingSubgroup_iff E τ).mp hτ _ hs'
  have he : x = y := hj (x,y) (fix.symm.trans (hy _).symm)
  subst y
  exact (hy n).symm

set_option maxHeartbeats 650000 in
/-- The labelled spaces have simultaneous algebraic representatives.
The action on labels comes from coefficient automorphisms on the whole
spaces, as well as on the chosen representatives. -/
private theorem descent :
    ∀ (X : Type) [AddCommGroup X] [Finite X] (V : X → Submodule ℂ (ℕ → ℂ)),
    (∀ x, V x ≠ ⊥ ∧ FiniteDimensional ℂ (V x)) →
    (∀ x y f, f ∈ V x → f ∈ V y → f ≠ 0 → x = y) →
    (∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ e : X →+ X, ∀ x f, f ∈ V x ↔ σ ∘ f ∈ V (e x)) →
    ∀ l : ℕ, 0 < l → ∀ (D : Type) [Field D] [NumberField D],
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (_ : Algebra D L)
      (ι : L →ₐ[ℚ] ℂ) (U : X → ℕ → L) (r : (L ≃ₐ[ℚ] L) →* AddMonoid.End X),
      (∃ ζ : L, IsPrimitiveRoot ζ l) ∧ Function.Injective U ∧
      (∀ x, ι ∘ U x ∈ V x ∧ U x ≠ 0) ∧
      (∀ g x n, U (r g x) n = g (U x n)) ∧
      ∀ g, ∃ σ : ℂ ≃ₐ[ℚ] ℂ, (∀ a, σ (ι a) = ι (g a)) ∧
        ∀ x f, f ∈ V x ↔ σ ∘ f ∈ V (r g x) := by
  classical
  intro X _ _ V hV separate stable l hl D _ _
  have normal (x : X) : ∃ f, Normalised (V x) f := by
    haveI : FiniteDimensional ℂ (V x) := (hV x).2
    exact normalised_exists _ (hV x).1
  choose f hf using normal
  have fi : Function.Injective f := by
    intro x y h
    exact separate x y (f x) (hf x).1 (h.symm ▸ (hf y).1) (hf x).ne_zero
  have perm (σ : ℂ ≃ₐ[ℚ] ℂ) : ∃ e : X →+ X,
      (∀ x w, w ∈ V x ↔ σ ∘ w ∈ V (e x)) ∧ ∀ x n, f (e x) n = σ (f x n) := by
    obtain ⟨e, he⟩ := stable σ
    exact ⟨e, he, fun x n =>
      congrFun ((hf (e x)).unique ((hf x).transform σ (he x))) n⟩
  have algebraic (x : X) (n : ℕ) : IsAlgebraic ℚ (f x n) := by
    apply algebraic_orbit (f x n) (Set.range (fun y => f y n)) (Set.finite_range _)
    intro σ
    obtain ⟨e, _, he⟩ := perm σ
    exact ⟨e x, he x n⟩
  let a : X → ℕ → Cbar := fun x n => ⟨f x n, mem_algebraicClosure_iff.mpr (algebraic x n)⟩
  have ai : Function.Injective a := by
    intro x y h
    exact fi <| funext fun n => congrArg (algebraMap Cbar ℂ) (congrFun h n)
  have orbit (τ : Cbar ≃ₐ[ℚ] Cbar) (x : X) : ∃ y, ∀ n, a y n = τ (a x n) := by
    obtain ⟨σ, hσ⟩ := prolong τ.toRingEquiv
    obtain ⟨e, _, he⟩ := perm σ
    refine ⟨e x, fun n => (algebraMap Cbar ℂ).injective ?_⟩
    exact (he x n).trans (hσ (a x n))
  obtain ⟨E, fd, gal, ⟨alg⟩, hroot, mem⟩ :=
    field_of_coordinates a ai orbit l hl D
  haveI : FiniteDimensional ℚ E := fd
  haveI : IsGalois ℚ E := gal
  let ι : E →ₐ[ℚ] ℂ := (algebraicClosure ℚ ℂ).val.comp E.val
  let U : X → ℕ → E := fun x n => ⟨a x n, mem x n⟩
  have hu (x : X) : ι ∘ U x = f x := rfl
  have ui : Function.Injective U := by
    intro x y h
    apply fi
    rw [← hu, ← hu, h]
  haveI : IsAlgClosure ℚ Cbar := by
    exact algebraicClosure.isAlgClosure ℚ ℂ
  have lift (g : E ≃ₐ[ℚ] E) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ b : E, σ (ι b) = ι (g b) := by
    obtain ⟨σ, hσ⟩ := prolong (g.liftNormal Cbar).toRingEquiv
    refine ⟨σ, fun b => ?_⟩
    exact (hσ (algebraMap E Cbar b)).trans
      (congrArg (algebraMap Cbar ℂ) (g.liftNormal_commutes Cbar b))
  choose σ hσ using lift
  choose e he hc using fun g => perm (σ g)
  have equiv (g : E ≃ₐ[ℚ] E) (x : X) (n : ℕ) : U (e g x) n = g (U x n) := by
    exact ι.injective ((hc g x n).trans (hσ g (U x n)))
  let r : (E ≃ₐ[ℚ] E) →* AddMonoid.End X :=
    { toFun := e
      map_one' := by
        apply AddMonoidHom.ext
        intro x
        apply ui
        exact funext fun n => equiv 1 x n
      map_mul' := by
        intro g h
        apply AddMonoidHom.ext
        intro x
        apply ui
        funext n
        change U (e (g*h) x) n = U (e g (e h x)) n
        rw [equiv, equiv g, equiv h, AlgEquiv.mul_apply] }
  refine ⟨E, inferInstance, NumberField.of_module_finite ℚ E, gal, alg, ι, U, r,
    hroot, ui, ?_, equiv, fun g => ⟨σ g, hσ g, he g⟩⟩
  intro x
  rw [hu]
  refine ⟨(hf x).1, fun h => (hf x).ne_zero ?_⟩
  rw [← hu, h]
  funext n
  exact map_zero ι

end KummerFiniteDescent

open KummerFiniteDescent
open scoped PowerSeries

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro l hl X _ _ R V h D _ _
  obtain ⟨hV, sep, ordinary, stable⟩ := h
  have prime : Nat.Prime l := Fact.out
  obtain ⟨L, fL, nL, gal, alg, ι, U, r, hz, _, hv, he, _⟩ :=
    descent X V hV sep (fun σ => by
      obtain ⟨e, he, _⟩ := stable σ
      exact ⟨e, he⟩) l prime.pos D
  let K := AlgebraicClosure ℚ
  haveI : IsAlgClosure ℚ K := by
    have h : @IsAlgClosure ℚ K _ _ (AlgebraicClosure.instAlgebra ℚ) _ := inferInstance
    exact h
  let j : L →ₐ[ℚ] K := IsAlgClosed.lift
  letI : Algebra L K := j.toRingHom.toAlgebra
  letI : IsScalarTower ℚ L K := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  letI : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.tower_top (K := ℚ) L
  letI : Algebra L ℂ := ι.toRingHom.toAlgebra
  let b : K →ₐ[L] ℂ := IsAlgClosed.lift
  have bj (a : L) : b (j a) = ι a := b.commutes a
  have hn (x : X) : ι ∘ U x ≠ 0 := by
    intro hz'
    apply (hv x).2
    funext n
    exact ι.injective ((congrFun hz' n).trans (map_zero ι).symm)
  refine ⟨L, fL, nL, gal, alg, r, j.toRingHom, b.toRingHom, hz, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨F, hF, hp⟩ := ordinary x _ (hv x).1 (hn x)
    let Z := PowerSeries.mk (U x) ^ l
    have hx : PowerSeries.expand l prime.ne_zero F = PowerSeries.map ι.toRingHom Z := by
      unfold Z
      rw [hp, map_pow]
      apply congrArg (fun z : ℂ⟦X⟧ => z ^ l)
      apply PowerSeries.ext
      intro n
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, Function.comp_apply] <;> rfl
    let P := PowerSeries.mk fun n => PowerSeries.coeff (l*n) Z
    have eq : PowerSeries.map b.toRingHom (PowerSeries.map j.toRingHom P) = F := by
      apply PowerSeries.ext
      intro n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
      change b (j (PowerSeries.coeff n P)) = PowerSeries.coeff n F
      rw [bj]
      simpa only [P, PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
        using! congrArg (PowerSeries.coeff (R := ℂ) (l*n)) hx.symm
    refine ⟨P, ?_⟩
    change R x (PowerSeries.map b.toRingHom (PowerSeries.map j.toRingHom P))
    rw [eq]
    exact hF
  · intro q hq
    haveI : NeZero (q : K) := ⟨Nat.cast_ne_zero.mpr hq.ne_zero⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot K q
  · intro i
    exact ⟨(i.liftNormal K).toRingEquiv, fun a => i.liftNormal_commutes K a⟩
  · intro i g hg x F hF
    letI : Algebra K ℂ := b.toRingHom.toAlgebra
    obtain ⟨σ, hσ⟩ := prolong g
    have act (a : K) : σ (b a) = b (g a) := hσ a
    have compat (a : L) : σ (ι a) = ι (i a) := by
      rw [← bj, act, show g (j a) = j (i a) from hg a, bj]
    obtain ⟨e, hspace, reps⟩ := stable σ
    have lab : e x = r i x := by
      have iden : σ ∘ (ι ∘ U x) = ι ∘ U (r i x) := by
        funext n
        simp only [Function.comp_apply, he, compat]
      have mem := (hspace x _).mp (hv x).1
      rw [iden] at mem
      exact sep _ _ _ mem (hv _).1 (hn _)
    have eq : PowerSeries.map σ.toRingHom (PowerSeries.map b.toRingHom F) =
        PowerSeries.map b.toRingHom (PowerSeries.map g.toRingHom F) := by
      apply PowerSeries.ext
      intro n
      simpa only [PowerSeries.coeff_map] using! act (PowerSeries.coeff n F)
    have hr := reps x _ hF
    rw [lab, eq] at hr
    exact hr

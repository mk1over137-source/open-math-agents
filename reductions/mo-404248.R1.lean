import OMAStatements.S_mo_404248

/-!
# A regular product realizes all irreducibles (mo-404248, reduction R1)

Problem by DDL, https://mathoverflow.net/questions/404248
Credit: @mk1over137-source

Let G act by left multiplication on the factors of an abelian variety
raised to its G-th power. Its geometric points, and hence compatible
torsion towers, have G-indexed coordinates. A nonzero continuous additive
functional on one factor gives the regular representation in the dual
by taking its pullbacks. Matrix coefficients now embed every irreducible.

The geometric inputs below concern abelian varieties alone. Neither the
action nor the occurrence of any representation is assumed.
-/

namespace OMA.R_mo_404248_R1

open OMA.S_mo_404248
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

/-- Existence of a nonzero abelian variety, for instance an elliptic curve. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [Fintype k], ∃ A : GroupScheme k,
    AbelianVariety A ∧ Nontrivial (Points A)

/-- Nonvanishing of the continuous dual of the Tate module in positive
dimension. The classical Tate module theorem gives rank twice the dimension. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime], (p : k) ≠ 0 →
    ∀ A : GroupScheme k, AbelianVariety A → Nontrivial (Points A) →
    ∃ φ : Tate A p → ℚ_[p], (∃ t, φ t ≠ 0) ∧
      (∀ t u z : Tate A p, (∀ n, z.val n = t.val n * u.val n) → φ z = φ t + φ u) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n, ∀ t : Tate A p, t.val n = 1 → ‖φ t‖ < ε)

/-- Left translation on the indices of a categorical power induces automorphisms
of that power, with the action determined by the projections. -/
theorem permAction {C : Type*} [CategoryTheory.Category C] {G : Type*} [Group G]
    {A P : C} (π : G → (P ⟶ A))
    (univ : ∀ (X : C) (f : G → (X ⟶ A)), ∃! t : X ⟶ P, ∀ i, t ≫ π i = f i) :
    ∃ τ : G →* CategoryTheory.Aut P, ∀ g i, (τ g).hom ≫ π i = π (g⁻¹ * i) := by
  choose t ht using fun g : G => (univ P (fun i => π (g⁻¹ * i))).exists
  have hext (u v : P ⟶ P) (h : ∀ i, u ≫ π i = v ≫ π i) : u = v :=
    (univ P (fun i => v ≫ π i)).unique h (fun _ => rfl)
  have h1 : t 1 = 𝟙 P := by
    apply hext
    intro i
    rw [ht, inv_one, one_mul, Category.id_comp]
  have hmul (g k : G) : t (g * k) = t k ≫ t g := by
    apply hext
    intro i
    rw [Category.assoc, ht, ht, ht, mul_inv_rev, mul_assoc]
  let u : G → CategoryTheory.Aut P := fun g =>
    ⟨t g, t g⁻¹, by rw [← hmul, inv_mul_cancel, h1], by rw [← hmul, mul_inv_cancel, h1]⟩
  exact ⟨{ toFun := u
           map_one' := CategoryTheory.Aut.ext h1
           map_mul' := fun g k => CategoryTheory.Aut.ext (hmul g k) }, ht⟩

/-- A finite linear combination is small on a common member of a decreasing family. -/
theorem cont_sum {I X : Type*} [Fintype I] {K : Type*} [NormedField K]
    (D : ℕ → X → Prop) (anti : ∀ n m, n ≤ m → ∀ x, D m x → D n x)
    (f : I → X → K) (hf : ∀ i (ε : ℝ), 0 < ε → ∃ n, ∀ x, D n x → ‖f i x‖ < ε)
    (c : I → K) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, ∀ x, D n x → ‖∑ i, c i * f i x‖ < ε := by
  classical
  suffices h : ∀ s : Finset I, ∀ δ : ℝ, 0 < δ →
      ∃ n, ∀ x, D n x → ‖∑ i ∈ s, c i * f i x‖ < δ from h Finset.univ ε hε
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun δ hδ => ⟨0, fun _ _ => by simpa using hδ⟩
  | @insert a s ha ih =>
    intro δ hδ
    have hp : 0 < ‖c a‖ + 1 := by positivity
    obtain ⟨n, hn⟩ := hf a (δ / 2 / (‖c a‖ + 1)) (by positivity)
    obtain ⟨m, hm⟩ := ih (δ / 2) (half_pos hδ)
    refine ⟨max n m, fun x hx => ?_⟩
    have ha' : ‖c a * f a x‖ < δ / 2 := by
      rw [norm_mul, mul_comm]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (norm_nonneg _)) ((lt_div_iff₀ hp).mp (hn x (anti _ _ (le_max_left _ _) x hx)))
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (norm_add_le _ _) ((add_lt_add ha'
      (hm x (anti _ _ (le_max_right _ _) x hx))).trans_eq (add_halves δ))

section Powers
variable {F : Type} [Field F] (A : GroupScheme F)
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
/-- The product of abelian varieties over the base field is an abelian variety. -/
theorem abelian_binary (B : GroupScheme F) (hA : AbelianVariety A) (hB : AbelianVariety B) :
    AbelianVariety (F := F) {X := A.X ⊗ B.X} := by
  obtain ⟨ha1,ha2,ha3⟩ := hA
  obtain ⟨hb1,hb2,hb3⟩ := hB
  change Smooth (A.X ⊗ B.X).hom ∧ IsProper (A.X ⊗ B.X).hom ∧ GeometricallyConnected (A.X ⊗ B.X).hom
  rw [Over.tensorObj_hom]
  exact ⟨inferInstance, inferInstance, GeometricallyConnected.comp _ _⟩

/-- Finite nonempty powers are obtained by iterating the binary product.
We keep the universal property on all schemes over the base field. -/
theorem abelian_power (ha : AbelianVariety A) (I : Type) [Finite I] :
    Nonempty I → ∃ (P : GroupScheme F) (π : I → (P.X ⟶ A.X)), AbelianVariety P ∧
      (∀ (X : Over (Spec (CommRingCat.of F))) (f : I → (X ⟶ A.X)),
        ∃! t : X ⟶ P.X, ∀ i, t ≫ π i = f i) ∧ (∀ i, IsMonHom (π i)) := by
  induction I using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro h
    obtain ⟨P, π, hp, hu, hm⟩ := ih (h.map e.symm)
    refine ⟨P, fun i => π (e.symm i), hp, ?_, fun i => hm _⟩
    intro X f
    obtain ⟨t, ht, ut⟩ := hu X (fun i => f (e i))
    refine ⟨t, fun i => (ht _).trans (congrArg f (e.apply_symm_apply i)), ?_⟩
    intro s hs
    apply ut
    intro i
    simpa only [e.symm_apply_apply] using hs (e i)
  | h_empty =>
    rintro ⟨i⟩
    exact PEmpty.elim i
  | @h_option J _ ih =>
    intro _
    by_cases hj : Nonempty J
    · obtain ⟨P, π, hp, hu, hm⟩ := ih hj
      let pr : Option J → (A.X ⊗ P.X ⟶ A.X)
        | none => fst _ _
        | some i => snd _ _ ≫ π i
      refine ⟨{X := A.X ⊗ P.X}, pr, abelian_binary A P ha hp, ?_, ?_⟩
      · intro X f
        obtain ⟨t, ht, ut⟩ := hu X (fun i => f (some i))
        refine ⟨lift (f none) t, ?_, ?_⟩
        · intro i
          cases i with
          | none => exact lift_fst _ _
          | some i =>
            change lift (f none) t ≫ snd A.X P.X ≫ π i = _
            rw [← Category.assoc, lift_snd, ht]
        · intro s hs
          apply CartesianMonoidalCategory.hom_ext
          · rw [lift_fst]
            exact hs none
          · rw [lift_snd]
            apply ut
            intro i
            rw [Category.assoc]
            exact hs (some i)
      · intro i
        cases i with
        | none =>
          change IsMonHom (fst A.X P.X)
          infer_instance
        | some i =>
          have := hm i
          change IsMonHom (snd A.X P.X ≫ π i)
          infer_instance
    · refine ⟨A, fun _ => 𝟙 _, ha, ?_, fun _ => inferInstance⟩
      intro X f
      refine ⟨f none, ?_, fun s hs => (Category.comp_id s).symm.trans (hs none)⟩
      rintro (_ | i)
      · exact Category.comp_id _
      · exact (hj ⟨i⟩).elim

theorem product_exists (I : Type) [Fintype I] [Nonempty I] (ha : AbelianVariety A) :
    ∃ (P : GroupScheme F) (π : I → (P.X ⟶ A.X)), AbelianVariety P ∧
      (∀ (X : Over (Spec (CommRingCat.of F))) (f : I → (X ⟶ A.X)),
        ∃! t : X ⟶ P.X, ∀ i, t ≫ π i = f i) ∧
      (∀ (i : I) (x y : Points P), (x * y) ≫ π i = (x ≫ π i) * (y ≫ π i)) := by
  obtain ⟨P, π, hp, hu, hm⟩ := abelian_power A ha I inferInstance
  refine ⟨P, π, hp, hu, ?_⟩
  intro i x y
  have := hm i
  exact MonObj.mul_comp x y (π i)

end Powers

/-- The projections identify geometric points with tuples. Under that identification
the permutation action fixes the identity, so normalization preserves the action. -/
theorem faithful_coords {F : Type} [Field F] {A P : GroupScheme F} {G : Type}
    [Group G] [Nontrivial (Points A)] (π : G → (P.X ⟶ A.X))
    (univ : ∀ (X : Over (Spec (CommRingCat.of F))) (f : G → (X ⟶ A.X)),
      ∃! t : X ⟶ P.X, ∀ i, t ≫ π i = f i)
    (mul : ∀ (i : G) (x y : Points P), (x * y) ≫ π i = (x ≫ π i) * (y ≫ π i))
    (τ : G →* CategoryTheory.Aut P.X) (ht : ∀ g i, (τ g).hom ≫ π i = π (g⁻¹ * i)) :
    Function.Injective τ ∧ ∃ e : Points P ≃* (G → Points A),
      ∀ g x i, e (normalized P (τ g) x) i = e x (g⁻¹ * i) := by
  classical
  have hpoints (f : G → Points A) : ∃! t : Points P, ∀ i, t ≫ π i = f i := univ _ f
  choose lift hlift using fun f => (hpoints f).exists
  let e : Points P ≃* (G → Points A) :=
    { toFun := fun x i => x ≫ π i
      invFun := lift
      left_inv := fun x => (hpoints (fun i => x ≫ π i)).unique (hlift _) (fun _ => rfl)
      right_inv := fun f => funext (hlift f)
      map_mul' := fun x y => funext fun i => mul i x y }
  have act (g : G) (x : Points P) (i : G) :
      e (x ≫ (τ g).hom) i = e x (g⁻¹ * i) := by
    change (x ≫ (τ g).hom) ≫ π i = x ≫ π (g⁻¹ * i)
    rw [Category.assoc, ht]
  constructor
  · obtain ⟨a, b, hab⟩ := exists_pair_ne (Points A)
    intro g k h
    by_contra hne
    obtain ⟨x, hx⟩ := e.surjective (fun i => if i = 1 then a else b)
    have he := act g x g
    rw [h, act, hx, inv_mul_cancel] at he
    simp [inv_mul_eq_one, Ne.symm hne, Ne.symm hab] at he
  · refine ⟨e, fun g x i => ?_⟩
    have h1 : (1 : Points P) ≫ (τ g).hom = 1 := by
      apply e.injective
      funext j
      rw [act, map_one]
      rfl
    rw [normalized, h1, div_one, act]

variable {F : Type} [Field F] {A P : GroupScheme F} {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G]

omit [Group G] in
/-- A pointwise product identification lifts to compatible towers.
The formula on each level also controls continuity at the identity. -/
theorem tower_coords (e : Points P ≃* (G → Points A)) (l : ℕ) :
    ∃ q : Tate P l → (G → Tate A l), Function.Surjective q ∧
      ∀ t i n, (q t i).val n = e (t.val n) i := by
  let q : Tate P l → (G → Tate A l) := fun t i =>
    ⟨fun n => e (t.val n) i, by
      change e (t.val 0) i = 1
      rw [t.property.1, map_one]
      rfl, fun n => by
      change (e (t.val (n+1)) ^ l) i = e (t.val n) i
      rw [← map_pow, t.property.2]⟩
  refine ⟨q, ?_, fun _ _ _ => rfl⟩
  intro u
  let t : Tate P l := ⟨fun n => e.symm (fun i => (u i).val n), by
      change e.symm _ = _
      have h : (fun i => (u i).val 0) = 1 := funext fun i => (u i).property.1
      rw [h, map_one], fun n => by
      rw [← map_pow]
      exact congrArg e.symm (funext fun i => (u i).property.2 n)⟩
  refine ⟨t, funext fun i => Subtype.ext (funext fun n => ?_)⟩
  change e (e.symm (fun j => (u j).val n)) i = (u i).val n
  rw [e.apply_symm_apply]

omit [Fact p.Prime] in
theorem tower_anti (n m : ℕ) (hn : n ≤ m) (x : Tate P p) (hx : x.val m = 1) :
    x.val n = 1 := by
  induction m, hn using Nat.le_induction with
  | base => exact hx
  | succ m _ ih => exact ih (by rw [← x.property.2 m, hx, one_pow])

/-- The linear forms obtained by pulling back a single nonzero functional
along the projections give an injection of the regular representation.
We use the matrix coefficients of an irreducible to define its embedding. -/
theorem realize [Fintype G] (τ : G →* CategoryTheory.Aut P.X)
    (e : Points P ≃* (G → Points A))
    (he : ∀ g x i, e (normalized P (τ g) x) i = e x (g⁻¹ * i))
    (φ : Tate A p → ℚ_[p]) (hn : ∃ t, φ t ≠ 0)
    (ha : ∀ t u z : Tate A p, (∀ n, z.val n = t.val n * u.val n) → φ z = φ t + φ u)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ t : Tate A p, t.val n = 1 → ‖φ t‖ < ε)
    {V : Type} [AddCommGroup V] [Module ℚ_[p] V] [Nontrivial V]
    (ρ : Representation ℚ_[p] G V) [ρ.IsIrreducible] : occurs P p τ ρ := by
  classical
  obtain ⟨q, surj, hq⟩ := tower_coords e p
  obtain ⟨w, hw⟩ := hn
  let o : Tate A p := ⟨fun _ => 1, rfl, fun _ => one_pow _⟩
  have ho : φ o = 0 := by
    have h := ha o o o (fun _ => (one_mul _).symm)
    exact (add_left_cancel (a := φ o) ((h.symm).trans (add_zero _).symm))
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] hv₀
  let R : Representation ℚ_[p] G (G → ℚ_[p]) :=
    { toFun := fun g =>
        { toFun := fun f i => f (g⁻¹ * i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext f i; simp
      map_mul' := by intro g h; ext f i; simp [mul_assoc] }
  let M : V →ₗ[ℚ_[p]] (G → ℚ_[p]) :=
    { toFun := fun v i => L (ρ i⁻¹ v)
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro a x; ext i; simp }
  have hM (g : G) (v : V) : M (ρ g v) = R g (M v) := by
    funext i
    change L (ρ i⁻¹ (ρ g v)) = L (ρ (g⁻¹ * i)⁻¹ v)
    simp
  have inj : Function.Injective M := by
    let T := M.intertwiningMap_of_isIntertwiningMap ρ R hM
    refine (Representation.IsIrreducible.injective_or_eq_zero T).resolve_right ?_
    intro h
    have hz : T v₀ 1 = 0 := by rw [h]; rfl
    change L (ρ (1 : G)⁻¹ v₀) = 0 at hz
    simp [hL] at hz
  let B : V →ₗ[ℚ_[p]] (Tate P p → ℚ_[p]) :=
    { toFun := fun v t => ∑ i, M v i * φ (q t i)
      map_add' := by intro x y; funext t; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro a x; funext t; simp [Finset.mul_sum, mul_assoc] }
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro x y h
    apply inj
    funext j
    obtain ⟨t, ht⟩ := surj (fun i => if i = j then w else o)
    have single (v : V) : B v t = M v j * φ w := by
      change ∑ i, M v i * φ (q t i) = _
      rw [Finset.sum_eq_single j]
      · simp [ht]
      · intro i _ hij
        simp [ht, hij, ho]
      · simp
    exact mul_right_cancel₀ hw (by rw [← single, ← single, h])
  · intro v t u z hz
    change ∑ i, M v i * φ (q z i) = (∑ i, M v i * φ (q t i)) + ∑ i, M v i * φ (q u i)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ha (q t i) (q u i) (q z i) (fun n => by
      rw [hq, hq, hq, hz, map_mul]; rfl)]
  · intro v ε hε
    apply cont_sum (fun n (t : Tate P p) => t.val n = 1) tower_anti
      (fun i t => φ (q t i)) _ (M v) ε hε
    intro i δ hδ
    obtain ⟨n, h⟩ := hc δ hδ
    exact ⟨n, fun t ht => h _ (by rw [hq, ht, map_one]; rfl)⟩
  · intro g t
    obtain ⟨u, hu⟩ := surj (fun i => q t (g⁻¹ * i))
    refine ⟨u, ?_, ?_⟩
    · intro n
      apply e.injective
      funext i
      rw [he, ← hq, ← hq, hu]
    · intro v
      change ∑ i, M (ρ g v) i * φ (q u i) = ∑ i, M v i * φ (q t i)
      rw [hM, hu]
      exact Fintype.sum_equiv (Equiv.mulLeft g).symm _ _ (fun _ => rfl)

/-- A single power and a single faithful action work simultaneously for all
the indicated representations. In fact only irreducibility is used. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_404248.main := by
  intro existsA dual k _ _ l _ hl
  classical
  obtain ⟨A, ha, hnt⟩ := existsA k
  obtain ⟨φ, hn, hm, hc⟩ := dual k l hl A ha hnt
  obtain ⟨P, π, hp, hu, hmul⟩ := product_exists A (SLtwo k) ha
  obtain ⟨τ, ht⟩ := permAction π hu
  obtain ⟨hinj, e, he⟩ := faithful_coords π hu hmul τ ht
  refine ⟨P, τ, hp, hinj, ?_⟩
  intro V _ _ _ _ ρ hd
  have : ρ.IsIrreducible := hd.1
  exact realize τ e he φ hn hm hc ρ

end OMA.R_mo_404248_R1

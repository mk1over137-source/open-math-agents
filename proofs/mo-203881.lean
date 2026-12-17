import OMAStatements.S_mo_203881

open OMA.S_mo_203881
open MvPolynomial
noncomputable section
namespace ConeProjection

variable {r : ℕ}

/-- Polynomial coordinate maps take the closure into the closure of the image. -/
lemma subst_eval {s : ℕ} (P : Fin s → MvPolynomial (Fin r) ℂ) (x : Vec r)
    (f : MvPolynomial (Fin s) ℂ) :
    eval x (eval₂Hom C P f) = eval (fun i => eval x (P i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, eval₂Hom_X', hp, eval_X]

lemma linear_pullback {s : ℕ} (L : Vec r →ₗ[ℂ] Vec s) (f : MvPolynomial (Fin s) ℂ) :
    ∃ g : MvPolynomial (Fin r) ℂ, ∀ x, eval x g = eval (L x) f := by
  let P : Fin s → MvPolynomial (Fin r) ℂ :=
    fun j => ∑ i : Fin r, X i * C (L (Pi.single i 1) j)
  refine ⟨eval₂Hom C P f, ?_⟩
  intro x
  rw [subst_eval]
  have he : ∑ i : Fin r, x i • (Pi.single i (1 : ℂ) : Vec r) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hl := congrArg L he
  rw [map_sum] at hl
  simp only [map_smul] at hl
  rw [← hl]
  apply congrArg (fun y : Vec s => eval y f)
  ext j
  simp [P, Finset.sum_apply]

lemma closedCone_preimage {s : ℕ} (L : Vec r →ₗ[ℂ] Vec s)
    {S : Set (Vec s)} (hS : ClosedCone S) : ClosedCone (L ⁻¹' S) := by
  refine ⟨by simpa using hS.1, ?_, ?_⟩
  · intro x hx c
    change L (c • x) ∈ S
    rw [map_smul]
    exact hS.2.1 _ hx c
  · intro x hx
    apply hS.2.2
    intro f hf
    obtain ⟨g,hg⟩ := linear_pullback L f
    rw [← hg]
    apply hx
    intro y hy
    rw [hg]
    exact hf _ hy

lemma poly_closure (S T : Set (Vec r)) (u : Vec r → Vec r)
    (P : Fin r → MvPolynomial (Fin r) ℂ)
    (hP : ∀ x i, eval x (P i) = u x i)
    (hu : ∀ x ∈ S, u x ∈ T) {x : Vec r} (hx : x ∈ zcl S) : u x ∈ zcl T := by
  have he (y : Vec r) (f : MvPolynomial (Fin r) ℂ) :
      eval y (eval₂Hom C P f) = eval (u y) f := by
    rw [subst_eval, show (fun i => eval y (P i)) = u y from funext (hP y)]
  intro f hf
  rw [← he]
  apply hx
  intro y hy
  rw [he]
  exact hf _ (hu y hy)

theorem cone_by_directions (S : Set (Vec r)) (q : Vec r) (i : Fin r)
    (hS : ClosedCone S) (_hq : q ∈ S) (hi : q i ≠ 0) :
    joinCone q S = direction q i ⁻¹' zcl (direction q i '' S) := by
  ext z
  constructor
  · intro hz
    refine poly_closure _ _ (direction q i)
      (fun j => X j - X i * C ((q i)⁻¹) * C (q j)) ?_ ?_ hz
    · intro y j
      simp [direction, div_eq_mul_inv]
    · rintro _ ⟨x, hx, a, b, rfl⟩
      refine ⟨b • x, hS.2.1 x hx b, ?_⟩
      ext j
      simp only [direction, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp
      ring
  · intro hz
    let c := z i / q i
    have h : direction q i z + c • q = z := sub_add_cancel _ _
    change z ∈ zcl _
    rw [← h]
    refine poly_closure (direction q i '' S) _ (fun x => x + c • q)
      (fun j => X j + C (c * q j)) ?_ ?_ hz
    · intro y j
      simp
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨x, hx, c - x i / q i, 1, ?_⟩
      simp [direction, sub_smul]
      abel

def ray (v : Vec r) : Set (Vec r) := {x | ∃ a : ℂ, a • v = x}

lemma ray_self (v : Vec r) : v ∈ ray v := ⟨1, one_smul ℂ v⟩

lemma ray_closed (v : Vec r) : ClosedCone (ray v) := by
  refine ⟨⟨0, zero_smul ℂ v⟩, ?_, ?_⟩
  · rintro _ ⟨a,rfl⟩ c
    exact ⟨c*a, mul_smul c a v⟩
  · intro x hx
    by_cases hv : v = 0
    · subst v
      refine ⟨0, ?_⟩
      ext i
      simpa using (hx (X i) (by rintro _ ⟨a,rfl⟩; simp)).symm
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    refine ⟨x i / v i, ?_⟩
    ext j
    have h := hx (X i * C (v j) - X j * C (v i)) (by rintro _ ⟨a,rfl⟩; simp; ring)
    simp only [map_sub, map_mul, eval_X, eval_C, sub_eq_zero] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    simpa [mul_comm] using h

lemma ray_subset {S : Set (Vec r)} (hS : ClosedCone S) {v : Vec r} (hv : v ∈ S) :
    ray v ⊆ S := by
  rintro _ ⟨a,rfl⟩
  exact hS.2.1 v hv a

lemma ray_irred {v : Vec r} (hv : v ≠ 0) : IrredCone (ray v) := by
  refine ⟨ray_closed _, ⟨v,ray_self _,hv⟩, ?_⟩
  intro A B hA hB h
  exact (h (ray_self v)).imp (ray_subset hA) (ray_subset hB)

lemma ray_minimal {T : Set (Vec r)} (hT : IrredCone T) {v : Vec r}
    (hs : T ⊆ ray v) : ray v ⊆ T := by
  obtain ⟨x,hx,h0⟩ := hT.2.1
  obtain ⟨c,rfl⟩ := hs hx
  have hc : c ≠ 0 := fun h => h0 (by simp [h])
  apply ray_subset hT.1
  simpa [hc] using hT.1.2.1 _ hx c⁻¹

lemma separate {S : Set (Vec r)} (hS : ClosedCone S) {x : Vec r} (hx : x ∉ S) :
    ∃ f : MvPolynomial (Fin r) ℂ, (∀ y ∈ S, eval y f = 0) ∧ eval x f ≠ 0 := by
  by_contra! h
  exact hx (hS.2.2 (show x ∈ zcl S from h))

lemma closed_union {S T : Set (Vec r)} (hS : ClosedCone S) (hT : ClosedCone T) :
    ClosedCone (S ∪ T) := by
  refine ⟨Or.inl hS.1, fun x hx c =>
    hx.imp (fun h => hS.2.1 x h c) (fun h => hT.2.1 x h c), ?_⟩
  intro x hx
  by_contra h
  obtain ⟨f,hf,hf'⟩ := separate hS (show x ∉ S from fun hs => h (Or.inl hs))
  obtain ⟨g,hg,hg'⟩ := separate hT (show x ∉ T from fun ht => h (Or.inr ht))
  apply mul_ne_zero hf' hg'
  rw [← map_mul]
  apply hx
  intro y hy
  rcases hy with h|h
  · simp [hf _ h]
  · simp [hg _ h]

def fans (B : Set (Vec r)) : Set (Vec r) :=
  {x | x = 0 ∨ ∃ b ∈ B, x ∈ ray b}

lemma fans_empty : fans (∅ : Set (Vec r)) = ray 0 := by
  ext x
  simp [fans, ray, eq_comm]

lemma fans_insert (b : Vec r) (B : Set (Vec r)) :
    fans (insert b B) = ray b ∪ fans B := by
  ext x
  simp only [fans, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_union]
  grind

lemma fans_closed {B : Set (Vec r)} (hB : B.Finite) : ClosedCone (fans B) := by
  induction B, hB using Set.Finite.induction_on with
  | empty => rw [fans_empty]; exact ray_closed _
  | @insert a s ha hs ih => rw [fans_insert]; exact closed_union (ray_closed _) ih

lemma irred_fans {T : Set (Vec r)} (hT : IrredCone T) {B : Set (Vec r)} (hB : B.Finite)
    (h : T ⊆ fans B) : ∃ b : Vec r, T = ray b := by
  induction B, hB using Set.Finite.induction_on with
  | empty =>
    rw [fans_empty] at h
    exact ⟨0, Set.Subset.antisymm h (ray_minimal hT h)⟩
  | @insert a s ha hs ih =>
    rw [fans_insert] at h
    rcases hT.2.2 _ _ (ray_closed _) (fans_closed hs) h with hx|hx
    · exact ⟨a, Set.Subset.antisymm hx (ray_minimal hT hx)⟩
    · exact ih hx

abbrev V := Vec 4

def curve : Set V := {x | x 1 ^ 2 = x 0 * x 2 ∧ x 3 ^ 2 = x 1 * x 2}

def param (t : ℂ) : V := ![1,t^2,t^4,t^3]
def reverseParam (u : ℂ) : V := ![u^4,u^2,1,u]
def vertex : V := param 0
def infinity : V := reverseParam 0
def center : V := ![0,0,0,1]

lemma param_mem (t : ℂ) : param t ∈ curve := by
  simp [param, curve]
  constructor <;> ring

lemma curve_closed : ClosedCone curve := by
  refine ⟨by simp [curve], ?_, ?_⟩
  · intro x hx c
    simp only [curve, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_pow]
    exact ⟨by rw [hx.1]; ring, by rw [hx.2]; ring⟩
  · intro x hx
    constructor
    · have h := hx (X 1 ^ 2 - X 0 * X 2) (by
        intro y hy
        simp [hy.1])
      simpa [sub_eq_zero] using h
    · have h := hx (X 3 ^ 2 - X 1 * X 2) (by
        intro y hy
        simp [hy.2])
      simpa [sub_eq_zero] using h

lemma chart_cover {x : V} (hx : x ∈ curve) :
    x ∈ ray infinity ∨ ∃ t : ℂ, x = x 0 • param t := by
  obtain ⟨ha,hb⟩ := hx
  by_cases h0 : x 0 = 0
  · have h1 : x 1 = 0 := by simpa [h0] using ha
    have h3 : x 3 = 0 := by simpa [h1] using hb
    left
    refine ⟨x 2, ?_⟩
    ext i
    fin_cases i <;> simp [infinity, reverseParam, h0,h1,h3]
  right
  by_cases h1 : x 1 = 0
  · have h2 : x 2 = 0 := by simpa [h1,h0] using ha
    have h3 : x 3 = 0 := by simpa [h1] using hb
    refine ⟨0, ?_⟩
    ext i
    fin_cases i <;> simp [param, h1,h2,h3]
  let t := x 3 / x 1
  have ht : x 0 * t ^ 2 = x 1 := by
    dsimp [t]
    field_simp
    rw [hb]
    linear_combination - x 1 * ha
  have ht' : x 0 * t ^ 4 = x 2 := by
    apply mul_left_cancel₀ h0
    calc
      _ = (x 0 * t^2)^2 := by ring
      _ = _ := by rw [ht, ha]
  have ht'' : x 0 * t ^ 3 = x 3 := by
    rw [pow_succ, ← mul_assoc, ht]
    dsimp [t]
    field_simp
  refine ⟨t, ?_⟩
  ext i
  fin_cases i <;> simp [param, ht,ht',ht'']

lemma polynomial_on_chart (P : Fin 4 → Polynomial ℂ) (φ : ℂ → V)
    (hφ : ∀ t i, Polynomial.eval t (P i) = φ t i) (f : MvPolynomial (Fin 4) ℂ) :
    ∃ g : Polynomial ℂ, ∀ t, g.eval t = eval (φ t) f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c, by simp⟩
  | add p q hp hq =>
    obtain ⟨g,hg⟩ := hp
    obtain ⟨h,hh⟩ := hq
    exact ⟨g+h, by simp [hg,hh]⟩
  | mul_X p i hp =>
    obtain ⟨g,hg⟩ := hp
    exact ⟨g*P i, by simp [hg,hφ]⟩

/-- Every closed cone containing the parametrized affine part contains the point at infinity. -/
lemma infinity_mem {A : Set V} (hA : ClosedCone A) (ha : ∀ t, param t ∈ A) :
    infinity ∈ A := by
  apply hA.2.2
  intro f hf
  obtain ⟨g,hg⟩ := polynomial_on_chart
    ![Polynomial.X^4, Polynomial.X^2,1,Polynomial.X] reverseParam
    (by intro t i; fin_cases i <;> simp [reverseParam]) f
  have hz : g = 0 := by
    by_contra h
    obtain ⟨u,_,hu⟩ := Set.infinite_univ.exists_notMem_finite
      ((Polynomial.finite_setOfPred_isRoot h).union (Set.finite_singleton (0 : ℂ)))
    have hu0 : u ≠ 0 := fun he => hu (Or.inr he)
    have he : reverseParam u = u^4 • param u⁻¹ := by
      ext i
      fin_cases i <;> simp [reverseParam,param] <;> field_simp
    apply hu
    left
    change g.eval u = 0
    rw [hg,he]
    exact hf _ (hA.2.1 _ (ha _) _)
  unfold infinity
  rw [← hg,hz]
  simp

lemma finite_bad {A : Set V} (hA : ClosedCone A) (hn : ¬ curve ⊆ A) :
    {t | param t ∈ A}.Finite := by
  have he : ∃ t, param t ∉ A := by
    by_contra! hall
    apply hn
    intro x hx
    obtain hx|⟨t,ht⟩ := chart_cover hx
    · exact ray_subset hA (infinity_mem hA hall) hx
    · rw [ht]
      exact hA.2.1 _ (hall _) _
  obtain ⟨t,ht⟩ := he
  obtain ⟨f,hf,hf'⟩ := separate hA ht
  obtain ⟨g,hg⟩ := polynomial_on_chart
    ![1, Polynomial.X^2,Polynomial.X^4,Polynomial.X^3] param
    (by intro t i; fin_cases i <;> simp [param]) f
  have hz : g ≠ 0 := by
    intro h
    exact hf' (by rw [← hg,h]; simp)
  apply (Polynomial.finite_setOfPred_isRoot hz).subset
  intro x hx
  change g.eval x = 0
  rw [hg]
  exact hf _ hx

lemma vertex_mem : vertex ∈ curve := param_mem 0
lemma vertex_ne : vertex ≠ 0 := by
  intro h
  simpa [vertex,param] using congrFun h 0

lemma curve_irred : IrredCone curve := by
  refine ⟨curve_closed, ⟨vertex,vertex_mem,vertex_ne⟩, ?_⟩
  intro A B hA hB hc
  by_cases ha : curve ⊆ A
  · exact Or.inl ha
  right
  by_contra hb
  obtain ⟨u,_,hu⟩ := Set.infinite_univ.exists_notMem_finite
    ((finite_bad hA ha).union (finite_bad hB hb))
  exact hu (hc (param_mem u))

lemma proper_irred_is_point {T : Set V} (hT : IrredCone T)
    (hp : T ⊂ curve) : ∃ b : V, T = ray b := by
  apply irred_fans hT (((finite_bad hT.1 hp.2).image param).insert infinity)
  intro x hx
  right
  obtain hi|⟨t,ht⟩ := chart_cover (hp.1 hx)
  · exact ⟨infinity, Set.mem_insert _ _, hi⟩
  by_cases h : x 0 = 0
  · refine ⟨infinity,Set.mem_insert _ _,0,?_⟩
    exact (zero_smul ℂ _).trans (by simpa [h] using ht.symm)
  have ht' : param t ∈ T := by
    have hc := hT.1.2.1 _ hx (x 0)⁻¹
    have eq : (x 0)⁻¹ • x = param t := by
      conv => lhs; rhs; rw [ht]
      exact inv_smul_smul₀ h _
    rwa [eq] at hc
  exact ⟨param t, Set.mem_insert_of_mem _ ⟨t,ht',rfl⟩, x 0, ht.symm⟩

theorem curve_dim : ProjDim curve 1 := by
  constructor
  · refine ⟨![ray vertex,curve], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      change ray vertex ⊂ curve
      refine ⟨ray_subset curve_closed vertex_mem, ?_⟩
      intro h
      obtain ⟨a,ha⟩ := h (param_mem 1)
      simpa [vertex,param] using congrFun ha 1
    · intro i
      fin_cases i
      · exact ⟨ray_irred vertex_ne, ray_subset curve_closed vertex_mem⟩
      · exact ⟨curve_irred,Set.Subset.rfl⟩
  · rintro ⟨C,hC,hs⟩
    have h01 : C 0 ⊂ C 1 := hC (by decide : (0 : Fin 3) < 1)
    have h12 : C 1 ⊂ C 2 := hC (by decide : (1 : Fin 3) < 2)
    have hp : C 1 ⊂ curve := h12.trans_le (hs 2).2
    obtain ⟨v,hv⟩ := proper_irred_is_point (hs 1).1 hp
    rw [hv] at h01
    exact h01.2 (ray_minimal (hs 0).1 h01.1)

/-- Forget the last homogeneous coordinate. -/
def proj : V →ₗ[ℂ] Vec 3 where
  toFun x := ![x 0,x 1,x 2]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

lemma proj_onto : Function.Surjective proj := by
  intro y
  refine ⟨![y 0,y 1,y 2,0], ?_⟩
  ext i
  fin_cases i <;> rfl

lemma center_ne : center ≠ 0 := by
  intro h
  simpa [center] using congrFun h 3

lemma proj_ker : LinearMap.ker proj = ℂ ∙ center := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    refine ⟨x 3, ?_⟩
    ext i
    have h0 : x 0 = 0 := congrFun h 0
    have h1 : x 1 = 0 := congrFun h 1
    have h2 : x 2 = 0 := congrFun h 2
    fin_cases i <;> simp [center,h0,h1,h2]
  · rintro ⟨c,rfl⟩
    have he : proj center = 0 := by ext i; fin_cases i <;> rfl
    rw [map_smul,he,smul_zero]

lemma center_outside : center ∉ joinCone vertex curve := by
  intro h
  have he := h (X 3 ^ 2 - X 1 * X 2) (by
    rintro _ ⟨x,hx,a,b,rfl⟩
    simp only [map_sub, map_pow, map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp [vertex,param,mul_pow,hx.2]
    ring)
  simp [center] at he

theorem generic_collisions (B : Set V) (hB : ClosedCone B) (hp : ¬ curve ⊆ B) :
    ∃ x ∈ curve, ∃ y ∈ curve, x ∉ B ∧ y ∉ B ∧ proj x = proj y ∧ y ∉ ray x := by
  have hneg : Function.Injective (fun t : ℂ => -t) := neg_injective
  have ha := finite_bad hB hp
  have hb := ha.preimage hneg.injOn
  obtain ⟨t,_,ht⟩ := Set.infinite_univ.exists_notMem_finite
    ((ha.union hb).union (Set.finite_singleton (0 : ℂ)))
  have h0 : t ≠ 0 := fun h => ht (Or.inr h)
  refine ⟨param t,param_mem t,param (-t),param_mem (-t),
    fun h => ht (Or.inl (Or.inl h)), fun h => ht (Or.inl (Or.inr h)), ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [proj,param]
    ring
  · rintro ⟨a,ha'⟩
    have he : a = 1 := by simpa [param] using congrFun ha' 0
    have h3 : t^3 = -t^3 := by
      have hh : t^3 = (-t)^3 := by simpa [param,he] using congrFun ha' 3
      exact hh.trans (by ring)
    exact (pow_ne_zero 3 h0) (by linear_combination h3 / 2)

theorem not_birational : ¬ BirationalOntoImage curve proj := by
  rintro ⟨B,d,f,hB,hp,_,hf⟩
  obtain ⟨x,hx,y,hy,hxB,hyB,he,hne⟩ := generic_collisions B hB hp
  obtain ⟨a,_,ha⟩ := hf _ hx hxB
  obtain ⟨b,hb,hb'⟩ := hf _ hy hyB
  rw [he] at ha
  exact hne ⟨b⁻¹ * a, by rw [mul_smul, ← ha, hb', inv_smul_smul₀ hb]⟩

end ConeProjection
end

open OMA.S_mo_203881 MvPolynomial
noncomputable section
namespace ProjectiveClosed
variable {r s : ℕ}

abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ

def coord (L : Vec r →ₗ[ℂ] Vec s) (j : Fin s) : Pol r :=
  ∑ i : Fin r, C (L (Pi.single i 1) j) * X i

lemma evCoord (L : Vec r →ₗ[ℂ] Vec s) (j : Fin s) (x : Vec r) :
    eval x (coord L j) = L x j := by
  have he : ∑ i : Fin r, x i • (Pi.single i (1 : ℂ) : Vec r) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hl := congrArg L he
  rw [map_sum] at hl
  simp only [map_smul] at hl
  rw [← hl]
  simp [coord, Finset.sum_apply, mul_comm]

lemma coordHom (L : Vec r →ₗ[ℂ] Vec s) (j : Fin s) :
    (coord L j).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℂ i).C_mul _

lemma homEval {p : Pol r} {n : ℕ} (hp : p.IsHomogeneous n) (x : Vec r) (t : ℂ) :
    eval (t • x) p = t ^ n * eval x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq, mul_add]
  | monomial d c hd =>
    have he : d.degree = n := by rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, ← hd]
    rw [← he]
    clear hd he
    induction d using Finsupp.induction with
    | zero => simp
    | single_add a b f _ _ h =>
      rw [map_add, Finsupp.degree_single, monomial_single_add, map_mul, map_mul, h,
        map_pow, map_pow, eval_X, eval_X, Pi.smul_apply, smul_eq_mul, pow_add, mul_pow]
      ring

def origin (n : ℕ) : Ideal (Pol n) := Ideal.span (Set.range X)

lemma homMem {p : Pol r} {n : ℕ} (hp : p.IsHomogeneous n) :
    p ∈ (origin r) ^ n := by
  rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow] at hp
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hp ⊢
    refine Submodule.mul_induction_on hp ?_ (fun _ _ hx hy => Ideal.add_mem _ hx hy)
    intro a ha b hb
    refine Ideal.mul_mem_mul (ih ha) ?_
    rw [homogeneousSubmodule_one_eq_span_X] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => exact Ideal.subset_span hx
    | zero => exact Ideal.zero_mem _
    | add x y _ _ hx hy => exact Ideal.add_mem _ hx hy
    | smul c x _ hx =>
      rw [smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ hx

def along (x : Vec r) : Pol r →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) * Polynomial.X)

lemma alongEval (x : Vec r) (p : Pol r) (t : ℂ) :
    Polynomial.eval t (along x p) = eval (t • x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [along]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp]
    simp only [along, eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, eval_X, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma coeffRep (p : Pol r) (n : ℕ) :
    ∃ g : Pol r, g.IsHomogeneous n ∧ ∀ x, eval x g = (along x p).coeff n := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C c =>
    cases n with
    | zero => exact ⟨C c, isHomogeneous_C _ _, by simp [along]⟩
    | succ n => exact ⟨0, isHomogeneous_zero _ _ _, by simp [along]⟩
  | add p q hp hq =>
    obtain ⟨f,hf,hef⟩ := hp n
    obtain ⟨g,hg,heg⟩ := hq n
    exact ⟨f+g, hf.add hg, by simp [hef, heg]⟩
  | mul_X p i hp =>
    have h (x : Vec r) : along x (p * X i) =
        along x p * Polynomial.C (x i) * Polynomial.X := by
      simp [along, mul_assoc]
    cases n with
    | zero => exact ⟨0, isHomogeneous_zero _ _ _, by simp [h]⟩
    | succ n =>
      obtain ⟨f,hf,hef⟩ := hp n
      exact ⟨f * X i, hf.mul (isHomogeneous_X ℂ i),
        by simp [h, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hef]⟩

def tuple (L : Vec r →ₗ[ℂ] Vec s) (y : Vec s) (i j : Fin s) : Pol r :=
  C (y i) * coord L j - C (y j) * coord L i

def hyper (y : Vec s) (i j : Fin s) : Pol s :=
  C (y i) * X j - C (y j) * X i

lemma evTuple (L : Vec r →ₗ[ℂ] Vec s) (y : Vec s) (i j : Fin s) (x : Vec r) :
    eval x (tuple L y i j) = eval (L x) (hyper y i j) := by
  simp [tuple, hyper, evCoord]

lemma tupleHom (L : Vec r →ₗ[ℂ] Vec s) (y : Vec s) (i j : Fin s) :
    (tuple L y i j).IsHomogeneous 1 :=
  ((coordHom L j).C_mul _).sub ((coordHom L i).C_mul _)

/-- A missing direction gives a system of linear forms whose common zero
on the cone is the origin. Nullstellensatz then supplies a uniform exponent. -/
lemma missing {S : Set (Vec r)} (hS : ClosedCone S) (L : Vec r →ₗ[ℂ] Vec s)
    (hm : ∀ x ∈ S, L x = 0 → x = 0) {y : Vec s} (hy : y ∉ L '' S)
    {i : Fin s} (hi : y i ≠ 0) :
    ∃ d : ℕ, origin r ^ d ≤ vanishingIdeal ℂ S ⊔ Ideal.span (Set.range (tuple L y i)) := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Ideal.fg_of_isNoetherianRing _)
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  apply Ideal.span_le.mpr
  rintro _ ⟨k,rfl⟩
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  rw [mem_zeroLocus_iff] at hx
  simp only [aeval_eq_eval] at hx ⊢
  have hs : x ∈ S := by
    apply hS.2.2
    intro p hp
    apply hx
    refine Submodule.mem_sup.mpr ⟨p,?_,0,Ideal.zero_mem _,add_zero _⟩
    rw [mem_vanishingIdeal_iff]
    simpa only [aeval_eq_eval] using hp
  have ht (j : Fin s) : y i * L x j = y j * L x i := by
    have h := hx (tuple L y i j) (Submodule.mem_sup.mpr
      ⟨0,Ideal.zero_mem _,_,Ideal.subset_span (Set.mem_range_self j),zero_add _⟩)
    simpa [tuple, evCoord, sub_eq_zero] using h
  have hz : L x i = 0 := by
    by_contra h
    apply hy
    refine ⟨(y i / L x i) • x, hS.2.1 _ hs _, ?_⟩
    rw [map_smul]
    ext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ht, mul_div_cancel_right₀ _ h]
  have hl : L x = 0 := by
    ext j
    exact (mul_eq_zero.mp (by simpa [hz] using ht j : y i * L x j = 0)).resolve_left hi
  rw [hm x hs hl, eval_X]
  rfl

/-- Restrict to rays in the cone and extract degree d+1. This gives an
identity with coefficients of degree d, even if the ideal witnesses were
not homogeneous. -/
lemma homogeneousRelation {S : Set (Vec r)} (hS : ClosedCone S)
    (L : Vec r →ₗ[ℂ] Vec s) (y : Vec s) (i : Fin s) {d : ℕ}
    (hd : origin r ^ d ≤ vanishingIdeal ℂ S ⊔ Ideal.span (Set.range (tuple L y i)))
    {f : Pol r} (hf : f.IsHomogeneous d) :
    ∃ g : Fin s → Pol r, (∀ j, (g j).IsHomogeneous d) ∧ ∀ x ∈ S,
      L x i * eval x f = ∑ j, eval x (g j) * eval (L x) (hyper y i j) := by
  have h := hd ((Ideal.pow_le_pow_right (Nat.le_succ d))
    (homMem (hf.mul (coordHom L i))))
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨p,hp⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb
  rw [← hp] at he
  rw [mem_vanishingIdeal_iff] at ha
  simp only [aeval_eq_eval] at ha
  choose g hg hval using fun j => coeffRep (p j) d
  refine ⟨g,hg,?_⟩
  intro x hx
  have hpol : Polynomial.C (L x i * eval x f) * Polynomial.X ^ (d+1) =
      ∑ j, along x (p j) * Polynomial.C (eval x (tuple L y i j)) * Polynomial.X := by
    apply Polynomial.funext
    intro t
    have ht := congrArg (eval (t • x)) he
    simp only [map_add, ha _ (hS.2.1 _ hx t), zero_add, map_sum, map_mul,
      homEval hf, homEval (coordHom L i), homEval (tupleHom L y i _), pow_one, evCoord] at ht
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, alongEval]
    rw [show L x i * eval x f * t ^ (d+1) = (t ^ d * eval x f) * (t * L x i) by ring,
      ← ht]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff (d+1)) hpol
  simpa only [Polynomial.coeff_C_mul_X_pow, if_pos, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ← hval, evTuple] using hc

def restrict (S : Set (Vec r)) (f : Pol r) : S → ℂ :=
  fun x => eval (x : Vec r) f

/-- The target polynomial module generated by degree d functions on S is
finitely generated, since that homogeneous piece has finite dimension. -/
lemma finitePiece {S : Set (Vec r)} (L : Vec r →ₗ[ℂ] Vec s) (d : ℕ)
    [Module (Pol s) (S → ℂ)]
    (act : ∀ (p : Pol s) (v : S → ℂ) (x : S), (p • v) x = eval (L x) p * v x) :
    (Submodule.span (Pol s)
      (restrict S '' (homogeneousSubmodule (Fin r) ℂ d : Set (Pol r)))).FG := by
  obtain ⟨b,hb⟩ := homogeneousSubmodule_fg (Fin r) ℂ d
  rw [← hb]
  have h : Submodule.span (Pol s) (restrict S ''
        (Submodule.span ℂ (↑b : Set (Pol r)) : Set (Pol r))) =
      Submodule.span (Pol s) (restrict S '' (↑b : Set (Pol r))) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨f,hf,rfl⟩
      change f ∈ Submodule.span ℂ (↑b : Set (Pol r)) at hf
      induction hf using Submodule.span_induction with
      | mem f hf => exact Submodule.subset_span ⟨f,hf,rfl⟩
      | zero =>
        rw [show restrict S 0 = 0 by ext x; simp [restrict]]
        exact Submodule.zero_mem _
      | add f g _ _ hf hg =>
        rw [show restrict S (f+g) = restrict S f + restrict S g by ext x; simp [restrict]]
        exact Submodule.add_mem _ hf hg
      | smul c f _ hf =>
        rw [show restrict S (c • f) = (C c : Pol s) • restrict S f by
          ext x
          rw [act]
          simp [restrict, smul_eq_C_mul]]
        exact Submodule.smul_mem _ _ hf
    · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)
  rw [h]
  exact Submodule.fg_span (b.finite_toSet.image _)

/-- The determinant trick produces a polynomial equal to one at y that
annihilates every degree d form on the original cone. -/
lemma separator {S : Set (Vec r)} (hS : ClosedCone S)
    (L : Vec r →ₗ[ℂ] Vec s) (y : Vec s) (i : Fin s) (hi : y i ≠ 0) {d : ℕ}
    (hd : origin r ^ d ≤ vanishingIdeal ℂ S ⊔ Ideal.span (Set.range (tuple L y i)))
    [Module (Pol s) (S → ℂ)]
    (act : ∀ (p : Pol s) (v : S → ℂ) (x : S), (p • v) x = eval (L x) p * v x) :
    ∃ p : Pol s, eval y p = 1 ∧ ∀ x ∈ S, eval (L x) p * (L x i) ^ d = 0 := by
  let N := Submodule.span (Pol s)
    (restrict S '' (homogeneousSubmodule (Fin r) ℂ d : Set (Pol r)))
  let I := RingHom.ker (eval y)
  have hfN : N.FG := finitePiece L d act
  have mem {f : Pol r} (hf : f.IsHomogeneous d) : restrict S f ∈ N :=
    Submodule.subset_span ⟨f,hf,rfl⟩
  have hle : N ≤ I • N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    change f.IsHomogeneous d at hf
    obtain ⟨g,hg,he⟩ := homogeneousRelation hS L y i hd hf
    have hb : (X i : Pol s) • restrict S f =
        ∑ j, hyper y i j • restrict S (g j) := by
      ext x
      simp only [act, eval_X, Finset.sum_apply, restrict]
      rw [he _ x.property]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    have hx : (X i : Pol s) • restrict S f ∈ I • N := by
      rw [hb]
      apply Submodule.sum_mem
      intro j _
      have hIj : hyper y i j ∈ I := by
        rw [RingHom.mem_ker]
        simp [hyper, mul_comm]
      exact Submodule.smul_mem_smul hIj (mem (hg j))
    have hI : (1 - C (y i)⁻¹ * X i : Pol s) ∈ I := by
      rw [RingHom.mem_ker]
      simp [hi]
    have htotal := (I • N).add_mem (Submodule.smul_mem_smul hI (mem hf))
      ((I • N).smul_mem (C (y i)⁻¹) hx)
    rwa [sub_smul, one_smul, mul_smul, sub_add_cancel] at htotal
  obtain ⟨p,hp,hpz⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I N hfN hle
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro x hx
  have hh : (coord L i ^ d).IsHomogeneous d := by simpa using (coordHom L i).pow d
  have h := congrFun (hpz _ (mem hh)) (⟨x,hx⟩ : S)
  rw [act] at h
  simpa [restrict, evCoord] using h

/-- A linear map avoiding the projective cone in its kernel has closed image on the cone. -/
theorem image_closed {r s : ℕ} {S : Set (Vec r)} (hS : ClosedCone S)
    (L : Vec r →ₗ[ℂ] Vec s) (hm : ∀ x ∈ S, L x = 0 → x = 0) :
    ClosedCone (L '' S) := by
  refine ⟨⟨0,hS.1,map_zero _⟩, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩ c
    exact ⟨c • x, hS.2.1 x hx c, map_smul _ _ _⟩
  intro y hy
  by_contra hn
  have hne : y ≠ 0 := fun h => hn ⟨0,hS.1,(map_zero _).trans h.symm⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin s, y i ≠ 0 := Function.ne_iff.mp hne
  obtain ⟨d,hd⟩ := missing hS L hm hn hi
  let inst : Module (Pol s) (S → ℂ) := Module.compHom (S → ℂ)
    (RingHom.pi (f := fun _ : S => ℂ) (fun x : S => eval (L x)))
  obtain ⟨p,hp,hpz⟩ := separator hS L y i hi hd (fun _ _ _ => rfl)
  have hv : eval y (p * X i ^ d) = 0 := by
    apply hy
    rintro _ ⟨x,hx,rfl⟩
    simpa using hpz x hx
  simp [hp, hi] at hv

end ProjectiveClosed

end

open OMA.S_mo_203881
open MvPolynomial
noncomputable section
namespace GenericSection

variable {r s n k d : ℕ}

lemma substitution {ι κ : Type} (P : ι → MvPolynomial κ ℂ) (x : κ → ℂ)
    (f : MvPolynomial ι ℂ) :
    eval x (eval₂Hom C P f) = eval (fun i => eval x (P i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, eval₂Hom_X', hp, eval_X]

lemma real_open {ι : Type} {D : MvPolynomial ι ℂ} (h : D ≠ 0) :
    ∃ A : ι → ℂ, eval A D ≠ 0 ∧ ∀ i, ∃ a : ℝ, A i = (a : ℂ) := by
  by_contra! hn
  apply h
  apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro x hx
  rw [map_zero]
  by_contra hne
  obtain ⟨i,hi⟩ := hn x hne
  obtain ⟨v,hv⟩ := hx i (Set.mem_univ i)
  exact hi v hv.symm

def coeff (A : Block k (n+1) → ℂ) : Matrix (Fin (k+2)) (Fin (n+1)) ℂ :=
  Matrix.of (fun j i => Fin.cases (if i = 0 then 1 else 0) (fun l => A (l,i)) j)

def pull (M : Matrix (Fin s) (Fin r) ℂ) (B : Block k s → ℂ) : Block k r → ℂ :=
  fun z => ∑ j, B (z.1,j) * M j z.2

lemma pull_eq (M : Matrix (Fin s) (Fin r) ℂ) (B : Block k s → ℂ)
    (i : Fin (k+1)) (x : Vec r) :
    formAt (pull M B) i x = formAt B i (M.mulVecLin x) := by
  simp only [formAt, pull, Matrix.mulVecLin_apply, Matrix.mulVec_apply, Matrix.row,
    dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma pull_poly (M : Matrix (Fin s) (Fin r) ℂ) (D : MvPolynomial (Block k r) ℂ) :
    ∃ P : MvPolynomial (Block k s) ℂ, ∀ B, eval B P = eval (pull M B) D := by
  let f : Block k r → MvPolynomial (Block k s) ℂ :=
    fun z => ∑ j, X (z.1,j) * C (M j z.2)
  refine ⟨eval₂Hom C f D, ?_⟩
  intro B
  rw [substitution]
  have he : (fun i => eval B (f i)) = pull M B := by
    ext z
    simp [pull, f]
  rw [he]

lemma read_back (A : Block k (n+1) → ℂ) :
    ∃ B : Block k (k+2) → ℂ, pull (coeff A) B = A := by
  refine ⟨fun z => if z.2 = z.1.succ then 1 else 0, ?_⟩
  funext z
  simp [pull, coeff]

lemma first (A : Block k (n+1) → ℂ) (x : Vec (n+1)) :
    (coeff A).mulVecLin x 0 = x 0 := by
  simp [Matrix.mulVec, dotProduct, coeff]

lemma next_coord (A : Block k (n+1) → ℂ) (x : Vec (n+1)) (i : Fin (k+1)) :
    (coeff A).mulVecLin x i.succ = formAt A i x := by
  simp [Matrix.mulVec, dotProduct, coeff, formAt]

lemma real_map (A : Block k (n+1) → ℂ) (h : ∀ i, ∃ a : ℝ, A i = (a : ℂ))
    (x : Vec (n+1)) (hx : RealVec x) : RealVec ((coeff A).mulVecLin x) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [first]
    exact hx 0
  · rw [next_coord, formAt]
    choose v hv using h
    choose u hu using hx
    exact ⟨∑ j, v (i,j) * u j, by simp [hv, hu, Complex.ofReal_sum]⟩

lemma center_free {S : Set (Vec (n+1))} {A : Block k (n+1) → ℂ}
    (ha : SectionOfSize S A d) (x : Vec (n+1)) (hx : x ∈ S)
    (he : (coeff A).mulVecLin x = 0) : x = 0 := by
  apply ha.1 x hx
  · intro j
    rw [← next_coord, he]
    rfl
  · rw [← first A x, he]
    rfl

lemma slice_image {S : Set (Vec (n+1))} (A : Block k (n+1) → ℂ)
    (B : Block k (k+2) → ℂ) (h : SectionOfSize S (pull (coeff A) B) d) :
    SectionOfSize ((coeff A).mulVecLin '' S) B d := by
  obtain ⟨hi,p,hp,h⟩ := h
  constructor
  · rintro _ ⟨x,hx,rfl⟩ hzero hf
    rw [first] at hf
    have hz := hi x hx (fun j => (pull_eq _ _ _ _).trans (hzero j)) hf
    rw [hz, map_zero]
  · refine ⟨(fun i => (coeff A).mulVecLin (p i)), ?_, ?_⟩
    · intro i j he
      apply hp
      simpa only [pull_eq] using he
    · intro y
      constructor
      · rintro ⟨⟨x,hx,rfl⟩,hf,hz⟩
        rw [first] at hf
        obtain ⟨i,he⟩ := (h x).mp ⟨hx,hf,fun j => (pull_eq _ _ _ _).trans (hz j)⟩
        exact ⟨i,congrArg _ he⟩
      · rintro ⟨i,rfl⟩
        obtain ⟨hx,hf,hz⟩ := (h (p i)).mpr ⟨i,rfl⟩
        exact ⟨⟨p i,hx,rfl⟩, (first _ _).trans hf, fun j => (pull_eq _ _ _ _).symm.trans (hz j)⟩

lemma irreducible_image {S : Set (Vec r)} (hS : IrredCone S)
    (L : Vec r →ₗ[ℂ] Vec s) (hm : ∀ x ∈ S, L x = 0 → x = 0)
    (hc : ClosedCone (L '' S)) : IrredCone (L '' S) := by
  obtain ⟨_,⟨x,hx,hx0⟩,hi⟩ := hS
  refine ⟨hc,⟨L x,⟨x,hx,rfl⟩,fun h => hx0 (hm x hx h)⟩,?_⟩
  intro U V hu hv huv
  have h : S ⊆ L ⁻¹' U ∪ L ⁻¹' V := fun x hx => huv ⟨x,hx,rfl⟩
  exact (hi _ _ (ConeProjection.closedCone_preimage L hu)
    (ConeProjection.closedCone_preimage L hv) h).imp Set.image_subset_iff.mpr Set.image_subset_iff.mpr

def coordInclude (h : k+2 ≤ n+1) : Matrix (Fin (n+1)) (Fin (k+2)) ℂ :=
  Matrix.of (fun i j => if i = Fin.castLE h j then 1 else 0)

def minorPoly (h : k+2 ≤ n+1) : MvPolynomial (Block k (n+1)) ℂ :=
  Matrix.det (Matrix.of (fun (i j : Fin (k+2)) =>
    Fin.cases (if Fin.castLE h j = 0 then 1 else 0)
      (fun l => X (l, Fin.castLE h j)) i))

lemma eval_minor (h : k+2 ≤ n+1) (A : Block k (n+1) → ℂ) :
    eval A (minorPoly h) = (coeff A * coordInclude h).det := by
  rw [minorPoly, RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [RingHom.mapMatrix, Matrix.map, Matrix.mul_apply, coeff, coordInclude, mul_ite,
      apply_ite (eval A)]
  · simp [RingHom.mapMatrix, Matrix.map, Matrix.mul_apply, coeff, coordInclude, mul_ite]

lemma minor_ne (h : k+2 ≤ n+1) : minorPoly h ≠ 0 := by
  let A : Block k (n+1) → ℂ := fun z => if z.2 = Fin.castLE h z.1.succ then 1 else 0
  have hi : coeff A * coordInclude h = 1 := by
    apply Matrix.ext
    intro i j
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [Matrix.mul_apply, coeff, coordInclude, mul_ite, Matrix.one_apply, eq_comm]
      have hiff : Fin.castLE h j = 0 ↔ j = 0 := by
        change Fin.castLE h j = Fin.castLE h 0 ↔ _
        exact (Fin.castLE_injective h).eq_iff
      simp only [hiff]
    · simp [Matrix.mul_apply, coeff, coordInclude, mul_ite, Matrix.one_apply,
        A, eq_comm]
      have hiff : (Fin.castLE (show k+1 ≤ n by omega) l).succ = Fin.castLE h j ↔ j = l.succ :=
        by change Fin.castLE h l.succ = Fin.castLE h j ↔ _; rw [(Fin.castLE_injective h).eq_iff, eq_comm]
      simp only [hiff]
  intro he
  have he' := eval_minor h A
  rw [he, map_zero, hi, Matrix.det_one] at he'
  exact zero_ne_one he'

lemma onto {A : Block k (n+1) → ℂ} {h : k+2 ≤ n+1} (hA : eval A (minorPoly h) ≠ 0) :
    Function.Surjective (coeff A).mulVecLin := by
  rw [eval_minor] at hA
  let M := coeff A * coordInclude h
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hA
  intro y
  refine ⟨(coordInclude h).mulVec (M⁻¹.mulVec y), ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show coeff A * coordInclude h * M⁻¹ = 1 from M.mul_nonsing_inv hu, Matrix.one_mulVec]

theorem projection (hk : k < n - 1)
    {S : Set (Vec (n+1))} (hS : IrredCone S)
    (hd : LinearSectionDegree S k d) : RealProjection S k d := by
  obtain ⟨hd,D,hn,hD⟩ := hd
  have hl : k+2 ≤ n+1 := by omega
  obtain ⟨A,hboth,hr⟩ := real_open (mul_ne_zero hn (minor_ne hl))
  rw [map_mul] at hboth
  have hA := left_ne_zero_of_mul hboth
  have hs := onto (right_ne_zero_of_mul hboth)
  have hm := center_free (hD A hA)
  refine ⟨(coeff A).mulVecLin, hs, hm, first A, real_map A hr, ?_, ?_⟩
  · exact irreducible_image hS _ hm (ProjectiveClosed.image_closed hS.1 _ hm)
  · obtain ⟨P,hp⟩ := pull_poly (coeff A) D
    obtain ⟨B,hb⟩ := read_back A
    refine ⟨hd,P,?_,?_⟩
    · intro e
      apply hA
      rw [← hb]
      exact (hp B).symm.trans (by rw [e, map_zero])
    · intro U hu
      exact slice_image A U (hD _ (by rw [← hp]; exact hu))

end GenericSection
end

noncomputable section
namespace ConeLines
variable {r : ℕ}

abbrev GraphPol (n : ℕ) := Polynomial (MvPolynomial (Fin n) ℂ)

lemma common_root (I : Ideal (Polynomial ℂ)) (hI : I ≠ ⊤) :
    ∃ a : ℂ, ∀ F ∈ I, Polynomial.eval a F = 0 := by
  let g := Submodule.IsPrincipal.generator I
  have hg : Ideal.span {g} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hne : g.degree ≠ 0 := by
    intro h
    have hd : g.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h
    have he := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc : g.coeff 0 ≠ 0 := by
      intro hz
      have hg0 : g = 0 := by simpa [hz] using he
      simp [hg0] at h
    apply hI
    rw [← hg, Ideal.span_singleton_eq_top]
    exact Polynomial.isUnit_iff.mpr ⟨_,isUnit_iff_ne_zero.mpr hc,he.symm⟩
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root g hne
  refine ⟨a,?_⟩
  intro F hF
  rw [← hg, Ideal.mem_span_singleton] at hF
  obtain ⟨p,rfl⟩ := hF
  rw [Polynomial.eval_mul, show Polynomial.eval a g = 0 from ha, zero_mul]

def graph (q : Vec r) (S : Set (Vec r)) (i : Fin r) : Ideal (GraphPol r) where
  carrier := {F | ∀ (z : Vec r) (a : ℂ), z i = 0 → a • q + z ∈ S →
    Polynomial.eval a (F.map (eval z)) = 0}
  zero_mem' := by intro z a _ _; simp
  add_mem' := by
    intro F G hF hG z a hz hs
    rw [Polynomial.map_add, Polynomial.eval_add, hF z a hz hs, hG z a hz hs, zero_add]
  smul_mem' := by
    intro F G hG z a hz hs
    rw [smul_eq_mul, Polynomial.map_mul, Polynomial.eval_mul, hG z a hz hs, mul_zero]

def onLine (q : Vec r) : MvPolynomial (Fin r) ℂ →+* GraphPol r :=
  eval₂Hom (Polynomial.C.comp C) (fun j =>
    Polynomial.X * Polynomial.C (C (q j)) + Polynomial.C (X j))

lemma onLine_eval (q z : Vec r) (a : ℂ) (f : MvPolynomial (Fin r) ℂ) :
    Polynomial.eval a ((onLine q f).map (eval z)) = eval (a • q + z) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [onLine]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    simp [onLine, mul_comm (q i) a]

lemma direction_eq (q : Vec r) (S : Set (Vec r)) (i : Fin r) (hi : q i ≠ 0)
    (z : Vec r) :
    z ∈ direction q i '' S ↔ z i = 0 ∧ ∃ a : ℂ, a • q + z ∈ S := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨by simp [direction, hi],x i / q i,?_⟩
    simpa only [direction, add_sub_cancel] using hx
  · rintro ⟨hz,a,ha⟩
    exact ⟨_,ha,by simp [direction,hz,hi]⟩

lemma finite_chart (q : Vec r) {S : Set (Vec r)} (hS : ClosedCone S)
    (i : Fin r) (hi : q i ≠ 0) (v : Vec r) (hv : v ∉ direction q i '' S) :
    ∃ G ∈ graph q S i, G.map (eval v) = 1 := by
  let φ := Polynomial.mapRingHom (eval v)
  have hs : Function.Surjective φ := Polynomial.map_surjective (eval v)
    (fun c => ⟨C c,eval_C c⟩)
  apply (Ideal.mem_map_iff_of_surjective φ hs).mp
  suffices h : Ideal.map φ (graph q S i) = ⊤ by rw [h]; exact Submodule.mem_top
  by_contra hn
  obtain ⟨a,ha⟩ := common_root _ hn
  have hv' (G : GraphPol r) (hG : G ∈ graph q S i) :
      Polynomial.eval a (G.map (eval v)) = 0 := ha _ (Ideal.mem_map_of_mem _ hG)
  apply hv
  rw [direction_eq q S i hi]
  constructor
  · have ht := hv' (Polynomial.C (X i)) (by intro z b hz _; simp [hz])
    simpa using ht
  refine ⟨a,hS.2.2 ?_⟩
  intro f hf
  rw [← onLine_eval]
  apply hv'
  intro z b hz hb
  rw [onLine_eval]
  exact hf _ hb

/-- Elimination on the projective line. A missing finite fiber and a
missing point at infinity would give two graph equations whose resultant
vanishes on all actual directions but is nonzero at v. -/
theorem lines (q : Vec r) {S : Set (Vec r)} (hS : ClosedCone S)
    (i : Fin r) (hi : q i ≠ 0) (v : Vec r) :
    v ∈ zcl (direction q i '' S) ↔
      v ∈ direction q i '' S ∨ TangentDirection q S i v := by
  constructor
  · intro hv
    by_cases h : v ∈ direction q i '' S
    · exact Or.inl h
    right
    obtain ⟨G,hG,he⟩ := finite_chart q hS i hi v h
    intro F hF
    obtain ⟨p,u,_,_,hpu⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant F G
      le_rfl (Nat.le_succ G.natDegree) (Or.inr (Nat.succ_ne_zero _))
    have ht : F.resultant G F.natDegree (G.natDegree+1) ∈
        vanishingIdeal ℂ (direction q i '' S) := by
      apply mem_vanishingIdeal_iff.mpr
      intro z hz
      obtain ⟨hz,a,ha⟩ := (direction_eq q S i hi z).mp hz
      have H := congrArg (fun P : GraphPol r => Polynomial.eval a (P.map (eval z))) hpu
      have H' : Polynomial.eval a (G.map (eval z)) = 0 := hG z a hz ha
      rw [aeval_eq_eval]
      simpa [hF z a hz ha, H'] using H.symm
    rw [mem_vanishingIdeal_iff] at ht
    simp only [aeval_eq_eval] at ht
    have hv' := hv _ ht
    rw [← Polynomial.resultant_map_map, he, Polynomial.resultant_one_right,
      Polynomial.coeff_map, Polynomial.coeff_natDegree] at hv'
    exact eq_zero_of_pow_eq_zero hv'
  · rintro (h|h)
    · intro f hf
      exact hf _ h
    intro f hf
    have ht := h (Polynomial.C f) (by
      intro z a hz ha
      simpa using hf z ((direction_eq q S i hi z).mpr ⟨hz,a,ha⟩))
    simpa using ht

end ConeLines
end

open ConeProjection

theorem OMA.solution : type_of% @OMA.S_mo_203881.main := by
  refine ⟨?_, (fun n S q i hS hq hi =>
    ⟨cone_by_directions S q i hS hq hi, ConeLines.lines q hS i hi⟩), ?_⟩
  · exact ⟨3, 1, curve, vertex, center, proj, by decide, curve_irred, curve_dim, vertex_mem,
      vertex_ne, center_ne, center_outside, proj_onto, proj_ker, not_birational⟩
  · intro n k d S _ hk hS hd _ _
    exact GenericSection.projection hk hS hd

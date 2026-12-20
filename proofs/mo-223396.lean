import OMAStatements.S_mo_223396

-- Credit: @mk1over137-source
-- A local linear flow on the strands of a knot diagram.

noncomputable section
namespace OMA.S_mo_223396

/- For a fixed overpass x with x₁ x₂ = 1 the linear map
J(u,v) = (x₂ v, x₁ u) is an involution. Leave its positive
eigenspace fixed and rotate the negative one through a half turn.
The cubic clock gives zero speed at both ends. -/
def phase (t : ℝ) : ℂ :=
  (3 * (t : ℂ)^2 - 2 * (t : ℂ)^3) * Real.pi * Complex.I

def rate (t : ℝ) : ℂ :=
  (6 * (t : ℂ) - 6 * (t : ℂ)^2) * Real.pi * Complex.I

def field : Law := fun t x y =>
  (rate t * (y.1 - x.2 * y.2) / 2, rate t * (y.2 - x.1 * y.1) / 2)

def part (a u v e : ℂ) : ℂ := (u + a*v + e*(u - a*v)) / 2

def arc (x y : State) (t : ℝ) : State :=
  (part x.2 y.1 y.2 (Complex.exp (phase t)), part x.1 y.2 y.1 (Complex.exp (phase t)))

theorem phase_deriv (t : ℝ) : HasDerivAt phase (rate t) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have d := ((((h.pow 2).const_mul (3 : ℂ)).sub
    ((h.pow 3).const_mul (2 : ℂ))).mul_const (Real.pi : ℂ)).mul_const Complex.I
  unfold phase rate
  refine d.congr_deriv ?_
  ring

theorem arc_start (x y : State) : arc x y 0 = y := by
  apply Prod.ext <;> simp [arc, part, phase]

theorem arc_finish (x y : State) : arc x y 1 = (x.2 * y.2, x.1 * y.1) := by
  have h : phase 1 = Real.pi * Complex.I := by norm_num [phase]
  apply Prod.ext <;> simp only [arc, part, h, Complex.exp_pi_mul_I] <;> ring

theorem part_deriv (a b u v : ℂ) (h : a*b = 1) (t : ℝ) :
    HasDerivAt (fun s => part a u v (Complex.exp (phase s)))
      (rate t * (part a u v (Complex.exp (phase t)) -
        a * part b v u (Complex.exp (phase t))) / 2) t := by
  have d := ((((phase_deriv t).cexp.mul_const (u-a*v)).const_add (u+a*v))).div_const 2
  unfold part
  refine d.congr_deriv ?_
  linear_combination (rate t * u * (1 - Complex.exp (phase t)) / 4) * h

theorem arc_follows (x y : State) (hx : x.1*x.2 = 1) : follows field x y (arc x y) := by
  refine ⟨arc_start x y, fun t _ => ?_⟩
  exact (part_deriv x.2 x.1 y.1 y.2 (by rwa [mul_comm]) t).prodMk
    (part_deriv x.1 x.2 y.2 y.1 hx t)

/-- Removing the evolving phase recovers a constant for *any* solution. -/
theorem undo_deriv (a b : ℂ) (h : a*b = 1) (u v : ℝ → ℂ) (t : ℝ)
    (hu : HasDerivAt u (rate t * (u t - a * v t) / 2) t)
    (hv : HasDerivAt v (rate t * (v t - b * u t) / 2) t) :
    HasDerivAt (fun s => part a (u s) (v s) (Complex.exp (-phase s))) 0 t := by
  have d := ((hu.add (hv.const_mul a)).add
    ((phase_deriv t).neg.cexp.mul (hu.sub (hv.const_mul a)))).div_const 2
  unfold part
  refine d.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.neg_apply]
  linear_combination (rate t * u t * (Complex.exp (-phase t) - 1) / 4) * h

theorem recover (a b u v e g : ℂ) (h : a*b = 1) (k : e*g = 1) :
    part a (part a u v e) (part b v u e) g = u := by
  unfold part
  linear_combination (u * (1-e) * (1-g) / 4) * h + ((u-a*v)/2) * k

theorem arc_unique (x y : State) (hx : x.1*x.2 = 1) (w : ℝ → State)
    (hw : follows field x y w) : Set.EqOn w (arc x y) (Set.Icc (0 : ℝ) 1) := by
  let z : ℝ → State := fun t =>
    (part x.2 (w t).1 (w t).2 (Complex.exp (-phase t)),
     part x.1 (w t).2 (w t).1 (Complex.exp (-phase t)))
  have dh : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt z 0 t := by
    intro t ht
    have p : HasDerivAt (fun s => (w s).1) (field t x (w t)).1 t := by
      simpa using (hw.2 t ht).hasFDerivAt.fst.hasDerivAt
    have q : HasDerivAt (fun s => (w s).2) (field t x (w t)).2 t := by
      simpa using (hw.2 t ht).hasFDerivAt.snd.hasDerivAt
    exact (undo_deriv x.2 x.1 (by rwa [mul_comm]) (fun s => (w s).1) (fun s => (w s).2) t p q).prodMk
      (undo_deriv x.1 x.2 hx (fun s => (w s).2) (fun s => (w s).1) t q p)
  intro t ht
  have hz : z t = z 0 := constant_of_has_deriv_right_zero
    (fun s hs => (dh s hs).continuousAt.continuousWithinAt)
    (fun s hs => (dh s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt) t ht
  have h0 : z 0 = y := by
    simpa only [z, hw.1, show phase 0 = 0 by simp [phase], neg_zero]
      using (show (part x.2 y.1 y.2 (Complex.exp (phase 0)),
        part x.1 y.2 y.1 (Complex.exp (phase 0))) = y from arc_start x y)
  rw [← hz.trans h0]
  have k : Complex.exp (-phase t) * Complex.exp (phase t) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  exact Prod.ext (recover x.2 x.1 _ _ _ _ (by rwa [mul_comm]) k).symm
    (recover x.1 x.2 _ _ _ _ hx k).symm

/-- The two coordinates are opposite powers of the same primitive cube root. -/
def spin (a : ZMod 3) : State := (ZMod.stdAddChar a, ZMod.stdAddChar (-a))

theorem spin_injective : Function.Injective spin := by
  intro a b h
  exact ZMod.injective_stdAddChar (congrArg Prod.fst h)

theorem spin_unit (a : ZMod 3) : (spin a).1 * (spin a).2 = 1 := by
  simp only [spin, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

theorem spin_flip (a b : ZMod 3) :
    ((spin a).2 * (spin b).2, (spin a).1 * (spin b).1) = spin (2*a-b) := by
  have h : 2 * a - b = -a + -b := by
    rw [show (2 : ZMod 3) = -1 by decide, neg_one_mul, sub_eq_add_neg]
  simp only [spin, ← AddChar.map_add_eq_mul, h, neg_add, neg_neg]

open D

abbrev F := ZMod 3
def fox (a b : F) : F := 2*a-b

/- The local move argument adapts our Fox tricolouring proof in
https://github.com/lefttosolve2/open-math-agents/pull/325394
to the natural-number weights of the general transport rule. -/

theorem fox_zero {m n} (d : D m n) : evalD fox d (fun _ => 0) = fun _ => 0 := by
  induction d with
  | seq a b ha hb => rw [evalD, ha, hb]
  | sh a ha => funext x; exact congrFun ha x.2
  | _ => funext x; simp [evalD]

theorem fox_sum {m n} (d : D m n) (f : F → V F m) (x : C F n) :
    evalD fox d (fun y => ∑ i, f i y) x = ∑ i, evalD fox d (f i) x := by
  induction d with
  | seq a b ha hb =>
    simp only [evalD]
    rw [show evalD fox a (fun y => ∑ i, f i y) = fun z => ∑ i, evalD fox a (f i) z from funext (ha f)]
    exact hb _ _
  | sh a ha => exact ha (fun i y => f i (x.1,y)) x.2
  | cup n =>
    rcases x with ⟨a,b,x⟩
    by_cases h : a = b <;> simp [evalD, h]
  | cap n => exact Finset.sum_comm
  | _ => rfl

theorem fox_reflect (a x y : F) : 2 * a - x = y ↔ 2 * a - y = x := by
  constructor <;> intro h <;> linear_combination h

theorem fox_fixed (a b : F) : a = 2 * a - b ↔ a = b := by
  constructor <;> intro h <;> linear_combination -h

/-- Invariance, including interchange of disjoint events at any height. -/
theorem fox_moves {m n} {d e : D m n} (h : Move d e) (f : V F m) :
    evalD fox d f = evalD fox e f := by
  induction h with
  | before a _ ih => exact ih _
  | after a _ ih => exact congrArg (evalD fox a) (ih f)
  | beside _ ih => funext x; exact congrFun (ih (fun y => f (x.1,y))) x.2
  | leftId | rightId | assoc | shId | shSeq | disPos | disNeg => rfl
  | disCup d =>
    funext ⟨a,b,x⟩
    by_cases h : a = b <;> simp [evalD, h, fox_zero]
  | disCap d =>
    funext x
    exact (fox_sum d (fun a y => f (a,a,y)) x).symm
  | snake n =>
    funext ⟨a,x⟩
    simp [evalD]
  | snake' n =>
    funext ⟨a,x⟩
    simp [evalD]
  | bend n =>
    funext ⟨a,b,c,x⟩
    simp only [evalD, fox]
    simp only [show (2*b-a = c) ↔ (a = 2*b-c) from (fox_reflect b a c).trans eq_comm]
    split <;> simp_all
  | bend' n =>
    funext ⟨a,b,c,x⟩
    simp only [evalD, fox]
    split <;> simp_all
  | bendCap n =>
    funext ⟨a,x⟩
    simp only [evalD, fox]
    let e : F ≃ F := ⟨fun b => 2*a-b, fun b => 2*a-b, fun b => by ring, fun b => by ring⟩
    exact Fintype.sum_equiv e _ _ (fun b => by simp [e])
  | bendCap' n => rfl
  | cancel n => funext ⟨a,b,x⟩; simp [evalD, fox]
  | cancel' n => funext ⟨a,b,x⟩; simp [evalD, fox]
  | braid n =>
    funext ⟨a,b,c,x⟩
    simp only [evalD, fox]
    ring_nf
  | curl n =>
    funext ⟨a,x⟩
    simp [evalD, fox, fox_fixed]
  | curl' n =>
    funext ⟨a,x⟩
    simp [evalD, fox]
    ring_nf

theorem moves_ok : ∀ a b : D 0 0, Move a b → countD fox a = countD fox b :=
  fun _ _ h => congrFun (fox_moves h (fun _ => 1)) ()

/-- Three twists restore every pair of boundary colours modulo three.
The braid closure therefore admits all nine choices of the two colours. -/
theorem examples_ok : countD fox circle = 3 ∧ countD fox trefoil = 9 := by
  have h₁ : ∀ a b : F, fox (fox b a) b = a := by decide
  have h₂ : ∀ a b : F, fox a (fox b a) = b := by decide
  simp [countD, circle, trefoil, evalD, h₁, h₂, ZMod.card]


theorem field_transport : transport field spin fox := by
  refine ⟨spin_injective, ?_, ?_, ?_⟩
  · unfold field rate
    fun_prop
  · intro x y
    simp [field, rate]
  · intro a b
    refine ⟨by simp [fox], arc (spin a) (spin b),
      arc_follows _ _ (spin_unit a), ?_, arc_unique _ _ (spin_unit a)⟩
    exact (arc_finish _ _).trans (spin_flip a b)

end OMA.S_mo_223396

open OMA.S_mo_223396 in
theorem OMA.solution : type_of% @OMA.S_mo_223396.main := by
  refine ⟨ZMod 3, inferInstance, inferInstance, field, spin, fox, field_transport, moves_ok, ?_⟩
  rw [examples_ok.1, examples_ok.2]
  decide

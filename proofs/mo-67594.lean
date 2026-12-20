import OMAStatements.S_mo_67594

-- Credit: @mk1over137-source
-- Fox tricolourings give two independent rows of each parity.

noncomputable section
namespace OMA.S_mo_67594
open D

/- The input understrand and output understrand of a crossing sum
to twice the colour of the overstrand. An extremum connects equal
colours. Evaluating a diagram counts extensions of boundary data. -/

abbrev F := ZMod 3
def C : ℕ → Type
  | 0 => Unit
  | n+1 => F × C n

instance cfin : (n : ℕ) → Fintype (C n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd F (C n) _ (cfin n)

abbrev V (n : ℕ) := C n → ℂ
def act : {m n : ℕ} → D m n → V m → V n
  | _, _, .id _, f => f
  | _, _, .cup n, f => fun (x : F × F × C n) => if x.1 = x.2.1 then f x.2.2 else 0
  | _, _, .cap _, f => fun x => ∑ a : F, f (a,a,x)
  | _, _, .pos n, f => fun (x : F × F × C n) => f (2*x.1-x.2.1,x.1,x.2.2)
  | _, _, .neg n, f => fun (x : F × F × C n) => f (x.2.1,2*x.2.1-x.1,x.2.2)
  | _, _, @D.sh m n d, f => fun (x : F × C n) => act d (fun y => f (x.1,y)) x.2
  | _, _, .seq a b, f => act b (act a f)

def val {n : ℕ} (a : D 0 n) : V n := act a (fun _ => 1)
def invt (a : D 0 0) : ℂ := val a ()


theorem fox_zero {m n} (d : D m n) : act d (fun _ => 0) = fun _ => 0 := by
  induction d with
  | seq a b ha hb => rw [act, ha, hb]
  | sh a ha => funext x; exact congrFun ha x.2
  | _ => funext x; simp [act]

theorem fox_sum {m n} (d : D m n) (f : F → V m) (x : C n) :
    act d (fun y => ∑ i, f i y) x = ∑ i, act d (f i) x := by
  induction d with
  | seq a b ha hb =>
    simp only [act]
    rw [show act a (fun y => ∑ i, f i y) = fun z => ∑ i, act a (f i) z from funext (ha f)]
    exact hb _ _
  | sh a ha => exact ha (fun i y => f i (x.1,y)) x.2
  | cup n =>
    rcases x with ⟨a,b,x⟩
    by_cases h : a = b <;> simp [act, h]
  | cap n => exact Finset.sum_comm
  | _ => rfl

theorem fox_reflect (a x y : F) : 2 * a - x = y ↔ 2 * a - y = x := by
  constructor <;> intro h <;> linear_combination h

theorem fox_fixed (a b : F) : a = 2 * a - b ↔ a = b := by
  constructor <;> intro h <;> linear_combination -h

/-- Invariance, including interchange of disjoint events at any height. -/
theorem fox_moves {m n} {d e : D m n} (h : Move d e) (f : V m) :
    act d f = act e f := by
  induction h with
  | before a _ ih => exact ih _
  | after a _ ih => exact congrArg (act a) (ih f)
  | beside _ ih => funext x; exact congrFun (ih (fun y => f (x.1,y))) x.2
  | leftId | rightId | assoc | shId | shSeq | disPos | disNeg => rfl
  | disCup d =>
    funext ⟨a,b,x⟩
    by_cases h : a = b <;> simp [act, h, fox_zero]
  | disCap d =>
    funext x
    exact (fox_sum d (fun a y => f (a,a,y)) x).symm
  | snake n =>
    funext ⟨a,x⟩
    simp [act]
  | snake' n =>
    funext ⟨a,x⟩
    simp [act]
  | bend n =>
    funext ⟨a,b,c,x⟩
    simp only [act]
    simp only [show (2*b-a = c) ↔ (a = 2*b-c) from (fox_reflect b a c).trans eq_comm]
  | bend' n =>
    funext ⟨a,b,c,x⟩
    simp only [act]
    split <;> simp_all
  | bendCap n =>
    funext ⟨a,x⟩
    simp only [act]
    let e : F ≃ F := ⟨fun b => 2*a-b, fun b => 2*a-b, fun b => by ring, fun b => by ring⟩
    exact Fintype.sum_equiv e _ _ (fun b => by simp [e])
  | bendCap' n => rfl
  | cancel n => funext ⟨a,b,x⟩; simp [act]
  | cancel' n => funext ⟨a,b,x⟩; simp [act]
  | braid n =>
    funext ⟨a,b,c,x⟩
    simp only [act]
    ring_nf
  | curl n =>
    funext ⟨a,x⟩
    simp [act, fox_fixed]
  | curl' n =>
    funext ⟨a,x⟩
    simp [act]
    ring_nf

theorem fox_invariant : invariant invt := fun _ _ h =>
  congrFun (fox_moves h (fun _ => 1)) ()


/- Reflection transposes the elementary tensors. Thus the value of a closure
is the ordinary bilinear dot product, without complex conjugation. -/
theorem sumCG {n : ℕ} (f : V (n + 1)) :
    (∑ x : C (n + 1), f x) = ∑ a : F, ∑ x : C n, f (a, x) :=
  Fintype.sum_prod_type (α₁ := F) (α₂ := C n) f

def dotG {n : ℕ} (f g : V n) := ∑ x : C n, f x * g x

theorem dotG_comm {n : ℕ} (f g : V n) : dotG f g = dotG g f :=
  Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem dotG_cup {n : ℕ} (f : V n) (g : V (n + 2)) :
    dotG f (act (cap n) g) = dotG (act (cup n) f) g := by
  unfold dotG
  rw [sumCG (n := n + 1)]
  simp only [act, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sumCG (n := n), Finset.sum_comm (s := (Finset.univ : Finset F))]
  simp

def switchG (n : ℕ) : C (n+2) ≃ C (n+2) where
  toFun := fun (x : F × F × C n) => (x.2.1, 2*x.2.1-x.1, x.2.2)
  invFun := fun (x : F × F × C n) => (2*x.1-x.2.1, x.1, x.2.2)
  left_inv := by rintro ⟨a,b,x⟩; simp; rfl
  right_inv := by rintro ⟨a,b,x⟩; simp; rfl

theorem dotG_pos {n : ℕ} (f g : V (n + 2)) :
    dotG f (act (neg n) g) = dotG (act (pos n) f) g := by
  refine Fintype.sum_equiv (switchG n) _ _ ?_
  rintro ⟨a,b,x⟩
  change f (a,b,x) * g (b,2*b-a,x) = f (2*b-(2*b-a),b,x) * g (b,2*b-a,x)
  rw [sub_sub_cancel]

theorem dotG_act {m n : ℕ} (d : D m n) (f : V m) (g : V n) :
    dotG f (act (mirror d) g) = dotG (act d f) g := by
  induction d with
  | id => rfl
  | cup => exact dotG_cup f g
  | cap => exact (dotG_comm _ _).trans ((dotG_cup g f).symm.trans (dotG_comm _ _))
  | pos => exact dotG_pos f g
  | neg => exact (dotG_comm _ _).trans ((dotG_pos g f).symm.trans (dotG_comm _ _))
  | sh d ih =>
    unfold dotG
    rw [sumCG, sumCG]
    exact Finset.sum_congr rfl fun a _ => ih (fun x => f (a,x)) (fun y => g (a,y))
  | seq a b ha hb => exact (ha f (act (mirror b) g)).trans (hb (act a f) g)

theorem glue_val (a b : T) : invt (D.seq a (mirror b)) = ∑ x : C 4, val a x * val b x := by
  change invt (D.seq a (mirror b)) = dotG (val a) (act b (fun _ => 1))
  rw [dotG_comm, ← dotG_act b]
  change act (mirror b) (val a) () = ∑ x : Unit, (1 : ℂ) * act (mirror b) (val a) x
  rw [Fintype.sum_unique, one_mul]

/- An alternating boundary charge is conserved through each elementary
slice. Allow an arbitrary charge because of the extra wire in sh. -/
def altG : {n : ℕ} → C n → F
  | 0, _ => 0
  | _+1, (a,x) => a - altG x

theorem off_actG {m n : ℕ} (d : D m n) (f : V m) (z : F)
    (h : ∀ x : C m, altG x ≠ z → f x = 0) :
    ∀ y : C n, altG y ≠ z → act d f y = 0 := by
  induction d generalizing z with
  | id => exact h
  | cup n =>
    rintro ⟨a,b,x⟩ hx
    change (if a = b then f x else 0) = 0
    split
    · subst b
      apply h x
      change a - (a - altG x) ≠ z at hx
      rwa [sub_sub_cancel] at hx
    · rfl
  | cap n =>
    intro x hx
    apply Finset.sum_eq_zero
    intro a _
    apply h (a,a,x)
    change a - (a - altG x) ≠ z
    rwa [sub_sub_cancel]
  | pos n =>
    rintro ⟨a,b,x⟩ hx
    apply h (2*a-b,a,x)
    change 2*a-b-(a-altG x) ≠ z
    rw [show 2*a-b-(a-altG x) = a-(b-altG x) by ring]
    exact hx
  | neg n =>
    rintro ⟨a,b,x⟩ hx
    apply h (b,2*b-a,x)
    change b-(2*b-a-altG x) ≠ z
    rw [show b-(2*b-a-altG x) = a-(b-altG x) by ring]
    exact hx
  | sh d ih =>
    rintro ⟨a,x⟩ hx
    refine ih (fun y => f (a,y)) (a-z) ?_ x ?_
    · intro y hy
      apply h (a,y)
      intro eq
      apply hy
      change a - altG y = z at eq
      rw [← eq, sub_sub_cancel]
    · intro eq
      apply hx
      change a - altG x = z
      rw [eq, sub_sub_cancel]
  | seq a b ha hb => exact hb (act a f) z (ha f z h)

theorem off_val (t : T) (a b c d : F) (h : a-b+c-d ≠ 0) :
    val t (a,b,c,d,()) = 0 := by
  refine off_actG t (fun _ => 1) 0 (fun _ ne => (ne rfl).elim) (a,b,c,d,()) ?_
  change a - (b - (c - (d - 0))) ≠ 0
  rw [show a - (b - (c - (d - 0))) = a-b+c-d by ring]
  exact h


/- The common affine relabeling of the colors is bijective. At a cap its
only effect is to permute the finite sum over the internal color. -/
def affG (r s : F) : {n : ℕ} → C n → C n
  | 0, _ => ()
  | _+1, (a,x) => (r*a+s, affG r s x)

theorem aff_actG {m n : ℕ} (r s : F) (hr : r ≠ 0) (d : D m n) (f : V m) (x : C n) :
    act d f (affG r s x) = act d (fun y => f (affG r s y)) x := by
  induction d with
  | id => rfl
  | cup n =>
    obtain ⟨a,b,y⟩ := x
    change (if r*a+s = r*b+s then f (affG r s y) else 0) =
      if a = b then f (affG r s y) else 0
    simp only [add_left_inj, mul_right_inj' hr]
  | cap n =>
    change (∑ a : F, f (a,a,affG r s x)) = ∑ a : F, f (r*a+s,r*a+s,affG r s x)
    exact (Equiv.sum_comp ((Equiv.mulLeft₀ r hr).trans (Equiv.addRight s))
      (fun a => f (a,a,affG r s x))).symm
  | pos n =>
    obtain ⟨a,b,y⟩ := x
    change f (2*(r*a+s)-(r*b+s),r*a+s,affG r s y) =
      f (r*(2*a-b)+s,r*a+s,affG r s y)
    rw [show 2*(r*a+s)-(r*b+s) = r*(2*a-b)+s by ring]
  | neg n =>
    obtain ⟨a,b,y⟩ := x
    change f (r*b+s,2*(r*b+s)-(r*a+s),affG r s y) =
      f (r*b+s,r*(2*b-a)+s,affG r s y)
    rw [show 2*(r*b+s)-(r*a+s) = r*(2*b-a)+s by ring]
  | sh d ih =>
    obtain ⟨a,y⟩ := x
    exact ih (fun z => f (r*a+s,z)) y
  | seq a b ha hb =>
    change act b (act a f) (affG r s x) = act b (act a (fun y => f (affG r s y))) x
    rw [hb (act a f) x, funext (ha f)]

theorem aff_val (t : T) (a b c d r s : F) (hr : r ≠ 0) :
    val t (r*a+s,r*b+s,r*c+s,r*d+s,()) = val t (a,b,c,d,()) :=
  aff_actG r s hr t (fun _ => 1) (a,b,c,d,())

/-! The alternating pairing on boundary colorings gives a finite Fourier
transform. Its kernel here is twice the real part of the usual character.
It passes through every elementary tangle, with a factor three per pair. -/

def fxAlt : (n : ℕ) → C n → F
  | 0, _ => 0
  | n+1, x => x.1 - fxAlt n x.2

def fxOmega : (n : ℕ) → C n → C n → F
  | 0, _, _ => 0
  | n+1, x, y => x.1 * fxAlt n y.2 - y.1 * fxAlt n x.2 + fxOmega n x.2 y.2

def fxPhase (n : ℕ) (r s t : F) (x y : C n) : F :=
  fxOmega n x y + r * fxAlt n x + s * fxAlt n y + t

def fxChi (a : F) : ℂ := if a = 0 then 2 else -1

lemma fxOrth (u v b : F) :
    (∑ a : F, fxChi (a * (u - v) + b)) = if v = u then 3 * fxChi b else 0 := by
  let z (a : F) : ℤ := if a = 0 then 2 else -1
  have h : ∀ i j k : F,
      (∑ a : F, z (a * (i - j) + k)) = if j = i then 3 * z k else 0 := by
    unfold z
    decide
  have h' := congrArg (fun n : ℤ => (n : ℂ)) (h u v b)
  simpa [fxChi, z, apply_ite, show (3:ℂ) * 2 = 6 by norm_num] using h'

def fxFourier (n : ℕ) (q : ℂ) (r s t : F) (f : V n) : V n :=
  fun y => ∑ x : C n, q^n * fxChi (fxPhase n r s t x y) * f x

lemma fxSumC {n : ℕ} (f : C (n+1) → ℂ) :
    (∑ x, f x) = ∑ a : F, ∑ x : C n, f (a,x) :=
  Fintype.sum_prod_type (α₁ := F) (α₂ := C n) f

lemma fxActSum {m n : ℕ} (d : D m n) (f : F → V m) (y : C n) :
    act d (fun x => ∑ a : F, f a x) y = ∑ a : F, act d (f a) y := by
  induction d with
  | id => rfl
  | cup n =>
    obtain ⟨a,b,x⟩ : F × F × C n := y
    by_cases h : a = b <;> simp [act, h]
  | cap n => exact Finset.sum_comm
  | pos => rfl
  | neg => rfl
  | @sh m n d ih =>
    obtain ⟨b,y⟩ : F × C n := y
    exact ih (fun a x => f a (b, x)) y
  | seq d e ih jh =>
    simp only [act, funext (ih f), jh]

lemma fxActMul {m n : ℕ} (d : D m n) (q : ℂ) (f : V m) (y : C n) :
    act d (fun x => q * f x) y = q * act d f y := by
  induction d with
  | id => rfl
  | cup n =>
    obtain ⟨a,b,x⟩ : F × F × C n := y
    by_cases h : a = b <;> simp [act, h]
  | cap n => exact (Finset.mul_sum ..).symm
  | pos => rfl
  | neg => rfl
  | @sh m n d ih =>
    obtain ⟨b,y⟩ : F × C n := y
    exact ih (fun x => f (b, x)) y
  | seq d e ih jh =>
    simp only [act, funext (ih f), jh]


lemma fxCupSum (n : ℕ) (r s t c d : F) (x y : C n) :
    (∑ a : F, fxChi (fxPhase (n+2) r s t (a,a,x) (c,d,y))) =
    if c = d then 3 * fxChi (fxPhase n r s t x y) else 0 := by
  have p (a : F) : fxPhase (n+2) r s t (a,a,x) (c,d,y) =
      a * (d - c) + ((c-d) * (fxAlt n x + s) + fxPhase n r s t x y) := by
    simp only [fxPhase, fxOmega, fxAlt]
    ring
  simp only [p, fxOrth]
  split
  · subst d; simp
  · rfl

lemma fxCapSum (n : ℕ) (r s t a b : F) (x y : C n) :
    (∑ c : F, fxChi (fxPhase (n+2) r s t (a,b,x) (c,c,y))) =
    if a = b then 3 * fxChi (fxPhase n r s t x y) else 0 := by
  have p (c : F) : fxPhase (n+2) r s t (a,b,x) (c,c,y) =
      c * (a - b) + ((a-b) * (r - fxAlt n y) + fxPhase n r s t x y) := by
    simp only [fxPhase, fxOmega, fxAlt]
    ring
  simp only [p, fxOrth, eq_comm (a := b) (b := a)]
  split
  · subst b; simp
  · rfl

lemma fxCup (n : ℕ) (q : ℂ) (hq : q^2 * 3 = 1) (r s t : F) (f : V n) (y : C (n+2)) :
    fxFourier (n+2) q r s t (act (cup n) f) y =
      act (cup n) (fxFourier n q r s t f) y := by
  obtain ⟨c,d,y⟩ : F × F × C n := y
  have z : q^(n+2) * 3 = q^n := by rw [pow_add, mul_assoc, hq, mul_one]
  have reduce (a : F) (g : F → C n → ℂ) :
      (∑ b : F, ∑ x : C n, g b x * (if a = b then f x else 0)) =
      ∑ x : C n, g a x * f x := by
    rw [Finset.sum_comm]
    simp [mul_ite]
  simp only [fxFourier, fxSumC, act]
  simp_rw [reduce]
  rw [Finset.sum_comm]
  have step (x : C n) :
      (∑ a : F, q^(n+2) * fxChi (fxPhase (n+2) r s t (a,a,x) (c,d,y)) * f x) =
        if c = d then q^n * fxChi (fxPhase n r s t x y) * f x else 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, fxCupSum]
    split
    · rw [← mul_assoc, z]
    · simp
  by_cases h : c = d
  · rw [if_pos h]
    exact Finset.sum_congr rfl (fun x _ => (step x).trans (if_pos h))
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun x _ => (step x).trans (if_neg h))

lemma fxCap (n : ℕ) (q : ℂ) (hq : q^2 * 3 = 1) (r s t : F) (f : V (n+2)) (y : C n) :
    fxFourier n q r s t (act (cap n) f) y =
      act (cap n) (fxFourier (n+2) q r s t f) y := by
  simp only [fxFourier, fxSumC, act]
  rw [Finset.sum_comm (f := fun c a => ∑ b : F, ∑ x : C n,
    q^(n+2) * fxChi (fxPhase (n+2) r s t (a,b,x) (c,c,y)) * f (a,b,x))]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  have z : q^(n+2) * 3 = q^n := by rw [pow_add, mul_assoc, hq, mul_one]
  have h (b : F) :
      (∑ c : F, ∑ x : C n, q^(n+2) * fxChi (fxPhase (n+2) r s t (a,b,x) (c,c,y)) * f (a,b,x)) =
      if a = b then ∑ x : C n, q^n * fxChi (fxPhase n r s t x y) * f (a,b,x) else 0 := by
    rw [Finset.sum_comm]
    by_cases hab : a = b
    · simp only [← Finset.sum_mul, ← Finset.mul_sum, fxCapSum, if_pos hab, ← mul_assoc, z]
    · simp [← Finset.sum_mul, ← Finset.mul_sum, fxCapSum, hab]
  simp [h]

def fxCross (n : ℕ) : Equiv.Perm (C (n+2)) where
  toFun := fun (x : F × F × C n) => (2*x.1-x.2.1,x.1,x.2.2)
  invFun := fun (x : F × F × C n) => (x.2.1,2*x.2.1-x.1,x.2.2)
  left_inv := by
    intro x
    obtain ⟨a,b,x⟩ : F × F × C n := x
    simp
    rfl
  right_inv := by
    intro x
    obtain ⟨a,b,x⟩ : F × F × C n := x
    simp
    rfl

lemma fxCrossPhase (n : ℕ) (r s t : F) (x y : C (n+2)) :
    fxPhase (n+2) r s t (fxCross n x) (fxCross n y) = fxPhase (n+2) r s t x y := by
  obtain ⟨a,b,x⟩ : F × F × C n := x
  obtain ⟨c,d,y⟩ : F × F × C n := y
  change fxPhase (n+2) r s t (2*a-b,a,x) (2*c-d,c,y) = _
  simp only [fxPhase, fxOmega, fxAlt]
  ring

lemma fxPermute (n : ℕ) (q : ℂ) (r s t : F) (f : V n) (y : C n) (e : Equiv.Perm (C n))
    (he : ∀ x z, fxPhase n r s t (e x) (e z) = fxPhase n r s t x z) :
    fxFourier n q r s t (fun x => f (e x)) y = fxFourier n q r s t f (e y) := by
  unfold fxFourier
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  rw [he]

lemma fxCons (n : ℕ) (q : ℂ) (r s t : F) (f : V (n+1)) (b : F) (y : C n) :
    fxFourier (n+1) q r s t f (b,y) =
      ∑ a : F, q * fxFourier n q (-b-r) (a-s) (r*a+s*b+t) (fun x => f (a,x)) y := by
  simp only [fxFourier, fxSumC, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro x _
  have h : fxPhase (n+1) r s t (a,x) (b,y) =
      fxPhase n (-b-r) (a-s) (r*a+s*b+t) x y := by
    simp only [fxPhase, fxOmega, fxAlt]
    ring
  rw [h, pow_succ]
  ring

lemma fxNatural {m n : ℕ} (d : D m n) (q : ℂ) (hq : q^2 * 3 = 1) (r s t : F) (f : V m) :
    fxFourier n q r s t (act d f) = act d (fxFourier m q r s t f) := by
  induction d generalizing r s t with
  | id => rfl
  | cup n => exact funext (fxCup n q hq r s t f)
  | cap n => exact funext (fxCap n q hq r s t f)
  | pos n =>
    funext y
    exact fxPermute _ q r s t f y (fxCross n) (fxCrossPhase n r s t)
  | neg n =>
    funext y
    refine fxPermute _ q r s t f y (fxCross n).symm ?_
    intro x z
    have h := fxCrossPhase n r s t ((fxCross n).symm x) ((fxCross n).symm z)
    simpa using h.symm
  | @sh m n d ih =>
    funext y
    obtain ⟨b,y⟩ : F × C n := y
    rw [fxCons]
    change _ = act d (fun x => fxFourier (m+1) q r s t f (b,x)) y
    simp_rw [fxCons, fxActSum, fxActMul]
    refine Finset.sum_congr rfl ?_
    intro a _
    exact congrArg (fun g : V n => q * g y)
      (ih (-b-r) (a-s) (r*a+s*b+t) (fun x => f (a,x)))
  | seq d e ih jh => rw [act, jh, ih, act]

theorem sum_val (a : T) : (∑ x : C 4, val a x) = 9 * val a (0,0,0,0,()) := by
  let q : ℂ := (Real.sqrt 3 : ℂ) / 3
  have hq : q^2 * 3 = 1 := by
    have h : (Real.sqrt 3 : ℂ)^2 = 3 := by
      exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    unfold q
    rw [div_pow, h]
    norm_num
  have h4 : q^4 = 1 / 9 := by
    rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul]
    linear_combination (q^2 / 3 + 1 / 9) * hq
  have h0 : fxFourier 0 q 0 0 0 (fun _ => 1) = fun _ => 2 * (1 : ℂ) := by
    funext y
    change (∑ _x : Unit, q^0 * fxChi (0 + 0*0 + 0*0 + 0) * 1) = _
    simp [fxChi]
  have e := congrFun (fxNatural a q hq 0 0 0 (fun _ => 1)) (0,0,0,0,())
  rw [h0] at e
  have g : fxFourier 4 q 0 0 0 (val a) (0,0,0,0,()) = 2 * val a (0,0,0,0,()) :=
    e.trans (fxActMul a 2 (fun _ => 1) (0,0,0,0,()))
  have p (x : C 4) : fxPhase 4 0 0 0 x (0,0,0,0,()) = 0 := by
    simp [fxPhase, fxAlt, fxOmega]
  simp only [fxFourier, h4, p, fxChi, if_true, ← Finset.mul_sum] at g
  linear_combination (9 / 2) * g


section
variable (sum_val : ∀ a : T, (∑ x : C 4, val a x) = 9 * val a (0,0,0,0,()))
  (glue_val : ∀ a b : T, invt (D.seq a (mirror b)) = ∑ x : C 4, val a x * val b x)
  (off_val : ∀ (t : T) (a b c d : F), a-b+c-d ≠ 0 → val t (a,b,c,d,()) = 0)
  (aff_val : ∀ (t : T) (a b c d r s : F), r ≠ 0 →
    val t (r*a+s,r*b+s,r*c+s,r*d+s,()) = val t (a,b,c,d,()))

/- The alternating condition and the affine action reduce all 81 boundary
colourings to the constant class and four classes of size six. -/
lemma three_colors (f : F → ℂ) : (∑ a : F, f a) = f 0 + (f 1 + f 2) := by
  rw [show (Finset.univ : Finset F) = {0,1,2} by decide,
    Finset.sum_insert (by decide : (0 : F) ∉ ({1,2} : Finset F)),
    Finset.sum_pair (by decide : (1 : F) ≠ 2)]

lemma shift_sum (f : F → ℂ) (a : F) : (∑ b : F, f b) = ∑ b : F, f (b+a) :=
  (Equiv.sum_comp (Equiv.addRight a) f).symm

lemma orbit_sum (w : F × F × F × F × Unit → ℂ)
    (hoff : ∀ a b c d : F, a-b+c-d ≠ 0 → w (a,b,c,d,()) = 0)
    (haff : ∀ a b c d r s : F, r ≠ 0 →
      w (r*a+s,r*b+s,r*c+s,r*d+s,()) = w (a,b,c,d,())) :
    (∑ x : F × F × F × F × Unit, w x) = 3 * w (0,0,0,0,()) +
      6 * (w (0,0,1,1,()) + w (0,1,1,0,()) + w (0,1,0,2,()) + w (0,1,2,1,())) := by
  have diag (a b c : F) : (∑ d : F, w (a,b,c,d,())) = w (a,b,c,a-b+c,()) := by
    refine Finset.sum_eq_single_of_mem (a-b+c) (Finset.mem_univ _) ?_
    intro d _ h
    exact hoff a b c d (sub_ne_zero.mpr (Ne.symm h))
  have reduce (a : F) : (∑ b : F, ∑ c : F, w (a,b,c,a-b+c,())) =
      ∑ b : F, ∑ c : F, w (0,b,c,c-b,()) := by
    rw [shift_sum _ a]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [shift_sum _ a]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := haff 0 b c (c-b) 1 a one_ne_zero
    rw [mul_zero, zero_add, one_mul, one_mul, one_mul] at h
    rwa [show a - (b + a) + (c + a) = c - b + a by ring]
  have h1 : w (0,0,2,2,()) = w (0,0,1,1,()) := haff 0 0 1 1 2 0 (by decide)
  have h2 : w (0,2,2,0,()) = w (0,1,1,0,()) := haff 0 1 1 0 2 0 (by decide)
  have h3 : w (0,2,0,1,()) = w (0,1,0,2,()) := haff 0 1 0 2 2 0 (by decide)
  have h4 : w (0,2,1,2,()) = w (0,1,2,1,()) := haff 0 1 2 1 2 0 (by decide)
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, show (default : Unit) = () by rfl,
    diag, reduce]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
  simp only [three_colors]
  change 3 * (w (0,0,0,0,()) + (w (0,0,1,1,()) + w (0,0,2,2,())) +
    (w (0,1,0,2,()) + (w (0,1,1,0,()) + w (0,1,2,1,())) +
     (w (0,2,0,1,()) + (w (0,2,1,2,()) + w (0,2,2,0,()))))) = _
  simp only [h1, h2, h3, h4]
  ring

structure Channels where
  u : ℂ
  v : ℂ
  p : ℂ
  q : ℂ

def channels (a : T) : Channels :=
  ⟨val a (0,0,1,1,()), val a (0,1,1,0,()), val a (0,1,0,2,()), val a (0,1,2,1,())⟩

def Channels.sum (x : Channels) : ℂ := x.u + x.v + x.p + x.q

def Channels.rot (x : Channels) : Channels := ⟨x.v, x.u, x.q, x.p⟩

def Channels.pair (x y : Channels) : ℂ :=
  3 * x.sum * y.sum + 6 * (x.u*y.u + x.v*y.v + x.p*y.p + x.q*y.q)

include sum_val off_val aff_val in
lemma constant_channel (a : T) : val a (0,0,0,0,()) = (channels a).sum := by
  have h := orbit_sum (val a) (off_val a) (aff_val a)
  change (∑ x : C 4, val a x) = 3 * val a (0,0,0,0,()) + 6 * (channels a).sum at h
  rw [sum_val a] at h
  linear_combination h / 6

include sum_val glue_val off_val aff_val in
lemma gluing_channels (a b : T) :
    invt (D.seq a (mirror b)) = (channels a).pair (channels b) := by
  have h := orbit_sum (fun x => val a x * val b x)
    (fun i j k l hne => by erw [off_val a i j k l hne, zero_mul])
    (fun i j k l r s hr => congrArg₂ (· * ·) (aff_val a i j k l r s hr) (aff_val b i j k l r s hr))
  rw [glue_val a b]
  refine h.trans ?_
  erw [constant_channel sum_val off_val aff_val a, constant_channel sum_val off_val aff_val b,
    ← mul_assoc]
  rfl

include aff_val in
lemma rotated_channels (a : T) : channels (turn a) = (channels a).rot := by
  have h1 : val a (1,0,0,1,()) = val a (0,1,1,0,()) := aff_val a 0 1 1 0 2 1 (by decide)
  have h2 : val a (2,0,1,0,()) = val a (0,1,2,1,()) := aff_val a 0 1 2 1 1 2 (by decide)
  have h3 : val a (1,0,1,2,()) = val a (0,1,0,2,()) := aff_val a 0 1 0 2 2 1 (by decide)
  change Channels.mk (val a (1,0,0,1,())) (val a (0,0,1,1,())) (val a (2,0,1,0,()))
    (val a (1,0,1,2,())) = _
  rw [h1, h2, h3]
  rfl

def parallel : T := D.seq (cup 0) (cup 2)
def twisted : T := D.seq parallel (sh (pos 1))

lemma parallel_channels : channels parallel = ⟨1,0,0,0⟩ := by rfl
lemma twisted_channels : channels twisted = ⟨0,0,0,1⟩ := by rfl

/- A quarter turn exchanges two pairs of channels. Each block therefore
factors through two coordinates. A single pair of example tangles
gives a nonsingular minor in both blocks. -/
include sum_val glue_val off_val aff_val in
theorem rank_results :
    (∀ a b : T, invt (D.seq (turn a) (mirror (turn b))) = invt (D.seq a (mirror b))) ∧
    (∀ a b : T, invt (D.seq (turn (turn a)) (mirror b)) = invt (D.seq a (mirror b))) ∧
    rankTwo (block invt 1) ∧ rankTwo (block invt (-1)) := by
  have glue := gluing_channels sum_val glue_val off_val aff_val
  have rot := rotated_channels aff_val
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a b
    rw [glue, glue, rot, rot]
    simp only [Channels.pair, Channels.sum, Channels.rot]
    ring
  · intro a b
    rw [glue, glue, rot, rot]
    rfl
  · refine ⟨fun a => (channels a).u + (channels a).v,
      fun b => 6 * ((channels b).sum + (channels b).u + (channels b).v),
      fun a => (channels a).p + (channels a).q,
      fun b => 6 * ((channels b).sum + (channels b).p + (channels b).q), ?_⟩
    intro a b
    unfold block
    rw [glue, glue, rot]
    simp only [Channels.pair, Channels.sum, Channels.rot]
    ring
  · refine ⟨parallel, twisted, parallel, twisted, ?_⟩
    norm_num [block, glue, rot, parallel_channels, twisted_channels, Channels.pair, Channels.sum,
      Channels.rot]
  · refine ⟨fun a => (channels a).u - (channels a).v,
      fun b => 6 * ((channels b).u - (channels b).v),
      fun a => (channels a).p - (channels a).q,
      fun b => 6 * ((channels b).p - (channels b).q), ?_⟩
    intro a b
    unfold block
    rw [glue, glue, rot]
    simp only [Channels.pair, Channels.sum, Channels.rot]
    ring
  · refine ⟨parallel, twisted, parallel, twisted, ?_⟩
    norm_num [block, glue, rot, parallel_channels, twisted_channels, Channels.pair, Channels.sum,
      Channels.rot]

end

end OMA.S_mo_67594

open OMA.S_mo_67594 in
theorem OMA.solution : type_of% @OMA.S_mo_67594.main := by
  exact ⟨invt, fox_invariant, rank_results sum_val glue_val off_val aff_val⟩

import Mathlib

/-!
# A differential equation along a knot

Source: Erfan Salavati, https://mathoverflow.net/questions/223396
Credit: @mk1over137-source

The question asks for an example, with no prescribed differential
equation. We ask for one uniform local transport law on a regular
diagram, with a finite set of allowed states between underpasses.
The state is constant along an overpass. On the underpassing arc the
parameter runs from 0 to 1 along the strand, with the overpassing
state as a parameter. Solutions are unique on that interval. The
field vanishes at the ends to allow a differentiable join to the
constant pieces. Transport in the opposite direction undoes the
endpoint map. No knot-specific coefficients are supplied.

The invariant counts consistent assignments on the whole closed
diagram. We require different values on the unknot and the trefoil.
These are genuine one-component tests, drawn as a circle and the
ordinary braid closure of three successive two-strand crossings.

Use the unoriented Morse presentation with both curls removed.
D m n has m incoming and n outgoing ends. Composition reads in time
order. The generators act on the leftmost positions and sh adds a
straight wire at the left. Move gives local diagram changes in all
contexts, so equality on moves gives invariance under their generated
equivalence. The diagram syntax and moves are adapted from our
MO 67594 tangle formalization, https://github.com/lefttosolve2/open-math-agents/pull/325394.
-/

namespace OMA.S_mo_223396

inductive D : ℕ → ℕ → Type where
  | id (n : ℕ) : D n n
  | cup (n : ℕ) : D n (n+2)
  | cap (n : ℕ) : D (n+2) n
  | pos (n : ℕ) : D (n+2) (n+2)
  | neg (n : ℕ) : D (n+2) (n+2)
  | sh {m n : ℕ} : D m n → D (m+1) (n+1)
  | seq {m n k : ℕ} : D m n → D n k → D m k

open D

/-- The local presentation of unoriented, unframed tangles.
The first relations express the monoidal diagram calculus. The next
four slide a box past a disjoint box. The others are straightening,
sliding a crossing past an extremum, cancellation, braid and curl. -/
inductive Move : {m n : ℕ} → D m n → D m n → Prop where
  | before {l m n} {a b : D m n} (d : D l m) : Move a b → Move (D.seq d a) (D.seq d b)
  | after {m n k} {a b : D m n} (d : D n k) : Move a b → Move (D.seq a d) (D.seq b d)
  | beside {m n} {a b : D m n} : Move a b → Move (sh a) (sh b)
  | leftId {m n} (a : D m n) : Move (D.seq (D.id m) a) a
  | rightId {m n} (a : D m n) : Move (D.seq a (D.id n)) a
  | assoc {l m n k} (a : D l m) (b : D m n) (c : D n k) :
      Move (D.seq (D.seq a b) c) (D.seq a (D.seq b c))
  | shId (n) : Move (sh (D.id n)) (D.id (n+1))
  | shSeq {l m n} (a : D l m) (b : D m n) : Move (sh (D.seq a b)) (D.seq (sh a) (sh b))
  | disCup {m n} (a : D m n) : Move (D.seq (cup m) (sh (sh a))) (D.seq a (cup n))
  | disCap {m n} (a : D m n) : Move (D.seq (sh (sh a)) (cap n)) (D.seq (cap m) a)
  | disPos {m n} (a : D m n) : Move (D.seq (pos m) (sh (sh a))) (D.seq (sh (sh a)) (pos n))
  | disNeg {m n} (a : D m n) : Move (D.seq (neg m) (sh (sh a))) (D.seq (sh (sh a)) (neg n))
  | snake (n) : Move (D.seq (cup (n+1)) (sh (cap n))) (D.id (n+1))
  | snake' (n) : Move (D.seq (sh (cup n)) (cap (n+1))) (D.id (n+1))
  | bend (n) : Move (D.seq (cup (n+1)) (sh (pos n))) (D.seq (sh (cup n)) (neg (n+1)))
  | bend' (n) : Move (D.seq (cup (n+1)) (sh (neg n))) (D.seq (sh (cup n)) (pos (n+1)))
  | bendCap (n) : Move (D.seq (sh (neg n)) (cap (n+1))) (D.seq (pos (n+1)) (sh (cap n)))
  | bendCap' (n) : Move (D.seq (sh (pos n)) (cap (n+1))) (D.seq (neg (n+1)) (sh (cap n)))
  | cancel (n) : Move (D.seq (pos n) (neg n)) (D.id (n+2))
  | cancel' (n) : Move (D.seq (neg n) (pos n)) (D.id (n+2))
  | braid (n) : Move (D.seq (D.seq (pos (n+1)) (sh (pos n))) (pos (n+1)))
      (D.seq (D.seq (sh (pos n)) (pos (n+1))) (sh (pos n)))
  | curl (n) : Move (D.seq (D.seq (cup (n+1)) (sh (pos n))) (cap (n+1))) (D.id (n+1))
  | curl' (n) : Move (D.seq (D.seq (cup (n+1)) (sh (neg n))) (cap (n+1))) (D.id (n+1))

abbrev State := ℂ × ℂ
abbrev Law := ℝ → State → State → State

/-- A trajectory along the underpassing strand with overpass state x. -/
def follows (v : Law) (x y : State) (u : ℝ → State) : Prop :=
  u 0 = y ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (v t x (u t)) t

/-- The finite table must be computed by one regular initial value
problem. Its entries are determined by the field and the encoding. -/
def transport {K : Type} (v : Law) (p : K → State) (r : K → K → K) : Prop :=
  Function.Injective p ∧
  Continuous (fun z : ℝ × State × State => v z.1 z.2.1 z.2.2) ∧
  (∀ x y, v 0 x y = 0 ∧ v 1 x y = 0) ∧
  ∀ a b, r a (r a b) = b ∧
    ∃ u, follows v (p a) (p b) u ∧ u 1 = p (r a b) ∧
      ∀ w, follows v (p a) (p b) w → Set.EqOn w u (Set.Icc (0 : ℝ) 1)

def C (K : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => K × C K n

abbrev V (K : Type) (n : ℕ) := C K n → ℕ

/-- Weights count extensions to the part already swept. At a crossing
read the underpass backwards using the involutive endpoint transport.
At a cup the colours agree, at a cap sum over their common value. -/
def evalD {K : Type} [Fintype K] [DecidableEq K] (r : K → K → K) :
    {m n : ℕ} → D m n → V K m → V K n
  | _, _, .id _, f => f
  | _, _, .cup n, f => fun (x : K × K × C K n) => if x.1 = x.2.1 then f x.2.2 else 0
  | _, _, .cap _, f => fun x => ∑ a : K, f (a,a,x)
  | _, _, .pos n, f => fun (x : K × K × C K n) => f (r x.1 x.2.1,x.1,x.2.2)
  | _, _, .neg n, f => fun (x : K × K × C K n) => f (x.2.1,r x.2.1 x.1,x.2.2)
  | _, _, @D.sh m n d, f => fun (x : K × C K n) => evalD r d (fun y => f (x.1,y)) x.2
  | _, _, .seq a b, f => evalD r b (evalD r a f)

def countD {K : Type} [Fintype K] [DecidableEq K] (r : K → K → K) (a : D 0 0) : ℕ :=
  evalD r a (fun _ => 1) ()

def circle : D 0 0 := D.seq (cup 0) (cap 0)

def trefoil : D 0 0 :=
  let twist := sh (pos 1)
  D.seq (D.seq (cup 0) (cup 2))
    (D.seq (D.seq (D.seq twist twist) twist) (D.seq (cap 2) (cap 0)))

theorem main :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (v : Law) (p : K → State) (r : K → K → K),
      transport v p r ∧
      (∀ a b : D 0 0, Move a b → countD r a = countD r b) ∧
      countD r circle ≠ countD r trefoil := by
  sorry

end OMA.S_mo_223396

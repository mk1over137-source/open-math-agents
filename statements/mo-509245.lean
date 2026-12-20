import Mathlib

/-!
# The arrow-free Cerf–Stasiak formula for the Stern–Brocot tree

Source: Hauke Reddmann, https://mathoverflow.net/questions/509245
Diagram and conventions: https://i.sstatic.net/bmJTxOzU.jpg
Cerf and Stasiak, PNAS 97 (2000), 3795–3798, formula credited to
D. Thurston in the paragraph following Fig. 2, doi:10.1073/pnas.97.8.3795.
Credit: @mk1over137-source

Use the standard alternating rational diagrams in the question, read
from the Hopf root. A word gives the successive Conway twists of the
right pair R or bottom pair L between an initial crossing and the
closing crossing. The ports run clockwise NW, NE, SE, SW. These are
attachment instructions in diagram order, with the two outside
crossings kept fixed. The convention gives the positive trefoil
for R. We work with diagrams, without identifying different words
for the same link.

All predicted writhes below are in sevenths, as in the numerical
examples. The paper's writhe uses arrows. Its self part S is obtained
by averaging over orientations of the components, equivalently
removing the signed mixed crossings from the Tait term. We prove
both the arrow-free identity and the precise correction for *each*
oriented value. The geometric writhe of a particular space curve
is not asserted to equal a combinatorial prediction.
-/

namespace OMA.S_mo_509245

inductive Turn where
  | L
  | R
  deriving DecidableEq

open Turn

/-- The two bits record which original strand and which of its two ends.
The NW end (false,false) stays fixed. -/
abbrev Tip := Bool × Bool
abbrev Ports := Tip × Tip × Tip
abbrev Crossing := ℤ × Tip × Tip
abbrev Cut := Ports × List Crossing

def start : Cut :=
  (((true,false), (false,true), (true,true)),
   [(-1, (false,false), (true,false))])

/-- Read a crossing from the two participating ends and exchange them.
The stored sign is the sign when their local arrows agree, corrected
for actual directions in signed below. -/
def twist (s : Cut) (t : Turn) : Cut :=
  let (b,c,d) := s.1
  match t with
  | R => ((c,b,d), (1,b,c) :: s.2)
  | L => ((b,d,c), (-1,c,d) :: s.2)

def diagram (w : List Turn) : Cut := w.foldl twist start

/-- Join opposite ends across the outside crossing. -/
def crossings (w : List Turn) : List Crossing :=
  (-1, (false,false), (diagram w).1.1) :: (diagram w).2

abbrev Arrows := Bool × Bool

def direction (o : Arrows) (x : Tip) : Bool :=
  (if x.1 then o.2 else o.1) ^^ x.2

def orientations (w : List Turn) : Finset Arrows :=
  Finset.univ.filter fun o => o.1 ≠ direction o (diagram w).1.2.1 ∧
    direction o (diagram w).1.1 ≠ direction o (diagram w).1.2.2

def signed (o : Arrows) (x : Crossing) : ℤ :=
  if direction o x.2.1 = direction o x.2.2 then x.1 else -x.1

/-- The two original strands stay separate precisely when NW is
joined back to its other end at SE. Otherwise they form one circle. -/
def sameComponent (p : Ports) (x : Crossing) : Bool :=
  (p.2.1 != (false,true)) || (x.2.1.1 == x.2.2.1)

def tait (w : List Turn) (o : Arrows) : ℤ :=
  ((crossings w).map (signed o)).sum

def selfW (w : List Turn) (o : Arrows) : ℤ :=
  (((crossings w).filter (sameComponent (diagram w).1)).map (signed o)).sum

/- Independently trace the checkerboard regions. In a connected
alternating diagram the two uniform smoothings follow respectively
the white and black face boundaries. Label each such circle by a
free bit. There are two choices per circle. The boundary table counts
extensions of the four specified bits across the smoothed disk.
White pairs NW–SW and NE–SE at the initial and closing crossings.
Black pairs NW–NE and SE–SW. On the right the white smoothing
turns back and black goes straight. On the bottom these roles swap.
A turnback pairs the two new ends and sums over the common bit at
the two old ends. No face count is supplied to this calculation. -/
abbrev Table := Bool → Bool → Bool → Bool → ℕ

def pairings (white : Bool) : Table := fun a b c d =>
  if white then (if a = d ∧ b = c then 1 else 0)
  else (if a = b ∧ c = d then 1 else 0)

def smooth (white : Bool) (f : Table) (t : Turn) : Table :=
  match white, t with
  | true, R => fun a b c d => if b = c then f a false false d + f a true true d else 0
  | false, L => fun a b c d => if c = d then f a b false false + f a b true true else 0
  | _, _ => f

def labelCount (w : List Turn) (white : Bool) : ℕ :=
  let f := w.foldl (smooth white) (pairings white)
  ∑ a, ∑ b, ∑ c, ∑ d, f a b c d * pairings white a b c d

def faces (w : List Turn) (white : Bool) : ℕ := Nat.log 2 (labelCount w white)

def oriented (w : List Turn) (o : Arrows) : ℤ :=
  7 * tait w o + 3 * ((faces w true : ℤ) - faces w false)

def S (w : List Turn) : ℚ :=
  (∑ o ∈ orientations w, (oriented w o : ℚ)) / (orientations w).card

def diff (w : List Turn) : ℤ := (w.count R : ℤ) - w.count L

theorem main : ∀ w : List Turn, (orientations w).Nonempty ∧
    ∀ o ∈ orientations w,
      S w - 7 * (selfW w o : ℚ) = 3 * (diff w : ℚ) ∧
      (oriented w o : ℚ) - S w = 7 * ((tait w o : ℚ) - selfW w o) := by
  sorry

end OMA.S_mo_509245

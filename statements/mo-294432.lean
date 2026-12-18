import Mathlib

/-!
# A finite boundary for the sizes of quadratic Diophantine systems

Arnold Neumaier, MathOverflow 294432, paragraphs 1 and 2
https://mathoverflow.net/questions/294432/minimum-size-of-undecidable-quadratic-diophantine-problems

We give a structural answer to the question about sets T. The order on sets
is inclusion. For numerical comparison within a fixed choice of which
equation types occur, order (p,q,n) coordinatewise. A box has three upper
bounds, any of which may be infinite. A size set reaches a box if every
size in the box can be padded to some member of the set.

The theorem classifies the inclusion extrema for arbitrary promises and
gives a finite obstruction criterion for every recursively enumerable promise.
The basis is existential. Identifying the numerical entries, for instance
improving the specific Jones bound discussed at the end of the question,
is a separate issue.
-/

namespace OMA.S_mo_294432

abbrev Size := ℕ × ℕ × ℕ
abbrev Mask := Bool × Bool
abbrev Cap := WithTop ℕ × WithTop ℕ × WithTop ℕ
abbrev Box := Mask × Cap

def mask (s : Size) : Mask := (decide (s.1 = 0), decide (s.2.1 = 0))
def liftSize (s : Size) : Cap := (s.1, s.2.1, s.2.2)
def below (s t : Size) : Prop := mask s = mask t ∧ s ≤ t
def down (T : Set Size) : Set Size := {s | ∃ t ∈ T, below s t}
def region (b : Box) : Set Size := {s | mask s = b.1 ∧ liftSize s ≤ b.2}

/-- A term (i,j,c) denotes c times slots i and j. Slot zero denotes one.
Sorted indices and a single nonzero coefficient per pair encode a polynomial. -/
abbrev Row := List (ℕ × ℕ × ℤ)
abbrev Rows := List Row × List Row

def rowOK (quadratic : Bool) (n : ℕ) (r : Row) : Prop :=
  (r.map (fun a => (a.1, a.2.1))).Nodup ∧
  (∀ a ∈ r, a.1 ≤ a.2.1 ∧ a.2.1 ≤ n ∧ a.2.2 ≠ 0 ∧
    (quadratic = false → a.1 = 0)) ∧
  ∃ a ∈ r, 0 < a.2.1 ∧ (quadratic = true → 0 < a.1)

/-- A positive list shorter than the declared count abbreviates repetition
of its first equation to fill the count. Every system also has a literal
encoding, listing every equation. Zero rows in the list means count zero. -/
def countOK (k : ℕ) (l : List Row) : Prop :=
  l.length ≤ k ∧ (l = [] ↔ k = 0)

def valid (s : Size) (r : Rows) : Prop :=
  countOK s.1 r.1 ∧ countOK s.2.1 r.2 ∧
  (∀ a ∈ r.1, rowOK false s.2.2 a) ∧ (∀ a ∈ r.2, rowOK true s.2.2 a)

def slot (x : ℕ → ℤ) (i : ℕ) : ℤ := if i = 0 then 1 else x (i - 1)

def feasible (r : Rows) : Prop :=
  ∃ x : ℕ → ℤ, ∀ a ∈ r.1 ++ r.2,
    (a.map (fun t => t.2.2 * slot x t.1 * slot x t.2.1)).sum = 0

/-- A single algorithm must halt and answer correctly on every valid input
of a size in T. There is no requirement on inputs outside that promise. -/
def Solves (T : Set Size) : Prop :=
  ∃ f : Size × Rows →. Bool, Partrec f ∧ ∀ s ∈ T, ∀ r, valid s r →
    ∃ v ∈ f (s, r), (v = true ↔ feasible r)

def obstruction (b : Box) : Prop :=
  Minimal (fun c : Cap => ¬ Solves (region (b.1, c))) b.2

def boundedBox (b : Box) : Prop := ∃ t, b.2 = liftSize t

/-- A machine-readable box. A missing coordinate bound means infinity. -/
abbrev BoxCode := Mask × Option ℕ × Option ℕ × Option ℕ

def readBox (a : BoxCode) : Box := (a.1, a.2.1, a.2.2.1, a.2.2.2)

/-- The same finite list controls all effective size restrictions. Its finite
corners detect exactly the individually hard triples. A minimal hard set
is a singleton. A maximal easy set exists exactly when every obstruction
has finite caps, and then it is the greatest easy set. The classification
of finite input lists (even finite unions of unbounded boxes) is primitive
recursive. This is an existence result for classifiers, without evaluating
their finite tables. -/
theorem main :
    PrimrecPred (fun L : List Size => Solves {s | s ∈ L}) ∧
    PrimrecPred (fun L : List BoxCode => Solves {s | ∃ b ∈ L, s ∈ region (readBox b)}) ∧
    ∃ F : Finset Box,
      (∀ b, b ∈ F ↔ obstruction b) ∧
      (∀ T : Set Size, REPred (fun s => s ∈ T) →
        (Solves T ↔ ∀ b ∈ F, ¬ region b ⊆ down T)) ∧
      (∀ T : Set Size, Minimal (fun U => ¬ Solves U) T ↔
        ∃ s, T = {s} ∧ ∃ b ∈ F, b.1 = mask s ∧ b.2 ≤ liftSize s) ∧
      (∀ T : Set Size, Maximal Solves T ↔
        (∀ b ∈ F, boundedBox b) ∧
        T = {s | ∀ b ∈ F, b.1 = mask s → ¬ b.2 ≤ liftSize s}) := by
  sorry

end OMA.S_mo_294432

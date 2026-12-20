import Mathlib

/-!
# An integral hat knot Floer calculation with a nonzero differential

Source: horned-sphere, https://mathoverflow.net/questions/482348
Credit: @mk1over137-source
ORCID iD: https://orcid.org/0009-0008-0270-2045

Here is a worked example for the requested hands-on orientation calculation.
Use the unknot in the three-sphere. Number rows from the bottom and columns
from the left. Put O in cell (i,i) and X in (i,i+1 mod 3). The planar
horizontal O-to-X and vertical X-to-O arcs trace one crossing-free circuit.

Use Ozsváth, Stipsicz and Szabó, Grid Homology for Knots and Links,
§§4.3, 15.1 (in particular Definitions 15.1.2 and 15.1.12),
https://web.math.princeton.edu/~petero/GridHomologyBook.pdf .
For the moduli-space interpretation see Eftekhary, Theorem 1.1,
https://arxiv.org/pdf/1812.02374 . Restrict the sign table below to
empty rectangles. These signs are the signed counts for a coherent
orientation system with negative boundary degenerations. A false bit
counts the point positively and a true bit negatively. The comparison
theorems are background. We verify the sign axioms, simply blocked
grid differential, integral homology and surviving bidegree explicitly.
-/

namespace OMA.S_mo_482348

def p : Fin 6 → Fin 3 → Fin 3 :=
  ![![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]]

def lo : Fin 6 → Fin 3 := ![0,0,1,1,2,2]
def hi : Fin 6 → Fin 3 := ![1,2,0,2,0,1]

def target : Fin 6 → Fin 6 → Fin 6 :=
  ![![2,5,2,1,5,1], ![4,3,4,0,3,0], ![0,4,0,3,4,3],
    ![5,1,5,2,1,2], ![1,2,1,5,2,5], ![3,0,3,4,0,4]]

/-- Half-open cell intervals on the torus. The source occupies the
southwest and northeast corners, with the indicated ordered rows. -/
def inside (s d : Fin 6) (i j : Fin 3) : Bool :=
  decide (i - lo d < hi d - lo d ∧ j - p s (lo d) < p s (hi d) - p s (lo d))

/-- Equal domains necessarily have equal sums of these cell weights. -/
def code (s d : Fin 6) : ℕ :=
  ∑ i : Fin 3, ∑ j : Fin 3, if inside s d i j then 3^(3*i.val+j.val) else 0

abbrev Sign := Fin 6 → Fin 6 → Bool

def choice : Sign :=
  ![![false,false,true,false,true,true], ![false,false,true,false,true,true],
    ![false,true,true,true,false,false], ![false,false,true,true,true,false],
    ![false,true,true,true,false,false], ![false,false,true,true,true,false]]

def parity (σ : Sign) (s d e : Fin 6) : Bool := xor (σ s d) (σ (target s d) e)

/-- A return with the same ordered rows is horizontal (+), reversed
rows vertical (−). Two decompositions via distinct middle states cancel. -/
def SignRules (σ : Sign) : Prop :=
  (∀ s d e, target (target s d) e = s → parity σ s d e = decide (d ≠ e)) ∧
  ∀ s d e f g, target s d ≠ target s f →
    target (target s d) e = target (target s f) g →
    code s d + code (target s d) e = code s f + code (target s f) g →
    parity σ s d e ≠ parity σ s f g

/-- Exclude interior state points, all X and the first O.
Record 1, U, V, UV by 1 through 4 respectively. -/
def mask (s d : Fin 6) : ℕ :=
  if (∀ i : Fin 3, inside s d i (p s i) = true → i = lo d ∨ p s i = p s (lo d)) ∧
     (∀ i : Fin 3, inside s d i (i+1) = false) ∧ inside s d 0 0 = false then
    1 + (if inside s d 1 1 then 1 else 0) + (if inside s d 2 2 then 2 else 0)
  else 0

abbrev R := Polynomial (Polynomial ℤ)
noncomputable def U : R := Polynomial.X
noncomputable def V : R := Polynomial.C Polynomial.X
abbrev Chains := Fin 6 → R

noncomputable def weight (m : ℕ) : R :=
  if m = 0 then 0 else if m = 1 then 1 else if m = 2 then U else if m = 3 then V else U * V

noncomputable def boundary (σ : Sign) (z : Chains) (k : Fin 6) : R :=
  ∑ s : Fin 6, ∑ d : Fin 6, if target s d = k then
    (if σ s d then -weight (mask s d) else weight (mask s d)) * z s else 0

noncomputable def smallD (z : Chains) : Chains :=
  ![0, U*z 0 + z 4, z 4, -V*z 1 + (V-U)*z 2 - U*z 5, 0, -V*z 0 - z 4]

noncomputable def project (z : Chains) : ℤ := ((z 3).coeff 0).coeff 0

noncomputable def incl (n : ℤ) : Chains :=
  ![0,0,0,Polynomial.C (Polynomial.C n),0,0]

/-- Projection kills boundaries and splits on cycles. The last
cycle calculation identifies its kernel there with all boundaries. -/
def Computes (D : Chains → Chains) : Prop :=
  D ≠ 0 ∧ (∀ z, D (D z) = 0) ∧
  (∀ x y, project (x+y) = project x + project y) ∧
  (∀ z, project (D z) = 0) ∧
  (∀ n, D (incl n) = 0 ∧ project (incl n) = n) ∧
  (∀ z, D z = 0 → ∃ y, D y = z - incl (project z)) ∧
  (∀ x y, D (x+y) = D x + D y)

def Enumeration : Prop :=
  (∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    ∃ s, p s 0 = a ∧ p s 1 = b ∧ p s 2 = c) ∧
  (∀ s i j, p s i = p s j → i = j) ∧
  (∀ s t, (∀ i, p s i = p t i) → s = t) ∧
  (∀ a b, a ≠ b → ∃ d, lo d = a ∧ hi d = b) ∧
  (∀ d, lo d ≠ hi d) ∧
  (∀ d e, lo d = lo e → hi d = hi e → d = e) ∧
  (∀ s d i, p (target s d) i =
    p s (if i = lo d then hi d else if i = hi d then lo d else i))

abbrev Points := Fin 3 → ℕ × ℕ

def pairs (A B : Points) : ℤ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    if (A i).1 < (B j).1 ∧ (A i).2 < (B j).2 then 1 else 0

def state (s : Fin 6) : Points := fun i ↦ (2*i.val, 2*(p s i).val)
def marks (k : Fin 3) : Points := fun i ↦ (2*i.val+1, 2*(i+k).val+1)

def maslov (s : Fin 6) (k : Fin 3) : ℤ :=
  pairs (state s) (state s) - pairs (state s) (marks k) -
  pairs (marks k) (state s) + pairs (marks k) (marks k) + 1

def twiceAlexander (s : Fin 6) : ℤ := maslov s 0 - maslov s 1 - 2

/-- A surviving monomial has total exponent 0, 1 or 2.
Each power of U or V contributes (−2,−1) to the bidegree. -/
def Graded : Prop :=
  ∀ s d, mask s d ≠ 0 →
    let n : ℤ := if mask s d = 1 then 0 else if mask s d = 4 then 2 else 1
    maslov (target s d) 0 - 2*n = maslov s 0 - 1 ∧
    twiceAlexander (target s d) - 2*n = twiceAlexander s

theorem main : Enumeration ∧ SignRules choice ∧ boundary choice = smallD ∧
    Computes (boundary choice) ∧ Graded ∧ maslov 3 0 = 0 ∧ twiceAlexander 3 = 0 := by
  sorry

end OMA.S_mo_482348

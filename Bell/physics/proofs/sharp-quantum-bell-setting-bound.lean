import Mathlib

/-!
# Quantum sharpness of the Bell setting bound

We prove the affirmative statement for all X, A, B ≥ 2.
Question and classical constructions (Sections 2.2, 6–11):
E. Zambrini Cruzeiro and N. Gisin, https://arxiv.org/abs/2611.37893.
Problem: https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound

The theorem `OMA.Physics.sharp_quantum_bell_setting_bound.main` appears at the end.
The definitions and theorem signature follow the proposal in PR #218028.

Proof outline:
* Each construction supplies a Bell expression, two rigidity properties, and a
  two-qubit violation. Extra outcomes are allowed and have zero effect.
* Fix a deletion. Any linear form killing every restricted tight strategy also
  kills the restricted qubit behavior. This gives a signed expansion of mass one.
* For strategy t take r(t) to be the sum of absolute values of its signed
  coefficients over all deletions. Normalize the mixture of these classical
  terms and one unit of the qubit behavior. After deletion d the weights are
  proportional to r(t) + c(d,t), which are nonnegative for every d at once.
* The full mixture still violates the Bell expression. A finite direct sum
  realizes the mixture as a quantum state with local projective measurements.
-/

/-! ## Formal problem definitions -/

/- Definitions and target statement from @tarnhold's proposed formalization
   https://github.com/lefttosolve2/open-math-agents/pull/218028
   Commit 457f1c151b50bba4a9f87246ee4ced6d3c397864. -/
namespace OMA.Physics.sharp_quantum_bell_setting_bound

open scoped BigOperators ComplexOrder Matrix Kronecker

/-- The Bob setting bound $K = A^X - X(A - 1)$.
For $X, A \ge 2$, $A^X \ge X(A - 1) + 2$, so natural-number subtraction is exact and $K \ge 2$. -/
def settingBound (X A : ℕ) : ℕ :=
  A ^ X - X * (A - 1)

/-- A bipartite behavior $p(a, b \mid x, y)$ with $X$ Alice settings, $A$ Alice outcomes,
$Y$ Bob settings, and $B$ Bob outcomes. -/
abbrev Behavior (X A Y B : ℕ) :=
  Fin A → Fin B → Fin X → Fin Y → ℝ

/-- A density matrix is a positive semidefinite complex matrix of trace $1$. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A POVM on $\mathbb{C}^d$ with $O$ outcomes: positive semidefinite matrices summing to $I_d$. -/
def IsPOVM {d O : ℕ} (E : Fin O → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ o, (E o).PosSemidef) ∧ ∑ o : Fin O, E o = 1

/-- A behavior $p(a, b \mid x, y)$ is finite-dimensional quantum if there exist positive integers
$d_A, d_B$, a density matrix $\rho$ on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$, and local
POVM families $M_{a \mid x}$ on $\mathbb{C}^{d_A}$ and $N_{b \mid y}$ on $\mathbb{C}^{d_B}$
such that $p(a, b \mid x, y) = \operatorname{Tr}[\rho (M_{a \mid x} \otimes N_{b \mid y})]$. -/
def IsQuantum {X A Y B : ℕ} (p : Behavior X A Y B) : Prop :=
  ∃ (dA dB : ℕ), 0 < dA ∧ 0 < dB ∧
    ∃ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
      (M : Fin X → Fin A → Matrix (Fin dA) (Fin dA) ℂ)
      (N : Fin Y → Fin B → Matrix (Fin dB) (Fin dB) ℂ),
      IsDensityMatrix ρ ∧
      (∀ x, IsPOVM (M x)) ∧
      (∀ y, IsPOVM (N y)) ∧
      ∀ a b x y, (p a b x y : ℂ) = (ρ * (M x a ⊗ₖ N y b)).trace

/-- For a subset $S \subseteq [Y]$ of Bob's settings, the restriction of $p$ to Bob's settings in
$S$ is local if there exist nonnegative real weights $w_{f, g}$ summing to $1$ over all
deterministic response functions $f : [X] \to [A]$ and $g : S \to [B]$ such that
$p(a, b \mid x, y) = \sum_{f, g} w_{f, g}\,\mathbf{1}_{f(x) = a}\,\mathbf{1}_{g(y) = b}$
for every $x, a, b$ and $y \in S$. -/
def IsLocalOn {X A Y B : ℕ} (S : Finset (Fin Y)) (p : Behavior X A Y B) : Prop :=
  ∃ w : (Fin X → Fin A) → (S → Fin B) → ℝ,
    (∀ f g, 0 ≤ w f g) ∧
    (∑ f : Fin X → Fin A, ∑ g : S → Fin B, w f g = 1) ∧
    ∀ (a : Fin A) (b : Fin B) (x : Fin X) (y : S),
      p a b x y.1 =
        ∑ f : Fin X → Fin A, ∑ g : S → Fin B,
          w f g * (if f x = a then (1 : ℝ) else 0) * (if g y = b then (1 : ℝ) else 0)

end OMA.Physics.sharp_quantum_bell_setting_bound

/-! ## Bell expressions and the action of the two-qubit behavior on additive functions -/

noncomputable section
namespace Bell

abbrev Str (X A : ℕ) := Fin X → Fin A
def Aff {X A : ℕ} (f : Str X A → ℝ) : Prop :=
  ∃ (c : ℝ) (h : Fin X → Fin A → ℝ), ∀ s, f s = c + ∑ i, h i (s i)

inductive Eff
| off | all | plus | minus | comp
deriving DecidableEq

variable {X A : ℕ} [NeZero X] [NeZero A]

def sZero : Str X A := fun _ => 0
def sFirst : Str X A := fun i => if i = 0 then 1 else 0
def sSecond : Str X A := fun i => if i = 1 then 1 else 0

def ev (n : Eff) (f : Str X A → ℝ) : ℝ :=
  match n with
  | .off => 0
  | .all => (f sFirst + f sSecond) / 2
  | .plus => (7*f sZero + 2*f sFirst + f sSecond) / 20
  | .minus => (-f sZero + 2*f sFirst + 9*f sSecond) / 20
  | .comp => (f sZero + 8*f sFirst + f sSecond) / 20

def ind (x : Fin X) (a : Fin A) (s : Str X A) : ℝ := if s x = a then 1 else 0

structure Data (X A : ℕ) [NeZero X] [NeZero A] (Y : Type) [Fintype Y] where
  ell : Y → Str X A → ℝ
  g : Str X A → ℝ
  n : Y → Eff
  card : Fintype.card Y = A^X - X*(A-1)
  affEll : ∀ y, Aff (ell y)
  affG : Aff g
  sat : ∀ s, g s + ∑ y, min 0 (ell y s) = 0
  tie : ∀ y (f : Str X A → ℝ), Aff f → (∀ s, ell y s = 0 → f s = 0) →
    ∃ c : ℝ, ∀ s, f s = c * ell y s
  rigid : ∀ c : Y → ℝ, Aff (fun s => ∑ y, c y * min 0 (ell y s)) → ∀ i j, c i = c j
  viol : ev .all g + ∑ y, ev (n y) (ell y) < 0

end Bell

end

/-! ## Internal coordinates for deterministic and quantum behaviors -/

noncomputable section
namespace Bell
open scoped ComplexOrder Kronecker

abbrev Behavior (X A B : ℕ) (Y : Type) := Fin X → Y → Fin A → Fin B → ℝ

variable {X A B : ℕ} {Y T : Type}

def Quantum (p : Behavior X A B Y) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (_ : Nonempty D)
    (ρ : Matrix (D × D) (D × D) ℂ)
    (M : Fin X → Fin A → Matrix D D ℂ) (N : Y → Fin B → Matrix D D ℂ),
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
    (∀ x a, (M x a).PosSemidef) ∧ (∀ y b, (N y b).PosSemidef) ∧
    (∀ x, ∑ a, M x a = 1) ∧ (∀ y, ∑ b, N y b = 1) ∧
    ∀ x y a b, (p x y a b : ℂ) = (ρ * (M x a ⊗ₖ N y b)).trace

def det (s : Str X A) (r : Y → Fin B) : Behavior X A B Y :=
  fun x y a b => ind x a s * (if r y = b then 1 else 0)

variable [NeZero X] [NeZero A] [NeZero B]
def qubit (n : Y → Eff) : Behavior X A B Y :=
  fun x y a b => if b = 1 then ev (n y) (ind x a) else
    if b = 0 then ev .all (ind x a) - ev (n y) (ind x a) else 0

def mix [Fintype T] (s : T → Str X A) (r : T → Y → Fin B)
    (w : T → ℝ) (η : ℝ) (n : Y → Eff) : Behavior X A B Y :=
  fun x y a b => (∑ t, w t * det (s t) (r t) x y a b) + η * qubit n x y a b

end Bell

end

/-! ## Two Alice settings -/

noncomputable section
namespace Bell
/-! For two settings the Alice strings form a square grid.
Bob has a setting for each positive row-column pair, and one additional setting. -/
namespace Grid

variable {A : ℕ} [NeZero A]

abbrev Pos (A : ℕ) [NeZero A] := {i : Fin A // i ≠ 0}
abbrev Settings (A : ℕ) [NeZero A] := Option (Pos A × Pos A)

theorem card_pos : Fintype.card (Pos A) = A - 1 := by
  simp [Pos]

theorem card_settings (ha : 2 ≤ A) : Fintype.card (Settings A) = A^2 - 2*(A - 1) := by
  rw [Fintype.card_option, Fintype.card_prod, card_pos]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [show 2 + k - 1 = k + 1 by omega, eq_comm, Nat.sub_eq_iff_eq_add]
  · ring
  · nlinarith

def hit (a : Fin A) (i : Pos A) : ℝ := if a = i.val then 1 else 0

def nz (a : Fin A) : ℝ := if a = 0 then 0 else 1

theorem hit_sum (a : Fin A) : ∑ i : Pos A, hit a i = nz a := by
  by_cases ha : a = 0
  · subst a
    have h : ∀ i : Pos A, (0 : Fin A) ≠ i.val := fun i => i.property.symm
    simp [hit, h, nz]
  · have h : ∀ i : Pos A, a = i.val ↔ (⟨a, ha⟩ : Pos A) = i :=
      fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [hit, h, nz, ha]

section
omit [NeZero A]

def pair (a b : Fin A) : Str 2 A := ![a, b]

@[simp] theorem pair_zero (a b : Fin A) : pair a b 0 = a := rfl
@[simp] theorem pair_one (a b : Fin A) : pair a b 1 = b := rfl

theorem pair_eta (s : Str 2 A) : pair (s 0) (s 1) = s := by
  funext i
  fin_cases i <;> rfl

theorem rect {f : Str 2 A → ℝ} (hf : Aff f) (a b c d : Fin A) :
    f (pair a b) + f (pair c d) = f (pair a d) + f (pair c b) := by
  obtain ⟨u, h, H⟩ := hf
  simp only [H, Fin.sum_univ_two, pair_zero, pair_one]
  ring

end

def ell : Settings A → Str 2 A → ℝ
  | none, s => -1 + nz (s 0) + nz (s 1)
  | some (i,j), s => -hit (s 0) i + hit (s 1) j

def g (s : Str 2 A) : ℝ := 1 + ((A : ℝ) - 2) * nz (s 0) - nz (s 1)

def n : Settings A → Eff
  | none => .plus
  | some (i,j) => if i.val = 1 then (if j.val = 1 then .comp else .all) else .off

theorem aff_ell (y : Settings A) : Aff (ell y) := by
  rcases y with _ | ⟨i,j⟩
  · refine ⟨-1, fun _ a => nz a, ?_⟩
    intro s
    rw [Fin.sum_univ_two, ell, add_assoc]
  · refine ⟨0, ![fun a => -hit a i, fun b => hit b j], ?_⟩
    intro s
    rw [Fin.sum_univ_two, ell, zero_add]
    rfl

theorem aff_g : Aff (g (A := A)) := by
  refine ⟨1, ![fun a => ((A : ℝ) - 2) * nz a, fun b => -nz b], ?_⟩
  intro s
  rw [Fin.sum_univ_two, g, sub_eq_add_neg, add_assoc]
  rfl

theorem min_ell (s : Str 2 A) (i j : Pos A) :
    min 0 (ell (some (i,j)) s) = -hit (s 0) i * (1 - hit (s 1) j) := by
  by_cases h : s 0 = i.val <;> by_cases k : s 1 = j.val <;> norm_num [hit, ell, h, k]

theorem min_star (s : Str 2 A) :
    min 0 (ell none s) = -(1 - nz (s 0)) * (1 - nz (s 1)) := by
  by_cases h : s 0 = 0 <;> by_cases k : s 1 = 0 <;> norm_num [nz, ell, h, k]

theorem sat (s : Str 2 A) : g s + ∑ y, min 0 (ell y s) = 0 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, min_star]
  simp only [min_ell, ← Finset.mul_sum, Finset.sum_sub_distrib, hit_sum,
    Finset.sum_const, Finset.card_univ, card_pos, nsmul_eq_mul, mul_one,
    ← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne A)), Nat.cast_one, g]
  ring

/-- The zeros determine each affine function up to a scalar by the rectangle identity. -/
theorem tie (y : Settings A) (f : Str 2 A → ℝ) (hf : Aff f)
    (ht : ∀ s, ell y s = 0 → f s = 0) : ∃ c : ℝ, ∀ s, f s = c * ell y s := by
  rcases y with _ | ⟨i,j⟩
  · refine ⟨-f (pair 0 0), ?_⟩
    suffices ∀ x z : Fin A, f (pair x z) = -f (pair 0 0) * ell none (pair x z) by
      intro s
      simpa only [pair_eta] using this (s 0) (s 1)
    intro x z
    by_cases hx : x = 0 <;> by_cases hz : z = 0
    · simp [hx, hz, ell, nz]
    · have h := ht (pair x z) (by norm_num [ell, nz, hx, hz])
      rw [h]
      norm_num [ell, nz, hx, hz]
    · have h := ht (pair x z) (by norm_num [ell, nz, hx, hz])
      rw [h]
      norm_num [ell, nz, hx, hz]
    · have hr := rect hf x z 0 0
      rw [ht (pair x 0) (by norm_num [ell, nz, hx]),
        ht (pair 0 z) (by norm_num [ell, nz, hz])] at hr
      norm_num [ell, nz, hx, hz]
      linarith
  · refine ⟨f (pair 0 j.val), ?_⟩
    suffices ∀ x z : Fin A, f (pair x z) = f (pair 0 j.val) * ell (some (i,j)) (pair x z) by
      intro s
      simpa only [pair_eta] using this (s 0) (s 1)
    intro x z
    by_cases hx : x = i.val <;> by_cases hz : z = j.val
    · have h := ht (pair x z) (by norm_num [ell, hit, hx, hz])
      rw [h]
      norm_num [ell, hit, hx, hz]
    · have hr := rect hf x z 0 j.val
      rw [ht (pair x j.val) (by norm_num [ell, hit, hx]),
        ht (pair 0 z) (by norm_num [ell, hit, i.property.symm, hz])] at hr
      rw [hx] at hr
      norm_num [ell, hit, hx, hz]
      linarith
    · subst z
      have hr := rect hf x j.val 0 0
      rw [ht (pair x 0) (by norm_num [ell, hit, hx, j.property.symm]),
        ht (pair 0 0) (by norm_num [ell, hit, i.property.symm, j.property.symm])] at hr
      norm_num [ell, hit, hx]
      linarith
    · have h := ht (pair x z) (by norm_num [ell, hit, hx, hz])
      rw [h]
      norm_num [ell, hit, hx, hz]

/-- The mixed difference at the four corners of the indicated rectangle. -/
def diff (f : Str 2 A → ℝ) (i j : Pos A) : ℝ :=
  f (pair i.val j.val) + f (pair 0 0) - f (pair i.val 0) - f (pair 0 j.val)

theorem diff_pair (i j x z : Pos A) :
    diff (fun s => min 0 (ell (some (x,z)) s)) i j = hit i.val x * hit j.val z := by
  have h (t : Pos A) : hit 0 t = 0 := by simp [hit, t.property.symm]
  simp only [diff, min_ell, pair_zero, pair_one, h]
  ring

theorem diff_star (i j : Pos A) : diff (fun s => min 0 (ell none s)) i j = -1 := by
  norm_num [diff, min_star, nz, i.property, j.property]

theorem diff_sum (c : Settings A → ℝ) (i j : Pos A) :
    diff (fun s => ∑ y, c y * min 0 (ell y s)) i j =
      ∑ y, c y * diff (fun s => min 0 (ell y s)) i j := by
  simp only [diff, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Every rectangle isolates the difference between one pair weight and the extra weight. -/
theorem rigid (c : Settings A → ℝ) (h : Aff (fun s => ∑ y, c y * min 0 (ell y s))) :
    ∀ i j, c i = c j := by
  have he : ∀ y, c y = c none := by
    rintro (_ | ⟨i,j⟩)
    · rfl
    have hz : diff (fun s => ∑ y, c y * min 0 (ell y s)) i j = 0 := by
      unfold diff
      rw [rect h i.val j.val 0 0]
      ring
    rw [diff_sum, Fintype.sum_option, Fintype.sum_prod_type, diff_star] at hz
    simp only [diff_pair] at hz
    have hv (u v : Pos A) : u.val = v.val ↔ u = v := Subtype.ext_iff.symm
    simp [hit, hv, mul_ite] at hz
    linarith
  exact fun i j => (he i).trans (he j).symm

theorem val_one_ne_zero (ha : 2 ≤ A) : (1 : Fin A) ≠ 0 := by
  apply Fin.ne_of_val_ne
  rw [Fin.val_one', Nat.mod_eq_of_lt ha]
  simp

/-- Each setting in row one contributes −1/2, with a correction at column one. -/
theorem ev_pair (ha : 2 ≤ A) (i j : Pos A) :
    ev (n (some (i,j))) (ell (some (i,j))) =
    if i.val = 1 then -1/2 + (if j.val = 1 then 3/20 else 0) else 0 := by
  have h1 := val_one_ne_zero ha
  by_cases hi : i.val = 1 <;> by_cases hj : j.val = 1 <;>
    norm_num [ev, n, ell, hit, sFirst, sSecond, sZero, hi, hj, Ne.symm h1,
      i.property.symm, j.property.symm, eq_comm]

theorem viol (ha : 2 ≤ A) :
    ev .all (g (A := A)) + ∑ y : Settings A, ev (n y) (ell y) < 0 := by
  have h1 := val_one_ne_zero ha
  have hv (i : Pos A) : i.val = 1 ↔ i = (⟨1,h1⟩ : Pos A) :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [ev_pair ha, hv, Finset.sum_ite_irrel, Finset.sum_add_distrib]
  simp [ev, n, ell, g, nz, sFirst, sSecond, sZero, h1,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne A))]
  linarith

end Grid

theorem two {A : ℕ} [NeZero A] (ha : 2 ≤ A) :
    ∃ (Y : Type) (_ : Fintype Y), Nonempty (Data 2 A Y) := by
  refine ⟨Grid.Settings A, inferInstance, ⟨?_⟩⟩
  exact {
    ell := Grid.ell
    g := Grid.g
    n := Grid.n
    card := Grid.card_settings ha
    affEll := Grid.aff_ell
    affG := Grid.aff_g
    sat := Grid.sat
    tie := Grid.tie
    rigid := Grid.rigid
    viol := Grid.viol ha
  }

end Bell

end

/-! ## At least three Alice settings -/

noncomputable section
namespace Bell.Many

open Function

variable {X A : ℕ}

-- Each cell is a box with some coordinates fixed, and the others free.
structure Box (X A : ℕ) where
  center : Str X A
  fixed : Finset (Fin X)

def hit (b : Box X A) (s : Str X A) : Prop :=
  ∀ i ∈ b.fixed, s i = b.center i

def cost (b : Box X A) (i : Fin X) (a : Fin A) : ℝ :=
  if i ∈ b.fixed ∧ a ≠ b.center i then 1 else 0

def form (b : Box X A) (s : Str X A) : ℝ :=
  -1 + ∑ i, cost b i (s i)

lemma hit_self (b : Box X A) : hit b b.center := by
  intro _ _
  rfl

lemma form_hit (b : Box X A) (s : Str X A) (h : hit b s) : form b s = -1 := by
  have hc (i) : cost b i (s i) = 0 := by
    by_cases hi : i ∈ b.fixed
    · simp [cost, h i hi]
    · simp [cost, hi]
  simp [form, hc]

lemma form_miss (b : Box X A) (s : Str X A) (h : ¬hit b s) : 0 ≤ form b s := by
  unfold hit at h
  push Not at h
  obtain ⟨i, hi, hne⟩ := h
  have hl := Finset.single_le_sum (s := Finset.univ) (f := fun j => cost b j (s j))
    (fun j _ => by unfold cost; split <;> norm_num) (Finset.mem_univ i)
  have : cost b i (s i) = 1 := by simp [cost, hi, hne]
  unfold form
  linarith

lemma change_aff {f : Str X A → ℝ} {c : ℝ} {h : Fin X → Fin A → ℝ}
    (hf : ∀ s, f s = c + ∑ i, h i (s i))
    (s : Str X A) (i : Fin X) (a : Fin A) :
    f (update s i a) - f s = h i a - h i (s i) := by
  rw [hf, hf, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · rw [update_self]
  · intro j _ hj
    simp [update_of_ne hj]
  · simp

lemma change_form (b : Box X A) (s : Str X A) (i : Fin X) (a : Fin A) :
    form b (update s i a) - form b s = cost b i a - cost b i (s i) :=
  change_aff (c := -1) (h := cost b) (fun _ => rfl) s i a

lemma form_tie (b : Box X A) (i : Fin X) (hi : i ∈ b.fixed) (a : Fin A)
    (ha : a ≠ b.center i) : form b (update b.center i a) = 0 := by
  have e := change_form b b.center i a
  rw [form_hit b _ (hit_self b)] at e
  simp [cost, hi, ha] at e
  linarith

lemma tie_box (b : Box X A) (hb : b.fixed.Nonempty) (ha : 2 ≤ A)
    (f : Str X A → ℝ) (hf : Aff f) (ht : ∀ s, form b s = 0 → f s = 0) :
    ∃ c : ℝ, ∀ s, f s = c * form b s := by
  obtain ⟨c, h, hf⟩ := hf
  refine ⟨-f b.center, ?_⟩
  have dh (i : Fin X) (a : Fin A) :
      h i a - h i (b.center i) = -f b.center * cost b i a := by
    by_cases hi : i ∈ b.fixed
    · by_cases he : a = b.center i
      · simp [he, cost]
      · rw [← change_aff hf b.center i a, ht _ (form_tie b i hi a he)]
        simp [cost, hi, he]
    · obtain ⟨j, hj⟩ := hb
      obtain ⟨z, hz⟩ : ∃ z : Fin A, z ≠ b.center j := by
        by_cases hm : (b.center j).val = 0
        · exact ⟨⟨1, by omega⟩, by intro hz; have := congrArg Fin.val hz; simp [hm] at this⟩
        · exact ⟨⟨0, by omega⟩, by intro hz; have := congrArg Fin.val hz; exact hm this.symm⟩
      let t := update b.center j z
      have ht0 : form b t = 0 := form_tie _ _ hj _ hz
      have ht1 : form b (update t i a) = 0 := by
        have := change_form b t i a
        simpa [cost, hi, ht0] using this
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      have ti : t i = b.center i := update_of_ne hne _ _
      have hh := change_aff hf t i a
      rw [ht _ ht1, ht _ ht0, ti] at hh
      simp [cost, hi, ← hh]
  intro s
  have he : f s - f b.center = ∑ i, (-f b.center * cost b i (s i)) := by
    simp_rw [← dh]
    rw [Finset.sum_sub_distrib, hf, hf, add_sub_add_left_eq_sub]
  rw [← Finset.mul_sum] at he
  unfold form
  nlinarith

-- The line marked at i is free at its cyclic successor.
def nxt (i : Fin X) : Fin X :=
  ⟨if i.val + 1 < X then i.val + 1 else 0, by split <;> omega⟩

lemma nxt_val (i : Fin X) :
    (nxt i).val = if i.val + 1 < X then i.val + 1 else 0 := rfl

lemma nxt_ne (hx : 3 ≤ X) (i : Fin X) : nxt i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  rw [nxt_val] at he
  split at he <;> omega

lemma nxt_twice (hx : 3 ≤ X) (i : Fin X) : nxt (nxt i) ≠ i := by
  intro h
  have he := congrArg Fin.val h
  simp only [nxt_val] at he
  split_ifs at he <;> omega

lemma nxt_inj : Injective (@nxt X) := by
  intro i j h
  have he := congrArg Fin.val h
  simp only [nxt_val] at he
  apply Fin.ext
  split_ifs at he <;> omega

section
variable [NeZero X]

lemma one_val (hx : 2 ≤ X) : (1 : Fin X).val = 1 := by
  change 1 % X = 1
  exact Nat.mod_eq_of_lt hx

lemma one_ne_zero_fin (hx : 2 ≤ X) : (1 : Fin X) ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  rw [one_val hx] at he
  contradiction

lemma nxt_zero (hx : 3 ≤ X) : nxt (0 : Fin X) = 1 := by
  apply Fin.ext
  rw [nxt_val, one_val (by omega), Fin.val_zero]
  split <;> omega

end

section
variable [NeZero A]

def mark (i : Fin X) : Str X A := update sZero i 1

def line (i : Fin X) : Box X A :=
  ⟨mark i, Finset.univ.erase (nxt i)⟩

lemma mem_line (i j : Fin X) : j ∈ (line (A := A) i).fixed ↔ j ≠ nxt i := by
  simp [line]

lemma line_hit (i : Fin X) (a : Fin A) :
    hit (line i) (update (mark i) (nxt i) a) := by
  intro j hj
  exact update_of_ne ((mem_line _ _).mp hj) _ _

lemma line_mark (hx : 3 ≤ X) {s : Str X A} {i : Fin X} (hi : hit (line i) s) :
    s i = 1 := by
  rw [hi i ((mem_line _ _).mpr (nxt_ne hx i).symm)]
  simp [line, mark]

lemma line_other (hx : 3 ≤ X) (ha : 2 ≤ A) {s : Str X A} {i j : Fin X}
    (hi : hit (line i) s) (hj : hit (line j) s) (hne : i ≠ j) : i = nxt j := by
  by_contra h
  have hh := hj i ((mem_line _ _).mpr h)
  rw [line_mark hx hi] at hh
  simp [line, mark, update_of_ne hne, sZero, one_ne_zero_fin ha] at hh

lemma line_unique (hx : 3 ≤ X) (ha : 2 ≤ A) {s : Str X A} {i j : Fin X}
    (hi : hit (line i) s) (hj : hit (line j) s) : i = j := by
  by_contra hn
  have hi' := line_other hx ha hi hj hn
  have hj' := line_other hx ha hj hi (Ne.symm hn)
  rw [hj'] at hi'
  exact nxt_twice hx i hi'.symm

def covered (s : Str X A) : Prop := ∃ i, hit (line i) s

abbrev Cells (X A : ℕ) [NeZero A] := Fin X ⊕ {s : Str X A // ¬covered s}

def cell : Cells X A → Box X A
  | .inl i => line i
  | .inr s => ⟨s.val, Finset.univ⟩

lemma single_hit {s : Str X A} {t : {r : Str X A // ¬covered r}}
    (h : hit (cell (.inr t)) s) : s = t.val := by
  ext i
  exact congrArg Fin.val (h i (Finset.mem_univ _))

lemma cell_unique (hx : 3 ≤ X) (ha : 2 ≤ A) {s : Str X A} {y z : Cells X A}
    (hy : hit (cell y) s) (hz : hit (cell z) s) : y = z := by
  cases y with
  | inl i =>
    cases z with
    | inl j => exact congrArg _ (line_unique hx ha hy hz)
    | inr t =>
      have e := single_hit hz
      subst s
      exact (t.property ⟨i, hy⟩).elim
  | inr t =>
    have e := single_hit hy
    subst s
    cases z with
    | inl j => exact (t.property ⟨j, hz⟩).elim
    | inr u => exact congrArg _ (Subtype.ext (single_hit hz))

lemma cell_exists (s : Str X A) : ∃ y : Cells X A, hit (cell y) s := by
  by_cases h : covered s
  · obtain ⟨i, hi⟩ := h
    exact ⟨.inl i, hi⟩
  · exact ⟨.inr ⟨s, h⟩, fun _ _ => rfl⟩

lemma cell_fixed (hx : 3 ≤ X) (y : Cells X A) : (cell y).fixed.Nonempty := by
  cases y with
  | inl i => exact ⟨i, (mem_line _ _).mpr (nxt_ne hx i).symm⟩
  | inr _ => exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩


def linePoint (p : Fin X × Fin A) : {s : Str X A // covered s} :=
  ⟨update (mark p.1) (nxt p.1) p.2, p.1, line_hit p.1 p.2⟩

lemma linePoint_bij (hx : 3 ≤ X) (ha : 2 ≤ A) :
    Bijective (linePoint (X := X) (A := A)) := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    have e : update (mark i) (nxt i) a = update (mark j) (nxt j) b :=
      congrArg Subtype.val he
    have hj := line_hit j b
    rw [← e] at hj
    have hij := line_unique hx ha (line_hit i a) hj
    subst j
    have hab := congrFun e (nxt i)
    simp only [update_self] at hab
    rw [hab]
  · rintro ⟨s, i, hi⟩
    refine ⟨⟨i, s (nxt i)⟩, Subtype.ext ?_⟩
    change update (mark i) (nxt i) (s (nxt i)) = s
    funext j
    by_cases h : j = nxt i
    · simp [h]
    · rw [update_of_ne h]
      exact (hi j ((mem_line _ _).mpr h)).symm

open scoped Classical

lemma cells_card (hx : 3 ≤ X) (ha : 2 ≤ A) :
    Fintype.card (Cells X A) = A^X - X*(A-1) := by
  have hc := Fintype.card_congr (Equiv.ofBijective _ (linePoint_bij hx ha))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
  have hl := Fintype.card_subtype_le (covered (X := X) (A := A))
  rw [← hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hl
  have hh : X ≤ X * A := Nat.le_mul_of_pos_right X (by omega)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, ← hc,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.mul_sub, Nat.mul_one]
  omega

def m (y : Cells X A) (s : Str X A) := min 0 (form (cell y) s)

lemma m_hit (hx : 3 ≤ X) (ha : 2 ≤ A) {s : Str X A} {y : Cells X A}
    (hy : hit (cell y) s) (z : Cells X A) :
    m z s = if z = y then -1 else 0 := by
  unfold m
  by_cases he : z = y
  · subst z
    rw [form_hit _ _ hy]
    norm_num
  · have hz : ¬hit (cell z) s := fun hh => he (cell_unique hx ha hh hy)
    rw [if_neg he]
    exact min_eq_left (form_miss _ _ hz)

lemma sat_cells (hx : 3 ≤ X) (ha : 2 ≤ A) (s : Str X A) :
    1 + ∑ y : Cells X A, m y s = 0 := by
  obtain ⟨y, hy⟩ := cell_exists s
  simp_rw [m_hit hx ha hy]
  simp

lemma sum_on (hx : 3 ≤ X) (ha : 2 ≤ A) (c : Cells X A → ℝ)
    {s : Str X A} {y : Cells X A} (hy : hit (cell y) s) :
    ∑ z, c z * m z s = -c y := by
  simp_rw [m_hit hx ha hy]
  simp [mul_ite]

lemma rigid_cells (hx : 3 ≤ X) (ha : 2 ≤ A) (c : Cells X A → ℝ)
    (hf : Aff (fun s => ∑ y, c y * m y s)) (i j : Cells X A) : c i = c j := by
  let f := fun s => ∑ y, c y * m y s
  obtain ⟨d, h, hh⟩ := hf
  change ∀ s, f s = d + ∑ k, h k (s k) at hh
  have he (k : Fin X) (a : Fin A) : h k a = h k 0 := by
    obtain ⟨p, hp⟩ := Finite.injective_iff_surjective.mp nxt_inj k
    subst k
    have eq (z : Fin A) : f (update (mark p) (nxt p) z) = -c (.inl p) :=
      sum_on hx ha c (y := .inl p) (line_hit p z)
    have h1 := change_aff hh (mark p) (nxt p) a
    have h2 := change_aff hh (mark p) (nxt p) 0
    rw [eq] at h1 h2
    linarith
  have ef (s t : Str X A) : f s = f t := by
    rw [hh, hh]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => (he k (s k)).trans (he k (t k)).symm)
  have hi : f (cell i).center = -c i := sum_on hx ha c (y := i) (hit_self _)
  have hj : f (cell j).center = -c j := sum_on hx ha c (y := j) (hit_self _)
  linarith [ef (cell i).center (cell j).center]


-- Only the first two lines and the singleton at zero have nonzero Bob effects.
def star (hx : 3 ≤ X) (ha : 2 ≤ A) : Cells X A :=
  .inr ⟨sZero, by
    rintro ⟨i, hi⟩
    exact one_ne_zero_fin ha (line_mark hx hi).symm⟩

section
variable [NeZero X]

lemma first_eq : (sFirst : Str X A) = mark 0 := by
  funext i
  by_cases hi : i = 0
  · simp [sFirst, mark, hi]
  · simp [sFirst, mark, hi, sZero]

lemma second_eq : (sSecond : Str X A) = mark 1 := by
  funext i
  by_cases hi : i = 1
  · simp [sSecond, mark, hi]
  · simp [sSecond, mark, hi, sZero]

end

lemma form_mark (b : Box X A) (i : Fin X) :
    form b (mark i) = form b sZero + cost b i 1 - cost b i 0 := by
  have h := change_form b sZero i 1
  change form b (mark i) - form b sZero = cost b i 1 - cost b i 0 at h
  linarith

lemma form_line_center (i : Fin X) : form (line i) (mark i : Str X A) = -1 :=
  form_hit _ _ (hit_self (line i))

lemma form_line_zero (hx : 3 ≤ X) (ha : 2 ≤ A) (i : Fin X) :
    form (line i) (sZero : Str X A) = 0 := by
  have h := form_line_center (A := A) i
  rw [form_mark] at h
  simp [cost, line, mark, (nxt_ne hx i).symm, (one_ne_zero_fin ha).symm] at h
  exact h

variable [NeZero X]

lemma val_all (hx : 3 ≤ X) (ha : 2 ≤ A) :
    ev .all (form (line (0 : Fin X) : Box X A)) = -1/2 := by
  simp only [ev, first_eq, second_eq, form_line_center]
  simp only [form_mark, form_line_zero hx ha]
  norm_num [cost, line, nxt_zero hx]

lemma val_minus (hx : 3 ≤ X) (ha : 2 ≤ A) :
    ev .minus (form (line (1 : Fin X) : Box X A)) = -7/20 := by
  have h0 : (0 : Fin X) ≠ nxt 1 := by
    have h := nxt_twice hx 0
    rw [nxt_zero hx] at h
    exact h.symm
  have h1 : (0 : Fin X) ≠ 1 := (one_ne_zero_fin (X := X) (by omega)).symm
  simp only [ev, first_eq, second_eq, form_line_center]
  simp only [form_mark, form_line_zero hx ha]
  norm_num [cost, line, h0, mark, update_of_ne h1, sZero, one_ne_zero_fin ha]

lemma val_plus (hx : 3 ≤ X) (ha : 2 ≤ A) :
    ev .plus (form (cell (star hx ha))) = -7/20 := by
  have h : form (cell (star hx ha)) sZero = -1 :=
    form_hit _ _ (hit_self (cell (star hx ha)))
  have hk (i : Fin X) : form (cell (star hx ha)) (mark i) = 0 :=
    form_tie _ i (Finset.mem_univ _) 1 (one_ne_zero_fin ha)
  norm_num [ev, first_eq, second_eq, h, hk]

def effect (hx : 3 ≤ X) (ha : 2 ≤ A) (y : Cells X A) : Eff :=
  if y = .inl 0 then .all else
  if y = .inl 1 then .minus else
  if y = star hx ha then .plus else .off

lemma viol_cells (hx : 3 ≤ X) (ha : 2 ≤ A) :
    ev .all (fun _ : Str X A => 1) +
    ∑ y : Cells X A, ev (effect hx ha y) (form (cell y)) < 0 := by
  have h1 : (0 : Fin X) ≠ 1 := (one_ne_zero_fin (X := X) (by omega)).symm
  have he (y : Cells X A) : ev (effect hx ha y) (form (cell y)) =
      (if y = .inl 0 then (-1/2 : ℝ) else 0) +
      (if y = .inl 1 then (-7/20 : ℝ) else 0) +
      (if y = star hx ha then (-7/20 : ℝ) else 0) := by
    by_cases h : y = .inl 0
    · subst y
      simpa [effect, h1, star, cell] using val_all hx ha
    by_cases k : y = .inl 1
    · subst y
      simpa [effect, h, star, cell] using val_minus hx ha
    by_cases l : y = star hx ha
    · subst y
      simpa [effect, h, k] using val_plus hx ha
    · simp [effect, h, k, l, ev]
  simp_rw [he]
  norm_num [Finset.sum_add_distrib, ev]

end

end Bell.Many

namespace Bell

open Many

theorem many {X A : ℕ} [NeZero X] [NeZero A] (hx : 3 ≤ X) (ha : 2 ≤ A) :
    ∃ (Y : Type) (_ : Fintype Y), Nonempty (Data X A Y) := by
  classical
  refine ⟨Cells X A, inferInstance, ⟨{
    ell := fun y => form (cell y)
    g := fun _ => 1
    n := effect hx ha
    card := cells_card hx ha
    affEll := fun y => ⟨-1, cost (cell y), fun _ => rfl⟩
    affG := ⟨1, fun _ _ => 0, by simp⟩
    sat := sat_cells hx ha
    tie := fun y => tie_box (cell y) (cell_fixed hx y) ha
    rigid := rigid_cells hx ha
    viol := viol_cells hx ha
  }⟩⟩

end Bell

end

/-! ## The number of settings and their indexing -/

noncomputable section
namespace Bell

theorem bound {X A : ℕ} (hx : 2 ≤ X) (ha : 2 ≤ A) :
    2 ≤ A^X - X*(A-1) := by
  apply Nat.le_sub_of_add_le
  induction X, hx using Nat.le_induction with
  | base =>
    rw [pow_two]
    exact le_trans (show 2 + 2*(A-1) ≤ 2*A by omega) (Nat.mul_le_mul_right A ha)
  | succ n _ ih =>
    have h := Nat.mul_le_mul_right (A-1) (Nat.one_le_pow n A (by omega))
    rw [Nat.one_mul, Nat.mul_sub, Nat.mul_one] at h
    rw [pow_succ, Nat.succ_mul]
    omega

-- Reindex the constructed cells by Bob's standard list of settings.
theorem transport {X A : ℕ} [NeZero X] [NeZero A] {Y : Type} [Fintype Y]
    (D : Data X A Y) : Nonempty (Data X A (Fin (A^X - X*(A-1)))) := by
  let e := Fintype.equivFinOfCardEq D.card
  have hs (f : Y → ℝ) : ∑ i, f (e.symm i) = ∑ y, f y :=
    Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  refine ⟨{
    ell := fun i => D.ell (e.symm i)
    g := D.g
    n := fun i => D.n (e.symm i)
    card := Fintype.card_fin _
    affEll := fun i => D.affEll (e.symm i)
    affG := D.affG
    sat := ?_
    tie := fun i => D.tie (e.symm i)
    rigid := ?_
    viol := ?_
  }⟩
  · intro s
    simpa only [← hs] using D.sat s
  · intro c hc i j
    have h : Aff (fun s => ∑ y, c (e y) * min 0 (D.ell y s)) := by
      simpa only [← hs, Equiv.apply_symm_apply] using hc
    simpa only [Equiv.apply_symm_apply] using
      D.rigid (fun y => c (e y)) h (e.symm i) (e.symm j)
  · simpa only [← hs] using D.viol

end Bell

end

/-! ## Signed representations after each deletion via linear duality -/

noncomputable section
namespace Bell
open Finset

variable {X A : ℕ} [NeZero X] [NeZero A] {Y : Type} [Fintype Y] [DecidableEq Y]
variable (D : Data X A Y)

/-- A strategy on the supporting hyperplane. -/
def Hits (s : Str X A) (r : Y → Bool) : Prop :=
  ∀ y, (if r y then D.ell y s else 0) = min 0 (D.ell y s)

abbrev Tight := {p : Str X A × (Y → Bool) // Hits D p.1 p.2}
def pick (s : Str X A) (y : Y) : Bool := decide (D.ell y s < 0)
omit [DecidableEq Y] in
lemma pick_hits (s : Str X A) : Hits D s (pick D s) := by
  intro y
  simp only [pick, decide_eq_true_eq]
  split <;> simp [min_def] <;> intro <;> linarith

instance : Nonempty (Tight D) := ⟨⟨(sZero, pick D sZero), pick_hits D sZero⟩⟩

lemma kill (h : Str X A → ℝ) (k : Y → Str X A → ℝ)
    (ah : Aff h) (ak : ∀ y, Aff (k y)) (d : Y) (hd : ∀ s, k d s = 0)
    (ann : ∀ s r, Hits D s r → h s + ∑ y, (if r y then k y s else 0) = 0) :
    (∀ s, h s = 0) ∧ (∀ y s, k y s = 0) := by
  have ties (y : Y) (s : Str X A) (he : D.ell y s = 0) : k y s = 0 := by
    let r := pick D s
    have hr : r y = false := by simp [r, pick, he]
    have ht : Hits D s (Function.update r y true) := by
      intro z
      by_cases hz : z = y
      · subst z; simp [he]
      · rw [Function.update_of_ne hz]
        exact pick_hits D s z
    have e := ann s _ ht
    have e' := ann s r (pick_hits D s)
    rw [← add_sum_erase _ _ (mem_univ y)] at e e'
    have es : (∑ z ∈ univ.erase y, if Function.update r y true z then k z s else 0) =
        ∑ z ∈ univ.erase y, if r z then k z s else 0 := by
      apply sum_congr rfl
      intro z hz
      rw [Function.update_of_ne (mem_erase.mp hz).1]
    rw [es, Function.update_self, if_pos rfl] at e
    rw [hr, if_neg Bool.false_ne_true] at e'
    linarith
  have coeff (y : Y) : ∃ c : ℝ, (∀ s, k y s = c * D.ell y s) ∧ (y = d → c = 0) := by
    by_cases hy : y = d
    · subst y
      exact ⟨0, by simp [hd], fun _ => rfl⟩
    obtain ⟨c, hc⟩ := D.tie y _ (ak y) (ties y)
    exact ⟨c, hc, fun e => (hy e).elim⟩
  choose c hc hz using coeff
  have ident (s : Str X A) : h s + ∑ y, c y * min 0 (D.ell y s) = 0 := by
    convert ann s _ (pick_hits D s) using 2
    apply sum_congr rfl
    intro y _
    rw [← pick_hits D s y, hc]
    split <;> simp
  have aff : Aff (fun s => ∑ y, c y * min 0 (D.ell y s)) := by
    obtain ⟨b, a, ha⟩ := ah
    refine ⟨-b, fun i j => -a i j, fun s => ?_⟩
    dsimp only
    rw [sum_neg_distrib]
    linarith [ident s, ha s]
  have z (y) : c y = 0 := (D.rigid c aff y d).trans (hz d rfl)
  exact ⟨fun s => by simpa [z] using ident s, fun y s => by rw [hc, z, zero_mul]⟩

abbrev Coo (X A : ℕ) := Option (Fin X × Fin A)
abbrev Vec (X A : ℕ) (Y : Type) := Option Y → Coo X A → ℝ

def feat (s : Str X A) : Coo X A → ℝ
  | none => 1
  | some (x,a) => ind x a s

def block (d : Y) (j : Option Y) (s : Str X A) : Vec X A Y :=
  fun k i => if k = j ∧ j ≠ some d then feat s i else 0

omit [Fintype Y] [NeZero X] [NeZero A] in
lemma aff_block (d : Y) (j : Option Y) (L : Vec X A Y →ₗ[ℝ] ℝ) :
    Aff (fun s => L (block d j s)) := by
  let v : Coo X A → Vec X A Y := fun i k z =>
    if k = j ∧ j ≠ some d then (if z = i then 1 else 0) else 0
  refine ⟨L (v none), fun x a => L (v (some (x,a))), fun s => ?_⟩
  dsimp only
  rw [← map_sum, ← map_add]
  congr 1
  funext k i
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  by_cases e : k = j ∧ j ≠ some d
  · cases i with
    | none => simp [block, v, e, feat]
    | some i =>
      rcases i with ⟨x,a⟩
      rw [sum_eq_single x]
      · simp [block, v, e, feat, ind, eq_comm]
      · intro z _ hz
        simp [v, Ne.symm hz]
      · simp
  · simp [block, v, e]

def strat (d : Y) (s : Str X A) (r : Y → Bool) : Vec X A Y :=
  block d none s + ∑ y, if r y then block d (some y) s else 0

def qv (d : Y) (n : Y → Eff) : Vec X A Y :=
  fun j i => if j = some d then 0 else ev (j.elim .all n) (fun s => feat s i)

omit [Fintype Y] in
lemma eval_mem (d : Y) (L : Vec X A Y →ₗ[ℝ] ℝ)
    (hl : ∀ j (s : Str X A), L (block d j s) = 0)
    (j : Option Y) (e : Eff) :
    L (fun k i => ev e (fun s => block d j s k i)) = 0 := by
  have comb (a b c : ℝ) :
      L (fun k i => a * block d j (sZero : Str X A) k i +
        b * block d j sFirst k i + c * block d j sSecond k i) = 0 := by
    change L (a • block d j sZero + b • block d j sFirst + c • block d j sSecond) = 0
    simp [map_add, map_smul, hl]
  cases e
  · exact map_zero L
  · convert comb 0 (1/2) (1/2) using 2
    funext k i; simp [ev]; ring
  · convert comb (7/20) (2/20) (1/20) using 2
    funext k i; simp [ev]; ring
  · convert comb (-1/20) (2/20) (9/20) using 2
    funext k i; simp [ev]; ring
  · convert comb (1/20) (8/20) (1/20) using 2
    funext k i; simp [ev]; ring

lemma qv_kill (d : Y) (n : Y → Eff) (L : Vec X A Y →ₗ[ℝ] ℝ)
    (hl : ∀ j (s : Str X A), L (block d j s) = 0) : L (qv d n) = 0 := by
  have dec : qv (X:=X) (A:=A) d n =
      ∑ j : Option Y, fun k i => ev (j.elim .all n) (fun s => block d j s k i) := by
    funext k i
    rw [Finset.sum_apply, Finset.sum_apply, sum_eq_single k]
    · by_cases h : k = some d
      · simp [qv, block, h]
        cases n d <;> norm_num [ev]
      · simp [qv, block, h]
    · intro j _ hj
      cases j.elim Eff.all n <;> norm_num [block, Ne.symm hj, ev]
    · simp
  rw [dec, map_sum]
  exact sum_eq_zero fun j _ => eval_mem d L hl j _

open scoped Classical in
theorem expansion (d : Y) :
    ∃ c : Tight D → ℝ, ∑ t, c t • strat d t.val.1 t.val.2 = qv d D.n := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  by_contra h
  obtain ⟨L, hn, hs⟩ := Submodule.exists_le_ker_of_notMem h
  apply hn
  have ha (s : Str X A) (r : Y → Bool) (hr : Hits D s r) :
      L (block d none s) + ∑ y, (if r y then L (block d (some y) s) else 0) = 0 := by
    have z : L (strat d s r) = 0 :=
      hs (Submodule.subset_span (Set.mem_range_self (f := fun t : Tight D =>
        strat d t.val.1 t.val.2) ⟨(s,r),hr⟩))
    simpa [strat, map_sum, apply_ite L] using z
  have hd (s : Str X A) : L (block d (some d) s) = 0 := by
    have z : block d (some d) s = 0 := by ext; simp [block]
    rw [z, map_zero]
  obtain ⟨hu,hv⟩ := kill D _ _ (aff_block d none L) (fun y => aff_block d (some y) L) d hd ha
  apply qv_kill d D.n L
  rintro (_|y)
  · exact hu
  · exact hv y

end Bell

end

/-! ## One mixture yielding a local model for every deletion -/

noncomputable section
namespace Bell

open Finset
open scoped Classical

variable {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
variable {Y : Type} [Fintype Y] [DecidableEq Y] (D : Data X A Y)

def alice (t : Tight D) : Str X A := t.val.1
def bob (t : Tight D) (y : Y) : Fin B := if t.val.2 y then 1 else 0

lemma one_ne {B : ℕ} [NeZero B] (hb : 2 ≤ B) : (1 : Fin B) ≠ 0 := by
  intro h
  have hh : 1 % B = 0 := congrArg Fin.val h
  rw [Nat.mod_eq_of_lt hb] at hh
  contradiction

omit [DecidableEq Y] in
lemma hits_bob (hb : 2 ≤ B) (t : Tight D) (y : Y) :
    (if bob (B:=B) D t y = 1 then D.ell y (alice D t) else 0) =
      min 0 (D.ell y (alice D t)) := by
  simpa [bob, alice, Ne.symm (one_ne hb)] using t.property y

omit [NeZero X] [NeZero A] in
lemma strat_none (d : Y) (s : Str X A) (r : Y → Bool) (i : Coo X A) :
    strat d s r none i = feat s i := by
  simp only [strat, Pi.add_apply, Finset.sum_apply]
  rw [sum_eq_zero]
  · simp [block]
  · intro y _
    split <;> simp [block]

omit [NeZero X] [NeZero A] in
lemma strat_some (d y : Y) (hy : y ≠ d) (s : Str X A) (r : Y → Bool) (i : Coo X A) :
    strat d s r (some y) i = if r y then feat s i else 0 := by
  simp only [strat, Pi.add_apply, Finset.sum_apply]
  rw [sum_eq_single y]
  · split <;> simp [block, hy]
  · intro z _ hz
    split <;> simp [block, Ne.symm hz]
  · simp

lemma represent (hb : 2 ≤ B) (d : Y) :
    ∃ c : Tight D → ℝ, (∑ t, c t) = 1 ∧
      ∀ x y a (b : Fin B), y ≠ d →
        (∑ t, c t * det (alice D t) (bob D t) x y a b) = qubit D.n x y a b := by
  obtain ⟨c, hc⟩ := expansion D d
  have coord (j : Option Y) (i : Coo X A) := congrFun (congrFun hc j) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at coord
  refine ⟨c, ?_, ?_⟩
  · simpa [strat_none, qv, feat, ev] using coord none none
  intro x y a b hy
  have al : ∑ t, c t * ind x a (alice D t) = ev .all (ind x a) := by
    simpa [strat_none, qv, feat, alice] using coord none (some (x,a))
  have on : ∑ t, c t * (if t.val.2 y then ind x a (alice D t) else 0) =
      ev (D.n y) (ind x a) := by
    simpa [strat_some d y hy, qv, feat, alice, hy] using coord (some y) (some (x,a))
  unfold qubit
  split
  · next h =>
      subst b
      rw [← on]
      apply sum_congr rfl
      intro t _
      cases e : t.val.2 y <;> simp [det, bob, e, Ne.symm (one_ne hb)]
  · next h =>
      split
      · next h0 =>
          subst b
          rw [← al, ← on, ← sum_sub_distrib]
          apply sum_congr rfl
          intro t _
          cases e : t.val.2 y <;> simp [det, bob, e, one_ne hb]
      · next h0 =>
          apply sum_eq_zero
          intro t _
          cases e : t.val.2 y <;> simp [det, bob, e, Ne.symm h, Ne.symm h0]

/-- Pay for all negative coefficients at once, then normalize. -/
theorem weights {T Z : Type} [Fintype T] [Fintype Z] (c : Z → T → ℝ) :
    ∃ (w : T → ℝ) (η : ℝ), (∀ t, 0 ≤ w t) ∧ 0 < η ∧ (∑ t, w t) + η = 1 ∧
      ∀ d t, 0 ≤ w t + η * c d t := by
  let r : T → ℝ := fun t => ∑ d, |c d t|
  have hr (t) : 0 ≤ r t := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ ∑ t, r t := sum_nonneg fun t _ => hr t
  let η : ℝ := (1 + ∑ t, r t)⁻¹
  have hη : 0 < η := inv_pos.mpr (by linarith)
  refine ⟨fun t => η * r t, η, fun t => mul_nonneg hη.le (hr t), hη, ?_, ?_⟩
  · rw [← mul_sum, add_comm, ← mul_one η, mul_assoc, one_mul, ← mul_add]
    exact inv_mul_cancel₀ (by linarith : 1 + ∑ t, r t ≠ 0)
  · intro d t
    rw [← mul_add]
    apply mul_nonneg hη.le
    have h : |c d t| ≤ r t := single_le_sum (f := fun z => |c z t|)
      (fun _ _ => abs_nonneg _) (mem_univ d)
    linarith [neg_le_abs (c d t)]

theorem combine (hb : 2 ≤ B) :
    ∃ (w : Tight D → ℝ) (η : ℝ), (∀ t, 0 ≤ w t) ∧ 0 < η ∧ (∑ t, w t) + η = 1 ∧
    ∀ d : Y, ∃ v : Tight D → ℝ, (∀ t, 0 ≤ v t) ∧ (∑ t, v t) = 1 ∧
    ∀ x y a (b : Fin B), y ≠ d →
      mix (alice D) (bob D) w η D.n x y a b =
        ∑ t, v t * det (alice D t) (bob D t) x y a b := by
  choose c hc hp using represent D hb
  obtain ⟨w, η, hw, he, ht, hv⟩ := weights c
  refine ⟨w, η, hw, he, ht, fun d => ⟨fun t => w t + η * c d t, hv d, ?_, ?_⟩⟩
  · rw [sum_add_distrib, ← mul_sum, hc, mul_one, ht]
  · intro x y a b hy
    unfold mix
    rw [← hp d x y a b hy, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rw [add_mul, mul_assoc]

end Bell

end

/-! ## The full behavior has no local model -/

noncomputable section
namespace Bell
namespace Statistics

variable {X A B : ℕ} {Y T U : Type} [Fintype T] [Fintype U]

def weighted (s : T → Str X A) (w : T → ℝ) : (Str X A → ℝ) →ₗ[ℝ] ℝ :=
  ∑ t, w t • LinearMap.proj (s t)

theorem weighted_apply (s : T → Str X A) (w : T → ℝ) (z : Str X A → ℝ) :
    weighted s w z = ∑ t, w t * z (s t) := by
  simp [weighted, LinearMap.sum_apply]

theorem sum_det (s : T → Str X A) (r : T → Y → Fin B) (w : T → ℝ)
    (x : Fin X) (y : Y) (a : Fin A) :
    (∑ b, ∑ t, w t * det (s t) (r t) x y a b) = ∑ t, w t * ind x a (s t) := by
  rw [Finset.sum_comm]
  simp [det]

variable [NeZero X] [NeZero A]

def evL (n : Eff) : (Str X A → ℝ) →ₗ[ℝ] ℝ where
  toFun := ev n
  map_add' := by
    intro f g
    cases n <;> simp [ev] <;> ring
  map_smul' := by
    intro x f
    cases n <;> simp [ev] <;> ring

omit [NeZero A] in
/-- The one-setting indicators linearly generate every additive statistic. -/
theorem lift_aff (L M : (Str X A → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ x a, L (ind x a) = M (ind x a)) (z : Str X A → ℝ) (hz : Aff z) :
    L z = M z := by
  obtain ⟨c, k, H⟩ := hz
  have he : z = (∑ a, c • ind 0 a) + ∑ x, ∑ a, k x a • ind x a := by
    funext s
    simp [H, Finset.sum_apply, ind, mul_ite]
  rw [he]
  simp only [map_add, map_sum, map_smul, h]

theorem lift_mixture (s : T → Str X A) (w : T → ℝ) (η : ℝ) (n : Eff)
    (f : U → Str X A) (v : U → ℝ)
    (h : ∀ x a, (∑ t, w t * ind x a (s t)) + η * ev n (ind x a) =
      ∑ u, v u * ind x a (f u)) (z : Str X A → ℝ) (hz : Aff z) :
    (∑ t, w t * z (s t)) + η * ev n z = ∑ u, v u * z (f u) := by
  let L : (Str X A → ℝ) →ₗ[ℝ] ℝ := weighted s w + η • evL n
  have hl : ∀ x a, L (ind x a) = weighted f v (ind x a) := by
    intro x a
    simpa [L, weighted_apply, evL] using h x a
  simpa [L, weighted_apply, evL] using lift_aff _ _ hl z hz

variable [NeZero B]

theorem sum_qubit (hb : 2 ≤ B) (n : Y → Eff) (x : Fin X) (y : Y) (a : Fin A) :
    (∑ b : Fin B, qubit n x y a b) = ev .all (ind x a) := by
  have h1 : (1 : Fin B) ≠ 0 := by
    apply Fin.ne_of_val_ne
    rw [Fin.val_one', Nat.mod_eq_of_lt hb]
    simp
  have he (b : Fin B) : qubit n x y a b =
      (if b = 1 then ev (n y) (ind x a) else 0) +
      (if b = 0 then ev .all (ind x a) - ev (n y) (ind x a) else 0) := by
    by_cases h : b = 1 <;> simp [h, h1, qubit]
  simp [he, Finset.sum_add_distrib]

variable [Fintype Y]

theorem sum_score (D : Data X A Y) (s : T → Str X A) (r : T → Y → Fin B) (w : T → ℝ) :
    (∑ t, w t * D.g (s t)) +
      (∑ y, ∑ t, w t * (if r t y = 1 then D.ell y (s t) else 0)) =
    ∑ t, w t * (D.g (s t) + ∑ y, (if r t y = 1 then D.ell y (s t) else 0)) := by
  rw [Finset.sum_comm]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]

end Statistics

open Statistics in
/-- A deterministic mixture cannot explain the negative Bell expression. -/
theorem violation {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B]
    {Y T : Type} [Fintype Y] [Nonempty Y] [Fintype T] (D : Data X A Y) (hb : 2 ≤ B)
    (s : T → Str X A) (r : T → Y → Fin B) (w : T → ℝ) (η : ℝ) (he : 0 < η)
    (hs : ∀ t y, (if r t y = 1 then D.ell y (s t) else 0) = min 0 (D.ell y (s t)))
    {U : Type} [Fintype U] (f : U → Str X A) (g : U → Y → Fin B) (v : U → ℝ)
    (hv : ∀ u, 0 ≤ v u)
    (h : ∀ x y a b, mix s r w η D.n x y a b = ∑ u, v u * det (f u) (g u) x y a b) :
    False := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hG : (∑ t, w t * D.g (s t)) + η * ev .all D.g = ∑ u, v u * D.g (f u) := by
    apply lift_mixture s w η .all f v _ D.g D.affG
    intro x a
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin B)) = Finset.univ)
      (fun b _ => h x y₀ a b)
    change (∑ b, ((∑ t, w t * det (s t) (r t) x y₀ a b) + η * qubit D.n x y₀ a b)) = _ at hsum
    rw [Finset.sum_add_distrib, sum_det, ← Finset.mul_sum, sum_qubit hb, sum_det] at hsum
    exact hsum
  have hE (y : Y) :
      (∑ t, w t * (if r t y = 1 then D.ell y (s t) else 0)) + η * ev (D.n y) (D.ell y) =
        ∑ u, v u * (if g u y = 1 then D.ell y (f u) else 0) := by
    have hp : ∀ x a, (∑ t, (if r t y = 1 then w t else 0) * ind x a (s t)) +
        η * ev (D.n y) (ind x a) = ∑ u, (if g u y = 1 then v u else 0) * ind x a (f u) := by
      intro x a
      simpa [mix, det, qubit, mul_ite, ite_mul] using h x y a 1
    simpa [mul_ite, ite_mul] using lift_mixture s _ η (D.n y) f _ hp _ (D.affEll y)
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset Y) = Finset.univ) (fun y _ => hE y)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hl := congrArg₂ (· + ·) hG hsum
  rw [add_add_add_comm, sum_score D s r w, sum_score D f g v, ← mul_add] at hl
  simp only [hs, D.sat, mul_zero, Finset.sum_const_zero, zero_add] at hl
  have hneg := mul_neg_of_pos_of_neg he D.viol
  rw [hl] at hneg
  apply (not_lt_of_ge _ hneg)
  refine Finset.sum_nonneg fun u _ => mul_nonneg (hv u) ?_
  refine (D.sat (f u)).symm.le.trans ?_
  refine add_le_add le_rfl (Finset.sum_le_sum fun y _ => ?_)
  split
  · exact min_le_right _ _
  · exact min_le_left _ _

end Bell

end

/-! ## Explicit complex matrices for the direct sum and the entangled pair -/

noncomputable section

namespace Bell
open scoped ComplexOrder Kronecker
namespace Q
open Matrix

abbrev Mat (D : Type) := Matrix D D ℂ
abbrev Qubit := Mat (Fin 2)

variable {D : Type} [Fintype D]

def Proj (M : Mat D) : Prop := Mᴴ = M ∧ M * M = M

lemma Proj.psd {M : Mat D} (h : Proj M) : M.PosSemidef := by
  simpa only [h.1, h.2] using posSemidef_self_mul_conjTranspose M

lemma projZero : Proj (0 : Mat D) := by simp [Proj]
lemma projOne [DecidableEq D] : Proj (1 : Mat D) := by simp [Proj]

lemma Proj.compl [DecidableEq D] {M : Mat D} (h : Proj M) : Proj (1 - M) := by
  simp [Proj, sub_mul, mul_sub, h.1, h.2]

-- Alice projects onto (1,0) and (1,1). Bob projects onto (2,1) and (2,-1).
def z : Qubit := !![1, 0; 0, 0]
def u : Qubit := !![1/2, 1/2; 1/2, 1/2]
def plus : Qubit := !![4/5, 2/5; 2/5, 1/5]
def minus : Qubit := !![4/5, -2/5; -2/5, 1/5]

lemma projZ : Proj z := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [z, mul_apply, Fin.sum_univ_two]
lemma projU : Proj u := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [u, mul_apply, Fin.sum_univ_two]
lemma projPlus : Proj plus := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [plus, mul_apply, Fin.sum_univ_two]
lemma projMinus : Proj minus := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [minus, mul_apply, Fin.sum_univ_two]

variable {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B] {Y : Type}

def ma (x : Fin X) : Qubit := if x = 0 then z else if x = 1 then u else 1
def nb : Eff → Qubit
| .off => 0
| .all => 1
| .plus => plus
| .minus => minus
| .comp => 1 - minus

lemma projMa (x : Fin X) : Proj (ma x) := by
  unfold ma
  split
  · exact projZ
  split
  · exact projU
  exact projOne

lemma projNb (e : Eff) : Proj (nb e) := by
  cases e
  · exact projZero
  · exact projOne
  · exact projPlus
  · exact projMinus
  · exact projMinus.compl

/-- Use a projector and its complement on the selected outcomes. Unused effects vanish. -/
def measured {k : ℕ} (i j : Fin k) (M : Qubit) (a : Fin k) : Qubit :=
  if a = i then M else if a = j then 1 - M else 0

lemma projMeasured {k : ℕ} (i j : Fin k) {M : Qubit} (h : Proj M) (a : Fin k) :
    Proj (measured i j M a) := by
  unfold measured
  split
  · exact h
  split
  · exact h.compl
  exact projZero

lemma sumMeasured {k : ℕ} (i j : Fin k) (h : i ≠ j) (M : Qubit) :
    ∑ a, measured i j M a = 1 := by
  have H : ∀ a, measured i j M a =
      (if a = i then M else 0) + (if a = j then 1 - M else 0) := by
    intro a
    by_cases ha : a = i <;> simp [measured, ha, h]
  simp [H, Finset.sum_add_distrib]

lemma ne01 {k : ℕ} [NeZero k] (h : 2 ≤ k) : (0 : Fin k) ≠ 1 := by
  apply Fin.ne_of_val_ne
  simp [Nat.mod_eq_of_lt (show 1 < k from h)]

/-- Expectation of a tensor product in the normalized state (|00⟩ + |11⟩)/√2. -/
def expQ (M N : Qubit) : ℂ :=
  (M 0 0 * N 0 0 + M 1 0 * N 1 0 + (M 0 1 * N 0 1 + M 1 1 * N 1 1)) / 2

lemma expSub (M N : Qubit) : expQ M (1 - N) = expQ M 1 - expQ M N := by
  simp only [expQ, Matrix.sub_apply]
  ring

-- The finite case split verifies the probabilities for every setting and outcome.
set_option maxHeartbeats 2500000 in
lemma ev_eq (hx : 2 ≤ X) (ha : 2 ≤ A) (x : Fin X) (a : Fin A) (e : Eff) :
    (ev e (ind x a) : ℂ) = expQ (measured 0 1 (ma x) a) (nb e) := by
  have hx' := ne01 hx
  have ha' := ne01 ha
  rcases eq_or_ne x 0 with rfl|h0
  · rcases eq_or_ne a 0 with rfl|a0
    · cases e <;> norm_num [ev, ind, sZero, sFirst, sSecond, hx', ha', ha'.symm,
        expQ, measured, ma, nb, z, plus, minus, Matrix.one_apply]
    rcases eq_or_ne a 1 with rfl|a1
    · cases e <;> norm_num [ev, ind, sZero, sFirst, sSecond, hx', ha', ha'.symm,
        expQ, measured, ma, nb, z, plus, minus, Matrix.one_apply]
    cases e <;> simp [ev, ind, sZero, sFirst, sSecond, hx', a0, a1, a0.symm, a1.symm, expQ, measured]
  rcases eq_or_ne x 1 with rfl|h1
  · rcases eq_or_ne a 0 with rfl|a0
    · cases e <;> norm_num [ev, ind, sZero, sFirst, sSecond, h0, ha', ha'.symm,
        expQ, measured, ma, nb, u, plus, minus, Matrix.one_apply]
    rcases eq_or_ne a 1 with rfl|a1
    · cases e <;> norm_num [ev, ind, sZero, sFirst, sSecond, h0, ha', ha'.symm,
        expQ, measured, ma, nb, u, plus, minus, Matrix.one_apply]
    cases e <;> simp [ev, ind, sZero, sFirst, sSecond, h0, a0, a1, a0.symm, a1.symm, expQ, measured]
  rcases eq_or_ne a 0 with rfl|a0
  · cases e <;> norm_num [ev, ind, sZero, sFirst, sSecond, h0, h1,
      expQ, measured, ma, nb, plus, minus, Matrix.one_apply]
  cases e <;> simp [ev, ind, sZero, sFirst, sSecond, h0, h1, a0, a0.symm, expQ, measured, ma]

lemma qubit_eq (hx : 2 ≤ X) (ha : 2 ≤ A) (n : Y → Eff)
    (x : Fin X) (y : Y) (a : Fin A) (b : Fin B) :
    (qubit n x y a b : ℂ) =
    expQ (measured 0 1 (ma x) a) (measured 1 0 (nb (n y)) b) := by
  by_cases hb : b = 1
  · simpa only [qubit, measured, if_pos hb] using ev_eq hx ha x a (n y)
  by_cases hb0 : b = 0
  · simp only [qubit, measured, if_neg hb, if_pos hb0, Complex.ofReal_sub, ev_eq hx ha,
      expSub, nb]
  simp [qubit, measured, hb, hb0, expQ]

variable {T : Type} [Fintype T] [DecidableEq T]

abbrev Side (T : Type) := T ⊕ Fin 2
abbrev Joint (T : Type) := Side T × Side T

/-- Each classical strategy has a basis vector. The last two basis vectors carry the qubit. -/
def liftM {k : ℕ} (f : T → Fin k) (M : Fin k → Qubit) (a : Fin k) : Mat (Side T) :=
  fromBlocks (diagonal fun t => if f t = a then 1 else 0) 0 0 (M a)

lemma projLift {k : ℕ} (f : T → Fin k) (M : Fin k → Qubit)
    (a : Fin k) (h : Proj (M a)) : Proj (liftM f M a) := by
  let d : T → ℂ := fun t => if f t = a then 1 else 0
  have hstar : (diagonal d)ᴴ = diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : f i = a <;> simp [d, hi]
    simp [hij, Ne.symm hij]
  have hsq : diagonal d * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext t
    by_cases ht : f t = a <;> simp [d, ht]
  change Proj (fromBlocks (diagonal d) 0 0 (M a))
  simp [Proj, fromBlocks_conjTranspose, fromBlocks_multiply, hstar, hsq, h.1, h.2]

omit [Fintype T] in
lemma sumLift {k : ℕ} (f : T → Fin k) (M : Fin k → Qubit) (h : ∑ a, M a = 1) :
    ∑ a, liftM f M a = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  rcases i with i|i <;> rcases j with j|j
  · by_cases hij : i = j
    · subst j
      simp [liftM]
    simp [liftM, hij]
  · simp [liftM]
  · simp [liftM]
  · simp only [liftM, fromBlocks_apply₂₂, ← Matrix.sum_apply, h, Matrix.one_apply, Sum.inr.injEq]

def ket (i : Side T) : Joint T := (i, i)

def e0 (T : Type) : Joint T := ket (.inr 0)
def e1 (T : Type) : Joint T := ket (.inr 1)

/-- The outer product of |00⟩ + |11⟩ with itself. This has trace two. -/
def pair (T : Type) [DecidableEq T] : Mat (Joint T) :=
    single (e0 T) (e0 T) 1 + single (e0 T) (e1 T) 1 +
    (single (e1 T) (e0 T) 1 + single (e1 T) (e1 T) 1)

lemma basisPSD (i : Joint T) : (single i i (1 : ℂ)).PosSemidef := by
  simpa only [Pi.star_single, star_one, ← single_eq_single_vecMulVec_single]
    using posSemidef_vecMulVec_self_star (Pi.single i (1 : ℂ))

lemma pairPSD : (pair T).PosSemidef := by
  have h := posSemidef_vecMulVec_self_star
    (Pi.single (e0 T) 1 + Pi.single (e1 T) 1 : Joint T → ℂ)
  rw [star_add, Pi.star_single, Pi.star_single, star_one, add_vecMulVec, vecMulVec_add,
    vecMulVec_add] at h
  simpa only [← single_eq_single_vecMulVec_single, pair] using h

/-- The two parties share the same strategy label, or share a Bell pair with weight η. -/
def rho (w : T → ℝ) (η : ℝ) : Mat (Joint T) :=
    (∑ t, w t • single (ket (.inl t)) (ket (.inl t)) 1) + (η/2) • pair T

lemma rhoPSD (w : T → ℝ) (η : ℝ) (hw : ∀ t, 0 ≤ w t) (he : 0 ≤ η) :
    (rho w η).PosSemidef := by
  apply PosSemidef.add
  · apply posSemidef_sum
    intro t _
    exact (basisPSD _).smul (hw t)
  · exact pairPSD.smul (div_nonneg he (by norm_num))

lemma rhoTrace (w : T → ℝ) (η : ℝ) (ht : (∑ t, w t) + η = 1) :
    (rho w η).trace = 1 := by
  have h01 : e0 T ≠ e1 T := by simp [e0, e1, ket]
  have h : (∑ t, (w t : ℂ)) + η = 1 := by exact_mod_cast ht
  simp only [rho, pair, trace_add, trace_sum, trace_smul, trace_single_eq_same,
    trace_single_eq_of_ne _ _ _ h01, trace_single_eq_of_ne _ _ _ h01.symm, Complex.real_smul,
    mul_one, Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination h

lemma rhoProb (w : T → ℝ) (η : ℝ) {k l : ℕ} (f : T → Fin k) (g : T → Fin l)
    (M : Fin k → Qubit) (N : Fin l → Qubit) (a : Fin k) (b : Fin l) :
    (rho w η * (liftM f M a ⊗ₖ liftM g N b)).trace =
      (∑ t, (w t : ℂ) * ((if f t = a then 1 else 0) * (if g t = b then 1 else 0))) +
        η * expQ (M a) (N b) := by
  simp only [rho, pair, e0, e1, ket, add_mul, Finset.sum_mul, smul_mul_assoc, trace_add,
    trace_sum, trace_smul, trace_single_mul, one_smul, kronecker_apply, liftM, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂, diagonal_apply_eq, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_ofNat, expQ]
  ring

end Q
open Q

theorem quantum_mix {X A B : ℕ} [NeZero X] [NeZero A] [NeZero B] {Y T : Type} [Fintype T]
    (hx : 2 ≤ X) (ha : 2 ≤ A) (hb : 2 ≤ B) (s : T → Str X A)
    (r : T → Y → Fin B) (w : T → ℝ) (η : ℝ) (n : Y → Eff)
    (hw : ∀ t, 0 ≤ w t) (he : 0 ≤ η) (ht : (∑ t, w t) + η = 1) :
    Quantum (mix s r w η n) := by
  classical
  refine ⟨Side T, inferInstance, inferInstance, inferInstance, rho w η,
    (fun x => liftM (fun t => s t x) (measured 0 1 (ma x))),
    (fun y => liftM (fun t => r t y) (measured 1 0 (nb (n y)))),
    rhoPSD w η hw he, rhoTrace w η ht, ?_, ?_, ?_, ?_, ?_⟩
  · intro x a
    exact (projLift _ _ a (projMeasured 0 1 (projMa x) a)).psd
  · intro y b
    exact (projLift _ _ b (projMeasured 1 0 (projNb (n y)) b)).psd
  · intro x
    exact sumLift _ _ (sumMeasured 0 1 (ne01 ha) _)
  · intro y
    exact sumLift _ _ (sumMeasured 1 0 (ne01 hb).symm _)
  · intro x y a b
    rw [rhoProb]
    simp only [mix, det, ind, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      qubit_eq hx ha, apply_ite (Complex.ofReal), Complex.ofReal_one, Complex.ofReal_zero]

end Bell

end

/-! ## Passing from finite index types to positive integer dimensions -/

noncomputable section
namespace Bell
open scoped ComplexOrder Kronecker

theorem reindex {X A B K : ℕ} (p : Behavior X A B (Fin K)) (hp : Quantum p) :
    ∃ (d : ℕ), 0 < d ∧
    ∃ (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
      (M : Fin X → Fin A → Matrix (Fin d) (Fin d) ℂ)
      (N : Fin K → Fin B → Matrix (Fin d) (Fin d) ℂ),
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (∀ x a, (M x a).PosSemidef) ∧ (∀ y b, (N y b).PosSemidef) ∧
      (∀ x, ∑ a, M x a = 1) ∧ (∀ y, ∑ b, N y b = 1) ∧
      ∀ x y a b, (p x y a b : ℂ) = (ρ * (M x a ⊗ₖ N y b)).trace := by
  obtain ⟨D, f, dec, ne, ρ, M, N, hρ, ht, hM, hN, sM, sN, E⟩ := hp
  let e : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
  let φ := Equiv.prodCongr e e
  have tr (U : Matrix (D × D) (D × D) ℂ) : (U.submatrix φ φ).trace = U.trace :=
    φ.sum_comp (fun i => U i i)
  have sm {k : ℕ} (U : Fin k → Matrix D D ℂ) (h : ∑ a, U a = 1) :
      ∑ a, (U a).submatrix e e = 1 := by
    ext i j
    simpa only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
      using congrArg (fun m : Matrix D D ℂ => m (e i) (e j)) h
  refine ⟨Fintype.card D, Fintype.card_pos, ρ.submatrix φ φ,
    fun x a => (M x a).submatrix e e, fun y b => (N y b).submatrix e e,
    hρ.submatrix φ, (tr ρ).trans ht, fun x a => (hM x a).submatrix e,
    fun y b => (hN y b).submatrix e, fun x => sm _ (sM x), fun y => sm _ (sN y), ?_⟩
  intro x y a b
  change (p x y a b : ℂ) = (ρ.submatrix φ φ * (M x a ⊗ₖ N y b).submatrix φ φ).trace
  rw [Matrix.submatrix_mul_equiv, tr, E]

end Bell

end

/-! ## Collection of equal strategies and proof of the proposed theorem -/

noncomputable section

namespace Bell
open scoped Classical

/-- Collect equal deterministic pairs after restricting the settings. -/
lemma collect {T Z : Type} [Fintype T] [Fintype Z] (π : T → Z) (v : T → ℝ)
    (hv : ∀ t, 0 ≤ v t) (ht : (∑ t, v t) = 1) :
    ∃ w : Z → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
      ∀ h : Z → ℝ, (∑ z, w z * h z) = ∑ t, v t * h (π t) := by
  let w := fun z => ∑ t, if π t = z then v t else 0
  have he (h : Z → ℝ) : (∑ z, w z * h z) = ∑ t, v t * h (π t) := by
    simp only [w, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  refine ⟨w, ?_, ?_, he⟩
  · exact fun z => Finset.sum_nonneg fun t _ => by split <;> simp [hv t]
  · simpa [ht] using he (fun _ => 1)

theorem getData {X A : ℕ} [NeZero X] [NeZero A] (hx : 2 ≤ X) (ha : 2 ≤ A) :
    Nonempty (Data X A (Fin (A^X - X*(A-1)))) := by
  rcases hx.eq_or_lt with h|h
  · subst X
    obtain ⟨Y, _, ⟨D⟩⟩ := two ha
    exact transport D
  · obtain ⟨Y, _, ⟨D⟩⟩ := many h ha
    exact transport D

end Bell

namespace OMA.Physics.sharp_quantum_bell_setting_bound

open scoped Classical

lemma restrict_local {X A B K : ℕ} {T : Type} [Fintype T]
    (p : Bell.Behavior X A B (Fin K)) (d : Fin K)
    (s : T → Bell.Str X A) (r : T → Fin K → Fin B)
    (v : T → ℝ) (hv : ∀ t, 0 ≤ v t) (ht : (∑ t, v t) = 1)
    (hp : ∀ x y a b, y ≠ d → p x y a b = ∑ t, v t * Bell.det (s t) (r t) x y a b) :
    IsLocalOn (Finset.univ.erase d) (fun a b x y => p x y a b) := by
  let S := Finset.univ.erase d
  let U := Bell.Str X A × (S → Fin B)
  let π : T → U := fun t => (s t, fun y => r t y.val)
  obtain ⟨w, hw, hw1, he⟩ := Bell.collect π v hv ht
  refine ⟨fun f g => w (f,g), fun f g => hw (f,g), ?_, ?_⟩
  · exact (Fintype.sum_prod_type w).symm.trans hw1
  · intro a b x y
    have ly := he (fun z => Bell.ind x a z.1 * (if z.2 y = b then 1 else 0))
    rw [Fintype.sum_prod_type] at ly
    refine (hp x y.val a b (Finset.mem_erase.mp y.property).1).trans ?_
    simpa only [π, Bell.ind, Bell.det, mul_assoc] using ly.symm

lemma full_nonlocal {X A B K : ℕ} [NeZero X] [NeZero A] [NeZero B] [NeZero K]
    (D : Bell.Data X A (Fin K)) (hb : 2 ≤ B) (w : Bell.Tight D → ℝ) (η : ℝ) (he : 0 < η) :
    ¬ IsLocalOn Finset.univ (fun a (b : Fin B) x y =>
      Bell.mix (Bell.alice D) (Bell.bob D) w η D.n x y a b) := by
  rintro ⟨v, hv, _, hp⟩
  let S : Finset (Fin K) := Finset.univ
  let U := Bell.Str X A × (S → Fin B)
  refine Bell.violation D hb (Bell.alice D) (Bell.bob D) w η he (Bell.hits_bob D hb)
    (fun u : U => u.1) (fun u y => u.2 ⟨y,Finset.mem_univ _⟩)
    (fun u => v u.1 u.2) (fun u => hv _ _) ?_
  intro x y a b
  rw [Fintype.sum_prod_type]
  simpa only [Bell.det, Bell.ind, mul_assoc] using hp a b x ⟨y, Finset.mem_univ _⟩

/-- Sharpness of the Bell locality setting bound for finite-dimensional quantum correlations:
for every $X, A, B \ge 2$ with $K = A^X - X(A - 1)$, there exists a finite-dimensional quantum
behavior $p(a, b \mid x, y)$ that is nonlocal on all $K$ Bob settings and becomes local on
$[K] \setminus \{y_0\}$ for every $y_0 \in [K]$. -/
theorem main :
    ∀ (X A B : ℕ), 2 ≤ X → 2 ≤ A → 2 ≤ B →
      ∃ p : Behavior X A (settingBound X A) B,
        IsQuantum p ∧
        ¬ IsLocalOn Finset.univ p ∧
        ∀ y₀ : Fin (settingBound X A), IsLocalOn (Finset.univ.erase y₀) p := by
  intro X A B hx ha hb
  have : NeZero X := ⟨by omega⟩
  have : NeZero A := ⟨by omega⟩
  have : NeZero B := ⟨by omega⟩
  have hk : 2 ≤ settingBound X A := Bell.bound hx ha
  have : NeZero (settingBound X A) := ⟨by omega⟩
  obtain ⟨D⟩ : Nonempty (Bell.Data X A (Fin (settingBound X A))) := Bell.getData hx ha
  obtain ⟨w, η, hw, he, ht, hd⟩ := Bell.combine D hb
  let p : Bell.Behavior X A B (Fin (settingBound X A)) :=
    Bell.mix (Bell.alice D) (Bell.bob D) w η D.n
  refine ⟨fun a b x y => p x y a b, ?_, full_nonlocal D hb w η he, ?_⟩
  · have hq : Bell.Quantum p :=
      Bell.quantum_mix hx ha hb _ _ w η D.n hw he.le ht
    obtain ⟨d, h, ρ, M, N, hρ, htr, hm, hn, hm1, hn1, hp⟩ := Bell.reindex p hq
    exact ⟨d, d, h, h, ρ, M, N, ⟨hρ, htr⟩, fun x => ⟨hm x, hm1 x⟩,
      fun y => ⟨hn y, hn1 y⟩, fun a b x y => hp x y a b⟩
  · intro d
    obtain ⟨v, hv, hv1, hp⟩ := hd d
    exact restrict_local p d (Bell.alice D) (Bell.bob D) v hv hv1 hp

end OMA.Physics.sharp_quantum_bell_setting_bound

end

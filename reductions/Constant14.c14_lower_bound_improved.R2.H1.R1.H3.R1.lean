import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1
import Mathlib.Tactic

/-!
The five-state machines that are still running after 47,176,870 steps, reduced to finite certificates.
A certificate consists of two finite automata, one for each half of the tape, and a set of local configurations that contains
the start and is closed under the step of the machine.
A machine that begins with moves that write only blanks (at most four, or it never writes anything else) is replaced in `main` by the
machine that starts after these moves, with its states numbered in the order of their first visit and its first move turned to
the right; so its first move is `1RB`. This costs up to four steps. Therefore a machine counts as surviving if it is
still running after 47,176,870 steps, or if it is still running after 47,176,866 steps and has a move that reads and writes
a blank and enters the start state.
A partial table is written as a number in base 21: digit `2 * q + a` is 0 for a missing entry, and `x + 1` when state `q`
reading `a` goes to state `x / 4`, writes `x / 2 % 2` and moves right for odd `x`, left for even `x`.
-/
-- Credit: @yuka30240 (order_visits, from reductions/Constant14.c14_lower_bound.R1.lean)

namespace OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1

open Turing BusyBeaver FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- ZFC proves that a machine with a finite certificate never halts, and a ZFC proof of non-halting passes back along a
renaming of the states, a reflection of the tape and a start with `k` moves that write only blanks. -/
def H1 : Prop := (∀ P : Machine (Fin 2) (Fin 5),
  (∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))) →
    Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)) ∧
  ∀ (P N : Machine (Fin 2) (Fin 5)) (e : Equiv.Perm (Fin 5)) (mirror : Bool) (k : ℕ) (c : ℕ → Fin 5),
    c 0 = 0 → e (c k) = 0 → (∀ i < k, ∃ d, P (c i) 0 = some (some (c (i + 1)), Stmt.write 0 d)) →
    (∀ q a, N (e q) a = (P q a).map fun (t, b) =>
      (t.map e, Stmt.write b.symbol (if mirror then (match b.dir with | .left => .right | .right => .left) else b.dir))) →
    Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts N) → Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

/-- Every machine that starts with `1RB`, has second move `0LA`, `0LB`, `0LC` or `1LC`, and survives has a finite certificate,
apart from the machines that extend one of the 14 tables of the last list. -/
def H2 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([449, 2213, 3977, 4859] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ¬ (∃ c ∈ ([1616230345766, 1828495576160, 2460240730298, 3254435011094, 3254520776879, 3254520777215, 4790103050048, 5637361027754, 7177565809751, 11385046843409, 14365428048665, 15168721475594, 16053420896549, 16053506662670] : List ℕ), fits c) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- Every machine that starts with `1RB`, has one of the six other possible second moves, and survives has a finite
certificate, apart from the machines that extend one of the 15 tables of the last list. -/
def H3 : Prop := ∀ (P : Machine (Fin 2) (Fin 5)) (fits : ℕ → Prop), (∀ c, fits c ↔
    ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) →
  (∃ c ∈ ([890, 1331, 1772, 3095, 4418, 5300] : List ℕ), fits c) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  ¬ (∃ c ∈ ([419531751647, 909385242494, 2395152811598, 3292225382237, 7177565807987, 7309077538274, 7414937242490, 8118191086496, 10360215118982, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ), fits c) →
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- ZFC proves that a surviving machine that extends one of these 29 tables never halts. -/
def H4 : Prop := ∀ P : Machine (Fin 2) (Fin 5),
  (∃ c ∈ ([419531751647, 909385242494, 1616230345766, 1828495576160, 2395152811598, 2460240730298, 3254435011094, 3254520776879, 3254520777215, 3292225382237, 4790103050048, 5637361027754, 7177565807987, 7177565809751, 7309077538274, 7414937242490, 8118191086496, 10360215118982, 11385046843409, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 14365428048665, 15168721475594, 16000706127533, 16053420896549, 16053506662670] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) →
  ((∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)) →
  (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) →
  Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P)

section Certificates

/-- A blank-writing move in front of a certificate. -/
lemma reg_step {P : Machine (Fin 2) (Fin 5)} {s t₀ : Fin 5} {d : Dir}
    (hP : P s 0 = some (some t₀, Stmt.write 0 d))
    (h : ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S t₀ 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))) :
    ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S s 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r)) := by
  classical
  obtain ⟨L, R, _, _, l₀, r₀, f, g, S, hf, hg, h0, hS⟩ := h
  let f' : Fin 2 → Option L → Option L := fun a l => if a = 0 ∧ l = none then none else some (f a (l.getD l₀))
  let g' : Fin 2 → Option R → Option R := fun a r => if a = 0 ∧ r = none then none else some (g a (r.getD r₀))
  have hf' : ∀ a l, (f' a l).getD l₀ = f a (l.getD l₀) := by
    intro a l
    by_cases h : a = 0 ∧ l = none
    · simp [f', h, hf]
    · simp [f', h]
  have hg' : ∀ a r, (g' a r).getD r₀ = g a (r.getD r₀) := by
    intro a r
    by_cases h : a = 0 ∧ r = none
    · simp [g', h, hg]
    · simp [g', h]
  have nf : ∀ a l, f' a l = none → a = 0 ∧ l = none := by
    intro a l h
    by_contra hn
    simp [f', hn] at h
  have ng : ∀ a r, g' a r = none → a = 0 ∧ r = none := by
    intro a r h
    by_contra hn
    simp [g', hn] at h
  refine ⟨Option L, Option R, inferInstance, inferInstance, none, none, f', g',
    fun q a l r => (q = s ∧ a = 0 ∧ l = none ∧ r = none) ∨ S q a (l.getD l₀) (r.getD r₀),
    by simp [f'], by simp [g'], Or.inl ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro q a l r (⟨rfl, rfl, rfl, rfl⟩ | hq)
  · refine ⟨t₀, 0, ?_⟩
    cases d with
    | right =>
      refine Or.inl ⟨hP, fun a' r' h => Or.inr ?_⟩
      obtain ⟨rfl, rfl⟩ := ng _ _ h
      simpa [f'] using h0
    | left =>
      refine Or.inr ⟨hP, fun a' l' h => Or.inr ?_⟩
      obtain ⟨rfl, rfl⟩ := nf _ _ h
      simpa [g'] using h0
  · obtain ⟨t, b, h | h⟩ := hS q a _ _ hq
    · refine ⟨t, b, Or.inl ⟨h.1, fun a' r' e => Or.inr ?_⟩⟩
      rw [hf']
      exact h.2 a' _ (by rw [← hg', e])
    · refine ⟨t, b, Or.inr ⟨h.1, fun a' l' e => Or.inr ?_⟩⟩
      rw [hg']
      exact h.2 a' _ (by rw [← hf', e])

/-- Renaming and reflection of a certificate. -/
lemma reg_rename {P N : Machine (Fin 2) (Fin 5)} (e : Equiv.Perm (Fin 5)) (mirror : Bool) {s : Fin 5}
    (hN : ∀ q a, N (e q) a = (P q a).map fun (t, b) =>
      (t.map e, Stmt.write b.symbol (if mirror then (match b.dir with | .left => .right | .right => .left) else b.dir)))
    (h : ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S (e s) 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (N q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (N q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))) :
    ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S s 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r)) := by
  obtain ⟨L, R, iL, iR, l₀, r₀, f, g, S, hf, hg, h0, hS⟩ := h
  have back : ∀ q a t b (d : Dir), N (e q) a = some (some t, Stmt.write b d) →
      P q a = some (some (e.symm t), Stmt.write b
        (if mirror then (match d with | .left => .right | .right => .left) else d)) := by
    intro q a t b d h
    rw [hN] at h
    cases hp : P q a with
    | none => rw [hp] at h; cases h
    | some out =>
      obtain ⟨u, b', d'⟩ := out
      rw [hp] at h
      cases u with
      | none => simp at h
      | some u =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Stmt.write.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        subst h1 h2 h3
        cases mirror <;> cases d' <;> simp
  cases mirror with
  | false =>
    refine ⟨L, R, iL, iR, l₀, r₀, f, g, fun q a l r => S (e q) a l r, hf, hg, h0, ?_⟩
    intro q a l r hq
    obtain ⟨t, b, h | h⟩ := hS _ _ _ _ hq
    · exact ⟨e.symm t, b, Or.inl ⟨by simpa using back _ _ _ _ _ h.1, fun a' r' hr => by simpa using h.2 a' r' hr⟩⟩
    · exact ⟨e.symm t, b, Or.inr ⟨by simpa using back _ _ _ _ _ h.1, fun a' l' hl => by simpa using h.2 a' l' hl⟩⟩
  | true =>
    refine ⟨R, L, iR, iL, r₀, l₀, g, f, fun q a l r => S (e q) a r l, hg, hf, h0, ?_⟩
    intro q a l r hq
    obtain ⟨t, b, h | h⟩ := hS _ _ _ _ hq
    · exact ⟨e.symm t, b, Or.inr ⟨by simpa using back _ _ _ _ _ h.1, fun a' r' hr => by simpa using h.2 a' r' hr⟩⟩
    · exact ⟨e.symm t, b, Or.inl ⟨by simpa using back _ _ _ _ _ h.1, fun a' l' hl => by simpa using h.2 a' l' hl⟩⟩

/-- A machine that walks right over the blank tape. -/
lemma reg_right {P : Machine (Fin 2) (Fin 5)} {s : Fin 5} (Z : Set (Fin 5)) (hs : s ∈ Z)
    (hZ : ∀ q ∈ Z, ∃ t ∈ Z, ∃ b, P q 0 = some (some t, Stmt.write b Dir.right)) :
    ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S s 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r)) := by
  refine ⟨Unit, Fin 2, inferInstance, inferInstance, (), 0, fun _ _ => (), fun a r => if a = 0 ∧ r = 0 then 0 else 1,
    fun q a _ r => q ∈ Z ∧ a = 0 ∧ r = 0, rfl, by simp, ⟨hs, rfl, rfl⟩, ?_⟩
  rintro q a l r ⟨hq, rfl, rfl⟩
  obtain ⟨t, ht, b, h⟩ := hZ q hq
  refine ⟨t, b, Or.inl ⟨h, fun a' r' hr => ?_⟩⟩
  by_cases hc : a' = 0 ∧ r' = 0
  · exact ⟨ht, hc⟩
  · simp [hc] at hr

/-- A machine that never writes on the blank tape. -/
lemma reg_blank {P : Machine (Fin 2) (Fin 5)} {s : Fin 5} (Z : Set (Fin 5)) (hs : s ∈ Z)
    (hZ : ∀ q ∈ Z, ∃ t ∈ Z, ∃ d, P q 0 = some (some t, Stmt.write 0 d)) :
    ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S s 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r)) := by
  let g : Fin 2 → Fin 2 → Fin 2 := fun a r => if a = 0 ∧ r = 0 then 0 else 1
  have hg : ∀ a r, g a r = 0 → a = 0 ∧ r = 0 := by decide
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, 0, 0, g, g,
    fun q a l r => q ∈ Z ∧ a = 0 ∧ l = 0 ∧ r = 0, rfl, rfl, ⟨hs, rfl, rfl, rfl⟩, ?_⟩
  rintro q a l r ⟨hq, rfl, rfl, rfl⟩
  obtain ⟨t, ht, d, h⟩ := hZ q hq
  cases d with
  | right => exact ⟨t, 0, Or.inl ⟨h, fun a' r' hr => ⟨ht, (hg _ _ hr).1, rfl, (hg _ _ hr).2⟩⟩⟩
  | left => exact ⟨t, 0, Or.inr ⟨h, fun a' l' hl => ⟨ht, (hg _ _ hl).1, (hg _ _ hl).2, rfl⟩⟩⟩

end Certificates

section Runs

lemma multi_add (P : Machine (Fin 2) (Fin 5)) (c : Cfg (Fin 2) (Fin 5)) (i j : ℕ) :
    P.multiStep c (i + j) = (P.multiStep c i).bind fun c' => P.multiStep c' j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Machine.multiStep_succ, ih]
    cases P.multiStep c i with
    | none => rfl
    | some c' => simp [Machine.multiStep_succ]

lemma blank_move (d : Dir) : ((Tape.mk₁ ([] : List (Fin 2))).write 0).move d = Tape.mk₁ [] := by
  have h : ListBlank.cons (0 : Fin 2) (ListBlank.mk []) = ListBlank.mk [] :=
    ListBlank.cons_head_tail (ListBlank.mk ([] : List (Fin 2)))
  cases d
  · exact congrArg (fun x => (⟨0, ListBlank.mk [], x⟩ : Tape (Fin 2))) h
  · exact congrArg (fun x => (⟨0, x, ListBlank.mk []⟩ : Tape (Fin 2))) h

/-- The run of a renamed and reflected machine, step by step: same states up to renaming. -/
lemma run_rename {P N : Machine (Fin 2) (Fin 5)} (e : Equiv.Perm (Fin 5)) (mirror : Bool)
    (hN : ∀ q a, N (e q) a = (P q a).map fun (t, b) =>
      (t.map e, Stmt.write b.symbol (if mirror then (match b.dir with | .left => .right | .right => .left) else b.dir))) (s : Fin 5) (hs : e s = 0) :
    ∃ image : Tape (Fin 2) → Tape (Fin 2), ∀ j, N.multiStep (Machine.init []) j =
      (P.multiStep ⟨some s, Tape.mk₁ []⟩ j).map fun c => ⟨c.q.map e, image c.tape⟩ := by
  let image (c : Cfg (Fin 2) (Fin 5)) : Cfg (Fin 2) (Fin 5) :=
    ⟨c.q.map e, if mirror then ⟨c.tape.head, c.tape.right, c.tape.left⟩ else c.tape⟩
  have step (c : Cfg (Fin 2) (Fin 5)) : N.step (image c) = (P.step c).map image := by
    obtain ⟨q, ⟨a, l, r⟩⟩ := c
    cases q with
    | none => rfl
    | some q =>
      cases mirror <;>
        simp only [Machine.step, image, Option.map_some, hN, Bool.false_eq_true, if_false, if_true]
      all_goals
        cases h : P q a with
        | none => rfl
        | some entry =>
          obtain ⟨next, b, d⟩ := entry
          cases d <;> rfl
  have start : image ⟨some s, Tape.mk₁ []⟩ = Machine.init [] := by
    cases mirror <;> simp [image, Machine.init, Tape.mk₁, Tape.mk₂, Tape.mk', hs]
  refine ⟨fun T => if mirror then ⟨T.head, T.right, T.left⟩ else T, fun j => ?_⟩
  change _ = (P.multiStep ⟨some s, Tape.mk₁ []⟩ j).map image
  induction j with
  | zero => exact congrArg some start.symm
  | succ j ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases h : P.multiStep ⟨some s, Tape.mk₁ []⟩ j with
    | none => rfl
    | some c => exact step c

/-- Number the states in the order of their first visit. -/
lemma order_visits (state : ℕ → Option (Fin 5)) (k : ℕ) (s : Fin 5) (start : state 0 = some s) :
    ∃ e : Equiv.Perm (Fin 5), e s = 0 ∧
      ∀ j ≤ k, ∀ q, state j = some q → ∀ r < e q, ∃ i < j, state i = some (e.symm r) := by
  classical
  let first (q : Fin 5) := if h : ∃ j, j ≤ k ∧ state j = some q then Nat.find h else k + 1
  have first_le {q j} (hj : j ≤ k) (hq : state j = some q) : first q ≤ j := by
    have h : ∃ i, i ≤ k ∧ state i = some q := ⟨j, hj, hq⟩
    simpa only [first, dif_pos h] using Nat.find_min' h ⟨hj, hq⟩
  have at_first {q} (h : first q ≤ k) : state (first q) = some q := by
    unfold first at *
    split at h
    · rename_i hit
      simpa only [dif_pos hit] using (Nat.find_spec hit).2
    · omega
  let e := (Tuple.sort first).symm
  have sorted {r s} (h : r ≤ s) : first (e.symm r) ≤ first (e.symm s) := Tuple.monotone_sort first h
  have earlier {j q} (hj : j ≤ k) (hq : state j = some q) {r} (hr : r < e q) :
      ∃ i < j, state i = some (e.symm r) := by
    have hrj := sorted hr.le
    rw [Equiv.symm_apply_apply] at hrj
    have hi := hrj.trans (first_le hj hq)
    have hv := at_first (hi.trans hj)
    refine ⟨_, lt_of_le_of_ne hi ?_, hv⟩
    intro eqTime
    rw [eqTime, hq] at hv
    have eqState := congrArg e (Option.some.inj hv)
    exact hr.ne (by simpa using eqState.symm)
  refine ⟨e, ?_, fun _ hj _ hq _ hr => earlier hj hq hr⟩
  by_contra hn
  obtain ⟨i, hi, _⟩ := earlier (Nat.zero_le k) start (Fin.pos_iff_ne_zero.mpr hn)
  omega

lemma alive_mono {P : Machine (Fin 2) (Fin 5)} {c : Cfg (Fin 2) (Fin 5)} {i j : ℕ} (hij : i ≤ j)
    (h : ∃ q T, P.multiStep c j = some ⟨some q, T⟩) : ∃ q T, P.multiStep c i = some ⟨some q, T⟩ := by
  obtain ⟨q, T, h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [multi_add] at h
  cases hi : P.multiStep c i with
  | none => rw [hi] at h; cases h
  | some c' =>
    obtain ⟨u, U⟩ := c'
    cases u with
    | some u => exact ⟨u, U, rfl⟩
    | none =>
      rw [hi] at h
      cases k with
      | zero => simp at h
      | succ k =>
        have h1 : P.multiStep (⟨none, U⟩ : Cfg (Fin 2) (Fin 5)) 1 = none := rfl
        have h2 := Machine.multiStep_eq_none_mono h1 (show 1 ≤ k + 1 by omega)
        change P.multiStep _ (k + 1) = _ at h
        rw [h2] at h
        cases h

/-- A machine that is alive after its first step on the blank tape has an entry there. -/
lemma entry_of_alive {P : Machine (Fin 2) (Fin 5)} {s : Fin 5} {T : Tape (Fin 2)}
    (h : ∃ q U, P.multiStep ⟨some s, T⟩ 1 = some ⟨some q, U⟩) :
    ∃ t b d, P s T.head = some (some t, Stmt.write b d) := by
  obtain ⟨q, U, h⟩ := h
  change (P s T.head).map _ = _ at h
  cases hp : P s T.head with
  | none => rw [hp] at h; cases h
  | some out =>
    obtain ⟨t, b, d⟩ := out
    rw [hp] at h
    cases t with
    | none => cases h
    | some t => exact ⟨t, b, d, rfl⟩

lemma fits_add {P : Machine (Fin 2) (Fin 5)} {c c' : ℕ} (h : (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))))
    (q₀ : Fin 5) (a₀ : Fin 2) (x₀ : ℕ)
    (hP : P q₀ a₀ = some (some (Fin.ofNat 5 (x₀ / 4)),
      Stmt.write (Fin.ofNat 2 (x₀ / 2)) (if x₀ % 2 = 1 then Dir.right else Dir.left)))
    (hc : ∀ (q : Fin 5) (a : Fin 2), c' / 21 ^ (2 * q.val + a.val) % 21 =
      if q = q₀ ∧ a = a₀ then x₀ + 1 else c / 21 ^ (2 * q.val + a.val) % 21) :
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c' / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      P q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := by
  intro q a x hx
  rw [hc] at hx
  by_cases hq : q = q₀ ∧ a = a₀
  · rw [if_pos hq] at hx
    obtain rfl : x₀ = x := by omega
    rw [hq.1, hq.2, hP]
  · rw [if_neg hq] at hx
    exact h q a x hx

end Runs

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1.H3 := by
  classical
  intro bridge left right listed P _ alive _ _
  obtain ⟨accept, transport⟩ := bridge
  -- the states visited while the tape stays blank
  let next : Fin 5 → Fin 5 := fun s => match P s 0 with
    | some (some t, _) => t
    | _ => s
  let c : ℕ → Fin 5 := fun i => next^[i] 0
  have c_succ : ∀ i, c (i + 1) = next (c i) := fun i => Function.iterate_succ_apply' next i 0
  let Quiet : Fin 5 → Prop := fun s => ∃ d, P s 0 = some (some (next s), Stmt.write 0 d)
  by_cases quiet : ∀ i, Quiet (c i)
  · refine accept P (reg_blank (Set.range c) ⟨0, rfl⟩ ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨next (c i), ⟨i + 1, c_succ i⟩, quiet i⟩
  push Not at quiet
  let k := Nat.find quiet
  have hk : ¬ Quiet (c k) := Nat.find_spec quiet
  have before : ∀ i < k, Quiet (c i) := fun i hi => not_not.mp (Nat.find_min quiet hi)
  have shift : ∀ i j, c i = c j → ∀ m, c (i + m) = c (j + m) := by
    intro i j h m
    induction m with
    | zero => exact h
    | succ m ih => rw [← Nat.add_assoc, ← Nat.add_assoc, c_succ, c_succ, ih]
  have distinct : ∀ i j, i < j → j ≤ k → c i ≠ c j := by
    intro i j hij hj h
    have h1 := shift i j h (k - j)
    rw [Nat.add_sub_cancel' hj] at h1
    exact hk (h1 ▸ before (i + (k - j)) (by omega))
  have hk4 : k ≤ 4 := by
    have inj : Function.Injective fun i : Fin (k + 1) => c i.val := by
      intro i j h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hlt
      · exact distinct _ _ hlt (by omega) h
      · exact distinct _ _ hlt (by omega) h.symm
    have := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fin] at this
    omega
  have quietRun : ∀ i ≤ k, P.multiStep (Machine.init []) i = some ⟨some (c i), Tape.mk₁ []⟩ := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨d, h⟩ := before i (by omega)
      rw [Machine.multiStep_succ, ih (by omega), Option.bind_some]
      change (P (c i) 0).map _ = _
      rw [h, c_succ]
      simp only [Option.map_some]
      rw [blank_move]
  have later : ∀ j, k + j ≤ 47176870 →
      ∃ q T, P.multiStep ⟨some (c k), Tape.mk₁ []⟩ j = some ⟨some q, T⟩ := by
    intro j hj
    have h := alive_mono hj alive
    rwa [multi_add, quietRun k le_rfl, Option.bind_some] at h
  obtain ⟨t, b, d, hs⟩ := entry_of_alive (later 1 (by omega))
  change P (c k) 0 = _ at hs
  have hb : b = 1 := by
    by_contra hb
    have hb0 : b = 0 := by omega
    refine hk ⟨d, ?_⟩
    have : next (c k) = t := by simp only [next, hs]
    rw [this, hs, hb0]
  subst hb
  let mirror : Bool := match d with | .left => true | .right => false
  have prefix_reg : (∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S (c k) 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))) →
      Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P) := by
    intro h
    have all : ∀ i ≤ k, ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S (c (k - i)) 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r)) := by
      intro i hi
      induction i with
      | zero => exact h
      | succ i ih =>
        obtain ⟨d', h'⟩ := before (k - (i + 1)) (by omega)
        have e1 : next (c (k - (i + 1))) = c (k - i) := by
          rw [← c_succ]
          congr 1
          omega
        rw [e1] at h'
        exact reg_step h' (ih (by omega))
    have h0 := all k le_rfl
    rw [Nat.sub_self] at h0
    exact accept P h0
  let rename (e : Equiv.Perm (Fin 5)) : Machine (Fin 2) (Fin 5) := fun q a => (P (e.symm q) a).map fun (t, b) =>
    (t.map e, Stmt.write b.symbol (if mirror then (match b.dir with | .left => .right | .right => .left) else b.dir))
  have rename_eq (e : Equiv.Perm (Fin 5)) (q : Fin 5) (a : Fin 2) : rename e (e q) a = (P q a).map fun (t, b) =>
      (t.map e, Stmt.write b.symbol (if mirror then (match b.dir with | .left => .right | .right => .left) else b.dir)) := by
    simp only [rename, Equiv.symm_apply_apply]
  have firstEntry (e : Equiv.Perm (Fin 5)) (he : e (c k) = 0) :
      rename e 0 0 = some (some (e t), Stmt.write 1 Dir.right) := by
    rw [← he, rename_eq, hs]
    cases d <;> rfl
  by_cases hst : c k = t
  · -- the machine repeats its first real move
    let e : Equiv.Perm (Fin 5) := Equiv.swap (c k) 0
    have he : e (c k) = 0 := Equiv.swap_apply_left _ _
    refine prefix_reg (reg_rename (N := rename e) e mirror (rename_eq e) ?_)
    rw [he]
    refine reg_right {0} rfl ?_
    rintro _ rfl
    refine ⟨0, rfl, 1, ?_⟩
    rw [firstEntry e he, ← hst, he]
  -- the second real move
  have hsecond : ∃ u b' d', P t 0 = some (some u, Stmt.write b' d') := by
    have h2 := later (1 + 1) (by omega)
    have h1 : P.multiStep ⟨some (c k), Tape.mk₁ []⟩ 1 =
        some ⟨some t, ((Tape.mk₁ ([] : List (Fin 2))).write 1).move d⟩ := by
      change (P (c k) 0).map _ = _
      rw [hs]
      rfl
    rw [multi_add, h1, Option.bind_some] at h2
    have h3 := entry_of_alive h2
    cases d <;> exact h3
  obtain ⟨u, b', d', hu⟩ := hsecond
  let state : ℕ → Option (Fin 5) := fun j => (P.multiStep ⟨some (c k), Tape.mk₁ []⟩ j).bind Cfg.q
  obtain ⟨e, he0, ordered⟩ := order_visits state 47176866 (c k) rfl
  obtain ⟨image, trace⟩ := run_rename e mirror (rename_eq e) (c k) he0
  have run1 : P.multiStep ⟨some (c k), Tape.mk₁ []⟩ 1 =
      some ⟨some t, ((Tape.mk₁ ([] : List (Fin 2))).write 1).move d⟩ := by
    change (P (c k) 0).map _ = _
    rw [hs]
    rfl
  have state1 : state 1 = some t := by simp only [state, run1, Option.bind_some]
  have state2 : state (1 + 1) = some u := by
    simp only [state]
    rw [multi_add, run1, Option.bind_some]
    have hhead : (((Tape.mk₁ ([] : List (Fin 2))).write 1).move d).head = 0 := by cases d <;> rfl
    change ((P t _).map _).bind _ = _
    rw [hhead, hu]
    rfl
  have he1 : e t = 1 := by
    have h1 : e t ≠ 0 := fun h => hst (e.injective (he0.trans h.symm))
    by_contra h2
    obtain ⟨i, hi, hi1⟩ := ordered 1 (by omega) t state1 1 (by omega)
    obtain rfl : i = 0 := by omega
    have h3 : c k = e.symm 1 := Option.some.inj hi1
    rw [h3, Equiv.apply_symm_apply] at he0
    exact absurd he0 (by decide)
  have he2 : (e u).val ≤ 2 := by
    by_contra h2
    obtain ⟨i, hi, hi1⟩ := ordered (1 + 1) (by omega) u state2 2 (by omega)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have h3 : c k = e.symm 2 := Option.some.inj hi1
      rw [h3, Equiv.apply_symm_apply] at he0
      exact absurd he0 (by decide)
    · have h3 : t = e.symm 2 := Option.some.inj (state1.symm.trans hi1)
      rw [h3, Equiv.apply_symm_apply] at he1
      exact absurd he1 (by decide)
  have hN0 : rename e 0 0 = some (some 1, Stmt.write 1 Dir.right) := by rw [firstEntry e he0, he1]
  obtain ⟨d₂, hN1⟩ : ∃ d₂, rename e 1 0 = some (some (e u), Stmt.write b' d₂) := by
    rw [← he1, rename_eq, hu]
    exact ⟨_, rfl⟩
  have liveN : ∀ j, k + j ≤ 47176870 → ∃ q T, (rename e).multiStep (Machine.init []) j = some ⟨some q, T⟩ := by
    intro j hj
    obtain ⟨q, T, h⟩ := later j hj
    exact ⟨e q, image T, by rw [trace, h]; rfl⟩
  have orderN : (∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), (rename e).multiStep (Machine.init []) j = some ⟨some q, T⟩ →
    ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), (rename e).multiStep (Machine.init []) i = some ⟨some r, U⟩) := by
    have states : ∀ j, ((rename e).multiStep (Machine.init []) j).bind Cfg.q = (state j).map e := by
      intro j
      rw [trace]
      simp only [state]
      cases P.multiStep ⟨some (c k), Tape.mk₁ []⟩ j <;> rfl
    intro j hj q T hq r hr
    have h1 := states j
    rw [hq] at h1
    obtain ⟨q₀, hq₀, rfl⟩ := Option.map_eq_some_iff.mp h1.symm
    obtain ⟨i, hi, hi1⟩ := ordered j hj q₀ hq₀ r hr
    have h2 := states i
    rw [hi1, Option.map_some, Equiv.apply_symm_apply] at h2
    obtain ⟨⟨q₁, U⟩, hU, rfl⟩ := Option.bind_eq_some_iff.mp h2
    exact ⟨i, hi, U, hU⟩
  have aliveN : ((∃ q T, (rename e).multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, (rename e).multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, (rename e) q 0 = some (some 0, Stmt.write 0 d)) := by
    by_cases h0 : k = 0
    · exact Or.inl (liveN _ (by omega))
    · refine Or.inr ⟨liveN _ (by omega), e (c (k - 1)), ?_⟩
      obtain ⟨d₀, hd⟩ := before (k - 1) (by omega)
      have e1 : next (c (k - 1)) = c k := by
        rw [← c_succ]
        congr 1
        omega
      rw [rename_eq, hd, e1]
      simp only [Option.map_some, he0]
      exact ⟨_, rfl⟩
  have finish : (∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      ((rename e) q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      ((rename e) q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))) →
      Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P) := by
    intro h
    refine prefix_reg (reg_rename (N := rename e) e mirror (rename_eq e) ?_)
    rw [he0]
    exact h
  by_cases hloop : e u = 1 ∧ d₂ = Dir.right
  · -- it walks right from its second real move on
    refine finish (reg_right {0, 1} (by simp) ?_)
    rintro q (rfl | rfl)
    · exact ⟨1, by simp, 1, hN0⟩
    · exact ⟨1, by simp, b', by rw [hN1, hloop.1, hloop.2]⟩
  by_cases hlist : (∃ c ∈ ([419531751647, 909385242494, 1616230345766, 1828495576160, 2395152811598, 2460240730298, 3254435011094, 3254520776879, 3254520777215, 3292225382237, 4790103050048, 5637361027754, 7177565807987, 7177565809751, 7309077538274, 7414937242490, 8118191086496, 10360215118982, 11385046843409, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 14365428048665, 15168721475594, 16000706127533, 16053420896549, 16053506662670] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      (rename e) q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))))
  · refine transport P (rename e) e mirror k c rfl he0 ?_ (rename_eq e) (listed _ hlist aliveN orderN)
    intro i hi
    obtain ⟨d₀, hd⟩ := before i hi
    exact ⟨d₀, by rw [hd, c_succ]⟩
  have h0 : (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 0 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      (rename e) q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) := by
    intro q a x hx
    simp at hx
  have h1 : (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 8 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      (rename e) q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) :=
    fits_add h0 0 0 7 hN0 (by decide)
  generalize e u = u₂ at hN1 he2 hloop
  have cover : (∃ c ∈ ([449, 2213, 3977, 4859] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      (rename e) q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) ∨
      (∃ c ∈ ([890, 1331, 1772, 3095, 4418, 5300] : List ℕ),
    (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      (rename e) q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) := by
    fin_cases u₂ <;> fin_cases b' <;> cases d₂ <;>
      first
      | exact absurd he2 (by decide)
      | exact absurd ⟨rfl, rfl⟩ hloop
      | exact Or.inl ⟨_, by decide, fits_add (c' := 449) h1 1 0 0 hN1 (by decide)⟩
      | exact Or.inl ⟨_, by decide, fits_add (c' := 2213) h1 1 0 4 hN1 (by decide)⟩
      | exact Or.inl ⟨_, by decide, fits_add (c' := 3977) h1 1 0 8 hN1 (by decide)⟩
      | exact Or.inl ⟨_, by decide, fits_add (c' := 4859) h1 1 0 10 hN1 (by decide)⟩
      | exact Or.inr ⟨_, by decide, fits_add (c' := 890) h1 1 0 1 hN1 (by decide)⟩
      | exact Or.inr ⟨_, by decide, fits_add (c' := 1331) h1 1 0 2 hN1 (by decide)⟩
      | exact Or.inr ⟨_, by decide, fits_add (c' := 1772) h1 1 0 3 hN1 (by decide)⟩
      | exact Or.inr ⟨_, by decide, fits_add (c' := 3095) h1 1 0 6 hN1 (by decide)⟩
      | exact Or.inr ⟨_, by decide, fits_add (c' := 4418) h1 1 0 9 hN1 (by decide)⟩
      | exact Or.inr ⟨_, by decide, fits_add (c' := 5300) h1 1 0 11 hN1 (by decide)⟩
  rcases cover with h | h
  · exact finish (left _ (fun c => (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      (rename e) q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) (fun _ => Iff.rfl) h aliveN orderN
      fun ⟨c, hc, h⟩ => hlist ⟨c, (by decide : ∀ y ∈ ([1616230345766, 1828495576160, 2460240730298, 3254435011094, 3254520776879, 3254520777215, 4790103050048, 5637361027754, 7177565809751, 11385046843409, 14365428048665, 15168721475594, 16053420896549, 16053506662670] : List ℕ), y ∈ ([419531751647, 909385242494, 1616230345766, 1828495576160, 2395152811598, 2460240730298, 3254435011094, 3254520776879, 3254520777215, 3292225382237, 4790103050048, 5637361027754, 7177565807987, 7177565809751, 7309077538274, 7414937242490, 8118191086496, 10360215118982, 11385046843409, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 14365428048665, 15168721475594, 16000706127533, 16053420896549, 16053506662670] : List ℕ)) c hc, h⟩)
  · exact finish (right _ (fun c => (∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
      (rename e) q a = some (some (Fin.ofNat 5 (x / 4)),
        Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left)))) (fun _ => Iff.rfl) h aliveN orderN
      fun ⟨c, hc, h⟩ => hlist ⟨c, (by decide : ∀ y ∈ ([419531751647, 909385242494, 2395152811598, 3292225382237, 7177565807987, 7309077538274, 7414937242490, 8118191086496, 10360215118982, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 16000706127533] : List ℕ), y ∈ ([419531751647, 909385242494, 1616230345766, 1828495576160, 2395152811598, 2460240730298, 3254435011094, 3254520776879, 3254520777215, 3292225382237, 4790103050048, 5637361027754, 7177565807987, 7177565809751, 7309077538274, 7414937242490, 8118191086496, 10360215118982, 11385046843409, 13592695950926, 13607088295067, 13607104585166, 13607104622210, 13607104631471, 14365428048665, 15168721475594, 16000706127533, 16053420896549, 16053506662670] : List ℕ)) c hc, h⟩)

end OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1

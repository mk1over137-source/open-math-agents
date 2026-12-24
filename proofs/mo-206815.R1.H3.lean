import OMAReductions.R_mo_206815_R1

/-!
# Polynomial composition with a saved signed threshold for Prime Shuffle
Source: https://mathoverflow.net/questions/206815
Credit: @mk1over137-source
ORCID iD: https://orcid.org/0009-0008-0270-2045

We preserve the signed suffix on a private stack and prepare a power-of-two
bound of the right width. Two simulations on separate banks of stacks
are joined by order-preserving transfers. An output length lemma bounds the
intermediate word by its input length plus a constant times the first machine's runtime.
-/

namespace PrimeTM
open Turing

/-- Natural-coefficient time bounds are monotone on natural inputs. -/
theorem poly_mono (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial k a =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)

/-- A single TM2 instruction can contain several pushes. Bound the number
of pushes along any branch of its finite syntax tree. -/
private theorem instr_growth {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) :
    ∃ c : ℕ, ∀ (v : σ) (S : ∀ k, List (Γ k)) (i : K),
      ((TM2.stepAux q v S).stk i).length ≤ (S i).length + c := by
  induction q with
  | push k f q ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c+1, fun v S i => ?_⟩
    rw [TM2.stepAux]
    refine (hc _ _ _).trans ?_
    by_cases h : i = k
    · subst i
      rw [Function.update_self, List.length_cons]
      omega
    · rw [Function.update_of_ne h]
      omega
  | pop k f q ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c, fun v S i => ?_⟩
    rw [TM2.stepAux]
    refine (hc _ _ _).trans ?_
    by_cases h : i = k
    · subst i
      rw [Function.update_self, List.length_tail]
      omega
    · rw [Function.update_of_ne h]
  | branch f p q ip iq =>
    obtain ⟨a,ha⟩ := ip
    obtain ⟨b,hb⟩ := iq
    refine ⟨max a b, fun v S i => ?_⟩
    rw [TM2.stepAux]
    cases f v
    · exact (hb v S i).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ha v S i).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | peek k f q ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨c, fun v S i => hc (f v (S k).head?) S i⟩
  | load f q ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨c, fun v S i => hc (f v) S i⟩
  | goto _ | halt => exact ⟨0, fun _ _ _ => le_rfl⟩

private theorem stack_growth (tm : FinTM2) :
    ∃ c : ℕ, ∀ (a b : tm.Cfg), tm.step a = some b →
      ∀ i, (b.stk i).length ≤ (a.stk i).length + c := by
  let : Fintype tm.Λ := tm.ΛFin
  choose cost hcost using fun l => instr_growth (tm.m l)
  refine ⟨Finset.univ.sup cost, ?_⟩
  rintro ⟨_ | l,v,S⟩ b hb i
  · cases hb
  · cases Option.some.inj hb
    exact (hcost l v S i).trans (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ l)) _)

private theorem iterate_growth (tm : FinTM2) (c : ℕ)
    (hc : ∀ (a b : tm.Cfg), tm.step a = some b →
      ∀ i, (b.stk i).length ≤ (a.stk i).length + c)
    (a b : tm.Cfg) (t : ℕ)
    (ht : (flip bind tm.step)^[t] (some a) = some b) (i : tm.K) :
    (b.stk i).length ≤ (a.stk i).length + c*t := by
  induction t generalizing b with
  | zero =>
    cases Option.some.inj ht
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at ht
    cases hv : (flip bind tm.step)^[t] (some a) with
    | none => rw [hv] at ht; cases ht
    | some v =>
      rw [hv] at ht
      have hstep := hc v b ht i
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact hstep.trans (Nat.add_le_add_right (ih v hv) _)

private theorem initial_stack_bound (tm : FinTM2) (u : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm u).stk k).length ≤ u.length := by
  by_cases h : k = tm.k₀
  · subst k
    simp [initList]
  · simp [initList,h]

/-- A fixed finite polynomial-time TM2 machine cannot produce a word of
superpolynomial length, even when one step executes a compound instruction. -/
theorem output_bound {X Y A B : Type} {e : X → List A} {d : Y → List B} {f : X → Y}
    (M : Turing.TM2ComputableInPolyTime e d f) :
    ∃ p : Polynomial ℕ, ∀ x, (d (f x)).length ≤ p.eval (e x).length := by
  obtain ⟨c,hc⟩ := stack_growth M.tm
  refine ⟨Polynomial.X + Polynomial.C c * M.time, ?_⟩
  intro x
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  have h := M.outputsFun x
  let u := (e x).map M.inputAlphabet.invFun
  let w := (d (f x)).map M.outputAlphabet.invFun
  have hg := iterate_growth M.tm c hc (initList M.tm u) (haltList M.tm w) h.steps
    h.evals_in_steps M.tm.k₁
  have hu := initial_stack_bound M.tm u M.tm.k₁
  have hw : ((haltList M.tm w).stk M.tm.k₁).length = w.length := by simp [haltList]
  rw [hw] at hg
  simpa only [u,w,List.length_map] using
    hg.trans (Nat.add_le_add hu (Nat.mul_le_mul_left c h.steps_le_m))

end PrimeTM


namespace PrimeTM
open Turing StateTransition

/-- The family of all stack contents in a TM2 configuration. -/
abbrev Bank {K : Type} (G : K → Type) := ∀ k, List (G k)

variable {K L S : Type} [DecidableEq K] {G : K → Type}

/-- Replace one stack by an encoded five-symbol word. -/
def writeWord (T : Bank G) (i : K) (ei : Fin 5 ≃ G i) (w : List (Fin 5)) : Bank G :=
  Function.update T i (w.map ei)

/-- Pop the source and push its decoded symbol on the destination. Once
the source is empty, transfer control to the next label. -/
def transferCmd (i j : K) (ei : Fin 5 ≃ G i) (ej : Fin 5 ≃ G j)
    (loop next : L) : TM2.Stmt G L (Option (Fin 5) × S) :=
  .pop i (fun s a => (a.map ei.symm, s.2))
    (.branch (fun s => s.1.isSome)
      (.push j (fun s => ej (s.1.getD 0))
        (.load (fun s => (none,s.2)) (.goto (fun _ => loop))))
      (.goto (fun _ => next)))

/-- Transfer reverses the source onto the destination in one step per
symbol plus one final test. The auxiliary state and all other stacks persist. -/
theorem transfer_run (i j : K) (ei : Fin 5 ≃ G i) (ej : Fin 5 ≃ G j)
    (loop next : L) (M : L → TM2.Stmt G L (Option (Fin 5) × S))
    (hM : M loop = transferCmd i j ei ej loop next) (hne : i ≠ j)
    (v : S) (T : Bank G) (xs ys : List (Fin 5)) :
    Nonempty (EvalsToInTime (TM2.step M)
      ⟨some loop, (none,v), writeWord (writeWord T i ei xs) j ej ys⟩
      (some ⟨some next, (none,v), writeWord (writeWord T i ei []) j ej (xs.reverse ++ ys)⟩)
      (xs.length + 1)) := by
  induction xs generalizing ys with
  | nil =>
    refine ⟨⟨⟨1,?_⟩, le_rfl⟩⟩
    simp [flip, transferCmd, hM, writeWord, Function.update_of_ne hne,
      Function.update_comm hne.symm, Function.update_idem]
  | cons x xs ih =>
    have first : EvalsToInTime (TM2.step M)
        ⟨some loop, (none,v), writeWord (writeWord T i ei (x :: xs)) j ej ys⟩
        (some ⟨some loop, (none,v), writeWord (writeWord T i ei xs) j ej (x :: ys)⟩)
        1 := by
      refine ⟨⟨1,?_⟩, le_rfl⟩
      simp [flip, transferCmd, hM, writeWord, Function.update_of_ne hne,
        Function.update_comm hne.symm, Function.update_idem]
    obtain ⟨rest⟩ := ih (x :: ys)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    exact ⟨EvalsToInTime.trans _ _ _ _ _ _ first rest⟩

end PrimeTM


namespace PrimeTM
open Turing StateTransition

/-- Embed a subroutine into a machine with separate stacks and more registers. -/
structure Mount {K K' : Type} (G : K → Type) (L S : Type)
    (D : K' → Type) (J V : Type) where
  key : K → K'
  symbol : ∀ i, G i ≃ D (key i)
  get : V → S
  put : V → S → V
  label : L → J
  finish : Option J

variable {K K' L S J V : Type} {G : K → Type} {D : K' → Type}

namespace Mount

variable (I : Mount G L S D J V)

def code : TM2.Stmt G L S → TM2.Stmt D J V
  | .push i a q => .push (I.key i) (fun v => I.symbol i (a (I.get v))) (code q)
  | .peek i a q => .peek (I.key i)
      (fun v z => I.put v (a (I.get v) (z.map (I.symbol i).symm))) (code q)
  | .pop i a q => .pop (I.key i)
      (fun v z => I.put v (a (I.get v) (z.map (I.symbol i).symm))) (code q)
  | .load a q => .load (fun v => I.put v (a (I.get v))) (code q)
  | .branch b p q => .branch (b ∘ I.get) (code p) (code q)
  | .goto a => .goto (fun v => I.label (a (I.get v)))
  | .halt => match I.finish with
    | none => .halt
    | some j => .goto (fun _ => j)

def cfg (h : S → V) (B : (∀ i, List (G i)) → ∀ j, List (D j))
    (c : TM2.Cfg G L S) : TM2.Cfg D J V :=
  ⟨c.l.elim I.finish (fun a => some (I.label a)), h c.var, B c.stk⟩

variable [DecidableEq K] [DecidableEq K']
variable (h : S → V) (B : (∀ i, List (G i)) → ∀ j, List (D j))
  (hg : ∀ s, I.get (h s) = s)
  (hp : ∀ s t, I.put (h s) t = h t)
  (hw : ∀ T i (w : List (G i)), Function.update (B T) (I.key i) (w.map (I.symbol i)) =
    B (Function.update T i w))

include hg hp hw in
theorem simulate (q : TM2.Stmt G L S) (v : S) (T : ∀ i, List (G i)) :
    TM2.stepAux (I.code q) (h v) (B T) = I.cfg h B (TM2.stepAux q v T) := by
  -- Writing the current contents is a no-op, so the write law also determines reads.
  have hr (U : ∀ i, List (G i)) (i : K) : B U (I.key i) = (U i).map (I.symbol i) := by
    simpa only [Function.update_eq_self, Function.update_self] using
      (congrFun (hw U i (U i)) (I.key i)).symm
  induction q generalizing v T with
  | push i a q ih =>
    simp only [code, TM2.stepAux, hg, hr]
    rw [← List.map_cons, hw, ih]
  | peek i a q ih =>
    simp only [code, TM2.stepAux, hg, hr, List.head?_map, Option.map_map]
    simp [Function.comp_def, hp, ih]
  | pop i a q ih =>
    simp only [code, TM2.stepAux, hg, hr, List.head?_map, Option.map_map]
    rw [← List.map_tail, hw]
    simp [Function.comp_def, hp, ih]
  | load a q ih => simp only [code, TM2.stepAux, hg, hp, ih]
  | branch b p q ihp ihq =>
    simp only [code, TM2.stepAux, Function.comp_apply, hg]
    cases b v <;> simp only [cond_true, cond_false, ihp, ihq]
  | goto a => simp [code, cfg, TM2.stepAux, hg]
  | halt => cases he : I.finish <;> simp [code, cfg, TM2.stepAux, he]

end Mount

theorem map_eval {A B : Type} (F : A → Option A) (G' : B → Option B)
    (tr : A → B) (hs : ∀ a b, F a = some b → G' (tr a) = some (tr b))
    {x y : A} {n : ℕ} (h : EvalsToInTime F x (some y) n) :
    Nonempty (EvalsToInTime G' (tr x) (some (tr y)) n) := by
  have iter (k : ℕ) (a b : A) (he : (flip bind F)^[k] (some a) = some b) :
      (flip bind G')^[k] (some (tr a)) = some (tr b) := by
    induction k generalizing a b with
    | zero =>
      simp at he
      rw [he]
      rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply] at he ⊢
      change (flip bind F)^[k] (F a) = some b at he
      change (flip bind G')^[k] (G' (tr a)) = some (tr b)
      cases e : F a with
      | none =>
        rw [e] at he
        have hd : (flip bind F)^[k] none = none :=
          Function.iterate_fixed (f := flip bind F) (x := (none : Option A)) rfl _
        rw [hd] at he
        contradiction
      | some c =>
        rw [hs _ _ e]
        rw [e] at he
        exact ih _ _ he
  exact ⟨⟨⟨h.steps, iter _ _ _ h.evals_in_steps⟩, h.steps_le_m⟩⟩

theorem Mount.run [DecidableEq K] [DecidableEq K']
    (I : Mount G L S D J V) (h : S → V) (B : (∀ i, List (G i)) → ∀ j, List (D j))
    (hg : ∀ s, I.get (h s) = s)
    (hp : ∀ s t, I.put (h s) t = h t)
    (hw : ∀ T i (w : List (G i)), Function.update (B T) (I.key i) (w.map (I.symbol i)) =
      B (Function.update T i w))
    (M : L → TM2.Stmt G L S) (N : J → TM2.Stmt D J V)
    (hm : ∀ l, N (I.label l) = I.code (M l))
    {x y : TM2.Cfg G L S} {n : ℕ}
    (hh : Nonempty (EvalsToInTime (TM2.step M) x (some y) n)) :
    Nonempty (EvalsToInTime (TM2.step N) (I.cfg h B x) (some (I.cfg h B y)) n) := by
  obtain ⟨hh⟩ := hh
  refine map_eval _ _ (I.cfg h B) ?_ hh
  rintro ⟨_ | l,v,T⟩ b hb
  · simp at hb
  · simp only [TM2.step, Option.some.injEq] at hb
    subst b
    change some (TM2.stepAux (N (I.label l)) (h v) (B T)) = _
    rw [hm, I.simulate h B hg hp hw]

end PrimeTM


namespace PrimeTM
open OMA.S_mo_206815

/-- Reverse the input to expose the suffix. Then count the width and restore the prefix.
The Boolean records whether any zero of the new magnitude has been written. -/
inductive PrepLabel where
  | reverseInput
  | count (written : Bool)
  | restore
  deriving Fintype

abbrev PrepState := Option (Fin 5)
def prepStart : PrepLabel := .reverseInput
def prepInit : PrepState := none

def tapes (a b c : List (Fin 5)) : Fin 3 → List (Fin 5) := ![a,b,c]

private abbrev PrepStmt := Turing.TM2.Stmt (fun _ : Fin 3 => Fin 5) PrepLabel PrepState
private abbrev PrepCfg := Turing.TM2.Cfg (fun _ : Fin 3 => Fin 5) PrepLabel PrepState

private def prepGoto (l : PrepLabel) : PrepStmt :=
  .load (fun _ => prepInit) (.goto (fun _ => l))

private def prepEndCount : PrepStmt :=
  .push 0 (fun _ => 0) (.push 0 (fun _ => 3) (prepGoto .restore))

/-- Save the sign and binary magnitude on tape 1. The first symbol following the
reversed terminator is copied without producing a zero. Every subsequent symbol
before the separator produces one zero, hence one per magnitude bit. A zero
magnitude needs a single zero instead. -/
def prepCode : PrepLabel → Turing.TM2.Stmt (fun _ : Fin 3 => Fin 5) PrepLabel PrepState
  | .reverseInput =>
    .pop 0 (fun _ x => x) (.branch Option.isSome
      (.push 2 (fun x => x.getD 0) (prepGoto .reverseInput))
      (.pop 2 (fun v _ => v)
        (.push 1 (fun _ => 2) (.push 0 (fun _ => 2) (.push 0 (fun _ => 1)
          (.pop 2 (fun _ x => x) (.push 1 (fun x => x.getD 0) (prepGoto (.count false)))))))))
  | .count written =>
    .pop 2 (fun _ x => x) (.branch (fun x => decide (x = some 3))
      (if written then prepEndCount else .push 0 (fun _ => 0) prepEndCount)
      (.push 1 (fun x => x.getD 0) (.push 0 (fun _ => 0) (prepGoto (.count true)))))
  | .restore =>
    .pop 2 (fun _ x => x) (.branch Option.isSome
      (.push 0 (fun x => x.getD 0) (prepGoto .restore)) .halt)

private def prepCfg (l : PrepLabel) (a b c : List (Fin 5)) : PrepCfg :=
  ⟨some l, prepInit, tapes a b c⟩

private def PrepRun (s t : PrepCfg) (n : ℕ) : Prop :=
  Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step prepCode) s (some t) n)

private theorem prepThen {s t u : PrepCfg} {n m : ℕ}
    (h : PrepRun s t n) (h' : PrepRun t u m) : PrepRun s u (n+m) := by
  obtain ⟨a⟩ := h
  obtain ⟨b⟩ := h'
  rw [Nat.add_comm]
  exact ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ a b⟩

private theorem prepStep {s t : PrepCfg} (h : Turing.TM2.step prepCode s = some t) :
    PrepRun s t 1 := ⟨⟨⟨1, h⟩, le_rfl⟩⟩

private theorem prepRefl (s : PrepCfg) : PrepRun s s 0 :=
  ⟨StateTransition.EvalsToInTime.refl _ _⟩

private theorem prepWeaken {s t : PrepCfg} {m n : ℕ}
    (h : PrepRun s t m) (hm : m ≤ n) : PrepRun s t n := by
  obtain ⟨a⟩ := h
  exact ⟨⟨a.toEvalsTo, a.steps_le_m.trans hm⟩⟩

section
variable (a b c d : List (Fin 5))

private theorem pt0 : tapes a b c 0 = a := rfl
private theorem pt1 : tapes a b c 1 = b := rfl
private theorem pt2 : tapes a b c 2 = c := rfl
private theorem pu0 : Function.update (tapes a b c) 0 d = tapes d b c := by
  funext i; fin_cases i <;> rfl
private theorem pu1 : Function.update (tapes a b c) 1 d = tapes a d c := by
  funext i; fin_cases i <;> rfl
private theorem pu2 : Function.update (tapes a b c) 2 d = tapes a b d := by
  funext i; fin_cases i <;> rfl

end

private theorem prepReverse (a c : List (Fin 5)) :
    PrepRun (prepCfg prepStart a [] c)
      (prepCfg prepStart [] [] (a.reverse ++ c)) a.length := by
  induction a generalizing c with
  | nil => simpa using prepRefl (prepCfg prepStart [] [] c)
  | cons x xs ih =>
    have hs : PrepRun (prepCfg prepStart (x :: xs) [] c)
        (prepCfg prepStart xs [] (x :: c)) 1 := by
      apply prepStep
      simp [prepCfg, prepStart, prepCode, prepGoto, pt0, pu0, pt2, pu2]
    simpa [Nat.add_comm] using prepThen hs (ih (x :: c))

private theorem prepUnpack (x : Fin 5) (c : List (Fin 5)) :
    PrepRun (prepCfg prepStart [] [] (2 :: x :: c))
      (prepCfg (.count false) [1,2] [x,2] c) 1 := by
  apply prepStep
  simp [prepCfg, prepStart, prepCode, prepGoto, pt0, pu0, pt1, pu1, pt2, pu2]

private theorem prepCount (l : List (Fin 5)) (hl : 3 ∉ l)
    (written : Bool) (a b c : List (Fin 5)) :
    PrepRun (prepCfg (.count written) a b (l ++ 3 :: c))
      (prepCfg .restore
        ([3,0] ++ List.replicate (if written then l.length else max 1 l.length) 0 ++ a)
        (l.reverse ++ b) c) (l.length + 1) := by
  induction l generalizing written a b with
  | nil =>
    apply prepStep
    cases written <;>
      simp [prepCfg, prepCode, prepGoto, prepEndCount, pt0, pu0, pt2, pu2]
  | cons x xs ih =>
    have hx : x ≠ 3 := fun h => hl (by simp [h])
    have hxs : 3 ∉ xs := fun h => hl (List.mem_cons_of_mem _ h)
    have hs : PrepRun (prepCfg (.count written) a b (x :: (xs ++ 3 :: c)))
        (prepCfg (.count true) (0 :: a) (x :: b) (xs ++ 3 :: c)) 1 := by
      apply prepStep
      simp [prepCfg, prepCode, prepGoto, pt0, pu0, pt1, pu1, pt2, pu2, hx]
    have hlen : max 1 (xs.length + 1) = xs.length + 1 := by omega
    simpa [hlen, List.replicate_succ', Nat.add_comm 1] using
      prepThen hs (ih hxs true (0 :: a) (x :: b))

private theorem prepRestore (c a b : List (Fin 5)) :
    PrepRun (prepCfg .restore a b c) ⟨none, prepInit, tapes (c.reverse ++ a) b []⟩
      (c.length + 1) := by
  induction c generalizing a with
  | nil =>
    apply prepStep
    simp [prepCfg, prepCode, prepInit, pt2, pu2]
  | cons x xs ih =>
    have hs : PrepRun (prepCfg .restore a b (x :: xs)) (prepCfg .restore (x :: a) b xs) 1 := by
      apply prepStep
      simp [prepCfg, prepCode, prepGoto, pt0, pu0, pt2, pu2]
    simpa [Nat.add_comm 1] using prepThen hs (ih (x :: a))

private theorem prepNumberPow (n : ℕ) :
    number (2^n) = List.replicate n 0 ++ [1,2] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (2 ^ (n+1) : ℕ).bits = false :: (2 ^ n : ℕ).bits := by
      rw [pow_succ', ← show Nat.bit false (2^n) = 2 * 2^n by rw [Nat.bit_false]]
      exact Nat.bits_append_bit _ _ (fun he => False.elim ((by positivity : (2 : ℕ)^n ≠ 0) he))
    unfold number at ih ⊢
    rw [h, List.map_cons, List.cons_append, ih, List.replicate_succ]
    rfl

private theorem prepWidth (n : ℕ) : max 1 n.bits.length = Nat.log 2 n + 1 := by
  rw [Nat.size_eq_bits_len]
  by_cases h : n = 0
  · subst n; simp
  · have h₁ := Nat.log_lt_of_lt_pow h (Nat.lt_size_self n)
    have h₂ := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
    omega

private theorem prepAssemble (w bits : List (Fin 5)) (sign : Fin 5)
    (hsign : sign ≠ 3) (hbits : 3 ∉ bits) :
    let rest := [sign] ++ bits ++ [2]
    let inp := w ++ [3] ++ rest
    let out := w ++ [3] ++ [0] ++ (List.replicate (max 1 bits.length) 0 ++ [1,2])
    PrepRun (prepCfg prepStart inp [] []) ⟨none, prepInit, tapes out rest []⟩
      (inp.length + inp.length) := by
  intro rest inp out
  obtain ⟨x,l,hs⟩ : ∃ x l, bits.reverse ++ [sign] = x :: l := by
    cases he : bits.reverse ++ [sign] with
    | nil => simp at he
    | cons x l => exact ⟨x,l,rfl⟩
  have hl : 3 ∉ l := by
    have h : 3 ∉ bits.reverse ++ [sign] := by simp [hbits, Ne.symm hsign]
    rw [hs] at h
    exact fun hb => h (List.mem_cons_of_mem _ hb)
  have hlen : l.length = bits.length := by
    simpa using (congrArg List.length hs).symm
  have hr : inp.reverse ++ [] = 2 :: x :: (l ++ 3 :: w.reverse) := by
    have h := congrArg (fun t => t ++ (3 : Fin 5) :: w.reverse) hs
    simpa [inp, rest] using congrArg (List.cons 2) h
  have hsaved : l.reverse ++ [x,2] = rest := by
    simpa [rest] using congrArg (fun t => t.reverse ++ [(2 : Fin 5)]) hs.symm
  have hruns := prepReverse inp []
  rw [hr] at hruns
  have hpart := prepThen (prepThen hruns (prepUnpack x _))
    (prepCount l hl false [1,2] [x,2] w.reverse)
  have hf := prepThen hpart (prepRestore w.reverse _ _)
  rw [List.reverse_reverse, hsaved, hlen, List.length_reverse] at hf
  refine prepWeaken ?_ (show inp.length + 1 + (bits.length + 1) + (w.length + 1) ≤
      inp.length + inp.length by simp [inp,rest]; omega)
  simpa [out] using hf

open Polynomial in
/-- Prepare the power-of-two input and keep the signed suffix, in twice the
input length. The prefix is arbitrary and may itself contain separators. -/
theorem prep_runs : ∃ p : Polynomial ℕ, ∀ (w : List (Fin 5)) (z : ℤ),
    let tail : List (Fin 5) := [if z < 0 then 4 else 0] ++ number z.natAbs
    let inp := w ++ [3] ++ tail
    let out := w ++ [3] ++ [0] ++ number (2 ^ (Nat.log 2 z.natAbs + 1))
    Nonempty (StateTransition.EvalsToInTime (Turing.TM2.step prepCode)
      ⟨some prepStart, prepInit, tapes inp [] []⟩
      (some ⟨none, prepInit, tapes out tail []⟩) (p.eval inp.length)) := by
  refine ⟨X + X, ?_⟩
  intro w z
  let sign : Fin 5 := if z < 0 then 4 else 0
  let bits : List (Fin 5) := z.natAbs.bits.map (fun b => if b then 1 else 0)
  have hs : sign ≠ 3 := by unfold sign; split <;> decide
  have hb : 3 ∉ bits := by
    intro h
    obtain ⟨b, _, he⟩ := List.mem_map.mp h
    cases b <;> contradiction
  have hw : max 1 bits.length = Nat.log 2 z.natAbs + 1 := by
    rw [show bits.length = z.natAbs.bits.length by simp [bits], prepWidth]
  have h := prepAssemble w bits sign hs hb
  simp only [hw, ← prepNumberPow, List.append_assoc] at h
  simp only [eval_add, eval_X, List.append_assoc]
  exact h

/-- The normalized input is longer by at most two symbols, including at zero. -/
theorem normalized_length (w : List (Fin 5)) (z : ℤ) :
    (w ++ [3] ++ [0] ++ number (2 ^ (Nat.log 2 z.natAbs + 1))).length ≤
      (w ++ [3] ++ [if z < 0 then 4 else 0] ++ number z.natAbs).length + 2 := by
  rw [prepNumberPow]
  simp only [number, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_replicate]
  have := prepWidth z.natAbs
  omega

end PrimeTM


namespace PrimeTM
open Turing StateTransition

abbrev Letter := Fin 5
abbrev Word := List Letter
abbrev First := TM2ComputableAux Letter Letter
abbrev Second := TM2ComputableAux Letter Bool

namespace Chain
variable (F : First) (G : Second)

abbrev Keys := Fin 3 ⊕ F.tm.K ⊕ G.tm.K
abbrev Label := PrepLabel ⊕ F.tm.Λ ⊕ G.tm.Λ ⊕ Fin 6
abbrev Rest := PrepState × F.tm.σ × G.tm.σ
abbrev Reg := Option Letter × Rest F G

def sym : Keys F G → Type
  | .inl _ => Letter
  | .inr (.inl k) => F.tm.Γ k
  | .inr (.inr k) => G.tm.Γ k

abbrev a (i : Fin 3) : Keys F G := .inl i
abbrev b (i : F.tm.K) : Keys F G := .inr (.inl i)
abbrev c (i : G.tm.K) : Keys F G := .inr (.inr i)

abbrev prep (l : PrepLabel) : Label F G := .inl l
abbrev one (l : F.tm.Λ) : Label F G := .inr (.inl l)
abbrev two (l : G.tm.Λ) : Label F G := .inr (.inr (.inl l))
abbrev go (i : Fin 6) : Label F G := .inr (.inr (.inr i))

abbrev idle : Rest F G := (prepInit, F.tm.initialState, G.tm.initialState)

def mPrep : Mount (fun _ : Fin 3 => Letter) PrepLabel PrepState (sym F G)
    (Label F G) (Reg F G) where
  key := a F G
  symbol _ := Equiv.refl Letter
  get v := v.2.1
  put v s := (v.1,s,v.2.2)
  label := prep F G
  finish := some (go F G 0)

def mOne : Mount F.tm.Γ F.tm.Λ F.tm.σ (sym F G) (Label F G) (Reg F G) where
  key := b F G
  symbol i := Equiv.refl (F.tm.Γ i)
  get v := v.2.2.1
  put v s := (v.1,v.2.1,s,v.2.2.2)
  label := one F G
  finish := some (go F G 2)

def mTwo : Mount G.tm.Γ G.tm.Λ G.tm.σ (sym F G) (Label F G) (Reg F G) where
  key := c F G
  symbol i := Equiv.refl (G.tm.Γ i)
  get v := v.2.2.2
  put v s := (v.1,v.2.1,v.2.2.1,s)
  label := two F G
  finish := none

abbrev ae (i : Fin 3) : Letter ≃ sym F G (a F G i) := Equiv.refl Letter
abbrev fi : Letter ≃ sym F G (b F G F.tm.k₀) := F.inputAlphabet.symm
abbrev fo : Letter ≃ sym F G (b F G F.tm.k₁) := F.outputAlphabet.symm
abbrev gi : Letter ≃ sym F G (c F G G.tm.k₀) := G.inputAlphabet.symm

/-- Each pair of transfers passes a word in its original order. Stack 2
is temporary, stack 1 preserves the sign and magnitude of the old bound. -/
def program : Label F G → TM2.Stmt (sym F G) (Label F G) (Reg F G)
  | .inl l => (mPrep F G).code (prepCode l)
  | .inr (.inl l) => (mOne F G).code (F.tm.m l)
  | .inr (.inr (.inl l)) => (mTwo F G).code (G.tm.m l)
  | .inr (.inr (.inr i)) =>
      ![transferCmd (a F G 0) (a F G 2) (ae F G 0) (ae F G 2) (go F G 0) (go F G 1),
        transferCmd (a F G 2) (b F G F.tm.k₀) (ae F G 2) (fi F G) (go F G 1) (one F G F.tm.main),
        transferCmd (b F G F.tm.k₁) (a F G 2) (fo F G) (ae F G 2) (go F G 2) (go F G 3),
        transferCmd (a F G 2) (a F G 1) (ae F G 2) (ae F G 1) (go F G 3) (go F G 4),
        transferCmd (a F G 1) (a F G 2) (ae F G 1) (ae F G 2) (go F G 4) (go F G 5),
        transferCmd (a F G 2) (c F G G.tm.k₀) (ae F G 2) (gi F G) (go F G 5)
          (two F G G.tm.main)] i

def machine : FinTM2 where
  K := Keys F G
  k₀ := a F G 0
  k₁ := c F G G.tm.k₁
  Γ := sym F G
  Λ := Label F G
  main := prep F G prepStart
  σ := Reg F G
  initialState := (none,idle F G)
  m := program F G
  kFin := by
    letI := F.tm.kFin
    letI := G.tm.kFin
    infer_instance
  ΛFin := by
    letI := F.tm.ΛFin
    letI := G.tm.ΛFin
    infer_instance
  σFin := by
    letI := F.tm.σFin
    letI := G.tm.σFin
    infer_instance
  Γk₀Fin := inferInstanceAs (Fintype Letter)

def aux : TM2ComputableAux Letter Bool where
  tm := machine F G
  inputAlphabet := Equiv.refl Letter
  outputAlphabet := G.outputAlphabet

theorem bank_finite (hf : ∀ k, Finite (F.tm.Γ k)) (hg : ∀ k, Finite (G.tm.Γ k)) :
    ∀ k, Finite ((machine F G).Γ k) := by
  rintro (i | i | i)
  · exact inferInstanceAs (Finite Letter)
  · exact hf i
  · exact hg i

def bank (A : Fin 3 → Word) (B : Bank F.tm.Γ) (C : Bank G.tm.Γ) : Bank (sym F G)
  | .inl i => A i
  | .inr (.inl i) => B i
  | .inr (.inr i) => C i

abbrev clear {K : Type} {D : K → Type} : Bank D := fun _ => []

theorem writeA (A : Fin 3 → Word) (B : Bank F.tm.Γ) (C : Bank G.tm.Γ)
    (i : Fin 3) (w : Word) :
    Function.update (bank F G A B C) (a F G i) w = bank F G (Function.update A i w) B C := by
  funext j
  rcases j with j | j | j
  · by_cases h : j = i
    · subst j; simp [a,bank,Function.update]; rfl
    · simp [a,bank,Function.update,h]; rfl
  · simp [a,bank,Function.update]; rfl
  · simp [a,bank,Function.update]; rfl

theorem writeB (A : Fin 3 → Word) (B : Bank F.tm.Γ) (C : Bank G.tm.Γ)
    (i : F.tm.K) (w : List (F.tm.Γ i)) :
    Function.update (bank F G A B C) (b F G i) w = bank F G A (Function.update B i w) C := by
  funext j
  rcases j with j | j | j
  · simp [b,bank,Function.update]; rfl
  · by_cases h : j = i
    · subst j; simp [b,bank,Function.update]; rfl
    · simp [b,bank,Function.update,h]; rfl
  · simp [b,bank,Function.update]; rfl

theorem writeC (A : Fin 3 → Word) (B : Bank F.tm.Γ) (C : Bank G.tm.Γ)
    (i : G.tm.K) (w : List (G.tm.Γ i)) :
    Function.update (bank F G A B C) (c F G i) w = bank F G A B (Function.update C i w) := by
  funext j
  rcases j with j | j | j
  · simp [c,bank,Function.update]; rfl
  · simp [c,bank,Function.update]; rfl
  · by_cases h : j = i
    · subst j; simp [c,bank,Function.update]; rfl
    · simp [c,bank,Function.update,h]; rfl

abbrev frame (l : Option (Label F G)) (A : Fin 3 → Word) (B : Bank F.tm.Γ)
    (C : Bank G.tm.Γ) : TM2.Cfg (sym F G) (Label F G) (Reg F G) :=
  ⟨l, (none, idle F G), bank F G A B C⟩

def fromInput (M : TM2ComputableAux Letter Letter) (xs : Word) : Bank M.tm.Γ :=
  (initList M.tm (xs.map M.inputAlphabet.symm)).stk

def fromOutput (M : TM2ComputableAux Letter Letter) (xs : Word) : Bank M.tm.Γ :=
  (haltList M.tm (xs.map M.outputAlphabet.symm)).stk

def secondInput (M : Second) (xs : Word) : Bank M.tm.Γ :=
  (initList M.tm (xs.map M.inputAlphabet.symm)).stk

abbrev Config := TM2.Cfg (sym F G) (Label F G) (Reg F G)
abbrev During (x y : Config F G) (n : ℕ) :=
  Nonempty (EvalsToInTime (TM2.step (program F G)) x (some y) n)

theorem seq {x y z : Config F G} {n m : ℕ} (p : During F G x y n)
    (q : During F G y z m) : During F G x z (n + m) := by
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ p q⟩

end Chain
end PrimeTM


namespace PrimeTM.Chain
open Turing StateTransition

variable (F : First) (G : Second)

theorem start_cfg (w : Word) :
    initList (machine F G) (w.map (aux F G).inputAlphabet.invFun) =
      frame F G (some (prep F G prepStart)) (tapes w [] []) clear clear := by
  change initList (machine F G) (w.map id) = _
  erw [List.map_id]
  have eq : (initList (machine F G) w).stk =
      bank F G (tapes w [] []) clear clear := by
    funext k
    change Keys F G at k
    rcases k with k | k | k
    · fin_cases k <;> simp [initList, machine, a, bank, tapes] <;> rfl
    · simp [initList, machine, a, bank, clear]; rfl
    · simp [initList, machine, a, bank, clear]; rfl
  exact congrArg (fun t => (⟨some (prep F G prepStart), (none,idle F G), t⟩ : Config F G)) eq

theorem finish_cfg (v : List Bool) :
    haltList (machine F G) (v.map (aux F G).outputAlphabet.invFun) =
      frame F G none (tapes [] [] []) clear
        (haltList G.tm (v.map G.outputAlphabet.symm)).stk := by
  have eq : (haltList (machine F G) (v.map (aux F G).outputAlphabet.invFun)).stk =
      bank F G (tapes [] [] []) clear (haltList G.tm (v.map G.outputAlphabet.symm)).stk := by
    funext k
    change Keys F G at k
    rcases k with k | k | k
    · fin_cases k <;> simp [haltList, machine, c, bank, tapes] <;> rfl
    · simp [haltList, machine, c, bank, clear]; rfl
    · by_cases hk : k = G.tm.k₁
      · subst k
        simp [haltList, machine, c, bank]; rfl
      · simp [haltList, machine, c, bank, hk]; rfl
  exact congrArg (fun t => (⟨none, (none,idle F G), t⟩ : Config F G)) eq

theorem runPrep (inp out tail : Word) (n : ℕ)
    (he : Nonempty (EvalsToInTime (TM2.step prepCode)
      ⟨some prepStart, prepInit, tapes inp [] []⟩
      (some ⟨none, prepInit, tapes out tail []⟩) n)) :
    During F G
      (frame F G (some (prep F G prepStart)) (tapes inp [] []) clear clear)
      (frame F G (some (go F G 0)) (tapes out tail []) clear clear) n := by
  refine (mPrep F G).run (fun s => (none,s,F.tm.initialState,G.tm.initialState))
    (fun T => bank F G T clear clear)
    (fun _ => rfl) (fun _ _ => rfl) ?_ prepCode (program F G) (fun _ => rfl) he
  · intro T i w
    change Function.update (bank F G T clear clear) (a F G i) (w.map id) = _
    erw [List.map_id, writeA]

theorem runFirst (xs ys tail : Word) (n : ℕ)
    (he : TM2OutputsInTime F.tm (xs.map F.inputAlphabet.invFun)
      (some (ys.map F.outputAlphabet.invFun)) n) :
    During F G
      (frame F G (some (one F G F.tm.main)) (tapes [] tail []) (fromInput F xs) clear)
      (frame F G (some (go F G 2)) (tapes [] tail []) (fromOutput F ys) clear) n := by
  refine (mOne F G).run (fun s => (none,prepInit,s,G.tm.initialState))
    (fun T => bank F G (tapes [] tail []) T clear)
    (fun _ => rfl) (fun _ _ => rfl) ?_ F.tm.m (program F G) (fun _ => rfl)
    (x := initList F.tm (xs.map F.inputAlphabet.invFun))
    (y := haltList F.tm (ys.map F.outputAlphabet.invFun)) ⟨he⟩
  · intro T i w
    change Function.update (bank F G (tapes [] tail []) T clear) (b F G i) (w.map id) = _
    erw [List.map_id, writeB]

theorem runSecond (xs : Word) (ys : List Bool) (n : ℕ)
    (he : TM2OutputsInTime G.tm (xs.map G.inputAlphabet.invFun)
      (some (ys.map G.outputAlphabet.invFun)) n) :
    During F G
      (frame F G (some (two F G G.tm.main)) (tapes [] [] []) clear (secondInput G xs))
      (frame F G none (tapes [] [] []) clear
        (haltList G.tm (ys.map G.outputAlphabet.symm)).stk) n := by
  refine (mTwo F G).run (fun s => (none,prepInit,F.tm.initialState,s))
    (fun T => bank F G (tapes [] [] []) clear T)
    (fun _ => rfl) (fun _ _ => rfl) ?_ G.tm.m (program F G) (fun _ => rfl)
    (x := initList G.tm (xs.map G.inputAlphabet.invFun))
    (y := haltList G.tm (ys.map G.outputAlphabet.invFun)) ⟨he⟩
  · intro T i w
    change Function.update (bank F G (tapes [] [] []) clear T) (c F G i) (w.map id) = _
    erw [List.map_id, writeC]

end PrimeTM.Chain


namespace PrimeTM.Chain
open Turing StateTransition

variable (F : First) (G : Second)

private theorem travelA (A : Fin 3 → Word) (B : Bank F.tm.Γ) (C : Bank G.tm.Γ)
    (i : Fin 3) (xs : Word) :
    writeWord (bank F G A B C) (a F G i) (ae F G i) xs =
      bank F G (Function.update A i xs) B C := by
  have h := writeA F G A B C i (xs.map id)
  refine h.trans ?_
  rw [List.map_id]

private theorem travelFi (A : Fin 3 → Word) (xs : Word) :
    writeWord (bank F G A clear clear) (b F G F.tm.k₀) (fi F G) xs =
      bank F G A (fromInput F xs) clear := by
  refine (writeB F G A clear clear F.tm.k₀ (xs.map F.inputAlphabet.symm)).trans ?_
  congr 1
  funext k
  by_cases h : k = F.tm.k₀
  · subst k
    simp [fromInput, initList, Function.update]
  · simp [fromInput, initList, Function.update, h, clear]

private theorem travelFo (A : Fin 3 → Word) (xs : Word) :
    writeWord (bank F G A clear clear) (b F G F.tm.k₁) (fo F G) xs =
      bank F G A (fromOutput F xs) clear := by
  refine (writeB F G A clear clear F.tm.k₁ (xs.map F.outputAlphabet.symm)).trans ?_
  congr 1
  funext k
  by_cases h : k = F.tm.k₁
  · subst k
    simp [fromOutput, haltList, Function.update]
  · simp [fromOutput, haltList, Function.update, h, clear]

private theorem travelGi (A : Fin 3 → Word) (xs : Word) :
    writeWord (bank F G A clear clear) (c F G G.tm.k₀) (gi F G) xs =
      bank F G A clear (secondInput G xs) := by
  refine (writeC F G A clear clear G.tm.k₀ (xs.map G.inputAlphabet.symm)).trans ?_
  congr 1
  funext k
  by_cases h : k = G.tm.k₀
  · subst k
    simp [secondInput, initList, Function.update]
  · simp [secondInput, initList, Function.update, h, clear]

private theorem emptyFirstInput : fromInput F [] = clear := by
  funext k
  by_cases h : k = F.tm.k₀
  · subst k; simp [fromInput, initList, clear]
  · simp [fromInput, initList, h, clear]

private theorem emptyFirstOutput : fromOutput F [] = clear := by
  funext k
  by_cases h : k = F.tm.k₁
  · subst k; simp [fromOutput, haltList, clear]
  · simp [fromOutput, haltList, h, clear]

private theorem emptySecondInput : secondInput G [] = clear := by
  funext k
  by_cases h : k = G.tm.k₀
  · subst k; simp [secondInput, initList, clear]
  · simp [secondInput, initList, h, clear]

/-- Send the power-of-two input to the first machine, preserving the signed suffix. -/
theorem sendFirst (xs tail : Word) :
    During F G (frame F G (some (go F G 0)) (tapes xs tail []) clear clear)
      (frame F G (some (one F G F.tm.main)) (tapes [] tail []) (fromInput F xs) clear)
      (2 * (xs.length + 1)) := by
  have h0 := transfer_run (G := sym F G) (S := Rest F G)
    (a F G 0) (a F G 2) (ae F G 0) (ae F G 2)
    (go F G 0) (go F G 1) (program F G) rfl (by intro h; cases h)
    (idle F G) (bank F G (tapes [] tail []) clear clear) xs []
  have h1 := transfer_run (G := sym F G) (S := Rest F G)
    (a F G 2) (b F G F.tm.k₀) (ae F G 2) (fi F G)
    (go F G 1) (one F G F.tm.main) (program F G) rfl (by intro h; cases h)
    (idle F G) (bank F G (tapes [] tail []) clear clear) xs.reverse []
  simp only [travelA, pu0, pu2, List.append_nil] at h0
  simp only [travelA, pu2, travelFi, emptyFirstInput, List.reverse_reverse,
    List.append_nil, List.length_reverse] at h1
  rw [two_mul]
  exact seq F G h0 h1

/-- Prepend the optimized cost to the signed suffix, restoring the cost's bit order. -/
theorem saveFirst (xs tail : Word) :
    During F G (frame F G (some (go F G 2)) (tapes [] tail []) (fromOutput F xs) clear)
      (frame F G (some (go F G 4)) (tapes [] (xs ++ tail) []) clear clear)
      (2 * (xs.length + 1)) := by
  have h2 := transfer_run (G := sym F G) (S := Rest F G)
    (b F G F.tm.k₁) (a F G 2) (fo F G) (ae F G 2)
    (go F G 2) (go F G 3) (program F G) rfl (by intro h; cases h)
    (idle F G) (bank F G (tapes [] tail []) clear clear) xs []
  have h3 := transfer_run (G := sym F G) (S := Rest F G)
    (a F G 2) (a F G 1) (ae F G 2) (ae F G 1)
    (go F G 3) (go F G 4) (program F G) rfl (by intro h; cases h)
    (idle F G) (bank F G (tapes [] [] []) clear clear) xs.reverse tail
  simp only [travelFo, emptyFirstOutput, travelA, pu2, List.append_nil] at h2
  simp only [travelA, pu1, pu2, List.reverse_reverse, List.length_reverse] at h3
  rw [two_mul]
  exact seq F G h2 h3

/-- Enter the second machine with its comparison word and empty auxiliary stacks. -/
theorem sendSecond (xs : Word) :
    During F G (frame F G (some (go F G 4)) (tapes [] xs []) clear clear)
      (frame F G (some (two F G G.tm.main)) (tapes [] [] []) clear (secondInput G xs))
      (2 * (xs.length + 1)) := by
  have h4 := transfer_run (G := sym F G) (S := Rest F G)
    (a F G 1) (a F G 2) (ae F G 1) (ae F G 2)
    (go F G 4) (go F G 5) (program F G) rfl (by intro h; cases h)
    (idle F G) (bank F G (tapes [] [] []) clear clear) xs []
  have h5 := transfer_run (G := sym F G) (S := Rest F G)
    (a F G 2) (c F G G.tm.k₀) (ae F G 2) (gi F G)
    (go F G 5) (two F G G.tm.main) (program F G) rfl (by intro h; cases h)
    (idle F G) (bank F G (tapes [] [] []) clear clear) xs.reverse []
  simp only [travelA, pu1, pu2, List.append_nil] at h4
  simp only [travelA, pu2, travelGi, emptySecondInput, List.reverse_reverse,
    List.append_nil, List.length_reverse] at h5
  rw [two_mul]
  exact seq F G h4 h5

end PrimeTM.Chain


namespace PrimeTM
open Polynomial OMA.S_mo_206815

/-- First runs the preprocessor, then three round trips via a scratch stack
and the two requested machines. p measures preprocessing time and q bounds
the first machine's output length as a function of its input length. -/
noncomputable def costPoly (p q a b : Polynomial ℕ) : Polynomial ℕ :=
  let u := X + 2
  let v := q.comp u
  let w := v + X
  p + 2 * (u+1) + a.comp u + 2 * (v+1) + 2 * (w+1) + b.comp w

theorem cost_le (p q a b : Polynomial ℕ) (n u v w : ℕ)
    (hu : u ≤ n + 2) (hv : v ≤ q.eval u) (hw : w ≤ v + n) :
    p.eval n + 2*(u+1) + a.eval u + 2*(v+1) + 2*(w+1) + b.eval w ≤
      (costPoly p q a b).eval n := by
  have hv' := hv.trans (poly_mono q hu)
  have hw' := hw.trans (Nat.add_le_add_right hv' _)
  have he : (2 : Polynomial ℕ).eval n = 2 := by simp
  simp only [costPoly, eval_add, eval_mul, eval_comp, eval_X, eval_one, he]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hu 1)) _)
    (poly_mono a hu)) (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hv' 1)))
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hw' 1))) (poly_mono b hw')

/-- Exact signed suffix including its magnitude terminator. -/
def signedTail (z : ℤ) : List (Fin 5) :=
  [if z < 0 then 4 else 0] ++ number z.natAbs

def origWord (w : List (Fin 5)) (z : ℤ) : List (Fin 5) :=
  w ++ [3] ++ [if z < 0 then 4 else 0] ++ number z.natAbs

def powerWord (w : List (Fin 5)) (z : ℤ) : List (Fin 5) :=
  w ++ [3] ++ [0] ++ number (2 ^ (Nat.log 2 z.natAbs + 1))

def compareWord (u : ℕ × ℤ) : List (Fin 5) :=
  number u.1 ++ [if u.2 < 0 then 4 else 0] ++ number u.2.natAbs

theorem compare_length (w : List (Fin 5)) (z : ℤ) (b : ℕ) :
    (compareWord (b,z)).length ≤ (number b).length + (origWord w z).length := by
  simp only [compareWord, origWord, List.length_append]
  omega

end PrimeTM


namespace PrimeTM.Chain
open Turing StateTransition OMA.S_mo_206815

/-- Run the three subroutines, charging exactly for all six transfers.
The first two machines start with no information left by earlier calls
apart from the encoded inputs. The signed suffix lives on its own stack. -/
theorem pipeline (F : First) (G : Second) (w : Word) (z : ℤ) (u : ℕ) (v : Bool)
    (tp tf tg : ℕ)
    (prepOK : Nonempty (EvalsToInTime (TM2.step prepCode)
      ⟨some prepStart, prepInit, tapes (origWord w z) [] []⟩
      (some ⟨none, prepInit, tapes (powerWord w z) (signedTail z) []⟩) tp))
    (firstOK : TM2OutputsInTime F.tm ((powerWord w z).map F.inputAlphabet.invFun)
      (some ((number u).map F.outputAlphabet.invFun)) tf)
    (secondOK : TM2OutputsInTime G.tm ((compareWord (u,z)).map G.inputAlphabet.invFun)
      (some ([v].map G.outputAlphabet.invFun)) tg) :
    Nonempty (TM2OutputsInTime (machine F G)
      ((origWord w z).map (aux F G).inputAlphabet.invFun)
      (some ([v].map (aux F G).outputAlphabet.invFun))
      (tp + 2*((powerWord w z).length+1) + tf + 2*((number u).length+1) +
        2*((compareWord (u,z)).length+1) + tg)) := by
  have a0 := runPrep F G _ _ _ _ prepOK
  have a1 := seq F G a0 (sendFirst F G _ _)
  have a2 := seq F G a1 (runFirst F G _ _ _ _ firstOK)
  have a3 := seq F G a2 (saveFirst F G _ _)
  have join : number u ++ signedTail z = compareWord (u,z) := by
    simp only [signedTail, compareWord, List.append_assoc]
  rw [join] at a3
  have a4 := seq F G a3 (sendSecond F G _)
  have a5 := seq F G a4 (runSecond F G _ _ _ secondOK)
  unfold TM2OutputsInTime
  rw [Option.map_some, start_cfg, finish_cfg]
  exact a5

theorem boundTime {A : Type} {step : A → Option A} {x y : A} {k n : ℕ}
    (e : Nonempty (EvalsToInTime step x (some y) k)) (h : k ≤ n) :
    Nonempty (EvalsToInTime step x (some y) n) := by
  obtain ⟨e⟩ := e
  exact ⟨⟨e.toEvalsTo, e.steps_le_m.trans h⟩⟩

end PrimeTM.Chain

namespace OMA.R_mo_206815_R1
open Turing PrimeTM PrimeTM.Chain OMA.S_mo_206815

/-- Finite-alphabet polynomial composition, including the saved suffix,
its new width field, and the space needed by the intermediate word. -/
theorem compose_machine : H3 := by
  rintro X front z f g ⟨F, hf⟩ ⟨G, hg⟩
  obtain ⟨p, hp⟩ := prep_runs
  obtain ⟨q, hq⟩ := output_bound F
  let A := F.toTM2ComputableAux
  let B := G.toTM2ComputableAux
  let time := costPoly p q F.time G.time
  have allOK (x : X) :
      Nonempty (TM2OutputsInTime (machine A B)
        ((origWord (front x) (z x)).map (aux A B).inputAlphabet.invFun)
        (some ([g (f x, z x)].map (aux A B).outputAlphabet.invFun))
        (time.eval (origWord (front x) (z x)).length)) := by
    have run := hp (front x) (z x)
    have split : front x ++ [3] ++ ([if z x < 0 then (4 : Fin 5) else 0] ++
        number (z x).natAbs) = origWord (front x) (z x) := by
      simp only [origWord, List.append_assoc]
    dsimp only at run
    rw [split] at run
    have res := pipeline A B (front x) (z x) (f x) (g (f x,z x))
      (p.eval (origWord (front x) (z x)).length)
      (F.time.eval (powerWord (front x) (z x)).length)
      (G.time.eval (compareWord (f x,z x)).length)
      run (F.outputsFun x) (G.outputsFun (f x,z x))
    apply boundTime res
    exact cost_le p q F.time G.time _ _ _ _ (normalized_length _ _) (hq x)
      (compare_length (front x) (z x) (f x))
  refine ⟨{ toTM2ComputableAux := aux A B
            time := time
            outputsFun := fun x => Classical.choice (allOK x) }, ?_⟩
  exact bank_finite A B hf hg

end OMA.R_mo_206815_R1

theorem OMA.solution : OMA.R_mo_206815_R1.H3 := OMA.R_mo_206815_R1.compose_machine

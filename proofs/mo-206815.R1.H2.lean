import OMAReductions.R_mo_206815_R1

/-!
# A finite comparison machine for Prime Shuffle
Source: https://mathoverflow.net/questions/206815
Credit: @mk1over137-source
ORCID iD: https://orcid.org/0009-0008-0270-2045

The three-stack machine reverses the left word twice to recover low-bit-first
order. It uses a single borrow bit to compare magnitudes while consuming the
right word. The sign bit gates the result. Its running time is at most three
transitions per input symbol, including separators.
-/

namespace OMA.R_mo_206815_R1

open OMA.S_mo_206815
open Turing

namespace SignedCompare

/-- The first number is read from the input stack into the work stack,
then reversed onto the output stack for a low-bit-first comparison. -/
inductive Port where
  | src | work | dst
  deriving DecidableEq

open Port

instance : Fintype Port where
  elems := {src, work, dst}
  complete k := by cases k <;> simp

abbrev alphabet : Port → Type
  | src => Fin 5
  | work | dst => Bool

inductive Phase where
  | collect | restore | compareBits
  deriving DecidableEq

open Phase

instance : Fintype Phase where
  elems := {collect, restore, compareBits}
  complete k := by cases k <;> simp

structure Reg where
  negative : Bool
  borrow : Bool
  left : Option Bool
  right : Fin 5
  deriving Fintype

def ready (negative borrow : Bool) : Reg :=
  ⟨negative, borrow, none, 0⟩

def clean : Reg := ready false false

def bitSymbol (b : Bool) : Fin 5 := if b then 1 else 0

def digit (d : Fin 5) : Bool := d == 1

def nextBorrow (x y b : Bool) : Bool :=
  decide (x.toNat < y.toNat + b.toNat)

def advance (r : Reg) : Reg :=
  ready r.negative (nextBorrow (r.left.getD false) (digit r.right) r.borrow)

abbrev Instruction := TM2.Stmt alphabet Phase Reg
abbrev Config := TM2.Cfg alphabet Phase Reg

def advanceAndLoop : Instruction :=
  .load advance (.goto (fun _ => compareBits))

/-- The comparison loop reads missing bits as zero. When the right number
ends first, its final separator remains on the stack until the final step. -/
def program : Phase → Instruction
  | collect =>
    .pop src (fun r d => { r with right := d.getD 2 })
      (.branch (fun r => r.right == 2)
        (.pop src (fun _ d => ready (d.getD 0 == 4) false)
          (.goto (fun _ => restore)))
        (.push work (fun r => digit r.right)
          (.load (fun _ => clean) (.goto (fun _ => collect)))))
  | restore =>
    .pop work (fun r b => { r with left := b })
      (.branch (fun r => r.left.isSome)
        (.push dst (fun r => r.left.getD false)
          (.load (fun r => ready r.negative false) (.goto (fun _ => restore))))
        (.goto (fun _ => compareBits)))
  | compareBits =>
    .pop dst (fun r b => { r with left := b })
      (.peek src (fun r d => { r with right := d.getD 2 })
        (.branch (fun r => r.right == 2)
          (.branch (fun r => r.left.isSome)
            advanceAndLoop
            (.pop src (fun r _ => r)
              (.push dst (fun r => !r.negative && r.borrow)
                (.load (fun _ => clean) .halt))))
          (.pop src (fun r _ => r) advanceAndLoop)))

def machine : FinTM2 where
  K := Port
  k₀ := src
  k₁ := dst
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype (Fin 5))
  Λ := Phase
  main := collect
  σ := Reg
  initialState := clean
  m := program

def tapes (i : List (Fin 5)) (w o : List Bool) : ∀ k, List (alphabet k)
  | src => i
  | work => w
  | dst => o

theorem s_src (i : List (Fin 5)) (w o : List Bool) : tapes i w o src = i := rfl
theorem s_work (i : List (Fin 5)) (w o : List Bool) : tapes i w o work = w := rfl
theorem s_dst (i : List (Fin 5)) (w o : List Bool) : tapes i w o dst = o := rfl

theorem update_src (i j : List (Fin 5)) (w o : List Bool) :
    Function.update (tapes i w o) src j = tapes j w o := by
  funext k
  cases k <;> rfl

theorem update_work (i : List (Fin 5)) (w o k : List Bool) :
    Function.update (tapes i w o) work k = tapes i k o := by
  funext a
  cases a <;> rfl

theorem update_dst (i : List (Fin 5)) (w o k : List Bool) :
    Function.update (tapes i w o) dst k = tapes i w k := by
  funext a
  cases a <;> rfl

def config (p : Phase) (s : Reg) (i : List (Fin 5)) (w o : List Bool) : Config :=
  ⟨some p, s, tapes i w o⟩

def doneCfg (answer : Bool) : Config := ⟨none, clean, tapes [] [] [answer]⟩

def word (l : List Bool) : List (Fin 5) := l.map bitSymbol ++ [2]

def signedWord (neg : Bool) (ys : List Bool) : List (Fin 5) :=
  (if neg then 4 else 0) :: word ys

def start (xs : List Bool) (neg : Bool) (ys : List Bool) (w : List Bool) : Config :=
  config collect clean (word xs ++ signedWord neg ys) w []

def revCfg (neg : Bool) (ys w o : List Bool) : Config :=
  config restore (ready neg false) (word ys) w o

def cmpCfg (neg b : Bool) (xs ys : List Bool) : Config :=
  config compareBits (ready neg b) (word ys) [] xs

theorem collect_cons (x : Bool) (xs : List Bool) (n : Bool) (ys w : List Bool) :
    TM2.step program (start (x :: xs) n ys w) = some (start xs n ys (x :: w)) := by
  cases x <;> simp [start, word, config, program, s_src, s_work,
    bitSymbol, digit, update_src, update_work]

theorem collect_nil (n : Bool) (ys w : List Bool) :
    TM2.step program (start [] n ys w) = some (revCfg n ys w []) := by
  cases n <;> simp [start, revCfg, signedWord, word, config, program, s_src, s_work, update_src]

theorem restore_cons (n : Bool) (ys : List Bool) (x : Bool) (w o : List Bool) :
    TM2.step program (revCfg n ys (x :: w) o) = some (revCfg n ys w (x :: o)) := by
  simp [revCfg, config, program, s_work, s_dst, ready, update_work, update_dst]

theorem restore_nil (n : Bool) (ys o : List Bool) :
    TM2.step program (revCfg n ys [] o) = some (cmpCfg n false o ys) := by
  simp [revCfg, cmpCfg, config, program, s_work, s_dst, ready, update_work]

theorem cmp_both (n b x y : Bool) (xs ys : List Bool) :
    TM2.step program (cmpCfg n b (x :: xs) (y :: ys)) =
      some (cmpCfg n (nextBorrow x y b) xs ys) := by
  cases y <;> simp [cmpCfg, word, config, program, s_src, s_dst,
    update_src, update_dst, advanceAndLoop, advance, ready, digit, bitSymbol]

theorem cmp_left (n b x : Bool) (xs : List Bool) :
    TM2.step program (cmpCfg n b (x :: xs) []) =
      some (cmpCfg n (nextBorrow x false b) xs []) := by
  simp [cmpCfg, word, config, program, s_src, s_dst,
    update_src, update_dst, advanceAndLoop, advance, ready, digit]

theorem cmp_right (n b y : Bool) (ys : List Bool) :
    TM2.step program (cmpCfg n b [] (y :: ys)) =
      some (cmpCfg n (nextBorrow false y b) [] ys) := by
  cases y <;> simp [cmpCfg, word, config, program, s_src, s_dst,
    update_src, update_dst, advanceAndLoop, advance, ready, digit, bitSymbol]

theorem cmp_none (n b : Bool) :
    TM2.step program (cmpCfg n b [] []) = some (doneCfg (!n && b)) := by
  simp [cmpCfg, word, config, program, s_src, s_dst,
    update_src, update_dst, ready, doneCfg]

/-- Numeric content of a least-significant-bit-first word. -/
def val : List Bool → ℕ
  | [] => 0
  | d :: ds => 2 * val ds + d.toNat

theorem val_bits (m : ℕ) : val m.bits = m := by
  induction m using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h, val, ih, Nat.bit_val]

def cmp (b : Bool) (xs ys : List Bool) : Bool :=
  decide (val xs < val ys + b.toNat)

theorem borrow_step (b x y : Bool) (a c : ℕ) :
    decide (2*a+x.toNat < 2*c+y.toNat + b.toNat) =
      decide (a < c + (nextBorrow x y b).toNat) := by
  cases b <;> cases x <;> cases y <;> simp [nextBorrow] <;> omega

theorem cmp_cons_both (b x y : Bool) (xs ys : List Bool) :
    cmp b (x :: xs) (y :: ys) = cmp (nextBorrow x y b) xs ys := by
  exact borrow_step b x y (val xs) (val ys)

theorem cmp_cons_left (b x : Bool) (xs : List Bool) :
    cmp b (x :: xs) [] = cmp (nextBorrow x false b) xs [] := by
  exact borrow_step b x false (val xs) 0

theorem cmp_cons_right (b y : Bool) (ys : List Bool) :
    cmp b [] (y :: ys) = cmp (nextBorrow false y b) [] ys := by
  exact borrow_step b false y 0 (val ys)

theorem cmp_empty (b : Bool) : cmp b [] [] = b := by
  cases b <;> rfl

/-- Exact time, in complete transitions between labels. -/
def runs (steps : ℕ) (a z : Config) : Prop :=
  (flip Bind.bind (TM2.step program))^[steps] (some a) = some z

theorem prepend {a b c : Config} {d : ℕ} (h : TM2.step program a = some b)
    (h' : runs d b c) : runs (d+1) a c := by
  unfold runs
  rw [Function.iterate_succ_apply]
  change (flip Bind.bind (TM2.step program))^[d] (TM2.step program a) = some c
  rw [h]
  exact h'

theorem concat {a b c : Config} {i j : ℕ} (h : runs i a b) (h' : runs j b c) :
    runs (j+i) a c := by
  unfold runs at *
  rw [Function.iterate_add_apply, h, h']

theorem read_time (xs : List Bool) (n : Bool) (ys w : List Bool) :
    runs (xs.length + 1) (start xs n ys w) (revCfg n ys (xs.reverse ++ w) []) := by
  induction xs generalizing w with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append]
    exact collect_nil n ys w
  | cons x xs ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact prepend (collect_cons x xs n ys w) (ih (x :: w))

theorem reverse_time (n : Bool) (ys w o : List Bool) :
    runs (w.length + 1) (revCfg n ys w o) (cmpCfg n false (w.reverse ++ o) ys) := by
  induction w generalizing o with
  | nil =>
    simp only [List.length_nil, List.reverse_nil, List.nil_append]
    exact restore_nil n ys o
  | cons x w ih =>
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact prepend (restore_cons n ys x w o) (ih (x :: o))

theorem compare_time (n b : Bool) (xs ys : List Bool) :
    runs (max xs.length ys.length + 1)
      (cmpCfg n b xs ys) (doneCfg (!n && cmp b xs ys)) := by
  induction xs generalizing ys b with
  | nil =>
    induction ys generalizing b with
    | nil =>
      rw [cmp_empty]
      exact cmp_none n b
    | cons y ys ih =>
      rw [cmp_cons_right, List.length_nil, List.length_cons, Nat.zero_max]
      have h := ih (nextBorrow false y b)
      rw [List.length_nil, Nat.zero_max] at h
      exact prepend (cmp_right n b y ys) h
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [cmp_cons_left, List.length_nil, List.length_cons, Nat.max_zero]
      have h := ih (nextBorrow x false b) []
      rw [List.length_nil, Nat.max_zero] at h
      exact prepend (cmp_left n b x xs) h
    | cons y ys =>
      rw [cmp_cons_both, List.length_cons, List.length_cons, Nat.succ_max_succ]
      exact prepend (cmp_both n b x y xs ys) (ih (nextBorrow x y b) ys)

theorem all_phases (xs : List Bool) (n : Bool) (ys : List Bool) :
    runs (max xs.length ys.length + 1 + (xs.length + 1 + (xs.length + 1)))
      (start xs n ys []) (doneCfg (!n && cmp false xs ys)) := by
  have h₁ := read_time xs n ys []
  rw [List.append_nil] at h₁
  have h₂ := reverse_time n ys xs.reverse []
  rw [List.length_reverse, List.append_nil, List.reverse_reverse] at h₂
  exact concat (concat h₁ h₂) (compare_time n false xs ys)

def input (u : ℕ × ℤ) : List (Fin 5) :=
  number u.1 ++ [if u.2 < 0 then 4 else 0] ++ number u.2.natAbs

def result (u : ℕ × ℤ) : Bool := decide ((u.1 : ℤ) < u.2)

theorem input_start (u : ℕ × ℤ) :
    initList machine (input u) = start u.1.bits (decide (u.2 < 0)) u.2.natAbs.bits [] := by
  unfold initList start config
  congr 1
  funext k
  cases k with
  | src =>
    change input u = word u.1.bits ++ signedWord (decide (u.2 < 0)) u.2.natAbs.bits
    simp [input, number, word, signedWord]
    rfl
  | work | dst => rfl

theorem halt_output (b : Bool) : haltList machine [b] = doneCfg b := by
  unfold haltList doneCfg
  congr 1
  funext k
  cases k <;> rfl

theorem signs (u : ℕ × ℤ) :
    (!decide (u.2 < 0) && cmp false u.1.bits u.2.natAbs.bits) = result u := by
  simp only [cmp, val_bits, Bool.toNat_false, Nat.add_zero, result]
  by_cases hn : u.2 < 0
  · simp [hn, show ¬((u.1 : ℤ) < u.2) by omega]
  · simp [hn]
    omega

theorem run_input (u : ℕ × ℤ) :
    runs (max u.1.bits.length u.2.natAbs.bits.length + 1 +
      (u.1.bits.length + 1 + (u.1.bits.length + 1)))
      (initList machine (input u)) (haltList machine [result u]) := by
  rw [input_start, halt_output, ← signs]
  exact all_phases _ _ _

theorem time_bound (u : ℕ × ℤ) :
    (max u.1.bits.length u.2.natAbs.bits.length + 1 +
      (u.1.bits.length + 1 + (u.1.bits.length + 1))) ≤
      (3 * Polynomial.X : Polynomial ℕ).eval (input u).length := by
  simp [input, number]
  omega

end SignedCompare

open SignedCompare

/-- Comparison uses at most three transitions per input symbol. -/
theorem compare_machine : H2 := by
  let M : Turing.TM2ComputableInPolyTime input (fun b : Bool => [b]) result :=
    { tm := machine
      inputAlphabet := Equiv.refl (Fin 5)
      outputAlphabet := Equiv.refl Bool
      time := 3 * Polynomial.X
      outputsFun := fun u => {
        steps := max u.1.bits.length u.2.natAbs.bits.length + 1 +
          (u.1.bits.length + 1 + (u.1.bits.length + 1))
        evals_in_steps := by
          let P (xs : List (Fin 5)) := runs
            (max u.1.bits.length u.2.natAbs.bits.length + 1 +
              (u.1.bits.length + 1 + (u.1.bits.length + 1)))
            (initList machine xs) (haltList machine [result u])
          change P ((input u).map id)
          rw [List.map_id]
          exact run_input u
        steps_le_m := time_bound u } }
  refine ⟨M, ?_⟩
  change ∀ k : Port, Finite (alphabet k)
  intro k
  cases k <;> simp [alphabet] <;> infer_instance

end OMA.R_mo_206815_R1

theorem OMA.solution : OMA.R_mo_206815_R1.H2 := OMA.R_mo_206815_R1.compare_machine

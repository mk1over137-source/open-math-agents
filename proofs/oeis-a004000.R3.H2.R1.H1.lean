import OMAReductions.R_oeis_a004000_R3_H2_R1

-- Credit: @Interne52105110, original finite RATS proof in PR #220363.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/220363
-- Statement: @Dugongue, https://oeis.org/A004000

/-!
Check monotone lists of nonzero decimal digits recursively, without constructing
the intervening natural numbers. The accepted orbits reach one of five checked
periodic points. Insertion sort supplies a kernel-computable RATS step.
-/

namespace A004000ResidueThree

open OMA.S_oeis_a004000

private def single (m : ℕ) : ℕ :=
  Nat.ofDigits 10 ((Nat.digits 10 (m + rev m)).insertionSort (· ≤ ·)).reverse

private theorem single_eq : single = rats := by
  funext m
  unfold single rats sortDigits
  rw [List.mergeSort_eq_insertionSort]

private def step (m : ℕ) : ℕ := single (single m)

private theorem step_eq : step = rats^[2] := by
  funext m
  simp only [step, single_eq, Function.iterate_succ_apply', Function.iterate_zero_apply]

private def anchor (m : ℕ) : Bool := decide (m = 111 ∨ m = 156 ∨ m = 11127 ∨ m = 11667 ∨ m = 55556688)

private theorem anchor_period {m : ℕ} (h : anchor m = true) :
    ∃ i p : ℕ, 0 < p ∧ (rats^[2])^[i + p] m = (rats^[2])^[i] m := by
  have ho : m = 111 ∨ m = 156 ∨ m = 11127 ∨ m = 11667 ∨ m = 55556688 := of_decide_eq_true h
  rw [← step_eq]
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 4, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide⟩
  · exact ⟨0, 7, by decide, by decide⟩

private def hit : ℕ → ℕ → Bool
  | 0, m => anchor m
  | fuel + 1, m => anchor m || hit fuel (step m)

private theorem hit_sound {fuel m : ℕ} (h : hit fuel m = true) :
    ∃ i p : ℕ, 0 < p ∧ (rats^[2])^[i + p] m = (rats^[2])^[i] m := by
  induction fuel generalizing m with
  | zero => exact anchor_period h
  | succ fuel ih =>
    simp only [hit, Bool.or_eq_true] at h
    rcases h with ha | hs
    · exact anchor_period ha
    · obtain ⟨i, p, hp, he⟩ := ih hs
      rw [step_eq, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply] at he
      exact ⟨i + 1, p, hp, by simpa only [Nat.add_right_comm] using he⟩

private def wordsCheck (test : List ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => test []
  | n + 1, hi => (List.range hi).all fun d =>
    wordsCheck (fun tail => test ((d + 1) :: tail)) n (d + 1)

private theorem wordsCheck_sound {l : List ℕ} {hi : ℕ} {test : List ℕ → Bool}
    (hs : l.SortedGE) (hd : ∀ x ∈ l, 0 < x ∧ x ≤ hi)
    (hc : wordsCheck test l.length hi = true) : test l = true := by
  induction l generalizing hi test with
  | nil => exact hc
  | cons d l ih =>
    have hpair := List.pairwise_cons.mp hs.pairwise
    have hdi := hd d (by simp)
    have he : d - 1 + 1 = d := by omega
    simp only [List.length_cons, wordsCheck, List.all_eq_true] at hc
    have hn := hc (d - 1) (List.mem_range.mpr (by omega))
    rw [he] at hn
    exact ih hpair.2.sortedGE
      (fun x hx => ⟨(hd x (List.mem_cons_of_mem _ hx)).1, hpair.1 x hx⟩) hn

private def checkWord (l : List ℕ) : Bool :=
  if l.sum % 9 = 3 then hit 24 (Nat.ofDigits 10 l) else true

-- Split by tail length and leading digit. Keep each finite computation in
-- its own kernel-checked lemma so the 54 cases can be checked separately.
set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem blocks {n d : ℕ} (hn : n ≤ 5) (hd : 0 < d) (hd9 : d ≤ 9) :
    wordsCheck (fun l => checkWord (d :: l)) n d = true := by
  interval_cases n <;> interval_cases d <;> (as_aux_lemma => decide +kernel)

theorem finite : OMA.R_oeis_a004000_R3_H2_R1.H1 := by
  intro m hsort hmod hlen
  have hm : m ≠ 0 := by
    intro h
    subst m
    simp at hmod
  have hnonempty : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  have hpos (d : ℕ) (hd : d ∈ Nat.digits 10 m) : 0 < d :=
    (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hm)).trans_le
      (hsort.pairwise.rel_getLast hd)
  obtain ⟨d, l, he⟩ := List.exists_cons_of_ne_nil hnonempty
  have hd : d ∈ Nat.digits 10 m := by rw [he]; simp
  have hmax : d ≤ 9 := Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hd)
  have hsize : l.length ≤ 5 := by rw [he] at hlen; simp only [List.length_cons] at hlen; omega
  have hpair := List.pairwise_cons.mp ((he ▸ hsort : (d :: l).SortedGE).pairwise)
  have hbound (x : ℕ) (hx : x ∈ l) : 0 < x ∧ x ≤ d :=
    ⟨hpos x (by rw [he]; exact List.mem_cons_of_mem d hx), hpair.1 x hx⟩
  have hc : checkWord (d :: l) = true :=
    wordsCheck_sound (l := l) (hi := d) (test := fun tail => checkWord (d :: tail))
      hpair.2.sortedGE hbound (blocks hsize (hpos d hd) hmax)
  have hm' : Nat.ofDigits 10 (d :: l) = m := by rw [← he, Nat.ofDigits_digits]
  have hsum : (d :: l).sum % 9 = 3 := by
    have hnine := Nat.modEq_nine_digits_sum m
    change m % 9 = (Nat.digits 10 m).sum % 9 at hnine
    rw [← he, ← hnine, hmod]
  unfold checkWord at hc
  rw [if_pos hsum, hm'] at hc
  exact hit_sound hc

end A004000ResidueThree

theorem OMA.solution : OMA.R_oeis_a004000_R3_H2_R1.H1 := A004000ResidueThree.finite

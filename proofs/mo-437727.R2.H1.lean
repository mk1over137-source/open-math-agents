import OMAReductions.R_mo_437727_R2

/-!
# Even-output case for iterated prime-factor concatenation

Proves `OMA.R_mo_437727_R2.H1`: for composite `x > 1`, `step x > 1`, and if
`2 ∣ step x` then `4 ∣ x` and `¬ 4 ∣ step x`.

Writing `x.primeFactorsList` as `init ++ [q]`, the last digit of `step x`
agrees with the last digit of the largest prime factor `q`, because `10 ∣ 10 ^ d`
for `d ≥ 1`. Thus `2 ∣ step x` forces `q = 2`. Since `primeFactorsList` is
sorted with all elements `≥ 2`, every factor equals `2`. Because `x` is
composite there are at least two factors, so `4 ∣ x` and the list ends in
`[2, 2]`, giving `step x ≡ 22 ≡ 2 (mod 4)`.
-/

open OMA.S_mo_437727

private abbrev g (acc p : ℕ) : ℕ :=
  acc * 10 ^ (Nat.digits 10 p).length + p

private lemma digits_len_pos {p : ℕ} (hp : 0 < p) : 0 < (Nat.digits 10 p).length := by
  exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne')

private lemma digits_len_two : (Nat.digits 10 2).length = 1 := by
  decide

private lemma foldl_ge_two : ∀ (l : List ℕ) (acc : ℕ), 2 ≤ acc → (∀ p ∈ l, p.Prime) →
    2 ≤ l.foldl g acc
  | [], acc, hacc, _ => hacc
  | p :: rest, acc, _, hp => by
    simp only [List.foldl_cons]
    apply foldl_ge_two rest
    · have hp2 : 2 ≤ p := (hp p (by simp)).two_le
      dsimp [g]
      omega
    · intro q hq
      exact hp q (by simp [hq])

private lemma primeFactorsList_length_ge_two {x : ℕ} (hx : 1 < x) (hnp : ¬ x.Prime) :
    2 ≤ x.primeFactorsList.length := by
  have hne : x.primeFactorsList ≠ [] := by
    intro h
    have hprod := Nat.prod_primeFactorsList (by omega : x ≠ 0)
    rw [h] at hprod
    simp at hprod
    omega
  have hne1 : x.primeFactorsList.length ≠ 1 := by
    intro h1
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h1
    have hprod := Nat.prod_primeFactorsList (by omega : x ≠ 0)
    rw [hp] at hprod
    simp only [List.prod_singleton] at hprod
    have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hp]; simp)
    rw [← hprod] at hnp
    exact hnp hpp
  have hpos : 0 < x.primeFactorsList.length := List.length_pos_iff.mpr hne
  omega

private lemma eq_two_of_last_two {l : List ℕ} (hsorted : l.Pairwise (· ≤ ·))
    (hprime : ∀ p ∈ l, p.Prime) (init : List ℕ) (h : l = init ++ [2]) :
    ∀ p ∈ l, p = 2 := by
  intro p hp
  have hp2 : 2 ≤ p := (hprime p hp).two_le
  rw [h] at hp hsorted
  rcases List.mem_append.mp hp with hinit | hlast
  · have hle : p ≤ 2 := by
      have := List.pairwise_append.mp hsorted
      exact this.2.2 p hinit 2 (by simp)
    omega
  · simp at hlast
    exact hlast

theorem OMA.solution : OMA.R_mo_437727_R2.H1 := by
  intro x hx hnp
  let l := x.primeFactorsList
  have hlen : 2 ≤ l.length := primeFactorsList_length_ge_two hx hnp
  have hprime : ∀ p ∈ l, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactorsList hp
  have hsorted : l.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted x).pairwise
  have hprod : l.prod = x := Nat.prod_primeFactorsList (by omega : x ≠ 0)
  constructor
  · have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨p, rest, hpr⟩ := List.exists_cons_of_ne_nil hne
    change 1 < l.foldl g 0
    rw [hpr, List.foldl_cons]
    have hp2 : 2 ≤ p := (hprime p (by rw [hpr]; simp)).two_le
    have hge : 2 ≤ rest.foldl g (g 0 p) := by
      apply foldl_ge_two rest (g 0 p)
      · dsimp [g]; omega
      · intro q hq; exact hprime q (by rw [hpr]; simp [hq])
    omega
  · intro hdvd
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    let q := l.getLast hne
    let init := l.dropLast
    have hsplit : l = init ++ [q] := (List.dropLast_append_getLast hne).symm
    have hqp : q.Prime := hprime q (by rw [hsplit]; simp)
    have hstep : step x = init.foldl g 0 * 10 ^ (Nat.digits 10 q).length + q := by
      change l.foldl g 0 = _
      rw [hsplit, List.foldl_append]
      rfl
    have h2ten : 2 ∣ 10 ^ (Nat.digits 10 q).length :=
      dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (digits_len_pos hqp.pos).ne')
    have h2q : 2 ∣ q := by
      rw [hstep] at hdvd
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h2ten _)).mp hdvd
    have hq2 : q = 2 := by
      rcases hqp.eq_one_or_self_of_dvd 2 h2q with h1 | h2
      · norm_num at h1
      · exact h2.symm
    rw [hq2] at hsplit
    have hall2 : ∀ p ∈ l, p = 2 := eq_two_of_last_two hsorted hprime init hsplit
    have hinit_len : 1 ≤ init.length := by
      have := congrArg List.length hsplit
      simp only [List.length_append, List.length_singleton] at this
      omega
    have hinit_ne : init ≠ [] := List.ne_nil_of_length_pos (by omega)
    let pre := init.dropLast
    have hinit_split : init = pre ++ [init.getLast hinit_ne] :=
      (List.dropLast_append_getLast hinit_ne).symm
    have hlast2 : init.getLast hinit_ne = 2 :=
      hall2 _ (by rw [hsplit]; exact List.mem_append_left _ (List.getLast_mem hinit_ne))
    rw [hlast2] at hinit_split
    constructor
    · rw [← hprod, hsplit, hinit_split]
      simp only [List.append_assoc, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
      exact ⟨pre.prod, by ring⟩
    · rw [hstep, hq2, hinit_split, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, g, digits_len_two, pow_one]
      omega

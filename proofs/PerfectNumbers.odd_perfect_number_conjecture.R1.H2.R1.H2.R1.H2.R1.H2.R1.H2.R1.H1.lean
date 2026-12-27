import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Vacuous proof: an odd `n` with at least 7 distinct prime factors has all of them at
least `3`, so `n ≥ 3 ^ 7 = 2187 > 300`.
-/

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hle _ hodd hcard _
  exfalso
  have hn0 : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    simp at hcard
  have h3 : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have h2 := hpp.two_le
    by_contra hlt
    have hp2 : p = 2 := by omega
    subst hp2
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
  have hpow : 3 ^ 7 ≤ 3 ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) hcard
  have hprod : 3 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' h3
  have hdvd : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)
  omega

import OMAReductions.R_WilsonPrime_infinitely_many_wilson_primes_R2
import Mathlib

theorem OMA.solution : OMA.R_WilsonPrime_infinitely_many_wilson_primes_R2.H1 := by
  intro p hp hp5
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hpe : Even (p - 1) := by rcases hp_odd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  have hpo : Odd (p - 2) := by rcases hp_odd with ⟨m, rfl⟩; exact ⟨m - 1, by omega⟩
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
    push_cast at this
    simpa [sq] using this
  let q : ℕ → ℕ := fun a => (a ^ (p - 1) - 1) / p
  have hq_eq : ∀ a ∈ Finset.Icc 1 (p - 1), a ^ (p - 1) = 1 + p * q a := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hap : a < p := by have := (Finset.mem_Icc.mp ha).2; omega
    have hndvd : ¬ p ∣ a := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hcast : ((a : ZMod p) ^ (p - 1)) = 1 :=
      ZMod.pow_card_sub_one_eq_one (by rwa [Ne, ZMod.natCast_eq_zero_iff])
    have hmod : a ^ (p - 1) ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact hcast
    have hge1 : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ ha1
    have hdvd : p ∣ a ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' hge1).mp hmod.symm
    have hm : p * q a = a ^ (p - 1) - 1 := Nat.mul_div_cancel' hdvd
    omega
  have hprod_rhs : (∏ a ∈ Finset.Icc 1 (p - 1), (a ^ (p - 1) : ZMod (p ^ 2))) =
      1 + (p : ZMod (p ^ 2)) * ((∑ a ∈ Finset.Icc 1 (p - 1), q a : ℕ) : ZMod (p ^ 2)) := by
    have hgen : ∀ s : Finset ℕ,
        (∏ a ∈ s, (1 + (p : ZMod (p ^ 2)) * (q a : ZMod (p ^ 2)))) =
          1 + (p : ZMod (p ^ 2)) * ∑ a ∈ s, (q a : ZMod (p ^ 2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
        calc
          (1 + (p : ZMod (p ^ 2)) * (q a : ZMod (p ^ 2))) *
              (1 + (p : ZMod (p ^ 2)) * ∑ b ∈ s, (q b : ZMod (p ^ 2)))
              = 1 + (p : ZMod (p ^ 2)) * ((q a : ZMod (p ^ 2)) + ∑ b ∈ s, (q b : ZMod (p ^ 2))) +
                  ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
                    ((q a : ZMod (p ^ 2)) * ∑ b ∈ s, (q b : ZMod (p ^ 2))) := by ring
          _ = 1 + (p : ZMod (p ^ 2)) * ((q a : ZMod (p ^ 2)) + ∑ b ∈ s, (q b : ZMod (p ^ 2))) := by
              rw [hp2, zero_mul, add_zero]
    rw [Nat.cast_sum, ← hgen (Finset.Icc 1 (p - 1))]
    apply Finset.prod_congr rfl
    intro a ha
    have h := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) (hq_eq a ha)
    push_cast at h
    exact h
  have hfac_prod : ∀ m : ℕ, ∏ a ∈ Finset.Icc 1 m, a = m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ, mul_comm]
  have hprod_lhs : (∏ a ∈ Finset.Icc 1 (p - 1), (a ^ (p - 1) : ZMod (p ^ 2))) =
      (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) ^ (p - 1) := by
    rw [Finset.prod_pow]
    congr 1
    rw [← Nat.cast_prod, hfac_prod (p - 1)]
  have hwilson_dvd : p ∣ (p - 1).factorial + 1 := by
    have hw : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hw]
    ring
  obtain ⟨w, hw⟩ := hwilson_dvd
  have hfac_cast : (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)) - 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hw
    push_cast at h
    linear_combination h
  have hpow_lhs : (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) ^ (p - 1) =
      1 + (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)) := by
    rw [hfac_cast]
    have hgen : ∀ n : ℕ, ∀ x : ZMod (p ^ 2),
        ((p : ZMod (p ^ 2)) * x - 1) ^ n =
          (-1 : ZMod (p ^ 2)) ^ n +
            (n : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ (n - 1) * ((p : ZMod (p ^ 2)) * x) := by
      intro n x
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ ((p : ZMod (p ^ 2)) * x - 1) n, ih]
        cases n with
        | zero => simp; ring
        | succ m =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          have hstep : (-1 : ZMod (p ^ 2)) ^ (m + 1) = (-1 : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ m := by
            rw [pow_succ]; ring
          calc
            ((-1 : ZMod (p ^ 2)) ^ (m + 1) +
                ((m : ZMod (p ^ 2)) + 1) * (-1 : ZMod (p ^ 2)) ^ m * ((p : ZMod (p ^ 2)) * x)) *
                ((p : ZMod (p ^ 2)) * x - 1)
                = -(-1 : ZMod (p ^ 2)) ^ (m + 1) +
                    (-1 : ZMod (p ^ 2)) ^ (m + 1) * ((p : ZMod (p ^ 2)) * x) -
                    ((m : ZMod (p ^ 2)) + 1) * (-1 : ZMod (p ^ 2)) ^ m * ((p : ZMod (p ^ 2)) * x) +
                    ((m : ZMod (p ^ 2)) + 1) * (-1 : ZMod (p ^ 2)) ^ m * x * x *
                      ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
            _ = (-1 : ZMod (p ^ 2)) ^ (m + 2) +
                    ((m : ZMod (p ^ 2)) + 1 + 1) * (-1 : ZMod (p ^ 2)) ^ (m + 1) *
                      ((p : ZMod (p ^ 2)) * x) := by
                rw [hp2, mul_zero, add_zero, hstep]
                ring
    rw [hgen (p - 1) (w : ZMod (p ^ 2)), hpe.neg_one_pow,
      show p - 1 - 1 = p - 2 by omega, hpo.neg_one_pow]
    have hc : ((p - 1 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hc]
    calc
      1 + ((p : ZMod (p ^ 2)) - 1) * (-1) * ((p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)))
          = 1 + (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)) -
              (w : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
      _ = 1 + (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)) := by rw [hp2, mul_zero, sub_zero]
  have heq_z : (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ((∑ a ∈ Finset.Icc 1 (p - 1), q a : ℕ) : ZMod (p ^ 2)) := by
    have h := hpow_lhs.symm.trans (hprod_lhs.symm.trans hprod_rhs)
    linear_combination h
  have hiff_z : (p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)) = 0 ↔
      (p : ZMod (p ^ 2)) * ((∑ a ∈ Finset.Icc 1 (p - 1), q a : ℕ) : ZMod (p ^ 2)) = 0 := by
    rw [heq_z]
  have hmul_zero : ∀ m : ℕ, (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) = 0 ↔ p ∣ m := by
    intro m
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, sq]
    exact Nat.mul_dvd_mul_iff_left hp_pos
  have hlhs_iff : p ^ 2 ∣ (p - 1).factorial + 1 ↔ p ∣ w := by
    rw [hw, sq]
    exact Nat.mul_dvd_mul_iff_left hp_pos
  rw [hlhs_iff, ← hmul_zero w, hiff_z, hmul_zero]

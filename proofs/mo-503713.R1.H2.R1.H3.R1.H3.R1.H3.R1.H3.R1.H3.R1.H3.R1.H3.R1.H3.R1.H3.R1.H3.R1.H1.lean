import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
open Polynomial Finset

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n c
  -- Each block is symmetric about degree n.
  let block (k : Fin (n+1)) : ℤ[X] :=
    C (-c k) * ∑ i ∈ Ico k.val (2*n+1-k.val), X ^ i
  have cf (k : Fin (n+1)) (m : ℕ) :
      (block k).coeff m = if k.val ≤ m ∧ m < 2*n+1-k.val then -c k else 0 := by
    simp only [block, coeff_C_mul, finsetSum_coeff, coeff_X_pow, sum_ite_eq, mem_Ico]
    split <;> simp
  refine ⟨∑ k, block k, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [finsetSum_coeff]
    apply sum_eq_zero
    intro k _
    rw [cf, if_neg (by omega)]
  · rw [← coeff_zero_eq_eval_zero, finsetSum_coeff, sum_eq_single_of_mem
      (⟨0, Nat.zero_lt_succ n⟩ : Fin (n+1)) (mem_univ _)]
    · simp [cf]
    intro k _ hk
    have h : k.val ≠ 0 := fun he => hk (Fin.ext he)
    rw [cf, if_neg (by omega)]
  · intro m hm
    rw [finsetSum_coeff, finsetSum_coeff]
    apply sum_congr rfl
    intro k _
    rw [cf, cf]
    split_ifs <;> first | rfl | omega
  · rw [Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro k _
    dsimp [block]
    rw [sum_Ico_eq_sub _ (by omega), mul_left_comm, mul_sub, mul_geom_sum,
      mul_geom_sum, C_neg]
    ring

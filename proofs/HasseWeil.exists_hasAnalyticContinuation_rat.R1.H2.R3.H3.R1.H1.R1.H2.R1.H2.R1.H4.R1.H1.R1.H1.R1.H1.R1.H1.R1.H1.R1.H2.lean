import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
open Matrix

/-! The second commutator is scalar multiplication on the trace-orthogonal
complement of the span of the identity and F. Work without division by 2. -/

private lemma twice {k : Type} [Field k] (F C : Matrix (Fin 2) (Fin 2) k) :
    F * (F * (C * F) - C * F * F) - (F * (C * F) - C * F * F) * F =
      (F.trace ^ 2 - 4 * F.det) • (C * F) +
      (2 * F.det * C.trace - F.trace * (C * F).trace) • F +
      (2 * F.det * (C * F).trace - F.trace * F.det * C.trace) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro k _ F C hF hC
  constructor
  · intro h
    let d := F.trace ^ 2 - 4 * F.det
    have hd : d ≠ 0 := sub_ne_zero.mpr hF
    refine ⟨d⁻¹ • (F * (C * F) - C * F * F), ?_, ?_⟩
    · rw [trace_smul, trace_sub, trace_mul_comm F (C * F), sub_self, smul_zero]
    · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, twice, h, hC]
      simp [← show d = F.trace ^ 2 - 4 * F.det from rfl, smul_smul, hd]
  · rintro ⟨X, -, hx⟩
    rw [hx, trace_sub, trace_mul_comm, sub_self]

import OMAReductions.R_Erdos323_erdos_323_variants_k_gt_2_R1_H1_R1

/-!
The hypothesis `302 < k` and `k < 6` are contradictory for `k : ℕ`.
-/

theorem OMA.solution :
    OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1_H1_R1.H2 := by
  intro k h1 h2
  omega

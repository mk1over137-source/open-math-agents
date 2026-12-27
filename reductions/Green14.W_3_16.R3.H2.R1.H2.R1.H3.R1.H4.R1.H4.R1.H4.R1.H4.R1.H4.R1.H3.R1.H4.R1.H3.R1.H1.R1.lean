import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! Balanced 3-way cube split of `OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1` (p = 113). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1

/-- Refined cube subset 1 for p = 113. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 1), (111, 0), (118, 1), (116, 1), (114, 1), (128, 1)],
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 0), (99, 1), (102, 0), (107, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 2 for p = 113. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 0)],
      [(119, 1), (117, 1), (111, 0), (118, 0)],
      [(119, 1), (117, 1), (111, 0), (118, 1), (116, 0)],
      [(119, 1), (117, 1), (111, 0), (118, 1), (116, 1), (114, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 0), (99, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Refined cube subset 3 for p = 113. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 113 ≤ p → p ≤ 113 →
    (∃ F ∈ ([
      [(119, 1), (117, 0)],
      [(119, 1), (117, 1), (111, 0), (118, 1), (116, 1), (114, 1), (128, 0)],
      [(119, 1), (117, 1), (111, 1), (129, 0), (133, 0), (99, 1), (102, 0), (107, 1), (103, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  ·
    exact h2 c p hlo hhi ⟨[(119, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    exact h3 c p hlo hhi ⟨[(119, 1), (117, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    rcases two (c 118) with e118_0 | e118_0
    ·
      refine h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 0), (118, 0)], by decide, ?_⟩ hp hq hsym hr hb
      intro q hqm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
      rcases hqm with rfl | rfl | rfl | rfl
      · exact hmem (119, 1) (by decide)
      · exact hmem (117, 1) (by decide)
      · exact hmem (111, 0) (by decide)
      · exact e118_0
    ·
      rcases two (c 116) with e116_1 | e116_1
      ·
        refine h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 0), (118, 1), (116, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hqm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
        rcases hqm with rfl | rfl | rfl | rfl | rfl
        · exact hmem (119, 1) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (111, 0) (by decide)
        · exact e118_0
        · exact e116_1
      ·
        rcases two (c 114) with e114_2 | e114_2
        ·
          refine h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 0), (118, 1), (116, 1), (114, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hqm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
          rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (119, 1) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (111, 0) (by decide)
          · exact e118_0
          · exact e116_1
          · exact e114_2
        ·
          rcases two (c 128) with e128_3 | e128_3
          ·
            refine h3 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 0), (118, 1), (116, 1), (114, 1), (128, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (111, 0) (by decide)
            · exact e118_0
            · exact e116_1
            · exact e114_2
            · exact e128_3
          ·
            refine h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 0), (118, 1), (116, 1), (114, 1), (128, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hqm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (119, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (111, 0) (by decide)
            · exact e118_0
            · exact e116_1
            · exact e114_2
            · exact e128_3
  ·
    exact h2 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 0), (99, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    exact h1 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 0), (99, 1), (102, 0), (107, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    exact h3 c p hlo hhi ⟨[(119, 1), (117, 1), (111, 1), (129, 0), (133, 0), (99, 1), (102, 0), (107, 1), (103, 0)], by decide, hmem⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1

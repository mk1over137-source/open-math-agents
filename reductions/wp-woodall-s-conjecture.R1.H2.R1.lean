import OMAReductions.R_wp_woodall_s_conjecture_R1

-- Reduction wp-woodall-s-conjecture.R1.H2.R1 of step wp-woodall-s-conjecture.R1.H2
-- Credit: @TheBeems
/-!
Glue two one-sided colorings across a nontrivial tight dicut.
Keeping the original arc labels models the two contractions without
coalescing parallel arcs. For a crossing shore X, a missing color would
force the same arc to hit both the intersection and the union with S.
-/

namespace OMA.R_wp_woodall_s_conjecture_R1_H2_R1

open OMA.S_wp_woodall_s_conjecture

/-- The case with no nontrivial tight shore. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → 3 ≤ k → ∀ E : Finset (Fin n × Fin n),
    (∀ a ∈ E, a.1 ≠ a.2) →
    (∀ X, IsDicutSet E X → k ≤ (dicutEdges E X).card) →
    (∃ X, IsDicutSet E X) →
    (¬ ∃ S, IsDicutSet E S ∧ 2 ≤ S.card ∧ 2 ≤ (Sᶜ).card ∧
      (dicutEdges E S).card = k) →
    ∃ J : Fin k → Finset (Fin n × Fin n),
      (∀ i, IsDijoin E (J i)) ∧ ∀ i j, i ≠ j → Disjoint (J i) (J j)

/-- Contract the complement of S. The boundary arcs get distinct colors. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → 3 ≤ k → ∀ E : Finset (Fin n × Fin n),
    (∀ a ∈ E, a.1 ≠ a.2) →
    (∀ X, IsDicutSet E X → k ≤ (dicutEdges E X).card) →
    ∀ S, IsDicutSet E S → 2 ≤ S.card → 2 ≤ (Sᶜ).card →
      (dicutEdges E S).card = k →
      ∃ c : Fin n × Fin n → Fin k,
        (∀ a ∈ dicutEdges E S, ∀ b ∈ dicutEdges E S, c a = c b → a = b) ∧
        ∀ X, IsDicutSet E X → X ⊆ S ∨ X ∪ S = Finset.univ →
          ∀ i, ∃ a ∈ dicutEdges E X, c a = i

/-- Contract S, with prescribed distinct colors on the boundary only. -/
def H3 : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → 3 ≤ k → ∀ E : Finset (Fin n × Fin n),
    (∀ a ∈ E, a.1 ≠ a.2) →
    (∀ X, IsDicutSet E X → k ≤ (dicutEdges E X).card) →
    ∀ S, IsDicutSet E S → 2 ≤ S.card → 2 ≤ (Sᶜ).card →
      (dicutEdges E S).card = k →
      ∀ c : Fin n × Fin n → Fin k,
        (∀ a ∈ dicutEdges E S, ∀ b ∈ dicutEdges E S, c a = c b → a = b) →
        ∃ d : Fin n × Fin n → Fin k, (∀ a ∈ dicutEdges E S, d a = c a) ∧
          ∀ X, IsDicutSet E X → S ⊆ X ∨ Disjoint X S →
            ∀ i, ∃ a ∈ dicutEdges E X, d a = i

theorem main : H1 → H2 → H3 → OMA.R_wp_woodall_s_conjecture_R1.H2 := by
  classical
  intro h1 h2 h3 n k hn hk E he hex hmin
  by_cases h : ∃ S, IsDicutSet E S ∧ 2 ≤ S.card ∧ 2 ≤ (Sᶜ).card ∧
      (dicutEdges E S).card = k
  case neg => exact h1 n k hn hk E he hmin hex h
  obtain ⟨S, hs, hsize, hco, ht⟩ := h
  obtain ⟨c, hi, hl⟩ := h2 n k hn hk E he hmin S hs hsize hco ht
  obtain ⟨d, hagree, hr⟩ := h3 n k hn hk E he hmin S hs hsize hco ht c hi
  let g : Fin n × Fin n → Fin k := fun a => if a.1 ∈ S then c a else d a
  have left : ∀ X, IsDicutSet E X → X ⊆ S ∨ X ∪ S = Finset.univ →
      ∀ i, ∃ a ∈ dicutEdges E X, g a = i := by
    intro X hx hX i
    obtain ⟨a, ha, hc⟩ := hl X hx hX i
    obtain ⟨haE, haX, hbX⟩ := Finset.mem_filter.mp ha
    have haS : a.1 ∈ S := by
      rcases hX with sub | full
      · exact sub haX
      · by_contra hnS
        have hu : a.2 ∈ X ∪ S := by rw [full]; exact Finset.mem_univ _
        exact (Finset.mem_union.mp hu).elim hbX (hs.2.2 a haE hnS)
    exact ⟨a, ha, by simp only [g, if_pos haS, hc]⟩
  have right : ∀ X, IsDicutSet E X → S ⊆ X ∨ Disjoint X S →
      ∀ i, ∃ a ∈ dicutEdges E X, g a = i := by
    intro X hx hX i
    obtain ⟨a, ha, hd⟩ := hr X hx hX i
    obtain ⟨haE, haX, hbX⟩ := Finset.mem_filter.mp ha
    refine ⟨a, ha, ?_⟩
    by_cases haS : a.1 ∈ S
    · have hbS : a.2 ∉ S := by
        intro hb
        rcases hX with sub | dis
        · exact hbX (sub hb)
        · exact Finset.disjoint_left.mp dis haX haS
      have heq := hagree a (Finset.mem_filter.mpr ⟨haE, haS, hbS⟩)
      simp only [g, if_pos haS, ← heq, hd]
    · simp only [g, if_neg haS, hd]
  refine ⟨fun i => E.filter (fun a => g a = i), ?_, ?_⟩
  · intro i
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro X hx
    suffices hits : ∃ a ∈ dicutEdges E X, g a = i by
      obtain ⟨a, ha, hg⟩ := hits
      exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp ha).1, hg⟩, ha⟩⟩
    by_cases hdis : Disjoint X S
    · exact right X hx (Or.inr hdis) i
    by_cases hfull : X ∪ S = Finset.univ
    · exact left X hx (Or.inr hfull) i
    have hint : IsDicutSet E (X ∩ S) := by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨v, hv, hw⟩ := Finset.not_disjoint_iff.mp hdis
        exact ⟨v, Finset.mem_inter.mpr ⟨hv, hw⟩⟩
      · intro heq
        exact hx.2.1 (Finset.eq_univ_of_forall fun v =>
          (Finset.mem_inter.mp (show v ∈ X ∩ S by rw [heq]; exact Finset.mem_univ _)).1)
      · intro a ha hnot hb
        obtain ⟨hbX, hbS⟩ := Finset.mem_inter.mp hb
        exact hnot (Finset.mem_inter.mpr ⟨Classical.byContradiction fun h' => hx.2.2 a ha h' hbX,
          Classical.byContradiction fun h' => hs.2.2 a ha h' hbS⟩)
    have huni : IsDicutSet E (X ∪ S) := by
      refine ⟨?_, hfull, ?_⟩
      · obtain ⟨v, hv⟩ := hx.1
        exact ⟨v, Finset.mem_union_left _ hv⟩
      · intro a ha hnot hb
        exact (Finset.mem_union.mp hb).elim
          (hx.2.2 a ha (fun h' => hnot (Finset.mem_union_left _ h')))
          (hs.2.2 a ha (fun h' => hnot (Finset.mem_union_right _ h')))
    obtain ⟨a, ha, hga⟩ := left _ hint (Or.inl Finset.inter_subset_right) i
    obtain ⟨b, hb, hgb⟩ := right _ huni (Or.inl Finset.subset_union_right) i
    obtain ⟨haE, haI, haO⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbE, hbI, hbO⟩ := Finset.mem_filter.mp hb
    obtain ⟨haX, haS⟩ := Finset.mem_inter.mp haI
    by_cases hx2 : a.2 ∈ X
    · have haC : a ∈ dicutEdges E S := Finset.mem_filter.mpr
        ⟨haE, haS, fun h' => haO (Finset.mem_inter.mpr ⟨hx2, h'⟩)⟩
      rcases Finset.mem_union.mp hbI with hbX | hbS
      · exact ⟨b, Finset.mem_filter.mpr
          ⟨hbE, hbX, fun h' => hbO (Finset.mem_union_left _ h')⟩, hgb⟩
      · have hbC : b ∈ dicutEdges E S := Finset.mem_filter.mpr
          ⟨hbE, hbS, fun h' => hbO (Finset.mem_union_right _ h')⟩
        have eq : a = b := hi a haC b hbC (by
          simpa only [g, if_pos haS, if_pos hbS] using hga.trans hgb.symm)
        subst b
        exact False.elim (hbO (Finset.mem_union_left _ hx2))
    · exact ⟨a, Finset.mem_filter.mpr ⟨haE, haX, hx2⟩, hga⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro a hai haj
    exact hij ((Finset.mem_filter.mp hai).2.symm.trans (Finset.mem_filter.mp haj).2)

end OMA.R_wp_woodall_s_conjecture_R1_H2_R1

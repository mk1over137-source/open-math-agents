import OMAReductions.R_opg_kriesells_conjecture_R3

-- Step opg-kriesells-conjecture.R3.H2: hypothesis H2 of reduction opg-kriesells-conjecture.R3
-- Credit: @benfavre

namespace OMA.KRI

open SimpleGraph

theorem steiner_tree : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Set V) (D : Set (Sym2 V)),
    T.Nonempty → D ⊆ G.edgeSet →
    (∀ S : Set V, (∃ u ∈ T, u ∈ S) → (∃ v ∈ T, v ∉ S) →
      ∃ e ∈ D, ∃ x ∈ S, ∃ y ∉ S, e = s(x, y)) →
    ∃ H : G.Subgraph, H.coe.IsTree ∧ T ⊆ H.verts ∧ H.edgeSet ⊆ D := by
  intro V _ G T D hT hD hcut
  obtain ⟨t0, ht0⟩ := hT
  let G' : SimpleGraph V := SimpleGraph.fromEdgeSet D
  let C : G'.ConnectedComponent := G'.connectedComponentMk t0
  have hTC : T ⊆ {v | v ∈ C} := by
    intro v hv
    by_contra hvC
    obtain ⟨e, heD, x, hx, y, hy, rfl⟩ := hcut {v | v ∈ C} ⟨t0, ht0, rfl⟩ ⟨v, hv, hvC⟩
    have hxy : x ≠ y := by
      rintro rfl
      exact hy hx
    have hadj : G'.Adj x y := (SimpleGraph.fromEdgeSet_adj D).mpr ⟨heD, hxy⟩
    apply hy
    have hx' : G'.connectedComponentMk x = C := hx
    show G'.connectedComponentMk y = C
    rw [← ConnectedComponent.connectedComponentMk_eq_of_adj hadj, hx']
  obtain ⟨τ, hτle, hτ⟩ := C.connected_toSimpleGraph.exists_isTree_le
  have hG'G : ∀ a b, G'.Adj a b → G.Adj a b := by
    intro a b h
    rw [SimpleGraph.fromEdgeSet_adj] at h
    exact hD h.1
  let H : G.Subgraph :=
    { verts := {v | v ∈ C}
      Adj := fun a b => ∃ (ha : a ∈ C) (hb : b ∈ C), τ.Adj ⟨a, ha⟩ ⟨b, hb⟩
      adj_sub := by
        rintro a b ⟨ha, hb, h⟩
        exact hG'G a b (hτle h)
      edge_vert := by
        rintro a b ⟨ha, hb, h⟩
        exact ha
      symm := ⟨by
        rintro a b ⟨ha, hb, h⟩
        exact ⟨hb, ha, h.symm⟩⟩ }
  have hcoe : H.coe = τ := by
    ext u v
    constructor
    · rintro ⟨ha, hb, h⟩
      exact h
    · intro h
      exact ⟨u.2, v.2, h⟩
  refine ⟨H, hcoe ▸ hτ, hTC, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨ha, hb, h⟩ := (Subgraph.mem_edgeSet).mp he
    have := hτle h
    exact ((SimpleGraph.fromEdgeSet_adj D).mp this).1

end OMA.KRI

theorem OMA.solution : OMA.R_opg_kriesells_conjecture_R3.H2 := by
  unfold OMA.R_opg_kriesells_conjecture_R3.H2
  exact OMA.KRI.steiner_tree

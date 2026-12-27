import OMAStatements.S_arxiv_2504_03562

-- Reduction arxiv-2504.03562.R3 of arxiv-2504.03562
-- Credit: @TheBeems
/-!
Separate compactness of the bounded graph image from uniform solvability
of finite test systems. The bound on graph energy is independent of the
finite test set. This matters even at Sobolev order zero.
-/

namespace OMA.R_arxiv_2504_03562_R3

open Set Filter Topology OMA.S_arxiv_2504_03562

/-- Compactness in the topology of pointwise convergence on graph tests.
Only the graph and extension bounds enter here, with no prescribed datum. -/
def H1 : Prop :=
  ∀ (n : ℕ) (Ω : Set (E n)), IsOpen Ω → Bornology.IsBounded Ω →
    ∀ q : ℕ, 1 ≤ q → q ≤ n → ∀ s : ℝ, 0 ≤ s →
    ∀ R M : ℝ, 0 < R → 0 < M →
    IsCompact {L : {t : Form n × Form n × Form n //
        dbarGraph Ω q t.1 t.2.1 ∧ adjointGraph Ω q t.1 t.2.2} → ℂ |
      ∃ u du au : Form n, dbarGraph Ω q u du ∧ adjointGraph Ω q u au ∧
        sobolevBound Ω s u R ∧ (pairing Ω du du + pairing Ω au au).re ≤ M ∧
        ∀ t, L t = pairing Ω du t.val.2.1 + pairing Ω au t.val.2.2}

/-- Uniform estimates for finite systems of variational equations. The
trial form may depend on the finite family. No compatibility is assumed. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ Ω : Set (E n), IsOpen Ω →
    IsConnected Ω → Bornology.IsBounded Ω → pseudoconvex Ω → dfIndexOne Ω →
    ∀ q : ℕ, 1 ≤ q → q ≤ n → ∀ s : ℝ, 0 ≤ s →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Form n) (B : ℝ), squareIntegrableForm Ω q f →
      0 < B → sobolevBound Ω s f B →
      ∃ M : ℝ, 0 < M ∧ ∀ F : Finset {t : Form n × Form n × Form n //
          dbarGraph Ω q t.1 t.2.1 ∧ adjointGraph Ω q t.1 t.2.2},
        ∃ u du au : Form n, dbarGraph Ω q u du ∧ adjointGraph Ω q u au ∧
          sobolevBound Ω s u (C * B) ∧ (pairing Ω du du + pairing Ω au au).re ≤ M ∧
          ∀ t ∈ F, pairing Ω du t.val.2.1 + pairing Ω au t.val.2.2 = pairing Ω f t.val.1

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_03562.main := by
  classical
  intro h1 h2 n hn Ω ho hc hb hp hd q hq hqn s hs
  obtain ⟨C, hC, hdata⟩ := h2 n hn Ω ho hc hb hp hd q hq hqn s hs
  refine ⟨C, hC, ?_⟩
  intro f B hf hB hfB
  obtain ⟨M, hM, hfin⟩ := hdata f B hf hB hfB
  let T := {t : Form n × Form n × Form n //
    dbarGraph Ω q t.1 t.2.1 ∧ adjointGraph Ω q t.1 t.2.2}
  choose u du au hu using hfin
  let L : Finset T → T → ℂ := fun F t =>
    pairing Ω (du F) t.val.2.1 + pairing Ω (au F) t.val.2.2
  have ht : Tendsto L atTop (𝓝 (fun t : T => pairing Ω f t.val.1)) := by
    apply tendsto_pi_nhds.mpr
    intro t
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({t} : Finset T)] with F hF
    exact ((hu F).2.2.2.2 t (hF (Finset.mem_singleton_self t))).symm
  have hk := h1 n Ω ho hb q hq hqn s hs (C * B) M (mul_pos hC hB) hM
  have hmem := hk.isClosed.mem_of_tendsto ht (Eventually.of_forall fun F =>
    ⟨u F, du F, au F, (hu F).1, (hu F).2.1, (hu F).2.2.1, (hu F).2.2.2.1, fun _ => rfl⟩)
  obtain ⟨w, dw, aw, h₁, h₂, hw, _, heq⟩ := hmem
  refine ⟨w, ⟨dw, aw, h₁, h₂, ?_⟩, hw⟩
  intro v dv av hv ha
  exact (heq ⟨(v, dv, av), hv, ha⟩).symm

end OMA.R_arxiv_2504_03562_R3

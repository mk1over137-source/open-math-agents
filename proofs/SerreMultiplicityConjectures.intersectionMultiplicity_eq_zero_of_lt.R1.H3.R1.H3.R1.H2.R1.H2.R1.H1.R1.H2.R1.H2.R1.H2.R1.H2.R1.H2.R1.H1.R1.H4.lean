import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace SerreLattice
open Function

lemma solve : OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  classical
  intro D _ _ _ B _ _ hfin hinj
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := D) (M := B)
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn' D g
  have key : ∀ i, ∃ c : D, c ≠ 0 ∧ c • g i ∈ Submodule.span D (g '' s) := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨i, hi, rfl⟩⟩
    · by_contra hcon
      push Not at hcon
      have hli := hs.insert' (i := i) (fun c hc => by
        by_contra h0
        exact hcon c h0 hc)
      have h2 := hmax _ (Set.subset_insert i s) hli
      exact hi (h2 ▸ Set.mem_insert i s)
  choose c hc0 hcs using key
  let d := ∏ i, c i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc0 i
  have hdB : ∀ b : B, d • b ∈ Submodule.span D (g '' s) := by
    intro b
    have hb : b ∈ Submodule.span D (Set.range g) := by rw [hg]; trivial
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have h1 : d = (∏ j ∈ Finset.univ.erase i, c j) * c i :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
      rw [h1, mul_smul]
      exact Submodule.smul_mem _ _ (hcs i)
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx
  have hsne : s.Nonempty := by
    by_contra hse
    rw [Set.not_nonempty_iff_eq_empty] at hse
    have h1 := hdB 1
    rw [hse, Set.image_empty, Submodule.span_empty, Submodule.mem_bot, Algebra.smul_def,
      mul_one] at h1
    exact hd (hinj (by rw [h1, map_zero]))
  let r := Nat.card s
  let e : Fin r ≃ s := (Finite.equivFin s).symm
  let v : Fin r → B := fun j => g (e j)
  have hv : LinearIndependent D v := hs.linearIndependent.comp e e.injective
  have hrange : Set.range v = g '' s := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e j, (e j).2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨e.symm ⟨i, hi⟩, by simp [v]⟩
  refine ⟨r, Fintype.linearCombination D v, d, ?_, hv.fintypeLinearCombination_injective, hd, ?_⟩
  · have : Nonempty s := hsne.to_subtype
    exact Nat.card_pos
  · intro b
    rw [Fintype.range_linearCombination, hrange]
    exact hdB b
end SerreLattice

theorem OMA.solution : OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := SerreLattice.solve

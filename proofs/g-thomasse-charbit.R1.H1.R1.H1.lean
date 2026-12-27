import OMAReductions.R_g_thomasse_charbit_R1_H1_R1

-- Step g-thomasse-charbit.R1.H1.R1.H1: hypothesis H1 of reduction g-thomasse-charbit.R1.H1.R1
-- Credit: @amp2600
-- H1 := ∀ (N : ℕ), 7 < N → ∀ D : Fin N → Finset (Fin N),     (∀ v, (D v).card = (N + 3) / 4) →     ∃ (L : ℕ) (hL : 0 < L), L ≤ 5 ∧ ∃ c : Fin L → Fin N,       ∀ j : Fin L, c j ∈ D (c ⟨(j.val + 1) % L, Nat.mod_lt _ hL⟩)

open Finset

theorem OMA.solution : OMA.R_g_thomasse_charbit_R1_H1_R1.H1 := by
  intro N hn D hd
  by_contra bad
  have no1 (u : Fin N) (e0 : u ∈ D u) : False := by
    refine bad ⟨1, by decide, by decide, fun i => u, ?_⟩
    intro i
    fin_cases i
    · exact e0
  have no2 (u v : Fin N) (e0 : u ∈ D v) (e1 : v ∈ D u) : False := by
    refine bad ⟨2, by decide, by decide, fun i => if i.val = 0 then u else v, ?_⟩
    intro i
    fin_cases i
    · exact e0
    · exact e1
  have no3 (u v w : Fin N) (e0 : u ∈ D v) (e1 : v ∈ D w) (e2 : w ∈ D u) : False := by
    refine bad ⟨3, by decide, by decide, fun i => if i.val = 0 then u else if i.val = 1 then v else w, ?_⟩
    intro i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have no4 (u v w x : Fin N) (e0 : u ∈ D v) (e1 : v ∈ D w) (e2 : w ∈ D x) (e3 : x ∈ D u) : False := by
    refine bad ⟨4, by decide, by decide, fun i => if i.val = 0 then u else if i.val = 1 then v else if i.val = 2 then w else x, ?_⟩
    intro i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  have no5 (u v w x y : Fin N) (e0 : u ∈ D v) (e1 : v ∈ D w) (e2 : w ∈ D x) (e3 : x ∈ D y) (e4 : y ∈ D u) : False := by
    refine bad ⟨5, by decide, by decide, fun i => if i.val = 0 then u else if i.val = 1 then v else if i.val = 2 then w else if i.val = 3 then x else y, ?_⟩
    intro i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  classical
  -- Find a low internal degree in every nonempty induced set.
  have sparse (S : Finset (Fin N)) : S.Nonempty →
      ∃ x ∈ S, 4 * (S ∩ D x).card < S.card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro ne
      by_contra! dense
      let A (x : Fin N) := S ∩ D x
      let P (x y : Fin N) := y ∈ D x ∨ ∃ z, y ∈ D z ∧ z ∈ D x
      let B (x : Fin N) := S.filter (P x)
      let C (x : Fin N) := S.filter fun y => P x y ∨ ∃ z, y ∈ D z ∧ P x z
      -- Expanding a proper subset by one step gains more than a
      -- quarter of the number of vertices outside it.
      have expand (X Y : Finset (Fin N)) (hX : X ⊂ S) (nx : X.Nonempty)
          (sub : X ⊆ Y) (grow : ∀ z ∈ X, A z ⊆ Y) :
          3 * X.card + S.card < 4 * Y.card := by
        obtain ⟨z, hz, low⟩ := ih X hX nx
        have hi : X ∩ A z ⊆ X ∩ D z :=
          fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, (mem_inter.mp (mem_inter.mp h).2).2⟩
        have h1 := card_le_card hi
        have h2 := card_le_card (union_subset sub (grow z hz))
        have h3 := card_union_add_card_inter X (A z)
        have h4 : S.card ≤ 4 * (A z).card := dense z (hX.1 hz)
        omega
      have sizes (x : Fin N) (hx : x ∈ S) : S.card < (B x).card + (C x).card := by
        have aa : A x ⊂ S :=
          (ssubset_iff_of_subset inter_subset_left).mpr
            ⟨x, hx, fun h => no1 x (mem_inter.mp h).2⟩
        have bb : B x ⊂ S := by
          refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨x, hx, ?_⟩
          intro h
          rcases (mem_filter.mp h).2 with h | ⟨z, h, g⟩
          · exact no1 x h
          · exact no2 x z h g
        have ab : A x ⊆ B x := fun _ h =>
          mem_filter.mpr ⟨(mem_inter.mp h).1, Or.inl (mem_inter.mp h).2⟩
        have bc : B x ⊆ C x := fun _ h =>
          mem_filter.mpr ⟨(mem_filter.mp h).1, Or.inl (mem_filter.mp h).2⟩
        have d : S.card ≤ 4 * (A x).card := dense x hx
        have na : (A x).Nonempty := card_pos.mp (by have := card_pos.mpr ne; omega)
        have e := expand _ _ aa na ab fun z hz y hy =>
          mem_filter.mpr ⟨(mem_inter.mp hy).1, Or.inr ⟨z, (mem_inter.mp hy).2,
            (mem_inter.mp hz).2⟩⟩
        have f := expand _ _ bb (na.mono ab) bc fun z hz y hy =>
          mem_filter.mpr ⟨(mem_inter.mp hy).1, Or.inr ⟨z, (mem_inter.mp hy).2,
            (mem_filter.mp hz).2⟩⟩
        omega
      -- Reverse the ordered pairs in the two-step count. Concatenation
      -- forbids overlap with the three-step count.
      let R (x : Fin N) := S.filter fun y => P y x
      have flip : ∑ x ∈ S, (B x).card = ∑ x ∈ S, (R x).card := by
        simp only [B, R, card_filter]
        exact sum_comm
      have upper (x : Fin N) : (R x).card + (C x).card ≤ S.card := by
        have dj : Disjoint (R x) (C x) := by
          refine disjoint_left.mpr ?_
          intro y yr yc
          have rev := (mem_filter.mp yr).2
          have fwd := (mem_filter.mp yc).2
          rcases rev with h | ⟨a,h,j⟩
          · rcases fwd with (g | ⟨b,g,k⟩) | ⟨b,g,k | ⟨c,k,l⟩⟩
            · exact no2 x y h g
            · exact no3 x y b h g k
            · exact no3 x y b h g k
            · exact no4 x y b c h g k l
          · rcases fwd with (g | ⟨b,g,k⟩) | ⟨b,g,k | ⟨c,k,l⟩⟩
            · exact no3 x a y h j g
            · exact no4 x a y b h j g k
            · exact no4 x a y b h j g k
            · exact no5 x a y b c h j g k l
        rw [← card_union_of_disjoint dj]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have lo := sum_lt_sum_of_nonempty ne sizes
      rw [sum_add_distrib, flip, ← sum_add_distrib] at lo
      exact lo.not_ge (sum_le_sum fun x _ => upper x)
  obtain ⟨x, _, hx⟩ := sparse univ ⟨⟨0, by omega⟩, mem_univ _⟩
  rw [univ_inter, hd, card_univ, Fintype.card_fin] at hx
  omega

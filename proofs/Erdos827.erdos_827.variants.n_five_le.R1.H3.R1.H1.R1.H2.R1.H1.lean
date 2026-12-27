import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1_H2_R1

-- Credit: @benfavre

namespace OMA.P_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1_H2_R1_H1

open Erdos827 EuclideanGeometry Finset
open scoped Classical

private lemma even_card_symm_irrefl {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ s : Finset (α × α), s.card = n →
      (∀ p ∈ s, p.1 ≠ p.2) → (∀ p ∈ s, p.swap ∈ s) → Even s.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hcard hirr hsym
    by_cases hne : s.Nonempty
    · obtain ⟨p, hp⟩ := hne
      have hps : p.swap ∈ s := hsym p hp
      have hpne : p.swap ≠ p := by
        intro heq
        have h1 : p.2 = p.1 := congrArg Prod.fst heq
        exact hirr p hp h1.symm
      let s' := (s.erase p).erase p.swap
      have hps' : p.swap ∈ s.erase p := mem_erase.mpr ⟨hpne, hps⟩
      have hcs' : s'.card + 2 = s.card := by
        have h1 : (s.erase p).card + 1 = s.card := card_erase_add_one hp
        have h2 : s'.card + 1 = (s.erase p).card := card_erase_add_one hps'
        omega
      have hirr' : ∀ q ∈ s', q.1 ≠ q.2 := by
        intro q hq
        exact hirr q (mem_of_mem_erase (mem_of_mem_erase hq))
      have hsym' : ∀ q ∈ s', q.swap ∈ s' := by
        intro q hq
        have hq1 : q ≠ p.swap := (mem_erase.mp hq).1
        have hq2 : q ≠ p := (mem_erase.mp (mem_of_mem_erase hq)).1
        have hqs : q ∈ s := mem_of_mem_erase (mem_of_mem_erase hq)
        have hqsn1 : q.swap ≠ p.swap := fun h => hq2 (by simpa using congrArg Prod.swap h)
        have hqsn2 : q.swap ≠ p := fun h => hq1 (by simpa using congrArg Prod.swap h)
        exact mem_erase.mpr ⟨hqsn1, mem_erase.mpr ⟨hqsn2, hsym q hqs⟩⟩
      have hev' : Even s'.card := ih s'.card (by omega) s' rfl hirr' hsym'
      rw [← hcs']
      obtain ⟨m, hm⟩ := hev'
      exact ⟨m + 1, by omega⟩
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact ⟨0, rfl⟩

private lemma int_mul_pred_ge_four (d : ℕ) : (4 : ℤ) * d - 6 ≤ (d : ℤ) * ((d : ℤ) - 1) := by
  rcases d with _ | _ | _ | d
  · norm_num
  · norm_num
  · norm_num
  · push_cast; nlinarith

private lemma int_mul_pred_ge_two (d : ℕ) : (2 : ℤ) * d - 2 ≤ (d : ℤ) * ((d : ℤ) - 1) := by
  rcases d with _ | _ | d
  · norm_num
  · norm_num
  · push_cast; nlinarith

private lemma card_mul_pred_eq_sum_erase {γ : Type*} [DecidableEq γ] (A : Finset γ) :
    A.card * (A.card - 1) = ∑ x ∈ A, (A.erase x).card := by
  have h : ∀ x ∈ A, (A.erase x).card = A.card - 1 := fun x hx => card_erase_of_mem hx
  rw [sum_congr rfl h, sum_const, smul_eq_mul]

private lemma sum_ordered_pairs_indicator {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Z : Finset α) (R : Finset β) (P : α → β → Prop) :
    ∑ u ∈ Z, ∑ v ∈ Z.erase u, (R.filter (fun r => P u r ∧ P v r)).card =
      ∑ r ∈ R, (Z.filter (fun u => P u r)).card * ((Z.filter (fun u => P u r)).card - 1) := by
  calc
    ∑ u ∈ Z, ∑ v ∈ Z.erase u, (R.filter (fun r => P u r ∧ P v r)).card
      = ∑ u ∈ Z, ∑ v ∈ Z.erase u, ∑ r ∈ R, (if P u r ∧ P v r then 1 else 0) := by
          simp only [card_filter]
    _ = ∑ u ∈ Z, ∑ r ∈ R, ∑ v ∈ Z.erase u, (if P u r ∧ P v r then 1 else 0) := by
          refine sum_congr rfl fun u _ => sum_comm
    _ = ∑ r ∈ R, ∑ u ∈ Z, ∑ v ∈ Z.erase u, (if P u r ∧ P v r then 1 else 0) := sum_comm
    _ = ∑ r ∈ R, (Z.filter (fun u => P u r)).card * ((Z.filter (fun u => P u r)).card - 1) := by
          refine sum_congr rfl fun r _ => ?_
          rw [card_mul_pred_eq_sum_erase]
          rw [sum_filter]
          refine sum_congr rfl fun u hu => ?_
          by_cases hPu : P u r
          · simp only [if_pos hPu]
            rw [← card_filter]
            congr 1
            ext v
            simp only [mem_filter, mem_erase]
            tauto
          · simp [hPu]

private lemma disjoint_pairs_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Z : Finset α) (col : α → Finset β)
    (hZ : Z.card = 17)
    (hcol : ∀ u ∈ Z, (col u).card = 3)
    (hmult : ∀ r : β, (Z.filter (fun u => r ∈ col u)).card ≤ 6) :
    50 ≤ ∑ u ∈ Z, (Z.filter (fun v => v ≠ u ∧ Disjoint (col u) (col v))).card := by
  let D : ℕ := ∑ u ∈ Z, (Z.filter (fun v => v ≠ u ∧ Disjoint (col u) (col v))).card
  change 50 ≤ D
  have hD_even : Even D := by
    let Pset := (Z ×ˢ Z).filter (fun p => p.2 ≠ p.1 ∧ Disjoint (col p.1) (col p.2))
    have hcard : Pset.card = D := by
      dsimp only [Pset, D]
      rw [card_filter, sum_product]
      refine sum_congr rfl fun u _ => ?_
      rw [card_filter]
    rw [← hcard]
    refine even_card_symm_irrefl Pset.card Pset rfl ?_ ?_
    · intro p hp
      exact (mem_filter.mp hp).2.1.symm
    · intro p hp
      obtain ⟨hpZ, hne, hd⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpZ
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne.symm, hd.symm⟩
  let x : α → α → ℕ := fun u v => (col u ∩ col v).card
  let sx : ℕ := ∑ u ∈ Z, ∑ v ∈ Z.erase u, x u v
  let sxx : ℕ := ∑ u ∈ Z, ∑ v ∈ Z.erase u, x u v * (x u v - 1)
  have hpoint : ∀ u ∈ Z, ∀ v ∈ Z.erase u,
      (3 : ℤ) - 3 * (x u v : ℤ) + (x u v : ℤ) * ((x u v : ℤ) - 1) ≤
        if Disjoint (col u) (col v) then 3 else 0 := by
    intro u hu v _
    have hx3 : x u v ≤ 3 := (card_le_card inter_subset_left).trans (hcol u hu).le
    by_cases hd : Disjoint (col u) (col v)
    · have hx0 : x u v = 0 := by
        dsimp only [x]
        rw [Finset.disjoint_iff_inter_eq_empty.mp hd, card_empty]
      simp [hd, hx0]
    · have hx0 : x u v ≠ 0 := by
        intro h0
        apply hd
        exact Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
      rw [if_neg hd]
      have hx_cases : x u v = 1 ∨ x u v = 2 ∨ x u v = 3 := by omega
      rcases hx_cases with h | h | h <;> rw [h] <;> norm_num
  have hmain_ineq : (3 : ℤ) * 272 - 3 * (sx : ℤ) + (sxx : ℤ) ≤ 3 * (D : ℤ) := by
    have hsum := sum_le_sum fun u hu => sum_le_sum fun v hv => hpoint u hu v hv
    have hL1 : (∑ u ∈ Z, ∑ _v ∈ Z.erase u, (3 : ℤ)) = 3 * 272 := by
      have h1 : ∀ u ∈ Z, (∑ _v ∈ Z.erase u, (3 : ℤ)) = 16 * 3 := by
        intro u hu
        rw [sum_const, card_erase_of_mem hu, hZ]
        norm_num
      rw [sum_congr rfl h1, sum_const, hZ]
      norm_num
    have hL2 : (∑ u ∈ Z, ∑ v ∈ Z.erase u, (3 : ℤ) * (x u v : ℤ)) = 3 * (sx : ℤ) := by
      dsimp only [sx]
      push_cast
      simp only [← mul_sum]
    have hL3 : (∑ u ∈ Z, ∑ v ∈ Z.erase u, (x u v : ℤ) * ((x u v : ℤ) - 1)) = (sxx : ℤ) := by
      dsimp only [sxx]
      push_cast
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      cases hxv : x u v with
      | zero => simp
      | succ t => simp [Nat.cast_add]
    have hR : (∑ u ∈ Z, ∑ v ∈ Z.erase u, (if Disjoint (col u) (col v) then (3 : ℤ) else 0)) =
        3 * (D : ℤ) := by
      dsimp only [D]
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      have heq : Z.filter (fun v => v ≠ u ∧ Disjoint (col u) (col v)) =
          (Z.erase u).filter (fun v => Disjoint (col u) (col v)) := by
        ext v
        simp only [mem_filter, mem_erase]
        tauto
      rw [heq, card_filter]
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun v _ => by split_ifs <;> ring
    have hsplit :
        (∑ u ∈ Z, ∑ v ∈ Z.erase u, ((3 : ℤ) - 3 * (x u v : ℤ) + (x u v : ℤ) * ((x u v : ℤ) - 1))) =
          (∑ u ∈ Z, ∑ _v ∈ Z.erase u, (3 : ℤ)) -
          (∑ u ∈ Z, ∑ v ∈ Z.erase u, (3 : ℤ) * (x u v : ℤ)) +
          (∑ u ∈ Z, ∑ v ∈ Z.erase u, (x u v : ℤ) * ((x u v : ℤ) - 1)) := by
      simp only [sum_add_distrib, sum_sub_distrib]
    rw [hsplit, hL1, hL2, hL3, hR] at hsum
    exact hsum
  let R : Finset β := Z.biUnion col
  let C : β → Finset α := fun r => Z.filter (fun u => r ∈ col u)
  let m : β → ℕ := fun r => (C r).card
  have hsum_m : ∑ r ∈ R, m r = 51 := by
    calc
      ∑ r ∈ R, m r = ∑ r ∈ R, ∑ u ∈ Z, (if r ∈ col u then 1 else 0) := by
        refine sum_congr rfl fun r _ => ?_
        dsimp only [m, C]
        rw [card_filter]
      _ = ∑ u ∈ Z, ∑ r ∈ R, (if r ∈ col u then 1 else 0) := sum_comm
      _ = ∑ u ∈ Z, (col u).card := by
        refine sum_congr rfl fun u hu => ?_
        rw [← card_filter]
        congr 1
        ext r
        simp only [mem_filter, R, mem_biUnion]
        exact ⟨fun h => h.2, fun hr => ⟨⟨u, hu, hr⟩, hr⟩⟩
      _ = ∑ _u ∈ Z, 3 := sum_congr rfl hcol
      _ = 51 := by rw [sum_const, hZ]; norm_num
  have hsx_eq : sx = ∑ r ∈ R, m r * (m r - 1) := by
    have h1 : ∀ u ∈ Z, ∀ v ∈ Z.erase u, x u v = (R.filter (fun r => r ∈ col u ∧ r ∈ col v)).card := by
      intro u hu v _
      dsimp only [x]
      congr 1
      ext r
      simp only [mem_inter, mem_filter, R, mem_biUnion]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨u, hu, h1⟩, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
    calc
      sx = ∑ u ∈ Z, ∑ v ∈ Z.erase u, (R.filter (fun r => r ∈ col u ∧ r ∈ col v)).card :=
        sum_congr rfl fun u hu => sum_congr rfl fun v hv => h1 u hu v hv
      _ = ∑ r ∈ R, m r * (m r - 1) := by
          convert sum_ordered_pairs_indicator Z R (fun u r => r ∈ col u)
  let S : Finset β := R.filter (fun r => 5 ≤ m r)
  let k : ℕ := S.card
  let M : ℕ := ∑ r ∈ S, m r
  have hS_sub : S ⊆ R := filter_subset _ R
  have h5k : 5 * k ≤ M := by
    calc
      5 * k = ∑ _r ∈ S, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ S, m r := sum_le_sum fun r hr => (mem_filter.mp hr).2
  have h6k : M ≤ 6 * k := by
    calc
      M ≤ ∑ _r ∈ S, 6 := sum_le_sum fun r _ => hmult r
      _ = 6 * k := by rw [sum_const, smul_eq_mul, mul_comm]
  have hM_add : M + ∑ r ∈ R \ S, m r = 51 := by
    rw [← hsum_m, add_comm]
    exact sum_sdiff hS_sub
  have hM51 : M ≤ 51 := by omega
  have hsx_in : ∑ r ∈ S, ((m r * (m r - 1) : ℕ) : ℤ) = 10 * (M : ℤ) - 30 * (k : ℤ) := by
    have h1 : ∀ r ∈ S, ((m r * (m r - 1) : ℕ) : ℤ) = 10 * (m r : ℤ) - 30 := by
      intro r hr
      have hlo : 5 ≤ m r := (mem_filter.mp hr).2
      have hhi : m r ≤ 6 := hmult r
      have hcase : m r = 5 ∨ m r = 6 := by omega
      rcases hcase with h | h <;> rw [h] <;> norm_num
    rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    dsimp only [M, k]
    push_cast
    ring
  have hsx_out1 : ∑ r ∈ R \ S, m r * (m r - 1) ≤ 3 * (51 - M) := by
    have h1 : ∀ r ∈ R \ S, m r * (m r - 1) ≤ 3 * m r := by
      intro r hr
      have hlt : ¬ (5 ≤ m r) := fun h => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1, h⟩)
      have hle : m r - 1 ≤ 3 := by omega
      calc m r * (m r - 1) ≤ m r * 3 := Nat.mul_le_mul_left _ hle
        _ = 3 * m r := mul_comm _ _
    calc
      ∑ r ∈ R \ S, m r * (m r - 1) ≤ ∑ r ∈ R \ S, 3 * m r := sum_le_sum h1
      _ = 3 * ∑ r ∈ R \ S, m r := by rw [← mul_sum]
      _ = 3 * (51 - M) := by omega
  have hsx_out2 : ∑ r ∈ R \ S, m r * (m r - 1) ≤ (51 - M - 1) * (51 - M) := by
    have h1 : ∀ r ∈ R \ S, m r * (m r - 1) ≤ (51 - M - 1) * m r := by
      intro r hr
      have hmr : m r ≤ ∑ r' ∈ R \ S, m r' := single_le_sum (fun _ _ => Nat.zero_le _) hr
      have hle : m r - 1 ≤ 51 - M - 1 := by omega
      calc m r * (m r - 1) ≤ m r * (51 - M - 1) := Nat.mul_le_mul_left _ hle
        _ = (51 - M - 1) * m r := mul_comm _ _
    calc
      ∑ r ∈ R \ S, m r * (m r - 1) ≤ ∑ r ∈ R \ S, (51 - M - 1) * m r := sum_le_sum h1
      _ = (51 - M - 1) * ∑ r ∈ R \ S, m r := by rw [← mul_sum]
      _ = (51 - M - 1) * (51 - M) := by congr 1; omega
  have hsx_split : (sx : ℤ) =
      (∑ r ∈ S, ((m r * (m r - 1) : ℕ) : ℤ)) + ∑ r ∈ R \ S, ((m r * (m r - 1) : ℕ) : ℤ) := by
    rw [hsx_eq, ← sum_sdiff hS_sub]
    push_cast
    ring
  have hsx_ub1 : (sx : ℤ) ≤ 10 * (M : ℤ) - 30 * (k : ℤ) + 3 * (51 - (M : ℤ)) := by
    have h2 : (∑ r ∈ R \ S, ((m r * (m r - 1) : ℕ) : ℤ)) ≤ 3 * (51 - (M : ℤ)) := by
      have hcast : ((∑ r ∈ R \ S, m r * (m r - 1) : ℕ) : ℤ) ≤ ((3 * (51 - M) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hsx_out1
      rw [Nat.cast_sum] at hcast
      have hsub : ((3 * (51 - M) : ℕ) : ℤ) = 3 * (51 - (M : ℤ)) := by omega
      omega
    linarith [hsx_split, hsx_in, h2]
  have hsx_ub2 : (sx : ℤ) ≤ 10 * (M : ℤ) - 30 * (k : ℤ) + ((51 - M - 1 : ℕ) : ℤ) * (51 - (M : ℤ)) := by
    have h2 : (∑ r ∈ R \ S, ((m r * (m r - 1) : ℕ) : ℤ)) ≤ ((51 - M - 1 : ℕ) : ℤ) * (51 - (M : ℤ)) := by
      have hcast : ((∑ r ∈ R \ S, m r * (m r - 1) : ℕ) : ℤ) ≤ (((51 - M - 1) * (51 - M) : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hsx_out2
      rw [Nat.cast_sum, Nat.cast_mul] at hcast
      have hsub : ((51 - M : ℕ) : ℤ) = 51 - (M : ℤ) := by omega
      rw [hsub] at hcast
      exact hcast
    linarith [hsx_split, hsx_in, h2]
  -- Now lower-bound sxx via pairs of distinct colours in S
  let y : α → α → ℕ := fun u v => (S.filter (fun r => r ∈ col u ∧ r ∈ col v)).card
  have hy_le : ∀ u ∈ Z, ∀ v ∈ Z.erase u, y u v ≤ x u v := by
    intro u _ v _
    dsimp only [y, x]
    apply card_le_card
    intro r hr
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hr
    exact mem_inter.mpr ⟨h1, h2⟩
  let a : β → β → ℕ := fun r s => (C r ∩ C s).card
  have hsxx_ge : ∑ r ∈ S, ∑ s ∈ S.erase r, a r s * (a r s - 1) ≤ sxx := by
    have hstep1 : ∑ u ∈ Z, ∑ v ∈ Z.erase u, y u v * (y u v - 1) ≤ sxx := by
      refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      have hle := hy_le u hu v hv
      exact Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1)
    have hstep2 : ∑ u ∈ Z, ∑ v ∈ Z.erase u, y u v * (y u v - 1) =
        ∑ r ∈ S, ∑ s ∈ S.erase r, a r s * (a r s - 1) := by
      have hinner : ∀ u v, y u v * (y u v - 1) =
          ∑ r ∈ S, ∑ s ∈ S.erase r, if (r ∈ col u ∧ r ∈ col v) ∧ (s ∈ col u ∧ s ∈ col v) then 1 else 0 := by
        intro u v
        rw [card_mul_pred_eq_sum_erase, sum_filter]
        refine sum_congr rfl fun r _ => ?_
        by_cases hru : r ∈ col u ∧ r ∈ col v
        · simp only [if_pos hru]
          rw [← card_filter]
          congr 1
          ext s
          simp only [mem_filter, mem_erase]
          tauto
        · simp [hru]
      calc
        ∑ u ∈ Z, ∑ v ∈ Z.erase u, y u v * (y u v - 1)
          = ∑ u ∈ Z, ∑ v ∈ Z.erase u,
              ∑ r ∈ S, ∑ s ∈ S.erase r,
                if (r ∈ col u ∧ r ∈ col v) ∧ (s ∈ col u ∧ s ∈ col v) then 1 else 0 :=
            sum_congr rfl fun u _ => sum_congr rfl fun v _ => hinner u v
        _ = ∑ r ∈ S, ∑ s ∈ S.erase r,
              ∑ u ∈ Z, ∑ v ∈ Z.erase u,
                if (r ∈ col u ∧ s ∈ col u) ∧ (r ∈ col v ∧ s ∈ col v) then 1 else 0 := by
            trans (∑ u ∈ Z, ∑ r ∈ S, ∑ s ∈ S.erase r, ∑ v ∈ Z.erase u,
                if (r ∈ col u ∧ r ∈ col v) ∧ (s ∈ col u ∧ s ∈ col v) then 1 else 0)
            · refine sum_congr rfl fun u _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun r _ => sum_comm
            · rw [sum_comm]
              refine sum_congr rfl fun r _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun s _ => ?_
              refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
              by_cases h1 : r ∈ col u <;> by_cases h2 : r ∈ col v <;>
                by_cases h3 : s ∈ col u <;> by_cases h4 : s ∈ col v <;> simp [h1, h2, h3, h4]
        _ = ∑ r ∈ S, ∑ s ∈ S.erase r, a r s * (a r s - 1) := by
            refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
            have hcard_a : a r s = (Z.filter (fun u => r ∈ col u ∧ s ∈ col u)).card := by
              dsimp only [a, C]
              congr 1
              ext u
              simp only [mem_inter, mem_filter]
              tauto
            rw [hcard_a, card_mul_pred_eq_sum_erase, sum_filter]
            refine sum_congr rfl fun u _ => ?_
            by_cases hu : r ∈ col u ∧ s ∈ col u
            · simp only [if_pos hu]
              rw [← card_filter]
              congr 1
              ext v
              simp only [mem_filter, mem_erase]
              tauto
            · simp [hu]
    omega
  let P : ℕ := ∑ r ∈ S, ∑ s ∈ S.erase r, a r s
  have hP_eq : P = ∑ u ∈ Z, (S.filter (fun r => r ∈ col u)).card * ((S.filter (fun r => r ∈ col u)).card - 1) := by
    have h1 := sum_ordered_pairs_indicator S Z (fun r u => r ∈ col u)
    have h2 : ∑ r ∈ S, ∑ s ∈ S.erase r, a r s =
        ∑ r ∈ S, ∑ s ∈ S.erase r, (Z.filter (fun u => r ∈ col u ∧ s ∈ col u)).card := by
      refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
      dsimp only [a, C]
      congr 1
      ext u
      simp only [mem_inter, mem_filter]
      tauto
    exact h2.trans (by convert h1)
  have hsum_dS : ∑ u ∈ Z, (S.filter (fun r => r ∈ col u)).card = M := by
    calc
      ∑ u ∈ Z, (S.filter (fun r => r ∈ col u)).card
        = ∑ u ∈ Z, ∑ r ∈ S, (if r ∈ col u then 1 else 0) := by
            simp only [card_filter]
      _ = ∑ r ∈ S, ∑ u ∈ Z, (if r ∈ col u then 1 else 0) := sum_comm
      _ = M := by
            refine sum_congr rfl fun r _ => ?_
            dsimp only [m, C]
            rw [card_filter]
  have hP_ge1 : (4 : ℤ) * (M : ℤ) - 102 ≤ (P : ℤ) := by
    have h := sum_le_sum fun u (_ : u ∈ Z) => int_mul_pred_ge_four (S.filter (fun r => r ∈ col u)).card
    have hL : (∑ u ∈ Z, ((4 : ℤ) * ((S.filter (fun r => r ∈ col u)).card : ℤ) - 6)) = 4 * (M : ℤ) - 102 := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, hZ]
      have : (∑ u ∈ Z, ((S.filter (fun r => r ∈ col u)).card : ℤ)) = (M : ℤ) := by
        rw [← Nat.cast_sum, hsum_dS]
      rw [this]
      norm_num
    have hR : (∑ u ∈ Z, (((S.filter (fun r => r ∈ col u)).card : ℤ) *
        (((S.filter (fun r => r ∈ col u)).card : ℤ) - 1))) = (P : ℤ) := by
      rw [hP_eq]
      push_cast
      refine sum_congr rfl fun u _ => ?_
      cases hc : (S.filter (fun r => r ∈ col u)).card with
      | zero => simp
      | succ t => simp [Nat.cast_add]
    linarith
  have hP_ge2 : (2 : ℤ) * (M : ℤ) - 34 ≤ (P : ℤ) := by
    have h := sum_le_sum fun u (_ : u ∈ Z) => int_mul_pred_ge_two (S.filter (fun r => r ∈ col u)).card
    have hL : (∑ u ∈ Z, ((2 : ℤ) * ((S.filter (fun r => r ∈ col u)).card : ℤ) - 2)) = 2 * (M : ℤ) - 34 := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, hZ]
      have : (∑ u ∈ Z, ((S.filter (fun r => r ∈ col u)).card : ℤ)) = (M : ℤ) := by
        rw [← Nat.cast_sum, hsum_dS]
      rw [this]
      norm_num
    have hR : (∑ u ∈ Z, (((S.filter (fun r => r ∈ col u)).card : ℤ) *
        (((S.filter (fun r => r ∈ col u)).card : ℤ) - 1))) = (P : ℤ) := by
      rw [hP_eq]
      push_cast
      refine sum_congr rfl fun u _ => ?_
      cases hc : (S.filter (fun r => r ∈ col u)).card with
      | zero => simp
      | succ t => simp [Nat.cast_add]
    linarith
  have hsxx_ge_P : (2 : ℤ) * (P : ℤ) - 2 * ((k * (k - 1) : ℕ) : ℤ) ≤ (sxx : ℤ) := by
    have h := sum_le_sum fun r (_ : r ∈ S) => sum_le_sum fun s (_ : s ∈ S.erase r) =>
      int_mul_pred_ge_two (a r s)
    have hL : (∑ r ∈ S, ∑ s ∈ S.erase r, ((2 : ℤ) * (a r s : ℤ) - 2)) =
        2 * (P : ℤ) - 2 * ((k * (k - 1) : ℕ) : ℤ) := by
      have hcnt : (∑ r ∈ S, ∑ _s ∈ S.erase r, (2 : ℤ)) = 2 * ((k * (k - 1) : ℕ) : ℤ) := by
        have h1 : ∀ r ∈ S, (∑ _s ∈ S.erase r, (2 : ℤ)) = 2 * ((k - 1 : ℕ) : ℤ) := by
          intro r hr
          rw [sum_const, card_erase_of_mem hr, nsmul_eq_mul, mul_comm]
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
        dsimp only [k]
        push_cast
        ring
      have hsumP : (∑ r ∈ S, ∑ s ∈ S.erase r, (2 : ℤ) * (a r s : ℤ)) = 2 * (P : ℤ) := by
        dsimp only [P]
        push_cast
        simp only [← mul_sum]
      simp only [sum_sub_distrib, hsumP, hcnt]
    have hR : (∑ r ∈ S, ∑ s ∈ S.erase r, ((a r s : ℤ) * ((a r s : ℤ) - 1))) ≤ (sxx : ℤ) := by
      have hcast : (∑ r ∈ S, ∑ s ∈ S.erase r, ((a r s : ℤ) * ((a r s : ℤ) - 1))) =
          ((∑ r ∈ S, ∑ s ∈ S.erase r, a r s * (a r s - 1) : ℕ) : ℤ) := by
        push_cast
        refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
        cases ha : a r s with
        | zero => simp
        | succ t => simp [Nat.cast_add]
      rw [hcast]
      exact Int.ofNat_le.mpr hsxx_ge
    linarith
  have hD_ge49 : 49 ≤ D := by
    have haux : ∀ k' M' sx' P' sxx' D' : ℕ,
        5 * k' ≤ M' → M' ≤ 6 * k' → M' ≤ 51 →
        (3 : ℤ) * 272 - 3 * (sx' : ℤ) + (sxx' : ℤ) ≤ 3 * (D' : ℤ) →
        (sx' : ℤ) ≤ 10 * (M' : ℤ) - 30 * (k' : ℤ) + 3 * (51 - (M' : ℤ)) →
        (sx' : ℤ) ≤ 10 * (M' : ℤ) - 30 * (k' : ℤ) + ((51 - M' - 1 : ℕ) : ℤ) * (51 - (M' : ℤ)) →
        (4 : ℤ) * (M' : ℤ) - 102 ≤ (P' : ℤ) →
        (2 : ℤ) * (M' : ℤ) - 34 ≤ (P' : ℤ) →
        (2 : ℤ) * (P' : ℤ) - 2 * ((k' * (k' - 1) : ℕ) : ℤ) ≤ (sxx' : ℤ) →
        49 ≤ D' := by
      intro k' M' sx' P' sxx' D' h1 h2 h3 h4 h5 h6 h7 h8 h9
      have hk10 : k' ≤ 10 := by omega
      have h3D : (145 : ℤ) ≤ 3 * (D' : ℤ) := by
        by_cases hM47 : M' ≤ 47
        · interval_cases k' <;> omega
        · have hM_range : M' = 48 ∨ M' = 49 ∨ M' = 50 ∨ M' = 51 := by omega
          rcases hM_range with rfl | rfl | rfl | rfl <;> (interval_cases k' <;> omega)
      omega
    exact haux k M sx P sxx D h5k h6k hM51 hmain_ineq hsx_ub1 hsx_ub2 hP_ge1 hP_ge2 hsxx_ge_P
  obtain ⟨mD, hmD⟩ := hD_even
  omega

end OMA.P_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1_H2_R1_H1

open Erdos827 EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro T Z ht hz disj gp clean no
  obtain ⟨c, hc, bound⟩ := Erdos827Fan.radius_coloring (T ∪ Z) gp
  let F := T.powersetCard 2
  have hf : F.card = 3 := by
    rw [show F = T.powersetCard 2 from rfl, card_powersetCard, ht]
    decide
  have sub (B : Finset ℝ²) (hb : B ∈ F) : B ⊆ T ∪ Z :=
    fun _ hx => mem_union_left _ ((mem_powersetCard.mp hb).1 hx)
  have notMem_T (z : ℝ²) (hz' : z ∈ Z) : z ∉ T :=
    fun hzt => disjoint_left.mp disj hzt hz'
  have ext (B : Finset ℝ²) (hb : B ∈ F) (z : ℝ²) (h : z ∈ Z) : z ∈ (T ∪ Z) \ B :=
    mem_sdiff.mpr ⟨mem_union_right T h,
      fun hzb => notMem_T z h ((mem_powersetCard.mp hb).1 hzb)⟩
  have card_ins (B : Finset ℝ²) (hb : B ∈ F) (z : ℝ²) (h : z ∈ Z) : (insert z B).card = 3 := by
    rw [card_insert_of_notMem (mem_sdiff.mp (ext B hb z h)).2, (mem_powersetCard.mp hb).2]
  have on_circ (B : Finset ℝ²) (hb : B ∈ F) (z : ℝ²) (h : z ∈ Z) (r : ℝ) :
      c (insert z B) = r ↔ OnCircleOfRadius (insert z B) r :=
    hc (insert z B) (insert_subset (mem_union_right T h) (sub B hb)) (card_ins B hb z h) r
  let col : ℝ² → Finset ℝ := fun u => F.image (fun B => c (insert u B))
  have hcol_card : ∀ u ∈ Z, (col u).card = 3 := by
    intro u hu
    rw [show col u = F.image (fun B => c (insert u B)) from rfl, card_image_of_injOn, hf]
    intro B1 hB1 B2 hB2 heq
    by_contra hne
    have hsub1 : insert u B1 ⊆ insert u T := insert_subset_insert u (mem_powersetCard.mp hB1).1
    have hsub2 : insert u B2 ⊆ insert u T := insert_subset_insert u (mem_powersetCard.mp hB2).1
    have hne_ins : insert u B1 ≠ insert u B2 := by
      intro h
      apply hne
      have h1 : (insert u B1).erase u = B1 :=
        erase_insert (mem_sdiff.mp (ext B1 hB1 u hu)).2
      have h2 : (insert u B2).erase u = B2 :=
        erase_insert (mem_sdiff.mp (ext B2 hB2 u hu)).2
      rw [← h1, ← h2, h]
    have hcirc1 : OnCircleOfRadius (insert u B1) (c (insert u B1)) :=
      (on_circ B1 hB1 u hu _).mp rfl
    have hcirc2 : OnCircleOfRadius (insert u B2) (c (insert u B1)) :=
      (on_circ B2 hB2 u hu _).mp heq.symm
    exact clean u hu (insert u B1) hsub1 (insert u B2) hsub2
      (card_ins B1 hB1 u hu) (card_ins B2 hB2 u hu) hne_ins _ hcirc1 hcirc2
  let hit (r : ℝ) (C : Finset ℝ²) := ((T ∪ Z) \ C).filter fun z => c (insert z C) = r
  have hmult : ∀ r : ℝ, (Z.filter (fun u => r ∈ col u)).card ≤ 6 := by
    intro r
    have hsub_hit : Z.filter (fun u => r ∈ col u) ⊆ F.biUnion (hit r) := by
      intro u hu
      obtain ⟨huZ, hur⟩ := mem_filter.mp hu
      obtain ⟨B, hB, hBr⟩ := mem_image.mp hur
      exact mem_biUnion.mpr ⟨B, hB, mem_filter.mpr ⟨ext B hB u huZ, hBr⟩⟩
    calc
      (Z.filter (fun u => r ∈ col u)).card ≤ (F.biUnion (hit r)).card := card_le_card hsub_hit
      _ ≤ ∑ C ∈ F, (hit r C).card := card_biUnion_le
      _ ≤ F.card • 2 := sum_le_card_nsmul F (fun C => (hit r C).card) 2
          (fun C hC => bound C (sub C hC) (mem_powersetCard.mp hC).2 r)
      _ = 6 := by rw [hf]; decide
  have hbound := OMA.P_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1_H2_R1_H1.disjoint_pairs_bound Z col hz hcol_card hmult
  refine hbound.trans (sum_le_sum fun u hu => card_le_card fun v hv => ?_)
  obtain ⟨hvZ, hvu, hdisj⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hvZ, ⟨hvu, ?_⟩, ?_⟩
  · intro B hB C hC r hru hrv
    have hr1 : r ∈ col u := mem_image.mpr ⟨B, hB, (on_circ B hB u hu r).mpr hru⟩
    have hr2 : r ∈ col v := mem_image.mpr ⟨C, hC, (on_circ C hC v hvZ r).mpr hrv⟩
    exact disjoint_left.mp hdisj hr1 hr2
  · let Y := insert u (insert v T)
    have hYsub : Y ⊆ T ∪ Z :=
      insert_subset (mem_union_right T hu) (insert_subset (mem_union_right T hvZ) subset_union_left)
    have hu_not : u ∉ insert v T := by
      rw [mem_insert]
      push Not
      exact ⟨hvu.symm, notMem_T u hu⟩
    have hYcard : Y.card = 5 := by
      dsimp only [Y]
      rw [card_insert_of_notMem hu_not, card_insert_of_notMem (notMem_T v hvZ), ht]
    have hnot_rain : ¬ HasDistinctCircumradii Y := fun hr => no ⟨Y, hYsub, hYcard, hr⟩
    unfold HasDistinctCircumradii at hnot_rain
    push Not at hnot_rain
    obtain ⟨A, hAY, D, hDY, hA3, hD3, hAD, r, hAr, hDr⟩ := hnot_rain
    by_cases hAuv : u ∈ A ∧ v ∈ A
    · exact ⟨A, hAY, D, hDY, hA3, hD3, hAD, hAuv.1, hAuv.2, r, hAr, hDr⟩
    · by_cases hDuv : u ∈ D ∧ v ∈ D
      · exact ⟨D, hDY, A, hAY, hD3, hA3, hAD.symm, hDuv.1, hDuv.2, r, hDr, hAr⟩
      · exfalso
        have hsub_u_or_v : ∀ X ⊆ Y, ¬ (u ∈ X ∧ v ∈ X) → X ⊆ insert u T ∨ X ⊆ insert v T := by
          intro X hXY hnot
          by_cases huX : u ∈ X
          · left
            have hvX : v ∉ X := fun hv' => hnot ⟨huX, hv'⟩
            intro x hx
            have hxY := hXY hx
            simp only [Y, mem_insert] at hxY ⊢
            rcases hxY with rfl | rfl | hxT
            · exact Or.inl rfl
            · exact (hvX hx).elim
            · exact Or.inr hxT
          · right
            intro x hx
            have hxY := hXY hx
            simp only [Y, mem_insert] at hxY ⊢
            rcases hxY with rfl | rfl | hxT
            · exact (huX hx).elim
            · exact Or.inl rfl
            · exact Or.inr hxT
        have hAu_or_v := hsub_u_or_v A hAY hAuv
        have hDu_or_v := hsub_u_or_v D hDY hDuv
        have h_no_cross : ∀ X1 X2, X1 ⊆ insert u T → X2 ⊆ insert v T →
            X1.card = 3 → X2.card = 3 → X1 ≠ X2 →
            OnCircleOfRadius X1 r → OnCircleOfRadius X2 r → False := by
          intro X1 X2 hX1 hX2 hX1c hX2c hXne hX1r hX2r
          by_cases hu1 : u ∈ X1
          · by_cases hv2 : v ∈ X2
            · let B1 := X1.erase u
              let B2 := X2.erase v
              have hB1 : B1 ∈ F := mem_powersetCard.mpr
                ⟨fun x hx => by
                  obtain ⟨hxne, hx1⟩ := mem_erase.mp hx
                  exact (mem_insert.mp (hX1 hx1)).resolve_left hxne,
                 by rw [card_erase_of_mem hu1, hX1c]⟩
              have hB2 : B2 ∈ F := mem_powersetCard.mpr
                ⟨fun x hx => by
                  obtain ⟨hxne, hx2⟩ := mem_erase.mp hx
                  exact (mem_insert.mp (hX2 hx2)).resolve_left hxne,
                 by rw [card_erase_of_mem hv2, hX2c]⟩
              have h1eq : insert u B1 = X1 := insert_erase hu1
              have h2eq : insert v B2 = X2 := insert_erase hv2
              rw [← h1eq] at hX1r
              rw [← h2eq] at hX2r
              have hr1 : r ∈ col u := mem_image.mpr ⟨B1, hB1, (on_circ B1 hB1 u hu r).mpr hX1r⟩
              have hr2 : r ∈ col v := mem_image.mpr ⟨B2, hB2, (on_circ B2 hB2 v hvZ r).mpr hX2r⟩
              exact disjoint_left.mp hdisj hr1 hr2
            · have hX2T : X2 ⊆ T := fun x hx =>
                (mem_insert.mp (hX2 hx)).resolve_left (fun h => hv2 (h ▸ hx))
              exact clean u hu X1 hX1 X2 (hX2T.trans (subset_insert u T)) hX1c hX2c hXne r hX1r hX2r
          · have hX1T : X1 ⊆ T := fun x hx =>
              (mem_insert.mp (hX1 hx)).resolve_left (fun h => hu1 (h ▸ hx))
            exact clean v hvZ X1 (hX1T.trans (subset_insert v T)) X2 hX2 hX1c hX2c hXne r hX1r hX2r
        rcases hAu_or_v with hAu | hAv <;> rcases hDu_or_v with hDu | hDv
        · exact clean u hu A hAu D hDu hA3 hD3 hAD r hAr hDr
        · exact h_no_cross A D hAu hDv hA3 hD3 hAD hAr hDr
        · exact h_no_cross D A hDu hAv hD3 hA3 hAD.symm hDr hAr
        · exact clean v hvZ A hAv D hDv hA3 hD3 hAD r hAr hDr

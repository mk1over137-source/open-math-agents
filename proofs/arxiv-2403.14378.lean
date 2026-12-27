import OMAStatements.S_arxiv_2403_14378

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/mo-336034.lean#L1056-L1092 (via LTS Wiki)
-- This namespace is reused from that file: the Poincare-Miranda theorem on the Hilbert cube.
namespace MO336034.PoincareMiranda

open Filter Topology

noncomputable section

/-! ### 1. Finite parity lemmas -/

lemma card_even_of_involution {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (s : Finset α), s.card ≤ n →
    ∀ (f : α → α),
      (∀ x ∈ s, f x ∈ s) →
      (∀ x ∈ s, f (f x) = x) →
      (∀ x ∈ s, f x ≠ x) →
      Even s.card
  | 0, s, hle, _, _, _, _ => by
      have hs : s.card = 0 := Nat.le_zero.mp hle
      rw [hs]; exact ⟨0, rfl⟩
  | n + 1, s, hle, f, hmem, hinv, hne => by
      by_cases hempty : s = ∅
      · rw [hempty]; exact ⟨0, rfl⟩
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        let y := f x
        have hy : y ∈ s := hmem x hx
        have hxy : y ≠ x := hne x hx
        let s' := (s.erase x).erase y
        have hy_er : y ∈ s.erase x := Finset.mem_erase.mpr ⟨hxy, hy⟩
        have hcard : s.card = s'.card + 2 := by
          have h1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
          have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hy_er
          omega
        have hs'_le : s'.card ≤ n := by omega
        have hmem' : ∀ z ∈ s', f z ∈ s' := by
          intro z hz
          have hz1 : z ≠ y ∧ z ∈ s.erase x := Finset.mem_erase.mp hz
          have hz2 : z ≠ x ∧ z ∈ s := Finset.mem_erase.mp hz1.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem z hz2.2⟩⟩
          · intro heq
            have : f (f z) = f y := congrArg f heq
            rw [hinv z hz2.2, hinv x hx] at this
            exact hz2.1 this
          · intro heq
            have : f (f z) = f x := congrArg f heq
            rw [hinv z hz2.2] at this
            exact hz1.1 this
        have hinv' : ∀ z ∈ s', f (f z) = z := fun z hz =>
          hinv z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
        have hne' : ∀ z ∈ s', f z ≠ z := fun z hz =>
          hne z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
        obtain ⟨k, hk⟩ := card_even_of_involution n s' hs'_le f hmem' hinv' hne'
        refine ⟨k + 1, ?_⟩
        omega

def IsPanchromatic {N : ℕ} (v : Fin (N + 1) → Fin (N + 1)) : Prop :=
  ∀ j : Fin (N + 1), ∃ k : Fin (N + 1), v k = j

def IsDoor {N : ℕ} (v : Fin (N + 2) → Fin (N + 2)) (skip : Fin (N + 2)) : Prop :=
  ∀ j : Fin (N + 1), ∃ k : Fin (N + 2), k ≠ skip ∧ v k = j.castSucc

lemma card_doors_mod_two {N : ℕ} (v : Fin (N + 2) → Fin (N + 2)) :
    letI := Classical.decPred (IsDoor v)
    letI := Classical.dec (IsPanchromatic v)
    ((Finset.univ : Finset (Fin (N + 2))).filter (IsDoor v)).card % 2 =
      if IsPanchromatic v then 1 else 0 := by
  classical
  by_cases hpan : IsPanchromatic v
  · rw [if_pos hpan]
    have hsurj : Function.Surjective v := hpan
    have hinj : Function.Injective v := Finite.injective_iff_surjective.mpr hsurj
    obtain ⟨k₀, hk₀⟩ := hsurj (Fin.last (N + 1))
    have hfilt : (Finset.univ : Finset (Fin (N + 2))).filter (IsDoor v) = {k₀} := by
      ext skip
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hdoor
        by_contra hne
        have hvne : v skip ≠ Fin.last (N + 1) := by
          rw [← hk₀]
          exact fun h => hne (hinj h)
        have hvlt : (v skip).val < N + 1 := by
          have := (v skip).isLt
          have : (v skip).val ≠ N + 1 := fun h => hvne (Fin.ext h)
          omega
        obtain ⟨k, hk_ne, hk_eq⟩ := hdoor ⟨(v skip).val, hvlt⟩
        have : v k = v skip := Fin.ext (by simpa using congrArg Fin.val hk_eq)
        exact hk_ne (hinj this)
      · intro hskip j
        subst hskip
        obtain ⟨k, hk⟩ := hsurj j.castSucc
        refine ⟨k, ?_, hk⟩
        intro hkk
        have h1 : (v k).val = N + 1 := by rw [hkk, hk₀]; rfl
        have h2 : (v k).val = j.val := by rw [hk]; rfl
        omega
    rw [hfilt, Finset.card_singleton]
  · rw [if_neg hpan]
    by_cases hex : ∃ skip, IsDoor v skip
    · obtain ⟨skip₀, hskip₀⟩ := hex
      have hno_last : ∀ k, v k ≠ Fin.last (N + 1) := by
        intro k hk
        apply hpan
        intro j
        by_cases hj : j = Fin.last (N + 1)
        · exact ⟨k, hj ▸ hk⟩
        · have hjlt : j.val < N + 1 := by
            have := j.isLt
            have : j.val ≠ N + 1 := fun h => hj (Fin.ext h)
            omega
          obtain ⟨m, _, hm⟩ := hskip₀ ⟨j.val, hjlt⟩
          exact ⟨m, Fin.ext (by simpa using congrArg Fin.val hm)⟩
      let w : Fin (N + 2) → Fin (N + 1) := fun k =>
        ⟨(v k).val, by
          have := (v k).isLt
          have hne : (v k).val ≠ N + 1 := fun h => hno_last k (Fin.ext h)
          omega⟩
      have hw_cast : ∀ k, (w k).castSucc = v k := fun k => Fin.ext rfl
      have hlt : Fintype.card (Fin (N + 1)) < Fintype.card (Fin (N + 2)) := by simp
      obtain ⟨k₁, k₂, hne12, hweq⟩ := Fintype.exists_ne_map_eq_of_card_lt w hlt
      have himg1 : (Finset.univ.erase k₁).image w = Finset.univ := by
        ext j
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
        obtain ⟨k, _, hk⟩ := hskip₀ j
        have hwk : w k = j := Fin.ext (by simpa using congrArg Fin.val hk)
        by_cases hkk₁ : k = k₁
        · exact ⟨k₂, hne12.symm, hweq.symm.trans (hkk₁ ▸ hwk)⟩
        · exact ⟨k, hkk₁, hwk⟩
      have hcard_er : (Finset.univ.erase k₁ : Finset (Fin (N + 2))).card =
          ((Finset.univ.erase k₁).image w).card := by
        rw [himg1, Finset.card_erase_of_mem (Finset.mem_univ k₁)]
        simp
      have hinj1 : Set.InjOn w (Finset.univ.erase k₁ : Set (Fin (N + 2))) :=
        Finset.injOn_of_card_image_eq hcard_er.symm
      have hfilt : (Finset.univ : Finset (Fin (N + 2))).filter (IsDoor v) = {k₁, k₂} := by
        ext skip
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hdoor
          by_contra hnot
          push Not at hnot
          obtain ⟨k, hk_ne, hk_eq⟩ := hdoor (w skip)
          have hwk : w k = w skip := Fin.ext (by simpa using congrArg Fin.val hk_eq)
          by_cases hk1 : k = k₁
          · rw [hk1] at hwk
            have hmem2 : k₂ ∈ (Finset.univ.erase k₁ : Finset (Fin (N + 2))) :=
              Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_univ _⟩
            have hmemo : skip ∈ (Finset.univ.erase k₁ : Finset (Fin (N + 2))) :=
              Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ _⟩
            exact hnot.2 (hinj1 hmemo hmem2 (hwk.symm.trans hweq))
          · have hmemk : k ∈ (Finset.univ.erase k₁ : Finset (Fin (N + 2))) :=
              Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ _⟩
            have hmemo : skip ∈ (Finset.univ.erase k₁ : Finset (Fin (N + 2))) :=
              Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ _⟩
            exact hk_ne (hinj1 hmemk hmemo hwk)
        · rintro (hskip | hskip) j
          · rw [hskip]
            have hj : j ∈ (Finset.univ.erase k₁).image w := by rw [himg1]; exact Finset.mem_univ j
            obtain ⟨k, hk, hwk⟩ := Finset.mem_image.mp hj
            exact ⟨k, (Finset.mem_erase.mp hk).1, by rw [← hw_cast k, hwk]⟩
          · rw [hskip]
            have hj : j ∈ (Finset.univ.erase k₁).image w := by rw [himg1]; exact Finset.mem_univ j
            obtain ⟨k, hk, hwk⟩ := Finset.mem_image.mp hj
            by_cases hkk2 : k = k₂
            · subst hkk2
              exact ⟨k₁, hne12, by rw [← hw_cast k₁, hweq, hwk]⟩
            · exact ⟨k, hkk2, by rw [← hw_cast k, hwk]⟩
      rw [hfilt, Finset.card_pair hne12]
    · push Not at hex
      have hfilt : (Finset.univ : Finset (Fin (N + 2))).filter (IsDoor v) = ∅ := by
        ext skip; simp [hex skip]
      rw [hfilt]; simp

/-! ### 2. Kuhn triangulation and Kuhn's cubical Sperner lemma -/

abbrev KuhnSimplex (N M : ℕ) := (Fin N → Fin M) × Equiv.Perm (Fin N)

def kuhnVert {N M : ℕ} (a : Fin N → Fin M) (π : Equiv.Perm (Fin N))
    (k : Fin (N + 1)) : Fin N → Fin (M + 1) :=
  fun i => ⟨(a i).val + if (π.symm i).val < k.val then 1 else 0, by
    have := (a i).isLt; split_ifs <;> omega⟩

def cycLeft (N : ℕ) : Equiv.Perm (Fin (N + 1)) where
  toFun r := if h : r.val + 1 < N + 1 then ⟨r.val + 1, h⟩ else ⟨0, Nat.succ_pos N⟩
  invFun r := if h : 0 < r.val then ⟨r.val - 1, by omega⟩ else Fin.last N
  left_inv r := by
    apply Fin.ext
    by_cases h : r.val + 1 < N + 1
    · simp [h]
    · simp [h]; omega
  right_inv r := by
    apply Fin.ext
    by_cases h : 0 < r.val
    · have h1 : r.val - 1 + 1 < N + 1 := by omega
      simp [h, h1]; omega
    · have hr : r.val = 0 := by omega
      simp [hr, Fin.last]

lemma cycLeft_last (N : ℕ) : cycLeft N (Fin.last N) = ⟨0, Nat.succ_pos N⟩ := by
  apply Fin.ext
  simp [cycLeft, Fin.last]

lemma cycLeft_symm_zero (N : ℕ) : (cycLeft N).symm ⟨0, Nat.succ_pos N⟩ = Fin.last N := by
  apply Fin.ext
  simp [cycLeft, Fin.last]

lemma cycLeft_symm_pos (N : ℕ) (r : Fin (N + 1)) (hr : 0 < r.val) :
    ((cycLeft N).symm r).val = r.val - 1 := by
  simp only [cycLeft, Equiv.coe_fn_symm_mk, dif_pos hr]

def snocPerm {N : ℕ} (π₀ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) where
  toFun r := if h : r.val = 0 then Fin.last N else (π₀ ⟨r.val - 1, by omega⟩).castSucc
  invFun i := if h : i.val = N then ⟨0, Nat.succ_pos N⟩ else (π₀.symm ⟨i.val, by omega⟩).succ
  left_inv r := by
    apply Fin.ext
    by_cases h : r.val = 0
    · simp [h, Fin.last]
    · have hlt : (π₀ ⟨r.val - 1, by omega⟩).val < N := (π₀ _).isLt
      have hne : (π₀ ⟨r.val - 1, by omega⟩).val ≠ N := Nat.ne_of_lt hlt
      simp [h, hne]
      omega
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val = N
    · simp [h, Fin.last]
    · simp [h]

lemma snocPerm_zero {N : ℕ} (π₀ : Equiv.Perm (Fin N)) :
    snocPerm π₀ ⟨0, Nat.succ_pos N⟩ = Fin.last N := by
  apply Fin.ext
  simp [snocPerm, Fin.last]

lemma snocPerm_symm_last {N : ℕ} (π₀ : Equiv.Perm (Fin N)) :
    (snocPerm π₀).symm (Fin.last N) = ⟨0, Nat.succ_pos N⟩ := by
  apply Fin.ext
  simp [snocPerm, Fin.last]

lemma snocPerm_symm_castSucc {N : ℕ} (π₀ : Equiv.Perm (Fin N)) (r : Fin N) :
    (snocPerm π₀).symm r.castSucc = (π₀.symm r).succ := by
  apply Fin.ext
  have hne : r.val ≠ N := Nat.ne_of_lt r.isLt
  simp [snocPerm, hne]

lemma kuhnVert_swap_adj {N M : ℕ} (a : Fin N → Fin M) (π : Equiv.Perm (Fin N))
    (k : Fin (N + 1)) (hk0 : 0 < k.val) (hkN : k.val < N) :
    let k₁ : Fin N := ⟨k.val - 1, by omega⟩
    let k₂ : Fin N := ⟨k.val, hkN⟩
    ∀ m : Fin (N + 1), m ≠ k →
      kuhnVert a (π * Equiv.swap k₁ k₂) m = kuhnVert a π m := by
  intro k₁ k₂ m hm
  funext i
  apply Fin.ext
  simp only [kuhnVert]
  have hsymm : (π * Equiv.swap k₁ k₂).symm i = Equiv.swap k₁ k₂ (π.symm i) := by
    simp [Equiv.Perm.mul_def]
  rw [hsymm]
  have hmne : m.val ≠ k.val := fun h => hm (Fin.ext h)
  have hiff : (Equiv.swap k₁ k₂ (π.symm i)).val < m.val ↔ (π.symm i).val < m.val := by
    by_cases h1 : π.symm i = k₁
    · rw [h1, Equiv.swap_apply_left]; simp [k₁, k₂]; omega
    · by_cases h2 : π.symm i = k₂
      · rw [h2, Equiv.swap_apply_right]; simp [k₁, k₂]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp [hiff]

lemma kuhnVert_shift_zero {N M : ℕ} (a : Fin (N + 1) → Fin M) (π : Equiv.Perm (Fin (N + 1)))
    (hstep : (a (π ⟨0, Nat.succ_pos N⟩)).val + 1 < M) :
    let j := π ⟨0, Nat.succ_pos N⟩
    let a' : Fin (N + 1) → Fin M := Function.update a j ⟨(a j).val + 1, hstep⟩
    let π' : Equiv.Perm (Fin (N + 1)) := π * cycLeft N
    ∀ m : Fin (N + 1), kuhnVert a' π' m.castSucc = kuhnVert a π m.succ := by
  intro j a' π' m
  funext i
  apply Fin.ext
  simp only [kuhnVert]
  have hsymm : π'.symm i = (cycLeft N).symm (π.symm i) := by
    simp [π', Equiv.Perm.mul_def]
  rw [hsymm]
  by_cases hij : i = j
  · subst hij
    have hpi : π.symm j = ⟨0, Nat.succ_pos N⟩ := by simp [j]
    rw [hpi, cycLeft_symm_zero]
    have ha' : (a' j).val = (a j).val + 1 := by simp [a']
    rw [ha']
    have hmle : ¬ ((Fin.last N).val < m.castSucc.val) := by
      have := m.isLt; simp only [Fin.val_last, Fin.val_castSucc]; omega
    have h0lt : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)).val < m.succ.val := Nat.succ_pos _
    rw [if_neg hmle, if_pos h0lt, add_zero]
  · have ha' : a' i = a i := Function.update_of_ne hij _ _
    rw [ha']
    have hpi_ne : (π.symm i).val ≠ 0 := by
      intro h0
      apply hij
      have : π.symm i = ⟨0, Nat.succ_pos N⟩ := Fin.ext h0
      simpa [j] using congrArg π this
    have hpi_pos : 0 < (π.symm i).val := Nat.pos_of_ne_zero hpi_ne
    rw [cycLeft_symm_pos N (π.symm i) hpi_pos]
    have hiff : (π.symm i).val - 1 < m.castSucc.val ↔ (π.symm i).val < m.succ.val := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    simp only [hiff]

lemma kuhnVert_snoc {N M : ℕ} (hM : 0 < M)
    (a₀ : Fin N → Fin M) (π₀ : Equiv.Perm (Fin N)) (m : Fin (N + 1)) :
    kuhnVert (Fin.snoc (α := fun _ => Fin M) a₀ ⟨M - 1, by omega⟩) (snocPerm π₀) m.succ =
      Fin.snoc (α := fun _ => Fin (M + 1)) (kuhnVert a₀ π₀ m) (Fin.last M) := by
  funext i
  apply Fin.ext
  refine Fin.lastCases ?_ ?_ i
  · dsimp only [kuhnVert]
    rw [Fin.snoc_last, Fin.snoc_last, snocPerm_symm_last]
    have hpos : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)).val < m.succ.val := Nat.succ_pos _
    rw [if_pos hpos]
    simp only [Fin.val_last]
    omega
  · intro r
    dsimp only [kuhnVert]
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, snocPerm_symm_castSucc]
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
    rfl

private def kuhnAllDoors {N M : ℕ} (c : (Fin (N + 1) → Fin (M + 1)) → Fin (N + 2)) :
    Finset (KuhnSimplex (N + 1) M × Fin (N + 2)) :=
  letI := Classical.decPred
    (fun p : KuhnSimplex (N + 1) M × Fin (N + 2) => IsDoor (fun k => c (kuhnVert p.1.1 p.1.2 k)) p.2)
  Finset.univ.filter fun p => IsDoor (fun k => c (kuhnVert p.1.1 p.1.2 k)) p.2

private def kuhnIsBdry {N M : ℕ} (p : KuhnSimplex (N + 1) M × Fin (N + 2)) : Prop :=
  p.2.val = 0 ∧ p.1.2 ⟨0, Nat.succ_pos N⟩ = Fin.last N ∧ (p.1.1 (Fin.last N)).val + 1 = M

private lemma kuhn_allDoors_mod_two {N M : ℕ}
    (c : (Fin (N + 1) → Fin (M + 1)) → Fin (N + 2)) :
    letI := Classical.decPred
      (fun s : KuhnSimplex (N + 1) M => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))
    (kuhnAllDoors c).card % 2 =
      ((Finset.univ : Finset (KuhnSimplex (N + 1) M)).filter
        (fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))).card % 2 := by
  classical
  let isPan : KuhnSimplex (N + 1) M → Prop :=
    fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k))
  have hsum1 : (kuhnAllDoors c).card =
      ∑ s : KuhnSimplex (N + 1) M,
        ((Finset.univ : Finset (Fin (N + 2))).filter
          (IsDoor (fun k => c (kuhnVert s.1 s.2 k)))).card := by
    have : kuhnAllDoors c = (Finset.univ : Finset (KuhnSimplex (N + 1) M)).biUnion
        (fun s => ((Finset.univ : Finset (Fin (N + 2))).filter
          (IsDoor (fun k => c (kuhnVert s.1 s.2 k)))).map
          ⟨fun k => (s, k), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨s, k⟩
      simp only [kuhnAllDoors, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro h; exact ⟨s, k, h, rfl⟩
      · rintro ⟨s', k', h, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact h
    rw [this, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun s _ => ?_
      exact Finset.card_map _
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have hsum2 : ((Finset.univ : Finset (KuhnSimplex (N + 1) M)).filter isPan).card =
      ∑ s : KuhnSimplex (N + 1) M, if isPan s then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hsum1, hsum2, Finset.sum_nat_mod, Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcd := card_doors_mod_two (fun k => c (kuhnVert s.1 s.2 k))
  simpa [isPan] using hcd

private lemma kuhn_no_bad_zero {N M : ℕ}
    (c : (Fin (N + 1) → Fin (M + 1)) → Fin (N + 2))
    (hM_col : ∀ v (i : Fin (N + 1)), (v i).val = M → (c v).val ≤ i.val)
    {p : KuhnSimplex (N + 1) M × Fin (N + 2)} (hp : p ∈ kuhnAllDoors c)
    (hk0 : p.2.val = 0) (haM : (p.1.1 (p.1.2 ⟨0, Nat.succ_pos N⟩)).val + 1 = M) :
    p.1.2 ⟨0, Nat.succ_pos N⟩ = Fin.last N := by
  classical
  rcases p with ⟨⟨a, π⟩, k⟩
  have hdoor : IsDoor (fun m => c (kuhnVert a π m)) k := (Finset.mem_filter.mp hp).2
  obtain ⟨m, hmne, hmeq⟩ := hdoor (Fin.last N)
  have hmpos : 0 < m.val := by
    have : m.val ≠ 0 := fun h => hmne (Fin.ext (h.trans hk0.symm))
    omega
  let j := π ⟨0, Nat.succ_pos N⟩
  have hvj : (kuhnVert a π m j).val = M := by
    simp only [kuhnVert]
    have hpi : π.symm j = ⟨0, Nat.succ_pos N⟩ := by simp [j]
    rw [hpi]
    change (a j).val + (if (0 : ℕ) < m.val then 1 else 0) = M
    rw [if_pos hmpos]
    exact haM
  have hle := hM_col (kuhnVert a π m) j hvj
  have hval : (c (kuhnVert a π m)).val = N := by
    simpa using congrArg Fin.val hmeq
  have hjlt := j.isLt
  exact Fin.ext (by simp only [Fin.val_last]; omega)

private lemma kuhn_no_bad_last {N M : ℕ}
    (c : (Fin (N + 1) → Fin (M + 1)) → Fin (N + 2))
    (h0 : ∀ v (i : Fin (N + 1)), (v i).val = 0 → c v ≠ i.castSucc)
    {p : KuhnSimplex (N + 1) M × Fin (N + 2)} (hp : p ∈ kuhnAllDoors c)
    (hkN : p.2.val = N + 1) :
    0 < (p.1.1 (p.1.2 (Fin.last N))).val := by
  classical
  rcases p with ⟨⟨a, π⟩, k⟩
  by_contra hle0
  have ha0 : (a (π (Fin.last N))).val = 0 := Nat.eq_zero_of_not_pos hle0
  have hdoor : IsDoor (fun m => c (kuhnVert a π m)) k := (Finset.mem_filter.mp hp).2
  let j := π (Fin.last N)
  obtain ⟨m, hmne, hmeq⟩ := hdoor j
  have hmlt : m.val < N + 1 := by
    have := m.isLt
    have : m.val ≠ N + 1 := fun h => hmne (Fin.ext (h.trans hkN.symm))
    omega
  have hvj : (kuhnVert a π m j).val = 0 := by
    simp only [kuhnVert]
    have hpi : π.symm j = Fin.last N := by simp [j]
    rw [hpi]
    change (a j).val + (if N < m.val then 1 else 0) = 0
    have hnot : ¬ (N < m.val) := by omega
    rw [if_neg hnot, ha0]
  exact h0 (kuhnVert a π m) j hvj hmeq

private def kuhnTwin (N M : ℕ) :
    KuhnSimplex (N + 1) M × Fin (N + 2) → KuhnSimplex (N + 1) M × Fin (N + 2) :=
  fun p =>
    let a := p.1.1; let π := p.1.2; let k := p.2
    if h0k : k.val = 0 then
      let j := π ⟨0, Nat.succ_pos N⟩
      if hst : (a j).val + 1 < M then
        ((Function.update a j ⟨(a j).val + 1, hst⟩, π * cycLeft N), Fin.last (N + 1))
      else p
    else if hNk : k.val = N + 1 then
      let j := π (Fin.last N)
      if hpos : 0 < (a j).val then
        ((Function.update a j ⟨(a j).val - 1, by have := (a j).isLt; omega⟩,
          π * (cycLeft N).symm), ⟨0, Nat.succ_pos (N + 1)⟩)
      else p
    else
      let k₁ : Fin (N + 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
      let k₂ : Fin (N + 1) := ⟨k.val, by have := k.isLt; omega⟩
      ((a, π * Equiv.swap k₁ k₂), k)

private lemma kuhnTwin_zero {N M : ℕ} (a : Fin (N + 1) → Fin M) (π : Equiv.Perm (Fin (N + 1)))
    (k : Fin (N + 2)) (h0k : k.val = 0)
    (hst : (a (π ⟨0, Nat.succ_pos N⟩)).val + 1 < M) :
    kuhnTwin N M ((a, π), k) =
      ((Function.update a (π ⟨0, Nat.succ_pos N⟩)
          ⟨(a (π ⟨0, Nat.succ_pos N⟩)).val + 1, hst⟩,
        π * cycLeft N), Fin.last (N + 1)) := by
  dsimp only [kuhnTwin]; rw [dif_pos h0k, dif_pos hst]

private lemma kuhnTwin_last {N M : ℕ} (a : Fin (N + 1) → Fin M) (π : Equiv.Perm (Fin (N + 1)))
    (k : Fin (N + 2)) (h0k : k.val ≠ 0) (hNk : k.val = N + 1)
    (hpos : 0 < (a (π (Fin.last N))).val) :
    kuhnTwin N M ((a, π), k) =
      ((Function.update a (π (Fin.last N))
          ⟨(a (π (Fin.last N))).val - 1, by have := (a (π (Fin.last N))).isLt; omega⟩,
        π * (cycLeft N).symm), ⟨0, Nat.succ_pos (N + 1)⟩) := by
  dsimp only [kuhnTwin]; rw [dif_neg h0k, dif_pos hNk, dif_pos hpos]

private lemma kuhnTwin_mid {N M : ℕ} (a : Fin (N + 1) → Fin M) (π : Equiv.Perm (Fin (N + 1)))
    (k : Fin (N + 2)) (h0k : k.val ≠ 0) (hNk : k.val ≠ N + 1) :
    kuhnTwin N M ((a, π), k) =
      ((a, π * Equiv.swap ⟨k.val - 1, by have := k.isLt; omega⟩
          ⟨k.val, by have := k.isLt; omega⟩), k) := by
  dsimp only [kuhnTwin]; rw [dif_neg h0k, dif_neg hNk]

private lemma kuhn_intDoors_even {N M : ℕ}
    (c : (Fin (N + 1) → Fin (M + 1)) → Fin (N + 2))
    (h0 : ∀ v (i : Fin (N + 1)), (v i).val = 0 → c v ≠ i.castSucc)
    (hM_col : ∀ v (i : Fin (N + 1)), (v i).val = M → (c v).val ≤ i.val) :
    letI := Classical.decPred (fun p : KuhnSimplex (N + 1) M × Fin (N + 2) => ¬ kuhnIsBdry p)
    Even ((kuhnAllDoors c).filter (fun p => ¬ kuhnIsBdry p)).card := by
  classical
  let intDoors := (kuhnAllDoors c).filter (fun p => ¬ kuhnIsBdry p)
  suffices Even intDoors.card by convert this
  refine card_even_of_involution intDoors.card intDoors le_rfl (kuhnTwin N M) ?_ ?_ ?_
  · rintro ⟨⟨a, π⟩, k⟩ hp
    have hpall : ((a, π), k) ∈ kuhnAllDoors c := (Finset.mem_filter.mp hp).1
    have hnb : ¬ kuhnIsBdry ((a, π), k) := (Finset.mem_filter.mp hp).2
    have hdoor : IsDoor (fun m => c (kuhnVert a π m)) k := (Finset.mem_filter.mp hpall).2
    by_cases h0k : k.val = 0
    · let j := π ⟨0, Nat.succ_pos N⟩
      have hst : (a j).val + 1 < M := by
        have hlt := (a j).isLt
        by_contra hge
        have heqM : (a j).val + 1 = M := by omega
        have hjlast : j = Fin.last N := kuhn_no_bad_zero c hM_col hpall h0k heqM
        exact hnb ⟨h0k, hjlast, hjlast ▸ heqM⟩
      rw [kuhnTwin_zero a π k h0k hst]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro col
        obtain ⟨m, hmne, hmeq⟩ := hdoor col
        have hmpos : 0 < m.val := by
          have : m.val ≠ 0 := fun h => hmne (Fin.ext (h.trans h0k.symm))
          omega
        let m' : Fin (N + 1) := ⟨m.val - 1, by have := m.isLt; omega⟩
        have hm_eq : m'.succ = m := Fin.ext (by simp [m']; omega)
        refine ⟨m'.castSucc, Fin.castSucc_ne_last m', ?_⟩
        dsimp only
        rw [kuhnVert_shift_zero a π hst m', hm_eq]
        exact hmeq
      · intro hb
        have : (Fin.last (N + 1)).val = 0 := hb.1
        simp [Fin.last] at this
    · by_cases hNk : k.val = N + 1
      · let j := π (Fin.last N)
        have hpos : 0 < (a j).val := kuhn_no_bad_last c h0 hpall hNk
        rw [kuhnTwin_last a π k h0k hNk hpos]
        let a' : Fin (N + 1) → Fin M :=
          Function.update a j ⟨(a j).val - 1, by have := (a j).isLt; omega⟩
        let π' : Equiv.Perm (Fin (N + 1)) := π * (cycLeft N).symm
        have hπ'0 : π' ⟨0, Nat.succ_pos N⟩ = j := by
          change π ((cycLeft N).symm ⟨0, Nat.succ_pos N⟩) = j
          rw [cycLeft_symm_zero]
        have ha'j : (a' (π' ⟨0, Nat.succ_pos N⟩)).val + 1 < M := by
          rw [hπ'0]; simp only [a', Function.update_self]; have := (a j).isLt; omega
        have ha_back : Function.update a' (π' ⟨0, Nat.succ_pos N⟩)
            ⟨(a' (π' ⟨0, Nat.succ_pos N⟩)).val + 1, ha'j⟩ = a := by
          funext i
          apply Fin.ext
          by_cases hij : i = j
          · subst hij
            simp only [Function.update_apply, hπ'0, ↓reduceIte, a']
            omega
          · have hne : i ≠ π' ⟨0, Nat.succ_pos N⟩ := by rw [hπ'0]; exact hij
            simp only [Function.update_apply, hne, hij, ↓reduceIte, a']
        have hπ_back : π' * cycLeft N = π := by ext r; simp [π']
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro col
          obtain ⟨m, hmne, hmeq⟩ := hdoor col
          have hmlt : m.val < N + 1 := by
            have := m.isLt
            have : m.val ≠ N + 1 := fun h => hmne (Fin.ext (h.trans hNk.symm))
            omega
          let m' : Fin (N + 1) := ⟨m.val, hmlt⟩
          have hm_eq : m'.castSucc = m := Fin.ext rfl
          refine ⟨m'.succ, by intro h; exact Nat.succ_ne_zero _ (congrArg Fin.val h), ?_⟩
          have hshift := kuhnVert_shift_zero a' π' ha'j m'
          rw [ha_back, hπ_back, hm_eq] at hshift
          change c (kuhnVert a' π' m'.succ) = col.castSucc
          rw [← hshift]
          exact hmeq
        · intro hb
          have h1 : π' ⟨0, Nat.succ_pos N⟩ = Fin.last N := hb.2.1
          have h2 : (a' (Fin.last N)).val + 1 = M := hb.2.2
          rw [h1] at ha'j
          omega
      · have hk0 : 0 < k.val := Nat.pos_of_ne_zero h0k
        have hkN : k.val < N + 1 := by have := k.isLt; omega
        rw [kuhnTwin_mid a π k h0k hNk]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro col
          obtain ⟨m, hmne, hmeq⟩ := hdoor col
          refine ⟨m, hmne, ?_⟩
          dsimp only
          rw [kuhnVert_swap_adj a π k hk0 hkN m hmne]
          exact hmeq
        · intro hb; exact h0k hb.1
  · rintro ⟨⟨a, π⟩, k⟩ hp
    have hpall : ((a, π), k) ∈ kuhnAllDoors c := (Finset.mem_filter.mp hp).1
    have hnb : ¬ kuhnIsBdry ((a, π), k) := (Finset.mem_filter.mp hp).2
    by_cases h0k : k.val = 0
    · let j := π ⟨0, Nat.succ_pos N⟩
      have hst : (a j).val + 1 < M := by
        have hlt := (a j).isLt
        by_contra hge
        have heqM : (a j).val + 1 = M := by omega
        have hjlast : j = Fin.last N := kuhn_no_bad_zero c hM_col hpall h0k heqM
        exact hnb ⟨h0k, hjlast, hjlast ▸ heqM⟩
      rw [kuhnTwin_zero a π k h0k hst]
      have h0last : (Fin.last (N + 1)).val ≠ 0 := by simp [Fin.last]
      have hNlast : (Fin.last (N + 1)).val = N + 1 := by simp [Fin.last]
      have hπlast : (π * cycLeft N) (Fin.last N) = j := by
        change π (cycLeft N (Fin.last N)) = j
        rw [cycLeft_last]
      have hpos' : 0 < (Function.update a j ⟨(a j).val + 1, hst⟩
          ((π * cycLeft N) (Fin.last N))).val := by
        rw [hπlast, Function.update_self]; exact Nat.succ_pos _
      rw [kuhnTwin_last _ _ _ h0last hNlast hpos']
      refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext h0k.symm)
      · funext i
        apply Fin.ext
        by_cases hij : i = j
        · subst hij; simp only [Function.update_apply, hπlast, ↓reduceIte]; omega
        · have hne : i ≠ (π * cycLeft N) (Fin.last N) := by rw [hπlast]; exact hij
          simp only [Function.update_apply, hne, hij, ↓reduceIte]
      · ext r; simp
    · by_cases hNk : k.val = N + 1
      · let j := π (Fin.last N)
        have hpos : 0 < (a j).val := kuhn_no_bad_last c h0 hpall hNk
        rw [kuhnTwin_last a π k h0k hNk hpos]
        have hπ0 : (π * (cycLeft N).symm) ⟨0, Nat.succ_pos N⟩ = j := by
          change π ((cycLeft N).symm ⟨0, Nat.succ_pos N⟩) = j
          rw [cycLeft_symm_zero]
        have hst' : (Function.update a j ⟨(a j).val - 1, by have := (a j).isLt; omega⟩
            ((π * (cycLeft N).symm) ⟨0, Nat.succ_pos N⟩)).val + 1 < M := by
          rw [hπ0, Function.update_self]; dsimp only; have := (a j).isLt; omega
        rw [kuhnTwin_zero _ _ _ rfl hst']
        refine Prod.ext (Prod.ext ?_ ?_) (Fin.ext (by simp [Fin.last, hNk]))
        · funext i
          apply Fin.ext
          by_cases hij : i = j
          · subst hij; simp only [Function.update_apply, hπ0, ↓reduceIte]; omega
          · have hne : i ≠ (π * (cycLeft N).symm) ⟨0, Nat.succ_pos N⟩ := by rw [hπ0]; exact hij
            simp only [Function.update_apply, hne, hij, ↓reduceIte]
        · ext r; simp
      · rw [kuhnTwin_mid a π k h0k hNk, kuhnTwin_mid _ _ k h0k hNk]
        simp [mul_assoc]
  · rintro ⟨⟨a, π⟩, k⟩ hp
    have hpall : ((a, π), k) ∈ kuhnAllDoors c := (Finset.mem_filter.mp hp).1
    have hnb : ¬ kuhnIsBdry ((a, π), k) := (Finset.mem_filter.mp hp).2
    by_cases h0k : k.val = 0
    · let j := π ⟨0, Nat.succ_pos N⟩
      have hst : (a j).val + 1 < M := by
        have hlt := (a j).isLt
        by_contra hge
        have heqM : (a j).val + 1 = M := by omega
        have hjlast : j = Fin.last N := kuhn_no_bad_zero c hM_col hpall h0k heqM
        exact hnb ⟨h0k, hjlast, hjlast ▸ heqM⟩
      rw [kuhnTwin_zero a π k h0k hst]
      intro heq
      have hk_eq := congrArg (fun p => p.2.val) heq
      simp [Fin.last, h0k] at hk_eq
    · by_cases hNk : k.val = N + 1
      · let j := π (Fin.last N)
        have hpos : 0 < (a j).val := kuhn_no_bad_last c h0 hpall hNk
        rw [kuhnTwin_last a π k h0k hNk hpos]
        intro heq
        have hk_eq := congrArg (fun p => p.2.val) heq
        simp [hNk] at hk_eq
      · have hkN : k.val < N + 1 := by have := k.isLt; omega
        let k₁ : Fin (N + 1) := ⟨k.val - 1, by omega⟩
        let k₂ : Fin (N + 1) := ⟨k.val, hkN⟩
        rw [kuhnTwin_mid a π k h0k hNk]
        intro heq
        have hπ_eq : π * Equiv.swap k₁ k₂ = π := congrArg (fun p => p.1.2) heq
        have hsw1 : Equiv.swap k₁ k₂ = 1 := by
          simpa using congrArg (fun g => π⁻¹ * g) hπ_eq
        have hne12 : k₁ ≠ k₂ := by
          intro h
          have := congrArg Fin.val h
          simp [k₁, k₂] at this
          omega
        have := congrArg (fun g : Equiv.Perm (Fin (N + 1)) => g k₁) hsw1
        simp [Equiv.swap_apply_left] at this
        exact hne12.symm this

private lemma kuhn_bdryDoors_card {N M : ℕ} (hM : 0 < M)
    (c : (Fin (N + 1) → Fin (M + 1)) → Fin (N + 2))
    (hM_col : ∀ v (i : Fin (N + 1)), (v i).val = M → (c v).val ≤ i.val) :
    let snocU : (Fin N → Fin (M + 1)) → (Fin (N + 1) → Fin (M + 1)) :=
      fun u => Fin.snoc (α := fun _ => Fin (M + 1)) u (Fin.last M)
    let c' : (Fin N → Fin (M + 1)) → Fin (N + 1) := fun u =>
      ⟨(c (snocU u)).val, by
        have hv : (snocU u (Fin.last N)).val = M := by
          simp only [snocU, Fin.snoc_last, Fin.val_last]
        have hle := hM_col (snocU u) (Fin.last N) hv
        simp only [Fin.val_last] at hle
        omega⟩
    letI := Classical.decPred (fun p : KuhnSimplex (N + 1) M × Fin (N + 2) => kuhnIsBdry p)
    letI := Classical.decPred
      (fun s : KuhnSimplex N M => IsPanchromatic (fun m => c' (kuhnVert s.1 s.2 m)))
    ((kuhnAllDoors c).filter kuhnIsBdry).card =
      ((Finset.univ : Finset (KuhnSimplex N M)).filter
        (fun s => IsPanchromatic (fun m => c' (kuhnVert s.1 s.2 m)))).card := by
  classical
  intro snocU c'
  let snocA : (Fin N → Fin M) → (Fin (N + 1) → Fin M) :=
    fun a₀ => Fin.snoc (α := fun _ => Fin M) a₀ ⟨M - 1, by omega⟩
  let liftBdry : KuhnSimplex N M → KuhnSimplex (N + 1) M × Fin (N + 2) :=
    fun s => ((snocA s.1, snocPerm s.2), ⟨0, Nat.succ_pos (N + 1)⟩)
  symm
  refine Finset.card_bij (fun s _ => liftBdry s) ?_ ?_ ?_
  · intro ⟨a₀, π₀⟩ hs
    have hpan0 : IsPanchromatic (fun m => c' (kuhnVert a₀ π₀ m)) :=
      (Finset.mem_filter.mp hs).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro col
      obtain ⟨m, hm⟩ := hpan0 col
      refine ⟨m.succ, by intro h; exact Nat.succ_ne_zero _ (congrArg Fin.val h), ?_⟩
      change c (kuhnVert (snocA a₀) (snocPerm π₀) m.succ) = col.castSucc
      rw [kuhnVert_snoc hM a₀ π₀ m]
      apply Fin.ext
      simpa [c', snocU] using congrArg Fin.val hm
    · refine ⟨rfl, snocPerm_zero π₀, ?_⟩
      change (snocA a₀ (Fin.last N)).val + 1 = M
      simp only [snocA, Fin.snoc_last]; omega
  · intro ⟨a₁, π₁⟩ _ ⟨a₂, π₂⟩ _ heq
    have ha : snocA a₁ = snocA a₂ := congrArg (fun p => p.1.1) heq
    have hπ : snocPerm π₁ = snocPerm π₂ := congrArg (fun p => p.1.2) heq
    refine Prod.ext ?_ ?_
    · funext i
      simpa [snocA] using congrFun ha i.castSucc
    · ext r
      have h1 := congrArg (fun g : Equiv.Perm (Fin (N + 1)) => g r.succ) hπ
      have hne : r.succ.val ≠ 0 := Nat.succ_ne_zero _
      have h2 : (π₁ r).castSucc = (π₂ r).castSucc := by
        simpa [snocPerm, hne] using h1
      exact congrArg Fin.val (Fin.castSucc_injective N h2)
  · rintro ⟨⟨a, π⟩, k⟩ hb
    have hball : ((a, π), k) ∈ kuhnAllDoors c := (Finset.mem_filter.mp hb).1
    have hisb : kuhnIsBdry ((a, π), k) := (Finset.mem_filter.mp hb).2
    have hdoor : IsDoor (fun m => c (kuhnVert a π m)) k := (Finset.mem_filter.mp hball).2
    let a₀ : Fin N → Fin M := fun i => a i.castSucc
    have hπ0_eq : π ⟨0, Nat.succ_pos N⟩ = Fin.last N := hisb.2.1
    let π₀ : Equiv.Perm (Fin N) :=
      { toFun := fun r => ⟨(π r.succ).val, by
          have hlt := (π r.succ).isLt
          have hne : π r.succ ≠ Fin.last N := by
            rw [← hπ0_eq]
            exact fun h => Nat.succ_ne_zero _ (congrArg Fin.val (π.injective h))
          have : (π r.succ).val ≠ N := fun h => hne (Fin.ext h)
          omega⟩
        invFun := fun i => ⟨(π.symm i.castSucc).val - 1, by
          have hlt := (π.symm i.castSucc).isLt
          have hne : π.symm i.castSucc ≠ ⟨0, Nat.succ_pos N⟩ := by
            intro h
            have h1 : i.castSucc = Fin.last N := by
              calc i.castSucc = π (π.symm i.castSucc) := (π.apply_symm_apply _).symm
                _ = π ⟨0, Nat.succ_pos N⟩ := congrArg π h
                _ = Fin.last N := hπ0_eq
            exact Fin.castSucc_ne_last i h1
          have : (π.symm i.castSucc).val ≠ 0 := fun h => hne (Fin.ext h)
          omega⟩
        left_inv := fun r => by
          apply Fin.ext
          have hcs : (⟨(π r.succ).val, by
              have hlt := (π r.succ).isLt
              have hne : π r.succ ≠ Fin.last N := by
                rw [← hπ0_eq]
                exact fun h => Nat.succ_ne_zero _ (congrArg Fin.val (π.injective h))
              have : (π r.succ).val ≠ N := fun h => hne (Fin.ext h)
              omega⟩ : Fin N).castSucc = π r.succ := Fin.ext rfl
          change (π.symm _).val - 1 = r.val
          rw [hcs, Equiv.symm_apply_apply]
          simp
        right_inv := fun i => by
          apply Fin.ext
          have hpos : 0 < (π.symm i.castSucc).val := by
            by_contra h0'
            have h0eq : π.symm i.castSucc = ⟨0, Nat.succ_pos N⟩ :=
              Fin.ext (Nat.eq_zero_of_not_pos h0')
            have h1 : i.castSucc = Fin.last N := by
              calc i.castSucc = π (π.symm i.castSucc) := (π.apply_symm_apply _).symm
                _ = π ⟨0, Nat.succ_pos N⟩ := congrArg π h0eq
                _ = Fin.last N := hπ0_eq
            exact Fin.castSucc_ne_last i h1
          have hsucc : (⟨(π.symm i.castSucc).val - 1, by
              have := (π.symm i.castSucc).isLt; omega⟩ : Fin N).succ = π.symm i.castSucc :=
            Fin.ext (by simp; omega)
          change (π _).val = i.val
          rw [hsucc, Equiv.apply_symm_apply]
          rfl }
    have ha_eq : snocA a₀ = a := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · apply Fin.ext
        simp only [snocA, Fin.snoc_last]
        have hM1 : (a (Fin.last N)).val + 1 = M := hisb.2.2
        omega
      · intro r; simp [snocA, a₀]
    have hπ_eq : snocPerm π₀ = π := by
      ext r
      by_cases hr0 : r.val = 0
      · have hr : r = ⟨0, Nat.succ_pos N⟩ := Fin.ext hr0
        rw [hr, hπ0_eq, snocPerm_zero]
      · have hsucc : (⟨r.val - 1, by have := r.isLt; omega⟩ : Fin N).succ = r :=
          Fin.ext (by simp; omega)
        change (if h : r.val = 0 then Fin.last N else (π₀ ⟨r.val - 1, by omega⟩).castSucc).val = (π r).val
        rw [dif_neg hr0]
        change (π (⟨r.val - 1, _⟩ : Fin N).succ).val = (π r).val
        rw [hsucc]
    refine ⟨(a₀, π₀), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro col
      obtain ⟨m, hmne, hmeq⟩ := hdoor col
      have hmpos : 0 < m.val := by
        have : m.val ≠ 0 := fun h => hmne (Fin.ext (h.trans hisb.1.symm))
        omega
      let m' : Fin (N + 1) := ⟨m.val - 1, by have := m.isLt; omega⟩
      have hm_eq : m'.succ = m := Fin.ext (by simp [m']; omega)
      refine ⟨m', ?_⟩
      have hsn := kuhnVert_snoc hM a₀ π₀ m'
      change kuhnVert (snocA a₀) (snocPerm π₀) m'.succ = snocU (kuhnVert a₀ π₀ m') at hsn
      rw [ha_eq, hπ_eq, hm_eq] at hsn
      apply Fin.ext
      have hval : (c (kuhnVert a π m)).val = col.val := by
        simpa using congrArg Fin.val hmeq
      rw [hsn] at hval
      exact hval
    · exact Prod.ext (Prod.ext ha_eq hπ_eq) (Fin.ext hisb.1.symm)

/-- Kuhn's cubical Sperner lemma: the number of panchromatic Kuhn simplices is odd. -/
theorem kuhn_sperner :
    ∀ (N M : ℕ), 0 < M →
    ∀ (c : (Fin N → Fin (M + 1)) → Fin (N + 1)),
      (∀ v (i : Fin N), (v i).val = 0 → c v ≠ i.castSucc) →
      (∀ v (i : Fin N), (v i).val = M → (c v).val ≤ i.val) →
      letI := Classical.decPred (fun s : KuhnSimplex N M => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))
      Odd ((Finset.univ : Finset (KuhnSimplex N M)).filter
        (fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))).card
  | 0, M, _, c, _, _ => by
      classical
      have hcard : ((Finset.univ : Finset (KuhnSimplex 0 M)).filter
          (fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))).card = 1 := by
        have huniv : (Finset.univ : Finset (KuhnSimplex 0 M)).filter
            (fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k))) = Finset.univ := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          intro j
          refine ⟨⟨0, Nat.zero_lt_one⟩, Fin.ext ?_⟩
          have h1 := (c (kuhnVert s.1 s.2 ⟨0, Nat.zero_lt_one⟩)).isLt
          have h2 := j.isLt
          omega
        rw [huniv, Finset.card_univ]
        simp [KuhnSimplex]
      rw [hcard]; exact ⟨0, rfl⟩
  | N + 1, M, hM, c, h0, hM_col => by
      classical
      have hmod1 := kuhn_allDoors_mod_two c
      have hpart : (kuhnAllDoors c).card =
          ((kuhnAllDoors c).filter kuhnIsBdry).card +
          ((kuhnAllDoors c).filter (fun p => ¬ kuhnIsBdry p)).card := by
        have hunion := Finset.filter_union_filter_not_eq kuhnIsBdry (kuhnAllDoors c)
        have hdisj := Finset.disjoint_filter_filter_not (kuhnAllDoors c) (kuhnAllDoors c) kuhnIsBdry
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hint_even : Even ((kuhnAllDoors c).filter (fun p => ¬ kuhnIsBdry p)).card := by
        convert kuhn_intDoors_even c h0 hM_col
      let snocU : (Fin N → Fin (M + 1)) → (Fin (N + 1) → Fin (M + 1)) :=
        fun u => Fin.snoc (α := fun _ => Fin (M + 1)) u (Fin.last M)
      let c' : (Fin N → Fin (M + 1)) → Fin (N + 1) := fun u =>
        ⟨(c (snocU u)).val, by
          have hv : (snocU u (Fin.last N)).val = M := by
            simp only [snocU, Fin.snoc_last, Fin.val_last]
          have hle := hM_col (snocU u) (Fin.last N) hv
          simp only [Fin.val_last] at hle
          omega⟩
      have hcard_bdry : ((kuhnAllDoors c).filter kuhnIsBdry).card =
          ((Finset.univ : Finset (KuhnSimplex N M)).filter
            (fun s => IsPanchromatic (fun m => c' (kuhnVert s.1 s.2 m)))).card := by
        convert kuhn_bdryDoors_card hM c hM_col
      have hc'0 : ∀ u (i : Fin N), (u i).val = 0 → c' u ≠ i.castSucc := by
        intro u i hui heq
        have hv : (snocU u i.castSucc).val = 0 := by
          simp only [snocU, Fin.snoc_castSucc]; exact hui
        apply h0 (snocU u) i.castSucc hv
        apply Fin.ext
        simpa [c'] using congrArg Fin.val heq
      have hc'M : ∀ u (i : Fin N), (u i).val = M → (c' u).val ≤ i.val := by
        intro u i hui
        have hv : (snocU u i.castSucc).val = M := by
          simp only [snocU, Fin.snoc_castSucc]; exact hui
        simpa [c'] using hM_col (snocU u) i.castSucc hv
      have hIH : Odd ((Finset.univ : Finset (KuhnSimplex N M)).filter
          (fun s => IsPanchromatic (fun m => c' (kuhnVert s.1 s.2 m)))).card := by
        convert kuhn_sperner N M hM c' hc'0 hc'M
      obtain ⟨r, hr⟩ := hint_even
      obtain ⟨q, hq⟩ := hIH
      have hall_odd : (kuhnAllDoors c).card % 2 = 1 := by
        rw [hpart, hcard_bdry, hr, hq]; omega
      rw [hall_odd] at hmod1
      have hodd' : Odd ((Finset.univ : Finset (KuhnSimplex (N + 1) M)).filter
          (fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))).card :=
        Nat.odd_iff.mpr hmod1.symm
      convert hodd'

/-! ### 3. Finite- and infinite-dimensional Poincaré–Miranda theorems -/

abbrev HilbertCube := ℕ → Set.Icc (0 : ℝ) 1

private def gridPt (N M : ℕ) (hM : 0 < M) (v : Fin N → Fin (M + 1)) :
    Fin N → Set.Icc (0 : ℝ) 1 :=
  fun i => ⟨((v i).val : ℝ) / (M : ℝ), by
    constructor
    · positivity
    · rw [div_le_one (by exact_mod_cast hM)]
      exact_mod_cast Nat.le_of_lt_succ (v i).isLt⟩

theorem poincare_miranda_fin (N : ℕ)
    (f : Fin N → (Fin N → Set.Icc (0 : ℝ) 1) → ℝ)
    (hf_cont : ∀ i, Continuous (f i))
    (hf_zero : ∀ i x, (x i : ℝ) = 0 → f i x ≤ 0)
    (hf_one : ∀ i x, (x i : ℝ) = 1 → 0 ≤ f i x) :
    ∃ x : Fin N → Set.Icc (0 : ℝ) 1, ∀ i, f i x = 0 := by
  classical
  have hstep : ∀ m : ℕ,
      ∃ (x : Fin N → Set.Icc (0 : ℝ) 1)
        (uPos : Fin N → (Fin N → Set.Icc (0 : ℝ) 1))
        (uNeg : Fin N → Set.Icc (0 : ℝ) 1),
      (∀ i, dist (uPos i) x ≤ 1 / ((m : ℝ) + 1)) ∧
      dist uNeg x ≤ 1 / ((m : ℝ) + 1) ∧
      (∀ i, 0 < f i (uPos i) + (1 / ((m : ℝ) + 1)) * (2 * (uPos i i : ℝ) - 1)) ∧
      (∀ i, f i uNeg + (1 / ((m : ℝ) + 1)) * (2 * (uNeg i : ℝ) - 1) ≤ 0) := by
    intro m
    let M : ℕ := m + 1
    have hM : 0 < M := Nat.succ_pos m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let fε : Fin N → (Fin N → Set.Icc (0 : ℝ) 1) → ℝ :=
      fun i y => f i y + ε * (2 * (y i : ℝ) - 1)
    let hasPos (v : Fin N → Fin (M + 1)) : Prop :=
      ∃ i : ℕ, ∃ hi : i < N, 0 < fε ⟨i, hi⟩ (gridPt N M hM v)
    let c : (Fin N → Fin (M + 1)) → Fin (N + 1) := fun v =>
      if h : hasPos v then
        ⟨Nat.find h, by have := (Nat.find_spec h).1; omega⟩
      else Fin.last N
    have hc_zero : ∀ v (i : Fin N), (v i).val = 0 → c v ≠ i.castSucc := by
      intro v i hvi heq
      have hgv : (gridPt N M hM v i : ℝ) = 0 := by simp [gridPt, hvi]
      have hneg : fε i (gridPt N M hM v) < 0 := by
        have h1 := hf_zero i (gridPt N M hM v) hgv
        simp only [fε, hgv]
        linarith
      by_cases h : hasPos v
      · simp only [c, dif_pos h] at heq
        have hval : Nat.find h = i.val := congrArg Fin.val heq
        obtain ⟨hi, hpos⟩ := Nat.find_spec h
        have hfin : (⟨Nat.find h, hi⟩ : Fin N) = i := Fin.ext hval
        rw [hfin] at hpos
        linarith
      · simp only [c, dif_neg h] at heq
        exact Fin.castSucc_ne_last i heq.symm
    have hc_M : ∀ v (i : Fin N), (v i).val = M → (c v).val ≤ i.val := by
      intro v i hvi
      have hgv : (gridPt N M hM v i : ℝ) = 1 := by
        simp only [gridPt, hvi]
        exact div_self (by positivity)
      have hpos : 0 < fε i (gridPt N M hM v) := by
        have h1 := hf_one i (gridPt N M hM v) hgv
        simp only [fε, hgv]
        linarith
      have hex : hasPos v := ⟨i.val, i.isLt, hpos⟩
      simp only [c, dif_pos hex]
      exact Nat.find_min' hex ⟨i.isLt, hpos⟩
    have hodd := kuhn_sperner N M hM c hc_zero hc_M
    have hpos_card : 0 < ((Finset.univ : Finset (KuhnSimplex N M)).filter
        (fun s => IsPanchromatic (fun k => c (kuhnVert s.1 s.2 k)))).card := by
      obtain ⟨q, hq⟩ := hodd; omega
    obtain ⟨⟨a, π⟩, hs⟩ := Finset.card_pos.mp hpos_card
    have hpan : IsPanchromatic (fun k => c (kuhnVert a π k)) := (Finset.mem_filter.mp hs).2
    let x := gridPt N M hM (kuhnVert a π ⟨0, Nat.succ_pos N⟩)
    have hdist_vert : ∀ k : Fin (N + 1),
        dist (gridPt N M hM (kuhnVert a π k)) x ≤ ε := by
      intro k
      rw [dist_pi_le_iff hε.le]
      intro j
      change |(((kuhnVert a π k j).val : ℝ) / (M : ℝ)) -
        (((kuhnVert a π ⟨0, Nat.succ_pos N⟩ j).val : ℝ) / (M : ℝ))| ≤ ε
      simp only [kuhnVert, Nat.not_lt_zero, ↓reduceIte, add_zero]
      have hM_cast : (M : ℝ) = (m : ℝ) + 1 := by simp [M]
      rw [hM_cast]
      by_cases hlt : (π.symm j).val < k.val
      · simp only [hlt, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
        rw [abs_of_nonneg (by positivity)]
      · simp only [hlt, ↓reduceIte, add_zero, sub_self, abs_zero]
        exact hε.le
    have hchoosePos : ∀ i : Fin N, ∃ k : Fin (N + 1), c (kuhnVert a π k) = i.castSucc :=
      fun i => hpan i.castSucc
    choose kPos hkPos using hchoosePos
    obtain ⟨kNeg, hkNeg⟩ := hpan (Fin.last N)
    refine ⟨x, fun i => gridPt N M hM (kuhnVert a π (kPos i)),
      gridPt N M hM (kuhnVert a π kNeg),
      fun i => hdist_vert (kPos i), hdist_vert kNeg, ?_, ?_⟩
    · intro i
      have hci := hkPos i
      by_cases hex : hasPos (kuhnVert a π (kPos i))
      · simp only [c, dif_pos hex] at hci
        have hval : Nat.find hex = i.val := congrArg Fin.val hci
        obtain ⟨hi, hpos⟩ := Nat.find_spec hex
        have hfin : (⟨Nat.find hex, hi⟩ : Fin N) = i := Fin.ext hval
        rw [hfin] at hpos
        exact hpos
      · simp only [c, dif_neg hex] at hci
        exact (Fin.castSucc_ne_last i hci.symm).elim
    · intro i
      have hcN := hkNeg
      by_cases hex : hasPos (kuhnVert a π kNeg)
      · simp only [c, dif_pos hex] at hcN
        have hval := congrArg Fin.val hcN
        have hlt := (Nat.find_spec hex).1
        simp only [Fin.val_last] at hval
        omega
      · by_contra hgt
        push Not at hgt
        exact hex ⟨i.val, i.isLt, hgt⟩
  choose xSeq uPosSeq uNegSeq hdPos hdNeg hfPos hfNeg using hstep
  obtain ⟨x, _, φ, hφ_mono, hx_lim⟩ := isCompact_univ.tendsto_subseq (fun m => Set.mem_univ (xSeq m))
  have hε_lim : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp hφ_mono.tendsto_atTop
  refine ⟨x, fun i => ?_⟩
  have huPos_lim : Tendsto (fun k => uPosSeq (φ k) i) atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds] at hx_lim ⊢
    intro δ hδ
    have h1 := hx_lim (δ / 2) (half_pos hδ)
    have h2 := (Metric.tendsto_nhds.mp hε_lim) (δ / 2) (half_pos hδ)
    filter_upwards [h1, h2] with k hk1 hk2
    have hle : dist (uPosSeq (φ k) i) (xSeq (φ k)) ≤ 1 / ((φ k : ℝ) + 1) := hdPos (φ k) i
    have hlt2 : 1 / ((φ k : ℝ) + 1) < δ / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk2
      exact hk2
    calc dist (uPosSeq (φ k) i) x
        ≤ dist (uPosSeq (φ k) i) (xSeq (φ k)) + dist (xSeq (φ k)) x := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (lt_of_le_of_lt hle hlt2) hk1
      _ = δ := add_halves δ
  have huNeg_lim : Tendsto (fun k => uNegSeq (φ k)) atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds] at hx_lim ⊢
    intro δ hδ
    have h1 := hx_lim (δ / 2) (half_pos hδ)
    have h2 := (Metric.tendsto_nhds.mp hε_lim) (δ / 2) (half_pos hδ)
    filter_upwards [h1, h2] with k hk1 hk2
    have hle : dist (uNegSeq (φ k)) (xSeq (φ k)) ≤ 1 / ((φ k : ℝ) + 1) := hdNeg (φ k)
    have hlt2 : 1 / ((φ k : ℝ) + 1) < δ / 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk2
      exact hk2
    calc dist (uNegSeq (φ k)) x
        ≤ dist (uNegSeq (φ k)) (xSeq (φ k)) + dist (xSeq (φ k)) x := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (lt_of_le_of_lt hle hlt2) hk1
      _ = δ := add_halves δ
  have hge0 : 0 ≤ f i x := by
    have hlim : Tendsto (fun k => f i (uPosSeq (φ k) i) +
        (1 / ((φ k : ℝ) + 1)) * (2 * (uPosSeq (φ k) i i : ℝ) - 1)) atTop
        (𝓝 (f i x + 0 * (2 * (x i : ℝ) - 1))) := by
      refine ((hf_cont i).tendsto x |>.comp huPos_lim).add ?_
      refine hε_lim.mul ?_
      have hcoord : Continuous (fun y : Fin N → Set.Icc (0 : ℝ) 1 => (y i : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply i)
      exact (tendsto_const_nhds.mul ((hcoord.tendsto x).comp huPos_lim)).sub tendsto_const_nhds
    simp only [zero_mul, add_zero] at hlim
    exact ge_of_tendsto' hlim (fun k => (hfPos (φ k) i).le)
  have hle0 : f i x ≤ 0 := by
    have hlim : Tendsto (fun k => f i (uNegSeq (φ k)) +
        (1 / ((φ k : ℝ) + 1)) * (2 * (uNegSeq (φ k) i : ℝ) - 1)) atTop
        (𝓝 (f i x + 0 * (2 * (x i : ℝ) - 1))) := by
      refine ((hf_cont i).tendsto x |>.comp huNeg_lim).add ?_
      refine hε_lim.mul ?_
      have hcoord : Continuous (fun y : Fin N → Set.Icc (0 : ℝ) 1 => (y i : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply i)
      exact (tendsto_const_nhds.mul ((hcoord.tendsto x).comp huNeg_lim)).sub tendsto_const_nhds
    simp only [zero_mul, add_zero] at hlim
    exact le_of_tendsto' hlim (fun k => hfNeg (φ k) i)
  linarith

/-- Infinite-dimensional Poincaré–Miranda theorem on the Hilbert cube `[0, 1]^ℕ`. -/
theorem poincare_miranda_hilbert
    (g : ℕ → HilbertCube → ℝ)
    (hg_cont : ∀ n, Continuous (g n))
    (hg_zero : ∀ n x, (x n : ℝ) = 0 → g n x ≤ 0)
    (hg_one : ∀ n x, (x n : ℝ) = 1 → 0 ≤ g n x) :
    ∃ x : HilbertCube, ∀ n, g n x = 0 := by
  let Z : ℕ → Set HilbertCube := fun N => {x | ∀ n < N, g n x = 0}
  have hZ_closed : ∀ N, IsClosed (Z N) := by
    intro N
    have : Z N = ⋂ n : Fin N, (g n.val) ⁻¹' {0} := by
      ext x; simp [Z, Fin.forall_iff]
    rw [this]
    exact isClosed_iInter fun n => isClosed_singleton.preimage (hg_cont n.val)
  have hZ_compact : ∀ N, IsCompact (Z N) := fun N => (hZ_closed N).isCompact
  have hZ_nonempty : ∀ N, (Z N).Nonempty := by
    intro N
    let emb : (Fin N → Set.Icc (0 : ℝ) 1) → HilbertCube :=
      fun y n => if h : n < N then y ⟨n, h⟩ else ⟨0, by norm_num⟩
    have hemb_cont : Continuous emb := by
      refine continuous_pi fun n => ?_
      by_cases h : n < N
      · simpa [emb, h] using continuous_apply (⟨n, h⟩ : Fin N)
      · simpa [emb, h] using continuous_const
    obtain ⟨y, hy⟩ := poincare_miranda_fin N (fun i y => g i.val (emb y))
      (fun i => (hg_cont i.val).comp hemb_cont)
      (fun i y hy0 => hg_zero i.val (emb y) (by simpa [emb, i.isLt] using hy0))
      (fun i y hy1 => hg_one i.val (emb y) (by simpa [emb, i.isLt] using hy1))
    refine ⟨emb y, fun n hn => ?_⟩
    exact hy ⟨n, hn⟩
  have hZ_dir : Directed (· ⊇ ·) Z := by
    intro N₁ N₂
    refine ⟨max N₁ N₂, ?_, ?_⟩
    · intro x hx n hn; exact hx n (lt_of_lt_of_le hn (le_max_left _ _))
    · intro x hx n hn; exact hx n (lt_of_lt_of_le hn (le_max_right _ _))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    Z hZ_dir hZ_nonempty hZ_compact hZ_closed
  exact ⟨x, fun n => Set.mem_iInter.mp hx (n + 1) n (Nat.lt_succ_self n)⟩

end

end MO336034.PoincareMiranda

open OMA.S_arxiv_2403_14378 Set Topology

namespace SH

abbrev Q := ℕ → unitInterval
abbrev C := ℕ → Bool
abbrev P := C × Q

instance : PolishSpace Bool := inferInstance

/-- `U k`, `V k` separate the faces `x k = 0`, `x k = 1` for `k ∈ D`. -/
def SepOK (U V : ℕ → Set Q) (D : Set ℕ) : Prop := ∀ k ∈ D, IsOpen (U k) ∧ IsOpen (V k) ∧
  Disjoint (U k) (V k) ∧ {x : Q | x k = 0} ⊆ U k ∧ {x : Q | x k = 1} ⊆ V k

def Ess (F : Set Q) (D : Set ℕ) : Prop := ∀ U V : ℕ → Set Q, SepOK U V D →
  ∃ x ∈ F, ∀ k ∈ D, x ∉ U k ∧ x ∉ V k

/-- `y` is the only partner of `x` and `x` is the only partner of `y`. -/
def BiUniq (R : Set (P × P)) (x y : P) : Prop :=
  (x, y) ∈ R ∧ (∀ y', (x, y') ∈ R → y' = y) ∧ (∀ x', (x', y) ∈ R → x' = x)

/-- closed-valued Borel family of closed subsets of `Q` -/
def MS (F : C → Set Q) : Prop :=
  (∀ r, IsClosed (F r)) ∧ ∀ O : Set Q, IsOpen O → MeasurableSet {r | F r ⊆ O}

/-! ### T1 pointwise topology -/

theorem Ess.mono_set {F G : Set Q} {D : Set ℕ} (h : Ess F D) (hFG : F ⊆ G) : Ess G D := by
  intro U V hUV
  obtain ⟨x, hx, h'⟩ := h U V hUV
  exact ⟨x, hFG hx, h'⟩

def dU (k : ℕ) : Set Q := {x | (x k : ℝ) < 1/2}
def dV (k : ℕ) : Set Q := {x | (1/2 : ℝ) < x k}

theorem cont_coord (k : ℕ) : Continuous (fun x : Q => (x k : ℝ)) :=
  continuous_subtype_val.comp (continuous_apply k)

theorem sep_default (D : Set ℕ) : SepOK dU dV D := by
  intro k _
  refine ⟨isOpen_lt (cont_coord k) continuous_const, isOpen_lt continuous_const (cont_coord k),
    ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hx'
    simp only [dU, dV, Set.mem_ofPred_eq] at hx hx'
    linarith
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [dU, Set.mem_ofPred_eq, hx]
    norm_num
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [dV, Set.mem_ofPred_eq, hx]
    norm_num

theorem Ess.nonempty {F : Set Q} {D : Set ℕ} (h : Ess F D) : F.Nonempty := by
  obtain ⟨x, hx, _⟩ := h dU dV (sep_default D)
  exact ⟨x, hx⟩

theorem Ess.mono_dir {F : Set Q} {D D' : Set ℕ} (h : Ess F D) (hD : D' ⊆ D) : Ess F D' := by
  classical
  intro U V hUV
  obtain ⟨x, hx, h'⟩ := h (fun k => if k ∈ D' then U k else dU k)
    (fun k => if k ∈ D' then V k else dV k) (by
      intro k hk
      by_cases hk' : k ∈ D'
      · simpa only [if_pos hk'] using hUV k hk'
      · simpa only [if_neg hk'] using sep_default D k hk)
  refine ⟨x, hx, fun k hk => ?_⟩
  simpa only [if_pos hk] using h' k (hD hk)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/mo-336034.lean#L1056-L1092 (via LTS Wiki)
theorem ess_univ : Ess univ univ := by
  intro U V hUV
  letI : MetricSpace Q := TopologicalSpace.metrizableSpaceMetric Q
  have hU : ∀ k, IsClosed (U k)ᶜ := fun k => (hUV k trivial).1.isClosed_compl
  have hV : ∀ k, IsClosed (V k)ᶜ := fun k => (hUV k trivial).2.1.isClosed_compl
  have hd : ∀ k x, x ∈ U k → x ∉ V k := fun k x h1 h2 =>
    Set.disjoint_left.1 (hUV k trivial).2.2.1 h1 h2
  have hUn : ∀ k, ((U k)ᶜ).Nonempty := fun k =>
    ⟨fun _ => 1, fun h => hd k _ h ((hUV k trivial).2.2.2.2 rfl)⟩
  have hVn : ∀ k, ((V k)ᶜ).Nonempty := fun k =>
    ⟨fun _ => 0, hd k _ ((hUV k trivial).2.2.2.1 rfl)⟩
  obtain ⟨x, hx⟩ := MO336034.PoincareMiranda.poincare_miranda_hilbert
    (fun k x => Metric.infDist (α := Q) x (V k)ᶜ - Metric.infDist (α := Q) x (U k)ᶜ)
    (fun k => (Metric.continuous_infDist_pt _).sub (Metric.continuous_infDist_pt _))
    (by
      intro k x hx
      have h1 : x ∈ U k := (hUV k trivial).2.2.2.1 (Subtype.ext hx)
      have h2 : Metric.infDist (α := Q) x (V k)ᶜ = 0 := Metric.infDist_zero_of_mem (hd k x h1)
      have h3 : 0 ≤ Metric.infDist (α := Q) x (U k)ᶜ := Metric.infDist_nonneg
      simp only [h2]; linarith)
    (by
      intro k x hx
      have h1 : x ∈ V k := (hUV k trivial).2.2.2.2 (Subtype.ext hx)
      have h2 : Metric.infDist (α := Q) x (U k)ᶜ = 0 :=
        Metric.infDist_zero_of_mem (fun h => hd k x h h1)
      have h3 : 0 ≤ Metric.infDist (α := Q) x (V k)ᶜ := Metric.infDist_nonneg
      simp only [h2]; linarith)
  refine ⟨x, trivial, fun k _ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h2 : Metric.infDist (α := Q) x (V k)ᶜ = 0 := Metric.infDist_zero_of_mem (hd k x h)
    have h3 := hx k
    have h4 : x ∈ (U k)ᶜ := ((hU k).mem_iff_infDist_zero (hUn k)).2 (by linarith)
    exact h4 h
  · have h2 : Metric.infDist (α := Q) x (U k)ᶜ = 0 :=
      Metric.infDist_zero_of_mem (fun h' => hd k x h' h)
    have h3 := hx k
    have h4 : x ∈ (V k)ᶜ := ((hV k).mem_iff_infDist_zero (hVn k)).2 (by linarith)
    exact h4 h

theorem ess_split {F F1 F2 : Set Q} {D : Set ℕ} (h : Ess F D) (h1 : IsClosed F1) (h2 : IsClosed F2)
    (hd : Disjoint F1 F2) (hF : F ⊆ F1 ∪ F2) : Ess (F ∩ F1) D ∨ Ess (F ∩ F2) D := by
  classical
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  unfold Ess at hc1 hc2
  push Not at hc1 hc2
  obtain ⟨U1, V1, hs1, hm1⟩ := hc1
  obtain ⟨U2, V2, hs2, hm2⟩ := hc2
  have key : ∀ A B A' B' E E' : Set Q, IsClosed E → IsClosed F1 → IsClosed F2 → IsOpen B →
      IsOpen B' → Disjoint A B → Disjoint A' B' → E ⊆ A → E ⊆ A' → E' ⊆ B → E' ⊆ B' →
      Disjoint (closure (E ∪ (F1 ∩ A) ∪ (F2 ∩ A'))) (E' ∪ (F1 ∩ B) ∪ (F2 ∩ B')) := by
    intro A B A' B' E E' hE hF1 hF2 hB hB' hAB hAB' hEA hEA' hEB hEB'
    have c1 : closure (F1 ∩ A) ⊆ F1 ∩ Bᶜ :=
      closure_minimal (fun x hx => ⟨hx.1, Set.disjoint_left.1 hAB hx.2⟩)
        (hF1.inter hB.isClosed_compl)
    have c2 : closure (F2 ∩ A') ⊆ F2 ∩ B'ᶜ :=
      closure_minimal (fun x hx => ⟨hx.1, Set.disjoint_left.1 hAB' hx.2⟩)
        (hF2.inter hB'.isClosed_compl)
    rw [closure_union, closure_union, hE.closure_eq, Set.disjoint_left]
    rintro x ((hx | hx) | hx) hy
    · have a1 := Set.disjoint_left.1 hAB (hEA hx)
      have a2 := Set.disjoint_left.1 hAB' (hEA' hx)
      rcases hy with (hy | hy) | hy
      · exact a1 (hEB hy)
      · exact a1 hy.2
      · exact a2 hy.2
    · have hx := c1 hx
      rcases hy with (hy | hy) | hy
      · exact hx.2 (hEB hy)
      · exact hx.2 hy.2
      · exact Set.disjoint_left.1 hd hx.1 hy.1
    · have hx := c2 hx
      rcases hy with (hy | hy) | hy
      · exact hx.2 (hEB' hy)
      · exact Set.disjoint_left.1 hd hy.1 hx.1
      · exact hx.2 hy.2
  have hf0 : ∀ k, IsClosed {x : Q | x k = 0} := fun k =>
    isClosed_eq (continuous_apply k) continuous_const
  have hf1 : ∀ k, IsClosed {x : Q | x k = 1} := fun k =>
    isClosed_eq (continuous_apply k) continuous_const
  have hsep : ∀ k, ∃ U V : Set Q, k ∈ D → IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      ({x : Q | x k = 0} ∪ (F1 ∩ U1 k) ∪ (F2 ∩ U2 k)) ⊆ U ∧
      ({x : Q | x k = 1} ∪ (F1 ∩ V1 k) ∪ (F2 ∩ V2 k)) ⊆ V := by
    intro k
    by_cases hk : k ∈ D
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hs1 k hk
      obtain ⟨b1, b2, b3, b4, b5⟩ := hs2 k hk
      have d1 := key (U1 k) (V1 k) (U2 k) (V2 k) _ _ (hf0 k) h1 h2 a2 b2 a3 b3 a4 b4 a5 b5
      have d2 := key (V1 k) (U1 k) (V2 k) (U2 k) _ _ (hf1 k) h1 h2 a1 b1 a3.symm b3.symm a5 b5 a4 b4
      obtain ⟨U, V, hU, hV, hUs, hVs, hUV⟩ :=
        separatedNhds_iff_disjoint.2 (CompletelyNormalSpace.completely_normal d1 d2.symm)
      exact ⟨U, V, fun _ => ⟨hU, hV, hUV, hUs, hVs⟩⟩
    · exact ⟨∅, ∅, fun h => absurd h hk⟩
  choose U V hUV using hsep
  obtain ⟨x, hx, hx'⟩ := h U V (fun k hk => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := hUV k hk
    exact ⟨a1, a2, a3, fun y hy => a4 (Or.inl (Or.inl hy)), fun y hy => a5 (Or.inl (Or.inl hy))⟩)
  rcases hF hx with hx1 | hx2
  · obtain ⟨k, hk, hk'⟩ := hm1 x ⟨hx, hx1⟩
    obtain ⟨-, -, -, a4, a5⟩ := hUV k hk
    by_cases hxu : x ∈ U1 k
    · exact (hx' k hk).1 (a4 (Or.inl (Or.inr ⟨hx1, hxu⟩)))
    · exact (hx' k hk).2 (a5 (Or.inl (Or.inr ⟨hx1, hk' hxu⟩)))
  · obtain ⟨k, hk, hk'⟩ := hm2 x ⟨hx, hx2⟩
    obtain ⟨-, -, -, a4, a5⟩ := hUV k hk
    by_cases hxu : x ∈ U2 k
    · exact (hx' k hk).1 (a4 (Or.inr ⟨hx2, hxu⟩))
    · exact (hx' k hk).2 (a5 (Or.inr ⟨hx2, hk' hxu⟩))

theorem exists_beta : ∃ β : ℕ → Set Q, (∀ i, IsOpen (β i)) ∧
    ∀ K O : Set Q, IsClosed K → IsOpen O → K ⊆ O → ∃ i, K ⊆ β i ∧ β i ⊆ O := by
  classical
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis Q
  have : Countable b := hbc.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset b)
  refine ⟨fun i => ⋃ n ∈ e i, (n : Set Q),
    fun i => isOpen_biUnion fun n _ => hb.isOpen n.2, fun K O hK hO hKO => ?_⟩
  obtain ⟨t, ht⟩ := hK.isCompact.elim_finite_subcover
    (fun n : {n : b // (n : Set Q) ⊆ O} => (n.1 : Set Q)) (fun n => hb.isOpen n.1.2) (by
      intro x hx
      obtain ⟨v, hv, hxv, hvO⟩ := hb.exists_subset_of_mem_open (hKO hx) hO
      exact mem_iUnion.2 ⟨⟨⟨v, hv⟩, hvO⟩, hxv⟩)
  obtain ⟨i, hi⟩ := he (t.image Subtype.val)
  refine ⟨i, fun x hx => ?_, ?_⟩
  · obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 (ht hx)
    refine mem_iUnion₂.2 ⟨n.1, ?_, hxn⟩
    rw [hi]
    exact Finset.mem_image_of_mem _ hn
  · refine iUnion₂_subset fun n hn => ?_
    rw [hi] at hn
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact m.2

theorem closed_seq_subset_open {F : ℕ → Set Q} (hc : ∀ n, IsClosed (F n)) (ha : Antitone F)
    {O : Set Q} (hO : IsOpen O) (h : (⋂ n, F n) ⊆ O) : ∃ n, F n ⊆ O :=
  exists_subset_nhds_of_compactSpace (directed_of_isDirected_le fun _ _ hij => ha hij) hc
    (fun x hx => hO.mem_nhds (h hx))

/-- countable family of walls: `Wall D L` says the coded wall uses only directions in `D` -/
theorem exists_walls : ∃ (W : ℕ → Set Q) (Wall : Set ℕ → ℕ → Prop), (∀ L, IsClosed (W L)) ∧
    (∀ F D, IsClosed F → ¬ Ess F D → ∃ L, Wall D L ∧ Disjoint F (W L)) ∧
    (∀ F D L, Wall D L → Disjoint F (W L) → ¬ Ess F D) ∧
    (∀ F (D D1 : Set ℕ) (B : ℕ → Set ℕ) (L : ℕ → ℕ), Ess F D → D1 ⊆ D → (∀ m, B m ⊆ D) →
      (∀ m, Disjoint (B m) D1) → (∀ m m', m ≠ m' → Disjoint (B m) (B m')) →
      (∀ m, Wall (B m) (L m)) → Ess (F ∩ ⋂ m, W (L m)) D1) ∧
    (∀ k D, k ∈ D → ∃ L, Wall D L ∧ W L ⊆ {q | (q k : ℝ) < 1/2}) ∧
    (∀ k D, k ∈ D → ∃ L, Wall D L ∧ W L ⊆ {q | (1/2 : ℝ) < q k}) := by
  classical
  obtain ⟨β, hβo, hβ⟩ := exists_beta
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset (ℕ × ℕ × ℕ))
  let W : ℕ → Set Q := fun L => {q | ∀ t ∈ e L, q ∉ β t.2.1 ∧ q ∉ β t.2.2}
  let Wall : Set ℕ → ℕ → Prop := fun D L => ∀ t ∈ e L, t.1 ∈ D ∧ {x : Q | x t.1 = 0} ⊆ β t.2.1 ∧
    {x : Q | x t.1 = 1} ⊆ β t.2.2 ∧ ∀ t' ∈ e L, t'.1 = t.1 → Disjoint (β t.2.1) (β t'.2.2)
  have hf0 : ∀ k, IsClosed {x : Q | x k = 0} := fun k =>
    isClosed_eq (continuous_apply k) continuous_const
  have hf1 : ∀ k, IsClosed {x : Q | x k = 1} := fun k =>
    isClosed_eq (continuous_apply k) continuous_const
  have hsep : ∀ D L, Wall D L → ∃ U V : ℕ → Set Q, SepOK U V univ ∧
      ∀ t ∈ e L, β t.2.1 ⊆ U t.1 ∧ β t.2.2 ⊆ V t.1 := by
    intro D L hL
    have : ∀ k, ∃ U V : Set Q, (IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ {x : Q | x k = 0} ⊆ U ∧
        {x : Q | x k = 1} ⊆ V) ∧ ∀ t ∈ e L, t.1 = k → β t.2.1 ⊆ U ∧ β t.2.2 ⊆ V := by
      intro k
      by_cases hk : ∃ t ∈ e L, t.1 = k
      · obtain ⟨t0, ht0, rfl⟩ := hk
        refine ⟨⋃ t ∈ {t | t ∈ e L ∧ t.1 = t0.1}, β t.2.1,
          ⋃ t ∈ {t | t ∈ e L ∧ t.1 = t0.1}, β t.2.2,
          ⟨isOpen_biUnion fun t _ => hβo _, isOpen_biUnion fun t _ => hβo _, ?_, ?_, ?_⟩, ?_⟩
        · rw [Set.disjoint_left]
          intro x hx hy
          obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
          obtain ⟨t', ht', hxt'⟩ := mem_iUnion₂.1 hy
          exact Set.disjoint_left.1 ((hL t ht.1).2.2.2 t' ht'.1 (ht'.2.trans ht.2.symm)) hxt hxt'
        · exact fun x hx => mem_iUnion₂.2 ⟨t0, ⟨ht0, rfl⟩, (hL t0 ht0).2.1 hx⟩
        · exact fun x hx => mem_iUnion₂.2 ⟨t0, ⟨ht0, rfl⟩, (hL t0 ht0).2.2.1 hx⟩
        · exact fun t ht hk => ⟨fun x hx => mem_iUnion₂.2 ⟨t, ⟨ht, hk⟩, hx⟩,
            fun x hx => mem_iUnion₂.2 ⟨t, ⟨ht, hk⟩, hx⟩⟩
      · exact ⟨dU k, dV k, sep_default univ k trivial, fun t ht hk' => absurd ⟨t, ht, hk'⟩ hk⟩
    choose U V h1 h2 using this
    exact ⟨U, V, fun k _ => h1 k, fun t ht => h2 _ t ht rfl⟩
  refine ⟨W, Wall, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L
    have : W L = ⋂ t ∈ e L, (β t.2.1)ᶜ ∩ (β t.2.2)ᶜ := by
      ext x
      simp [W]
    rw [this]
    exact isClosed_biInter fun t _ => (hβo _).isClosed_compl.inter (hβo _).isClosed_compl
  · intro F D hF hE
    unfold Ess at hE
    push Not at hE
    obtain ⟨U, V, hs, hm⟩ := hE
    let good : Set (ℕ × ℕ × ℕ) := {t | t.1 ∈ D ∧ {x : Q | x t.1 = 0} ⊆ β t.2.1 ∧
      {x : Q | x t.1 = 1} ⊆ β t.2.2 ∧ β t.2.1 ⊆ U t.1 ∧ β t.2.2 ⊆ V t.1}
    obtain ⟨t, ht⟩ := hF.isCompact.elim_finite_subcover
      (fun t : good => β t.1.2.1 ∪ β t.1.2.2) (fun t => (hβo _).union (hβo _)) (by
        intro x hx
        obtain ⟨k, hk, hk'⟩ := hm x hx
        obtain ⟨o1, o2, o3, o4, o5⟩ := hs k hk
        by_cases hxu : x ∈ U k
        · obtain ⟨i, hi, hi'⟩ := hβ ({x | x k = 0} ∪ {x}) (U k) ((hf0 k).union isClosed_singleton)
            o1 (union_subset o4 (singleton_subset_iff.2 hxu))
          obtain ⟨j, hj, hj'⟩ := hβ {x | x k = 1} (V k) (hf1 k) o2 o5
          exact mem_iUnion.2 ⟨⟨(k, i, j), hk, subset_union_left.trans hi, hj, hi', hj'⟩,
            Or.inl (hi (Or.inr rfl))⟩
        · obtain ⟨j, hj, hj'⟩ := hβ ({x | x k = 1} ∪ {x}) (V k) ((hf1 k).union isClosed_singleton)
            o2 (union_subset o5 (singleton_subset_iff.2 (hk' hxu)))
          obtain ⟨i, hi, hi'⟩ := hβ {x | x k = 0} (U k) (hf0 k) o1 o4
          exact mem_iUnion.2 ⟨⟨(k, i, j), hk, hi, subset_union_left.trans hj, hi', hj'⟩,
            Or.inr (hj (Or.inr rfl))⟩)
    obtain ⟨L, hL⟩ := he (t.image Subtype.val)
    refine ⟨L, ?_, ?_⟩
    · intro s hs'
      rw [hL] at hs'
      obtain ⟨⟨s, g⟩, -, rfl⟩ := Finset.mem_image.1 hs'
      refine ⟨g.1, g.2.1, g.2.2.1, fun s' hs'' hk => ?_⟩
      rw [hL] at hs''
      obtain ⟨⟨s', g'⟩, -, rfl⟩ := Finset.mem_image.1 hs''
      have h4 := (hs _ g.1).2.2.1
      have h5 := g'.2.2.2.2
      simp only at hk
      rw [hk] at h5
      exact h4.mono g.2.2.2.1 h5
    · rw [Set.disjoint_left]
      intro x hx hxW
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 (ht hx)
      have := hxW n.1 (by rw [hL]; exact Finset.mem_image_of_mem _ hn)
      exact hxn.elim this.1 this.2
  · intro F D L hL hd hE
    obtain ⟨U, V, hs, hc⟩ := hsep D L hL
    obtain ⟨x, hx, hx'⟩ := hE U V (fun k _ => hs k trivial)
    exact Set.disjoint_left.1 hd hx (fun t ht =>
      ⟨fun h => (hx' t.1 (hL t ht).1).1 ((hc t ht).1 h),
        fun h => (hx' t.1 (hL t ht).1).2 ((hc t ht).2 h)⟩)
  · intro F D D1 B L hE hD1 hB hBD hBB hL U0 V0 hs0
    choose U V hs hc using fun m => hsep (B m) (L m) (hL m)
    have hex : ∀ k, ∃ U' V' : Set Q, (k ∈ D → IsOpen U' ∧ IsOpen V' ∧ Disjoint U' V' ∧
        {x : Q | x k = 0} ⊆ U' ∧ {x : Q | x k = 1} ⊆ V') ∧
        (k ∈ D1 → U' = U0 k ∧ V' = V0 k) ∧ ∀ m, k ∈ B m → U' = U m k ∧ V' = V m k := by
      intro k
      by_cases h1 : k ∈ D1
      · exact ⟨U0 k, V0 k, fun _ => hs0 k h1, fun _ => ⟨rfl, rfl⟩,
          fun m hm => absurd h1 (Set.disjoint_left.1 (hBD m) hm)⟩
      · by_cases h2 : ∃ m, k ∈ B m
        · obtain ⟨m, hm⟩ := h2
          refine ⟨U m k, V m k, fun _ => hs m k trivial, fun h => absurd h h1, fun m' hm' => ?_⟩
          have : m = m' := by_contra fun h => Set.disjoint_left.1 (hBB m m' h) hm hm'
          subst this
          exact ⟨rfl, rfl⟩
        · exact ⟨dU k, dV k, fun _ => sep_default univ k trivial, fun h => absurd h h1,
            fun m hm => absurd ⟨m, hm⟩ h2⟩
    choose U' V' a1 a2 a3 using hex
    obtain ⟨x, hx, hx'⟩ := hE U' V' a1
    refine ⟨x, ⟨hx, mem_iInter.2 fun m t ht => ?_⟩, fun k hk => ?_⟩
    · have hk := (hL m t ht).1
      have := hx' t.1 (hB m hk)
      rw [(a3 _ m hk).1, (a3 _ m hk).2] at this
      exact ⟨fun h => this.1 ((hc m t ht).1 h), fun h => this.2 ((hc m t ht).2 h)⟩
    · have := hx' k (hD1 hk)
      rw [(a2 k hk).1, (a2 k hk).2] at this
      exact this
  · intro k D hk
    obtain ⟨i, hi, hi'⟩ := hβ {x | x k = 0} {x | (x k : ℝ) < 1/3} (hf0 k)
      (isOpen_lt (cont_coord k) continuous_const) (fun x hx => by
        simp only [mem_ofPred_eq] at hx ⊢
        rw [hx]; norm_num)
    obtain ⟨j, hj, hj'⟩ := hβ {x | (1/2 : ℝ) ≤ x k} {x | (1/3 : ℝ) < x k}
      (isClosed_le continuous_const (cont_coord k)) (isOpen_lt continuous_const (cont_coord k))
      (fun x hx => by
        simp only [mem_ofPred_eq] at hx ⊢
        linarith)
    obtain ⟨L, hL⟩ := he {(k, i, j)}
    refine ⟨L, ?_, ?_⟩
    · intro t ht
      rw [hL, Finset.mem_singleton] at ht
      subst ht
      refine ⟨hk, hi, fun x hx => hj ?_, fun t' ht' _ => ?_⟩
      · simp only [mem_ofPred_eq] at hx ⊢
        rw [hx]; norm_num
      · rw [hL, Finset.mem_singleton] at ht'
        subst ht'
        refine Set.disjoint_left.2 fun x hx hy => ?_
        have h1 := hi' hx
        have h2 := hj' hy
        simp only [mem_ofPred_eq] at h1 h2
        linarith
    · intro x hx
      have := (hx (k, i, j) (by rw [hL]; exact Finset.mem_singleton_self _)).2
      by_contra h
      refine this (hj ?_)
      simp only [mem_ofPred_eq, not_lt] at h ⊢
      exact h
  · intro k D hk
    obtain ⟨j, hj, hj'⟩ := hβ {x | x k = 1} {x | (2/3 : ℝ) < x k} (hf1 k)
      (isOpen_lt continuous_const (cont_coord k)) (fun x hx => by
        simp only [mem_ofPred_eq] at hx ⊢
        rw [hx]; norm_num)
    obtain ⟨i, hi, hi'⟩ := hβ {x | (x k : ℝ) ≤ 1/2} {x | (x k : ℝ) < 2/3}
      (isClosed_le (cont_coord k) continuous_const) (isOpen_lt (cont_coord k) continuous_const)
      (fun x hx => by
        simp only [mem_ofPred_eq] at hx ⊢
        linarith)
    obtain ⟨L, hL⟩ := he {(k, i, j)}
    refine ⟨L, ?_, ?_⟩
    · intro t ht
      rw [hL, Finset.mem_singleton] at ht
      subst ht
      refine ⟨hk, fun x hx => hi ?_, hj, fun t' ht' _ => ?_⟩
      · simp only [mem_ofPred_eq] at hx ⊢
        rw [hx]; norm_num
      · rw [hL, Finset.mem_singleton] at ht'
        subst ht'
        refine Set.disjoint_left.2 fun x hx hy => ?_
        have h1 := hi' hx
        have h2 := hj' hy
        simp only [mem_ofPred_eq] at h1 h2
        linarith
    · intro x hx
      have := (hx (k, i, j) (by rw [hL]; exact Finset.mem_singleton_self _)).1
      by_contra h
      refine this (hi ?_)
      simp only [mem_ofPred_eq, not_lt] at h ⊢
      exact h

theorem ess_iInter {F : ℕ → Set Q} {D : Set ℕ} (hc : ∀ n, IsClosed (F n)) (ha : Antitone F)
    (h : ∀ n, Ess (F n) D) : Ess (⋂ n, F n) D := by
  obtain ⟨W, Wall, hWc, h2, h3, -⟩ := exists_walls
  by_contra hcon
  obtain ⟨L, hL, hd⟩ := h2 _ D (isClosed_iInter hc) hcon
  obtain ⟨n, hn⟩ := closed_seq_subset_open hc ha (hWc L).isOpen_compl
    (fun x hx => Set.disjoint_left.1 hd hx)
  exact h3 (F n) D L hL (Set.disjoint_left.2 fun x hx => hn hx) (h n)

/-! ### T2 measurability -/

theorem MS.inter {F G : C → Set Q} (hF : MS F) (hG : MS G) : MS (fun r => F r ∩ G r) := by
  refine ⟨fun r => (hF.1 r).inter (hG.1 r), fun O hO => ?_⟩
  obtain ⟨β, hβo, hβ⟩ := exists_beta
  have : {r | F r ∩ G r ⊆ O} =
      ⋃ i, ⋃ j, ⋃ _ : β i ∩ β j ⊆ O, {r | F r ⊆ β i} ∩ {r | G r ⊆ β j} := by
    ext r
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
    constructor
    · intro h
      obtain ⟨U, V, hU, hV, hUs, hVs, hUV⟩ := normal_separation
        ((hF.1 r).inter hO.isClosed_compl) ((hG.1 r).inter hO.isClosed_compl)
        (Set.disjoint_left.2 fun x hx hy => hx.2 (h ⟨hx.1, hy.1⟩))
      obtain ⟨i, hi1, hi2⟩ := hβ (F r) (U ∪ O) (hF.1 r) (hU.union hO) (fun x hx => by
        by_cases hxO : x ∈ O
        · exact Or.inr hxO
        · exact Or.inl (hUs ⟨hx, hxO⟩))
      obtain ⟨j, hj1, hj2⟩ := hβ (G r) (V ∪ O) (hG.1 r) (hV.union hO) (fun x hx => by
        by_cases hxO : x ∈ O
        · exact Or.inr hxO
        · exact Or.inl (hVs ⟨hx, hxO⟩))
      refine ⟨i, j, fun x hx => ?_, hi1, hj1⟩
      rcases hi2 hx.1 with h1 | h1
      · rcases hj2 hx.2 with h2 | h2
        · exact absurd h2 (Set.disjoint_left.1 hUV h1)
        · exact h2
      · exact h1
    · rintro ⟨i, j, h, h1, h2⟩ x hx
      exact h ⟨h1 hx.1, h2 hx.2⟩
  rw [this]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    (hF.2 _ (hβo i)).inter (hG.2 _ (hβo j))

theorem MS.iInter {F : ℕ → C → Set Q} (hF : ∀ n, MS (F n)) : MS (fun r => ⋂ n, F n r) := by
  have hG : ∀ n, MS (fun r => ⋂ k ≤ n, F k r) := by
    intro n
    induction n with
    | zero => simpa using hF 0
    | succ n ih =>
      have : (fun r => ⋂ k ≤ n + 1, F k r) = fun r => (⋂ k ≤ n, F k r) ∩ F (n + 1) r := by
        funext r
        exact Set.biInter_le_succ (fun k => F k r) n
      rw [this]
      exact ih.inter (hF (n + 1))
  refine ⟨fun r => isClosed_iInter fun n => (hF n).1 r, fun O hO => ?_⟩
  have : {r | (⋂ n, F n r) ⊆ O} = ⋃ n, {r | (⋂ k ≤ n, F k r) ⊆ O} := by
    ext r
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      refine closed_seq_subset_open (F := fun n => ⋂ k ≤ n, F k r) (fun n => (hG n).1 r) ?_ hO ?_
      · intro a b hab x hx
        simp only [mem_iInter] at hx ⊢
        exact fun k hk => hx k (hk.trans hab)
      · intro x hx
        simp only [mem_iInter] at hx
        exact h (mem_iInter.2 fun n => hx n n le_rfl)
    · rintro ⟨n, hn⟩ x hx
      exact hn (mem_iInter₂.2 fun k _ => mem_iInter.1 hx k)
  rw [this]
  exact MeasurableSet.iUnion fun n => (hG n).2 O hO

theorem MS.of_closed {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : Set (Y × Q)} (hK : IsClosed K) {f : C → Y} (hf : Measurable f) :
    MS (fun r => {q | (f r, q) ∈ K}) := by
  refine ⟨fun r => hK.preimage (Continuous.prodMk continuous_const continuous_id), fun O hO => ?_⟩
  have h1 : IsClosed (Prod.fst '' (K ∩ Prod.snd ⁻¹' Oᶜ)) :=
    isClosedMap_fst_of_compactSpace _ (hK.inter (hO.isClosed_compl.preimage continuous_snd))
  have : {r | {q | (f r, q) ∈ K} ⊆ O} = f ⁻¹' (Prod.fst '' (K ∩ Prod.snd ⁻¹' Oᶜ))ᶜ := by
    ext r
    simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_image, not_exists]
    constructor
    · rintro h ⟨y, q⟩ ⟨⟨h2, h3⟩, h4⟩
      simp only at h4
      subst h4
      exact h3 (h h2)
    · intro h q hq
      by_contra hqO
      exact h (f r, q) ⟨⟨hq, hqO⟩, rfl⟩
  rw [this]
  exact hf h1.isOpen_compl.measurableSet

theorem MS.piecewise {F : ℕ → C → Set Q} (hF : ∀ n, MS (F n)) {i : C → ℕ} (hi : Measurable i) :
    MS (fun r => F (i r) r) := by
  refine ⟨fun r => (hF (i r)).1 r, fun O hO => ?_⟩
  have : {r | F (i r) r ⊆ O} = ⋃ n, (i ⁻¹' {n}) ∩ {r | F n r ⊆ O} := by
    ext r
    simp
  rw [this]
  exact MeasurableSet.iUnion fun n => (hi (measurableSet_singleton n)).inter ((hF n).2 O hO)

theorem MS.comp {F : C → Set Q} (hF : MS F) {f : C → C} (hf : Measurable f) :
    MS (fun r => F (f r)) :=
  ⟨fun r => hF.1 (f r), fun O hO => hf (hF.2 O hO)⟩

theorem MS.ess {F : C → Set Q} (hF : MS F) (D : Set ℕ) : MeasurableSet {r | Ess (F r) D} := by
  obtain ⟨W, Wall, hWc, h2, h3, -⟩ := exists_walls
  have : {r | Ess (F r) D} = (⋃ L, ⋃ _ : Wall D L, {r | F r ⊆ (W L)ᶜ})ᶜ := by
    ext r
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
    constructor
    · intro h L hL hd
      exact h3 (F r) D L hL (Set.disjoint_left.2 fun x hx => hd hx) h
    · intro h
      by_contra hcon
      obtain ⟨L, hL, hd⟩ := h2 _ D (hF.1 r) hcon
      exact h L hL fun x hx => Set.disjoint_left.1 hd hx
  rw [this]
  exact (MeasurableSet.iUnion fun L => MeasurableSet.iUnion fun _ =>
    hF.2 _ (hWc L).isOpen_compl).compl

theorem select_step {F : C → Set Q} (hF : MS F) (hne : ∀ r, (F r).Nonempty) (n : ℕ) :
    ∃ m : C → unitInterval, Measurable m ∧ MS (fun r => F r ∩ {q | q n = m r}) ∧
      ∀ r, (F r ∩ {q | q n = m r}).Nonempty := by
  have h1 : ∀ r, ∃ q ∈ F r, ∀ q' ∈ F r, q n ≤ q' n := by
    intro r
    obtain ⟨q, hq, hq'⟩ := (hF.1 r).isCompact.exists_isMinOn (hne r)
      (continuous_apply n : Continuous fun q : Q => q n).continuousOn
    exact ⟨q, hq, fun q' h => hq' h⟩
  choose q hq hq' using h1
  have hm : Measurable fun r => q r n := by
    refine measurable_of_Ioi fun a => ?_
    have : (fun r => q r n) ⁻¹' Ioi a = {r | F r ⊆ {q | a < q n}} := by
      ext r
      simp only [mem_preimage, mem_Ioi, mem_ofPred_eq]
      exact ⟨fun h q' h' => lt_of_lt_of_le h (hq' r q' h'), fun h => h (hq r)⟩
    rw [this]
    exact hF.2 _ (isOpen_lt continuous_const (continuous_apply n))
  refine ⟨fun r => q r n, hm, hF.inter ?_, fun r => ⟨q r, hq r, rfl⟩⟩
  exact MS.of_closed (K := {p : unitInterval × Q | p.2 n = p.1})
    (isClosed_eq ((continuous_apply n).comp continuous_snd) continuous_fst) hm

theorem MS.select {F : C → Set Q} (hF : MS F) (hne : ∀ r, (F r).Nonempty) :
    ∃ x : C → Q, Measurable x ∧ ∀ r, x r ∈ F r := by
  choose! m hm1 hm2 hm3 using fun (G : {G : C → Set Q // MS G ∧ ∀ r, (G r).Nonempty}) (n : ℕ) =>
    select_step G.2.1 G.2.2 n
  let G : ℕ → {G : C → Set Q // MS G ∧ ∀ r, (G r).Nonempty} := fun n =>
    Nat.rec ⟨F, hF, hne⟩ (fun n G => ⟨fun r => G.1 r ∩ {q | q n = m G n r}, hm2 G n, hm3 G n⟩) n
  have hG : ∀ n r, (G (n + 1)).1 r = (G n).1 r ∩ {q | q n = m (G n) n r} := fun n r => rfl
  refine ⟨fun r n => m (G n) n r, measurable_pi_lambda _ fun n => hm1 (G n) n, fun r => ?_⟩
  have hanti : Antitone fun n => (G n).1 r :=
    antitone_nat_of_succ_le fun n => by rw [hG]; exact inter_subset_left
  have hne' : (⋂ n, (G n).1 r).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    obtain ⟨n, hn⟩ := closed_seq_subset_open (fun n => (G n).2.1.1 r) hanti isOpen_empty h.subset
    exact ((G n).2.2 r).ne_empty (subset_empty_iff.1 hn)
  obtain ⟨q, hq⟩ := hne'
  rw [mem_iInter] at hq
  have : (fun n => m (G n) n r) = q := by
    funext n
    have := hq (n + 1)
    rw [hG] at this
    exact this.2.symm
  change (fun n => m (G n) n r) ∈ F r
  rw [this]
  exact hq 0

/-! ### T3 the construction -/
theorem exists_dirs (D : Set ℕ) (hD : D.Infinite) :
    ∃ (Dir : ℕ → Set ℕ) (sub : ℕ → ℕ → ℕ) (i0 : ℕ), Dir i0 = D ∧ (∀ i, (Dir i).Infinite) ∧
      (∀ i m, Dir (sub i m) ⊆ Dir i) ∧
      ∀ i m m', m ≠ m' → Disjoint (Dir (sub i m)) (Dir (sub i m')) := by
  have key : ∀ S : {S : Set ℕ // S.Infinite}, ∃ T : ℕ → {S : Set ℕ // S.Infinite},
      (∀ m, (T m).1 ⊆ S.1) ∧ ∀ m m', m ≠ m' → Disjoint (T m).1 (T m').1 := by
    rintro ⟨S, hS⟩
    let f := Set.Infinite.natEmbedding S hS
    have hf : ∀ a b, ((f a : S) : ℕ) = f b → a = b := fun a b h => f.injective (Subtype.ext h)
    refine ⟨fun m => ⟨Set.range fun n => ((f (Nat.pair m n) : S) : ℕ),
      Set.infinite_range_of_injective fun a b h => ?_⟩, ?_, ?_⟩
    · exact (Nat.pair_eq_pair.1 (hf _ _ h)).2
    · rintro m _ ⟨n, rfl⟩
      exact (f (Nat.pair m n)).2
    · intro m m' hm
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨n, rfl⟩ ⟨n', h⟩
      exact hm (Nat.pair_eq_pair.1 (hf _ _ h)).1.symm
  choose T hT1 hT2 using key
  let A : List ℕ → {S : Set ℕ // S.Infinite} := fun l => List.rec ⟨D, hD⟩ (fun m _ S => T S m) l
  let e : List ℕ ≃ ℕ := Denumerable.eqv (List ℕ)
  refine ⟨fun i => (A (e.symm i)).1, fun i m => e (m :: e.symm i), e [], ?_, fun i => (A _).2, ?_, ?_⟩
  · simp only [Equiv.symm_apply_apply]
    rfl
  · intro i m
    simp only [Equiv.symm_apply_apply]
    exact hT1 (A (e.symm i)) m
  · intro i m m' h
    simp only [Equiv.symm_apply_apply]
    exact hT2 (A (e.symm i)) m m' h

theorem MS.const {A : Set Q} (hA : IsClosed A) : MS (fun _ => A) :=
  ⟨fun _ => hA, fun _ _ => MeasurableSet.const _⟩

theorem meas_idx {i : C → ℕ} (hi : Measurable i) {p : ℕ → C → Prop}
    (hp : ∀ n, MeasurableSet {r | p n r}) : MeasurableSet {r | p (i r) r} := by
  have : {r | p (i r) r} = ⋃ n, (i ⁻¹' {n}) ∩ {r | p n r} := by
    ext r; simp
  rw [this]
  exact MeasurableSet.iUnion fun n => (hi (measurableSet_singleton n)).inter (hp n)

open Classical in
theorem exists_find {p : C → ℕ → Prop} (hp : ∀ r, ∃ n, p r n)
    (hm : ∀ n, MeasurableSet {r | p r n}) :
    ∃ j : C → ℕ, Measurable j ∧ (∀ r, p r (j r)) ∧ ∀ r, ∀ m < j r, ¬ p r m :=
  ⟨fun r => Nat.find (hp r), measurable_find hp hm, fun r => Nat.find_spec (hp r),
    fun r _ h => Nat.find_min (hp r) h⟩

theorem MS.ite {F G : C → Set Q} (hF : MS F) (hG : MS G) {p : C → Prop} [DecidablePred p]
    (hp : MeasurableSet {r | p r}) : MS (fun r => if p r then F r else G r) := by
  have h := MS.piecewise (F := fun n => if n = 0 then F else G)
    (fun n => by by_cases h : n = 0 <;> simp [h, hF, hG])
    (i := fun r => if p r then 0 else 1) (Measurable.ite hp measurable_const measurable_const)
  convert h using 2 with r
  by_cases h : p r <;> simp [h]

structure St (Dir : ℕ → Set ℕ) where
  F : C → Set Q
  i : C → ℕ
  ms : MS F
  mi : Measurable i
  ess : ∀ r, Ess (F r) (Dir (i r))

theorem cd {Dir : ℕ → Set ℕ} {sub : ℕ → ℕ → ℕ} (h1 : ∀ i m, Dir (sub i m) ⊆ Dir i)
    (h2 : ∀ i m m', m ≠ m' → Disjoint (Dir (sub i m)) (Dir (sub i m')))
    (s : St Dir) (H : ℕ → C → Set Q) (hH : ∀ m, MS (H m)) :
    ∃ (t : St Dir) (j : C → ℕ), (∀ r, t.F r ⊆ s.F r) ∧ Measurable j ∧
      (∀ r m, j r = m + 1 → t.F r ⊆ H m r) ∧ (∀ r, j r = 0 → ∀ m, Disjoint (t.F r) (H m r)) := by
  obtain ⟨W, Wall, hWc, hW1, -, hW3, -, -⟩ := exists_walls
  let E : ℕ → C → Prop := fun m r => Ess (s.F r ∩ H m r) (Dir (sub (s.i r) (m+1)))
  have hE : ∀ m, MeasurableSet {r | E m r} := fun m =>
    meas_idx (p := fun n r => Ess (s.F r ∩ H m r) (Dir (sub n (m+1)))) s.mi
      (fun n => (s.ms.inter (hH m)).ess _)
  have hE' : ∀ m, Measurable (E m) := fun m => measurableSet_setOfPred.1 (hE m)
  obtain ⟨j, hj, hjs, -⟩ := exists_find
    (p := fun r n => (n = 0 ∧ ∀ m, ¬ E m r) ∨ ∃ m, n = m + 1 ∧ E m r)
    (fun r => by
      by_cases h : ∃ m, E m r
      · obtain ⟨m, hm⟩ := h
        exact ⟨m + 1, Or.inr ⟨m, rfl, hm⟩⟩
      · exact ⟨0, Or.inl ⟨rfl, fun m hm => h ⟨m, hm⟩⟩⟩)
    (fun n => measurableSet_setOfPred.2 ((measurable_const.and
      (Measurable.forall fun m => (hE' m).not)).or
      (Measurable.exists fun m => measurable_const.and (hE' m))))
  have hL : ∀ m, ∃ L : C → ℕ, Measurable L ∧ ∀ r, ¬ E m r →
      Wall (Dir (sub (s.i r) (m+1))) (L r) ∧ Disjoint (s.F r ∩ H m r) (W (L r)) := by
    intro m
    obtain ⟨L, hLm, hL, -⟩ := exists_find
      (p := fun r l => E m r ∨ (Wall (Dir (sub (s.i r) (m+1))) l ∧ s.F r ∩ H m r ⊆ (W l)ᶜ))
      (fun r => by
        by_cases h : E m r
        · exact ⟨0, Or.inl h⟩
        · obtain ⟨l, h3, h4⟩ := hW1 _ _ ((s.ms.inter (hH m)).1 r) h
          exact ⟨l, Or.inr ⟨h3, Set.subset_compl_iff_disjoint_right.2 h4⟩⟩)
      (fun l => (hE m).union ((meas_idx (p := fun n _ => Wall (Dir (sub n (m+1))) l) s.mi
        (fun n => MeasurableSet.const _)).inter
          ((s.ms.inter (hH m)).2 _ (hWc l).isOpen_compl)))
    refine ⟨L, hLm, fun r hr => ?_⟩
    obtain ⟨h3, h4⟩ := (hL r).resolve_left hr
    exact ⟨h3, Set.subset_compl_iff_disjoint_right.1 h4⟩
  choose L hLm hL using hL
  let Φ : ℕ → C → Set Q := fun n => match n with
    | 0 => fun r => s.F r ∩ ⋂ m, W (L m r)
    | m + 1 => fun r => s.F r ∩ H m r
  have hΦ : ∀ n, MS (Φ n) := fun n => match n with
    | 0 => s.ms.inter (MS.iInter fun m =>
        MS.piecewise (F := fun l _ => W l) (fun l => MS.const (hWc l)) (hLm m))
    | m + 1 => s.ms.inter (hH m)
  refine ⟨⟨fun r => Φ (j r) r, fun r => sub (s.i r) (j r), MS.piecewise hΦ hj,
    (measurable_of_countable (fun p : ℕ × ℕ => sub p.1 p.2)).comp (s.mi.prodMk hj), ?_⟩, j,
    ?_, hj, ?_, ?_⟩
  · intro r
    rcases hjs r with ⟨h0, hn⟩ | ⟨m, h0, hm⟩
    · rw [h0]
      exact hW3 (s.F r) (Dir (s.i r)) (Dir (sub (s.i r) 0)) (fun m => Dir (sub (s.i r) (m+1)))
        (fun m => L m r) (s.ess r) (h1 _ _) (fun m => h1 _ _)
        (fun m => h2 _ _ _ (Nat.succ_ne_zero m)) (fun m m' h => h2 _ _ _ (by omega))
        (fun m => (hL m r (hn m)).1)
    · rw [h0]
      exact hm
  · intro r
    show Φ (j r) r ⊆ s.F r
    rcases j r with _ | m
    · exact Set.inter_subset_left
    · exact Set.inter_subset_left
  · intro r m hm
    show Φ (j r) r ⊆ H m r
    rw [hm]
    exact Set.inter_subset_right
  · intro r h m
    show Disjoint (Φ (j r) r) (H m r)
    have hn : ∀ m, ¬ E m r := by
      rcases hjs r with ⟨h0, hn⟩ | ⟨m, h0, hm⟩
      · exact hn
      · omega
    rw [h]
    exact Set.disjoint_left.2 fun q hq hq' =>
      Set.disjoint_left.1 (hL m r (hn m)).2 ⟨hq.1, hq'⟩ (Set.mem_iInter.1 hq.2 m)

theorem closed_ex {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [CompactSpace Z]
    {K : Set (X × Z)} (hK : IsClosed K) : IsClosed {x | ∃ z, (x, z) ∈ K} := by
  have h := isClosedMap_fst_of_compactSpace (X := X) (Y := Z) K hK
  have e : {x | ∃ z, (x, z) ∈ K} = Prod.fst '' K := by ext x; simp
  rw [e]
  exact h

theorem ms_proj {Y Z : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [CompactSpace Z] {K : Set ((Y × Q) × Z)} (hK : IsClosed K)
    {f : C → Y} (hf : Measurable f) : MS (fun r => {q | ∃ z, ((f r, q), z) ∈ K}) :=
  MS.of_closed (closed_ex hK) hf

theorem bit_step {Dir : ℕ → Set ℕ} {i : C → ℕ} (hi : Measurable i) {F : C → Set Q} (hF : MS F)
    (hE : ∀ r, Ess (F r) (Dir (i r))) (G : Bool → C → Set Q) (hG : ∀ b, MS (G b)) :
    ∃ (F' : C → Set Q) (b : C → Bool), MS F' ∧ (∀ r, Ess (F' r) (Dir (i r))) ∧
      (∀ r, F' r ⊆ F r) ∧ Measurable b ∧
      ∀ r, Disjoint (F r ∩ G true r) (F r ∩ G false r) → F r ⊆ G true r ∪ G false r →
        F' r ⊆ G (b r) r := by
  let Φ : ℕ → C → Set Q := fun n => match n with
    | 0 => fun r => F r ∩ G true r
    | 1 => fun r => F r ∩ G false r
    | _ + 2 => F
  have hΦ : ∀ n, MS (Φ n) := fun n => match n with
    | 0 => hF.inter (hG _)
    | 1 => hF.inter (hG _)
    | _ + 2 => hF
  obtain ⟨j, hj, hj1, hj2⟩ := exists_find (p := fun r n => Ess (Φ n r) (Dir (i r)))
    (fun r => ⟨2, hE r⟩)
    (fun n => meas_idx (p := fun k r => Ess (Φ n r) (Dir k)) hi fun k => (hΦ n).ess _)
  refine ⟨fun r => Φ (j r) r, fun r => decide (j r = 0), MS.piecewise hΦ hj, hj1, ?_,
    (measurable_of_countable (fun n : ℕ => decide (n = 0))).comp hj, ?_⟩
  · intro r
    show Φ (j r) r ⊆ F r
    rcases j r with _ | _ | m
    · exact Set.inter_subset_left
    · exact Set.inter_subset_left
    · exact subset_rfl
  · intro r hd hc
    show Φ (j r) r ⊆ G (decide (j r = 0)) r
    rcases h : j r with _ | _ | m
    · exact Set.inter_subset_right
    · exact Set.inter_subset_right
    · exfalso
      have a0 := hj2 r 0 (by omega)
      have a1 := hj2 r 1 (by omega)
      rcases ess_split (hE r) ((hF.inter (hG true)).1 r) ((hF.inter (hG false)).1 r) hd
        (fun q hq => (hc hq).imp (fun h => ⟨hq, h⟩) (fun h => ⟨hq, h⟩)) with h' | h'
      · exact a0 (h'.mono_set Set.inter_subset_right)
      · exact a1 (h'.mono_set Set.inter_subset_right)

theorem decide_partner {Dir : ℕ → Set ℕ} {sub : ℕ → ℕ → ℕ} (h1 : ∀ i m, Dir (sub i m) ⊆ Dir i)
    (h2 : ∀ i m m', m ≠ m' → Disjoint (Dir (sub i m)) (Dir (sub i m')))
    (s : St Dir) {K : Set ((C × Q) × C)} (hK : IsClosed K) :
    ∃ (t : St Dir) (p : C → C), (∀ r, t.F r ⊆ s.F r) ∧ Measurable p ∧
      ∀ r, ∀ q ∈ t.F r, ∀ y, ((r, q), y) ∈ K → (∀ y', ((r, q), y') ∈ K → y' = y) → y = p r := by
  let K2 : ℕ → Set ((C × Q) × (C × C)) := fun m =>
    {w | ((w.1, w.2.1) ∈ K ∧ (w.1, w.2.2) ∈ K) ∧ w.2.1 m = true ∧ w.2.2 m = false}
  have hK2 : ∀ m, IsClosed (K2 m) := fun m =>
    ((hK.preimage (f := fun w : (C × Q) × (C × C) => (w.1, w.2.1)) (by fun_prop)).inter
      (hK.preimage (f := fun w : (C × Q) × (C × C) => (w.1, w.2.2)) (by fun_prop))).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  let K3 : ℕ → Bool → Set ((C × Q) × C) := fun m b => {w | w ∈ K ∧ w.2 m = b}
  have hK3 : ∀ m b, IsClosed (K3 m b) := fun m b =>
    hK.inter (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨t1, j1, ht1, -, hj1, hj1'⟩ := cd h1 h2 s
    (fun m r => {q | ∃ z, ((r, q), z) ∈ K2 m}) (fun m => ms_proj (hK2 m) measurable_id)
  obtain ⟨t2, j2, ht2, -, hj2, hj2'⟩ := cd h1 h2 t1
    (fun _ r => {q | ∃ z, ((r, q), z) ∈ K}) (fun _ => ms_proj hK measurable_id)
  let G : ℕ → Bool → C → Set Q := fun m b r => {q | ∃ z, ((r, q), z) ∈ K3 m b}
  have hG : ∀ m b, MS (G m b) := fun m b => ms_proj (hK3 m b) measurable_id
  have step : ∀ (j : ℕ) (F : {F : C → Set Q // MS F ∧ ∀ r, Ess (F r) (Dir (t2.i r))}),
      ∃ (F' : {F : C → Set Q // MS F ∧ ∀ r, Ess (F r) (Dir (t2.i r))}) (b : C → Bool),
        (∀ r, F'.1 r ⊆ F.1 r) ∧ Measurable b ∧
        ∀ r, Disjoint (F.1 r ∩ G j true r) (F.1 r ∩ G j false r) →
          F.1 r ⊆ G j true r ∪ G j false r → F'.1 r ⊆ G j (b r) r := by
    rintro j ⟨F, hF, hFE⟩
    obtain ⟨F', b, a1, a2, a3, a4, a5⟩ := bit_step t2.mi hF hFE (G j) (hG j)
    exact ⟨⟨F', a1, a2⟩, b, a3, a4, a5⟩
  choose nx bt hn1 hn2 hn3 using step
  let S : ℕ → {F : C → Set Q // MS F ∧ ∀ r, Ess (F r) (Dir (t2.i r))} := fun n =>
    Nat.rec ⟨t2.F, t2.ms, t2.ess⟩ (fun j F => nx j F) n
  have hanti : ∀ r, Antitone fun n => (S n).1 r := fun r =>
    antitone_nat_of_succ_le fun n => hn1 n (S n) r
  refine ⟨⟨fun r => ⋂ n, (S n).1 r, t2.i, MS.iInter (fun n => (S n).2.1), t2.mi, fun r =>
    ess_iInter (fun n => (S n).2.1.1 r) (hanti r) (fun n => (S n).2.2 r)⟩,
    fun r j => bt j (S j) r, ?_, ?_, ?_⟩
  · intro r q hq
    exact ht1 r (ht2 r (Set.mem_iInter.1 hq 0))
  · exact measurable_pi_iff.2 fun j => hn2 j (S j)
  · intro r q hq y hy hu
    have hq' : ∀ n, q ∈ (S n).1 r := Set.mem_iInter.1 hq
    have hS2 : ∀ n, (S n).1 r ⊆ t2.F r := fun n => hanti r (Nat.zero_le n)
    have q2 : q ∈ t2.F r := hq' 0
    have q1 : q ∈ t1.F r := ht2 r q2
    have c1 : j1 r = 0 := by
      by_contra h
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
      obtain ⟨z, ⟨a1, a2⟩, a3, a4⟩ := hj1 r m hm q1
      have e : z.1 = z.2 := (hu _ a1).trans (hu _ a2).symm
      rw [← e] at a4
      exact Bool.false_ne_true (a4.symm.trans a3)
    have c2 : j2 r ≠ 0 := fun h => Set.disjoint_left.1 (hj2' r h 0) q2 ⟨y, hy⟩
    obtain ⟨m2, hm2⟩ := Nat.exists_eq_succ_of_ne_zero c2
    funext j
    have hd : Disjoint ((S j).1 r ∩ G j true r) ((S j).1 r ∩ G j false r) := by
      refine Set.disjoint_left.2 ?_
      rintro q0 ⟨a, z, b1, b2⟩ ⟨-, z', b1', b2'⟩
      exact Set.disjoint_left.1 (hj1' r c1 j) (ht2 r (hS2 j a)) ⟨(z, z'), ⟨b1, b1'⟩, b2, b2'⟩
    have hc : (S j).1 r ⊆ G j true r ∪ G j false r := by
      intro q0 a
      obtain ⟨z, hz⟩ := hj2 r m2 hm2 (hS2 j a)
      rcases hb : z j with _ | _
      · exact Or.inr ⟨z, hz, hb⟩
      · exact Or.inl ⟨z, hz, hb⟩
    obtain ⟨z, a1, a2⟩ := hn3 j (S j) r hd hc (hq' (j + 1))
    rw [← hu z a1]
    exact a2

theorem wall_half {Dir : ℕ → Set ℕ} {sub : ℕ → ℕ → ℕ} (h0 : ∀ i, (Dir i).Infinite)
    (h1 : ∀ i m, Dir (sub i m) ⊆ Dir i)
    (h2 : ∀ i m m', m ≠ m' → Disjoint (Dir (sub i m)) (Dir (sub i m'))) :
    ∃ (V : ℕ → Bool → Set Q) (k : ℕ → ℕ), (∀ n b, IsClosed (V n b)) ∧
      (∀ n, V n true ⊆ {q | (1/2 : ℝ) < q (k n)}) ∧
      (∀ n, V n false ⊆ {q | (q (k n) : ℝ) < 1/2}) ∧
      ∀ F n b, Ess F (Dir n) → Ess (F ∩ V n b) (Dir (sub n 0)) := by
  obtain ⟨W, Wall, hWc, -, -, hW3, hlo, hhi⟩ := exists_walls
  have hk : ∀ n, ∃ k, k ∈ Dir n := fun n => (h0 n).nonempty
  choose k hk using hk
  have hlo' := fun n => hlo (k n) (Dir n) (hk n)
  have hhi' := fun n => hhi (k n) (Dir n) (hk n)
  choose lo hlo1 hlo2 using hlo'
  choose hi hhi1 hhi2 using hhi'
  refine ⟨fun n b => W (if b = true then hi (sub n 1) else lo (sub n 1)), fun n => k (sub n 1),
    fun n b => hWc _, fun n => ?_, fun n => ?_, ?_⟩
  · simpa using hhi2 (sub n 1)
  · simpa using hlo2 (sub n 1)
  · intro F n b hF
    have h := hW3 F (Dir n) (Dir (sub n 0)) (fun m => Dir (sub n (m+1)))
      (fun m => if m = 0 then (if b = true then hi (sub n 1) else lo (sub n 1))
        else lo (sub n (m+1))) hF (h1 _ _) (fun m => h1 _ _)
      (fun m => h2 _ _ _ (Nat.succ_ne_zero m)) (fun m m' h => h2 _ _ _ (by omega))
      (fun m => by
        rcases m with _ | m
        · cases b
          · simpa using hlo1 (sub n 1)
          · simpa using hhi1 (sub n 1)
        · simpa using hlo1 (sub n (m + 1 + 1)))
    refine h.mono_set (Set.inter_subset_inter_right _ fun q hq => ?_)
    simpa using Set.mem_iInter.1 hq 0

theorem conflict {Dir : ℕ → Set ℕ} {sub : ℕ → ℕ → ℕ} (h0 : ∀ i, (Dir i).Infinite)
    (h1 : ∀ i m, Dir (sub i m) ⊆ Dir i)
    (h2 : ∀ i m m', m ≠ m' → Disjoint (Dir (sub i m)) (Dir (sub i m')))
    (s0 : St Dir) {R : Set (P × P)} (hR : IsClosed R) (m : ℕ) (b : Bool) :
    ∃ t : St Dir, (∀ r, t.F r ⊆ s0.F r) ∧ ∀ r s, r m = b → s m = !b →
      ∀ q ∈ t.F r, ∀ q' ∈ t.F s, ¬ BiUniq R (r, q) (s, q') := by
  obtain ⟨s1, p, hs1, hp, hp'⟩ := decide_partner h1 h2 s0
    (K := {w | ∃ q' : Q, (w.1, (w.2, q')) ∈ R})
    (closed_ex (K := {w : ((C × Q) × C) × Q | (w.1.1, (w.1.2, w.2)) ∈ R})
      (hR.preimage (by fun_prop)))
  obtain ⟨s, p', hs, hq, hq'⟩ := decide_partner h1 h2 s1
    (K := {w | ∃ q : Q, ((w.2, q), w.1) ∈ R})
    (closed_ex (K := {w : ((C × Q) × C) × Q | ((w.1.2, w.2), w.1.1) ∈ R})
      (hR.preimage (by fun_prop)))
  obtain ⟨V, k, hVc, hV1, hV0, hVE⟩ := wall_half h0 h1 h2
  have hH : MS (fun t => {q' | ∃ q : Q, ((p' t, q), (t, q')) ∈ R ∧
      (q (k (s.i (p' t))) : ℝ) ≤ 1/2}) :=
    MS.piecewise (F := fun n t => {q' | ∃ q : Q, ((p' t, q), (t, q')) ∈ R ∧ (q (k n) : ℝ) ≤ 1/2})
      (fun n => ms_proj (Y := C × C) (Z := Q)
        (K := {w | ((w.1.1.1, w.2), (w.1.1.2, w.1.2)) ∈ R ∧ (w.2 (k n) : ℝ) ≤ 1/2})
        ((hR.preimage (f := fun w : ((C × C) × Q) × Q => ((w.1.1.1, w.2), (w.1.1.2, w.1.2)))
          (by fun_prop)).inter (isClosed_le
            (f := fun w : ((C × C) × Q) × Q => ((w.2 (k n) : unitInterval) : ℝ))
            (by fun_prop) continuous_const))
        (f := fun t => (p' t, t)) (hq.prodMk measurable_id)) (s.mi.comp hq)
  obtain ⟨u, j, hu, hj, hj1, hj0⟩ := cd h1 h2 s (fun _ => _) (fun _ => hH)
  have hVms : MS fun r => V (s.i r) (decide (j (p r) ≠ 0)) :=
    MS.piecewise (F := fun n r => V n (decide (j (p r) ≠ 0))) (fun n =>
      MS.piecewise (F := fun l _ => V n (decide (l ≠ 0))) (fun l => MS.const (hVc _ _))
        (hj.comp hp)) s.mi
  have hA : MeasurableSet {r : C | r m = b} := by
    have hm : Measurable (fun r : C => r m) := measurable_pi_apply m
    have e : {r : C | r m = b} = (fun r : C => r m) ⁻¹' {b} := by
      ext r
      simp
    rw [e]
    exact hm (measurableSet_singleton b)
  refine ⟨⟨fun r => if r m = b then s.F r ∩ V (s.i r) (decide (j (p r) ≠ 0)) else u.F r,
    fun r => if r m = b then sub (s.i r) 0 else u.i r, (s.ms.inter hVms).ite u.ms hA,
    Measurable.ite hA ((measurable_of_countable (fun n => sub n 0)).comp s.mi) u.mi, ?_⟩, ?_, ?_⟩
  · intro r
    by_cases h : r m = b
    · simp only [h, if_true]
      exact hVE _ _ _ (s.ess r)
    · simp only [h, if_false]
      exact u.ess r
  · intro r
    show (if r m = b then s.F r ∩ V (s.i r) (decide (j (p r) ≠ 0)) else u.F r) ⊆ s0.F r
    split_ifs
    · exact fun q hq => hs1 r (hs r hq.1)
    · exact fun q hq => hs1 r (hs r (hu r hq))
  · intro r t hr ht q hq1 q' hq2 hB
    have ht' : ¬ t m = b := by rw [ht]; cases b <;> decide
    simp only [hr, if_true] at hq1
    simp only [ht', if_false] at hq2
    have e1 : t = p r := hp' r q (hs _ hq1.1) t ⟨q', hB.1⟩
      (fun y ⟨q'', h⟩ => congrArg Prod.fst (hB.2.1 _ h))
    have e2 : r = p' t := hq' t q' (hu _ hq2) r ⟨q, hB.1⟩
      (fun y ⟨q'', h⟩ => congrArg Prod.fst (hB.2.2 _ h))
    have hv := hq1.2
    rw [← e1] at hv
    by_cases h : j t = 0
    · have h3 : (q (k (s.i r)) : ℝ) < 1/2 := by
        have e3 : decide (j t ≠ 0) = false := by simp [h]
        rw [e3] at hv
        exact hV0 _ hv
      refine Set.disjoint_left.1 (hj0 t h 0) hq2 ⟨q, ?_, ?_⟩
      · rw [← e2]; exact hB.1
      · rw [← e2]; exact h3.le
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h
      obtain ⟨q2, h4, h5⟩ := hj1 t n hn hq2
      rw [← e2] at h4 h5
      have e4 : q2 = q := congrArg Prod.snd (hB.2.2 _ h4)
      have h3 : (1/2 : ℝ) < q (k (s.i r)) := by
        have e3 : decide (j t ≠ 0) = true := by simp [h]
        rw [e3] at hv
        exact hV1 _ hv
      rw [e4] at h5
      exact absurd h5 (not_le.2 h3)

theorem construction (R : ℕ → Set (P × P)) (hR : ∀ e, IsClosed (R e)) (B : ℕ → Set P)
    (hB : ∀ n, IsOpen (B n)) (D : Set ℕ) (hD : D.Infinite) :
    ∃ x : C → Q, Measurable x ∧
      (∀ r, Ess {q | ∀ n, r n = true → (r, q) ∉ B n} D → ∀ n, r n = true → (r, x r) ∉ B n) ∧
      ∀ e r s, r ≠ s → ¬ BiUniq (R e) (r, x r) (s, x s) := by
  classical
  obtain ⟨Dir, sub, i0, hi0, h0, h1, h2⟩ := exists_dirs D hD
  have hK : IsClosed {w : C × Q | ∀ n, w.1 n = true → w ∉ B n} := by
    have e : {w : C × Q | ∀ n, w.1 n = true → w ∉ B n} =
        ⋂ n, ({w : C × Q | w.1 n = false} ∪ (B n)ᶜ) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      refine forall_congr' fun n => ?_
      cases w.1 n <;> simp
    rw [e]
    exact isClosed_iInter fun n =>
      (isClosed_eq (by fun_prop) continuous_const).union (hB n).isClosed_compl
  have hA : MS (fun r : C => {q : Q | ∀ n, r n = true → (r, q) ∉ B n}) :=
    MS.of_closed hK measurable_id
  let s0 : St Dir :=
    { F := fun r => if Ess {q : Q | ∀ n, r n = true → (r, q) ∉ B n} D then
        {q : Q | ∀ n, r n = true → (r, q) ∉ B n} else Set.univ
      i := fun _ => i0
      ms := hA.ite (MS.const isClosed_univ) (hA.ess D)
      mi := measurable_const
      ess := fun r => by
        show Ess (if Ess {q : Q | ∀ n, r n = true → (r, q) ∉ B n} D then
          {q : Q | ∀ n, r n = true → (r, q) ∉ B n} else Set.univ) (Dir i0)
        rw [hi0]
        split_ifs with h
        · exact h
        · exact ess_univ.mono_dir (Set.subset_univ _) }
  obtain ⟨c, hc⟩ := exists_surjective_nat (ℕ × ℕ × Bool)
  have step : ∀ (n : ℕ) (s : St Dir), ∃ t : St Dir, (∀ r, t.F r ⊆ s.F r) ∧
      ∀ r s, r (c n).2.1 = (c n).2.2 → s (c n).2.1 = !(c n).2.2 →
        ∀ q ∈ t.F r, ∀ q' ∈ t.F s, ¬ BiUniq (R (c n).1) (r, q) (s, q') := fun n s =>
    conflict h0 h1 h2 s (hR _) _ _
  choose nx hn1 hn2 using step
  let S : ℕ → St Dir := fun n => Nat.rec s0 (fun j s => nx j s) n
  obtain ⟨x, hx, hxS⟩ := MS.select (MS.iInter fun n => (S n).ms) (fun r =>
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => (S n).F r)
      (fun n => hn1 n (S n) r) (fun n => ((S n).ess r).nonempty)
      ((S 0).ms.1 r).isCompact (fun n => (S n).ms.1 r))
  have hxS' : ∀ r n, x r ∈ (S n).F r := fun r => Set.mem_iInter.1 (hxS r)
  refine ⟨x, hx, ?_, ?_⟩
  · intro r hr
    have h : x r ∈ (if Ess {q : Q | ∀ n, r n = true → (r, q) ∉ B n} D then
        {q : Q | ∀ n, r n = true → (r, q) ∉ B n} else Set.univ) := hxS' r 0
    rw [if_pos hr] at h
    exact h
  · intro e r s hrs
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hrs
    obtain ⟨n, hn⟩ := hc (e, m, r m)
    have h := hn2 n (S n) r s
    rw [hn] at h
    refine h rfl ?_ _ (hxS' r (n + 1)) _ (hxS' s (n + 1))
    show s m = !(r m)
    revert hm
    cases r m <;> cases s m <;> simp

/-! ### T4 assembly -/

/-- relative zero-dimensionality of `Z`, with ambient open sets -/
def ZD (Z : Set P) : Prop := ∀ z ∈ Z, ∀ O : Set P, IsOpen O → z ∈ O →
      ∃ A A' : Set P, IsOpen A ∧ IsOpen A' ∧ z ∈ A ∧ Z ∩ A ⊆ O ∧ Z ⊆ A ∪ A' ∧ Z ∩ A ∩ A' = ∅

theorem continuous_dir (k : ℕ) : Continuous (fun x : P => ((x.2 k : unitInterval) : ℝ)) :=
  continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd)

/-- a relatively clopen partition of `Z` gives a separator -/
theorem sep_of_partition (Z U' V' : Set P) (k : ℕ) (hU : IsOpen U') (hV : IsOpen V')
    (hZ : Z ⊆ U' ∪ V') (hd : ∀ x ∈ Z, x ∈ U' → x ∈ V' → False)
    (h0 : ∀ x ∈ Z, x ∈ U' → ((x.2 k : unitInterval) : ℝ) ≤ 2/3)
    (h1 : ∀ x ∈ Z, x ∈ V' → (1/3 : ℝ) ≤ ((x.2 k : unitInterval) : ℝ)) :
    ∃ U V : Set P, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ {x : P | x.2 k = 0} ⊆ U ∧
      {x : P | x.2 k = 1} ⊆ V ∧ Z ⊆ U ∪ V := by
  have hc := continuous_dir k
  have c0 : IsClosed {x : P | x.2 k = 0} :=
    isClosed_eq ((continuous_apply k).comp continuous_snd) continuous_const
  have c1 : IsClosed {x : P | x.2 k = 1} :=
    isClosed_eq ((continuous_apply k).comp continuous_snd) continuous_const
  have a0 : closure (Z ∩ U') ⊆ {x : P | ((x.2 k : unitInterval) : ℝ) ≤ 2/3} ∩ V'ᶜ :=
    closure_minimal (fun x hx => ⟨h0 x hx.1 hx.2, fun hv => hd x hx.1 hx.2 hv⟩)
      ((isClosed_le hc continuous_const).inter hV.isClosed_compl)
  have a1 : closure (Z ∩ V') ⊆ {x : P | (1/3 : ℝ) ≤ ((x.2 k : unitInterval) : ℝ)} ∩ U'ᶜ :=
    closure_minimal (fun x hx => ⟨h1 x hx.1 hx.2, fun hv => hd x hx.1 hv hx.2⟩)
      ((isClosed_le continuous_const hc).inter hU.isClosed_compl)
  have key : SeparatedNhds ({x : P | x.2 k = 0} ∪ (Z ∩ U')) ({x : P | x.2 k = 1} ∪ (Z ∩ V')) := by
    rw [separatedNhds_iff_disjoint]
    apply CompletelyNormalSpace.completely_normal
    · rw [closure_union, c0.closure_eq, Set.disjoint_left]
      rintro x (hx | hx) (hy | hy)
      · simp only [mem_setOf_eq] at hx hy
        rw [hx] at hy
        exact zero_ne_one hy
      · have := h1 x hy.1 hy.2
        simp only [mem_setOf_eq] at hx
        rw [hx] at this
        norm_num at this
      · have := (a0 hx).1
        simp only [mem_setOf_eq] at hy this
        rw [hy] at this
        norm_num at this
      · exact (a0 hx).2 hy.2
    · rw [closure_union, c1.closure_eq, Set.disjoint_left]
      rintro x (hx | hx) (hy | hy)
      · simp only [mem_setOf_eq] at hx hy
        rw [hx] at hy
        exact zero_ne_one hy
      · have := (a1 hy).1
        simp only [mem_setOf_eq] at hx this
        rw [hx] at this
        norm_num at this
      · have := h0 x hx.1 hx.2
        simp only [mem_setOf_eq] at hy
        rw [hy] at this
        norm_num at this
      · exact (a1 hy).2 hx.2
  obtain ⟨U, V, oU, oV, sU, sV, dUV⟩ := key
  refine ⟨U, V, oU, oV, dUV, fun x hx => sU (Or.inl hx), fun x hx => sV (Or.inl hx), ?_⟩
  intro x hx
  rcases hZ hx with h | h
  · exact Or.inl (sU (Or.inr ⟨hx, h⟩))
  · exact Or.inr (sV (Or.inr ⟨hx, h⟩))

/-- zero-dimensional sets are avoided by a separator in every direction -/
theorem sep_of_zeroDim (Z : Set P) (hZ : ∀ z ∈ Z, ∀ O : Set P, IsOpen O → z ∈ O →
      ∃ A A' : Set P, IsOpen A ∧ IsOpen A' ∧ z ∈ A ∧ Z ∩ A ⊆ O ∧ Z ⊆ A ∪ A' ∧ Z ∩ A ∩ A' = ∅) (k : ℕ) :
    ∃ U V : Set P, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ {x : P | x.2 k = 0} ⊆ U ∧
      {x : P | x.2 k = 1} ⊆ V ∧ Z ⊆ U ∪ V := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z0, hz0⟩
  · exact sep_of_partition ∅ ∅ ∅ k isOpen_empty isOpen_empty (by simp) (by simp) (by simp) (by simp)
  have hc := continuous_dir k
  have h1 : ∀ z : Z, ∃ A A' : Set P, IsOpen A ∧ IsOpen A' ∧ (z : P) ∈ A ∧ Z ⊆ A ∪ A' ∧
      Z ∩ A ∩ A' = ∅ ∧ (Z ∩ A ⊆ {x : P | ((x.2 k : unitInterval) : ℝ) < 2/3} ∨
        Z ∩ A ⊆ {x : P | (1/3 : ℝ) < ((x.2 k : unitInterval) : ℝ)}) := by
    intro z
    rcases lt_or_ge (((z : P).2 k : unitInterval) : ℝ) (2/3) with h | h
    · obtain ⟨A, A', a, b, c, d, e, f⟩ := hZ z z.2 {x : P | ((x.2 k : unitInterval) : ℝ) < 2/3}
        (isOpen_lt hc continuous_const) h
      exact ⟨A, A', a, b, c, e, f, Or.inl d⟩
    · obtain ⟨A, A', a, b, c, d, e, f⟩ := hZ z z.2 {x : P | (1/3 : ℝ) < ((x.2 k : unitInterval) : ℝ)}
        (isOpen_lt continuous_const hc) (lt_of_lt_of_le (by norm_num) h)
      exact ⟨A, A', a, b, c, e, f, Or.inr d⟩
  choose A A' oA oA' mA cA dA tA using h1
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable A oA
  obtain ⟨f, hf⟩ := (hT.insert ⟨z0, hz0⟩).exists_eq_range (insert_nonempty _ _)
  have hcov : ∀ z ∈ Z, ∃ n, z ∈ A (f n) := by
    intro z hz
    have : z ∈ ⋃ i ∈ T, A i := by
      rw [hTU]; exact mem_iUnion.2 ⟨⟨z, hz⟩, mA _⟩
    simp only [mem_iUnion] at this
    obtain ⟨i, hi, hzi⟩ := this
    have : i ∈ range f := hf ▸ mem_insert_of_mem _ hi
    obtain ⟨n, rfl⟩ := this
    exact ⟨n, hzi⟩
  let G : ℕ → Set P := fun n => A (f n) ∩ ⋂ m ∈ Finset.range n, A' (f m)
  have oG : ∀ n, IsOpen (G n) := fun n =>
    (oA _).inter (isOpen_biInter_finset fun m _ => oA' _)
  have dG : ∀ x ∈ Z, ∀ m n, x ∈ G m → x ∈ G n → m = n := by
    have aux : ∀ x ∈ Z, ∀ m n, m < n → x ∈ G m → x ∈ G n → False := by
      intro x hx m n hmn hm hn
      have h2 : x ∈ A' (f m) := by
        have := hn.2
        simp only [mem_iInter] at this
        exact this m (Finset.mem_range.2 hmn)
      have : x ∈ Z ∩ A (f m) ∩ A' (f m) := ⟨⟨hx, hm.1⟩, h2⟩
      rw [dA] at this
      exact this
    intro x hx m n hm hn
    rcases lt_trichotomy m n with h | h | h
    · exact (aux x hx m n h hm hn).elim
    · exact h
    · exact (aux x hx n m h hn hm).elim
  let t : ℕ → Prop := fun n => Z ∩ A (f n) ⊆ {x : P | ((x.2 k : unitInterval) : ℝ) < 2/3}
  refine sep_of_partition Z (⋃ n, ⋃ (_ : t n), G n) (⋃ n, ⋃ (_ : ¬ t n), G n) k
    (isOpen_iUnion fun n => isOpen_iUnion fun _ => oG n)
    (isOpen_iUnion fun n => isOpen_iUnion fun _ => oG n) ?_ ?_ ?_ ?_
  · intro x hx
    have hx' := hcov x hx
    have hG : x ∈ G (Nat.find hx') := by
      refine ⟨Nat.find_spec hx', ?_⟩
      simp only [mem_iInter]
      intro m hm
      rcases cA (f m) hx with h | h
      · exact (Nat.find_min hx' (Finset.mem_range.1 hm) h).elim
      · exact h
    by_cases ht : t (Nat.find hx')
    · exact Or.inl (mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨ht, hG⟩⟩)
    · exact Or.inr (mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨ht, hG⟩⟩)
  · intro x hx h h'
    simp only [mem_iUnion] at h h'
    obtain ⟨m, tm, hm⟩ := h
    obtain ⟨n, tn, hn⟩ := h'
    exact tn (dG x hx m n hm hn ▸ tm)
  · intro x hx h
    simp only [mem_iUnion] at h
    obtain ⟨m, tm, hm⟩ := h
    exact le_of_lt (tm ⟨hx, hm.1⟩)
  · intro x hx h
    simp only [mem_iUnion] at h
    obtain ⟨m, tm, hm⟩ := h
    exact le_of_lt (((tA (f m)).resolve_left tm) ⟨hx, hm.1⟩)

theorem zd_singleton (p : P) : ZD {p} := by
  rintro z rfl O hO hz
  exact ⟨O, ∅, hO, isOpen_empty, hz, inter_subset_right, by simpa using hz, by simp⟩

/-- the partners in a zero-dimensional set form a zero-dimensional set -/
theorem zd_partner (N Z : Set P) (hN : ZD N) (Γ : Set (P × P)) (hΓ : IsClosed Γ)
    (hZ : ∀ u ∈ Z, ∃ v ∈ N, BiUniq Γ u v) : ZD Z := by
  have proj1 : ∀ K : Set P, IsClosed K → IsClosed {x : P | ∃ y ∈ K, (x, y) ∈ Γ} := by
    intro K hK
    have := isClosedMap_fst_of_compactSpace (X := P) (Y := P) _
      (hΓ.inter (hK.preimage continuous_snd))
    convert this using 1
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(x, y), ⟨h, hy⟩, rfl⟩
    · rintro ⟨⟨x', y⟩, ⟨h, hy⟩, rfl⟩
      exact ⟨y, hy, h⟩
  have proj2 : ∀ K : Set P, IsClosed K → IsClosed {y : P | ∃ x ∈ K, (x, y) ∈ Γ} := by
    intro K hK
    have := isClosedMap_snd_of_compactSpace (X := P) (Y := P) _
      (hΓ.inter (hK.preimage continuous_fst))
    convert this using 1
    ext y
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨(x, y), ⟨h, hx⟩, rfl⟩
    · rintro ⟨⟨x, y'⟩, ⟨h, hx⟩, rfl⟩
      exact ⟨x, hx, h⟩
  intro z hz O hO hzO
  obtain ⟨v, hv, hzv⟩ := hZ z hz
  obtain ⟨B, B', oB, oB', vB, sB, cB, dB⟩ := hN v hv {y : P | ∃ x ∈ Oᶜ, (x, y) ∈ Γ}ᶜ
    (proj2 _ hO.isClosed_compl).isOpen_compl (by
      rintro ⟨x, hx, h⟩
      exact hx (hzv.2.2 x h ▸ hzO))
  refine ⟨{x : P | ∃ y ∈ Bᶜ, (x, y) ∈ Γ}ᶜ, {x : P | ∃ y ∈ B'ᶜ, (x, y) ∈ Γ}ᶜ,
    (proj1 _ oB.isClosed_compl).isOpen_compl, (proj1 _ oB'.isClosed_compl).isOpen_compl, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, hy, h⟩
    exact hy (hzv.2.1 y h ▸ vB)
  · rintro u ⟨hu, hA⟩
    obtain ⟨w, hw, huw⟩ := hZ u hu
    have wB : w ∈ B := by
      by_contra h
      exact hA ⟨w, h, huw.1⟩
    by_contra h
    exact sB ⟨hw, wB⟩ ⟨u, h, huw.1⟩
  · intro u hu
    obtain ⟨w, hw, huw⟩ := hZ u hu
    rcases cB hw with h | h
    · left
      rintro ⟨y, hy, h'⟩
      exact hy (huw.2.1 y h' ▸ h)
    · right
      rintro ⟨y, hy, h'⟩
      exact hy (huw.2.1 y h' ▸ h)
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro u ⟨⟨hu, hA⟩, hA'⟩
    obtain ⟨w, hw, huw⟩ := hZ u hu
    have wB : w ∈ B := by
      by_contra h
      exact hA ⟨w, h, huw.1⟩
    have wB' : w ∈ B' := by
      by_contra h
      exact hA' ⟨w, h, huw.1⟩
    have : w ∈ N ∩ B ∩ B' := ⟨⟨hw, wB⟩, wB'⟩
    rw [dB] at this
    exact this

/-- sets that avoid a dense set of values in every coordinate are zero-dimensional -/
theorem zd_avoid (a : ℕ → unitInterval) (ha : ∀ s t : unitInterval, s < t → ∃ j, a j ∈ Ioo s t) :
    ZD {y : P | ∀ i j, y.2 i ≠ a j} := by
  intro z hz O hO hzO
  let N : Set P := {y : P | ∀ i j, y.2 i ≠ a j}
  let F : Filter P :=
    { sets := {O | ∃ A A' : Set P, IsOpen A ∧ IsOpen A' ∧ z ∈ A ∧ N ∩ A ⊆ O ∧ N ⊆ A ∪ A' ∧
        N ∩ A ∩ A' = ∅}
      univ_sets := ⟨univ, ∅, isOpen_univ, isOpen_empty, mem_univ _, subset_univ _, by simp, by simp⟩
      sets_of_superset := by
        rintro S T ⟨A, A', a, b, c, d, e, f⟩ hST
        exact ⟨A, A', a, b, c, d.trans hST, e, f⟩
      inter_sets := by
        rintro S T ⟨A, A', a, b, c, d, e, f⟩ ⟨B, B', a', b', c', d', e', f'⟩
        refine ⟨A ∩ B, A' ∪ B', a.inter a', b.union b', ⟨c, c'⟩, ?_, ?_, ?_⟩
        · rintro x ⟨hx, h1, h2⟩
          exact ⟨d ⟨hx, h1⟩, d' ⟨hx, h2⟩⟩
        · intro x hx
          rcases e hx with h | h
          · rcases e' hx with h' | h'
            · exact Or.inl ⟨h, h'⟩
            · exact Or.inr (Or.inr h')
          · exact Or.inr (Or.inl h)
        · rw [Set.eq_empty_iff_forall_notMem]
          rintro x ⟨⟨hx, h1, h2⟩, h | h⟩
          · exact (Set.eq_empty_iff_forall_notMem.1 f x) ⟨⟨hx, h1⟩, h⟩
          · exact (Set.eq_empty_iff_forall_notMem.1 f' x) ⟨⟨hx, h2⟩, h⟩ }
  have hF : F ≤ 𝓝 z := by
    have h1 : Filter.Tendsto (fun x : P => x.1) F (𝓝 z.1) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [nhds_discrete, Filter.tendsto_pure]
      have c1 : Continuous (fun x : P => x.1 i) := (continuous_apply i).comp continuous_fst
      have o : ∀ b : Bool, IsOpen {x : P | x.1 i = b} := fun b =>
        (isOpen_discrete ({b} : Set Bool)).preimage c1
      refine ⟨{x : P | x.1 i = z.1 i}, {x : P | x.1 i = !(z.1 i)}, o _, o _, rfl,
        inter_subset_right, ?_, ?_⟩
      · intro x _
        simp only [mem_union, mem_setOf_eq]
        cases x.1 i <;> cases z.1 i <;> simp
      · rw [Set.eq_empty_iff_forall_notMem]
        rintro x ⟨⟨_, h⟩, h'⟩
        simp only [mem_setOf_eq] at h h'
        rw [h] at h'
        cases h2 : z.1 i <;> simp [h2] at h'
    have h2 : Filter.Tendsto (fun x : P => x.2) F (𝓝 z.2) := by
      rw [tendsto_pi_nhds]
      intro i
      have ci : Continuous (fun x : P => x.2 i) := (continuous_apply i).comp continuous_snd
      rw [tendsto_order]
      constructor
      · intro s hs
        obtain ⟨j, hj⟩ := ha s _ hs
        refine ⟨{x : P | a j < x.2 i}, {x : P | x.2 i < a j}, isOpen_lt continuous_const ci,
          isOpen_lt ci continuous_const, hj.2, fun x hx => hj.1.trans hx.2, ?_, ?_⟩
        · intro x hx
          rcases lt_or_gt_of_ne (hx i j) with h | h
          · exact Or.inr h
          · exact Or.inl h
        · rw [Set.eq_empty_iff_forall_notMem]
          rintro x ⟨⟨_, h⟩, h'⟩
          exact lt_asymm (show a j < x.2 i from h) (show x.2 i < a j from h')
      · intro s hs
        obtain ⟨j, hj⟩ := ha _ s hs
        refine ⟨{x : P | x.2 i < a j}, {x : P | a j < x.2 i}, isOpen_lt ci continuous_const,
          isOpen_lt continuous_const ci, hj.1, fun x hx => lt_trans hx.2 hj.2, ?_, ?_⟩
        · intro x hx
          rcases lt_or_gt_of_ne (hx i j) with h | h
          · exact Or.inl h
          · exact Or.inr h
        · rw [Set.eq_empty_iff_forall_notMem]
          rintro x ⟨⟨_, h⟩, h'⟩
          exact lt_asymm (show x.2 i < a j from h) (show a j < x.2 i from h')
    have := h1.prodMk_nhds h2
    exact this
  exact hF (hO.mem_nhds hzO)

/-! relations -/
theorem graph_closure (M : Set P) (h : M ≃ₜ M) (u : M) :
    BiUniq (closure (range (fun w : M => ((w : P), ((h w : M) : P))))) u (h u) := by
  refine ⟨subset_closure ⟨u, rfl⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨s, hs, hl⟩ := mem_closure_iff_seq_limit.1 hy
    choose w hw using hs
    have e : s = fun n => ((w n : P), ((h (w n) : M) : P)) := funext fun n => (hw n).symm
    rw [e] at hl
    have l1 : Filter.Tendsto w Filter.atTop (𝓝 u) :=
      tendsto_subtype_rng.2 ((continuous_fst.tendsto _).comp hl)
    have l2 : Filter.Tendsto (fun n => ((h (w n) : M) : P)) Filter.atTop (𝓝 ((h u : M) : P)) :=
      tendsto_subtype_rng.1 ((h.continuous.tendsto u).comp l1)
    exact tendsto_nhds_unique ((continuous_snd.tendsto _).comp hl) l2
  · intro x hx
    obtain ⟨s, hs, hl⟩ := mem_closure_iff_seq_limit.1 hx
    choose w hw using hs
    have e : s = fun n => ((w n : P), ((h (w n) : M) : P)) := funext fun n => (hw n).symm
    rw [e] at hl
    have l1 : Filter.Tendsto (fun n => h (w n)) Filter.atTop (𝓝 (h u)) :=
      tendsto_subtype_rng.2 ((continuous_snd.tendsto _).comp hl)
    have l2 : Filter.Tendsto (fun n => ((h.symm (h (w n)) : M) : P)) Filter.atTop
        (𝓝 ((h.symm (h u) : M) : P)) :=
      tendsto_subtype_rng.1 ((h.symm.continuous.tendsto _).comp l1)
    simp only [Homeomorph.symm_apply_apply] at l2
    exact tendsto_nhds_unique ((continuous_fst.tendsto _).comp hl) l2

/-- local fixed point free homeomorphisms, as closed relations -/
theorem relations_of_sigma (X : Set P) (h : IsSigmaHomogeneous X) :
    ∃ (Γ : ℕ → Set (P × P)) (S : Set P), (∀ k, IsClosed (Γ k)) ∧ S.Countable ∧
      ∀ u ∈ X, u ∉ S → ∃ k, ∃ v ∈ X, v ≠ u ∧ BiUniq (Γ k) u v := by
  classical
  obtain ⟨M, rfl, hM⟩ := h
  have h1 : ∀ n, ∀ x : M n, ∃ g : M n ≃ₜ M n, (∃ x' : M n, x' ≠ x) → g x ≠ x := by
    intro n x
    by_cases hx : ∃ x' : M n, x' ≠ x
    · obtain ⟨x', hx'⟩ := hx
      obtain ⟨g, hg⟩ := hM n x x'
      exact ⟨g, fun _ => hg ▸ hx'⟩
    · exact ⟨Homeomorph.refl _, fun h => (hx h).elim⟩
  choose g hg using h1
  have h2 : ∀ n, ∃ T : Set (M n), T.Countable ∧
      ⋃ x ∈ T, {u : M n | g n x u ≠ u} = ⋃ x, {u : M n | g n x u ≠ u} := fun n =>
    TopologicalSpace.isOpen_iUnion_countable _ fun x =>
      isOpen_ne_fun (g n x).continuous continuous_id
  choose T hT hTU using h2
  let γ : (n : ℕ) → M n → Set (P × P) := fun n x =>
    closure (range (fun w : M n => ((w : P), ((g n x w : M n) : P))))
  have hcount : (insert ∅ (⋃ n, γ n '' T n)).Countable :=
    (countable_iUnion fun n => (hT n).image _).insert _
  obtain ⟨Γ, hΓ⟩ := hcount.exists_eq_range (insert_nonempty _ _)
  refine ⟨Γ, ⋃ n, ⋃ (_ : (M n).Subsingleton), M n, ?_, ?_, ?_⟩
  · intro k
    have : Γ k ∈ insert ∅ (⋃ n, γ n '' T n) := hΓ ▸ mem_range_self k
    rcases this with h | h
    · rw [h]; exact isClosed_empty
    · simp only [mem_iUnion] at h
      obtain ⟨n, x, _, hx⟩ := h
      rw [← hx]
      exact isClosed_closure
  · exact countable_iUnion fun n => countable_iUnion fun hs => hs.countable
  · intro u hu huS
    obtain ⟨n, hn⟩ := mem_iUnion.1 hu
    have hns : ¬ (M n).Subsingleton := fun hs =>
      huS (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hs, hn⟩⟩)
    have hex : ∃ x' : M n, x' ≠ ⟨u, hn⟩ := by
      by_contra hcon
      push_neg at hcon
      apply hns
      intro a ha b hb
      have h3 := congrArg Subtype.val (hcon ⟨a, ha⟩)
      have h4 := congrArg Subtype.val (hcon ⟨b, hb⟩)
      exact h3.trans h4.symm
    have hmem : (⟨u, hn⟩ : M n) ∈ ⋃ x ∈ T n, {u : M n | g n x u ≠ u} := by
      rw [hTU]
      exact mem_iUnion.2 ⟨⟨u, hn⟩, hg n _ hex⟩
    simp only [mem_iUnion] at hmem
    obtain ⟨x, hxT, hxu⟩ := hmem
    have : γ n x ∈ range Γ := by
      rw [← hΓ]
      exact mem_insert_of_mem _ (mem_iUnion.2 ⟨n, x, hxT, rfl⟩)
    obtain ⟨k, hk⟩ := this
    refine ⟨k, ((g n x ⟨u, hn⟩ : M n) : P), mem_iUnion.2 ⟨n, (g n x ⟨u, hn⟩).2⟩, ?_, ?_⟩
    · intro h
      exact hxu (Subtype.ext h)
    · rw [hk]
      exact graph_closure (M n) (g n x) ⟨u, hn⟩

/-! Cantor families of values -/
theorem exists_cantor_between (a b : unitInterval) (hab : a < b) :
    ∃ φ : C → unitInterval, Continuous φ ∧ Function.Injective φ ∧ ∀ c, φ c ∈ Ioo a b := by
  let f : C → ℝ := fun c => ((cantorSetHomeomorphNatToBool.symm c : cantorSet) : ℝ)
  have hf : Continuous f := continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous
  have hi : Function.Injective f :=
    Subtype.val_injective.comp cantorSetHomeomorphNatToBool.symm.injective
  have h01 : ∀ c, 0 ≤ f c ∧ f c ≤ 1 := fun c =>
    cantorSet_subset_unitInterval (cantorSetHomeomorphNatToBool.symm c).2
  have hab' : (0 : ℝ) < (b : ℝ) - a := sub_pos.2 hab
  have ha0 := a.2.1
  have hb1 := b.2.2
  have hlo : ∀ c, (a : ℝ) < a + (b - a) * ((1 + f c) / 3) := by
    intro c
    have := mul_pos hab' (show (0 : ℝ) < (1 + f c) / 3 by linarith [(h01 c).1])
    linarith
  have hhi : ∀ c, (a : ℝ) + (b - a) * ((1 + f c) / 3) < b := by
    intro c
    have := mul_lt_mul_of_pos_left (show (1 + f c) / 3 < 1 by linarith [(h01 c).2]) hab'
    linarith
  refine ⟨fun c => ⟨a + (b - a) * ((1 + f c) / 3), ha0.trans (hlo c).le, (hhi c).le.trans hb1⟩,
    ?_, ?_, fun c => ⟨hlo c, hhi c⟩⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · intro c d hcd
    have h := congrArg Subtype.val hcd
    simp only at h
    apply hi
    have h2 := mul_left_cancel₀ hab'.ne' (add_left_cancel h)
    linarith

theorem exists_psi : ∃ ψ : ℕ → C → unitInterval, (∀ j, Continuous (ψ j)) ∧
    (∀ j, Function.Injective (ψ j)) ∧ ∀ a b : unitInterval, a < b → ∃ j, ∀ c, ψ j c ∈ Ioo a b := by
  have h : ∀ j : ℕ, ∃ φ : C → unitInterval, Continuous φ ∧ Function.Injective φ ∧
      (TopologicalSpace.denseSeq unitInterval j.unpair.1 <
        TopologicalSpace.denseSeq unitInterval j.unpair.2 →
        ∀ c, φ c ∈ Ioo (TopologicalSpace.denseSeq unitInterval j.unpair.1)
          (TopologicalSpace.denseSeq unitInterval j.unpair.2)) := by
    intro j
    by_cases hj : TopologicalSpace.denseSeq unitInterval j.unpair.1 <
        TopologicalSpace.denseSeq unitInterval j.unpair.2
    · obtain ⟨φ, a, b, c⟩ := exists_cantor_between _ _ hj
      exact ⟨φ, a, b, fun _ => c⟩
    · obtain ⟨φ, a, b, c⟩ := exists_cantor_between 0 1 zero_lt_one
      exact ⟨φ, a, b, fun h => (hj h).elim⟩
  choose ψ h1 h2 h3 using h
  refine ⟨ψ, h1, h2, fun a b hab => ?_⟩
  have hd := TopologicalSpace.denseRange_denseSeq unitInterval
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hd.exists_between hab
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hd.exists_between hm.2
  refine ⟨Nat.pair m n, fun c => ?_⟩
  have := h3 (Nat.pair m n) (by simpa using hn.1) c
  simp only [Nat.unpair_pair] at this
  exact ⟨hm.1.trans this.1, this.2.trans hn.2⟩

/-- enumerated countable basis -/
theorem exists_basis_seq (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y] :
    ∃ B : ℕ → Set Y, (∀ n, IsOpen (B n)) ∧ ∀ O : Set Y, IsOpen O → ∀ x ∈ O, ∃ n, x ∈ B n ∧ B n ⊆ O := by
  obtain ⟨b, hb, _, hB⟩ := TopologicalSpace.exists_countable_basis Y
  obtain ⟨B, hBr⟩ := (hb.insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨B, fun n => ?_, fun O hO x hx => ?_⟩
  · have : B n ∈ insert ∅ b := hBr ▸ mem_range_self n
    rcases this with h | h
    · rw [h]; exact isOpen_empty
    · exact hB.isOpen h
  · obtain ⟨v, hv, hxv, hvO⟩ := hB.exists_subset_of_mem_open hx hO
    have : v ∈ range B := hBr ▸ mem_insert_of_mem _ hv
    obtain ⟨n, rfl⟩ := this
    exact ⟨n, hxv, hvO⟩

/-- the coded closed relations -/
theorem isClosed_coded (B' : ℕ → Set (P × P)) (hB' : ∀ n, IsOpen (B' n)) (f g : C → unitInterval)
    (hf : Continuous f) (hg : Continuous g) (k i i' : ℕ) :
    IsClosed {z : P × P | ∃ c : C, z.1.2 i = f c ∧ z.2.2 i' = g c ∧
      ∀ n, c (Nat.pair k n) = true → z ∉ B' n} := by
  have h : IsClosed {w : C × (P × P) | w.2.1.2 i = f w.1 ∧ w.2.2.2 i' = g w.1 ∧
      ∀ n, w.1 (Nat.pair k n) = true → w.2 ∉ B' n} := by
    refine IsClosed.and (isClosed_eq (by fun_prop) (by fun_prop))
      (IsClosed.and (isClosed_eq (by fun_prop) (by fun_prop)) ?_)
    rw [setOf_forall]
    refine isClosed_iInter fun n => ?_
    have e : {w : C × (P × P) | w.1 (Nat.pair k n) = true → w.2 ∉ B' n} =
        {w : C × (P × P) | w.1 (Nat.pair k n) = false} ∪ {w : C × (P × P) | w.2 ∈ B' n}ᶜ := by
      ext w
      simp only [mem_setOf_eq, mem_union, mem_compl_iff]
      cases w.1 (Nat.pair k n) <;> simp
    rw [e]
    exact (isClosed_eq (by fun_prop) continuous_const).union
      ((hB' n).preimage continuous_snd).isClosed_compl
  have := isClosedMap_snd_of_compactSpace (X := C) (Y := P × P) _ h
  convert this using 1
  ext z
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨(c, z), hc, rfl⟩
  · rintro ⟨⟨c, z'⟩, hc, rfl⟩
    exact ⟨c, hc⟩

theorem not_sigma : ∃ X : Set P, MeasureTheory.AnalyticSet X ∧ ¬ IsSigmaHomogeneous X := by
  classical
  obtain ⟨ψ, ψc, ψi, ψd⟩ := exists_psi
  obtain ⟨B, oB, bB⟩ := exists_basis_seq P
  obtain ⟨B', oB', bB'⟩ := exists_basis_seq (P × P)
  let R : ℕ → Set (P × P) := fun e =>
    {z : P × P | ∃ c : C, z.1.2 e.unpair.2.unpair.1 = ψ e.unpair.2.unpair.2.unpair.1 c ∧
      z.2.2 e.unpair.2.unpair.2.unpair.2.unpair.1 = ψ e.unpair.2.unpair.2.unpair.2.unpair.2 c ∧
      ∀ n, c (Nat.pair e.unpair.1 n) = true → z ∉ B' n}
  have hR : ∀ e, IsClosed (R e) := fun e => isClosed_coded B' oB' _ _ (ψc _) (ψc _) _ _ _
  let D : Set ℕ := range (fun m : ℕ => 2 * m + 1)
  have hD : D.Infinite := infinite_range_of_injective (fun a b h => by simpa using h)
  obtain ⟨x, xm, xB, xR⟩ := construction R hR B oB D hD
  refine ⟨{p : P | p.2 = x p.1}, ?_, ?_⟩
  · have : MeasurableSet {p : P | p.2 = x p.1} := by
      have hd : MeasurableSet (diagonal Q) := isClosed_diagonal.measurableSet
      exact (measurable_snd.prodMk (xm.comp measurable_fst)) hd
    exact this.analyticSet
  intro hX
  obtain ⟨Γ, S, cΓ, cS, hΓ⟩ := relations_of_sigma _ hX
  let c : C := fun m => decide (Disjoint (B' m.unpair.2) (Γ m.unpair.1))
  have hc : ∀ k z, (∀ n, c (Nat.pair k n) = true → z ∉ B' n) ↔ z ∈ Γ k := by
    intro k z
    simp only [c, Nat.unpair_pair, decide_eq_true_eq]
    constructor
    · intro h
      by_contra hz
      obtain ⟨n, hzn, hn⟩ := bB' _ (cΓ k).isOpen_compl z hz
      exact h n (disjoint_left.2 fun a ha => hn ha) hzn
    · intro hz n hn hzn
      exact disjoint_left.1 hn hzn hz
  let N : Set P := {y : P | ∀ i j, y.2 i ≠ ψ j c}
  have zN : ZD N := zd_avoid (fun j => ψ j c) fun s t hst => by
    obtain ⟨j, hj⟩ := ψd s t hst
    exact ⟨j, hj c⟩
  let Zk : ℕ → Set P := fun k => {u | ∃ v ∈ N, BiUniq (Γ k) u v}
  have zZ : ∀ k, ZD (Zk k) := fun k => zd_partner N _ zN (Γ k) (cΓ k) fun u hu => hu
  have hcount : (insert N (range Zk ∪ (fun p : P => ({p} : Set P)) '' S)).Countable :=
    ((countable_range _).union (cS.image _)).insert _
  obtain ⟨Z, hZr⟩ := hcount.exists_eq_range (insert_nonempty _ _)
  have zdZ : ∀ m, ZD (Z m) := by
    intro m
    have : Z m ∈ insert N (range Zk ∪ (fun p : P => ({p} : Set P)) '' S) := hZr ▸ mem_range_self m
    rcases this with h | ⟨k, h⟩ | ⟨p, _, h⟩
    · rw [h]; exact zN
    · rw [← h]; exact zZ k
    · rw [← h]; exact zd_singleton p
  have hsep := fun m => sep_of_zeroDim (Z m) (zdZ m) (2 * m)
  choose U V oU oV dUV fU fV cUV using hsep
  let r : C := fun n => decide (B n ⊆ ⋃ m, (U m ∪ V m))
  have hr : ∀ n, r n = true ↔ B n ⊆ ⋃ m, (U m ∪ V m) := fun n => by simp [r]
  have hEss : Ess {q | ∀ n, r n = true → (r, q) ∉ B n} D := by
    intro U' V' hUV
    have hcr : Continuous (fun q : Q => ((r, q) : P)) := by fun_prop
    obtain ⟨q, _, hq⟩ := ess_univ
      (fun k => if k % 2 = 0 then {q | (r, q) ∈ U (k / 2)} else U' k)
      (fun k => if k % 2 = 0 then {q | (r, q) ∈ V (k / 2)} else V' k) (by
        intro k _
        by_cases hk : k % 2 = 0
        · simp only [hk, if_true]
          have e : 2 * (k / 2) = k := by omega
          refine ⟨(oU _).preimage hcr, (oV _).preimage hcr, ?_, ?_, ?_⟩
          · exact disjoint_left.2 fun q h h' => disjoint_left.1 (dUV _) h h'
          · intro q hq
            apply fU (k / 2)
            rw [mem_setOf_eq, e]
            exact hq
          · intro q hq
            apply fV (k / 2)
            rw [mem_setOf_eq, e]
            exact hq
        · simp only [hk, if_false]
          exact hUV k ⟨k / 2, by simp only; omega⟩)
    refine ⟨q, ?_, ?_⟩
    · intro n hn hqn
      obtain ⟨m, hm⟩ := mem_iUnion.1 ((hr n).1 hn hqn)
      have h2 := hq (2 * m) (mem_univ _)
      have e1 : 2 * m % 2 = 0 := by omega
      have e2 : 2 * m / 2 = m := by omega
      simp only [e1, e2, if_true] at h2
      rcases hm with hm | hm
      · exact h2.1 hm
      · exact h2.2 hm
    · rintro k ⟨m, rfl⟩
      have h2 := hq (2 * m + 1) (mem_univ _)
      have e1 : ¬ (2 * m + 1) % 2 = 0 := by omega
      simp only [e1, if_false] at h2
      exact h2
  have hav : ((r, x r) : P) ∉ ⋃ m, (U m ∪ V m) := by
    intro h
    obtain ⟨n, hn, hn'⟩ := bB _ (isOpen_iUnion fun m => (oU m).union (oV m)) _ h
    exact xB r hEss n ((hr n).2 hn') hn
  have hnot : ∀ A ∈ insert N (range Zk ∪ (fun p : P => ({p} : Set P)) '' S), ((r, x r) : P) ∉ A := by
    intro A hA h
    rw [hZr] at hA
    obtain ⟨m, rfl⟩ := hA
    exact hav (mem_iUnion.2 ⟨m, cUV m h⟩)
  have huS : ((r, x r) : P) ∉ S := fun h =>
    hnot {(r, x r)} (Or.inr (Or.inr ⟨_, h, rfl⟩)) rfl
  obtain ⟨k, v, hvX, hvne, hbi⟩ := hΓ (r, x r) rfl huS
  have huN : ((r, x r) : P) ∉ N := hnot N (Or.inl rfl)
  have hvN : v ∉ N := fun h => hnot (Zk k) (Or.inr (Or.inl ⟨k, rfl⟩)) ⟨v, h, hbi⟩
  obtain ⟨s, y⟩ := v
  have hy : y = x s := hvX
  subst hy
  simp only [N, mem_setOf_eq, not_forall, not_not] at huN hvN
  obtain ⟨i, j, hij⟩ := huN
  obtain ⟨i', j', hij'⟩ := hvN
  have hrs : r ≠ s := by
    rintro rfl
    exact hvne rfl
  apply xR (Nat.pair k (Nat.pair i (Nat.pair j (Nat.pair i' j')))) r s hrs
  have hRm : ∀ z : P × P, z ∈ R (Nat.pair k (Nat.pair i (Nat.pair j (Nat.pair i' j')))) ↔
      ∃ c : C, z.1.2 i = ψ j c ∧ z.2.2 i' = ψ j' c ∧ ∀ n, c (Nat.pair k n) = true → z ∉ B' n := by
    intro z
    simp only [R, Nat.unpair_pair, mem_setOf_eq]
  refine ⟨(hRm _).2 ⟨c, hij, hij', (hc k _).2 hbi.1⟩, ?_, ?_⟩
  · intro y' hy'
    obtain ⟨c', h1, _, h3⟩ := (hRm _).1 hy'
    have : c' = c := ψi j (h1.symm.trans hij)
    subst this
    exact hbi.2.1 y' ((hc k _).1 h3)
  · intro x' hx'
    obtain ⟨c', _, h2, h3⟩ := (hRm _).1 hx'
    have : c' = c := ψi j' (h2.symm.trans hij')
    subst this
    exact hbi.2.2 x' ((hc k _).1 h3)

end SH

/-- A Borel subset of the Polish space `(ℕ → Bool) × (ℕ → unitInterval)` that is not σ-homogeneous. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_14378.main) := by
  intro h
  obtain ⟨X, hX, hn⟩ := SH.not_sigma
  exact hn (h SH.P X hX)

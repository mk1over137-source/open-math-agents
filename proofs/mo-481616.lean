import OMAStatements.S_mo_481616

-- Credit: @mk1over137-source
-- Infinitude proofs as transformations of finite refutations.
-- No comparison of proof syntax is used.

noncomputable section
open scoped Classical

namespace OMA.S_mo_481616

theorem classify (p : Rule) (hp : Sound p) (hu : Uniform p) :
    Same p direct ↔ LocalAtChallenge p := by
  constructor
  · intro hd X w v hw hv s h
    rw [hd X w hw s, hd X v hv s]
    exact h
  intro hl X w hw s
  change p X w s = w s
  by_contra h
  -- Swap the putatively different output with a second unused element.
  let y := p X w s
  let z := w (insert y (insert (w s) s))
  have hy : y ∉ s := hp X w hw s
  have hz : z ≠ y ∧ z ≠ w s ∧ z ∉ s := by
    simpa only [Finset.mem_insert, not_or] using hw (insert y (insert (w s) s))
  let e := Equiv.swap y z
  have fix : s.map e.toEmbedding = s := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_map])
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    have huy : u ≠ y := fun he => hy (he ▸ hu)
    have huz : u ≠ z := fun he => hz.2.2 (he ▸ hu)
    change Equiv.swap y z u ∈ s
    rwa [Equiv.swap_apply_of_ne_of_ne huy huz]
  -- The renamed oracle gives the same answer on this particular challenge.
  let v : Oracle X := fun t => e (w (t.map e.symm.toEmbedding))
  have hv : Fresh v := by
    intro t ht
    apply hw (t.map e.symm.toEmbedding)
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
    exact ht
  have rename (t : Finset X) : e (w t) = v (t.map e.toEmbedding) := by
    have undo : (t.map e.toEmbedding).map e.symm.toEmbedding = t := by
      ext a
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
    change e (w t) = e (w ((t.map e.toEmbedding).map e.symm.toEmbedding))
    rw [undo]
  have agree := rename s
  have fixes_answer : e (w s) = w s := Equiv.swap_apply_of_ne_of_ne (Ne.symm h) hz.2.1.symm
  rw [fix, fixes_answer] at agree
  -- Uniformity moves the output, whereas locality fixes it.
  have moved := hu X X e w v hw hv rename s
  rw [fix, ← hl X w v hw hv s agree] at moved
  change Equiv.swap y z y = y at moved
  rw [Equiv.swap_apply_left] at moved
  exact hz.1 moved

-- A stage with k steps left has already collected exactly card s - k witnesses.
theorem seek_fresh {X : Type} (w : Oracle X) (hw : Fresh w) (s t : Finset X)
    (k : ℕ) (sub : t ⊆ s) (sz : k + t.card = s.card) : seek w s t k ∉ s := by
  induction k generalizing t with
  | zero =>
    have eq : t = s := Finset.eq_of_subset_of_card_le sub (by omega)
    subst t
    exact hw s
  | succ k ih =>
    rw [seek]
    split
    next h =>
      apply ih _ (Finset.insert_subset h sub)
      rw [Finset.card_insert_of_notMem (hw t)]
      omega
    next h => exact h

theorem seek_map {X Y : Type} (e : X ≃ Y) (w : Oracle X) (v : Oracle Y)
    (h : ∀ s, e (w s) = v (s.map e.toEmbedding)) (s t : Finset X) (k : ℕ) :
    e (seek w s t k) = seek v (s.map e.toEmbedding) (t.map e.toEmbedding) k := by
  induction k generalizing t with
  | zero => exact h t
  | succ k ih =>
    have mem : e (w t) ∈ s.map e.toEmbedding ↔ w t ∈ s := by
      exact Finset.mem_map' e.toEmbedding
    rw [seek, seek, ← h t, if_congr mem rfl rfl]
    split
    next _ =>
      have eq := ih (insert (w t) t)
      rw [Finset.map_insert] at eq
      exact eq
    next _ => rfl

-- Starting from the empty set with a larger challenge reproduces
-- every witnessed prefix. The same prefix then determines the next move.
def witnessed {X : Type} (w : Oracle X) (t : Finset X) : Prop :=
  ∀ (s : Finset X) (k : ℕ), t ⊆ s →
    seek w s ∅ (k + t.card) = seek w s t k

theorem witnessed_next {X : Type} (w : Oracle X) (hw : Fresh w)
    (t : Finset X) (ht : witnessed w t) : witnessed w (insert (w t) t) := by
  intro s k sub
  have h := Finset.insert_subset_iff.mp sub
  rw [Finset.card_insert_of_notMem (hw t),
    show k + (t.card + 1) = (k + 1) + t.card by omega,
    ht s (k + 1) h.2, seek, if_pos h.1]

theorem seek_twice {X : Type} (w : Oracle X) (hw : Fresh w)
    (s t : Finset X) (k : ℕ) (ht : witnessed w t) :
    seek (byStages X w) s t k = seek w s t k := by
  have eq (u : Finset X) (hu : witnessed w u) : byStages X w u = w u := by
    simpa only [byStages, zero_add, seek] using hu u 0 (Finset.Subset.refl u)
  induction k generalizing t with
  | zero => exact eq t ht
  | succ k ih =>
    rw [seek, seek, eq t ht]
    split
    next _ => exact ih _ (witnessed_next w hw t ht)
    next _ => rfl

theorem stages : Sound byStages ∧ Uniform byStages ∧ Same (compose byStages byStages) byStages := by
  refine ⟨?_, ?_, ?_⟩
  · intro X w hw s
    exact seek_fresh w hw s ∅ s.card (Finset.empty_subset _) (by simp)
  · intro X Y e w v _ _ h s
    simpa only [byStages, Finset.map_empty, Finset.card_map] using seek_map e w v h s ∅ s.card
  · intro X w hw s
    apply seek_twice w hw s ∅ s.card
    intro u k _
    simp

-- The Euclid witness on the whole challenge need not coincide with the
-- first member of the Euclid sequence outside that challenge.
theorem primes : ∃ w : Oracle Primes, Euclid w ∧ Fresh w ∧
    ∃ s : Finset Primes, s.image Subtype.val = {2, 5} ∧ (direct Primes w s).val = 11 ∧
      (byStages Primes w s).val = 3 := by
  let w : Oracle Primes := fun s =>
    ⟨Nat.minFac ((∏ p ∈ s, p.val) + 1), Nat.minFac_prime (by
      have h : 0 < ∏ p ∈ s, p.val := Finset.prod_pos fun p _ => p.property.pos
      omega)⟩
  have hw : Euclid w := fun _ => rfl
  refine ⟨w, hw, ?_, ?_⟩
  · intro s h
    have hprod : (w s).val ∣ ∏ p ∈ s, p.val := Finset.dvd_prod_of_mem (fun p => p.val) h
    have hnext : (w s).val ∣ (∏ p ∈ s, p.val) + 1 := Nat.minFac_dvd _
    exact (w s).property.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hprod).mp hnext))
  · let two : Primes := ⟨2, Nat.prime_two⟩
    let three : Primes := ⟨3, Nat.prime_three⟩
    let five : Primes := ⟨5, by norm_num⟩
    have h25 : two ≠ five := by decide
    have h2 : w ∅ = two := by
      apply Subtype.ext
      rw [hw, Finset.prod_empty]
      rfl
    have h3 : w {two} = three := by
      apply Subtype.ext
      rw [hw, Finset.prod_singleton]
      exact Nat.prime_three.minFac_eq
    have hn : two ∉ ({five} : Finset Primes) := by simp [h25]
    have h3n : three ∉ ({two, five} : Finset Primes) := by
      simp [show three ≠ two by decide, show three ≠ five by decide]
    refine ⟨{two, five}, ?_, ?_, ?_⟩
    · simp [two, five]
    · unfold direct
      rw [hw, Finset.prod_insert hn, Finset.prod_singleton]
      exact (show Nat.Prime 11 by norm_num).minFac_eq
    · unfold byStages
      rw [Finset.card_insert_of_notMem hn, Finset.card_singleton, seek, h2,
        if_pos (Finset.mem_insert_self _ _),
        @Finset.insert_empty Primes (fun a b => Classical.propDecidable (a = b)), seek, h3, if_neg h3n]

theorem fresh_iff (X : Type) : Infinite X ↔ ∃ w : Oracle X, Fresh w := by
  constructor
  · intro h
    choose w hw using fun s : Finset X => Infinite.exists_notMem_finset s
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    constructor
    intro h
    let _ := Fintype.ofFinite X
    exact hw Finset.univ (Finset.mem_univ _)

theorem laws : SubstitutionLaws := by
  have refl (p : Rule) : Same p p := fun _ _ _ _ => rfl
  refine ⟨⟨refl, ?_, ?_⟩, fun _ _ hw => hw, ?_, ?_, ?_,
    fun p => ⟨refl p, refl p⟩, fun p q r => refl (compose p (compose q r))⟩
  · exact fun {_ _} hp X w hw s => (hp X w hw s).symm
  · exact fun {_ _ _} hp hq X w hw s => (hp X w hw s).trans (hq X w hw s)
  · exact fun _ _ _ _ _ _ _ h => h
  · intro p q hp up hq uq
    refine ⟨fun X w hw => hp X _ (hq X w hw), ?_⟩
    intro X Y e w v hw hv h
    exact up X Y e (q X w) (q Y v) (hq X w hw) (hq Y v hv) (uq X Y e w v hw hv h)
  · intro p p' q q' hp hq hs X w hw s
    have e : q X w = q' X w := funext (hq X w hw)
    exact (hp X (q X w) (hs X w hw) s).trans (congrArg (fun u => p' X u s) e)

theorem samples (X : Type) (w : Oracle X) (hw : Fresh w) (s : Finset X) :
    (∀ n, (sample w n).card = n) ∧
    ∃ k ≤ s.card, sample w k ⊆ s ∧
      byStages X w s = w (sample w k) ∧ w (sample w k) ∉ s := by
  have size (n : ℕ) : (sample w n).card = n := by
    induction n with
    | zero => simp [sample]
    | succ n ih => rw [sample, Finset.card_insert_of_notMem (hw _), ih]
  refine ⟨size, ?_⟩
  have aux (n i : ℕ) (hi : n + i = s.card) (hs : sample w i ⊆ s) :
      ∃ k ≤ s.card, sample w k ⊆ s ∧
        seek w s (sample w i) n = w (sample w k) ∧ w (sample w k) ∉ s := by
    induction n generalizing i with
    | zero =>
      refine ⟨i, by omega, hs, rfl, ?_⟩
      have he : sample w i = s := Finset.eq_of_subset_of_card_le hs (by rw [size]; omega)
      rw [he]
      exact hw _
    | succ n ih =>
      rw [seek]
      split
      next h => exact ih (i + 1) (by omega) (Finset.insert_subset h hs)
      next h => exact ⟨i, by omega, hs, rfl, h⟩
  exact aux s.card 0 rfl (Finset.empty_subset _)

theorem time_oracle (P : ℕ → Prop) (m : ℕ) (h : AlwaysEventually P m) :
    ∃ w : Oracle (Times P m), Later w := by
  have pick (s : Finset (Times P m)) :
      ∃ u : Times P m, ∀ t ∈ s, t.val < u.val := by
    let b := s.sup (fun t => t.val + 1)
    obtain ⟨n, hn, hp⟩ := h (max m b) (le_max_left _ _)
    refine ⟨⟨n, (le_max_left _ _).trans hn, hp⟩, ?_⟩
    intro t ht
    have hb : t.val + 1 ≤ b := Finset.le_sup (f := fun t => t.val + 1) ht
    exact hb.trans ((le_max_right _ _).trans hn)
  choose w hw using pick
  exact ⟨w, hw⟩

theorem temporal_test {P : ℕ → Prop} {m : ℕ} (w : Oracle (Times P m)) (h : Later w) :
    Fresh w ∧ ∃ s : Finset (Times P m), s.card = 1 ∧
      (byStages _ w s).val < (direct _ w s).val := by
  refine ⟨fun s hs => (lt_irrefl _) (h s _ hs), ?_⟩
  let a := w ∅
  let b := w {a}
  have hab : a.val < b.val := h {a} _ (Finset.mem_singleton_self _)
  have ha : w ∅ ∉ ({b} : Finset (Times P m)) :=
    fun he => hab.ne (congrArg Subtype.val (Finset.mem_singleton.mp he))
  refine ⟨{b}, Finset.card_singleton _, ?_⟩
  rw [byStages, Finset.card_singleton, seek, if_neg ha]
  exact hab.trans (h {b} _ (Finset.mem_singleton_self _))

theorem temporal (P : ℕ → Prop) (m : ℕ) :
    AlwaysEventually P m ↔ Set.Infinite {t : ℕ | m ≤ t ∧ P t} := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := time_oracle P m h
    exact Set.infinite_coe_iff.mp ((fresh_iff (Times P m)).mpr ⟨w, (temporal_test w hw).1⟩)
  · intro h k _
    obtain ⟨n, hn, hk⟩ := h.exists_gt k
    exact ⟨n, hk.le, hn.2⟩

-- Every expression has one of two possible behaviors. The collapse of
-- nested enumerations follows from the witnessed-prefix argument above.
theorem normal (d : Derivation) : Sound (interpret d) ∧ Uniform (interpret d) ∧
    (Same (interpret d) direct ∨ Same (interpret d) byStages) := by
  obtain ⟨eqv, sd, ud, closed, congr, units, _⟩ := laws
  induction d with
  | refute => exact ⟨sd, ud, Or.inl (eqv.refl _)⟩
  | enumerate => exact ⟨stages.1, stages.2.1, Or.inr (eqv.refl _)⟩
  | subst a b ia ib =>
    obtain ⟨sa, ua, ha⟩ := ia
    obtain ⟨sb, ub, hb⟩ := ib
    obtain ⟨sc, uc⟩ := closed _ _ sa ua sb ub
    refine ⟨sc, uc, ?_⟩
    rw [interpret]
    rcases ha with ha | ha
    · have e := eqv.trans (congr _ _ _ _ ha (eqv.refl _) sb) (units _).1
      exact hb.imp (eqv.trans e) (eqv.trans e)
    · right
      rcases hb with hb | hb
      · exact eqv.trans (congr _ _ _ _ ha hb sb) (units _).2
      · exact eqv.trans (congr _ _ _ _ ha hb sb) stages.2.2

theorem complete {X : Type} {w : Oracle X} (hw : Fresh w) (s : Finset X)
    (diff : byStages X w s ≠ direct X w s) : CompleteTest w s := by
  intro d e
  refine ⟨fun h => h X w hw s, ?_⟩
  intro h
  have eqv := laws.1
  rcases (normal d).2.2 with hd | hd <;> rcases (normal e).2.2 with he | he
  · exact eqv.trans hd (eqv.symm he)
  · rw [hd X w hw, he X w hw] at h
    exact (diff h.symm).elim
  · rw [hd X w hw, he X w hw] at h
    exact (diff h).elim
  · exact eqv.trans hd (eqv.symm he)

end OMA.S_mo_481616

open OMA.S_mo_481616

theorem OMA.solution : type_of% @OMA.S_mo_481616.main := by
  obtain ⟨w, he, hw, s, hpair, hd, hs⟩ := primes
  have diff : byStages Primes w s ≠ direct Primes w s := by
    intro eq
    have bad : (3 : ℕ) = 11 :=
      hs.symm.trans ((congrArg Subtype.val eq).trans hd)
    exact (by decide : (3 : ℕ) ≠ 11) bad
  refine ⟨fresh_iff, laws, classify, stages, samples, fun eq => diff (eq Primes w hw s),
    normal, ⟨?_, w, he, hw, s, hpair, hd, hs, complete hw s diff⟩, ?_⟩
  · exact Set.infinite_coe_iff.mp ((fresh_iff Primes).mpr ⟨w, hw⟩)
  · intro P m
    refine ⟨temporal P m, fun h => ⟨time_oracle P m h, ?_⟩⟩
    intro v hv
    obtain ⟨fresh, t, ht, hlt⟩ := temporal_test v hv
    exact ⟨fresh, t, ht, hlt, complete fresh t (fun eq => hlt.ne (congrArg Subtype.val eq))⟩

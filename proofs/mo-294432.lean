import OMAStatements.S_mo_294432

/-!
The finite obstruction theorem for size promises, MathOverflow 294432.

There are two different finiteness arguments. Cutting a box below one
missing size gives a finite cover of a downset, by well-founded descent.
Dickson's lemma gives finitely many minimal *hard* boxes. For an enumerable
promise, a dovetailed search finds permitted padding on every input in
its downset. This is exactly where effectiveness of the promise is used.
-/

namespace OMA.S_mo_294432
private theorem mask_prim : Primrec mask := by
  have zeroTest : Primrec (fun n : ℕ => decide (n = 0)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide
  exact (zeroTest.comp Primrec.fst).pair (zeroTest.comp (Primrec.fst.comp Primrec.snd))

theorem mask_comp : Computable mask := mask_prim.to_comp

private theorem below_prim : PrimrecRel below := by
  have le2 : PrimrecRel ((· ≤ ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).and
      (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  have le3 : PrimrecRel ((· ≤ ·) : Size → Size → Prop) :=
    (Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).and
      (le2.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.eq.comp (mask_prim.comp Primrec.fst) (mask_prim.comp Primrec.snd)).and le3

open Encodable Denumerable Nat.Partrec.Code in
/-- Search pairs of a target size and a time budget, so a nonterminating
    membership test for one size cannot block any other candidate. -/
theorem find_padding {T : Set Size} (hT : REPred (fun s => s ∈ T)) :
    ∃ f : Size →. Size, Partrec f ∧ ∀ s ∈ down T, ∃ t ∈ T, below s t ∧ t ∈ f s := by
  unfold REPred Partrec at hT
  obtain ⟨c, hc⟩ := exists_code.mp hT
  have cert (t : Size) : t ∈ T ↔ ∃ k, evaln k c (encode t) = some (encode ()) := by
    change t ∈ T ↔ ∃ k, encode () ∈ evaln k c (encode t)
    rw [← evaln_complete, hc]
    simp only [encodek, Part.coe_some, Part.bind_some, Part.mem_map_iff, Part.mem_assert_iff]
    exact ⟨fun h => ⟨(), ⟨h, by simp⟩, trivial⟩, fun ⟨_, ⟨h, _⟩, _⟩ => h⟩
  let pairAt := ofNat (Size × ℕ)
  let : DecidableRel below := fun s t => by unfold below; infer_instance
  let test (s : Size) (n : ℕ) :=
    if below s (pairAt n).1 ∧ evaln (pairAt n).2 c (encode (pairAt n).1) = some (encode ())
    then some (pairAt n).1 else none
  have ht : Computable₂ test := by
    have pp : Primrec (fun p : Size × ℕ => pairAt p.2) :=
      (Primrec.ofNat _).comp Primrec.snd
    have pe := Primrec.fst.comp pp
    have run := primrec_evaln.comp (((Primrec.snd.comp pp).pair (Primrec.const c)).pair
      (Primrec.encode.comp pe))
    exact (Primrec.ite ((below_prim.comp Primrec.fst pe).and
      (Primrec.eq.comp run (Primrec.const (some (encode ())))))
      (Primrec.option_some.comp pe) (Primrec.const none)).to_comp
  refine ⟨_, Partrec.rfindOpt ht, ?_⟩
  rintro s ⟨u, hu, hsu⟩
  obtain ⟨k, hk⟩ := (cert u).mp hu
  have hd : (Nat.rfindOpt (test s)).Dom := by
    apply Nat.rfindOpt_dom.mpr
    exact ⟨encode (u, k), u, by
      simp only [test, pairAt, ofNat_encode, hsu, hk, and_self, if_true, Option.mem_def]⟩
  obtain ⟨t, ht'⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec ht'
  unfold test at hn
  split at hn
  · rename_i h
    have heq : (pairAt n).1 = t := by simpa using hn
    subst t
    exact ⟨_, (cert _).mpr ⟨_, h.2⟩, h.1, ht'⟩
  · simp at hn

private def coord (s : Size) : Fin 3 → ℕ := ![s.1, s.2.1, s.2.2]

private theorem coord_le {s t : Size} (h : ∀ i, coord s i ≤ coord t i) : s ≤ t :=
  ⟨h 0, h 1, h 2⟩

private theorem coord_region (s : Size) (m : Mask) (c : Fin 3 → WithTop ℕ) :
    s ∈ region (m, c 0, c 1, c 2) ↔
      mask s = m ∧ ∀ i, (coord s i : WithTop ℕ) ≤ c i := by
  constructor
  · rintro ⟨hm, h₀, h₁, h₂⟩
    refine ⟨hm, fun i => ?_⟩
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · rintro ⟨hm, h⟩
    exact ⟨hm, h 0, h 1, h 2⟩

/-- If a box contains a missing size, every size in the downset and in
this box is strictly smaller than that missing size in some coordinate.
Cutting at those coordinates produces at most three strictly smaller boxes. -/
private theorem cover_within (T : Set Size) (m : Mask) (c : Fin 3 → WithTop ℕ) :
    ∃ B : Finset Box, ∀ s, (s ∈ down T ∧ s ∈ region (m, c 0, c 1, c 2)) ↔
      ∃ b ∈ B, s ∈ region b := by
  classical
  induction c using (wellFounded_lt (α := Fin 3 → WithTop ℕ)).induction with
  | h c ih =>
    by_cases hall : region (m, c 0, c 1, c 2) ⊆ down T
    · refine ⟨{(m, c 0, c 1, c 2)}, fun s => ?_⟩
      simp only [Finset.mem_singleton, exists_eq_left]
      exact ⟨And.right, fun hs => ⟨hall hs, hs⟩⟩
    obtain ⟨x, hx, hmiss⟩ := Set.not_subset.mp hall
    obtain ⟨hmx, hcx⟩ := (coord_region x m c).mp hx
    let cut (i : Fin 3) := Function.update c i ((coord x i - 1 : ℕ) : WithTop ℕ)
    let D := (Finset.univ.image cut).filter (· < c)
    choose! pieces hp using ih
    refine ⟨D.biUnion pieces, fun s => ?_⟩
    constructor
    · rintro ⟨hd, hr⟩
      obtain ⟨hms, hcs⟩ := (coord_region s m c).mp hr
      have hn : ¬ ∀ i, coord x i ≤ coord s i := by
        intro h
        obtain ⟨t, ht, hmt, hst⟩ := hd
        exact hmiss ⟨t, ht, hmx.trans (hms.symm.trans hmt), (coord_le h).trans hst⟩
      obtain ⟨i, hi⟩ := not_forall.mp hn
      have hlt : cut i < c := by
        have hdec : cut i i < c i := by
          apply lt_of_lt_of_le _ (hcx i)
          rw [show cut i i = ((coord x i - 1 : ℕ) : WithTop ℕ) from Function.update_self ..]
          exact (WithTop.coe_lt_coe (α := ℕ)).mpr (show coord x i - 1 < coord x i by omega)
        refine Pi.lt_def.mpr ⟨fun j => ?_, i, hdec⟩
        by_cases hji : j = i
        · subst j
          exact hdec.le
        · simp only [cut, Function.update_of_ne hji, le_refl]
      have hsc : s ∈ region (m, cut i 0, cut i 1, cut i 2) := by
        refine (coord_region s m (cut i)).mpr ⟨hms, fun j => ?_⟩
        by_cases hji : j = i
        · subst j
          simp only [cut, Function.update_self]
          exact (WithTop.coe_le_coe (α := ℕ)).mpr (show coord s i ≤ coord x i - 1 by omega)
        · simpa only [cut, Function.update_of_ne hji] using hcs j
      obtain ⟨b, hb, hsb⟩ := (hp (cut i) hlt s).mp ⟨hd, hsc⟩
      have hiD : cut i ∈ D := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hlt⟩
      exact ⟨b, Finset.mem_biUnion.mpr ⟨cut i, hiD, hb⟩, hsb⟩
    · rintro ⟨b, hb, hsb⟩
      obtain ⟨d, hd, hbd⟩ := Finset.mem_biUnion.mp hb
      have hlt : d < c := (Finset.mem_filter.mp hd).2
      obtain ⟨hs, hr⟩ := (hp d hlt s).mpr ⟨b, hbd, hsb⟩
      obtain ⟨hms, hds⟩ := (coord_region s m d).mp hr
      exact ⟨hs, (coord_region s m c).mpr ⟨hms, fun j => (hds j).trans (hlt.le j)⟩⟩

theorem box_cover (T : Set Size) :
    ∃ B : Finset Box, ∀ s, s ∈ down T ↔ ∃ b ∈ B, s ∈ region b := by
  classical
  choose pieces hp using fun m => cover_within T m ⊤
  refine ⟨Finset.univ.biUnion pieces, fun s => ?_⟩
  constructor
  · intro hs
    obtain ⟨b, hb, hsb⟩ := (hp (mask s) s).mp
      ⟨hs, (coord_region s (mask s) ⊤).mpr ⟨rfl, fun _ => le_top⟩⟩
    exact ⟨b, Finset.mem_biUnion.mpr ⟨mask s, Finset.mem_univ _, hb⟩, hsb⟩
  · rintro ⟨b, hb, hsb⟩
    obtain ⟨m, _, hbm⟩ := Finset.mem_biUnion.mp hb
    exact ((hp m s).mpr ⟨b, hbm, hsb⟩).1

/-- Comparing an input coordinate with a fixed bound is effective even
when the bound is infinity. -/
private theorem cap_prim (k : WithTop ℕ) :
    PrimrecPred (fun i : ℕ => (i : WithTop ℕ) ≤ k) := by
  cases k
  · exact (Primrec.eq.comp Primrec.id Primrec.id).of_eq (by simp)
  · rename_i k
    exact (Primrec.nat_le.comp Primrec.id (Primrec.const k)).of_eq (by simp)

private theorem region_prim (b : Box) : PrimrecPred (fun s => s ∈ region b) := by
  exact (Primrec.eq.comp mask_prim (Primrec.const b.1)).and
    (((cap_prim b.2.1).comp Primrec.fst).and
      (((cap_prim b.2.2.1).comp (Primrec.fst.comp Primrec.snd)).and
        ((cap_prim b.2.2.2).comp (Primrec.snd.comp Primrec.snd))))

theorem re_down (T : Set Size) : REPred (fun s => s ∈ down T) := by
  obtain ⟨B, hB⟩ := box_cover T
  suffices h : PrimrecPred (fun s => ∃ b ∈ B, s ∈ region b) from
    (h.of_eq (fun s => (hB s).symm)).computablePred.to_re
  clear hB
  classical
  induction B using Finset.induction_on with
  | empty =>
    exact (Primrec.eq.comp (Primrec.const true) (Primrec.const false)).of_eq (by simp)
  | @insert b B _ ih =>
    exact ((region_prim b).or ih).of_eq (by simp)

theorem restrict {U V : Set Size} (h : Solves V) (sub : U ⊆ V) : Solves U := by
  obtain ⟨f, hf, ok⟩ := h
  exact ⟨f, hf, fun s hs => ok s (sub hs)⟩

theorem solve_empty : Solves ∅ := by
  exact ⟨fun _ => Part.none, Partrec.none, fun _ h => False.elim h⟩

private theorem solve_union {U V : Set Size} (hu : Solves U) (hv : Solves V)
    (hu' : PrimrecPred (fun s => s ∈ U)) : Solves (U ∪ V) := by
  classical
  obtain ⟨f, hf, okf⟩ := hu
  obtain ⟨g, hg, okg⟩ := hv
  have c : Computable (fun x : Size × Rows => decide (x.1 ∈ U)) :=
    hu'.decide.to_comp.comp Computable.fst
  refine ⟨_, Partrec.cond c hf hg, fun s hs r hr => ?_⟩
  by_cases h : s ∈ U
  · simpa [h] using okf s h r hr
  · simpa [h] using okg s (hs.resolve_left h) r hr

theorem add_one {T : Set Size} {s : Size} (h : Solves T) (hs : Solves {s}) :
    Solves (insert s T) := by
  rw [← Set.singleton_union]
  exact solve_union hs h (Primrec.eq.comp Primrec.id (Primrec.const s))

private theorem merge_boxes (B : Finset Box) (h : ∀ b ∈ B, Solves (region b)) :
    Solves {s | ∃ b ∈ B, s ∈ region b} := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa using solve_empty
  | @insert b B _ ih =>
    have hu := solve_union (h b (Finset.mem_insert_self b B))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha)) (region_prim b)
    exact restrict hu (by intro x hx; simpa using hx)

private theorem row_mono {k n m r} (h : rowOK k n r) (hn : n ≤ m) : rowOK k m r := by
  refine ⟨h.1, fun t ht => ?_, h.2.2⟩
  obtain ⟨a, b, c⟩ := h.2.1 t ht
  exact ⟨a, b.trans hn, c⟩

/-- Repeating a present row and introducing unused variables cannot change
feasibility. The size header alone changes in the compressed encoding. -/
private theorem pad_valid {s t : Size} {r} (h : valid s r) (hst : below s t) :
    valid t r := by
  obtain ⟨hm, hp, hq, hn⟩ := hst
  simp only [mask, Prod.mk.injEq, decide_eq_decide] at hm
  exact ⟨⟨h.1.1.trans hp, h.1.2.trans hm.1⟩,
    ⟨h.2.1.1.trans hq, h.2.1.2.trans hm.2⟩,
    fun a ha => row_mono (h.2.2.1 a ha) hn, fun a ha => row_mono (h.2.2.2 a ha) hn⟩

private theorem solve_down {T : Set Size} (ht : REPred (fun s => s ∈ T))
    (h : Solves T) : Solves (down T) := by
  obtain ⟨p, hp, spec⟩ := find_padding ht
  obtain ⟨f, hf, correct⟩ := h
  have step : Partrec₂ (fun x : Size × Rows => fun t : Size => f (t, x.2)) :=
    (hf.comp (Computable.snd.pair (Computable.snd.comp Computable.fst))).to₂
  refine ⟨_, (hp.comp Computable.fst).bind step, fun s hs r hr => ?_⟩
  obtain ⟨t, ht', hst, htmem⟩ := spec s hs
  obtain ⟨v, hv, he⟩ := correct t ht' r (pad_valid hr hst)
  exact ⟨v, Part.mem_bind_iff.mpr ⟨t, htmem, hv⟩, he⟩

theorem solve_smaller {s t : Size} (ht : Solves {t}) (hst : below s t) : Solves {s} := by
  have e : REPred (fun u : Size => u ∈ ({t} : Set Size)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const t)).computablePred.to_re
  exact restrict (solve_down e ht) (Set.singleton_subset_iff.mpr ⟨t, rfl, hst⟩)

/-- For each of the four choices of which equation types occur, the minimal
hard caps form an antichain in (ℕ ∪ {∞})³. -/
private theorem finite_basis : ∃ F : Finset Box, ∀ b, b ∈ F ↔ obstruction b := by
  classical
  let cuts (m : Mask) : Set Cap := {c | obstruction (m, c)}
  have fin (m : Mask) : (cuts m).Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb hne hab
    exact hne (le_antisymm hab (hb.2 ha.1 hab))
  let F := Finset.univ.biUnion fun m : Mask =>
    (fin m).toFinset.image (fun c => (m, c))
  refine ⟨F, ?_⟩
  rintro ⟨m, c⟩
  simp [F, cuts]

private theorem contains_cut (F : Finset Box) (hF : ∀ b, b ∈ F ↔ obstruction b)
    (b : Box) :
    ¬ Solves (region b) ↔ ∃ a ∈ F, a.1 = b.1 ∧ a.2 ≤ b.2 := by
  constructor
  · intro h
    let S : Set Cap := {c | ¬ Solves (region (b.1, c))}
    obtain ⟨c, hc, hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal
      (a := b.2) h
    exact ⟨(b.1, c), (hF _).mpr hmin, rfl, hc⟩
  · rintro ⟨a, ha, hm, hle⟩ h
    exact ((hF _).mp ha).1 (restrict h fun _ hs => ⟨hs.1.trans hm, hs.2.trans hle⟩)

theorem single_iff (F : Finset Box) (hF : ∀ b, b ∈ F ↔ obstruction b) (s : Size) :
    Solves {s} ↔ ∀ b ∈ F, b.1 = mask s → ¬ b.2 ≤ liftSize s := by
  have eq : Solves {s} ↔ Solves (region (mask s, liftSize s)) := by
    constructor
    · intro h
      have re : REPred (fun u : Size => u ∈ ({s} : Set Size)) :=
        (Primrec.eq.comp Primrec.id (Primrec.const s)).computablePred.to_re
      apply restrict (solve_down re h)
      rintro t ⟨hm, hl⟩
      exact ⟨s, rfl, hm, WithTop.coe_le_coe.mp hl.1, WithTop.coe_le_coe.mp hl.2.1,
        WithTop.coe_le_coe.mp hl.2.2⟩
    · exact fun h => restrict h (Set.singleton_subset_iff.mpr ⟨rfl, le_rfl⟩)
  rw [eq, ← not_iff_not]
  rw [contains_cut F hF]
  push Not
  rfl

/-- Necessity uses effective padding. Sufficiency needs no effectiveness
on the given promise, since the cover itself can be hard-coded. -/
private theorem criterion (F : Finset Box) (hF : ∀ b, b ∈ F ↔ obstruction b)
    (T : Set Size) (hT : REPred (fun s => s ∈ T)) :
    Solves T ↔ ∀ b ∈ F, ¬ region b ⊆ down T := by
  constructor
  · intro h b hb sub
    exact ((hF b).mp hb).1 (restrict (solve_down hT h) sub)
  · intro h
    obtain ⟨B, cover⟩ := box_cover T
    have allEasy : ∀ b ∈ B, Solves (region b) := by
      intro b hb
      by_contra hard
      obtain ⟨a, ha, hm, hle⟩ := (contains_cut F hF b).mp hard
      apply h a ha
      intro t ht
      exact (cover t).mpr ⟨b, hb, ht.1.trans hm, ht.2.trans hle⟩
    exact restrict (merge_boxes B allEasy) fun t ht =>
      (cover t).mp ⟨t, ht, rfl, le_rfl⟩


private theorem solve_finite_set {U : Set Size} (hfin : U.Finite)
    (single : ∀ s ∈ U, Solves {s}) : Solves U := by
  induction U, hfin using Set.Finite.induction_on with
  | empty => exact solve_empty
  | @insert s U _ _ ih =>
    exact add_one (ih fun t ht => single t (Set.mem_insert_of_mem s ht))
      (single s (Set.mem_insert s U))

private theorem region_finite {b : Box} (hb : boundedBox b) : (region b).Finite := by
  obtain ⟨t, ht⟩ := hb
  apply (Set.finite_Iic t).subset
  intro s hs
  have h : liftSize s ≤ liftSize t := hs.2.trans_eq ht
  exact ⟨WithTop.coe_le_coe.mp h.1, WithTop.coe_le_coe.mp h.2.1,
    WithTop.coe_le_coe.mp h.2.2⟩

theorem extrema (F : Finset Box) (hF : ∀ b, b ∈ F ↔ obstruction b)
    (crit : ∀ T : Set Size, REPred (fun s => s ∈ T) →
      (Solves T ↔ ∀ b ∈ F, ¬ region b ⊆ down T)) :
    (∀ T : Set Size, Minimal (fun U => ¬ Solves U) T ↔
      ∃ s, T = {s} ∧ ∃ b ∈ F, b.1 = mask s ∧ b.2 ≤ liftSize s) ∧
    (∀ T : Set Size, Maximal Solves T ↔
      (∀ b ∈ F, boundedBox b) ∧
      T = {s | ∀ b ∈ F, b.1 = mask s → ¬ b.2 ≤ liftSize s}) := by
  classical
  have hard : ∀ s : Size, ¬ Solves {s} ↔
      ∃ b ∈ F, b.1 = mask s ∧ b.2 ≤ liftSize s := by
    intro s
    rw [single_iff F hF s]
    push Not
    rfl
  constructor
  · intro T
    constructor
    · intro h
      have hne : T.Nonempty := by
        by_contra! he
        exact h.1 (he.symm ▸ solve_empty)
      obtain ⟨s, hs⟩ := hne
      have hrest : Solves (T \ {s}) := by
        by_contra hn
        have hin : T ⊆ T \ {s} := h.2 hn Set.sdiff_subset
        exact (hin hs).2 rfl
      have hn : ¬ Solves {s} := by
        intro heasy
        have hh := add_one hrest heasy
        rw [Set.insert_sdiff_self_of_mem hs] at hh
        exact h.1 hh
      have sub := Set.singleton_subset_iff.mpr hs
      exact ⟨s, Set.Subset.antisymm (h.2 hn sub) sub, (hard s).mp hn⟩
    · rintro ⟨s, rfl, hw⟩
      refine ⟨(hard s).mpr hw, ?_⟩
      intro U hn hsub
      rcases Set.subset_singleton_iff_eq.mp hsub with rfl | rfl
      · exact (hn solve_empty).elim
      · exact le_rfl
  · intro T
    constructor
    · intro h
      have hall (s : Size) : s ∈ T ↔ Solves {s} := by
        refine ⟨fun hs => restrict h.1 (Set.singleton_subset_iff.mpr hs), ?_⟩
        intro hs
        have sub : insert s T ⊆ T := h.2 (add_one h.1 hs) (Set.subset_insert s T)
        exact sub (Set.mem_insert s T)
      refine ⟨?_, Set.ext fun s => (hall s).trans (single_iff F hF s)⟩
      -- Any hard member of a minimal obstruction forces all three caps
      -- to be attained at that member, by minimality.
      intro b hb
      have hobs := (hF b).mp hb
      have hns : ¬ region b ⊆ T := fun sub => hobs.1 (restrict h.1 sub)
      obtain ⟨s, hs, hn⟩ := Set.not_subset.mp hns
      have smaller : ¬ Solves (region (b.1, liftSize s)) := by
        intro he
        exact hn ((hall s).mpr (restrict he (Set.singleton_subset_iff.mpr ⟨hs.1, le_rfl⟩)))
      exact ⟨s, le_antisymm (hobs.2 smaller hs.2) hs.2⟩
    · rintro ⟨hb, ht⟩
      have hall (s : Size) : s ∈ T ↔ Solves {s} := by
        rw [ht]
        exact (single_iff F hF s).symm
      -- The union of the easy singletons is downward closed and thus
      -- recursively enumerable, even though T was arbitrary.
      have hdown : down T = T := by
        apply Set.Subset.antisymm
        · rintro s ⟨t, htm, hst⟩
          exact (hall s).mpr (solve_smaller ((hall t).mp htm) hst)
        · exact fun s hs => ⟨s, hs, rfl, le_rfl⟩
      have hre := re_down T
      rw [hdown] at hre
      refine ⟨(crit T hre).mpr ?_, ?_⟩
      · intro b hbf hsub
        rw [hdown] at hsub
        exact ((hF b).mp hbf).1
          (solve_finite_set (region_finite (hb b hbf)) fun s hs => (hall s).mp (hsub hs))
      · intro U hu _ s hs
        exact (hall s).mpr (restrict hu (Set.singleton_subset_iff.mpr hs))

end OMA.S_mo_294432
namespace OMA.S_mo_294432
private theorem above_prim (k : WithTop ℕ) : PrimrecPred (fun a : Option ℕ => k ≤ (show WithTop ℕ from a)) := by
  classical
  have p : Primrec (fun a : ℕ => decide (k ≤ (a : WithTop ℕ))) := by
    cases k
    · simpa using (Primrec.const (α := ℕ) false)
    · rename_i n
      simpa using (Primrec.nat_le.comp (Primrec.const n) Primrec.id).decide
  refine ⟨inferInstance, ?_⟩
  apply (Primrec.option_casesOn Primrec.id (Primrec.const true) (p.comp Primrec.snd).to₂).of_eq
  intro x
  cases x with
  | none => change true = decide (k ≤ ⊤); simp
  | some i => rfl

private theorem dominates_prim (a : Box) :
    PrimrecPred (fun b : BoxCode => a.1 = b.1 ∧ a.2 ≤ (readBox b).2) := by
  have p : Primrec (fun b : BoxCode => b.2.1) := Primrec.fst.comp Primrec.snd
  have q : Primrec (fun b : BoxCode => b.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have n : Primrec (fun b : BoxCode => b.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.eq.comp (Primrec.const a.1) Primrec.fst).and
    (((above_prim a.2.1).comp p).and
      (((above_prim a.2.2.1).comp q).and ((above_prim a.2.2.2).comp n)))

/-- The finite obstruction list is fixed independently of the input.
Classification therefore requires only primitive recursive comparisons. -/
private theorem box_classifier (F : Finset Box) (hF : ∀ b, b ∈ F ↔ obstruction b) :
    PrimrecPred (fun b : BoxCode => Solves (region (readBox b))) := by
  suffices h : PrimrecPred (fun b : BoxCode =>
      ∃ a ∈ F, a.1 = b.1 ∧ a.2 ≤ (readBox b).2) from
    h.not.of_eq fun b => (not_congr (contains_cut F hF (readBox b)).symm).trans not_not
  clear hF
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact (Primrec.eq.comp (Primrec.const true) (Primrec.const false)).of_eq (by simp)
  | @insert a F _ ih =>
    exact ((dominates_prim a).or ih).of_eq (by simp)

private theorem box_list_classifier (F : Finset Box) (hF : ∀ b, b ∈ F ↔ obstruction b) :
    PrimrecPred (fun L : List BoxCode => Solves {s | ∃ b ∈ L, s ∈ region (readBox b)}) := by
  classical
  apply (box_classifier F hF).forall_mem_list.of_eq
  intro L
  constructor
  · intro h
    let B := (L.map readBox).toFinset
    have he : ∀ b ∈ B, Solves (region b) := by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact h c hc
    apply restrict (merge_boxes B he)
    rintro s ⟨b, hb, hs⟩
    exact ⟨readBox b, List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩), hs⟩
  · exact fun h b hb => restrict h fun _ hs => ⟨b, hb, hs⟩

private theorem size_list_classifier (F : Finset Box) (hF : ∀ b, b ∈ F ↔ obstruction b) :
    PrimrecPred (fun L : List Size => Solves {s | s ∈ L}) := by
  let enc : Size → BoxCode := fun s => (mask s, some s.1, some s.2.1, some s.2.2)
  have e : Primrec enc := mask_prim.pair ((Primrec.option_some.comp Primrec.fst).pair
    ((Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)).pair
     (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))))
  have single : PrimrecPred (fun s : Size => Solves {s}) := by
    apply ((box_classifier F hF).comp e).of_eq
    intro s
    rw [← not_iff_not, contains_cut F hF, single_iff F hF]
    push Not
    rfl
  apply single.forall_mem_list.of_eq
  intro L
  exact ⟨fun h => solve_finite_set L.finite_toSet h,
    fun h s hs => restrict h (Set.singleton_subset_iff.mpr hs)⟩
end OMA.S_mo_294432

open OMA.S_mo_294432 in
theorem OMA.solution : type_of% @OMA.S_mo_294432.main := by
  obtain ⟨F, hF⟩ := finite_basis
  exact ⟨size_list_classifier F hF, box_list_classifier F hF, F, hF,
    criterion F hF, extrema F hF (criterion F hF)⟩

import OMAReductions.R_arxiv_2302_12224_R3

/-!
# Proof of arxiv-2302.12224.R3.H1

Every non-acyclic configuration `ω : Configuration d` contains a finite cycle `p` in
`edgeGraph (fun e => ω e = true)`. Collecting the finitely many occupied edges used by `p` yields
a finite set `F : Finset (Edge ℤ d)` such that `edgeGraph (· ∈ F)` is not acyclic and `ω` lies in
the all-open cylinder `{ω | ∀ e ∈ F, ω e = true}`.

For any fixed `F : Finset (Edge ℤ d)` with a cycle `p`, once the torus side `N = sides k + 3`
exceeds `max_{x, y ∈ p.support} max_i |x i - y i|`, the projection `reduceVertex (sides k)` is
injective on `p.support` and maps `edgeGraph (· ∈ F)` into `edgeGraph (· ∈ A)` for every torus
configuration `A` containing `F.image (reduceEdge (sides k))`. Hence `p` maps to a cycle in
`edgeGraph (· ∈ A)`, so `weight β A = 0` for all such `A`. Thus the ratio in `IsTorusLimit`
equals `0` eventually, forcing `(μ {ω | ∀ e ∈ F, ω e = true}).toReal = 0` and hence
`μ {ω | ∀ e ∈ F, ω e = true} = 0` (since `μ` is a probability measure). Since `Finset (Edge ℤ d)`
is countable, `measure_iUnion_null` shows `μ` is almost surely acyclic.
-/

namespace OMA.P_arxiv_2302_12224_R3_H1

open Filter MeasureTheory
open scoped Topology
open OMA.S_arxiv_2302_12224

private def redV {d : ℕ} (n : ℕ) (x : Vertex ℤ d) : Vertex (ZMod (n + 3)) d :=
  fun i => (x i : ZMod (n + 3))

private lemma redV_add_single {d : ℕ} (n : ℕ) (x : Vertex ℤ d) (i : Fin d) :
    redV n (x + Pi.single i 1) = redV n x + Pi.single i 1 := by
  funext j
  simp only [redV, Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma redV_ne_add_single {d : ℕ} (n : ℕ) (x : Vertex ℤ d) (i : Fin d) :
    redV n x ≠ redV n x + Pi.single i 1 := by
  intro h
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.single_eq_same] at hi
  have h10 : (1 : ZMod (n + 3)) = 0 := by linear_combination -hi
  have hgt : 1 < n + 3 := by omega
  have hval := congrArg ZMod.val h10
  simp [ZMod.val_one'' (by omega : n + 3 ≠ 1)] at hval

private def redHom {d n : ℕ} {F : Finset (Edge ℤ d)} {A : Finset (TorusEdge d n)}
    (hFA : ∀ e ∈ F, reduceEdge n e ∈ A) :
    (edgeGraph fun e => e ∈ F) →g (edgeGraph fun e => e ∈ A) where
  toFun := redV n
  map_rel' := by
    intro x y hxy
    simp only [edgeGraph, SimpleGraph.fromRel_adj] at hxy ⊢
    rcases hxy.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · refine ⟨?_, Or.inl ⟨i, hFA (x, i) hi, redV_add_single n x i⟩⟩
      rw [redV_add_single]; exact redV_ne_add_single n x i
    · refine ⟨?_, Or.inr ⟨i, hFA (y, i) hi, redV_add_single n y i⟩⟩
      rw [redV_add_single]; exact (redV_ne_add_single n y i).symm

private lemma exists_finite_cyclic_subset {d : ℕ} {ω : Configuration d}
    (hnc : ¬ (edgeGraph fun e => ω e = true).IsAcyclic) :
    ∃ F : Finset (Edge ℤ d), (∀ e ∈ F, ω e = true) ∧ ¬ (edgeGraph fun e => e ∈ F).IsAcyclic := by
  classical
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hnc
  obtain ⟨v, p, hp⟩ := hnc
  have hwalk : ∀ {a b : Vertex ℤ d} (q : (edgeGraph fun e => ω e = true).Walk a b),
      ∃ F : Finset (Edge ℤ d), (∀ e ∈ F, ω e = true) ∧
        ∃ q' : (edgeGraph fun e => e ∈ F).Walk a b, q'.support = q.support ∧ q'.edges = q.edges := by
    intro a b q
    induction q with
    | nil => exact ⟨∅, by simp, .nil, rfl, rfl⟩
    | @cons a b c hab q ih =>
      obtain ⟨F, hF, q', hsup, hedg⟩ := ih
      have hab' := (SimpleGraph.fromRel_adj _ _ _).mp hab
      rcases hab'.2 with ⟨i, hi, hba⟩ | ⟨i, hi, hba⟩
      · refine ⟨insert (a, i) F, ?_, .cons ?_ (q'.map (SimpleGraph.Hom.ofLE ?_)), ?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | hmem
          · exact hi
          · exact hF e hmem
        · exact (SimpleGraph.fromRel_adj _ _ _).mpr
            ⟨hab'.1, Or.inl ⟨i, Finset.mem_insert_self _ _, hba⟩⟩
        · intro x y hxy
          have := (SimpleGraph.fromRel_adj _ _ _).mp hxy
          refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨this.1, ?_⟩
          rcases this.2 with ⟨j, hj, hy⟩ | ⟨j, hj, hx⟩
          · exact Or.inl ⟨j, Finset.mem_insert_of_mem hj, hy⟩
          · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, hx⟩
        · change a :: (q'.map (SimpleGraph.Hom.ofLE _)).support = a :: q.support
          rw [SimpleGraph.Walk.support_map, hsup]
          exact congrArg (a :: ·) (List.map_id _)
        · change s(a, b) :: (q'.map (SimpleGraph.Hom.ofLE _)).edges = s(a, b) :: q.edges
          rw [SimpleGraph.Walk.edges_map, hedg]
          refine congrArg (s(a, b) :: ·) ?_
          have hid : ∀ e : Sym2 (Vertex ℤ d), Sym2.map id e = e := fun e => by
            induction e using Sym2.ind with | _ x y => rfl
          change q.edges.map (Sym2.map id) = q.edges
          exact (List.map_congr_left fun e _ => hid e).trans (List.map_id q.edges)
      · refine ⟨insert (b, i) F, ?_, .cons ?_ (q'.map (SimpleGraph.Hom.ofLE ?_)), ?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with rfl | hmem
          · exact hi
          · exact hF e hmem
        · exact (SimpleGraph.fromRel_adj _ _ _).mpr
            ⟨hab'.1, Or.inr ⟨i, Finset.mem_insert_self _ _, hba⟩⟩
        · intro x y hxy
          have := (SimpleGraph.fromRel_adj _ _ _).mp hxy
          refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨this.1, ?_⟩
          rcases this.2 with ⟨j, hj, hy⟩ | ⟨j, hj, hx⟩
          · exact Or.inl ⟨j, Finset.mem_insert_of_mem hj, hy⟩
          · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, hx⟩
        · change a :: (q'.map (SimpleGraph.Hom.ofLE _)).support = a :: q.support
          rw [SimpleGraph.Walk.support_map, hsup]
          exact congrArg (a :: ·) (List.map_id _)
        · change s(a, b) :: (q'.map (SimpleGraph.Hom.ofLE _)).edges = s(a, b) :: q.edges
          rw [SimpleGraph.Walk.edges_map, hedg]
          refine congrArg (s(a, b) :: ·) ?_
          have hid : ∀ e : Sym2 (Vertex ℤ d), Sym2.map id e = e := fun e => by
            induction e using Sym2.ind with | _ x y => rfl
          change q.edges.map (Sym2.map id) = q.edges
          exact (List.map_congr_left fun e _ => hid e).trans (List.map_id q.edges)
  obtain ⟨F, hF, p', hsup, hedg⟩ := hwalk p
  refine ⟨F, hF, fun hac => ?_⟩
  have hp' : p'.IsCycle := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact ⟨by rw [hedg]; exact hp.edges_nodup⟩
    · intro hnil; exact hp.ne_nil (by
        have hlen := congrArg List.length hsup
        cases hnil
        simp only [SimpleGraph.Walk.support_nil, List.length_singleton] at hlen
        cases p with
        | nil => rfl
        | cons _ q'' => simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hlen; have := q''.support_ne_nil; cases hq : q''.support <;> simp_all)
    · rw [show p'.support.tail = p.support.tail by rw [hsup]]; exact hp.support_nodup
  exact hac p' hp'

private lemma not_acyclic_of_injective_on_cycle {d n : ℕ}
    {F : Finset (Edge ℤ d)} {A : Finset (TorusEdge d n)}
    (hFA : ∀ e ∈ F, reduceEdge n e ∈ A)
    {v : Vertex ℤ d} {p : (edgeGraph fun e => e ∈ F).Walk v v} (hp : p.IsCycle)
    (hinj : ∀ x ∈ p.support, ∀ y ∈ p.support, redV n x = redV n y → x = y) :
    ¬ (edgeGraph fun e => e ∈ A).IsAcyclic := by
  let φ := redHom hFA
  let q := p.map φ
  intro hac
  have hq : q.IsCycle := by
    have hsup : q.support = p.support.map (redV n) := SimpleGraph.Walk.support_map φ p
    have hedg : q.edges = p.edges.map (Sym2.map (redV n)) := SimpleGraph.Walk.edges_map φ p
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [hedg]
      apply hp.edges_nodup.map_on
      intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.ind with | _ a b =>
      induction e₂ using Sym2.ind with | _ c e =>
      have ha : a ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p he₁
      have hb : b ∈ p.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p he₁
      have hc : c ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p he₂
      have he' : e ∈ p.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p he₂
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq ⊢
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hinj a ha c hc h1, hinj b hb e he' h2⟩
      · exact Or.inr ⟨hinj a ha e he' h1, hinj b hb c hc h2⟩
    · intro hnil
      exact hp.ne_nil (by
        have hlen := congrArg (fun w => w.length) hnil
        simp [q] at hlen
        cases p with
        | nil => rfl
        | cons _ _ => simp at hlen)
    · rw [hsup, ← List.map_tail]
      apply hp.support_nodup.map_on
      intro x hx y hy hxy
      exact hinj x (List.mem_of_mem_tail hx) y (List.mem_of_mem_tail hy) hxy
  exact hac q hq

private lemma eventually_redV_injective {d : ℕ} (V : Finset (Vertex ℤ d))
    {sides : ℕ → ℕ} (hs : StrictMono sides) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ V, ∀ y ∈ V, redV (sides k) x = redV (sides k) y → x = y := by
  let B : ℕ := V.sup fun x => V.sup fun y => Finset.univ.sup fun i : Fin d => (x i - y i).natAbs
  have hge : ∀ᶠ k : ℕ in atTop, B + 1 ≤ sides k + 3 := by
    have ht : Tendsto sides atTop atTop := hs.tendsto_atTop
    exact (ht.eventually (eventually_ge_atTop (B + 1))).mono fun k hk => by omega
  refine hge.mono fun k hk x hx y hy hxy => ?_
  funext i
  have hi : (x i : ZMod (sides k + 3)) = (y i : ZMod (sides k + 3)) := congrFun hxy i
  have hdvd : ((sides k + 3 : ℕ) : ℤ) ∣ x i - y i := by
    have h0 : ((x i - y i : ℤ) : ZMod (sides k + 3)) = 0 := by push_cast; exact sub_eq_zero.mpr hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i - y i) (sides k + 3)).mp h0
  have hnat : (sides k + 3) ∣ (x i - y i).natAbs := by
    exact_mod_cast Int.natCast_dvd_natCast.mp (by simpa using hdvd)
  have hle : (x i - y i).natAbs ≤ B :=
    (Finset.le_sup (f := fun i : Fin d => (x i - y i).natAbs) (Finset.mem_univ i)).trans
      ((Finset.le_sup (f := fun y => Finset.univ.sup fun i : Fin d => (x i - y i).natAbs) hy).trans
        (Finset.le_sup (f := fun x => V.sup fun y => Finset.univ.sup fun i : Fin d => (x i - y i).natAbs) hx))
  have hlt : (x i - y i).natAbs < sides k + 3 := by omega
  have hzero : (x i - y i).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hnat hlt
  omega

private lemma solution_aux : OMA.R_arxiv_2302_12224_R3.H1 := by
  classical
  intro d β _ μ _ hlim
  obtain ⟨sides, hsm, hconv⟩ := hlim
  let bad : Set (Finset (Edge ℤ d)) :=
    {F | ¬ (edgeGraph fun e => e ∈ F).IsAcyclic}
  have hnull_F : ∀ F : Finset (Edge ℤ d), F ∈ bad →
      μ {ω | ∀ e ∈ F, ω e = true} = 0 := by
    intro F hF
    have hnc : ¬ (edgeGraph fun e => e ∈ F).IsAcyclic := hF
    simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hnc
    obtain ⟨v, p, hp⟩ := hnc
    let V : Finset (Vertex ℤ d) := p.support.toFinset
    have hev : ∀ᶠ k : ℕ in atTop,
        (∑ A : Finset (TorusEdge d (sides k)),
          if ∀ e ∈ F, reduceEdge (sides k) e ∈ A then weight β A else 0) /
        (∑ A : Finset (TorusEdge d (sides k)), weight β A) = 0 := by
      refine (eventually_redV_injective V hsm).mono fun k hk => ?_
      have hnum : (∑ A : Finset (TorusEdge d (sides k)),
          if ∀ e ∈ F, reduceEdge (sides k) e ∈ A then weight β A else 0) = 0 := by
        apply Finset.sum_eq_zero; intro A _
        split_ifs with hFA
        · have hnac := not_acyclic_of_injective_on_cycle hFA hp
            (fun x hx y hy hxy => hk x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy)
          simp [weight, hnac]
        · rfl
      rw [hnum, zero_div]
    have ht0 : Tendsto (fun k =>
        (∑ A : Finset (TorusEdge d (sides k)),
          if ∀ e ∈ F, reduceEdge (sides k) e ∈ A then weight β A else 0) /
        (∑ A : Finset (TorusEdge d (sides k)), weight β A)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun _ hk => hk.symm)
    have htoReal0 : (μ {ω | ∀ e ∈ F, ω e = true}).toReal = 0 :=
      tendsto_nhds_unique (hconv F) ht0
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (measure_ne_top μ _)
  rw [MeasureTheory.ae_iff]
  have hsub : {ω : Configuration d | ¬ (edgeGraph fun e => ω e = true).IsAcyclic} ⊆
      ⋃ F : bad, {ω : Configuration d | ∀ e ∈ F.1, ω e = true} := by
    intro ω hω
    obtain ⟨F, hFω, hFbad⟩ := exists_finite_cyclic_subset hω
    exact Set.mem_iUnion.mpr ⟨⟨F, hFbad⟩, hFω⟩
  exact measure_mono_null hsub (measure_iUnion_null fun F => hnull_F F.1 F.2)

end OMA.P_arxiv_2302_12224_R3_H1

theorem OMA.solution : OMA.R_arxiv_2302_12224_R3.H1 :=
  OMA.P_arxiv_2302_12224_R3_H1.solution_aux

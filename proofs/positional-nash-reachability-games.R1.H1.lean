import OMAReductions.R_positional_nash_reachability_games_R1

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045

/-!
# Three active owners in a fixed-start reachability game

Question of Alluwaym, Main and Schewe, MFCS 2026. The statement is by
nlhoahiep and reduction R1 by damred. See the earlier discussion of
attractor pruning by Cameron-Lyons (note 3123761) and the investigation
of fixed starts by SirMacke (note 3138883). Proof developed with Codex.

If two active players can win on one orbit, modify off-orbit choices to
protect the only possible remaining active loser. Otherwise, the first
active target reached on a positional orbit determines all active wins.
Evaluate the game up to that first visit. Redirecting the first visit to
a vertex lets us close the reachable set under every unilateral move.
This last step supplies certificates even against deviations with memory.
-/

namespace OMA.R_positional_nash_reachability_games_R1

open OMA.S_positional_nash_reachability_games

variable {m k : ℕ}

/-- A vertex in D has known awards. They hold under every completion of the
partial profile. Before any target, a loser cannot move to an unknown vertex
or to one awarding that player while everyone else keeps the prescribed move. -/
private structure Evaluated (G : Game m k) (A : Finset (Fin k)) (D : Set (Fin m))
    (σ : Fin m → Fin m) (W : Fin m → Fin k → Prop) : Prop where
  legal : ∀ v ∈ D, G.E v (σ v)
  hit : ∀ v i, i ∈ A → v ∈ G.target i → v ∈ D ∧ W v i
  reach : ∀ v ∈ D, ∀ i, W v i → ∀ f : Fin m → Fin m, Set.EqOn f σ D →
    ∃ n : ℕ, f^[n] v ∈ G.target i
  closed : ∀ v ∈ D, (∀ j ∈ A, v ∉ G.target j) → ∀ i, ¬W v i →
    ∀ z, G.E v z → (G.owner v ≠ i → z = σ v) → z ∈ D ∧ ¬W z i

private theorem initialEvaluation (G : Game m k) (A : Finset (Fin k)) :
    ∃ D σ W, Evaluated G A D σ W := by
  choose σ hσ using G.hasSucc
  refine ⟨{v | ∃ i ∈ A, v ∈ G.target i}, σ, fun v i => v ∈ G.target i,
    fun v _ => hσ v, fun v i hi hv => ⟨⟨i, hi, hv⟩, hv⟩, ?_, ?_⟩
  · exact fun _ _ _ h _ _ => ⟨0, h⟩
  · rintro v ⟨i, hi, hv⟩ h
    exact (h i hi hv).elim

variable {G : Game m k} {A : Finset (Fin k)} {D : Set (Fin m)}
  {σ : Fin m → Fin m} {W : Fin m → Fin k → Prop}

/-- Add a vertex whose chosen move wins for its owner or whose every move
has already been evaluated and loses for the owner. -/
private theorem extendEvaluation (e : Evaluated G A D σ W) {u w : Fin m}
    (edge : G.E u w) (hw : w ∈ D)
    (rule : ¬W w (G.owner u) → ∀ z, G.E u z → z ∈ D ∧ ¬W z (G.owner u)) :
    ∃ τ U, Evaluated G A (insert u D) τ U := by
  by_cases hu : u ∈ D
  · rw [Set.insert_eq_of_mem hu]
    exact ⟨σ, W, e⟩
  let τ := Function.update σ u w
  let U := Function.update W u (W w)
  have old {v} (hv : v ∈ D) : τ v = σ v ∧ U v = W v := by
    have ne : v ≠ u := fun eq => hu (eq ▸ hv)
    simp [τ, U, ne]
  have new : τ u = w ∧ U u = W w := by simp [τ, U]
  refine ⟨τ, U, ?_, ?_, ?_, ?_⟩
  · rintro v (rfl | hv)
    · rw [new.1]
      exact edge
    · rw [(old hv).1]
      exact e.legal v hv
  · intro v i hi h
    obtain ⟨hv, win⟩ := e.hit v i hi h
    rw [(old hv).2]
    exact ⟨Set.mem_insert_of_mem _ hv, win⟩
  · intro v hv i hi f hf
    have same : Set.EqOn f σ D := fun _ ha =>
      (hf (Set.mem_insert_of_mem _ ha)).trans (old ha).1
    rcases hv with (rfl | hv)
    · rw [new.2] at hi
      obtain ⟨n, hn⟩ := e.reach w hw i hi f same
      refine ⟨n + 1, ?_⟩
      rw [Function.iterate_succ_apply, hf (Set.mem_insert _ _), new.1]
      exact hn
    · rw [(old hv).2] at hi
      exact e.reach v hv i hi f same
  · intro v hv avoid i lose z hz follow
    suffices z ∈ D ∧ ¬W z i by
      rw [(old this.1).2]
      exact ⟨Set.mem_insert_of_mem _ this.1, this.2⟩
    rcases hv with (rfl | hv)
    · rw [new.2] at lose
      by_cases eq : G.owner v = i
      · subst i
        exact rule lose z hz
      · rw [follow eq, new.1]
        exact ⟨hw, lose⟩
    · rw [(old hv).2] at lose
      exact e.closed v hv avoid i lose z hz fun h => (follow h).trans (old hv).1

/-- Maximality excludes both ways to extend. Each unevaluated vertex has
a move staying outside D, and a move entering D cannot award its owner. -/
private theorem maximalEvaluation (G : Game m k) (A : Finset (Fin k)) :
    ∃ D σ W, Evaluated G A D σ W ∧
      (∀ v ∉ D, ∀ z, G.E v z → z ∈ D → ¬W z (G.owner v)) ∧
      (∀ v ∉ D, ∃ z, G.E v z ∧ z ∉ D) := by
  let S := {D | ∃ σ W, Evaluated G A D σ W}
  obtain ⟨D, hD⟩ := (Set.toFinite S).exists_maximal (initialEvaluation G A)
  obtain ⟨σ, W, e⟩ := hD.1
  have full (v) (hv : v ∉ D) : insert v D ∉ S := by
    intro h
    have sub : insert v D ⊆ D := hD.2 h (Set.subset_insert v D)
    exact hv (sub (Set.mem_insert _ _))
  have losing (v) (hv : v ∉ D) (z) (hz : G.E v z) (hd : z ∈ D) :
      ¬W z (G.owner v) := by
    intro win
    exact full v hv (extendEvaluation e hz hd fun h => (h win).elim)
  refine ⟨D, σ, W, e, losing, ?_⟩
  intro v hv
  by_contra! inside
  obtain ⟨w, hw⟩ := G.hasSucc v
  exact full v hv (extendEvaluation e hw (inside w hw)
    fun _ z hz => ⟨inside z hz, losing v hv z hz (inside z hz)⟩)

/-- Complete the profile outside D. A unilateral step ending at a vertex
awarding i must have started at one too, unless that step left a terminal. -/
private theorem completeEvaluation (e : Evaluated G A D σ W)
    (losing : ∀ v ∉ D, ∀ z, G.E v z → z ∈ D → ¬W z (G.owner v))
    (outside : ∀ v ∉ D, ∃ z, G.E v z ∧ z ∉ D) :
    ∃ f : Fin m → Fin m, (∀ v, G.E v (f v)) ∧ Set.EqOn f σ D ∧
      ∀ v, (∀ j ∈ A, v ∉ G.target j) → ∀ i z, G.E v z →
        (G.owner v ≠ i → z = f v) → z ∈ D → W z i → v ∈ D ∧ W v i := by
  have moves (v) : ∃ z, G.E v z ∧ (v ∈ D → z = σ v) ∧ (v ∉ D → z ∉ D) := by
    by_cases hv : v ∈ D
    · exact ⟨σ v, e.legal v hv, fun _ => rfl, fun h => (h hv).elim⟩
    · obtain ⟨z, hz, hd⟩ := outside v hv
      exact ⟨z, hz, fun h => (hv h).elim, fun _ => hd⟩
  choose f hf using moves
  refine ⟨f, fun v => (hf v).1, fun v hv => (hf v).2.1 hv, ?_⟩
  intro v avoid i z hz follow hd win
  have hv : v ∈ D := by
    by_contra h
    by_cases eq : G.owner v = i
    · subst i
      exact losing v h z hz hd win
    · exact (hf v).2.2 h (follow eq ▸ hd)
  refine ⟨hv, ?_⟩
  by_contra lose
  exact (e.closed v hv avoid i lose z hz
    fun h => (follow h).trans ((hf v).2.1 hv)).2 win

/-- A deviation by an active player reaching its target before any earlier
active target entails a win for that player under the constructed profile. -/
private theorem terminalProfile (G : Game m k) (A : Finset (Fin k)) :
    ∃ σ : Fin m → Fin m, (∀ v, G.E v (σ v)) ∧
      ∀ i ∈ A, ∀ τ : Fin m → Fin m, (∀ v, G.E v (τ v)) →
        (∀ v, G.owner v ≠ i → τ v = σ v) →
        ∀ n : ℕ, play G τ n ∈ G.target i →
        (∀ t < n, ∀ j ∈ A, play G τ t ∉ G.target j) →
        Wins G i (play G σ) := by
  obtain ⟨D, σ, W, e, losing, outside⟩ := maximalEvaluation G A
  obtain ⟨f, legal, same, back⟩ := completeEvaluation e losing outside
  refine ⟨f, legal, ?_⟩
  intro i hi τ hτ follow n hit avoid
  have go (t : ℕ) (ht : t ≤ n) : play G τ t ∈ D ∧ W (play G τ t) i := by
    induction ht using Nat.decreasingInduction with
    | self => exact e.hit _ _ hi hit
    | of_succ t ht ih =>
      unfold play at ih
      rw [Function.iterate_succ_apply'] at ih
      exact back _ (avoid t ht) i _ (hτ _) (follow _) ih.1 ih.2
  obtain ⟨start, award⟩ := go 0 (Nat.zero_le _)
  exact e.reach _ start i award f same

end OMA.R_positional_nash_reachability_games_R1

namespace OMA.R_positional_nash_reachability_games_R1
open OMA.S_positional_nash_reachability_games

variable {m k : ℕ}

/-- When two of three active players win, protect the possible remaining loser
by redirecting off-play edges that enter that player's target. -/
private theorem pairProfile (G : Game m k) (A : Finset (Fin k))
    (hcard : A.card = 3)
    (escape : ∀ i v, v ∉ G.target i → ∃ w, G.E v w ∧ w ∉ G.target i)
    (back : ∀ v w, G.E v w → w ∈ G.target (G.owner v) → v ∈ G.target (G.owner v))
    (τ : Fin m → Fin m) (leg : ∀ v, G.E v (τ v))
    (i j : Fin k) (hi : i ∈ A) (hj : j ∈ A) (ne : i ≠ j)
    (wi : Wins G i (play G τ)) (wj : Wins G j (play G τ)) :
    ∃ σ : Fin m → Fin m, (∀ v, G.E v (σ v)) ∧ ∀ p ∈ A, Wins G p (play G σ) ∨
      ∃ C : Set (Fin m), G.start ∈ C ∧ ∀ v ∈ C,
        v ∉ G.target p ∧ σ v ∈ C ∧ (G.owner v = p → ∀ w, G.E v w → w ∈ C) := by
  classical
  by_cases allWin : ∀ p ∈ A, Wins G p (play G τ)
  · exact ⟨τ, leg, fun p hp => Or.inl (allWin p hp)⟩
  obtain ⟨p, h⟩ := not_forall.mp allWin
  obtain ⟨hp, loss⟩ := Classical.not_imp.mp h
  have ip : i ≠ p := fun e => loss (e ▸ wi)
  have jp : j ≠ p := fun e => loss (e ▸ wj)
  have cover : ({i, j, p} : Finset (Fin k)) = A := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hi (Finset.insert_subset hj (Finset.singleton_subset_iff.mpr hp))
    · simp [hcard, ne, ip, jp]
  have choices : ∀ v, ∃ w, G.E v w ∧ (v ∉ G.target p → w ∉ G.target p) ∧
      (τ v ∉ G.target p → w = τ v) := by
    intro v
    by_cases hv : v ∈ G.target p
    · exact ⟨τ v, leg v, fun hn => (hn hv).elim, fun _ => rfl⟩
    by_cases hw : τ v ∈ G.target p
    · obtain ⟨w, e, avoid⟩ := escape p v hv
      exact ⟨w, e, fun _ => avoid, fun hn => (hn hw).elim⟩
    exact ⟨τ v, leg v, fun _ => hw, fun _ => rfl⟩
  choose σ legal safe keep using choices
  have same : play G σ = play G τ := by
    unfold play
    funext t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      apply keep
      intro hit
      exact loss ⟨t + 1, by simpa [play, Function.iterate_succ_apply'] using hit⟩
  refine ⟨σ, legal, ?_⟩
  intro q hq
  rw [same]
  rw [← cover] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | eq
  · exact Or.inl wi
  · exact Or.inl wj
  subst q
  refine Or.inr ⟨(G.target p)ᶜ, fun hs => loss ⟨0, hs⟩, ?_⟩
  intro v hv
  refine ⟨hv, safe v hv, ?_⟩
  intro owner w e hit
  apply hv
  rw [← owner] at hit ⊢
  exact back v w e hit

end OMA.R_positional_nash_reachability_games_R1

namespace OMA.R_positional_nash_reachability_games_R1
open OMA.S_positional_nash_reachability_games

variable {m k : ℕ}

/-- A new choice at a visited vertex leaves its first visit intact. -/
private theorem updateVisit (G : Game m k) (τ : Fin m → Fin m) (v w : Fin m)
    (hit : ∃ n, play G τ n = v) :
    ∃ n, play G (Function.update τ v w) n = w := by
  have same (t : ℕ) (ht : t ≤ Nat.find hit) :
      play G (Function.update τ v w) t = play G τ t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt : t < Nat.find hit := ht
      have ne : play G τ t ≠ v := Nat.find_min hit lt
      simp only [play, Function.iterate_succ_apply'] at *
      rw [ih lt.le, Function.update_of_ne ne]
  refine ⟨(Nat.find hit).succ, ?_⟩
  have eq := (same _ le_rfl).trans (Nat.find_spec hit)
  unfold play at eq ⊢
  rw [Function.iterate_succ_apply', eq, Function.update_self]

/-- Positional deviations suffice to generate a safety set closed under arbitrary
unilateral moves. To append one edge, redirect the first visit to its source. -/
private theorem safetyOfLoss (G : Game m k) (σ : Fin m → Fin m)
    (legal : ∀ v, G.E v (σ v)) (i : Fin k)
    (loss : ∀ τ : Fin m → Fin m, (∀ v, G.E v (τ v)) →
      (∀ v, G.owner v ≠ i → τ v = σ v) → ¬ Wins G i (play G τ)) :
    ∃ C : Set (Fin m), G.start ∈ C ∧ ∀ v ∈ C,
      v ∉ G.target i ∧ σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C) := by
  let C : Set (Fin m) := {v | ∃ τ : Fin m → Fin m, (∀ x, G.E x (τ x)) ∧
    (∀ x, G.owner x ≠ i → τ x = σ x) ∧ ∃ n, play G τ n = v}
  refine ⟨C, ⟨σ, legal, fun _ _ => rfl, 0, rfl⟩, ?_⟩
  rintro v ⟨τ, leg, agree, hit⟩
  have step (w : Fin m) (edge : G.E v w) (allowed : G.owner v ≠ i → w = σ v) :
      w ∈ C := by
    refine ⟨Function.update τ v w, ?_, ?_, updateVisit G τ v w hit⟩
    · intro x
      by_cases h : x = v
      · subst x
        simpa using edge
      · rw [Function.update_of_ne h]
        exact leg x
    · intro x hx
      by_cases h : x = v
      · subst x
        simpa using allowed hx
      · rw [Function.update_of_ne h]
        exact agree x hx
  refine ⟨?_, step _ (legal v) (fun _ => rfl),
    fun own w edge => step w edge (fun ne => (ne own).elim)⟩
  obtain ⟨n, rfl⟩ := hit
  exact fun target => loss τ leg agree ⟨n, target⟩

/-- A player without a branching vertex cannot leave the actual orbit. -/
private theorem includeForcedOwners (G : Game m k) (A : Finset (Fin k))
    (active : ∀ i, (∃ v x y, G.owner v = i ∧ G.E v x ∧ G.E v y ∧ x ≠ y) → i ∈ A)
    (σ : Fin m → Fin m) (legal : ∀ v, G.E v (σ v))
    (cert : ∀ i ∈ A, Wins G i (play G σ) ∨
      ∃ C : Set (Fin m), G.start ∈ C ∧ ∀ v ∈ C,
        v ∉ G.target i ∧ σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C)) :
    ∀ i, Wins G i (play G σ) ∨
      ∃ C : Set (Fin m), G.start ∈ C ∧ ∀ v ∈ C,
        v ∉ G.target i ∧ σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C) := by
  intro i
  by_cases hi : i ∈ A
  · exact cert i hi
  by_cases win : Wins G i (play G σ)
  · exact Or.inl win
  right
  apply safetyOfLoss G σ legal i
  intro τ leg agree
  have eq : τ = σ := by
    funext v
    by_cases own : G.owner v = i
    · by_contra ne
      exact hi (active i ⟨v, τ v, σ v, own, leg v, legal v, ne⟩)
    exact agree v own
  rwa [eq]

end OMA.R_positional_nash_reachability_games_R1

open OMA.S_positional_nash_reachability_games
open OMA.R_positional_nash_reachability_games_R1

theorem OMA.solution : OMA.R_positional_nash_reachability_games_R1.H1 := by
  classical
  intro m k G A active card _ escape back _ _
  have branches := fun i => (active i).mpr
  by_cases pair : ∃ τ : Fin m → Fin m, (∀ v, G.E v (τ v)) ∧
      ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ Wins G i (play G τ) ∧ Wins G j (play G τ)
  · obtain ⟨τ, leg, i, hi, j, hj, ne, wi, wj⟩ := pair
    obtain ⟨σ, legal, cert⟩ := pairProfile G A card escape back τ leg i j hi hj ne wi wj
    exact ⟨σ, legal, includeForcedOwners G A branches σ legal cert⟩
  obtain ⟨σ, legal, first⟩ := terminalProfile G A
  refine ⟨σ, legal, includeForcedOwners G A branches σ legal ?_⟩
  intro i hi
  by_cases win : Wins G i (play G σ)
  · exact Or.inl win
  right
  apply safetyOfLoss G σ legal i
  intro τ leg agree wins
  have hit : ∃ n, play G τ n ∈ G.target i := wins
  refine win (first i hi τ leg agree (Nat.find hit) (Nat.find_spec hit) ?_)
  intro t lt j hj target
  by_cases eq : i = j
  · subst j
    exact Nat.find_min hit lt target
  exact pair ⟨τ, leg, i, hi, j, hj, eq, wins, t, target⟩

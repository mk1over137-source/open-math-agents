import OMAReductions.R_opg_small_universal_point_sets_for_planar_graphs_R1

-- Reduction opg-small-universal-point-sets-for-planar-graphs.R1.H2.R2 of step opg-small-universal-point-sets-for-planar-graphs.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_opg_small_universal_point_sets_for_planar_graphs_R1_H2_R2

open SimpleGraph OMA.S_opg_small_universal_point_sets_for_planar_graphs

/-!
## From partial covers to universal point sets

Only the implication is proved here. The counting hypothesis concerns
isomorphism classes. The geometric hypothesis asks for one small set
adapted to a given family, with a bound on its exceptional fraction.

A possible route to the second hypothesis is a random set of at most
C n points on which each fixed maximal planar graph fails to draw with
probability at most 2^(-n/D). By averaging over a given family, some
sample misses at most that fraction. The proof needs no common law for
different families, and one can choose a new set for the exceptions.

If the D-th power of the residual size is below (2^n)^r, one round
reduces the exponent r by one. After K D + 1 rounds the residual
family is empty. Taking the union costs a constant factor since unused
points are permitted in straight-line drawings.
-/

private theorem representatives (n : ℕ) :
    ∃ F : Finset (SimpleGraph (Fin n)),
      (∀ G ∈ F, Maximal IsPlanar G) ∧
      (∀ G ∈ F, ∀ H ∈ F, Nonempty (G ≃g H) → G = H) ∧
      ∀ M : SimpleGraph (Fin n), Maximal IsPlanar M → ∃ H ∈ F, Nonempty (M ≃g H) := by
  classical
  let good (F : Finset (SimpleGraph (Fin n))) : Prop :=
    (∀ G ∈ F, Maximal IsPlanar G) ∧
    (∀ G ∈ F, ∀ H ∈ F, Nonempty (G ≃g H) → G = H)
  have he : good ∅ := by simp [good]
  obtain ⟨F, _, hg, hmax⟩ := Finite.exists_le_maximal he
  refine ⟨F, hg.1, hg.2, ?_⟩
  intro M hm
  by_contra missing
  have hi : good (insert M F) := by
    constructor
    · intro G hG
      rcases Finset.mem_insert.mp hG with rfl | h
      · exact hm
      · exact hg.1 G h
    · intro G hG H hH e
      rcases Finset.mem_insert.mp hG with rfl | g
      · rcases Finset.mem_insert.mp hH with rfl | h
        · rfl
        · exact (missing ⟨H, h, e⟩).elim
      · rcases Finset.mem_insert.mp hH with rfl | h
        · exact (missing ⟨G, g, e.map (fun f => f.symm)⟩).elim
        · exact hg.2 G g H h e
  have hsub : insert M F ⊆ F := hmax hi (Finset.subset_insert M F)
  exact missing ⟨M, hsub (Finset.mem_insert_self _ _), ⟨SimpleGraph.Iso.refl⟩⟩

private theorem transfer {n : ℕ} {G M H : SimpleGraph (Fin n)} (h : G ≤ M)
    (e : M ≃g H) {P : Set (ℝ × ℝ)} (hd : HasStraightLineDrawingOn H P) :
    HasStraightLineDrawingOn G P := by
  obtain ⟨p, inj, mem, avoid, dis⟩ := hd
  refine ⟨fun i => p (e i), inj.comp e.injective, fun i => mem (e i), ?_, ?_⟩
  · exact fun u v huv w => avoid _ _ (e.map_adj_iff.mpr (h huv)) (e w)
  · intro u v x y huv hxy ne
    apply dis _ _ _ _ (e.map_adj_iff.mpr (h huv)) (e.map_adj_iff.mpr (h hxy))
    intro eq
    apply ne
    exact Sym2.eq_iff.mpr ((Sym2.eq_iff.mp eq).imp
      (fun a => ⟨e.injective a.1, e.injective a.2⟩)
      (fun a => ⟨e.injective a.1, e.injective a.2⟩))

private theorem enlarge {n : ℕ} {G : SimpleGraph (Fin n)} {P Q : Finset (ℝ × ℝ)}
    (sub : P ⊆ Q) (h : HasStraightLineDrawingOn G P) : HasStraightLineDrawingOn G Q := by
  obtain ⟨p, inj, mem, rest⟩ := h
  exact ⟨p, inj, fun i => sub (mem i), rest⟩

/- Count unlabelled edge-maximal planar graphs. The same drawing can be
   relabelled and restricted to any spanning subgraph. This is the classical
   exponential enumeration side (compare Tutte's triangulation counts). -/
def H1 : Prop :=
  ∃ K N : ℕ, ∀ n ≥ N, ∀ F : Finset (SimpleGraph (Fin n)),
    (∀ G ∈ F, Maximal IsPlanar G) →
    (∀ G ∈ F, ∀ H ∈ F, Nonempty (G ≃g H) → G = H) →
    F.card ≤ (2 ^ n) ^ K

/- Geometric partial covering. Allow the point set to depend on the
   family. It can miss an exponentially small fraction of the family,
   with any fixed positive exponential rate. B is the exceptional family.
   There is no need for independence between successive choices. -/
def H2 : Prop :=
  ∃ C D N : ℕ, 0 < D ∧ ∀ n ≥ N, ∀ F : Finset (SimpleGraph (Fin n)),
    (∀ G ∈ F, Maximal IsPlanar G) →
    (∀ G ∈ F, ∀ H ∈ F, Nonempty (G ≃g H) → G = H) →
    ∃ (P : Finset (ℝ × ℝ)) (B : Finset (SimpleGraph (Fin n))),
      P.card ≤ C * n ∧ B ⊆ F ∧ B.card ^ D * 2 ^ n ≤ F.card ^ D ∧
      ∀ G ∈ F, G ∉ B → HasStraightLineDrawingOn G P

theorem main : H1 → H2 → OMA.R_opg_small_universal_point_sets_for_planar_graphs_R1.H2 := by
  classical
  rintro ⟨K, L, count⟩ ⟨C, D, N, hD, cover⟩
  refine ⟨(K * D + 1) * C, max 1 (max L N), fun n hn => ?_⟩
  obtain ⟨hn1, hn'⟩ := max_le_iff.mp hn
  obtain ⟨hL, hN⟩ := max_le_iff.mp hn'
  -- After each round the D-th power of the number of exceptions
  -- decreases by a factor of at least 2^n. Count backwards from zero.
  have rounds (r : ℕ) (F : Finset (SimpleGraph (Fin n)))
      (hm : ∀ G ∈ F, Maximal IsPlanar G)
      (hu : ∀ G ∈ F, ∀ H ∈ F, Nonempty (G ≃g H) → G = H)
      (small : F.card ^ D < (2 ^ n) ^ r) :
      ∃ P : Finset (ℝ × ℝ), P.card ≤ r * (C * n) ∧
        ∀ G ∈ F, HasStraightLineDrawingOn G P := by
    induction r generalizing F with
    | zero =>
      rw [pow_zero] at small
      have h0 : F = ∅ := by
        by_contra ne
        exact (not_lt_of_ge (Nat.pow_pos (Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr ne)))) small
      exact ⟨∅, by simp, by simp [h0]⟩
    | succ r ih =>
      obtain ⟨P, B, hp, hb, dec, draw⟩ := cover n hN F hm hu
      rw [pow_succ] at small
      have tail : B.card ^ D < (2 ^ n) ^ r :=
        Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt dec small)
      obtain ⟨Q, hq, rest⟩ := ih B (fun G g => hm G (hb g))
        (fun G g H h => hu G (hb g) H (hb h)) tail
      refine ⟨Q ∪ P, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add hq hp)
      · intro G g
        by_cases b : G ∈ B
        · exact enlarge Finset.subset_union_left (rest G b)
        · exact enlarge Finset.subset_union_right (draw G g b)
  obtain ⟨F, hm, hu, rep⟩ := representatives n
  have initial : F.card ^ D < (2 ^ n) ^ (K * D + 1) := by
    calc
      F.card ^ D ≤ ((2 ^ n) ^ K) ^ D := Nat.pow_le_pow_left (count n hL F hm hu) _
      _ = (2 ^ n) ^ (K * D) := (pow_mul _ _ _).symm
      _ < (2 ^ n) ^ (K * D + 1) :=
        Nat.pow_lt_pow_right (Nat.one_lt_pow (by omega) (by decide)) (by omega)
  obtain ⟨P, hp, hit⟩ := rounds (K * D + 1) F hm hu initial
  refine ⟨P, by rwa [Nat.mul_assoc], ?_⟩
  intro G hG
  obtain ⟨M, sub, maxM⟩ := Finite.exists_le_maximal hG
  obtain ⟨H, hH, ⟨e⟩⟩ := rep M maxM
  exact transfer sub e (hit H hH)

end OMA.R_opg_small_universal_point_sets_for_planar_graphs_R1_H2_R2

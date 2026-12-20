import OMAStatements.S_mo_509245

-- Credit: @mk1over137-source
namespace OMA.S_mo_509245

open Turn

/-- The boundary pairing survives each twist. A turnback closes
one free binary circuit and so doubles all nonzero entries. -/
theorem smooth_table (w : List Turn) (white : Bool) :
    w.foldl (smooth white) (pairings white) =
      fun a b c d => 2 ^ w.count (if white then R else L) * pairings white a b c d := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w t ih =>
    rw [List.foldl_append, ih, List.count_append, pow_add]
    funext a b c d
    cases white <;> cases t
    · by_cases hab : a = b <;> by_cases hcd : c = d <;>
        simp [smooth, pairings, hab, hcd, Nat.mul_two]
    · have h : [R].count L = 0 := by decide
      simp [smooth, h]
    · have h : [L].count R = 0 := by decide
      simp [smooth, h]
    · by_cases had : a = d <;> by_cases hbc : b = c <;>
        simp [smooth, pairings, had, hbc, Nat.mul_two]

/-- The closing crossing leaves two independent bits at the root. -/
theorem label_power (w : List Turn) (white : Bool) :
    labelCount w white = 2 ^ (w.count (if white then R else L) + 2) := by
  have base : (∑ a, ∑ b, ∑ c, ∑ d,
      pairings white a b c d * pairings white a b c d) = 2 ^ 2 := by
    cases white <;> norm_num [Fintype.sum_bool, pairings]
  unfold labelCount
  rw [smooth_table, pow_add]
  simp only [mul_assoc, ← Finset.mul_sum, base]

theorem face_counts (w : List Turn) :
    faces w true = w.count R + 2 ∧ faces w false = w.count L + 2 := by
  simp [faces, label_power, Nat.log_pow (by decide : 1 < 2)]

/- Track the three free ends, which are always a permutation
of the three tips other than NW. -/
def proper (p : Ports) : Bool :=
  p.1 != (false,false) && p.2.1 != (false,false) && p.2.2 != (false,false) &&
  p.1 != p.2.1 && p.1 != p.2.2 && p.2.1 != p.2.2

theorem freeEnds (w : List Turn) : proper (diagram w).1 = true := by
  have h : ∀ p : Ports, proper p = true →
      proper (p.2.1,p.1,p.2.2) = true ∧ proper (p.1,p.2.2,p.2.1) = true := by decide
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w t ih =>
    simp only [diagram, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases t
    · exact (h _ ih).2
    · exact (h _ ih).1

def valid (p : Ports) : Finset Arrows :=
  Finset.univ.filter fun o => o.1 ≠ direction o p.2.1 ∧ direction o p.1 ≠ direction o p.2.2

theorem possible : ∀ p : Ports, proper p = true → (valid p).Nonempty := by decide

/-- When the two strands join up there are only the two opposite
orientations, so reversing both arrows preserves every sign. For
two components all four choices are valid. -/
theorem split_case : ∀ p : Ports, proper p = true →
    p.2.1 = (false,true) → valid p = Finset.univ := by decide

theorem joined_case : ∀ p : Ports, proper p = true →
    p.2.1 ≠ (false,true) → ∀ a b : Arrows, a ∈ valid p → b ∈ valid p →
      a = b ∨ a = (!b.1,!b.2) := by decide

theorem opposite_sign : ∀ (a : Arrows) (x y : Tip),
    signed (!a.1,!a.2) (1,x,y) = signed a (1,x,y) := by decide

/-- Averaging the sign on a crossing with two independently
oriented strands kills just the mixed crossings. -/
theorem four_signs : ∀ (a : Arrows) (x y : Tip),
    (∑ u : Arrows, signed u (1,x,y)) =
      if x.1 = y.1 then 4 * signed a (1,x,y) else 0 := by decide

theorem unit_sum (p : Ports) (hp : proper p = true) (o : Arrows) (ho : o ∈ valid p)
    (x y : Tip) :
    (∑ u ∈ valid p, signed u (1,x,y)) =
      (valid p).card * (if sameComponent p (1,x,y) then signed o (1,x,y) else 0) := by
  by_cases he : p.2.1 = (false,true)
  · rw [split_case p hp he, four_signs o]
    by_cases ht : x.1 = y.1 <;> simp [sameComponent, he, ht, Arrows]
  · have h (u : Arrows) (hu : u ∈ valid p) : signed u (1,x,y) = signed o (1,x,y) := by
      rcases joined_case p hp he u o hu ho with rfl | rfl
      · rfl
      · exact opposite_sign o x y
    rw [Finset.sum_congr rfl h]
    simp [sameComponent, he]

theorem crossing_sum (p : Ports) (hp : proper p = true) (o : Arrows) (ho : o ∈ valid p)
    (c : Crossing) :
    (∑ u ∈ valid p, signed u c) =
      (valid p).card * (if sameComponent p c then signed o c else 0) := by
  obtain ⟨k,x,y⟩ := c
  have h (u : Arrows) : signed u (k,x,y) = k * signed u (1,x,y) := by
    simp only [signed]
    split <;> simp
  simp only [h, ← Finset.mul_sum, unit_sum p hp o ho x y]
  change k * (_ * (if sameComponent p (1,x,y) then _ else _)) =
    _ * (if sameComponent p (1,x,y) then _ else _)
  split <;> ring

theorem sum_list (p : Ports) (hp : proper p = true) (o : Arrows) (ho : o ∈ valid p)
    (l : List Crossing) :
    (∑ u ∈ valid p, (l.map (signed u)).sum) =
      (valid p).card * ((l.filter (sameComponent p)).map (signed o)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib,
      crossing_sum p hp o ho, ih, List.filter_cons]
    split <;> simp [mul_add]

theorem mean_tait (w : List Turn) (o : Arrows) (ho : o ∈ orientations w) :
    (∑ u ∈ orientations w, tait w u) = (orientations w).card * selfW w o :=
  sum_list (diagram w).1 (freeEnds w) o ho (crossings w)

theorem oriented_eq (w : List Turn) (o : Arrows) :
    oriented w o = 7 * tait w o + 3 * diff w := by
  obtain ⟨ha,hb⟩ := face_counts w
  simp only [oriented, ha, hb, diff, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem average (w : List Turn) (o : Arrows) (ho : o ∈ orientations w) :
    S w = 7 * (selfW w o : ℚ) + 3 * (diff w : ℚ) := by
  have ht : (∑ u ∈ orientations w, (tait w u : ℚ)) =
      ((orientations w).card : ℚ) * selfW w o := by
    exact_mod_cast mean_tait w o ho
  have hn : ((orientations w).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (show (orientations w).Nonempty from ⟨o,ho⟩)).ne'
  unfold S
  apply (div_eq_iff hn).2
  simp only [oriented_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ht, Finset.sum_const, nsmul_eq_mul]
  ring

end OMA.S_mo_509245

open OMA.S_mo_509245 in
theorem OMA.solution : type_of% @OMA.S_mo_509245.main := by
  intro w
  refine ⟨possible _ (freeEnds w), ?_⟩
  intro o ho
  rw [average w o ho, oriented_eq]
  push_cast
  constructor <;> ring

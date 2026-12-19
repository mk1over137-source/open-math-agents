import OMAStatements.S_mo_353572

-- Credit: @mk1over137-source
-- Smooth directed paths and the cost of full beta reduction.

noncomputable section
open scoped Classical ContDiff

namespace OMA.S_mo_353572

/-- Send the same amount along each edge of a reduction. Internal
terms cancel, regardless of the observable or of repeated edges. -/
theorem along {x y : Term} {n : ℕ} (h : Steps x y n) (r : ℝ) (hr : 0 ≤ r) :
    ∃ q : Control, Legal q ∧ cost q = r * (n : ℝ) ∧
      ∀ f, velocity q f = r * (f y - f x) := by
  induction h with
  | refl =>
    refine ⟨[], ?_, ?_, ?_⟩
    · simp [Legal]
    · simp [cost]
    · simp [velocity]
  | @snoc b c m _ edge ih =>
    obtain ⟨q,hq,price,flux⟩ := ih
    refine ⟨(b,c,r) :: q, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨edge,hr⟩
      exact hq e he
    · change r + cost q = r * ((↑(m + 1) : ℝ))
      rw [price, Nat.cast_add, Nat.cast_one]
      ring
    · intro f
      change r * (f c - f b) + velocity q f = _
      rw [flux]
      ring

theorem chord_smooth (x y : Term) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) : SmoothPath (chord x y u v) := by
  constructor
  · intro f
    unfold chord mix
    fun_prop
  refine ⟨2, ![x,y], ?_⟩
  intro t ht
  let a := u + t * (v - u)
  have ha : 0 ≤ a := add_nonneg hu (mul_nonneg ht.1 (sub_nonneg.mpr huv.le))
  have hb : a ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr huv.le)
    dsimp [a]
    linarith
  refine ⟨![1 - a,a], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact sub_nonneg.mpr hb
    · exact ha
  · rw [Fin.sum_univ_two]
    exact sub_add_cancel 1 a
  · intro f
    rw [Fin.sum_univ_two]
    rfl

theorem attain (x y : Term) {u v L : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (h : ∃ n : ℕ, Steps x y n ∧ (v - u) * (n : ℝ) ≤ L) :
    Feasible (chord x y u v) L := by
  obtain ⟨n,hn,hl⟩ := h
  obtain ⟨q,legal,price,flux⟩ := along hn (v-u) (sub_nonneg.mpr huv.le)
  refine ⟨chord_smooth x y hu huv hv, ?_⟩
  intro t _
  refine ⟨q, legal, price.le.trans hl, ?_⟩
  intro f
  have h : HasDerivAt (fun z : ℝ => u + z * (v - u)) (v-u) t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (v-u)).const_add u)
  rw [flux, show (v-u) * (f y - f x) = -(v-u) * f x + (v-u) * f y by ring]
  exact ((h.const_sub 1).mul_const (f x)).add (h.mul_const (f y))

/-- Any observable that gains at most one per contraction has its
directional derivative bounded above by the control budget. -/
theorem dual_bound (f : Term → ℝ) (hf : ∀ a b, Beta a b → f b - f a ≤ 1)
    (q : Control) (hq : Legal q) : velocity q f ≤ cost q := by
  induction q with
  | nil => simp [velocity, cost]
  | cons e q ih =>
    obtain ⟨edge,h⟩ := hq e List.mem_cons_self
    have ht : Legal q := fun b hb => hq b (List.mem_cons_of_mem _ hb)
    change e.2.2 * (f e.2.1 - f e.1) + velocity q f ≤ e.2.2 + cost q
    exact add_le_add (mul_le_of_le_one_right h (hf _ _ edge)) (ih ht)

theorem path_bound {g : ℝ → State} {L : ℝ} (hg : Feasible g L)
    (f : Term → ℝ) (hf : ∀ a b, Beta a b → f b - f a ≤ 1) :
    g 1 f - g 0 f ≤ L := by
  let F : ℝ → ℝ := fun t => g t f
  have hd : DifferentiableOn ℝ F (Set.Ioo 0 1) := by
    intro t ht
    obtain ⟨q,_,_,hq⟩ := hg.2 t ht
    exact (hq f).differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,eq⟩ := exists_deriv_eq_slope F zero_lt_one (hg.1.1 f).continuous.continuousOn hd
  obtain ⟨q,legal,price,flux⟩ := hg.2 t ht
  have de : deriv F t = velocity q f := (flux f).deriv
  rw [de, sub_zero, div_one] at eq
  exact eq ▸ (dual_bound f hf q legal).trans price


/-- Cap the distance before using it as a real observable. This keeps
unreachable terms in the same argument as reachable ones. -/
theorem has_level (x : Term) (k : ℕ) (y : Term) :
    ∃ n : ℕ, Steps x y n ∨ n = k := ⟨k, Or.inr rfl⟩

def level (x : Term) (k : ℕ) (y : Term) : ℕ := Nat.find (has_level x k y)

theorem level_choice (x : Term) (k : ℕ) (y : Term) :
    Steps x y (level x k y) ∨ level x k y = k := Nat.find_spec (has_level x k y)

theorem level_zero (x : Term) (k : ℕ) : level x k x = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (has_level x k x) (Or.inl Steps.refl))

theorem level_gain (x : Term) (k : ℕ) (a b : Term) (h : Beta a b) :
    (level x k b : ℝ) - (level x k a : ℝ) ≤ 1 := by
  have aux : level x k b ≤ level x k a + 1 := by
    rcases level_choice x k a with ha|ha
    · exact Nat.find_min' (has_level x k b) (Or.inl (.snoc ha h))
    · rw [ha]
      exact le_trans (Nat.find_min' (has_level x k b) (Or.inr rfl)) (Nat.le_succ k)
  rw [sub_le_iff_le_add, add_comm]
  exact_mod_cast aux

theorem extract_steps (x y : Term) {u v L : ℝ} (huv : u < v)
    (h : Trip (mix x y u) (mix x y v) L) :
    ∃ n : ℕ, Steps x y n ∧ (v-u) * (n : ℝ) ≤ L := by
  obtain ⟨g,gu,gv,hg⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_gt (L / (v-u))
  have big : L < (v-u) * (k : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr huv)).mp hk
  have bound := path_bound hg (fun z => (level x k z : ℝ)) (level_gain x k)
  rw [gu, gv] at bound
  have small : (v-u) * (level x k y : ℝ) ≤ L := by
    simp only [mix, level_zero, Nat.cast_zero, mul_zero, zero_add] at bound
    rwa [sub_mul]
  refine ⟨level x k y, ?_, small⟩
  exact (level_choice x k y).resolve_right (fun eq => by rw [eq] at small; exact big.not_ge small)

theorem trip_of_chord {x y : Term} {u v L : ℝ} (h : Feasible (chord x y u v) L) :
    Trip (mix x y u) (mix x y v) L := by
  refine ⟨chord x y u v, ?_, ?_, h⟩
  · simp [chord]
  · simp [chord]

end OMA.S_mo_353572

open OMA.S_mo_353572

theorem OMA.solution : type_of% @OMA.S_mo_353572.main := by
  intro x y u v L hu huv hv
  have forward := extract_steps x y (L := L) huv
  have straight := attain x y (L := L) hu huv hv
  exact ⟨⟨forward, fun h => trip_of_chord (straight h)⟩, fun h => straight (forward h)⟩

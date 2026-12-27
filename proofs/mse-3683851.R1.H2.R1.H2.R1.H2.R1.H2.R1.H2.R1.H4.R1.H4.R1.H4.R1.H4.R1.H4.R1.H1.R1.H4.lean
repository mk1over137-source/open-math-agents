import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4

def smallPrimes (k : ℕ) : Finset ℕ := (Finset.range k).filter Nat.Prime

def smoothIndices (n k : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)

def intervalLCM (k : ℕ) : ℕ := (Finset.Icc 1 (k - 1)).lcm id

def distance (i j : ℕ) : ℕ := max (i - j) (j - i)

def otherSmooth (n k i : ℕ) : Finset ℕ := (smoothIndices n k).erase i

def HasAnchor (n k : ℕ) : Prop :=
  ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i)

private theorem otherSmooth_ne (n k i j : ℕ) (hj : j ∈ otherSmooth n k i) : j ≠ i :=
  (Finset.mem_erase.mp hj).1

private theorem distance_pos {i j : ℕ} (hne : j ≠ i) : 0 < distance i j := by
  unfold distance
  omega

private theorem distanceLCM_dvd (n k i : ℕ) (hi : i ∈ smoothIndices n k) :
    (otherSmooth n k i).lcm (distance i) ∣ intervalLCM k := by
  have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  apply Finset.lcm_dvd
  intro j hj
  have hjk := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1
  apply Finset.dvd_lcm (f := id)
  exact Finset.mem_Icc.mpr ⟨distance_pos (otherSmooth_ne n k i j hj), by omega⟩

def count (R n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => Nat.add (count R n j) (cond (Nat.beq (Nat.mod R (Nat.add n j)) 0) 1 0)

theorem count_eq (R n : ℕ) (w : ℕ) :
    ((Finset.range w).filter (fun j => R % (n + j) = 0)).card = count R n w := by
  induction w with
  | zero => simp [count]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hj : j ∉ (Finset.range j).filter (fun a => R % (n + a) = 0) := by simp
    by_cases hh : R % (n + j) = 0
    · have hb : Nat.beq (Nat.mod R (Nat.add n j)) 0 = true := Nat.beq_eq.mpr hh
      simp only [count, hb, cond_true]
      simp [hh, ih, Finset.card_insert_of_notMem hj]
    · have hb : Nat.beq (Nat.mod R (Nat.add n j)) 0 = false := by
        cases he : Nat.beq (Nat.mod R (Nat.add n j)) 0
        · rfl
        · exact (hh (Nat.eq_of_beq_eq_true he)).elim
      simp only [count, hb, cond_false]
      simp [hh, ih]

private theorem count_bound (n k R base w : ℕ) (hbase : base ≤ n)
    (hend : n + k ≤ base + w)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R) :
    (smoothIndices n k).card ≤ count R base w := by
  rw [← count_eq]
  refine Finset.card_le_card_of_injOn (fun i => n + i - base) ?_ ?_
  · intro i hi
    have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have he : base + (n + i - base) = n + i := by omega
    simp only [Finset.coe_filter, Finset.mem_range]
    exact ⟨by omega, by rw [he]; exact Nat.mod_eq_zero_of_dvd (hdvd i hi)⟩
  · intro i _ j _ he
    simp only at he
    omega

def window (R a w cap : ℕ) (primes : List ℕ) (n : ℕ) : Bool :=
  Nat.ble n (a * a) || Nat.ble (count R n w) cap ||
    primes.any (fun p => Nat.ble n p && Nat.blt p (n + a))

def checkAnchor (R a w cap : ℕ) (primes : List ℕ) (g : ℕ) : Bool :=
  Nat.ble g (a * a) || Nat.ble (count R (g - (w - 1)) (2 * w - 1)) cap ||
    (List.range w).all (fun i => window R a w cap primes (g - i))

theorem checkAnchor_sound (n k g R a w cap : ℕ) (primes : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hng : n ≤ g) (hgn : g < n + k)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hdvd : ∀ i ∈ smoothIndices n k, n + i ∣ R)
    (h : checkAnchor R a w cap primes g = true) :
    (smoothIndices n k).card ≤ cap := by
  have hna : a * a < n := by
    rw [← Nat.pow_two]
    exact (Nat.pow_le_pow_left ha 2).trans_lt hn
  simp only [checkAnchor, Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with (h | h) | h
  · omega
  · exact (count_bound n k R (g - (w - 1)) (2 * w - 1) (by omega) (by omega) hdvd).trans h
  · have hg : g - n < w := by omega
    have he : g - (g - n) = n := by omega
    have ht := List.all_eq_true.mp h (g - n) (List.mem_range.mpr hg)
    rw [he] at ht
    simp only [window, Bool.or_eq_true, Nat.ble_eq] at ht
    rcases ht with (ht | ht) | ht
    · omega
    · exact (count_bound n k R n w le_rfl (by omega) hdvd).trans ht
    · obtain ⟨p, hp, hcond⟩ := List.any_eq_true.mp ht
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcond
      have hne := hcomp p hp (p - n) (by omega)
      have : n + (p - n) = p := by omega
      exact (hne this).elim

def screen (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) || Nat.beq (Nat.mod R (g - p)) 0 ||
    Nat.beq (Nat.mod R (g + p)) 0

def screen4 (R g p : ℕ) : Bool :=
  !(Nat.beq (Nat.mod g p) 0) ||
    Nat.beq (Nat.mod R (g - p)) 0 || Nat.beq (Nat.mod R (g + p)) 0 ||
    Nat.beq (Nat.mod R (g - 2 * p)) 0 || Nat.beq (Nat.mod R (g + 2 * p)) 0 ||
    Nat.beq (Nat.mod R (g - 3 * p)) 0 || Nat.beq (Nat.mod R (g + 3 * p)) 0

def fastCheck (R a w cap : ℕ) (primes sieves sieves4 : List ℕ) (g : ℕ) : Bool :=
  !(sieves.all (screen R g)) || !(sieves4.all (screen4 R g)) || checkAnchor R a w cap primes g

private theorem prime_dvd_lcm_mem (p : ℕ) (hp : p.Prime) (f : ℕ → ℕ) (A : Finset ℕ)
    (hd : p ∣ A.lcm f) : ∃ j ∈ A, p ∣ f j := by
  induction A using Finset.induction_on with
  | empty =>
    exact (hp.not_dvd_one (by simpa using hd)).elim
  | @insert j A hj ih =>
    rw [Finset.lcm_insert] at hd
    rcases hp.dvd_or_dvd_of_dvd_lcm hd with hd | hd
    · exact ⟨j, Finset.mem_insert_self _ _, hd⟩
    · obtain ⟨v, hv, hdv⟩ := ih hd
      exact ⟨v, Finset.mem_insert_of_mem hv, hdv⟩

private theorem screen_sound (n k w R i p : ℕ) (hw : k ≤ w)
    (hi : i ∈ smoothIndices n k) (hg : n + i ∣ (otherSmooth n k i).lcm (distance i))
    (hp : p.Prime) (hpw : w ≤ 2 * p)
    (hdvd : ∀ j ∈ smoothIndices n k, n + j ∣ R) :
    screen R (n + i) p = true := by
  by_cases hd : p ∣ n + i
  · obtain ⟨j, hj, hdist⟩ := prime_dvd_lcm_mem p hp _ _ (hd.trans hg)
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjs).1
    have hdist_lt : distance i j < 2 * p := by unfold distance; omega
    obtain ⟨v, hv⟩ := hdist
    have hvp : 0 < v := by
      have hpos := distance_pos hne
      by_contra! h
      simp [show v = 0 by omega] at hv
      omega
    have hvone : v = 1 := by
      by_contra hv'
      have htwo : 2 ≤ v := by omega
      have hmul := Nat.mul_le_mul_left p htwo
      omega
    have he : distance i j = p := by simpa [hvone] using hv
    have hmod := Nat.mod_eq_zero_of_dvd (hdvd j hjs)
    simp only [screen, Bool.or_eq_true, Nat.beq_eq]
    by_cases hij : i ≤ j
    · right
      have he' : n + i + p = n + j := by unfold distance at he; omega
      rw [he']; exact hmod
    · left
      right
      have he' : n + i - p = n + j := by unfold distance at he; omega
      rw [he']; exact hmod
  · have hb : Nat.beq (Nat.mod (n + i) p) 0 = false := by
      cases hh : Nat.beq (Nat.mod (n + i) p) 0
      · rfl
      · exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))).elim
    simp only [screen, hb, Bool.not_false, Bool.true_or]

private theorem screen4_sound (n k w R i p : ℕ) (hw : k ≤ w)
    (hi : i ∈ smoothIndices n k) (hg : n + i ∣ (otherSmooth n k i).lcm (distance i))
    (hp : p.Prime) (hpw : w ≤ 4 * p)
    (hdvd : ∀ j ∈ smoothIndices n k, n + j ∣ R) :
    screen4 R (n + i) p = true := by
  by_cases hd : p ∣ n + i
  · obtain ⟨j, hj, hdist⟩ := prime_dvd_lcm_mem p hp _ _ (hd.trans hg)
    obtain ⟨hne, hjs⟩ := Finset.mem_erase.mp hj
    have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjs).1
    have hdist_lt : distance i j < 4 * p := by unfold distance; omega
    obtain ⟨v, hv⟩ := hdist
    have hvp : 0 < v := by
      have hpos := distance_pos hne
      by_contra! h
      simp [show v = 0 by omega] at hv
      omega
    have hvle : v ≤ 3 := by
      by_contra! hv'
      have hmul := Nat.mul_le_mul_left p hv'
      omega
    have hmod := Nat.mod_eq_zero_of_dvd (hdvd j hjs)
    simp only [screen4, Bool.or_eq_true, Nat.beq_eq]
    rcases (show v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl | rfl | rfl
    · by_cases hij : i ≤ j
      · left; left; left; left; right
        have he' : n + i + p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; left; left; left; left; right
        have he' : n + i - p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
    · by_cases hij : i ≤ j
      · left; left; right
        have he' : n + i + 2 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; left; left; right
        have he' : n + i - 2 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
    · by_cases hij : i ≤ j
      · right
        have he' : n + i + 3 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
      · left; right
        have he' : n + i - 3 * p = n + j := by unfold distance at hv; omega
        rw [he']; exact hmod
  · have hb : Nat.beq (Nat.mod (n + i) p) 0 = false := by
      cases hh : Nat.beq (Nat.mod (n + i) p) 0
      · rfl
      · exact (hd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hh))).elim
    simp only [screen4, hb, Bool.not_false, Bool.true_or]

def visit (test : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], x => test x
  | (p, e) :: rest, x =>
    (List.range e).all (fun j => visit test rest (Nat.mul x (Nat.pow p j)))

theorem visit_sound (test : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (x : ℕ), visit test ps x = true →
      (∀ pe ∈ ps, f pe.1 < pe.2) →
      test (x * (ps.map (fun pe => pe.1 ^ f pe.1)).prod) = true := by
  intro ps
  induction ps with
  | nil => intro x h _; simpa [visit] using h
  | cons pair rest ih =>
    obtain ⟨p, e⟩ := pair
    intro x h hf
    have hfe : f p < e := hf (p, e) (by simp)
    simp only [visit] at h
    have hj := List.all_eq_true.mp h (f p) (List.mem_range.mpr hfe)
    simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc] using
      ih (x * p ^ f p) hj (fun pe hpe => hf pe (by simp [hpe]))

theorem anchor_parts (L g : ℕ) (ps : List (ℕ × ℕ)) (hL : L ≠ 0) (hg : g ≠ 0)
    (hd : g ∣ L) (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset) :
    (ps.map (fun pe => pe.1 ^ g.factorization pe.1)).prod = g := by
  change (ps.map ((fun p => p ^ g.factorization p) ∘ Prod.fst)).prod = g
  rw [← List.map_map]
  rw [← List.prod_toFinset _ hnd]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hg]
  symm
  apply Finsupp.prod_of_support_subset
  · rw [Nat.support_factorization]
    exact (Nat.primeFactors_mono hd hL).trans hps
  · intro _ _
    simp

private theorem smooth_dvd (n k i R M : ℕ) (hn : 0 < n) (hR : R ≠ 0)
    (hi : i ∈ smoothIndices n k) (hbound : n + i ≤ M)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p M ∣ R) :
    n + i ∣ R := by
  have hm : n + i ≠ 0 := by omega
  rw [← Nat.factorization_prime_le_iff_dvd hm hR]
  intro p hp
  by_cases hpi : p ∈ (n + i).primeFactors
  · have hpk := (Finset.mem_filter.mp hi).2 p hpi
    have hpR := hrP p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk, hp⟩)
    have hpow : p ^ (n + i).factorization p ≤ n + i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd _ _)
    exact (hp.pow_dvd_iff_le_factorization hR).mp
      ((Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt (hpow.trans hbound))).trans hpR)
  · have hzero : (n + i).factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpi
    simp [hzero]

theorem finite_case (n k L a w cap R : ℕ) (ps : List (ℕ × ℕ)) (primes sieves sieves4 : List ℕ)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k ∣ L) (hL0 : L ≠ 0) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hsieves4 : ∀ p ∈ sieves4, p.Prime ∧ w ≤ 4 * p)
    (hnd : (ps.map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (ps.map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ ps, L.factorization pe.1 < pe.2)
    (ht : visit (fastCheck R a w cap primes sieves sieves4) ps 1 = true)
    (ha1 : HasAnchor n k) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hlocal.trans ((distanceLCM_dvd n k i his).trans hL)
  have hg0 : n + i ≠ 0 := by omega
  have hgL : n + i ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd
  have hfac := (Nat.factorization_le_iff_dvd hg0 hL0).mpr hd
  have hcheck :=
    visit_sound _ (n + i).factorization ps 1 ht (fun pe hp => (hfac pe.1).trans_lt (hpe pe hp))
  rw [Nat.one_mul, anchor_parts L (n + i) ps hL0 hg0 hd hnd hps] at hcheck
  have hall : ∀ j ∈ smoothIndices n k, n + j ∣ R := by
    intro j hj
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact smooth_dvd n k j R (L + w) (by omega) hR hj (by omega) hrP
  have hs : sieves.all (screen R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen_sound n k w R i p hw his hlocal (hsieves p hp).1 (hsieves p hp).2 hall
  have hs4 : sieves4.all (screen4 R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen4_sound n k w R i p hw his hlocal (hsieves4 p hp).1 (hsieves4 p hp).2 hall
  have hpass : checkAnchor R a w cap primes (n + i) = true := by
    simpa only [fastCheck, hs, hs4, Bool.not_true, Bool.false_or] using hcheck
  exact checkAnchor_sound n k (n + i) R a w cap primes ha hw hn
    (by omega) (by omega) hcomp hall hpass

private theorem visit_cons (test : ℕ → Bool) (p e : ℕ) (rest : List (ℕ × ℕ)) (x : ℕ)
    (h : ∀ j < e, visit test rest (x * p ^ j) = true) :
    visit test ((p, e) :: rest) x = true :=
  List.all_eq_true.mpr (fun j hj => h j (List.mem_range.mp hj))

theorem finite_case2 (n k L a w cap R e : ℕ) (tail : List (ℕ × ℕ))
    (primes sieves sieves4 : List ℕ) (P : ℕ → Prop)
    (ha : a ≤ k) (hw : k ≤ w) (hn : k ^ 2 < n)
    (hL : intervalLCM k ∣ L) (hL0 : L ≠ 0) (hR : R ≠ 0)
    (hrP : ∀ p ∈ smallPrimes k, p ^ Nat.log p (L + w) ∣ R)
    (hcomp : ∀ p ∈ primes, ∀ i < k, n + i ≠ p)
    (hsieves : ∀ p ∈ sieves, p.Prime ∧ w ≤ 2 * p)
    (hsieves4 : ∀ p ∈ sieves4, p.Prime ∧ w ≤ 4 * p)
    (hnd : (((2, e) :: tail).map Prod.fst).Nodup)
    (hps : L.primeFactors ⊆ (((2, e) :: tail).map Prod.fst).toFinset)
    (hpe : ∀ pe ∈ (2, e) :: tail, L.factorization pe.1 < pe.2)
    (ht : ∀ j < e, P j →
      visit (fastCheck R a w cap primes sieves sieves4) tail (2 ^ j) = true)
    (ha1 : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      P ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ cap := by
  obtain ⟨i, his, hlocal, hP⟩ := ha1
  have hi := Finset.mem_range.mp (Finset.mem_filter.mp his).1
  have hd : n + i ∣ L := hlocal.trans ((distanceLCM_dvd n k i his).trans hL)
  have hg0 : n + i ≠ 0 := by omega
  have hfac := (Nat.factorization_le_iff_dvd hg0 hL0).mpr hd
  have h2e : (n + i).factorization 2 < e :=
    (hfac 2).trans_lt (hpe (2, e) (by simp))
  have hcheck :=
    visit_sound _ (n + i).factorization tail (2 ^ (n + i).factorization 2) (ht _ h2e hP)
      (fun pe hp => (hfac pe.1).trans_lt (hpe pe (by simp [hp])))
  have hprod := anchor_parts L (n + i) ((2, e) :: tail) hL0 hg0 hd hnd hps
  rw [List.map_cons, List.prod_cons] at hprod
  have key : 2 ^ (n + i).factorization 2 *
      (tail.map (fun pe => pe.1 ^ (n + i).factorization pe.1)).prod = n + i := hprod
  rw [key] at hcheck
  have hgL : n + i ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hd
  have hall : ∀ j ∈ smoothIndices n k, n + j ∣ R := by
    intro j hj
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact smooth_dvd n k j R (L + w) (by omega) hR hj (by omega) hrP
  have hs : sieves.all (screen R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen_sound n k w R i p hw his hlocal (hsieves p hp).1 (hsieves p hp).2 hall
  have hs4 : sieves4.all (screen4 R (n + i)) = true :=
    List.all_eq_true.mpr fun p hp =>
      screen4_sound n k w R i p hw his hlocal (hsieves4 p hp).1 (hsieves4 p hp).2 hall
  have hpass : checkAnchor R a w cap primes (n + i) = true := by
    simpa only [fastCheck, hs, hs4, Bool.not_true, Bool.false_or] using hcheck
  exact checkAnchor_sound n k (n + i) R a w cap primes ha hw hn
    (by omega) (by omega) hcomp hall hpass

private def midParts : List (ℕ × ℕ) :=
  [(13, 2), (17, 2), (19, 2), (23, 2), (29, 2), (31, 2), (37, 2), (41, 2), (43, 2), (47, 2), (53, 2), (59, 2), (61, 2)]

private def p67Parts : List (ℕ × ℕ) := (67, 2) :: midParts
private def p11Parts : List (ℕ × ℕ) := (11, 2) :: p67Parts
private def p7Parts : List (ℕ × ℕ) := (7, 3) :: p11Parts
private def leafParts : List (ℕ × ℕ) := (5, 3) :: p7Parts
private def tailParts : List (ℕ × ℕ) := (3, 4) :: leafParts

private def highPrimes : List ℕ :=
  [4691, 4759, 4817, 4919, 4993, 5081, 5147, 5209, 5309, 5419, 5483, 5623, 5779, 5843, 6079, 6287, 6379, 6661, 6883, 7253, 7433, 7561, 9013]

private def highSieves : List ℕ := [67, 61, 59, 53, 47, 43, 41, 37]

private def highSieves4 : List ℕ := [31, 29, 23, 19]

private def highModulus : ℕ :=
  28253174785212688314911515667753873120060985870837000174360738857332880602744853373777939514186501730638130952999849826296525388639408908322954757124014808479121752488660207529217371882176016210108116511658621725414169179136331971818948246405574028832428738070785275705916570051058893150991599476477910236085671920525367520920942708398976287431202621319237976551899937853025444170955059768387525453659010564823119594545526837022805166791047338253649054710695667657744298039860515348394693728665600000000000000000000000000000000000000000

private def highTest : ℕ → Bool :=
  fastCheck highModulus 68 71 19 highPrimes highSieves highSieves4

private theorem highLCM (k : ℕ) (ha : 68 ≤ k) (hw : k ≤ 71) :
    intervalLCM k ∣ 79211881234889091923261227200 := by
  interval_cases k <;> decide +kernel

private theorem highCap (k : ℕ) (ha : 68 ≤ k) (hw : k ≤ 71) :
    19 ≤ (smallPrimes k).card := by
  interval_cases k <;> decide +kernel

private theorem highPrimePowers (k : ℕ) (ha : 68 ≤ k) (hw : k ≤ 71) :
    ∀ p ∈ smallPrimes k, p ^ Nat.log p (79211881234889091923261227200 + 71) ∣ highModulus := by
  interval_cases k <;> decide +kernel

private theorem chk_p67 (x : ℕ)
    (h0 : visit highTest midParts (x * 67 ^ 0) = true)
    (h1 : visit highTest midParts (x * 67 ^ 1) = true) :
    visit highTest p67Parts x = true := by
  unfold p67Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1

private theorem chk_p11 (x : ℕ)
    (h0 : visit highTest p67Parts (x * 11 ^ 0) = true)
    (h1 : visit highTest p67Parts (x * 11 ^ 1) = true) :
    visit highTest p11Parts x = true := by
  unfold p11Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1

private theorem chk_p7 (x : ℕ)
    (h0 : visit highTest p11Parts (x * 7 ^ 0) = true)
    (h1 : visit highTest p11Parts (x * 7 ^ 1) = true)
    (h2 : visit highTest p11Parts (x * 7 ^ 2) = true) :
    visit highTest p7Parts x = true := by
  unfold p7Parts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2

private theorem chk_p5 (x : ℕ)
    (h0 : visit highTest p7Parts (x * 5 ^ 0) = true)
    (h1 : visit highTest p7Parts (x * 5 ^ 1) = true)
    (h2 : visit highTest p7Parts (x * 5 ^ 2) = true) :
    visit highTest leafParts x = true := by
  unfold leafParts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2

private theorem chk_p3 (x : ℕ)
    (h0 : visit highTest leafParts (x * 3 ^ 0) = true)
    (h1 : visit highTest leafParts (x * 3 ^ 1) = true)
    (h2 : visit highTest leafParts (x * 3 ^ 2) = true)
    (h3 : visit highTest leafParts (x * 3 ^ 3) = true) :
    visit highTest tailParts x = true := by
  unfold tailParts
  apply visit_cons
  intro jj hjj
  interval_cases jj
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem c_6_0_0_0_0_0 : visit highTest midParts 64 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_0_0_1 : visit highTest midParts 4288 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_0_1_0 : visit highTest midParts 704 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_0_1_1 : visit highTest midParts 47168 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_1_0_0 : visit highTest midParts 448 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_1_0_1 : visit highTest midParts 30016 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_1_1_0 : visit highTest midParts 4928 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_1_1_1 : visit highTest midParts 330176 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_2_0_0 : visit highTest midParts 3136 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_2_0_1 : visit highTest midParts 210112 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_2_1_0 : visit highTest midParts 34496 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_0_2_1_1 : visit highTest midParts 2311232 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_0_0_0 : visit highTest midParts 320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_0_0_1 : visit highTest midParts 21440 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_0_1_0 : visit highTest midParts 3520 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_0_1_1 : visit highTest midParts 235840 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_1_0_0 : visit highTest midParts 2240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_1_0_1 : visit highTest midParts 150080 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_1_1_0 : visit highTest midParts 24640 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_1_1_1 : visit highTest midParts 1650880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_2_0_0 : visit highTest midParts 15680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_2_0_1 : visit highTest midParts 1050560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_2_1_0 : visit highTest midParts 172480 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_1_2_1_1 : visit highTest midParts 11556160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_0_0_0 : visit highTest midParts 1600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_0_0_1 : visit highTest midParts 107200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_0_1_0 : visit highTest midParts 17600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_0_1_1 : visit highTest midParts 1179200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_1_0_0 : visit highTest midParts 11200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_1_0_1 : visit highTest midParts 750400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_1_1_0 : visit highTest midParts 123200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_1_1_1 : visit highTest midParts 8254400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_2_0_0 : visit highTest midParts 78400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_2_0_1 : visit highTest midParts 5252800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_2_1_0 : visit highTest midParts 862400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_0_2_2_1_1 : visit highTest midParts 57780800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_0_0_0 : visit highTest midParts 192 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_0_0_1 : visit highTest midParts 12864 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_0_1_0 : visit highTest midParts 2112 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_0_1_1 : visit highTest midParts 141504 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_1_0_0 : visit highTest midParts 1344 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_1_0_1 : visit highTest midParts 90048 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_1_1_0 : visit highTest midParts 14784 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_1_1_1 : visit highTest midParts 990528 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_2_0_0 : visit highTest midParts 9408 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_2_0_1 : visit highTest midParts 630336 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_2_1_0 : visit highTest midParts 103488 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_0_2_1_1 : visit highTest midParts 6933696 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_0_0_0 : visit highTest midParts 960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_0_0_1 : visit highTest midParts 64320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_0_1_0 : visit highTest midParts 10560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_0_1_1 : visit highTest midParts 707520 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_1_0_0 : visit highTest midParts 6720 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_1_0_1 : visit highTest midParts 450240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_1_1_0 : visit highTest midParts 73920 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_1_1_1 : visit highTest midParts 4952640 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_2_0_0 : visit highTest midParts 47040 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_2_0_1 : visit highTest midParts 3151680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_2_1_0 : visit highTest midParts 517440 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_1_2_1_1 : visit highTest midParts 34668480 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_0_0_0 : visit highTest midParts 4800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_0_0_1 : visit highTest midParts 321600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_0_1_0 : visit highTest midParts 52800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_0_1_1 : visit highTest midParts 3537600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_1_0_0 : visit highTest midParts 33600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_1_0_1 : visit highTest midParts 2251200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_1_1_0 : visit highTest midParts 369600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_1_1_1 : visit highTest midParts 24763200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_2_0_0 : visit highTest midParts 235200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_2_0_1 : visit highTest midParts 15758400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_2_1_0 : visit highTest midParts 2587200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_1_2_2_1_1 : visit highTest midParts 173342400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_0_0_0 : visit highTest midParts 576 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_0_0_1 : visit highTest midParts 38592 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_0_1_0 : visit highTest midParts 6336 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_0_1_1 : visit highTest midParts 424512 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_1_0_0 : visit highTest midParts 4032 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_1_0_1 : visit highTest midParts 270144 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_1_1_0 : visit highTest midParts 44352 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_1_1_1 : visit highTest midParts 2971584 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_2_0_0 : visit highTest midParts 28224 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_2_0_1 : visit highTest midParts 1891008 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_2_1_0 : visit highTest midParts 310464 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_0_2_1_1 : visit highTest midParts 20801088 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_0_0_0 : visit highTest midParts 2880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_0_0_1 : visit highTest midParts 192960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_0_1_0 : visit highTest midParts 31680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_0_1_1 : visit highTest midParts 2122560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_1_0_0 : visit highTest midParts 20160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_1_0_1 : visit highTest midParts 1350720 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_1_1_0 : visit highTest midParts 221760 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_1_1_1 : visit highTest midParts 14857920 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_2_0_0 : visit highTest midParts 141120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_2_0_1 : visit highTest midParts 9455040 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_2_1_0 : visit highTest midParts 1552320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_1_2_1_1 : visit highTest midParts 104005440 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_0_0_0 : visit highTest midParts 14400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_0_0_1 : visit highTest midParts 964800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_0_1_0 : visit highTest midParts 158400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_0_1_1 : visit highTest midParts 10612800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_1_0_0 : visit highTest midParts 100800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_1_0_1 : visit highTest midParts 6753600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_1_1_0 : visit highTest midParts 1108800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_1_1_1 : visit highTest midParts 74289600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_2_0_0 : visit highTest midParts 705600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_2_0_1 : visit highTest midParts 47275200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_2_1_0 : visit highTest midParts 7761600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_2_2_2_1_1 : visit highTest midParts 520027200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_0_0_0 : visit highTest midParts 1728 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_0_0_1 : visit highTest midParts 115776 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_0_1_0 : visit highTest midParts 19008 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_0_1_1 : visit highTest midParts 1273536 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_1_0_0 : visit highTest midParts 12096 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_1_0_1 : visit highTest midParts 810432 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_1_1_0 : visit highTest midParts 133056 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_1_1_1 : visit highTest midParts 8914752 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_2_0_0 : visit highTest midParts 84672 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_2_0_1 : visit highTest midParts 5673024 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_2_1_0 : visit highTest midParts 931392 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_0_2_1_1 : visit highTest midParts 62403264 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_0_0_0 : visit highTest midParts 8640 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_0_0_1 : visit highTest midParts 578880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_0_1_0 : visit highTest midParts 95040 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_0_1_1 : visit highTest midParts 6367680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_1_0_0 : visit highTest midParts 60480 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_1_0_1 : visit highTest midParts 4052160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_1_1_0 : visit highTest midParts 665280 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_1_1_1 : visit highTest midParts 44573760 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_2_0_0 : visit highTest midParts 423360 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_2_0_1 : visit highTest midParts 28365120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_2_1_0 : visit highTest midParts 4656960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_1_2_1_1 : visit highTest midParts 312016320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_0_0_0 : visit highTest midParts 43200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_0_0_1 : visit highTest midParts 2894400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_0_1_0 : visit highTest midParts 475200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_0_1_1 : visit highTest midParts 31838400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_1_0_0 : visit highTest midParts 302400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_1_0_1 : visit highTest midParts 20260800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_1_1_0 : visit highTest midParts 3326400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_1_1_1 : visit highTest midParts 222868800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_2_0_0 : visit highTest midParts 2116800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_2_0_1 : visit highTest midParts 141825600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_2_1_0 : visit highTest midParts 23284800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_6_3_2_2_1_1 : visit highTest midParts 1560081600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem top_6 : visit highTest tailParts (2 ^ 6) = true :=
  chk_p3 64
    (chk_p5 64
      (chk_p7 64 (chk_p11 64 (chk_p67 64 c_6_0_0_0_0_0 c_6_0_0_0_0_1)
          (chk_p67 704 c_6_0_0_0_1_0 c_6_0_0_0_1_1))
        (chk_p11 448 (chk_p67 448 c_6_0_0_1_0_0 c_6_0_0_1_0_1)
          (chk_p67 4928 c_6_0_0_1_1_0 c_6_0_0_1_1_1))
        (chk_p11 3136 (chk_p67 3136 c_6_0_0_2_0_0 c_6_0_0_2_0_1)
          (chk_p67 34496 c_6_0_0_2_1_0 c_6_0_0_2_1_1)))
      (chk_p7 320 (chk_p11 320 (chk_p67 320 c_6_0_1_0_0_0 c_6_0_1_0_0_1)
          (chk_p67 3520 c_6_0_1_0_1_0 c_6_0_1_0_1_1))
        (chk_p11 2240 (chk_p67 2240 c_6_0_1_1_0_0 c_6_0_1_1_0_1)
          (chk_p67 24640 c_6_0_1_1_1_0 c_6_0_1_1_1_1))
        (chk_p11 15680 (chk_p67 15680 c_6_0_1_2_0_0 c_6_0_1_2_0_1)
          (chk_p67 172480 c_6_0_1_2_1_0 c_6_0_1_2_1_1)))
      (chk_p7 1600 (chk_p11 1600 (chk_p67 1600 c_6_0_2_0_0_0 c_6_0_2_0_0_1)
          (chk_p67 17600 c_6_0_2_0_1_0 c_6_0_2_0_1_1))
        (chk_p11 11200 (chk_p67 11200 c_6_0_2_1_0_0 c_6_0_2_1_0_1)
          (chk_p67 123200 c_6_0_2_1_1_0 c_6_0_2_1_1_1))
        (chk_p11 78400 (chk_p67 78400 c_6_0_2_2_0_0 c_6_0_2_2_0_1)
          (chk_p67 862400 c_6_0_2_2_1_0 c_6_0_2_2_1_1))))
    (chk_p5 192
      (chk_p7 192 (chk_p11 192 (chk_p67 192 c_6_1_0_0_0_0 c_6_1_0_0_0_1)
          (chk_p67 2112 c_6_1_0_0_1_0 c_6_1_0_0_1_1))
        (chk_p11 1344 (chk_p67 1344 c_6_1_0_1_0_0 c_6_1_0_1_0_1)
          (chk_p67 14784 c_6_1_0_1_1_0 c_6_1_0_1_1_1))
        (chk_p11 9408 (chk_p67 9408 c_6_1_0_2_0_0 c_6_1_0_2_0_1)
          (chk_p67 103488 c_6_1_0_2_1_0 c_6_1_0_2_1_1)))
      (chk_p7 960 (chk_p11 960 (chk_p67 960 c_6_1_1_0_0_0 c_6_1_1_0_0_1)
          (chk_p67 10560 c_6_1_1_0_1_0 c_6_1_1_0_1_1))
        (chk_p11 6720 (chk_p67 6720 c_6_1_1_1_0_0 c_6_1_1_1_0_1)
          (chk_p67 73920 c_6_1_1_1_1_0 c_6_1_1_1_1_1))
        (chk_p11 47040 (chk_p67 47040 c_6_1_1_2_0_0 c_6_1_1_2_0_1)
          (chk_p67 517440 c_6_1_1_2_1_0 c_6_1_1_2_1_1)))
      (chk_p7 4800 (chk_p11 4800 (chk_p67 4800 c_6_1_2_0_0_0 c_6_1_2_0_0_1)
          (chk_p67 52800 c_6_1_2_0_1_0 c_6_1_2_0_1_1))
        (chk_p11 33600 (chk_p67 33600 c_6_1_2_1_0_0 c_6_1_2_1_0_1)
          (chk_p67 369600 c_6_1_2_1_1_0 c_6_1_2_1_1_1))
        (chk_p11 235200 (chk_p67 235200 c_6_1_2_2_0_0 c_6_1_2_2_0_1)
          (chk_p67 2587200 c_6_1_2_2_1_0 c_6_1_2_2_1_1))))
    (chk_p5 576
      (chk_p7 576 (chk_p11 576 (chk_p67 576 c_6_2_0_0_0_0 c_6_2_0_0_0_1)
          (chk_p67 6336 c_6_2_0_0_1_0 c_6_2_0_0_1_1))
        (chk_p11 4032 (chk_p67 4032 c_6_2_0_1_0_0 c_6_2_0_1_0_1)
          (chk_p67 44352 c_6_2_0_1_1_0 c_6_2_0_1_1_1))
        (chk_p11 28224 (chk_p67 28224 c_6_2_0_2_0_0 c_6_2_0_2_0_1)
          (chk_p67 310464 c_6_2_0_2_1_0 c_6_2_0_2_1_1)))
      (chk_p7 2880 (chk_p11 2880 (chk_p67 2880 c_6_2_1_0_0_0 c_6_2_1_0_0_1)
          (chk_p67 31680 c_6_2_1_0_1_0 c_6_2_1_0_1_1))
        (chk_p11 20160 (chk_p67 20160 c_6_2_1_1_0_0 c_6_2_1_1_0_1)
          (chk_p67 221760 c_6_2_1_1_1_0 c_6_2_1_1_1_1))
        (chk_p11 141120 (chk_p67 141120 c_6_2_1_2_0_0 c_6_2_1_2_0_1)
          (chk_p67 1552320 c_6_2_1_2_1_0 c_6_2_1_2_1_1)))
      (chk_p7 14400 (chk_p11 14400 (chk_p67 14400 c_6_2_2_0_0_0 c_6_2_2_0_0_1)
          (chk_p67 158400 c_6_2_2_0_1_0 c_6_2_2_0_1_1))
        (chk_p11 100800 (chk_p67 100800 c_6_2_2_1_0_0 c_6_2_2_1_0_1)
          (chk_p67 1108800 c_6_2_2_1_1_0 c_6_2_2_1_1_1))
        (chk_p11 705600 (chk_p67 705600 c_6_2_2_2_0_0 c_6_2_2_2_0_1)
          (chk_p67 7761600 c_6_2_2_2_1_0 c_6_2_2_2_1_1))))
    (chk_p5 1728
      (chk_p7 1728 (chk_p11 1728 (chk_p67 1728 c_6_3_0_0_0_0 c_6_3_0_0_0_1)
          (chk_p67 19008 c_6_3_0_0_1_0 c_6_3_0_0_1_1))
        (chk_p11 12096 (chk_p67 12096 c_6_3_0_1_0_0 c_6_3_0_1_0_1)
          (chk_p67 133056 c_6_3_0_1_1_0 c_6_3_0_1_1_1))
        (chk_p11 84672 (chk_p67 84672 c_6_3_0_2_0_0 c_6_3_0_2_0_1)
          (chk_p67 931392 c_6_3_0_2_1_0 c_6_3_0_2_1_1)))
      (chk_p7 8640 (chk_p11 8640 (chk_p67 8640 c_6_3_1_0_0_0 c_6_3_1_0_0_1)
          (chk_p67 95040 c_6_3_1_0_1_0 c_6_3_1_0_1_1))
        (chk_p11 60480 (chk_p67 60480 c_6_3_1_1_0_0 c_6_3_1_1_0_1)
          (chk_p67 665280 c_6_3_1_1_1_0 c_6_3_1_1_1_1))
        (chk_p11 423360 (chk_p67 423360 c_6_3_1_2_0_0 c_6_3_1_2_0_1)
          (chk_p67 4656960 c_6_3_1_2_1_0 c_6_3_1_2_1_1)))
      (chk_p7 43200 (chk_p11 43200 (chk_p67 43200 c_6_3_2_0_0_0 c_6_3_2_0_0_1)
          (chk_p67 475200 c_6_3_2_0_1_0 c_6_3_2_0_1_1))
        (chk_p11 302400 (chk_p67 302400 c_6_3_2_1_0_0 c_6_3_2_1_0_1)
          (chk_p67 3326400 c_6_3_2_1_1_0 c_6_3_2_1_1_1))
        (chk_p11 2116800 (chk_p67 2116800 c_6_3_2_2_0_0 c_6_3_2_2_0_1)
          (chk_p67 23284800 c_6_3_2_2_1_0 c_6_3_2_2_1_1))))

private theorem highChecked : ∀ j < 7, (fun j => 6 ≤ j) j →
    visit highTest tailParts (2 ^ j) = true := by
  intro j hj hP
  have hP' : 6 ≤ j := hP
  interval_cases j
  exact top_6

private theorem highBound (n k : ℕ) (hn : k ^ 2 < n)
    (ha : 68 ≤ k) (hw : k ≤ 71)
    (hcomp : ∀ p ∈ highPrimes, ∀ i < k, n + i ≠ p)
    (hanchor : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      (fun j => 6 ≤ j) ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (highCap k ha hw)
  exact finite_case2 n k 79211881234889091923261227200 68 71 19 highModulus 7 tailParts
    highPrimes highSieves highSieves4 (fun j => 6 ≤ j) ha hw hn
    (highLCM k ha hw) (by decide +kernel) (by decide +kernel) (highPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) highChecked hanchor

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro n k S A hc hn _hL ha hw hanchor _h0 _hlast hcard
  have hle := highBound n k hn ha hw (by
    intro p hp i hi he
    have hprime : p.Prime := by
      simp only [highPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    apply (hc i hi).2
    rw [he]
    exact hprime) hanchor
  change S.card ≤ A.card at hle
  omega

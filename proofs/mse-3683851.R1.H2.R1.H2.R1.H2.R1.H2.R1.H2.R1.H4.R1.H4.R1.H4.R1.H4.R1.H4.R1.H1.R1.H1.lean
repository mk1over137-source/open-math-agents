import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1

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

private theorem c_0_0_0_0_0_0 : visit highTest midParts 1 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_0_0_1 : visit highTest midParts 67 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_0_1_0 : visit highTest midParts 11 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_0_1_1 : visit highTest midParts 737 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_1_0_0 : visit highTest midParts 7 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_1_0_1 : visit highTest midParts 469 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_1_1_0 : visit highTest midParts 77 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_1_1_1 : visit highTest midParts 5159 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_2_0_0 : visit highTest midParts 49 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_2_0_1 : visit highTest midParts 3283 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_2_1_0 : visit highTest midParts 539 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_0_2_1_1 : visit highTest midParts 36113 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_0_0_0 : visit highTest midParts 5 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_0_0_1 : visit highTest midParts 335 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_0_1_0 : visit highTest midParts 55 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_0_1_1 : visit highTest midParts 3685 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_1_0_0 : visit highTest midParts 35 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_1_0_1 : visit highTest midParts 2345 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_1_1_0 : visit highTest midParts 385 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_1_1_1 : visit highTest midParts 25795 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_2_0_0 : visit highTest midParts 245 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_2_0_1 : visit highTest midParts 16415 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_2_1_0 : visit highTest midParts 2695 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_1_2_1_1 : visit highTest midParts 180565 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_0_0_0 : visit highTest midParts 25 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_0_0_1 : visit highTest midParts 1675 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_0_1_0 : visit highTest midParts 275 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_0_1_1 : visit highTest midParts 18425 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_1_0_0 : visit highTest midParts 175 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_1_0_1 : visit highTest midParts 11725 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_1_1_0 : visit highTest midParts 1925 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_1_1_1 : visit highTest midParts 128975 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_2_0_0 : visit highTest midParts 1225 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_2_0_1 : visit highTest midParts 82075 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_2_1_0 : visit highTest midParts 13475 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_0_2_2_1_1 : visit highTest midParts 902825 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_0_0_0 : visit highTest midParts 3 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_0_0_1 : visit highTest midParts 201 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_0_1_0 : visit highTest midParts 33 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_0_1_1 : visit highTest midParts 2211 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_1_0_0 : visit highTest midParts 21 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_1_0_1 : visit highTest midParts 1407 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_1_1_0 : visit highTest midParts 231 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_1_1_1 : visit highTest midParts 15477 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_2_0_0 : visit highTest midParts 147 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_2_0_1 : visit highTest midParts 9849 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_2_1_0 : visit highTest midParts 1617 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_0_2_1_1 : visit highTest midParts 108339 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_0_0_0 : visit highTest midParts 15 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_0_0_1 : visit highTest midParts 1005 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_0_1_0 : visit highTest midParts 165 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_0_1_1 : visit highTest midParts 11055 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_1_0_0 : visit highTest midParts 105 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_1_0_1 : visit highTest midParts 7035 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_1_1_0 : visit highTest midParts 1155 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_1_1_1 : visit highTest midParts 77385 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_2_0_0 : visit highTest midParts 735 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_2_0_1 : visit highTest midParts 49245 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_2_1_0 : visit highTest midParts 8085 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_1_2_1_1 : visit highTest midParts 541695 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_0_0_0 : visit highTest midParts 75 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_0_0_1 : visit highTest midParts 5025 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_0_1_0 : visit highTest midParts 825 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_0_1_1 : visit highTest midParts 55275 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_1_0_0 : visit highTest midParts 525 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_1_0_1 : visit highTest midParts 35175 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_1_1_0 : visit highTest midParts 5775 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_1_1_1 : visit highTest midParts 386925 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_2_0_0 : visit highTest midParts 3675 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_2_0_1 : visit highTest midParts 246225 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_2_1_0 : visit highTest midParts 40425 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_1_2_2_1_1 : visit highTest midParts 2708475 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_0_0_0 : visit highTest midParts 9 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_0_0_1 : visit highTest midParts 603 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_0_1_0 : visit highTest midParts 99 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_0_1_1 : visit highTest midParts 6633 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_1_0_0 : visit highTest midParts 63 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_1_0_1 : visit highTest midParts 4221 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_1_1_0 : visit highTest midParts 693 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_1_1_1 : visit highTest midParts 46431 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_2_0_0 : visit highTest midParts 441 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_2_0_1 : visit highTest midParts 29547 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_2_1_0 : visit highTest midParts 4851 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_0_2_1_1 : visit highTest midParts 325017 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_0_0_0 : visit highTest midParts 45 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_0_0_1 : visit highTest midParts 3015 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_0_1_0 : visit highTest midParts 495 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_0_1_1 : visit highTest midParts 33165 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_1_0_0 : visit highTest midParts 315 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_1_0_1 : visit highTest midParts 21105 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_1_1_0 : visit highTest midParts 3465 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_1_1_1 : visit highTest midParts 232155 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_2_0_0 : visit highTest midParts 2205 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_2_0_1 : visit highTest midParts 147735 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_2_1_0 : visit highTest midParts 24255 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_1_2_1_1 : visit highTest midParts 1625085 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_0_0_0 : visit highTest midParts 225 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_0_0_1 : visit highTest midParts 15075 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_0_1_0 : visit highTest midParts 2475 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_0_1_1 : visit highTest midParts 165825 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_1_0_0 : visit highTest midParts 1575 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_1_0_1 : visit highTest midParts 105525 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_1_1_0 : visit highTest midParts 17325 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_1_1_1 : visit highTest midParts 1160775 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_2_0_0 : visit highTest midParts 11025 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_2_0_1 : visit highTest midParts 738675 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_2_1_0 : visit highTest midParts 121275 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_2_2_2_1_1 : visit highTest midParts 8125425 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_0_0_0 : visit highTest midParts 27 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_0_0_1 : visit highTest midParts 1809 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_0_1_0 : visit highTest midParts 297 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_0_1_1 : visit highTest midParts 19899 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_1_0_0 : visit highTest midParts 189 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_1_0_1 : visit highTest midParts 12663 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_1_1_0 : visit highTest midParts 2079 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_1_1_1 : visit highTest midParts 139293 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_2_0_0 : visit highTest midParts 1323 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_2_0_1 : visit highTest midParts 88641 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_2_1_0 : visit highTest midParts 14553 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_0_2_1_1 : visit highTest midParts 975051 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_0_0_0 : visit highTest midParts 135 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_0_0_1 : visit highTest midParts 9045 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_0_1_0 : visit highTest midParts 1485 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_0_1_1 : visit highTest midParts 99495 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_1_0_0 : visit highTest midParts 945 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_1_0_1 : visit highTest midParts 63315 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_1_1_0 : visit highTest midParts 10395 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_1_1_1 : visit highTest midParts 696465 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_2_0_0 : visit highTest midParts 6615 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_2_0_1 : visit highTest midParts 443205 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_2_1_0 : visit highTest midParts 72765 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_1_2_1_1 : visit highTest midParts 4875255 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_0_0_0 : visit highTest midParts 675 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_0_0_1 : visit highTest midParts 45225 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_0_1_0 : visit highTest midParts 7425 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_0_1_1 : visit highTest midParts 497475 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_1_0_0 : visit highTest midParts 4725 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_1_0_1 : visit highTest midParts 316575 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_1_1_0 : visit highTest midParts 51975 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_1_1_1 : visit highTest midParts 3482325 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_2_0_0 : visit highTest midParts 33075 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_2_0_1 : visit highTest midParts 2216025 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_2_1_0 : visit highTest midParts 363825 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_0_3_2_2_1_1 : visit highTest midParts 24376275 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_0_0_0 : visit highTest midParts 2 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_0_0_1 : visit highTest midParts 134 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_0_1_0 : visit highTest midParts 22 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_0_1_1 : visit highTest midParts 1474 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_1_0_0 : visit highTest midParts 14 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_1_0_1 : visit highTest midParts 938 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_1_1_0 : visit highTest midParts 154 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_1_1_1 : visit highTest midParts 10318 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_2_0_0 : visit highTest midParts 98 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_2_0_1 : visit highTest midParts 6566 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_2_1_0 : visit highTest midParts 1078 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_0_2_1_1 : visit highTest midParts 72226 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_0_0_0 : visit highTest midParts 10 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_0_0_1 : visit highTest midParts 670 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_0_1_0 : visit highTest midParts 110 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_0_1_1 : visit highTest midParts 7370 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_1_0_0 : visit highTest midParts 70 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_1_0_1 : visit highTest midParts 4690 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_1_1_0 : visit highTest midParts 770 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_1_1_1 : visit highTest midParts 51590 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_2_0_0 : visit highTest midParts 490 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_2_0_1 : visit highTest midParts 32830 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_2_1_0 : visit highTest midParts 5390 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_1_2_1_1 : visit highTest midParts 361130 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_0_0_0 : visit highTest midParts 50 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_0_0_1 : visit highTest midParts 3350 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_0_1_0 : visit highTest midParts 550 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_0_1_1 : visit highTest midParts 36850 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_1_0_0 : visit highTest midParts 350 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_1_0_1 : visit highTest midParts 23450 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_1_1_0 : visit highTest midParts 3850 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_1_1_1 : visit highTest midParts 257950 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_2_0_0 : visit highTest midParts 2450 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_2_0_1 : visit highTest midParts 164150 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_2_1_0 : visit highTest midParts 26950 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_0_2_2_1_1 : visit highTest midParts 1805650 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_0_0_0 : visit highTest midParts 6 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_0_0_1 : visit highTest midParts 402 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_0_1_0 : visit highTest midParts 66 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_0_1_1 : visit highTest midParts 4422 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_1_0_0 : visit highTest midParts 42 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_1_0_1 : visit highTest midParts 2814 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_1_1_0 : visit highTest midParts 462 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_1_1_1 : visit highTest midParts 30954 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_2_0_0 : visit highTest midParts 294 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_2_0_1 : visit highTest midParts 19698 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_2_1_0 : visit highTest midParts 3234 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_0_2_1_1 : visit highTest midParts 216678 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_0_0_0 : visit highTest midParts 30 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_0_0_1 : visit highTest midParts 2010 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_0_1_0 : visit highTest midParts 330 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_0_1_1 : visit highTest midParts 22110 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_1_0_0 : visit highTest midParts 210 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_1_0_1 : visit highTest midParts 14070 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_1_1_0 : visit highTest midParts 2310 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_1_1_1 : visit highTest midParts 154770 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_2_0_0 : visit highTest midParts 1470 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_2_0_1 : visit highTest midParts 98490 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_2_1_0 : visit highTest midParts 16170 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_1_2_1_1 : visit highTest midParts 1083390 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_0_0_0 : visit highTest midParts 150 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_0_0_1 : visit highTest midParts 10050 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_0_1_0 : visit highTest midParts 1650 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_0_1_1 : visit highTest midParts 110550 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_1_0_0 : visit highTest midParts 1050 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_1_0_1 : visit highTest midParts 70350 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_1_1_0 : visit highTest midParts 11550 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_1_1_1 : visit highTest midParts 773850 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_2_0_0 : visit highTest midParts 7350 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_2_0_1 : visit highTest midParts 492450 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_2_1_0 : visit highTest midParts 80850 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_1_2_2_1_1 : visit highTest midParts 5416950 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_0_0_0 : visit highTest midParts 18 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_0_0_1 : visit highTest midParts 1206 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_0_1_0 : visit highTest midParts 198 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_0_1_1 : visit highTest midParts 13266 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_1_0_0 : visit highTest midParts 126 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_1_0_1 : visit highTest midParts 8442 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_1_1_0 : visit highTest midParts 1386 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_1_1_1 : visit highTest midParts 92862 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_2_0_0 : visit highTest midParts 882 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_2_0_1 : visit highTest midParts 59094 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_2_1_0 : visit highTest midParts 9702 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_0_2_1_1 : visit highTest midParts 650034 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_0_0_0 : visit highTest midParts 90 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_0_0_1 : visit highTest midParts 6030 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_0_1_0 : visit highTest midParts 990 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_0_1_1 : visit highTest midParts 66330 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_1_0_0 : visit highTest midParts 630 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_1_0_1 : visit highTest midParts 42210 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_1_1_0 : visit highTest midParts 6930 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_1_1_1 : visit highTest midParts 464310 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_2_0_0 : visit highTest midParts 4410 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_2_0_1 : visit highTest midParts 295470 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_2_1_0 : visit highTest midParts 48510 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_1_2_1_1 : visit highTest midParts 3250170 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_0_0_0 : visit highTest midParts 450 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_0_0_1 : visit highTest midParts 30150 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_0_1_0 : visit highTest midParts 4950 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_0_1_1 : visit highTest midParts 331650 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_1_0_0 : visit highTest midParts 3150 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_1_0_1 : visit highTest midParts 211050 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_1_1_0 : visit highTest midParts 34650 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_1_1_1 : visit highTest midParts 2321550 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_2_0_0 : visit highTest midParts 22050 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_2_0_1 : visit highTest midParts 1477350 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_2_1_0 : visit highTest midParts 242550 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_2_2_2_1_1 : visit highTest midParts 16250850 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_0_0_0 : visit highTest midParts 54 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_0_0_1 : visit highTest midParts 3618 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_0_1_0 : visit highTest midParts 594 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_0_1_1 : visit highTest midParts 39798 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_1_0_0 : visit highTest midParts 378 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_1_0_1 : visit highTest midParts 25326 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_1_1_0 : visit highTest midParts 4158 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_1_1_1 : visit highTest midParts 278586 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_2_0_0 : visit highTest midParts 2646 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_2_0_1 : visit highTest midParts 177282 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_2_1_0 : visit highTest midParts 29106 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_0_2_1_1 : visit highTest midParts 1950102 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_0_0_0 : visit highTest midParts 270 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_0_0_1 : visit highTest midParts 18090 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_0_1_0 : visit highTest midParts 2970 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_0_1_1 : visit highTest midParts 198990 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_1_0_0 : visit highTest midParts 1890 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_1_0_1 : visit highTest midParts 126630 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_1_1_0 : visit highTest midParts 20790 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_1_1_1 : visit highTest midParts 1392930 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_2_0_0 : visit highTest midParts 13230 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_2_0_1 : visit highTest midParts 886410 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_2_1_0 : visit highTest midParts 145530 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_1_2_1_1 : visit highTest midParts 9750510 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_0_0_0 : visit highTest midParts 1350 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_0_0_1 : visit highTest midParts 90450 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_0_1_0 : visit highTest midParts 14850 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_0_1_1 : visit highTest midParts 994950 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_1_0_0 : visit highTest midParts 9450 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_1_0_1 : visit highTest midParts 633150 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_1_1_0 : visit highTest midParts 103950 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_1_1_1 : visit highTest midParts 6964650 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_2_0_0 : visit highTest midParts 66150 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_2_0_1 : visit highTest midParts 4432050 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_2_1_0 : visit highTest midParts 727650 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_1_3_2_2_1_1 : visit highTest midParts 48752550 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem top_0 : visit highTest tailParts (2 ^ 0) = true :=
  chk_p3 1
    (chk_p5 1
      (chk_p7 1 (chk_p11 1 (chk_p67 1 c_0_0_0_0_0_0 c_0_0_0_0_0_1)
          (chk_p67 11 c_0_0_0_0_1_0 c_0_0_0_0_1_1))
        (chk_p11 7 (chk_p67 7 c_0_0_0_1_0_0 c_0_0_0_1_0_1)
          (chk_p67 77 c_0_0_0_1_1_0 c_0_0_0_1_1_1))
        (chk_p11 49 (chk_p67 49 c_0_0_0_2_0_0 c_0_0_0_2_0_1)
          (chk_p67 539 c_0_0_0_2_1_0 c_0_0_0_2_1_1)))
      (chk_p7 5 (chk_p11 5 (chk_p67 5 c_0_0_1_0_0_0 c_0_0_1_0_0_1)
          (chk_p67 55 c_0_0_1_0_1_0 c_0_0_1_0_1_1))
        (chk_p11 35 (chk_p67 35 c_0_0_1_1_0_0 c_0_0_1_1_0_1)
          (chk_p67 385 c_0_0_1_1_1_0 c_0_0_1_1_1_1))
        (chk_p11 245 (chk_p67 245 c_0_0_1_2_0_0 c_0_0_1_2_0_1)
          (chk_p67 2695 c_0_0_1_2_1_0 c_0_0_1_2_1_1)))
      (chk_p7 25 (chk_p11 25 (chk_p67 25 c_0_0_2_0_0_0 c_0_0_2_0_0_1)
          (chk_p67 275 c_0_0_2_0_1_0 c_0_0_2_0_1_1))
        (chk_p11 175 (chk_p67 175 c_0_0_2_1_0_0 c_0_0_2_1_0_1)
          (chk_p67 1925 c_0_0_2_1_1_0 c_0_0_2_1_1_1))
        (chk_p11 1225 (chk_p67 1225 c_0_0_2_2_0_0 c_0_0_2_2_0_1)
          (chk_p67 13475 c_0_0_2_2_1_0 c_0_0_2_2_1_1))))
    (chk_p5 3
      (chk_p7 3 (chk_p11 3 (chk_p67 3 c_0_1_0_0_0_0 c_0_1_0_0_0_1)
          (chk_p67 33 c_0_1_0_0_1_0 c_0_1_0_0_1_1))
        (chk_p11 21 (chk_p67 21 c_0_1_0_1_0_0 c_0_1_0_1_0_1)
          (chk_p67 231 c_0_1_0_1_1_0 c_0_1_0_1_1_1))
        (chk_p11 147 (chk_p67 147 c_0_1_0_2_0_0 c_0_1_0_2_0_1)
          (chk_p67 1617 c_0_1_0_2_1_0 c_0_1_0_2_1_1)))
      (chk_p7 15 (chk_p11 15 (chk_p67 15 c_0_1_1_0_0_0 c_0_1_1_0_0_1)
          (chk_p67 165 c_0_1_1_0_1_0 c_0_1_1_0_1_1))
        (chk_p11 105 (chk_p67 105 c_0_1_1_1_0_0 c_0_1_1_1_0_1)
          (chk_p67 1155 c_0_1_1_1_1_0 c_0_1_1_1_1_1))
        (chk_p11 735 (chk_p67 735 c_0_1_1_2_0_0 c_0_1_1_2_0_1)
          (chk_p67 8085 c_0_1_1_2_1_0 c_0_1_1_2_1_1)))
      (chk_p7 75 (chk_p11 75 (chk_p67 75 c_0_1_2_0_0_0 c_0_1_2_0_0_1)
          (chk_p67 825 c_0_1_2_0_1_0 c_0_1_2_0_1_1))
        (chk_p11 525 (chk_p67 525 c_0_1_2_1_0_0 c_0_1_2_1_0_1)
          (chk_p67 5775 c_0_1_2_1_1_0 c_0_1_2_1_1_1))
        (chk_p11 3675 (chk_p67 3675 c_0_1_2_2_0_0 c_0_1_2_2_0_1)
          (chk_p67 40425 c_0_1_2_2_1_0 c_0_1_2_2_1_1))))
    (chk_p5 9
      (chk_p7 9 (chk_p11 9 (chk_p67 9 c_0_2_0_0_0_0 c_0_2_0_0_0_1)
          (chk_p67 99 c_0_2_0_0_1_0 c_0_2_0_0_1_1))
        (chk_p11 63 (chk_p67 63 c_0_2_0_1_0_0 c_0_2_0_1_0_1)
          (chk_p67 693 c_0_2_0_1_1_0 c_0_2_0_1_1_1))
        (chk_p11 441 (chk_p67 441 c_0_2_0_2_0_0 c_0_2_0_2_0_1)
          (chk_p67 4851 c_0_2_0_2_1_0 c_0_2_0_2_1_1)))
      (chk_p7 45 (chk_p11 45 (chk_p67 45 c_0_2_1_0_0_0 c_0_2_1_0_0_1)
          (chk_p67 495 c_0_2_1_0_1_0 c_0_2_1_0_1_1))
        (chk_p11 315 (chk_p67 315 c_0_2_1_1_0_0 c_0_2_1_1_0_1)
          (chk_p67 3465 c_0_2_1_1_1_0 c_0_2_1_1_1_1))
        (chk_p11 2205 (chk_p67 2205 c_0_2_1_2_0_0 c_0_2_1_2_0_1)
          (chk_p67 24255 c_0_2_1_2_1_0 c_0_2_1_2_1_1)))
      (chk_p7 225 (chk_p11 225 (chk_p67 225 c_0_2_2_0_0_0 c_0_2_2_0_0_1)
          (chk_p67 2475 c_0_2_2_0_1_0 c_0_2_2_0_1_1))
        (chk_p11 1575 (chk_p67 1575 c_0_2_2_1_0_0 c_0_2_2_1_0_1)
          (chk_p67 17325 c_0_2_2_1_1_0 c_0_2_2_1_1_1))
        (chk_p11 11025 (chk_p67 11025 c_0_2_2_2_0_0 c_0_2_2_2_0_1)
          (chk_p67 121275 c_0_2_2_2_1_0 c_0_2_2_2_1_1))))
    (chk_p5 27
      (chk_p7 27 (chk_p11 27 (chk_p67 27 c_0_3_0_0_0_0 c_0_3_0_0_0_1)
          (chk_p67 297 c_0_3_0_0_1_0 c_0_3_0_0_1_1))
        (chk_p11 189 (chk_p67 189 c_0_3_0_1_0_0 c_0_3_0_1_0_1)
          (chk_p67 2079 c_0_3_0_1_1_0 c_0_3_0_1_1_1))
        (chk_p11 1323 (chk_p67 1323 c_0_3_0_2_0_0 c_0_3_0_2_0_1)
          (chk_p67 14553 c_0_3_0_2_1_0 c_0_3_0_2_1_1)))
      (chk_p7 135 (chk_p11 135 (chk_p67 135 c_0_3_1_0_0_0 c_0_3_1_0_0_1)
          (chk_p67 1485 c_0_3_1_0_1_0 c_0_3_1_0_1_1))
        (chk_p11 945 (chk_p67 945 c_0_3_1_1_0_0 c_0_3_1_1_0_1)
          (chk_p67 10395 c_0_3_1_1_1_0 c_0_3_1_1_1_1))
        (chk_p11 6615 (chk_p67 6615 c_0_3_1_2_0_0 c_0_3_1_2_0_1)
          (chk_p67 72765 c_0_3_1_2_1_0 c_0_3_1_2_1_1)))
      (chk_p7 675 (chk_p11 675 (chk_p67 675 c_0_3_2_0_0_0 c_0_3_2_0_0_1)
          (chk_p67 7425 c_0_3_2_0_1_0 c_0_3_2_0_1_1))
        (chk_p11 4725 (chk_p67 4725 c_0_3_2_1_0_0 c_0_3_2_1_0_1)
          (chk_p67 51975 c_0_3_2_1_1_0 c_0_3_2_1_1_1))
        (chk_p11 33075 (chk_p67 33075 c_0_3_2_2_0_0 c_0_3_2_2_0_1)
          (chk_p67 363825 c_0_3_2_2_1_0 c_0_3_2_2_1_1))))

private theorem top_1 : visit highTest tailParts (2 ^ 1) = true :=
  chk_p3 2
    (chk_p5 2
      (chk_p7 2 (chk_p11 2 (chk_p67 2 c_1_0_0_0_0_0 c_1_0_0_0_0_1)
          (chk_p67 22 c_1_0_0_0_1_0 c_1_0_0_0_1_1))
        (chk_p11 14 (chk_p67 14 c_1_0_0_1_0_0 c_1_0_0_1_0_1)
          (chk_p67 154 c_1_0_0_1_1_0 c_1_0_0_1_1_1))
        (chk_p11 98 (chk_p67 98 c_1_0_0_2_0_0 c_1_0_0_2_0_1)
          (chk_p67 1078 c_1_0_0_2_1_0 c_1_0_0_2_1_1)))
      (chk_p7 10 (chk_p11 10 (chk_p67 10 c_1_0_1_0_0_0 c_1_0_1_0_0_1)
          (chk_p67 110 c_1_0_1_0_1_0 c_1_0_1_0_1_1))
        (chk_p11 70 (chk_p67 70 c_1_0_1_1_0_0 c_1_0_1_1_0_1)
          (chk_p67 770 c_1_0_1_1_1_0 c_1_0_1_1_1_1))
        (chk_p11 490 (chk_p67 490 c_1_0_1_2_0_0 c_1_0_1_2_0_1)
          (chk_p67 5390 c_1_0_1_2_1_0 c_1_0_1_2_1_1)))
      (chk_p7 50 (chk_p11 50 (chk_p67 50 c_1_0_2_0_0_0 c_1_0_2_0_0_1)
          (chk_p67 550 c_1_0_2_0_1_0 c_1_0_2_0_1_1))
        (chk_p11 350 (chk_p67 350 c_1_0_2_1_0_0 c_1_0_2_1_0_1)
          (chk_p67 3850 c_1_0_2_1_1_0 c_1_0_2_1_1_1))
        (chk_p11 2450 (chk_p67 2450 c_1_0_2_2_0_0 c_1_0_2_2_0_1)
          (chk_p67 26950 c_1_0_2_2_1_0 c_1_0_2_2_1_1))))
    (chk_p5 6
      (chk_p7 6 (chk_p11 6 (chk_p67 6 c_1_1_0_0_0_0 c_1_1_0_0_0_1)
          (chk_p67 66 c_1_1_0_0_1_0 c_1_1_0_0_1_1))
        (chk_p11 42 (chk_p67 42 c_1_1_0_1_0_0 c_1_1_0_1_0_1)
          (chk_p67 462 c_1_1_0_1_1_0 c_1_1_0_1_1_1))
        (chk_p11 294 (chk_p67 294 c_1_1_0_2_0_0 c_1_1_0_2_0_1)
          (chk_p67 3234 c_1_1_0_2_1_0 c_1_1_0_2_1_1)))
      (chk_p7 30 (chk_p11 30 (chk_p67 30 c_1_1_1_0_0_0 c_1_1_1_0_0_1)
          (chk_p67 330 c_1_1_1_0_1_0 c_1_1_1_0_1_1))
        (chk_p11 210 (chk_p67 210 c_1_1_1_1_0_0 c_1_1_1_1_0_1)
          (chk_p67 2310 c_1_1_1_1_1_0 c_1_1_1_1_1_1))
        (chk_p11 1470 (chk_p67 1470 c_1_1_1_2_0_0 c_1_1_1_2_0_1)
          (chk_p67 16170 c_1_1_1_2_1_0 c_1_1_1_2_1_1)))
      (chk_p7 150 (chk_p11 150 (chk_p67 150 c_1_1_2_0_0_0 c_1_1_2_0_0_1)
          (chk_p67 1650 c_1_1_2_0_1_0 c_1_1_2_0_1_1))
        (chk_p11 1050 (chk_p67 1050 c_1_1_2_1_0_0 c_1_1_2_1_0_1)
          (chk_p67 11550 c_1_1_2_1_1_0 c_1_1_2_1_1_1))
        (chk_p11 7350 (chk_p67 7350 c_1_1_2_2_0_0 c_1_1_2_2_0_1)
          (chk_p67 80850 c_1_1_2_2_1_0 c_1_1_2_2_1_1))))
    (chk_p5 18
      (chk_p7 18 (chk_p11 18 (chk_p67 18 c_1_2_0_0_0_0 c_1_2_0_0_0_1)
          (chk_p67 198 c_1_2_0_0_1_0 c_1_2_0_0_1_1))
        (chk_p11 126 (chk_p67 126 c_1_2_0_1_0_0 c_1_2_0_1_0_1)
          (chk_p67 1386 c_1_2_0_1_1_0 c_1_2_0_1_1_1))
        (chk_p11 882 (chk_p67 882 c_1_2_0_2_0_0 c_1_2_0_2_0_1)
          (chk_p67 9702 c_1_2_0_2_1_0 c_1_2_0_2_1_1)))
      (chk_p7 90 (chk_p11 90 (chk_p67 90 c_1_2_1_0_0_0 c_1_2_1_0_0_1)
          (chk_p67 990 c_1_2_1_0_1_0 c_1_2_1_0_1_1))
        (chk_p11 630 (chk_p67 630 c_1_2_1_1_0_0 c_1_2_1_1_0_1)
          (chk_p67 6930 c_1_2_1_1_1_0 c_1_2_1_1_1_1))
        (chk_p11 4410 (chk_p67 4410 c_1_2_1_2_0_0 c_1_2_1_2_0_1)
          (chk_p67 48510 c_1_2_1_2_1_0 c_1_2_1_2_1_1)))
      (chk_p7 450 (chk_p11 450 (chk_p67 450 c_1_2_2_0_0_0 c_1_2_2_0_0_1)
          (chk_p67 4950 c_1_2_2_0_1_0 c_1_2_2_0_1_1))
        (chk_p11 3150 (chk_p67 3150 c_1_2_2_1_0_0 c_1_2_2_1_0_1)
          (chk_p67 34650 c_1_2_2_1_1_0 c_1_2_2_1_1_1))
        (chk_p11 22050 (chk_p67 22050 c_1_2_2_2_0_0 c_1_2_2_2_0_1)
          (chk_p67 242550 c_1_2_2_2_1_0 c_1_2_2_2_1_1))))
    (chk_p5 54
      (chk_p7 54 (chk_p11 54 (chk_p67 54 c_1_3_0_0_0_0 c_1_3_0_0_0_1)
          (chk_p67 594 c_1_3_0_0_1_0 c_1_3_0_0_1_1))
        (chk_p11 378 (chk_p67 378 c_1_3_0_1_0_0 c_1_3_0_1_0_1)
          (chk_p67 4158 c_1_3_0_1_1_0 c_1_3_0_1_1_1))
        (chk_p11 2646 (chk_p67 2646 c_1_3_0_2_0_0 c_1_3_0_2_0_1)
          (chk_p67 29106 c_1_3_0_2_1_0 c_1_3_0_2_1_1)))
      (chk_p7 270 (chk_p11 270 (chk_p67 270 c_1_3_1_0_0_0 c_1_3_1_0_0_1)
          (chk_p67 2970 c_1_3_1_0_1_0 c_1_3_1_0_1_1))
        (chk_p11 1890 (chk_p67 1890 c_1_3_1_1_0_0 c_1_3_1_1_0_1)
          (chk_p67 20790 c_1_3_1_1_1_0 c_1_3_1_1_1_1))
        (chk_p11 13230 (chk_p67 13230 c_1_3_1_2_0_0 c_1_3_1_2_0_1)
          (chk_p67 145530 c_1_3_1_2_1_0 c_1_3_1_2_1_1)))
      (chk_p7 1350 (chk_p11 1350 (chk_p67 1350 c_1_3_2_0_0_0 c_1_3_2_0_0_1)
          (chk_p67 14850 c_1_3_2_0_1_0 c_1_3_2_0_1_1))
        (chk_p11 9450 (chk_p67 9450 c_1_3_2_1_0_0 c_1_3_2_1_0_1)
          (chk_p67 103950 c_1_3_2_1_1_0 c_1_3_2_1_1_1))
        (chk_p11 66150 (chk_p67 66150 c_1_3_2_2_0_0 c_1_3_2_2_0_1)
          (chk_p67 727650 c_1_3_2_2_1_0 c_1_3_2_2_1_1))))

private theorem highChecked : ∀ j < 7, (fun j => j ≤ 1) j →
    visit highTest tailParts (2 ^ j) = true := by
  intro j hj hP
  have hP' : j ≤ 1 := hP
  interval_cases j
  · exact top_0
  · exact top_1

private theorem highBound (n k : ℕ) (hn : k ^ 2 < n)
    (ha : 68 ≤ k) (hw : k ≤ 71)
    (hcomp : ∀ p ∈ highPrimes, ∀ i < k, n + i ≠ p)
    (hanchor : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      (fun j => j ≤ 1) ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (highCap k ha hw)
  exact finite_case2 n k 79211881234889091923261227200 68 71 19 highModulus 7 tailParts
    highPrimes highSieves highSieves4 (fun j => j ≤ 1) ha hw hn
    (highLCM k ha hw) (by decide +kernel) (by decide +kernel) (highPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) highChecked hanchor

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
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

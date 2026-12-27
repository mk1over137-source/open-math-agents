import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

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

private theorem c_2_0_0_0_0_0 : visit highTest midParts 4 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_0_0_1 : visit highTest midParts 268 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_0_1_0 : visit highTest midParts 44 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_0_1_1 : visit highTest midParts 2948 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_1_0_0 : visit highTest midParts 28 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_1_0_1 : visit highTest midParts 1876 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_1_1_0 : visit highTest midParts 308 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_1_1_1 : visit highTest midParts 20636 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_2_0_0 : visit highTest midParts 196 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_2_0_1 : visit highTest midParts 13132 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_2_1_0 : visit highTest midParts 2156 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_0_2_1_1 : visit highTest midParts 144452 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_0_0_0 : visit highTest midParts 20 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_0_0_1 : visit highTest midParts 1340 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_0_1_0 : visit highTest midParts 220 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_0_1_1 : visit highTest midParts 14740 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_1_0_0 : visit highTest midParts 140 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_1_0_1 : visit highTest midParts 9380 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_1_1_0 : visit highTest midParts 1540 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_1_1_1 : visit highTest midParts 103180 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_2_0_0 : visit highTest midParts 980 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_2_0_1 : visit highTest midParts 65660 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_2_1_0 : visit highTest midParts 10780 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_1_2_1_1 : visit highTest midParts 722260 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_0_0_0 : visit highTest midParts 100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_0_0_1 : visit highTest midParts 6700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_0_1_0 : visit highTest midParts 1100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_0_1_1 : visit highTest midParts 73700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_1_0_0 : visit highTest midParts 700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_1_0_1 : visit highTest midParts 46900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_1_1_0 : visit highTest midParts 7700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_1_1_1 : visit highTest midParts 515900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_2_0_0 : visit highTest midParts 4900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_2_0_1 : visit highTest midParts 328300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_2_1_0 : visit highTest midParts 53900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_0_2_2_1_1 : visit highTest midParts 3611300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_0_0_0 : visit highTest midParts 12 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_0_0_1 : visit highTest midParts 804 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_0_1_0 : visit highTest midParts 132 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_0_1_1 : visit highTest midParts 8844 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_1_0_0 : visit highTest midParts 84 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_1_0_1 : visit highTest midParts 5628 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_1_1_0 : visit highTest midParts 924 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_1_1_1 : visit highTest midParts 61908 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_2_0_0 : visit highTest midParts 588 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_2_0_1 : visit highTest midParts 39396 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_2_1_0 : visit highTest midParts 6468 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_0_2_1_1 : visit highTest midParts 433356 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_0_0_0 : visit highTest midParts 60 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_0_0_1 : visit highTest midParts 4020 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_0_1_0 : visit highTest midParts 660 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_0_1_1 : visit highTest midParts 44220 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_1_0_0 : visit highTest midParts 420 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_1_0_1 : visit highTest midParts 28140 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_1_1_0 : visit highTest midParts 4620 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_1_1_1 : visit highTest midParts 309540 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_2_0_0 : visit highTest midParts 2940 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_2_0_1 : visit highTest midParts 196980 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_2_1_0 : visit highTest midParts 32340 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_1_2_1_1 : visit highTest midParts 2166780 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_0_0_0 : visit highTest midParts 300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_0_0_1 : visit highTest midParts 20100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_0_1_0 : visit highTest midParts 3300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_0_1_1 : visit highTest midParts 221100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_1_0_0 : visit highTest midParts 2100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_1_0_1 : visit highTest midParts 140700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_1_1_0 : visit highTest midParts 23100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_1_1_1 : visit highTest midParts 1547700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_2_0_0 : visit highTest midParts 14700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_2_0_1 : visit highTest midParts 984900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_2_1_0 : visit highTest midParts 161700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_1_2_2_1_1 : visit highTest midParts 10833900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_0_0_0 : visit highTest midParts 36 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_0_0_1 : visit highTest midParts 2412 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_0_1_0 : visit highTest midParts 396 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_0_1_1 : visit highTest midParts 26532 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_1_0_0 : visit highTest midParts 252 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_1_0_1 : visit highTest midParts 16884 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_1_1_0 : visit highTest midParts 2772 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_1_1_1 : visit highTest midParts 185724 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_2_0_0 : visit highTest midParts 1764 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_2_0_1 : visit highTest midParts 118188 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_2_1_0 : visit highTest midParts 19404 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_0_2_1_1 : visit highTest midParts 1300068 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_0_0_0 : visit highTest midParts 180 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_0_0_1 : visit highTest midParts 12060 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_0_1_0 : visit highTest midParts 1980 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_0_1_1 : visit highTest midParts 132660 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_1_0_0 : visit highTest midParts 1260 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_1_0_1 : visit highTest midParts 84420 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_1_1_0 : visit highTest midParts 13860 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_1_1_1 : visit highTest midParts 928620 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_2_0_0 : visit highTest midParts 8820 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_2_0_1 : visit highTest midParts 590940 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_2_1_0 : visit highTest midParts 97020 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_1_2_1_1 : visit highTest midParts 6500340 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_0_0_0 : visit highTest midParts 900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_0_0_1 : visit highTest midParts 60300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_0_1_0 : visit highTest midParts 9900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_0_1_1 : visit highTest midParts 663300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_1_0_0 : visit highTest midParts 6300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_1_0_1 : visit highTest midParts 422100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_1_1_0 : visit highTest midParts 69300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_1_1_1 : visit highTest midParts 4643100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_2_0_0 : visit highTest midParts 44100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_2_0_1 : visit highTest midParts 2954700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_2_1_0 : visit highTest midParts 485100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_2_2_2_1_1 : visit highTest midParts 32501700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_0_0_0 : visit highTest midParts 108 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_0_0_1 : visit highTest midParts 7236 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_0_1_0 : visit highTest midParts 1188 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_0_1_1 : visit highTest midParts 79596 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_1_0_0 : visit highTest midParts 756 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_1_0_1 : visit highTest midParts 50652 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_1_1_0 : visit highTest midParts 8316 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_1_1_1 : visit highTest midParts 557172 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_2_0_0 : visit highTest midParts 5292 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_2_0_1 : visit highTest midParts 354564 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_2_1_0 : visit highTest midParts 58212 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_0_2_1_1 : visit highTest midParts 3900204 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_0_0_0 : visit highTest midParts 540 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_0_0_1 : visit highTest midParts 36180 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_0_1_0 : visit highTest midParts 5940 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_0_1_1 : visit highTest midParts 397980 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_1_0_0 : visit highTest midParts 3780 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_1_0_1 : visit highTest midParts 253260 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_1_1_0 : visit highTest midParts 41580 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_1_1_1 : visit highTest midParts 2785860 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_2_0_0 : visit highTest midParts 26460 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_2_0_1 : visit highTest midParts 1772820 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_2_1_0 : visit highTest midParts 291060 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_1_2_1_1 : visit highTest midParts 19501020 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_0_0_0 : visit highTest midParts 2700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_0_0_1 : visit highTest midParts 180900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_0_1_0 : visit highTest midParts 29700 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_0_1_1 : visit highTest midParts 1989900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_1_0_0 : visit highTest midParts 18900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_1_0_1 : visit highTest midParts 1266300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_1_1_0 : visit highTest midParts 207900 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_1_1_1 : visit highTest midParts 13929300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_2_0_0 : visit highTest midParts 132300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_2_0_1 : visit highTest midParts 8864100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_2_1_0 : visit highTest midParts 1455300 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_2_3_2_2_1_1 : visit highTest midParts 97505100 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_0_0_0 : visit highTest midParts 8 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_0_0_1 : visit highTest midParts 536 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_0_1_0 : visit highTest midParts 88 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_0_1_1 : visit highTest midParts 5896 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_1_0_0 : visit highTest midParts 56 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_1_0_1 : visit highTest midParts 3752 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_1_1_0 : visit highTest midParts 616 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_1_1_1 : visit highTest midParts 41272 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_2_0_0 : visit highTest midParts 392 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_2_0_1 : visit highTest midParts 26264 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_2_1_0 : visit highTest midParts 4312 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_0_2_1_1 : visit highTest midParts 288904 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_0_0_0 : visit highTest midParts 40 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_0_0_1 : visit highTest midParts 2680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_0_1_0 : visit highTest midParts 440 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_0_1_1 : visit highTest midParts 29480 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_1_0_0 : visit highTest midParts 280 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_1_0_1 : visit highTest midParts 18760 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_1_1_0 : visit highTest midParts 3080 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_1_1_1 : visit highTest midParts 206360 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_2_0_0 : visit highTest midParts 1960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_2_0_1 : visit highTest midParts 131320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_2_1_0 : visit highTest midParts 21560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_1_2_1_1 : visit highTest midParts 1444520 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_0_0_0 : visit highTest midParts 200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_0_0_1 : visit highTest midParts 13400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_0_1_0 : visit highTest midParts 2200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_0_1_1 : visit highTest midParts 147400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_1_0_0 : visit highTest midParts 1400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_1_0_1 : visit highTest midParts 93800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_1_1_0 : visit highTest midParts 15400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_1_1_1 : visit highTest midParts 1031800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_2_0_0 : visit highTest midParts 9800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_2_0_1 : visit highTest midParts 656600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_2_1_0 : visit highTest midParts 107800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_0_2_2_1_1 : visit highTest midParts 7222600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_0_0_0 : visit highTest midParts 24 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_0_0_1 : visit highTest midParts 1608 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_0_1_0 : visit highTest midParts 264 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_0_1_1 : visit highTest midParts 17688 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_1_0_0 : visit highTest midParts 168 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_1_0_1 : visit highTest midParts 11256 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_1_1_0 : visit highTest midParts 1848 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_1_1_1 : visit highTest midParts 123816 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_2_0_0 : visit highTest midParts 1176 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_2_0_1 : visit highTest midParts 78792 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_2_1_0 : visit highTest midParts 12936 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_0_2_1_1 : visit highTest midParts 866712 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_0_0_0 : visit highTest midParts 120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_0_0_1 : visit highTest midParts 8040 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_0_1_0 : visit highTest midParts 1320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_0_1_1 : visit highTest midParts 88440 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_1_0_0 : visit highTest midParts 840 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_1_0_1 : visit highTest midParts 56280 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_1_1_0 : visit highTest midParts 9240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_1_1_1 : visit highTest midParts 619080 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_2_0_0 : visit highTest midParts 5880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_2_0_1 : visit highTest midParts 393960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_2_1_0 : visit highTest midParts 64680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_1_2_1_1 : visit highTest midParts 4333560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_0_0_0 : visit highTest midParts 600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_0_0_1 : visit highTest midParts 40200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_0_1_0 : visit highTest midParts 6600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_0_1_1 : visit highTest midParts 442200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_1_0_0 : visit highTest midParts 4200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_1_0_1 : visit highTest midParts 281400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_1_1_0 : visit highTest midParts 46200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_1_1_1 : visit highTest midParts 3095400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_2_0_0 : visit highTest midParts 29400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_2_0_1 : visit highTest midParts 1969800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_2_1_0 : visit highTest midParts 323400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_1_2_2_1_1 : visit highTest midParts 21667800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_0_0_0 : visit highTest midParts 72 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_0_0_1 : visit highTest midParts 4824 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_0_1_0 : visit highTest midParts 792 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_0_1_1 : visit highTest midParts 53064 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_1_0_0 : visit highTest midParts 504 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_1_0_1 : visit highTest midParts 33768 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_1_1_0 : visit highTest midParts 5544 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_1_1_1 : visit highTest midParts 371448 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_2_0_0 : visit highTest midParts 3528 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_2_0_1 : visit highTest midParts 236376 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_2_1_0 : visit highTest midParts 38808 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_0_2_1_1 : visit highTest midParts 2600136 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_0_0_0 : visit highTest midParts 360 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_0_0_1 : visit highTest midParts 24120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_0_1_0 : visit highTest midParts 3960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_0_1_1 : visit highTest midParts 265320 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_1_0_0 : visit highTest midParts 2520 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_1_0_1 : visit highTest midParts 168840 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_1_1_0 : visit highTest midParts 27720 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_1_1_1 : visit highTest midParts 1857240 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_2_0_0 : visit highTest midParts 17640 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_2_0_1 : visit highTest midParts 1181880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_2_1_0 : visit highTest midParts 194040 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_1_2_1_1 : visit highTest midParts 13000680 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_0_0_0 : visit highTest midParts 1800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_0_0_1 : visit highTest midParts 120600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_0_1_0 : visit highTest midParts 19800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_0_1_1 : visit highTest midParts 1326600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_1_0_0 : visit highTest midParts 12600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_1_0_1 : visit highTest midParts 844200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_1_1_0 : visit highTest midParts 138600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_1_1_1 : visit highTest midParts 9286200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_2_0_0 : visit highTest midParts 88200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_2_0_1 : visit highTest midParts 5909400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_2_1_0 : visit highTest midParts 970200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_2_2_2_1_1 : visit highTest midParts 65003400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_0_0_0 : visit highTest midParts 216 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_0_0_1 : visit highTest midParts 14472 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_0_1_0 : visit highTest midParts 2376 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_0_1_1 : visit highTest midParts 159192 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_1_0_0 : visit highTest midParts 1512 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_1_0_1 : visit highTest midParts 101304 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_1_1_0 : visit highTest midParts 16632 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_1_1_1 : visit highTest midParts 1114344 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_2_0_0 : visit highTest midParts 10584 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_2_0_1 : visit highTest midParts 709128 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_2_1_0 : visit highTest midParts 116424 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_0_2_1_1 : visit highTest midParts 7800408 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_0_0_0 : visit highTest midParts 1080 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_0_0_1 : visit highTest midParts 72360 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_0_1_0 : visit highTest midParts 11880 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_0_1_1 : visit highTest midParts 795960 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_1_0_0 : visit highTest midParts 7560 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_1_0_1 : visit highTest midParts 506520 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_1_1_0 : visit highTest midParts 83160 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_1_1_1 : visit highTest midParts 5571720 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_2_0_0 : visit highTest midParts 52920 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_2_0_1 : visit highTest midParts 3545640 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_2_1_0 : visit highTest midParts 582120 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_1_2_1_1 : visit highTest midParts 39002040 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_0_0_0 : visit highTest midParts 5400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_0_0_1 : visit highTest midParts 361800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_0_1_0 : visit highTest midParts 59400 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_0_1_1 : visit highTest midParts 3979800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_1_0_0 : visit highTest midParts 37800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_1_0_1 : visit highTest midParts 2532600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_1_1_0 : visit highTest midParts 415800 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_1_1_1 : visit highTest midParts 27858600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_2_0_0 : visit highTest midParts 264600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_2_0_1 : visit highTest midParts 17728200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_2_1_0 : visit highTest midParts 2910600 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem c_3_3_2_2_1_1 : visit highTest midParts 195010200 = true := by
  unfold midParts
  apply visit_cons; intro j0 hj0
  apply visit_cons; intro j1 hj1
  apply visit_cons; intro j2 hj2
  apply visit_cons; intro j3 hj3
  apply visit_cons; intro j4 hj4
  apply visit_cons; intro j5 hj5
  apply visit_cons; intro j6 hj6
  interval_cases j0 <;> interval_cases j1 <;> interval_cases j2 <;> interval_cases j3 <;> interval_cases j4 <;> interval_cases j5 <;> interval_cases j6 <;> decide +kernel

private theorem top_2 : visit highTest tailParts (2 ^ 2) = true :=
  chk_p3 4
    (chk_p5 4
      (chk_p7 4 (chk_p11 4 (chk_p67 4 c_2_0_0_0_0_0 c_2_0_0_0_0_1)
          (chk_p67 44 c_2_0_0_0_1_0 c_2_0_0_0_1_1))
        (chk_p11 28 (chk_p67 28 c_2_0_0_1_0_0 c_2_0_0_1_0_1)
          (chk_p67 308 c_2_0_0_1_1_0 c_2_0_0_1_1_1))
        (chk_p11 196 (chk_p67 196 c_2_0_0_2_0_0 c_2_0_0_2_0_1)
          (chk_p67 2156 c_2_0_0_2_1_0 c_2_0_0_2_1_1)))
      (chk_p7 20 (chk_p11 20 (chk_p67 20 c_2_0_1_0_0_0 c_2_0_1_0_0_1)
          (chk_p67 220 c_2_0_1_0_1_0 c_2_0_1_0_1_1))
        (chk_p11 140 (chk_p67 140 c_2_0_1_1_0_0 c_2_0_1_1_0_1)
          (chk_p67 1540 c_2_0_1_1_1_0 c_2_0_1_1_1_1))
        (chk_p11 980 (chk_p67 980 c_2_0_1_2_0_0 c_2_0_1_2_0_1)
          (chk_p67 10780 c_2_0_1_2_1_0 c_2_0_1_2_1_1)))
      (chk_p7 100 (chk_p11 100 (chk_p67 100 c_2_0_2_0_0_0 c_2_0_2_0_0_1)
          (chk_p67 1100 c_2_0_2_0_1_0 c_2_0_2_0_1_1))
        (chk_p11 700 (chk_p67 700 c_2_0_2_1_0_0 c_2_0_2_1_0_1)
          (chk_p67 7700 c_2_0_2_1_1_0 c_2_0_2_1_1_1))
        (chk_p11 4900 (chk_p67 4900 c_2_0_2_2_0_0 c_2_0_2_2_0_1)
          (chk_p67 53900 c_2_0_2_2_1_0 c_2_0_2_2_1_1))))
    (chk_p5 12
      (chk_p7 12 (chk_p11 12 (chk_p67 12 c_2_1_0_0_0_0 c_2_1_0_0_0_1)
          (chk_p67 132 c_2_1_0_0_1_0 c_2_1_0_0_1_1))
        (chk_p11 84 (chk_p67 84 c_2_1_0_1_0_0 c_2_1_0_1_0_1)
          (chk_p67 924 c_2_1_0_1_1_0 c_2_1_0_1_1_1))
        (chk_p11 588 (chk_p67 588 c_2_1_0_2_0_0 c_2_1_0_2_0_1)
          (chk_p67 6468 c_2_1_0_2_1_0 c_2_1_0_2_1_1)))
      (chk_p7 60 (chk_p11 60 (chk_p67 60 c_2_1_1_0_0_0 c_2_1_1_0_0_1)
          (chk_p67 660 c_2_1_1_0_1_0 c_2_1_1_0_1_1))
        (chk_p11 420 (chk_p67 420 c_2_1_1_1_0_0 c_2_1_1_1_0_1)
          (chk_p67 4620 c_2_1_1_1_1_0 c_2_1_1_1_1_1))
        (chk_p11 2940 (chk_p67 2940 c_2_1_1_2_0_0 c_2_1_1_2_0_1)
          (chk_p67 32340 c_2_1_1_2_1_0 c_2_1_1_2_1_1)))
      (chk_p7 300 (chk_p11 300 (chk_p67 300 c_2_1_2_0_0_0 c_2_1_2_0_0_1)
          (chk_p67 3300 c_2_1_2_0_1_0 c_2_1_2_0_1_1))
        (chk_p11 2100 (chk_p67 2100 c_2_1_2_1_0_0 c_2_1_2_1_0_1)
          (chk_p67 23100 c_2_1_2_1_1_0 c_2_1_2_1_1_1))
        (chk_p11 14700 (chk_p67 14700 c_2_1_2_2_0_0 c_2_1_2_2_0_1)
          (chk_p67 161700 c_2_1_2_2_1_0 c_2_1_2_2_1_1))))
    (chk_p5 36
      (chk_p7 36 (chk_p11 36 (chk_p67 36 c_2_2_0_0_0_0 c_2_2_0_0_0_1)
          (chk_p67 396 c_2_2_0_0_1_0 c_2_2_0_0_1_1))
        (chk_p11 252 (chk_p67 252 c_2_2_0_1_0_0 c_2_2_0_1_0_1)
          (chk_p67 2772 c_2_2_0_1_1_0 c_2_2_0_1_1_1))
        (chk_p11 1764 (chk_p67 1764 c_2_2_0_2_0_0 c_2_2_0_2_0_1)
          (chk_p67 19404 c_2_2_0_2_1_0 c_2_2_0_2_1_1)))
      (chk_p7 180 (chk_p11 180 (chk_p67 180 c_2_2_1_0_0_0 c_2_2_1_0_0_1)
          (chk_p67 1980 c_2_2_1_0_1_0 c_2_2_1_0_1_1))
        (chk_p11 1260 (chk_p67 1260 c_2_2_1_1_0_0 c_2_2_1_1_0_1)
          (chk_p67 13860 c_2_2_1_1_1_0 c_2_2_1_1_1_1))
        (chk_p11 8820 (chk_p67 8820 c_2_2_1_2_0_0 c_2_2_1_2_0_1)
          (chk_p67 97020 c_2_2_1_2_1_0 c_2_2_1_2_1_1)))
      (chk_p7 900 (chk_p11 900 (chk_p67 900 c_2_2_2_0_0_0 c_2_2_2_0_0_1)
          (chk_p67 9900 c_2_2_2_0_1_0 c_2_2_2_0_1_1))
        (chk_p11 6300 (chk_p67 6300 c_2_2_2_1_0_0 c_2_2_2_1_0_1)
          (chk_p67 69300 c_2_2_2_1_1_0 c_2_2_2_1_1_1))
        (chk_p11 44100 (chk_p67 44100 c_2_2_2_2_0_0 c_2_2_2_2_0_1)
          (chk_p67 485100 c_2_2_2_2_1_0 c_2_2_2_2_1_1))))
    (chk_p5 108
      (chk_p7 108 (chk_p11 108 (chk_p67 108 c_2_3_0_0_0_0 c_2_3_0_0_0_1)
          (chk_p67 1188 c_2_3_0_0_1_0 c_2_3_0_0_1_1))
        (chk_p11 756 (chk_p67 756 c_2_3_0_1_0_0 c_2_3_0_1_0_1)
          (chk_p67 8316 c_2_3_0_1_1_0 c_2_3_0_1_1_1))
        (chk_p11 5292 (chk_p67 5292 c_2_3_0_2_0_0 c_2_3_0_2_0_1)
          (chk_p67 58212 c_2_3_0_2_1_0 c_2_3_0_2_1_1)))
      (chk_p7 540 (chk_p11 540 (chk_p67 540 c_2_3_1_0_0_0 c_2_3_1_0_0_1)
          (chk_p67 5940 c_2_3_1_0_1_0 c_2_3_1_0_1_1))
        (chk_p11 3780 (chk_p67 3780 c_2_3_1_1_0_0 c_2_3_1_1_0_1)
          (chk_p67 41580 c_2_3_1_1_1_0 c_2_3_1_1_1_1))
        (chk_p11 26460 (chk_p67 26460 c_2_3_1_2_0_0 c_2_3_1_2_0_1)
          (chk_p67 291060 c_2_3_1_2_1_0 c_2_3_1_2_1_1)))
      (chk_p7 2700 (chk_p11 2700 (chk_p67 2700 c_2_3_2_0_0_0 c_2_3_2_0_0_1)
          (chk_p67 29700 c_2_3_2_0_1_0 c_2_3_2_0_1_1))
        (chk_p11 18900 (chk_p67 18900 c_2_3_2_1_0_0 c_2_3_2_1_0_1)
          (chk_p67 207900 c_2_3_2_1_1_0 c_2_3_2_1_1_1))
        (chk_p11 132300 (chk_p67 132300 c_2_3_2_2_0_0 c_2_3_2_2_0_1)
          (chk_p67 1455300 c_2_3_2_2_1_0 c_2_3_2_2_1_1))))

private theorem top_3 : visit highTest tailParts (2 ^ 3) = true :=
  chk_p3 8
    (chk_p5 8
      (chk_p7 8 (chk_p11 8 (chk_p67 8 c_3_0_0_0_0_0 c_3_0_0_0_0_1)
          (chk_p67 88 c_3_0_0_0_1_0 c_3_0_0_0_1_1))
        (chk_p11 56 (chk_p67 56 c_3_0_0_1_0_0 c_3_0_0_1_0_1)
          (chk_p67 616 c_3_0_0_1_1_0 c_3_0_0_1_1_1))
        (chk_p11 392 (chk_p67 392 c_3_0_0_2_0_0 c_3_0_0_2_0_1)
          (chk_p67 4312 c_3_0_0_2_1_0 c_3_0_0_2_1_1)))
      (chk_p7 40 (chk_p11 40 (chk_p67 40 c_3_0_1_0_0_0 c_3_0_1_0_0_1)
          (chk_p67 440 c_3_0_1_0_1_0 c_3_0_1_0_1_1))
        (chk_p11 280 (chk_p67 280 c_3_0_1_1_0_0 c_3_0_1_1_0_1)
          (chk_p67 3080 c_3_0_1_1_1_0 c_3_0_1_1_1_1))
        (chk_p11 1960 (chk_p67 1960 c_3_0_1_2_0_0 c_3_0_1_2_0_1)
          (chk_p67 21560 c_3_0_1_2_1_0 c_3_0_1_2_1_1)))
      (chk_p7 200 (chk_p11 200 (chk_p67 200 c_3_0_2_0_0_0 c_3_0_2_0_0_1)
          (chk_p67 2200 c_3_0_2_0_1_0 c_3_0_2_0_1_1))
        (chk_p11 1400 (chk_p67 1400 c_3_0_2_1_0_0 c_3_0_2_1_0_1)
          (chk_p67 15400 c_3_0_2_1_1_0 c_3_0_2_1_1_1))
        (chk_p11 9800 (chk_p67 9800 c_3_0_2_2_0_0 c_3_0_2_2_0_1)
          (chk_p67 107800 c_3_0_2_2_1_0 c_3_0_2_2_1_1))))
    (chk_p5 24
      (chk_p7 24 (chk_p11 24 (chk_p67 24 c_3_1_0_0_0_0 c_3_1_0_0_0_1)
          (chk_p67 264 c_3_1_0_0_1_0 c_3_1_0_0_1_1))
        (chk_p11 168 (chk_p67 168 c_3_1_0_1_0_0 c_3_1_0_1_0_1)
          (chk_p67 1848 c_3_1_0_1_1_0 c_3_1_0_1_1_1))
        (chk_p11 1176 (chk_p67 1176 c_3_1_0_2_0_0 c_3_1_0_2_0_1)
          (chk_p67 12936 c_3_1_0_2_1_0 c_3_1_0_2_1_1)))
      (chk_p7 120 (chk_p11 120 (chk_p67 120 c_3_1_1_0_0_0 c_3_1_1_0_0_1)
          (chk_p67 1320 c_3_1_1_0_1_0 c_3_1_1_0_1_1))
        (chk_p11 840 (chk_p67 840 c_3_1_1_1_0_0 c_3_1_1_1_0_1)
          (chk_p67 9240 c_3_1_1_1_1_0 c_3_1_1_1_1_1))
        (chk_p11 5880 (chk_p67 5880 c_3_1_1_2_0_0 c_3_1_1_2_0_1)
          (chk_p67 64680 c_3_1_1_2_1_0 c_3_1_1_2_1_1)))
      (chk_p7 600 (chk_p11 600 (chk_p67 600 c_3_1_2_0_0_0 c_3_1_2_0_0_1)
          (chk_p67 6600 c_3_1_2_0_1_0 c_3_1_2_0_1_1))
        (chk_p11 4200 (chk_p67 4200 c_3_1_2_1_0_0 c_3_1_2_1_0_1)
          (chk_p67 46200 c_3_1_2_1_1_0 c_3_1_2_1_1_1))
        (chk_p11 29400 (chk_p67 29400 c_3_1_2_2_0_0 c_3_1_2_2_0_1)
          (chk_p67 323400 c_3_1_2_2_1_0 c_3_1_2_2_1_1))))
    (chk_p5 72
      (chk_p7 72 (chk_p11 72 (chk_p67 72 c_3_2_0_0_0_0 c_3_2_0_0_0_1)
          (chk_p67 792 c_3_2_0_0_1_0 c_3_2_0_0_1_1))
        (chk_p11 504 (chk_p67 504 c_3_2_0_1_0_0 c_3_2_0_1_0_1)
          (chk_p67 5544 c_3_2_0_1_1_0 c_3_2_0_1_1_1))
        (chk_p11 3528 (chk_p67 3528 c_3_2_0_2_0_0 c_3_2_0_2_0_1)
          (chk_p67 38808 c_3_2_0_2_1_0 c_3_2_0_2_1_1)))
      (chk_p7 360 (chk_p11 360 (chk_p67 360 c_3_2_1_0_0_0 c_3_2_1_0_0_1)
          (chk_p67 3960 c_3_2_1_0_1_0 c_3_2_1_0_1_1))
        (chk_p11 2520 (chk_p67 2520 c_3_2_1_1_0_0 c_3_2_1_1_0_1)
          (chk_p67 27720 c_3_2_1_1_1_0 c_3_2_1_1_1_1))
        (chk_p11 17640 (chk_p67 17640 c_3_2_1_2_0_0 c_3_2_1_2_0_1)
          (chk_p67 194040 c_3_2_1_2_1_0 c_3_2_1_2_1_1)))
      (chk_p7 1800 (chk_p11 1800 (chk_p67 1800 c_3_2_2_0_0_0 c_3_2_2_0_0_1)
          (chk_p67 19800 c_3_2_2_0_1_0 c_3_2_2_0_1_1))
        (chk_p11 12600 (chk_p67 12600 c_3_2_2_1_0_0 c_3_2_2_1_0_1)
          (chk_p67 138600 c_3_2_2_1_1_0 c_3_2_2_1_1_1))
        (chk_p11 88200 (chk_p67 88200 c_3_2_2_2_0_0 c_3_2_2_2_0_1)
          (chk_p67 970200 c_3_2_2_2_1_0 c_3_2_2_2_1_1))))
    (chk_p5 216
      (chk_p7 216 (chk_p11 216 (chk_p67 216 c_3_3_0_0_0_0 c_3_3_0_0_0_1)
          (chk_p67 2376 c_3_3_0_0_1_0 c_3_3_0_0_1_1))
        (chk_p11 1512 (chk_p67 1512 c_3_3_0_1_0_0 c_3_3_0_1_0_1)
          (chk_p67 16632 c_3_3_0_1_1_0 c_3_3_0_1_1_1))
        (chk_p11 10584 (chk_p67 10584 c_3_3_0_2_0_0 c_3_3_0_2_0_1)
          (chk_p67 116424 c_3_3_0_2_1_0 c_3_3_0_2_1_1)))
      (chk_p7 1080 (chk_p11 1080 (chk_p67 1080 c_3_3_1_0_0_0 c_3_3_1_0_0_1)
          (chk_p67 11880 c_3_3_1_0_1_0 c_3_3_1_0_1_1))
        (chk_p11 7560 (chk_p67 7560 c_3_3_1_1_0_0 c_3_3_1_1_0_1)
          (chk_p67 83160 c_3_3_1_1_1_0 c_3_3_1_1_1_1))
        (chk_p11 52920 (chk_p67 52920 c_3_3_1_2_0_0 c_3_3_1_2_0_1)
          (chk_p67 582120 c_3_3_1_2_1_0 c_3_3_1_2_1_1)))
      (chk_p7 5400 (chk_p11 5400 (chk_p67 5400 c_3_3_2_0_0_0 c_3_3_2_0_0_1)
          (chk_p67 59400 c_3_3_2_0_1_0 c_3_3_2_0_1_1))
        (chk_p11 37800 (chk_p67 37800 c_3_3_2_1_0_0 c_3_3_2_1_0_1)
          (chk_p67 415800 c_3_3_2_1_1_0 c_3_3_2_1_1_1))
        (chk_p11 264600 (chk_p67 264600 c_3_3_2_2_0_0 c_3_3_2_2_0_1)
          (chk_p67 2910600 c_3_3_2_2_1_0 c_3_3_2_2_1_1))))

private theorem highChecked : ∀ j < 7, (fun j => 2 ≤ j ∧ j ≤ 3) j →
    visit highTest tailParts (2 ^ j) = true := by
  intro j hj hP
  have hP' : 2 ≤ j ∧ j ≤ 3 := hP
  obtain ⟨hlo, hhi⟩ := hP'
  interval_cases j
  · exact top_2
  · exact top_3

private theorem highBound (n k : ℕ) (hn : k ^ 2 < n)
    (ha : 68 ≤ k) (hw : k ≤ 71)
    (hcomp : ∀ p ∈ highPrimes, ∀ i < k, n + i ≠ p)
    (hanchor : ∃ i ∈ smoothIndices n k, (n + i) ∣ (otherSmooth n k i).lcm (distance i) ∧
      (fun j => 2 ≤ j ∧ j ≤ 3) ((n + i).factorization 2)) :
    (smoothIndices n k).card ≤ (smallPrimes k).card := by
  apply le_trans _ (highCap k ha hw)
  exact finite_case2 n k 79211881234889091923261227200 68 71 19 highModulus 7 tailParts
    highPrimes highSieves highSieves4 (fun j => 2 ≤ j ∧ j ≤ 3) ha hw hn
    (highLCM k ha hw) (by decide +kernel) (by decide +kernel) (highPrimePowers k ha hw) hcomp
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) highChecked hanchor

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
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

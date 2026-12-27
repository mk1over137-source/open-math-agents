import OMAReductions.R_oeis_a290281_R1
import Mathlib

-- Reduction oeis-a290281.R1.H1.R2 of step oeis-a290281.R1.H1
-- Credit: @MonMothma1ABY
-- Source: https://oeis.org/A290281

/-!
# A five-prime exclusion and a two-prime completion test for A290281

Write a putative counterexample as n = a*s*p, with s < p its two largest
prime factors, and write t for the quotient of n-1 by the totient of n.
Set f = phi(a), l = lambda(a), L = lcm(l,s-1), C = L/gcd(L,a*s-1).
The cofactor identity gives d = (a*s-1)/(p-1) and d + a*s = t*f*(s-1) + C.
Because p > s we have d < a, hence 2*f*(s-1) < a*(s+1).

For a with at most three prime factors, the order, coprimality and this
inequality leave only a = 3, 15, 255, 345, 435. They force t = 2 and
s < 512. The kernel checks all remaining cases without an upper bound
on n. Thus any counterexample has at least six distinct prime factors.

For each remaining a the search below is finite. First take 2 ≤ t ≤ 2*a.
The integer J = l*(s-1)/C divides l*(a-1). Compute E = l + J*t*f - J*a.
It is positive and E*(s-1) = J*(a+d), so d divides E*(a-1) + J*a^2.
These two divisor choices recover both s and p by exact division.
The two open cases distinguish whether a/f has already reached t.
No upper bound on a or on the number of its prime factors is assumed.
-/

namespace OMA.R_oeis_a290281_R1_H1_R2


-- Cofactor identity, coprimality proof and largest-prime decomposition adapted
-- from the merged reduction of this same step. The split now permits m = 1.
-- Credit: @i-kacba
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34a7dccf4f87dc578e1b894ecd9c76b2bab781d2/reductions/oeis-a290281.R1.H1.R1.lean


namespace CarmichaelCofactor

open ArithmeticFunction

theorem exponent_dvd_pred {n : ℕ} (h : (n - 1) % n.totient = carmichael n) :
    carmichael n ∣ n - 1 := by
  have hd := Nat.div_add_mod (n - 1) n.totient
  rw [h] at hd
  rw [← hd]
  exact dvd_add (dvd_mul_of_dvd_left (carmichael_dvd_totient n) _) dvd_rfl

theorem coprime_totient {n : ℕ} (hn : 0 < n) (h : (n - 1) % n.totient = carmichael n) :
    n.Coprime n.totient := by
  by_contra hc
  obtain ⟨p, hp, hpn, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  let : NeZero n := ⟨hn.ne'⟩
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.card_units_eq_totient] at hpt
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card p hpt
  have hpl : p ∣ carmichael n := by
    rw [carmichael_eq_exponent', ← hu]
    exact Monoid.order_dvd_exponent u
  have hboth := Nat.dvd_sub hpn (hpl.trans (exponent_dvd_pred h))
  rw [show n - (n - 1) = 1 by omega] at hboth
  exact hp.not_dvd_one hboth

theorem carmichael_prime {p : ℕ} (hp : p.Prime) : carmichael p = p - 1 := by
  by_cases h2 : p = 2
  · subst p
    simpa using carmichael_two_pow_of_le_two (n := 1) (by decide)
  · simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp h2

/-- Removing a prime factor turns the original equation into one on divisors of the cofactor minus one. -/
theorem cofactor_equation {a p t : ℕ} (ha : 0 < a) (hp : p.Prime) (hc : a.Coprime p) :
    (a * p - 1 = t * (a * p).totient + carmichael (a * p)) ↔
      (p - 1 ∣ a - 1 ∧ a + (a - 1) / (p - 1) =
        t * a.totient + (carmichael a).lcm (p - 1) / (p - 1)) := by
  rw [Nat.totient_mul hc, Nat.totient_prime hp, carmichael_mul hc, carmichael_prime hp]
  let b := p - 1
  have hb : 0 < b := Nat.sub_pos_of_lt hp.one_lt
  have hp' : p = b + 1 := by dsimp [b]; omega
  have hl := Nat.div_mul_cancel (Nat.dvd_lcm_right (carmichael a) b)
  have he : a * p - 1 = a * b + (a - 1) := by rw [hp', Nat.mul_add]; simp; omega
  change a * p - 1 = t * (a.totient * b) + (carmichael a).lcm b ↔ _
  conv_lhs => rw [he, ← hl, ← Nat.mul_assoc, ← Nat.add_mul]
  change a * b + (a - 1) = (t * a.totient + (carmichael a).lcm b / b) * b ↔
    b ∣ a - 1 ∧ a + (a - 1) / b = t * a.totient + (carmichael a).lcm b / b
  constructor
  · intro eq
    have hd : b ∣ a - 1 := (Nat.dvd_add_right (Nat.dvd_mul_left b a)).mp (eq ▸ Nat.dvd_mul_left _ _)
    refine ⟨hd, Nat.eq_of_mul_eq_mul_right hb ?_⟩
    rw [Nat.add_mul, Nat.div_mul_cancel hd, eq]
  · rintro ⟨hd, eq⟩
    rw [← eq, Nat.add_mul, Nat.div_mul_cancel hd]

end CarmichaelCofactor
/-- Split off the greatest prime factor of a squarefree number. -/
theorem split_largest_prime {n : ℕ} (hsf : Squarefree n) (hk : 1 ≤ n.primeFactors.card) :
    ∃ m p : ℕ, n = m * p ∧ p.Prime ∧ Squarefree m ∧ m.Coprime p ∧
      n.primeFactors.card = m.primeFactors.card + 1 ∧
      (∀ q ∈ m.primeFactors, q < p) := by
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let p := n.primeFactors.max' hne
  have hp : p ∈ n.primeFactors := Finset.max'_mem _ hne
  let m := ∏ q ∈ n.primeFactors.erase p, q
  have hmul : n = m * p := by
    calc
      n = ∏ q ∈ n.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsf).symm
      _ = m * p := (Finset.prod_erase_mul _ (fun q => q) hp).symm
  have hm_factors : m.primeFactors = n.primeFactors.erase p :=
    Nat.primeFactors_prod (fun _ hq => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))
  have hcard : n.primeFactors.card = m.primeFactors.card + 1 := by
    rw [hm_factors, Finset.card_erase_add_one hp]
  have hsf_mul : Squarefree (m * p) := hmul ▸ hsf
  obtain ⟨hcop, hmsf, _⟩ := Nat.squarefree_mul_iff.mp hsf_mul
  refine ⟨m, p, hmul, Nat.prime_of_mem_primeFactors hp, hmsf, hcop, hcard, ?_⟩
  intro q hq
  obtain ⟨hne_q, hq_mem⟩ := Finset.mem_erase.mp (hm_factors ▸ hq)
  exact lt_of_le_of_ne (Finset.le_max' _ q hq_mem) hne_q

namespace CarmichaelLastPrime

open ArithmeticFunction

private theorem gcd_pred_eq_of_dvd_mul_pred {k m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hk : k ∣ m * p - 1) : k.gcd (p - 1) = k.gcd (m - 1) := by
  have transfer {a b d : ℕ} (ha : 0 < a) (hb : 0 < b)
      (hab : d ∣ a * b - 1) (hdb : d ∣ b - 1) : d ∣ a - 1 := by
    have hsplit : a * b - 1 = a * (b - 1) + (a - 1) := by
      calc
        a * b - 1 = a * ((b - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hb]
        _ = a * (b - 1) + (a - 1) := by rw [Nat.mul_add, mul_one, Nat.add_sub_assoc ha]
    rw [hsplit] at hab
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right hdb a)).mp hab
  apply Nat.dvd_antisymm
  · have hd := Nat.gcd_dvd_left k (p - 1)
    exact Nat.dvd_gcd hd (transfer hm hp (hd.trans hk) (Nat.gcd_dvd_right _ _))
  · have hk' : k ∣ p * m - 1 := by simpa only [mul_comm p m] using hk
    have hd := Nat.gcd_dvd_left k (m - 1)
    exact Nat.dvd_gcd hd (transfer hp hm (hd.trans hk') (Nat.gcd_dvd_right _ _))

/-- The remainder condition determines a positive divisor quotient of the cofactor minus one. -/
theorem last_prime_obstruction {m p : ℕ} (hm : 1 < m) (hp : p.Prime) (hc : m.Coprime p)
    (hrem : (m * p - 1) % (m * p).totient = carmichael (m * p)) :
    ∃ d : ℕ, 0 < d ∧
      d + m = ((m * p - 1) / (m * p).totient) * m.totient +
        carmichael m / (carmichael m).gcd (m - 1) ∧
      (p - 1) * d = m - 1 := by
  have hmpos : 0 < m := by omega
  have hppred : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hcpred : carmichael m ∣ m * p - 1 :=
    (carmichael_dvd (Nat.dvd_mul_right m p)).trans (CarmichaelCofactor.exponent_dvd_pred hrem)
  have hgcd := gcd_pred_eq_of_dvd_mul_pred hmpos hp.pos hcpred
  have hlcm : (carmichael m).lcm (p - 1) / (p - 1) =
      carmichael m / (carmichael m).gcd (m - 1) := by
    rw [Nat.lcm_eq_mul_div, mul_comm (carmichael m) (p - 1),
      Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel_left _ hppred, hgcd]
  have heq : m * p - 1 = ((m * p - 1) / (m * p).totient) * (m * p).totient +
      carmichael (m * p) := by
    simpa only [hrem] using (Nat.div_add_mod' (m * p - 1) (m * p).totient).symm
  obtain ⟨hdvd, hquot⟩ := (CarmichaelCofactor.cofactor_equation hmpos hp hc).mp heq
  refine ⟨(m - 1) / (p - 1), Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hm) hdvd) hppred,
    ?_, Nat.mul_div_cancel_left' hdvd⟩
  rw [← hlcm, add_comm]
  exact hquot

end CarmichaelLastPrime


open ArithmeticFunction

private theorem push {a f c g p b : ℕ} (h : g*a ≤ c*f)
    (_hb : 1 ≤ b) (hp : b ≤ p) :
    ((b-1)*g)*(p*a) ≤ (b*c)*((p-1)*f) := by
  have hh : (b-1)*p ≤ b*(p-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
    omega
  convert Nat.mul_le_mul hh h using 1 <;> ring

private theorem cut {a f c g s b : ℕ} (h : g*a ≤ c*f)
    (hc : 0 < c) (hb : 1 ≤ b) (hs : b ≤ s) (H : 2*g*(b-1) ≥ c*(b+1))
    (bad : 2*f*(s-1) < a*(s+1)) : False := by
  have hh : (b-1)*(s+1) ≤ (b+1)*(s-1) := by
    rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
    rw [Nat.mul_add, Nat.add_mul, mul_one, one_mul]
    omega
  have hh' : 2*g*(b-1)*(a*(s+1)) ≤ c*(b+1)*(2*f*(s-1)) := by
    convert Nat.mul_le_mul_left 2 (Nat.mul_le_mul h hh) using 1 <;> ring
  exact not_lt_of_ge ((Nat.mul_le_mul_right (a*(s+1)) H).trans hh')
    (Nat.mul_lt_mul_of_pos_left bad (Nat.mul_pos hc (by omega)))

private theorem start {p b : ℕ} (_hb : 1 ≤ b) (hp : b ≤ p) :
    (b-1)*p ≤ b*(p-1) := by
  rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
  omega

private theorem nextThree {p : ℕ} (hp : p.Prime) (h : 3 < p)
    (h3 : ¬ 3 ∣ p-1) : p = 5 ∨ p = 11 ∨ p = 17 ∨ 23 ≤ p := by
  by_cases e : 23 ≤ p
  · exact Or.inr (Or.inr (Or.inr e))
  have test : ∀ x : Fin 23, x.val.Prime → 3 < x.val → ¬ 3 ∣ x.val - 1 →
      x.val = 5 ∨ x.val = 11 ∨ x.val = 17 ∨ 23 ≤ x.val := by decide +kernel
  exact test ⟨p, by omega⟩ hp h h3

private theorem shape {a s : ℕ} (sf : Squarefree a)
    (small : a.primeFactors.card ≤ 3) (hs : s.Prime) (hs3 : 3 ≤ s)
    (lt : ∀ p ∈ a.primeFactors, p < s)
    (avoid : ∀ p ∈ a.primeFactors, ∀ q ∈ s :: a.primeFactorsList, ¬ p ∣ q - 1)
    (bad : 2*a.totient*(s-1) < a*(s+1)) :
    (a = 3 ∧ 3 < s) ∨ (a = 15 ∧ 5 < s) ∨ (a = 255 ∧ 17 < s) ∨
    (a = 345 ∧ 23 < s) ∨ (a = 435 ∧ 29 < s) := by
  have nodup := sf.nodup_primeFactorsList
  have len : a.primeFactorsList.length ≤ 3 := by
    rwa [← List.toFinset_card_of_nodup nodup, Nat.toFinset_factors]
  have prod := Nat.prod_primeFactorsList sf.ne_zero
  have phi : a.totient = (a.primeFactorsList.map (fun p => p-1)).prod := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sf,
      Nat.div_self (Nat.pos_of_ne_zero sf.ne_zero), one_mul,
      ← Nat.toFinset_factors, List.prod_toFinset _ nodup]
  have order : a.primeFactorsList.Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨(Nat.primeFactorsList_sorted a).pairwise,
      List.nodup_iff_pairwise_ne.mp nodup⟩).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have ps : ∀ p ∈ a.primeFactorsList, p.Prime ∧ p < s ∧ p % 2 = 1 := by
    intro p h
    have hmem := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr h
    have hp := Nat.prime_of_mem_primeFactors hmem
    refine ⟨hp, lt _ hmem, hp.eq_two_or_odd.resolve_left ?_⟩
    rintro rfl
    exact avoid _ hmem s (by simp) (hs.even_sub_one (by omega)).two_dvd
  have av : ∀ p ∈ a.primeFactorsList, ∀ q ∈ s :: a.primeFactorsList, ¬ p ∣ q-1 :=
    fun p h => avoid _ (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr h)
  rw [phi] at bad
  conv_rhs at bad => rw [← prod]
  have so := hs.eq_two_or_odd.resolve_left (by omega)
  generalize a.primeFactorsList = l at len order ps av bad prod
  rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | ⟨t, tail⟩⟩⟩⟩
  · simp at bad
    omega
  · simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at prod bad
    obtain ⟨hp, hps, po⟩ := ps p (by simp)
    have pp := hp.two_le
    by_cases h : 5 ≤ p
    · exact (cut (start (by decide) h) (by decide) (b:=7) (by decide) (by omega) (by decide) bad).elim
    left; omega
  · simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at prod bad
    obtain ⟨hp, hps, po⟩ := ps p (by simp)
    obtain ⟨hq, hqs, qo⟩ := ps q (by simp)
    have pp := hp.two_le
    have pq := (List.pairwise_cons.mp order).1 q (by simp)
    by_cases h : 5 ≤ p
    · exact (cut (push (start (b:=7) (by decide) (by omega : 7 ≤ q)) (by decide) h)
        (by decide) (b:=9) (by decide) (by omega) (by decide) bad).elim
    have : p = 3 := by omega
    subst p
    have q6 := nextThree hq pq (av 3 (by simp) q (by simp))
    have s6 := nextThree hs hps (av 3 (by simp) s (by simp))
    by_cases g : 11 ≤ q
    · exact (cut (push (start (by decide) g) (b:=3) (p:=3) (by decide) le_rfl)
        (by decide) (b:=17) (by decide) (by omega) (by decide) bad).elim
    right; left; omega
  · simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at prod bad
    obtain ⟨hp, hps, po⟩ := ps p (by simp)
    obtain ⟨hq, hqs, qo⟩ := ps q (by simp)
    obtain ⟨hr, hrs, ro⟩ := ps r (by simp)
    have pp := hp.two_le
    have pq := (List.pairwise_cons.mp order).1 q (by simp)
    have qr := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 r (by simp)
    by_cases h : 5 ≤ p
    · exact (cut (push (push (start (b:=9) (by decide) (by omega : 9 ≤ r))
        (b:=7) (by decide) (by omega : 7 ≤ q)) (by decide) h)
        (by decide) (b:=11) (by decide) (by omega) (by decide) bad).elim
    have : p = 3 := by omega
    subst p
    have q6 := nextThree hq pq (av 3 (by simp) q (by simp))
    have r6 := nextThree hr (by omega) (av 3 (by simp) r (by simp))
    have s6 := nextThree hs hps (av 3 (by simp) s (by simp))
    by_cases g : 11 ≤ q
    · exact (cut (push (push (start (b:=17) (by decide) (by omega : 17 ≤ r)) (by decide) g)
        (b:=3) (p:=3) (by decide) le_rfl)
        (by decide) (b:=23) (by decide) (by omega) (by decide) bad).elim
    have : q = 5 := by omega
    subst q
    by_cases e : 47 ≤ r
    · exact (cut (push (push (start (by decide) e) (b:=5) (p:=5) (by decide) le_rfl)
        (b:=3) (p:=3) (by decide) le_rfl)
        (by decide) (b:=48) (by decide) (by omega) (by decide) bad).elim
    have h5 := av 5 (by simp) r (by simp)
    have smallThird : ∀ x : Fin 47, x.val.Prime → 5 < x.val → ¬ 3 ∣ x.val-1 →
        ¬ 5 ∣ x.val-1 → x.val = 17 ∨ x.val = 23 ∨ x.val = 29 := by decide +kernel
    have casesR : r = 17 ∨ r = 23 ∨ r = 29 :=
      smallThird ⟨r, by omega⟩ hr qr (av 3 (by simp) r (by simp)) h5
    omega
  · simp only [List.length_cons] at len
    omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem certify :
    ∀ r : Fin 5, ∀ i : Fin 512,
    let (a, f, l, b) := ([(3,2,2,3), (15,8,4,5), (255,128,16,17),
       (345,176,44,23), (435,224,28,29)] : List (ℕ × ℕ × ℕ × ℕ))[r.val]!
    let s := i.val
    let L := Nat.lcm l (s-1)
    let d := 2*f*(s-1) + L / Nat.gcd L (a*s-1) - a*s
    b < s → ¬ 3 ∣ s → 0 < d → d < a → ¬ d ∣ a*s-1 := by
  decide +kernel


private theorem bounds {a s t d f l b : ℕ}
    (lo : b < s) (ht : 2 ≤ t)
    (row : (a,f,l,b) = (3,2,2,3) ∨ (a,f,l,b) = (15,8,4,5) ∨
      (a,f,l,b) = (255,128,16,17) ∨ (a,f,l,b) = (345,176,44,23) ∨
      (a,f,l,b) = (435,224,28,29))
    (cutoff : t*f*(s-1) < a*(s+1)) (ns : ¬ 3 ∣ s)
    (hd : 0 < d) (da : d < a) (dv : d ∣ a*s-1)
    (he : d + a*s = t*f*(s-1) + (l.lcm (s-1)) / (l.lcm (s-1)).gcd (a*s-1)) :
    False := by
  have idx : ∃ i : Fin 5, ([(3,2,2,3), (15,8,4,5), (255,128,16,17),
       (345,176,44,23), (435,224,28,29)] : List (ℕ × ℕ × ℕ × ℕ))[i.val]! = (a,f,l,b) := by
    rcases row with e|e|e|e|e
    · exact ⟨0, e.symm⟩
    · exact ⟨1, e.symm⟩
    · exact ⟨2, e.symm⟩
    · exact ⟨3, e.symm⟩
    · exact ⟨4, e.symm⟩
  have upper : ∀ u, u ≤ t → u*f*(s-1) < a*(s+1) :=
    fun u hu => lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)) cutoff
  have h512 : s < 512 := by
    have bound := upper 2 ht
    simp only [Prod.mk.injEq] at row
    rcases row with h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> omega
  have ht2 : t = 2 := by
    by_contra hne
    have bound := upper 3 (by omega)
    simp only [Prod.mk.injEq] at row
    rcases row with h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> omega
  subst t
  obtain ⟨i, hi⟩ := idx
  have hit := certify i ⟨s, h512⟩
  rw [hi] at hit
  have ed : 2*f*(s-1) + (l.lcm (s-1)) / (l.lcm (s-1)).gcd (a*s-1) - a*s = d :=
    by omega
  exact hit lo ns (ed.symm ▸ hd) (ed.symm ▸ da) (ed.symm ▸ dv)


open CarmichaelCofactor

private theorem rows {a s : ℕ}
    (sh : (a = 3 ∧ 3 < s) ∨ (a = 15 ∧ 5 < s) ∨ (a = 255 ∧ 17 < s) ∨
      (a = 345 ∧ 23 < s) ∨ (a = 435 ∧ 29 < s)) :
    ∃ b : ℕ, b < s ∧ 3 ≤ b ∧
      ((a,a.totient,carmichael a,b) = (3,2,2,3) ∨ (a,a.totient,carmichael a,b) = (15,8,4,5) ∨
      (a,a.totient,carmichael a,b) = (255,128,16,17) ∨ (a,a.totient,carmichael a,b) = (345,176,44,23) ∨
      (a,a.totient,carmichael a,b) = (435,224,28,29)) := by
  have a3 := carmichael_prime (p:=3) (by decide)
  have a15 : carmichael 15 = 4 := by
    rw [show 15 = 3 * 5 by decide, carmichael_mul (by decide : Nat.Coprime 3 5),
      a3, carmichael_prime (by decide : Nat.Prime 5)]
    decide
  rcases sh with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · refine ⟨3,h,le_rfl,Or.inl ?_⟩
    rw [a3, Nat.totient_prime (by decide : Nat.Prime 3)]
  · refine ⟨5,h,by decide,Or.inr (Or.inl ?_)⟩
    rw [a15, show 15 = 3*5 by decide, Nat.totient_mul (by decide : Nat.Coprime 3 5),
      Nat.totient_prime (by decide : Nat.Prime 3), Nat.totient_prime (by decide : Nat.Prime 5)]
  · refine ⟨17,h,by decide,Or.inr (Or.inr (Or.inl ?_))⟩
    rw [show 255 = 15*17 by decide, carmichael_mul (by decide : Nat.Coprime 15 17),
      a15, carmichael_prime (by decide : Nat.Prime 17),
      Nat.totient_mul (by decide : Nat.Coprime 15 17), Nat.totient_prime (by decide : Nat.Prime 17)]
    decide +kernel
  · refine ⟨23,h,by decide,Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    rw [show 345 = 15*23 by decide, carmichael_mul (by decide : Nat.Coprime 15 23),
      a15, carmichael_prime (by decide : Nat.Prime 23),
      Nat.totient_mul (by decide : Nat.Coprime 15 23), Nat.totient_prime (by decide : Nat.Prime 23)]
    decide +kernel
  · refine ⟨29,h,by decide,Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
    rw [show 435 = 15*29 by decide, carmichael_mul (by decide : Nat.Coprime 15 29),
      a15, carmichael_prime (by decide : Nat.Prime 29),
      Nat.totient_mul (by decide : Nat.Coprime 15 29), Nat.totient_prime (by decide : Nat.Prime 29)]
    decide +kernel


private theorem exponent_pos {n : ℕ} (hn : 0 < n) : 0 < carmichael n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [carmichael_eq_exponent hn.ne']
  exact Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite

/-- Write m = a*s and n = m*p, where s and p are the two largest primes.
The exact complementary divisor d of m-1 is smaller than a. -/
private theorem shortPrefix {a s p : ℕ} (sf : Squarefree a)
    (hs : s.Prime) (hp : p.Prime) (sp : s < p) (c : a.Coprime s)
    (cp : (a*s).Coprime p)
    (lt : ∀ q ∈ a.primeFactors, q < s)
    (rem : (a*s*p-1) % (a*s*p).totient = carmichael (a*s*p))
    (bad : 2*(a*s*p).totient ≤ a*s*p-1) :
    ∃ t d : ℕ, 2 ≤ t ∧ t ≤ 2*a ∧ 4 ≤ a.primeFactors.card ∧ a.Coprime a.totient ∧
      0 < d ∧ d < a ∧ (p-1)*d = a*s-1 ∧
      d + a*s = t*a.totient*(s-1) + (carmichael a).lcm (s-1) /
        ((carmichael a).lcm (s-1)).gcd (a*s-1) := by
  have ha := Nat.pos_of_ne_zero sf.ne_zero
  have hm : 1 < a*s := hs.one_lt.trans_le (Nat.le_mul_of_pos_left _ ha)
  have hn := Nat.mul_pos (Nat.mul_pos ha hs.pos) hp.pos
  have cop := coprime_totient hn rem
  have cm := Nat.Coprime.of_dvd_left (Nat.dvd_mul_right (a*s) p) cop
  have ca := Nat.Coprime.of_dvd_left (Nat.dvd_mul_right a s) cm
  have hsp : s ∣ a*s*p := dvd_mul_of_dvd_left (Nat.dvd_mul_left s a) _
  have hs3 : 3 ≤ s := by
    have hs2 := hs.two_le
    by_contra! bads
    have e : s = 2 := by omega
    have hpt := Nat.totient_dvd_of_dvd (Nat.dvd_mul_left p (a*s))
    rw [Nat.totient_prime hp] at hpt
    have hd : s ∣ p-1 := by rw [e]; exact (hp.even_sub_one (by omega)).two_dvd
    exact hs.ne_one (Nat.eq_one_of_dvd_coprimes cop hsp (hd.trans hpt))
  have av : ∀ z ∈ a.primeFactors, ∀ q ∈ s :: a.primeFactorsList, ¬ z ∣ q-1 := by
    intro z hz q hq he
    have hqm : q.Prime ∧ q ∣ a*s*p := by
      rcases List.mem_cons.mp hq with rfl|h
      · exact ⟨hs,hsp⟩
      · exact ⟨Nat.prime_of_mem_primeFactorsList h,
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactorsList h) _) _⟩
    have hqt := Nat.totient_dvd_of_dvd hqm.2
    rw [Nat.totient_prime hqm.1] at hqt
    exact (Nat.prime_of_mem_primeFactors hz).ne_one
      (Nat.eq_one_of_dvd_coprimes ca (Nat.dvd_of_mem_primeFactors hz) (he.trans hqt))
  obtain ⟨d,hd,he,hp'⟩ := CarmichaelLastPrime.last_prime_obstruction hm hp cp rem
  let t := (a*s*p-1)/(a*s*p).totient
  have ht : 2 ≤ t := (Nat.le_div_iff_mul_le (Nat.totient_pos.mpr hn)).mpr bad
  have da : d < a := by
    by_contra! he'
    have m := Nat.mul_le_mul (show s ≤ p-1 by omega) he'
    rw [Nat.mul_comm s a] at m
    omega
  rw [Nat.totient_mul c, Nat.totient_prime hs, carmichael_mul c, carmichael_prime hs,
      ← Nat.mul_assoc t] at he
  have bound : t*a.totient*(s-1) < a*(s+1) := by
    rw [Nat.mul_succ, add_comm (a*s) a]
    exact lt_of_le_of_lt ((Nat.le_add_right _ _).trans_eq he.symm) (Nat.add_lt_add_right da _)
  have tmax : t ≤ 2*a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < s-1 by omega)
    calc
      t*(s-1) ≤ t*a.totient*(s-1) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr ha))
      _ ≤ a*(s+1) := bound.le
      _ ≤ a*(2*(s-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*a*(s-1) := by ring
  have card : 4 ≤ a.primeFactors.card := by
    by_contra! small
    have b2 := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)) bound
    have sh := shape sf (by omega) hs hs3 lt av b2
    obtain ⟨b,lo,hb,row⟩ := rows sh
    have nd : ¬ 3 ∣ s := by rw [Nat.dvd_prime hs]; omega
    exact bounds lo ht row bound nd hd da ⟨p-1,by rw [mul_comm d, hp']⟩ he
  exact ⟨t,d,ht,tmax,card,ca.of_dvd_right
    (Nat.totient_dvd_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_mul_right a s) p)),hd,da,hp',he⟩

/-- A divisor of the short prefix controls the entire completion.
The parameters J and d are taken from two finite divisor sets before s or p
needs to be chosen. -/
private theorem twoDivisors {a s d l v : ℕ} (ha : 1 < a) (hs : 1 < s)
    (hl : 0 < l) (_hd : 0 < d) (dv : d ∣ a*s-1)
    (he : d+a*s = v*(s-1) + l.lcm (s-1) / (l.lcm (s-1)).gcd (a*s-1)) :
    ∃ J E : ℕ, 0 < J ∧ J ∣ l*(a-1) ∧ 0 < E ∧ E + J*a = l + J*v ∧
      E*(s-1) = J*(a+d) ∧ d ∣ E*(a-1) + J*a^2 ∧
      J*(l.lcm (s-1) / (l.lcm (s-1)).gcd (a*s-1)) = l*(s-1) := by
  let L := l.lcm (s-1)
  let g := L.gcd (a*s-1)
  let C := L / g
  have sp : 0 < s-1 := by omega
  have lp : 0 < L := Nat.lcm_pos hl sp
  have gd : g ∣ L := Nat.gcd_dvd_left _ _
  have cp : 0 < C := Nat.div_pos (Nat.le_of_dvd lp gd) (Nat.gcd_pos_of_pos_left _ lp)
  obtain ⟨J,hJ⟩ := (Nat.div_dvd_of_dvd gd).trans (Nat.lcm_dvd_mul l (s-1))
  change l*(s-1) = C*J at hJ
  have jp : 0 < J := Nat.pos_of_ne_zero fun h =>
    (Nat.mul_pos hl sp).ne' (by rw [hJ,h,mul_zero])
  have divides : s-1 ∣ C*(a*s-1) := by
    have h₁ : s-1 ∣ C*g := by
      rw [show C*g = L from Nat.div_mul_cancel gd]
      exact Nat.dvd_lcm_right _ _
    exact h₁.trans (mul_dvd_mul_left C (Nat.gcd_dvd_right L (a*s-1)))
  have hja : J ∣ l*(a*s-1) := by
    apply Nat.dvd_of_mul_dvd_mul_left sp
    obtain ⟨u,hu⟩ := divides
    refine ⟨u, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left cp
    calc
      C*((s-1)*(l*(a*s-1))) = (l*(s-1))*(C*(a*s-1)) := by ring
      _ = C*((s-1)*J*u) := by rw [hu,hJ]; ring
  have hj : J ∣ l*(a-1) := by
    have e : a*s-1 = a*(s-1)+(a-1) := by
      rw [Nat.mul_sub_one]
      have h := Nat.le_mul_of_pos_right a (show 0 < s by omega)
      omega
    rw [e, mul_add, mul_left_comm l a, hJ] at hja
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.dvd_mul_left J C) a)).mp hja
  have split : a*s = a*(s-1)+a := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s)]
  change d+a*s = v*(s-1)+C at he
  have bal : (l+J*v)*(s-1) = J*a*(s-1)+J*(a+d) := by
    rw [add_mul, hJ]
    rw [split] at he
    have h := congrArg (fun x => J*x) he
    nlinarith only [h]
  have elt : J*a < l+J*v := by
    suffices J*a*(s-1) < (l+J*v)*(s-1) from Nat.lt_of_mul_lt_mul_right this
    rw [bal]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos jp (by omega))
  let E := l+J*v-J*a
  have ep : 0 < E := Nat.sub_pos_of_lt elt
  have eq : E + J*a = l+J*v := Nat.sub_add_cancel elt.le
  have es : E*(s-1) = J*(a+d) := by
    rw [← eq, add_mul] at bal
    omega
  have ed : d ∣ E*(a-1) + J*a^2 := by
    have ad : d ∣ E*(a*s-1) := dvd_mul_of_dvd_right dv E
    have eq' : E*(a*s-1) = E*(a-1)+J*a^2+J*a*d := by
      rw [split, Nat.add_sub_assoc (show 1 ≤ a by omega), mul_add,
        mul_left_comm E a, es]
      ring
    rw [eq'] at ad
    exact (Nat.dvd_add_left (Nat.dvd_mul_left d (J*a))).mp ad
  exact ⟨J,E,jp,hj,ep,eq,es,ed,(mul_comm J C).trans hJ.symm⟩


/-- All counterexamples have at least six distinct prime factors.
The last two are removed in increasing order s < p with a the product
of all the smaller factors. -/
private theorem largeSupport {n : ℕ} (sf : Squarefree n)
    (rem : (n-1)%n.totient = carmichael n) (bad : 2*n.totient ≤ n-1) :
    6 ≤ n.primeFactors.card ∧
    ∃ a s p t d : ℕ, n = a*s*p ∧ Squarefree a ∧ 4 ≤ a.primeFactors.card ∧
      a.Coprime a.totient ∧ (∀ q ∈ a.primeFactors, q < s) ∧
      s.Prime ∧ a.Coprime s ∧ s < p ∧ p.Prime ∧ (a*s).Coprime p ∧
      2 ≤ t ∧ t ≤ 2*a ∧ 0 < d ∧ d < a ∧ (p-1)*d = a*s-1 ∧
      d + a*s = t*a.totient*(s-1) + (carmichael a).lcm (s-1) /
        ((carmichael a).lcm (s-1)).gcd (a*s-1) := by
  have hn : 1 < n := by
    have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero sf.ne_zero)
    omega
  obtain ⟨m,p,rfl,hp,msf,cp,ncard,ltp⟩ :=
    split_largest_prime sf (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn))
  have hm : 1 < m := by
    by_contra! h
    have e : m = 1 := by have := msf.ne_zero; omega
    rw [e,one_mul,Nat.totient_prime hp] at bad
    have := hp.two_le
    omega
  obtain ⟨a,s,rfl,hs,asf,c,mcard,lts⟩ :=
    split_largest_prime msf (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm))
  have sp := ltp s (Nat.mem_primeFactors.mpr ⟨hs,Nat.dvd_mul_left _ _,msf.ne_zero⟩)
  obtain ⟨t,d,ht,tm,ac,ca,hd,da,pd,he⟩ := shortPrefix asf hs hp sp c cp lts rem bad
  exact ⟨by omega,a,s,p,t,d,rfl,asf,ac,ca,lts,hs,c,sp,hp,cp,ht,tm,hd,da,pd,he⟩


/-- Exclude completions whose short prefix is below the quotient threshold. -/
def H1 : Prop :=
  ∀ a t J E d : ℕ, 1 < a → Squarefree a → 4 ≤ a.primeFactors.card →
    a.Coprime a.totient → 2 ≤ t → t ≤ 2*a → a < t*a.totient →
    0 < J → J ∣ carmichael a * (a-1) → 0 < E → E + J*a = carmichael a + J*(t*a.totient) →
    0 < d → d < a → d ∣ E*(a-1)+J*a^2 → E ∣ J*(a+d) →
    let s := J*(a+d)/E + 1
    s.Prime → (∀ q ∈ a.primeFactors, q < s) → a.Coprime s → d ∣ a*s-1 →
    let p := (a*s-1)/d + 1
    let L := (carmichael a).lcm (s-1)
    s < p → (a*s).Coprime p → L ∣ a*s*p-1 → J*(L / L.gcd (a*s-1)) = carmichael a * (s-1) →
    ¬ p.Prime

/-- Exclude completions whose short prefix has reached the quotient threshold. -/
def H2 : Prop :=
  ∀ a t J E d : ℕ, 1 < a → Squarefree a → 4 ≤ a.primeFactors.card →
    a.Coprime a.totient → 2 ≤ t → t ≤ 2*a → t*a.totient ≤ a →
    0 < J → J ∣ carmichael a * (a-1) → 0 < E → E + J*a = carmichael a + J*(t*a.totient) →
    0 < d → d < a → d ∣ E*(a-1)+J*a^2 → E ∣ J*(a+d) →
    let s := J*(a+d)/E + 1
    s.Prime → (∀ q ∈ a.primeFactors, q < s) → a.Coprime s → d ∣ a*s-1 →
    let p := (a*s-1)/d + 1
    let L := (carmichael a).lcm (s-1)
    s < p → (a*s).Coprime p → L ∣ a*s*p-1 → J*(L / L.gcd (a*s-1)) = carmichael a * (s-1) →
    ¬ p.Prime

theorem main : H1 → H2 → OMA.R_oeis_a290281_R1.H1 := by
  intro h1 h2 n _ sf rem
  by_contra! bad
  change (n-1)%n.totient = Monoid.exponent (ZMod n)ˣ at rem
  rw [← carmichael_eq_exponent sf.ne_zero] at rem
  obtain ⟨_,a,s,p,t,d,rfl,asf,ac,ca,lts,hs,c,sp,hp,cp,ht,tm,hd,da,pd,he⟩ :=
    largeSupport sf rem bad
  have ha : 1 < a := Nat.nonempty_primeFactors.mp (Finset.card_pos.mp (by omega))
  have dv : d ∣ a*s-1 := ⟨p-1,by rw [mul_comm d,pd]⟩
  obtain ⟨J,E,jp,hj,ep,eq,es,ed,matchL⟩ :=
    twoDivisors ha hs.one_lt (exponent_pos (by omega : 0 < a)) hd dv he
  have ev : E ∣ J*(a+d) := ⟨s-1,es.symm⟩
  have findS : J*(a+d)/E + 1 = s := by
    rw [← es, Nat.mul_div_cancel_left _ ep, Nat.sub_add_cancel hs.pos]
  have findP : (a*s-1)/d + 1 = p := by
    rw [← pd, Nat.mul_div_cancel _ hd, Nat.sub_add_cancel hp.pos]
  have level : (carmichael a).lcm (s-1) ∣ a*s*p-1 := by
    have h := (carmichael_dvd (Nat.dvd_mul_right (a*s) p)).trans (exponent_dvd_pred rem)
    rwa [carmichael_mul c, carmichael_prime hs] at h
  have test := match lt_or_ge a (t*a.totient) with
    | .inl h => h1 a t J E d ha asf ac ca ht tm h jp hj ep eq hd da ed ev
    | .inr h => h2 a t J E d ha asf ac ca ht tm h jp hj ep eq hd da ed ev
  rw [findS] at test
  specialize test hs lts c dv
  rw [findP] at test
  exact test sp cp level matchL hp

end OMA.R_oeis_a290281_R1_H1_R2


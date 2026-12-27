import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) ≤ p * p ^ k := by
  rw [mul_sub_one_sigma_prime_pow p k hp, pow_succ']
  exact Nat.sub_le _ _

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]
    linarith
  have hsig := sigma_prime_pow_mul_sub_le p (2 * e) hp
  have hp_sub : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hp_sub

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha := mul_sub_one_sigma_prime_pow p a hp
  have hb := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hsig : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    refine sigma_prime_pow_val p 2 _ hp ?_
    have hp1 : 1 ≤ p := hp.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    zify [hp1, hp3]
    ring
  have hm := sigma_prime_pow_mono p 2 (2 * e) hp (by omega)
  rw [hsig] at hm
  linarith only [hm]

private lemma quad_ratio_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have hA : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have hB : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [hA, hB]

private lemma lo_mono {p e u : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ (2 * e) ≤ u ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h1 := quad_ratio_mono hpu
  have h2 := prime_pow_sigma_lower2 hp he
  have hmul : (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2 ≤ u ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by
    calc (u ^ 2 + u + 1) * p ^ (2 * e) * p ^ 2
        = ((u ^ 2 + u + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (u ^ 2 * (p ^ 2 + p + 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ h1
      _ = u ^ 2 * ((p ^ 2 + p + 1) * p ^ (2 * e)) := by ring
      _ ≤ u ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ h2
      _ = u ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma elim_lower27 {m N D : ℕ} (hm0 : m ≠ 0) (hD : 0 < D)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by omega
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper27 {m N D : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [heq]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma close_ub6 (M1 M2 M3 M4 M5 M6 : ℕ)
    {m p1 p2 p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 : ℕ}
    (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hm2 : m ^ 2 = p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) *
      p4 ^ (2 * e4) * p5 ^ (2 * e5) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)) *
      sigma 1 (p5 ^ (2 * e5)) * sigma 1 (p6 ^ (2 * e6)))
    (h1lt : 1 < M1) (h2lt : 1 < M2) (h3lt : 1 < M3)
    (h4lt : 1 < M4) (h5lt : 1 < M5) (h6lt : 1 < M6)
    (h1le : M1 ≤ p1) (h2le : M2 ≤ p2) (h3le : M3 ≤ p3)
    (h4le : M4 ≤ p4) (h5le : M5 ≤ p5) (h6le : M6 ≤ p6)
    (hrat : 26 * (M1 * M2 * M3 * M4 * M5 * M6) <
      27 * ((M1 - 1) * (M2 - 1) * (M3 - 1) * (M4 - 1) * (M5 - 1) * (M6 - 1))) : False := by
  have hu1 := up_mono (e := e1) hp1 h1lt h1le
  have hu2 := up_mono (e := e2) hp2 h2lt h2le
  have hu3 := up_mono (e := e3) hp3 h3lt h3le
  have hu4 := up_mono (e := e4) hp4 h4lt h4le
  have hu5 := up_mono (e := e5) hp5 h5lt h5le
  have hu6 := up_mono (e := e6) hp6 h6lt h6le
  have hU : ((M1 - 1) * (M2 - 1) * (M3 - 1) * (M4 - 1) * (M5 - 1) * (M6 - 1)) * sigma 1 (m ^ 2) ≤
      (M1 * M2 * M3 * M4 * M5 * M6) * m ^ 2 := by
    calc ((M1 - 1) * (M2 - 1) * (M3 - 1) * (M4 - 1) * (M5 - 1) * (M6 - 1)) * sigma 1 (m ^ 2)
        = ((M1 - 1) * sigma 1 (p1 ^ (2 * e1))) * ((M2 - 1) * sigma 1 (p2 ^ (2 * e2))) *
          ((M3 - 1) * sigma 1 (p3 ^ (2 * e3))) * ((M4 - 1) * sigma 1 (p4 ^ (2 * e4))) *
          ((M5 - 1) * sigma 1 (p5 ^ (2 * e5))) * ((M6 - 1) * sigma 1 (p6 ^ (2 * e6))) := by
            rw [hsig]; ring
      _ ≤ (M1 * p1 ^ (2 * e1)) * (M2 * p2 ^ (2 * e2)) * (M3 * p3 ^ (2 * e3)) *
          (M4 * p4 ^ (2 * e4)) * (M5 * p5 ^ (2 * e5)) * (M6 * p6 ^ (2 * e6)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul hu1 hu2) hu3) hu4) hu5) hu6
      _ = (M1 * M2 * M3 * M4 * M5 * M6) * m ^ 2 := by rw [hm2]; ring
  have hlt1 : M1 - 1 < p1 ^ (2 * e1) :=
    lt_of_lt_of_le (lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) h1le)
      (Nat.le_self_pow (by omega) p1)
  have hle2 : M2 - 1 ≤ p2 ^ (2 * e2) :=
    le_trans (le_trans (Nat.sub_le M2 1) h2le) (Nat.le_self_pow (by omega) p2)
  have hle3 : M3 - 1 ≤ p3 ^ (2 * e3) :=
    le_trans (le_trans (Nat.sub_le M3 1) h3le) (Nat.le_self_pow (by omega) p3)
  have hle4 : M4 - 1 ≤ p4 ^ (2 * e4) :=
    le_trans (le_trans (Nat.sub_le M4 1) h4le) (Nat.le_self_pow (by omega) p4)
  have hle5 : M5 - 1 ≤ p5 ^ (2 * e5) :=
    le_trans (le_trans (Nat.sub_le M5 1) h5le) (Nat.le_self_pow (by omega) p5)
  have hle6 : M6 - 1 ≤ p6 ^ (2 * e6) :=
    le_trans (le_trans (Nat.sub_le M6 1) h6le) (Nat.le_self_pow (by omega) p6)
  have hDm : (M1 - 1) * (M2 - 1) * (M3 - 1) * (M4 - 1) * (M5 - 1) * (M6 - 1) < m ^ 2 := by
    rw [hm2]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le hlt1 hle2 (pow_pos hp2.pos _))
        hle3 (pow_pos hp3.pos _)) hle4 (pow_pos hp4.pos _))
      hle5 (pow_pos hp5.pos _)) hle6 (pow_pos hp6.pos _)
  exact elim_upper27 hm0 heq hDm hU hrat

private lemma close_lb6 (u1 u2 u3 u4 u5 u6 : ℕ)
    {m p1 p2 p3 p4 p5 p6 e1 e2 e3 e4 e5 e6 : ℕ}
    (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hm2 : m ^ 2 = p1 ^ (2 * e1) * p2 ^ (2 * e2) * p3 ^ (2 * e3) *
      p4 ^ (2 * e4) * p5 ^ (2 * e5) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * e1)) * sigma 1 (p2 ^ (2 * e2)) *
      sigma 1 (p3 ^ (2 * e3)) * sigma 1 (p4 ^ (2 * e4)) *
      sigma 1 (p5 ^ (2 * e5)) * sigma 1 (p6 ^ (2 * e6)))
    (h1le : p1 ≤ u1) (h2le : p2 ≤ u2) (h3le : p3 ≤ u3)
    (h4le : p4 ≤ u4) (h5le : p5 ≤ u5) (h6le : p6 ≤ u6)
    (hrat : 27 * (u1 ^ 2 * u2 ^ 2 * u3 ^ 2 * u4 ^ 2 * u5 ^ 2 * u6 ^ 2) ≤
      26 * ((u1 ^ 2 + u1 + 1) * (u2 ^ 2 + u2 + 1) * (u3 ^ 2 + u3 + 1) *
        (u4 ^ 2 + u4 + 1) * (u5 ^ 2 + u5 + 1) * (u6 ^ 2 + u6 + 1))) : False := by
  have hl1 := lo_mono hp1 he1 h1le
  have hl2 := lo_mono hp2 he2 h2le
  have hl3 := lo_mono hp3 he3 h3le
  have hl4 := lo_mono hp4 he4 h4le
  have hl5 := lo_mono hp5 he5 h5le
  have hl6 := lo_mono hp6 he6 h6le
  have hL : ((u1 ^ 2 + u1 + 1) * (u2 ^ 2 + u2 + 1) * (u3 ^ 2 + u3 + 1) *
      (u4 ^ 2 + u4 + 1) * (u5 ^ 2 + u5 + 1) * (u6 ^ 2 + u6 + 1)) * m ^ 2 ≤
      (u1 ^ 2 * u2 ^ 2 * u3 ^ 2 * u4 ^ 2 * u5 ^ 2 * u6 ^ 2) * sigma 1 (m ^ 2) := by
    calc ((u1 ^ 2 + u1 + 1) * (u2 ^ 2 + u2 + 1) * (u3 ^ 2 + u3 + 1) *
            (u4 ^ 2 + u4 + 1) * (u5 ^ 2 + u5 + 1) * (u6 ^ 2 + u6 + 1)) * m ^ 2
        = ((u1 ^ 2 + u1 + 1) * p1 ^ (2 * e1)) * ((u2 ^ 2 + u2 + 1) * p2 ^ (2 * e2)) *
          ((u3 ^ 2 + u3 + 1) * p3 ^ (2 * e3)) * ((u4 ^ 2 + u4 + 1) * p4 ^ (2 * e4)) *
          ((u5 ^ 2 + u5 + 1) * p5 ^ (2 * e5)) * ((u6 ^ 2 + u6 + 1) * p6 ^ (2 * e6)) := by
            rw [hm2]; ring
      _ ≤ (u1 ^ 2 * sigma 1 (p1 ^ (2 * e1))) * (u2 ^ 2 * sigma 1 (p2 ^ (2 * e2))) *
          (u3 ^ 2 * sigma 1 (p3 ^ (2 * e3))) * (u4 ^ 2 * sigma 1 (p4 ^ (2 * e4))) *
          (u5 ^ 2 * sigma 1 (p5 ^ (2 * e5))) * (u6 ^ 2 * sigma 1 (p6 ^ (2 * e6))) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul hl1 hl2) hl3) hl4) hl5) hl6
      _ = (u1 ^ 2 * u2 ^ 2 * u3 ^ 2 * u4 ^ 2 * u5 ^ 2 * u6 ^ 2) * sigma 1 (m ^ 2) := by
            rw [hsig]; ring
  have hDpos : 0 < u1 ^ 2 * u2 ^ 2 * u3 ^ 2 * u4 ^ 2 * u5 ^ 2 * u6 ^ 2 := by
    have hu1 : 0 < u1 := lt_of_lt_of_le hp1.pos h1le
    have hu2 : 0 < u2 := lt_of_lt_of_le hp2.pos h2le
    have hu3 : 0 < u3 := lt_of_lt_of_le hp3.pos h3le
    have hu4 : 0 < u4 := lt_of_lt_of_le hp4.pos h4le
    have hu5 : 0 < u5 := lt_of_lt_of_le hp5.pos h5le
    have hu6 : 0 < u6 := lt_of_lt_of_le hp6.pos h6le
    positivity
  exact elim_lower27 hm0 hDpos heq hL hrat

private lemma omega6_decompose {m : ℕ} (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private lemma factor_m6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45; have h16 := h15.trans h56
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56
  have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
    hcop hp5 hp6 h56 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

private lemma next_prime_167 {q : ℕ} (hq : q.Prime) (hlt : 167 < q) : 173 ≤ q := by
  by_contra h; interval_cases q <;> exact absurd hq (by norm_num)

private lemma next_prime_173 {q : ℕ} (hq : q.Prime) (hlt : 173 < q) : 179 ≤ q := by
  by_contra h; interval_cases q <;> exact absurd hq (by norm_num)

private lemma next_prime_179 {q : ℕ} (hq : q.Prime) (hlt : 179 < q) : 181 ≤ q := by
  by_contra h; interval_cases q; exact absurd hq (by norm_num)

private lemma next_prime_181 {q : ℕ} (hq : q.Prime) (hlt : 181 < q) : 191 ≤ q := by
  by_contra h; interval_cases q <;> exact absurd hq (by norm_num)

private lemma next_prime_191 {q : ℕ} (hq : q.Prime) (hlt : 191 < q) : 193 ≤ q := by
  by_contra h; interval_cases q; exact absurd hq (by norm_num)

private lemma next_prime_193 {q : ℕ} (hq : q.Prime) (hlt : 193 < q) : 197 ≤ q := by
  by_contra h; interval_cases q <;> exact absurd hq (by norm_num)

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro m hodd hc6 hge101 h101d hge167 hle167 _hm3 _hm7 _h841 _h6889 _hs_e
    _hs3 _hs5 _hs7 _hs17 _hs19 _hs29 _hs31 _hs41 _hs43 _hs53 _hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hc6
  have hp1_eq : p1 = 101 := by
    have hmem : 101 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h101d, hm0⟩
    rw [hpf] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hlo : 101 ≤ p1 := hge101 p1 hp1 h1d
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      linarith only [hlo, h12, h23, h34, h45, h56]
  subst hp1_eq
  have hp2_eq : p2 = 167 := by
    obtain ⟨q, hqp, hqd, hqgt, hqle⟩ := hle167
    have hmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hlo : 167 ≤ p2 := hge167 p2 hp2 h2d h12
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      linarith only [hlo, hqgt, hqle, h23, h34, h45, h56]
  subst hp2_eq
  obtain ⟨hm2, hsig⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have he1 : 1 ≤ m.factorization 101 := (hp1.dvd_iff_one_le_factorization hm0).mp h1d
  have he2 : 1 ≤ m.factorization 167 := (hp2.dvd_iff_one_le_factorization hm0).mp h2d
  have he3 : 1 ≤ m.factorization p3 := (hp3.dvd_iff_one_le_factorization hm0).mp h3d
  have he4 : 1 ≤ m.factorization p4 := (hp4.dvd_iff_one_le_factorization hm0).mp h4d
  have he5 : 1 ≤ m.factorization p5 := (hp5.dvd_iff_one_le_factorization hm0).mp h5d
  have he6 : 1 ≤ m.factorization p6 := (hp6.dvd_iff_one_le_factorization hm0).mp h6d
  clear h1d h2d h3d h4d h5d h6d h101d hge101 hge167 hle167 hpf heq_raw hodd hc6
  have hp3_ge : 173 ≤ p3 := next_prime_167 hp3 h23
  by_cases h4_181 : 181 ≤ p4
  · have hp5_ge : 191 ≤ p5 := next_prime_181 hp5 (lt_of_le_of_lt h4_181 h45)
    have hp6_ge : 193 ≤ p6 := next_prime_191 hp6 (lt_of_le_of_lt hp5_ge h56)
    exact close_ub6 101 167 173 181 191 193 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6
      he1 he2 he3 he4 he5 he6 hm2 hsig
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      le_rfl le_rfl hp3_ge h4_181 hp5_ge hp6_ge (by norm_num)
  · have hp4_ge : 179 ≤ p4 := next_prime_173 hp4 (lt_of_le_of_lt hp3_ge h34)
    have hp4_eq : p4 = 179 := by
      have hlt : p4 < 181 := Nat.lt_of_not_ge h4_181
      have hne : p4 ≠ 180 := fun h => absurd (h ▸ hp4) (by norm_num)
      omega
    have hp3_eq : p3 = 173 := by
      by_contra hne
      have h3ge : 179 ≤ p3 := next_prime_173 hp3 (by omega)
      omega
    have hp5_ge : 181 ≤ p5 := next_prime_179 hp5 (by omega)
    by_cases h5_181 : p5 = 181
    · by_cases h6_207 : 207 ≤ p6
      · exact close_ub6 101 167 173 179 181 207 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6
          he1 he2 he3 he4 he5 he6 hm2 hsig
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          le_rfl le_rfl (by omega) (by omega) (by omega) h6_207 (by norm_num)
      · exact close_lb6 101 167 173 179 181 206 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6
          he1 he2 he3 he4 he5 he6 hm2 hsig
          le_rfl le_rfl (by omega) (by omega) (by omega) (by omega) (by norm_num)
    · have hp5_ge191 : 191 ≤ p5 := next_prime_181 hp5 (by omega)
      by_cases h5_191 : p5 = 191
      · have hp6_ge193 : 193 ≤ p6 := next_prime_191 hp6 (by omega)
        by_cases h6_193 : p6 = 193
        · exact close_lb6 101 167 173 179 191 193 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6
            he1 he2 he3 he4 he5 he6 hm2 hsig
            le_rfl le_rfl (by omega) (by omega) (by omega) (by omega) (by norm_num)
        · have hp6_ge197 : 197 ≤ p6 := next_prime_193 hp6 (by omega)
          exact close_ub6 101 167 173 179 191 197 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6
            he1 he2 he3 he4 he5 he6 hm2 hsig
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            le_rfl le_rfl (by omega) (by omega) (by omega) hp6_ge197 (by norm_num)
      · have hp5_ge193 : 193 ≤ p5 := next_prime_191 hp5 (by omega)
        have hp6_ge197 : 197 ≤ p6 := next_prime_193 hp6 (lt_of_le_of_lt hp5_ge193 h56)
        exact close_ub6 101 167 173 179 193 197 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6
          he1 he2 he3 he4 he5 he6 hm2 hsig
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          le_rfl le_rfl (by omega) (by omega) hp5_ge193 hp6_ge197 (by norm_num)

import OMAReductions.R_mo_446494_R3_H2_R1
import Mathlib

-- Step mo-446494.R3.H2.R1.H1: hypothesis H1 of reduction mo-446494.R3.H2.R1 (degrees 10..26).
-- Adapts @para1lel's local 3-adic coefficient argument (ScaledCubes, PR #278838),
-- building on @damred's normalization (PR #269427) and @MonMothma1ABY's reduction (PR #380242).

open Polynomial Finset

namespace ScaledCubes

open OMA.R_mo_446494_R3_H2_R1

/- For an integer-valued polynomial f of degree at most 26, the polynomial
   9 M f(3X) has integer coefficients, where M = 2 · 26! / 3¹⁰ is prime to 3.
   In each Lagrange numerator at least eight factors 3X − j admit cancellation
   of 3. The weights incorporate a ninth cancellation when available. -/
private abbrev M : ℤ := 13659552613138432000000

private def weight (i : Fin 27) : ℤ :=
  2 * (-1) ^ (26 - i.val) * (Nat.choose 26 i.val : ℤ) * (if i.val % 3 = 0 then 1 else 3)

private noncomputable def factor (j : Fin 27) : ℤ[X] :=
  if j.val % 3 = 0 then X - C ((j.val / 3 : ℕ) : ℤ) else C 3 * X - C (j.val : ℤ)

private def value (i j : Fin 27) : ℤ :=
  (if j.val % 3 = 0 then 1 else 3) * ((i.val : ℤ) - j.val)

set_option maxHeartbeats 4000000 in
private lemma diagonal : ∀ i : Fin 27,
    weight i * (∏ j ∈ univ.erase i, value i j) = 3 ^ 26 * (9 * M) := by decide +kernel

private noncomputable def node (i : Fin 27) : ℚ := (i.val : ℚ) / 3

private lemma factor_eval (i j : Fin 27) :
    3 * ((factor j).map (Int.castRingHom ℚ)).eval (node i) = (value i j : ℚ) := by
  unfold factor node value
  split_ifs with h
  · have hj : (j.val : ℚ) = 3 * ((j.val / 3 : ℕ) : ℚ) := by
      exact_mod_cast (show j.val = 3 * (j.val / 3) by omega)
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, Int.coe_castRingHom]
    simp only [Int.cast_one, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    rw [hj]
    ring
  · simp only [Polynomial.map_sub, Polynomial.map_mul, map_X, map_C, eval_sub, eval_mul,
      eval_X, eval_C, Int.coe_castRingHom]
    push_cast
    ring

private noncomputable def basis (i : Fin 27) : ℤ[X] :=
  C (weight i) * ∏ j ∈ univ.erase i, factor j

private lemma basis_eval (i k : Fin 27) :
    ((basis i).map (Int.castRingHom ℚ)).eval (node k) =
      if i = k then 9 * (M : ℚ) else 0 := by
  unfold basis
  rw [Polynomial.map_mul, map_C, Polynomial.map_prod, eval_mul, eval_C, eval_prod]
  apply mul_left_cancel₀ (show (3 : ℚ) ^ 26 ≠ 0 by norm_num)
  rw [mul_left_comm, show (3 : ℚ) ^ 26 = ∏ _j ∈ (univ.erase i), (3 : ℚ) by simp,
    ← Finset.prod_mul_distrib]
  simp only [factor_eval, Int.coe_castRingHom]
  split_ifs with he
  · subst k
    rw [Finset.prod_const, card_erase_of_mem (mem_univ i)]
    norm_num only [card_univ, Fintype.card_fin, Nat.reduceSub]
    exact_mod_cast diagonal i
  · rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm he, mem_univ k⟩)
      (show (value k k : ℚ) = 0 by simp [value]), mul_zero, mul_zero]

private lemma basis_degree (i : Fin 27) : (basis i).natDegree ≤ 26 := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc
    _ ≤ ∑ _j ∈ univ.erase i, 1 := by
      refine sum_le_sum fun j _ => ?_
      unfold factor
      split_ifs
      · rw [natDegree_X_sub_C]
      · exact (natDegree_sub_le _ _).trans (max_le
          ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    _ = 26 := by simp

private lemma integral (f : ℚ[X]) (hd : f.natDegree ≤ 26)
    (hv : ∀ n : ℕ, ∃ w : ℤ, f.eval (n : ℚ) = (w : ℚ)) :
    ∃ F : ℤ[X], F.map (Int.castRingHom ℚ) = C (9 * (M : ℚ)) * f.comp (C 3 * X) := by
  choose a ha using hv
  let F := ∑ i : Fin 27, C (a i.val) * basis i
  have hF : F.natDegree ≤ 26 := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (basis_degree i)
  have hn : Function.Injective node := by
    intro i j h
    apply Fin.ext
    unfold node at h
    exact_mod_cast (div_left_inj' (by norm_num : (3 : ℚ) ≠ 0)).mp h
  refine ⟨F, eq_of_degrees_lt_of_eval_index_eq univ hn.injOn ?_ ?_ ?_⟩
  · apply degree_le_natDegree.trans_lt
    apply Nat.cast_lt.mpr
    simpa using (show (F.map (Int.castRingHom ℚ)).natDegree < 27 from
      lt_of_le_of_lt (natDegree_map_le.trans hF) (by decide))
  · apply degree_le_natDegree.trans_lt
    apply Nat.cast_lt.mpr
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans
      (Nat.mul_le_mul hd ((natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X))))) (by decide)
  · intro k _
    unfold F
    rw [Polynomial.map_sum, eval_finsetSum, sum_eq_single k]
    · rw [Polynomial.map_mul, map_C, eval_mul, eval_C, basis_eval, if_pos rfl,
        eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X,
        show 3 * node k = (k.val : ℚ) by simp [node]; ring, ha]
      exact mul_comm _ _
    · intro i _ h
      rw [Polynomial.map_mul, eval_mul, basis_eval, if_neg h, mul_zero]
    · simp

/- A vector of four integers whose cubes add to 0 modulo 9 has equally
   many +1 and −1 residues. If their squares add to 0 modulo 3, none
   can occur, since the number would then be both even and a multiple of 3. -/
private lemma cube9 (x : ℤ) :
    (x % 3 = 0 ∧ x ^ 3 % 9 = 0) ∨ (x % 3 = 1 ∧ x ^ 3 % 9 = 1) ∨ (x % 3 = 2 ∧ x ^ 3 % 9 = 8) := by
  obtain ⟨q, r, h0, h1, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 3 ∧ x = r + 3 * q :=
    ⟨x / 3, x % 3, by omega, by omega, by omega⟩
  have h : (r + 3 * q) ^ 3 = r ^ 3 + 9 * (r ^ 2 * q + 3 * r * q ^ 2 + 3 * q ^ 3) := by ring
  rw [h]
  interval_cases r <;> omega

private lemma residue (x : ℤ) :
    (x % 3 = 0 ∧ x ^ 2 % 3 = 0 ∧ x ^ 3 % 9 = 0) ∨
    (x ^ 2 % 3 = 1 ∧ (x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8)) := by
  have hs : x ^ 2 % 3 = (x % 3) ^ 2 % 3 :=
    (show x ≡ x % 3 [ZMOD 3] by unfold Int.ModEq; omega).pow 2
  rcases cube9 x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> norm_num [hs, h, h']

private lemma vector_zero (v : Fin 4 → ℤ)
    (hs : 3 ∣ ∑ i, v i ^ 2) (hc : 9 ∣ ∑ i, v i ^ 3) : ∀ i, 3 ∣ v i := by
  rw [Fin.sum_univ_four] at hs hc
  have h0 := residue (v 0)
  have h1 := residue (v 1)
  have h2 := residue (v 2)
  have h3 := residue (v 3)
  suffices 3 ∣ v 0 ∧ 3 ∣ v 1 ∧ 3 ∣ v 2 ∧ 3 ∣ v 3 by
    intro i
    fin_cases i <;> simp_all only [Fin.zero_eta, Fin.reduceFinMk]
  omega

/- Suppose the coefficient at k is 3b and the coefficient at 2k is c.
   Five congruences from degrees 2k, 3k, …, 6k force b and c to vanish
   modulo 3 in all four polynomials. -/
private def sq (x : Fin 3) : ℤ := (x.val : ℤ) ^ 2
private def cb (x : Fin 3) : ℤ := (x.val : ℤ) ^ 3
private def cross (b c : Fin 3) : ℤ := cb b + 6 * (b.val : ℤ) * c.val
private def edge (b c : Fin 3) : ℤ := sq c + sq b * c.val
private def pair (b c : Fin 3) : ℤ := (b.val : ℤ) * sq c

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 4096 in
private lemma finite_pair : ∀ a b c d e f g h : Fin 3,
    (sq a + sq b + sq c + sq d) % 3 = 0 →
    (cb e + cb f + cb g + cb h) % 9 = 0 →
    (cross a e + cross b f + cross c g + cross d h) % 9 = 0 →
    (edge a e + edge b f + edge c g + edge d h) % 3 = 0 →
    (pair a e + pair b f + pair c g + pair d h) % 3 = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by decide +kernel

private def rep (x : ℤ) : Fin 3 := ⟨(x % 3).toNat, by omega⟩

private lemma rep_eq (x : ℤ) : ((rep x).val : ℤ) ≡ x [ZMOD 3] := by
  unfold rep Int.ModEq
  simp only
  omega

private lemma cube_rep (x : ℤ) : ((rep x).val : ℤ) ^ 3 ≡ x ^ 3 [ZMOD 9] := by
  obtain ⟨k, hk⟩ := (rep_eq x).dvd
  let r : ℤ := (rep x).val
  have h : x = r + 3 * k := by unfold r; omega
  refine Int.modEq_iff_dvd.mpr ⟨r ^ 2 * k + 3 * r * k ^ 2 + 3 * k ^ 3, ?_⟩
  change x ^ 3 - r ^ 3 = _
  conv_lhs => lhs; rw [h]
  ring

private lemma transfer {m : ℤ} {u : Fin 4 → ℤ} (v : Fin 4 → ℤ)
    (hu : m ∣ ∑ i, u i) (h : ∀ i, v i ≡ u i [ZMOD m]) :
    (v 0 + v 1 + v 2 + v 3) % m = 0 := by
  have e : ∑ i, v i ≡ 0 [ZMOD m] := (Int.ModEq.sum (fun i _ => h i)).trans
    (Int.modEq_zero_iff_dvd.mpr hu)
  rw [Fin.sum_univ_four] at e
  simpa using e.eq

private lemma paired (b c : Fin 4 → ℤ)
    (h2 : 3 ∣ ∑ i, (c i + b i ^ 2)) (h3 : 9 ∣ ∑ i, (b i ^ 3 + 6 * b i * c i))
    (h4 : 3 ∣ ∑ i, (c i ^ 2 + b i ^ 2 * c i)) (h5 : 3 ∣ ∑ i, b i * c i ^ 2)
    (h6 : 9 ∣ ∑ i, c i ^ 3) : (∀ i, 3 ∣ b i) ∧ (∀ i, 3 ∣ c i) := by
  have hc : 3 ∣ ∑ i, c i := by
    have h : ∑ i, c i ^ 3 - ∑ i, c i ≡ 0 [ZMOD 3] := by
      rw [← Finset.sum_sub_distrib]
      exact Int.modEq_zero_iff_dvd.mpr (dvd_sum (fun i _ => cube3 _))
    unfold Int.ModEq at h
    omega
  rw [Finset.sum_add_distrib] at h2
  have hb : 3 ∣ ∑ i, b i ^ 2 := by omega
  have q2 := transfer (fun i => sq (rep (b i))) hb (fun i => (rep_eq _).pow 2)
  have q6 := transfer (fun i => cb (rep (c i))) h6 (fun i => cube_rep _)
  have q3 := transfer (fun i => cross (rep (b i)) (rep (c i))) h3 (fun i => by
    unfold cross cb
    rw [mul_assoc 6, mul_assoc 6]
    exact (cube_rep _).add (Int.ModEq.of_dvd (show (9:ℤ) ∣ 6*3 by decide)
      (Int.ModEq.mul_left' ((rep_eq _).mul (rep_eq _)))))
  have q4 := transfer (fun i => edge (rep (b i)) (rep (c i))) h4
    (fun i => ((rep_eq _).pow 2).add (((rep_eq _).pow 2).mul (rep_eq _)))
  have q5 := transfer (fun i => pair (rep (b i)) (rep (c i))) h5
    (fun i => (rep_eq _).mul ((rep_eq _).pow 2))
  have q := finite_pair _ _ _ _ _ _ _ _ q2 q6 q3 q4 q5
  have aux (x : ℤ) (hx : rep x = 0) : 3 ∣ x := by
    have h := rep_eq x
    rw [hx] at h
    exact Int.modEq_zero_iff_dvd.mp (by simpa using h.symm)
  rcases q with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
  constructor <;> intro i <;> apply aux <;> fin_cases i <;> assumption

private lemma extract {m d : ℤ} (hd : d ≠ 0) {f : Fin 4 → ℤ} (g : Fin 4 → ℤ)
    (hf : ∑ i, f i = 0) (h : ∀ i, f i ≡ d * g i [ZMOD d * m]) : m ∣ ∑ i, g i := by
  have he : ∑ i, f i ≡ ∑ i, d * g i [ZMOD d * m] := Int.ModEq.sum (fun i _ => h i)
  rw [← Finset.mul_sum, hf] at he
  exact Int.modEq_zero_iff_dvd.mp (Int.ModEq.mul_left_cancel' hd (by rw [mul_zero]; exact he.symm))

/- The Newton polygon of the local polynomial has two potentially
   nonintegral layers after dividing by 9. At a given stage k the lower
   coefficients have valuation ≥ 2 below k/2, and ≥ 1 below k. We need
   only a few low coefficients of the cube, recorded explicitly here. -/
private lemma coeff1 (f : ℤ[X]) :
    (f ^ 3).coeff 1 =
      3 * f.coeff 0 ^ 2 * f.coeff 1 := by
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  ring

private lemma coeff2 (f : ℤ[X]) :
    (f ^ 3).coeff 2 =
      3 * f.coeff 0 ^ 2 * f.coeff 2 + 3 * f.coeff 0 * f.coeff 1 ^ 2 := by
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  ring

private lemma coeff3 (f : ℤ[X]) :
    (f ^ 3).coeff 3 =
      3 * f.coeff 0 ^ 2 * f.coeff 3 + 6 * f.coeff 0 * f.coeff 1 * f.coeff 2 + f.coeff 1 ^ 3 := by
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  ring

private lemma coeff4 (f : ℤ[X]) :
    (f ^ 3).coeff 4 =
      3 * f.coeff 0 ^ 2 * f.coeff 4 + 6 * f.coeff 0 * f.coeff 1 * f.coeff 3 +
      3 * f.coeff 0 * f.coeff 2 ^ 2 + 3 * f.coeff 1 ^ 2 * f.coeff 2 := by
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  ring

private lemma coeff5 (f : ℤ[X]) :
    (f ^ 3).coeff 5 =
      3 * f.coeff 0 ^ 2 * f.coeff 5 + 6 * f.coeff 0 * f.coeff 1 * f.coeff 4 +
      6 * f.coeff 0 * f.coeff 2 * f.coeff 3 + 3 * f.coeff 1 ^ 2 * f.coeff 3 +
      3 * f.coeff 1 * f.coeff 2 ^ 2 := by
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  ring

private lemma coeff6 (f : ℤ[X]) :
    (f ^ 3).coeff 6 =
      3 * f.coeff 0 ^ 2 * f.coeff 6 + 6 * f.coeff 0 * f.coeff 1 * f.coeff 5 +
      6 * f.coeff 0 * f.coeff 2 * f.coeff 4 + 3 * f.coeff 0 * f.coeff 3 ^ 2 +
      3 * f.coeff 1 ^ 2 * f.coeff 4 + 6 * f.coeff 1 * f.coeff 2 * f.coeff 3 + f.coeff 2 ^ 3 := by
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  ring

private lemma coeff8 (f : ℤ[X]) :
    (f ^ 3).coeff 8 =
      3 * f.coeff 0 ^ 2 * f.coeff 8 + 6 * f.coeff 0 * f.coeff 1 * f.coeff 7 +
      6 * f.coeff 0 * f.coeff 2 * f.coeff 6 + 6 * f.coeff 0 * f.coeff 3 * f.coeff 5 +
      3 * f.coeff 0 * f.coeff 4 ^ 2 + 3 * f.coeff 1 ^ 2 * f.coeff 6 +
      6 * f.coeff 1 * f.coeff 2 * f.coeff 5 + 6 * f.coeff 1 * f.coeff 3 * f.coeff 4 +
      3 * f.coeff 2 ^ 2 * f.coeff 4 + 3 * f.coeff 2 * f.coeff 3 ^ 2 := by
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  ring

private lemma coeff9 (f : ℤ[X]) :
    (f ^ 3).coeff 9 =
      3 * f.coeff 0 ^ 2 * f.coeff 9 + 6 * f.coeff 0 * f.coeff 1 * f.coeff 8 +
      6 * f.coeff 0 * f.coeff 2 * f.coeff 7 + 6 * f.coeff 0 * f.coeff 3 * f.coeff 6 +
      6 * f.coeff 0 * f.coeff 4 * f.coeff 5 + 3 * f.coeff 1 ^ 2 * f.coeff 7 +
      6 * f.coeff 1 * f.coeff 2 * f.coeff 6 + 6 * f.coeff 1 * f.coeff 3 * f.coeff 5 +
      3 * f.coeff 1 * f.coeff 4 ^ 2 + 3 * f.coeff 2 ^ 2 * f.coeff 5 +
      6 * f.coeff 2 * f.coeff 3 * f.coeff 4 + f.coeff 3 ^ 3 := by
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  ring

private lemma coeff10 (f : ℤ[X]) :
    (f ^ 3).coeff 10 =
      3 * f.coeff 0 ^ 2 * f.coeff 10 + 6 * f.coeff 0 * f.coeff 1 * f.coeff 9 +
      6 * f.coeff 0 * f.coeff 2 * f.coeff 8 + 6 * f.coeff 0 * f.coeff 3 * f.coeff 7 +
      6 * f.coeff 0 * f.coeff 4 * f.coeff 6 + 3 * f.coeff 0 * f.coeff 5 ^ 2 +
      3 * f.coeff 1 ^ 2 * f.coeff 8 + 6 * f.coeff 1 * f.coeff 2 * f.coeff 7 +
      6 * f.coeff 1 * f.coeff 3 * f.coeff 6 + 6 * f.coeff 1 * f.coeff 4 * f.coeff 5 +
      3 * f.coeff 2 ^ 2 * f.coeff 6 + 6 * f.coeff 2 * f.coeff 3 * f.coeff 5 +
      3 * f.coeff 2 * f.coeff 4 ^ 2 + 3 * f.coeff 3 ^ 2 * f.coeff 4 := by
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  ring

private lemma coeff12 (f : ℤ[X]) :
    (f ^ 3).coeff 12 =
      3 * f.coeff 0 ^ 2 * f.coeff 12 + 6 * f.coeff 0 * f.coeff 1 * f.coeff 11 +
      6 * f.coeff 0 * f.coeff 2 * f.coeff 10 + 6 * f.coeff 0 * f.coeff 3 * f.coeff 9 +
      6 * f.coeff 0 * f.coeff 4 * f.coeff 8 + 6 * f.coeff 0 * f.coeff 5 * f.coeff 7 +
      3 * f.coeff 0 * f.coeff 6 ^ 2 + 3 * f.coeff 1 ^ 2 * f.coeff 10 +
      6 * f.coeff 1 * f.coeff 2 * f.coeff 9 + 6 * f.coeff 1 * f.coeff 3 * f.coeff 8 +
      6 * f.coeff 1 * f.coeff 4 * f.coeff 7 + 6 * f.coeff 1 * f.coeff 5 * f.coeff 6 +
      3 * f.coeff 2 ^ 2 * f.coeff 8 + 6 * f.coeff 2 * f.coeff 3 * f.coeff 7 +
      6 * f.coeff 2 * f.coeff 4 * f.coeff 6 + 3 * f.coeff 2 * f.coeff 5 ^ 2 +
      3 * f.coeff 3 ^ 2 * f.coeff 6 + 6 * f.coeff 3 * f.coeff 4 * f.coeff 5 + f.coeff 4 ^ 3 := by
  norm_num [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  ring

private lemma at1_2 (f : ℤ[X]) {a : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a) :
    (f ^ 3).coeff 2 ≡ 27 * (f.coeff 1 ^ 2) [ZMOD 27 * 3] := by
  rw [coeff2, h0]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at1_3 (f : ℤ[X]) {a : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a) :
    (f ^ 3).coeff 3 ≡ 1 * (f.coeff 1 ^ 3) [ZMOD 1 * 9] := by
  rw [coeff3, h0]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at2_2 (f : ℤ[X]) {a b : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 3 * b) :
    (f ^ 3).coeff 2 ≡ 243 * (f.coeff 2 + b ^ 2) [ZMOD 243 * 3] := by
  rw [coeff2, h0, h1]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at2_3 (f : ℤ[X]) {a b : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 3 * b) :
    (f ^ 3).coeff 3 ≡ 27 * (b ^ 3 + 6 * b * f.coeff 2) [ZMOD 27 * 9] := by
  rw [coeff3, h0, h1]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at2_4 (f : ℤ[X]) {a b : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 3 * b) :
    (f ^ 3).coeff 4 ≡ 27 * (f.coeff 2 ^ 2 + b ^ 2 * f.coeff 2) [ZMOD 27 * 3] := by
  rw [coeff4, h0, h1]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at2_5 (f : ℤ[X]) {a b : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 3 * b) :
    (f ^ 3).coeff 5 ≡ 9 * (b * f.coeff 2 ^ 2) [ZMOD 9 * 3] := by
  rw [coeff5, h0, h1]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at2_6 (f : ℤ[X]) {a b : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 3 * b) :
    (f ^ 3).coeff 6 ≡ 1 * (f.coeff 2 ^ 3) [ZMOD 1 * 9] := by
  rw [coeff6, h0, h1]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at3_2 (f : ℤ[X]) {a b c : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 9 * b)
    (h2 : f.coeff 2 = 3 * c) :
    (f ^ 3).coeff 2 ≡ 729 * (c) [ZMOD 729 * 3] := by
  rw [coeff2, h0, h1, h2]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at3_6 (f : ℤ[X]) {a b c : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 9 * b)
    (h2 : f.coeff 2 = 3 * c) :
    (f ^ 3).coeff 6 ≡ 27 * (f.coeff 3 ^ 2 + c ^ 3) [ZMOD 27 * 3] := by
  rw [coeff6, h0, h1, h2]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at3_9 (f : ℤ[X]) {a b c : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 9 * b)
    (h2 : f.coeff 2 = 3 * c) :
    (f ^ 3).coeff 9 ≡ 1 * (f.coeff 3 ^ 3) [ZMOD 1 * 9] := by
  rw [coeff9, h0, h1, h2]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at4_4 (f : ℤ[X]) {a b c d : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 9 * b)
    (h2 : f.coeff 2 = 3 * c)
    (h3 : f.coeff 3 = 3 * d) :
    (f ^ 3).coeff 4 ≡ 243 * (f.coeff 4 + c ^ 2) [ZMOD 243 * 3] := by
  rw [coeff4, h0, h1, h2, h3]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at4_6 (f : ℤ[X]) {a b c d : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 9 * b)
    (h2 : f.coeff 2 = 3 * c)
    (h3 : f.coeff 3 = 3 * d) :
    (f ^ 3).coeff 6 ≡ 27 * (c ^ 3 + 6 * c * f.coeff 4) [ZMOD 27 * 9] := by
  rw [coeff6, h0, h1, h2, h3]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at4_8 (f : ℤ[X]) {a b c d : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 9 * b)
    (h2 : f.coeff 2 = 3 * c)
    (h3 : f.coeff 3 = 3 * d) :
    (f ^ 3).coeff 8 ≡ 27 * (f.coeff 4 ^ 2 + c ^ 2 * f.coeff 4) [ZMOD 27 * 3] := by
  rw [coeff8, h0, h1, h2, h3]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at4_10 (f : ℤ[X]) {a b c d : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 9 * b)
    (h2 : f.coeff 2 = 3 * c)
    (h3 : f.coeff 3 = 3 * d) :
    (f ^ 3).coeff 10 ≡ 9 * (c * f.coeff 4 ^ 2) [ZMOD 9 * 3] := by
  rw [coeff10, h0, h1, h2, h3]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at4_12 (f : ℤ[X]) {a b c d : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 9 * b)
    (h2 : f.coeff 2 = 3 * c)
    (h3 : f.coeff 3 = 3 * d) :
    (f ^ 3).coeff 12 ≡ 1 * (f.coeff 4 ^ 3) [ZMOD 1 * 9] := by
  rw [coeff12, h0, h1, h2, h3]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at5_1 (f : ℤ[X]) {a b : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 9 * b) :
    (f ^ 3).coeff 1 ≡ 2187 * (b) [ZMOD 2187 * 3] := by
  rw [coeff1, h0, h1]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at5_3 (f : ℤ[X]) {a b c d : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 9 * b)
    (h2 : f.coeff 2 = 9 * c)
    (h3 : f.coeff 3 = 3 * d) :
    (f ^ 3).coeff 3 ≡ 729 * (d + b ^ 3) [ZMOD 729 * 3] := by
  rw [coeff3, h0, h1, h2, h3]
  unfold Int.ModEq
  ring_nf
  omega

private lemma at5_9 (f : ℤ[X]) {a b c d e : ℤ}
    (h0 : f.coeff 0 = 9 + 27 * a)
    (h1 : f.coeff 1 = 9 * b)
    (h2 : f.coeff 2 = 9 * c)
    (h3 : f.coeff 3 = 3 * d)
    (h4 : f.coeff 4 = 3 * e) :
    (f ^ 3).coeff 9 ≡ 27 * (d ^ 3) [ZMOD 27 * 3] := by
  rw [coeff9, h0, h1, h2, h3, h4]
  unfold Int.ModEq
  ring_nf
  omega

private lemma cubes (u : Fin 4 → ℤ) : (3 : ℤ) ∣ (∑ i, u i ^ 3) - ∑ i, u i := by
  rw [← Finset.sum_sub_distrib]
  exact dvd_sum (fun i _ => cube3 _)

/- First force F₁,F₂ to be divisible by 3 and F₁ by 9. Repeating for
   F₂,F₄ requires the intervening F₃ to be divisible by 3, for which the
   only extra cubic term in degree 6 is removed by the degree 2 identity. -/
private lemma slope (F : Fin 4 → ℤ[X]) (hconst : ∀ i, (F i).coeff 0 % 27 = 9)
    (hs : ∀ n : ℕ, 1 < n → ∑ i, (F i ^ 3).coeff n = 0) :
    (6561 : ℤ) ∣ ∑ i, (F i ^ 3).coeff 1 := by
  have hh (i : Fin 4) : ∃ a : ℤ, (F i).coeff 0 = 9 + 27 * a := by
    have := hconst i
    exact ⟨(F i).coeff 0 / 27, by omega⟩
  choose a h0 using hh
  have first : ∀ i, 3 ∣ (F i).coeff 1 := by
    have e2 : 3 ∣ ∑ i, ((F i).coeff 1 ^ 2) :=
      extract (d := 27) (by decide) _ (hs 2 (by decide))
        (fun i => at1_2 (F i) (h0 i))
    have e3 : 9 ∣ ∑ i, ((F i).coeff 1 ^ 3) :=
      extract (d := 1) (by decide) _ (hs 3 (by decide))
        (fun i => at1_3 (F i) (h0 i))
    exact vector_zero (fun i => (F i).coeff 1) e2 e3
  choose b h1 using first
  have second : (∀ i, 3 ∣ b i) ∧ ∀ i, 3 ∣ (F i).coeff 2 := by
    have e2 : 3 ∣ ∑ i, ((F i).coeff 2 + b i ^ 2) :=
      extract (d := 243) (by decide) _ (hs 2 (by decide))
        (fun i => at2_2 (F i) (h0 i) (h1 i))
    have e3 : 9 ∣ ∑ i, (b i ^ 3 + 6 * b i * (F i).coeff 2) :=
      extract (d := 27) (by decide) _ (hs 3 (by decide))
        (fun i => at2_3 (F i) (h0 i) (h1 i))
    have e4 : 3 ∣ ∑ i, ((F i).coeff 2 ^ 2 + b i ^ 2 * (F i).coeff 2) :=
      extract (d := 27) (by decide) _ (hs 4 (by decide))
        (fun i => at2_4 (F i) (h0 i) (h1 i))
    have e5 : 3 ∣ ∑ i, (b i * (F i).coeff 2 ^ 2) :=
      extract (d := 9) (by decide) _ (hs 5 (by decide))
        (fun i => at2_5 (F i) (h0 i) (h1 i))
    have e6 : 9 ∣ ∑ i, ((F i).coeff 2 ^ 3) :=
      extract (d := 1) (by decide) _ (hs 6 (by decide))
        (fun i => at2_6 (F i) (h0 i) (h1 i))
    exact paired b (fun i => (F i).coeff 2) e2 e3 e4 e5 e6
  choose b' hb using second.1
  have hb' (i : Fin 4) : (F i).coeff 1 = 9 * b' i := by rw [h1, hb]; ring
  choose c h2 using second.2
  have third : ∀ i, 3 ∣ (F i).coeff 3 := by
    have e2 : 3 ∣ ∑ i, (c i) :=
      extract (d := 729) (by decide) _ (hs 2 (by decide))
        (fun i => at3_2 (F i) (h0 i) (hb' i) (h2 i))
    have e6 : 3 ∣ ∑ i, ((F i).coeff 3 ^ 2 + c i ^ 3) :=
      extract (d := 27) (by decide) _ (hs 6 (by decide))
        (fun i => at3_6 (F i) (h0 i) (hb' i) (h2 i))
    have e9 : 9 ∣ ∑ i, ((F i).coeff 3 ^ 3) :=
      extract (d := 1) (by decide) _ (hs 9 (by decide))
        (fun i => at3_9 (F i) (h0 i) (hb' i) (h2 i))
    rw [Finset.sum_add_distrib] at e6
    have hc := cubes c
    exact vector_zero (fun i => (F i).coeff 3) (by omega) e9
  choose d h3 using third
  have fourth : (∀ i, 3 ∣ c i) ∧ ∀ i, 3 ∣ (F i).coeff 4 := by
    have e4 : 3 ∣ ∑ i, ((F i).coeff 4 + c i ^ 2) :=
      extract (d := 243) (by decide) _ (hs 4 (by decide))
        (fun i => at4_4 (F i) (h0 i) (hb' i) (h2 i) (h3 i))
    have e6 : 9 ∣ ∑ i, (c i ^ 3 + 6 * c i * (F i).coeff 4) :=
      extract (d := 27) (by decide) _ (hs 6 (by decide))
        (fun i => at4_6 (F i) (h0 i) (hb' i) (h2 i) (h3 i))
    have e8 : 3 ∣ ∑ i, ((F i).coeff 4 ^ 2 + c i ^ 2 * (F i).coeff 4) :=
      extract (d := 27) (by decide) _ (hs 8 (by decide))
        (fun i => at4_8 (F i) (h0 i) (hb' i) (h2 i) (h3 i))
    have e10 : 3 ∣ ∑ i, (c i * (F i).coeff 4 ^ 2) :=
      extract (d := 9) (by decide) _ (hs 10 (by decide))
        (fun i => at4_10 (F i) (h0 i) (hb' i) (h2 i) (h3 i))
    have e12 : 9 ∣ ∑ i, ((F i).coeff 4 ^ 3) :=
      extract (d := 1) (by decide) _ (hs 12 (by decide))
        (fun i => at4_12 (F i) (h0 i) (hb' i) (h2 i) (h3 i))
    exact paired c (fun i => (F i).coeff 4) e4 e6 e8 e10 e12
  choose c' hc using fourth.1
  have hc' (i : Fin 4) : (F i).coeff 2 = 9 * c' i := by rw [h2, hc]; ring
  choose e h4 using fourth.2
  have hsum : 3 ∣ ∑ i, b' i := by
    have e3 : 3 ∣ ∑ i, (d i + b' i ^ 3) :=
      extract (d := 729) (by decide) _ (hs 3 (by decide))
        (fun i => at5_3 (F i) (h0 i) (hb' i) (hc' i) (h3 i))
    have e9 : 3 ∣ ∑ i, (d i ^ 3) :=
      extract (d := 27) (by decide) _ (hs 9 (by decide))
        (fun i => at5_9 (F i) (h0 i) (hb' i) (hc' i) (h3 i) (h4 i))
    rw [Finset.sum_add_distrib] at e3
    have hd := cubes d
    have hb'' := cubes b'
    omega
  have congr : ∑ i, (F i ^ 3).coeff 1 ≡ ∑ i, 2187 * b' i [ZMOD 2187 * 3] :=
    Int.ModEq.sum (fun i _ => at5_1 (F i) (h0 i) (hb' i))
  rw [← Finset.mul_sum] at congr
  exact Int.modEq_zero_iff_dvd.mp (congr.trans (by
    simpa only [mul_zero] using (Int.ModEq.mul_left' (c := 2187) (Int.modEq_zero_iff_dvd.mpr hsum))))

private lemma normalized (α : Fin 4 → ℚ[X]) (P Q : ℤ)
    (hv : ∀ i : Fin 4, ∀ n : ℕ, ∃ w : ℤ, (α i).eval (n : ℚ) = (w : ℚ))
    (hd : ∀ i, (α i).natDegree ≤ 26)
    (hs : ∑ i, α i ^ 3 = C (P : ℚ) * X + C (Q : ℚ)) (hQ : Q % 9 = 4) : 3 ∣ P := by
  choose F hF using fun i => integral (α i) (hd i) (hv i)
  have hZ : ∑ i, F i ^ 3 = C (2187 * M ^ 3 * P) * X + C (729 * M ^ 3 * Q) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_sum, Polynomial.map_pow, hF, mul_pow, ← Finset.mul_sum,
      ← pow_comp, ← Polynomial.sum_comp, hs, add_comp, mul_comp, C_comp, X_comp, Polynomial.map_add,
      Polynomial.map_mul, map_X, map_C, Int.coe_castRingHom]
    push_cast
    simp only [C_mul, C_pow, C_ofNat]
    ring
  choose u hu using fun i => hv i 0
  have sum_u : ∑ i, u i ^ 3 = Q := by
    have eq := congrArg (fun p : ℚ[X] => p.eval 0) hs
    simp only [Nat.cast_zero] at hu
    simp only [eval_finsetSum, eval_pow, hu, eval_add, eval_mul, eval_C, eval_X,
      mul_zero, zero_add] at eq
    exact_mod_cast eq
  have hu1 (i : Fin 4) : u i % 3 = 1 := by
    rw [Fin.sum_univ_four] at sum_u
    have h : u 0 % 3 = 1 ∧ u 1 % 3 = 1 ∧ u 2 % 3 = 1 ∧ u 3 % 3 = 1 := by
      have hfc := four_cubes (u 0) (u 1) (u 2) (u 3) 1 (by decide) (by rw [sum_u]; omega)
      omega
    fin_cases i <;> simp_all only [Fin.zero_eta, Fin.reduceFinMk]
  have h0 (i : Fin 4) : (F i).coeff 0 % 27 = 9 := by
    have he : (F i).coeff 0 = 9 * M * u i := by
      have eq := congrArg (fun p : ℚ[X] => p.coeff 0) (hF i)
      have hz : (α i).eval 0 = (u i : ℚ) := by simpa using hu i
      simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul] at eq
      simp only [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_C, eval_X, mul_zero, hz] at eq
      rw [coeff_zero_eq_eval_zero]
      exact_mod_cast eq
    rw [he]
    have := hu1 i
    unfold M
    omega
  have hhigh (n : ℕ) (hn : 1 < n) : ∑ i, (F i ^ 3).coeff n = 0 := by
    rw [← finsetSum_coeff, hZ, coeff_add, coeff_C_mul_X, coeff_C,
      if_neg (by omega), if_neg (by omega), add_zero]
  have hlow : ∑ i, (F i ^ 3).coeff 1 = 2187 * M ^ 3 * P := by
    rw [← finsetSum_coeff, hZ, coeff_add, coeff_C_mul_X, coeff_C,
      if_pos rfl, if_neg (by decide), add_zero]
  have e := slope F h0 hhigh
  rw [hlow, mul_assoc] at e
  have hdiv : M ^ 3 * P ≡ 0 [ZMOD 3] :=
    Int.ModEq.mul_left_cancel' (c := 2187) (by decide) (by
      rw [mul_zero]; exact Int.modEq_zero_iff_dvd.mpr e)
  have hM : M ^ 3 ≡ 1 [ZMOD 3] := by decide
  exact Int.modEq_zero_iff_dvd.mp ((show P ≡ M ^ 3 * P [ZMOD 3] by
    simpa using hM.symm.mul_right P).trans hdiv)

end ScaledCubes

open ScaledCubes OMA.R_mo_446494_R3_H2_R1

theorem OMA.solution : OMA.R_mo_446494_R3_H2_R1.H1 := by
  intro d hd10 hd26 f hdeg hc
  by_contra H
  push Not at H
  obtain ⟨c0, hc0, hcint0⟩ := hc
  -- Ensure c ≡ 1 (mod 3) by replacing c0 with -c0 if c0 % 3 = 2
  have ⟨c, hc1, hcint⟩ : ∃ c : ℤ, c % 3 = 1 ∧ ∀ i, ∀ j : ℕ, j ≤ d →
      ∃ a : ℤ, (c : ℚ) * (f i).eval (j : ℚ) = (a : ℚ) := by
    have hmod : c0 % 3 = 1 ∨ c0 % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · exact ⟨c0, h1, hcint0⟩
    · refine ⟨-c0, by omega, fun i j hj => ?_⟩
      obtain ⟨a, ha⟩ := hcint0 i j hj
      exact ⟨-a, by push_cast; linarith⟩
  have hid := poly_identity d (by omega) f hdeg H
  let α : Fin 4 → ℚ[X] := fun i => C (c : ℚ) * f i
  have hv : ∀ i : Fin 4, ∀ n : ℕ, ∃ w : ℤ, (α i).eval (n : ℚ) = (w : ℚ) := by
    intro i n
    obtain ⟨w, hw⟩ := int_ext d (f i) (hdeg i) c (hcint i) n
    exact ⟨w, by simp [α, hw]⟩
  have hd' : ∀ i, (α i).natDegree ≤ 26 := fun i =>
    (natDegree_C_mul_le _ _).trans ((hdeg i).trans hd26)
  have hs : ∑ i, α i ^ 3 = C ((c ^ 3 : ℤ) : ℚ) * X + C ((4 * c ^ 3 : ℤ) : ℚ) := by
    have hsum : ∑ i, α i ^ 3 = C ((c : ℚ) ^ 3) * ∑ i, (f i) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [α, mul_pow, C_pow]
    rw [hsum, hid]
    push_cast
    simp only [C_mul, C_pow, C_ofNat]
    ring
  have hQ : (4 * c ^ 3) % 9 = 4 := by
    obtain ⟨q, rfl⟩ : ∃ q : ℤ, c = 1 + 3 * q := ⟨c / 3, by omega⟩
    have : 4 * (1 + 3 * q) ^ 3 - 4 = 9 * (4 * q + 12 * q ^ 2 + 12 * q ^ 3) := by ring
    omega
  have h3P : (3 : ℤ) ∣ c ^ 3 := normalized α (c ^ 3) (4 * c ^ 3) hv hd' hs hQ
  have h3c : (3 : ℤ) ∣ c := Int.prime_three.dvd_of_dvd_pow h3P
  omega

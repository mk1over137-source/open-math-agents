import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step: finite check, ignoring primality. Every p in the window with p % 8 = 3 is 9600003 + 8 i with
-- i < 150000. Since p ^ 11 ∣ X implies p ^ 2 ∣ X, it suffices that 2 ^ ((p - 1) / 2) + 1 is not
-- 0 modulo p ^ 2. The kernel evaluates 2 ^ ((p - 1) / 2) mod p ^ 2 by 4-bit window exponentiation (fe,
-- proved equal to 2 ^ e modulo q by fe_spec) for all 150000 values of i, in chunks of 5000.
-- The chk pattern follows the earlier mo-326123 windows.
-- Credit: @bigdegenenergy

namespace OMA.MO326123Sq96

def stp (q e j a : ℕ) : ℕ := (a ^ 16 * 2 ^ (e / 16 ^ j % 16)) % q

def fe (q e : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | j + 1, a => match a with
    | 0 => fe q e j (stp q e j 0)
    | b + 1 => fe q e j (stp q e j (b + 1))

theorem fe_succ (q e j a : ℕ) : fe q e (j + 1) a = fe q e j (stp q e j a) := by
  cases a <;> rfl

theorem fe_spec (q e : ℕ) : ∀ n a, fe q e n a % q = a ^ (16 ^ n) * 2 ^ (e % 16 ^ n) % q := by
  intro n
  induction n with
  | zero => intro a; simp [fe, Nat.mod_one]
  | succ n ih =>
    intro a
    have key : ∀ X Y : ℕ, (X % q) ^ (16 ^ n) * Y % q = X ^ (16 ^ n) * Y % q := by
      intro X Y
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    rw [fe_succ, ih, stp, key, Nat.mod_pow_succ]
    congr 1
    ring

theorem pm_eq (q e : ℕ) (he : e < 16 ^ 6) : fe q e 6 1 % q = 2 ^ e % q := by
  rw [fe_spec, one_pow, one_mul, Nat.mod_eq_of_lt he]

def okp (p : ℕ) : Bool := (fe (p * p) ((p - 1) / 2) 6 1 % (p * p) + 1) % (p * p) != 0

def chk (s : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => okp (s + 8 * n) && chk s n

theorem chk_spec (s : ℕ) : ∀ n, chk s n = true → ∀ i < n, okp (s + 8 * i) = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact chk_spec s n h.2 i hlt
    · subst heq
      exact h.1

theorem c0 : chk 9600003 5000 = true := by
  decide +kernel

theorem c1 : chk 9640003 5000 = true := by
  decide +kernel

theorem c2 : chk 9680003 5000 = true := by
  decide +kernel

theorem c3 : chk 9720003 5000 = true := by
  decide +kernel

theorem c4 : chk 9760003 5000 = true := by
  decide +kernel

theorem c5 : chk 9800003 5000 = true := by
  decide +kernel

theorem c6 : chk 9840003 5000 = true := by
  decide +kernel

theorem c7 : chk 9880003 5000 = true := by
  decide +kernel

theorem c8 : chk 9920003 5000 = true := by
  decide +kernel

theorem c9 : chk 9960003 5000 = true := by
  decide +kernel

theorem c10 : chk 10000003 5000 = true := by
  decide +kernel

theorem c11 : chk 10040003 5000 = true := by
  decide +kernel

theorem c12 : chk 10080003 5000 = true := by
  decide +kernel

theorem c13 : chk 10120003 5000 = true := by
  decide +kernel

theorem c14 : chk 10160003 5000 = true := by
  decide +kernel

theorem c15 : chk 10200003 5000 = true := by
  decide +kernel

theorem c16 : chk 10240003 5000 = true := by
  decide +kernel

theorem c17 : chk 10280003 5000 = true := by
  decide +kernel

theorem c18 : chk 10320003 5000 = true := by
  decide +kernel

theorem c19 : chk 10360003 5000 = true := by
  decide +kernel

theorem c20 : chk 10400003 5000 = true := by
  decide +kernel

theorem c21 : chk 10440003 5000 = true := by
  decide +kernel

theorem c22 : chk 10480003 5000 = true := by
  decide +kernel

theorem c23 : chk 10520003 5000 = true := by
  decide +kernel

theorem c24 : chk 10560003 5000 = true := by
  decide +kernel

theorem c25 : chk 10600003 5000 = true := by
  decide +kernel

theorem c26 : chk 10640003 5000 = true := by
  decide +kernel

theorem c27 : chk 10680003 5000 = true := by
  decide +kernel

theorem c28 : chk 10720003 5000 = true := by
  decide +kernel

theorem c29 : chk 10760003 5000 = true := by
  decide +kernel

theorem all (i : ℕ) (hi : i < 150000) : okp (9600003 + 8 * i) = true := by
  by_cases h0 : i < 5000
  · have e := chk_spec _ _ c0 (i - 0) (by omega)
    rwa [show 9600003 + 8 * (i - 0) = 9600003 + 8 * i by omega] at e
  by_cases h1 : i < 10000
  · have e := chk_spec _ _ c1 (i - 5000) (by omega)
    rwa [show 9640003 + 8 * (i - 5000) = 9600003 + 8 * i by omega] at e
  by_cases h2 : i < 15000
  · have e := chk_spec _ _ c2 (i - 10000) (by omega)
    rwa [show 9680003 + 8 * (i - 10000) = 9600003 + 8 * i by omega] at e
  by_cases h3 : i < 20000
  · have e := chk_spec _ _ c3 (i - 15000) (by omega)
    rwa [show 9720003 + 8 * (i - 15000) = 9600003 + 8 * i by omega] at e
  by_cases h4 : i < 25000
  · have e := chk_spec _ _ c4 (i - 20000) (by omega)
    rwa [show 9760003 + 8 * (i - 20000) = 9600003 + 8 * i by omega] at e
  by_cases h5 : i < 30000
  · have e := chk_spec _ _ c5 (i - 25000) (by omega)
    rwa [show 9800003 + 8 * (i - 25000) = 9600003 + 8 * i by omega] at e
  by_cases h6 : i < 35000
  · have e := chk_spec _ _ c6 (i - 30000) (by omega)
    rwa [show 9840003 + 8 * (i - 30000) = 9600003 + 8 * i by omega] at e
  by_cases h7 : i < 40000
  · have e := chk_spec _ _ c7 (i - 35000) (by omega)
    rwa [show 9880003 + 8 * (i - 35000) = 9600003 + 8 * i by omega] at e
  by_cases h8 : i < 45000
  · have e := chk_spec _ _ c8 (i - 40000) (by omega)
    rwa [show 9920003 + 8 * (i - 40000) = 9600003 + 8 * i by omega] at e
  by_cases h9 : i < 50000
  · have e := chk_spec _ _ c9 (i - 45000) (by omega)
    rwa [show 9960003 + 8 * (i - 45000) = 9600003 + 8 * i by omega] at e
  by_cases h10 : i < 55000
  · have e := chk_spec _ _ c10 (i - 50000) (by omega)
    rwa [show 10000003 + 8 * (i - 50000) = 9600003 + 8 * i by omega] at e
  by_cases h11 : i < 60000
  · have e := chk_spec _ _ c11 (i - 55000) (by omega)
    rwa [show 10040003 + 8 * (i - 55000) = 9600003 + 8 * i by omega] at e
  by_cases h12 : i < 65000
  · have e := chk_spec _ _ c12 (i - 60000) (by omega)
    rwa [show 10080003 + 8 * (i - 60000) = 9600003 + 8 * i by omega] at e
  by_cases h13 : i < 70000
  · have e := chk_spec _ _ c13 (i - 65000) (by omega)
    rwa [show 10120003 + 8 * (i - 65000) = 9600003 + 8 * i by omega] at e
  by_cases h14 : i < 75000
  · have e := chk_spec _ _ c14 (i - 70000) (by omega)
    rwa [show 10160003 + 8 * (i - 70000) = 9600003 + 8 * i by omega] at e
  by_cases h15 : i < 80000
  · have e := chk_spec _ _ c15 (i - 75000) (by omega)
    rwa [show 10200003 + 8 * (i - 75000) = 9600003 + 8 * i by omega] at e
  by_cases h16 : i < 85000
  · have e := chk_spec _ _ c16 (i - 80000) (by omega)
    rwa [show 10240003 + 8 * (i - 80000) = 9600003 + 8 * i by omega] at e
  by_cases h17 : i < 90000
  · have e := chk_spec _ _ c17 (i - 85000) (by omega)
    rwa [show 10280003 + 8 * (i - 85000) = 9600003 + 8 * i by omega] at e
  by_cases h18 : i < 95000
  · have e := chk_spec _ _ c18 (i - 90000) (by omega)
    rwa [show 10320003 + 8 * (i - 90000) = 9600003 + 8 * i by omega] at e
  by_cases h19 : i < 100000
  · have e := chk_spec _ _ c19 (i - 95000) (by omega)
    rwa [show 10360003 + 8 * (i - 95000) = 9600003 + 8 * i by omega] at e
  by_cases h20 : i < 105000
  · have e := chk_spec _ _ c20 (i - 100000) (by omega)
    rwa [show 10400003 + 8 * (i - 100000) = 9600003 + 8 * i by omega] at e
  by_cases h21 : i < 110000
  · have e := chk_spec _ _ c21 (i - 105000) (by omega)
    rwa [show 10440003 + 8 * (i - 105000) = 9600003 + 8 * i by omega] at e
  by_cases h22 : i < 115000
  · have e := chk_spec _ _ c22 (i - 110000) (by omega)
    rwa [show 10480003 + 8 * (i - 110000) = 9600003 + 8 * i by omega] at e
  by_cases h23 : i < 120000
  · have e := chk_spec _ _ c23 (i - 115000) (by omega)
    rwa [show 10520003 + 8 * (i - 115000) = 9600003 + 8 * i by omega] at e
  by_cases h24 : i < 125000
  · have e := chk_spec _ _ c24 (i - 120000) (by omega)
    rwa [show 10560003 + 8 * (i - 120000) = 9600003 + 8 * i by omega] at e
  by_cases h25 : i < 130000
  · have e := chk_spec _ _ c25 (i - 125000) (by omega)
    rwa [show 10600003 + 8 * (i - 125000) = 9600003 + 8 * i by omega] at e
  by_cases h26 : i < 135000
  · have e := chk_spec _ _ c26 (i - 130000) (by omega)
    rwa [show 10640003 + 8 * (i - 130000) = 9600003 + 8 * i by omega] at e
  by_cases h27 : i < 140000
  · have e := chk_spec _ _ c27 (i - 135000) (by omega)
    rwa [show 10680003 + 8 * (i - 135000) = 9600003 + 8 * i by omega] at e
  by_cases h28 : i < 145000
  · have e := chk_spec _ _ c28 (i - 140000) (by omega)
    rwa [show 10720003 + 8 * (i - 140000) = 9600003 + 8 * i by omega] at e
  have e := chk_spec _ _ c29 (i - 145000) (by omega)
  rwa [show 10760003 + 8 * (i - 145000) = 9600003 + 8 * i by omega] at e

end OMA.MO326123Sq96

open OMA.MO326123Sq96 in
theorem OMA.solution : OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p _ h1 h2 h3 hd
  obtain ⟨i, rfl, hi⟩ : ∃ i, p = 9600003 + 8 * i ∧ i < 150000 := ⟨(p - 9600003) / 8, by omega, by omega⟩
  have hk := all i hi
  have h2' : (9600003 + 8 * i) ^ 2 ∣ 2 ^ ((9600003 + 8 * i - 1) / 2) + 1 :=
    (pow_dvd_pow _ (by norm_num : 2 ≤ 11)).trans hd
  have he : (9600003 + 8 * i - 1) / 2 < 16 ^ 6 := by omega
  simp only [okp, bne_iff_ne, ne_eq] at hk
  apply hk
  rw [pm_eq _ _ he, Nat.mod_add_mod]
  exact Nat.mod_eq_zero_of_dvd (by rw [← pow_two]; exact h2')

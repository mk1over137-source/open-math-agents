import OMAReductions.R_mo_437727_R2
import Mathlib

-- Credit: @jmillertasirio
open OMA.S_mo_437727

private def cat (z p : ℕ) := z * 10 ^ (Nat.digits 10 p).length + p

private lemma lastPrime {x : ℕ} (hx : 1 < x) (hc : ¬ x.Prime) :
    ∃ L p, x.primeFactorsList = L ++ [p] ∧ L ≠ [] := by
  have h := Nat.prod_primeFactorsList (show x ≠ 0 by omega)
  have primes : ∀ p ∈ x.primeFactorsList, Nat.Prime p := fun _ => Nat.prime_of_mem_primeFactorsList
  generalize x.primeFactorsList = S at *
  cases S using List.reverseRecOn with
  | nil => simp at h; omega
  | append_singleton L p =>
    refine ⟨L,p,rfl,fun e => ?_⟩
    subst L
    simp at h primes
    exact hc (h ▸ primes)

private lemma suffix {d p z : ℕ} (hd : d ∣ 10) (hp : p.Prime) (h : d ∣ cat z p) : d ∣ p := by
  have pos : 0 < (Nat.digits 10 p).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero)
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (hd.trans (dvd_pow_self _ pos.ne')) z)).mp h

private lemma threes (L : List ℕ) (h : ∀ a ∈ L, a = 3) : 3 ∣ L.foldl cat 0 := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L a ih =>
    have d := ih (fun b hb => h b (by simp [hb]))
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, h a (by simp)]
    exact dvd_add (dvd_mul_of_dvd_left d _) (dvd_refl _)

theorem OMA.solution : OMA.R_mo_437727_R2.H2 := by
  intro x hx hc odd h
  obtain ⟨L,p,e,ne⟩ := lastPrime hx hc
  change 5 ∣ x.primeFactorsList.foldl cat 0 at h
  rw [e, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
  have hp := Nat.prime_of_mem_primeFactorsList (n := x) (p := p) (by simp [e])
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp (suffix (by decide) hp h)
  subst p
  have pr := Nat.prod_primeFactorsList (show x ≠ 0 by omega)
  have ord := (Nat.primeFactorsList_sorted x).pairwise
  rw [e, List.prod_append, List.prod_singleton] at pr
  rw [e] at ord
  have small (a : ℕ) (ha : a ∈ L) : a = 3 ∨ a = 5 := by
    have mem : a ∈ x.primeFactorsList := by simp [e,ha]
    have pa := Nat.prime_of_mem_primeFactorsList mem
    have lo := pa.two_le
    have hi := (List.pairwise_append.mp ord).2.2 a ha 5 (by simp)
    have nd := Nat.dvd_of_mem_primeFactorsList mem
    interval_cases a <;> omega
  change 5 ∣ x ∧ ¬ 25 ∣ x.primeFactorsList.foldl cat 0 ∧
    (¬ 25 ∣ x → 3 ∣ x ∧ ¬ 3 ∣ x.primeFactorsList.foldl cat 0)
  rw [e, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have five (z : ℕ) : cat z 5 = z * 10 + 5 := by
    unfold cat
    rw [show (Nat.digits 10 5).length = 1 by decide, pow_one]
  rw [five]
  refine ⟨pr ▸ dvd_mul_left 5 L.prod, ?_, ?_⟩
  · clear pr ord e
    cases L using List.reverseRecOn with
    | nil => contradiction
    | append_singleton K a =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases small a (by simp) with rfl | rfl
      · unfold cat
        rw [show (Nat.digits 10 3).length = 1 by decide, pow_one]
        omega
      · rw [five]
        omega
  · intro nd
    have all (a : ℕ) (ha : a ∈ L) : a = 3 := by
      rcases small a ha with e3 | rfl
      · exact e3
      exact (nd (pr ▸ Nat.mul_dvd_mul (List.dvd_prod ha) (dvd_refl 5))).elim
    have div := threes L all
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil L ne
    have d := List.dvd_prod ha
    rw [all a ha] at d
    exact ⟨pr ▸ dvd_mul_of_dvd_left d 5, by omega⟩

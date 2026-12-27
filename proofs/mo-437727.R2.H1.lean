import OMAReductions.R_mo_437727_R2

-- Step mo-437727.R2.H1: hypothesis H1 of reduction mo-437727.R2
-- Credit: @benfavre

namespace OMA.M437

open OMA.S_mo_437727

theorem decomp (x : ℕ) (hx : 1 < x) (hnp : ¬ x.Prime) :
    ∃ (L : List ℕ) (q p : ℕ), x.primeFactorsList = L ++ [q, p] := by
  match h : x.primeFactorsList.reverse with
  | [] =>
    have : x.primeFactorsList = [] := List.reverse_eq_nil_iff.mp h
    rw [Nat.primeFactorsList_eq_nil] at this
    omega
  | [p] =>
    have : x.primeFactorsList = [p] := by
      rw [← List.reverse_reverse x.primeFactorsList, h]; rfl
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [this]; simp)
    have := Nat.prod_primeFactorsList (show x ≠ 0 by omega)
    rw [‹x.primeFactorsList = [p]›] at this
    simp at this
    exact absurd (this ▸ hp) hnp
  | p :: q :: r =>
    refine ⟨r.reverse, q, p, ?_⟩
    rw [← List.reverse_reverse x.primeFactorsList, h]
    simp

theorem step_eq (x : ℕ) (L : List ℕ) (q p : ℕ) (h : x.primeFactorsList = L ++ [q, p]) :
    step x = ((L.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0)
      * 10 ^ (Nat.digits 10 q).length + q) * 10 ^ (Nat.digits 10 p).length + p := by
  unfold step
  rw [h, List.foldl_append]
  rfl

theorem facts (x : ℕ) (L : List ℕ) (q p : ℕ) (h : x.primeFactorsList = L ++ [q, p]) :
    p.Prime ∧ q.Prime ∧ q ≤ p ∧ (∀ a ∈ L, a.Prime ∧ a ≤ q) := by
  have hs := List.sortedLE_iff_pairwise.mp (Nat.primeFactorsList_sorted x)
  rw [h] at hs
  have hpr : ∀ a ∈ x.primeFactorsList, a.Prime := fun a ha => Nat.prime_of_mem_primeFactorsList ha
  rw [h] at hpr
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons,
    List.not_mem_nil, forall_eq_or_imp] at hs
  refine ⟨hpr p (by simp), hpr q (by simp), ?_, ?_⟩
  · exact hs.2.1.1.1
  · intro a ha
    exact ⟨hpr a (by simp [ha]), (hs.2.2 a ha).1⟩

theorem len_pos (p : ℕ) (hp : 0 < p) : 1 ≤ (Nat.digits 10 p).length := by
  have : Nat.digits 10 p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  exact List.length_pos_iff.mpr this

theorem dvd_pow10 (d k : ℕ) (hd : d ∣ 10) (hk : 1 ≤ k) : d ∣ 10 ^ k :=
  dvd_trans hd (dvd_pow_self 10 (by omega))

theorem even_case : ∀ x : ℕ, 1 < x → ¬ x.Prime →
    1 < step x ∧ (2 ∣ step x → 4 ∣ x ∧ ¬ 4 ∣ step x) := by
  intro x hx hnp
  obtain ⟨L, q, p, h⟩ := decomp x hx hnp
  obtain ⟨hp, hq, hqp, hL⟩ := facts x L q p h
  have hs := step_eq x L q p h
  set B := L.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0
  constructor
  · rw [hs]
    have := hp.two_le
    omega
  · intro h2
    have h2p : 2 ∣ p := by
      rw [hs] at h2
      have : 2 ∣ (B * 10 ^ (Nat.digits 10 q).length + q) * 10 ^ (Nat.digits 10 p).length :=
        Dvd.dvd.mul_left (dvd_pow10 2 _ (by norm_num) (len_pos p hp.pos)) _
      exact (Nat.dvd_add_right this).mp h2
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm
    have hq2 : q = 2 := by have := hq.two_le; omega
    subst hp2 hq2
    constructor
    · have hprod := Nat.prod_primeFactorsList (show x ≠ 0 by omega)
      rw [h] at hprod
      simp only [List.prod_append, List.prod_cons, List.prod_nil] at hprod
      exact ⟨L.prod, by rw [← hprod]; ring⟩
    · rw [hs]
      norm_num
      omega

end OMA.M437

theorem OMA.solution : OMA.R_mo_437727_R2.H1 := by
  unfold OMA.R_mo_437727_R2.H1
  exact OMA.M437.even_case

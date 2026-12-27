import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3
import Mathlib

-- Step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1.R3.H2
-- Credit: @benfavre

open Finset Real

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ a ∈ s, ∀ b ∈ t a, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hnonneg : ∀ b ∈ t a ∪ s.biUnion t, 0 ≤ f b := by
      intro b hb
      rcases Finset.mem_union.mp hb with h | h
      · exact hf a (Finset.mem_insert_self a s) b h
      · rcases Finset.mem_biUnion.mp h with ⟨a', ha', hb'⟩
        exact hf a' (Finset.mem_insert_of_mem ha') b hb'
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b :=
        Finset.sum_nonneg fun b hb =>
          hnonneg b (Finset.mem_union_left _ (Finset.mem_inter.mp hb).1)
      linarith
    have ih' := ih fun a' ha' => hf a' (Finset.mem_insert_of_mem ha')
    linarith

private lemma dyadic_primes_card_mul_le (k : ℕ) (hk : 1 ≤ k) :
    ((((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime).card : ℝ) * (k : ℝ)) ≤
      4 * (2 : ℝ) ^ k := by
  set B := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : B ⊆ Nat.primesLE (2 ^ (k + 1)) := by
    intro p hp
    simp only [B, mem_filter, mem_Ico] at hp
    rw [Nat.mem_primesLE]
    exact ⟨le_of_lt hp.1.2, hp.2⟩
  have h1 : (B.card : ℝ) * ((k : ℝ) * Real.log 2) ≤ ∑ p ∈ B, Real.log (p : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    simp only [B, mem_filter, mem_Ico] at hp
    have hpow : ((2 : ℝ) ^ k) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
    calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := by rw [Real.log_pow]
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) hpow
  have h2 : ∑ p ∈ B, Real.log (p : ℝ) ≤ ∑ p ∈ Nat.primesLE (2 ^ (k + 1)), Real.log (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    exact Real.log_natCast_nonneg p
  have h3 : ∑ p ∈ Nat.primesLE (2 ^ (k + 1)), Real.log (p : ℝ) ≤
      Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log (2 ^ (k + 1))]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hpow2 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k := by
    push_cast
    ring
  have hcomb : ((B.card : ℝ) * (k : ℝ)) * Real.log 2 ≤ (4 * (2 : ℝ) ^ k) * Real.log 2 := by
    calc ((B.card : ℝ) * (k : ℝ)) * Real.log 2
        = (B.card : ℝ) * ((k : ℝ) * Real.log 2) := by ring
      _ ≤ Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ) := h1.trans (h2.trans h3)
      _ = (4 * (2 : ℝ) ^ k) * Real.log 2 := by rw [hlog4, hpow2]; ring
  exact le_of_mul_le_mul_right hcomb hlog2_pos

private lemma nat_le_pow_four (x : ℕ) : x ≤ x ^ 4 := by
  rcases x with _ | n
  · norm_num
  · have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 (n + 1) (Nat.succ_pos n)
    calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (n + 1) * (n + 1) ^ 3 := Nat.mul_le_mul_left _ h1
      _ = (n + 1) ^ 4 := by ring

private lemma nthRoot_four_le (k : ℕ) : Nat.nthRoot 4 k ≤ k := by
  have hpow : Nat.nthRoot 4 k ^ 4 ≤ k :=
    Nat.pow_nthRoot_le_iff.mpr (Or.inl (by norm_num))
  exact (nat_le_pow_four _).trans hpow

private lemma telescope_inv_le (R : ℕ) :
    ∑ r ∈ Finset.Icc 2 R, (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) ≤ 1 := by
  induction R with
  | zero => simp
  | succ R ih =>
    by_cases hR : R < 1
    · have hR0 : R = 0 := by omega
      subst hR0
      simp
    · have hR1 : 1 ≤ R := by omega
      have hsub : Finset.Icc 2 (R + 1) = insert (R + 1) (Finset.Icc 2 R) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      have hnotmem : R + 1 ∉ Finset.Icc 2 R := by
        simp only [mem_Icc]
        omega
      rw [hsub, Finset.sum_insert hnotmem]
      clear ih
      -- Direct closed-form induction: sum = 1 - 1 / R for R ≥ 1
      have hclosed : ∀ n : ℕ, 1 ≤ n →
          ∑ r ∈ Finset.Icc 2 n, (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) = 1 - 1 / (n : ℝ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp
        | succ m hm ihm =>
          have hsub' : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
            ext x
            simp only [mem_Icc, mem_insert]
            omega
          have hnm' : m + 1 ∉ Finset.Icc 2 m := by
            simp only [mem_Icc]
            omega
          rw [hsub', Finset.sum_insert hnm', ihm]
          simp only [Nat.add_sub_cancel]
          ring
      rw [hclosed R hR1]
      simp only [Nat.add_sub_cancel]
      have hpos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
      linarith [div_pos zero_lt_one hpos]

theorem OMA.solution :
    OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3.H2 := by
  refine ⟨120, by norm_num, ?_⟩
  intro N hN
  let t : ℕ → ℕ := fun p => Nat.nthRoot 4 (Nat.log 2 p) + 1
  set m := Nat.log 2 N
  have hm : 1 ≤ m := by
    have : 1 = Nat.log 2 (2 ^ 1) := (Nat.log_pow (by norm_num : 1 < 2) 1).symm
    rw [this]
    exact Nat.log_mono_right (by omega)
  let B : ℕ → Finset ℕ := fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hcover : N.primesLE ⊆ (Finset.Icc 1 m).biUnion B := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    rw [mem_biUnion]
    refine ⟨Nat.log 2 p, mem_Icc.mpr ⟨?_, Nat.log_mono_right hp.1⟩, ?_⟩
    · have : 1 = Nat.log 2 (2 ^ 1) := (Nat.log_pow (by norm_num : 1 < 2) 1).symm
      rw [this]
      exact Nat.log_mono_right hp.2.two_le
    · simp only [B, mem_filter, mem_Ico]
      refine ⟨⟨Nat.pow_log_le_self 2 hp.2.ne_zero, Nat.lt_pow_succ_log_self (by norm_num) p⟩, hp.2⟩
  have hlog_eq : ∀ k, ∀ p ∈ B k, Nat.log 2 p = k := by
    intro k p hp
    simp only [B, mem_filter, mem_Ico] at hp
    exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, hp.2.ne_zero⟩)).mpr hp.1
  have hinv_le : ∀ k, 1 ≤ k → ∀ p ∈ B k, 1 / ((p : ℝ) - 1) ≤ 2 / (2 : ℝ) ^ k := by
    intro k hk p hp
    simp only [B, mem_filter, mem_Ico] at hp
    have hp2 : 2 ≤ p := hp.2.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    rw [div_le_div_iff₀ hp1 (by positivity)]
    have hpow : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast hp.1.1
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  constructor
  · -- First bound: ∑_{p ≤ N} t(p) / (p - 1) ≤ 120 * log N
    have hsum1 : ∑ p ∈ N.primesLE, (t p : ℝ) / ((p : ℝ) - 1) ≤
        ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ B k, (t p : ℝ) / ((p : ℝ) - 1) := by
      calc ∑ p ∈ N.primesLE, (t p : ℝ) / ((p : ℝ) - 1)
          ≤ ∑ p ∈ (Finset.Icc 1 m).biUnion B, (t p : ℝ) / ((p : ℝ) - 1) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hcover
            intro p hp _
            rw [mem_biUnion] at hp
            rcases hp with ⟨k, _, hpk⟩
            simp only [B, mem_filter] at hpk
            have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpk.2.two_le
              linarith
            exact div_nonneg (Nat.cast_nonneg _) hp1
        _ ≤ ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ B k, (t p : ℝ) / ((p : ℝ) - 1) := by
            apply sum_biUnion_le_sum
            intro k _ p hp
            simp only [B, mem_filter] at hp
            have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
              linarith
            exact div_nonneg (Nat.cast_nonneg _) hp1
    have hblock1 : ∀ k ∈ Finset.Icc 1 m,
        ∑ p ∈ B k, (t p : ℝ) / ((p : ℝ) - 1) ≤ 16 := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hterm : ∀ p ∈ B k, (t p : ℝ) / ((p : ℝ) - 1) ≤ 4 * (k : ℝ) / (2 : ℝ) ^ k := by
        intro p hp
        have htp : (t p : ℝ) ≤ 2 * (k : ℝ) := by
          have : t p ≤ 2 * k := by
            dsimp only [t]
            rw [hlog_eq k p hp]
            have := nthRoot_four_le k
            omega
          exact_mod_cast this
        calc (t p : ℝ) / ((p : ℝ) - 1)
            = (t p : ℝ) * (1 / ((p : ℝ) - 1)) := by rw [mul_one_div]
          _ ≤ (2 * (k : ℝ)) * (2 / (2 : ℝ) ^ k) := by
              apply mul_le_mul htp (hinv_le k hk1 p hp)
              · simp only [B, mem_filter] at hp
                have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
                exact div_nonneg zero_le_one (by linarith)
              · positivity
          _ = 4 * (k : ℝ) / (2 : ℝ) ^ k := by ring
      calc ∑ p ∈ B k, (t p : ℝ) / ((p : ℝ) - 1)
          ≤ ∑ _p ∈ B k, (4 * (k : ℝ) / (2 : ℝ) ^ k) := Finset.sum_le_sum hterm
        _ = ((B k).card : ℝ) * (4 * (k : ℝ) / (2 : ℝ) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (((B k).card : ℝ) * (k : ℝ)) * (4 / (2 : ℝ) ^ k) := by ring
        _ ≤ (4 * (2 : ℝ) ^ k) * (4 / (2 : ℝ) ^ k) := by
            apply mul_le_mul_of_nonneg_right (dyadic_primes_card_mul_le k hk1) (by positivity)
        _ = 16 := by
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp
            ring
    have htot1 : ∑ p ∈ N.primesLE, (t p : ℝ) / ((p : ℝ) - 1) ≤ 16 * (m : ℝ) := by
      calc ∑ p ∈ N.primesLE, (t p : ℝ) / ((p : ℝ) - 1)
          ≤ ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ B k, (t p : ℝ) / ((p : ℝ) - 1) := hsum1
        _ ≤ ∑ _k ∈ Finset.Icc 1 m, (16 : ℝ) := Finset.sum_le_sum hblock1
        _ = ((Finset.Icc 1 m).card : ℝ) * 16 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 16 * (m : ℝ) := by
            rw [Nat.card_Icc]
            have : m + 1 - 1 = m := by omega
            rw [this]
            ring
    have hmlog : (m : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have hpow : ((2 : ℝ) ^ m) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hpow
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
    nlinarith
  · -- Second bound: ∑_{p ≤ N} 1 / (t(p) * (p - 1)) ≤ 120
    have hsum2 : ∑ p ∈ N.primesLE, 1 / ((t p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ B k, 1 / ((t p : ℝ) * ((p : ℝ) - 1)) := by
      calc ∑ p ∈ N.primesLE, 1 / ((t p : ℝ) * ((p : ℝ) - 1))
          ≤ ∑ p ∈ (Finset.Icc 1 m).biUnion B, 1 / ((t p : ℝ) * ((p : ℝ) - 1)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hcover
            intro p hp _
            rw [mem_biUnion] at hp
            rcases hp with ⟨k, _, hpk⟩
            simp only [B, mem_filter] at hpk
            have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpk.2.two_le
              linarith
            exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hp1)
        _ ≤ ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ B k, 1 / ((t p : ℝ) * ((p : ℝ) - 1)) := by
            apply sum_biUnion_le_sum
            intro k _ p hp
            simp only [B, mem_filter] at hp
            have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
              linarith
            exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hp1)
    have hblock2 : ∀ k ∈ Finset.Icc 1 m,
        ∑ p ∈ B k, 1 / ((t p : ℝ) * ((p : ℝ) - 1)) ≤
          8 / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hrpos : (0 : ℝ) < ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ) := by positivity
      have hterm : ∀ p ∈ B k,
          1 / ((t p : ℝ) * ((p : ℝ) - 1)) ≤
            2 / (((Nat.nthRoot 4 k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) := by
        intro p hp
        have htp : t p = Nat.nthRoot 4 k + 1 := by
          dsimp only [t]
          rw [hlog_eq k p hp]
        rw [htp]
        calc 1 / (((Nat.nthRoot 4 k + 1 : ℕ) : ℝ) * ((p : ℝ) - 1))
            = (1 / ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) * (1 / ((p : ℝ) - 1)) := by
              rw [one_div_mul_one_div]
          _ ≤ (1 / ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) * (2 / (2 : ℝ) ^ k) := by
              apply mul_le_mul_of_nonneg_left (hinv_le k hk1 p hp) (by positivity)
          _ = 2 / (((Nat.nthRoot 4 k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k) := by
              rw [div_mul_div_comm, one_mul]
      calc ∑ p ∈ B k, 1 / ((t p : ℝ) * ((p : ℝ) - 1))
          ≤ ∑ _p ∈ B k, (2 / (((Nat.nthRoot 4 k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k)) :=
            Finset.sum_le_sum hterm
        _ = ((B k).card : ℝ) * (2 / (((Nat.nthRoot 4 k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (((B k).card : ℝ) * (k : ℝ)) *
              (2 / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k)) := by
            have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
            field_simp
        _ ≤ (4 * (2 : ℝ) ^ k) *
              (2 / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k)) := by
            apply mul_le_mul_of_nonneg_right (dyadic_primes_card_mul_le k hk1) (by positivity)
        _ = 8 / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) := by
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp
            ring
    set R := Nat.nthRoot 4 m + 1
    let C : ℕ → Finset ℕ := fun r => Finset.Ico ((r - 1) ^ 4) (r ^ 4)
    have hcover2 : Finset.Icc 1 m ⊆ (Finset.Icc 2 R).biUnion C := by
      intro k hk
      rw [mem_Icc] at hk
      rw [mem_biUnion]
      refine ⟨Nat.nthRoot 4 k + 1, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · have h1 : 1 ≤ Nat.nthRoot 4 k :=
          (Nat.le_nthRoot_iff (by norm_num : 4 ≠ 0)).mpr (by simpa using hk.1)
        omega
      · have hmono : Nat.nthRoot 4 k ≤ Nat.nthRoot 4 m :=
          (Nat.le_nthRoot_iff (by norm_num : 4 ≠ 0)).mpr
            ((Nat.pow_nthRoot_le_iff.mpr (Or.inl (by norm_num))).trans hk.2)
        omega
      · simp only [C, mem_Ico, Nat.add_sub_cancel]
        exact ⟨Nat.pow_nthRoot_le_iff.mpr (Or.inl (by norm_num)),
          Nat.lt_pow_nthRoot_add_one (by norm_num) k⟩
    have hCblock : ∀ r ∈ Finset.Icc 2 R,
        ∑ k ∈ C r, 8 / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) ≤
          120 * (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) := by
      intro r hr
      have hr2 : 2 ≤ r := (mem_Icc.mp hr).1
      have hu1 : 1 ≤ r - 1 := by omega
      have hterm : ∀ k ∈ C r,
          8 / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) ≤
            8 / ((((r - 1 : ℕ) : ℝ) ^ 4) * (r : ℝ)) := by
        intro k hk
        simp only [C, mem_Ico] at hk
        have hnr : Nat.nthRoot 4 k + 1 = r := by
          have hge : r - 1 ≤ Nat.nthRoot 4 k :=
            (Nat.le_nthRoot_iff (by norm_num : 4 ≠ 0)).mpr hk.1
          have hlt : Nat.nthRoot 4 k < r :=
            (Nat.nthRoot_lt_iff (by norm_num : 4 ≠ 0)).mpr hk.2
          omega
        rw [hnr]
        have hkR : (((r - 1 : ℕ) : ℝ) ^ 4) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hu_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by positivity
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact mul_le_mul_of_nonneg_right hkR (le_of_lt hr_pos)
      have hcard_le : ((C r).card : ℝ) ≤ 15 * ((r - 1 : ℕ) : ℝ) ^ 3 := by
        simp only [C, Nat.card_Ico]
        have hsub_le : r ^ 4 - (r - 1) ^ 4 ≤ 15 * (r - 1) ^ 3 := by
          set u := r - 1
          have hru : r = u + 1 := by omega
          rw [hru]
          have h1 : (u + 1) ^ 4 - u ^ 4 = 4 * u ^ 3 + 6 * u ^ 2 + 4 * u + 1 := by
            have : (u + 1) ^ 4 = u ^ 4 + (4 * u ^ 3 + 6 * u ^ 2 + 4 * u + 1) := by ring
            omega
          rw [h1]
          have hu2 : u ^ 2 ≤ u ^ 3 := by nlinarith
          have hu1' : u ≤ u ^ 3 := by nlinarith
          have hu0 : 1 ≤ u ^ 3 := by nlinarith
          nlinarith
        exact_mod_cast hsub_le
      have hu_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by positivity
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hr_sub : (r : ℝ) - ((r - 1 : ℕ) : ℝ) = 1 := by
        have : r = (r - 1) + 1 := by omega
        have : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      calc ∑ k ∈ C r, 8 / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ))
          ≤ ∑ _k ∈ C r, (8 / ((((r - 1 : ℕ) : ℝ) ^ 4) * (r : ℝ))) := Finset.sum_le_sum hterm
        _ = ((C r).card : ℝ) * (8 / ((((r - 1 : ℕ) : ℝ) ^ 4) * (r : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (15 * ((r - 1 : ℕ) : ℝ) ^ 3) * (8 / ((((r - 1 : ℕ) : ℝ) ^ 4) * (r : ℝ))) := by
            apply mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 120 * (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) := by
            have hu0 : ((r - 1 : ℕ) : ℝ) ≠ 0 := hu_pos.ne'
            have hr0 : (r : ℝ) ≠ 0 := hr_pos.ne'
            field_simp
            nlinarith
    calc ∑ p ∈ N.primesLE, 1 / ((t p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 1 m, ∑ p ∈ B k, 1 / ((t p : ℝ) * ((p : ℝ) - 1)) := hsum2
      _ ≤ ∑ k ∈ Finset.Icc 1 m, 8 / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hblock2
      _ ≤ ∑ k ∈ (Finset.Icc 2 R).biUnion C, 8 / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hcover2
          intro k _ _
          positivity
      _ ≤ ∑ r ∈ Finset.Icc 2 R, ∑ k ∈ C r, 8 / ((k : ℝ) * ((Nat.nthRoot 4 k + 1 : ℕ) : ℝ)) := by
          apply sum_biUnion_le_sum
          intro r _ k _
          positivity
      _ ≤ ∑ r ∈ Finset.Icc 2 R, (120 * (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ))) :=
          Finset.sum_le_sum hCblock
      _ = 120 * ∑ r ∈ Finset.Icc 2 R, (1 / ((r - 1 : ℕ) : ℝ) - 1 / (r : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 120 * 1 := by
          apply mul_le_mul_of_nonneg_left (telescope_inv_le R) (by norm_num)
      _ = 120 := by ring

import OMAReductions.R_mo_229275_R1_H1_R1_H2_R1

-- Step mo-229275.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction mo-229275.R1.H1.R1.H2.R1
-- Credit: @benfavre

namespace OMA.Proof_mo_229275_R1_H1_R1_H2_R1_H2

open Finset

private lemma pow_one_add_mul_le (c : ℝ) (hc : 0 ≤ c) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (m : ℕ) : (1 + c * x) ^ m ≤ 1 + ((1 + c) ^ m - 1) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (1 : ℝ) ≤ (1 + c) ^ m := one_le_pow₀ (by linarith)
    have hcx : 0 ≤ 1 + c * x := by positivity
    calc (1 + c * x) ^ (m + 1)
        = (1 + c * x) ^ m * (1 + c * x) := by rw [pow_succ]
      _ ≤ (1 + ((1 + c) ^ m - 1) * x) * (1 + c * x) := mul_le_mul_of_nonneg_right ih hcx
      _ = 1 + (c + ((1 + c) ^ m - 1) + c * ((1 + c) ^ m - 1) * x) * x := by ring
      _ ≤ 1 + (c + ((1 + c) ^ m - 1) + c * ((1 + c) ^ m - 1) * 1) * x := by
          have hsub : 0 ≤ c * ((1 + c) ^ m - 1) := mul_nonneg hc (by linarith)
          have hmul : c * ((1 + c) ^ m - 1) * x ≤ c * ((1 + c) ^ m - 1) * 1 :=
            mul_le_mul_of_nonneg_left hx1 hsub
          have hmul2 : (c + ((1 + c) ^ m - 1) + c * ((1 + c) ^ m - 1) * x) * x ≤
              (c + ((1 + c) ^ m - 1) + c * ((1 + c) ^ m - 1) * 1) * x :=
            mul_le_mul_of_nonneg_right (by linarith) hx0
          linarith
      _ = 1 + ((1 + c) ^ (m + 1) - 1) * x := by rw [pow_succ]; ring

private lemma factor_nonneg (S : Finset ℕ) (q : ℕ) (hq : q.Prime) :
    0 ≤ (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
      (1 - 1 / (q : ℝ)) ^ S.card := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hcard : (S.image fun d : ℕ => (d : ZMod q)).card ≤ q := by
    calc (S.image fun d : ℕ => (d : ZMod q)).card
        ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_le_univ _
      _ = q := ZMod.card q
  have hnum : 0 ≤ 1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q := by
    rw [sub_nonneg, div_le_one hq_pos]
    exact_mod_cast hcard
  have hden : 0 < 1 - 1 / (q : ℝ) := by
    rw [sub_pos, div_lt_one hq_pos]
    linarith
  exact div_nonneg hnum (pow_nonneg hden.le _)

private lemma factor_le_one_of_eq (S : Finset ℕ) (q : ℕ) (hq : q.Prime)
    (heq : (S.image fun d : ℕ => (d : ZMod q)).card = S.card) :
    (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
      (1 - 1 / (q : ℝ)) ^ S.card ≤ 1 := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hden : 0 < 1 - 1 / (q : ℝ) := by
    rw [sub_pos, div_lt_one hq_pos]
    linarith
  rw [heq, div_le_one (pow_pos hden _)]
  have ha : (-2 : ℝ) ≤ -(1 / (q : ℝ)) := by
    have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one hq_pos]; linarith
    linarith
  have hbern := one_add_mul_le_pow ha S.card
  calc 1 - (S.card : ℝ) / q
      = 1 + (S.card : ℝ) * (-(1 / (q : ℝ))) := by ring
    _ ≤ (1 + -(1 / (q : ℝ))) ^ S.card := hbern
    _ = (1 - 1 / (q : ℝ)) ^ S.card := by ring

private lemma factor_le_one_add (S : Finset ℕ) (q : ℕ) (hq : q.Prime) :
    (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
      (1 - 1 / (q : ℝ)) ^ S.card ≤ 1 + ((2 ^ (S.card + 1) : ℕ) : ℝ) / q := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hden : 0 < 1 - 1 / (q : ℝ) := by
    rw [sub_pos, div_lt_one hq_pos]
    linarith
  have hnum : 1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q ≤ 1 := by
    have : 0 ≤ ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q := by positivity
    linarith
  have hinv_mul : 1 ≤ (1 - 1 / (q : ℝ)) * (1 + 2 / (q : ℝ)) := by
    have hq0 : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hdiff : (1 - 1 / (q : ℝ)) * (1 + 2 / (q : ℝ)) - 1 = ((q : ℝ) - 2) / (q : ℝ) ^ 2 := by
      field_simp
      ring
    have : 0 ≤ ((q : ℝ) - 2) / (q : ℝ) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hinv : (1 - 1 / (q : ℝ))⁻¹ ≤ 1 + 2 / (q : ℝ) := by
    rw [inv_le_iff_one_le_mul₀' hden]
    exact hinv_mul
  have hx1 : 2 / (q : ℝ) ≤ 1 := by
    rw [div_le_one hq_pos]
    exact hq2
  have hpow : (1 + 2 / (q : ℝ)) ^ S.card ≤ 1 + ((2 ^ (S.card + 1) : ℕ) : ℝ) / q := by
    have h1 := pow_one_add_mul_le 1 (by norm_num) (2 / (q : ℝ)) (by positivity) hx1 S.card
    rw [one_mul] at h1
    calc (1 + 2 / (q : ℝ)) ^ S.card
        ≤ 1 + ((1 + 1 : ℝ) ^ S.card - 1) * (2 / (q : ℝ)) := h1
      _ ≤ 1 + (2 : ℝ) ^ S.card * (2 / (q : ℝ)) := by
          have : 0 ≤ 2 / (q : ℝ) := by positivity
          nlinarith
      _ = 1 + ((2 ^ (S.card + 1) : ℕ) : ℝ) / q := by
          push_cast [pow_succ]
          ring
  calc (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
          (1 - 1 / (q : ℝ)) ^ S.card
      ≤ 1 / (1 - 1 / (q : ℝ)) ^ S.card := div_le_div_of_nonneg_right hnum (pow_nonneg hden.le _)
    _ = ((1 - 1 / (q : ℝ))⁻¹) ^ S.card := by rw [one_div, inv_pow]
    _ ≤ (1 + 2 / (q : ℝ)) ^ S.card := pow_le_pow_left₀ (inv_nonneg.mpr hden.le) hinv _
    _ ≤ 1 + ((2 ^ (S.card + 1) : ℕ) : ℝ) / q := hpow

private lemma exists_pair_dvd_of_card_image_lt {S : Finset ℕ} {q : ℕ}
    (hlt : (S.image fun d : ℕ => (d : ZMod q)).card < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ q ∣ (b - a) := by
  have hnotinj : ¬ Set.InjOn (fun d : ℕ => (d : ZMod q)) (S : Set ℕ) := by
    intro hinj
    have := Finset.card_image_of_injOn hinj
    omega
  unfold Set.InjOn at hnotinj
  push Not at hnotinj
  obtain ⟨a, ha, b, hb, heq, hne⟩ := hnotinj
  rcases lt_or_gt_of_ne hne with hab | hba
  · refine ⟨a, ha, b, hb, hab, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub hab.le, heq, sub_self]
  · refine ⟨b, hb, a, ha, hba, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub hba.le, heq, sub_self]

private lemma one_le_prod_real {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ a ∈ s, 1 ≤ g a) : 1 ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ g a := hg a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ x ∈ s, g x := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma prod_le_prod_of_subset_real {α : Type*} [DecidableEq α] {s t : Finset α}
    (hst : s ⊆ t) (g : α → ℝ) (hg : ∀ a ∈ t, 1 ≤ g a) :
    ∏ a ∈ s, g a ≤ ∏ a ∈ t, g a := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ a ∈ t \ s, g a :=
    one_le_prod_real _ g (fun a ha => hg a (Finset.mem_sdiff.mp ha).1)
  have h0 : 0 ≤ ∏ a ∈ s, g a :=
    Finset.prod_nonneg (fun a ha => le_trans zero_le_one (hg a (hst ha)))
  exact le_mul_of_one_le_left h0 h1

private lemma prod_biUnion_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (g : β → ℝ) (hg : ∀ b, 1 ≤ g b) :
    ∏ b ∈ s.biUnion t, g b ≤ ∏ a ∈ s, ∏ b ∈ t a, g b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hmul : (∏ b ∈ t a ∪ s.biUnion t, g b) * (∏ b ∈ t a ∩ s.biUnion t, g b) =
        (∏ b ∈ t a, g b) * (∏ b ∈ s.biUnion t, g b) :=
      Finset.prod_union_inter
    have hge1 : 1 ≤ ∏ b ∈ t a ∩ s.biUnion t, g b := one_le_prod_real _ g (fun b _ => hg b)
    have hnonneg : 0 ≤ ∏ b ∈ t a ∪ s.biUnion t, g b :=
      Finset.prod_nonneg (fun b _ => le_trans zero_le_one (hg b))
    have hstep : ∏ b ∈ t a ∪ s.biUnion t, g b ≤ (∏ b ∈ t a, g b) * (∏ b ∈ s.biUnion t, g b) := by
      calc ∏ b ∈ t a ∪ s.biUnion t, g b
          ≤ (∏ b ∈ t a ∪ s.biUnion t, g b) * (∏ b ∈ t a ∩ s.biUnion t, g b) :=
            le_mul_of_one_le_right hnonneg hge1
        _ = (∏ b ∈ t a, g b) * (∏ b ∈ s.biUnion t, g b) := hmul
    exact hstep.trans (mul_le_mul_of_nonneg_left ih
      (Finset.prod_nonneg (fun b _ => le_trans zero_le_one (hg b))))

private lemma prod_le_sum_pow {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (g : α → ℝ) (hg : ∀ a ∈ s, 0 ≤ g a) :
    ∏ a ∈ s, g a ≤ ∑ a ∈ s, g a ^ s.card := by
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image s g hs
  calc ∏ a ∈ s, g a
      ≤ ∏ _a ∈ s, g a₀ := Finset.prod_le_prod hg (fun a ha => hmax a ha)
    _ = g a₀ ^ s.card := Finset.prod_const _
    _ ≤ ∑ a ∈ s, g a ^ s.card :=
        Finset.single_le_sum (fun a ha => pow_nonneg (hg a ha) _) ha₀

private lemma telescope_Icc (n : ℕ) (hn : 1 ≤ n) :
    ∑ q ∈ Finset.Icc 2 n, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) = 1 - 1 / (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hmem : m + 1 ∉ Finset.Icc 2 m := by simp
      have hset : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert hmem, ih hm]
      push_cast
      ring

private lemma sum_inv_sq_primesLE (L : ℕ) :
    ∑ q ∈ L.primesLE, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [Nat.primesLE]
  have hsub : L.primesLE ⊆ Finset.Icc 2 L := by
    intro q hq
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hq
    exact Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩
  calc ∑ q ∈ L.primesLE, (1 : ℝ) / (q : ℝ) ^ 2
      ≤ ∑ q ∈ Finset.Icc 2 L, (1 : ℝ) / (q : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ q ∈ Finset.Icc 2 L, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
        have hq0 : (0 : ℝ) < q := by linarith
        have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        have heq : 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
          field_simp
          ring
        rw [heq]
        exact one_div_le_one_div_of_le (mul_pos hq0 hq1) (by nlinarith)
    _ = 1 - 1 / (L : ℝ) := telescope_Icc L hL
    _ ≤ 1 := by
        have : 0 ≤ 1 / (L : ℝ) := by positivity
        linarith

private lemma prod_primes_dvd_of_mem {T : Finset ℕ} {n : ℕ}
    (hT : ∀ q ∈ T, q.Prime ∧ q ∣ n) : (∏ q ∈ T, q) ∣ n := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp' := hT p (Finset.mem_insert_self p s)
    have hs : (∏ q ∈ s, q) ∣ n := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' := (hT q (Finset.mem_insert_of_mem hq)).1
      have hne : p ≠ q := fun heq => hp (heq ▸ hq)
      exact (Nat.coprime_primes hp'.1 hq').mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd hp'.2 hs

private lemma card_filter_dvd_Icc (L d : ℕ) (_hd : 0 < d) :
    (((Finset.Icc 1 L).filter (fun n => d ∣ n)).card : ℝ) ≤ (L : ℝ) / d := by
  have hcard : ((Finset.Icc 1 L).filter (fun n => d ∣ n)).card ≤ (Finset.Icc 1 (L / d)).card := by
    refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      obtain ⟨⟨h1, hL⟩, hdiv⟩ := hn
      refine ⟨?_, Nat.div_le_div_right hL⟩
      by_contra h0
      have hdiv0 : n / d = 0 := Nat.lt_one_iff.mp (lt_of_not_ge h0)
      have : n = d * (n / d) := (Nat.mul_div_cancel' hdiv).symm
      rw [hdiv0, mul_zero] at this
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      dsimp only at heq
      calc n₁ = d * (n₁ / d) := (Nat.mul_div_cancel' hn₁.2).symm
        _ = d * (n₂ / d) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hn₂.2
  have hcard' : ((Finset.Icc 1 L).filter (fun n => d ∣ n)).card ≤ L / d := by
    simpa [Nat.card_Icc] using hcard
  calc (((Finset.Icc 1 L).filter (fun n => d ∣ n)).card : ℝ)
      ≤ ((L / d : ℕ) : ℝ) := by exact_mod_cast hcard'
    _ ≤ (L : ℝ) / d := Nat.cast_div_le

private lemma sum_h_Icc (M L : ℕ) :
    ∑ n ∈ Finset.Icc 1 L, ∏ q ∈ n.primeFactors, (1 + (M : ℝ) / q) ≤
      (L : ℝ) * Real.exp (M : ℝ) := by
  have hexpand : ∀ n ∈ Finset.Icc 1 L,
      ∏ q ∈ n.primeFactors, (1 + (M : ℝ) / q) ≤
        ∑ T ∈ L.primesLE.powerset,
          if (∏ q ∈ T, q) ∣ n then ∏ q ∈ T, ((M : ℝ) / q) else 0 := by
    intro n hn
    rw [Finset.prod_one_add]
    have hsub : n.primeFactors.powerset ⊆ L.primesLE.powerset := by
      refine Finset.powerset_mono.mpr fun q hq => ?_
      have hq' := Nat.mem_primeFactors.mp hq
      have hnL : n ≤ L := (Finset.mem_Icc.mp hn).2
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hq'.2.2) hq'.2.1).trans hnL,
        hq'.1⟩
    have hle : ∑ T ∈ n.primeFactors.powerset, ∏ q ∈ T, ((M : ℝ) / q) =
        ∑ T ∈ n.primeFactors.powerset,
          if (∏ q ∈ T, q) ∣ n then ∏ q ∈ T, ((M : ℝ) / q) else 0 := by
      refine Finset.sum_congr rfl fun T hT => ?_
      have hdiv : (∏ q ∈ T, q) ∣ n := by
        refine prod_primes_dvd_of_mem fun q hq => ?_
        have hqm := Nat.mem_primeFactors.mp (Finset.mem_powerset.mp hT hq)
        exact ⟨hqm.1, hqm.2.1⟩
      rw [if_pos hdiv]
    rw [hle]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun T _ _ => ?_
    split_ifs
    · exact Finset.prod_nonneg (fun q _ => by positivity)
    · exact le_rfl
  calc ∑ n ∈ Finset.Icc 1 L, ∏ q ∈ n.primeFactors, (1 + (M : ℝ) / q)
      ≤ ∑ n ∈ Finset.Icc 1 L, ∑ T ∈ L.primesLE.powerset,
          if (∏ q ∈ T, q) ∣ n then ∏ q ∈ T, ((M : ℝ) / q) else 0 :=
        Finset.sum_le_sum hexpand
    _ = ∑ T ∈ L.primesLE.powerset, ∑ n ∈ Finset.Icc 1 L,
          if (∏ q ∈ T, q) ∣ n then ∏ q ∈ T, ((M : ℝ) / q) else 0 :=
        Finset.sum_comm
    _ = ∑ T ∈ L.primesLE.powerset,
          (((Finset.Icc 1 L).filter (fun n => (∏ q ∈ T, q) ∣ n)).card : ℝ) *
            ∏ q ∈ T, ((M : ℝ) / q) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ T ∈ L.primesLE.powerset,
          ((L : ℝ) / ((∏ q ∈ T, q : ℕ) : ℝ)) * ∏ q ∈ T, ((M : ℝ) / q) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hd : 0 < ∏ q ∈ T, q := by
          refine Finset.prod_pos fun q hq => ?_
          exact (Nat.mem_primesLE.mp (Finset.mem_powerset.mp hT hq)).2.pos
        exact mul_le_mul_of_nonneg_right (card_filter_dvd_Icc L (∏ q ∈ T, q) hd)
          (Finset.prod_nonneg fun q _ => by positivity)
    _ = (L : ℝ) * ∑ T ∈ L.primesLE.powerset, ∏ q ∈ T, ((M : ℝ) / (q : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Nat.cast_prod, div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
        congr 1
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [div_div, sq]
    _ = (L : ℝ) * ∏ q ∈ L.primesLE, (1 + (M : ℝ) / (q : ℝ) ^ 2) := by
        rw [← Finset.prod_one_add]
    _ ≤ (L : ℝ) * ∏ q ∈ L.primesLE, Real.exp ((M : ℝ) / (q : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg L)
        refine Finset.prod_le_prod (fun q _ => by positivity) (fun q _ => ?_)
        linarith [Real.add_one_le_exp ((M : ℝ) / (q : ℝ) ^ 2)]
    _ = (L : ℝ) * Real.exp (∑ q ∈ L.primesLE, (M : ℝ) / (q : ℝ) ^ 2) := by
        rw [Real.exp_sum]
    _ ≤ (L : ℝ) * Real.exp (M : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg L)
        have hsum : ∑ q ∈ L.primesLE, (M : ℝ) / (q : ℝ) ^ 2 =
            (M : ℝ) * ∑ q ∈ L.primesLE, (1 : ℝ) / (q : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        rw [hsum]
        calc (M : ℝ) * ∑ q ∈ L.primesLE, (1 : ℝ) / (q : ℝ) ^ 2
            ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left (sum_inv_sq_primesLE L) (Nat.cast_nonneg M)
          _ = M := mul_one _

private lemma card_powersetCard_filter_mem2 (L k a b : ℕ) (hk : 2 ≤ k) (hab : a ≠ b) :
    (((Finset.range L).powersetCard k).filter (fun S => a ∈ S ∧ b ∈ S)).card ≤ L ^ (k - 2) := by
  have hcard : (((Finset.range L).powersetCard k).filter (fun S => a ∈ S ∧ b ∈ S)).card ≤
      ((Finset.range L).powersetCard (k - 2)).card := by
    refine Finset.card_le_card_of_injOn (fun S => (S.erase a).erase b) ?_ ?_
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      obtain ⟨⟨hsub, hcardS⟩, ha, hb⟩ := hS
      refine ⟨?_, ?_⟩
      · exact (Finset.erase_subset b _).trans ((Finset.erase_subset a _).trans hsub)
      · have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
        rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hcardS]
        omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
      have hb₁ : b ∈ S₁.erase a := Finset.mem_erase.mpr ⟨hab.symm, hS₁.2.2⟩
      have hb₂ : b ∈ S₂.erase a := Finset.mem_erase.mpr ⟨hab.symm, hS₂.2.2⟩
      dsimp only at heq
      have heq1 : S₁.erase a = S₂.erase a := by
        rw [← Finset.insert_erase hb₁, ← Finset.insert_erase hb₂, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq1]
  calc (((Finset.range L).powersetCard k).filter (fun S => a ∈ S ∧ b ∈ S)).card
      ≤ ((Finset.range L).powersetCard (k - 2)).card := hcard
    _ = L.choose (k - 2) := by rw [Finset.card_powersetCard, Finset.card_range]
    _ ≤ L ^ (k - 2) := Nat.choose_le_pow L (k - 2)

theorem main_proof : OMA.R_mo_229275_R1_H1_R1_H2_R1.H2 := by
  intro k hk
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨2, by norm_num, fun L hL => ?_⟩
    have hterm : ∀ S ∈ (Finset.range L).powersetCard 1,
        1 + |∏ q ∈ L.primesLE, (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
          (1 - 1 / (q : ℝ)) ^ S.card| = 2 := by
      intro S hS
      have hcard : S.card = 1 := (Finset.mem_powersetCard.mp hS).2
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      have hprod : ∏ q ∈ L.primesLE,
          (1 - ((({a} : Finset ℕ).image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
            (1 - 1 / (q : ℝ)) ^ ({a} : Finset ℕ).card = 1 := by
        refine Finset.prod_eq_one fun q hq => ?_
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.pos
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.two_le
        have hden : (1 : ℝ) - (q : ℝ)⁻¹ ≠ 0 := by
          have : (q : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
          linarith
        simp [hden]
      rw [hprod]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_range, Nat.choose_one_right, nsmul_eq_mul, pow_one]
    linarith
  · have hk_ge2 : 2 ≤ k := hk2
    set c : ℕ := 2 ^ (k + 1)
    set M : ℕ := (1 + c) ^ (k * k)
    refine ⟨1 + Real.exp (M : ℝ), by positivity, fun L hL => ?_⟩
    let h : ℕ → ℝ := fun n => ∏ q ∈ n.primeFactors, (1 + (M : ℝ) / q)
    let g : ℕ → ℝ := fun n => ∏ q ∈ n.primeFactors, (1 + (c : ℝ) / q)
    have hg_ge1 : ∀ n, 1 ≤ g n := fun n =>
      one_le_prod_real _ _ (fun q _ => by
        have : 0 ≤ (c : ℝ) / q := by positivity
        linarith)
    have hg_pow_le : ∀ n, g n ^ (k * k) ≤ h n := by
      intro n
      dsimp only [g, h]
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod (fun q _ => by positivity) fun q hq => ?_
      have hq' := Nat.mem_primeFactors.mp hq
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq'.1.pos
      have hq1 : 1 / (q : ℝ) ≤ 1 := by
        rw [div_le_one hq_pos]
        exact_mod_cast hq'.1.one_lt.le
      have h1 := pow_one_add_mul_le (c : ℝ) (Nat.cast_nonneg c) (1 / (q : ℝ)) (by positivity)
        hq1 (k * k)
      have hlhs : (1 + (c : ℝ) * (1 / (q : ℝ))) ^ (k * k) = (1 + (c : ℝ) / q) ^ (k * k) := by
        ring
      rw [hlhs] at h1
      calc (1 + (c : ℝ) / q) ^ (k * k)
          ≤ 1 + ((1 + (c : ℝ)) ^ (k * k) - 1) * (1 / (q : ℝ)) := h1
        _ ≤ 1 + (1 + (c : ℝ)) ^ (k * k) * (1 / (q : ℝ)) := by
            have : 0 ≤ 1 / (q : ℝ) := by positivity
            nlinarith
        _ = 1 + (M : ℝ) / q := by
            dsimp only [M]
            push_cast
            ring
    have hW_bound : ∀ S ∈ (Finset.range L).powersetCard k,
        1 + |∏ q ∈ L.primesLE, (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
          (1 - 1 / (q : ℝ)) ^ S.card| ≤
          1 + ∑ p ∈ S.offDiag.filter (fun p => p.1 < p.2), h (p.2 - p.1) := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hprod_nonneg : 0 ≤ ∏ q ∈ L.primesLE,
          (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
            (1 - 1 / (q : ℝ)) ^ S.card :=
        Finset.prod_nonneg fun q hq => factor_nonneg S q (Nat.mem_primesLE.mp hq).2
      rw [abs_of_nonneg hprod_nonneg]
      refine add_le_add le_rfl ?_
      let D := L.primesLE.filter (fun q => (S.image fun d : ℕ => (d : ZMod q)).card < k)
      let f : ℕ → ℝ := fun q => (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
        (1 - 1 / (q : ℝ)) ^ S.card
      have hsplit : ∏ q ∈ L.primesLE, f q =
          (∏ q ∈ D, f q) * (∏ q ∈ L.primesLE.filter
            (fun q => ¬ (S.image fun d : ℕ => (d : ZMod q)).card < k), f q) :=
        (Finset.prod_filter_mul_prod_filter_not L.primesLE _ f).symm
      have hcomp_le1 : ∏ q ∈ L.primesLE.filter
          (fun q => ¬ (S.image fun d : ℕ => (d : ZMod q)).card < k), f q ≤ 1 := by
        refine Finset.prod_le_one (fun q hq => factor_nonneg S q
          (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2) fun q hq => ?_
        have hq' := Finset.mem_filter.mp hq
        have hcard_le : (S.image fun d : ℕ => (d : ZMod q)).card ≤ S.card := Finset.card_image_le
        have heq : (S.image fun d : ℕ => (d : ZMod q)).card = S.card := by omega
        exact factor_le_one_of_eq S q (Nat.mem_primesLE.mp hq'.1).2 heq
      have hD_le : ∏ q ∈ D, f q ≤ ∏ q ∈ D, (1 + (c : ℝ) / q) := by
        refine Finset.prod_le_prod (fun q hq => factor_nonneg S q
          (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2) fun q hq => ?_
        have hle := factor_le_one_add S q (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2
        simpa only [f, hScard, c] using hle
      let P := S.offDiag.filter (fun p => p.1 < p.2)
      have hD_sub : D ⊆ P.biUnion (fun p => (p.2 - p.1).primeFactors) := by
        intro q hq
        obtain ⟨hqL, hqlt⟩ := Finset.mem_filter.mp hq
        have hqp : q.Prime := (Nat.mem_primesLE.mp hqL).2
        obtain ⟨a, ha, b, hb, hab, hdvd⟩ := exists_pair_dvd_of_card_image_lt (hScard ▸ hqlt)
        refine Finset.mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hab.ne⟩, hab⟩
        · exact Nat.mem_primeFactors.mpr ⟨hqp, hdvd, by omega⟩
      have hP_nonempty : P.Nonempty := by
        have h1lt : 1 < S.card := by omega
        obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp h1lt
        rcases lt_or_gt_of_ne hne with hab | hba
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha, hb, hab.ne⟩, hab⟩⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb, ha, hba.ne⟩, hba⟩⟩
      have hP_card_le : P.card ≤ k * k := by
        calc P.card ≤ S.offDiag.card := Finset.card_filter_le _ _
          _ ≤ (S ×ˢ S).card := Finset.card_le_card (fun p hp =>
              Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩)
          _ = k * k := by rw [Finset.card_product, hScard]
      calc ∏ q ∈ L.primesLE, f q
          = (∏ q ∈ D, f q) * (∏ q ∈ L.primesLE.filter
              (fun q => ¬ (S.image fun d : ℕ => (d : ZMod q)).card < k), f q) := hsplit
        _ ≤ (∏ q ∈ D, f q) * 1 := mul_le_mul_of_nonneg_left hcomp_le1
              (Finset.prod_nonneg fun q hq => factor_nonneg S q
                (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2)
        _ = ∏ q ∈ D, f q := mul_one _
        _ ≤ ∏ q ∈ D, (1 + (c : ℝ) / q) := hD_le
        _ ≤ ∏ q ∈ P.biUnion (fun p => (p.2 - p.1).primeFactors), (1 + (c : ℝ) / q) :=
              prod_le_prod_of_subset_real hD_sub (fun q => 1 + (c : ℝ) / q)
                (fun q _ => le_add_of_nonneg_right (by positivity))
        _ ≤ ∏ p ∈ P, g (p.2 - p.1) :=
              prod_biUnion_le P (fun p => (p.2 - p.1).primeFactors) (fun q => 1 + (c : ℝ) / q)
                (fun q => le_add_of_nonneg_right (by positivity))
        _ ≤ ∑ p ∈ P, g (p.2 - p.1) ^ P.card :=
              prod_le_sum_pow P hP_nonempty (fun p => g (p.2 - p.1))
                (fun p _ => le_trans zero_le_one (hg_ge1 _))
        _ ≤ ∑ p ∈ P, g (p.2 - p.1) ^ (k * k) :=
              Finset.sum_le_sum fun p _ => pow_le_pow_right₀ (hg_ge1 _) hP_card_le
        _ ≤ ∑ p ∈ P, h (p.2 - p.1) := Finset.sum_le_sum fun p _ => hg_pow_le _
    let Q := ((Finset.range L) ×ˢ (Finset.range L)).filter (fun p => p.1 < p.2)
    have hsum1 : ∑ S ∈ (Finset.range L).powersetCard k, (1 : ℝ) ≤ (L : ℝ) ^ k := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.choose_le_pow L k
    have hsum2 : ∑ S ∈ (Finset.range L).powersetCard k,
        ∑ p ∈ S.offDiag.filter (fun p => p.1 < p.2), h (p.2 - p.1) ≤
          Real.exp (M : ℝ) * (L : ℝ) ^ k := by
      have hswap : ∑ S ∈ (Finset.range L).powersetCard k,
          ∑ p ∈ S.offDiag.filter (fun p => p.1 < p.2), h (p.2 - p.1) =
          ∑ p ∈ Q,
            ((((Finset.range L).powersetCard k).filter (fun S => p.1 ∈ S ∧ p.2 ∈ S)).card : ℝ) *
              h (p.2 - p.1) := by
        have hstep1 : ∀ S ∈ (Finset.range L).powersetCard k,
            ∑ p ∈ S.offDiag.filter (fun p => p.1 < p.2), h (p.2 - p.1) =
              ∑ p ∈ Q, if p.1 ∈ S ∧ p.2 ∈ S then h (p.2 - p.1) else 0 := by
          intro S hS
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext ⟨a, b⟩
          have hsub : S ⊆ Finset.range L := (Finset.mem_powersetCard.mp hS).1
          simp only [Q, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
          constructor
          · rintro ⟨⟨ha, hb, _⟩, hlt⟩
            exact ⟨⟨⟨hsub ha, hsub hb⟩, hlt⟩, ha, hb⟩
          · rintro ⟨⟨_, hlt⟩, ha, hb⟩
            exact ⟨⟨ha, hb, hlt.ne⟩, hlt⟩
        rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hQ_sum : ∑ p ∈ Q, h (p.2 - p.1) ≤
          (L : ℝ) * ∑ n ∈ Finset.Icc 1 L, h n := by
        have hQ_eq : ∑ p ∈ Q, h (p.2 - p.1) =
            ∑ a ∈ Finset.range L, ∑ b ∈ (Finset.range L).filter (fun b => a < b), h (b - a) := by
          dsimp only [Q]
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_filter]
        rw [hQ_eq]
        calc ∑ a ∈ Finset.range L, ∑ b ∈ (Finset.range L).filter (fun b => a < b), h (b - a)
            ≤ ∑ _a ∈ Finset.range L, ∑ n ∈ Finset.Icc 1 L, h n := by
              refine Finset.sum_le_sum fun a _ => ?_
              have himg : ∑ b ∈ (Finset.range L).filter (fun b => a < b), h (b - a) =
                  ∑ n ∈ ((Finset.range L).filter (fun b => a < b)).image (fun b => b - a), h n := by
                rw [Finset.sum_image]
                intro b₁ hb₁ b₂ hb₂ heq
                dsimp only at heq
                have h1 : a < b₁ := (Finset.mem_filter.mp hb₁).2
                have h2 : a < b₂ := (Finset.mem_filter.mp hb₂).2
                omega
              rw [himg]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                (fun n _ _ => Finset.prod_nonneg fun q _ => by positivity)
              intro n hn
              obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hn
              obtain ⟨hbL, hlt⟩ := Finset.mem_filter.mp hb
              have hb' : b < L := Finset.mem_range.mp hbL
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          _ = (L : ℝ) * ∑ n ∈ Finset.Icc 1 L, h n := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hLk : (L : ℝ) ^ (k - 2) * ((L : ℝ) * (L : ℝ)) = (L : ℝ) ^ k := by
        rw [← sq, ← pow_add]
        congr 1
        omega
      calc ∑ S ∈ (Finset.range L).powersetCard k,
            ∑ p ∈ S.offDiag.filter (fun p => p.1 < p.2), h (p.2 - p.1)
          = ∑ p ∈ Q,
              ((((Finset.range L).powersetCard k).filter (fun S => p.1 ∈ S ∧ p.2 ∈ S)).card : ℝ) *
                h (p.2 - p.1) := hswap
        _ ≤ ∑ p ∈ Q, (L : ℝ) ^ (k - 2) * h (p.2 - p.1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
            have hcard := card_powersetCard_filter_mem2 L k p.1 p.2 hk_ge2 hne
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun q _ => by positivity)
            exact_mod_cast hcard
        _ = (L : ℝ) ^ (k - 2) * ∑ p ∈ Q, h (p.2 - p.1) := by rw [← Finset.mul_sum]
        _ ≤ (L : ℝ) ^ (k - 2) * ((L : ℝ) * ∑ n ∈ Finset.Icc 1 L, h n) :=
            mul_le_mul_of_nonneg_left hQ_sum (by positivity)
        _ ≤ (L : ℝ) ^ (k - 2) * ((L : ℝ) * ((L : ℝ) * Real.exp (M : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_h_Icc M L) (Nat.cast_nonneg L)) (by positivity)
        _ = Real.exp (M : ℝ) * ((L : ℝ) ^ (k - 2) * ((L : ℝ) * (L : ℝ))) := by ring
        _ = Real.exp (M : ℝ) * (L : ℝ) ^ k := by rw [hLk]
    calc ∑ S ∈ (Finset.range L).powersetCard k,
          (1 + |∏ q ∈ L.primesLE, (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
            (1 - 1 / (q : ℝ)) ^ S.card|)
        ≤ ∑ S ∈ (Finset.range L).powersetCard k,
            (1 + ∑ p ∈ S.offDiag.filter (fun p => p.1 < p.2), h (p.2 - p.1)) :=
          Finset.sum_le_sum hW_bound
      _ = (∑ S ∈ (Finset.range L).powersetCard k, (1 : ℝ)) +
            ∑ S ∈ (Finset.range L).powersetCard k,
              ∑ p ∈ S.offDiag.filter (fun p => p.1 < p.2), h (p.2 - p.1) :=
          Finset.sum_add_distrib
      _ ≤ (L : ℝ) ^ k + Real.exp (M : ℝ) * (L : ℝ) ^ k := add_le_add hsum1 hsum2
      _ = (1 + Real.exp (M : ℝ)) * (L : ℝ) ^ k := by ring

end OMA.Proof_mo_229275_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_229275_R1_H1_R1_H2_R1.H2 :=
  OMA.Proof_mo_229275_R1_H1_R1_H2_R1_H2.main_proof

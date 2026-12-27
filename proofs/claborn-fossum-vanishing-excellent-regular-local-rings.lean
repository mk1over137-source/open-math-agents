import OMAStatements.S_claborn_fossum_vanishing_excellent_regular_local_rings
import Mathlib

namespace OMA.CLABORNFOSSUMVANISHINGEXCELLENTREGULARLOCALRINGS

open OMA.S_claborn_fossum_vanishing_excellent_regular_local_rings

open OMA.S_claborn_fossum_vanishing_excellent_regular_local_rings

universe u

theorem princ_aux {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x y : R) (hm : IsLocalRing.maximalIdeal R = Ideal.span {x, y}) (p : Ideal R) [hp : p.IsPrime]
    (hx : x ∉ p) : ∃ f, p = Ideal.span {f} := by
  have hxm : x ∈ IsLocalRing.maximalIdeal R := by rw [hm]; exact Ideal.subset_span (by simp)
  have hym : y ∈ IsLocalRing.maximalIdeal R := by rw [hm]; exact Ideal.subset_span (by simp)
  have hjac : IsLocalRing.maximalIdeal R ≤ Ideal.jacobson ⊥ := IsLocalRing.maximalIdeal_le_jacobson _
  have hfg : (p : Submodule R R).FG := IsNoetherian.noetherian p
  have hdivx : ∀ c : R, c * x ∈ p → c ∈ p := fun c hc => (hp.mem_or_mem hc).resolve_right hx
  have hrep : ∀ (n : ℕ) (g : R), g ∈ Ideal.span {y ^ n} ⊔ Ideal.span {x} →
      ∃ a b, a * y ^ n + b * x = g := by
    intro n g h1
    rw [Submodule.mem_sup] at h1
    obtain ⟨u, hu, v, hv, huv⟩ := h1
    rw [Ideal.mem_span_singleton'] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    exact ⟨a, b, huv⟩
  by_cases hall : ∀ n : ℕ, p ≤ Ideal.span {y ^ n} ⊔ Ideal.span {x}
  · have hpx : p ≤ Ideal.span {x} := by
      intro g hg
      have key : (Ideal.Quotient.mk (Ideal.span {x}) g) ∈
          (⨅ i : ℕ, (IsLocalRing.maximalIdeal R) ^ i • ⊤ : Submodule R (R ⧸ Ideal.span {x})) := by
        rw [Submodule.mem_iInf]
        intro n
        obtain ⟨a, b, rfl⟩ := hrep n g (hall n hg)
        have e : (Ideal.Quotient.mk (Ideal.span {x})) (a * y ^ n + b * x) =
            (y ^ n) • (Ideal.Quotient.mk (Ideal.span {x}) a) := by
          have hz : (Ideal.Quotient.mk (Ideal.span {x})) (b * x) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x))
          rw [map_add, hz, add_zero, mul_comm, map_mul]
          rfl
        rw [e]
        exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hym n) Submodule.mem_top
      rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (I := IsLocalRing.maximalIdeal R)
        (M := R ⧸ Ideal.span {x}) (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at key
      exact Ideal.Quotient.eq_zero_iff_mem.mp ((Submodule.mem_bot R).mp key)
    have hbot : p = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R) p hfg _ hjac
      intro g hg
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (hpx hg)
      have hc : c ∈ p := hdivx c hg
      have e : c * x = x • c := by rw [smul_eq_mul, mul_comm]
      rw [e]
      exact Submodule.smul_mem_smul hxm hc
    exact ⟨0, by rw [hbot]; simp⟩
  · push Not at hall
    classical
    have hN := Nat.find_spec hall
    have hmin : ∀ k, k < Nat.find hall → p ≤ Ideal.span {y ^ k} ⊔ Ideal.span {x} :=
      fun k hk => not_not.mp (Nat.find_min hall hk)
    obtain ⟨n, hn⟩ : ∃ n, Nat.find hall = n + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero ?_
      intro h0
      rw [h0] at hN
      apply hN
      simp
    rw [hn] at hN
    have hpn : p ≤ Ideal.span {y ^ n} ⊔ Ideal.span {x} := hmin n (by omega)
    obtain ⟨g, hg, hgn⟩ := SetLike.not_le_iff_exists.mp hN
    obtain ⟨a, b, rfl⟩ := hrep n g (hpn hg)
    have ha : IsUnit a := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro ham
      rw [hm, Ideal.mem_span_pair] at ham
      obtain ⟨c, d, rfl⟩ := ham
      apply hgn
      rw [Submodule.mem_sup]
      exact ⟨d * y ^ (n + 1), Ideal.mem_span_singleton'.mpr ⟨d, rfl⟩, (c * y ^ n + b) * x,
        Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩, by ring⟩
    obtain ⟨u, rfl⟩ := ha
    have eu : (↑u⁻¹ : R) * ↑u = 1 := u.inv_mul
    refine ⟨↑u⁻¹ * (↑u * y ^ n + b * x), le_antisymm ?_ ?_⟩
    · apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal R) hfg hjac
      intro h hh
      obtain ⟨a', b', rfl⟩ := hrep n h (hpn hh)
      have hc : (b' - a' * ↑u⁻¹ * b) * x ∈ p := by
        have e : (b' - a' * ↑u⁻¹ * b) * x =
            (a' * y ^ n + b' * x) - a' * (↑u⁻¹ * (↑u * y ^ n + b * x)) := by
          linear_combination (a' * y ^ n) * eu
        rw [e]
        exact p.sub_mem hh (p.mul_mem_left _ (p.mul_mem_left _ hg))
      have hc' := hdivx _ hc
      rw [Submodule.mem_sup]
      refine ⟨a' * (↑u⁻¹ * (↑u * y ^ n + b * x)), Ideal.mem_span_singleton'.mpr ⟨a', rfl⟩,
        x • (b' - a' * ↑u⁻¹ * b), Submodule.smul_mem_smul hxm hc', ?_⟩
      rw [smul_eq_mul]
      linear_combination (a' * y ^ n) * eu
    · rw [Ideal.span_singleton_le_iff_mem]
      exact p.mul_mem_left _ hg

theorem princ {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x y : R) (hm : IsLocalRing.maximalIdeal R = Ideal.span {x, y}) (p : Ideal R) [hp : p.IsPrime]
    (hpm : p ≠ IsLocalRing.maximalIdeal R) : ∃ f, p = Ideal.span {f} := by
  by_cases hx : x ∈ p
  · have hy : y ∉ p := by
      intro hy
      apply hpm
      refine le_antisymm (IsLocalRing.le_maximalIdeal hp.ne_top) ?_
      rw [hm, Ideal.span_le]
      rintro z (rfl | rfl) <;> assumption
    exact princ_aux y x (by rw [hm, Set.pair_comm]) p hy
  · exact princ_aux x y hm p hx

theorem div_single {R : Type u} [CommRing R] (j : ℕ) (p : Pts R j) (q : Ideal R) [hq : q.IsPrime]
    (f : R) (h1 : q.height + 1 = j) (h2 : f ∉ q) (h3 : q ⊔ Ideal.span {f} = p.1.asIdeal) :
    IsDiv (Finsupp.single p (1 : ℤ)) := by
  classical
  refine ⟨⟨q, hq⟩, f, h1, h2, fun p' => ⟨?_, ?_⟩⟩
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · unfold ordAt
    show _ = Module.length _ (_ ⧸ (q ⊔ Ideal.span {f}).map _)
    rw [h3]
    by_cases hpp : p = p'
    · subst hpp
      rw [Finsupp.single_apply, if_pos rfl]
      have hmax : (p.1.asIdeal.map (algebraMap R (Localization.AtPrime p.1.asIdeal))) =
          IsLocalRing.maximalIdeal _ := Localization.AtPrime.map_eq_maximalIdeal
      symm
      simp only [Int.toNat_one, Nat.cast_one]
      rw [Module.length_eq_one_iff, hmax, isSimpleModule_iff_isCoatom]
      exact Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal _)
    · rw [Finsupp.single_apply, if_neg hpp]
      symm
      simp only [Int.toNat_zero, Nat.cast_zero]
      rw [Module.length_eq_zero_iff, Ideal.Quotient.subsingleton_iff]
      by_contra hne0
      have hne := (IsLocalization.map_algebraMap_ne_top_iff_disjoint p'.1.asIdeal.primeCompl
        (S := Localization.AtPrime p'.1.asIdeal) p.1.asIdeal).mp hne0
      have hle : p.1.asIdeal ≤ p'.1.asIdeal := by
        intro a ha
        by_contra hna
        exact Set.disjoint_left.mp hne hna ha
      have hpr : p.1.asIdeal.IsPrime := p.1.isPrime
      have hfh : p.1.asIdeal.FiniteHeight := ⟨Or.inr (by rw [p.2]; exact ENat.natCast_ne_top j)⟩
      have e := Ideal.eq_of_le_of_height_le _ hle (by rw [p.2, p'.2])
      exact hpp (Subtype.ext (PrimeSpectrum.ext e))

theorem main' : 
    ∀ (R : Type u) [CommRing R] [IsDomain R] [IsRegularLocalRing R],
    ringKrullDim R ≤ 2 → ∀ j : ℕ, 0 < j → Subsingleton (CH R j)
    := by
  intro R _ _ _ hdim j hj
  classical
  have hfgm : (IsLocalRing.maximalIdeal R).FG := IsNoetherian.noetherian _
  have hreg : (((IsLocalRing.maximalIdeal R).spanFinrank : ℕ) : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have hmh : (IsLocalRing.maximalIdeal R).height =
      (((IsLocalRing.maximalIdeal R).spanFinrank : ℕ) : ℕ∞) := by
    have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [← hreg] at h
    exact_mod_cast h
  have hd2 : (IsLocalRing.maximalIdeal R).spanFinrank ≤ 2 := by
    rw [← hreg] at hdim
    exact_mod_cast hdim
  have hgn := Submodule.FG.generators_ncard hfgm
  have hgs := Submodule.span_generators (IsLocalRing.maximalIdeal R)
  have key : ∀ p : Pts R j, IsDiv (Finsupp.single p (1 : ℤ)) := by
    intro p
    have hpp : p.1.asIdeal.IsPrime := p.1.isPrime
    have hfh : p.1.asIdeal.FiniteHeight := ⟨Or.inr (by rw [p.2]; exact ENat.natCast_ne_top j)⟩
    have hple : p.1.asIdeal ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hpp.ne_top
    have hjd : j ≤ (IsLocalRing.maximalIdeal R).spanFinrank := by
      have h := Ideal.height_mono hple
      rw [p.2, hmh] at h
      exact_mod_cast h
    have hbot0 : (⊥ : Ideal R).height = 0 := Ideal.height_bot
    have fin1 : ∀ f : R, p.1.asIdeal = Ideal.span {f} → j = 1 →
        IsDiv (Finsupp.single p (1 : ℤ)) := by
      intro f hf hj1
      have hf0 : f ≠ 0 := by
        rintro rfl
        have e : p.1.asIdeal = ⊥ := by rw [hf]; simp
        have h2 := p.2
        rw [e, hbot0, hj1] at h2
        norm_num at h2
      refine div_single j p ⊥ f ?_ (by simpa using hf0) (by rw [bot_sup_eq, hf])
      rw [hbot0, hj1]
      norm_num
    obtain h0 | h1 | h2 : (IsLocalRing.maximalIdeal R).spanFinrank = 0 ∨
        (IsLocalRing.maximalIdeal R).spanFinrank = 1 ∨
        (IsLocalRing.maximalIdeal R).spanFinrank = 2 := by omega
    · omega
    · have hj1 : j = 1 := by omega
      have hpm : p.1.asIdeal = IsLocalRing.maximalIdeal R :=
        Ideal.eq_of_le_of_height_le _ hple (by rw [hmh, p.2, h1, hj1])
      rw [h1, Set.ncard_eq_one] at hgn
      obtain ⟨a, ha⟩ := hgn
      rw [ha] at hgs
      exact fin1 a (by rw [hpm, ← hgs]) hj1
    · rw [h2, Set.ncard_eq_two] at hgn
      obtain ⟨x, y, hxy, hs⟩ := hgn
      rw [hs] at hgs
      have hm : IsLocalRing.maximalIdeal R = Ideal.span {x, y} := hgs.symm
      obtain hj1 | hj2 : j = 1 ∨ j = 2 := by omega
      · have hpm : p.1.asIdeal ≠ IsLocalRing.maximalIdeal R := by
          intro h
          have h3 := p.2
          rw [h, hmh, h2, hj1] at h3
          norm_num at h3
        obtain ⟨f, hf⟩ := princ x y hm p.1.asIdeal hpm
        exact fin1 f hf hj1
      · have hpm : p.1.asIdeal = IsLocalRing.maximalIdeal R :=
          Ideal.eq_of_le_of_height_le _ hple (by rw [hmh, p.2, h2, hj2])
        have hx0 : x ≠ 0 := by
          rintro rfl
          have e : IsLocalRing.maximalIdeal R = Submodule.span R {y} := by
            rw [hm]
            simp [Ideal.span]
          have hle := Submodule.spanFinrank_span_le_ncard_of_finite (R := R)
            (Set.finite_singleton y)
          rw [← e, h2, Set.ncard_singleton] at hle
          omega
        have hxm : x ∈ IsLocalRing.maximalIdeal R := by
          rw [hm]; exact Ideal.subset_span (by simp)
        have hym : y ∈ IsLocalRing.maximalIdeal R := by
          rw [hm]; exact Ideal.subset_span (by simp)
        obtain ⟨q, hqmin, hqle⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {x})
          (J := IsLocalRing.maximalIdeal R) ((Ideal.span_singleton_le_iff_mem _).mpr hxm)
        have hqp : q.IsPrime := hqmin.1.1
        have hxq : x ∈ q := hqmin.1.2 (Ideal.mem_span_singleton_self x)
        have hq1 : q.height ≤ 1 :=
          Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) q hqmin
        have hq0 : q.height ≠ 0 := by
          intro h
          have hb : (⊥ : Ideal R) < q :=
            bot_lt_iff_ne_bot.mpr (fun hq => hx0 (by rw [hq] at hxq; exact hxq))
          have h4 := Ideal.height_strict_mono_of_isPrime hb
          rw [h] at h4
          exact not_lt_bot h4
        have hqh : q.height = 1 :=
          le_antisymm hq1 (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hq0))
        have hyq : y ∉ q := by
          intro hyq
          have h5 : IsLocalRing.maximalIdeal R ≤ q := by
            rw [hm, Ideal.span_le]
            rintro z (rfl | rfl) <;> assumption
          have hqm : q = IsLocalRing.maximalIdeal R := le_antisymm hqle h5
          rw [hqm, hmh, h2] at hqh
          norm_num at hqh
        refine div_single j p q y ?_ hyq ?_
        · rw [hqh, hj2]
          norm_num
        · rw [hpm]
          apply le_antisymm
          · exact sup_le hqle ((Ideal.span_singleton_le_iff_mem _).mpr hym)
          · rw [hm, Ideal.span_le]
            rintro z (rfl | rfl)
            · exact Ideal.mem_sup_left hxq
            · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have htop : AddSubgroup.closure {z : Cyc R j | IsDiv z} = ⊤ := by
    rw [eq_top_iff]
    intro z hz
    clear hz
    induction z using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add f g hf hg => exact add_mem hf hg
    | single p n =>
      have e : Finsupp.single p n = n • Finsupp.single p (1 : ℤ) := by
        rw [Finsupp.smul_single_one]
      rw [e]
      have hk : Finsupp.single p (1 : ℤ) ∈ {z : Cyc R j | IsDiv z} := key p
      exact zsmul_mem (AddSubgroup.subset_closure hk) n
  show Subsingleton (Cyc R j ⧸ AddSubgroup.closure {z : Cyc R j | IsDiv z})
  rw [htop]
  exact QuotientAddGroup.subsingleton_quotient_top

end OMA.CLABORNFOSSUMVANISHINGEXCELLENTREGULARLOCALRINGS

theorem OMA.solution : type_of% @OMA.S_claborn_fossum_vanishing_excellent_regular_local_rings.main := by
  exact OMA.CLABORNFOSSUMVANISHINGEXCELLENTREGULARLOCALRINGS.main'

import OMAStatements.S_mo_209849

/-!
# Tail bounds for suprema of random processes
Source: https://mathoverflow.net/questions/209849 (Roy Han)
Credit: @mk1over137-source

The question asks both for positive non-Gaussian results and whether
marginal moment conditions can imply a uniform polynomial bound.
A common upper bound and a finite second moment below it for one fixed
coordinate suffice, even for dependent variables. The first conjunct
uses n+1 coordinates to cover all nonempty finite maxima.

For the obstruction, even one fixed law sampled independently can have
variance at most one and every exponential square moment finite while
its centered maximum defeats every decaying bound. The law lives on
the natural numbers and the measured value at k is k squared. All
squares have positive probability. At an appropriate positive sample
size, every outcome misses the closed interval around the mean.

Related proposals: https://github.com/lefttosolve2/open-math-agents/pull/165645
and https://github.com/lefttosolve2/open-math-agents/pull/265145.
The obstruction here uses the product measure in every dimension.
-/

noncomputable section
namespace OMA.S_mo_209849
open MeasureTheory ProbabilityTheory

/-- An upper endpoint together with a square-integrable gap from one observation
gives a dimension-free bound, even with arbitrary dependence. -/
theorem upper_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M V : Ω → ℝ) (B : ℝ) (hm : Measurable M) (hv : Measurable V)
    (hl : ∀ᵐ ω ∂P, V ω ≤ M ω) (hu : ∀ᵐ ω ∂P, M ω ≤ B)
    (hi : Integrable (fun ω => (B - V ω)^2) P) (t : ℝ) (ht : 0 < t) :
    P.real {ω | t < |M ω - ∫ x, M x ∂P|} ≤ min 1 ((∫ ω, (B - V ω)^2 ∂P) / t^2) := by
  have hV : MemLp (fun ω => B - V ω) 2 P :=
    (memLp_two_iff_integrable_sq (measurable_const.sub hv).aestronglyMeasurable).mpr hi
  have hgap : ∀ᵐ ω ∂P, ‖B - M ω‖ ≤ B - V ω := by
    filter_upwards [hl, hu] with ω hl' hu'
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu')]
    exact sub_le_sub_left hl' B
  have hBM : MemLp (fun ω => B - M ω) 2 P :=
    hV.mono' (measurable_const.sub hm).aestronglyMeasurable hgap
  have hM : MemLp M 2 P := by
    have he : (fun _ : Ω => B) - (fun ω => B - M ω) = M := by
      ext ω
      simp
    rw [← he]
    exact (memLp_const B).sub hBM
  have hvar : variance M P ≤ ∫ ω, (B - V ω)^2 ∂P := by
    rw [← variance_const_sub hm.aestronglyMeasurable B]
    refine (variance_le_expectation_sq hBM.aestronglyMeasurable).trans
      (integral_mono_ae hBM.integrable_sq hi ?_)
    filter_upwards [hl, hu] with ω hl' hu'
    exact pow_le_pow_left₀ (sub_nonneg.mpr hu') (sub_le_sub_left hl' B) 2
  refine le_min ?_ ?_
  · simp
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hM ht)
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h
    calc
      P.real {ω | t < |M ω - ∫ x, M x ∂P|} ≤ P.real {ω | t ≤ |M ω - ∫ x, M x ∂P|} := by
        refine measureReal_mono ?_
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact le_of_lt hω
      _ ≤ _ := h.trans (div_le_div_of_nonneg_right hvar (sq_nonneg _))

open MeasureTheory Filter
open scoped ENNReal

/-- A single discrete law for the square-valued observation, with every exponential
moment of its square finite. The factor exp(-2k²) controls both first and second moments and
exp(-k⁵) absorbs every fixed exponential of a multiple of k⁴. -/
theorem light_law : ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
    (∀ k : ℕ, 0 < μ {k}) ∧ Integrable (fun k : ℕ => (k : ℝ)^2) μ ∧
    (∫ k : ℕ, (k : ℝ)^2 ∂μ) ≤ 1 ∧
    Integrable (fun k : ℕ => ((k : ℝ)^2)^2) μ ∧
    (∫ k : ℕ, ((k : ℝ)^2)^2 ∂μ) ≤ 1 ∧
    (∀ a : ℝ, Integrable (fun k : ℕ => Real.exp (a * ((k : ℝ)^2)^2)) μ) := by
  let g (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k
  let b (k : ℕ) : ℝ := 2 * (k : ℝ)^2 + k * ((k : ℝ)^2)^2
  let w (k : ℕ) : ℝ := g k / Real.exp (b k)
  have hg : HasSum g 2 := by
    have h := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    rw [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h
    exact h
  have gp (k : ℕ) : 0 < g k := by unfold g; positivity
  have wp (k : ℕ) : 0 < w k := div_pos (gp k) (Real.exp_pos _)
  have sw : Summable w := by
    refine Summable.of_nonneg_of_le (fun k => (wp k).le) (fun k => ?_) hg.summable
    exact div_le_self (gp k).le (Real.one_le_exp_iff.mpr (by unfold b; positivity))
  have hw : 1 ≤ ∑' k, w k := by
    simpa [w, g, b] using sw.le_tsum 0 (fun k _ => (wp k).le)
  let p (k : ℕ) : ℝ := w k / ∑' i, w i
  have pp (k : ℕ) : 0 < p k := div_pos (wp k) (zero_lt_one.trans_le hw)
  have pw (k : ℕ) : p k ≤ w k := div_le_self (wp k).le hw
  have sp : HasSum p 1 := by
    simpa only [div_self (zero_lt_one.trans_le hw).ne'] using sw.hasSum.div_const (∑' k, w k)
  let c (k : ℕ) := ENNReal.ofReal (p k)
  let m (k : ℕ) := c k • Measure.dirac k
  have hc (k : ℕ) : c k ≠ ∞ := ENNReal.ofReal_ne_top
  have cr (k : ℕ) : (c k).toReal = p k := ENNReal.toReal_ofReal (pp k).le
  have moment (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
      (hb : ∀ k, 2 * f k ≤ Real.exp (2 * (k : ℝ)^2)) :
      Integrable f (Measure.sum m) ∧ (∫ k, f k ∂Measure.sum m) ≤ 1 := by
    have hbound (k : ℕ) : p k * f k ≤ g k / 2 := by
      apply (mul_le_mul_of_nonneg_right (pw k) (hf k)).trans
      unfold w
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      have he : 2 * f k ≤ Real.exp (b k) :=
        (hb k).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
      linarith only [mul_le_mul_of_nonneg_left he (gp k).le]
    have sm : Summable (fun k : ℕ => p k * f k) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (pp k).le (hf k))
        hbound (hg.summable.div_const 2)
    constructor
    · apply integrable_sum_dirac (x := fun i : ℕ => i) hc
      simpa only [cr, Real.norm_eq_abs, abs_of_nonneg (hf _)] using sm
    · unfold m
      rw [integral_sum_dirac (x := fun i : ℕ => i) hc]
      simp only [cr, smul_eq_mul]
      have h := sm.tsum_le_tsum hbound (hg.summable.div_const 2)
      rwa [tsum_div_const, hg.tsum_eq, div_self (by norm_num : (2 : ℝ) ≠ 0)] at h
  have h₁ := moment (fun k => (k : ℝ)^2) (fun k => sq_nonneg _) (fun k =>
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have h₂ := moment (fun k => ((k : ℝ)^2)^2) (fun k => sq_nonneg _) (by
    intro k
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * (k : ℝ)^2 by positivity)
    linarith only [h, sq_nonneg (k : ℝ)])
  refine ⟨Measure.sum m, ⟨?_⟩, ?_, h₁.1, h₁.2, h₂.1, h₂.2, ?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [m, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, c]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (pp k).le) sp.summable, sp.tsum_eq]
    exact ENNReal.ofReal_one
  · intro k
    apply lt_of_lt_of_le _ (Measure.le_sum m k {k})
    simpa [m, c] using pp k
  · intro a
    apply integrable_sum_dirac (x := fun i : ℕ => i) hc
    apply Summable.of_norm_bounded_eventually_nat hg.summable
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)] with k hk
    simp only [cr, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      abs_of_pos (mul_pos (pp k) (Real.exp_pos _))]
    apply (mul_le_mul_of_nonneg_right (pw k) (Real.exp_pos _).le).trans
    unfold w
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (gp k).le
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))

open MeasureTheory

/-- A new draw increases the maximum by at most the value of that draw.
Splitting off one coordinate also gives an integrable majorant for the new maximum. -/
private theorem peak_step (μ : Measure ℕ) [IsProbabilityMeasure μ] (X : ℕ → ℝ)
    (hx : ∀ k, 0 ≤ X k) (hi : Integrable X μ) (n : ℕ) (h : Integrable (peak X n) (draws μ n)) :
    Integrable (peak X (n+1)) (draws μ (n+1)) ∧
      avgMax μ X (n+1) ≤ avgMax μ X n + ∫ k, X k ∂μ := by
  let j : Fin (n+1) := 0
  let head (v : Fin (n+1) → ℕ) := v j
  let tail (v : Fin (n+1) → ℕ) (i : Fin n) := v (j.succAbove i)
  have hp := measurePreserving_piFinSuccAbove (α := fun _ => ℕ) (fun _ => μ) j
  have hh : MeasurePreserving head (draws μ (n+1)) μ := measurePreserving_fst.comp hp
  have ht : MeasurePreserving tail (draws μ (n+1)) (draws μ n) := measurePreserving_snd.comp hp
  have ih := hh.integrable_comp_of_integrable hi
  have it := ht.integrable_comp_of_integrable h
  have hb : peak X (n+1) ≤ (peak X n ∘ tail) + (X ∘ head) := by
    intro v
    change peak X (n+1) v ≤ peak X n (tail v) + X (head v)
    rw [← Real.coe_toNNReal _ (hx (head v))]
    unfold peak
    rw [← NNReal.coe_add, NNReal.coe_le_coe]
    apply Finset.sup_le
    rw [j.forall_iff_succAbove]
    constructor
    · intro _
      exact le_add_of_nonneg_left zero_le
    · intro i _
      exact (Finset.le_sup (f := fun k => (X (tail v k)).toNNReal)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le)
  have ip : Integrable (peak X (n+1)) (draws μ (n+1)) := by
    apply (it.add ih).mono' (measurable_of_countable _).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (show 0 ≤ peak X (n+1) v from NNReal.coe_nonneg _)]
      exact hb v
  refine ⟨ip, (integral_mono ip (it.add ih) hb).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add it ih]
  congr 1
  · unfold avgMax
    rw [← ht.map_eq, integral_map ht.measurable.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    rfl
  · conv_rhs => rw [← hh.map_eq]
    rw [integral_map hh.measurable.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    rfl

theorem peak_integrable (μ : Measure ℕ) [IsProbabilityMeasure μ] (X : ℕ → ℝ)
    (hx : ∀ k, 0 ≤ X k) (hi : Integrable X μ) (n : ℕ) :
    Integrable (peak X n) (draws μ n) := by
  induction n with
  | zero =>
    have he : peak X 0 = 0 := by
      funext v
      simp [peak, Finset.univ_eq_empty]
    rw [he]
    exact integrable_zero _ _ _
  | succ n h => exact (peak_step μ X hx hi n h).1

theorem avg_step (μ : Measure ℕ) [IsProbabilityMeasure μ] (X : ℕ → ℝ)
    (hx : ∀ k, 0 ≤ X k) (hi : Integrable X μ) (n : ℕ) :
    avgMax μ X (n+1) ≤ avgMax μ X n + ∫ k, X k ∂μ :=
  (peak_step μ X hx hi n (peak_integrable μ X hx hi n)).2

open MeasureTheory Filter Topology

/-- A sufficiently long sample hits any fixed atom with probability greater than
one half. By choosing an atom with a large observation, we can make the expected
maximum arbitrarily large. -/
theorem avg_large (μ : Measure ℕ) [IsProbabilityMeasure μ] (X : ℕ → ℝ)
    (hμ : ∀ k : ℕ, 0 < μ {k}) (hu : ∀ b : ℝ, ∃ k, b ≤ X k)
    (hi : ∀ n, Integrable (peak X n) (draws μ n)) (b : ℝ) :
    ∃ n, b < avgMax μ X n := by
  let B := 2 * (|b| + 1)
  obtain ⟨k, hk⟩ := hu B
  have hp : 0 < μ.real {k} := ENNReal.toReal_pos (hμ k).ne' (measure_ne_top μ _)
  have hq : μ.real {k}ᶜ < 1 := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton k)]
    linarith
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one measureReal_nonneg hq
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine ⟨n, ?_⟩
  let miss : Set (Fin n → ℕ) := Set.univ.pi (fun _ => {k}ᶜ)
  have hmiss : MeasurableSet miss :=
    MeasurableSet.pi (Set.to_countable _) (fun _ _ => (measurableSet_singleton k).compl)
  have : IsProbabilityMeasure (draws μ n) := by
    unfold draws
    infer_instance
  have hprob : (draws μ n).real miss = μ.real {k}ᶜ ^ n := by
    simp [draws, miss, measureReal_def, Measure.pi_pi, ENNReal.toReal_pow]
  have hhit : 1 / 2 < (draws μ n).real missᶜ := by
    rw [probReal_compl_eq_one_sub hmiss, hprob]
    linarith
  calc
    b < 1 / 2 * B := by
      unfold B
      linarith [le_abs_self b]
    _ < (draws μ n).real missᶜ * B := by
      apply mul_lt_mul_of_pos_right hhit
      unfold B
      positivity
    _ = ∫ v, missᶜ.indicator (fun _ => B) v ∂draws μ n := by
      rw [integral_indicator_const B hmiss.compl, smul_eq_mul]
    _ ≤ avgMax μ X n := by
      apply integral_mono ((integrable_const B).indicator hmiss.compl) (hi n)
      intro v
      by_cases h : v ∈ missᶜ
      · rw [Set.indicator_of_mem h]
        have hex : ∃ i, v i = k := by
          simpa [miss, Set.mem_pi] using h
        obtain ⟨i, hi'⟩ := hex
        apply hk.trans
        rw [← hi']
        exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
          (Finset.le_sup (f := fun j => (X (v j)).toNNReal) (Finset.mem_univ i)))
      · rw [Set.indicator_of_notMem h]
        exact NNReal.coe_nonneg _

open MeasureTheory Filter

theorem empty_avg (μ : Measure ℕ) (X : ℕ → ℝ) : avgMax μ X 0 = 0 := by
  simp [avgMax, peak]

/-- At the first crossing of a nonnegative threshold, the overshoot is at most one. -/
theorem first_crossing {u : ℕ → ℝ} (h0 : u 0 = 0) (hs : ∀ n, u (n+1) ≤ u n + 1)
    (hu : ∀ b : ℝ, ∃ n, b < u n) {b : ℝ} (hb : 0 ≤ b) :
    ∃ n, 0 < n ∧ b < u n ∧ u n ≤ b + 1 := by
  have hn := Nat.find_spec (hu b)
  refine ⟨Nat.find (hu b), ?_, hn, ?_⟩
  · by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, h0] at hn
    exact hn.not_ge hb
  · have he : Nat.find (hu b) ≠ 0 := by
      intro h
      rw [h, h0] at hn
      exact hn.not_ge hb
    have hp : Nat.find (hu b) - 1 < Nat.find (hu b) := by omega
    have hprev := le_of_not_gt (Nat.find_min (hu b) hp)
    have hstep := hs (Nat.find (hu b) - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find (hu b))] at hstep
    exact hstep.trans (add_le_add_left hprev 1)

/-- Every realized maximum of a nonempty sample is itself a square. -/
theorem peak_square {n : ℕ} (hn : 0 < n) (v : Fin n → ℕ) :
    ∃ j : ℕ, peak (fun k => (k : ℝ)^2) n v = (j : ℝ)^2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => Real.toNNReal ((v i : ℝ)^2))
  refine ⟨v i, ?_⟩
  unfold peak
  rw [h, Real.coe_toNNReal _ (sq_nonneg _)]

/-- All squares avoid the closed interval of radius t around a point just
past k² + t, provided the overshoot is at most one and k > t. -/
theorem square_gap {a t : ℝ} {k : ℕ} (hk : t < k)
    (hlo : (k : ℝ)^2 + t < a) (hhi : a ≤ (k : ℝ)^2 + t + 1) (j : ℕ) :
    t < |(j : ℝ)^2 - a| := by
  rcases le_or_gt j k with h | h
  · have hs : (j : ℝ)^2 ≤ (k : ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left h 2
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · have hs : ((k : ℝ) + 1)^2 ≤ (j : ℝ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.succ_le_of_lt h) 2
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- No interval centered at the mean captures any possible maximum at the
sample size determined by the first crossing. -/
theorem misses_mean (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hs : ∀ n, avgMax μ (fun k => (k : ℝ)^2) (n+1) ≤
      avgMax μ (fun k => (k : ℝ)^2) n + 1)
    (hu : ∀ b : ℝ, ∃ n, b < avgMax μ (fun k => (k : ℝ)^2) n) (t : ℝ) (ht : 0 < t) :
    ∃ n : ℕ, 0 < n ∧ (draws μ n).real {v |
      t < |peak (fun k => (k : ℝ)^2) n v - avgMax μ (fun k => (k : ℝ)^2) n|} = 1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt t
  obtain ⟨n, hn, hlo, hhi⟩ := first_crossing (empty_avg μ _) hs hu
    (b := (k : ℝ)^2 + t) (by positivity)
  refine ⟨n, hn, ?_⟩
  have he : {v | t < |peak (fun k => (k : ℝ)^2) n v -
      avgMax μ (fun k => (k : ℝ)^2) n|} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨j, hj⟩ := peak_square hn v
    simp only [Set.mem_ofPred_eq, hj]
    exact square_gap hk hlo hhi j
  rw [he]
  unfold draws
  exact probReal_univ

theorem small_power (C α : ℝ) (hα : 0 < α) :
    ∃ t : ℝ, 0 < t ∧ min 1 (C * t ^ (-α)) < 1 := by
  have h := (tendsto_rpow_neg_atTop hα).const_mul C
  rw [mul_zero] at h
  obtain ⟨t, ht, hlt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (h.eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨t, ht, lt_of_le_of_lt (min_le_right _ _) hlt⟩

end OMA.S_mo_209849

open MeasureTheory OMA.S_mo_209849

theorem OMA.solution : type_of% @OMA.S_mo_209849.main := by
  constructor
  · intro Ω _ P _ n V B hm hu hi t ht
    have hM : Measurable (maximum V) :=
      Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hm i)
    have hlow : ∀ᵐ ω ∂P, V 0 ω ≤ maximum V ω :=
      Filter.Eventually.of_forall (Finset.le_sup' V (Finset.mem_univ 0))
    have hhigh : ∀ᵐ ω ∂P, maximum V ω ≤ B := by
      filter_upwards [ae_all_iff.mpr hu] with ω hω
      unfold maximum
      rw [Finset.sup'_apply]
      exact Finset.sup'_le _ _ (fun i _ => hω i)
    exact upper_tail P (maximum V) (V 0) B hM (hm 0) hlow hhigh hi t ht
  · obtain ⟨μ, hμ, hp, hi, hm, hi₂, hm₂, he⟩ := light_law
    let X (k : ℕ) := (k : ℝ)^2
    have hx (k : ℕ) : 0 ≤ X k := sq_nonneg _
    have hvar : ProbabilityTheory.variance X μ ≤ 1 :=
      (ProbabilityTheory.variance_le_expectation_sq (X := X) hi.aestronglyMeasurable).trans hm₂
    have hi' := peak_integrable μ X hx hi
    have hs (n : ℕ) : avgMax μ X (n+1) ≤ avgMax μ X n + 1 :=
      (avg_step μ X hx hi n).trans (add_le_add_right hm _)
    have hu (b : ℝ) : ∃ k, b ≤ X k := by
      obtain ⟨k, hk⟩ := exists_nat_gt (|b| + 1)
      refine ⟨k, ?_⟩
      unfold X
      nlinarith [le_abs_self b, abs_nonneg b]
    have tall := avg_large μ X hp hu hi'
    have htail : ∀ t : ℝ, 0 < t → ∃ n : ℕ, 0 < n ∧ squareTail μ n t = 1 :=
      misses_mean μ hs tall
    refine ⟨μ, hμ, hp, hi, hi₂, hm₂, hvar, he, hi', htail, ?_⟩
    intro C α _ hα
    obtain ⟨t, ht, hsmall⟩ := small_power C α hα
    obtain ⟨n, hn, hone⟩ := htail t ht
    exact ⟨t, n, ht, hn, hsmall.trans_eq hone.symm⟩

end

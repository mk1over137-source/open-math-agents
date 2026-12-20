import OMAStatements.S_mo_240231

-- Credit: @mk1over137-source
namespace OMA.S_mo_240231

def colorA : Weight := ![0, 1, 8, 10, 11, 13, 18, 23, 25, 27]
def colorB : Weight := ![1, 2, 3, 11, 13, 15, 18, 20, 25, 28]

theorem sorted_A : StrictMono colorA := by
  change ∀ ⦃i j : Fin 10⦄, i < j → colorA i < colorA j
  decide

theorem sorted_B : StrictMono colorB := by
  change ∀ ⦃i j : Fin 10⦄, i < j → colorB i < colorB j
  decide

theorem moments_match (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) :
    moment colorA k = moment colorB k := by
  interval_cases k <;> decide

theorem gaps_match : gaps colorA = gaps colorB := by
  simp only [gaps, List.mergeSort_eq_insertionSort (· ≤ ·)]
  decide +kernel

theorem transfer_alt (x : Weight) {R : Type} [CommRing R] :
    (((altMatrix x (12 : ℤ)).det : ℤ) : R) = (altMatrix x (12 : R)).det := by
  rw [Int.cast_det]
  congr 1
  ext i j
  simp [altMatrix]

theorem lift_separation (x y : Weight)
    (h : (altMatrix x (12 : ZMod 31)).det ≠ (altMatrix y (12 : ZMod 31)).det) :
    (altMatrix x (12 : ℝ)).det ≠ (altMatrix y (12 : ℝ)).det := by
  intro e
  rw [← transfer_alt x, ← transfer_alt y] at e
  have z := Int.cast_injective (α := ℝ) e
  apply h
  rw [← transfer_alt x, ← transfer_alt y, z]

def matA : Matrix (Fin 10) (Fin 10) (ZMod 31) :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
     1, 12, 9, 25, 21, 17, 8, 22, 6, 27;
     1, 9, 28, 5, 14, 18, 16, 28, 5, 2;
     1, 25, 5, 25, 5, 25, 1, 5, 25, 1;
     1, 21, 14, 5, 12, 22, 8, 17, 26, 27;
     1, 17, 18, 25, 22, 3, 16, 13, 6, 29;
     1, 8, 16, 1, 8, 16, 16, 16, 1, 2;
     1, 22, 28, 5, 17, 13, 16, 3, 26, 29;
     1, 6, 5, 25, 26, 6, 1, 26, 6, 30;
     1, 27, 2, 1, 27, 29, 2, 29, 30, 15]

def matB : Matrix (Fin 10) (Fin 10) (ZMod 31) :=
  !![12, 20, 23, 21, 17, 30, 8, 5, 6, 14;
     20, 28, 2, 7, 10, 1, 2, 25, 5, 10;
     23, 2, 15, 23, 15, 30, 16, 1, 30, 16;
     21, 7, 23, 12, 22, 30, 8, 25, 26, 9;
     17, 10, 15, 22, 3, 30, 16, 5, 6, 28;
     30, 1, 30, 30, 30, 30, 1, 1, 30, 1;
     8, 2, 16, 8, 16, 1, 16, 1, 1, 16;
     5, 25, 1, 25, 5, 1, 1, 25, 5, 5;
     6, 5, 30, 26, 6, 30, 1, 5, 6, 25;
     14, 10, 16, 9, 28, 1, 16, 5, 25, 28]

def inverseB : Matrix (Fin 10) (Fin 10) (ZMod 31) :=
  !![14, 17, 14, 5, 19, 1, 15, 19, 1, 3;
     17, 3, 14, 1, 30, 7, 28, 2, 13, 18;
     14, 14, 12, 11, 7, 28, 16, 1, 10, 20;
     5, 1, 11, 14, 4, 20, 25, 14, 22, 5;
     19, 30, 7, 4, 18, 17, 13, 12, 19, 29;
     1, 7, 28, 20, 17, 18, 28, 25, 24, 18;
     15, 28, 16, 25, 13, 28, 19, 27, 10, 2;
     19, 2, 1, 14, 12, 25, 27, 17, 30, 24;
     1, 13, 10, 22, 19, 24, 10, 30, 10, 2;
     3, 18, 20, 5, 29, 18, 2, 24, 2, 2]

def kernelA : Fin 10 → ZMod 31 := ![30, 27, 17, 4, 6, 24, 2, 18, 26, 1]

theorem cert_null : matA.mulVec kernelA = 0 := by
  funext i
  fin_cases i <;> decide +kernel

theorem cert_inverse : matB * inverseB = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem determinant_sep : matA.det ≠ matB.det := by
  have hn : kernelA ≠ 0 := by
    intro h
    exact (by decide : kernelA 9 ≠ 0) (congrFun h 9)
  have h₁ : matA.det = 0 := by
    have : Fact (Nat.Prime 31) := ⟨by decide⟩
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨kernelA, hn, cert_null⟩
  have h₂ := congrArg Matrix.det cert_inverse
  intro h
  rw [Matrix.det_mul, Matrix.det_one, ← h, h₁, zero_mul] at h₂
  exact (by decide : (0 : ZMod 31) ≠ 1) h₂

theorem reduced_power (k : ℕ) : (12 : ZMod 31) ^ k = 12 ^ (k % 30) := by
  have h : (12 : ZMod 31) ^ 30 = 1 := by decide +kernel
  calc
    _ = (12 : ZMod 31) ^ (k % 30 + 30 * (k / 30)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem alt_A : altMatrix colorA (12 : ZMod 31) = matA := by
  ext i j
  change (12 : ZMod 31) ^ (colorA i * colorA j) = matA i j
  rw [reduced_power]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem alt_B : altMatrix colorB (12 : ZMod 31) = matB := by
  ext i j
  change (12 : ZMod 31) ^ (colorB i * colorB j) = matB i j
  rw [reduced_power]
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem ordinary_obstruction : OrdinaryObstruction := by
  refine ⟨colorA, colorB, sorted_A, sorted_B, moments_match, gaps_match,
    lift_separation colorA colorB ?_⟩
  rw [alt_A, alt_B]
  exact determinant_sep

/-- Every fixed expression grows at most exponentially in the colour. -/
theorem expr_bound {v : ℝ} (hv : 2 ≤ v) {f : ℕ → ℝ} (e : Expr v f) :
    ∃ k : ℕ, ∀ m : ℕ, 1 ≤ m → |f m| ≤ v ^ (k * m) := by
  have hv₁ : 1 ≤ v := by linarith
  have hv₀ : 0 < v := by linarith
  induction e with
  | const c =>
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |c| (show 1 < v by linarith)
    exact ⟨k, fun m hm => hk.le.trans (pow_le_pow_right₀ hv₁ (Nat.le_mul_of_pos_right k hm))⟩
  | index =>
    refine ⟨1, fun m hm => ?_⟩
    clear hm
    change |(m : ℝ)| ≤ v ^ (1 * m)
    rw [one_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, pow_succ]
      nlinarith [show 1 ≤ v ^ m from one_le_pow₀ hv₁]
  | pos =>
    refine ⟨1, fun m _ => ?_⟩
    rw [one_mul, abs_of_pos (pow_pos hv₀ m)]
  | neg =>
    refine ⟨0, fun m _ => ?_⟩
    rw [zero_mul, pow_zero, abs_of_pos (inv_pos.mpr (pow_pos hv₀ m))]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hv₁)
  | @add f g _ _ ihf ihg =>
    obtain ⟨a, ha⟩ := ihf
    obtain ⟨b, hb⟩ := ihg
    refine ⟨a + b + 1, fun m hm => ?_⟩
    have h₁ := (ha m hm).trans (pow_le_pow_right₀ hv₁ (Nat.mul_le_mul_right m (Nat.le_add_right a b)))
    have h₂ := (hb m hm).trans (pow_le_pow_right₀ hv₁ (Nat.mul_le_mul_right m (Nat.le_add_left b a)))
    calc
      |f m + g m| ≤ |f m| + |g m| := abs_add_le _ _
      _ ≤ v ^ ((a + b) * m) * 2 := by linarith
      _ ≤ v ^ ((a + b) * m) * v ^ m :=
        mul_le_mul_of_nonneg_left (hv.trans (le_self_pow₀ hv₁ (by omega))) (by positivity)
      _ = _ := by rw [add_mul (a+b), one_mul, pow_add]
  | @mul f g _ _ ihf ihg =>
    obtain ⟨a, ha⟩ := ihf
    obtain ⟨b, hb⟩ := ihg
    refine ⟨a + b, fun m hm => ?_⟩
    rw [abs_mul, add_mul, pow_add]
    exact mul_le_mul (ha m hm) (hb m hm) (abs_nonneg _) (by positivity)

theorem quantum_obstruction : QuantumObstruction := by
  rintro v hv ⟨f, e, h⟩
  obtain ⟨k, hk⟩ := expr_bound hv e
  let m := k + 2
  have hm : 1 ≤ m := by unfold m; omega
  have hv₁ : 1 ≤ v := by linarith
  have hv₀ : 0 < v := by linarith
  have hd : 0 < v - v⁻¹ := by linarith [inv_le_one_of_one_le₀ hv₁]
  have hsize : k * m + 2 ≤ m ^ 2 := by unfold m; nlinarith
  have hpow : v ^ (k * m + 1) + 1 ≤ v ^ (m ^ 2) := by
    apply le_trans _ (pow_le_pow_right₀ hv₁ hsize)
    rw [pow_succ v (k * m + 1)]
    nlinarith [show 1 ≤ v ^ (k * m + 1) from one_le_pow₀ hv₁]
  have ht : v ^ (k * m) < qInt v (m ^ 2) := by
    apply (lt_div_iff₀ hd).mpr
    calc
      v ^ (k * m) * (v - v⁻¹) < v ^ (k * m) * v :=
        mul_lt_mul_of_pos_left (sub_lt_self _ (by positivity)) (by positivity)
      _ ≤ v ^ (m ^ 2) - (v ^ (m ^ 2))⁻¹ := by
        rw [← pow_succ]
        linarith [inv_le_one_of_one_le₀ (show 1 ≤ v ^ (m ^ 2) from one_le_pow₀ hv₁)]
  rw [← h m hm] at ht
  exact ht.not_ge ((le_abs_self _).trans (hk m hm))

theorem scope_result : QuantumScope := by
  intro v hv
  refine ⟨?_, Expr.add Expr.pos Expr.neg, ?_⟩
  · have e := Expr.mul (Expr.add (Expr.pos (v := v))
      (Expr.mul (Expr.const (-1)) Expr.neg)) (Expr.const (v - v⁻¹)⁻¹)
    unfold qInt
    simpa only [neg_one_mul, sub_eq_add_neg, div_eq_mul_inv] using e
  · intro g
    have hs : StrictMono (qCas v) := by
      intro m n hmn
      have h : 1 < v := by linarith
      have h1 : 1 ≤ v ^ m := one_le_pow₀ h.le
      have hx : v ^ m < v ^ n := pow_lt_pow_right₀ h hmn
      have hy : 1 < v ^ m * v ^ n := by nlinarith
      unfold qCas
      have hm : 0 < v ^ m := by linarith
      have hn : 0 < v ^ n := by linarith
      field_simp
      nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]
    refine ⟨fun a => g (Function.invFun (qCas v) a), fun m => ?_⟩
    exact congrArg g (Function.leftInverse_invFun hs.injective m)

end OMA.S_mo_240231

open OMA.S_mo_240231 in
theorem OMA.solution : type_of% @OMA.S_mo_240231.main :=
  ⟨ordinary_obstruction, quantum_obstruction, scope_result⟩

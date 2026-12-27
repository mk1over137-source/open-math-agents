import OMAReductions.R_oeis_a358617_R1_H2_R1

/-!
# Proof of `oeis-a358617.R1.H2.R1.H1`

Proves the binary-submask expansion modulo 2 for Pascal-type difference triangles:
if `u (k + 1) j % 2 = (u k j + u k (j + d)) % 2`, then
`u k j % 2 = (∑ t ∈ (range (k + 1)).filter (· &&& k = ·), u 0 (j + d * t)) % 2`,
by strong induction on `k` splitting into `2 * m` and `2 * m + 1`.
-/

namespace OMA.P_oeis_a358617_R1_H2_R1_H1

open Finset

private lemma land_even_iff (t m : ℕ) :
    t &&& (2 * m) = t ↔ t % 2 = 0 ∧ (t / 2) &&& m = t / 2 := by
  constructor
  · intro h
    have ht0 : t % 2 = 0 := by
      have hb := congrArg (fun x => x.testBit 0) h
      rw [Nat.testBit_and, Nat.testBit_zero] at hb
      have hm0 : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
      simp [hm0] at hb
      exact hb
    refine ⟨ht0, Nat.eq_of_testBit_eq fun i => ?_⟩
    have hb := congrArg (fun x => x.testBit (i + 1)) h
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ,
      Nat.mul_div_cancel_left m (by decide : 0 < 2)] at hb
    rw [Nat.testBit_and]
    exact hb
  · rintro ⟨ht0, hdiv⟩
    refine Nat.eq_of_testBit_eq fun i => ?_
    cases i with
    | zero =>
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero]
      simp [ht0]
    | succ i =>
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ,
        Nat.mul_div_cancel_left m (by decide : 0 < 2)]
      have hb := congrArg (fun x => x.testBit i) hdiv
      rwa [Nat.testBit_and] at hb

private lemma land_odd_iff (t m : ℕ) :
    t &&& (2 * m + 1) = t ↔ (t / 2) &&& m = t / 2 := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i => ?_
    have hb := congrArg (fun x => x.testBit (i + 1)) h
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hb
    have hdm : (2 * m + 1) / 2 = m := by omega
    rw [hdm] at hb
    rwa [Nat.testBit_and]
  · intro hdiv
    refine Nat.eq_of_testBit_eq fun i => ?_
    cases i with
    | zero =>
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero]
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      simp [h1]
    | succ i =>
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ]
      have hdm : (2 * m + 1) / 2 = m := by omega
      rw [hdm]
      have hb := congrArg (fun x => x.testBit i) hdiv
      rwa [Nat.testBit_and] at hb

private lemma mask_even (m : ℕ) :
    (Finset.range (2 * m + 1)).filter (fun t => t &&& (2 * m) = t) =
      ((Finset.range (m + 1)).filter (fun s => s &&& m = s)).image (fun s => 2 * s) := by
  ext t
  simp only [mem_filter, mem_range, mem_image, land_even_iff]
  constructor
  · rintro ⟨hlt, ht0, hdiv⟩
    exact ⟨t / 2, ⟨by omega, hdiv⟩, by omega⟩
  · rintro ⟨s, ⟨hs, hsm⟩, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    simpa [Nat.mul_div_cancel_left s (by decide : 0 < 2)] using hsm

private lemma mask_odd (m : ℕ) :
    (Finset.range (2 * m + 2)).filter (fun t => t &&& (2 * m + 1) = t) =
      ((Finset.range (m + 1)).filter (fun s => s &&& m = s)).image (fun s => 2 * s) ∪
      ((Finset.range (m + 1)).filter (fun s => s &&& m = s)).image (fun s => 2 * s + 1) := by
  ext t
  simp only [mem_filter, mem_range, mem_union, mem_image, land_odd_iff]
  constructor
  · rintro ⟨hlt, hdiv⟩
    by_cases hpar : t % 2 = 0
    · left; exact ⟨t / 2, ⟨by omega, hdiv⟩, by omega⟩
    · right; exact ⟨t / 2, ⟨by omega, hdiv⟩, by omega⟩
  · rintro (⟨s, ⟨hs, hsm⟩, rfl⟩ | ⟨s, ⟨hs, hsm⟩, rfl⟩)
    · refine ⟨by omega, ?_⟩
      simpa [Nat.mul_div_cancel_left s (by decide : 0 < 2)] using hsm
    · refine ⟨by omega, ?_⟩
      have hdiv : (2 * s + 1) / 2 = s := by omega
      rwa [hdiv]

private lemma sum_mod_two_gen (k : ℕ) :
    ∀ (d : ℕ) (u : ℕ → ℕ → ℕ),
      (∀ r j : ℕ, 0 < j → u (r + 1) j % 2 = (u r j + u r (j + d)) % 2) →
      ∀ j : ℕ, 0 < j →
        u k j % 2 =
          (∑ t ∈ (Finset.range (k + 1)).filter (fun t => t &&& k = t), u 0 (j + d * t)) % 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro d u hu j hj
    by_cases hk0 : k = 0
    · subst hk0
      have hfilt : (Finset.range 1).filter (fun t => t &&& 0 = t) = {0} := by decide
      rw [hfilt, Finset.sum_singleton, Nat.mul_zero, Nat.add_zero]
    · have h2step : ∀ r j' : ℕ, 0 < j' →
          u (2 * (r + 1)) j' % 2 = (u (2 * r) j' + u (2 * r) (j' + 2 * d)) % 2 := by
        intro r j' hj'
        have h1 := hu (2 * r + 1) j' hj'
        have h2 := hu (2 * r) j' hj'
        have h3 := hu (2 * r) (j' + d) (by omega)
        have hidx : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        have hjd : j' + d + d = j' + 2 * d := by omega
        rw [hidx, h1]; rw [hjd] at h3
        omega
      by_cases hpar : k % 2 = 0
      · set m : ℕ := k / 2
        have hk_eq : k = 2 * m := by omega
        have hm_lt : m < k := by omega
        have hrec := ih m hm_lt (2 * d) (fun r j' => u (2 * r) j') h2step j hj
        rw [hk_eq, mask_even m]
        have hinj : Function.Injective (fun s : ℕ => 2 * s) := fun a b h => by dsimp only at h; omega
        rw [Finset.sum_image (fun a _ b _ h => hinj h)]
        rw [hrec]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1; ring
      · set m : ℕ := k / 2
        have hk_eq : k = 2 * m + 1 := by omega
        have hm_lt : m < k := by omega
        have hrec1 := ih m hm_lt (2 * d) (fun r j' => u (2 * r) j') h2step j hj
        have hrec2 := ih m hm_lt (2 * d) (fun r j' => u (2 * r) j') h2step (j + d) (by omega)
        simp only [Nat.mul_zero] at hrec1 hrec2
        have hstep := hu (2 * m) j hj
        rw [hk_eq, hstep]
        have hmask := mask_odd m
        have hdisj : Disjoint
            (((Finset.range (m + 1)).filter (fun s => s &&& m = s)).image (fun s => 2 * s))
            (((Finset.range (m + 1)).filter (fun s => s &&& m = s)).image (fun s => 2 * s + 1)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨b, _, hab⟩
          omega
        have hinj1 : Function.Injective (fun s : ℕ => 2 * s) := fun a b h => by dsimp only at h; omega
        have hinj2 : Function.Injective (fun s : ℕ => 2 * s + 1) := fun a b h => by dsimp only at h; omega
        rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, hmask, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => hinj1 h),
          Finset.sum_image (fun a _ b _ h => hinj2 h)]
        have hs1 : (∑ s ∈ (Finset.range (m + 1)).filter (fun s => s &&& m = s),
            u 0 (j + d * (2 * s))) =
            ∑ s ∈ (Finset.range (m + 1)).filter (fun s => s &&& m = s),
              u 0 (j + 2 * d * s) := by
          refine Finset.sum_congr rfl fun s _ => ?_; congr 1; ring
        have hs2 : (∑ s ∈ (Finset.range (m + 1)).filter (fun s => s &&& m = s),
            u 0 (j + d * (2 * s + 1))) =
            ∑ s ∈ (Finset.range (m + 1)).filter (fun s => s &&& m = s),
              u 0 (j + d + 2 * d * s) := by
          refine Finset.sum_congr rfl fun s _ => ?_; congr 1; ring
        rw [hs1, hs2]
        omega

private lemma h1_proof : OMA.R_oeis_a358617_R1_H2_R1.H1 := by
  intro u hu k j hj
  simpa only [one_mul] using sum_mod_two_gen k 1 u hu j hj

end OMA.P_oeis_a358617_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a358617_R1_H2_R1.H1 :=
  OMA.P_oeis_a358617_R1_H2_R1_H1.h1_proof

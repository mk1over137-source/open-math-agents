import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/drdedge/open-math-agents/blob/306a99ff82d0f9d2fd21b3dffc85e27072f5f24d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H1.R1.H1.R1.H3.lean

/-!
# Restriction to the common Hecke eigenspace

Commutation makes the common eigenspace stable. Each Frobenius eigenvector
in it gives a rank-one endomorphism with the same eigenvalue under left
multiplication. Its defining functional is a coordinate that does not
vanish on the eigenvector.
-/

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
  rintro G K _ _ n T a S ⟨x, hx, he⟩ ρ hc
  let W : Submodule K (Fin n → K) :=
    { carrier := {y | ∀ q ∈ S, (T q).mulVec y = a q • y}
      zero_mem' := by
        intro q _
        rw [Matrix.mulVec_zero, smul_zero]
      add_mem' := by
        intro y z hy hz q hq
        rw [Matrix.mulVec_add, hy q hq, hz q hq, smul_add]
      smul_mem' := by
        intro b y hy q hq
        rw [Matrix.mulVec_smul, hy q hq, smul_comm] }
  letI : Nontrivial W := ⟨⟨⟨x, he⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  have stable (g : G) (y : Fin n → K) (hy : y ∈ W) : (ρ g).mulVec y ∈ W := by
    intro q hq
    rw [Matrix.mulVec_mulVec, (hc q hq g).eq, ← Matrix.mulVec_mulVec,
      hy q hq, Matrix.mulVec_smul]
  let τ : G →* Module.End K W :=
    { toFun := fun g => (Matrix.toLin' (ρ g)).restrict (stable g)
      map_one' := by
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        change (ρ 1).mulVec y.val = y.val
        rw [map_one, Matrix.one_mulVec]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        change (ρ (g * h)).mulVec y.val = (ρ g).mulVec ((ρ h).mulVec y.val)
        rw [map_mul, Matrix.mulVec_mulVec] }
  refine ⟨Module.End K W, inferInstance, inferInstance, inferInstance, τ, ?_, ?_, ?_⟩
  · intro i hi
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change (ρ i).mulVec y.val = y.val
    rw [hi, Matrix.one_mulVec]
  · intro q hq g hg
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change (ρ g).mulVec y.val + (q : K) • (ρ (g⁻¹)).mulVec y.val = a q • y.val
    rw [← Matrix.smul_mulVec, ← Matrix.add_mulVec, hg]
    exact y.property q hq
  · rintro g μ ⟨y, hy, hT, hρ⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    let Y : W := ⟨y, hT⟩
    have hY : Y ≠ 0 := fun h => hy (congrArg Subtype.val h)
    have hτ : τ g Y = μ • Y := by
      apply Subtype.ext
      exact hρ
    let f : W →ₗ[K] K := (LinearMap.proj i : (Fin n → K) →ₗ[K] K).comp W.subtype
    let X : Module.End K W := f.smulRight Y
    refine ⟨X, ?_, ?_⟩
    · intro h
      have hzero := LinearMap.congr_fun h Y
      change y i • Y = 0 at hzero
      exact smul_ne_zero (show y i ≠ 0 from hi) hY hzero
    · apply LinearMap.ext
      intro z
      change τ g (f z • Y) = μ • (f z • Y)
      rw [map_smul, hτ, smul_comm]

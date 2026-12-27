import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Passing simultaneous eigenvalues from a functional to a vector

Subtract the prescribed scalar from each operator. Every image then lies
in the kernel of the functional. Among subspaces U with all images in a
proper subspace W of U, minimise the dimension of U. For each shifted
operator A, applying minimality to AU and AW gives AU = AW. Thus some
vector in U outside W belongs to the kernel of A. Intersecting both
spaces with this kernel and using minimality again shows that A kills U.
-/

namespace JointEigenvalues

private lemma common_kernel {k V ι : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (A : ι → Module.End k V)
    (comm : ∀ i j v, A i (A j v) = A j (A i v))
    (L : V →ₗ[k] k) (hne : ∃ v, L v ≠ 0) (kill : ∀ i v, L (A i v) = 0) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, A i x = 0 := by
  classical
  let good (U : Submodule k V) := ∃ W : Submodule k V, W ≤ U ∧
    ∃ x ∈ U, x ∉ W ∧ ∀ i, ∀ v ∈ U, A i v ∈ W
  have hex : ∃ d : ℕ, ∃ U : Submodule k V, good U ∧ Module.finrank k U = d := by
    obtain ⟨v, hv⟩ := hne
    refine ⟨_, ⊤, ⟨LinearMap.ker L, le_top, v, Submodule.mem_top, ?_, ?_⟩, rfl⟩
    · exact fun h => hv (LinearMap.mem_ker.mp h)
    · exact fun i w _ => LinearMap.mem_ker.mpr (kill i w)
  obtain ⟨U, ⟨W, hWU, x, hx, hxW, images⟩, hdim⟩ := Nat.find_spec hex
  have minimal {P : Submodule k V} (hle : P ≤ U) (hP : good P) : P = U := by
    by_contra hne'
    have lt : P < U := lt_of_le_of_ne hle hne'
    exact Nat.find_min hex ((Submodule.finrank_lt_finrank_of_lt lt).trans_eq hdim)
      ⟨P, hP, rfl⟩
  refine ⟨x, fun h => hxW (h.symm ▸ W.zero_mem), ?_⟩
  intro i
  have hmap : U.map (A i) ≤ W := by
    rintro _ ⟨v, hv, rfl⟩
    exact images i v hv
  have hax : A i x ∈ W.map (A i) := by
    by_contra hn
    have hg : good (U.map (A i)) := by
      refine ⟨W.map (A i), Submodule.map_mono hWU, A i x,
        Submodule.mem_map_of_mem hx, hn, ?_⟩
      rintro j _ ⟨v, hv, rfl⟩
      rw [comm j i]
      exact Submodule.mem_map_of_mem (images j v hv)
    have hm := minimal (hmap.trans hWU) hg
    exact hxW (hmap (by rw [hm]; exact hx))
  obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp hax
  have hg : good (U ⊓ LinearMap.ker (A i)) := by
    refine ⟨W ⊓ LinearMap.ker (A i), inf_le_inf hWU le_rfl, x - y,
      ⟨U.sub_mem hx (hWU hy), ?_⟩, ?_, ?_⟩
    · exact LinearMap.mem_ker.mpr (by rw [map_sub, he, sub_self])
    · intro h
      exact hxW (by simpa only [sub_add_cancel] using W.add_mem h.1 hy)
    · rintro j v ⟨hv, hk⟩
      refine ⟨images j v hv, LinearMap.mem_ker.mpr ?_⟩
      rw [comm i j, LinearMap.mem_ker.mp hk, map_zero]
  have hx' : x ∈ U ⊓ LinearMap.ker (A i) := by
    rw [minimal inf_le_left hg]
    exact hx
  exact LinearMap.mem_ker.mp hx'.2

private lemma transfer {k ι : Type} [Field k] {n : ℕ}
    (T : ι → Matrix (Fin n) (Fin n) k) (c : ι → k)
    (comm : ∀ i j, Commute (T i) (T j))
    (L : (Fin n → k) →ₗ[k] k) (hne : ∃ v, L v ≠ 0)
    (left : ∀ i v, L ((T i).mulVec v) = c i * L v) :
    ∃ v : Fin n → k, v ≠ 0 ∧ ∀ i, (T i).mulVec v = c i • v := by
  let A : ι → Module.End k (Fin n → k) :=
    fun i => (T i).mulVecLin - c i • LinearMap.id
  have act (i : ι) (v : Fin n → k) : A i v = (T i).mulVec v - c i • v := rfl
  have hc (i j : ι) (v : Fin n → k) : A i (A j v) = A j (A i v) := by
    simp only [act, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      smul_sub, smul_smul]
    rw [(comm i j).eq, mul_comm (c i) (c j)]
    abel
  have hk (i : ι) (v : Fin n → k) : L (A i v) = 0 := by
    rw [act, map_sub, map_smul, smul_eq_mul, left, sub_self]
  obtain ⟨v, hv, h⟩ := common_kernel A hc L hne hk
  exact ⟨v, hv, fun i => sub_eq_zero.mp ((act i v).symm.trans (h i))⟩

end JointEigenvalues

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  classical
  intro k _ n T S a F J p e he hFJ hTF hTT hb x hx hTx hroot
  let z := F.mulVec x - e • x
  by_cases hz : z = 0
  · have hFx : F.mulVec x = e • x := sub_eq_zero.mp hz
    obtain ⟨b, hnd, hadj, hpair⟩ := hb
    let A : Option S → Matrix (Fin n) (Fin n) k
      | none => F
      | some q => T q.val
    let c : Option S → k
      | none => e * p
      | some q => a q.val
    have comm (i j : Option S) : Commute (A i) (A j) := by
      cases i with
      | none =>
        cases j with
        | none => exact Commute.refl F
        | some q => exact (hTF q.val q.property).symm
      | some q =>
        cases j with
        | none => exact hTF q.val q.property
        | some r => exact hTT q.val q.property r.val r.property
    have hne : ∃ v, b x v ≠ 0 := by
      by_contra! h
      exact hx (hnd.1 x h)
    have left (i : Option S) (v : Fin n → k) :
        b x ((A i).mulVec v) = c i * b x v := by
      cases i with
      | none =>
        change b x (F.mulVec v) = e * p * b x v
        have h := hpair x v
        rw [hFx, LinearMap.BilinForm.smul_left] at h
        calc
          _ = (e * e) * b x (F.mulVec v) := by rw [← sq, he, one_mul]
          _ = e * p * b x v := by rw [mul_assoc, h, mul_assoc e p]
      | some q =>
        change b x ((T q.val).mulVec v) = a q.val * b x v
        rw [← hadj q.val q.property, hTx q.val q.property, LinearMap.BilinForm.smul_left]
    obtain ⟨y, hy, hi⟩ := JointEigenvalues.transfer A c comm (b x) hne left
    exact ⟨y, hy, fun q hq => hi (some ⟨q, hq⟩), hi none⟩
  · refine ⟨z, hz, ?_, ?_⟩
    · intro q hq
      unfold z
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, (hTF q hq).eq,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hTx q hq,
        Matrix.mulVec_smul, smul_comm e (a q), smul_sub]
    · have h := congrArg F.mulVec hroot
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec x F J, hFJ,
        Matrix.one_mulVec, Matrix.mulVec_smul] at h
      have hprod : e * p * e = p := by rw [mul_right_comm, ← sq, he, one_mul]
      unfold z
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, eq_sub_of_add_eq h, smul_sub,
        smul_smul, hprod, add_mul, one_mul, add_smul, mul_comm p e]
      abel

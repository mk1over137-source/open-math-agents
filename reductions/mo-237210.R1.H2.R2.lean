import OMAReductions.R_mo_237210_R1

-- Reduction mo-237210.R1.H2.R2 of step mo-237210.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_237210_R1_H2_R2

/- See D. Kotschick and S. Schreieder, The Hodge ring of Kähler
manifolds (arXiv:1202.2676), for background on the numerical invariants.
The geometric inputs below are hypotheses. The proof is the recovery
of the central band of the Hodge diamond by induction on the row. -/
open OMA.S_mo_237210 (E Atlas Field Darboux standardForm ComplexStructure HodgeAtLeast)

/-- Numerical part of compact Kähler Hodge theory. The Betti sums are
fixed before the choice of complex structure. Only degrees through n
are needed. Entries outside the Hodge diamond are extended by zero. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (A : Atlas n X), Darboux A →
    ∃ b : ℕ → ℤ, ∀ J : Field n X, ComplexStructure A J →
      ∃ h : ℕ → ℕ → ℕ,
        (∀ p q r, HodgeAtLeast A J p q r ↔ r ≤ h p q) ∧
        (∀ p q, h p q = h q p) ∧
        (∀ p q, n < p ∨ n < q → h p q = 0) ∧
        (∀ p q, p ≤ n → q ≤ n → h p q = h (n - q) (n - p)) ∧
        ∀ k, k ≤ n → ∑ i ∈ Finset.range (k + 1), (h i (k - i) : ℤ) = b k

/-- The required coefficients of the Hirzebruch genus. A geometric
route would use Riemann-Roch and the homotopy of compatible almost
complex structures, without requiring an integrable homotopy. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (A : Atlas n X), Darboux A →
    ∀ J K : Field n X, ComplexStructure A J → ComplexStructure A K →
    ∀ f g : ℕ → ℕ → ℕ,
      (∀ p q r, HodgeAtLeast A J p q r ↔ r ≤ f p q) →
      (∀ p q r, HodgeAtLeast A K p q r ↔ r ≤ g p q) →
      ∀ p, 2 * p + 2 ≤ n →
        (∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ q * f p q) =
        (∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ q * g p q)

/-- Residual comparison on one triangle, with three diagonals removed.
It is empty for n ≤ 2 and consists only of (0,3) for n = 3. -/
def H3 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (A : Atlas n X), Darboux A →
    ∀ J K : Field n X, ComplexStructure A J → ComplexStructure A K →
      (¬ ∃ (e : X ≃ₜ X) (L : X → E n ≃L[ℝ] E n) (t : X → E n),
        (∀ a x, x ∈ (A a).source ↔ e x ∈ (A (e a)).source) ∧
        (∀ a x, x ∈ (A a).source → A (e a) (e x) = L a (A a x) + t a) ∧
        (∀ a u v, standardForm (L a u) (L a v) = standardForm u v) ∧
        (∀ a z, z ∈ (A a).target → ∀ v,
          L a (J a z v) = K (e a) (L a z + t a) (L a v))) →
      ∀ p q r : ℕ, p + 3 ≤ q → p + q ≤ n →
        (HodgeAtLeast A J p q r ↔ HodgeAtLeast A K p q r)

/- A symmetric Hodge table is determined by three pieces of data:
the Betti sums through the middle dimension, the first few holomorphic
Euler characteristics, and its entries with p + 3 ≤ q and p + q ≤ n.
Work with the difference of two tables, extended by zero. -/
theorem recover_table (n : ℕ) (D : ℕ → ℕ → ℤ)
    (hs : ∀ p q, D p q = D q p)
    (hz : ∀ p q, n < p ∨ n < q → D p q = 0)
    (hd : ∀ p q, p ≤ n → q ≤ n → D p q = D (n - q) (n - p))
    (hb : ∀ k, k ≤ n → ∑ i ∈ Finset.range (k + 1), D i (k - i) = 0)
    (he : ∀ p, 2 * p + 2 ≤ n →
      ∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ q * D p q = 0)
    (hf : ∀ p q, p + 3 ≤ q → p + q ≤ n → D p q = 0) :
    ∀ p q, D p q = 0 := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have left (i j : ℕ) (hi : i < p ∨ j < p) : D i j = 0 := by
      rcases hi with h | h
      · exact ih i h j
      · rw [hs, ih j h i]
    have high (q : ℕ) (h : n < p + q) : D p q = 0 := by
      by_cases h' : n < p ∨ n < q
      · exact hz p q h'
      rw [hd p q (by omega) (by omega)]
      exact left _ _ (by omega)
    have diag : D p p = 0 := by
      by_cases h : p + p ≤ n
      · have e := hb (p + p) h
        rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (by omega))
          (fun i hi' hi => left i (p + p - i) (by have := Finset.mem_range.mp hi'; omega))] at e
        simpa only [Nat.add_sub_cancel_left] using e
      · exact high p (by omega)
    have near : D p (p + 1) = 0 := by
      by_cases h : p + (p + 1) ≤ n
      · let k := p + (p + 1)
        have sub : ({p, p + 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          apply Finset.mem_range.mpr
          dsimp [k]
          omega
        have e := hb k h
        rw [← Finset.sum_subset sub] at e
        · rw [Finset.sum_pair (by omega : p ≠ p + 1),
            show k - p = p + 1 by dsimp [k]; omega,
            show k - (p + 1) = p by dsimp [k]; omega, hs (p + 1) p] at e
          omega
        · intro i hi' hi
          have hi'' := Finset.mem_range.mp hi'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          exact left i (k - i) (by dsimp [k] at hi'' ⊢; omega)
      · exact high (p + 1) (by omega)
    have rest (q : ℕ) (hq : q ≠ p + 2) : D p q = 0 := by
      by_cases h : n < p + q
      · exact high q h
      by_cases hl : q < p
      · exact left _ _ (.inr hl)
      by_cases h0 : q = p
      · exact h0.symm ▸ diag
      by_cases h1 : q = p + 1
      · exact h1.symm ▸ near
      exact hf p q (by omega) (by omega)
    intro q
    by_cases hq : q = p + 2
    · subst q
      by_cases h : 2 * p + 2 ≤ n
      · have e := he p h
        rw [Finset.sum_eq_single_of_mem (p + 2) (Finset.mem_range.mpr (by omega))
          (fun i _ hi => by rw [rest i hi, mul_zero])] at e
        exact (mul_eq_zero.mp e).resolve_left (by simp)
      · exact high _ (by omega)
    · exact rest q hq

theorem main : H1 → H2 → H3 → OMA.R_mo_237210_R1.H2 := by
  intro h1 h2 h3 n X _ _ _ A hA J K hJ hK hne p q r
  obtain ⟨b, hb⟩ := h1 n X A hA
  obtain ⟨f, cf, sf, zf, df, bf⟩ := hb J hJ
  obtain ⟨g, cg, sg, zg, dg, bg⟩ := hb K hK
  have he := h2 n X A hA J K hJ hK f g cf cg
  have hf := h3 n X A hA J K hJ hK hne
  let D := fun i j => (f i j : ℤ) - g i j
  have zero : D p q = 0 := by
    apply recover_table n D _ _ _ _ _ _ p q
    · intro i j
      dsimp [D]
      rw [sf i j, sg i j]
    · intro i j h
      dsimp [D]
      rw [zf i j h, zg i j h, sub_self]
    · intro i j hi hj
      dsimp [D]
      rw [df i j hi hj, dg i j hi hj]
    · intro k hk
      dsimp [D]
      rw [Finset.sum_sub_distrib, bf k hk, bg k hk, sub_self]
    · intro i hi
      simp only [D, mul_sub, Finset.sum_sub_distrib, he i hi, sub_self]
    · intro i j hij hk
      have h (s : ℕ) : s ≤ f i j ↔ s ≤ g i j :=
        (cf i j s).symm.trans ((hf i j s hij hk).trans (cg i j s))
      have e : f i j = g i j := le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
      dsimp [D]
      rw [e, sub_self]
  have eq : f p q = g p q := by
    dsimp [D] at zero
    omega
  rw [cf p q r, cg p q r, eq]


end OMA.R_mo_237210_R1_H2_R2

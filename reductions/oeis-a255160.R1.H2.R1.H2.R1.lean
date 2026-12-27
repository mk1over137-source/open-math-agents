import OMAReductions.R_oeis_a255160_R1_H2_R1
import Mathlib

/-!
# Remove the swap diagonal and test dispersion on a progression
Source: https://oeis.org/A255160 (formalization by @JeremyDevs).
Credit: @Zihanbubu.

On the two residue classes in H1, a diagonal representation would
write 8m+1 as (4x)^2+(2t+1)^2, divisible by three but not nine.
Hence the ordered theta coefficients are twice the unordered counts.
H2 asks for effective support greater than two in a three-level
sample of these coefficients, with a common cutoff M. This is a
strict first/second moment test, symmetric in the three frequencies.
The spacing keeps the same parity and residue modulo three. This
distributional estimate is open.
-/

namespace OMA.R_oeis_a255160_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a255160
open scoped Topology

def H1 : Prop :=
  ∀ m x t : ℕ, ((8*m+1)%9 = 3 ∨ (8*m+1)%9 = 6) →
    x^2 + x^2 + t*(t+1)/2 ≠ m

def H2 : Prop :=
  ∀ n : ℕ, 101 < n → ∃ M : ℕ,
    let q := fun m : ℕ =>
      ((range (m+1) ×ˢ range (m+1) ×ˢ range (m+1)).filter
        (fun p => 0 < p.2.2 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 * (p.2.2+1) / 2 = m)).card
    let f := fun k : ℕ => (((Icc 1 M).filter fun m =>
      ((8*m+1)%9 = 3 ∨ (8*m+1)%9 = 6) ∧ q m = 2*k).card : ℤ)
    2 * (f (n-6)^2 + f n^2 + f (n+6)^2) < (f (n-6) + f n + f (n+6))^2

lemma double_count (h : H1) (m : ℕ) (hm : (8*m+1)%9 = 3 ∨ (8*m+1)%9 = 6) :
    (fun m : ℕ =>
      ((range (m+1) ×ˢ range (m+1) ×ˢ range (m+1)).filter
        (fun p => 0 < p.2.2 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 * (p.2.2+1) / 2 = m)).card) m = 2 * r m := by
  let S := (range (m+1) ×ˢ range (m+1) ×ˢ range (m+1)).filter
    (fun p => 0 < p.2.2 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 * (p.2.2+1) / 2 = m)
  let P := fun p : ℕ × ℕ × ℕ => p.1 ≤ p.2.1
  have eq : S.filter P = (range (m+1) ×ˢ range (m+1) ×ˢ range (m+1)).filter
      (fun p => p.1 ≤ p.2.1 ∧ 0 < p.2.2 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 * (p.2.2+1) / 2 = m) := by
    ext p
    simp only [S, P, mem_filter]
    tauto
  have same : (S.filter P).card = (S.filter fun p => ¬ P p).card := by
    refine card_bij' (fun p _ => (p.2.1,p.1,p.2.2)) (fun p _ => (p.2.1,p.1,p.2.2))
      ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨a,b,t⟩ hp
      simp only [mem_filter, S, P, mem_product] at hp ⊢
      obtain ⟨⟨⟨ha,hb,ht⟩,htp,e⟩,hab⟩ := hp
      have ne : a ≠ b := by
        rintro rfl
        exact h m a t hm e
      exact ⟨⟨⟨hb,ha,ht⟩,htp,by rw [add_comm (b^2)]; exact e⟩,by omega⟩
    · rintro ⟨a,b,t⟩ hp
      simp only [mem_filter, S, P, mem_product] at hp ⊢
      obtain ⟨⟨⟨ha,hb,ht⟩,htp,e⟩,hab⟩ := hp
      exact ⟨⟨⟨hb,ha,ht⟩,htp,by rw [add_comm (b^2)]; exact e⟩,by omega⟩
  change S.card = _
  rw [← card_filter_add_card_filter_not (s := S) P, ← same, eq, two_mul]
  rfl

theorem main : H1 → H2 → OMA.R_oeis_a255160_R1_H2_R1.H2 := by
  intro h g n hn _ ne
  obtain ⟨M, hM⟩ := g n (by omega)
  let q := fun m : ℕ =>
      ((range (m+1) ×ˢ range (m+1) ×ˢ range (m+1)).filter
        (fun p => 0 < p.2.2 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 * (p.2.2+1) / 2 = m)).card
  let F := fun k : ℕ => (Icc 1 M).filter fun m =>
    ((8*m+1)%9 = 3 ∨ (8*m+1)%9 = 6) ∧ q m = 2*k
  let f := fun k : ℕ => ((F k).card : ℤ)
  change 2 * (f (n-6)^2 + f n^2 + f (n+6)^2) < (f (n-6) + f n + f (n+6))^2 at hM
  have hnz : (F n).Nonempty := by
    by_contra he
    have z : f n = 0 := by simp [f, not_nonempty_iff_eq_empty.mp he]
    rw [z] at hM
    nlinarith [sq_nonneg (f (n-6) - f (n+6))]
  obtain ⟨m,hm⟩ := hnz
  obtain ⟨hi,hr,hq⟩ := mem_filter.mp hm
  have he : q m = 2 * r m := double_count h m hr
  exact ⟨m, (mem_Icc.mp hi).1, by omega⟩

end OMA.R_oeis_a255160_R1_H2_R1_H2_R1

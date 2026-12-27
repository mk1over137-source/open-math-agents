import OMAReductions.R_OeisA217703_conjecture_1_R2_H2_R2_H1_R1

/-!
Proof of `OMA.R_OeisA217703_conjecture_1_R2_H2_R2_H1_R1.H1`.

For every integer `d` with `1 < d ≤ 300`, `4 ∣ d - 1`, and `d % 3 ≠ 2`, we write `d = 4 * m + 1`
with `1 ≤ m ≤ 74` and evaluate the three-term recurrence for `(polyS k).eval (1 - d)` modulo
`P = 1000003` over `0 ≤ k ≤ 300` using pure `ℕ` arithmetic. A single `decide +kernel` check
certifies that for every such `d` and every odd `n` with `d ≤ n ≤ 300`, the residue modulo `P`
lies strictly between `0` and `P`, hence `(polyS n).eval (1 - d) ≠ 0`.
-/

namespace OMA.P_OeisA217703_conjecture_1_R2_H2_R2_H1_R1_H1

open Polynomial OeisA217703

private def P : ℕ := 1000003

private def stepVal (xMod k s0 s1 : ℕ) : ℕ :=
  let c1 := (xMod + 2 * (k + 1) * (k + 2)) % P
  let sq := ((k + 1) * (k + 1)) % P
  let c2 := (sq * sq) % P
  (c1 * s1 + (P - c2) * s0) % P

private def checkFrom (d xMod : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, k, s0, s1 =>
    let ok := if d ≤ k ∧ k % 2 = 1 then decide (0 < s0 ∧ s0 < P) else true
    ok && checkFrom d xMod rem (k + 1) s1 (stepVal xMod k s0 s1)

private def checkOneM (m : ℕ) : Bool :=
  let d := 4 * m + 1
  if d % 3 = 2 then true
  else
    let xMod := P - 4 * m
    checkFrom d xMod 301 0 1 xMod

private def checkAllM : ℕ → ℕ → Bool
  | _, 0 => true
  | m, rem + 1 => checkOneM m && checkAllM (m + 1) rem

private theorem checkAllM_ok : checkAllM 1 74 = true := by decide +kernel

private theorem eval_S0 (x : ℤ) : (polyS 0).eval x = 1 := by simp [polyS]

private theorem eval_S1 (x : ℤ) : (polyS 1).eval x = x := by simp [polyS]

private theorem eval_rec (k : ℕ) (x : ℤ) :
    (polyS (k + 2)).eval x =
      (x + 2 * ((k : ℤ) + 1) * ((k : ℤ) + 1 + 1)) * (polyS (k + 1)).eval x -
        ((k : ℤ) + 1) ^ 4 * (polyS k).eval x := by
  rw [polyS]; simp

private theorem stepVal_modEq (x : ℤ) (xMod k s0 s1 : ℕ)
    (hx : x ≡ (xMod : ℤ) [ZMOD (P : ℤ)])
    (h0 : (polyS k).eval x ≡ (s0 : ℤ) [ZMOD (P : ℤ)])
    (h1 : (polyS (k + 1)).eval x ≡ (s1 : ℤ) [ZMOD (P : ℤ)]) :
    (polyS (k + 2)).eval x ≡ (stepVal xMod k s0 s1 : ℤ) [ZMOD (P : ℤ)] := by
  unfold stepVal
  set c1 : ℕ := (xMod + 2 * (k + 1) * (k + 2)) % P
  set sq : ℕ := ((k + 1) * (k + 1)) % P
  set c2 : ℕ := (sq * sq) % P
  have hPpos : 0 < P := by decide
  have hc2_le : c2 ≤ P := le_of_lt (Nat.mod_lt _ hPpos)
  have hc1_mod : x + 2 * ((k : ℤ) + 1) * ((k : ℤ) + 1 + 1) ≡ (c1 : ℤ) [ZMOD (P : ℤ)] := by
    have hmod : ((xMod + 2 * (k + 1) * (k + 2) : ℕ) : ℤ) ≡ (c1 : ℤ) [ZMOD (P : ℤ)] := by
      change ((xMod + 2 * (k + 1) * (k + 2) : ℕ) : ℤ) ≡
        (((xMod + 2 * (k + 1) * (k + 2)) % P : ℕ) : ℤ) [ZMOD (P : ℤ)]
      rw [Int.ModEq, Int.natCast_mod, Int.emod_emod]
    have hadd : x + 2 * ((k : ℤ) + 1) * ((k : ℤ) + 1 + 1) ≡
        ((xMod + 2 * (k + 1) * (k + 2) : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
      push_cast
      have hconst : (2 : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 1 + 1) =
          2 * ((k : ℤ) + 1) * ((k : ℤ) + 2) := by ring
      rw [hconst]
      exact hx.add_right _
    exact hadd.trans hmod
  have hsq_mod : ((k : ℤ) + 1) ^ 2 ≡ (sq : ℤ) [ZMOD (P : ℤ)] := by
    have hmod : (((k + 1) * (k + 1) : ℕ) : ℤ) ≡ (sq : ℤ) [ZMOD (P : ℤ)] := by
      change (((k + 1) * (k + 1) : ℕ) : ℤ) ≡ ((((k + 1) * (k + 1)) % P : ℕ) : ℤ) [ZMOD (P : ℤ)]
      rw [Int.ModEq, Int.natCast_mod, Int.emod_emod]
    have hcast : ((k : ℤ) + 1) ^ 2 = (((k + 1) * (k + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [hcast]
    exact hmod
  have hc2_mod : ((k : ℤ) + 1) ^ 4 ≡ (c2 : ℤ) [ZMOD (P : ℤ)] := by
    have hpow : ((k : ℤ) + 1) ^ 4 = ((k : ℤ) + 1) ^ 2 * ((k : ℤ) + 1) ^ 2 := by ring
    rw [hpow]
    have hmul : ((k : ℤ) + 1) ^ 2 * ((k : ℤ) + 1) ^ 2 ≡ (sq : ℤ) * (sq : ℤ) [ZMOD (P : ℤ)] :=
      hsq_mod.mul hsq_mod
    have hmod : ((sq * sq : ℕ) : ℤ) ≡ (c2 : ℤ) [ZMOD (P : ℤ)] := by
      change ((sq * sq : ℕ) : ℤ) ≡ (((sq * sq) % P : ℕ) : ℤ) [ZMOD (P : ℤ)]
      rw [Int.ModEq, Int.natCast_mod, Int.emod_emod]
    exact hmul.trans (by simpa using hmod)
  have hneg_c2 : -((k : ℤ) + 1) ^ 4 ≡ ((P - c2 : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
    have hsub : ((P - c2 : ℕ) : ℤ) = (P : ℤ) - (c2 : ℤ) := Int.ofNat_sub hc2_le
    rw [hsub]
    have hp0 : (0 : ℤ) ≡ (P : ℤ) [ZMOD (P : ℤ)] := by
      rw [Int.ModEq, Int.zero_emod, Int.emod_self]
    have h1 := hp0.sub hc2_mod
    simpa using h1
  have hrhs : (c1 : ℤ) * (s1 : ℤ) + ((P - c2 : ℕ) : ℤ) * (s0 : ℤ) ≡
      (((c1 * s1 + (P - c2) * s0) % P : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
    have hcast : (c1 : ℤ) * (s1 : ℤ) + ((P - c2 : ℕ) : ℤ) * (s0 : ℤ) =
        ((c1 * s1 + (P - c2) * s0 : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, Int.ModEq, Int.natCast_mod, Int.emod_emod]
  rw [eval_rec, sub_eq_add_neg, ← neg_mul]
  exact ((hc1_mod.mul h1).add (hneg_c2.mul h0)).trans hrhs

private theorem checkFrom_sound (d xMod : ℕ) (x : ℤ)
    (hx : x ≡ (xMod : ℤ) [ZMOD (P : ℤ)]) :
    ∀ (rem k s0 s1 : ℕ),
      (polyS k).eval x ≡ (s0 : ℤ) [ZMOD (P : ℤ)] →
      (polyS (k + 1)).eval x ≡ (s1 : ℤ) [ZMOD (P : ℤ)] →
      checkFrom d xMod rem k s0 s1 = true →
      ∀ n, k ≤ n → n < k + rem → d ≤ n → n % 2 = 1 → (polyS n).eval x ≠ 0
  | 0, k, _, _, _, _, _, n, h1, h2, _, _ => by omega
  | rem + 1, k, s0, s1, h0, h1, hchk, n, hn1, hn2, hdn, hodd => by
    simp only [checkFrom, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hn1 with rfl | hgt
    · have hcond : d ≤ k ∧ k % 2 = 1 := ⟨hdn, hodd⟩
      have hok := hchk.1
      rw [if_pos hcond] at hok
      obtain ⟨hs0_pos, hs0_lt⟩ := of_decide_eq_true hok
      intro heval0
      rw [heval0] at h0
      have hdvd : (P : ℤ) ∣ (s0 : ℤ) := by
        have := h0.dvd
        simpa using this
      have hdvdN : P ∣ s0 := Int.natCast_dvd_natCast.mp hdvd
      have hle : P ≤ s0 := Nat.le_of_dvd hs0_pos hdvdN
      omega
    · exact checkFrom_sound d xMod x hx rem (k + 1) s1 (stepVal xMod k s0 s1)
        h1 (stepVal_modEq x xMod k s0 s1 hx h0 h1) hchk.2 n (by omega) (by omega) hdn hodd

private theorem checkAllM_sound :
    ∀ (rem start : ℕ), checkAllM start rem = true →
      ∀ m, start ≤ m → m < start + rem → checkOneM m = true
  | 0, start, _, m, h1, h2 => by omega
  | rem + 1, start, h, m, h1, h2 => by
    simp only [checkAllM, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · exact checkAllM_sound rem (start + 1) h.2 m (by omega) (by omega)

private theorem H1_proof : OMA.R_OeisA217703_conjecture_1_R2_H2_R2_H1_R1.H1 := by
  intro n hn300 d hn3 hodd hd1 hdn hd4 hd3 _
  obtain ⟨k, hk⟩ := hd4
  have hk_pos : 1 ≤ k := by omega
  have hk_le : k ≤ 74 := by omega
  let m : ℕ := k.toNat
  have hm_eq : (m : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hm1 : 1 ≤ m := by omega
  have hm74 : m ≤ 74 := by omega
  have hd_eq : d = ((4 * m + 1 : ℕ) : ℤ) := by push_cast; omega
  have hmod3 : (4 * m + 1) % 3 ≠ 2 := by omega
  have hone := checkAllM_sound 74 1 checkAllM_ok m hm1 (by omega)
  unfold checkOneM at hone
  rw [if_neg hmod3] at hone
  have hx : (1 - d) ≡ ((P - 4 * m : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
    have h4m_le : 4 * m ≤ P := by unfold P; omega
    have hsub : ((P - 4 * m : ℕ) : ℤ) = (P : ℤ) - (4 * m : ℤ) := by
      rw [Int.ofNat_sub h4m_le]; push_cast; rfl
    rw [hsub, hd_eq]
    push_cast
    rw [Int.ModEq]
    have : 1 - (4 * (m : ℤ) + 1) = -(4 * (m : ℤ)) := by ring
    rw [this]
    have h2 : (P : ℤ) - 4 * (m : ℤ) = -(4 * (m : ℤ)) + (P : ℤ) := by ring
    rw [h2, Int.add_emod_right]
  have h0 : (polyS 0).eval (1 - d) ≡ (1 : ℤ) [ZMOD (P : ℤ)] := by rw [eval_S0]
  have h1 : (polyS 1).eval (1 - d) ≡ ((P - 4 * m : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
    rw [eval_S1]; exact hx
  have hn_odd : n % 2 = 1 := by obtain ⟨r, rfl⟩ := hodd; omega
  have hdn_nat : 4 * m + 1 ≤ n := by omega
  exact checkFrom_sound (4 * m + 1) (P - 4 * m) (1 - d) hx 301 0 1 (P - 4 * m) h0 h1 hone
    n (Nat.zero_le _) (by omega) hdn_nat hn_odd

end OMA.P_OeisA217703_conjecture_1_R2_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA217703_conjecture_1_R2_H2_R2_H1_R1.H1 :=
  OMA.P_OeisA217703_conjecture_1_R2_H2_R2_H1_R1_H1.H1_proof

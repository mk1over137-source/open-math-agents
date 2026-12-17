import A394409Coverage

/-!
# Near-full coverage for fixed steps in A394409
By ava (@mk1over137-source), with Codex assistance.
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Source https://oeis.org/A394409. This extends the prefix density result
in A394409Coverage.lean. The earlier A394409Thirty.lean contains credits
for the definitions and prior work, including the obstruction count.

For m > 0 with 3φ(m) < m, and any integer K ≥ 2, the first N entries
contain every positive multiple of m up to N − floor(N/K) for all
sufficiently large N. The threshold may depend on m and K.
The special case 6p with a fixed prime p > 3 includes m = 30.

Look at the last N − M positions, with M = N − floor(N/K).
Except for two boundary strips, all three earlier neighbors also lie
in those positions. The number of coprime entries there is bounded by
counting residues between M and N and adding the gaps at both ends.
These coprime entries can obstruct at most three choices apiece.
A missing multiple at most M forces every remaining cell to contain
a value at most M, using up another gap in the first M entries.
Prefix density makes the total error o(N).

This bound does not settle the borderline case m = 6.
-/

namespace Triangle.Sharp
open Finset Mesh Exact Density
open scoped Classical
noncomputable section

variable {a : ℕ → ℕ → ℕ} {m M N R S : ℕ}

def strip (M N : ℕ) := cells N \ cells M
def bad (a : ℕ → ℕ → ℕ) (m M N : ℕ) :=
  (strip M N).filter (fun i => m.Coprime (val a i))

theorem vinc (h : Greedy a) (N : ℕ) :
    Set.InjOn (val a) (↑(cells N) : Set Pt) := by
  obtain ⟨r,c,hc,hs⟩ := slot_covered N
  have hr : N < before (r+1) := hs ▸ slot_bound hc
  apply (val_inj h (r+1)).mono
  rintro ⟨i,j⟩ hij
  obtain ⟨hj,hi⟩ := mem_cells.mp hij
  exact mem_cells.mpr ⟨hj,hi.trans hr⟩

theorem not_early (h : Greedy a) (hle : M ≤ N) {i : Pt} (hi : i ∈ strip M N) :
    val a i ∉ vals a M := by
  obtain ⟨hi,he⟩ := mem_sdiff.mp hi
  intro hs
  obtain ⟨⟨r,c⟩,hj,eq⟩ := mem_image.mp hs
  obtain ⟨hc,hu⟩ := mem_cells.mp hj
  have hq : (r,c) ∈ cells N := mem_cells.mpr ⟨hc,hu.trans_le hle⟩
  have ht : (r,c) = i := vinc h N hq hi eq
  exact he (ht ▸ hj)

theorem bad_count (h : Greedy a) (hm : 0 < m) (hle : M ≤ N) :
    (bad a m M N).card ≤ (N/m+1-M/m)*m.totient + (gaps a M).card + (gaps a N).card := by
  let V := vals a N
  let I := Icc 1 N
  have tail_size : (V \ I).card ≤ (gaps a N).card := by
    have h₁ := card_inter_add_card_sdiff V I
    have h₂ := card_inter_add_card_sdiff I V
    rw [inter_comm] at h₂
    have h₃ : V.card ≤ N := vcard a N
    have h₄ : I.card = N := by simp [I]
    change (V \ I).card ≤ (I \ V).card
    omega
  let P := (range m).filter (fun r => Nat.Coprime m r)
  let T := (Icc (M+1) N).filter (fun w => Nat.Coprime m w)
  have hT : T.card ≤ (N/m+1-M/m)*m.totient := by
    rw [show (N/m+1-M/m)*m.totient = (Icc (M/m) (N/m) ×ˢ P).card by
      rw [card_product,Nat.card_Icc]; rfl]
    apply card_le_card_of_injOn (fun w => (w/m,w%m))
    · intro w hw
      obtain ⟨hi,hc⟩ := mem_filter.mp hw
      obtain ⟨hw₁,hw₂⟩ := mem_Icc.mp hi
      have hq : M/m ≤ w/m := Nat.div_le_div_right (by omega)
      have hq' : w/m ≤ N/m := Nat.div_le_div_right hw₂
      refine mem_product.mpr ⟨mem_Icc.mpr ⟨hq,hq'⟩,
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),?_⟩⟩
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
      exact hc
    · intro w _ u _ he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      rw [← Nat.div_add_mod w m,h₁,h₂,Nat.div_add_mod]
  have hc : (bad a m M N).card ≤ (T ∪ gaps a M ∪ (V \ I)).card := by
    apply card_le_card_of_injOn (val a)
    · intro i hi
      obtain ⟨hs,hg⟩ := mem_filter.mp hi
      have hi' := (mem_sdiff.mp hs).1
      have hv : val a i ∈ V := mem_image.mpr ⟨i,hi',rfl⟩
      have hp : 1 ≤ val a i := (valid h (mem_cells.mp hi').1).le
      by_cases hn : val a i ≤ N
      · apply mem_union_left
        by_cases hl : val a i ≤ M
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hp,hl⟩,not_early h hle hs⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hn⟩,hg⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,fun hh => hn (mem_Icc.mp hh).2⟩)
    · exact (vinc h N).mono (fun _ hi => (mem_sdiff.mp (mem_filter.mp hi).1).1)
  exact hc.trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_right hT _)) tail_size))

end
end Triangle.Sharp

namespace Triangle.Sharp
open Finset Mesh Exact Density
open scoped Classical
noncomputable section

variable {a : ℕ → ℕ → ℕ} {m M N R S w : ℕ}

/-- With a missing multiple through M, every late cell countable here
must consume one interval gap or have at least one coprime predecessor. -/
theorem late_count (h : Greedy a) (hle : M ≤ N) (hr : before R ≤ N)
    (hs : M ≤ before S) (hw : 0 < w) (hm : m ∣ w) (hw' : w ≤ M)
    (hmiss : w ∉ vals a N) :
    before R ≤ before S + 3*R + (gaps a M).card + 3*(bad a m M N).card := by
  let B := Mesh.inner R \ area S
  have loc {i : Pt} (hi : i ∈ B) : i ∈ strip M N ∧ v i ∈ strip M N ∧
      y i ∈ strip M N ∧ x i ∈ strip M N := by
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
    obtain ⟨hi',hv,hy,hx⟩ := inside hi
    have hl := in_area.mp hi'
    have hg : S ≤ i.1 := by
      by_contra! hc
      exact ho (in_area.mpr ⟨hl.1,hc⟩)
    have sub : cells M ⊆ area S := by
      rintro ⟨r,c⟩ hp
      obtain ⟨hc,hu⟩ := mem_cells.mp hp
      exact mem_cells.mpr ⟨hc,hu.trans_le hs⟩
    have f (j : Pt) (hj : j ∈ area R) (hb : i.1 ≤ j.1) : j ∈ strip M N :=
      mem_sdiff.mpr ⟨inc hr hj, fun h' => (hg.trans hb).not_gt (in_area.mp (sub h')).2⟩
    exact ⟨f _ hi' le_rfl, f _ hv le_rfl, f _ hy (Nat.le_succ _), f _ hx (Nat.le_succ _)⟩
  let low := B.filter (fun i => val a (x i) ≤ M)
  let fail (f : Pt → Pt) := B.filter (fun i => m.Coprime (val a (f i)))
  have l : low.card ≤ (gaps a M).card := by
    apply card_le_card_of_injOn (val a ∘ x)
    · intro i hi
      obtain ⟨hb,hv⟩ := mem_filter.mp hi
      have hc := (loc hb).2.2.2
      have hp : 1 ≤ val a (x i) := (valid h (mem_cells.mp (mem_sdiff.mp hc).1).1).le
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hp,hv⟩,not_early h hle hc⟩
    · intro i hi j hj he
      have hi' := (mem_filter.mp hi).1
      have hj' := (mem_filter.mp hj).1
      apply injX R (mem_sdiff.mp hi').1 (mem_sdiff.mp hj').1
      exact vinc h N (mem_sdiff.mp (loc hi').2.2.2).1 (mem_sdiff.mp (loc hj').2.2.2).1 he
  have u (f : Pt → Pt) (hf : Set.InjOn f (↑(Mesh.inner R) : Set Pt))
      (hk : ∀ i ∈ B, f i ∈ strip M N) : (fail f).card ≤ (bad a m M N).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hk _ hi,hv⟩
    · exact hf.mono (fun _ hi => (mem_sdiff.mp (mem_filter.mp hi).1).1)
  have b₁ := u id (Set.injOn_id _) (fun i hi => (loc hi).1)
  have b₂ := u v (injV R) (fun i hi => (loc hi).2.1)
  have b₃ := u y injY.injOn (fun i hi => (loc hi).2.2.1)
  have he : B ⊆ low ∪ fail id ∪ fail v ∪ fail y := by
    intro i hi
    by_contra hn
    simp only [low,fail,mem_union,mem_filter,id_eq,hi,true_and] at hn
    push Not at hn
    obtain ⟨⟨⟨hu,hi₁⟩,hi₂⟩,hi₃⟩ := hn
    have mu : 0 < m := Nat.pos_of_dvd_of_pos hm hw
    have meet (b : ℕ) (hb : ¬m.Coprime b) : 1 < m.gcd b := by
      rw [Nat.coprime_iff_gcd_eq_one] at hb
      have := Nat.gcd_pos_of_pos_left b mu
      omega
    have hg : meets (val a) i m := ⟨meet _ hi₁,meet _ hi₂,meet _ hi₃⟩
    exact hmiss (sub_vals a hr (force h (mem_sdiff.mp hi).1 hg w hw hm (hw'.trans_lt hu)))
  have hcov := card_le_card he
  have c₁ := card_union_le low (fail id)
  have c₂ := card_union_le (low ∪ fail id) (fail v)
  have c₃ := card_union_le (low ∪ fail id ∪ fail v) (fail y)
  have hbd := count_boundary R
  have hu := card_sdiff_add_card_eq_card (show Mesh.inner R ⊆ area R from filter_subset _ _)
  rw [acard] at hu
  have ht := card_sdiff_add_card_inter (Mesh.inner R) (area S)
  have hb := card_le_card (show Mesh.inner R ∩ area S ⊆ area S from inter_subset_right)
  rw [acard] at hb
  unfold B at hcov
  omega

end
end Triangle.Sharp

namespace Triangle.Sharp
open Finset Mesh Exact Density
open scoped Classical
noncomputable section

variable {a : ℕ → ℕ → ℕ} {m M N R w : ℕ}

/-- Quantitative estimate for terminal intervals. -/
theorem late_gap (h : Greedy a) (hle : M ≤ N)
    (hr : before R ≤ N) (hr' : N < before (R+1))
    (hw : 0 < w) (hm : m ∣ w) (hw' : w ≤ M)
    (hmiss : w ∉ vals a N) :
    (N-M) ≤ 5*R + 2 + 4*(gaps a M).card + 3*(gaps a N).card +
      3*(N/m+1-M/m)*m.totient := by
  obtain ⟨s,c,hc,hs⟩ := slot_covered M
  have lo : before s ≤ M := by unfold slot at hs; omega
  have up : M < before (s+1) := hs ▸ slot_bound hc
  have lsr : s ≤ R := by
    by_contra! hsr
    have := before_mono (show R+1 ≤ s from hsr)
    omega
  have h₁ := late_count h hle hr up.le hw hm hw' hmiss
  have h₂ := bad_count h (Nat.pos_of_dvd_of_pos hm hw) hle
  rw [before_succ] at h₁ hr'
  rw [mul_assoc]
  omega

/-- Uniform quantitative estimate when the totient test holds. -/
theorem small_totient_gap (h : Greedy a) (hle : M ≤ N)
    (hr : before R ≤ N) (hr' : N < before (R+1))
    (hw : 0 < w) (hm : m ∣ w) (hw' : w ≤ M)
    (hmiss : w ∉ vals a N) (hc : 3 * m.totient < m) :
    (N-M) ≤ m * (5*R + 2 + 4*(gaps a M).card + 3*(gaps a N).card + 6*m.totient) := by
  have hg := late_gap h hle hr hr' hw hm hw' hmiss
  have hp := Nat.pos_of_dvd_of_pos hm hw
  have hq : (N/m+1-M/m)*m ≤ N-M+2*m := by
    have h₁ := Nat.div_mul_le_self N m
    have h₂ := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (M/m))
    have h₃ : M/m ≤ N/m := Nat.div_le_div_right hle
    rw [Nat.sub_mul,add_mul,one_mul]
    rw [Nat.succ_mul] at h₂
    omega
  have ht := Nat.mul_le_mul_right (N-M) (show 3*m.totient+1 ≤ m from hc)
  have ht' := Nat.mul_le_mul_left (3*m.totient) hq
  have ht'' := Nat.mul_le_mul_left m hg
  linarith only [ht,ht',ht'']

end
end Triangle.Sharp

namespace Triangle
open Finset Mesh Exact Density
open scoped Classical

/-- For every fixed m satisfying 3φ(m) < m, and every integer K ≥ 2,
all sufficiently long prefixes of length N include every positive multiple
of m through N - floor(N/K). The threshold can depend on m and K. -/
theorem near_full_step {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {m : ℕ} (hm : 0 < m) (hc : 3*m.totient < m)
    (K : ℕ) (hk : 2 ≤ K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ w : ℕ, 0 < w → m ∣ w → w ≤ N - N/K →
      ∃ r c : ℕ, slot r c < N ∧ c ≤ r ∧ a r c = w := by
  obtain ⟨L,hg⟩ := prefix_density h (32*K*m)
  refine ⟨max (before (64*K*m)) (max (2*L) (32*K*m*(3+6*m.totient))),?_⟩
  intro N hn w hw hd hle
  obtain ⟨R,c,hh,hs⟩ := slot_covered N
  have hr : before R ≤ N := by unfold slot at hs; omega
  have hu : N < before (R+1) := hs ▸ slot_bound hh
  have hR : 64*K*m ≤ R := by
    by_contra! hl
    have hh' := before_mono (show R+1 ≤ 64*K*m from hl)
    omega
  have hb : 32*K*m*R ≤ N := by
    have hl := Nat.mul_le_mul_right R hR
    linarith only [hl,Mesh.size R,hr,Nat.zero_le R]
  let M := N - N/K
  have hk' : 0 < K := by omega
  have hl : 2*(N/K) ≤ N :=
    (Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le N K)
  have hML : L ≤ M := by unfold M; omega
  have hMN : M ≤ N := Nat.sub_le _ _
  have hd' : N-M = N/K := by unfold M; omega
  have hn' : N < K*(N-M+1) := by
    rw [hd',mul_comm K]
    exact (Nat.div_lt_iff_lt_mul hk').mp (Nat.lt_succ_self _)
  have hh₁ := (hg M hML).trans hMN
  have hh₂ := hg N (hML.trans hMN)
  have hh₃ : 32*K*m*(3+6*m.totient) ≤ N := by omega
  by_contra missing
  have hm' : w ∉ vals a N := by
    intro he
    obtain ⟨⟨r,c⟩,hi,hv⟩ := mem_image.mp he
    obtain ⟨ht,hv'⟩ := mem_cells.mp hi
    exact missing ⟨r,c,hv',ht,hv⟩
  have hb' := Sharp.small_totient_gap h hMN hr hu hw hd hle hm' hc
  have he := Nat.mul_le_mul_left (32*K) hb'
  have hp := Nat.mul_le_mul_left K (show 1 ≤ m from hm)
  linarith only [hb,hh₁,hh₂,hh₃,he,hp,hn',Nat.zero_le N]

/-- For every fixed prime p > 3, sufficiently long prefixes contain
all multiples of 6p up to the stated fraction of the prefix length. -/
theorem near_full_six_prime {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {p : ℕ} (hp : p.Prime) (hl : 3 < p) (K : ℕ) (hk : 2 ≤ K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ w : ℕ, 0 < w → 6 ∣ w → p ∣ w → w ≤ N - N/K →
      ∃ r c : ℕ, slot r c < N ∧ c ≤ r ∧ a r c = w := by
  have hco : Nat.Coprime 6 p := by
    apply Nat.coprime_comm.mp
    apply hp.coprime_iff_not_dvd.mpr
    intro he
    rw [show 6 = 2 * 3 by decide] at he
    rcases hp.dvd_mul.mp he with h2 | h3
    · exact (Nat.le_of_dvd (by decide : 0 < 2) h2).not_gt (by omega)
    · exact (Nat.le_of_dvd (by decide : 0 < 3) h3).not_gt hl
  have ht : 3 * (6 * p).totient < 6 * p := by
    rw [Nat.totient_mul hco, Nat.totient_prime hp, show Nat.totient 6 = 2 by decide]
    omega
  obtain ⟨N₀,hN⟩ := near_full_step h (by positivity) ht K hk
  exact ⟨N₀,fun N hn w hw hd hp' => hN N hn w hw (hco.mul_dvd_of_dvd_of_dvd hd hp')⟩

end Triangle

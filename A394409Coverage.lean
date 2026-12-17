import A394409Thirty

/-!
# A394409. Density one for prefixes and for steps with all multiples present

By ava (@mk1over137-source), with Codex assistance.
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Source https://oeis.org/A394409. The companion proof in board note
2761743 contains the original definitions and credits for earlier work.
https://github.com/mk1over137-source/open-math-agents/blob/3a1055b68fdb47cb950cce520cb180e2b2cd4ba5/A394409Thirty.lean

* Triangle.prefix_density gives all but o(N) integers of [1,N] by slot N.
* Triangle.density_one_steps gives every positive multiple for all but
  o(T) steps d in [1,T]. Density.uniform_steps also bounds waiting time.
* Triangle.multiples_of_small_totient gives every positive multiple of
  any m > 0 with 3 * m.totient < m. In particular six_with_large_prime
  covers every positive multiple of six having a prime factor above three.

The proof takes two large families and finds a prime dividing a positive
fraction of each, using the second moment bound from the previous file.
Apply this three times to missing values and the three predecessor maps
on cells with high values. Any surviving missing value would have been a
smaller eligible choice. The two families may have unrelated scales.

This is partial progress. No density result excludes a single missing prime.
-/

/-! A finite second moment argument allowing two unrelated sequences of scales. -/
namespace Triangle.Density
open Finset Swaps
open scoped Classical
noncomputable section
variable {α : Type}

def Fits (A : Finset α) (f : α → ℕ) (C N : ℕ) :=
  Set.InjOn f (↑A : Set α) ∧ ∀ x ∈ A, f x ∈ Icc 1 (C * N)

def slice (A : Finset α) (f : α → ℕ) (p : ℕ) :=
  A.filter (fun x => p ∣ f x)

theorem narrow {A f C N} (h : Fits (α := α) A f C N)
    {g : α → ℕ} {p : ℕ} : Fits (slice A g p) f C N := by
  exact ⟨h.1.mono (show ↑(slice A g p) ⊆ (↑A : Set α) from
    fun _ hx => (mem_filter.mp hx).1), fun x hx => h.2 x (mem_filter.mp hx).1⟩

def limit (K C : ℕ) : ℝ := max 1 (2*((C:ℝ)+1)^2 / (1/(2*(K:ℝ)))^2)

theorem threshold {A : Finset α} {f C N K}
    (hk : 0 < K) (hi' : N < K * A.card) (hb : Fits A f C N)
    (P : Finset Pair) (hp : Good P) (hm : limit K C ≤ mu P)
    (hN : period P Prod.fst ≤ N) :
    ∃ z ∈ P, N < 2*K*P.card * (slice A f z.1).card := by
  let e : ℝ := 1/(2*(K:ℝ))
  have he : 0 < e := by unfold e; positivity
  change max 1 (2*((C:ℝ)+1)^2 / e^2) ≤ mu P at hm
  have h1 : 1 ≤ mu P := (le_max_left _ _).trans hm
  have h2 : 2*((C:ℝ)+1)^2 ≤ e^2 * mu P := by
    rw [mul_comm (e^2)]
    exact (div_le_iff₀ (by positivity : 0 < e^2)).mp ((le_max_right _ _).trans hm)
  have hpos : 0 < mu P := by linarith
  have hpc : 0 < P.card := by
    by_contra! h
    have : P = ∅ := card_eq_zero.mp (by omega)
    norm_num [this,mu] at h1
  by_contra! hn
  let H := ∑ z ∈ P, (slice A f z.1).card
  have hu : 2*K*H ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ hpc
    calc
      _ = ∑ z ∈ P, 2*K*P.card * (slice A f z.1).card := by
        unfold H
        rw [← mul_sum]
        ring
      _ ≤ ∑ _z ∈ P, N := sum_le_sum fun z hz =>
        hn z hz
      _ = _ := by simp
  have hsub : A.image f ⊆ Icc 1 (C * N) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact hb.2 x hx
  have heq : (∑ n ∈ A.image f, count P Prod.fst n) = (H:ℝ) := by
    rw [sum_image hb.1]
    unfold count H slice
    rw [sum_comm, Nat.cast_sum]
    apply sum_congr rfl
    intro z _
    simp [hit, sum_boole]
  have hv := deviation P Prod.fst (fun z hz => (hp.props z hz).1) hp.fst
    hN he hpos (by change mu P ≤ _; linarith) h2 _ hsub
  rw [heq,card_image_of_injOn hb.1] at hv
  have hlow := (abs_le.mp hv).1
  change -(e * mu P * N) ≤ (H:ℝ) - (A.card:ℝ) * mu P at hlow
  have h3 : (2:ℝ)*K*H ≤ N := by exact_mod_cast hu
  have h4 : (N:ℝ) < K * (A.card:ℝ) := by exact_mod_cast hi'
  have h5 : (2:ℝ)*K*e = 1 := by unfold e; field_simp
  have hk' : 0 < (K:ℝ) := by positivity
  have h6 := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (2:ℝ)*K)
  have h7 := mul_lt_mul_of_pos_right h4 hpos
  have h8 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (N:ℝ))
  linarith only [h3,h6,h7,h8,congrArg (fun t : ℝ => t * mu P * N) h5]

end
end Triangle.Density

namespace Triangle.Density
open Finset Swaps
open scoped Classical
noncomputable section

theorem two_scales (K C : ℕ) (hk : 0 < K) :
    ∃ L N₀ : ℕ, 0 < L ∧ ∀ T ≥ N₀, ∀ N ≥ N₀,
      ∀ (A : Finset ℕ) (B : Finset Mesh.Pt) (g : Mesh.Pt → ℕ),
      Fits A id C T → Fits B g C N → T < K*A.card → N < K*B.card →
      ∃ p : ℕ, p.Prime ∧ T < L*(slice A id p).card ∧ N < L*(slice B g p).card := by
  obtain ⟨P,hP,hM⟩ := large_pairs (limit K C + limit K C)
  let L := 2*K*P.card + 1
  let B₀ := P.powerset.sup (fun Q => period Q Prod.fst)
  refine ⟨L,B₀,by unfold L; omega,?_⟩
  intro T hT N hN A B g ha hb ha' hb'
  have tmp (Q : Finset Pair) (hq : Q ⊆ P) : Good Q :=
    ⟨fun z hz => hP.props z (hq hz), hP.fst.mono hq, hP.snd.mono hq⟩
  have big (Q : Finset Pair) (hq : Q ⊆ P) : period Q Prod.fst ≤ min T N :=
    (le_sup (f := fun T => period T Prod.fst) (mem_powerset.mpr hq)).trans (le_min hT hN)
  have leL (Q : Finset Pair) (hq : Q ⊆ P) : 2*K*Q.card ≤ L :=
    (Nat.mul_le_mul_left _ (card_le_card hq)).trans (Nat.le_succ _)
  let pred (z : Pair) := T < L*(slice A id z.1).card
  have hsum : mu (P.filter pred) + mu (P.filter (fun z => ¬pred z)) = mu P := by
    unfold mu
    exact sum_filter_add_sum_filter_not _ _ _
  by_cases hm : limit K C ≤ mu (P.filter pred)
  · have hsub := filter_subset pred P
    obtain ⟨z,hz,he⟩ := threshold hk hb' hb _ (tmp _ hsub) hm ((big _ hsub).trans (min_le_right _ _))
    exact ⟨z.1,(hP.props z (hsub hz)).1,(mem_filter.mp hz).2,
      he.trans_le (Nat.mul_le_mul_right _ (leL _ hsub))⟩
  · have hsub := filter_subset (fun z => ¬pred z) P
    obtain ⟨z,hz,he⟩ := threshold hk ha' ha _ (tmp _ hsub) (by linarith) ((big _ hsub).trans (min_le_left _ _))
    exact False.elim ((mem_filter.mp hz).2 (he.trans_le (Nat.mul_le_mul_right _ (leL _ hsub))))

open Mesh
theorem cover_two_scales (K C : ℕ) (hk : 0 < K) :
    ∃ N₀ : ℕ, ∀ T ≥ N₀, ∀ N ≥ N₀, ∀ (a : ℕ → ℕ → ℕ) (A : Finset ℕ) (B : Finset Pt),
      Fits A id C T → Fits B (val a) C N → Fits B (val a ∘ v) C N →
      Fits B (val a ∘ y) C N → T < K*A.card → N < K*B.card →
      ∃ w ∈ A, ∃ i ∈ B, meets (val a) i w := by
  obtain ⟨L,D,hl,one⟩ := two_scales K C hk
  obtain ⟨M,E,hm,two⟩ := two_scales L C hl
  obtain ⟨U,F,_,three⟩ := two_scales M C hm
  refine ⟨max (max D E) F, ?_⟩
  intro T hT N hN a A B ha hb hv hy ha' hb'
  obtain ⟨p,hp,ap,bp⟩ := one T (by omega) N (by omega) A B _ ha hb ha' hb'
  obtain ⟨q,hq,aq,bq⟩ := two T (by omega) N (by omega) _ _ _ (narrow ha) (narrow hv) ap bp
  obtain ⟨r,hr,ar,br⟩ := three T (by omega) N (by omega) _ _ _ (narrow (narrow ha)) (narrow (narrow hy)) aq bq
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_le T |>.trans_lt ar))
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_le N |>.trans_lt br))
  simp only [slice,mem_filter,id_eq,Function.comp_apply] at hw hi
  have hw' : 0 < w := (mem_Icc.mp (ha.2 _ hw.1.1.1)).1
  exact ⟨w,hw.1.1.1,i,hi.1.1.1,common hw' hp hw.1.1.2 hi.1.1.2,
    common hw' hq hw.1.2 hi.1.2,common hw' hr hw.2 hi.2⟩

end
end Triangle.Density

namespace Triangle.Density
open Finset Mesh Exact
open scoped Classical
noncomputable section
variable {a : ℕ → ℕ → ℕ} {C N R : ℕ}

def gaps (a : ℕ → ℕ → ℕ) (N : ℕ) := Icc 1 N \ vals a N

def tail (a : ℕ → ℕ → ℕ) (C N : ℕ) :=
  (cells N).filter (fun p => C*N < a p.1 p.2)

def high (a : ℕ → ℕ → ℕ) (C N R U : ℕ) :=
  (inner R).filter (fun i => U < val a (x i) ∧ val a i ≤ C*N ∧
    val a (v i) ≤ C*N ∧ val a (y i) ≤ C*N)

theorem inc (hr : before R ≤ N) : area R ⊆ cells N := by
  rintro ⟨r,c⟩ hi
  obtain ⟨hd,hs⟩ := mem_cells.mp hi
  exact mem_cells.mpr ⟨hd,hs.trans_le hr⟩

theorem sub_vals (a : ℕ → ℕ → ℕ) (hr : before R ≤ N) : vals a (before R) ⊆ vals a N :=
  image_mono (val a) (inc hr)

theorem count_high (h : Greedy a) (hr : before R ≤ N) (hu : N < before (R+1)) (C U : ℕ) :
    N ≤ (Icc 1 U ∩ vals a N).card + (high a C N R U).card + 4*R + 3*(tail a C N).card := by
  let low := (inner R).filter (fun i => val a (x i) ≤ U)
  let cut (f : Pt → Pt) := (inner R).filter (fun i => C*N < val a (f i))
  have bound (f : Pt → Pt) (hf : Set.InjOn f (↑(inner R) : Set Pt))
      (hg : ∀ i ∈ inner R, f i ∈ area R) : (cut f).card ≤ (tail a C N).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨inc hr (hg i hi),hv⟩
    · exact hf.mono (filter_subset _ _)
  have b₁ := bound id (Set.injOn_id _) (fun _ hi => (inside hi).1)
  have b₂ := bound v (injV R) (fun _ hi => (inside hi).2.1)
  have b₃ := bound y injY.injOn (fun _ hi => (inside hi).2.2.1)
  have hlow : low.card ≤ (Icc 1 U ∩ vals a N).card := by
    apply card_le_card_of_injOn (val a ∘ x)
    · intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      have hx := (inside hi).2.2.2
      exact mem_inter.mpr ⟨mem_Icc.mpr ⟨(pos h hx).le,hv⟩,mem_image.mpr ⟨x i,inc hr hx,rfl⟩⟩
    · intro i hi j hj he
      have hi' := (mem_filter.mp hi).1
      have hj' := (mem_filter.mp hj).1
      exact injX R hi' hj' (val_inj h R (inside hi').2.2.2 (inside hj').2.2.2 he)
  have hs : inner R ⊆ low ∪ high a C N R U ∪ cut id ∪ cut v ∪ cut y := by
    intro i hi
    simp only [low,high,cut,mem_union,mem_filter,id_eq,hi,true_and]
    omega
  have hcov := card_le_card hs
  have c₁ := card_union_le low (high a C N R U)
  have c₂ := card_union_le (low ∪ high a C N R U) (cut id)
  have c₃ := card_union_le (low ∪ high a C N R U ∪ cut id) (cut v)
  have c₄ := card_union_le (low ∪ high a C N R U ∪ cut id ∪ cut v) (cut y)
  have hbd := count_boundary R
  have he := card_sdiff_add_card_eq_card (show inner R ⊆ area R from filter_subset _ _)
  rw [acard] at he
  rw [before_succ] at hu
  omega

theorem no_match (h : Greedy a) (hr : before R ≤ N) (C K T U : ℕ) (A : Finset ℕ)
    (g : ∀ (a : ℕ → ℕ → ℕ) (A : Finset ℕ) (B : Finset Pt),
      Fits A id C T → Fits B (val a) C N → Fits B (val a ∘ v) C N →
      Fits B (val a ∘ y) C N → T < K*A.card → N < K*B.card →
      ∃ w ∈ A, ∃ i ∈ B, meets (val a) i w)
    (hg : Fits A id C T) (hmiss : ∀ d ∈ A, ∃ w, 0 < w ∧ d ∣ w ∧ w ≤ U ∧ w ∉ vals a N)
    (ha : T < K*A.card) (hb : N < K*(high a C N R U).card) : False := by
  have fit (f : Pt → Pt) (hf : Set.InjOn f (↑(inner R) : Set Pt))
      (hi : ∀ i ∈ inner R, f i ∈ area R)
      (hj : ∀ i ∈ high a C N R U, val a (f i) ≤ C*N) :
      Fits (high a C N R U) (val a ∘ f) C N := by
    constructor
    · intro i hi' j hj' he
      have bi := (mem_filter.mp hi').1
      have bj := (mem_filter.mp hj').1
      exact hf bi bj (val_inj h R (hi i bi) (hi j bj) he)
    · intro i h'
      exact mem_Icc.mpr ⟨(pos h (hi i (mem_filter.mp h').1)).le,hj i h'⟩
  obtain ⟨w,hw,i,hi,hm⟩ := g a _ _ hg
    (fit id (Set.injOn_id _) (fun _ hi => (inside hi).1) (fun _ hi => (mem_filter.mp hi).2.2.1))
    (fit v (injV R) (fun _ hi => (inside hi).2.1) (fun _ hi => (mem_filter.mp hi).2.2.2.1))
    (fit y injY.injOn (fun _ hi => (inside hi).2.2.1) (fun _ hi => (mem_filter.mp hi).2.2.2.2)) ha hb
  obtain ⟨u,hpos,hdiv,hu',hnot⟩ := hmiss w hw
  obtain ⟨hi,hl,_⟩ := mem_filter.mp hi
  exact hnot (sub_vals a hr (force h hi hm u hpos hdiv (hu'.trans_lt hl)))

end
end Triangle.Density

namespace Triangle
open Finset Mesh Exact Density
open scoped Classical

/-- The first N values already contain all but o(N) integers in [1,N].
The conclusion is uniform in all sufficiently large prefix lengths. -/
theorem prefix_density {a : ℕ → ℕ → ℕ} (h : Greedy a) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, K * (gaps a N).card ≤ N := by
  by_cases hk : K = 0
  · exact ⟨0,fun N _ => by simp [hk]⟩
  have hk' : 0 < K := by omega
  obtain ⟨C,N₁,ht⟩ := tight h (uniform_rough h) (12*K)
  obtain ⟨N₂,hm⟩ := cover_two_scales (4*K) (C+1) (by positivity)
  refine ⟨max (before (32*K)) (max N₁ N₂),?_⟩
  intro N hn
  obtain ⟨R,c,hc,hs⟩ := slot_covered N
  have hr : before R ≤ N := by unfold slot at hs; omega
  have hu : N < before (R+1) := hs ▸ slot_bound hc
  have hR : 32*K ≤ R := by
    by_contra! hh
    have hh' := before_mono (show R+1 ≤ 32*K from hh)
    omega
  have hb : 4*K*(4*R) ≤ N := by
    have hh := Nat.mul_le_mul_right R hR
    have hh' := Mesh.size R
    nlinarith only [hh,hh',hr,Nat.zero_le R]
  have hs' : tail a (C+1) N ⊆ tail a C N := by
    intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    rw [Nat.add_mul,one_mul] at hv
    exact mem_filter.mpr ⟨hi,by omega⟩
  have ht' : 12*K*(tail a (C+1) N).card ≤ N :=
    (Nat.mul_le_mul_left _ (card_le_card hs')).trans (ht N (by omega))
  by_contra! hf
  have hg : N < 4*K*(gaps a N).card := by linarith only [hf,Nat.zero_le N]
  have fit : Fits (gaps a N) id (C+1) N := by
    refine ⟨Set.injOn_id _,?_⟩
    intro t ht
    have hv := mem_Icc.mp (mem_sdiff.mp ht).1
    exact mem_Icc.mpr ⟨hv.1,hv.2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
  have miss (w : ℕ) (hw : w ∈ gaps a N) : ∃ u, 0 < u ∧ w ∣ u ∧ u ≤ N ∧ u ∉ vals a N := by
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hw
    obtain ⟨hp,hl⟩ := mem_Icc.mp hi
    exact ⟨w,hp,dvd_refl _,hl,ho⟩
  apply no_match h hr (C+1) (4*K) N N _ (hm N (by omega) N (by omega)) fit miss hg
  have hh : (Icc 1 N ∩ vals a N).card + (gaps a N).card = N := by
    rw [gaps,card_inter_add_card_sdiff,Nat.card_Icc,Nat.add_sub_cancel]
  have hi := count_high h hr hu (C+1) N
  have hd : (gaps a N).card ≤ (high a (C+1) N R N).card + 4*R + 3*(tail a (C+1) N).card := by omega
  have he := Nat.mul_le_mul_left (4*K) hd
  linarith only [he,ht',hb,hf,Nat.zero_le N]

/-- Integers absent from the entire triangle have natural density zero. -/
theorem density_one {a : ℕ → ℕ → ℕ} (h : Greedy a) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, K * ((Icc 1 N).filter (fun w =>
      ¬ ∃ r c : ℕ, c ≤ r ∧ a r c = w)).card ≤ N := by
  obtain ⟨N₀,hn⟩ := prefix_density h K
  refine ⟨N₀,?_⟩
  intro N hN
  refine le_trans (Nat.mul_le_mul_left K (card_le_card ?_)) (hn N hN)
  intro w hw
  obtain ⟨hw,hg⟩ := mem_filter.mp hw
  apply mem_sdiff.mpr
  refine ⟨hw,?_⟩
  intro hp
  obtain ⟨⟨r,c⟩,hi,he⟩ := mem_image.mp hp
  exact hg ⟨r,c,(mem_cells.mp hi).1,he⟩

end Triangle

namespace Triangle.Density
open Finset Mesh Exact
open scoped Classical
noncomputable section
variable {a : ℕ → ℕ → ℕ} {C N R : ℕ}

def missedStep (a : ℕ → ℕ → ℕ) (N T : ℕ) :=
  (Icc 1 T).filter (fun d => ∃ w : ℕ, 0 < w ∧ d ∣ w ∧ w ≤ N/2 ∧ w ∉ vals a N)

/-- All but o(T) steps up to T have every multiple up to N/2 already
in the first N entries. Both cutoffs may grow independently. -/
theorem uniform_steps (h : Greedy a) (K : ℕ) :
    ∃ L : ℕ, ∀ T ≥ L, ∀ N ≥ L, K * (missedStep a N T).card ≤ T := by
  obtain ⟨c₀,L₁,ht⟩ := tight h (uniform_rough h) 48
  let C := c₀+1
  have hc : 1 ≤ C := Nat.succ_pos _
  obtain ⟨L₂,g⟩ := cover_two_scales (max 4 K) C (by omega)
  refine ⟨max (before 64) (max L₁ L₂),?_⟩
  intro T hT₀ N hn
  have hT : L₂ ≤ T := by omega
  obtain ⟨R,c,hc',hs⟩ := slot_covered N
  have hr : before R ≤ N := by unfold slot at hs; omega
  have hu : N < before (R+1) := hs ▸ slot_bound hc'
  have hR : 64 ≤ R := by
    by_contra! hh
    have hh' := before_mono (show R+1 ≤ 64 from hh)
    omega
  have hbound : 32*R ≤ N := by nlinarith [Mesh.size R]
  have hs' : tail a C N ⊆ tail a c₀ N := by
    intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    unfold C at hv
    rw [Nat.add_mul,one_mul] at hv
    exact mem_filter.mpr ⟨hi,by omega⟩
  have ht' : 48*(tail a C N).card ≤ N :=
    (Nat.mul_le_mul_left _ (card_le_card hs')).trans (ht N (by omega))
  have hb : N < max 4 K * (high a C N R (N/2)).card := by
    have he := count_high h hr hu C (N/2)
    have hu' := card_le_card (show (Icc 1 (N/2) ∩ vals a N) ⊆ Icc 1 (N/2) from inter_subset_left)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hu'
    have hpos : 0 < N := by omega
    exact lt_of_lt_of_le (by omega : N < 4*(high a C N R (N/2)).card)
      (Nat.mul_le_mul_right _ (le_max_left _ _))
  by_contra! hf
  have ha := hf.trans_le (Nat.mul_le_mul_right _ (le_max_right 4 K))
  have hg : Fits (missedStep a N T) id C T := by
    refine ⟨Set.injOn_id _,?_⟩
    intro t ht
    have hv := mem_Icc.mp (mem_filter.mp ht).1
    exact mem_Icc.mpr ⟨hv.1,hv.2.trans (Nat.le_mul_of_pos_left _ hc)⟩
  exact no_match h hr C (max 4 K) T (N/2) _ (g T hT N (by omega)) hg
    (fun _ hd => (mem_filter.mp hd).2) ha hb

end
end Triangle.Density

namespace Triangle
open Finset Mesh Exact Density
open scoped Classical

/-- For a density-one set of steps d, every positive multiple of d occurs. -/
theorem density_one_steps {a : ℕ → ℕ → ℕ} (h : Greedy a) (K : ℕ) :
    ∃ L : ℕ, ∀ T ≥ L,
      K * ((Icc 1 T).filter (fun d => ¬ ∀ w : ℕ, 0 < w → d ∣ w →
        ∃ r c : ℕ, c ≤ r ∧ a r c = w)).card ≤ T := by
  obtain ⟨L,hL⟩ := uniform_steps h K
  refine ⟨L,?_⟩
  intro T ht
  let S := (Icc 1 T).filter (fun d => ¬ ∀ w : ℕ, 0 < w → d ∣ w →
        ∃ r c : ℕ, c ≤ r ∧ a r c = w)
  have gap (d : ℕ) (hd : d ∈ S) :
      ∃ w : ℕ, 0 < w ∧ d ∣ w ∧ ¬ ∃ r c : ℕ, c ≤ r ∧ a r c = w := by
    have he := (mem_filter.mp hd).2
    by_contra! hf
    exact he hf
  choose! w hw using gap
  let N := L + 2*S.sup w
  have hs : S ⊆ missedStep a N T := by
    intro d hd
    have hu := le_sup (f := w) hd
    obtain ⟨hp,hdiv,hg⟩ := hw d hd
    refine mem_filter.mpr ⟨(mem_filter.mp hd).1,w d,hp,hdiv,by unfold N; omega,?_⟩
    intro hh
    obtain ⟨⟨r,c⟩,hi,he⟩ := mem_image.mp hh
    exact hg ⟨r,c,(mem_cells.mp hi).1,he⟩
  exact (Nat.mul_le_mul_left K (card_le_card hs)).trans (hL T ht N (Nat.le_add_right _ _))

end Triangle

namespace Triangle
open Finset Mesh Exact Density
open scoped Classical

theorem few_coprime {a : ℕ → ℕ → ℕ} (h : Greedy a) {m : ℕ} (hm : 0 < m) (L : ℕ) :
    coprimeCount a m (L*m) ≤ (L+1)*m.totient + (gaps a (L*m)).card := by
  let N := L*m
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
  let R := (range m).filter (fun r => Nat.Coprime m r)
  let S := (V ∩ I).filter (fun w => Nat.Coprime m w)
  have hS : S.card ≤ (L+1)*m.totient := by
    rw [show (L+1)*m.totient = (range (L+1) ×ˢ R).card by rw [card_product,card_range];rfl]
    apply card_le_card_of_injOn (fun w => (w/m,w%m))
    · intro w hw
      obtain ⟨hi,hc⟩ := mem_filter.mp hw
      have hw' : w ≤ L*m := (mem_Icc.mp (mem_inter.mp hi).2).2
      have hq : w / m < L+1 := by rw [Nat.div_lt_iff_lt_mul hm,add_mul,one_mul];omega
      refine mem_product.mpr ⟨mem_range.mpr hq,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),?_⟩⟩
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
      exact hc
    · intro w _ u _ he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      rw [← Nat.div_add_mod w m,h₁,h₂,Nat.div_add_mod]
  have hsub : (cells N).filter (fun p => Nat.Coprime m (val a p)) ⊆ cells N := filter_subset _ _
  have hv : Set.InjOn (val a) (↑(cells N) : Set Pt) := by
    obtain ⟨r,c,hc,hs⟩ := slot_covered N
    have hr : N < before (r+1) := hs ▸ slot_bound hc
    apply (val_inj h (r+1)).mono
    rintro ⟨i,j⟩ hij
    obtain ⟨hj,hi⟩ := mem_cells.mp hij
    exact mem_cells.mpr ⟨hj,hi.trans hr⟩
  have hcard : coprimeCount a m N ≤ (S ∪ (V \ I)).card := by
    apply card_le_card_of_injOn (val a)
    · intro i hi
      have hiV : val a i ∈ V := mem_image.mpr ⟨i,hsub hi,rfl⟩
      by_cases hg : val a i ∈ I
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hiV,hg⟩,(mem_filter.mp hi).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hiV,hg⟩)
    · exact hv.mono hsub
  exact hcard.trans ((card_union_le _ _).trans (Nat.add_le_add hS tail_size))

theorem multiples_of_small_totient {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {m : ℕ} (hm : 0 < m) (hc : 3 * m.totient < m) :
    ∀ w : ℕ, 0 < w → m ∣ w → ∃ r c : ℕ, c ≤ r ∧ a r c = w := by
  apply all_multiples h
  intro w
  obtain ⟨N₀,hN⟩ := prefix_density h (6*m)
  let L := N₀ + 2*(w + 3*m.totient) + 1
  have hL : 2*(w + 3*m.totient) < L := by unfold L; omega
  have hLL : N₀ ≤ L*m := (by unfold L; omega : N₀ ≤ L).trans (Nat.le_mul_of_pos_right _ hm)
  have ht : 6*(gaps a (L*m)).card ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ hm
    rw [show 6 * (gaps a (L*m)).card * m = 6*m*(gaps a (L*m)).card by ring]
    exact hN _ hLL
  refine ⟨L*m,?_⟩
  have hp := Nat.mul_le_mul_left L (show 3*m.totient+1 ≤ m from hc)
  linarith only [hL,ht,hp,few_coprime h hm L]

end Triangle

namespace Triangle

/-- A multiple of six occurs whenever it has a prime factor larger than three. -/
theorem six_with_large_prime {a : ℕ → ℕ → ℕ} (h : Greedy a)
    {p n : ℕ} (hp : p.Prime) (hl : 3 < p)
    (hn : 0 < n) (hs : 6 ∣ n) (hd : p ∣ n) :
    ∃ r c : ℕ, c ≤ r ∧ a r c = n := by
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
  exact multiples_of_small_totient h (by positivity) ht n hn
    (hco.mul_dvd_of_dvd_of_dvd hs hd)

end Triangle

import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic


open Finset
namespace AffineGoldbachMask

def P (D : ℕ) : ℕ := if D < 59 then 32589158477190044730 else 1922760350154212639070
def key (D n : ℕ) := Nat.gcd n (P D)
def cut (m : ℕ) := Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))
def icut (m : ℕ) : ℕ := if m < 25200 then 59 else if m < 25313 then 60 else 58

lemma cut_eq (m : ℕ) (hm : 25000 < m) (hM : m ≤ 26000) : cut m = icut m := by
  have h14 : m < 25313 → Nat.sqrt (Nat.sqrt (2*m)) = 14 := by
    intro h
    apply Nat.le_antisymm
    · have hlt : Nat.sqrt (Nat.sqrt (2*m)) < 15 :=
        Nat.sqrt_lt.mpr (Nat.sqrt_lt.mpr (by omega))
      omega
    · exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  have h15 : 25313 ≤ m → Nat.sqrt (Nat.sqrt (2*m)) = 15 := by
    intro h
    apply Nat.le_antisymm
    · have hlt : Nat.sqrt (Nat.sqrt (2*m)) < 16 :=
        Nat.sqrt_lt.mpr (Nat.sqrt_lt.mpr (by omega))
      omega
    · exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  unfold cut icut
  by_cases h : m < 25200
  · rw [if_pos h, h14 (by omega)]
    exact ((Nat.eq_sqrt).mpr (by omega)).symm
  · rw [if_neg h]
    by_cases h' : m < 25313
    · rw [if_pos h', h14 h']
      exact ((Nat.eq_sqrt).mpr (by omega)).symm
    · rw [if_neg h', h15 (by omega)]
      exact ((Nat.eq_sqrt).mpr (by omega)).symm
def pset (D n : ℕ) := (Icc 2 D).filter (fun p => p.Prime ∧ Nat.Coprime p n)
def kset (D n p : ℕ) := (Icc 1 (D/p)).filter (fun k => Nat.Coprime k (n*p) ∧ Squarefree k)
def inner (D n p : ℕ) : ℚ :=
  ∑ k ∈ kset D n p, ((-1 : ℚ)^ArithmeticFunction.cardFactors k / (Nat.totient k : ℚ))
def lower (p : ℕ) : ℚ := (2/3 : ℚ) * (Nat.log2 p : ℚ) + 1 - (2:ℚ)^Nat.log2 p / (p:ℚ)
def mass (D n : ℕ) : ℚ := ∑ p ∈ pset D n, (lower p / ((p-1 : ℕ):ℚ)) * inner D n p

lemma prime_dvd_small : ∀ p : Fin 59, p.val.Prime → p.val ∣ 32589158477190044730 := by decide +kernel
lemma prime_dvd_big : ∀ p : Fin 61, p.val.Prime → p.val ∣ 1922760350154212639070 := by decide +kernel

lemma key_coprime {a n D : ℕ} (ha : 0 < a) (hA : a ≤ D) (hD : D ≤ 60) :
    a.Coprime (key D n) ↔ a.Coprime n := by
  constructor
  · intro h
    apply Nat.coprime_of_dvd
    intro q hq hqa hqn
    have hqle : q ≤ D := (Nat.le_of_dvd ha hqa).trans hA
    have hqP : q ∣ P D := by
      unfold P
      split
      · exact prime_dvd_small ⟨q, by omega⟩ hq
      · exact prime_dvd_big ⟨q, by omega⟩ hq
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,Nat.dvd_gcd hqn hqP⟩) h
  · intro h
    exact h.of_dvd_right (Nat.gcd_dvd_left n (P D))

lemma key_pSet {D n : ℕ} (hD : D ≤ 60) :
    pset D n = pset D (key D n) := by
  ext p
  simp only [pset, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hp,hcop⟩
    exact ⟨⟨hlo,hhi⟩,hp,(key_coprime (by omega) hhi hD).2 hcop⟩
  · rintro ⟨⟨hlo,hhi⟩,hp,hcop⟩
    exact ⟨⟨hlo,hhi⟩,hp,(key_coprime (by omega) hhi hD).1 hcop⟩

lemma key_kSet {D n p : ℕ} (hD : D ≤ 60) :
    kset D n p = kset D (key D n) p := by
  ext k
  simp only [kset, mem_filter, mem_Icc]
  have hkc (hl : 1 ≤ k) (hh : k ≤ D/p) :
      k.Coprime (n*p) ↔ k.Coprime (key D n*p) := by
    have hK : k ≤ D := hh.trans (Nat.div_le_self _ _)
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, key_coprime (by omega) hK hD]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hc,hs⟩
    exact ⟨⟨hlo,hhi⟩,(hkc hlo hhi).1 hc,hs⟩
  · rintro ⟨⟨hlo,hhi⟩,hc,hs⟩
    exact ⟨⟨hlo,hhi⟩,(hkc hlo hhi).2 hc,hs⟩

lemma log_lower (p : ℕ) (hp : 0 < p) : (lower p : ℝ) ≤ Real.log (p : ℝ) := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hb : (0:ℝ) < (2:ℝ)^Nat.log2 p := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hb hpR)
  rw [Real.log_div hb.ne' hpR.ne', Real.log_pow] at h
  have log_step (a b : ℝ) (ha : 0 < a) (hb' : 0 < b) :
      1 - a/b ≤ Real.log b - Real.log a := by
    have H := Real.log_le_sub_one_of_pos (div_pos ha hb')
    rw [Real.log_div ha.ne' hb'.ne'] at H
    linarith
  have hl0 := log_step 10 11 (by norm_num) (by norm_num)
  have hl1 := log_step 11 12 (by norm_num) (by norm_num)
  have hl2 := log_step 12 13 (by norm_num) (by norm_num)
  have hl3 := log_step 13 14 (by norm_num) (by norm_num)
  have hl4 := log_step 14 15 (by norm_num) (by norm_num)
  have hl5 := log_step 15 16 (by norm_num) (by norm_num)
  have hl6 := log_step 16 17 (by norm_num) (by norm_num)
  have hl7 := log_step 17 18 (by norm_num) (by norm_num)
  have hl8 := log_step 18 19 (by norm_num) (by norm_num)
  have hl9 := log_step 19 20 (by norm_num) (by norm_num)
  have helog : Real.log 20 - Real.log 10 = Real.log 2 := by
    rw [← Real.log_div (by norm_num : (20:ℝ) ≠ 0) (by norm_num : (10:ℝ) ≠ 0)]
    norm_num
  have htwo : (2/3:ℝ) ≤ Real.log 2 := by
    norm_num at hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9
    linarith
  have hh := mul_le_mul_of_nonneg_left htwo (show (0:ℝ) ≤ (Nat.log2 p : ℝ) by positivity)
  unfold lower
  push_cast
  linarith

lemma cast_inner (D n p : ℕ) :
    (inner D n p : ℝ) = ∑ k ∈ kset D n p, ((-1 : ℝ)^ArithmeticFunction.cardFactors k / (Nat.totient k : ℝ)) := by
  unfold inner
  push_cast
  rfl

lemma eval_bound (D n : ℕ) (hm : (1:ℚ) < mass D n)
    (hpos : ∀ p ∈ pset D n, 0 ≤ inner D n p) :
    (1:ℝ) < ∑ p ∈ pset D n, (Real.log (p:ℝ) / ((p-1 : ℕ):ℝ)) *
      ∑ k ∈ kset D n p, ((-1:ℝ)^ArithmeticFunction.cardFactors k / (Nat.totient k:ℝ)) := by
  have h : (1:ℝ) < (mass D n : ℝ) := by exact_mod_cast hm
  apply h.trans_le
  unfold mass
  push_cast
  apply sum_le_sum
  intro p hp
  rw [← cast_inner]
  have hp2 : 2 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
  apply mul_le_mul_of_nonneg_right _ (by exact_mod_cast hpos p hp)
  exact div_le_div_of_nonneg_right (log_lower p (by omega)) (by positivity)

theorem exact_finite_gate (certificate : ∀ m : ℕ, 25000 < m → m ≤ 26000 →
    cut m ≤ 60 ∧ (1:ℚ) < mass (cut m) (key (cut m) (2*m)) ∧
    ∀ p ∈ pset (cut m) (key (cut m) (2*m)), 0 ≤ inner (cut m) (key (cut m) (2*m)) p) :
  ∀ m : ℕ, 25000 < m → m ≤ 26000 → let D := Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))
    58 ≤ D →
      (1 : ℝ) <
        ∑ p ∈ (Finset.Icc 2 D).filter (fun p => p.Prime ∧ Nat.Coprime p (2 * m)),
          (Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) *
            ∑ k ∈ (Finset.Icc 1 (D / p)).filter (fun k => Nat.Coprime k (2 * m * p) ∧ Squarefree k),
              ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k / (Nat.totient k : ℝ)) := by
  intro m hm hM D h58
  obtain ⟨hD,hv1,hv2⟩ := certificate m hm hM
  change (1:ℝ) < ∑ p ∈ pset (cut m) (2*m), (Real.log (p:ℝ) / ((p-1:ℕ):ℝ)) *
    ∑ k ∈ kset (cut m) (2*m) p, ((-1:ℝ)^ArithmeticFunction.cardFactors k / (Nat.totient k:ℝ))
  rw [key_pSet hD]
  refine lt_of_lt_of_eq (eval_bound _ _ hv1 hv2) ?_
  apply sum_congr rfl
  intro p hp
  rw [key_kSet (n := 2*m) (p := p) hD]

end AffineGoldbachMask

open Finset
namespace AffineGoldbachMask
def IL : ℕ := 265252859812191058636308480000000
def IB : ℕ := 8320987112741390144276341183223364380754172606361245952449277696409600000000000000
def IW : ℕ := 2207165628115040395400231588388077023356424384999308852368335666586939721538267993457094033408000000000000000000000000
def logWeight (p : ℕ) : ℕ :=
  1000 * (2 * Nat.log2 p * p + 3 * (p - 2^Nat.log2 p)) / (3*p)
def iInner (D n p : ℕ) : ℤ :=
  ∑ k ∈ kset D n p, (-1 : ℤ)^ArithmeticFunction.cardFactors k * (IL / Nat.totient k : ℕ)
def iMass (D n : ℕ) : ℤ :=
  ∑ p ∈ pset D n, (logWeight p : ℤ) * (IB / (p-1) : ℕ) * iInner D n p

private lemma totient_div : ∀ k : Fin 31, 0 < k.val → Nat.totient k.val ∣ IL := by
  intro k hk
  change Nat.totient k.val ∣ Nat.factorial 30
  exact Nat.dvd_factorial (Nat.totient_pos.mpr hk) ((Nat.totient_le _).trans (by omega))
private lemma p_div : ∀ p : Fin 61, p.val.Prime → 2 ≤ p.val → p.val-1 ∣ IB := by
  intro p _ hp
  change p.val-1 ∣ Nat.factorial 60
  exact Nat.dvd_factorial (by omega) (by omega)
private lemma log_weight_le : ∀ p : Fin 61, 2 ≤ p.val →
    (logWeight p.val : ℚ) ≤ 1000 * lower p.val := by
  intro p hp
  have hpow : 2 ^ Nat.log2 p.val ≤ p.val := Nat.log2_self_le (by omega)
  have hd : (0:ℚ) < 3 * (p.val:ℚ) := by positivity
  have hn : logWeight p.val * (3*p.val) ≤
      1000 * (2*Nat.log2 p.val*p.val + 3*(p.val-2^Nat.log2 p.val)) :=
    Nat.div_mul_le_self _ _
  have hq : (logWeight p.val:ℚ) * (3*(p.val:ℚ)) ≤
      ((1000 * (2*Nat.log2 p.val*p.val + 3*(p.val-2^Nat.log2 p.val)):ℕ):ℚ) := by
    exact_mod_cast hn
  push_cast [Nat.cast_sub hpow] at hq
  calc
    _ ≤ (1000*(2*(Nat.log2 p.val:ℚ)*(p.val:ℚ)+3*((p.val:ℚ)-(2:ℚ)^Nat.log2 p.val)))/(3*(p.val:ℚ)) := (le_div_iff₀ hd).2 hq
    _ = _ := by unfold lower; field_simp; ring

lemma int_inner_eq (D n p : ℕ) (hD : D ≤ 60) (hp : 2 ≤ p) :
    (iInner D n p : ℚ) = (IL : ℚ) * inner D n p := by
  unfold iInner inner
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk1 := (mem_Icc.mp (mem_filter.mp hk).1).1
  have hkD := (mem_Icc.mp (mem_filter.mp hk).1).2
  have hkp : k*p ≤ D := (Nat.le_div_iff_mul_le (by omega)).mp hkD
  have hk30 : k ≤ 30 := by
    have h := Nat.mul_le_mul_left k hp
    omega
  have hphi : (0 : ℚ) < (Nat.totient k : ℚ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < k)
  have hd : Nat.totient k ∣ IL := totient_div ⟨k, by omega⟩ (show 0 < k from hk1)
  have hc : (↑(IL / Nat.totient k) : ℚ) * (Nat.totient k : ℚ) = (IL : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have he : (↑(IL / Nat.totient k) : ℚ) = (IL : ℚ) / (Nat.totient k : ℚ) := (eq_div_iff hphi.ne').mpr hc
  simp only [← Int.natCast_ediv, Int.cast_natCast]
  rw [he]
  ring

lemma iInner_nonneg (D n p : ℕ) (hD : D ≤ 60) (hp : 2 ≤ p) (h : 0 ≤ iInner D n p) :
    0 ≤ inner D n p := by
  have h' : (0:ℚ) ≤ (iInner D n p : ℚ) := by exact_mod_cast h
  rw [int_inner_eq _ _ _ hD hp] at h'
  exact nonneg_of_mul_nonneg_right h' (by norm_num [IL])

lemma scaled_bound (D n : ℕ) (hD : D ≤ 60)
    (h : (IW : ℤ) < iMass D n) (hn : ∀ p ∈ pset D n, 0 ≤ iInner D n p) :
    (1 : ℚ) < mass D n ∧ ∀ p ∈ pset D n, 0 ≤ inner D n p := by
  have pos (p : ℕ) (hp : p ∈ pset D n) : 0 ≤ inner D n p :=
    iInner_nonneg _ _ _ hD (mem_Icc.mp (mem_filter.mp hp).1).1 (hn p hp)
  refine ⟨?_,pos⟩
  have hs : (IW : ℚ) < (iMass D n : ℚ) := by exact_mod_cast h
  have hle : (iMass D n : ℚ) ≤ (IW : ℚ) * mass D n := by
    unfold iMass mass
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp2 := (mem_Icc.mp (mem_filter.mp hp).1).1
    have hp60 := (mem_Icc.mp (mem_filter.mp hp).1).2.trans hD
    have hpp := (mem_filter.mp hp).2.1
    have hp' : (0 : ℚ) < ((p-1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p-1)
    have hd := p_div ⟨p,by omega⟩ hpp hp2
    have hc : (↑(IB / (p-1)) : ℚ) * ((p-1 : ℕ) : ℚ) = (IB : ℚ) := by exact_mod_cast Nat.div_mul_cancel hd
    have he : (↑(IB / (p-1)) : ℚ) = (IB : ℚ) / ((p-1:ℕ):ℚ) := (eq_div_iff hp'.ne').mpr hc
    simp only [← Int.natCast_ediv, Int.cast_natCast]
    rw [he, int_inner_eq _ _ _ hD hp2]
    have hw := log_weight_le ⟨p,by omega⟩ hp2
    have hb : (0:ℚ) ≤ (IB:ℚ)/((p-1:ℕ):ℚ) := by positivity
    have ha : (0:ℚ) ≤ (IL:ℚ)*inner D n p := mul_nonneg (by positivity) (pos p hp)
    calc
      _ ≤ (1000 * lower p) * ((IB:ℚ)/((p-1:ℕ):ℚ)) * ((IL:ℚ)*inner D n p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hb) ha
      _ = _ := by norm_num [IL, IB, IW]; ring
  have hpos : (0:ℚ) < IW := by norm_num [IW]
  have hh := hs.trans_le hle
  exact (lt_of_mul_lt_mul_left (by simpa only [mul_one] using hh) hpos.le)
end AffineGoldbachMask

namespace AffineGoldbachMask
def packedKeys : ℕ → ℕ
  | 0 => 407304369156685721062205374008154086958446227014842043308651728695132206
  | 1 => 407209166846373202932060419741501148554859016748549345883595046288818242
  | 2 => 407210430594601365739522242773780600050786577160119087641180755474448462
  | 3 => 407225174339338167137548964842277493970496348443563166201935256419500058
  | 4 => 407240339283602322402516110680228976964436608030720140151754741155299610
  | 5 => 407251713073798223226896502965968622899199094816781569428773421721518190
  | 6 => 414105437363816440690047821741484952877557685150397793483553120297091762
  | 7 => 414107122360684004839615302126909086987971628000645140707898428946645174
  | 8 => 414116811091417080523336715159959547040631553668428686576554776129712454
  | 9 => 414138294800775486231834071234276563543616574450190811984394602145382518
  | 10 => 400304893732098707256346892957105486813528190888882495263500873729050382
  | 11 => 400305735090083487083243438495263902346214244440813454070947438755708934
  | 12 => 400376505109020973539496702575779345094789535742908454621994653153150430
  | 13 => 400355863749605229084934770960711128139041540537431108616897154948661638
  | 14 => 400313317654702381643759611667176366022424806321415747568868441827442726
  | 15 => 400321321329060966679128479415173894056893996613233653808580835220783198
  | 16 => 400323427558121921911080341248625132172439949033287914821050597872637466
  | 17 => 400469601016221063086729118182688595610527407088404320516389441136886406
  | 18 => 400344490016204549295466812423315930129488707971228167708167956399259830
  | 19 => 403009312564366391304867848415356087711957255075549272958837747816739346
  | 20 => 400382402443314355314750074236666343882760395240631083628286262279536950
  | 21 => 400349966260744515240354037797241163337063460895350116330150081983022346
  | 22 => 400605243270713708890446778355823908503919188445382293268747599543403186
  | 23 => 3801746
  | _ => 0

def packedIndex : ℕ → ℕ
  | 0 => 107104486952657354964784087755819959804201388015717753946368
  | 1 => 25723712527049862601262930947547757720548891477873111929618
  | 2 => 207340997474214796111256218488475843693669903021037058524442
  | 3 => 69591390636742812129413670498069117735549334077332382880773
  | 4 => 25161965722519337560155167659670021264266154999474219264257
  | 5 => 69073119808403868632426123298085674803599096955071587484934
  | 6 => 365248974342346143528382920772746554543704848899405630472462
  | 7 => 401861338547325028283922595817633753358667609612936133543425
  | 8 => 428542384588113120793276603185969750618302695287564957598273
  | 9 => 428688546364995310966932871942462843573530280396167062766914
  | 10 => 591672230783766079539746167456193280534623151859695351913049
  | 11 => 667071403133645261521966628444255552060651152178234056598082
  | 12 => 699662894147818836340958874367126379901412827056052476462402
  | 13 => 818780233530716375665556993935920270164037867785859900668023
  | 14 => 856393797699012447610980708148719970266217636243229320835184
  | 15 => 699616247321139012896520542811083216865563890619641437912694
  | 16 => 724672754822694593260256869423928918400462047997124617926254
  | 17 => 700250892031211183696302125113861274112201255638071638464112
  | 18 => 700447721930107058457206623497574361018168809410431038814084
  | 19 => 1058663860591603163746168554216218243210025425329096179609726
  | 20 => 699466255153452534434571403318577931771074141792687306475890
  | 21 => 788399843998903019224020150236163999413429913248034911710832
  | 22 => 1139598973004907439188147315675321878624450394633426531610766
  | 23 => 701305265799745853416267199258961790171766268121651204223110
  | 24 => 1189132973223989828353294290837229854476322125527150901628528
  | 25 => 837758842738984888937055785333048790516827051606984282829422
  | 26 => 1176918305113267672964516813247229886582271954657063763624304
  | 27 => 700005501939731704582828141182249016862531515248364708064882
  | 28 => 1063591121094016203074135897793910429477049372889339445407895
  | 29 => 699468648851918070580495151103526056801487526859247847372428
  | 30 => 699565673842934177820088010606106784188956998707401983314548
  | 31 => 1320948365229990627061565321768253440652304768587686778794094
  | 32 => 699475928249308204688466961048838689707946788943441529966448
  | 33 => 1364887886563508543163268561383385946461238196581861757841074
  | 34 => 1383645863616049506791488180352619479926752727826066096293495
  | 35 => 1402503797074692621838745083260325146051368316019656889823344
  | 36 => 762286122272635252333144271100574069192159156290840209419888
  | 37 => 725899331173181542116986368495839895145500239216508180526193
  | 38 => 702386828293208120772072405190328136331726454980165190316144
  | 39 => 1176575696530648897085377613932802785162379715745748170864493
  | _ => 0

def shape (j : ℕ) : ℕ × ℕ :=
  let z := packedKeys (j/10) / 16777216^(j%10) % 16777216
  (z/65536,z%65536)
def address (i : ℕ) : ℕ := packedIndex (i/25) / 256^(i%25) % 256
def matchInput (i : ℕ) : Prop :=
  shape (address i) = (icut (25001+i),key (icut (25001+i)) (2*(25001+i))) ∧
  address i < 231 ∧ icut (25001+i) ≤ 60
instance (i : ℕ) : Decidable (matchInput i) := by unfold matchInput; infer_instance
end AffineGoldbachMask

namespace AffineGoldbachMask
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock0 : ∀ i : Fin 25, matchInput (0+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock1 : ∀ i : Fin 25, matchInput (25+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock2 : ∀ i : Fin 25, matchInput (50+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock3 : ∀ i : Fin 25, matchInput (75+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock4 : ∀ i : Fin 25, matchInput (100+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock5 : ∀ i : Fin 25, matchInput (125+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock6 : ∀ i : Fin 25, matchInput (150+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock7 : ∀ i : Fin 25, matchInput (175+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock8 : ∀ i : Fin 25, matchInput (200+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock9 : ∀ i : Fin 25, matchInput (225+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock10 : ∀ i : Fin 25, matchInput (250+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock11 : ∀ i : Fin 25, matchInput (275+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock12 : ∀ i : Fin 25, matchInput (300+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock13 : ∀ i : Fin 25, matchInput (325+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock14 : ∀ i : Fin 25, matchInput (350+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock15 : ∀ i : Fin 25, matchInput (375+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock16 : ∀ i : Fin 25, matchInput (400+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock17 : ∀ i : Fin 25, matchInput (425+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock18 : ∀ i : Fin 25, matchInput (450+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock19 : ∀ i : Fin 25, matchInput (475+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock20 : ∀ i : Fin 25, matchInput (500+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock21 : ∀ i : Fin 25, matchInput (525+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock22 : ∀ i : Fin 25, matchInput (550+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock23 : ∀ i : Fin 25, matchInput (575+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock24 : ∀ i : Fin 25, matchInput (600+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock25 : ∀ i : Fin 25, matchInput (625+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock26 : ∀ i : Fin 25, matchInput (650+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock27 : ∀ i : Fin 25, matchInput (675+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock28 : ∀ i : Fin 25, matchInput (700+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock29 : ∀ i : Fin 25, matchInput (725+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock30 : ∀ i : Fin 25, matchInput (750+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock31 : ∀ i : Fin 25, matchInput (775+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock32 : ∀ i : Fin 25, matchInput (800+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock33 : ∀ i : Fin 25, matchInput (825+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock34 : ∀ i : Fin 25, matchInput (850+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock35 : ∀ i : Fin 25, matchInput (875+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock36 : ∀ i : Fin 25, matchInput (900+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock37 : ∀ i : Fin 25, matchInput (925+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock38 : ∀ i : Fin 25, matchInput (950+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem matchBlock39 : ∀ i : Fin 25, matchInput (975+i.val) := by decide +kernel

theorem matchBlockAll (j : ℕ) (hj : j < 1000) : matchInput j := by
  by_cases h0 : j < 25
  · have h := matchBlock0 ⟨j-0, by omega⟩
    have he : 0+(j-0) = j := by omega
    rwa [he] at h
  by_cases h1 : j < 50
  · have h := matchBlock1 ⟨j-25, by omega⟩
    have he : 25+(j-25) = j := by omega
    rwa [he] at h
  by_cases h2 : j < 75
  · have h := matchBlock2 ⟨j-50, by omega⟩
    have he : 50+(j-50) = j := by omega
    rwa [he] at h
  by_cases h3 : j < 100
  · have h := matchBlock3 ⟨j-75, by omega⟩
    have he : 75+(j-75) = j := by omega
    rwa [he] at h
  by_cases h4 : j < 125
  · have h := matchBlock4 ⟨j-100, by omega⟩
    have he : 100+(j-100) = j := by omega
    rwa [he] at h
  by_cases h5 : j < 150
  · have h := matchBlock5 ⟨j-125, by omega⟩
    have he : 125+(j-125) = j := by omega
    rwa [he] at h
  by_cases h6 : j < 175
  · have h := matchBlock6 ⟨j-150, by omega⟩
    have he : 150+(j-150) = j := by omega
    rwa [he] at h
  by_cases h7 : j < 200
  · have h := matchBlock7 ⟨j-175, by omega⟩
    have he : 175+(j-175) = j := by omega
    rwa [he] at h
  by_cases h8 : j < 225
  · have h := matchBlock8 ⟨j-200, by omega⟩
    have he : 200+(j-200) = j := by omega
    rwa [he] at h
  by_cases h9 : j < 250
  · have h := matchBlock9 ⟨j-225, by omega⟩
    have he : 225+(j-225) = j := by omega
    rwa [he] at h
  by_cases h10 : j < 275
  · have h := matchBlock10 ⟨j-250, by omega⟩
    have he : 250+(j-250) = j := by omega
    rwa [he] at h
  by_cases h11 : j < 300
  · have h := matchBlock11 ⟨j-275, by omega⟩
    have he : 275+(j-275) = j := by omega
    rwa [he] at h
  by_cases h12 : j < 325
  · have h := matchBlock12 ⟨j-300, by omega⟩
    have he : 300+(j-300) = j := by omega
    rwa [he] at h
  by_cases h13 : j < 350
  · have h := matchBlock13 ⟨j-325, by omega⟩
    have he : 325+(j-325) = j := by omega
    rwa [he] at h
  by_cases h14 : j < 375
  · have h := matchBlock14 ⟨j-350, by omega⟩
    have he : 350+(j-350) = j := by omega
    rwa [he] at h
  by_cases h15 : j < 400
  · have h := matchBlock15 ⟨j-375, by omega⟩
    have he : 375+(j-375) = j := by omega
    rwa [he] at h
  by_cases h16 : j < 425
  · have h := matchBlock16 ⟨j-400, by omega⟩
    have he : 400+(j-400) = j := by omega
    rwa [he] at h
  by_cases h17 : j < 450
  · have h := matchBlock17 ⟨j-425, by omega⟩
    have he : 425+(j-425) = j := by omega
    rwa [he] at h
  by_cases h18 : j < 475
  · have h := matchBlock18 ⟨j-450, by omega⟩
    have he : 450+(j-450) = j := by omega
    rwa [he] at h
  by_cases h19 : j < 500
  · have h := matchBlock19 ⟨j-475, by omega⟩
    have he : 475+(j-475) = j := by omega
    rwa [he] at h
  by_cases h20 : j < 525
  · have h := matchBlock20 ⟨j-500, by omega⟩
    have he : 500+(j-500) = j := by omega
    rwa [he] at h
  by_cases h21 : j < 550
  · have h := matchBlock21 ⟨j-525, by omega⟩
    have he : 525+(j-525) = j := by omega
    rwa [he] at h
  by_cases h22 : j < 575
  · have h := matchBlock22 ⟨j-550, by omega⟩
    have he : 550+(j-550) = j := by omega
    rwa [he] at h
  by_cases h23 : j < 600
  · have h := matchBlock23 ⟨j-575, by omega⟩
    have he : 575+(j-575) = j := by omega
    rwa [he] at h
  by_cases h24 : j < 625
  · have h := matchBlock24 ⟨j-600, by omega⟩
    have he : 600+(j-600) = j := by omega
    rwa [he] at h
  by_cases h25 : j < 650
  · have h := matchBlock25 ⟨j-625, by omega⟩
    have he : 625+(j-625) = j := by omega
    rwa [he] at h
  by_cases h26 : j < 675
  · have h := matchBlock26 ⟨j-650, by omega⟩
    have he : 650+(j-650) = j := by omega
    rwa [he] at h
  by_cases h27 : j < 700
  · have h := matchBlock27 ⟨j-675, by omega⟩
    have he : 675+(j-675) = j := by omega
    rwa [he] at h
  by_cases h28 : j < 725
  · have h := matchBlock28 ⟨j-700, by omega⟩
    have he : 700+(j-700) = j := by omega
    rwa [he] at h
  by_cases h29 : j < 750
  · have h := matchBlock29 ⟨j-725, by omega⟩
    have he : 725+(j-725) = j := by omega
    rwa [he] at h
  by_cases h30 : j < 775
  · have h := matchBlock30 ⟨j-750, by omega⟩
    have he : 750+(j-750) = j := by omega
    rwa [he] at h
  by_cases h31 : j < 800
  · have h := matchBlock31 ⟨j-775, by omega⟩
    have he : 775+(j-775) = j := by omega
    rwa [he] at h
  by_cases h32 : j < 825
  · have h := matchBlock32 ⟨j-800, by omega⟩
    have he : 800+(j-800) = j := by omega
    rwa [he] at h
  by_cases h33 : j < 850
  · have h := matchBlock33 ⟨j-825, by omega⟩
    have he : 825+(j-825) = j := by omega
    rwa [he] at h
  by_cases h34 : j < 875
  · have h := matchBlock34 ⟨j-850, by omega⟩
    have he : 850+(j-850) = j := by omega
    rwa [he] at h
  by_cases h35 : j < 900
  · have h := matchBlock35 ⟨j-875, by omega⟩
    have he : 875+(j-875) = j := by omega
    rwa [he] at h
  by_cases h36 : j < 925
  · have h := matchBlock36 ⟨j-900, by omega⟩
    have he : 900+(j-900) = j := by omega
    rwa [he] at h
  by_cases h37 : j < 950
  · have h := matchBlock37 ⟨j-925, by omega⟩
    have he : 925+(j-925) = j := by omega
    rwa [he] at h
  by_cases h38 : j < 975
  · have h := matchBlock38 ⟨j-950, by omega⟩
    have he : 950+(j-950) = j := by omega
    rwa [he] at h
  have h := matchBlock39 ⟨j-975, by omega⟩
  have he : 975+(j-975) = j := by omega
  rwa [he] at h

end AffineGoldbachMask

open Finset
namespace AffineGoldbachMask
def validInt (j : ℕ) : Prop :=
  let v := shape j
  (IW : ℤ) < iMass v.1 v.2 ∧ ∀ p ∈ pset v.1 v.2, 0 ≤ iInner v.1 v.2 p
instance (j:ℕ) : Decidable (validInt j) := by unfold validInt; infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intBlock0 : ∀ i : Fin 20, validInt (0+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intBlock1 : ∀ i : Fin 20, validInt (20+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intBlock2 : ∀ i : Fin 20, validInt (40+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intBlock3 : ∀ i : Fin 20, validInt (60+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intBlock4 : ∀ i : Fin 20, validInt (80+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intBlock5 : ∀ i : Fin 20, validInt (100+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intBlock6 : ∀ i : Fin 20, validInt (120+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intBlock7 : ∀ i : Fin 20, validInt (140+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intBlock8 : ∀ i : Fin 20, validInt (160+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intBlock9 : ∀ i : Fin 20, validInt (180+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intBlock10 : ∀ i : Fin 20, validInt (200+i.val) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem intBlock11 : ∀ i : Fin 11, validInt (220+i.val) := by decide +kernel

theorem intBlockAll (j : ℕ) (hj : j < 231) : validInt j := by
  by_cases h0 : j < 20
  · have h := intBlock0 ⟨j-0, by omega⟩
    have he : 0+(j-0) = j := by omega
    rwa [he] at h
  by_cases h1 : j < 40
  · have h := intBlock1 ⟨j-20, by omega⟩
    have he : 20+(j-20) = j := by omega
    rwa [he] at h
  by_cases h2 : j < 60
  · have h := intBlock2 ⟨j-40, by omega⟩
    have he : 40+(j-40) = j := by omega
    rwa [he] at h
  by_cases h3 : j < 80
  · have h := intBlock3 ⟨j-60, by omega⟩
    have he : 60+(j-60) = j := by omega
    rwa [he] at h
  by_cases h4 : j < 100
  · have h := intBlock4 ⟨j-80, by omega⟩
    have he : 80+(j-80) = j := by omega
    rwa [he] at h
  by_cases h5 : j < 120
  · have h := intBlock5 ⟨j-100, by omega⟩
    have he : 100+(j-100) = j := by omega
    rwa [he] at h
  by_cases h6 : j < 140
  · have h := intBlock6 ⟨j-120, by omega⟩
    have he : 120+(j-120) = j := by omega
    rwa [he] at h
  by_cases h7 : j < 160
  · have h := intBlock7 ⟨j-140, by omega⟩
    have he : 140+(j-140) = j := by omega
    rwa [he] at h
  by_cases h8 : j < 180
  · have h := intBlock8 ⟨j-160, by omega⟩
    have he : 160+(j-160) = j := by omega
    rwa [he] at h
  by_cases h9 : j < 200
  · have h := intBlock9 ⟨j-180, by omega⟩
    have he : 180+(j-180) = j := by omega
    rwa [he] at h
  by_cases h10 : j < 220
  · have h := intBlock10 ⟨j-200, by omega⟩
    have he : 200+(j-200) = j := by omega
    rwa [he] at h
  have h := intBlock11 ⟨j-220, by omega⟩
  have he : 220+(j-220) = j := by omega
  rwa [he] at h

end AffineGoldbachMask

namespace AffineGoldbachMask
theorem finite_proof : ∀ m : ℕ, 25000 < m → m ≤ 26000 → let D := Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))
    58 ≤ D → (1 : ℝ) < ∑ p ∈ (Finset.Icc 2 D).filter (fun p => p.Prime ∧ Nat.Coprime p (2 * m)), (Real.log (p : ℝ) / ((p - 1 : ℕ) : ℝ)) * ∑ k ∈ (Finset.Icc 1 (D / p)).filter (fun k => Nat.Coprime k (2 * m * p) ∧ Squarefree k), ((-1 : ℝ) ^ ArithmeticFunction.cardFactors k / (Nat.totient k : ℝ)) := by
  apply exact_finite_gate
  intro m hm hM
  let i := m-25001
  have hi : 25001+i=m := by dsimp [i]; omega
  obtain ⟨hk, hj, hD⟩ := matchBlockAll i (by dsimp [i]; omega)
  rw [hi, ← cut_eq m hm hM] at hk hD
  have hv := intBlockAll (address i) hj
  unfold validInt at hv
  rw [hk] at hv
  exact ⟨hD, scaled_bound _ _ hD hv.1 hv.2⟩
end AffineGoldbachMask

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 :=
  AffineGoldbachMask.finite_proof

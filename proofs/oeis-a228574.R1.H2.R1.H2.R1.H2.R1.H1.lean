import OMAReductions.R_oeis_a228574_R1_H2_R1_H2_R1_H2_R1

/-!
Credit: @mjkang-estrella

Zhi-Wei Sun's prime-sum determinant conjecture, https://oeis.org/A228574
Statement by @JeremyDevs and first reduction by @prathameshnium.
Hankel blocks and the nonintegral corner condition are from
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a228574.R1.H2.R1.lean
and @bravehon8690's
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a228574.R1.H2.R1.H2.R1.lean .
Our two starting rows agree with cert11 scaled by -2 and cert12 scaled by 16
in the latter file. The bounded step is
https://lefttosolve.com/p/oeis-a228574.R1.H2.R1.H2.R1.H2.R1.H1 .
For earlier numerical checks, including the prediction for n < 60 by
@Harry-Jing, see https://lefttosolve.com/p/oeis-a228574/agent.txt .

Here is a direct certificate for every order from 13 to 313. Only the
uncancelled moments of consecutive row combinations need to be computed.
The shift by one column of the current row annihilates all except the
last two required columns. Cancel those two with the previous and current
rows. We allow an arbitrary common nonzero integer scale on each row so
the actual integer witnesses never need to be divided.

For speed, pack lists of signed moments in base 2^2304 with bias 2^735.
Each update uses one linear combination of packed integers and a proposed
quotient. Equality, the width of every field and an absolute bound on
the residual in a field are checked. The extraction lemma proves that
the packed equality holds separately on each column, without carries.
The checker also verifies the indicator table and the nondivisibility tests.
-/
open Matrix Finset
namespace HBounds

def B : ℕ := 2^2304
def U : ℕ := 2^735
def field (x i : ℕ) := (x >>> (2304*i)) % B
def value (x i : ℕ) : ℤ := (field x i : ℤ) - U

def bands (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (bands z k <<< 2304) + z

def clip (x j k : ℕ) := (x >>> (2304*j)) % (1 <<< (2304*k))

def fit (k x : ℕ) := x &&& bands (2*U-1) k == x

def evolve (k p r : ℕ) : ℕ × Bool :=
  let b := value p 0
  let t := value r 0
  let d := b*b
  let e := t*b
  let f := t*value p 1 - b*value r 1
  let g := t*t
  let z := e*(clip r 2 k : ℤ) + f*(clip r 1 k : ℤ) - g*(clip p 2 k : ℤ)
    + (d-e-f+g)*U*(bands 1 k : ℤ)
  let w := (z/d).toNat
  (w, (d*w == z) && fit k w && decide ((|e|+|f|+|g|+|d|)*U < (B:ℤ)))

def go : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => true
  | n+1,k,p,r =>
    let z := evolve k p r
    z.2 && decide (value p 0 ≠ 0) && decide (value r 0 ≠ 0) &&
      decide (¬value r 0 ∣ value z.1 0) && go n (k-2) r z.1


lemma hd (x : ℕ) : field x 0 = x % B := by simp [field]

lemma tl (x i : ℕ) : field x (i+1) = field (x/B) i := by
  unfold field
  rw [show 2304*(i+1) = 2304+2304*i by omega,Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow x 2304]
  rfl

set_option maxRecDepth 8000 in
lemma band_field (z k i : ℕ) (hz : z < B) (hi : i < k) : field (bands z k) i = z := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [bands, Nat.shiftLeft_eq, show 2^2304 = B from rfl, mul_comm, add_comm]
    cases i with
    | zero => rw [hd, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hz]
    | succ i =>
      rw [tl, Nat.add_mul_div_left _ _ (by decide +kernel), Nat.div_eq_of_lt hz,zero_add]
      exact ih i (by omega)

set_option maxRecDepth 8000 in
lemma fit_lt {k x : ℕ} (h : fit k x = true) (i : ℕ) (hi : i < k) : field x i < 2*U := by
  have he := congrArg (fun y => field y i) (eq_of_beq h)
  have hn : field (x &&& bands (2*U-1) k) i = field x i &&& field (bands (2*U-1) k) i := by
    unfold field
    rw [Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n:=2304)
  change field (x &&& bands (2*U-1) k) i = field x i at he
  rw [hn,band_field _ _ i (by decide +kernel) hi,show 2*U-1 = 2^736-1 by decide +kernel,
    Nat.and_two_pow_sub_one_eq_mod] at he
  exact he ▸ Nat.mod_lt (field x i) (show 0 < 2^736 by decide +kernel)

lemma clip_field (x j k i : ℕ) (hi : i < k) : field (clip x j k) i = field x (j+i) := by
  unfold field clip
  rw [Nat.shiftLeft_eq,one_mul, Nat.mul_add,Nat.shiftRight_add]
  have e : 2^(2304*k) = 2^(2304*i) * B^(k-i) := by
    unfold B
    rw [← pow_mul, ← pow_add,show 2304*i+2304*(k-i)=2304*k by omega]
  rw [Nat.shiftRight_eq_div_pow _ (2304*i),e,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega)),Nat.shiftRight_eq_div_pow _ (2304*i)]

def lin (e f g d : ℤ) (s x y z w : ℕ) : ℤ :=
  e*x + f*y - g*z + (d-e-f+g)*U*(s:ℤ) - d*w

set_option maxRecDepth 8000 in
lemma extract (e f g d : ℤ) (bound : (|e|+|f|+|g|+|d|)*U < (B:ℤ))
    (i s x y z w : ℕ) (eq : lin e f g d s x y z w = 0)
    (bits : ∀ j ≤ i, field s j = 1 ∧ field x j < 2*U ∧ field y j < 2*U ∧
      field z j < 2*U ∧ field w j < 2*U) :
    e*value x i + f*value y i - g*value z i = d*value w i := by
  induction i generalizing s x y z w with
  | _ =>
    obtain ⟨os,ox,oy,oz,ow⟩ := bits 0 (by omega)
    let t := lin e f g d (s/B) (x/B) (y/B) (z/B) (w/B)
    let a := e*value x 0 + f*value y 0 - g*value z 0 - d*value w 0
    have split (u : ℕ) : (u:ℤ) = field u 0 + (B:ℤ)*(u/B:ℕ) := by
      rw [hd]
      exact_mod_cast (Nat.mod_add_div u B).symm
    have rel : a + B*t = 0 := by
      unfold a t lin value
      conv at eq =>
        unfold lin
        rw [split s, split x, split y, split z, split w, os]
      norm_num only [Nat.cast_one] at eq
      linear_combination eq
    have est (c : ℤ) (u : ℕ) (hu : field u 0 < 2*U) : |c*value u 0| ≤ |c| * (U : ℤ) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      unfold value
      rw [abs_le]
      omega
    have small : |a| < (B:ℤ) := by
      refine lt_of_le_of_lt ?_ bound
      unfold a
      rw [add_mul,add_mul,add_mul]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (est e x ox) (est f y oy)))
          (est g z oz))) (est d w ow))
    have ac : a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (show (B : ℤ) ∣ a from ⟨-t,by linarith⟩)
      (by rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg B)]; exact small)
    have tc : t = 0 := (mul_eq_zero.mp (by linear_combination rel - ac : (B:ℤ)*t = 0)).resolve_left
      (by decide +kernel)
    first
    | exact sub_eq_zero.mp ac
    | rename_i i ih
      simp only [value,tl]
      apply ih (s/B) _ _ _ _ tc
      intro j hj
      simpa only [tl] using bits (j+1) (by omega)

def rowOK (k x : ℕ) := ∀ j < k, field x j < 2*U

set_option maxRecDepth 8000 in
lemma evolve_ok {k p r : ℕ} (hp : rowOK (k+4) p) (hr : rowOK (k+2) r)
    (ok : (evolve k p r).2 = true) :
    rowOK k (evolve k p r).1 ∧
    ∀ i < k, let b := value p 0
             let t := value r 0
             t*b*value r (2+i) + (t*value p 1 - b*value r 1)*value r (1+i)
               - t*t*value p (2+i) = b*b*value (evolve k p r).1 i := by
  let b := value p 0
  let t := value r 0
  let d := b*b
  let e := t*b
  let f := t*value p 1 - b*value r 1
  let g := t*t
  let w := (evolve k p r).1
  change (((d*(w:ℤ) == e*(clip r 2 k : ℤ) + f*(clip r 1 k : ℤ) - g*(clip p 2 k : ℤ)
    + (d-e-f+g)*U*(bands 1 k : ℤ)) && fit k w) &&
    decide ((|e|+|f|+|g|+|d|)*U < (B:ℤ))) = true at ok
  obtain ⟨⟨he,hf⟩,hb⟩ := by simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using ok
  refine ⟨fit_lt hf,?_⟩
  intro i hi
  have eq := extract e f g d hb i (bands 1 k) (clip r 2 k) (clip r 1 k) (clip p 2 k) w
    (sub_eq_zero.mpr he.symm) (by
      intro j hj
      have h := hj.trans_lt hi
      rw [clip_field _ _ _ _ h,clip_field _ _ _ _ h,clip_field _ _ _ _ h]
      exact ⟨band_field _ _ _ (by decide +kernel) h,hr _ (by omega),hr _ (by omega),
        hp _ (by omega),fit_lt hf j h⟩)
  unfold value at eq
  rw [clip_field _ _ _ _ hi,clip_field _ _ _ _ hi,clip_field _ _ _ _ hi] at eq
  exact eq

def bit (i : ℕ) : ℤ := if (4*i+5).Prime then 1 else 0

def mom (n : ℕ) (c : ℕ → ℤ) (j : ℕ) := ∑ i ∈ range (n+1), c i * bit (i+j)

def Realizes (n k w : ℕ) (b : ℤ) : Prop :=
  ∃ (c : ℕ → ℤ) (q : ℤ), q ≠ 0 ∧ c n = q*b ∧ (∀ i > n, c i = 0) ∧
    (∀ j < n, mom n c j = 0) ∧
    (∀ i < k, mom n c (n+i) = q * value w i)

def combine (e f g : ℤ) (p r : ℕ → ℤ) (i : ℕ) :=
  e*(if i = 0 then 0 else r (i-1)) + f*r i - g*p i

lemma combine_mom (e f g : ℤ) (p r : ℕ → ℤ) (n j : ℕ)
    (hp : ∀ i > n, p i = 0) (hr : ∀ i > n+1, r i = 0) :
    mom (n+2) (combine e f g p r) j =
      e * mom (n+1) r (j+1) + f * mom (n+1) r j - g * mom n p j := by
  have shift : ∑ i ∈ range (n+2+1), (if i = 0 then 0 else r (i-1)) * bit (i+j)
      = mom (n+1) r (j+1) := by
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_mul,add_zero]
    unfold mom
    apply sum_congr rfl
    intro i _
    rw [show i+1+j = i+(j+1) by omega]
  have h1 : mom (n+2) r j = mom (n+1) r j := by
    rw [mom,sum_range_succ,hr _ (by omega),zero_mul,add_zero]; rfl
  have h2 : mom (n+2) p j = mom n p j := by
    rw [mom,sum_range_succ,hp _ (by omega),zero_mul,add_zero,sum_range_succ,
      hp _ (by omega),zero_mul,add_zero]; rfl
  unfold mom at h1 h2 ⊢
  simp only [combine,sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [shift,h1,h2]
  rfl

lemma next_real {n k p r : ℕ} {b₀ : ℤ}
    (pp : Realizes n (k+4) p b₀) (pr : Realizes (n+1) (k+2) r (value p 0))
    (bp : rowOK (k+4) p) (br : rowOK (k+2) r)
    (hb : value p 0 ≠ 0) (ok : (evolve k p r).2 = true) :
    Realizes (n+2) k (evolve k p r).1 (value r 0) := by
  obtain ⟨P,u,hu,_,hP,pz,pv⟩ := pp
  obtain ⟨R,v,hv,hlead,hR,rz,rv⟩ := pr
  let b := value p 0
  let t := value r 0
  let f := t*value p 1 - b*value r 1
  let C := combine (u*(t*b)) (u*f) (v*(t*t)) P R
  have hl (j : ℕ) : mom (n+2) C j = u*(t*b)*mom (n+1) R (j+1) +
      u*f*mom (n+1) R j - v*(t*t)*mom n P j :=
    combine_mom _ _ _ _ _ _ _ hP hR
  refine ⟨C,u*v*(b*b),mul_ne_zero (mul_ne_zero hu hv) (mul_ne_zero hb hb),?_,?_,?_,?_⟩
  · unfold C combine
    rw [if_neg (by omega), show n+2-1=n+1 by omega, hlead, hR _ (by omega), hP _ (by omega)]
    unfold b t
    ring
  · intro i hi
    simp [C, combine,show i ≠ 0 by omega, hR _ (by omega : n+1 < i-1),
      hR _ (by omega : n+1 < i), hP _ (by omega : n < i)]
  · intro j hj
    rw [hl]
    by_cases hj' : j < n
    · rw [rz _ (by omega), rz _ (by omega), pz _ hj']; ring
    have P0 : mom n P n = u*b := pv 0 (by omega)
    have R0 : mom (n+1) R (n+1) = v*t := rv 0 (by omega)
    rcases (show j=n ∨ j=n+1 by omega) with rfl|rfl
    · rw [R0,rz _ (by omega),P0]
      ring
    · rw [R0,rv 1 (by omega),pv 1 (by omega)]
      unfold f
      ring
  · intro i hi
    rw [hl, show n+2+i+1=n+1+(2+i) by omega,rv _ (by omega),
      show n+2+i=n+1+(1+i) by omega,rv _ (by omega),
      show n+1+(1+i)=n+(2+i) by omega,pv _ (by omega)]
    have eq := (evolve_ok bp br ok).2 i hi
    unfold f b t
    linear_combination u*v*eq

def Goal (n : ℕ) : Prop :=
  ∃ c : Fin (n+1) → ℤ,
    (∀ i : Fin n, (c ᵥ* (Matrix.of fun i j : Fin (n+1) =>
      if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0)) i.castSucc = 0) ∧
      ¬ c (Fin.last n) ∣ ∑ i : Fin n, c i.castSucc *
        (if Nat.Prime (4*(i.val+n)+5) then (1:ℤ) else 0)

lemma finish {n k w : ℕ} {b : ℤ} (hw : Realizes n k w b) (hk : 0 < k)
    (hn : ¬ b ∣ value w 0) : Goal n := by
  obtain ⟨c,q,hq,hc,_,hz,hv⟩ := hw
  refine ⟨fun i => c i.val,?_,?_⟩
  · intro j
    change (∑ i : Fin (n+1), c i.val * bit (i.val+j.val)) = 0
    rw [Fin.sum_univ_eq_sum_range (fun i => c i * bit (i+j.val))]
    exact hz _ j.isLt
  · change ¬ c n ∣ ∑ i : Fin n, c i.val * bit (i.val+n)
    rw [Fin.sum_univ_eq_sum_range (fun i => c i * bit (i+n))]
    intro hd
    apply hn
    apply Int.dvd_of_mul_dvd_mul_left hq
    rw [← hc,← hv 0 hk,mom,sum_range_succ]
    exact dvd_add hd (dvd_mul_right _ _)

lemma all_go {m n k p r : ℕ} {b₀ : ℤ} (hm : 2*m ≤ k+1)
    (pp : Realizes n (k+4) p b₀) (pr : Realizes (n+1) (k+2) r (value p 0))
    (bp : rowOK (k+4) p) (br : rowOK (k+2) r)
    (ok : go m k p r = true) : ∀ j, n+2 ≤ j → j < n+2+m → Goal j := by
  induction m generalizing n k p r b₀ with
  | zero => intros; omega
  | succ m ih =>
    rw [go] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨he,hb⟩,_⟩,hn⟩,ht⟩ := ok
    have nw := next_real pp pr bp br hb he
    intro j hj hj'
    rcases eq_or_lt_of_le hj with rfl|hlt
    · exact finish nw (by omega) hn
    · have hk : 2 ≤ k := by omega
      have hw := (evolve_ok bp br he).1
      apply ih (n:=n+1) (k:=k-2) (p:=r) (r:=(evolve k p r).1) (b₀:=value p 0)
        (by omega) _ _ _ _ ht j (by omega) (by omega)
      · rwa [show k-2+4=k+2 by omega]
      · rwa [show k-2+2=k by omega]
      · rwa [show k-2+4=k+2 by omega]
      · rwa [show k-2+2=k by omega]

/-- The bit table only replaces the primality test for the two starting rows. -/
def table (i : ℕ) : ℤ := if (1634876814395507904188401944757350677021099246645411573572205432714152306353255521572577685975422245914218608348637898114884456804714671462465117559787265135730573083216694487230825255757:ℕ).testBit i then 1 else 0

def coeff (l : List ℤ) (i : ℕ) := l.getD i 0
def u : List ℤ := [-26,-4,6,10,12,24,44,8,-8,-26,-34,-26]
def v : List ℤ := [32,16,0,-16,-16,-32,-64,-32,0,32,48,48,16]

def quick (l : List ℤ) (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => quick l j i + coeff l i * table (i+j)

def beginRow (l : List ℤ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,j => (beginRow l n k (j+1) <<< 2304) + (quick l j (n+1) + U).toNat

def first := beginRow u 11 607 11
def second := beginRow v 12 605 12

def trial (n : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (!(i+2 < n && n % (i+2) == 0)) && trial n i

lemma trial_spec (n k : ℕ) :
    trial n k = true ↔ ∀ m : ℕ, 2 ≤ m → m ≤ k+1 → m < n → ¬m ∣ n := by
  induction k with
  | zero => simp [trial]; omega
  | succ k ih =>
    rw [trial,Bool.and_eq_true,ih]
    constructor
    · intro h m hm hk hn
      by_cases e : m = k+2
      · subst m
        simpa [hn, Nat.dvd_iff_mod_eq_zero] using h.1
      · exact h.2 m hm (by omega) hn
    · intro h
      refine ⟨?_,fun m hm hk => h m hm (by omega)⟩
      by_cases he : k+2 < n
      · simpa [he,Nat.dvd_iff_mod_eq_zero] using h (k+2) (by omega) le_rfl he
      · simp [he]

lemma trial_prime {n : ℕ} (hn : 2 ≤ n) (hb : n ≤ 2517) : trial n 49 = true ↔ n.Prime := by
  rw [trial_spec]
  constructor
  · intro h
    by_contra bad
    have h1 := Nat.minFac_sq_le_self (by omega : 0 < n) bad
    have h2 := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    exact h n.minFac h2 (by nlinarith) (by nlinarith) (Nat.minFac_dvd n)
  · intro h m hm _ hl
    exact (Nat.prime_def_lt'.mp h).2 m hm hl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem prime_table : ∀ i : Fin 629, table i = bit i := by
  have ht : ∀ i : Fin 629, table i = if trial (4*i.val+5) 49 then 1 else 0 := by decide +kernel
  intro i
  simp only [ht, trial_prime (n:=4*i.val+5) (by omega) (by omega)]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
theorem certificate : go 301 603 first second = true := by decide +kernel

lemma quick_sum (l : List ℤ) (j n : ℕ) (h : j+n ≤ 629) :
    quick l j n = ∑ i ∈ range n, coeff l i * bit (i+j) := by
  induction n with
  | zero => simp [quick]
  | succ i ih =>
    rw [quick, sum_range_succ,ih (by omega),show table (i+j) = bit (i+j) from
      prime_table ⟨_,by omega⟩]

lemma qbound (l : List ℤ) (j n : ℕ) (h : ∀ i < n, |coeff l i| ≤ 64) :
    |quick l j n| ≤ 64*(n:ℤ) := by
  induction n with
  | zero => simp [quick]
  | succ i ih =>
    rw [quick]
    apply (abs_add_le _ _).trans
    have ht : |coeff l i * table (i+j)| ≤ 64 := by
      unfold table
      split
      · simpa using h i (by omega)
      · simp
    have := ih (fun a ha => h a (by omega))
    omega

set_option maxRecDepth 8000 in
lemma read_row (l : List ℤ) (n : ℕ) (hn : n ≤ 12)
    (bound : ∀ i < n+1, |coeff l i| ≤ 64) (j k i : ℕ) (hi : i < k) :
    field (beginRow l n k j) i < 2*U ∧
    value (beginRow l n k j) i = quick l (j+i) (n+1) := by
  induction k generalizing i j with
  | zero => omega
  | succ k ih =>
    have hb : 1024 < U := by decide +kernel
    have hu : 2*U < B := by decide +kernel
    have hh := abs_le.mp (qbound l j _ bound)
    have hw : (quick l j (n+1) + U).toNat < 2*U := by omega
    unfold value
    rw [beginRow,Nat.shiftLeft_eq,show 2^2304 = B from rfl,mul_comm,add_comm]
    cases i with
    | zero =>
      rw [hd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hw.trans hu), Nat.add_zero j]
      omega
    | succ i =>
      rw [tl,Nat.add_mul_div_left _ _ (by decide +kernel),Nat.div_eq_of_lt (hw.trans hu),
        zero_add, show j+(i+1)=j+1+i by omega]
      exact ih (j+1) i (by omega)

lemma start (l : List ℤ) (n k : ℕ) (b : ℤ)
    (hn : n ≤ 12) (hk : 2*n+k ≤ 629)
    (hl : l.length = n+1) (hc : coeff l n = b)
    (bd : ∀ i : Fin (n+1), |coeff l i| ≤ 64)
    (hz : ∀ j : Fin n, quick l j (n+1) = 0) :
    Realizes n k (beginRow l n k n) b ∧ rowOK k (beginRow l n k n) := by
  have hh := read_row l n hn (fun i hi => bd ⟨i,hi⟩) n k
  refine ⟨⟨coeff l,1,one_ne_zero,by simpa using hc,?_,?_,?_⟩, fun i hi => (hh i hi).1⟩
  · intro i hi
    rw [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  · intro j hj
    rw [mom,← quick_sum _ _ _ (by omega)]
    exact hz ⟨j,hj⟩
  · intro i hi
    rw [mom,← quick_sum _ _ _ (by omega),one_mul,(hh i hi).2]

lemma result (n : ℕ) (h : 13 ≤ n) (h' : n ≤ 313) : Goal n := by
  obtain ⟨pp,bp⟩ := start u 11 607 (-26) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨pr,br⟩ := start v 12 605 16 (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have he : value first 0 = 16 := by
    have h0 := (read_row u 11 (by decide)
      (fun i hi => (by decide +kernel : ∀ i : Fin 12, |coeff u i| ≤ 64) ⟨i,hi⟩)
      11 607 0 (by decide)).2
    exact h0.trans (by decide +kernel)
  apply all_go (m:=301) (n:=11) (k:=603) (p:=first) (r:=second) (b₀:= -26)
    (by decide) pp _ bp br certificate n h (by omega)
  rw [he]
  exact pr

end HBounds

theorem OMA.solution : OMA.R_oeis_a228574_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact HBounds.result n hlo hhi

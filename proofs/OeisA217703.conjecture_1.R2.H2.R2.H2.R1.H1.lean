import OMAReductions.R_OeisA217703_conjecture_1_R2_H2_R2_H2_R1

/-!
Proof of `OMA.R_OeisA217703_conjecture_1_R2_H2_R2_H2_R1.H1`.

We use a three-prime Chinese Remainder Theorem sieve modulo `P1 = 313`, `P2 = 317`, and
`P3 = 337` (product `M = 33437477 > (2 * 300 - 1)^2 = 358801`). For each prime `P`, we certify
by `decide +kernel` the sparse table of odd degrees `n = 2 * j + 3 ≤ 299` where
`(polyS n).eval (1 - r) ≡ 0 [ZMOD P]` for every residue `r < P`, transpose it into per-degree
root lists (at most 5 roots per degree), and verify that none of the 157 CRT-reconstructed
candidates `d < M` satisfies `n < d ≤ (2 * n - 1)^2`, `4 ∣ d - 1`, and `d % 3 ≠ 2`.
-/

namespace OMA.P_OeisA217703_conjecture_1_R2_H2_R2_H2_R1_H1

open Polynomial OeisA217703

private def P1 : ℕ := 313
private def P2 : ℕ := 317
private def P3 : ℕ := 337
private def M : ℕ := 33437477
private def C1 : ℕ := 8012175
private def C2 : ℕ := 22151010
private def C3 : ℕ := 3274293

private def byR1 : List (List ℕ) :=
[
  [], [], [36], [], [73], [71, 82], [], [], [6, 134], [], [13, 140], [],
  [28, 57], [], [], [71], [118], [], [], [], [], [1], [40, 113], [31],
  [], [15, 138], [62, 91], [34, 119], [129], [], [59, 94], [], [], [], [28, 131, 139], [],
  [], [], [8, 145], [], [], [], [], [], [45], [63], [], [121],
  [], [101], [13, 33, 120, 140], [], [], [], [], [], [71], [], [65], [33, 120],
  [], [], [], [55, 99, 147], [], [21, 132], [], [], [], [11, 142], [11, 68, 128, 145], [],
  [35, 118], [62, 91], [], [14], [128], [], [], [], [], [55], [5], [0],
  [], [], [52], [35, 107], [], [], [25], [], [], [], [], [],
  [], [], [], [], [74], [], [], [], [], [24], [68, 76], [],
  [], [], [], [], [30], [], [], [], [], [71], [33, 120], [],
  [41, 112], [], [21, 49, 104, 132], [124], [], [], [2], [35, 118], [], [], [], [],
  [], [], [141], [], [17, 136], [], [], [], [50], [124], [46], [23],
  [], [145], [], [], [], [], [17, 63, 90, 136], [], [], [], [], [],
  [], [71, 76, 77, 82], [], [29, 124], [], [], [61], [], [], [], [45], [82],
  [18, 92, 109], [], [], [], [], [], [], [19], [8], [], [55, 98], [],
  [], [], [89], [5, 148], [], [], [], [], [], [], [141], [],
  [], [], [], [111], [], [], [52], [51, 102], [], [13, 102], [36, 117], [],
  [116], [], [], [105, 131], [51, 102], [32, 121], [], [], [19, 112], [], [], [2],
  [], [], [83], [], [], [47], [], [17, 136], [], [], [], [],
  [], [], [56], [], [], [], [], [], [], [31, 122], [], [],
  [], [39, 114], [97, 98], [], [25, 75, 78, 128], [], [53, 100], [], [], [], [], [],
  [], [48, 105], [], [], [], [], [83, 140], [], [62, 91], [], [], [],
  [28, 125], [], [], [], [], [], [], [], [], [], [], [],
  [4, 126], [], [], [], [], [], [], [], [], [], [75], [],
  [], [], [127], [], [], [], [100], [], [], [8], [29], [],
  [], [], [], [], [17, 125], [], [49, 104], [34, 119], [], [], [], [],
  [81]
]

private def byN1 : List (List ℕ) :=
[
  [83], [21], [126, 215], [], [276], [82, 183], [8], [], [38, 176, 297], [], [], [69, 70],
  [], [10, 50, 201], [75], [25], [], [136, 150, 223, 304], [168], [175, 212], [], [65, 122], [], [143],
  [105], [90, 244], [], [], [12, 34, 264], [159, 298], [112], [23, 237], [209], [50, 59, 118], [27, 307], [72, 87, 127],
  [2, 202], [], [], [241], [22], [120], [], [], [], [44, 166], [142], [221],
  [253], [122, 306], [140], [199, 208], [86, 198], [246], [], [63, 81, 178], [230], [12], [], [30],
  [], [162], [26, 73, 260], [45, 150], [], [58], [], [], [70, 106], [], [], [5, 15, 56, 117, 157],
  [], [4], [100], [244, 286], [106, 157], [157], [244], [], [], [312], [5, 157, 167], [218, 258],
  [], [], [], [], [], [182], [150], [26, 73, 260], [168], [], [30], [],
  [], [242], [178, 242], [63], [246, 294], [49], [199, 201, 208], [], [122, 306], [207, 253], [], [87],
  [], [168], [], [195], [120, 212], [22], [241], [], [204], [202], [16, 72, 127], [27, 307],
  [50, 59, 118], [47, 209], [237], [], [123, 141, 159], [264, 304], [276], [290], [70, 76, 244], [28], [], [34, 207],
  [65, 122], [], [8], [], [136, 150, 223], [], [25], [34], [10, 50, 258], [134, 190], [69], [],
  [], [38, 70, 145], [], [63], [183]
]

private def byR2 : List (List ℕ) :=
[
  [], [15, 133], [31, 124], [], [], [58, 85], [16, 139], [138], [], [], [], [],
  [], [], [85, 99], [], [], [], [], [], [], [], [5], [],
  [70, 85], [], [], [], [27, 130], [], [], [], [], [], [72, 83], [],
  [], [], [], [], [32], [10, 132], [24, 131], [], [], [], [], [],
  [], [54], [30], [106], [], [12, 29], [1, 126], [], [], [], [], [],
  [], [], [], [], [80], [], [], [31], [], [], [], [],
  [], [], [], [], [146], [1, 55, 100], [], [138], [], [76, 79], [], [],
  [132], [7], [], [35, 46], [], [], [], [], [], [], [41, 114], [],
  [], [], [], [], [], [], [], [], [64], [], [], [],
  [16, 125], [], [], [37], [], [], [], [], [21], [63, 92], [23, 110], [],
  [4], [], [25, 54, 117], [111], [], [], [], [89], [], [], [], [69],
  [], [], [], [61, 94], [33], [], [30, 125], [68, 87], [], [], [5], [],
  [], [107], [], [67, 96, 103], [], [], [], [67, 88], [52], [], [], [],
  [61, 94], [], [38], [], [], [], [42, 83], [], [89], [], [], [],
  [4], [], [47], [], [], [], [], [], [106], [], [], [],
  [], [47, 108], [], [], [63, 92], [25, 130], [], [73, 82], [], [], [], [],
  [], [], [46, 56, 99, 109], [], [11, 41, 114, 144], [], [], [], [], [], [], [],
  [], [], [0], [], [], [], [], [9], [], [12, 40, 45, 52, 103, 110, 115, 143], [], [],
  [111], [], [15], [], [145], [], [], [], [118, 146], [], [], [52, 103],
  [2], [], [], [], [], [22, 120], [21, 134], [], [55], [], [], [],
  [], [], [], [], [], [], [], [76, 79], [], [], [54], [],
  [19], [], [], [], [], [], [], [113], [], [], [], [12, 143],
  [], [], [], [], [], [], [91], [1], [40, 115], [], [5, 68, 87], [39, 116],
  [], [], [], [], [], [], [], [102, 116], [], [], [90], [17, 138],
  [], [], [], [], [], [33, 135], [20, 59, 133], [53, 102], [47, 108], [32, 123], [48, 107], [],
  [], [], [], [], [68, 74, 81, 87], [], [46, 141], [], [], [], [], [],
  [], [], [], [], []
]

private def byN2 : List (List ℕ) :=
[
  [206], [54, 77, 271], [228], [], [120, 168], [22, 142, 274], [], [85], [], [211], [41], [196],
  [53, 213, 263], [], [], [1, 218], [6, 108], [287], [], [252], [294], [116, 234], [233], [118],
  [42], [122, 185], [], [28], [], [53], [50, 138], [2, 67], [40, 297], [136, 293], [], [87],
  [], [111], [158], [275], [213, 272], [94, 196], [162], [], [], [213], [87, 194, 306], [170, 181, 296],
  [298], [], [], [], [152, 213, 227], [295], [49, 122, 250], [77, 236], [194], [], [5], [294],
  [], [135, 156], [], [117, 184], [104], [], [], [147, 151], [139, 274, 304], [131], [24], [],
  [34], [187], [304], [], [81, 247], [], [], [81, 247], [64], [304], [187], [34, 162],
  [], [5, 14, 24], [], [139, 274, 304], [151], [127, 164], [286], [270], [117, 184], [], [135, 156], [],
  [147], [], [], [14, 194], [77], [], [283, 295], [147, 213, 227], [], [], [51, 176], [145, 298],
  [181, 296], [194], [118, 213], [123, 216], [], [259], [94, 196], [213, 272], [275, 283], [122], [224], [],
  [233], [], [], [297], [2], [108, 138], [54], [], [], [], [28, 185], [42],
  [41, 84], [1, 294], [234], [293], [], [], [7, 79, 287], [6], [], [306], [], [213, 263],
  [196], [220], [76, 224], [], []
]

private def byR3 : List (List ℕ) :=
[
  [], [], [], [], [], [], [], [], [25, 74], [42], [3], [],
  [], [86], [], [116, 143], [], [30, 52, 130], [], [], [], [141], [], [3],
  [76, 89], [], [], [], [], [], [2, 53], [], [], [], [23], [90],
  [], [], [45], [], [65], [], [32, 133], [], [], [], [], [],
  [], [120], [], [], [], [], [], [], [], [], [], [43],
  [], [3, 76, 89], [], [], [], [], [], [], [136], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [81, 84], [], [], [], [3], [], [22], [], [], [15],
  [54], [], [37, 40, 55, 110, 125, 128], [], [95], [], [], [], [], [], [], [],
  [], [21, 144], [], [], [], [], [], [], [], [], [], [16],
  [], [], [], [], [], [], [], [], [], [], [], [9, 43],
  [], [120], [], [70], [], [], [], [109], [], [18, 147], [19, 49, 116, 146], [],
  [116], [], [], [], [], [], [42, 123], [], [7], [], [], [50, 115],
  [], [10], [], [], [], [63], [], [34], [], [11], [], [],
  [69, 96], [82, 83], [], [], [], [], [9], [], [], [], [10], [],
  [42], [], [], [], [72], [], [112], [78], [], [], [], [],
  [88], [], [], [], [], [25, 140], [], [], [104], [62, 103], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [],
  [], [60, 105], [92], [115], [16], [], [], [], [], [], [25, 140], [66, 99],
  [], [], [57], [], [], [23, 138], [144], [], [], [31, 53, 112, 134], [], [],
  [], [], [75], [43, 93], [10], [12], [], [], [], [], [], [],
  [], [39, 126], [], [], [], [], [], [], [], [], [81, 84], [36, 96],
  [63], [], [], [], [110], [], [118, 122], [], [], [], [66, 99], [103],
  [], [], [], [], [25, 140], [], [], [], [], [], [], [],
  [], [79, 86], [], [59], [], [130], [], [40, 125], [25, 140], [142], [100], [92],
  [46, 119], [], [], [80, 85], [], [], [], [], [37, 72, 93, 128], [60, 75, 90, 105], [39], [],
  [], [], [], [], [], [], [], [17, 77], [], [], [], [],
  [], [], [], [9], [], [29], [], [33, 132], [], [], [], [],
  []
]

private def byN3 : List (List ℕ) :=
[
  [], [], [30], [10, 23, 61, 90], [], [], [], [152], [], [131, 174, 327], [157, 178, 244], [165],
  [245], [], [], [95], [119, 220], [319], [141], [142], [], [109], [92], [34, 233],
  [], [8, 197, 226, 280, 296], [], [], [], [329], [17], [237], [42], [331], [163], [],
  [263], [98, 308], [], [253, 310], [98, 295], [], [9, 150, 180], [59, 131, 243], [], [38], [300], [],
  [], [142], [155], [], [17], [30, 237], [96], [98], [], [230], [], [291],
  [217, 309], [], [201], [161, 264], [], [40], [227, 274], [], [], [168], [135], [],
  [184, 308], [], [8], [242, 309], [24, 61], [319], [187], [289], [303], [86, 262], [169], [169],
  [86, 262], [303], [13, 289], [], [192], [24, 61], [35, 309], [], [218, 299], [243, 308], [], [100],
  [168, 263], [], [], [227, 274], [298], [], [], [201, 275], [200], [217, 309], [], [],
  [], [139], [98, 268], [], [186, 237], [], [], [155, 219], [15, 142, 144], [], [270], [300],
  [49, 133], [], [270], [150], [], [98, 295], [253], [], [98, 308], [], [17, 293], [],
  [331], [42], [237], [], [68], [], [233], [], [197, 226, 280, 296], [21], [297], [15],
  [109, 234], [], [142], [141], []
]

private def stepVal (P xMod k s0 s1 : ℕ) : ℕ :=
  let c1 := (xMod + 2 * (k + 1) * (k + 2)) % P
  let sq := ((k + 1) * (k + 1)) % P
  let c2 := (sq * sq) % P
  (c1 * s1 + (P - c2) * s0) % P

private def checkResLoop (P xMod : ℕ) (js : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, k, s0, s1 =>
    let ok :=
      if 3 ≤ k ∧ k % 2 = 1 then
        decide (0 < s0 ∧ s0 < P) || decide ((k - 3) / 2 ∈ js)
      else
        true
    ok && checkResLoop P xMod js rem (k + 1) s1 (stepVal P xMod k s0 s1)

private def checkOneRes (P r : ℕ) (js : List ℕ) : Bool :=
  let xMod := (P + 1 - r) % P
  checkResLoop P xMod js 300 0 1 xMod

private def checkResRange (P : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | r, js :: rest => checkOneRes P r js && checkResRange P (r + 1) rest

private def checkTranspose (byN : List (List ℕ)) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | r, js :: rest =>
    js.all (fun j => decide (r ∈ byN.getD j [])) && checkTranspose byN (r + 1) rest

private def crtVal (r1 r2 r3 : ℕ) : ℕ :=
  (r1 * C1 + r2 * C2 + r3 * C3) % M

private def checkCRTForN (n : ℕ) (l1 l2 l3 : List ℕ) : Bool :=
  let lim := (2 * n - 1) * (2 * n - 1)
  l1.all fun r1 =>
    l2.all fun r2 =>
      l3.all fun r3 =>
        let d := crtVal r1 r2 r3
        decide (¬ (n < d ∧ d ≤ lim ∧ (d - 1) % 4 = 0 ∧ d % 3 ≠ 2))

private def checkAllCRT : ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool
  | _, [], _, _ => true
  | _, _, [], _ => true
  | _, _, _, [] => true
  | j, l1 :: t1, l2 :: t2, l3 :: t3 =>
    checkCRTForN (2 * j + 3) l1 l2 l3 && checkAllCRT (j + 1) t1 t2 t3

private theorem len_ok :
    byR1.length = 313 ∧ byR2.length = 317 ∧ byR3.length = 337 ∧
    byN1.length = 149 ∧ byN2.length = 149 ∧ byN3.length = 149 := by
  decide +kernel

private theorem checkR1_a : checkResRange P1 0 (byR1.take 105) = true := by decide +kernel
private theorem checkR1_b : checkResRange P1 105 ((byR1.drop 105).take 105) = true := by decide +kernel
private theorem checkR1_c : checkResRange P1 210 (byR1.drop 210) = true := by decide +kernel

private theorem checkR2_a : checkResRange P2 0 (byR2.take 106) = true := by decide +kernel
private theorem checkR2_b : checkResRange P2 106 ((byR2.drop 106).take 106) = true := by decide +kernel
private theorem checkR2_c : checkResRange P2 212 (byR2.drop 212) = true := by decide +kernel

private theorem checkR3_a : checkResRange P3 0 (byR3.take 113) = true := by decide +kernel
private theorem checkR3_b : checkResRange P3 113 ((byR3.drop 113).take 113) = true := by decide +kernel
private theorem checkR3_c : checkResRange P3 226 (byR3.drop 226) = true := by decide +kernel

private theorem checkT1_ok : checkTranspose byN1 0 byR1 = true := by decide +kernel
private theorem checkT2_ok : checkTranspose byN2 0 byR2 = true := by decide +kernel
private theorem checkT3_ok : checkTranspose byN3 0 byR3 = true := by decide +kernel

private theorem checkCRT_ok : checkAllCRT 0 byN1 byN2 byN3 = true := by decide +kernel

private theorem eval_S0 (x : ℤ) : (polyS 0).eval x = 1 := by simp [polyS]

private theorem eval_S1 (x : ℤ) : (polyS 1).eval x = x := by simp [polyS]

private theorem eval_rec (k : ℕ) (x : ℤ) :
    (polyS (k + 2)).eval x =
      (x + 2 * ((k : ℤ) + 1) * ((k : ℤ) + 1 + 1)) * (polyS (k + 1)).eval x -
        ((k : ℤ) + 1) ^ 4 * (polyS k).eval x := by
  rw [polyS]; simp

private theorem stepVal_modEq (P : ℕ) (hP : 0 < P) (x : ℤ) (xMod k s0 s1 : ℕ)
    (hx : x ≡ (xMod : ℤ) [ZMOD (P : ℤ)])
    (h0 : (polyS k).eval x ≡ (s0 : ℤ) [ZMOD (P : ℤ)])
    (h1 : (polyS (k + 1)).eval x ≡ (s1 : ℤ) [ZMOD (P : ℤ)]) :
    (polyS (k + 2)).eval x ≡ (stepVal P xMod k s0 s1 : ℤ) [ZMOD (P : ℤ)] := by
  unfold stepVal
  set c1 : ℕ := (xMod + 2 * (k + 1) * (k + 2)) % P
  set sq : ℕ := ((k + 1) * (k + 1)) % P
  set c2 : ℕ := (sq * sq) % P
  have hc2_le : c2 ≤ P := le_of_lt (Nat.mod_lt _ hP)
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
    simpa using hp0.sub hc2_mod
  have hrhs : (c1 : ℤ) * (s1 : ℤ) + ((P - c2 : ℕ) : ℤ) * (s0 : ℤ) ≡
      (((c1 * s1 + (P - c2) * s0) % P : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
    have hcast : (c1 : ℤ) * (s1 : ℤ) + ((P - c2 : ℕ) : ℤ) * (s0 : ℤ) =
        ((c1 * s1 + (P - c2) * s0 : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, Int.ModEq, Int.natCast_mod, Int.emod_emod]
  rw [eval_rec, sub_eq_add_neg, ← neg_mul]
  exact ((hc1_mod.mul h1).add (hneg_c2.mul h0)).trans hrhs

private theorem checkResLoop_sound (P xMod : ℕ) (hP : 0 < P) (js : List ℕ) (x : ℤ)
    (hx : x ≡ (xMod : ℤ) [ZMOD (P : ℤ)]) :
    ∀ (rem k s0 s1 : ℕ),
      (polyS k).eval x ≡ (s0 : ℤ) [ZMOD (P : ℤ)] →
      (polyS (k + 1)).eval x ≡ (s1 : ℤ) [ZMOD (P : ℤ)] →
      checkResLoop P xMod js rem k s0 s1 = true →
      ∀ n, k ≤ n → n < k + rem → 3 ≤ n → n % 2 = 1 → (polyS n).eval x = 0 →
        (n - 3) / 2 ∈ js
  | 0, k, _, _, _, _, _, n, h1, h2, _, _, _ => by omega
  | rem + 1, k, s0, s1, h0, h1, hchk, n, hn1, hn2, hn3, hodd, heval0 => by
    simp only [checkResLoop, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hn1 with rfl | hgt
    · have hcond : 3 ≤ k ∧ k % 2 = 1 := ⟨hn3, hodd⟩
      have hok := hchk.1
      rw [if_pos hcond, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hok
      rcases hok with ⟨hs0_pos, hs0_lt⟩ | hmem
      · rw [heval0] at h0
        have hdvd : (P : ℤ) ∣ (s0 : ℤ) := by simpa using h0.dvd
        have hle : P ≤ s0 := Nat.le_of_dvd hs0_pos (Int.natCast_dvd_natCast.mp hdvd)
        omega
      · exact hmem
    · exact checkResLoop_sound P xMod hP js x hx rem (k + 1) s1 (stepVal P xMod k s0 s1)
        h1 (stepVal_modEq P hP x xMod k s0 s1 hx h0 h1) hchk.2 n (by omega) (by omega)
        hn3 hodd heval0

private theorem checkResRange_append (P start : ℕ) (l1 l2 : List (List ℕ)) :
    checkResRange P start (l1 ++ l2) =
      (checkResRange P start l1 && checkResRange P (start + l1.length) l2) := by
  induction l1 generalizing start with
  | nil => simp [checkResRange]
  | cons x xs ih =>
    simp only [List.cons_append, checkResRange, ih, List.length_cons, Bool.and_assoc]
    rw [show start + 1 + xs.length = start + (xs.length + 1) by omega]

private theorem checkResRange_get (P : ℕ) :
    ∀ (l : List (List ℕ)) (start : ℕ), checkResRange P start l = true →
      ∀ idx < l.length, checkOneRes P (start + idx) (l.getD idx []) = true
  | [], _, _, idx, hidx => by simp at hidx
  | x :: xs, start, h, idx, hidx => by
    simp only [checkResRange, Bool.and_eq_true] at h
    cases idx with
    | zero => simpa using h.1
    | succ idx' =>
      have ih := checkResRange_get P xs (start + 1) h.2 idx' (by simpa using hidx)
      simpa [show start + 1 + idx' = start + (idx' + 1) by omega] using ih

private theorem checkTranspose_get (byN : List (List ℕ)) :
    ∀ (l : List (List ℕ)) (start : ℕ), checkTranspose byN start l = true →
      ∀ idx < l.length, ∀ j ∈ l.getD idx [], start + idx ∈ byN.getD j []
  | [], _, _, idx, hidx, _, _ => by simp at hidx
  | x :: xs, start, h, idx, hidx, j, hj => by
    simp only [checkTranspose, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    cases idx with
    | zero => simpa using h.1 j hj
    | succ idx' =>
      have ih := checkTranspose_get byN xs (start + 1) h.2 idx' (by simpa using hidx) j hj
      simpa [show start + 1 + idx' = start + (idx' + 1) by omega] using ih

private theorem checkAllCRT_get :
    ∀ (l1 l2 l3 : List (List ℕ)) (start : ℕ),
      l1.length = l2.length → l2.length = l3.length →
      checkAllCRT start l1 l2 l3 = true →
      ∀ idx < l1.length,
        checkCRTForN (2 * (start + idx) + 3) (l1.getD idx []) (l2.getD idx []) (l3.getD idx []) = true
  | [], _, _, _, _, _, _, idx, hidx => by simp at hidx
  | _ :: _, [], _, _, h12, _, _, _, _ => by simp at h12
  | _ :: _, _ :: _, [], _, _, h23, _, _, _ => by simp at h23
  | a :: t1, b :: t2, c :: t3, start, h12, h23, h, idx, hidx => by
    simp only [checkAllCRT, Bool.and_eq_true] at h
    cases idx with
    | zero => simpa using h.1
    | succ idx' =>
      have ih := checkAllCRT_get t1 t2 t3 (start + 1) (by simpa using h12) (by simpa using h23)
        h.2 idx' (by simpa using hidx)
      simpa [show start + 1 + idx' = start + (idx' + 1) by omega] using ih

private theorem checkResRange_split3 (P a b : ℕ) (l : List (List ℕ))
    (ha : a ≤ l.length) (hb : a + b ≤ l.length)
    (h1 : checkResRange P 0 (l.take a) = true)
    (h2 : checkResRange P a ((l.drop a).take b) = true)
    (h3 : checkResRange P (a + b) (l.drop (a + b)) = true) :
    checkResRange P 0 l = true := by
  have heq : l = l.take a ++ ((l.drop a).take b ++ l.drop (a + b)) := by
    have hdrop : l.drop a = (l.drop a).take b ++ (l.drop a).drop b := (List.take_append_drop b _).symm
    rw [List.drop_drop] at hdrop
    rw [← hdrop, List.take_append_drop]
  rw [heq, checkResRange_append, checkResRange_append]
  have hl1 : (l.take a).length = a := by rw [List.length_take, Nat.min_eq_left ha]
  have hl2 : ((l.drop a).take b).length = b := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  rw [zero_add, hl1, hl2, h1, h2, h3]
  rfl

private theorem root_mem_byN (P : ℕ) (hP : 0 < P) (byR byN : List (List ℕ))
    (hlen : byR.length = P)
    (hR : checkResRange P 0 byR = true)
    (hT : checkTranspose byN 0 byR = true)
    (n dN : ℕ) (hn3 : 3 ≤ n) (hn300 : n ≤ 299) (hodd : n % 2 = 1)
    (heval0 : (polyS n).eval (1 - (dN : ℤ)) = 0) :
    dN % P ∈ byN.getD ((n - 3) / 2) [] := by
  let r := dN % P
  have hr_lt : r < P := Nat.mod_lt dN hP
  have h1 := checkResRange_get P byR 0 hR r (by omega)
  rw [zero_add] at h1
  unfold checkOneRes at h1
  have hx : (1 - (dN : ℤ)) ≡ (((P + 1 - r) % P : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
    have hr_le : r ≤ P + 1 := by omega
    have hsub : ((P + 1 - r : ℕ) : ℤ) = (P : ℤ) + 1 - (r : ℤ) := by
      rw [Int.ofNat_sub hr_le]; push_cast; rfl
    have hmod : (((P + 1 - r) % P : ℕ) : ℤ) ≡ ((P + 1 - r : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
      rw [Int.ModEq, Int.natCast_mod, Int.emod_emod]
    refine (?_ : (1 - (dN : ℤ)) ≡ ((P + 1 - r : ℕ) : ℤ) [ZMOD (P : ℤ)]).trans hmod.symm
    rw [hsub]
    have hd_mod : (dN : ℤ) ≡ (r : ℤ) [ZMOD (P : ℤ)] := by
      change (dN : ℤ) ≡ ((dN % P : ℕ) : ℤ) [ZMOD (P : ℤ)]
      rw [Int.ModEq, Int.natCast_mod, Int.emod_emod]
    have h1P : (1 : ℤ) ≡ (P : ℤ) + 1 [ZMOD (P : ℤ)] := by
      rw [Int.ModEq, add_comm, Int.add_emod_right]
    exact h1P.sub hd_mod
  have h0 : (polyS 0).eval (1 - (dN : ℤ)) ≡ (1 : ℤ) [ZMOD (P : ℤ)] := by rw [eval_S0]
  have h1' : (polyS 1).eval (1 - (dN : ℤ)) ≡ (((P + 1 - r) % P : ℕ) : ℤ) [ZMOD (P : ℤ)] := by
    rw [eval_S1]; exact hx
  have hj_mem := checkResLoop_sound P ((P + 1 - r) % P) hP (byR.getD r []) (1 - (dN : ℤ)) hx
    300 0 1 ((P + 1 - r) % P) h0 h1' h1 n (Nat.zero_le _) (by omega) hn3 hodd heval0
  have ht := checkTranspose_get byN byR 0 hT r (by omega) ((n - 3) / 2) hj_mem
  simpa using ht

private theorem crtVal_eq (d : ℕ) (hd : d < M) :
    crtVal (d % P1) (d % P2) (d % P3) = d := by
  let v := (d % P1) * C1 + (d % P2) * C2 + (d % P3) * C3
  have h1 : v ≡ d [MOD P1] := by
    have hc1 : C1 ≡ 1 [MOD P1] := by decide
    have hc2 : C2 ≡ 0 [MOD P1] := by decide
    have hc3 : C3 ≡ 0 [MOD P1] := by decide
    have hm : v ≡ (d % P1) * 1 + (d % P2) * 0 + (d % P3) * 0 [MOD P1] :=
      ((hc1.mul_left _).add (hc2.mul_left _)).add (hc3.mul_left _)
    simpa [Nat.ModEq] using hm
  have h2 : v ≡ d [MOD P2] := by
    have hc1 : C1 ≡ 0 [MOD P2] := by decide
    have hc2 : C2 ≡ 1 [MOD P2] := by decide
    have hc3 : C3 ≡ 0 [MOD P2] := by decide
    have hm : v ≡ (d % P1) * 0 + (d % P2) * 1 + (d % P3) * 0 [MOD P2] :=
      ((hc1.mul_left _).add (hc2.mul_left _)).add (hc3.mul_left _)
    simpa [Nat.ModEq] using hm
  have h3 : v ≡ d [MOD P3] := by
    have hc1 : C1 ≡ 0 [MOD P3] := by decide
    have hc2 : C2 ≡ 0 [MOD P3] := by decide
    have hc3 : C3 ≡ 1 [MOD P3] := by decide
    have hm : v ≡ (d % P1) * 0 + (d % P2) * 0 + (d % P3) * 1 [MOD P3] :=
      ((hc1.mul_left _).add (hc2.mul_left _)).add (hc3.mul_left _)
    simpa [Nat.ModEq] using hm
  have h12 : v ≡ d [MOD P1 * P2] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime P1 P2)).mp ⟨h1, h2⟩
  have h123 : v ≡ d [MOD P1 * P2 * P3] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (P1 * P2) P3)).mp ⟨h12, h3⟩
  have hM : M = P1 * P2 * P3 := by decide
  change v % M = d
  rw [hM, h123, Nat.mod_eq_of_lt (hM ▸ hd)]

private theorem H1_proof : OMA.R_OeisA217703_conjecture_1_R2_H2_R2_H2_R1.H1 := by
  intro n hn300 d hn3 hodd hnd hdlim _ hd4 hd3 _ _ heval0
  have hn_odd : n % 2 = 1 := by obtain ⟨k, rfl⟩ := hodd; omega
  have hn299 : n ≤ 299 := by omega
  have hd_pos : 0 ≤ d := by omega
  let dN : ℕ := d.toNat
  have hdN_eq : (dN : ℤ) = d := Int.toNat_of_nonneg hd_pos
  rw [← hdN_eq] at heval0
  have hR1 : checkResRange P1 0 byR1 = true :=
    checkResRange_split3 P1 105 105 byR1 (by rw [len_ok.1]; decide) (by rw [len_ok.1]; decide)
      checkR1_a checkR1_b checkR1_c
  have hR2 : checkResRange P2 0 byR2 = true :=
    checkResRange_split3 P2 106 106 byR2 (by rw [len_ok.2.1]; decide) (by rw [len_ok.2.1]; decide)
      checkR2_a checkR2_b checkR2_c
  have hR3 : checkResRange P3 0 byR3 = true :=
    checkResRange_split3 P3 113 113 byR3 (by rw [len_ok.2.2.1]; decide) (by rw [len_ok.2.2.1]; decide)
      checkR3_a checkR3_b checkR3_c
  have hm1 := root_mem_byN P1 (by decide) byR1 byN1 len_ok.1 hR1 checkT1_ok n dN hn3 hn299 hn_odd heval0
  have hm2 := root_mem_byN P2 (by decide) byR2 byN2 len_ok.2.1 hR2 checkT2_ok n dN hn3 hn299 hn_odd heval0
  have hm3 := root_mem_byN P3 (by decide) byR3 byN3 len_ok.2.2.1 hR3 checkT3_ok n dN hn3 hn299 hn_odd heval0
  let j := (n - 3) / 2
  have hj_lt : j < 149 := by omega
  have hcrt := checkAllCRT_get byN1 byN2 byN3 0
    (by rw [len_ok.2.2.2.1, len_ok.2.2.2.2.1])
    (by rw [len_ok.2.2.2.2.1, len_ok.2.2.2.2.2])
    checkCRT_ok j (by rw [len_ok.2.2.2.1]; exact hj_lt)
  rw [zero_add, show 2 * j + 3 = n by omega] at hcrt
  simp only [checkCRTForN, List.all_eq_true, decide_eq_true_eq] at hcrt
  have hforb := hcrt (dN % P1) hm1 (dN % P2) hm2 (dN % P3) hm3
  have hdN_lim : dN ≤ (2 * n - 1) * (2 * n - 1) := by
    have hlim' : (dN : ℤ) ≤ (2 * (n : ℤ) - 1) ^ 2 := by rw [hdN_eq]; exact hdlim
    have hsq : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
    have h1 : (dN : ℤ) ≤ ((2 * n - 1 : ℕ) : ℤ) * ((2 * n - 1 : ℕ) : ℤ) := by
      rw [hsq, ← sq]
      exact hlim'
    exact_mod_cast h1
  have hdN_ltM : dN < M := by
    have hmul : (2 * n - 1) * (2 * n - 1) ≤ 597 * 597 :=
      Nat.mul_le_mul (by omega) (by omega)
    unfold M
    omega
  rw [crtVal_eq dN hdN_ltM] at hforb
  apply hforb
  refine ⟨by omega, hdN_lim, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hd4
    omega
  · omega

end OMA.P_OeisA217703_conjecture_1_R2_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA217703_conjecture_1_R2_H2_R2_H2_R1.H1 :=
  OMA.P_OeisA217703_conjecture_1_R2_H2_R2_H2_R1_H1.H1_proof

module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 9/50`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 3/10` and stake `s = 4/25` (bold stake `9/50`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 40 states `node i / 50`
(`50 = 2^0 · 50`). Each state's bold value is `poly i / D` with `D` of degree
31; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 27. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node9_50 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | 8 => 9
  | 9 => 10
  | 10 => 12
  | 11 => 13
  | 12 => 14
  | 13 => 15
  | 14 => 16
  | 15 => 18
  | 16 => 19
  | 17 => 21
  | 18 => 22
  | 19 => 23
  | 20 => 24
  | 21 => 25
  | 22 => 27
  | 23 => 28
  | 24 => 30
  | 25 => 31
  | 26 => 32
  | 27 => 33
  | 28 => 34
  | 29 => 36
  | 30 => 37
  | 31 => 39
  | 32 => 40
  | 33 => 41
  | 34 => 42
  | 35 => 43
  | 36 => 45
  | 37 => 46
  | 38 => 48
  | 39 => 49
  | 40 => 0
  | 41 => 50
  | _ => 0

noncomputable def winIdx9_50 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 15
  | 9 => 16
  | 10 => 17
  | 11 => 18
  | 12 => 19
  | 13 => 20
  | 14 => 21
  | 15 => 22
  | 16 => 23
  | 17 => 24
  | 18 => 25
  | 19 => 26
  | 20 => 27
  | 21 => 28
  | 22 => 29
  | 23 => 30
  | 24 => 31
  | 25 => 32
  | 26 => 33
  | 27 => 34
  | 28 => 35
  | 29 => 36
  | 30 => 37
  | 31 => 38
  | 32 => 39
  | 33 => 41
  | 34 => 41
  | 35 => 41
  | 36 => 41
  | 37 => 41
  | 38 => 41
  | 39 => 41
  | _ => 40

noncomputable def loseIdx9_50 : ℕ → ℕ
  | 0 => 40
  | 1 => 40
  | 2 => 40
  | 3 => 40
  | 4 => 40
  | 5 => 40
  | 6 => 40
  | 7 => 40
  | 8 => 40
  | 9 => 0
  | 10 => 2
  | 11 => 3
  | 12 => 4
  | 13 => 5
  | 14 => 6
  | 15 => 8
  | 16 => 9
  | 17 => 10
  | 18 => 11
  | 19 => 12
  | 20 => 13
  | 21 => 14
  | 22 => 15
  | 23 => 16
  | 24 => 17
  | 25 => 18
  | 26 => 19
  | 27 => 20
  | 28 => 21
  | 29 => 22
  | 30 => 23
  | 31 => 24
  | 32 => 25
  | 33 => 26
  | 34 => 28
  | 35 => 29
  | 36 => 32
  | 37 => 34
  | 38 => 37
  | 39 => 38
  | _ => 40

noncomputable def dist9_50 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | _ => 0

/-- Common denominator `D` (degree 31) of every orbit value. -/
noncomputable def polyD9_50 : List ℤ := [.ofNat 1, .negSucc 16, .ofNat 141, .negSucc 753, .ofNat 2908, .negSucc 8607, .ofNat 20433, .negSucc 40478, .ofNat 69936, .negSucc 110367, .ofNat 164128, .negSucc 228714, .ofNat 285960, .negSucc 298531, .ofNat 226364, .negSucc 56650, .negSucc 176765, .ofNat 401847, .negSucc 538585, .ofNat 533542, .negSucc 385802, .ofNat 153650, .ofNat 69402, .negSucc 203978, .ofNat 227085, .negSucc 173569, .ofNat 99488, .negSucc 43307, .ofNat 14028, .negSucc 3207, .ofNat 464, .negSucc 31]

/-- Stripped excess numerator core `R` (degree 27). -/
noncomputable def polyR9_50 : List ℤ := [.ofNat 1, .negSucc 15, .ofNat 122, .negSucc 585, .ofNat 1975, .negSucc 4920, .ofNat 9283, .negSucc 13253, .ofNat 13681, .negSucc 7778, .negSucc 5850, .ofNat 28499, .negSucc 62104, .ofNat 104914, .negSucc 144314, .ofNat 157540, .negSucc 126444, .ofNat 55736, .ofNat 24855, .negSucc 80092, .ofNat 93399, .negSucc 73967, .ofNat 43685, .negSucc 19536, .ofNat 6493, .negSucc 1522, .ofNat 226, .negSucc 15]

noncomputable def bernR9_50 : List ℕ := [7392, 388164, 8182348, 102301544, 885233296, 5748144672, 29407850624, 122381396864, 423458912512, 1237355853312, 3087378130944, 6630050355200, 12319955640320, 19875230588928, 27880627175424, 34005572616192, 36002523054080, 32976728096768, 25997332971520, 17510754156544, 9976038817792, 4741717295104, 1845263073280, 572497330176, 136130330624, 23286775808, 2550136832, 134217728]

noncomputable def bernD9_50 : List ℕ := [2508800, 78400000, 1214489984, 12398968032, 93594747712, 555735685504, 2696706328832, 10971236650624, 38102372096256, 114446039931904, 300190194401280, 692548815857664, 1412681472303104, 2557387143528448, 4118805514338304, 5909477124538368, 7555585921581056, 8602879276875776, 8708970979000320, 7817747564068864, 6199286057402368, 4320520338145280, 2628919081566208, 1384623502262272, 624255561629696, 237424215064576, 74697534341120, 18917720326144, 3705483034624, 526670364672, 48318382080, 2147483648]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly9_50_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 364, .ofNat 1245, .negSucc 3690, .ofNat 9911, .negSucc 23662, .ofNat 48199, .negSucc 80792, .ofNat 108154, .negSucc 110965, .ofNat 78632, .negSucc 21142, .negSucc 36215, .ofNat 71415, .negSucc 78762, .ofNat 66408, .negSucc 46125, .ofNat 26677, .negSucc 12535, .ofNat 4562, .negSucc 1195, .ofNat 200, .negSucc 15]
noncomputable def poly9_50_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 364, .ofNat 1245, .negSucc 3690, .ofNat 9911, .negSucc 23662, .ofNat 48199, .negSucc 80792, .ofNat 108154, .negSucc 110965, .ofNat 78632, .negSucc 21142, .negSucc 36215, .ofNat 71415, .negSucc 78762, .ofNat 66408, .negSucc 46125, .ofNat 26677, .negSucc 12535, .ofNat 4562, .negSucc 1195, .ofNat 200, .negSucc 15]
noncomputable def poly9_50_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 43, .ofNat 316, .negSucc 1463, .ofNat 4882, .negSucc 12414, .ofNat 24922, .negSucc 40304, .ofNat 52842, .negSucc 55007, .ofNat 40823, .negSucc 8927, .negSucc 35468, .ofNat 80654, .negSucc 112126, .ofNat 119614, .negSucc 102871, .ofNat 71509, .negSucc 38922, .ofNat 15065, .negSucc 2742, .negSucc 1064, .ofNat 1076, .negSucc 421, .ofNat 88, .negSucc 7]
noncomputable def poly9_50_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 364, .ofNat 1245, .negSucc 3690, .ofNat 9911, .negSucc 23662, .ofNat 48199, .negSucc 80792, .ofNat 108154, .negSucc 110965, .ofNat 78632, .negSucc 21142, .negSucc 36215, .ofNat 71415, .negSucc 78762, .ofNat 66408, .negSucc 46125, .ofNat 26677, .negSucc 12535, .ofNat 4562, .negSucc 1195, .ofNat 200, .negSucc 15]
noncomputable def poly9_50_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 190, .negSucc 817, .ofNat 2468, .negSucc 5423, .ofNat 8604, .negSucc 8721, .ofNat 960, .ofNat 18856, .negSucc 51863, .ofNat 93841, .negSucc 132451, .ofNat 147372, .negSucc 119779, .ofNat 49476, .ofNat 36726, .negSucc 99698, .ofNat 116067, .negSucc 92652, .ofNat 54847, .negSucc 24321, .ofNat 7902, .negSucc 1779, .ofNat 248, .negSucc 15]
noncomputable def poly9_50_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 43, .ofNat 316, .negSucc 1463, .ofNat 4882, .negSucc 12414, .ofNat 24922, .negSucc 40304, .ofNat 52842, .negSucc 55007, .ofNat 40823, .negSucc 8927, .negSucc 35468, .ofNat 80654, .negSucc 112126, .ofNat 119614, .negSucc 102871, .ofNat 71509, .negSucc 38922, .ofNat 15065, .negSucc 2742, .negSucc 1064, .ofNat 1076, .negSucc 421, .ofNat 88, .negSucc 7]
noncomputable def poly9_50_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 97, .negSucc 438, .ofNat 1456, .negSucc 3779, .ofNat 8032, .negSucc 14391, .ofNat 22000, .negSucc 28121, .ofNat 27336, .negSucc 11946, .negSucc 24616, .ofNat 81136, .negSucc 142132, .ofNat 178939, .negSucc 163913, .ofNat 92155, .ofNat 7980, .negSucc 90317, .ofNat 122663, .negSucc 106385, .ofNat 67448, .negSucc 32055, .ofNat 11252, .negSucc 2775, .ofNat 432, .negSucc 31]
noncomputable def poly9_50_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 364, .ofNat 1245, .negSucc 3690, .ofNat 9911, .negSucc 23662, .ofNat 48199, .negSucc 80792, .ofNat 108154, .negSucc 110965, .ofNat 78632, .negSucc 21142, .negSucc 36215, .ofNat 71415, .negSucc 78762, .ofNat 66408, .negSucc 46125, .ofNat 26677, .negSucc 12535, .ofNat 4562, .negSucc 1195, .ofNat 200, .negSucc 15]
noncomputable def poly9_50_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 34, .ofNat 41, .negSucc 877, .ofNat 4287, .negSucc 12875, .ofNat 27351, .negSucc 42645, .ofNat 47854, .negSucc 33268, .negSucc 739, .ofNat 42686, .negSucc 77689, .ofNat 94610, .negSucc 87390, .ofNat 56118, .negSucc 10737, .negSucc 30167, .ofNat 50399, .negSucc 47372, .ofNat 31483, .negSucc 15429, .ofNat 5526, .negSucc 1379, .ofNat 216, .negSucc 15]
noncomputable def poly9_50_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 190, .negSucc 817, .ofNat 2468, .negSucc 5423, .ofNat 8604, .negSucc 8721, .ofNat 960, .ofNat 18856, .negSucc 51863, .ofNat 93841, .negSucc 132451, .ofNat 147372, .negSucc 119779, .ofNat 49476, .ofNat 36726, .negSucc 99698, .ofNat 116067, .negSucc 92652, .ofNat 54847, .negSucc 24321, .ofNat 7902, .negSucc 1779, .ofNat 248, .negSucc 15]
noncomputable def poly9_50_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 43, .ofNat 316, .negSucc 1463, .ofNat 4882, .negSucc 12414, .ofNat 24922, .negSucc 40304, .ofNat 52842, .negSucc 55007, .ofNat 40823, .negSucc 8927, .negSucc 35468, .ofNat 80654, .negSucc 112126, .ofNat 119614, .negSucc 102871, .ofNat 71509, .negSucc 38922, .ofNat 15065, .negSucc 2742, .negSucc 1064, .ofNat 1076, .negSucc 421, .ofNat 88, .negSucc 7]
noncomputable def poly9_50_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 59, .ofNat 439, .negSucc 2059, .ofNat 6887, .negSucc 17234, .ofNat 32879, .negSucc 47096, .ofNat 46066, .negSucc 15626, .negSucc 46963, .ofNat 125493, .negSucc 189562, .ofNat 210406, .negSucc 177143, .ofNat 102174, .negSucc 12873, .negSucc 62920, .ofNat 107725, .negSucc 117596, .ofNat 100004, .negSucc 68946, .ofNat 38485, .negSucc 17033, .ofNat 5758, .negSucc 1395, .ofNat 216, .negSucc 15]
noncomputable def poly9_50_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 97, .negSucc 438, .ofNat 1456, .negSucc 3779, .ofNat 8032, .negSucc 14391, .ofNat 22000, .negSucc 28121, .ofNat 27336, .negSucc 11946, .negSucc 24616, .ofNat 81136, .negSucc 142132, .ofNat 178939, .negSucc 163913, .ofNat 92155, .ofNat 7980, .negSucc 90317, .ofNat 122663, .negSucc 106385, .ofNat 67448, .negSucc 32055, .ofNat 11252, .negSucc 2775, .ofNat 432, .negSucc 31]
noncomputable def poly9_50_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 98, .negSucc 451, .ofNat 1532, .negSucc 4023, .ofNat 8381, .negSucc 13812, .ofNat 17368, .negSucc 14592, .ofNat 2673, .ofNat 15908, .negSucc 33380, .ofNat 41864, .negSucc 39210, .ofNat 29989, .negSucc 21859, .ofNat 21571, .negSucc 31826, .ofNat 48549, .negSucc 61597, .ofNat 61730, .negSucc 48334, .ofNat 29326, .negSucc 13568, .ofNat 4647, .negSucc 1114, .ofNat 168, .negSucc 11]
noncomputable def poly9_50_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 364, .ofNat 1245, .negSucc 3690, .ofNat 9911, .negSucc 23662, .ofNat 48199, .negSucc 80792, .ofNat 108154, .negSucc 110965, .ofNat 78632, .negSucc 21142, .negSucc 36215, .ofNat 71415, .negSucc 78762, .ofNat 66408, .negSucc 46125, .ofNat 26677, .negSucc 12535, .ofNat 4562, .negSucc 1195, .ofNat 200, .negSucc 15]
noncomputable def poly9_50_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 34, .ofNat 41, .negSucc 877, .ofNat 4287, .negSucc 12875, .ofNat 27351, .negSucc 42645, .ofNat 47854, .negSucc 33268, .negSucc 739, .ofNat 42686, .negSucc 77689, .ofNat 94610, .negSucc 87390, .ofNat 56118, .negSucc 10737, .negSucc 30167, .ofNat 50399, .negSucc 47372, .ofNat 31483, .negSucc 15429, .ofNat 5526, .negSucc 1379, .ofNat 216, .negSucc 15]
noncomputable def poly9_50_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 190, .negSucc 818, .ofNat 2482, .negSucc 5520, .ofNat 9053, .negSucc 10331, .ofNat 5896, .ofNat 5254, .negSucc 18289, .ofNat 21979, .negSucc 3459, .negSucc 41574, .ofNat 99340, .negSucc 140121, .ofNat 136501, .negSucc 84625, .ofNat 8436, .ofNat 57525, .negSucc 90323, .ofNat 88212, .negSucc 64900, .ofNat 37433, .negSucc 16849, .ofNat 5742, .negSucc 1395, .ofNat 216, .negSucc 15]
noncomputable def poly9_50_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 43, .ofNat 313, .negSucc 1416, .ofNat 4522, .negSucc 10634, .ofNat 18576, .negSucc 23007, .ofNat 15505, .ofNat 10219, .negSucc 52323, .ofNat 98922, .negSucc 131299, .ofNat 130405, .negSucc 85585, .ofNat 3491, .ofNat 89909, .negSucc 160231, .ofNat 183563, .negSucc 159315, .ofNat 107689, .negSucc 55052, .ofNat 18884, .negSucc 2099, .negSucc 2052, .ofNat 1490, .negSucc 509, .ofNat 96, .negSucc 7]
noncomputable def poly9_50_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 60, .ofNat 453, .negSucc 2156, .ofNat 7336, .negSucc 18844, .ofNat 37815, .negSucc 60698, .ofNat 79640, .negSucc 87488, .ofNat 82028, .negSucc 63453, .ofNat 29557, .ofNat 20808, .negSucc 77368, .ofNat 117247, .negSucc 120504, .ofNat 87257, .negSucc 37445, .negSucc 5062, .ofNat 27201, .negSucc 29733, .ofNat 21387, .negSucc 11275, .ofNat 4362, .negSucc 1179, .ofNat 200, .negSucc 15]
noncomputable def poly9_50_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 95, .negSucc 408, .ofNat 1238, .negSucc 2771, .ofNat 4746, .negSucc 6499, .ofNat 7972, .negSucc 10795, .ofNat 17654, .negSucc 29842, .ofNat 46103, .negSucc 64568, .ofNat 84160, .negSucc 100884, .ofNat 103238, .negSucc 77100, .ofNat 20730, .ofNat 46107, .negSucc 93102, .ofNat 102334, .negSucc 80051, .ofNat 47113, .negSucc 20971, .ofNat 6906, .negSucc 1595, .ofNat 232, .negSucc 15]
noncomputable def poly9_50_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 95, .negSucc 404, .ofNat 1172, .negSucc 2243, .ofNat 2035, .ofNat 3484, .negSucc 19968, .ofNat 50634, .negSucc 90473, .ofNat 123758, .negSucc 129211, .ofNat 91615, .negSucc 12669, .negSucc 86133, .ofNat 170921, .negSucc 210169, .ofNat 190659, .negSucc 125831, .ofNat 48834, .ofNat 7742, .negSucc 30526, .ofNat 27648, .negSucc 15709, .ofNat 6145, .negSucc 1624, .ofNat 264, .negSucc 19]
noncomputable def poly9_50_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 99, .negSucc 475, .ofNat 1781, .negSucc 5585, .ofNat 15147, .negSucc 35474, .ofNat 70623, .negSucc 117184, .ofNat 158276, .negSucc 166423, .ofNat 117915, .negSucc 8472, .negSucc 141968, .ofNat 294684, .negSucc 399834, .ofNat 409261, .negSucc 302194, .ofNat 110852, .ofNat 85762, .negSucc 208418, .ofNat 227853, .negSucc 173633, .ofNat 99488, .negSucc 43307, .ofNat 14028, .negSucc 3207, .ofNat 464, .negSucc 31]
noncomputable def poly9_50_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 45, .negSucc 2, .negSucc 884, .ofNat 5206, .negSucc 18040, .ofNat 44514, .negSucc 82872, .ofNat 117851, .negSucc 123768, .ofNat 80383, .ofNat 10157, .negSucc 121115, .ofNat 214986, .negSucc 259690, .ofNat 238119, .negSucc 154246, .ofNat 36688, .ofNat 69829, .negSucc 127939, .ofNat 129255, .negSucc 94285, .ofNat 52439, .negSucc 22335, .ofNat 7122, .negSucc 1611, .ofNat 232, .negSucc 15]
noncomputable def poly9_50_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 220, .negSucc 1036, .ofNat 3490, .negSucc 8806, .ofNat 16945, .negSucc 24359, .ofNat 23222, .negSucc 4427, .negSucc 36185, .ofNat 92699, .negSucc 149164, .ofNat 184718, .negSucc 180483, .ofNat 127030, .negSucc 32754, .negSucc 71875, .ofNat 144861, .negSucc 158240, .ofNat 118396, .negSucc 59287, .ofNat 14268, .ofNat 5209, .negSucc 7167, .ofNat 3714, .negSucc 1131, .ofNat 200, .negSucc 15]
noncomputable def poly9_50_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 46, .ofNat 360, .negSucc 1776, .ofNat 6302, .negSucc 16980, .ofNat 35873, .negSucc 60344, .ofNat 80732, .negSucc 82927, .ofNat 55526, .ofNat 3091, .negSucc 81548, .ofNat 156946, .negSucc 201708, .ofNat 196272, .negSucc 141831, .ofNat 62254, .ofNat 9182, .negSucc 48883, .ofNat 53701, .negSucc 37244, .ofNat 17206, .negSucc 4240, .negSucc 554, .ofNat 980, .negSucc 413, .ofNat 88, .negSucc 7]
noncomputable def poly9_50_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 64, .ofNat 517, .negSucc 2655, .ofNat 9835, .negSucc 27791, .ofNat 61937, .negSucc 110812, .ofNat 159616, .negSucc 180651, .ofNat 143721, .negSucc 32116, .negSucc 142899, .ofNat 335864, .negSucc 477337, .ofNat 504797, .negSucc 399822, .ofNat 202305, .ofNat 12601, .negSucc 175708, .ofNat 252523, .negSucc 247334, .ofNat 190338, .negSucc 118707, .ofNat 59881, .negSucc 23971, .ofNat 7354, .negSucc 1627, .ofNat 232, .negSucc 15]
noncomputable def poly9_50_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 110, .negSucc 519, .ofNat 1774, .negSucc 4666, .ofNat 9982, .negSucc 18311, .ofNat 30396, .negSucc 47187, .ofNat 67776, .negSucc 85300, .ofNat 85386, .negSucc 51898, .negSucc 21592, .ofNat 122384, .negSucc 217833, .ofNat 265752, .negSucc 235338, .ofNat 130282, .ofNat 5195, .negSucc 110646, .ofNat 148997, .negSucc 126720, .ofNat 78532, .negSucc 36401, .ofNat 12432, .negSucc 2975, .ofNat 448, .negSucc 31]
noncomputable def poly9_50_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 110, .negSucc 516, .ofNat 1722, .negSucc 4227, .ofNat 7591, .negSucc 8920, .ofNat 2225, .ofNat 19453, .negSucc 58512, .ofNat 106492, .negSucc 142446, .ofNat 140904, .negSucc 87914, .negSucc 5058, .ofNat 101721, .negSucc 158320, .ofNat 147228, .negSucc 72433, .negSucc 31541, .ofNat 117889, .negSucc 153854, .ofNat 137713, .negSucc 93370, .ofNat 49040, .negSucc 19840, .ofNat 6026, .negSucc 1302, .ofNat 180, .negSucc 11]
noncomputable def poly9_50_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 113, .negSucc 572, .ofNat 2230, .negSucc 7195, .ofNat 20083, .negSucc 49076, .ofNat 104197, .negSucc 189046, .ofNat 287268, .negSucc 355370, .ofNat 337035, .negSucc 198070, .negSucc 42193, .ofNat 309757, .negSucc 507465, .ofNat 559439, .negSucc 447365, .ofNat 223386, .ofNat 12959, .negSucc 169205, .ofNat 210755, .negSucc 167875, .ofNat 98092, .negSucc 43091, .ofNat 14012, .negSucc 3207, .ofNat 464, .negSucc 31]
noncomputable def poly9_50_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 56, .negSucc 46, .negSucc 891, .ofNat 6125, .negSucc 23205, .ofNat 61677, .negSucc 123099, .ofNat 187848, .negSucc 214268, .ofNat 161506, .negSucc 22371, .negSucc 164541, .ofNat 335362, .negSucc 431990, .ofNat 420120, .negSucc 297755, .ofNat 103544, .ofNat 89259, .negSucc 208506, .ofNat 227027, .negSucc 173141, .ofNat 99352, .negSucc 43291, .ofNat 14028, .negSucc 3207, .ofNat 464, .negSucc 31]
noncomputable def poly9_50_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 250, .negSucc 1254, .ofNat 4499, .negSucc 12107, .ofNat 24948, .negSucc 38933, .ofNat 42607, .negSucc 20655, .negSucc 35543, .ofNat 116243, .negSucc 189433, .ofNat 210157, .negSucc 142368, .negSucc 13884, .ofNat 206707, .negSucc 348498, .ofNat 365988, .negSucc 251302, .ofNat 69307, .ofNat 88561, .negSucc 164267, .ofNat 158322, .negSucc 109501, .ofNat 57997, .negSucc 23723, .ofNat 7338, .negSucc 1627, .ofNat 232, .negSucc 15]
noncomputable def poly9_50_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 49, .ofNat 407, .negSucc 2133, .ofNat 8032, .negSucc 22919, .ofNat 51030, .negSucc 89555, .ofNat 122316, .negSucc 121440, .ofNat 60812, .ofNat 65634, .negSucc 232794, .ofNat 387168, .negSucc 463413, .ofNat 412263, .negSucc 230908, .negSucc 24163, .ofNat 259323, .negSucc 392678, .ofNat 396580, .negSucc 304249, .ofNat 179948, .negSucc 78177, .ofNat 20429, .ofNat 933, .negSucc 3956, .ofNat 2088, .negSucc 613, .ofNat 104, .negSucc 7]
noncomputable def poly9_50_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 68, .ofNat 582, .negSucc 3169, .ofNat 12445, .negSucc 37284, .ofNat 88118, .negSucc 167472, .ofNat 258130, .negSucc 320990, .ofNat 310850, .negSucc 201633, .ofNat 2582, .ofNat 242853, .negSucc 468588, .ofNat 602974, .negSucc 594438, .ofNat 440057, .negSucc 195160, .negSucc 51005, .ofNat 220140, .negSucc 279598, .ofNat 247273, .negSucc 169828, .ofNat 92544, .negSucc 39609, .ofNat 12896, .negSucc 3007, .ofNat 448, .negSucc 31]
noncomputable def poly9_50_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 125, .negSucc 628, .ofNat 2278, .negSucc 6313, .ofNat 13992, .negSucc 25829, .ofNat 41642, .negSucc 61659, .ofNat 86544, .negSucc 113750, .ofNat 132883, .negSucc 127844, .ofNat 89079, .negSucc 26344, .negSucc 32788, .ofNat 61629, .negSucc 54999, .ofNat 32451, .negSucc 20181, .ofNat 28563, .negSucc 46439, .ofNat 55665, .negSucc 48632, .ofNat 31683, .negSucc 15445, .ofNat 5526, .negSucc 1379, .ofNat 216, .negSucc 15]
noncomputable def poly9_50_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 125, .negSucc 625, .ofNat 2222, .negSucc 5804, .ofNat 11007, .negSucc 13199, .ofNat 776, .ofNat 42906, .negSucc 129115, .ofNat 247600, .negSucc 356678, .ofNat 393874, .negSucc 308741, .ofNat 99226, .ofNat 175185, .negSucc 415375, .ofNat 528319, .negSucc 473262, .ofNat 284949, .negSucc 56776, .negSucc 112762, .ofNat 175982, .negSucc 151545, .ofNat 92398, .negSucc 41695, .ofNat 13796, .negSucc 3191, .ofNat 464, .negSucc 31]
noncomputable def poly9_50_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 128, .negSucc 685, .ofNat 2805, .negSucc 9452, .ofNat 27450, .negSucc 69809, .ofNat 154819, .negSucc 295144, .ofNat 475076, .negSucc 630831, .ofNat 661735, .negSucc 482409, .ofNat 84194, .ofNat 443253, .negSucc 944118, .ofNat 1253958, .negSucc 1256461, .ofNat 934842, .negSucc 400087, .negSucc 144115, .ofNat 504936, .negSucc 604147, .ofNat 499579, .negSucc 316213, .ofNat 156808, .negSucc 60543, .ofNat 17700, .negSucc 3703, .ofNat 496, .negSucc 31]
noncomputable def poly9_50_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 12, .ofNat 68, .negSucc 102, .negSucc 843, .ofNat 7007, .negSucc 29296, .ofNat 84924, .negSucc 185654, .ofNat 315235, .negSucc 414992, .ofNat 403126, .negSucc 226523, .negSucc 94315, .ofNat 466635, .negSucc 768092, .ofNat 894797, .negSucc 795565, .ofNat 495910, .negSucc 101675, .negSucc 241647, .ofNat 424796, .negSucc 430336, .ofNat 322893, .negSucc 190016, .ofNat 88803, .negSucc 32665, .ofNat 9198, .negSucc 1875, .ofNat 248, .negSucc 15]
noncomputable def poly9_50_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 33, .ofNat 282, .negSucc 1504, .ofNat 5756, .negSucc 16634, .ofNat 37245, .negSucc 64685, .ofNat 83912, .negSucc 68237, .negSucc 7893, .ofNat 148001, .negSucc 318318, .ofNat 452021, .negSucc 476251, .ofNat 351317, .negSucc 100806, .negSucc 188713, .ofNat 405109, .negSucc 468039, .ofNat 372409, .negSucc 188075, .ofNat 13416, .ofNat 84766, .negSucc 100442, .ofNat 70374, .negSucc 34605, .ofNat 12184, .negSucc 2959, .ofNat 448, .negSucc 31]
noncomputable def poly9_50_s38 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 52, .ofNat 457, .negSucc 2540, .ofNat 10169, .negSucc 30998, .ofNat 74313, .negSucc 142409, .ofNat 218534, .negSucc 262517, .ofNat 224472, .negSucc 72819, .negSucc 180359, .ofNat 471808, .negSucc 701908, .ofNat 770918, .negSucc 628889, .ofNat 313940, .ofNat 55237, .negSucc 339606, .ofNat 454646, .negSucc 406834, .ofNat 270894, .negSucc 132628, .ofNat 41876, .negSucc 2752, .negSucc 5491, .ofNat 3482, .negSucc 1115, .ofNat 200, .negSucc 15]
noncomputable def poly9_50_s39 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 72, .ofNat 651, .negSucc 3751, .ofNat 15618, .negSucc 49775, .ofNat 125745, .negSucc 257201, .ofNat 430880, .negSucc 591419, .ofNat 651118, .negSucc 526006, .ofNat 178420, .ofNat 353636, .negSucc 947352, .ofNat 1416176, .negSucc 1576573, .ofNat 1344677, .negSucc 797288, .ofNat 138698, .ofNat 408450, .negSucc 707830, .ofNat 747131, .negSucc 607501, .ofNat 401590, .negSucc 218198, .ofNat 96749, .negSucc 34333, .ofNat 9430, .negSucc 1891, .ofNat 248, .negSucc 15]

noncomputable def poly9_50 : ℕ → List ℤ
  | 0 => poly9_50_s0
  | 1 => poly9_50_s1
  | 2 => poly9_50_s2
  | 3 => poly9_50_s3
  | 4 => poly9_50_s4
  | 5 => poly9_50_s5
  | 6 => poly9_50_s6
  | 7 => poly9_50_s7
  | 8 => poly9_50_s8
  | 9 => poly9_50_s9
  | 10 => poly9_50_s10
  | 11 => poly9_50_s11
  | 12 => poly9_50_s12
  | 13 => poly9_50_s13
  | 14 => poly9_50_s14
  | 15 => poly9_50_s15
  | 16 => poly9_50_s16
  | 17 => poly9_50_s17
  | 18 => poly9_50_s18
  | 19 => poly9_50_s19
  | 20 => poly9_50_s20
  | 21 => poly9_50_s21
  | 22 => poly9_50_s22
  | 23 => poly9_50_s23
  | 24 => poly9_50_s24
  | 25 => poly9_50_s25
  | 26 => poly9_50_s26
  | 27 => poly9_50_s27
  | 28 => poly9_50_s28
  | 29 => poly9_50_s29
  | 30 => poly9_50_s30
  | 31 => poly9_50_s31
  | 32 => poly9_50_s32
  | 33 => poly9_50_s33
  | 34 => poly9_50_s34
  | 35 => poly9_50_s35
  | 36 => poly9_50_s36
  | 37 => poly9_50_s37
  | 38 => poly9_50_s38
  | 39 => poly9_50_s39
  | 40 => []
  | 41 => polyD9_50
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit9_50 : OrbitCert where
  a := 9
  b := 50
  k := 0
  n := 40
  node := node9_50
  win := winIdx9_50
  lose := loseIdx9_50
  dist := dist9_50
  poly := poly9_50
  polyD := polyD9_50

theorem orbit9_50_graph : orbit9_50.checkGraph = true := by
  decide +kernel

theorem orbit9_50_harmonic_part1 :
    (List.range' 0 20).all orbit9_50.harmonicAt = true := by
  decide +kernel

theorem orbit9_50_harmonic_part2 :
    (List.range' 20 20).all orbit9_50.harmonicAt = true := by
  decide +kernel

theorem orbit9_50_harmonic : ∀ i < orbit9_50.n, orbit9_50.harmonicAt i = true := by
  intro i hi
  have hn : orbit9_50.n = 40 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40)) with h | h
  · exact range'_all_apply orbit9_50_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit9_50_harmonic_part2 (by omega) (by omega)

theorem orbit9_50_excess :
    zpolyEq (orbit9_50.excessPoly 13 19 6)
      (zpolyShift 5 (zpolyMulOneSub2W polyR9_50)) = true := by
  decide +kernel

theorem polyR9_50_bern : bernCert polyR9_50 bernR9_50 = true := by
  decide +kernel

theorem polyD9_50_bern : bernCert polyD9_50 bernD9_50 = true := by
  decide +kernel

theorem polyR9_50_quarter : homogQuarter polyR9_50 = (941612476135968, 28) := by
  decide +kernel

theorem polyD9_50_quarter : homogQuarter polyD9_50 = (253344320065214080, 32) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{9/50} ⊆ S_{9/50}`: the cap is obstructed. -/
theorem coarseGrid_subset_9_50 :
    CoarseGrid 50 ⊆ ReachableOneSubL ((9 : ℝ) / 50) := by
  have hmem : (9, 50) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (9, 50) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 9/50`. -/
theorem no_schweinsberg_9_50 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((9 : ℝ) / 50) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 9) (b := 50)
    (by omega) (by omega) coarseGrid_subset_9_50

theorem fortune_9_50_mem :
    ((3 : ℝ) / 10) ∈ Set.Ioo ((9 : ℝ) / 50) (1 - ((9 : ℝ) / 50)) := by
  constructor <;> norm_num

theorem stake_9_50_lt_boldStake :
    ((4 : ℝ) / 25) < boldStake ((9 : ℝ) / 50) ((3 : ℝ) / 10) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_9_50 :
    IsValidStake ((9 : ℝ) / 50) ((3 : ℝ) / 10) ((4 : ℝ) / 25) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR9_50_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR9_50 w :=
  zpolyEval_pos_of_bernCert polyR9_50_bern hw

lemma polyD9_50_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD9_50 w :=
  zpolyEval_pos_of_bernCert polyD9_50_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 9/50` at
`(3/10, 4/25)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_9_50_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 50) w Q) :
    bellmanExcess w Q ((3 : ℝ) / 10) ((4 : ℝ) / 25) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR9_50 w / zpolyEval polyD9_50 w :=
  orbit9_50.excess_eq orbit9_50_graph orbit9_50_harmonic
    (ix := 13) (ip := 19) (im := 6) (by decide) (by decide) (by decide)
    orbit9_50_excess
    (by rw [show orbit9_50.a = 9 from rfl, show orbit9_50.b = 50 from rfl]; norm_num)
    (by rw [show orbit9_50.node 13 = 15 from rfl, show orbit9_50.M = 50 from rfl]; norm_num)
    (by rw [show orbit9_50.node 19 = 23 from rfl, show orbit9_50.M = 50 from rfl]; norm_num)
    (by rw [show orbit9_50.node 6 = 7 from rfl, show orbit9_50.M = 50 from rfl]; norm_num)
    hw (polyD9_50_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_9_50_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((9 : ℝ) / 50) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((3 : ℝ) / 10) ((4 : ℝ) / 25) =
      29425389879249 / 63336080016303520 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_9_50_eq_rat hw hQ, zpolyEval_quarter polyR9_50_quarter,
    zpolyEval_quarter polyD9_50_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `4/25` strictly beats bold play at `3/10`. -/
theorem bellmanExcess_9_50_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 50) w Q) :
    0 < bellmanExcess w Q ((3 : ℝ) / 10) ((4 : ℝ) / 25) := by
  rw [bellmanExcess_9_50_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR9_50_pos hw
  have hD_pos := polyD9_50_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (9/50) w` has strictly positive
one-step Bellman excess at `(3/10, 4/25)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_9_50_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((9 : ℝ) / 50) w) ((3 : ℝ) / 10) ((4 : ℝ) / 25) :=
  bellmanExcess_9_50_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 9/50` (used in `Sturm50`). -/
theorem witness_9_50 :
    ∃ x s : ℝ, x ∈ DyadicOver 50 ∧ s ∈ DyadicOver 50 ∧
      0 < s ∧ s < boldStake ((9 : ℝ) / 50) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 50) w) x s :=
  ⟨((3 : ℝ) / 10), ((4 : ℝ) / 25),
    ⟨0, 15, by push_cast; norm_num⟩,
    ⟨0, 8, by push_cast; norm_num⟩,
    by norm_num, stake_9_50_lt_boldStake, fun _ hw => boldValue_9_50_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 9/50` (used in `Sturm50`). -/
theorem valid_witness_9_50 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((9 : ℝ) / 50) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 50) w) x s :=
  ⟨((3 : ℝ) / 10), ⟨by norm_num, by norm_num⟩, ((4 : ℝ) / 25), isValidStake_9_50,
    fun _ hw => boldValue_9_50_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/47`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 23/94` and stake `s = 15/94` (bold stake `8/47`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 42 states `node i / 94`
(`94 = 2^1 · 47`). Each state's bold value is `poly i / D` with `D` of degree
36; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 28. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_47 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 12
  | 6 => 14
  | 7 => 16
  | 8 => 18
  | 9 => 22
  | 10 => 23
  | 11 => 24
  | 12 => 28
  | 13 => 30
  | 14 => 32
  | 15 => 34
  | 16 => 38
  | 17 => 39
  | 18 => 40
  | 19 => 44
  | 20 => 46
  | 21 => 48
  | 22 => 50
  | 23 => 54
  | 24 => 55
  | 25 => 56
  | 26 => 60
  | 27 => 62
  | 28 => 64
  | 29 => 66
  | 30 => 70
  | 31 => 71
  | 32 => 72
  | 33 => 76
  | 34 => 78
  | 35 => 80
  | 36 => 82
  | 37 => 86
  | 38 => 87
  | 39 => 88
  | 40 => 90
  | 41 => 92
  | 42 => 0
  | 43 => 94
  | _ => 0

noncomputable def winIdx8_47 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 11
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
  | 34 => 43
  | 35 => 43
  | 36 => 43
  | 37 => 43
  | 38 => 43
  | 39 => 43
  | 40 => 43
  | 41 => 43
  | _ => 42

noncomputable def loseIdx8_47 : ℕ → ℕ
  | 0 => 42
  | 1 => 42
  | 2 => 42
  | 3 => 42
  | 4 => 42
  | 5 => 42
  | 6 => 42
  | 7 => 42
  | 8 => 0
  | 9 => 2
  | 10 => 3
  | 11 => 4
  | 12 => 5
  | 13 => 6
  | 14 => 7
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
  | 34 => 27
  | 35 => 29
  | 36 => 30
  | 37 => 34
  | 38 => 35
  | 39 => 36
  | 40 => 37
  | 41 => 40
  | _ => 42

noncomputable def dist8_47 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 3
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
  | 26 => 3
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | _ => 0

/-- Common denominator `D` (degree 36) of every orbit value. -/
noncomputable def polyD8_47 : List ℤ := [.ofNat 1, .negSucc 17, .ofNat 159, .negSucc 911, .ofNat 3801, .negSucc 12228, .ofNat 31547, .negSucc 67010, .ofNat 119675, .negSucc 183108, .ofNat 244943, .negSucc 293774, .ofNat 326253, .negSucc 347531, .ofNat 363818, .negSucc 373354, .ofNat 364154, .negSucc 321146, .ofNat 237994, .negSucc 125414, .ofNat 9776, .ofNat 78862, .negSucc 122691, .ofNat 125055, .negSucc 105214, .ofNat 83382, .negSucc 68585, .ofNat 58273, .negSucc 46752, .ofNat 32549, .negSucc 18694, .ofNat 8584, .negSucc 3060, .ofNat 816, .negSucc 152, .ofNat 18, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 28). -/
noncomputable def polyR8_47 : List ℤ := [.ofNat 1, .negSucc 17, .ofNat 157, .negSucc 880, .ofNat 3565, .negSucc 11058, .ofNat 27302, .negSucc 54956, .ofNat 91602, .negSucc 127469, .ofNat 148210, .negSucc 142694, .ofNat 110778, .negSucc 64355, .ofNat 19998, .ofNat 11092, .negSucc 27597, .ofNat 34546, .negSucc 36698, .ofNat 35391, .negSucc 30225, .ofNat 21995, .negSucc 13215, .ofNat 6385, .negSucc 2408, .ofNat 682, .negSucc 135, .ofNat 17, .negSucc 0]

noncomputable def bernR8_47 : List ℕ := [22625, 824498, 14541616, 165376208, 1363081360, 8675587488, 44355581568, 187074616704, 663209054208, 2003401586176, 5208361698304, 11738264113152, 23051673018368, 39578153615360, 59518742003712, 78428690579456, 90469814239232, 91141702811648, 79879512522752, 60565838888960, 39423756468224, 21804137578496, 10105034637312, 3850547232768, 1174656778240, 275783876608, 46774878208, 5100273664, 268435456]

noncomputable def bernD8_47 : List ℕ := [63402671, 2282496156, 40710256252, 478758570688, 4168701606128, 28614900502272, 161000929221568, 762340208669312, 3095310634100992, 10927346014282240, 33894919378257920, 93123755719241728, 228030875153756160, 500052790349455360, 985620422322552832, 1750824224772521984, 2808181113482248192, 4071473052600893440, 5338578158434123776, 6329582647821991936, 6780417998080442368, 6553145645201358848, 5702213965459750912, 4454588089007865856, 3112811103600508928, 1936740644106010624, 1066725526300786688, 516369673067954176, 217699967525978112, 79021040084189184, 24329655070752768, 6228997511839744, 1290229650554880, 207704618434560, 24378234372096, 1855425871872, 68719476736]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_47_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 97, .negSucc 439, .ofNat 1470, .negSucc 3874, .ofNat 8448, .negSucc 15725, .ofNat 25419, .negSucc 35708, .ofNat 42975, .negSucc 42913, .ofNat 33222, .negSucc 16014, .negSucc 2689, .ofNat 16897, .negSucc 24633, .ofNat 28031, .negSucc 29662, .ofNat 29647, .negSucc 26547, .ofNat 20180, .negSucc 12550, .ofNat 6215, .negSucc 2381, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 97, .negSucc 439, .ofNat 1470, .negSucc 3874, .ofNat 8448, .negSucc 15725, .ofNat 25419, .negSucc 35708, .ofNat 42975, .negSucc 42913, .ofNat 33222, .negSucc 16014, .negSucc 2689, .ofNat 16897, .negSucc 24633, .ofNat 28031, .negSucc 29662, .ofNat 29647, .negSucc 26547, .ofNat 20180, .negSucc 12550, .ofNat 6215, .negSucc 2381, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 189, .negSucc 802, .ofNat 2360, .negSucc 4931, .ofNat 7047, .negSucc 5275, .negSucc 3651, .ofNat 18433, .negSucc 30291, .ofNat 26251, .ofNat 1509, .negSucc 47159, .ofNat 92252, .negSucc 117424, .ofNat 115616, .negSucc 95409, .ofNat 72244, .negSucc 56128, .ofNat 46751, .negSucc 38470, .ofNat 28000, .negSucc 16811, .ofNat 8012, .negSucc 2939, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 62, .ofNat 489, .negSucc 2470, .ofNat 9096, .negSucc 25929, .ofNat 59508, .negSucc 112924, .ofNat 180551, .negSucc 246090, .ofNat 286897, .negSucc 283372, .ofNat 228961, .negSucc 135481, .ofNat 30218, .ofNat 55497, .negSucc 101331, .ofNat 107479, .negSucc 91130, .ofNat 72214, .negSucc 60279, .ofNat 52878, .negSucc 43853, .ofNat 31311, .negSucc 18291, .ofNat 8490, .negSucc 3046, .ofNat 815, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 97, .negSucc 439, .ofNat 1470, .negSucc 3874, .ofNat 8448, .negSucc 15725, .ofNat 25419, .negSucc 35708, .ofNat 42975, .negSucc 42913, .ofNat 33222, .negSucc 16014, .negSucc 2689, .ofNat 16897, .negSucc 24633, .ofNat 28031, .negSucc 29662, .ofNat 29647, .negSucc 26547, .ofNat 20180, .negSucc 12550, .ofNat 6215, .negSucc 2381, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 189, .negSucc 802, .ofNat 2360, .negSucc 4931, .ofNat 7047, .negSucc 5275, .negSucc 3651, .ofNat 18433, .negSucc 30291, .ofNat 26251, .ofNat 1509, .negSucc 47159, .ofNat 92252, .negSucc 117424, .ofNat 115616, .negSucc 95409, .ofNat 72244, .negSucc 56128, .ofNat 46751, .negSucc 38470, .ofNat 28000, .negSucc 16811, .ofNat 8012, .negSucc 2939, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 62, .ofNat 489, .negSucc 2470, .ofNat 9096, .negSucc 25929, .ofNat 59508, .negSucc 112924, .ofNat 180551, .negSucc 246090, .ofNat 286897, .negSucc 283372, .ofNat 228961, .negSucc 135481, .ofNat 30218, .ofNat 55497, .negSucc 101331, .ofNat 107479, .negSucc 91130, .ofNat 72214, .negSucc 60279, .ofNat 52878, .negSucc 43853, .ofNat 31311, .negSucc 18291, .ofNat 8490, .negSucc 3046, .ofNat 815, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 97, .negSucc 439, .ofNat 1470, .negSucc 3874, .ofNat 8448, .negSucc 15725, .ofNat 25419, .negSucc 35708, .ofNat 42975, .negSucc 42913, .ofNat 33222, .negSucc 16014, .negSucc 2689, .ofNat 16897, .negSucc 24633, .ofNat 28031, .negSucc 29662, .ofNat 29647, .negSucc 26547, .ofNat 20180, .negSucc 12550, .ofNat 6215, .negSucc 2381, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 80, .negSucc 298, .ofNat 716, .negSucc 969, .negSucc 100, .ofNat 4164, .negSucc 11925, .ofNat 21469, .negSucc 28444, .ofNat 28869, .negSucc 22227, .ofNat 11582, .negSucc 357, .negSucc 10434, .ofNat 21353, .negSucc 31726, .ofNat 39204, .negSucc 42204, .ofNat 41598, .negSucc 39198, .ofNat 35436, .negSucc 29491, .ofNat 21400, .negSucc 12945, .ofNat 6308, .negSucc 2395, .ofNat 681, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 222, .negSucc 1067, .ofNat 3728, .negSucc 9994, .ofNat 21239, .negSucc 36267, .ofNat 49542, .negSucc 52269, .ofNat 37738, .negSucc 8375, .negSucc 21540, .ofNat 32392, .negSucc 12409, .negSucc 32286, .ofNat 80134, .negSucc 108514, .ofNat 108837, .negSucc 89875, .ofNat 67735, .negSucc 52687, .ofNat 44355, .negSucc 37001, .ofNat 27256, .negSucc 16523, .ofNat 7934, .negSucc 2926, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 225, .negSucc 1119, .ofNat 4169, .negSucc 12419, .ofNat 30920, .negSucc 66072, .ofNat 122950, .negSucc 200317, .ofNat 285660, .negSucc 354926, .ofNat 380410, .negSucc 344182, .ofNat 249007, .negSucc 119002, .negSucc 10786, .ofNat 109413, .negSucc 161280, .ofNat 169247, .negSucc 149397, .ofNat 120498, .negSucc 94243, .ofNat 72695, .negSucc 53265, .ofNat 34870, .negSucc 19327, .ofNat 8709, .negSucc 3076, .ofNat 817, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 189, .negSucc 802, .ofNat 2360, .negSucc 4931, .ofNat 7047, .negSucc 5275, .negSucc 3651, .ofNat 18433, .negSucc 30291, .ofNat 26251, .ofNat 1509, .negSucc 47159, .ofNat 92252, .negSucc 117424, .ofNat 115616, .negSucc 95409, .ofNat 72244, .negSucc 56128, .ofNat 46751, .negSucc 38470, .ofNat 28000, .negSucc 16811, .ofNat 8012, .negSucc 2939, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 62, .ofNat 489, .negSucc 2470, .ofNat 9096, .negSucc 25929, .ofNat 59508, .negSucc 112924, .ofNat 180551, .negSucc 246090, .ofNat 286897, .negSucc 283372, .ofNat 228961, .negSucc 135481, .ofNat 30218, .ofNat 55497, .negSucc 101331, .ofNat 107479, .negSucc 91130, .ofNat 72214, .negSucc 60279, .ofNat 52878, .negSucc 43853, .ofNat 31311, .negSucc 18291, .ofNat 8490, .negSucc 3046, .ofNat 815, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 114, .negSucc 582, .ofNat 2259, .negSucc 7074, .ofNat 18597, .negSucc 41898, .ofNat 81805, .negSucc 139189, .ofNat 206976, .negSucc 269037, .ofNat 304274, .negSucc 294945, .ofNat 235682, .negSucc 138589, .ofNat 30744, .ofNat 56748, .negSucc 103586, .ofNat 109937, .negSucc 93202, .ofNat 73770, .negSucc 61512, .ofNat 53929, .negSucc 44668, .ofNat 31808, .negSucc 18511, .ofNat 8556, .negSucc 3058, .ofNat 816, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 97, .negSucc 439, .ofNat 1470, .negSucc 3874, .ofNat 8448, .negSucc 15725, .ofNat 25419, .negSucc 35708, .ofNat 42975, .negSucc 42913, .ofNat 33222, .negSucc 16014, .negSucc 2689, .ofNat 16897, .negSucc 24633, .ofNat 28031, .negSucc 29662, .ofNat 29647, .negSucc 26547, .ofNat 20180, .negSucc 12550, .ofNat 6215, .negSucc 2381, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 80, .negSucc 299, .ofNat 731, .negSucc 1080, .ofNat 436, .ofNat 2254, .negSucc 6580, .ofNat 9146, .negSucc 4270, .negSucc 12275, .ofNat 38900, .negSucc 67101, .ofNat 85531, .negSucc 86570, .ofNat 70590, .negSucc 45051, .ofNat 19617, .negSucc 673, .negSucc 11066, .ofNat 18495, .negSucc 23873, .ofNat 26703, .negSucc 25327, .ofNat 19785, .negSucc 12457, .ofNat 6201, .negSucc 2380, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 220, .negSucc 1037, .ofNat 3511, .negSucc 9002, .ofNat 18076, .negSucc 28975, .ofNat 37563, .negSucc 39946, .ofNat 36114, .negSucc 30460, .ofNat 27184, .negSucc 24150, .ofNat 12332, .ofNat 16382, .negSucc 59277, .ofNat 101162, .negSucc 124203, .ofNat 121150, .negSucc 99918, .ofNat 75685, .negSucc 58524, .ofNat 48220, .negSucc 39214, .ofNat 28288, .negSucc 16889, .ofNat 8025, .negSucc 2940, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 221, .negSucc 1052, .ofNat 3617, .negSucc 9459, .ofNat 19353, .negSucc 31046, .ofNat 37512, .negSucc 27884, .negSucc 7815, .ofNat 71715, .negSucc 152577, .ofNat 226087, .negSucc 263326, .ofNat 245440, .negSucc 176486, .ofNat 84134, .negSucc 4451, .negSucc 39563, .ofNat 49212, .negSucc 42846, .ofNat 38250, .negSucc 40462, .ofNat 43466, .negSucc 40294, .ofNat 30275, .negSucc 18072, .ofNat 8460, .negSucc 3044, .ofNat 815, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 28, .ofNat 204, .negSucc 913, .ofNat 2897, .negSucc 6841, .ofNat 12392, .negSucc 17598, .ofNat 20522, .negSucc 22711, .ofNat 30836, .negSucc 52432, .ofNat 87398, .negSucc 123295, .ofNat 141489, .negSucc 130749, .ofNat 96029, .negSucc 53878, .ofNat 19579, .ofNat 1565, .negSucc 12558, .ofNat 17724, .negSucc 18727, .ofNat 15919, .negSucc 10753, .ofNat 5657, .negSucc 2261, .ofNat 664, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 64, .ofNat 519, .negSucc 2687, .ofNat 10088, .negSucc 29092, .ofNat 66800, .negSucc 124903, .ofNat 192874, .negSucc 247714, .ofNat 264812, .negSucc 234647, .ofNat 172418, .negSucc 110739, .ofNat 78887, .negSucc 83914, .ofNat 108345, .negSucc 125561, .ofNat 119895, .negSucc 95439, .ofNat 68093, .negSucc 50001, .ofNat 41368, .negSucc 35159, .ofNat 26520, .negSucc 16333, .ofNat 7905, .negSucc 2924, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 110, .negSucc 515, .ofNat 1707, .negSucc 4114, .ofNat 7030, .negSucc 6872, .negSucc 3632, .ofNat 33243, .negSucc 86499, .ofNat 157604, .negSucc 228713, .ofNat 275324, .negSucc 276651, .ofNat 225853, .negSucc 134955, .ofNat 31469, .ofNat 53242, .negSucc 98873, .ofNat 105407, .negSucc 89574, .ofNat 70981, .negSucc 59228, .ofNat 52063, .negSucc 43356, .ofNat 31091, .negSucc 18225, .ofNat 8478, .negSucc 3045, .ofNat 815, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 112, .negSucc 550, .ofNat 2007, .negSucc 5784, .ofNat 13793, .negSucc 28048, .ofNat 49593, .negSucc 76853, .ofNat 104103, .negSucc 121597, .ofNat 119111, .negSucc 92150, .ofNat 46547, .ofNat 3572, .negSucc 44220, .ofNat 69562, .negSucc 82327, .ofNat 87341, .negSucc 85857, .ofNat 76375, .negSucc 59278, .ofNat 38946, .negSucc 21147, .ofNat 9277, .negSucc 3197, .ofNat 833, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 94, .negSucc 392, .ofNat 1110, .negSucc 2095, .ofNat 2122, .ofNat 1385, .negSucc 10845, .ofNat 25236, .negSucc 37665, .ofNat 37638, .negSucc 18413, .negSucc 16004, .ofNat 51721, .negSucc 74630, .ofNat 80667, .negSucc 76839, .ofNat 72697, .negSucc 71604, .ofNat 70342, .negSucc 65307, .ofNat 56923, .negSucc 47931, .ofNat 39600, .negSucc 31106, .ofNat 21888, .negSucc 13052, .ofNat 6323, .negSucc 2396, .ofNat 681, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 252, .negSucc 1289, .ofNat 4801, .negSucc 13798, .ofNat 31799, .negSucc 60209, .ofNat 95070, .negSucc 125756, .ofNat 137926, .negSucc 120468, .ofNat 73298, .negSucc 10985, .negSucc 41600, .ofNat 61184, .negSucc 39400, .negSucc 11258, .ofNat 64445, .negSucc 96201, .ofNat 98794, .negSucc 81925, .ofNat 61898, .negSucc 48822, .ofNat 42142, .negSucc 35969, .ofNat 26890, .negSucc 16432, .ofNat 7920, .negSucc 2925, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 253, .negSucc 1307, .ofNat 4962, .negSucc 14748, .ofNat 35942, .negSucc 74386, .ofNat 134505, .negSucc 216907, .ofNat 315452, .negSucc 414262, .ofNat 488009, .negSucc 509249, .ofNat 461266, .negSucc 347749, .ofNat 191523, .negSucc 24081, .negSucc 124651, .ofNat 231130, .negSucc 281315, .ofNat 275798, .negSucc 231645, .ofNat 174279, .negSucc 123472, .ofNat 85666, .negSucc 57860, .ofNat 36125, .negSucc 19576, .ofNat 8741, .negSucc 3078, .ofNat 817, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 30, .ofNat 234, .negSucc 1130, .ofNat 3889, .negSucc 10004, .ofNat 19684, .negSucc 29577, .ofNat 32845, .negSucc 24335, .ofNat 8751, .negSucc 3707, .ofNat 30855, .negSucc 98553, .ofNat 190158, .negSucc 270161, .ofNat 305706, .negSucc 286919, .ofNat 230605, .negSucc 166088, .ofNat 115814, .negSucc 85155, .ofNat 66494, .negSucc 50551, .ofNat 34058, .negSucc 19166, .ofNat 8690, .negSucc 3075, .ofNat 817, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 68, .ofNat 586, .negSucc 3239, .ofNat 13048, .negSucc 40659, .ofNat 101826, .negSucc 210341, .ofNat 365307, .negSucc 541190, .ofNat 691454, .negSucc 767635, .ofNat 742688, .negSucc 623073, .ofNat 443330, .negSucc 249614, .ofNat 83066, .ofNat 31267, .negSucc 88915, .ofNat 103170, .negSucc 95251, .ofNat 82492, .negSucc 71789, .ofNat 61572, .negSucc 48644, .ofNat 33269, .negSucc 18876, .ofNat 8612, .negSucc 3062, .ofNat 816, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 126, .negSucc 644, .ofNat 2404, .negSucc 6956, .ofNat 16364, .negSucc 32544, .ofNat 56863, .negSucc 90460, .ofNat 134495, .negSucc 188561, .ofNat 247300, .negSucc 297987, .ofNat 322568, .negSucc 304774, .ofNat 239316, .negSucc 137864, .ofNat 27238, .ofNat 61461, .negSucc 108116, .ofNat 113565, .negSucc 95991, .ofNat 76054, .negSucc 63378, .ofNat 55241, .negSucc 45385, .ofNat 32094, .negSucc 18589, .ofNat 8569, .negSucc 3059, .ofNat 816, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 127, .negSucc 661, .ofNat 2544, .negSucc 7694, .ofNat 19138, .negSucc 40371, .ofNat 73767, .negSucc 117998, .ofNat 165231, .negSucc 200281, .ofNat 205000, .negSucc 168286, .ofNat 95784, .negSucc 9752, .negSucc 63807, .ofNat 111093, .negSucc 134992, .ofNat 145035, .negSucc 145167, .ofNat 132570, .negSucc 106006, .ofNat 71677, .negSucc 39913, .ofNat 17874, .negSucc 6259, .ofNat 1649, .negSucc 306, .ofNat 36, .negSucc 1]
noncomputable def poly8_47_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 108, .negSucc 485, .ofNat 1490, .negSucc 3126, .ofNat 3934, .negSucc 131, .negSucc 12663, .ofNat 34071, .negSucc 53392, .ofNat 51055, .negSucc 10408, .negSucc 67180, .ofNat 157723, .negSucc 227263, .ofNat 252769, .negSucc 234000, .ofNat 188339, .negSucc 136273, .ofNat 90633, .negSucc 54914, .ofNat 27361, .negSucc 5562, .negSucc 10976, .ofNat 20924, .negSucc 23224, .ofNat 19190, .negSucc 12335, .ofNat 6185, .negSucc 2379, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 33, .ofNat 284, .negSucc 1539, .ofNat 6059, .negSucc 18347, .ofNat 44313, .negSucc 87288, .ofNat 142122, .negSucc 192295, .ofNat 215436, .negSucc 196529, .ofNat 139873, .negSucc 68630, .ofNat 9734, .ofNat 24701, .negSucc 43450, .ofNat 64401, .negSucc 95994, .ofNat 129164, .negSucc 146559, .ofNat 139143, .negSucc 113705, .ofNat 85387, .negSucc 64602, .ofNat 51465, .negSucc 40612, .ofNat 28745, .negSucc 16994, .ofNat 8040, .negSucc 2941, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 33, .ofNat 285, .negSucc 1558, .ofNat 6236, .negSucc 19418, .ofNat 49019, .negSucc 103199, .ofNat 184905, .negSucc 285466, .ofNat 380849, .negSucc 434331, .ofNat 408478, .negSucc 284956, .ofNat 82601, .ofNat 141664, .negSucc 317243, .ofNat 397845, .negSucc 385272, .ofNat 319716, .negSucc 246203, .ofNat 187022, .negSucc 139586, .ofNat 93182, .negSucc 44759, .ofNat 1737, .ofNat 25900, .negSucc 34444, .ofNat 28771, .negSucc 17791, .ofNat 8426, .negSucc 3042, .ofNat 815, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 32, .ofNat 265, .negSucc 1363, .ofNat 5007, .negSucc 13815, .ofNat 29423, .negSucc 48811, .ofNat 62836, .negSucc 62456, .ofNat 51985, .negSucc 57255, .ofNat 114124, .negSucc 238384, .ofNat 400852, .negSucc 534946, .ofNat 577945, .negSucc 513698, .ofNat 380513, .negSucc 239546, .ofNat 133828, .negSucc 71031, .ofNat 36211, .negSucc 14099, .negSucc 588, .ofNat 7506, .negSucc 7720, .ofNat 4843, .negSucc 2108, .ofNat 646, .negSucc 133, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 72, .ofNat 655, .negSucc 3823, .ofNat 16255, .negSucc 53435, .ofNat 141007, .negSucc 306234, .ofNat 557011, .negSucc 858968, .ofNat 1132043, .negSucc 1280162, .ofNat 1242148, .negSucc 1030139, .ofNat 726488, .negSucc 439241, .ofNat 245868, .negSucc 160992, .ofNat 144991, .negSucc 142286, .ofNat 120083, .negSucc 81040, .ofNat 46305, .negSucc 29797, .ofNat 27883, .negSucc 28410, .ofNat 23977, .negSucc 15626, .ofNat 7767, .negSucc 2907, .ofNat 798, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 16, .ofNat 142, .negSucc 769, .ofNat 3030, .negSucc 9179, .ofNat 22186, .negSucc 43689, .ofNat 70766, .negSucc 93700, .ofNat 97619, .negSucc 68818, .ofNat 3196, .ofNat 88330, .negSucc 181469, .ofNat 247201, .negSucc 263188, .ofNat 222944, .negSucc 139186, .ofNat 39688, .ofNat 43999, .negSucc 90715, .ofNat 98990, .negSucc 84501, .ofNat 66831, .negSucc 56050, .ofNat 50034, .negSucc 42353, .ofNat 30727, .negSucc 18134, .ofNat 8464, .negSucc 3044, .ofNat 815, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 16, .ofNat 143, .negSucc 788, .ofNat 3207, .negSucc 10252, .ofNat 26930, .negSucc 59949, .ofNat 115609, .negSucc 195640, .ofNat 291678, .negSucc 381238, .ofNat 430701, .negSucc 408995, .ofNat 307046, .negSucc 148450, .negSucc 20832, .ofNat 158886, .negSucc 248775, .ofNat 296925, .negSucc 314836, .ofNat 305769, .negSucc 268239, .ofNat 207331, .negSucc 138138, .ofNat 77968, .negSucc 36684, .ofNat 14124, .negSucc 4337, .ofNat 1023, .negSucc 173, .ofNat 19, .negSucc 0]
noncomputable def poly8_47_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 123, .negSucc 593, .ofNat 1977, .negSucc 4629, .ofNat 7140, .negSucc 4349, .negSucc 11926, .ofNat 46302, .negSucc 89474, .ofNat 113957, .negSucc 85712, .negSucc 11128, .ofNat 155314, .negSucc 294989, .ofNat 379121, .negSucc 389298, .ofNat 345846, .negSucc 285810, .ofNat 234935, .negSucc 196861, .ofNat 163011, .negSucc 127793, .ofNat 93878, .negSucc 66607, .ofNat 47482, .negSucc 33804, .ofNat 22605, .negSucc 13190, .ofNat 6340, .negSucc 2397, .ofNat 681, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 35, .ofNat 318, .negSucc 1823, .ofNat 7601, .negSucc 24438, .ofNat 62913, .negSucc 132886, .ofNat 234131, .negSucc 347575, .ofNat 436263, .negSucc 460212, .ofNat 398268, .negSucc 262397, .ofNat 94018, .ofNat 55316, .negSucc 146235, .ofNat 164986, .negSucc 124136, .ofNat 53460, .ofNat 14087, .negSucc 55852, .ofNat 67014, .negSucc 58436, .ofNat 46118, .negSucc 39499, .ofNat 37499, .negSucc 34114, .ofNat 26328, .negSucc 16312, .ofNat 7904, .negSucc 2924, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 35, .ofNat 319, .negSucc 1843, .ofNat 7797, .negSucc 25688, .ofNat 68730, .negSucc 153890, .ofNat 295234, .negSucc 494358, .ofNat 732262, .negSucc 966691, .ofNat 1138193, .negSucc 1187228, .ofNat 1079860, .negSucc 828851, .ofNat 491772, .negSucc 141427, .negSucc 169667, .ofNat 420286, .negSucc 601985, .ofNat 699468, .negSucc 696700, .ofNat 600626, .negSucc 450684, .ofNat 299489, .negSucc 183238, .ofNat 109082, .negSucc 65214, .ofNat 37910, .negSucc 19891, .ofNat 8777, .negSucc 3080, .ofNat 817, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s39 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 34, .ofNat 298, .negSucc 1628, .ofNat 6372, .negSucc 18835, .ofNat 43317, .negSucc 78500, .ofNat 112098, .negSucc 124879, .ofNat 109166, .negSucc 90342, .ofNat 126583, .negSucc 272947, .ofNat 530261, .negSucc 823658, .ofNat 1038265, .negSucc 1089566, .ofNat 973139, .negSucc 757071, .ofNat 530522, .negSucc 352934, .ofNat 237181, .negSucc 165749, .ofNat 116457, .negSucc 77103, .ofNat 45504, .negSucc 23013, .ofNat 9657, .negSucc 3246, .ofNat 836, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly8_47_s40 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 55, .ofNat 513, .negSucc 3053, .ofNat 13226, .negSucc 44268, .ofNat 118899, .negSucc 262810, .ofNat 486693, .negSucc 764815, .ofNat 1028782, .negSucc 1190250, .ofNat 1184734, .negSucc 1008197, .ofNat 720234, .negSucc 412056, .ofNat 162602, .negSucc 9924, .negSucc 51128, .ofNat 52182, .negSucc 29596, .ofNat 8922, .ofNat 175, .negSucc 395, .negSucc 659, .negSucc 2235, .ofNat 8413, .negSucc 13340, .ofNat 13690, .negSucc 10091, .ofNat 5522, .negSucc 2244, .ofNat 663, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly8_47_s41 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 76, .ofNat 728, .negSucc 4478, .ofNat 20081, .negSucc 69723, .ofNat 194715, .negSucc 448720, .ofNat 869179, .negSucc 1434617, .ofNat 2038541, .negSucc 2512807, .ofNat 2701238, .negSucc 2540463, .ofNat 2092250, .negSucc 1505645, .ofNat 938813, .negSucc 493673, .ofNat 196790, .negSucc 22103, .negSucc 72002, .ofNat 117381, .negSucc 131438, .ofNat 124484, .negSucc 105478, .ofNat 81806, .negSucc 57936, .ofNat 36519, .negSucc 19721, .ofNat 8767, .negSucc 3080, .ofNat 817, .negSucc 152, .ofNat 18, .negSucc 0]

noncomputable def poly8_47 : ℕ → List ℤ
  | 0 => poly8_47_s0
  | 1 => poly8_47_s1
  | 2 => poly8_47_s2
  | 3 => poly8_47_s3
  | 4 => poly8_47_s4
  | 5 => poly8_47_s5
  | 6 => poly8_47_s6
  | 7 => poly8_47_s7
  | 8 => poly8_47_s8
  | 9 => poly8_47_s9
  | 10 => poly8_47_s10
  | 11 => poly8_47_s11
  | 12 => poly8_47_s12
  | 13 => poly8_47_s13
  | 14 => poly8_47_s14
  | 15 => poly8_47_s15
  | 16 => poly8_47_s16
  | 17 => poly8_47_s17
  | 18 => poly8_47_s18
  | 19 => poly8_47_s19
  | 20 => poly8_47_s20
  | 21 => poly8_47_s21
  | 22 => poly8_47_s22
  | 23 => poly8_47_s23
  | 24 => poly8_47_s24
  | 25 => poly8_47_s25
  | 26 => poly8_47_s26
  | 27 => poly8_47_s27
  | 28 => poly8_47_s28
  | 29 => poly8_47_s29
  | 30 => poly8_47_s30
  | 31 => poly8_47_s31
  | 32 => poly8_47_s32
  | 33 => poly8_47_s33
  | 34 => poly8_47_s34
  | 35 => poly8_47_s35
  | 36 => poly8_47_s36
  | 37 => poly8_47_s37
  | 38 => poly8_47_s38
  | 39 => poly8_47_s39
  | 40 => poly8_47_s40
  | 41 => poly8_47_s41
  | 42 => []
  | 43 => polyD8_47
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_47 : OrbitCert where
  a := 8
  b := 47
  k := 1
  n := 42
  node := node8_47
  win := winIdx8_47
  lose := loseIdx8_47
  dist := dist8_47
  poly := poly8_47
  polyD := polyD8_47

theorem orbit8_47_graph : orbit8_47.checkGraph = true := by
  decide +kernel

theorem orbit8_47_harmonic_part1 :
    (List.range' 0 20).all orbit8_47.harmonicAt = true := by
  decide +kernel

theorem orbit8_47_harmonic_part2 :
    (List.range' 20 20).all orbit8_47.harmonicAt = true := by
  decide +kernel

theorem orbit8_47_harmonic_part3 :
    (List.range' 40 2).all orbit8_47.harmonicAt = true := by
  decide +kernel

theorem orbit8_47_harmonic : ∀ i < orbit8_47.n, orbit8_47.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_47.n = 42 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 42)) with h | h | h
  · exact range'_all_apply orbit8_47_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_47_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit8_47_harmonic_part3 (by omega) (by omega)

theorem orbit8_47_excess :
    zpolyEq (orbit8_47.excessPoly 10 16 4)
      (zpolyShift 6 (zpolyMulOneSub2W polyR8_47)) = true := by
  decide +kernel

theorem polyR8_47_bern : bernCert polyR8_47 bernR8_47 = true := by
  decide +kernel

theorem polyD8_47_bern : bernCert polyD8_47 bernD8_47 = true := by
  decide +kernel

theorem polyR8_47_quarter : homogQuarter polyR8_47 = (2476700295689484, 29) := by
  decide +kernel

theorem polyD8_47_quarter : homogQuarter polyD8_47 = (210424631219617199836, 37) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/47} ⊆ S_{8/47}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_47 :
    CoarseGrid 47 ⊆ ReachableOneSubL ((8 : ℝ) / 47) := by
  have hmem : (8, 47) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 47) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/47`. -/
theorem no_schweinsberg_8_47 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 47) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 47)
    (by omega) (by omega) coarseGrid_subset_8_47

theorem fortune_8_47_mem :
    ((23 : ℝ) / 94) ∈ Set.Ioo ((8 : ℝ) / 47) (1 - ((8 : ℝ) / 47)) := by
  constructor <;> norm_num

theorem stake_8_47_lt_boldStake :
    ((15 : ℝ) / 94) < boldStake ((8 : ℝ) / 47) ((23 : ℝ) / 94) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_47 :
    IsValidStake ((8 : ℝ) / 47) ((23 : ℝ) / 94) ((15 : ℝ) / 94) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_47 w :=
  zpolyEval_pos_of_bernCert polyR8_47_bern hw

lemma polyD8_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_47 w :=
  zpolyEval_pos_of_bernCert polyD8_47_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/47` at
`(23/94, 15/94)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_47_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 47) w Q) :
    bellmanExcess w Q ((23 : ℝ) / 94) ((15 : ℝ) / 94) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR8_47 w / zpolyEval polyD8_47 w :=
  orbit8_47.excess_eq orbit8_47_graph orbit8_47_harmonic
    (ix := 10) (ip := 16) (im := 4) (by decide) (by decide) (by decide)
    orbit8_47_excess
    (by rw [show orbit8_47.a = 8 from rfl, show orbit8_47.b = 47 from rfl]; norm_num)
    (by rw [show orbit8_47.node 10 = 23 from rfl, show orbit8_47.M = 94 from rfl]; norm_num)
    (by rw [show orbit8_47.node 16 = 38 from rfl, show orbit8_47.M = 94 from rfl]; norm_num)
    (by rw [show orbit8_47.node 4 = 8 from rfl, show orbit8_47.M = 94 from rfl]; norm_num)
    hw (polyD8_47_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_47_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 47) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((23 : ℝ) / 94) ((15 : ℝ) / 94) =
      4953400591378968 / 52606157804904299959 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_47_eq_rat hw hQ, zpolyEval_quarter polyR8_47_quarter,
    zpolyEval_quarter polyD8_47_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/94` strictly beats bold play at `23/94`. -/
theorem bellmanExcess_8_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 47) w Q) :
    0 < bellmanExcess w Q ((23 : ℝ) / 94) ((15 : ℝ) / 94) := by
  rw [bellmanExcess_8_47_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_47_pos hw
  have hD_pos := polyD8_47_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/47) w` has strictly positive
one-step Bellman excess at `(23/94, 15/94)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_47_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 47) w) ((23 : ℝ) / 94) ((15 : ℝ) / 94) :=
  bellmanExcess_8_47_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/47` (used in `Sturm50`). -/
theorem witness_8_47 :
    ∃ x s : ℝ, x ∈ DyadicOver 47 ∧ s ∈ DyadicOver 47 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 47) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 47) w) x s :=
  ⟨((23 : ℝ) / 94), ((15 : ℝ) / 94),
    ⟨1, 23, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_47_lt_boldStake, fun _ hw => boldValue_8_47_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/47` (used in `Sturm50`). -/
theorem valid_witness_8_47 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 47) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 47) w) x s :=
  ⟨((23 : ℝ) / 94), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 94), isValidStake_8_47,
    fun _ hw => boldValue_8_47_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

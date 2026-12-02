module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 12/35`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 23/70` (bold stake `12/35`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 37 states `node i / 70`
(`70 = 2^1 · 35`). Each state's bold value is `poly i / D` with `D` of degree
34; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 28. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node12_35 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 24
  | 13 => 26
  | 14 => 28
  | 15 => 30
  | 16 => 32
  | 17 => 34
  | 18 => 35
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 44
  | 24 => 46
  | 25 => 48
  | 26 => 50
  | 27 => 52
  | 28 => 54
  | 29 => 56
  | 30 => 58
  | 31 => 59
  | 32 => 60
  | 33 => 62
  | 34 => 64
  | 35 => 66
  | 36 => 68
  | 37 => 0
  | 38 => 70
  | _ => 0

noncomputable def winIdx12_35 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 19
  | 10 => 21
  | 11 => 23
  | 12 => 25
  | 13 => 26
  | 14 => 27
  | 15 => 28
  | 16 => 29
  | 17 => 30
  | 18 => 31
  | 19 => 32
  | 20 => 33
  | 21 => 34
  | 22 => 35
  | 23 => 36
  | 24 => 38
  | 25 => 38
  | 26 => 38
  | 27 => 38
  | 28 => 38
  | 29 => 38
  | 30 => 38
  | 31 => 38
  | 32 => 38
  | 33 => 38
  | 34 => 38
  | 35 => 38
  | 36 => 38
  | _ => 37

noncomputable def loseIdx12_35 : ℕ → ℕ
  | 0 => 37
  | 1 => 37
  | 2 => 37
  | 3 => 37
  | 4 => 37
  | 5 => 37
  | 6 => 37
  | 7 => 37
  | 8 => 37
  | 9 => 37
  | 10 => 37
  | 11 => 37
  | 12 => 37
  | 13 => 0
  | 14 => 1
  | 15 => 2
  | 16 => 3
  | 17 => 4
  | 18 => 5
  | 19 => 6
  | 20 => 7
  | 21 => 8
  | 22 => 9
  | 23 => 10
  | 24 => 11
  | 25 => 13
  | 26 => 15
  | 27 => 17
  | 28 => 20
  | 29 => 22
  | 30 => 24
  | 31 => 25
  | 32 => 26
  | 33 => 28
  | 34 => 30
  | 35 => 33
  | 36 => 35
  | _ => 37

noncomputable def dist12_35 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | _ => 0

/-- Common denominator `D` (degree 34) of every orbit value. -/
noncomputable def polyD12_35 : List ℤ := [.ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 12, .negSucc 19, .ofNat 25, .negSucc 12, .negSucc 51, .ofNat 236, .negSucc 608, .ofNat 1173, .negSucc 1820, .ofNat 2376, .negSucc 2642, .ofNat 2520, .negSucc 2331, .ofNat 3104, .negSucc 6073, .ofNat 11565, .negSucc 18476, .ofNat 24984, .negSucc 29381, .ofNat 30303, .negSucc 27038, .ofNat 20358, .negSucc 12585, .ofNat 6218, .negSucc 2381, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 28). -/
noncomputable def polyR12_35 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 5, .ofNat 2, .negSucc 11, .ofNat 4, .ofNat 42, .negSucc 117, .ofNat 206, .negSucc 340, .ofNat 587, .negSucc 904, .ofNat 1201, .negSucc 1711, .ofNat 3207, .negSucc 6386, .ofNat 11044, .negSucc 16193, .ofNat 20880, .negSucc 24166, .ofNat 24661, .negSucc 21319, .ofNat 15014, .negSucc 8336, .ofNat 3539, .negSucc 1104, .ofNat 239, .negSucc 31, .ofNat 2]

noncomputable def bernR12_35 : List ℕ := [15861894, 507580608, 7805613188, 76818407160, 543561883408, 2945429907168, 12711399473536, 44858836904960, 131892109141760, 327496029217280, 693683522146304, 1262657400516608, 1985534118502400, 2707020834283520, 3206533012897792, 3302344700198912, 2955194728120320, 2293327106801664, 1537988344676352, 886732595134464, 436341810659328, 181444823482368, 62904904712192, 17847501717504, 4036396843008, 699744124928, 87308632064, 6979321856, 268435456]

noncomputable def bernD12_35 : List ℕ := [12939368225, 439938519650, 7263071156832, 77559918101824, 602102887018208, 3620730251822400, 17549254749458048, 70432772244554496, 238640207498135296, 692479352459308544, 1739861397449590784, 3817107038007443456, 7360595741253750784, 12538700723930177536, 18942147795906297856, 25449262851556376576, 30467315354431913984, 32538472750947762176, 31011483620161617920, 26365900513429422080, 19973631702157230080, 13455901486963752960, 8038376449607991296, 4241681975334666240, 1967028596509769728, 796396878412382208, 279137425794531328, 83775422851973120, 21221413545312256, 4450234121846784, 751998307663872, 98406290685952, 9358733737984, 575525617664, 17179869184]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly12_35_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 98, .ofNat 254, .negSucc 534, .ofNat 993, .negSucc 1648, .ofNat 2409, .negSucc 3095, .ofNat 3511, .negSucc 3371, .ofNat 2334, .negSucc 178, .negSucc 2968, .ofNat 6379, .negSucc 8698, .ofNat 8774, .negSucc 6731, .ofNat 3927, .negSucc 1715, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 98, .ofNat 254, .negSucc 534, .ofNat 993, .negSucc 1648, .ofNat 2409, .negSucc 3095, .ofNat 3511, .negSucc 3371, .ofNat 2334, .negSucc 178, .negSucc 2968, .ofNat 6379, .negSucc 8698, .ofNat 8774, .negSucc 6731, .ofNat 3927, .negSucc 1715, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 3, .ofNat 7, .ofNat 13, .negSucc 72, .ofNat 158, .negSucc 245, .ofNat 387, .negSucc 652, .ofNat 954, .negSucc 1145, .ofNat 1523, .negSucc 2904, .ofNat 5885, .negSucc 10204, .ofNat 15094, .negSucc 19668, .ofNat 22594, .negSucc 22217, .ofNat 18055, .negSucc 11778, .ofNat 6023, .negSucc 2352, .ofNat 678, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 98, .ofNat 254, .negSucc 534, .ofNat 993, .negSucc 1648, .ofNat 2409, .negSucc 3095, .ofNat 3511, .negSucc 3371, .ofNat 2334, .negSucc 178, .negSucc 2968, .ofNat 6379, .negSucc 8698, .ofNat 8774, .negSucc 6731, .ofNat 3927, .negSucc 1715, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 12, .negSucc 25, .ofNat 33, .negSucc 13, .negSucc 45, .ofNat 168, .negSucc 395, .ofNat 782, .negSucc 1337, .ofNat 2084, .negSucc 3128, .ofNat 4473, .negSucc 5743, .ofNat 6436, .negSucc 6366, .ofNat 5736, .negSucc 5056, .ofNat 5206, .negSucc 6880, .ofNat 9517, .negSucc 11244, .ofNat 10531, .negSucc 7657, .ofNat 4278, .negSucc 1805, .ofNat 559, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 4, .negSucc 1, .ofNat 17, .negSucc 37, .ofNat 65, .negSucc 87, .ofNat 66, .ofNat 70, .negSucc 370, .ofNat 843, .negSucc 1454, .ofNat 2087, .negSucc 2465, .ofNat 2280, .negSucc 1509, .ofNat 819, .negSucc 1564, .ofNat 4975, .negSucc 10986, .ofNat 18031, .negSucc 23881, .ofNat 26532, .negSucc 24844, .ofNat 19328, .negSucc 12219, .ofNat 6127, .negSucc 2367, .ofNat 679, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 3, .ofNat 7, .ofNat 13, .negSucc 72, .ofNat 158, .negSucc 245, .ofNat 387, .negSucc 652, .ofNat 954, .negSucc 1145, .ofNat 1523, .negSucc 2904, .ofNat 5885, .negSucc 10204, .ofNat 15094, .negSucc 19668, .ofNat 22594, .negSucc 22217, .ofNat 18055, .negSucc 11778, .ofNat 6023, .negSucc 2352, .ofNat 678, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 14, .negSucc 29, .ofNat 43, .negSucc 47, .ofNat 27, .ofNat 62, .negSucc 252, .ofNat 507, .negSucc 685, .ofNat 664, .negSucc 474, .ofNat 321, .negSucc 618, .ofNat 2120, .negSucc 5532, .ofNat 10692, .negSucc 16384, .ofNat 21211, .negSucc 24275, .ofNat 24957, .negSucc 22684, .ofNat 17629, .negSucc 11297, .ofNat 5776, .negSucc 2277, .ofNat 665, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 98, .ofNat 254, .negSucc 534, .ofNat 993, .negSucc 1648, .ofNat 2409, .negSucc 3095, .ofNat 3511, .negSucc 3371, .ofNat 2334, .negSucc 178, .negSucc 2968, .ofNat 6379, .negSucc 8698, .ofNat 8774, .negSucc 6731, .ofNat 3927, .negSucc 1715, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 11, .ofNat 48, .negSucc 115, .ofNat 206, .negSucc 284, .ofNat 285, .negSucc 45, .negSucc 676, .ofNat 1950, .negSucc 3383, .ofNat 4184, .negSucc 3308, .negSucc 217, .ofNat 6336, .negSucc 13090, .ofNat 17665, .negSucc 18719, .ofNat 17134, .negSucc 14362, .ofNat 11037, .negSucc 7395, .ofNat 4062, .negSucc 1732, .ofNat 546, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 12, .negSucc 25, .ofNat 33, .negSucc 13, .negSucc 45, .ofNat 168, .negSucc 395, .ofNat 782, .negSucc 1337, .ofNat 2084, .negSucc 3128, .ofNat 4473, .negSucc 5743, .ofNat 6436, .negSucc 6366, .ofNat 5736, .negSucc 5056, .ofNat 5206, .negSucc 6880, .ofNat 9517, .negSucc 11244, .ofNat 10531, .negSucc 7657, .ofNat 4278, .negSucc 1805, .ofNat 559, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 4, .negSucc 1, .ofNat 17, .negSucc 37, .ofNat 65, .negSucc 87, .ofNat 66, .ofNat 70, .negSucc 370, .ofNat 843, .negSucc 1454, .ofNat 2087, .negSucc 2465, .ofNat 2280, .negSucc 1509, .ofNat 819, .negSucc 1564, .ofNat 4975, .negSucc 10986, .ofNat 18031, .negSucc 23881, .ofNat 26532, .negSucc 24844, .ofNat 19328, .negSucc 12219, .ofNat 6127, .negSucc 2367, .ofNat 679, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 3, .ofNat 7, .ofNat 13, .negSucc 72, .ofNat 158, .negSucc 245, .ofNat 387, .negSucc 652, .ofNat 954, .negSucc 1145, .ofNat 1523, .negSucc 2904, .ofNat 5885, .negSucc 10204, .ofNat 15094, .negSucc 19668, .ofNat 22594, .negSucc 22217, .ofNat 18055, .negSucc 11778, .ofNat 6023, .negSucc 2352, .ofNat 678, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .negSucc 4, .ofNat 28, .negSucc 69, .ofNat 101, .negSucc 92, .ofNat 58, .ofNat 14, .negSucc 204, .ofNat 470, .negSucc 382, .negSucc 644, .ofNat 2720, .negSucc 5152, .ofNat 6837, .negSucc 6757, .ofNat 4271, .ofNat 530, .negSucc 6398, .ofNat 11204, .negSucc 13075, .ofNat 11610, .negSucc 8069, .ofNat 4380, .negSucc 1820, .ofNat 560, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 14, .negSucc 29, .ofNat 43, .negSucc 47, .ofNat 27, .ofNat 62, .negSucc 252, .ofNat 507, .negSucc 685, .ofNat 664, .negSucc 474, .ofNat 321, .negSucc 618, .ofNat 2120, .negSucc 5532, .ofNat 10692, .negSucc 16384, .ofNat 21211, .negSucc 24275, .ofNat 24957, .negSucc 22684, .ofNat 17629, .negSucc 11297, .ofNat 5776, .negSucc 2277, .ofNat 665, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 1, .negSucc 2, .ofNat 18, .negSucc 35, .ofNat 40, .negSucc 31, .ofNat 41, .negSucc 51, .negSucc 0, .ofNat 85, .negSucc 4, .negSucc 383, .ofNat 921, .negSucc 1246, .ofNat 1315, .negSucc 1663, .ofNat 2975, .negSucc 5546, .ofNat 9321, .negSucc 13806, .ofNat 17577, .negSucc 18588, .ofNat 15886, .negSucc 10750, .ofNat 5657, .negSucc 2261, .ofNat 664, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 98, .ofNat 254, .negSucc 534, .ofNat 993, .negSucc 1648, .ofNat 2409, .negSucc 3095, .ofNat 3511, .negSucc 3371, .ofNat 2334, .negSucc 178, .negSucc 2968, .ofNat 6379, .negSucc 8698, .ofNat 8774, .negSucc 6731, .ofNat 3927, .negSucc 1715, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 10, .negSucc 21, .ofNat 31, .negSucc 32, .ofNat 14, .ofNat 59, .negSucc 217, .ofNat 470, .negSucc 804, .ofNat 1257, .negSucc 1918, .ofNat 2865, .negSucc 4187, .ofNat 6080, .negSucc 8579, .ofNat 11327, .negSucc 13867, .ofNat 15930, .negSucc 17120, .ofNat 16965, .negSucc 15625, .ofNat 13912, .negSucc 12182, .ofNat 9973, .negSucc 7019, .ofNat 3970, .negSucc 1718, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 5, .negSucc 7, .ofNat 2, .ofNat 11, .negSucc 31, .ofNat 89, .negSucc 213, .ofNat 372, .negSucc 451, .ofNat 428, .negSucc 434, .ofNat 482, .negSucc 378, .ofNat 492, .negSucc 2324, .ofNat 7520, .negSucc 16092, .ofNat 26019, .negSucc 34296, .ofNat 37866, .negSucc 34270, .ofNat 23344, .negSucc 8801, .negSucc 3271, .ofNat 8758, .negSucc 8158, .ofNat 4947, .negSucc 2123, .ofNat 647, .negSucc 133, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 11, .ofNat 48, .negSucc 115, .ofNat 206, .negSucc 284, .ofNat 285, .negSucc 45, .negSucc 676, .ofNat 1950, .negSucc 3383, .ofNat 4184, .negSucc 3308, .negSucc 217, .ofNat 6336, .negSucc 13090, .ofNat 17665, .negSucc 18719, .ofNat 17134, .negSucc 14362, .ofNat 11037, .negSucc 7395, .ofNat 4062, .negSucc 1732, .ofNat 546, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .negSucc 4, .ofNat 17, .negSucc 28, .ofNat 34, .negSucc 33, .ofNat 14, .ofNat 100, .negSucc 367, .ofNat 730, .negSucc 1080, .ofNat 1396, .negSucc 1665, .ofNat 1830, .negSucc 2043, .ofNat 3052, .negSucc 5866, .ofNat 10750, .negSucc 16792, .ofNat 22640, .negSucc 27029, .ofNat 28575, .negSucc 26114, .ofNat 20007, .negSucc 12495, .ofNat 6204, .negSucc 2380, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 12, .negSucc 25, .ofNat 33, .negSucc 13, .negSucc 45, .ofNat 168, .negSucc 395, .ofNat 782, .negSucc 1337, .ofNat 2084, .negSucc 3128, .ofNat 4473, .negSucc 5743, .ofNat 6436, .negSucc 6366, .ofNat 5736, .negSucc 5056, .ofNat 5206, .negSucc 6880, .ofNat 9517, .negSucc 11244, .ofNat 10531, .negSucc 7657, .ofNat 4278, .negSucc 1805, .ofNat 559, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 3, .negSucc 2, .ofNat 15, .negSucc 55, .ofNat 136, .negSucc 256, .ofNat 435, .negSucc 660, .ofNat 829, .negSucc 797, .ofNat 476, .ofNat 233, .negSucc 1396, .ofNat 2787, .negSucc 3555, .ofNat 2232, .ofNat 2397, .negSucc 9741, .ofNat 17081, .negSucc 21448, .ofNat 21723, .negSucc 18693, .ofNat 13869, .negSucc 8733, .ofNat 4515, .negSucc 1837, .ofNat 561, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 4, .negSucc 1, .ofNat 17, .negSucc 37, .ofNat 65, .negSucc 87, .ofNat 66, .ofNat 70, .negSucc 370, .ofNat 843, .negSucc 1454, .ofNat 2087, .negSucc 2465, .ofNat 2280, .negSucc 1509, .ofNat 819, .negSucc 1564, .ofNat 4975, .negSucc 10986, .ofNat 18031, .negSucc 23881, .ofNat 26532, .negSucc 24844, .ofNat 19328, .negSucc 12219, .ofNat 6127, .negSucc 2367, .ofNat 679, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s24 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 8, .ofNat 4, .ofNat 14, .negSucc 42, .ofNat 83, .negSucc 127, .ofNat 141, .negSucc 47, .negSucc 204, .ofNat 605, .negSucc 1124, .ofNat 1721, .negSucc 2176, .ofNat 2103, .negSucc 1269, .negSucc 2, .ofNat 720, .ofNat 466, .negSucc 4396, .ofNat 10541, .negSucc 16928, .ofNat 21032, .negSucc 21073, .ofNat 17134, .negSucc 11189, .ofNat 5761, .negSucc 2276, .ofNat 665, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s25 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 3, .ofNat 7, .ofNat 13, .negSucc 72, .ofNat 158, .negSucc 245, .ofNat 387, .negSucc 652, .ofNat 954, .negSucc 1145, .ofNat 1523, .negSucc 2904, .ofNat 5885, .negSucc 10204, .ofNat 15094, .negSucc 19668, .ofNat 22594, .negSucc 22217, .ofNat 18055, .negSucc 11778, .ofNat 6023, .negSucc 2352, .ofNat 678, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s26 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 0, .negSucc 5, .ofNat 33, .negSucc 73, .ofNat 101, .negSucc 84, .ofNat 21, .ofNat 143, .negSucc 557, .ofNat 1259, .negSucc 1910, .ofNat 1997, .negSucc 1337, .ofNat 352, .ofNat 230, .ofNat 125, .negSucc 1434, .ofNat 3043, .negSucc 3608, .ofNat 1856, .ofNat 2002, .negSucc 5862, .ofNat 7436, .negSucc 6278, .ofNat 3822, .negSucc 1700, .ofNat 544, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s27 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 13, .negSucc 30, .ofNat 48, .negSucc 51, .ofNat 27, .ofNat 70, .negSucc 289, .ofNat 636, .negSucc 1038, .ofNat 1453, .negSucc 2002, .ofNat 2963, .negSucc 4676, .ofNat 7625, .negSucc 12139, .ofNat 17575, .negSucc 22090, .ofNat 23724, .negSucc 21485, .ofNat 15609, .negSucc 7606, .ofNat 156, .ofNat 4208, .negSucc 4882, .ofNat 3365, .negSucc 1595, .ofNat 529, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s28 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .negSucc 0, .negSucc 2, .ofNat 17, .negSucc 33, .ofNat 43, .negSucc 42, .ofNat 35, .ofNat 34, .negSucc 231, .ofNat 489, .negSucc 637, .ofNat 656, .negSucc 685, .ofNat 853, .negSucc 1353, .ofNat 2764, .negSucc 5814, .ofNat 10543, .negSucc 15977, .ofNat 20956, .negSucc 24685, .ofNat 26223, .negSucc 24386, .ofNat 19083, .negSucc 12144, .ofNat 6114, .negSucc 2366, .ofNat 679, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s29 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 0, .ofNat 6, .negSucc 10, .ofNat 30, .negSucc 90, .ofNat 217, .negSucc 405, .ofNat 640, .negSucc 859, .ofNat 881, .negSucc 453, .negSucc 546, .ofNat 2133, .negSucc 4272, .ofNat 6704, .negSucc 8674, .ofNat 8892, .negSucc 5908, .negSucc 573, .ofNat 8346, .negSucc 13545, .ofNat 13790, .negSucc 10113, .ofNat 5524, .negSucc 2244, .ofNat 663, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s30 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 7, .negSucc 13, .ofNat 14, .ofNat 5, .negSucc 44, .ofNat 106, .negSucc 185, .ofNat 256, .negSucc 240, .ofNat 79, .ofNat 201, .negSucc 556, .ofNat 1025, .negSucc 1521, .ofNat 1637, .negSucc 852, .negSucc 1064, .ofNat 3827, .negSucc 6327, .ofNat 6702, .negSucc 3538, .negSucc 2485, .ofNat 8579, .negSucc 11802, .ofNat 11169, .negSucc 7965, .ofNat 4365, .negSucc 1819, .ofNat 560, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s31 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 1, .ofNat 1, .negSucc 0, .negSucc 7, .ofNat 23, .negSucc 13, .negSucc 60, .ofNat 218, .negSucc 455, .ofNat 869, .negSucc 1648, .ofNat 2780, .negSucc 3920, .ofNat 5045, .negSucc 7070, .ofNat 11310, .negSucc 18421, .ofNat 28403, .negSucc 40836, .ofNat 53828, .negSucc 63288, .ofNat 65257, .negSucc 59215, .ofNat 48105, .negSucc 35414, .ofNat 23389, .negSucc 13399, .ofNat 6371, .negSucc 2399, .ofNat 681, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s32 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .negSucc 1, .ofNat 1, .negSucc 9, .ofNat 51, .negSucc 126, .ofNat 200, .negSucc 198, .ofNat 54, .ofNat 358, .negSucc 1309, .ofNat 2990, .negSucc 4990, .ofNat 6284, .negSucc 5977, .ofNat 4210, .negSucc 2453, .ofNat 2999, .negSucc 7633, .ofNat 16043, .negSucc 25128, .ofNat 30449, .negSucc 29235, .ofNat 22438, .negSucc 13739, .ofNat 6643, .negSucc 2484, .ofNat 695, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s33 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .negSucc 0, .ofNat 0, .negSucc 0, .ofNat 15, .negSucc 38, .ofNat 57, .negSucc 60, .ofNat 65, .negSucc 52, .negSucc 29, .ofNat 112, .ofNat 46, .negSucc 526, .ofNat 1034, .negSucc 1103, .ofNat 313, .ofNat 1786, .negSucc 5474, .ofNat 10284, .negSucc 14955, .ofNat 18457, .negSucc 20657, .ofNat 21527, .negSucc 20306, .ofNat 16431, .negSucc 10869, .ofNat 5673, .negSucc 2262, .ofNat 664, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly12_35_s34 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 5, .ofNat 11, .negSucc 20, .ofNat 29, .negSucc 13, .negSucc 37, .ofNat 131, .negSucc 266, .ofNat 429, .negSucc 548, .ofNat 556, .negSucc 486, .ofNat 415, .negSucc 238, .negSucc 170, .ofNat 516, .ofNat 30, .negSucc 2543, .ofNat 7996, .negSucc 16228, .ofNat 24595, .negSucc 28717, .ofNat 26037, .negSucc 18316, .ofNat 9921, .negSucc 4066, .ofNat 1223, .negSucc 254, .ofNat 33, .negSucc 1]
noncomputable def poly12_35_s35 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 3, .ofNat 1, .ofNat 1, .ofNat 0, .ofNat 11, .negSucc 41, .ofNat 76, .negSucc 92, .ofNat 113, .negSucc 169, .ofNat 259, .negSucc 466, .ofNat 1107, .negSucc 2393, .ofNat 3937, .negSucc 4780, .ofNat 3937, .negSucc 858, .negSucc 4156, .ofNat 9685, .negSucc 13674, .ofNat 14936, .negSucc 14130, .ofNat 12803, .negSucc 11530, .ofNat 9699, .negSucc 6942, .ofNat 3957, .negSucc 1717, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly12_35_s36 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 7, .ofNat 6, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 40, .ofNat 98, .negSucc 143, .ofNat 193, .negSucc 334, .ofNat 665, .negSucc 1334, .ofNat 2747, .negSucc 5321, .ofNat 8707, .negSucc 11360, .ofNat 11238, .negSucc 7127, .negSucc 193, .ofNat 7768, .negSucc 11794, .ofNat 10134, .negSucc 4082, .negSucc 2447, .ofNat 5969, .negSucc 5808, .ofNat 3716, .negSucc 1685, .ofNat 543, .negSucc 118, .ofNat 16, .negSucc 0]

noncomputable def poly12_35 : ℕ → List ℤ
  | 0 => poly12_35_s0
  | 1 => poly12_35_s1
  | 2 => poly12_35_s2
  | 3 => poly12_35_s3
  | 4 => poly12_35_s4
  | 5 => poly12_35_s5
  | 6 => poly12_35_s6
  | 7 => poly12_35_s7
  | 8 => poly12_35_s8
  | 9 => poly12_35_s9
  | 10 => poly12_35_s10
  | 11 => poly12_35_s11
  | 12 => poly12_35_s12
  | 13 => poly12_35_s13
  | 14 => poly12_35_s14
  | 15 => poly12_35_s15
  | 16 => poly12_35_s16
  | 17 => poly12_35_s17
  | 18 => poly12_35_s18
  | 19 => poly12_35_s19
  | 20 => poly12_35_s20
  | 21 => poly12_35_s21
  | 22 => poly12_35_s22
  | 23 => poly12_35_s23
  | 24 => poly12_35_s24
  | 25 => poly12_35_s25
  | 26 => poly12_35_s26
  | 27 => poly12_35_s27
  | 28 => poly12_35_s28
  | 29 => poly12_35_s29
  | 30 => poly12_35_s30
  | 31 => poly12_35_s31
  | 32 => poly12_35_s32
  | 33 => poly12_35_s33
  | 34 => poly12_35_s34
  | 35 => poly12_35_s35
  | 36 => poly12_35_s36
  | 37 => []
  | 38 => polyD12_35
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit12_35 : OrbitCert where
  a := 12
  b := 35
  k := 1
  n := 37
  node := node12_35
  win := winIdx12_35
  lose := loseIdx12_35
  dist := dist12_35
  poly := poly12_35
  polyD := polyD12_35

theorem orbit12_35_graph : orbit12_35.checkGraph = true := by
  decide +kernel

theorem orbit12_35_harmonic_part1 :
    (List.range' 0 20).all orbit12_35.harmonicAt = true := by
  decide +kernel

theorem orbit12_35_harmonic_part2 :
    (List.range' 20 17).all orbit12_35.harmonicAt = true := by
  decide +kernel

theorem orbit12_35_harmonic : ∀ i < orbit12_35.n, orbit12_35.harmonicAt i = true := by
  intro i hi
  have hn : orbit12_35.n = 37 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 37)) with h | h
  · exact range'_all_apply orbit12_35_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit12_35_harmonic_part2 (by omega) (by omega)

theorem orbit12_35_excess :
    zpolyEq (orbit12_35.excessPoly 18 30 6)
      (zpolyShift 4 (zpolyMulOneSub2W polyR12_35)) = true := by
  decide +kernel

theorem polyR12_35_bern : bernCert polyR12_35 bernR12_35 = true := by
  decide +kernel

theorem polyD12_35_bern : bernCert polyD12_35 bernD12_35 = true := by
  decide +kernel

theorem polyR12_35_quarter : homogQuarter polyR12_35 = (88219674460792008, 29) := by
  decide +kernel

theorem polyD12_35_quarter : homogQuarter polyD12_35 = (960466877697475309324, 35) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{12/35} ⊆ S_{12/35}`: the cap is obstructed. -/
theorem coarseGrid_subset_12_35 :
    CoarseGrid 35 ⊆ ReachableOneSubL ((12 : ℝ) / 35) := by
  have hmem : (12, 35) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (12, 35) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 12/35`. -/
theorem no_schweinsberg_12_35 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((12 : ℝ) / 35) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 12) (b := 35)
    (by omega) (by omega) coarseGrid_subset_12_35

theorem fortune_12_35_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((12 : ℝ) / 35) (1 - ((12 : ℝ) / 35)) := by
  constructor <;> norm_num

theorem stake_12_35_lt_boldStake :
    ((23 : ℝ) / 70) < boldStake ((12 : ℝ) / 35) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_12_35 :
    IsValidStake ((12 : ℝ) / 35) ((1 : ℝ) / 2) ((23 : ℝ) / 70) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR12_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR12_35 w :=
  zpolyEval_pos_of_bernCert polyR12_35_bern hw

lemma polyD12_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD12_35 w :=
  zpolyEval_pos_of_bernCert polyD12_35_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 12/35` at
`(1/2, 23/70)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_12_35_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((12 : ℝ) / 35) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((23 : ℝ) / 70) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR12_35 w / zpolyEval polyD12_35 w :=
  orbit12_35.excess_eq orbit12_35_graph orbit12_35_harmonic
    (ix := 18) (ip := 30) (im := 6) (by decide) (by decide) (by decide)
    orbit12_35_excess
    (by rw [show orbit12_35.a = 12 from rfl, show orbit12_35.b = 35 from rfl]; norm_num)
    (by rw [show orbit12_35.node 18 = 35 from rfl, show orbit12_35.M = 70 from rfl]; norm_num)
    (by rw [show orbit12_35.node 30 = 58 from rfl, show orbit12_35.M = 70 from rfl]; norm_num)
    (by rw [show orbit12_35.node 6 = 12 from rfl, show orbit12_35.M = 70 from rfl]; norm_num)
    hw (polyD12_35_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_12_35_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((12 : ℝ) / 35) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((23 : ℝ) / 70) =
      176439348921584016 / 240116719424368827331 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_12_35_eq_rat hw hQ, zpolyEval_quarter polyR12_35_quarter,
    zpolyEval_quarter polyD12_35_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `23/70` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_12_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((12 : ℝ) / 35) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((23 : ℝ) / 70) := by
  rw [bellmanExcess_12_35_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR12_35_pos hw
  have hD_pos := polyD12_35_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (12/35) w` has strictly positive
one-step Bellman excess at `(1/2, 23/70)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_12_35_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((12 : ℝ) / 35) w) ((1 : ℝ) / 2) ((23 : ℝ) / 70) :=
  bellmanExcess_12_35_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 12/35` (used in `Sturm50`). -/
theorem witness_12_35 :
    ∃ x s : ℝ, x ∈ DyadicOver 35 ∧ s ∈ DyadicOver 35 ∧
      0 < s ∧ s < boldStake ((12 : ℝ) / 35) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((12 : ℝ) / 35) w) x s :=
  ⟨((1 : ℝ) / 2), ((23 : ℝ) / 70),
    ⟨1, 35, by push_cast; norm_num⟩,
    ⟨1, 23, by push_cast; norm_num⟩,
    by norm_num, stake_12_35_lt_boldStake, fun _ hw => boldValue_12_35_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 12/35` (used in `Sturm50`). -/
theorem valid_witness_12_35 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((12 : ℝ) / 35) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((12 : ℝ) / 35) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((23 : ℝ) / 70), isValidStake_12_35,
    fun _ hw => boldValue_12_35_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 9/43`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 33/86` and stake `s = 17/86` (bold stake `9/43`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 46 states `node i / 86`
(`86 = 2^1 · 43`). Each state's bold value is `poly i / D` with `D` of degree
36; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 31. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node9_43 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 12
  | 6 => 14
  | 7 => 15
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 24
  | 13 => 26
  | 14 => 28
  | 15 => 30
  | 16 => 32
  | 17 => 33
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 44
  | 24 => 46
  | 25 => 48
  | 26 => 50
  | 27 => 51
  | 28 => 52
  | 29 => 54
  | 30 => 56
  | 31 => 58
  | 32 => 60
  | 33 => 62
  | 34 => 64
  | 35 => 66
  | 36 => 68
  | 37 => 69
  | 38 => 70
  | 39 => 72
  | 40 => 74
  | 41 => 76
  | 42 => 78
  | 43 => 80
  | 44 => 82
  | 45 => 84
  | 46 => 0
  | 47 => 86
  | _ => 0

noncomputable def winIdx9_43 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 8
  | 4 => 10
  | 5 => 12
  | 6 => 14
  | 7 => 15
  | 8 => 16
  | 9 => 19
  | 10 => 20
  | 11 => 21
  | 12 => 22
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 26
  | 17 => 27
  | 18 => 28
  | 19 => 29
  | 20 => 30
  | 21 => 31
  | 22 => 32
  | 23 => 33
  | 24 => 34
  | 25 => 35
  | 26 => 36
  | 27 => 37
  | 28 => 38
  | 29 => 39
  | 30 => 40
  | 31 => 41
  | 32 => 42
  | 33 => 43
  | 34 => 44
  | 35 => 45
  | 36 => 47
  | 37 => 47
  | 38 => 47
  | 39 => 47
  | 40 => 47
  | 41 => 47
  | 42 => 47
  | 43 => 47
  | 44 => 47
  | 45 => 47
  | _ => 46

noncomputable def loseIdx9_43 : ℕ → ℕ
  | 0 => 46
  | 1 => 46
  | 2 => 46
  | 3 => 46
  | 4 => 46
  | 5 => 46
  | 6 => 46
  | 7 => 46
  | 8 => 46
  | 9 => 46
  | 10 => 0
  | 11 => 1
  | 12 => 2
  | 13 => 3
  | 14 => 4
  | 15 => 5
  | 16 => 6
  | 17 => 7
  | 18 => 8
  | 19 => 9
  | 20 => 10
  | 21 => 11
  | 22 => 12
  | 23 => 13
  | 24 => 14
  | 25 => 15
  | 26 => 16
  | 27 => 17
  | 28 => 18
  | 29 => 19
  | 30 => 20
  | 31 => 21
  | 32 => 22
  | 33 => 23
  | 34 => 24
  | 35 => 25
  | 36 => 26
  | 37 => 28
  | 38 => 29
  | 39 => 31
  | 40 => 33
  | 41 => 35
  | 42 => 38
  | 43 => 40
  | 44 => 42
  | 45 => 44
  | _ => 46

noncomputable def dist9_43 : ℕ → ℕ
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
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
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
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | _ => 0

/-- Common denominator `D` (degree 36) of every orbit value. -/
noncomputable def polyD9_43 : List ℤ := [.ofNat 1, .negSucc 15, .ofNat 128, .negSucc 673, .ofNat 2611, .negSucc 7920, .ofNat 19671, .negSucc 41588, .ofNat 77942, .negSucc 134808, .ofNat 221674, .negSucc 348797, .ofNat 516452, .negSucc 700074, .ofNat 844540, .negSucc 879119, .ofNat 749565, .negSucc 447738, .ofNat 19010, .ofNat 455665, .negSucc 888428, .ofNat 1207268, .negSucc 1367652, .ofNat 1357790, .negSucc 1200519, .ofNat 948233, .negSucc 667183, .ofNat 415732, .negSucc 227586, .ofNat 108346, .negSucc 44265, .ofNat 15248, .negSucc 4318, .ofNat 969, .negSucc 161, .ofNat 18, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 31). -/
noncomputable def polyR9_43 : List ℤ := [.ofNat 1, .negSucc 16, .ofNat 142, .negSucc 773, .ofNat 3090, .negSucc 9629, .ofNat 24418, .negSucc 51889, .ofNat 94490, .negSucc 149843, .ofNat 209072, .negSucc 257701, .ofNat 279929, .negSucc 265295, .ofNat 214465, .negSucc 139910, .ofNat 60307, .ofNat 7827, .negSucc 55678, .ofNat 82188, .negSucc 90488, .ofNat 84741, .negSucc 69373, .ofNat 49503, .negSucc 30384, .ofNat 15772, .negSucc 6783, .ofNat 2355, .negSucc 634, .ofNat 125, .negSucc 15, .ofNat 1]

noncomputable def bernR9_43 : List ℕ := [462509, 18378624, 350380044, 4283685736, 37835463856, 257675442048, 1409535469440, 6367229558656, 24226642132736, 78784347649024, 221385073556480, 542022314194944, 1163470465212416, 2199680580591616, 3674792085110784, 5435774405804032, 7126291526647808, 8279656006025216, 8516046748647424, 7737668381704192, 6190055372619776, 4339931191181312, 2650217857941504, 1398119984005120, 630399361351680, 239512139595776, 75220849262592, 19009793687552, 3715683581952, 527207235584, 48318382080, 2147483648]

noncomputable def bernD9_43 : List ℕ := [253644659, 9131207724, 161882419248, 1881956523912, 16118805914512, 108345112275968, 594516801457280, 2735330980918528, 10756163556592896, 36667025532821504, 109536364920084480, 289156212880164864, 678926724697718784, 1425043069188980736, 2684364359719501824, 4551312366789328896, 6960260483745382400, 9613888814240628736, 12002007699427426304, 13542735474923667456, 13803765556573110272, 12693684105519300608, 10510921738152312832, 7816238861352173568, 5201580285568745472, 3083939226023100416, 1619767964792258560, 748322719614894080, 301383202394603520, 104610686088249344, 30832703708332032, 7565359406120960, 1503577856016384, 232529529405440, 26250840113152, 1924145348608, 68719476736]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly9_43_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 101, .negSucc 492, .ofNat 1825, .negSucc 5465, .ofNat 13817, .negSucc 30311, .ofNat 58687, .negSucc 101058, .ofNat 155022, .negSucc 211430, .ofNat 255548, .negSucc 272777, .ofNat 256481, .negSucc 212472, .ofNat 156320, .negSucc 104842, .ofNat 67874, .negSucc 45756, .ofNat 33024, .negSucc 24022, .ofNat 16111, .negSucc 9333, .ofNat 4482, .negSucc 1723, .ofNat 510, .negSucc 108, .ofNat 15, .negSucc 0]
noncomputable def poly9_43_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 101, .negSucc 492, .ofNat 1825, .negSucc 5465, .ofNat 13817, .negSucc 30311, .ofNat 58687, .negSucc 101058, .ofNat 155022, .negSucc 211430, .ofNat 255548, .negSucc 272777, .ofNat 256481, .negSucc 212472, .ofNat 156320, .negSucc 104842, .ofNat 67874, .negSucc 45756, .ofNat 33024, .negSucc 24022, .ofNat 16111, .negSucc 9333, .ofNat 4482, .negSucc 1723, .ofNat 510, .negSucc 108, .ofNat 15, .negSucc 0]
noncomputable def poly9_43_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 198, .negSucc 924, .ofNat 3176, .negSucc 8470, .ofNat 18122, .negSucc 31634, .ofNat 45194, .negSucc 51718, .ofNat 43201, .negSucc 14308, .negSucc 34757, .ofNat 97712, .negSucc 163962, .ofNat 221617, .negSucc 260374, .ofNat 273741, .negSucc 260431, .ofNat 224737, .negSucc 175376, .ofNat 122920, .negSucc 76605, .ofNat 41895, .negSucc 19770, .ofNat 7880, .negSucc 2577, .ofNat 665, .negSucc 126, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 101, .negSucc 492, .ofNat 1825, .negSucc 5465, .ofNat 13817, .negSucc 30311, .ofNat 58687, .negSucc 101058, .ofNat 155022, .negSucc 211430, .ofNat 255548, .negSucc 272777, .ofNat 256481, .negSucc 212472, .ofNat 156320, .negSucc 104842, .ofNat 67874, .negSucc 45756, .ofNat 33024, .negSucc 24022, .ofNat 16111, .negSucc 9333, .ofNat 4482, .negSucc 1723, .ofNat 510, .negSucc 108, .ofNat 15, .negSucc 0]
noncomputable def poly9_43_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 71, .negSucc 267, .ofNat 710, .negSucc 1372, .ofNat 1944, .negSucc 1867, .ofNat 467, .ofNat 3579, .negSucc 13637, .ofNat 35844, .negSucc 76640, .ofNat 137152, .negSucc 208398, .ofNat 272241, .negSucc 308808, .ofNat 306030, .negSucc 265180, .ofNat 199492, .negSucc 127531, .ofNat 65665, .negSucc 23060, .ofNat 585, .ofNat 6892, .negSucc 6471, .ofNat 3776, .negSucc 1593, .ofNat 494, .negSucc 107, .ofNat 15, .negSucc 0]
noncomputable def poly9_43_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 198, .negSucc 924, .ofNat 3176, .negSucc 8470, .ofNat 18122, .negSucc 31634, .ofNat 45194, .negSucc 51718, .ofNat 43201, .negSucc 14308, .negSucc 34757, .ofNat 97712, .negSucc 163962, .ofNat 221617, .negSucc 260374, .ofNat 273741, .negSucc 260431, .ofNat 224737, .negSucc 175376, .ofNat 122920, .negSucc 76605, .ofNat 41895, .negSucc 19770, .ofNat 7880, .negSucc 2577, .ofNat 665, .negSucc 126, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 42, .ofNat 310, .negSucc 1471, .ofNat 5121, .negSucc 13792, .ofNat 29703, .negSucc 52134, .ofNat 75371, .negSucc 90079, .ofNat 88965, .negSucc 73199, .ofNat 54183, .negSucc 48139, .ofNat 66817, .negSucc 110592, .ofNat 168230, .negSucc 222392, .ofNat 256876, .negSucc 262084, .ofNat 237543, .negSucc 191259, .ofNat 136201, .negSucc 85123, .ofNat 46196, .negSucc 21467, .ofNat 8388, .negSucc 2686, .ofNat 680, .negSucc 127, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 58, .ofNat 436, .negSucc 2116, .ofNat 7521, .negSucc 20693, .ofNat 45680, .negSucc 82935, .ofNat 126477, .negSucc 165618, .ofNat 191441, .negSucc 202213, .ofNat 201797, .negSucc 192495, .ofNat 170788, .negSucc 131526, .ofNat 76404, .negSucc 16987, .negSucc 31694, .ofNat 60854, .negSucc 71607, .ofNat 70538, .negSucc 63259, .ofNat 52245, .negSucc 38809, .ofNat 25110, .negSucc 13741, .ofNat 6194, .negSucc 2232, .ofNat 619, .negSucc 123, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 101, .negSucc 492, .ofNat 1825, .negSucc 5465, .ofNat 13817, .negSucc 30311, .ofNat 58687, .negSucc 101058, .ofNat 155022, .negSucc 211430, .ofNat 255548, .negSucc 272777, .ofNat 256481, .negSucc 212472, .ofNat 156320, .negSucc 104842, .ofNat 67874, .negSucc 45756, .ofNat 33024, .negSucc 24022, .ofNat 16111, .negSucc 9333, .ofNat 4482, .negSucc 1723, .ofNat 510, .negSucc 108, .ofNat 15, .negSucc 0]
noncomputable def poly9_43_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 88, .negSucc 412, .ofNat 1528, .negSucc 4783, .ofNat 13108, .negSucc 31648, .ofNat 66921, .negSucc 122841, .ofNat 194355, .negSucc 263256, .ofNat 301917, .negSucc 285352, .ofNat 204485, .negSucc 71315, .negSucc 86820, .ofNat 238433, .negSucc 356774, .ofNat 423885, .negSucc 432399, .ofNat 387332, .negSucc 305839, .ofNat 212061, .negSucc 128158, .ofNat 66841, .negSucc 29702, .ofNat 11057, .negSucc 3365, .ofNat 808, .negSucc 143, .ofNat 17, .negSucc 0]
noncomputable def poly9_43_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 71, .negSucc 267, .ofNat 710, .negSucc 1372, .ofNat 1944, .negSucc 1867, .ofNat 467, .ofNat 3579, .negSucc 13637, .ofNat 35844, .negSucc 76640, .ofNat 137152, .negSucc 208398, .ofNat 272241, .negSucc 308808, .ofNat 306030, .negSucc 265180, .ofNat 199492, .negSucc 127531, .ofNat 65665, .negSucc 23060, .ofNat 585, .ofNat 6892, .negSucc 6471, .ofNat 3776, .negSucc 1593, .ofNat 494, .negSucc 107, .ofNat 15, .negSucc 0]
noncomputable def poly9_43_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 38, .ofNat 0, .negSucc 700, .ofNat 3988, .negSucc 13553, .ofNat 33099, .negSucc 61304, .ofNat 86433, .negSucc 87149, .ofNat 43473, .ofNat 47880, .negSucc 166384, .ofNat 276503, .negSucc 346432, .ofNat 362510, .negSucc 330116, .ofNat 264696, .negSucc 183110, .ofNat 100783, .negSucc 31514, .negSucc 14679, .ofNat 35184, .negSucc 35557, .ofNat 25738, .negSucc 14549, .ofNat 6545, .negSucc 2323, .ofNat 633, .negSucc 124, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 198, .negSucc 924, .ofNat 3176, .negSucc 8470, .ofNat 18122, .negSucc 31634, .ofNat 45194, .negSucc 51718, .ofNat 43201, .negSucc 14308, .negSucc 34757, .ofNat 97712, .negSucc 163962, .ofNat 221617, .negSucc 260374, .ofNat 273741, .negSucc 260431, .ofNat 224737, .negSucc 175376, .ofNat 122920, .negSucc 76605, .ofNat 41895, .negSucc 19770, .ofNat 7880, .negSucc 2577, .ofNat 665, .negSucc 126, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 25, .ofNat 167, .negSucc 688, .ofNat 2014, .negSucc 4351, .ofNat 7030, .negSucc 8295, .ofNat 6410, .negSucc 1262, .negSucc 5721, .ofNat 14136, .negSucc 26709, .ofNat 47773, .negSucc 79252, .ofNat 118927, .negSucc 162774, .ofNat 207760, .negSucc 250715, .ofNat 284614, .negSucc 298155, .ofNat 281865, .negSucc 236053, .ofNat 172766, .negSucc 109354, .ofNat 59279, .negSucc 27204, .ofNat 10405, .negSucc 3239, .ofNat 792, .negSucc 142, .ofNat 17, .negSucc 0]
noncomputable def poly9_43_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 42, .ofNat 310, .negSucc 1471, .ofNat 5121, .negSucc 13792, .ofNat 29703, .negSucc 52134, .ofNat 75371, .negSucc 90079, .ofNat 88965, .negSucc 73199, .ofNat 54183, .negSucc 48139, .ofNat 66817, .negSucc 110592, .ofNat 168230, .negSucc 222392, .ofNat 256876, .negSucc 262084, .ofNat 237543, .negSucc 191259, .ofNat 136201, .negSucc 85123, .ofNat 46196, .negSucc 21467, .ofNat 8388, .negSucc 2686, .ofNat 680, .negSucc 127, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 58, .ofNat 436, .negSucc 2116, .ofNat 7521, .negSucc 20693, .ofNat 45680, .negSucc 82935, .ofNat 126477, .negSucc 165618, .ofNat 191441, .negSucc 202213, .ofNat 201797, .negSucc 192495, .ofNat 170788, .negSucc 131526, .ofNat 76404, .negSucc 16987, .negSucc 31694, .ofNat 60854, .negSucc 71607, .ofNat 70538, .negSucc 63259, .ofNat 52245, .negSucc 38809, .ofNat 25110, .negSucc 13741, .ofNat 6194, .negSucc 2232, .ofNat 619, .negSucc 123, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 101, .negSucc 492, .ofNat 1825, .negSucc 5465, .ofNat 13817, .negSucc 30311, .ofNat 58687, .negSucc 101058, .ofNat 155022, .negSucc 211430, .ofNat 255548, .negSucc 272777, .ofNat 256481, .negSucc 212472, .ofNat 156320, .negSucc 104842, .ofNat 67874, .negSucc 45756, .ofNat 33024, .negSucc 24022, .ofNat 16111, .negSucc 9333, .ofNat 4482, .negSucc 1723, .ofNat 510, .negSucc 108, .ofNat 15, .negSucc 0]
noncomputable def poly9_43_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 102, .negSucc 507, .ofNat 1936, .negSucc 6003, .ofNat 15743, .negSucc 35792, .ofNat 71788, .negSucc 128491, .ofNat 206594, .negSucc 298658, .ofNat 385896, .negSucc 438966, .ofNat 425926, .negSucc 325947, .ofNat 141250, .ofNat 101231, .negSucc 359324, .ofNat 588916, .negSucc 753421, .ofNat 828584, .negSucc 806282, .ofNat 698459, .negSucc 536674, .ofNat 362808, .negSucc 213557, .ofNat 108117, .negSucc 46382, .ofNat 16543, .negSucc 4777, .ofNat 1075, .negSucc 176, .ofNat 19, .negSucc 0]
noncomputable def poly9_43_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 345, .ofNat 971, .negSucc 1742, .ofNat 912, .ofNat 6494, .negSucc 29565, .ofNat 79349, .negSucc 162246, .ofNat 271217, .negSucc 381108, .ofNat 454561, .negSucc 458171, .ofNat 379688, .negSucc 234437, .ofNat 57062, .ofNat 114305, .negSucc 250341, .ofNat 334415, .negSucc 361346, .ofNat 336215, .negSucc 273702, .ofNat 194922, .negSucc 120618, .ofNat 64190, .negSucc 28988, .ofNat 10919, .negSucc 3348, .ofNat 807, .negSucc 143, .ofNat 17, .negSucc 0]
noncomputable def poly9_43_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 88, .negSucc 412, .ofNat 1528, .negSucc 4783, .ofNat 13108, .negSucc 31648, .ofNat 66921, .negSucc 122841, .ofNat 194355, .negSucc 263256, .ofNat 301917, .negSucc 285352, .ofNat 204485, .negSucc 71315, .negSucc 86820, .ofNat 238433, .negSucc 356774, .ofNat 423885, .negSucc 432399, .ofNat 387332, .negSucc 305839, .ofNat 212061, .negSucc 128158, .ofNat 66841, .negSucc 29702, .ofNat 11057, .negSucc 3365, .ofNat 808, .negSucc 143, .ofNat 17, .negSucc 0]
noncomputable def poly9_43_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 71, .negSucc 268, .ofNat 725, .negSucc 1487, .ofNat 2538, .negSucc 4185, .ofNat 7758, .negSucc 15703, .ofNat 30491, .negSucc 53154, .ofNat 83105, .negSucc 118928, .ofNat 158054, .negSucc 194737, .ofNat 219517, .negSucc 223228, .ofNat 203773, .negSucc 169300, .ofNat 133631, .negSucc 107051, .ofNat 90570, .negSucc 78195, .ofNat 63939, .negSucc 46605, .ofNat 29221, .negSucc 15409, .ofNat 6700, .negSucc 2341, .ofNat 634, .negSucc 124, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 37, .ofNat 15, .negSucc 815, .ofNat 4582, .negSucc 15871, .ofNat 40390, .negSucc 80587, .ofNat 130562, .negSucc 176148, .ofNat 203219, .negSucc 208200, .ofNat 200068, .negSucc 190475, .ofNat 181893, .negSucc 166748, .ofNat 138837, .negSucc 104096, .ofNat 78052, .negSucc 71933, .ofNat 82116, .negSucc 93460, .ofNat 92231, .negSucc 75691, .ofNat 51183, .negSucc 28365, .ofNat 12751, .negSucc 4557, .ofNat 1252, .negSucc 248, .ofNat 32, .negSucc 1]
noncomputable def poly9_43_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 196, .negSucc 894, .ofNat 2950, .negSucc 7347, .ofNat 14021, .negSucc 19987, .ofNat 18601, .negSucc 1961, .negSucc 33627, .ofNat 82604, .negSucc 129677, .ofNat 155222, .negSucc 143513, .ofNat 89147, .ofNat 1300, .negSucc 111838, .ofNat 221560, .negSucc 309378, .ofNat 358796, .negSucc 362248, .ofNat 323508, .negSucc 256401, .ofNat 179755, .negSucc 110620, .ofNat 59088, .negSucc 26985, .ofNat 10331, .negSucc 3226, .ofNat 791, .negSucc 142, .ofNat 17, .negSucc 0]
noncomputable def poly9_43_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 26, .ofNat 182, .negSucc 803, .ofNat 2608, .negSucc 6669, .ofNat 14321, .negSucc 27578, .ofNat 50539, .negSucc 90261, .ofNat 154024, .negSucc 241944, .ofNat 339743, .negSucc 419205, .ofNat 449073, .negSucc 410331, .ofNat 306179, .negSucc 161032, .ofNat 10447, .ofNat 111897, .negSucc 184524, .ofNat 203084, .negSucc 179006, .ofNat 132632, .negSucc 83909, .ofNat 45463, .negSucc 20998, .ofNat 8171, .negSucc 2620, .ofNat 668, .negSucc 126, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 43, .ofNat 323, .negSucc 1554, .ofNat 5460, .negSucc 14770, .ofNat 31786, .negSucc 55451, .ofNat 79183, .negSucc 92414, .ofNat 85853, .negSucc 55982, .ofNat 4701, .ofNat 64345, .negSucc 146975, .ofNat 234958, .negSucc 312409, .ofNat 358657, .negSucc 357962, .ofNat 309126, .negSucc 227129, .ofNat 135764, .negSucc 56995, .ofNat 3602, .ofNat 22550, .negSucc 27774, .ofNat 21752, .negSucc 12934, .ofNat 6050, .negSucc 2215, .ofNat 618, .negSucc 123, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 60, .ofNat 466, .negSucc 2342, .ofNat 8644, .negSucc 24794, .ofNat 57327, .negSucc 109528, .ofNat 176234, .negSucc 242447, .ofNat 288354, .negSucc 297133, .ofNat 259307, .negSucc 172046, .ofNat 38318, .ofNat 130148, .negSucc 309175, .ofNat 465004, .negSucc 565810, .ofNat 595027, .negSucc 556776, .ofNat 470652, .negSucc 361556, .ofNat 251771, .negSucc 157310, .ofNat 86776, .negSucc 41392, .ofNat 16652, .negSucc 5475, .ofNat 1411, .negSucc 266, .ofNat 33, .negSucc 1]
noncomputable def poly9_43_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 98, .negSucc 446, .ofNat 1472, .negSucc 3683, .ofNat 7224, .negSucc 11397, .ofNat 15191, .negSucc 19220, .ofNat 27516, .negSucc 45979, .ofNat 76503, .negSucc 110612, .ofNat 129098, .negSucc 110149, .ofNat 41363, .ofNat 72567, .negSucc 210948, .ofNat 344866, .negSucc 446244, .ofNat 494938, .negSucc 483516, .ofNat 419469, .negSucc 322978, .ofNat 219601, .negSucc 130809, .ofNat 67555, .negSucc 29840, .ofNat 11074, .negSucc 3366, .ofNat 808, .negSucc 143, .ofNat 17, .negSucc 0]
noncomputable def poly9_43_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 98, .negSucc 444, .ofNat 1441, .negSucc 3450, .ofNat 6105, .negSucc 7577, .ofNat 5414, .ofNat 124, .negSucc 2818, .negSucc 6562, .ofNat 28836, .negSucc 45311, .ofNat 21915, .ofNat 68345, .negSucc 222033, .ofNat 403546, .negSucc 567255, .ofNat 682308, .negSucc 738714, .ofNat 736035, .negSucc 673820, .ofNat 556313, .negSucc 402876, .ofNat 247303, .negSucc 122502, .ofNat 44197, .negSucc 7530, .negSucc 3392, .ofNat 3649, .negSucc 1776, .ofNat 566, .negSucc 120, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 99, .negSucc 460, .ofNat 1565, .negSucc 4060, .ofNat 8203, .negSucc 12788, .ofNat 14563, .negSucc 9649, .negSucc 2500, .ofNat 15136, .negSucc 14655, .negSucc 12417, .ofNat 70154, .negSucc 149570, .ofNat 234516, .negSucc 311730, .ofNat 375468, .negSucc 423058, .ofNat 448046, .negSucc 440127, .ofNat 393262, .negSucc 313836, .ofNat 220367, .negSucc 134434, .ofNat 70396, .negSucc 31222, .ofNat 11538, .negSucc 3472, .ofNat 823, .negSucc 144, .ofNat 17, .negSucc 0]
noncomputable def poly9_43_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 102, .negSucc 513, .ofNat 2029, .negSucc 6724, .ofNat 19420, .negSucc 49540, .ofNat 111678, .negSucc 221411, .ofNat 384118, .negSucc 580453, .ofNat 759529, .negSucc 850526, .ofNat 791755, .negSucc 561153, .ofNat 188980, .ofNat 253938, .negSucc 682028, .ofNat 1019093, .negSucc 1213059, .ofNat 1243617, .negSucc 1125571, .ofNat 905233, .negSucc 646059, .ofNat 407061, .negSucc 224702, .ofNat 107601, .negSucc 44125, .ofNat 15231, .negSucc 4317, .ofNat 969, .negSucc 161, .ofNat 18, .negSucc 0]
noncomputable def poly9_43_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 351, .ofNat 1064, .negSucc 2465, .ofNat 4621, .negSucc 7502, .ofNat 11570, .negSucc 18038, .ofNat 27379, .negSucc 35937, .ofNat 33623, .negSucc 6443, .negSucc 55738, .ofNat 150813, .negSucc 261122, .ofNat 357821, .negSucc 411065, .ofNat 401910, .negSucc 331041, .ofNat 219972, .negSucc 102626, .ofNat 10530, .ofNat 40293, .negSucc 52912, .ofNat 42585, .negSucc 25657, .ofNat 12070, .negSucc 4429, .ofNat 1236, .negSucc 247, .ofNat 32, .negSucc 1]
noncomputable def poly9_43_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 48, .negSucc 32, .negSucc 777, .ofNat 5283, .negSucc 20560, .ofNat 57932, .negSucc 127240, .ofNat 224966, .negSucc 323886, .ofNat 376802, .negSucc 338823, .ofNat 195661, .ofNat 23789, .negSucc 260994, .ofNat 456187, .negSucc 570105, .ofNat 588530, .negSucc 516760, .ofNat 375873, .negSucc 201777, .ofNat 38837, .ofNat 75396, .negSucc 125555, .ofNat 121925, .negSucc 89661, .ofNat 53039, .negSucc 25652, .ofNat 10121, .negSucc 3205, .ofNat 790, .negSucc 142, .ofNat 17, .negSucc 0]
noncomputable def poly9_43_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 226, .negSucc 1120, .ofNat 4073, .negSucc 11448, .ofNat 25668, .negSucc 46580, .ofNat 68358, .negSucc 78790, .ofNat 63285, .negSucc 12315, .negSucc 72167, .ofNat 175671, .negSucc 275983, .ofNat 350822, .negSucc 384279, .ofNat 370153, .negSucc 312555, .ofNat 224794, .negSucc 126372, .ofNat 37865, .ofNat 25211, .negSucc 56875, .ofNat 61254, .negSucc 48954, .ofNat 31437, .negSucc 16527, .ofNat 7088, .negSucc 2434, .ofNat 648, .negSucc 125, .ofNat 16, .negSucc 0]
noncomputable def poly9_43_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 28, .ofNat 210, .negSucc 996, .ofNat 3464, .negSucc 9372, .ofNat 20687, .negSucc 38960, .ofNat 65865, .negSucc 104967, .ofNat 161697, .negSucc 237485, .ofNat 319885, .negSucc 378359, .ofNat 374590, .negSucc 283305, .ofNat 107999, .ofNat 120669, .negSucc 360087, .ofNat 570373, .negSucc 719854, .ofNat 785854, .negSucc 759027, .ofNat 650551, .negSucc 492729, .ofNat 327584, .negSucc 189632, .ofNat 94655, .negSucc 40230, .ofNat 14313, .negSucc 4158, .ofNat 951, .negSucc 160, .ofNat 18, .negSucc 0]
noncomputable def poly9_43_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 46, .ofNat 369, .negSucc 1907, .ofNat 7242, .negSucc 21363, .ofNat 50700, .negSucc 98947, .ofNat 161021, .negSucc 219920, .ofNat 251304, .negSucc 235027, .ofNat 166866, .negSucc 63037, .negSucc 44652, .ofNat 120001, .negSucc 134999, .ofNat 79834, .ofNat 32660, .negSucc 170142, .ofNat 291831, .negSucc 363863, .ofNat 371807, .negSucc 323858, .ofNat 243875, .negSucc 159094, .ofNat 89416, .negSucc 42790, .ofNat 17125, .negSucc 5582, .ofNat 1426, .negSucc 267, .ofNat 33, .negSucc 1]
noncomputable def poly9_43_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 64, .ofNat 529, .negSucc 2837, .ofNat 11197, .negSucc 34432, .ofNat 85542, .negSucc 175902, .ofNat 304850, .negSucc 451860, .ofNat 580450, .negSucc 654193, .ofNat 652962, .negSucc 576057, .ofNat 432611, .negSucc 233135, .negSucc 6860, .ofNat 257073, .negSucc 472418, .ofNat 609734, .negSucc 649325, .ofNat 603114, .negSucc 503702, .ofNat 385569, .negSucc 272815, .ofNat 177831, .negSucc 105312, .ofNat 55504, .negSucc 25411, .ofNat 9838, .negSucc 3118, .ofNat 776, .negSucc 141, .ofNat 17, .negSucc 0]
noncomputable def poly9_43_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 14, .ofNat 113, .negSucc 561, .ofNat 2066, .negSucc 6001, .ofNat 14515, .negSucc 30680, .ofNat 59320, .negSucc 108219, .ofNat 187262, .negSucc 302060, .ofNat 442956, .negSucc 577591, .ofNat 657424, .negSucc 639408, .ofNat 510317, .negSucc 296225, .ofNat 50214, .ofNat 172149, .negSucc 332613, .ofNat 416157, .negSucc 426469, .ofNat 379335, .negSucc 297533, .ofNat 205785, .negSucc 124603, .ofNat 65321, .negSucc 29221, .ofNat 10950, .negSucc 3350, .ofNat 807, .negSucc 143, .ofNat 17, .negSucc 0]
noncomputable def poly9_43_s37 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 14, .ofNat 113, .negSucc 560, .ofNat 2051, .negSucc 5894, .ofNat 14045, .negSucc 29324, .ofNat 56950, .negSucc 107456, .ofNat 197461, .negSucc 341648, .ofNat 534089, .negSucc 729866, .ofNat 846778, .negSucc 796547, .ofNat 529840, .negSucc 63651, .negSucc 527236, .ofNat 1142864, .negSucc 1686955, .ofNat 2078373, .negSucc 2255826, .ofNat 2191180, .negSucc 1907618, .ofNat 1482437, .negSucc 1021985, .ofNat 620563, .negSucc 329205, .ofNat 151107, .negSucc 59276, .ofNat 19544, .negSucc 5286, .ofNat 1131, .negSucc 179, .ofNat 19, .negSucc 0]
noncomputable def poly9_43_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 14, .ofNat 113, .negSucc 557, .ofNat 1995, .negSucc 5377, .ofNat 10917, .negSucc 15443, .ofNat 8981, .ofNat 26410, .negSucc 111415, .ofNat 256732, .negSucc 448119, .ofNat 639908, .negSucc 765515, .ofNat 763162, .negSucc 603343, .ofNat 302395, .ofNat 83968, .negSucc 480301, .ofNat 812693, .negSucc 1024884, .ofNat 1089024, .negSucc 1011398, .ofNat 830285, .negSucc 603059, .ofNat 385937, .negSucc 216031, .ofNat 104717, .negSucc 43380, .ofNat 15091, .negSucc 4300, .ofNat 968, .negSucc 161, .ofNat 18, .negSucc 0]
noncomputable def poly9_43_s39 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 14, .ofNat 116, .negSucc 614, .ofNat 2530, .negSucc 8665, .ofNat 25732, .negSucc 67432, .ofNat 156435, .negSucc 319981, .ofNat 573881, .negSucc 897650, .ofNat 1217141, .negSucc 1415700, .ofNat 1379025, .negSucc 1050991, .ofNat 464781, .ofNat 269443, .negSucc 1007282, .ofNat 1614301, .negSucc 1993719, .ofNat 2099902, .negSucc 1945303, .ofNat 1598405, .negSucc 1163960, .ofNat 747281, .negSucc 419702, .ofNat 204145, .negSucc 84885, .ofNat 29654, .negSucc 8491, .ofNat 1921, .negSucc 322, .ofNat 36, .negSucc 1]
noncomputable def poly9_43_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 97, .negSucc 434, .ofNat 1404, .negSucc 3459, .ofNat 6834, .negSucc 11528, .ofNat 18294, .negSucc 29982, .ofNat 50841, .negSucc 82132, .ofNat 117269, .negSucc 142703, .ofNat 146295, .negSucc 126169, .ofNat 91669, .negSucc 56433, .ofNat 31680, .negSucc 25091, .ofNat 42032, .negSucc 82959, .ofNat 138056, .negSucc 187091, .ofNat 209059, .negSucc 195047, .ofNat 153130, .negSucc 101484, .ofNat 56701, .negSucc 26539, .ofNat 10278, .negSucc 3223, .ofNat 791, .negSucc 142, .ofNat 17, .negSucc 0]
noncomputable def poly9_43_s41 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 11, .ofNat 59, .negSucc 79, .negSucc 755, .ofNat 6114, .negSucc 25958, .ofNat 78386, .negSucc 183502, .ofNat 345944, .negSucc 535036, .ofNat 683513, .negSucc 718191, .ofNat 607081, .negSucc 384479, .ofNat 129549, .ofNat 83818, .negSucc 221463, .ofNat 282944, .negSucc 273826, .ofNat 193724, .negSucc 51791, .negSucc 115212, .ofNat 250973, .negSucc 311247, .ofNat 289848, .negSucc 216536, .ofNat 132588, .negSucc 66769, .ofNat 27430, .negSucc 9015, .ofNat 2291, .negSucc 423, .ofNat 51, .negSucc 2]
noncomputable def poly9_43_s42 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 31, .ofNat 256, .negSucc 1344, .ofNat 5164, .negSucc 15293, .ofNat 35966, .negSucc 67949, .ofNat 102367, .negSucc 117379, .ofNat 83848, .ofNat 19350, .negSucc 188399, .ofNat 387953, .negSucc 560883, .ofNat 649558, .negSucc 616940, .ofNat 458000, .negSucc 199416, .negSucc 108604, .ofNat 404566, .negSucc 630309, .ofNat 746256, .negSucc 742632, .ofNat 641164, .negSucc 485111, .ofNat 321813, .negSucc 186236, .ofNat 93162, .negSucc 39751, .ofNat 14206, .negSucc 4143, .ofNat 950, .negSucc 160, .ofNat 18, .negSucc 0]
noncomputable def poly9_43_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 30, .ofNat 239, .negSucc 1205, .ofNat 4450, .negSucc 12784, .ofNat 29965, .negSucc 59951, .ofNat 107765, .negSucc 183085, .ofNat 302498, .negSucc 481771, .ofNat 715854, .negSucc 960047, .ofNat 1133539, .negSucc 1151584, .ofNat 967404, .negSucc 595841, .ofNat 107124, .ofNat 398893, .negSucc 821304, .ofNat 1082276, .negSucc 1146636, .ofNat 1032642, .negSucc 804368, .ofNat 544126, .negSucc 319005, .ofNat 161117, .negSucc 69400, .ofNat 25105, .negSucc 7447, .ofNat 1746, .negSucc 303, .ofNat 35, .negSucc 1]
noncomputable def poly9_43_s44 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 49, .ofNat 416, .negSucc 2274, .ofNat 9120, .negSucc 28378, .ofNat 70931, .negSucc 145504, .ofNat 248259, .negSucc 354555, .ofNat 422902, .negSucc 413295, .ofNat 308702, .negSucc 123721, .negSucc 104296, .ofNat 331322, .negSucc 516933, .ofNat 627202, .negSucc 638406, .ofNat 546477, .negSucc 375257, .ofNat 172392, .ofNat 8913, .negSucc 131098, .ofNat 183277, .negSucc 178042, .ofNat 139741, .negSucc 92317, .ofNat 51812, .negSucc 24567, .ofNat 9692, .negSucc 3101, .ofNat 775, .negSucc 141, .ofNat 17, .negSucc 0]
noncomputable def poly9_43_s45 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 68, .ofNat 594, .negSucc 3364, .ofNat 14006, .negSucc 45419, .ofNat 118981, .negSucc 258024, .ofNat 471706, .negSucc 737623, .ofNat 999132, .negSucc 1184995, .ofNat 1238450, .negSucc 1132498, .ofNat 863965, .negSucc 443500, .negSucc 98690, .ofNat 696397, .negSucc 1246598, .ofNat 1640549, .negSucc 1810163, .ofNat 1754918, .negSucc 1531131, .ofNat 1217778, .negSucc 886143, .ofNat 586913, .negSucc 349399, .ofNat 183673, .negSucc 83456, .ofNat 31966, .negSucc 10005, .ofNat 2454, .negSucc 441, .ofNat 52, .negSucc 2]

noncomputable def poly9_43 : ℕ → List ℤ
  | 0 => poly9_43_s0
  | 1 => poly9_43_s1
  | 2 => poly9_43_s2
  | 3 => poly9_43_s3
  | 4 => poly9_43_s4
  | 5 => poly9_43_s5
  | 6 => poly9_43_s6
  | 7 => poly9_43_s7
  | 8 => poly9_43_s8
  | 9 => poly9_43_s9
  | 10 => poly9_43_s10
  | 11 => poly9_43_s11
  | 12 => poly9_43_s12
  | 13 => poly9_43_s13
  | 14 => poly9_43_s14
  | 15 => poly9_43_s15
  | 16 => poly9_43_s16
  | 17 => poly9_43_s17
  | 18 => poly9_43_s18
  | 19 => poly9_43_s19
  | 20 => poly9_43_s20
  | 21 => poly9_43_s21
  | 22 => poly9_43_s22
  | 23 => poly9_43_s23
  | 24 => poly9_43_s24
  | 25 => poly9_43_s25
  | 26 => poly9_43_s26
  | 27 => poly9_43_s27
  | 28 => poly9_43_s28
  | 29 => poly9_43_s29
  | 30 => poly9_43_s30
  | 31 => poly9_43_s31
  | 32 => poly9_43_s32
  | 33 => poly9_43_s33
  | 34 => poly9_43_s34
  | 35 => poly9_43_s35
  | 36 => poly9_43_s36
  | 37 => poly9_43_s37
  | 38 => poly9_43_s38
  | 39 => poly9_43_s39
  | 40 => poly9_43_s40
  | 41 => poly9_43_s41
  | 42 => poly9_43_s42
  | 43 => poly9_43_s43
  | 44 => poly9_43_s44
  | 45 => poly9_43_s45
  | 46 => []
  | 47 => polyD9_43
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit9_43 : OrbitCert where
  a := 9
  b := 43
  k := 1
  n := 46
  node := node9_43
  win := winIdx9_43
  lose := loseIdx9_43
  dist := dist9_43
  poly := poly9_43
  polyD := polyD9_43

theorem orbit9_43_graph : orbit9_43.checkGraph = true := by
  decide +kernel

theorem orbit9_43_harmonic_part1 :
    (List.range' 0 20).all orbit9_43.harmonicAt = true := by
  decide +kernel

theorem orbit9_43_harmonic_part2 :
    (List.range' 20 20).all orbit9_43.harmonicAt = true := by
  decide +kernel

theorem orbit9_43_harmonic_part3 :
    (List.range' 40 6).all orbit9_43.harmonicAt = true := by
  decide +kernel

theorem orbit9_43_harmonic : ∀ i < orbit9_43.n, orbit9_43.harmonicAt i = true := by
  intro i hi
  have hn : orbit9_43.n = 46 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 46)) with h | h | h
  · exact range'_all_apply orbit9_43_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit9_43_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit9_43_harmonic_part3 (by omega) (by omega)

theorem orbit9_43_excess :
    zpolyEq (orbit9_43.excessPoly 17 26 8)
      (zpolyShift 4 (zpolyMulOneSub2W polyR9_43)) = true := by
  decide +kernel

theorem polyR9_43_bern : bernCert polyR9_43 bernR9_43 = true := by
  decide +kernel

theorem polyD9_43_bern : bernCert polyD9_43 bernD9_43 = true := by
  decide +kernel

theorem polyR9_43_quarter : homogQuarter polyR9_43 = (242218541649784644, 32) := by
  decide +kernel

theorem polyD9_43_quarter : homogQuarter polyD9_43 = (431329951539320890780, 37) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{9/43} ⊆ S_{9/43}`: the cap is obstructed. -/
theorem coarseGrid_subset_9_43 :
    CoarseGrid 43 ⊆ ReachableOneSubL ((9 : ℝ) / 43) := by
  have hmem : (9, 43) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (9, 43) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 9/43`. -/
theorem no_schweinsberg_9_43 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((9 : ℝ) / 43) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 9) (b := 43)
    (by omega) (by omega) coarseGrid_subset_9_43

theorem fortune_9_43_mem :
    ((33 : ℝ) / 86) ∈ Set.Ioo ((9 : ℝ) / 43) (1 - ((9 : ℝ) / 43)) := by
  constructor <;> norm_num

theorem stake_9_43_lt_boldStake :
    ((17 : ℝ) / 86) < boldStake ((9 : ℝ) / 43) ((33 : ℝ) / 86) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_9_43 :
    IsValidStake ((9 : ℝ) / 43) ((33 : ℝ) / 86) ((17 : ℝ) / 86) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR9_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR9_43 w :=
  zpolyEval_pos_of_bernCert polyR9_43_bern hw

lemma polyD9_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD9_43 w :=
  zpolyEval_pos_of_bernCert polyD9_43_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 9/43` at
`(33/86, 17/86)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_9_43_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 43) w Q) :
    bellmanExcess w Q ((33 : ℝ) / 86) ((17 : ℝ) / 86) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR9_43 w / zpolyEval polyD9_43 w :=
  orbit9_43.excess_eq orbit9_43_graph orbit9_43_harmonic
    (ix := 17) (ip := 26) (im := 8) (by decide) (by decide) (by decide)
    orbit9_43_excess
    (by rw [show orbit9_43.a = 9 from rfl, show orbit9_43.b = 43 from rfl]; norm_num)
    (by rw [show orbit9_43.node 17 = 33 from rfl, show orbit9_43.M = 86 from rfl]; norm_num)
    (by rw [show orbit9_43.node 26 = 50 from rfl, show orbit9_43.M = 86 from rfl]; norm_num)
    (by rw [show orbit9_43.node 8 = 16 from rfl, show orbit9_43.M = 86 from rfl]; norm_num)
    hw (polyD9_43_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_9_43_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((9 : ℝ) / 43) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((33 : ℝ) / 86) ((17 : ℝ) / 86) =
      121109270824892322 / 107832487884830222695 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_9_43_eq_rat hw hQ, zpolyEval_quarter polyR9_43_quarter,
    zpolyEval_quarter polyD9_43_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `17/86` strictly beats bold play at `33/86`. -/
theorem bellmanExcess_9_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 43) w Q) :
    0 < bellmanExcess w Q ((33 : ℝ) / 86) ((17 : ℝ) / 86) := by
  rw [bellmanExcess_9_43_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR9_43_pos hw
  have hD_pos := polyD9_43_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (9/43) w` has strictly positive
one-step Bellman excess at `(33/86, 17/86)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_9_43_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((9 : ℝ) / 43) w) ((33 : ℝ) / 86) ((17 : ℝ) / 86) :=
  bellmanExcess_9_43_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 9/43` (used in `Sturm50`). -/
theorem witness_9_43 :
    ∃ x s : ℝ, x ∈ DyadicOver 43 ∧ s ∈ DyadicOver 43 ∧
      0 < s ∧ s < boldStake ((9 : ℝ) / 43) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 43) w) x s :=
  ⟨((33 : ℝ) / 86), ((17 : ℝ) / 86),
    ⟨1, 33, by push_cast; norm_num⟩,
    ⟨1, 17, by push_cast; norm_num⟩,
    by norm_num, stake_9_43_lt_boldStake, fun _ hw => boldValue_9_43_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 9/43` (used in `Sturm50`). -/
theorem valid_witness_9_43 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((9 : ℝ) / 43) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((9 : ℝ) / 43) w) x s :=
  ⟨((33 : ℝ) / 86), ⟨by norm_num, by norm_num⟩, ((17 : ℝ) / 86), isValidStake_9_43,
    fun _ hw => boldValue_9_43_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

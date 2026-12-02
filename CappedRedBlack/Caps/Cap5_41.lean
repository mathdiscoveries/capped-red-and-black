module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/41`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 27/164` and stake `s = 17/164` (bold stake `5/41`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 57 states `node i / 164`
(`164 = 2^2 · 41`). Each state's bold value is `poly i / D` with `D` of degree
40; the excess numerator is `w^9 (1 - 2w) R(w)` with `R` of degree 31. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_41 : ℕ → ℕ
  | 0 => 4
  | 1 => 7
  | 2 => 8
  | 3 => 10
  | 4 => 12
  | 5 => 14
  | 6 => 16
  | 7 => 20
  | 8 => 24
  | 9 => 27
  | 10 => 28
  | 11 => 30
  | 12 => 32
  | 13 => 36
  | 14 => 40
  | 15 => 44
  | 16 => 47
  | 17 => 48
  | 18 => 50
  | 19 => 52
  | 20 => 56
  | 21 => 60
  | 22 => 64
  | 23 => 67
  | 24 => 68
  | 25 => 70
  | 26 => 72
  | 27 => 76
  | 28 => 80
  | 29 => 84
  | 30 => 87
  | 31 => 88
  | 32 => 90
  | 33 => 92
  | 34 => 96
  | 35 => 100
  | 36 => 104
  | 37 => 107
  | 38 => 108
  | 39 => 110
  | 40 => 112
  | 41 => 116
  | 42 => 120
  | 43 => 124
  | 44 => 127
  | 45 => 128
  | 46 => 130
  | 47 => 132
  | 48 => 136
  | 49 => 140
  | 50 => 144
  | 51 => 147
  | 52 => 148
  | 53 => 150
  | 54 => 152
  | 55 => 156
  | 56 => 160
  | 57 => 0
  | 58 => 164
  | _ => 0

noncomputable def winIdx5_41 : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 8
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
  | 33 => 40
  | 34 => 41
  | 35 => 42
  | 36 => 43
  | 37 => 44
  | 38 => 45
  | 39 => 46
  | 40 => 47
  | 41 => 48
  | 42 => 49
  | 43 => 50
  | 44 => 51
  | 45 => 52
  | 46 => 53
  | 47 => 54
  | 48 => 55
  | 49 => 56
  | 50 => 58
  | 51 => 58
  | 52 => 58
  | 53 => 58
  | 54 => 58
  | 55 => 58
  | 56 => 58
  | _ => 57

noncomputable def loseIdx5_41 : ℕ → ℕ
  | 0 => 57
  | 1 => 57
  | 2 => 57
  | 3 => 57
  | 4 => 57
  | 5 => 57
  | 6 => 57
  | 7 => 57
  | 8 => 0
  | 9 => 1
  | 10 => 2
  | 11 => 3
  | 12 => 4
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
  | 35 => 28
  | 36 => 29
  | 37 => 30
  | 38 => 31
  | 39 => 32
  | 40 => 33
  | 41 => 34
  | 42 => 35
  | 43 => 36
  | 44 => 37
  | 45 => 38
  | 46 => 39
  | 47 => 40
  | 48 => 41
  | 49 => 42
  | 50 => 43
  | 51 => 46
  | 52 => 47
  | 53 => 48
  | 54 => 49
  | 55 => 52
  | 56 => 55
  | _ => 57

noncomputable def dist5_41 : ℕ → ℕ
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
  | 22 => 4
  | 23 => 4
  | 24 => 4
  | 25 => 4
  | 26 => 4
  | 27 => 4
  | 28 => 4
  | 29 => 4
  | 30 => 4
  | 31 => 4
  | 32 => 4
  | 33 => 4
  | 34 => 4
  | 35 => 4
  | 36 => 3
  | 37 => 3
  | 38 => 3
  | 39 => 3
  | 40 => 3
  | 41 => 3
  | 42 => 3
  | 43 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | _ => 0

/-- Common denominator `D` (degree 40) of every orbit value. -/
noncomputable def polyD5_41 : List ℤ := [.ofNat 1, .negSucc 26, .ofNat 355, .negSucc 3020, .ofNat 18653, .negSucc 88758, .ofNat 337214, .negSucc 1044206, .ofNat 2659920, .negSucc 5554985, .ofNat 9275029, .negSucc 11365501, .ofNat 6535850, .ofNat 12427097, .negSucc 50964014, .ofNat 107187388, .negSucc 167937808, .ofNat 210660448, .negSucc 212431280, .ofNat 162181322, .negSucc 68592682, .negSucc 42119700, .ofNat 137886065, .negSucc 194975197, .ofNat 206531554, .negSucc 181728178, .ofNat 137991317, .negSucc 92043949, .ofNat 54419062, .negSucc 28638909, .ofNat 13430762, .negSucc 5605419, .ofNat 2074432, .negSucc 676531, .ofNat 192625, .negSucc 47228, .ofNat 9771, .negSucc 1652, .ofNat 217, .negSucc 19, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 31). -/
noncomputable def polyR5_41 : List ℤ := [.ofNat 1, .negSucc 21, .ofNat 232, .negSucc 1554, .ofNat 7400, .negSucc 26405, .ofNat 72461, .negSucc 152930, .ofNat 238176, .negSucc 226628, .negSucc 48483, .ofNat 724305, .negSucc 1748007, .ofNat 2775268, .negSucc 3270009, .ofNat 2808484, .negSucc 1389133, .negSucc 506312, .ofNat 2173825, .negSucc 3080707, .ofNat 3108759, .negSucc 2513397, .ofNat 1693095, .negSucc 964021, .ofNat 465033, .negSucc 188913, .ofNat 63741, .negSucc 17449, .ofNat 3733, .negSucc 585, .ofNat 60, .negSucc 2]

noncomputable def bernR5_41 : List ℕ := [10485, 424512, 8418384, 108931560, 1033530752, 7658747680, 46096954112, 231361936512, 986443483136, 3621310645760, 11560937197568, 32333488814080, 79649623482368, 173476044447744, 334889425879040, 573792304300032, 872839264600064, 1178005488271360, 1408235100700672, 1487148230377472, 1382081482457088, 1124613362810880, 795943519649792, 485791402819584, 252863498420224, 110628324769792, 39892864204800, 11538429640704, 2571880103936, 414464344064, 42949672960, 2147483648]

noncomputable def bernD5_41 : List ℕ := [5104869, 204194760, 4132141580, 56149168600, 574104350288, 4694978127840, 31888652056128, 184493224699392, 925660420808704, 4081135676549120, 15969773400053760, 55890032599339008, 175984392620990464, 500880212012974080, 1293236932094377984, 3037418753567916032, 6502874429774757888, 12708952495571075072, 22694294410272440320, 37043867377240375296, 55271921763386130432, 75351337558345777152, 93777947546724859904, 106407177057896235008, 109885583976422178816, 103046867125494874112, 87506185670507888640, 67060163124372963328, 46185235937461534720, 28441916754714689536, 15565378995548585984, 7513305772588007424, 3168944115006046208, 1154250307358687232, 357611965046063104, 92371930354548736, 19349686661939200, 3157110200205312, 376307854606336, 29137058136064, 1099511627776]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_41_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 145, .negSucc 634, .ofNat 1115, .ofNat 4698, .negSucc 46093, .ofNat 208336, .negSucc 663677, .ofNat 1648515, .negSucc 3333471, .ofNat 5614435, .negSucc 7980211, .ofNat 9640741, .negSucc 9922924, .ofNat 8679936, .negSucc 6391908, .ofNat 3873665, .negSucc 1825249, .ofNat 549328, .ofNat 33659, .negSucc 185157, .ofNat 153311, .negSucc 85680, .ofNat 37145, .negSucc 12948, .ofNat 3641, .negSucc 810, .ofNat 137, .negSucc 15, .ofNat 1]
noncomputable def poly5_41_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 216, .negSucc 1447, .ofNat 7101, .negSucc 27077, .ofNat 83159, .negSucc 209603, .ofNat 435936, .negSucc 739951, .ofNat 981970, .negSucc 873916, .ofNat 59035, .ofNat 1677665, .negSucc 4177553, .ofNat 6852024, .negSucc 8911453, .ofNat 9759421, .negSucc 9276416, .ofNat 7806311, .negSucc 5903955, .ofNat 4057968, .negSucc 2550878, .ofNat 1467038, .negSucc 767488, .ofNat 361377, .negSucc 151025, .ofNat 55111, .negSucc 17223, .ofNat 4499, .negSucc 948, .ofNat 153, .negSucc 16, .ofNat 1]
noncomputable def poly5_41_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 145, .negSucc 634, .ofNat 1115, .ofNat 4698, .negSucc 46093, .ofNat 208336, .negSucc 663677, .ofNat 1648515, .negSucc 3333471, .ofNat 5614435, .negSucc 7980211, .ofNat 9640741, .negSucc 9922924, .ofNat 8679936, .negSucc 6391908, .ofNat 3873665, .negSucc 1825249, .ofNat 549328, .ofNat 33659, .negSucc 185157, .ofNat 153311, .negSucc 85680, .ofNat 37145, .negSucc 12948, .ofNat 3641, .negSucc 810, .ofNat 137, .negSucc 15, .ofNat 1]
noncomputable def poly5_41_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 683, .negSucc 4623, .ofNat 22611, .negSucc 84857, .ofNat 253466, .negSucc 616282, .ofNat 1235614, .negSucc 2051571, .ofNat 2802337, .negSucc 3066005, .ofNat 2472638, .negSucc 984232, .negSucc 973869, .ofNat 2680790, .negSucc 3510223, .ofNat 3273850, .negSucc 2277246, .ofNat 1075864, .negSucc 138692, .negSucc 346698, .ofNat 450903, .negSucc 354377, .ofNat 212580, .negSucc 103391, .ofNat 41579, .negSucc 13852, .ofNat 3784, .negSucc 826, .ofNat 138, .negSucc 15, .ofNat 1]
noncomputable def poly5_41_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 213, .negSucc 1381, .ofNat 6403, .negSucc 22373, .ofNat 60595, .negSucc 128237, .ofNat 209654, .negSucc 254173, .ofNat 208144, .negSucc 111487, .ofNat 200324, .negSucc 879889, .ofNat 2481853, .negSucc 4925073, .ofNat 7574384, .negSucc 9498986, .ofNat 9993537, .negSucc 8971419, .ofNat 6946122, .negSucc 4669515, .ofNat 2735895, .negSucc 1398951, .ofNat 623609, .negSucc 241437, .ofNat 80621, .negSucc 22955, .ofNat 5475, .negSucc 1062, .ofNat 160, .negSucc 16, .ofNat 1]
noncomputable def poly5_41_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 216, .negSucc 1447, .ofNat 7101, .negSucc 27077, .ofNat 83159, .negSucc 209603, .ofNat 435936, .negSucc 739951, .ofNat 981970, .negSucc 873916, .ofNat 59035, .ofNat 1677665, .negSucc 4177553, .ofNat 6852024, .negSucc 8911453, .ofNat 9759421, .negSucc 9276416, .ofNat 7806311, .negSucc 5903955, .ofNat 4057968, .negSucc 2550878, .ofNat 1467038, .negSucc 767488, .ofNat 361377, .negSucc 151025, .ofNat 55111, .negSucc 17223, .ofNat 4499, .negSucc 948, .ofNat 153, .negSucc 16, .ofNat 1]
noncomputable def poly5_41_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 145, .negSucc 634, .ofNat 1115, .ofNat 4698, .negSucc 46093, .ofNat 208336, .negSucc 663677, .ofNat 1648515, .negSucc 3333471, .ofNat 5614435, .negSucc 7980211, .ofNat 9640741, .negSucc 9922924, .ofNat 8679936, .negSucc 6391908, .ofNat 3873665, .negSucc 1825249, .ofNat 549328, .ofNat 33659, .negSucc 185157, .ofNat 153311, .negSucc 85680, .ofNat 37145, .negSucc 12948, .ofNat 3641, .negSucc 810, .ofNat 137, .negSucc 15, .ofNat 1]
noncomputable def poly5_41_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 683, .negSucc 4623, .ofNat 22611, .negSucc 84857, .ofNat 253466, .negSucc 616282, .ofNat 1235614, .negSucc 2051571, .ofNat 2802337, .negSucc 3066005, .ofNat 2472638, .negSucc 984232, .negSucc 973869, .ofNat 2680790, .negSucc 3510223, .ofNat 3273850, .negSucc 2277246, .ofNat 1075864, .negSucc 138692, .negSucc 346698, .ofNat 450903, .negSucc 354377, .ofNat 212580, .negSucc 103391, .ofNat 41579, .negSucc 13852, .ofNat 3784, .negSucc 826, .ofNat 138, .negSucc 15, .ofNat 1]
noncomputable def poly5_41_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 213, .negSucc 1381, .ofNat 6403, .negSucc 22373, .ofNat 60595, .negSucc 128237, .ofNat 209654, .negSucc 254173, .ofNat 208144, .negSucc 111487, .ofNat 200324, .negSucc 879889, .ofNat 2481853, .negSucc 4925073, .ofNat 7574384, .negSucc 9498986, .ofNat 9993537, .negSucc 8971419, .ofNat 6946122, .negSucc 4669515, .ofNat 2735895, .negSucc 1398951, .ofNat 623609, .negSucc 241437, .ofNat 80621, .negSucc 22955, .ofNat 5475, .negSucc 1062, .ofNat 160, .negSucc 16, .ofNat 1]
noncomputable def poly5_41_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 215, .negSucc 1426, .ofNat 6894, .negSucc 25824, .ofNat 78100, .negSucc 196250, .ofNat 419122, .negSucc 775277, .ofNat 1261573, .negSucc 1823678, .ofNat 2337266, .negSucc 2587518, .ofNat 2269208, .negSucc 1058581, .negSucc 1215659, .ofNat 4370835, .negSucc 7794235, .ofNat 10612544, .negSucc 12056999, .ofNat 11810868, .negSucc 10123414, .ofNat 7639627, .negSucc 5079862, .ofNat 2965024, .negSucc 1506505, .ofNat 657226, .negSucc 241028, .ofNat 71847, .negSucc 16383, .ofNat 2476, .negSucc 112, .negSucc 47, .ofNat 12, .negSucc 0]
noncomputable def poly5_41_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 216, .negSucc 1447, .ofNat 7101, .negSucc 27077, .ofNat 83159, .negSucc 209603, .ofNat 435936, .negSucc 739951, .ofNat 981970, .negSucc 873916, .ofNat 59035, .ofNat 1677665, .negSucc 4177553, .ofNat 6852024, .negSucc 8911453, .ofNat 9759421, .negSucc 9276416, .ofNat 7806311, .negSucc 5903955, .ofNat 4057968, .negSucc 2550878, .ofNat 1467038, .negSucc 767488, .ofNat 361377, .negSucc 151025, .ofNat 55111, .negSucc 17223, .ofNat 4499, .negSucc 948, .ofNat 153, .negSucc 16, .ofNat 1]
noncomputable def poly5_41_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 193, .negSucc 1190, .ofNat 5246, .negSucc 17373, .ofNat 44021, .negSucc 83204, .ofNat 100847, .ofNat 1296, .negSucc 399547, .ofNat 1300456, .negSucc 2802877, .ofNat 4709895, .negSucc 6423885, .ofNat 7084891, .negSucc 5983625, .ofNat 3040289, .ofNat 1001710, .negSucc 4871793, .ofNat 7401520, .negSucc 8070648, .ofNat 7134510, .negSucc 5328432, .ofNat 3420029, .negSucc 1898476, .ofNat 911378, .negSucc 376465, .ofNat 132488, .negSucc 39098, .ofNat 9443, .negSucc 1795, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly5_41_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 145, .negSucc 634, .ofNat 1115, .ofNat 4698, .negSucc 46093, .ofNat 208336, .negSucc 663677, .ofNat 1648515, .negSucc 3333471, .ofNat 5614435, .negSucc 7980211, .ofNat 9640741, .negSucc 9922924, .ofNat 8679936, .negSucc 6391908, .ofNat 3873665, .negSucc 1825249, .ofNat 549328, .ofNat 33659, .negSucc 185157, .ofNat 153311, .negSucc 85680, .ofNat 37145, .negSucc 12948, .ofNat 3641, .negSucc 810, .ofNat 137, .negSucc 15, .ofNat 1]
noncomputable def poly5_41_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 42, .ofNat 452, .negSucc 3095, .ofNat 15555, .negSucc 61223, .ofNat 196934, .negSucc 533022, .ofNat 1238975, .negSucc 2506992, .ofNat 4449972, .negSucc 6946951, .ofNat 9519323, .negSucc 11375319, .ofNat 11707245, .negSucc 10135785, .ofNat 7007455, .negSucc 3285066, .ofNat 65024, .ofNat 1946733, .negSucc 2657570, .ofNat 2437931, .negSucc 1796463, .ofNat 1124447, .negSucc 612118, .ofNat 292548, .negSucc 122813, .ofNat 44992, .negSucc 14191, .ofNat 3773, .negSucc 817, .ofNat 137, .negSucc 15, .ofNat 1]
noncomputable def poly5_41_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 683, .negSucc 4623, .ofNat 22611, .negSucc 84857, .ofNat 253466, .negSucc 616282, .ofNat 1235614, .negSucc 2051571, .ofNat 2802337, .negSucc 3066005, .ofNat 2472638, .negSucc 984232, .negSucc 973869, .ofNat 2680790, .negSucc 3510223, .ofNat 3273850, .negSucc 2277246, .ofNat 1075864, .negSucc 138692, .negSucc 346698, .ofNat 450903, .negSucc 354377, .ofNat 212580, .negSucc 103391, .ofNat 41579, .negSucc 13852, .ofNat 3784, .negSucc 826, .ofNat 138, .negSucc 15, .ofNat 1]
noncomputable def poly5_41_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 213, .negSucc 1382, .ofNat 6422, .negSucc 22536, .ofNat 61375, .negSucc 129987, .ofNat 206071, .negSucc 203381, .negSucc 46285, .ofNat 760526, .negSucc 2111868, .ofNat 4102097, .negSucc 6466053, .ofNat 8669573, .negSucc 10046568, .ofNat 10064679, .negSucc 8609323, .ofNat 6100425, .negSucc 3319451, .ofNat 1029399, .ofNat 361317, .negSucc 883282, .ofNat 842426, .negSucc 579906, .ofNat 319613, .negSucc 145781, .ofNat 55569, .negSucc 17652, .ofNat 4612, .negSucc 964, .ofNat 154, .negSucc 16, .ofNat 1]
noncomputable def poly5_41_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 214, .negSucc 1404, .ofNat 6657, .negSucc 24160, .ofNat 69551, .negSucc 162071, .ofNat 308885, .negSucc 482514, .ofNat 616033, .negSucc 647790, .ofNat 615344, .negSucc 731631, .ofNat 1336256, .negSucc 2677211, .ofNat 4639559, .negSucc 6658742, .ofNat 7969242, .negSucc 8058330, .ofNat 6978838, .negSucc 5271859, .ofNat 3586852, .negSucc 2322296, .ofNat 1528984, .negSucc 1052892, .ofNat 728021, .negSucc 471639, .ofNat 271374, .negSucc 134289, .ofNat 55951, .negSucc 19246, .ofNat 5335, .negSucc 1149, .ofNat 182, .negSucc 18, .ofNat 1]
noncomputable def poly5_41_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 215, .negSucc 1428, .ofNat 6938, .negSucc 26297, .ofNat 81409, .negSucc 213186, .ofNat 486728, .negSucc 994381, .ofNat 1853984, .negSucc 3186109, .ofNat 5041022, .negSucc 7270241, .ofNat 9417093, .negSucc 10768928, .ofNat 10652212, .negSucc 8843439, .ofNat 5795428, .negSucc 2459262, .negSucc 205040, .ofNat 1683390, .negSucc 2035209, .ofNat 1685855, .negSucc 1105957, .ofNat 600369, .negSucc 273851, .ofNat 105205, .negSucc 33813, .ofNat 8951, .negSucc 1896, .ofNat 306, .negSucc 33, .ofNat 2]
noncomputable def poly5_41_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 190, .negSucc 1122, .ofNat 4498, .negSucc 12066, .ofNat 16786, .ofNat 24264, .negSucc 237476, .ofNat 871045, .negSucc 2251444, .ofNat 4587642, .negSucc 7656786, .ofNat 10578238, .negSucc 11962529, .ofNat 10541762, .negSucc 5993988, .negSucc 614370, .ofNat 7192724, .negSucc 11655867, .ofNat 12952617, .negSucc 11423759, .ofNat 8349067, .negSucc 5120426, .ofNat 2622427, .negSucc 1093195, .ofNat 344420, .negSucc 60493, .negSucc 12482, .ofNat 16333, .negSucc 8193, .ofNat 2815, .negSucc 712, .ofNat 131, .negSucc 15, .ofNat 1]
noncomputable def poly5_41_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 167, .negSucc 868, .ofNat 2710, .negSucc 3086, .negSucc 17316, .ofNat 125367, .negSucc 474844, .ofNat 1310623, .negSucc 2869643, .ofNat 5152117, .negSucc 7660579, .ofNat 9328929, .negSucc 8842710, .ofNat 5318193, .ofNat 1015018, .negSucc 8625792, .ofNat 15248121, .negSucc 18943195, .ofNat 18998616, .negSucc 16102699, .ofNat 11768949, .negSucc 7491091, .ofNat 4171992, .negSucc 2035509, .ofNat 868688, .negSucc 322869, .ofNat 103714, .negSucc 28446, .ofNat 6539, .negSucc 1222, .ofNat 177, .negSucc 17, .ofNat 1]
noncomputable def poly5_41_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 43, .ofNat 471, .negSucc 3258, .ofNat 16335, .negSucc 62973, .ofNat 193351, .negSucc 482230, .ofNat 984545, .negSucc 1634978, .ofNat 2137779, .negSucc 1964964, .ofNat 571416, .ofNat 2219327, .negSucc 5913707, .ofNat 9427880, .negSucc 11595405, .ofNat 11786778, .negSucc 10200549, .ofNat 7645648, .negSucc 5032148, .ofNat 2953600, .negSucc 1577646, .ofNat 785978, .negSucc 373126, .ofNat 169722, .negSucc 72719, .ofNat 28402, .negSucc 9739, .ofNat 2825, .negSucc 664, .ofNat 120, .negSucc 14, .ofNat 1]
noncomputable def poly5_41_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 67, .ofNat 751, .negSucc 5371, .ofNat 27918, .negSucc 112092, .ofNat 360935, .negSucc 954606, .ofNat 2105363, .negSucc 3903468, .ofNat 6089523, .negSucc 7919914, .ofNat 8340981, .negSucc 6522876, .ofNat 2483001, .ofNat 2670427, .negSucc 7164883, .ofNat 9464864, .negSucc 9061320, .ofNat 6626961, .negSucc 3491803, .ofNat 867858, .ofNat 658909, .negSucc 1151979, .ofNat 1017861, .negSucc 670349, .ofNat 357551, .negSucc 158823, .ofNat 59216, .negSucc 18463, .ofNat 4749, .negSucc 980, .ofNat 155, .negSucc 16, .ofNat 1]
noncomputable def poly5_41_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 235, .negSucc 1616, .ofNat 8017, .negSucc 30321, .ofNat 90152, .negSucc 212956, .ofNat 394904, .negSucc 541273, .ofNat 417542, .ofNat 298208, .negSucc 1792236, .ofNat 3790285, .negSucc 5385839, .ofNat 5307830, .negSucc 2639641, .negSucc 2434778, .ofNat 8464047, .negSucc 13392098, .ofNat 15645505, .negSucc 14888142, .ofNat 11976955, .negSucc 8288693, .ofNat 4977273, .negSucc 2602467, .ofNat 1184660, .negSucc 467840, .ofNat 159146, .negSucc 46083, .ofNat 11150, .negSucc 2187, .ofNat 331, .negSucc 34, .ofNat 2]
noncomputable def poly5_41_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 236, .negSucc 1640, .ofNat 8299, .negSucc 32481, .ofNat 102270, .negSucc 265996, .ofNat 583236, .negSucc 1097887, .ofNat 1810433, .negSucc 2684641, .ofNat 3700596, .negSucc 4892576, .ofNat 6261041, .negSucc 7533938, .ofNat 7967349, .negSucc 6501664, .ofNat 2382747, .ofNat 4106740, .negSucc 11427941, .ofNat 17397684, .negSucc 20281015, .ofNat 19611986, .negSucc 16234057, .ofNat 11666597, .negSucc 7316865, .ofNat 3999890, .negSucc 1892357, .ofNat 763965, .negSucc 256924, .ofNat 68984, .negSucc 13524, .ofNat 1439, .ofNat 117, .negSucc 78, .ofNat 14, .negSucc 0]
noncomputable def poly5_41_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 237, .negSucc 1665, .ofNat 8602, .negSucc 34846, .ofNat 115588, .negSucc 323423, .ofNat 779491, .negSucc 1639921, .ofNat 3029872, .negSucc 4908031, .ofNat 6896909, .negSucc 8203193, .ofNat 7798463, .negSucc 4913709, .negSucc 377365, .ofNat 6920038, .negSucc 12875446, .ofNat 16576575, .negSucc 17287768, .ofNat 15393657, .negSucc 11997133, .ofNat 8294702, .negSucc 5123874, .ofNat 2834896, .negSucc 1402717, .ofNat 617608, .negSucc 239950, .ofNat 81286, .negSucc 23619, .ofNat 5754, .negSucc 1135, .ofNat 172, .negSucc 17, .ofNat 1]
noncomputable def poly5_41_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 211, .negSucc 1335, .ofNat 5882, .negSucc 18503, .ofNat 39406, .negSucc 37130, .negSucc 110250, .ofNat 686993, .negSucc 2151893, .ofNat 4988486, .negSucc 9356790, .ofNat 14681572, .negSucc 19475302, .ofNat 21675543, .negSucc 19502765, .ofNat 12454146, .negSucc 1831190, .negSucc 9617288, .ofNat 18826121, .negSucc 23697073, .ofNat 23821236, .negSucc 20325585, .ofNat 15085370, .negSucc 9841657, .ofNat 5662926, .negSucc 2870348, .ofNat 1275361, .negSucc 492620, .ofNat 163393, .negSucc 45726, .ofNat 10526, .negSucc 1916, .ofNat 259, .negSucc 22, .ofNat 1]
noncomputable def poly5_41_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 186, .negSucc 1031, .ofNat 3490, .negSucc 4836, .negSucc 20899, .ofNat 176159, .negSucc 729274, .ofNat 2182637, .negSucc 5181836, .ofNat 10134104, .negSucc 16608486, .ofNat 22923576, .negSucc 26463663, .ofNat 24881859, .negSucc 17587842, .ofNat 6446052, .ofNat 4982547, .negSucc 13244280, .ofNat 16624038, .negSucc 15587030, .ofNat 11987766, .negSucc 7829560, .ofNat 4410984, .negSucc 2158335, .ofNat 918782, .negSucc 339459, .ofNat 108166, .negSucc 29394, .ofNat 6692, .negSucc 1239, .ofNat 178, .negSucc 17, .ofNat 1]
noncomputable def poly5_41_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 45, .ofNat 516, .negSucc 3753, .ofNat 19883, .negSucc 81624, .ofNat 270130, .negSucc 740388, .ofNat 1714502, .negSucc 3406976, .ofNat 5883747, .negSucc 8921929, .ofNat 11968340, .negSucc 14246947, .ofNat 14980935, .negSucc 13654684, .ofNat 10247625, .negSucc 5356462, .ofNat 91972, .ofNat 4295557, .negSucc 6913857, .ofNat 7557904, .negSucc 6673148, .ofNat 5020373, .negSucc 3294037, .ofNat 1906288, .negSucc 977386, .ofNat 443764, .negSucc 177545, .ofNat 62009, .negSucc 18629, .ofNat 4711, .negSucc 969, .ofNat 154, .negSucc 16, .ofNat 1]
noncomputable def poly5_41_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 70, .ofNat 819, .negSucc 6119, .ofNat 33225, .negSucc 139327, .ofNat 468404, .negSucc 1292930, .ofNat 2975112, .negSucc 5755365, .ofNat 9376709, .negSucc 12773823, .ofNat 14209324, .negSucc 12061520, .ofNat 5939872, .ofNat 2660064, .negSucc 10819543, .ofNat 15655878, .negSucc 15845394, .ofNat 12178058, .negSucc 6844914, .ofNat 2082415, .ofNat 866915, .negSucc 1949581, .ofNat 1823142, .negSucc 1237307, .ofNat 673523, .negSucc 303794, .ofNat 114648, .negSucc 36100, .ofNat 9360, .negSucc 1945, .ofNat 309, .negSucc 33, .ofNat 2]
noncomputable def poly5_41_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 257, .negSucc 1850, .ofNat 9613, .negSucc 38126, .ofNat 119111, .negSucc 296868, .ofNat 586267, .negSucc 877332, .ofNat 826995, .ofNat 141112, .negSucc 2599048, .ofNat 6662680, .negSucc 11599805, .ofNat 15875981, .negSucc 17775268, .ofNat 16281363, .negSucc 11647200, .ofNat 5281904, .ofNat 935756, .negSucc 5468265, .ofNat 7628104, .negSucc 7620611, .ofNat 6221873, .negSucc 4328176, .ofNat 2606993, .negSucc 1367360, .ofNat 624541, .negSucc 247434, .ofNat 84372, .negSucc 24452, .ofNat 5908, .negSucc 1153, .ofNat 173, .negSucc 17, .ofNat 1]
noncomputable def poly5_41_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 258, .negSucc 1875, .ofNat 9918, .negSucc 40543, .ofNat 133088, .negSucc 359708, .ofNat 814859, .negSucc 1568844, .ofNat 2601833, .negSucc 3783189, .ofNat 4964420, .negSucc 6155711, .ofNat 7608017, .negSucc 9601826, .ofNat 11980817, .negSucc 13818435, .ofNat 13681049, .negSucc 10521244, .ofNat 4599631, .ofNat 2360515, .negSucc 8030317, .ofNat 10753274, .negSucc 10324908, .ofNat 7815316, .negSucc 4734988, .ofNat 2218976, .negSucc 692696, .ofNat 20951, .ofNat 148739, .negSucc 121256, .ofNat 61673, .negSucc 23142, .ofNat 6602, .negSucc 1410, .ofNat 215, .negSucc 20, .ofNat 1]
noncomputable def poly5_41_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 259, .negSucc 1901, .ofNat 10246, .negSucc 43213, .ofNat 148824, .negSucc 431130, .ofNat 1074087, .negSucc 2339836, .ofNat 4510982, .negSucc 7756397, .ofNat 11937003, .negSucc 16430325, .ofNat 20109727, .negSucc 21601044, .ofNat 19808656, .negSucc 14501102, .ofNat 6620205, .ofNat 1937707, .negSucc 9033077, .ofNat 13139435, .negSucc 13885564, .ofNat 12013302, .negSucc 8844939, .ofNat 5626709, .negSucc 3109044, .ofNat 1491829, .negSucc 619007, .ofNat 220305, .negSucc 66384, .ofNat 16602, .negSucc 3338, .ofNat 512, .negSucc 53, .ofNat 3]
noncomputable def poly5_41_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 232, .negSucc 1545, .ofNat 7195, .negSucc 24124, .ofNat 55971, .negSucc 65983, .negSucc 117728, .ofNat 948734, .negSucc 3260415, .ofNat 8110976, .negSucc 16195877, .ofNat 26926001, .negSucc 37710327, .ofNat 44216311, .negSucc 42007057, .ofNat 28989897, .negSucc 7210808, .negSucc 17424383, .ofNat 37674713, .negSucc 48305558, .ofNat 48197613, .negSucc 40098412, .ofNat 28554864, .negSucc 17584511, .ofNat 9378549, .negSucc 4307964, .ofNat 1680275, .negSucc 540631, .ofNat 134577, .negSucc 21199, .negSucc 482, .ofNat 1611, .negSucc 584, .ofNat 124, .negSucc 15, .ofNat 1]
noncomputable def poly5_41_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 206, .negSucc 1217, .ofNat 4526, .negSucc 8415, .negSucc 15102, .ofNat 190389, .negSucc 871958, .ofNat 2782849, .negSucc 6967304, .ofNat 14314371, .negSucc 24630247, .ofNat 35736273, .negSucc 43453172, .ofNat 43053499, .negSucc 31748746, .ofNat 10749227, .ofNat 14623358, .negSucc 37118194, .ofNat 50815355, .negSucc 53528842, .ofNat 47089082, .negSucc 35701209, .ofNat 23671025, .negSucc 13821419, .ofNat 7126284, .negSucc 3243657, .ofNat 1299724, .negSucc 455978, .ofNat 138853, .negSucc 36225, .ofNat 7940, .negSucc 1417, .ofNat 196, .negSucc 18, .ofNat 1]
noncomputable def poly5_41_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 47, .ofNat 562, .negSucc 4268, .ofNat 23613, .negSucc 101218, .ofNat 349439, .negSucc 996713, .ofNat 2390084, .negSucc 4873752, .ofNat 8503271, .negSucc 12694687, .ofNat 16071084, .negSucc 16783328, .ofNat 13333024, .negSucc 5521649, .negSucc 5093962, .ofNat 15666823, .negSucc 23290211, .ofNat 26282885, .negSucc 24760055, .ofNat 20235701, .negSucc 14658897, .ofNat 9551620, .negSucc 5657662, .ofNat 3065393, .negSucc 1520235, .ofNat 686206, .negSucc 278667, .ofNat 100151, .negSucc 31194, .ofNat 8201, .negSucc 1754, .ofNat 289, .negSucc 32, .ofNat 2]
noncomputable def poly5_41_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 73, .ofNat 890, .negSucc 6938, .ofNat 39348, .negSucc 172617, .ofNat 608415, .negSucc 1765958, .ofNat 4290654, .negSucc 8815335, .ofNat 15385541, .negSucc 22766815, .ofNat 28218762, .negSucc 28322416, .ofNat 20803730, .negSucc 6345813, .negSucc 11006969, .ofNat 25491189, .negSucc 32475142, .ofNat 30704243, .negSucc 22533196, .ofNat 12201180, .negSucc 3492746, .negSucc 1740632, .ofNat 3634031, .negSucc 3407148, .ofNat 2361734, .negSucc 1331695, .ofNat 631023, .negSucc 254140, .ofNat 87040, .negSucc 25158, .ofNat 6039, .negSucc 1169, .ofNat 174, .negSucc 17, .ofNat 1]
noncomputable def poly5_41_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 280, .negSucc 2107, .ofNat 11465, .negSucc 47760, .ofNat 157450, .negSucc 417342, .ofNat 889376, .negSucc 1485193, .ofNat 1763173, .negSucc 817703, .negSucc 2479714, .ofNat 8753125, .negSucc 17182327, .ofNat 25052106, .negSucc 28468938, .ofNat 24228835, .negSucc 11852063, .negSucc 5616921, .ofNat 22791902, .negSucc 34505869, .ofNat 38161752, .negSucc 34485709, .ofNat 26487522, .negSucc 17594143, .ofNat 10186734, .negSucc 5154488, .ofNat 2277042, .negSucc 874421, .ofNat 289602, .negSucc 81686, .ofNat 19246, .negSucc 3672, .ofNat 539, .negSucc 54, .ofNat 3]
noncomputable def poly5_41_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 281, .negSucc 2133, .ofNat 11795, .negSucc 50483, .ofNat 173869, .negSucc 494460, .ofNat 1183126, .negSucc 2418077, .ofNat 4282957, .negSucc 6691510, .ofNat 9459495, .negSucc 12540949, .ofNat 16201190, .negSucc 20755444, .ofNat 25775797, .negSucc 29319723, .ofNat 28150063, .negSucc 19405656, .ofNat 2875638, .ofNat 17895197, .negSucc 36855943, .ofNat 48431974, .negSucc 50217910, .ofNat 43661360, .negSucc 32635643, .ofNat 21202439, .negSucc 12009452, .ofNat 5913199, .negSucc 2507583, .ofNat 899633, .negSucc 264235, .ofNat 59366, .negSucc 8361, .negSucc 88, .ofNat 411, .negSucc 113, .ofNat 16, .negSucc 0]
noncomputable def poly5_41_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 282, .negSucc 2160, .ofNat 12149, .negSucc 53481, .ofNat 192273, .negSucc 581565, .ofNat 1513099, .negSucc 3442751, .ofNat 6930395, .negSucc 12426191, .ofNat 19874907, .negSucc 28235266, .ofNat 35209830, .negSucc 37602701, .ofNat 32520829, .negSucc 19037446, .negSucc 677198, .ofNat 21733192, .negSucc 38485099, .ofNat 47003779, .negSucc 46566990, .ofNat 39404093, .negSucc 29136775, .ofNat 19045286, .negSucc 11067815, .ofNat 5729443, .negSucc 2639333, .ofNat 1077864, .negSucc 387621, .ofNat 121508, .negSucc 32712, .ofNat 7402, .negSucc 1361, .ofNat 193, .negSucc 18, .ofNat 1]
noncomputable def poly5_41_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 254, .negSucc 1777, .ofNat 8742, .negSucc 31342, .ofNat 80357, .negSucc 123893, .negSucc 41191, .ofNat 1021854, .negSucc 4057659, .ofNat 10949863, .negSucc 23336257, .ofNat 41271278, .negSucc 61748690, .ofNat 78373186, .negSucc 83157903, .ofNat 70168206, .negSucc 39167720, .negSucc 3139046, .ofNat 45460811, .negSucc 76748968, .ofNat 90720808, .negSucc 87616722, .ofNat 72701686, .negSucc 52995467, .ofNat 34305577, .negSucc 19812548, .ofNat 10213550, .negSucc 4686341, .ofNat 1902559, .negSucc 677213, .ofNat 208637, .negSucc 54641, .ofNat 11858, .negSucc 2051, .ofNat 266, .negSucc 22, .ofNat 1]
noncomputable def poly5_41_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 227, .negSucc 1423, .ofNat 5744, .negSucc 12937, .negSucc 6775, .ofNat 206452, .negSucc 1069017, .ofNat 3688283, .negSucc 9879216, .ofNat 21678845, .negSucc 39946188, .ofNat 62478864, .negSucc 82985235, .ofNat 92440739, .negSucc 83094269, .ofNat 53218929, .negSucc 9410536, .negSucc 35654689, .ofNat 69042183, .negSucc 83397161, .ofNat 79300151, .negSucc 63276006, .ofNat 43488352, .negSucc 26061964, .ofNat 13695604, .negSucc 6320775, .ofNat 2557966, .negSucc 903604, .ofNat 276414, .negSucc 72312, .ofNat 15872, .negSucc 2835, .ofNat 392, .negSucc 37, .ofNat 2]
noncomputable def poly5_41_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 49, .ofNat 610, .negSucc 4830, .ofNat 27883, .negSucc 124855, .ofNat 450947, .negSucc 1348468, .ofNat 3400603, .negSucc 7328643, .ofNat 13624750, .negSucc 21985411, .ofNat 30876761, .negSucc 37673598, .ofNat 39548312, .negSucc 34749532, .ofNat 23541657, .negSucc 8235486, .negSucc 7686123, .ofNat 20834450, .negSucc 28963640, .ofNat 31445116, .negSucc 29130659, .ofNat 23782673, .negSucc 17351184, .ofNat 11379804, .negSucc 6720561, .ofNat 3569881, .negSucc 1699818, .ofNat 721461, .negSucc 270749, .ofNat 88840, .negSucc 25095, .ofNat 5970, .negSucc 1156, .ofNat 173, .negSucc 17, .ofNat 1]
noncomputable def poly5_41_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 76, .ofNat 964, .negSucc 7828, .ofNat 46287, .negSucc 211962, .ofNat 780968, .negSucc 2373690, .ofNat 6051989, .negSucc 13083378, .ofNat 24116019, .negSucc 37898890, .ofNat 50369295, .negSucc 55305564, .ofNat 47074575, .negSucc 24347206, .negSucc 7727161, .ofNat 38970797, .negSucc 58950564, .ofNat 62205516, .negSucc 50556649, .ofNat 31224153, .negSucc 12420076, .negSucc 525132, .ofNat 6450528, .negSucc 7179872, .ofNat 5422184, .negSucc 3242526, .ofNat 1608341, .negSucc 672583, .ofNat 237789, .negSucc 70619, .ofNat 17345, .negSucc 3424, .ofNat 517, .negSucc 53, .ofNat 3]
noncomputable def poly5_41_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 304, .negSucc 2387, .ofNat 13573, .negSucc 59224, .ofNat 205190, .negSucc 574580, .ofNat 1305356, .negSucc 2368329, .ofNat 3226773, .negSucc 2522031, .negSucc 1793831, .ofNat 11493286, .negSucc 26444056, .ofNat 43314592, .negSucc 55944725, .ofNat 57880085, .negSucc 45908695, .ofNat 22311642, .ofNat 5862797, .negSucc 30159721, .ofNat 44565774, .negSucc 47582079, .ofNat 41736238, .negSucc 31436628, .ofNat 20736784, .negSucc 12089658, .ofNat 6251396, .negSucc 2866323, .ofNat 1161578, .negSucc 413493, .ofNat 128071, .negSucc 34033, .ofNat 7601, .negSucc 1381, .ofNat 194, .negSucc 18, .ofNat 1]
noncomputable def poly5_41_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 305, .negSucc 2414, .ofNat 13929, .negSucc 62277, .ofNat 224331, .negSucc 668092, .ofNat 1675923, .negSucc 3592645, .ofNat 6666661, .negSucc 10862188, .ofNat 15844518, .negSucc 21288559, .ofNat 27321322, .negSucc 34519173, .ofNat 42985641, .negSucc 50902367, .ofNat 53949316, .negSucc 46905141, .ofNat 27077932, .ofNat 2774321, .negSucc 34616827, .ofNat 58822807, .negSucc 69001502, .ofNat 64739543, .negSucc 50775868, .ofNat 33752744, .negSucc 18963417, .ofNat 8824872, .negSucc 3221231, .ofNat 771845, .ofNat 5760, .negSucc 123563, .ofNat 76454, .negSucc 29833, .ofNat 8424, .negSucc 1739, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly5_41_s45 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 306, .negSucc 2442, .ofNat 14310, .negSucc 65629, .ofNat 245733, .negSucc 773603, .ofNat 2093054, .negSucc 4947969, .ofNat 10344319, .negSucc 19277010, .ofNat 32142287, .negSucc 47928667, .ofNat 63577159, .negSucc 74142754, .ofNat 74231601, .negSucc 60447147, .ofNat 33632560, .ofNat 611884, .negSucc 33802601, .ofNat 57974564, .negSucc 68739503, .ofNat 66429093, .negSucc 55035642, .ofNat 39903528, .negSucc 25539464, .ofNat 14465197, .negSucc 7240207, .ofNat 3188701, .negSucc 1226934, .ofNat 408198, .negSucc 115699, .ofNat 27343, .negSucc 5212, .ofNat 759, .negSucc 75, .ofNat 4]
noncomputable def poly5_41_s46 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 277, .negSucc 2031, .ofNat 10520, .negSucc 40083, .ofNat 111677, .negSucc 203989, .ofNat 80763, .ofNat 1073599, .negSucc 5124122, .ofNat 15159013, .negSucc 34707649, .ofNat 65578132, .negSucc 104870569, .ofNat 143009515, .negSucc 165084542, .ofNat 156391575, .negSucc 110164675, .ofNat 33061659, .ofNat 55674386, .negSucc 131848065, .ofNat 176701080, .negSucc 184119894, .ofNat 160997712, .negSucc 121648744, .ofNat 80444953, .negSucc 46775609, .ofNat 23900064, .negSucc 10674581, .ofNat 4123466, .negSucc 1352422, .ofNat 364414, .negSucc 75358, .ofNat 9764, .ofNat 144, .negSucc 442, .ofNat 117, .negSucc 15, .ofNat 1]
noncomputable def poly5_41_s47 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 249, .negSucc 1650, .ofNat 7168, .negSucc 18681, .ofNat 6166, .ofNat 213139, .negSucc 1274509, .ofNat 4750631, .negSucc 13534024, .ofNat 31428999, .negSucc 61227864, .ofNat 101423483, .negSucc 143351756, .ofNat 171630185, .negSucc 169600941, .ofNat 128021175, .negSucc 51908510, .negSucc 39528820, .ofNat 120783736, .negSucc 171330711, .ofNat 183644349, .negSucc 163893931, .ofNat 126278644, .negSucc 85434199, .ofNat 51188049, .negSucc 27268479, .ofNat 12927908, .negSucc 5446986, .ofNat 2032117, .negSucc 667144, .ofNat 190951, .negSucc 47001, .ofNat 9750, .negSucc 1651, .ofNat 217, .negSucc 19, .ofNat 1]
noncomputable def poly5_41_s48 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 51, .ofNat 660, .negSucc 5440, .ofNat 32714, .negSucc 152737, .ofNat 575779, .negSucc 1799126, .ofNat 4746756, .negSucc 10715441, .ofNat 20888587, .negSucc 35362435, .ofNat 52074720, .negSucc 66439370, .ofNat 72402725, .negSucc 64865885, .ofNat 42396331, .negSucc 8663173, .negSucc 28446909, .ofNat 59791485, .negSucc 78536737, .ofNat 82488057, .negSucc 74126416, .ofNat 58677272, .negSucc 41561702, .ofNat 26589087, .negSucc 15443617, .ofNat 8155510, .negSucc 3906260, .ofNat 1686335, .negSucc 649568, .ofNat 220186, .negSucc 64491, .ofNat 15926, .negSucc 3200, .ofNat 495, .negSucc 52, .ofNat 3]
noncomputable def poly5_41_s49 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 79, .ofNat 1041, .negSucc 8792, .ofNat 54116, .negSucc 258249, .ofNat 992934, .negSucc 3154723, .ofNat 8426363, .negSucc 19139991, .ofNat 37222009, .negSucc 62099767, .ofNat 88521652, .negSucc 106291142, .ofNat 103615754, .negSucc 73473353, .ofNat 19422382, .ofNat 43631953, .negSucc 95448723, .ofNat 120171848, .negSucc 113736035, .ofNat 84461593, .negSucc 47154453, .ofNat 15168794, .ofNat 4698414, .negSucc 12554536, .ofNat 12463364, .negSucc 9011409, .ofNat 5301771, .negSucc 2635302, .ofNat 1122953, .negSucc 411800, .ofNat 129544, .negSucc 34622, .ofNat 7726, .negSucc 1397, .ofNat 195, .negSucc 18, .ofNat 1]
noncomputable def poly5_41_s50 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 25, .ofNat 329, .negSucc 2691, .ofNat 15961, .negSucc 72797, .ofNat 264416, .negSucc 779791, .ofNat 1880149, .negSucc 3675048, .ofNat 5601343, .negSucc 5770398, .ofNat 787045, .ofNat 13155297, .negSucc 37676896, .ofNat 69250045, .negSucc 98179159, .ofNat 111401130, .negSucc 98606469, .ofNat 58392541, .negSucc 372344, .negSucc 58568545, .ofNat 101863546, .negSucc 120249701, .ofNat 114383700, .negSucc 92409860, .ofNat 64818450, .negSucc 39870536, .ofNat 21592619, .negSucc 10297854, .ofNat 4313042, .negSucc 1577517, .ofNat 499360, .negSucc 134966, .ofNat 30520, .negSucc 5593, .ofNat 788, .negSucc 76, .ofNat 4]
noncomputable def poly5_41_s51 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 25, .ofNat 330, .negSucc 2719, .ofNat 16344, .negSucc 76206, .ofNat 286610, .negSucc 892445, .ofNat 2344253, .negSucc 5270232, .ofNat 10267865, .negSucc 17563223, .ofNat 26818986, .negSucc 37439565, .ofNat 49321767, .negSucc 63261313, .ofNat 79942276, .negSucc 97433609, .ofNat 109044837, .negSucc 104374928, .ofNat 74633652, .negSucc 19506973, .negSucc 49636386, .ofNat 113573948, .negSucc 154289420, .ofNat 163389428, .negSucc 144655139, .ofNat 110049748, .negSucc 72801500, .ofNat 42036764, .negSucc 21143883, .ofNat 9192628, .negSucc 3401456, .ofNat 1040305, .negSucc 247147, .ofNat 37894, .ofNat 151, .negSucc 2239, .ofNat 777, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly5_41_s52 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 25, .ofNat 331, .negSucc 2748, .ofNat 16753, .negSucc 79939, .ofNat 311364, .negSucc 1019358, .ofNat 2866893, .negSucc 7042634, .ofNat 15300170, .negSucc 29650157, .ofNat 51498874, .negSucc 80229766, .ofNat 111687333, .negSucc 137587851, .ofNat 147044133, .negSucc 130570678, .ofNat 85190836, .negSucc 17748363, .negSucc 56212992, .ofNat 118192856, .negSucc 154228382, .ofNat 159999863, .negSucc 141006726, .ofNat 108444397, .negSucc 73721526, .ofNat 44578299, .negSucc 24037466, .ofNat 11557478, .negSucc 4944132, .ofNat 1873684, .negSucc 624829, .ofNat 181564, .negSucc 45327, .ofNat 9523, .negSucc 1630, .ofNat 216, .negSucc 19, .ofNat 1]
noncomputable def poly5_41_s53 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 24, .ofNat 301, .negSucc 2308, .ofNat 12552, .negSucc 50603, .ofNat 151762, .negSucc 315689, .ofNat 285014, .ofNat 990897, .negSucc 6187168, .ofNat 20238527, .negSucc 49715172, .ofNat 99864253, .negSucc 169478105, .ofNat 246029484, .negSucc 305206419, .ofNat 317922665, .negSucc 263490785, .ofNat 142397586, .ofNat 19645712, .negSucc 180447923, .ofNat 298910860, .negSucc 351589671, .ofNat 339335243, .negSucc 281967153, .ofNat 206142107, .negSucc 134076654, .ofNat 78018190, .negSucc 40700680, .ofNat 19023358, .negSucc 7941323, .ofNat 2944187, .negSucc 961209, .ofNat 273043, .negSucc 66355, .ofNat 13467, .negSucc 2200, .ofNat 273, .negSucc 22, .ofNat 1]
noncomputable def poly5_41_s54 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 23, .ofNat 272, .negSucc 1899, .ofNat 8819, .negSucc 25849, .ofNat 24848, .ofNat 206977, .negSucc 1487737, .ofNat 6026101, .negSucc 18291325, .ofNat 44996499, .negSucc 92785926, .ofNat 163048517, .negSucc 245776809, .ofNat 317094285, .negSucc 345026916, .ofNat 303556184, .negSucc 188221709, .ofNat 23100645, .ofNat 147027889, .negSucc 276027584, .ofNat 336083694, .negSucc 326591244, .ofNat 268854802, .negSucc 192198558, .ofNat 120738366, .negSucc 67026048, .ofNat 32944288, .negSucc 14325728, .ofNat 5493688, .negSucc 1847163, .ofNat 539678, .negSucc 135186, .ofNat 28458, .negSucc 4879, .ofNat 647, .negSucc 59, .ofNat 3]
noncomputable def poly5_41_s55 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 53, .ofNat 712, .negSucc 6100, .ofNat 38155, .negSucc 185451, .ofNat 728518, .negSucc 2374929, .ofNat 6546172, .negSucc 15464513, .ofNat 31617834, .negSucc 56315829, .ofNat 87684882, .negSucc 119301543, .ofNat 140953085, .negSucc 142087796, .ofNat 116694176, .negSucc 66954363, .ofNat 3330234, .ofNat 59242122, .negSucc 107057311, .ofNat 132286148, .negSucc 134535173, .ofNat 119253048, .negSucc 94475035, .ofNat 67722945, .negSucc 44174606, .ofNat 26255876, .negSucc 14196703, .ofNat 6956035, .negSucc 3070848, .ofNat 1212397, .negSucc 424081, .ofNat 129862, .negSucc 34266, .ofNat 7622, .negSucc 1382, .ofNat 194, .negSucc 18, .ofNat 1]
noncomputable def poly5_41_s56 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 82, .ofNat 1121, .negSucc 9833, .ofNat 62909, .negSucc 312365, .ofNat 1251184, .negSucc 4147654, .ofNat 11581022, .negSucc 27565671, .ofNat 56357377, .negSucc 99299165, .ofNat 150536562, .negSucc 194559328, .ofNat 209290614, .negSucc 175853493, .ofNat 90844164, .ofNat 27011908, .negSucc 142146682, .ofNat 218093210, .negSucc 234892116, .ofNat 197223759, .negSucc 128935256, .ofNat 58813024, .negSucc 7196529, .negSucc 19530197, .ofNat 26093765, .negSucc 21613466, .ofNat 13966482, .negSucc 7486170, .ofNat 3403878, .negSucc 1322173, .ofNat 437953, .negSucc 122587, .ofNat 28496, .negSucc 5339, .ofNat 766, .negSucc 75, .ofNat 4]

noncomputable def poly5_41 : ℕ → List ℤ
  | 0 => poly5_41_s0
  | 1 => poly5_41_s1
  | 2 => poly5_41_s2
  | 3 => poly5_41_s3
  | 4 => poly5_41_s4
  | 5 => poly5_41_s5
  | 6 => poly5_41_s6
  | 7 => poly5_41_s7
  | 8 => poly5_41_s8
  | 9 => poly5_41_s9
  | 10 => poly5_41_s10
  | 11 => poly5_41_s11
  | 12 => poly5_41_s12
  | 13 => poly5_41_s13
  | 14 => poly5_41_s14
  | 15 => poly5_41_s15
  | 16 => poly5_41_s16
  | 17 => poly5_41_s17
  | 18 => poly5_41_s18
  | 19 => poly5_41_s19
  | 20 => poly5_41_s20
  | 21 => poly5_41_s21
  | 22 => poly5_41_s22
  | 23 => poly5_41_s23
  | 24 => poly5_41_s24
  | 25 => poly5_41_s25
  | 26 => poly5_41_s26
  | 27 => poly5_41_s27
  | 28 => poly5_41_s28
  | 29 => poly5_41_s29
  | 30 => poly5_41_s30
  | 31 => poly5_41_s31
  | 32 => poly5_41_s32
  | 33 => poly5_41_s33
  | 34 => poly5_41_s34
  | 35 => poly5_41_s35
  | 36 => poly5_41_s36
  | 37 => poly5_41_s37
  | 38 => poly5_41_s38
  | 39 => poly5_41_s39
  | 40 => poly5_41_s40
  | 41 => poly5_41_s41
  | 42 => poly5_41_s42
  | 43 => poly5_41_s43
  | 44 => poly5_41_s44
  | 45 => poly5_41_s45
  | 46 => poly5_41_s46
  | 47 => poly5_41_s47
  | 48 => poly5_41_s48
  | 49 => poly5_41_s49
  | 50 => poly5_41_s50
  | 51 => poly5_41_s51
  | 52 => poly5_41_s52
  | 53 => poly5_41_s53
  | 54 => poly5_41_s54
  | 55 => poly5_41_s55
  | 56 => poly5_41_s56
  | 57 => []
  | 58 => polyD5_41
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_41 : OrbitCert where
  a := 5
  b := 41
  k := 2
  n := 57
  node := node5_41
  win := winIdx5_41
  lose := loseIdx5_41
  dist := dist5_41
  poly := poly5_41
  polyD := polyD5_41

theorem orbit5_41_graph : orbit5_41.checkGraph = true := by
  decide +kernel

theorem orbit5_41_harmonic_part1 :
    (List.range' 0 20).all orbit5_41.harmonicAt = true := by
  decide +kernel

theorem orbit5_41_harmonic_part2 :
    (List.range' 20 20).all orbit5_41.harmonicAt = true := by
  decide +kernel

theorem orbit5_41_harmonic_part3 :
    (List.range' 40 17).all orbit5_41.harmonicAt = true := by
  decide +kernel

theorem orbit5_41_harmonic : ∀ i < orbit5_41.n, orbit5_41.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_41.n = 57 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 57)) with h | h | h
  · exact range'_all_apply orbit5_41_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_41_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit5_41_harmonic_part3 (by omega) (by omega)

theorem orbit5_41_excess :
    zpolyEq (orbit5_41.excessPoly 9 15 3)
      (zpolyShift 9 (zpolyMulOneSub2W polyR5_41)) = true := by
  decide +kernel

theorem polyR5_41_bern : bernCert polyR5_41 bernR5_41 = true := by
  decide +kernel

theorem polyD5_41_bern : bernCert polyD5_41 bernD5_41 = true := by
  decide +kernel

theorem polyR5_41_quarter : homogQuarter polyR5_41 = (41452833030123060, 32) := by
  decide +kernel

theorem polyD5_41_quarter : homogQuarter polyD5_41 = (3539374841036868344836, 41) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/41} ⊆ S_{5/41}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_41 :
    CoarseGrid 41 ⊆ ReachableOneSubL ((5 : ℝ) / 41) := by
  have hmem : (5, 41) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 41) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/41`. -/
theorem no_schweinsberg_5_41 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 41) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 41)
    (by omega) (by omega) coarseGrid_subset_5_41

theorem fortune_5_41_mem :
    ((27 : ℝ) / 164) ∈ Set.Ioo ((5 : ℝ) / 41) (1 - ((5 : ℝ) / 41)) := by
  constructor <;> norm_num

theorem stake_5_41_lt_boldStake :
    ((17 : ℝ) / 164) < boldStake ((5 : ℝ) / 41) ((27 : ℝ) / 164) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_41 :
    IsValidStake ((5 : ℝ) / 41) ((27 : ℝ) / 164) ((17 : ℝ) / 164) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_41 w :=
  zpolyEval_pos_of_bernCert polyR5_41_bern hw

lemma polyD5_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_41 w :=
  zpolyEval_pos_of_bernCert polyD5_41_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/41` at
`(27/164, 17/164)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_41_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 41) w Q) :
    bellmanExcess w Q ((27 : ℝ) / 164) ((17 : ℝ) / 164) =
      w ^ 9 * (1 - 2 * w) * zpolyEval polyR5_41 w / zpolyEval polyD5_41 w :=
  orbit5_41.excess_eq orbit5_41_graph orbit5_41_harmonic
    (ix := 9) (ip := 15) (im := 3) (by decide) (by decide) (by decide)
    orbit5_41_excess
    (by rw [show orbit5_41.a = 5 from rfl, show orbit5_41.b = 41 from rfl]; norm_num)
    (by rw [show orbit5_41.node 9 = 27 from rfl, show orbit5_41.M = 164 from rfl]; norm_num)
    (by rw [show orbit5_41.node 15 = 44 from rfl, show orbit5_41.M = 164 from rfl]; norm_num)
    (by rw [show orbit5_41.node 3 = 10 from rfl, show orbit5_41.M = 164 from rfl]; norm_num)
    hw (polyD5_41_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_41_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 41) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((27 : ℝ) / 164) ((17 : ℝ) / 164) =
      797169865963905 / 136129801578341090186 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_41_eq_rat hw hQ, zpolyEval_quarter polyR5_41_quarter,
    zpolyEval_quarter polyD5_41_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `17/164` strictly beats bold play at `27/164`. -/
theorem bellmanExcess_5_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 41) w Q) :
    0 < bellmanExcess w Q ((27 : ℝ) / 164) ((17 : ℝ) / 164) := by
  rw [bellmanExcess_5_41_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_41_pos hw
  have hD_pos := polyD5_41_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/41) w` has strictly positive
one-step Bellman excess at `(27/164, 17/164)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_41_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 41) w) ((27 : ℝ) / 164) ((17 : ℝ) / 164) :=
  bellmanExcess_5_41_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/41` (used in `Sturm50`). -/
theorem witness_5_41 :
    ∃ x s : ℝ, x ∈ DyadicOver 41 ∧ s ∈ DyadicOver 41 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 41) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 41) w) x s :=
  ⟨((27 : ℝ) / 164), ((17 : ℝ) / 164),
    ⟨2, 27, by push_cast; norm_num⟩,
    ⟨2, 17, by push_cast; norm_num⟩,
    by norm_num, stake_5_41_lt_boldStake, fun _ hw => boldValue_5_41_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/41` (used in `Sturm50`). -/
theorem valid_witness_5_41 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 41) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 41) w) x s :=
  ⟨((27 : ℝ) / 164), ⟨by norm_num, by norm_num⟩, ((17 : ℝ) / 164), isValidStake_5_41,
    fun _ hw => boldValue_5_41_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

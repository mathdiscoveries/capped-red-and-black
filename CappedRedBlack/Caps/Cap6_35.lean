module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/35`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 17/70` and stake `s = 11/70` (bold stake `6/35`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 40 states `node i / 70`
(`70 = 2^1 · 35`). Each state's bold value is `poly i / D` with `D` of degree
34; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 28. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_35 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 17
  | 10 => 18
  | 11 => 20
  | 12 => 22
  | 13 => 24
  | 14 => 26
  | 15 => 28
  | 16 => 29
  | 17 => 30
  | 18 => 32
  | 19 => 34
  | 20 => 36
  | 21 => 38
  | 22 => 40
  | 23 => 41
  | 24 => 42
  | 25 => 44
  | 26 => 46
  | 27 => 48
  | 28 => 50
  | 29 => 52
  | 30 => 53
  | 31 => 54
  | 32 => 56
  | 33 => 58
  | 34 => 60
  | 35 => 62
  | 36 => 64
  | 37 => 65
  | 38 => 66
  | 39 => 68
  | 40 => 0
  | 41 => 70
  | _ => 0

noncomputable def winIdx6_35 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 8
  | 5 => 11
  | 6 => 13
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

noncomputable def loseIdx6_35 : ℕ → ℕ
  | 0 => 40
  | 1 => 40
  | 2 => 40
  | 3 => 40
  | 4 => 40
  | 5 => 40
  | 6 => 40
  | 7 => 0
  | 8 => 1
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
  | 34 => 28
  | 35 => 31
  | 36 => 33
  | 37 => 34
  | 38 => 35
  | 39 => 38
  | _ => 40

noncomputable def dist6_35 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 3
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

/-- Common denominator `D` (degree 34) of every orbit value. -/
noncomputable def polyD6_35 : List ℤ := [.ofNat 1, .negSucc 18, .ofNat 177, .negSucc 1069, .ofNat 4694, .negSucc 15850, .ofNat 42669, .negSucc 93524, .ofNat 168799, .negSucc 251141, .ofNat 303690, .negSucc 284097, .ofNat 170454, .ofNat 18084, .negSucc 223711, .ofNat 377534, .negSucc 434795, .ofNat 394431, .negSucc 292218, .ofNat 176187, .negSucc 82398, .ofNat 24097, .ofNat 4517, .negSucc 16727, .ofNat 22714, .negSucc 25661, .ofNat 24666, .negSucc 19503, .ofNat 12380, .negSucc 6187, .ofNat 2380, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 28). -/
noncomputable def polyR6_35 : List ℤ := [.ofNat 1, .negSucc 17, .ofNat 156, .negSucc 862, .ofNat 3408, .negSucc 10178, .ofNat 23752, .negSucc 44000, .ofNat 64716, .negSucc 73532, .ofNat 57749, .negSucc 13314, .negSucc 49814, .ofNat 110772, .negSucc 147747, .ofNat 148663, .negSucc 116452, .ofNat 66506, .negSucc 18243, .negSucc 14111, .ofNat 26578, .negSucc 24216, .ofNat 15672, .negSucc 7681, .ofNat 2860, .negSucc 786, .ofNat 151, .negSucc 17, .ofNat 1]

noncomputable def bernR6_35 : List ℕ := [16289, 606476, 10922516, 126767720, 1065609728, 6912113984, 35989433984, 154462970752, 556806291968, 1708931756032, 4510459822080, 10312184025088, 20528016527360, 35700693721088, 54342450479104, 72430476984320, 84453027151872, 85941629353984, 76034189557760, 58156547309568, 38161851875328, 21261839237120, 9918815928320, 3801423544320, 1165311868928, 274643025920, 46707769344, 5100273664, 268435456]

noncomputable def bernD6_35 : List ℕ := [10137855, 344687070, 5819660512, 64899287744, 536519360064, 3499252216960, 18714159998720, 84225946355712, 324934616733184, 1089150489949184, 3204229763680256, 8337666092908544, 19301470404947968, 39927514967646208, 74043835902771200, 123369167450374144, 184932457355870208, 249546674038243328, 303068274824839168, 330961272435638272, 324438729915629568, 284793489240096768, 223104549261410304, 155298583623499776, 95518111238717440, 51546755786866688, 24190093933674496, 9759784228093952, 3335567970402304, 946750915346432, 217138514100224, 38659000631296, 5012226834432, 420906795008, 17179869184]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_35_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 252, .negSucc 1289, .ofNat 4799, .negSucc 13767, .ofNat 31569, .negSucc 59131, .ofNat 91523, .negSucc 117156, .ofNat 122313, .negSucc 99628, .ofNat 54703, .negSucc 4682, .negSucc 31368, .ofNat 43418, .negSucc 34629, .ofNat 16730, .negSucc 1341, .negSucc 6078, .ofNat 6608, .negSucc 4169, .ofNat 1827, .negSucc 567, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 252, .negSucc 1289, .ofNat 4799, .negSucc 13767, .ofNat 31569, .negSucc 59131, .ofNat 91523, .negSucc 117156, .ofNat 122313, .negSucc 99628, .ofNat 54703, .negSucc 4682, .negSucc 31368, .ofNat 43418, .negSucc 34629, .ofNat 16730, .negSucc 1341, .negSucc 6078, .ofNat 6608, .negSucc 4169, .ofNat 1827, .negSucc 567, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 46, .ofNat 357, .negSucc 1728, .ofNat 5928, .negSucc 15099, .ofNat 29039, .negSucc 41325, .ofNat 38852, .negSucc 8895, .negSucc 49137, .ofNat 117581, .negSucc 167914, .ofNat 178023, .negSucc 146066, .ofNat 90151, .negSucc 34881, .negSucc 3468, .ofNat 22113, .negSucc 26590, .ofNat 23446, .negSucc 17118, .ofNat 10418, .negSucc 5155, .ofNat 2006, .negSucc 587, .ofNat 122, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 111, .negSucc 534, .ofNat 1878, .negSucc 5092, .ofNat 11037, .negSucc 19432, .ofNat 27784, .negSucc 31367, .ofNat 25182, .negSucc 7165, .negSucc 19635, .ofNat 47932, .negSucc 69365, .ofNat 77663, .negSucc 70555, .ofNat 50763, .negSucc 25502, .ofNat 3524, .ofNat 9285, .negSucc 12431, .ofNat 9620, .negSucc 5324, .ofNat 2182, .negSucc 650, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly6_35_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 252, .negSucc 1289, .ofNat 4799, .negSucc 13767, .ofNat 31569, .negSucc 59131, .ofNat 91523, .negSucc 117156, .ofNat 122313, .negSucc 99628, .ofNat 54703, .negSucc 4682, .negSucc 31368, .ofNat 43418, .negSucc 34629, .ofNat 16730, .negSucc 1341, .negSucc 6078, .ofNat 6608, .negSucc 4169, .ofNat 1827, .negSucc 567, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 46, .ofNat 357, .negSucc 1728, .ofNat 5928, .negSucc 15099, .ofNat 29039, .negSucc 41325, .ofNat 38852, .negSucc 8895, .negSucc 49137, .ofNat 117581, .negSucc 167914, .ofNat 178023, .negSucc 146066, .ofNat 90151, .negSucc 34881, .negSucc 3468, .ofNat 22113, .negSucc 26590, .ofNat 23446, .negSucc 17118, .ofNat 10418, .negSucc 5155, .ofNat 2006, .negSucc 587, .ofNat 122, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 111, .negSucc 534, .ofNat 1878, .negSucc 5092, .ofNat 11037, .negSucc 19432, .ofNat 27784, .negSucc 31367, .ofNat 25182, .negSucc 7165, .negSucc 19635, .ofNat 47932, .negSucc 69365, .ofNat 77663, .negSucc 70555, .ofNat 50763, .negSucc 25502, .ofNat 3524, .ofNat 9285, .negSucc 12431, .ofNat 9620, .negSucc 5324, .ofNat 2182, .negSucc 650, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly6_35_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 94, .negSucc 393, .ofNat 1123, .negSucc 2170, .ofNat 2345, .ofNat 1236, .negSucc 12603, .ofNat 34760, .negSucc 66516, .ofNat 100155, .negSucc 122315, .ofNat 119759, .negSucc 87984, .ofNat 36500, .ofNat 14870, .negSucc 47156, .ofNat 52777, .negSucc 37890, .ofNat 16102, .ofNat 737, .negSucc 8034, .ofNat 7880, .negSucc 4806, .ofNat 2072, .negSucc 635, .ofNat 133, .negSucc 16, .ofNat 1]
noncomputable def poly6_35_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 252, .negSucc 1289, .ofNat 4799, .negSucc 13767, .ofNat 31569, .negSucc 59131, .ofNat 91523, .negSucc 117156, .ofNat 122313, .negSucc 99628, .ofNat 54703, .negSucc 4682, .negSucc 31368, .ofNat 43418, .negSucc 34629, .ofNat 16730, .negSucc 1341, .negSucc 6078, .ofNat 6608, .negSucc 4169, .ofNat 1827, .negSucc 567, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 254, .negSucc 1321, .ofNat 5044, .negSucc 14946, .ofNat 35504, .negSucc 68544, .ofNat 107221, .negSucc 131956, .ofNat 115471, .negSucc 39213, .negSucc 88301, .ofNat 227974, .negSucc 328534, .ofNat 354798, .negSucc 305073, .ofNat 207503, .negSucc 101386, .ofNat 17551, .ofNat 31331, .negSucc 48473, .ofNat 44796, .negSucc 31843, .ofNat 18205, .negSucc 8337, .ofNat 2986, .negSucc 802, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly6_35_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 218, .negSucc 1007, .ofNat 3290, .negSucc 7947, .ofNat 14426, .negSucc 19242, .ofNat 16734, .negSucc 3106, .negSucc 18841, .ofNat 39093, .negSucc 45638, .ofNat 32106, .negSucc 2089, .negSucc 32671, .ofNat 58568, .negSucc 66653, .ofNat 56252, .negSucc 34426, .ofNat 11766, .ofNat 3443, .negSucc 8958, .ofNat 7817, .negSucc 4515, .ofNat 1888, .negSucc 572, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 46, .ofNat 357, .negSucc 1728, .ofNat 5928, .negSucc 15099, .ofNat 29039, .negSucc 41325, .ofNat 38852, .negSucc 8895, .negSucc 49137, .ofNat 117581, .negSucc 167914, .ofNat 178023, .negSucc 146066, .ofNat 90151, .negSucc 34881, .negSucc 3468, .ofNat 22113, .negSucc 26590, .ofNat 23446, .negSucc 17118, .ofNat 10418, .negSucc 5155, .ofNat 2006, .negSucc 587, .ofNat 122, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 128, .negSucc 675, .ofNat 2631, .negSucc 7975, .ofNat 19374, .negSucc 38074, .ofNat 60004, .negSucc 72804, .ofNat 58921, .negSucc 6865, .negSucc 75831, .ofNat 160406, .negSucc 211236, .ofNat 207769, .negSucc 156854, .ofNat 86184, .negSucc 25120, .negSucc 11475, .ofNat 25570, .negSucc 26756, .ofNat 22744, .negSucc 16898, .ofNat 10698, .negSucc 5504, .ofNat 2201, .negSucc 651, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly6_35_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 111, .negSucc 534, .ofNat 1878, .negSucc 5092, .ofNat 11037, .negSucc 19432, .ofNat 27784, .negSucc 31367, .ofNat 25182, .negSucc 7165, .negSucc 19635, .ofNat 47932, .negSucc 69365, .ofNat 77663, .negSucc 70555, .ofNat 50763, .negSucc 25502, .ofNat 3524, .ofNat 9285, .negSucc 12431, .ofNat 9620, .negSucc 5324, .ofNat 2182, .negSucc 650, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly6_35_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 94, .negSucc 395, .ofNat 1157, .negSucc 2454, .ofNat 3887, .negSucc 4852, .ofNat 5963, .negSucc 10576, .ofNat 24184, .negSucc 50499, .ofNat 86364, .negSucc 119710, .ofNat 133957, .negSucc 117831, .ofNat 74256, .negSucc 20470, .negSucc 22009, .ofNat 40157, .negSucc 35257, .ofNat 18809, .negSucc 3297, .negSucc 4806, .ofNat 5971, .negSucc 3924, .ofNat 1759, .negSucc 555, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 250, .negSucc 1255, .ofNat 4515, .negSucc 12225, .ofNat 25480, .negSucc 40564, .ofNat 46186, .negSucc 26455, .negSucc 28341, .ofNat 109051, .negSucc 184766, .ofNat 217259, .negSucc 185700, .ofNat 102804, .negSucc 7943, .negSucc 58056, .ofNat 76706, .negSucc 57438, .ofNat 24680, .ofNat 567, .negSucc 10859, .ofNat 10210, .negSucc 5875, .ofNat 2379, .negSucc 687, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly6_35_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 251, .negSucc 1271, .ofNat 4640, .negSucc 12860, .ofNat 27847, .negSucc 47516, .ofNat 63082, .negSucc 61591, .ofNat 35293, .ofNat 8534, .negSucc 48059, .ofNat 61255, .negSucc 43038, .ofNat 8860, .ofNat 19016, .negSucc 28714, .ofNat 23646, .negSucc 13861, .ofNat 5749, .ofNat 230, .negSucc 5240, .ofNat 8721, .negSucc 9331, .ofNat 7236, .negSucc 4175, .ofNat 1791, .negSucc 557, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 30, .ofNat 234, .negSucc 1133, .ofNat 3936, .negSucc 10360, .ofNat 21397, .negSucc 35372, .ofNat 47204, .negSucc 50323, .ofNat 40310, .negSucc 17456, .negSucc 13290, .ofNat 44576, .negSucc 69657, .ofNat 84626, .negSucc 88460, .ofNat 81565, .negSucc 65066, .ofNat 41839, .negSucc 17260, .negSucc 2317, .ofNat 12758, .negSucc 14234, .ofNat 10429, .negSucc 5618, .ofNat 2260, .negSucc 663, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly6_35_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 48, .ofNat 391, .negSucc 2012, .ofNat 7470, .negSucc 21188, .ofNat 47606, .negSucc 86662, .ofNat 129553, .negSucc 159550, .ofNat 159542, .negSucc 121888, .ofNat 54027, .ofNat 23691, .negSucc 86680, .ofNat 116837, .negSucc 109668, .ofNat 74579, .negSucc 29246, .negSucc 8518, .ofNat 28183, .negSucc 29805, .ofNat 21196, .negSucc 11152, .ofNat 4401, .negSucc 1276, .ofNat 259, .negSucc 32, .ofNat 2]
noncomputable def poly6_35_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 125, .negSucc 625, .ofNat 2227, .negSucc 5889, .ofNat 11717, .negSucc 17046, .ofNat 15865, .negSucc 2439, .negSucc 21256, .ofNat 40882, .negSucc 35589, .negSucc 6312, .ofNat 74259, .negSucc 138168, .ofNat 167235, .negSucc 150033, .ofNat 99912, .negSucc 42888, .negSucc 11, .ofNat 21947, .negSucc 27292, .ofNat 23666, .negSucc 16838, .ofNat 10069, .negSucc 4960, .ofNat 1942, .negSucc 575, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 127, .negSucc 660, .ofNat 2524, .negSucc 7505, .ofNat 18008, .negSucc 35562, .ofNat 58254, .negSucc 78584, .ofNat 84334, .negSucc 63715, .ofNat 12712, .ofNat 60402, .negSucc 136933, .ofNat 194961, .negSucc 217584, .ofNat 198982, .negSucc 146821, .ofNat 79790, .negSucc 19741, .negSucc 18192, .ofNat 31337, .negSucc 27376, .ofNat 17127, .negSucc 8157, .ofNat 2967, .negSucc 801, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly6_35_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 109, .negSucc 503, .ofNat 1645, .negSucc 3971, .ofNat 7181, .negSucc 9368, .ofNat 7072, .ofNat 3263, .negSucc 23179, .ofNat 50777, .negSucc 80307, .ofNat 102760, .negSucc 108117, .ofNat 89912, .negSucc 50228, .ofNat 1159, .ofNat 40017, .negSucc 59776, .ofNat 55410, .negSucc 35183, .ofNat 12067, .ofNat 3965, .negSucc 9943, .ofNat 8762, .negSucc 5119, .ofNat 2152, .negSucc 648, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly6_35_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 33, .ofNat 284, .negSucc 1539, .ofNat 6057, .negSucc 18314, .ofNat 44047, .negSucc 85901, .ofNat 136887, .negSucc 177110, .ofNat 180338, .negSucc 130418, .ofNat 37175, .ofNat 62927, .negSucc 126314, .ofNat 129490, .negSucc 82730, .ofNat 19991, .ofNat 25346, .negSucc 39366, .ofNat 29417, .negSucc 12119, .negSucc 81, .ofNat 4213, .negSucc 3480, .ofNat 1690, .negSucc 550, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 33, .ofNat 285, .negSucc 1557, .ofNat 6216, .negSucc 19226, .ofNat 47838, .negSucc 97967, .ofNat 167131, .negSucc 237357, .ofNat 274471, .negSucc 238893, .ofNat 106625, .ofNat 110343, .negSucc 359314, .ofNat 565369, .negSucc 664316, .ofNat 631157, .negSucc 488930, .ofNat 295028, .negSucc 113188, .negSucc 13549, .ofNat 74564, .negSucc 84548, .ofNat 67308, .negSucc 42812, .ofNat 22367, .negSucc 9532, .ofNat 3231, .negSucc 834, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly6_35_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 32, .ofNat 266, .negSucc 1381, .ofNat 5162, .negSucc 14658, .ofNat 32635, .negSucc 57746, .ofNat 80873, .negSucc 86300, .ofNat 60151, .negSucc 1721, .negSucc 71225, .ofNat 129308, .negSucc 147402, .ofNat 118822, .negSucc 57878, .negSucc 9674, .ofNat 60155, .negSucc 81066, .ofNat 73418, .negSucc 48510, .ofNat 21081, .negSucc 1832, .negSucc 6346, .ofNat 6714, .negSucc 4143, .ofNat 1797, .negSucc 558, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 51, .ofNat 441, .negSucc 2416, .ofNat 9556, .negSucc 28845, .ofNat 68634, .negSucc 130801, .ofNat 199918, .negSucc 239728, .ofNat 207290, .negSucc 81646, .negSucc 112691, .ofNat 309187, .negSucc 432618, .ofNat 440927, .negSucc 345886, .ofNat 199612, .negSucc 60659, .negSucc 34100, .ofNat 76887, .negSucc 79842, .ofNat 61761, .negSucc 38689, .ofNat 19975, .negSucc 8438, .ofNat 2853, .negSucc 742, .ofNat 140, .negSucc 16, .ofNat 1]
noncomputable def poly6_35_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 142, .negSucc 769, .ofNat 3031, .negSucc 9196, .ofNat 22324, .negSucc 44396, .ofNat 73314, .negSucc 100518, .ofNat 111552, .negSucc 90843, .ofNat 30197, .ofNat 62653, .negSucc 161978, .ofNat 233474, .negSucc 251770, .ofNat 214590, .negSucc 143126, .ofNat 68416, .negSucc 13656, .negSucc 15098, .ofNat 25034, .negSucc 25834, .ofNat 22804, .negSucc 17527, .ofNat 11242, .negSucc 5763, .ofNat 2277, .negSucc 664, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly6_35_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 143, .negSucc 786, .ofNat 3170, .negSucc 9918, .ofNat 24979, .negSucc 51692, .ofNat 88724, .negSucc 125801, .ofNat 143486, .negSucc 120265, .ofNat 45060, .ofNat 72872, .negSucc 204501, .ofNat 312259, .negSucc 364613, .ofNat 347201, .negSucc 268140, .ofNat 156056, .negSucc 48768, .negSucc 23953, .ofNat 53054, .negSucc 49428, .ofNat 32072, .negSucc 15664, .ofNat 5800, .negSucc 1586, .ofNat 303, .negSucc 35, .ofNat 2]
noncomputable def poly6_35_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 124, .negSucc 611, .ofNat 2135, .negSucc 5524, .ofNat 10793, .negSucc 15710, .ofNat 15812, .negSucc 7552, .negSucc 6639, .ofNat 16016, .negSucc 5623, .negSucc 34103, .ofNat 97957, .negSucc 163755, .ofNat 201560, .negSucc 190928, .ofNat 134744, .negSucc 58237, .negSucc 6756, .ofNat 40231, .negSucc 41999, .ofNat 26072, .negSucc 8434, .negSucc 2015, .ofNat 4776, .negSucc 3531, .ofNat 1666, .negSucc 541, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 35, .ofNat 318, .negSucc 1821, .ofNat 7563, .negSucc 24085, .ofNat 60788, .negSucc 123607, .ofNat 202932, .negSucc 263861, .ofNat 252980, .negSucc 128532, .negSucc 100217, .ofNat 356745, .negSucc 528340, .ofNat 532450, .negSucc 371235, .ofNat 130739, .ofNat 75459, .negSucc 174129, .ofNat 163562, .negSucc 94238, .ofNat 24031, .ofNat 15640, .negSucc 24550, .ofNat 17776, .negSucc 8805, .ofNat 3187, .negSucc 840, .ofNat 155, .negSucc 17, .ofNat 1]
noncomputable def poly6_35_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 35, .ofNat 319, .negSucc 1840, .ofNat 7739, .negSucc 25138, .ofNat 65339, .negSucc 138675, .ofNat 242495, .negSucc 347956, .ofNat 399145, .negSucc 335778, .ofNat 133384, .ofNat 166937, .negSucc 468629, .ofNat 669663, .negSucc 716215, .ofNat 621001, .negSucc 441199, .ofNat 242667, .negSucc 75680, .negSucc 33160, .ofNat 80083, .negSucc 79077, .ofNat 53346, .negSucc 24759, .ofNat 5799, .ofNat 1879, .negSucc 2735, .ofNat 1514, .negSucc 523, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 34, .ofNat 299, .negSucc 1646, .ofNat 6530, .negSucc 19728, .ofNat 46932, .negSucc 89504, .ofNat 137643, .negSucc 168877, .ofNat 157679, .negSucc 92355, .negSucc 13458, .ofNat 125142, .negSucc 205269, .ofNat 233056, .negSucc 212162, .ofNat 163412, .negSucc 109870, .ofNat 65565, .negSucc 33487, .ofNat 10589, .ofNat 6138, .negSucc 16908, .ofNat 20646, .negSucc 17949, .ofNat 11904, .negSucc 6081, .ofNat 2365, .negSucc 678, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly6_35_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 54, .ofNat 493, .negSucc 2856, .ofNat 11960, .negSucc 38328, .ofNat 97293, .negSucc 199596, .ofNat 334187, .negSucc 455944, .ofNat 496394, .negSucc 400739, .ofNat 168739, .ofNat 133271, .negSucc 402282, .ofNat 551299, .negSucc 549404, .ofNat 426118, .negSucc 244907, .ofNat 69725, .ofNat 56159, .negSucc 116544, .ofNat 119750, .negSucc 89691, .ofNat 52324, .negSucc 23992, .ofNat 8531, .negSucc 2278, .ofNat 432, .negSucc 51, .ofNat 3]
noncomputable def poly6_35_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 17, .ofNat 159, .negSucc 910, .ofNat 3782, .negSucc 12049, .ofNat 30441, .negSucc 62003, .ofNat 102078, .negSucc 133430, .ofNat 129857, .negSucc 72026, .negSucc 31941, .ofNat 139125, .negSucc 191255, .ofNat 152902, .negSucc 39342, .negSucc 90813, .ofNat 174142, .negSucc 181529, .ofNat 129144, .negSucc 57975, .ofNat 3075, .ofNat 23405, .negSucc 28154, .ofNat 22977, .negSucc 15665, .ofNat 9266, .negSucc 4625, .ofNat 1853, .negSucc 561, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 17, .ofNat 160, .negSucc 929, .ofNat 3958, .negSucc 13103, .ofNat 35009, .negSucc 77206, .ofNat 142295, .negSucc 219618, .ofNat 280325, .negSucc 283184, .ofNat 193110, .negSucc 3555, .negSucc 252191, .ofNat 509595, .negSucc 696508, .ofNat 759747, .negSucc 684707, .ofNat 501860, .negSucc 275380, .ofNat 75578, .ofNat 51505, .negSucc 98958, .ofNat 90786, .negSucc 60168, .ofNat 31085, .negSucc 12711, .ofNat 4072, .negSucc 989, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly6_35_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 16, .ofNat 140, .negSucc 735, .ofNat 2748, .negSucc 7673, .ofNat 16410, .negSucc 26863, .ofNat 32362, .negSucc 23993, .negSucc 2830, .ofNat 42459, .negSucc 79580, .ofNat 96981, .negSucc 85110, .ofNat 47122, .ofNat 3530, .negSucc 50787, .ofNat 83356, .negSucc 97095, .ofNat 93037, .negSucc 74955, .ofNat 48594, .negSucc 21178, .negSucc 332, .ofNat 11893, .negSucc 13929, .ofNat 10350, .negSucc 5605, .ofNat 2259, .negSucc 663, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly6_35_s36 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 37, .ofNat 354, .negSucc 2139, .ofNat 9387, .negSucc 31682, .ofNat 85160, .negSucc 185969, .ofNat 332881, .negSucc 486650, .ofNat 566978, .negSucc 485981, .ofNat 210539, .ofNat 189151, .negSucc 554092, .ofNat 721692, .negSucc 627040, .ofNat 342960, .negSucc 27262, .negSucc 179484, .ofNat 228275, .negSucc 163022, .ofNat 65568, .ofNat 3602, .negSucc 28845, .ofNat 25470, .negSucc 13976, .ofNat 5428, .negSucc 1511, .ofNat 291, .negSucc 34, .ofNat 2]
noncomputable def poly6_35_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 37, .ofNat 355, .negSucc 2159, .ofNat 9582, .negSucc 32912, .ofNat 90782, .negSucc 205740, .ofNat 388301, .negSucc 613055, .ofNat 803634, .negSucc 847607, .ofNat 646749, .negSucc 178581, .negSucc 472347, .ofNat 1139321, .negSucc 1640899, .ofNat 1850687, .negSucc 1736673, .ofNat 1362755, .negSucc 859639, .ofNat 375056, .negSucc 19555, .negSucc 167191, .ofNat 212459, .negSucc 176616, .ofNat 115920, .negSucc 63300, .ofNat 29164, .negSucc 11249, .ofNat 3542, .negSucc 870, .ofNat 156, .negSucc 17, .ofNat 1]
noncomputable def poly6_35_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 36, .ofNat 334, .negSucc 1945, .ofNat 8178, .negSucc 26272, .ofNat 66753, .negSucc 136798, .ofNat 228025, .negSucc 307497, .ofNat 324853, .negSucc 238807, .ofNat 48414, .ofNat 194646, .negSucc 405803, .ofNat 509767, .negSucc 478387, .ofNat 340113, .negSucc 158074, .negSucc 4264, .ofNat 107734, .negSucc 143895, .ofNat 128067, .negSucc 86500, .ofNat 43560, .negSucc 13435, .negSucc 1156, .ofNat 4776, .negSucc 3575, .ofNat 1677, .negSucc 542, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly6_35_s39 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 57, .ofNat 548, .negSucc 3349, .ofNat 14818, .negSucc 50301, .ofNat 135695, .negSucc 297076, .ofNat 533623, .negSucc 786664, .ofNat 936041, .negSucc 847758, .ofNat 457676, .ofNat 164316, .negSucc 824161, .ofNat 1293105, .negSucc 1422950, .ofNat 1212932, .negSucc 790406, .ofNat 329997, .ofNat 29600, .negSucc 227532, .ofNat 276480, .negSucc 231295, .ofNat 152775, .negSucc 82657, .ofNat 36945, .negSucc 13570, .ofNat 4028, .negSucc 934, .ofNat 160, .negSucc 17, .ofNat 1]

noncomputable def poly6_35 : ℕ → List ℤ
  | 0 => poly6_35_s0
  | 1 => poly6_35_s1
  | 2 => poly6_35_s2
  | 3 => poly6_35_s3
  | 4 => poly6_35_s4
  | 5 => poly6_35_s5
  | 6 => poly6_35_s6
  | 7 => poly6_35_s7
  | 8 => poly6_35_s8
  | 9 => poly6_35_s9
  | 10 => poly6_35_s10
  | 11 => poly6_35_s11
  | 12 => poly6_35_s12
  | 13 => poly6_35_s13
  | 14 => poly6_35_s14
  | 15 => poly6_35_s15
  | 16 => poly6_35_s16
  | 17 => poly6_35_s17
  | 18 => poly6_35_s18
  | 19 => poly6_35_s19
  | 20 => poly6_35_s20
  | 21 => poly6_35_s21
  | 22 => poly6_35_s22
  | 23 => poly6_35_s23
  | 24 => poly6_35_s24
  | 25 => poly6_35_s25
  | 26 => poly6_35_s26
  | 27 => poly6_35_s27
  | 28 => poly6_35_s28
  | 29 => poly6_35_s29
  | 30 => poly6_35_s30
  | 31 => poly6_35_s31
  | 32 => poly6_35_s32
  | 33 => poly6_35_s33
  | 34 => poly6_35_s34
  | 35 => poly6_35_s35
  | 36 => poly6_35_s36
  | 37 => poly6_35_s37
  | 38 => poly6_35_s38
  | 39 => poly6_35_s39
  | 40 => []
  | 41 => polyD6_35
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_35 : OrbitCert where
  a := 6
  b := 35
  k := 1
  n := 40
  node := node6_35
  win := winIdx6_35
  lose := loseIdx6_35
  dist := dist6_35
  poly := poly6_35
  polyD := polyD6_35

theorem orbit6_35_graph : orbit6_35.checkGraph = true := by
  decide +kernel

theorem orbit6_35_harmonic_part1 :
    (List.range' 0 20).all orbit6_35.harmonicAt = true := by
  decide +kernel

theorem orbit6_35_harmonic_part2 :
    (List.range' 20 20).all orbit6_35.harmonicAt = true := by
  decide +kernel

theorem orbit6_35_harmonic : ∀ i < orbit6_35.n, orbit6_35.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_35.n = 40 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40)) with h | h
  · exact range'_all_apply orbit6_35_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit6_35_harmonic_part2 (by omega) (by omega)

theorem orbit6_35_excess :
    zpolyEq (orbit6_35.excessPoly 9 15 3)
      (zpolyShift 6 (zpolyMulOneSub2W polyR6_35)) = true := by
  decide +kernel

theorem polyR6_35_bern : bernCert polyR6_35 bernR6_35 = true := by
  decide +kernel

theorem polyD6_35_bern : bernCert polyD6_35 bernD6_35 = true := by
  decide +kernel

theorem polyR6_35_quarter : homogQuarter polyR6_35 = (2318039773520292, 29) := by
  decide +kernel

theorem polyD6_35_quarter : homogQuarter polyD6_35 = (10045629436949096692, 35) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/35} ⊆ S_{6/35}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_35 :
    CoarseGrid 35 ⊆ ReachableOneSubL ((6 : ℝ) / 35) := by
  have hmem : (6, 35) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 35) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/35`. -/
theorem no_schweinsberg_6_35 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 35) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 35)
    (by omega) (by omega) coarseGrid_subset_6_35

theorem fortune_6_35_mem :
    ((17 : ℝ) / 70) ∈ Set.Ioo ((6 : ℝ) / 35) (1 - ((6 : ℝ) / 35)) := by
  constructor <;> norm_num

theorem stake_6_35_lt_boldStake :
    ((11 : ℝ) / 70) < boldStake ((6 : ℝ) / 35) ((17 : ℝ) / 70) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_35 :
    IsValidStake ((6 : ℝ) / 35) ((17 : ℝ) / 70) ((11 : ℝ) / 70) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_35 w :=
  zpolyEval_pos_of_bernCert polyR6_35_bern hw

lemma polyD6_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_35 w :=
  zpolyEval_pos_of_bernCert polyD6_35_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/35` at
`(17/70, 11/70)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_35_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 35) w Q) :
    bellmanExcess w Q ((17 : ℝ) / 70) ((11 : ℝ) / 70) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR6_35 w / zpolyEval polyD6_35 w :=
  orbit6_35.excess_eq orbit6_35_graph orbit6_35_harmonic
    (ix := 9) (ip := 15) (im := 3) (by decide) (by decide) (by decide)
    orbit6_35_excess
    (by rw [show orbit6_35.a = 6 from rfl, show orbit6_35.b = 35 from rfl]; norm_num)
    (by rw [show orbit6_35.node 9 = 17 from rfl, show orbit6_35.M = 70 from rfl]; norm_num)
    (by rw [show orbit6_35.node 15 = 28 from rfl, show orbit6_35.M = 70 from rfl]; norm_num)
    (by rw [show orbit6_35.node 3 = 6 from rfl, show orbit6_35.M = 70 from rfl]; norm_num)
    hw (polyD6_35_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_35_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 35) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((17 : ℝ) / 70) ((11 : ℝ) / 70) =
      579509943380073 / 5022814718474548346 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_35_eq_rat hw hQ, zpolyEval_quarter polyR6_35_quarter,
    zpolyEval_quarter polyD6_35_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `11/70` strictly beats bold play at `17/70`. -/
theorem bellmanExcess_6_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 35) w Q) :
    0 < bellmanExcess w Q ((17 : ℝ) / 70) ((11 : ℝ) / 70) := by
  rw [bellmanExcess_6_35_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_35_pos hw
  have hD_pos := polyD6_35_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/35) w` has strictly positive
one-step Bellman excess at `(17/70, 11/70)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_35_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 35) w) ((17 : ℝ) / 70) ((11 : ℝ) / 70) :=
  bellmanExcess_6_35_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/35` (used in `Sturm50`). -/
theorem witness_6_35 :
    ∃ x s : ℝ, x ∈ DyadicOver 35 ∧ s ∈ DyadicOver 35 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 35) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 35) w) x s :=
  ⟨((17 : ℝ) / 70), ((11 : ℝ) / 70),
    ⟨1, 17, by push_cast; norm_num⟩,
    ⟨1, 11, by push_cast; norm_num⟩,
    by norm_num, stake_6_35_lt_boldStake, fun _ hw => boldValue_6_35_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/35` (used in `Sturm50`). -/
theorem valid_witness_6_35 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 35) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 35) w) x s :=
  ⟨((17 : ℝ) / 70), ⟨by norm_num, by norm_num⟩, ((11 : ℝ) / 70), isValidStake_6_35,
    fun _ hw => boldValue_6_35_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

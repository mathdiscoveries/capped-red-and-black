module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 13/35`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 12/35` (bold stake `13/35`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 39 states `node i / 70`
(`70 = 2^1 · 35`). Each state's bold value is `poly i / D` with `D` of degree
34; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 30. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node13_35 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 11
  | 7 => 12
  | 8 => 14
  | 9 => 16
  | 10 => 18
  | 11 => 20
  | 12 => 22
  | 13 => 24
  | 14 => 26
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 35
  | 20 => 36
  | 21 => 38
  | 22 => 40
  | 23 => 42
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 50
  | 28 => 52
  | 29 => 54
  | 30 => 56
  | 31 => 58
  | 32 => 59
  | 33 => 60
  | 34 => 61
  | 35 => 62
  | 36 => 64
  | 37 => 66
  | 38 => 68
  | 39 => 0
  | 40 => 70
  | _ => 0

noncomputable def winIdx13_35 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 7
  | 3 => 9
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 15
  | 9 => 17
  | 10 => 20
  | 11 => 22
  | 12 => 24
  | 13 => 26
  | 14 => 28
  | 15 => 29
  | 16 => 30
  | 17 => 31
  | 18 => 33
  | 19 => 34
  | 20 => 35
  | 21 => 36
  | 22 => 37
  | 23 => 38
  | 24 => 40
  | 25 => 40
  | 26 => 40
  | 27 => 40
  | 28 => 40
  | 29 => 40
  | 30 => 40
  | 31 => 40
  | 32 => 40
  | 33 => 40
  | 34 => 40
  | 35 => 40
  | 36 => 40
  | 37 => 40
  | 38 => 40
  | _ => 39

noncomputable def loseIdx13_35 : ℕ → ℕ
  | 0 => 39
  | 1 => 39
  | 2 => 39
  | 3 => 39
  | 4 => 39
  | 5 => 39
  | 6 => 39
  | 7 => 39
  | 8 => 39
  | 9 => 39
  | 10 => 39
  | 11 => 39
  | 12 => 39
  | 13 => 39
  | 14 => 39
  | 15 => 0
  | 16 => 1
  | 17 => 2
  | 18 => 3
  | 19 => 4
  | 20 => 5
  | 21 => 7
  | 22 => 8
  | 23 => 9
  | 24 => 10
  | 25 => 12
  | 26 => 14
  | 27 => 16
  | 28 => 18
  | 29 => 21
  | 30 => 23
  | 31 => 25
  | 32 => 26
  | 33 => 27
  | 34 => 28
  | 35 => 29
  | 36 => 31
  | 37 => 35
  | 38 => 37
  | _ => 39

noncomputable def dist13_35 : ℕ → ℕ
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
  | 13 => 1
  | 14 => 1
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
  | 37 => 1
  | 38 => 1
  | _ => 0

/-- Common denominator `D` (degree 34) of every orbit value. -/
noncomputable def polyD13_35 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 6, .negSucc 17, .ofNat 40, .negSucc 80, .ofNat 149, .negSucc 218, .ofNat 229, .negSucc 153, .ofNat 82, .negSucc 177, .ofNat 560, .negSucc 1207, .ofNat 1943, .negSucc 2402, .ofNat 1977, .ofNat 234, .negSucc 5229, .ofNat 13414, .negSucc 23517, .ofNat 32239, .negSucc 35736, .ofNat 32317, .negSucc 23815, .ofNat 14196, .negSucc 6747, .ofNat 2500, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 30). -/
noncomputable def polyR13_35 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 22, .negSucc 31, .negSucc 11, .ofNat 148, .negSucc 311, .ofNat 380, .negSucc 356, .ofNat 386, .negSucc 450, .ofNat 170, .ofNat 952, .negSucc 2935, .ofNat 4920, .negSucc 5487, .ofNat 3673, .ofNat 444, .negSucc 6264, .ofNat 13222, .negSucc 20135, .ofNat 24622, .negSucc 24396, .ofNat 19462, .negSucc 12376, .ofNat 6188, .negSucc 2379, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]

noncomputable def bernR13_35 : List ℕ := [28721089, 976517026, 16017145184, 168814652736, 1284777036800, 7522276331264, 35248761479872, 135780901055232, 438254915784448, 1202050765859840, 2831545489199104, 5774434540875776, 10256489493737472, 15937177749225472, 21730768225976320, 26048925740302336, 27470244939825152, 25475097351421952, 20743087918678016, 14788362457055232, 9192473311051776, 4953007737274368, 2295113900359680, 905049970573312, 299479479615488, 81579279908864, 17809350328320, 2994665947136, 363998478336, 28454158336, 1073741824]

noncomputable def bernD13_35 : List ℕ := [17141533955, 582812154470, 9616526931556, 102578983436352, 795018342847424, 4770357879306880, 23058209348197632, 92239826282519552, 311336374353475328, 899502989706221056, 2248994306477239296, 4907450599697649664, 9407066929188478976, 15921621227604393984, 23885457832058683392, 31851351278700232704, 37828295049630908416, 40058488210703908864, 37837573437607903232, 31866860308229259264, 23902687471838691328, 15936670197352497152, 9417936099885449216, 4914072941836107776, 2252424393382690816, 901015128273584128, 311901867145691136, 92417917643128832, 23104896291045376, 4780372688633856, 796732539535360, 102804337197056, 9637906612224, 584115552256, 17179869184]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly13_35_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .ofNat 3, .negSucc 5, .ofNat 3, .negSucc 7, .ofNat 26, .negSucc 69, .ofNat 255, .negSucc 674, .ofNat 1145, .negSucc 1350, .ofNat 1322, .negSucc 1398, .ofNat 1508, .negSucc 741, .negSucc 1900, .ofNat 6236, .negSucc 10505, .ofNat 12518, .negSucc 11349, .ofNat 7994, .negSucc 4366, .ofNat 1820, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .ofNat 3, .negSucc 5, .ofNat 3, .negSucc 7, .ofNat 26, .negSucc 69, .ofNat 255, .negSucc 674, .ofNat 1145, .negSucc 1350, .ofNat 1322, .negSucc 1398, .ofNat 1508, .negSucc 741, .negSucc 1900, .ofNat 6236, .negSucc 10505, .ofNat 12518, .negSucc 11349, .ofNat 7994, .negSucc 4366, .ofNat 1820, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 5, .negSucc 16, .ofNat 24, .ofNat 50, .negSucc 256, .ofNat 481, .negSucc 501, .ofNat 339, .negSucc 285, .ofNat 403, .negSucc 292, .negSucc 450, .ofNat 1725, .negSucc 2727, .ofNat 2454, .negSucc 911, .negSucc 393, .negSucc 42, .ofNat 1935, .negSucc 3547, .ofNat 3656, .negSucc 2548, .ofNat 1260, .negSucc 439, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly13_35_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .ofNat 3, .negSucc 5, .ofNat 3, .negSucc 7, .ofNat 26, .negSucc 69, .ofNat 255, .negSucc 674, .ofNat 1145, .negSucc 1350, .ofNat 1322, .negSucc 1398, .ofNat 1508, .negSucc 741, .negSucc 1900, .ofNat 6236, .negSucc 10505, .ofNat 12518, .negSucc 11349, .ofNat 7994, .negSucc 4366, .ofNat 1820, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 3, .ofNat 1, .negSucc 1, .negSucc 3, .ofNat 24, .negSucc 49, .ofNat 102, .negSucc 166, .ofNat 137, .ofNat 59, .negSucc 383, .ofNat 740, .negSucc 899, .ofNat 586, .ofNat 285, .negSucc 1683, .ofNat 3512, .negSucc 4987, .ofNat 4440, .negSucc 781, .negSucc 4706, .ofNat 8943, .negSucc 9723, .ofNat 7463, .negSucc 4248, .ofNat 1804, .negSucc 558, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 6, .ofNat 3, .ofNat 5, .negSucc 4, .negSucc 5, .ofNat 19, .negSucc 12, .ofNat 25, .negSucc 180, .ofNat 449, .negSucc 515, .ofNat 216, .ofNat 226, .negSucc 662, .ofNat 1257, .negSucc 1959, .ofNat 2415, .negSucc 2784, .ofNat 3950, .negSucc 6202, .ofNat 8293, .negSucc 8539, .ofNat 6658, .negSucc 3913, .ofNat 1715, .negSucc 544, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 6, .ofNat 11, .negSucc 20, .ofNat 38, .negSucc 52, .ofNat 75, .negSucc 66, .negSucc 39, .ofNat 150, .ofNat 4, .negSucc 620, .ofNat 1684, .negSucc 2847, .ofNat 3429, .negSucc 2703, .ofNat 8, .ofNat 5430, .negSucc 13729, .ofNat 22842, .negSucc 28739, .ofNat 28314, .negSucc 22086, .ofNat 13650, .negSucc 6628, .ofNat 2484, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly13_35_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 5, .negSucc 16, .ofNat 24, .ofNat 50, .negSucc 256, .ofNat 481, .negSucc 501, .ofNat 339, .negSucc 285, .ofNat 403, .negSucc 292, .negSucc 450, .ofNat 1725, .negSucc 2727, .ofNat 2454, .negSucc 911, .negSucc 393, .negSucc 42, .ofNat 1935, .negSucc 3547, .ofNat 3656, .negSucc 2548, .ofNat 1260, .negSucc 439, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly13_35_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .negSucc 0, .ofNat 8, .negSucc 15, .ofNat 25, .negSucc 49, .ofNat 121, .negSucc 201, .ofNat 166, .ofNat 3, .negSucc 150, .ofNat 298, .negSucc 713, .ofNat 1330, .negSucc 1502, .ofNat 928, .negSucc 470, .ofNat 1409, .negSucc 3916, .ofNat 6822, .negSucc 8737, .ofNat 8997, .negSucc 7695, .ofNat 5445, .negSucc 3106, .ofNat 1380, .negSucc 455, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly13_35_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .ofNat 3, .negSucc 5, .ofNat 3, .negSucc 7, .ofNat 26, .negSucc 69, .ofNat 255, .negSucc 674, .ofNat 1145, .negSucc 1350, .ofNat 1322, .negSucc 1398, .ofNat 1508, .negSucc 741, .negSucc 1900, .ofNat 6236, .negSucc 10505, .ofNat 12518, .negSucc 11349, .ofNat 7994, .negSucc 4366, .ofNat 1820, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 3, .ofNat 1, .negSucc 1, .negSucc 3, .ofNat 24, .negSucc 49, .ofNat 102, .negSucc 166, .ofNat 137, .ofNat 59, .negSucc 383, .ofNat 740, .negSucc 899, .ofNat 586, .ofNat 285, .negSucc 1683, .ofNat 3512, .negSucc 4987, .ofNat 4440, .negSucc 781, .negSucc 4706, .ofNat 8943, .negSucc 9723, .ofNat 7463, .negSucc 4248, .ofNat 1804, .negSucc 558, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 6, .ofNat 3, .ofNat 5, .negSucc 4, .negSucc 5, .ofNat 19, .negSucc 12, .ofNat 25, .negSucc 180, .ofNat 449, .negSucc 515, .ofNat 216, .ofNat 226, .negSucc 662, .ofNat 1257, .negSucc 1959, .ofNat 2415, .negSucc 2784, .ofNat 3950, .negSucc 6202, .ofNat 8293, .negSucc 8539, .ofNat 6658, .negSucc 3913, .ofNat 1715, .negSucc 544, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 6, .ofNat 11, .negSucc 20, .ofNat 38, .negSucc 52, .ofNat 75, .negSucc 66, .negSucc 39, .ofNat 150, .ofNat 4, .negSucc 620, .ofNat 1684, .negSucc 2847, .ofNat 3429, .negSucc 2703, .ofNat 8, .ofNat 5430, .negSucc 13729, .ofNat 22842, .negSucc 28739, .ofNat 28314, .negSucc 22086, .ofNat 13650, .negSucc 6628, .ofNat 2484, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly13_35_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 5, .negSucc 16, .ofNat 24, .ofNat 50, .negSucc 256, .ofNat 481, .negSucc 501, .ofNat 339, .negSucc 285, .ofNat 403, .negSucc 292, .negSucc 450, .ofNat 1725, .negSucc 2727, .ofNat 2454, .negSucc 911, .negSucc 393, .negSucc 42, .ofNat 1935, .negSucc 3547, .ofNat 3656, .negSucc 2548, .ofNat 1260, .negSucc 439, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly13_35_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 18, .ofNat 23, .ofNat 33, .negSucc 142, .ofNat 189, .negSucc 93, .ofNat 16, .negSucc 115, .ofNat 205, .ofNat 90, .negSucc 920, .ofNat 2012, .negSucc 2658, .ofNat 2198, .negSucc 690, .negSucc 1318, .ofNat 3868, .negSucc 7610, .ofNat 12359, .negSucc 16223, .ofNat 16964, .negSucc 14092, .ofNat 9283, .negSucc 4808, .ofNat 1924, .negSucc 574, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .negSucc 0, .ofNat 8, .negSucc 15, .ofNat 25, .negSucc 49, .ofNat 121, .negSucc 201, .ofNat 166, .ofNat 3, .negSucc 150, .ofNat 298, .negSucc 713, .ofNat 1330, .negSucc 1502, .ofNat 928, .negSucc 470, .ofNat 1409, .negSucc 3916, .ofNat 6822, .negSucc 8737, .ofNat 8997, .negSucc 7695, .ofNat 5445, .negSucc 3106, .ofNat 1380, .negSucc 455, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly13_35_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 4, .negSucc 7, .ofNat 26, .negSucc 17, .negSucc 27, .ofNat 73, .negSucc 105, .ofNat 186, .negSucc 376, .ofNat 682, .negSucc 984, .ofNat 1146, .negSucc 1280, .ofNat 1657, .negSucc 2025, .ofNat 1374, .ofNat 1294, .negSucc 6076, .ofNat 12270, .negSucc 18888, .ofNat 24571, .negSucc 27363, .ofNat 25686, .negSucc 19903, .ofNat 12481, .negSucc 6202, .ofNat 2381, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly13_35_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .ofNat 3, .negSucc 5, .ofNat 3, .negSucc 7, .ofNat 26, .negSucc 69, .ofNat 255, .negSucc 674, .ofNat 1145, .negSucc 1350, .ofNat 1322, .negSucc 1398, .ofNat 1508, .negSucc 741, .negSucc 1900, .ofNat 6236, .negSucc 10505, .ofNat 12518, .negSucc 11349, .ofNat 7994, .negSucc 4366, .ofNat 1820, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 4, .negSucc 13, .ofNat 3, .ofNat 54, .negSucc 128, .ofNat 141, .negSucc 101, .ofNat 133, .negSucc 211, .ofNat 147, .ofNat 155, .negSucc 587, .ofNat 864, .negSucc 586, .negSucc 331, .ofNat 1380, .negSucc 1915, .ofNat 1718, .negSucc 662, .negSucc 1717, .ofNat 5576, .negSucc 9698, .ofNat 11945, .negSucc 11088, .ofNat 7918, .negSucc 4353, .ofNat 1819, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 1, .ofNat 6, .negSucc 29, .ofNat 53, .negSucc 10, .negSucc 137, .ofNat 279, .negSucc 207, .ofNat 43, .negSucc 171, .ofNat 471, .negSucc 110, .negSucc 1631, .ofNat 4617, .negSucc 7518, .ofNat 8286, .negSucc 5592, .negSucc 619, .ofNat 10617, .negSucc 25208, .ofNat 42812, .negSucc 57322, .ofNat 61502, .negSucc 53143, .ofNat 37026, .negSucc 20720, .ofNat 9217, .negSucc 3193, .ofNat 833, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly13_35_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 3, .ofNat 1, .negSucc 1, .negSucc 3, .ofNat 24, .negSucc 49, .ofNat 102, .negSucc 166, .ofNat 137, .ofNat 59, .negSucc 383, .ofNat 740, .negSucc 899, .ofNat 586, .ofNat 285, .negSucc 1683, .ofNat 3512, .negSucc 4987, .ofNat 4440, .negSucc 781, .negSucc 4706, .ofNat 8943, .negSucc 9723, .ofNat 7463, .negSucc 4248, .ofNat 1804, .negSucc 558, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .negSucc 1, .ofNat 5, .negSucc 14, .ofNat 29, .negSucc 64, .ofNat 146, .negSucc 213, .ofNat 182, .negSucc 77, .ofNat 21, .negSucc 87, .ofNat 306, .negSucc 743, .ofNat 1457, .negSucc 2230, .ofNat 2422, .negSucc 1052, .negSucc 2953, .ofNat 10257, .negSucc 20031, .ofNat 29225, .negSucc 33733, .ofNat 31316, .negSucc 23451, .ofNat 14105, .negSucc 6733, .ofNat 2499, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly13_35_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 6, .ofNat 3, .ofNat 5, .negSucc 4, .negSucc 5, .ofNat 19, .negSucc 12, .ofNat 25, .negSucc 180, .ofNat 449, .negSucc 515, .ofNat 216, .ofNat 226, .negSucc 662, .ofNat 1257, .negSucc 1959, .ofNat 2415, .negSucc 2784, .ofNat 3950, .negSucc 6202, .ofNat 8293, .negSucc 8539, .ofNat 6658, .negSucc 3913, .ofNat 1715, .negSucc 544, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 0, .negSucc 10, .ofNat 18, .negSucc 4, .negSucc 18, .ofNat 23, .negSucc 10, .ofNat 37, .negSucc 154, .ofNat 394, .negSucc 761, .ofNat 1232, .negSucc 1690, .ofNat 1902, .negSucc 1588, .ofNat 563, .ofNat 1353, .negSucc 4450, .ofNat 8744, .negSucc 13051, .ofNat 14847, .negSucc 12022, .ofNat 5292, .ofNat 1781, .negSucc 5693, .ofNat 5732, .negSucc 3702, .ofNat 1685, .negSucc 542, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s24 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 6, .ofNat 11, .negSucc 20, .ofNat 38, .negSucc 52, .ofNat 75, .negSucc 66, .negSucc 39, .ofNat 150, .ofNat 4, .negSucc 620, .ofNat 1684, .negSucc 2847, .ofNat 3429, .negSucc 2703, .ofNat 8, .ofNat 5430, .negSucc 13729, .ofNat 22842, .negSucc 28739, .ofNat 28314, .negSucc 22086, .ofNat 13650, .negSucc 6628, .ofNat 2484, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly13_35_s25 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 2, .negSucc 0, .ofNat 0, .ofNat 8, .negSucc 21, .ofNat 58, .negSucc 90, .ofNat 87, .negSucc 126, .ofNat 272, .negSucc 323, .negSucc 64, .ofNat 1097, .negSucc 2588, .ofNat 3874, .negSucc 4155, .ofNat 2946, .ofNat 192, .negSucc 5745, .ofNat 13054, .negSucc 19342, .ofNat 21317, .negSucc 18083, .ofNat 11921, .negSucc 6082, .ofNat 2365, .negSucc 678, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly13_35_s26 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 5, .negSucc 16, .ofNat 24, .ofNat 50, .negSucc 256, .ofNat 481, .negSucc 501, .ofNat 339, .negSucc 285, .ofNat 403, .negSucc 292, .negSucc 450, .ofNat 1725, .negSucc 2727, .ofNat 2454, .negSucc 911, .negSucc 393, .negSucc 42, .ofNat 1935, .negSucc 3547, .ofNat 3656, .negSucc 2548, .ofNat 1260, .negSucc 439, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly13_35_s27 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 8, .negSucc 3, .ofNat 40, .negSucc 61, .ofNat 30, .ofNat 20, .negSucc 29, .ofNat 73, .negSucc 333, .ofNat 905, .negSucc 1584, .ofNat 1953, .negSucc 1866, .ofNat 1730, .negSucc 1739, .ofNat 997, .ofNat 1897, .negSucc 7136, .ofNat 13117, .negSucc 17744, .ofNat 19942, .negSucc 19695, .ofNat 17313, .negSucc 13272, .ofNat 8569, .negSucc 4487, .ofNat 1836, .negSucc 560, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s28 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 18, .ofNat 23, .ofNat 33, .negSucc 142, .ofNat 189, .negSucc 93, .ofNat 16, .negSucc 115, .ofNat 205, .ofNat 90, .negSucc 920, .ofNat 2012, .negSucc 2658, .ofNat 2198, .negSucc 690, .negSucc 1318, .ofNat 3868, .negSucc 7610, .ofNat 12359, .negSucc 16223, .ofNat 16964, .negSucc 14092, .ofNat 9283, .negSucc 4808, .ofNat 1924, .negSucc 574, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s29 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .negSucc 0, .ofNat 6, .negSucc 13, .ofNat 26, .negSucc 53, .ofNat 130, .negSucc 210, .ofNat 177, .negSucc 30, .negSucc 54, .negSucc 26, .ofNat 216, .negSucc 489, .ofNat 993, .negSucc 1744, .ofNat 2250, .negSucc 1497, .negSucc 1666, .ofNat 7981, .negSucc 16874, .ofNat 25739, .negSucc 30719, .ofNat 29313, .negSucc 22450, .ofNat 13741, .negSucc 6642, .ofNat 2485, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly13_35_s30 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 4, .negSucc 9, .ofNat 28, .negSucc 16, .negSucc 31, .ofNat 82, .negSucc 114, .ofNat 197, .negSucc 410, .ofNat 778, .negSucc 1309, .ofNat 2076, .negSucc 3100, .ofNat 4153, .negSucc 4698, .ofNat 4095, .negSucc 1612, .negSucc 3826, .ofNat 13429, .negSucc 27025, .ofNat 41313, .negSucc 50387, .ofNat 49554, .negSucc 39247, .ofNat 24842, .negSucc 12389, .ofNat 4761, .negSucc 1359, .ofNat 272, .negSucc 33, .ofNat 2]
noncomputable def poly13_35_s31 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 3, .negSucc 5, .ofNat 8, .negSucc 16, .ofNat 48, .negSucc 110, .ofNat 229, .negSucc 367, .ofNat 407, .negSucc 367, .ofNat 481, .negSucc 773, .ofNat 819, .negSucc 45, .negSucc 1742, .ofNat 4060, .negSucc 6052, .ofNat 7336, .negSucc 7983, .ofNat 7476, .negSucc 4717, .negSucc 157, .ofNat 4923, .negSucc 7083, .ofNat 6189, .negSucc 3807, .ofNat 1700, .negSucc 543, .ofNat 119, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s32 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .negSucc 4, .ofNat 8, .negSucc 15, .ofNat 23, .ofNat 66, .negSucc 387, .ofNat 887, .negSucc 1201, .ofNat 1070, .negSucc 778, .ofNat 771, .negSucc 873, .ofNat 402, .ofNat 968, .negSucc 2509, .ofNat 2779, .negSucc 1388, .ofNat 752, .negSucc 4878, .ofNat 15392, .negSucc 29000, .ofNat 39443, .negSucc 41941, .ofNat 36126, .negSucc 25515, .ofNat 14740, .negSucc 6866, .ofNat 2516, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly13_35_s33 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 4, .ofNat 50, .negSucc 119, .ofNat 132, .negSucc 90, .ofNat 99, .negSucc 115, .negSucc 177, .ofNat 1085, .negSucc 2407, .ofNat 3360, .negSucc 3259, .ofNat 2389, .negSucc 1526, .ofNat 334, .ofNat 2877, .negSucc 8799, .ofNat 15024, .negSucc 17447, .ofNat 14169, .negSucc 7398, .ofNat 1272, .ofNat 1731, .negSucc 1973, .ofNat 1139, .negSucc 423, .ofNat 103, .negSucc 14, .ofNat 1]
noncomputable def poly13_35_s34 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 3, .ofNat 6, .negSucc 23, .ofNat 48, .negSucc 7, .negSucc 135, .ofNat 251, .negSucc 133, .negSucc 108, .ofNat 97, .ofNat 167, .negSucc 32, .negSucc 1188, .ofNat 3493, .negSucc 5878, .ofNat 6800, .negSucc 5291, .ofNat 1349, .ofNat 5421, .negSucc 16708, .ofNat 33384, .negSucc 52100, .ofNat 65427, .negSucc 66793, .ofNat 55693, .negSucc 37907, .ofNat 20929, .negSucc 9246, .ofNat 3196, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly13_35_s35 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 6, .ofNat 3, .ofNat 6, .negSucc 13, .ofNat 22, .negSucc 39, .ofNat 103, .negSucc 191, .ofNat 169, .ofNat 21, .negSucc 177, .ofNat 110, .ofNat 65, .negSucc 145, .ofNat 275, .negSucc 794, .ofNat 1592, .negSucc 1770, .ofNat 65, .ofNat 4418, .negSucc 11441, .ofNat 19096, .negSucc 24219, .ofNat 24296, .negSucc 19446, .ofNat 12376, .negSucc 6187, .ofNat 2380, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly13_35_s36 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 5, .negSucc 9, .ofNat 20, .negSucc 42, .ofNat 105, .negSucc 239, .ofNat 489, .negSucc 815, .ofNat 1004, .negSucc 928, .ofNat 931, .negSucc 1432, .ofNat 2153, .negSucc 2072, .ofNat 246, .ofNat 3400, .negSucc 8135, .ofNat 13623, .negSucc 20549, .ofNat 28874, .negSucc 35711, .ofNat 36799, .negSucc 30655, .ofNat 20310, .negSucc 10542, .ofNat 4199, .negSucc 1239, .ofNat 256, .negSucc 32, .ofNat 2]
noncomputable def poly13_35_s37 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 0, .negSucc 8, .ofNat 10, .ofNat 2, .negSucc 13, .ofNat 18, .negSucc 21, .ofNat 62, .negSucc 145, .ofNat 142, .ofNat 81, .negSucc 352, .ofNat 370, .negSucc 222, .ofNat 349, .negSucc 786, .ofNat 873, .negSucc 15, .negSucc 1385, .ofNat 2070, .negSucc 876, .negSucc 2445, .ofNat 7020, .negSucc 11076, .ofNat 12779, .negSucc 11425, .ofNat 8007, .negSucc 4367, .ofNat 1820, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_35_s38 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 2, .negSucc 8, .ofNat 19, .negSucc 8, .negSucc 9, .ofNat 14, .ofNat 0, .ofNat 3, .negSucc 58, .ofNat 69, .ofNat 168, .negSucc 587, .ofNat 805, .negSucc 770, .ofNat 1132, .negSucc 2343, .ofNat 3603, .negSucc 3291, .ofNat 607, .ofNat 3690, .negSucc 8176, .ofNat 11845, .negSucc 14051, .ofNat 14142, .negSucc 11880, .ofNat 8112, .negSucc 4382, .ofNat 1821, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]

noncomputable def poly13_35 : ℕ → List ℤ
  | 0 => poly13_35_s0
  | 1 => poly13_35_s1
  | 2 => poly13_35_s2
  | 3 => poly13_35_s3
  | 4 => poly13_35_s4
  | 5 => poly13_35_s5
  | 6 => poly13_35_s6
  | 7 => poly13_35_s7
  | 8 => poly13_35_s8
  | 9 => poly13_35_s9
  | 10 => poly13_35_s10
  | 11 => poly13_35_s11
  | 12 => poly13_35_s12
  | 13 => poly13_35_s13
  | 14 => poly13_35_s14
  | 15 => poly13_35_s15
  | 16 => poly13_35_s16
  | 17 => poly13_35_s17
  | 18 => poly13_35_s18
  | 19 => poly13_35_s19
  | 20 => poly13_35_s20
  | 21 => poly13_35_s21
  | 22 => poly13_35_s22
  | 23 => poly13_35_s23
  | 24 => poly13_35_s24
  | 25 => poly13_35_s25
  | 26 => poly13_35_s26
  | 27 => poly13_35_s27
  | 28 => poly13_35_s28
  | 29 => poly13_35_s29
  | 30 => poly13_35_s30
  | 31 => poly13_35_s31
  | 32 => poly13_35_s32
  | 33 => poly13_35_s33
  | 34 => poly13_35_s34
  | 35 => poly13_35_s35
  | 36 => poly13_35_s36
  | 37 => poly13_35_s37
  | 38 => poly13_35_s38
  | 39 => []
  | 40 => polyD13_35
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit13_35 : OrbitCert where
  a := 13
  b := 35
  k := 1
  n := 39
  node := node13_35
  win := winIdx13_35
  lose := loseIdx13_35
  dist := dist13_35
  poly := poly13_35
  polyD := polyD13_35

theorem orbit13_35_graph : orbit13_35.checkGraph = true := by
  decide +kernel

theorem orbit13_35_harmonic_part1 :
    (List.range' 0 20).all orbit13_35.harmonicAt = true := by
  decide +kernel

theorem orbit13_35_harmonic_part2 :
    (List.range' 20 19).all orbit13_35.harmonicAt = true := by
  decide +kernel

theorem orbit13_35_harmonic : ∀ i < orbit13_35.n, orbit13_35.harmonicAt i = true := by
  intro i hi
  have hn : orbit13_35.n = 39 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 39)) with h | h
  · exact range'_all_apply orbit13_35_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit13_35_harmonic_part2 (by omega) (by omega)

theorem orbit13_35_excess :
    zpolyEq (orbit13_35.excessPoly 19 32 6)
      (zpolyShift 4 (zpolyMulOneSub2W polyR13_35)) = true := by
  decide +kernel

theorem polyR13_35_bern : bernCert polyR13_35 bernR13_35 = true := by
  decide +kernel

theorem polyD13_35_bern : bernCert polyD13_35 bernD13_35 = true := by
  decide +kernel

theorem polyR13_35_quarter : homogQuarter polyR13_35 = (762497453449271052, 31) := by
  decide +kernel

theorem polyD13_35_quarter : homogQuarter polyD13_35 = (1179611583254766270772, 35) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{13/35} ⊆ S_{13/35}`: the cap is obstructed. -/
theorem coarseGrid_subset_13_35 :
    CoarseGrid 35 ⊆ ReachableOneSubL ((13 : ℝ) / 35) := by
  have hmem : (13, 35) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (13, 35) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 13/35`. -/
theorem no_schweinsberg_13_35 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((13 : ℝ) / 35) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 13) (b := 35)
    (by omega) (by omega) coarseGrid_subset_13_35

theorem fortune_13_35_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((13 : ℝ) / 35) (1 - ((13 : ℝ) / 35)) := by
  constructor <;> norm_num

theorem stake_13_35_lt_boldStake :
    ((12 : ℝ) / 35) < boldStake ((13 : ℝ) / 35) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_13_35 :
    IsValidStake ((13 : ℝ) / 35) ((1 : ℝ) / 2) ((12 : ℝ) / 35) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR13_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR13_35 w :=
  zpolyEval_pos_of_bernCert polyR13_35_bern hw

lemma polyD13_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD13_35 w :=
  zpolyEval_pos_of_bernCert polyD13_35_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 13/35` at
`(1/2, 12/35)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_13_35_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 35) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((12 : ℝ) / 35) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR13_35 w / zpolyEval polyD13_35 w :=
  orbit13_35.excess_eq orbit13_35_graph orbit13_35_harmonic
    (ix := 19) (ip := 32) (im := 6) (by decide) (by decide) (by decide)
    orbit13_35_excess
    (by rw [show orbit13_35.a = 13 from rfl, show orbit13_35.b = 35 from rfl]; norm_num)
    (by rw [show orbit13_35.node 19 = 35 from rfl, show orbit13_35.M = 70 from rfl]; norm_num)
    (by rw [show orbit13_35.node 32 = 59 from rfl, show orbit13_35.M = 70 from rfl]; norm_num)
    (by rw [show orbit13_35.node 6 = 11 from rfl, show orbit13_35.M = 70 from rfl]; norm_num)
    hw (polyD13_35_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_13_35_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((13 : ℝ) / 35) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((12 : ℝ) / 35) =
      190624363362317763 / 589805791627383135386 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_13_35_eq_rat hw hQ, zpolyEval_quarter polyR13_35_quarter,
    zpolyEval_quarter polyD13_35_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `12/35` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_13_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 35) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((12 : ℝ) / 35) := by
  rw [bellmanExcess_13_35_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR13_35_pos hw
  have hD_pos := polyD13_35_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (13/35) w` has strictly positive
one-step Bellman excess at `(1/2, 12/35)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_13_35_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((13 : ℝ) / 35) w) ((1 : ℝ) / 2) ((12 : ℝ) / 35) :=
  bellmanExcess_13_35_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 13/35` (used in `Sturm50`). -/
theorem witness_13_35 :
    ∃ x s : ℝ, x ∈ DyadicOver 35 ∧ s ∈ DyadicOver 35 ∧
      0 < s ∧ s < boldStake ((13 : ℝ) / 35) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 35) w) x s :=
  ⟨((1 : ℝ) / 2), ((12 : ℝ) / 35),
    ⟨1, 35, by push_cast; norm_num⟩,
    ⟨1, 24, by push_cast; norm_num⟩,
    by norm_num, stake_13_35_lt_boldStake, fun _ hw => boldValue_13_35_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 13/35` (used in `Sturm50`). -/
theorem valid_witness_13_35 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((13 : ℝ) / 35) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 35) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((12 : ℝ) / 35), isValidStake_13_35,
    fun _ hw => boldValue_13_35_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

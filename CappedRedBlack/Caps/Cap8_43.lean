module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/43`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 23/86` and stake `s = 15/86` (bold stake `8/43`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 47 states `node i / 86`
(`86 = 2^1 · 43`). Each state's bold value is `poly i / D` with `D` of degree
44; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 36. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_43 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 23
  | 13 => 24
  | 14 => 26
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 39
  | 22 => 40
  | 23 => 42
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 50
  | 28 => 52
  | 29 => 54
  | 30 => 55
  | 31 => 56
  | 32 => 58
  | 33 => 60
  | 34 => 62
  | 35 => 64
  | 36 => 66
  | 37 => 68
  | 38 => 70
  | 39 => 71
  | 40 => 72
  | 41 => 74
  | 42 => 76
  | 43 => 78
  | 44 => 80
  | 45 => 82
  | 46 => 84
  | 47 => 0
  | 48 => 86
  | _ => 0

noncomputable def winIdx8_43 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 10
  | 6 => 13
  | 7 => 15
  | 8 => 17
  | 9 => 18
  | 10 => 19
  | 11 => 20
  | 12 => 21
  | 13 => 22
  | 14 => 23
  | 15 => 24
  | 16 => 25
  | 17 => 26
  | 18 => 27
  | 19 => 28
  | 20 => 29
  | 21 => 30
  | 22 => 31
  | 23 => 32
  | 24 => 33
  | 25 => 34
  | 26 => 35
  | 27 => 36
  | 28 => 37
  | 29 => 38
  | 30 => 39
  | 31 => 40
  | 32 => 41
  | 33 => 42
  | 34 => 43
  | 35 => 44
  | 36 => 45
  | 37 => 46
  | 38 => 48
  | 39 => 48
  | 40 => 48
  | 41 => 48
  | 42 => 48
  | 43 => 48
  | 44 => 48
  | 45 => 48
  | 46 => 48
  | _ => 47

noncomputable def loseIdx8_43 : ℕ → ℕ
  | 0 => 47
  | 1 => 47
  | 2 => 47
  | 3 => 47
  | 4 => 47
  | 5 => 47
  | 6 => 47
  | 7 => 47
  | 8 => 47
  | 9 => 0
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | 13 => 4
  | 14 => 5
  | 15 => 6
  | 16 => 7
  | 17 => 8
  | 18 => 9
  | 19 => 10
  | 20 => 11
  | 21 => 12
  | 22 => 13
  | 23 => 14
  | 24 => 15
  | 25 => 16
  | 26 => 17
  | 27 => 18
  | 28 => 19
  | 29 => 20
  | 30 => 21
  | 31 => 22
  | 32 => 23
  | 33 => 24
  | 34 => 25
  | 35 => 26
  | 36 => 27
  | 37 => 28
  | 38 => 29
  | 39 => 31
  | 40 => 32
  | 41 => 34
  | 42 => 36
  | 43 => 38
  | 44 => 41
  | 45 => 43
  | 46 => 45
  | _ => 47

noncomputable def dist8_43 : ℕ → ℕ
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
  | 16 => 2
  | 17 => 2
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 2
  | 37 => 2
  | 38 => 1
  | 39 => 1
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | _ => 0

/-- Common denominator `D` (degree 44) of every orbit value. -/
noncomputable def polyD8_43 : List ℤ := [.ofNat 1, .negSucc 21, .ofNat 240, .negSucc 1719, .ofNat 9065, .negSucc 37317, .ofNat 124525, .negSucc 345199, .ofNat 808755, .negSucc 1621171, .ofNat 2805001, .negSucc 4214966, .ofNat 5522178, .negSucc 6319965, .ofNat 6318790, .negSucc 5509467, .ofNat 4172189, .negSucc 2714457, .ofNat 1451936, .negSucc 486822, .negSucc 248298, .ofNat 847611, .negSucc 1317848, .ofNat 1566856, .negSucc 1473697, .ofNat 977476, .negSucc 143631, .negSucc 811263, .ofNat 1562716, .negSucc 1807417, .ofNat 1431654, .negSucc 602707, .negSucc 309457, .ofNat 943823, .negSucc 1139904, .ofNat 975424, .negSucc 652989, .ofNat 352089, .negSucc 153678, .ofNat 53838, .negSucc 14831, .ofNat 3101, .negSucc 462, .ofNat 44, .negSucc 1]

/-- Stripped excess numerator core `R` (degree 36). -/
noncomputable def polyR8_43 : List ℤ := [.ofNat 1, .negSucc 20, .ofNat 217, .negSucc 1463, .ofNat 7222, .negSucc 27661, .ofNat 85282, .negSucc 216475, .ofNat 458673, .negSucc 816375, .ofNat 1218212, .negSucc 1500922, .ofNat 1457414, .negSucc 946274, .ofNat 2820, .ofNat 1128887, .negSucc 2078541, .ofNat 2506990, .negSucc 2256785, .ofNat 1426981, .negSucc 340639, .negSucc 589714, .ofNat 1049811, .negSucc 969231, .ofNat 530787, .negSucc 33360, .negSucc 291602, .ofNat 380359, .negSucc 306992, .ofNat 184177, .negSucc 85850, .ofNat 31268, .negSucc 8764, .ofNat 1827, .negSucc 265, .ofNat 24, .negSucc 0]

noncomputable def bernR8_43 : List ℕ := [4206735, 178869096, 3720753792, 50451718488, 501290745072, 3889815276160, 24530796259520, 129187699832960, 579321962846464, 2244459853422080, 7596441280609280, 22654225456904192, 59930706913128448, 141382465023574016, 298647909851086848, 566612016211853312, 967725014502735872, 1490081291191320576, 2070204449116651520, 2595567017741254656, 2935347658312646656, 2990921814586163200, 2740823433846718464, 2253073888193806336, 1655810707301597184, 1083139223885709312, 627167374302248960, 319200251451801600, 141536687548268544, 54059501371785216, 17525044968161280, 4727869934665728, 1032793605799936, 175509543583744, 21766894256128, 1752346656768, 68719476736]

noncomputable def bernD8_43 : List ℕ := [5219988354, 229679487576, 5006210616636, 71993794377960, 767646457254656, 6466448329836992, 44778103375799232, 261890817651674240, 1319179679099028992, 5807219410310602752, 22594904308939842560, 78394554232596789248, 244272385279785951232, 687481747652432199680, 1755749797485772963840, 4084286614223542484992, 8680529394883068952576, 16897104556494925332480, 30181835663008082165760, 49542275161503446335488, 74808526059867211825152, 103980379511471481028608, 133075755050732747751424, 156806093012694363799552, 170043995553423505227776, 169573743705396359462912, 155331764404423623704576, 130497648537153627488256, 100354902157328105078784, 70472039434100492206080, 45056243453365332213760, 26133803218268395143168, 13692803205730492481536, 6447237737939619282944, 2710955081249287307264, 1010215311132611051520, 330478475962075840512, 93789861924118200320, 22742424128122257408, 4617848781101072384, 763704283978792960, 98797716825440256, 9376635161673728, 580542139465728, 17592186044416]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_43_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 36, .ofNat 337, .negSucc 1992, .ofNat 8526, .negSucc 27847, .ofNat 71383, .negSucc 144759, .ofNat 228310, .negSucc 258305, .ofNat 130962, .ofNat 257527, .negSucc 950208, .ofNat 1883096, .negSucc 2877460, .ofNat 3671674, .negSucc 3989176, .ofNat 3640607, .negSucc 2630563, .ofNat 1201653, .ofNat 237668, .negSucc 1279676, .ofNat 1688918, .negSucc 1487216, .ofNat 913433, .negSucc 285669, .negSucc 154979, .ofNat 330972, .negSucc 307059, .ofNat 200635, .negSucc 100338, .ofNat 39072, .negSucc 11734, .ofNat 2638, .negSucc 418, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 36, .ofNat 337, .negSucc 1992, .ofNat 8526, .negSucc 27847, .ofNat 71383, .negSucc 144759, .ofNat 228310, .negSucc 258305, .ofNat 130962, .ofNat 257527, .negSucc 950208, .ofNat 1883096, .negSucc 2877460, .ofNat 3671674, .negSucc 3989176, .ofNat 3640607, .negSucc 2630563, .ofNat 1201653, .ofNat 237668, .negSucc 1279676, .ofNat 1688918, .negSucc 1487216, .ofNat 913433, .negSucc 285669, .negSucc 154979, .ofNat 330972, .negSucc 307059, .ofNat 200635, .negSucc 100338, .ofNat 39072, .negSucc 11734, .ofNat 2638, .negSucc 418, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 182, .negSucc 1162, .ofNat 5549, .negSucc 20990, .ofNat 65254, .negSucc 170405, .ofNat 378523, .negSucc 718646, .ofNat 1162774, .negSucc 1582129, .ofNat 1750300, .negSucc 1432797, .ofNat 541468, .ofNat 746615, .negSucc 2016790, .ofNat 2803349, .negSucc 2817070, .ofNat 2065617, .negSucc 818080, .negSucc 519547, .ofNat 1536159, .negSucc 1933662, .ofNat 1633737, .negSucc 826911, .negSucc 106054, .ofNat 790024, .negSucc 1043451, .ofNat 925757, .negSucc 632292, .ofNat 345263, .negSucc 151959, .ofNat 53527, .negSucc 14795, .ofNat 3099, .negSucc 462, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 117, .negSucc 467, .ofNat 689, .ofNat 3885, .negSucc 33683, .ofNat 146577, .negSucc 458660, .ofNat 1131221, .negSucc 2286173, .ofNat 3857021, .negSucc 5466472, .ofNat 6467449, .negSucc 6208676, .ofNat 4412877, .negSucc 1427325, .negSucc 1846683, .ofNat 4337711, .negSucc 5290203, .ofNat 4581525, .negSucc 2712792, .ofNat 516888, .ofNat 1224888, .negSucc 2061051, .ofNat 1955939, .negSucc 1207764, .ofNat 267372, .ofNat 468106, .negSucc 804754, .ofNat 777872, .negSucc 557470, .ofNat 314989, .negSucc 142409, .ofNat 51264, .negSucc 14416, .ofNat 3059, .negSucc 460, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 36, .ofNat 337, .negSucc 1992, .ofNat 8526, .negSucc 27847, .ofNat 71383, .negSucc 144759, .ofNat 228310, .negSucc 258305, .ofNat 130962, .ofNat 257527, .negSucc 950208, .ofNat 1883096, .negSucc 2877460, .ofNat 3671674, .negSucc 3989176, .ofNat 3640607, .negSucc 2630563, .ofNat 1201653, .ofNat 237668, .negSucc 1279676, .ofNat 1688918, .negSucc 1487216, .ofNat 913433, .negSucc 285669, .negSucc 154979, .ofNat 330972, .negSucc 307059, .ofNat 200635, .negSucc 100338, .ofNat 39072, .negSucc 11734, .ofNat 2638, .negSucc 418, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 80, .ofNat 815, .negSucc 5389, .ofNat 26199, .negSucc 99302, .ofNat 304206, .negSucc 770769, .ofNat 1639776, .negSucc 2956312, .ofNat 4534423, .negSucc 5902195, .ofNat 6433468, .negSucc 5650083, .ofNat 3521672, .negSucc 556371, .negSucc 2382433, .ofNat 4416431, .negSucc 4975027, .ofNat 3991035, .negSucc 1923768, .negSucc 415339, .ofNat 2200620, .negSucc 2942134, .ofNat 2648085, .negSucc 1717237, .ofNat 666160, .ofNat 121802, .negSucc 505438, .ofNat 549442, .negSucc 412682, .ofNat 240785, .negSucc 112209, .ofNat 41718, .negSucc 12153, .ofNat 2680, .negSucc 420, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 182, .negSucc 1162, .ofNat 5549, .negSucc 20990, .ofNat 65254, .negSucc 170405, .ofNat 378523, .negSucc 718646, .ofNat 1162774, .negSucc 1582129, .ofNat 1750300, .negSucc 1432797, .ofNat 541468, .ofNat 746615, .negSucc 2016790, .ofNat 2803349, .negSucc 2817070, .ofNat 2065617, .negSucc 818080, .negSucc 519547, .ofNat 1536159, .negSucc 1933662, .ofNat 1633737, .negSucc 826911, .negSucc 106054, .ofNat 790024, .negSucc 1043451, .ofNat 925757, .negSucc 632292, .ofNat 345263, .negSucc 151959, .ofNat 53527, .negSucc 14795, .ofNat 3099, .negSucc 462, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 117, .negSucc 467, .ofNat 689, .ofNat 3885, .negSucc 33683, .ofNat 146577, .negSucc 458660, .ofNat 1131221, .negSucc 2286173, .ofNat 3857021, .negSucc 5466472, .ofNat 6467449, .negSucc 6208676, .ofNat 4412877, .negSucc 1427325, .negSucc 1846683, .ofNat 4337711, .negSucc 5290203, .ofNat 4581525, .negSucc 2712792, .ofNat 516888, .ofNat 1224888, .negSucc 2061051, .ofNat 1955939, .negSucc 1207764, .ofNat 267372, .ofNat 468106, .negSucc 804754, .ofNat 777872, .negSucc 557470, .ofNat 314989, .negSucc 142409, .ofNat 51264, .negSucc 14416, .ofNat 3059, .negSucc 460, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 36, .ofNat 337, .negSucc 1992, .ofNat 8526, .negSucc 27847, .ofNat 71383, .negSucc 144759, .ofNat 228310, .negSucc 258305, .ofNat 130962, .ofNat 257527, .negSucc 950208, .ofNat 1883096, .negSucc 2877460, .ofNat 3671674, .negSucc 3989176, .ofNat 3640607, .negSucc 2630563, .ofNat 1201653, .ofNat 237668, .negSucc 1279676, .ofNat 1688918, .negSucc 1487216, .ofNat 913433, .negSucc 285669, .negSucc 154979, .ofNat 330972, .negSucc 307059, .ofNat 200635, .negSucc 100338, .ofNat 39072, .negSucc 11734, .ofNat 2638, .negSucc 418, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 58, .ofNat 575, .negSucc 3670, .ofNat 17157, .negSucc 62242, .ofNat 181561, .negSucc 435557, .ofNat 872185, .negSucc 1471923, .ofNat 2105758, .negSucc 2562013, .ofNat 2658453, .negSucc 2375164, .ofNat 1903195, .negSucc 1558968, .ofNat 1615089, .negSucc 2145872, .ofNat 2960477, .negSucc 3656032, .ofNat 3791504, .negSucc 3123523, .ofNat 1771518, .negSucc 185244, .negSucc 1085210, .ofNat 1671237, .negSucc 1542826, .ofNat 964147, .negSucc 305151, .negSucc 158190, .ofNat 340763, .negSucc 314385, .ofNat 204057, .negSucc 101437, .ofNat 39311, .negSucc 11766, .ofNat 2640, .negSucc 418, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 80, .ofNat 815, .negSucc 5389, .ofNat 26199, .negSucc 99302, .ofNat 304206, .negSucc 770769, .ofNat 1639776, .negSucc 2956312, .ofNat 4534423, .negSucc 5902195, .ofNat 6433468, .negSucc 5650083, .ofNat 3521672, .negSucc 556371, .negSucc 2382433, .ofNat 4416431, .negSucc 4975027, .ofNat 3991035, .negSucc 1923768, .negSucc 415339, .ofNat 2200620, .negSucc 2942134, .ofNat 2648085, .negSucc 1717237, .ofNat 666160, .ofNat 121802, .negSucc 505438, .ofNat 549442, .negSucc 412682, .ofNat 240785, .negSucc 112209, .ofNat 41718, .negSucc 12153, .ofNat 2680, .negSucc 420, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 180, .negSucc 1123, .ofNat 5177, .negSucc 18698, .ofNat 55096, .negSucc 136291, .ofNat 289669, .negSucc 539335, .ofNat 893376, .negSucc 1328212, .ofNat 1769313, .negSucc 2075172, .ofNat 2051297, .negSucc 1525811, .ofNat 475228, .ofNat 882660, .negSucc 2129084, .ofNat 2828796, .negSucc 2742990, .ofNat 1926432, .negSucc 669825, .negSucc 631822, .ofNat 1597237, .negSucc 1953774, .ofNat 1630733, .negSucc 812760, .negSucc 126330, .ofNat 812941, .negSucc 1064373, .ofNat 940824, .negSucc 640696, .ofNat 348821, .negSucc 153066, .ofNat 53766, .negSucc 14827, .ofNat 3101, .negSucc 462, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 180, .negSucc 1119, .ofNat 5091, .negSucc 17785, .ofNat 48753, .negSucc 104019, .ofNat 162049, .negSucc 132778, .negSucc 174107, .ofNat 1016063, .negSucc 2573803, .ofNat 4733643, .negSucc 6948128, .ofNat 8351694, .negSucc 8154964, .ofNat 6103401, .negSucc 2690213, .negSucc 1025633, .ofNat 3877024, .negSucc 5064591, .ofNat 4444489, .negSucc 2539265, .ofNat 280884, .ofNat 1408766, .negSucc 2005267, .ofNat 1543720, .negSucc 491616, .negSucc 560750, .ofNat 1198781, .negSucc 1318852, .ofNat 1070584, .negSucc 692293, .ofNat 364650, .negSucc 156704, .ofNat 54358, .negSucc 14888, .ofNat 3104, .negSucc 462, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 182, .negSucc 1162, .ofNat 5549, .negSucc 20990, .ofNat 65254, .negSucc 170405, .ofNat 378523, .negSucc 718646, .ofNat 1162774, .negSucc 1582129, .ofNat 1750300, .negSucc 1432797, .ofNat 541468, .ofNat 746615, .negSucc 2016790, .ofNat 2803349, .negSucc 2817070, .ofNat 2065617, .negSucc 818080, .negSucc 519547, .ofNat 1536159, .negSucc 1933662, .ofNat 1633737, .negSucc 826911, .negSucc 106054, .ofNat 790024, .negSucc 1043451, .ofNat 925757, .negSucc 632292, .ofNat 345263, .negSucc 151959, .ofNat 53527, .negSucc 14795, .ofNat 3099, .negSucc 462, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 162, .negSucc 968, .ofNat 4347, .negSucc 15720, .ofNat 48216, .negSucc 129905, .ofNat 313461, .negSucc 679865, .ofNat 1314786, .negSucc 2234893, .ofNat 3279226, .negSucc 4050421, .ofNat 4018038, .negSucc 2800745, .ofNat 468940, .ofNat 2368866, .negSucc 4795401, .ofNat 5991979, .negSucc 5579630, .ofNat 3743215, .negSucc 1133985, .negSucc 1385675, .ofNat 3070253, .negSucc 3567347, .ofNat 3007559, .negSucc 1864244, .ofNat 681733, .ofNat 162688, .negSucc 552825, .ofNat 581914, .negSucc 428767, .ofNat 246730, .negSucc 113822, .ofNat 42023, .negSucc 12189, .ofNat 2682, .negSucc 420, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 117, .negSucc 467, .ofNat 689, .ofNat 3885, .negSucc 33683, .ofNat 146577, .negSucc 458660, .ofNat 1131221, .negSucc 2286173, .ofNat 3857021, .negSucc 5466472, .ofNat 6467449, .negSucc 6208676, .ofNat 4412877, .negSucc 1427325, .negSucc 1846683, .ofNat 4337711, .negSucc 5290203, .ofNat 4581525, .negSucc 2712792, .ofNat 516888, .ofNat 1224888, .negSucc 2061051, .ofNat 1955939, .negSucc 1207764, .ofNat 267372, .ofNat 468106, .negSucc 804754, .ofNat 777872, .negSucc 557470, .ofNat 314989, .negSucc 142409, .ofNat 51264, .negSucc 14416, .ofNat 3059, .negSucc 460, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 38, .ofNat 380, .negSucc 2450, .ofNat 11732, .negSucc 44374, .ofNat 138090, .negSucc 363752, .ofNat 828328, .negSucc 1655838, .ofNat 2935413, .negSucc 4637407, .ofNat 6523857, .negSucc 8113220, .ofNat 8773489, .negSucc 7969423, .ofNat 5575937, .negSucc 2068473, .negSucc 1576945, .ofNat 4273038, .negSucc 5298378, .ofNat 4590361, .negSucc 2702954, .ofNat 493592, .ofNat 1255378, .negSucc 2095864, .ofNat 1989540, .negSucc 1230822, .ofNat 273479, .ofNat 476836, .negSucc 819817, .ofNat 791116, .negSucc 565468, .ofNat 318489, .negSucc 143512, .ofNat 51503, .negSucc 14448, .ofNat 3061, .negSucc 460, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 36, .ofNat 337, .negSucc 1992, .ofNat 8526, .negSucc 27847, .ofNat 71383, .negSucc 144759, .ofNat 228310, .negSucc 258305, .ofNat 130962, .ofNat 257527, .negSucc 950208, .ofNat 1883096, .negSucc 2877460, .ofNat 3671674, .negSucc 3989176, .ofNat 3640607, .negSucc 2630563, .ofNat 1201653, .ofNat 237668, .negSucc 1279676, .ofNat 1688918, .negSucc 1487216, .ofNat 913433, .negSucc 285669, .negSucc 154979, .ofNat 330972, .negSucc 307059, .ofNat 200635, .negSucc 100338, .ofNat 39072, .negSucc 11734, .ofNat 2638, .negSucc 418, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 58, .ofNat 575, .negSucc 3672, .ofNat 17196, .negSucc 62616, .ofNat 183891, .negSucc 446076, .ofNat 908559, .negSucc 1571154, .ofNat 2321901, .negSucc 2935083, .ofNat 3145069, .negSucc 2764432, .ofNat 1776630, .negSucc 351232, .negSucc 1218215, .ofNat 2614684, .negSucc 3588657, .ofNat 4004818, .negSucc 3838279, .ofNat 3147647, .negSucc 2060698, .ofNat 778740, .ofNat 432134, .negSucc 1297357, .ofNat 1633308, .negSucc 1436502, .ofNat 893951, .negSucc 288880, .negSucc 145188, .ofNat 323646, .negSucc 303637, .ofNat 199536, .negSucc 100099, .ofNat 39040, .negSucc 11732, .ofNat 2638, .negSucc 418, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 80, .ofNat 813, .negSucc 5350, .ofNat 25825, .negSucc 96972, .ofNat 293687, .negSucc 734395, .ofNat 1540545, .negSucc 2740169, .ofNat 4161353, .negSucc 5415579, .ofNat 6044200, .negSucc 5776648, .ofNat 4729408, .negSucc 3389676, .ofNat 2378123, .negSucc 2132703, .ofNat 2685823, .negSucc 3638748, .ofNat 4347402, .negSucc 4247556, .ofNat 3164605, .negSucc 1424789, .negSucc 320509, .ofNat 1458897, .negSucc 1734489, .ofNat 1320905, .negSucc 636128, .ofNat 63490, .ofNat 225349, .negSucc 266909, .ofNat 188764, .negSucc 97692, .ofNat 38653, .negSucc 11692, .ofNat 2636, .negSucc 418, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 179, .negSucc 1103, .ofNat 4976, .negSucc 17353, .ofNat 48384, .negSucc 109751, .ofNat 203424, .negSucc 303675, .ofNat 344447, .negSucc 231042, .negSucc 112107, .ofNat 669731, .negSucc 1281132, .ofNat 1657286, .negSucc 1499037, .ofNat 677513, .ofNat 634321, .negSucc 1991343, .ofNat 2877429, .negSucc 2956255, .ofNat 2213872, .negSucc 930355, .negSucc 458469, .ofNat 1516047, .negSucc 1936666, .ofNat 1647888, .negSucc 847187, .negSucc 83137, .ofNat 769102, .negSucc 1028384, .ofNat 917353, .negSucc 628734, .ofNat 344156, .negSucc 151720, .ofNat 53495, .negSucc 14793, .ofNat 3099, .negSucc 462, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 179, .negSucc 1102, .ofNat 4958, .negSucc 17200, .ofNat 47596, .negSucc 107215, .ofNat 199618, .negSucc 313039, .ofNat 431130, .negSucc 573818, .ofNat 843591, .negSucc 1409551, .ofNat 2375365, .negSucc 3582227, .ofNat 4521161, .negSucc 4518152, .ofNat 3149989, .negSucc 606275, .negSucc 2307370, .ofNat 4563323, .negSucc 5427239, .ofNat 4755052, .negSucc 2948796, .ofNat 700766, .ofNat 1280672, .negSucc 2473270, .ofNat 2672087, .negSucc 2035887, .ofNat 998047, .negSucc 45991, .negSucc 512042, .ofNat 643049, .negSucc 507809, .ofNat 300694, .negSucc 139315, .ofNat 50792, .negSucc 14371, .ofNat 3057, .negSucc 460, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 180, .negSucc 1123, .ofNat 5175, .negSucc 18660, .ofNat 54735, .negSucc 134031, .ofNat 279292, .negSucc 502503, .ofNat 789704, .negSucc 1095513, .ofNat 1361032, .negSucc 1559362, .ofNat 1749204, .negSucc 2086689, .ofNat 2743766, .negSucc 3745785, .ofNat 4843780, .negSucc 5564166, .ofNat 5453090, .negSucc 4351764, .ofNat 2500144, .negSucc 416317, .negSucc 1334857, .ofNat 2349223, .negSucc 2506704, .ofNat 1989127, .negSucc 1174141, .ofNat 439805, .ofNat 5739, .negSucc 162431, .ofNat 149014, .negSucc 85883, .ofNat 36011, .negSucc 11273, .ofNat 2594, .negSucc 416, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 158, .negSucc 883, .ofNat 3451, .negSucc 9515, .ofNat 16627, .negSucc 4403, .negSucc 90047, .ofNat 395110, .negSucc 1095759, .ofNat 2361195, .negSucc 4211509, .ofNat 6386197, .negSucc 8317625, .ofNat 9282806, .negSucc 8702815, .ofNat 6446910, .negSucc 2969339, .negSucc 806885, .ofNat 3811828, .negSucc 5222847, .ofNat 4780818, .negSucc 2894104, .ofNat 454293, .ofNat 1575407, .negSucc 2582660, .ofNat 2501078, .negSucc 1701664, .ofNat 707046, .ofNat 74415, .negSucc 472966, .ofNat 533357, .negSucc 406737, .ofNat 239172, .negSucc 111904, .ofNat 41682, .negSucc 12151, .ofNat 2680, .negSucc 420, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 137, .negSucc 668, .ofNat 2034, .negSucc 2826, .negSucc 7143, .ofNat 60332, .negSucc 223000, .ofNat 582292, .negSucc 1189003, .ofNat 1975600, .negSucc 2721568, .ofNat 3135019, .negSucc 3025578, .ofNat 2438611, .negSucc 1632472, .ofNat 916722, .negSucc 482428, .ofNat 330216, .negSucc 301162, .ofNat 170905, .ofNat 218355, .negSucc 830818, .ofNat 1408770, .negSucc 1611460, .ofNat 1252884, .negSucc 453484, .negSucc 427972, .ofNat 1028721, .negSucc 1191336, .ofNat 1000579, .negSucc 662566, .ofNat 354813, .negSucc 154222, .ofNat 53906, .negSucc 14835, .ofNat 3101, .negSucc 462, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 39, .ofNat 397, .negSucc 2583, .ofNat 12317, .negSucc 45531, .ofNat 134894, .negSucc 326183, .ofNat 648067, .negSucc 1050600, .ofNat 1345531, .negSucc 1220012, .ofNat 380662, .ofNat 1210273, .negSucc 3160432, .ofNat 4706702, .negSucc 5045616, .ofNat 3771729, .negSucc 1157587, .negSucc 1911356, .ofNat 4329536, .negSucc 5281367, .ofNat 4591363, .negSucc 2736088, .ofNat 547378, .ofNat 1190075, .negSucc 2027450, .ofNat 1932881, .negSucc 1201657, .ofNat 276102, .ofNat 453043, .negSucc 791510, .ofNat 769874, .negSucc 553970, .ofNat 313886, .negSucc 142170, .ofNat 51232, .negSucc 14414, .ofNat 3059, .negSucc 460, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 38, .ofNat 376, .negSucc 2366, .ofNat 10856, .negSucc 38366, .ofNat 107757, .negSucc 243990, .ofNat 444453, .negSucc 631375, .ofNat 617578, .negSucc 131740, .negSucc 1076773, .ofNat 3090832, .negSucc 5710765, .ofNat 8432231, .negSucc 10538311, .ofNat 11301458, .negSucc 10260347, .ofNat 7472824, .negSucc 3594548, .negSucc 315691, .ofNat 3206263, .negSucc 4455811, .ofNat 4089568, .negSucc 2686319, .ofNat 1044123, .ofNat 200282, .negSucc 793011, .ofNat 838667, .negSucc 608033, .ofNat 340046, .negSucc 151145, .ofNat 53445, .negSucc 14791, .ofNat 3099, .negSucc 462, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 61, .ofNat 637, .negSucc 4306, .ofNat 21442, .negSucc 83444, .ofNat 263291, .negSucc 689880, .ofNat 1525678, .negSucc 2878897, .ofNat 4666010, .negSucc 6512765, .ofNat 7812841, .negSucc 7984899, .ofNat 6810248, .negSucc 4629592, .ofNat 2243948, .negSucc 559373, .ofNat 172304, .negSucc 1101531, .ofNat 2778230, .negSucc 4299889, .ofNat 4854329, .negSucc 4116301, .ofNat 2388897, .negSucc 397391, .negSucc 1123139, .ofNat 1777561, .negSucc 1613022, .ofNat 980418, .negSucc 292149, .negSucc 175307, .ofNat 351511, .negSucc 318906, .ofNat 205395, .negSucc 101708, .ofNat 39345, .negSucc 11768, .ofNat 2640, .negSucc 418, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 84, .ofNat 898, .negSucc 6246, .ofNat 32030, .negSucc 128561, .ofNat 419189, .negSucc 1137904, .ofNat 2615521, .negSucc 5150715, .ofNat 8757442, .negSucc 12906315, .ofNat 16480819, .negSucc 18112312, .ofNat 16812960, .negSucc 12561432, .ofNat 6456167, .negSucc 306641, .negSucc 4113041, .ofNat 5752710, .negSucc 4618660, .ofNat 1667247, .ofNat 1656176, .negSucc 4040749, .ofNat 4822245, .negSucc 4131322, .ofNat 2630833, .negSucc 1062492, .negSucc 91770, .ofNat 690731, .negSucc 829531, .ofNat 695215, .negSucc 464703, .ofNat 255302, .negSucc 115274, .ofNat 42179, .negSucc 12197, .ofNat 2682, .negSucc 420, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 199, .negSucc 1302, .ofNat 6280, .negSucc 23654, .ofNat 72260, .negSucc 183546, .ofNat 394812, .negSucc 729636, .ofNat 1173452, .negSucc 1663754, .ofNat 2109481, .negSucc 2427794, .ofNat 2563353, .negSucc 2469183, .ofNat 2078071, .negSucc 1323526, .ofNat 226889, .ofNat 1020401, .negSucc 2080451, .ofNat 2615531, .negSucc 2455550, .ofNat 1665902, .negSucc 496472, .negSucc 713012, .ofNat 1614345, .negSucc 1936619, .ofNat 1596306, .negSucc 769567, .negSucc 170169, .ofNat 848930, .negSucc 1087844, .ofNat 952786, .negSucc 645361, .ofNat 350167, .negSucc 153337, .ofNat 53800, .negSucc 14829, .ofNat 3101, .negSucc 462, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 199, .negSucc 1301, .ofNat 6258, .negSucc 23411, .ofNat 70473, .negSucc 173754, .ofNat 352391, .negSucc 579108, .ofNat 725958, .negSucc 532489, .negSucc 346579, .ofNat 2180315, .negSucc 4932081, .ofNat 8099544, .negSucc 10778661, .ofNat 11988506, .negSucc 11108376, .ofNat 8187339, .negSucc 3971950, .negSucc 339334, .ofNat 3514376, .negSucc 4754028, .ofNat 4034958, .negSucc 2119383, .ofNat 152790, .ofNat 940763, .negSucc 876900, .negSucc 550, .ofNat 1067181, .negSucc 1805523, .ofNat 2005591, .negSucc 1746387, .ofNat 1255068, .negSucc 756249, .ofNat 382039, .negSucc 160270, .ofNat 54875, .negSucc 14935, .ofNat 3106, .negSucc 462, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 200, .negSucc 1324, .ofNat 6520, .negSucc 25372, .ofNat 81275, .negSucc 220276, .ofNat 514952, .negSucc 1051432, .ofNat 1886874, .negSucc 2976934, .ofNat 4105936, .negSucc 4891792, .ofNat 4932302, .negSucc 4060955, .ofNat 2538619, .negSucc 982379, .ofNat 23640, .ofNat 56253, .ofNat 570402, .negSucc 1468066, .ofNat 2201611, .negSucc 2472024, .ofNat 2134964, .negSucc 1218176, .negSucc 46055, .ofNat 1268270, .negSucc 2070220, .ofNat 2273281, .negSucc 1963469, .ofNat 1395618, .negSucc 828541, .ofNat 411339, .negSucc 169475, .ofNat 57049, .negSucc 15300, .ofNat 3145, .negSucc 464, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 177, .negSucc 1063, .ofNat 4582, .negSucc 14831, .ofNat 36695, .negSucc 68340, .ofNat 88074, .negSucc 48256, .negSucc 102432, .ofNat 366543, .negSucc 661829, .ofNat 872077, .negSucc 987977, .ofNat 1214346, .negSucc 1884031, .ofNat 3177224, .negSucc 4869265, .ofNat 6357382, .negSucc 6975552, .ofNat 6348762, .negSucc 4542027, .ofNat 1983096, .ofNat 705983, .negSucc 2880521, .ofNat 4054940, .negSucc 4073828, .ofNat 3170139, .negSucc 1838931, .ofNat 593460, .ofNat 242547, .negSucc 601382, .ofNat 603944, .negSucc 436325, .ofNat 248648, .negSucc 114163, .ofNat 42061, .negSucc 12191, .ofNat 2682, .negSucc 420, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 154, .negSucc 801, .ofNat 2619, .negSucc 3983, .negSucc 10339, .ofNat 97901, .negSucc 403261, .ofNat 1187530, .negSucc 2778885, .ofNat 5392995, .negSucc 8864763, .ofNat 12458513, .negSucc 14959500, .ofNat 15114737, .negSucc 12254026, .ofNat 6756925, .negSucc 63070, .negSucc 5854178, .ofNat 9326752, .negSucc 9700823, .ofNat 7512673, .negSucc 4060499, .ofNat 700770, .ofNat 1674479, .negSucc 2764106, .ofNat 2710219, .negSucc 1903109, .ofNat 827987, .ofNat 81524, .negSucc 582047, .ofNat 672776, .negSucc 517646, .ofNat 303176, .negSucc 139767, .ofNat 50845, .negSucc 14374, .ofNat 3057, .negSucc 460, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 438, .negSucc 3002, .ofNat 15148, .negSucc 59714, .ofNat 191001, .negSucc 508648, .ofNat 1149910, .negSucc 2242681, .ofNat 3829698, .negSucc 5811264, .ofNat 7953483, .negSucc 9950991, .ofNat 11476645, .negSucc 12180007, .ofNat 11697296, .negSucc 9773631, .ofNat 6486823, .negSucc 2402884, .negSucc 1520447, .ofNat 4290049, .negSucc 5297376, .ofNat 4557227, .negSucc 2649168, .ofNat 428289, .ofNat 1323792, .negSucc 2152523, .ofNat 2018705, .negSucc 1228199, .ofNat 249686, .ofNat 505143, .negSucc 841059, .ofNat 802614, .negSucc 570071, .ofNat 319831, .negSucc 143783, .ofNat 51537, .negSucc 14450, .ofNat 3061, .negSucc 460, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 40, .ofNat 415, .negSucc 2740, .ofNat 13186, .negSucc 48885, .ofNat 144131, .negSucc 343221, .ofNat 660596, .negSucc 1004445, .ofNat 1104194, .negSucc 521008, .negSucc 1203338, .ofNat 4298568, .negSucc 8544070, .ofNat 13192788, .negSucc 17087446, .ofNat 18962309, .negSucc 17890131, .ofNat 13743995, .negSucc 7426765, .ofNat 648293, .ofNat 4723608, .negSucc 7424406, .ofNat 7265703, .negSucc 5086969, .ofNat 2243226, .ofNat 69592, .negSucc 1278963, .ofNat 1476699, .negSucc 1115728, .ofNat 641020, .negSucc 290556, .ofNat 104252, .negSucc 29164, .ofNat 6156, .negSucc 923, .ofNat 88, .negSucc 3]
noncomputable def poly8_43_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 699, .negSucc 4940, .ofNat 25690, .negSucc 104313, .ofNat 343104, .negSucc 936388, .ofNat 2155646, .negSucc 4233533, .ofNat 7145724, .negSucc 10405821, .ofNat 13069826, .negSucc 14065052, .ofNat 12719750, .negSucc 9170655, .ofNat 4371811, .ofNat 307609, .negSucc 3660595, .ofNat 5101810, .negSucc 4815245, .ofNat 3543208, .negSucc 2131597, .ofNat 1092044, .negSucc 450541, .negSucc 50785, .ofNat 606352, .negSucc 1153104, .ofNat 1456788, .negSucc 1350035, .ofNat 890682, .negSucc 318999, .negSucc 117323, .ofNat 308377, .negSucc 297778, .ofNat 197927, .negSucc 99794, .ofNat 39004, .negSucc 11730, .ofNat 2638, .negSucc 418, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 88, .ofNat 983, .negSucc 7140, .ofNat 38194, .negSucc 159737, .ofNat 541987, .negSucc 1528564, .ofNat 3643604, .negSucc 7425656, .ofNat 13038157, .negSucc 19807838, .ofNat 26057752, .negSucc 29572092, .ofNat 28633809, .negSucc 23067489, .ofNat 14575252, .negSucc 6074441, .ofNat 397785, .ofNat 934183, .ofNat 1705911, .negSucc 6318903, .ofNat 10251135, .negSucc 11452911, .ofNat 9411640, .negSucc 5235602, .ofNat 851426, .ofNat 2130894, .negSucc 3147165, .ofNat 2647765, .negSucc 1529150, .ofNat 533356, .ofNat 27555, .negSucc 200371, .ofNat 171182, .negSucc 94166, .ofNat 38148, .negSucc 11646, .ofNat 2634, .negSucc 418, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 20, .ofNat 219, .negSucc 1500, .ofNat 7563, .negSucc 29734, .ofNat 94590, .negSucc 249284, .ofNat 552948, .negSucc 1042812, .ofNat 1680552, .negSucc 2311877, .ofNat 2684971, .negSucc 2546729, .ofNat 1781514, .negSucc 518319, .negSucc 860347, .ofNat 1832797, .negSucc 1949661, .ofNat 1063593, .ofNat 545213, .negSucc 2253241, .ofNat 3378134, .negSucc 3504225, .ofNat 2647755, .negSucc 1184898, .negSucc 360171, .ofNat 1516094, .negSucc 1988248, .ofNat 1725508, .negSucc 934219, .negSucc 3309, .ofNat 709642, .negSucc 992951, .ofNat 900726, .negSucc 622723, .ofNat 342539, .negSucc 151415, .ofNat 53459, .negSucc 14791, .ofNat 3099, .negSucc 462, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s39 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 20, .ofNat 219, .negSucc 1499, .ofNat 7540, .negSucc 29472, .ofNat 92632, .negSucc 238551, .ofNat 507203, .negSucc 885942, .ofNat 1238616, .negSucc 1276659, .ofNat 658369, .ofNat 762905, .negSucc 2678938, .ofNat 4314627, .negSucc 4821068, .ofNat 3885117, .negSucc 2069062, .ofNat 519197, .negSucc 215685, .ofNat 1361760, .negSucc 3356317, .ofNat 5236534, .negSucc 6147333, .ofNat 5584465, .negSucc 3496772, .ofNat 360857, .ofNat 2877042, .negSucc 5145908, .ofNat 5775156, .negSucc 4839458, .ofNat 3049630, .negSucc 1280336, .ofNat 99976, .ofNat 394609, .negSucc 426464, .ofNat 279739, .negSucc 135232, .ofNat 50228, .negSucc 14322, .ofNat 3055, .negSucc 460, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 20, .ofNat 220, .negSucc 1523, .ofNat 7824, .negSucc 31671, .ofNat 105111, .negSucc 293672, .ofNat 703719, .negSucc 1464756, .ofNat 2668670, .negSucc 4269142, .ofNat 5991154, .negSucc 7348338, .ofNat 7852697, .negSucc 7369522, .ofNat 6374513, .negSucc 5812835, .ofNat 6513192, .negSucc 8533312, .ofNat 10978349, .negSucc 12485323, .ofNat 12006466, .negSucc 9323933, .ofNat 5051426, .negSucc 299636, .negSucc 3730136, .ofNat 6124198, .negSucc 6566052, .ofNat 5436550, .negSucc 3577416, .ofNat 1829684, .negSucc 660370, .ofNat 99893, .ofNat 65422, .negSucc 64845, .ofNat 31984, .negSucc 10722, .ofNat 2546, .negSucc 414, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s41 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 19, .ofNat 196, .negSucc 1239, .ofNat 5624, .negSucc 19166, .ofNat 49662, .negSucc 94483, .ofNat 109105, .ofNat 37387, .negSucc 587590, .ofNat 1857413, .negSucc 4118784, .ofNat 7444782, .negSucc 11585684, .ofNat 15918169, .negSucc 19484463, .ofNat 21162846, .negSucc 20018991, .ofNat 15773632, .negSucc 9138006, .ofNat 1730048, .ofNat 4492648, .negSucc 8020569, .ofNat 8380906, .negSucc 6228919, .ofNat 2933826, .ofNat 84239, .negSucc 1913599, .ofNat 2363811, .negSucc 1815250, .ofNat 875178, .negSucc 54000, .negSucc 402379, .ofNat 503769, .negSucc 397261, .ofNat 236913, .negSucc 111525, .ofNat 41642, .negSucc 12149, .ofNat 2680, .negSucc 420, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s42 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 18, .ofNat 172, .negSucc 955, .ofNat 3425, .negSucc 6686, .negSucc 5478, .ofNat 102218, .negSucc 470737, .ofNat 1470863, .negSucc 3584178, .ofNat 7164291, .negSucc 12029367, .ofNat 17155682, .negSucc 20816088, .ofNat 21275335, .negSucc 17718216, .ofNat 10828009, .negSucc 2612265, .negSucc 4455027, .ofNat 8514107, .negSucc 9069444, .ofNat 7040605, .negSucc 4107949, .ofNat 1749944, .negSucc 565109, .ofNat 256124, .negSucc 154125, .negSucc 196740, .ofNat 802475, .negSucc 1375169, .ofNat 1638010, .negSucc 1519139, .ofNat 1145499, .negSucc 714203, .ofNat 369268, .negSucc 157283, .ofNat 54367, .negSucc 14879, .ofNat 3103, .negSucc 462, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 43, .ofNat 480, .negSucc 3439, .ofNat 18129, .negSucc 74615, .ofNat 248850, .negSucc 689074, .ofNat 1610988, .negSucc 3216932, .ofNat 5528366, .negSucc 8207396, .ofNat 10519027, .negSucc 11551666, .ofNat 10647034, .negSucc 7809301, .ofNat 3830161, .negSucc 21312, .negSucc 2330522, .ofNat 2526432, .negSucc 766678, .negSucc 1950843, .ofNat 4313527, .negSucc 5315503, .ofNat 4678283, .negSucc 2855177, .ofNat 681095, .ofNat 1065002, .negSucc 1941626, .ofNat 1906339, .negSucc 1228073, .ofNat 328202, .ofNat 403494, .negSucc 758770, .ofNat 753773, .negSucc 548025, .ofNat 312273, .negSucc 141865, .ofNat 51196, .negSucc 14412, .ofNat 3059, .negSucc 460, .ofNat 44, .negSucc 1]
noncomputable def poly8_43_s44 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 42, .ofNat 456, .negSucc 3155, .ofNat 15929, .negSucc 62108, .ofNat 193354, .negSucc 489345, .ofNat 1012344, .negSucc 1692889, .ofNat 2180023, .negSucc 1769962, .negSucc 454019, .ofNat 5243601, .negSucc 12711676, .ofNat 21994386, .negSucc 31230443, .ofNat 37932852, .negSucc 39729901, .ofNat 35305801, .negSucc 25159937, .ofNat 11715666, .ofNat 1444751, .negSucc 10946361, .ofNat 14927778, .negSucc 13632349, .ofNat 9019114, .negSucc 3660850, .negSucc 435122, .ofNat 2469993, .negSucc 2747407, .ofNat 2087721, .negSucc 1238636, .ofNat 595444, .negSucc 233755, .ofNat 74393, .negSucc 18814, .ofNat 3650, .negSucc 510, .ofNat 46, .negSucc 1]
noncomputable def poly8_43_s45 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 67, .ofNat 764, .negSucc 5639, .ofNat 30634, .negSucc 130062, .ofNat 447991, .negSucc 1283124, .ofNat 3108818, .negSucc 6449092, .ofNat 11550300, .negSucc 17950729, .ofNat 24248602, .negSucc 28390659, .ofNat 28517491, .negSucc 23965803, .ofNat 15811652, .negSucc 6565931, .negSucc 857273, .ofNat 4370132, .negSucc 3541409, .negSucc 336553, .ofNat 4946522, .negSucc 8062174, .ofNat 8520089, .negSucc 6555984, .ofNat 3392641, .negSucc 427356, .negSucc 1443912, .ofNat 2040548, .negSucc 1702758, .ofNat 953568, .negSucc 234165, .negSucc 218441, .ofNat 372639, .negSucc 326374, .ofNat 207309, .negSucc 102049, .ofNat 39383, .negSucc 11770, .ofNat 2640, .negSucc 418, .ofNat 42, .negSucc 1]
noncomputable def poly8_43_s46 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 92, .ofNat 1072, .negSucc 8123, .ofNat 45339, .negSucc 198014, .ofNat 702579, .negSucc 2076315, .ofNat 5200698, .negSucc 11179082, .ofNat 20804394, .negSucc 33715996, .ofNat 47721510, .negSucc 58959227, .ofNat 63226941, .negSucc 57992762, .ofNat 43949645, .negSucc 25092041, .ofNat 7160594, .ofNat 4740583, .negSucc 8159840, .ofNat 4052467, .ofNat 3965227, .negSucc 11441840, .ofNat 15108566, .negSucc 14098597, .ofNat 9804994, .negSucc 4631261, .ofNat 546160, .ofNat 1677043, .negSucc 2311652, .ofNat 2053619, .negSucc 1497191, .ofNat 959547, .negSucc 548823, .ofNat 276410, .negSucc 119305, .ofNat 42730, .negSucc 12245, .ofNat 2684, .negSucc 420, .ofNat 42, .negSucc 1]

noncomputable def poly8_43 : ℕ → List ℤ
  | 0 => poly8_43_s0
  | 1 => poly8_43_s1
  | 2 => poly8_43_s2
  | 3 => poly8_43_s3
  | 4 => poly8_43_s4
  | 5 => poly8_43_s5
  | 6 => poly8_43_s6
  | 7 => poly8_43_s7
  | 8 => poly8_43_s8
  | 9 => poly8_43_s9
  | 10 => poly8_43_s10
  | 11 => poly8_43_s11
  | 12 => poly8_43_s12
  | 13 => poly8_43_s13
  | 14 => poly8_43_s14
  | 15 => poly8_43_s15
  | 16 => poly8_43_s16
  | 17 => poly8_43_s17
  | 18 => poly8_43_s18
  | 19 => poly8_43_s19
  | 20 => poly8_43_s20
  | 21 => poly8_43_s21
  | 22 => poly8_43_s22
  | 23 => poly8_43_s23
  | 24 => poly8_43_s24
  | 25 => poly8_43_s25
  | 26 => poly8_43_s26
  | 27 => poly8_43_s27
  | 28 => poly8_43_s28
  | 29 => poly8_43_s29
  | 30 => poly8_43_s30
  | 31 => poly8_43_s31
  | 32 => poly8_43_s32
  | 33 => poly8_43_s33
  | 34 => poly8_43_s34
  | 35 => poly8_43_s35
  | 36 => poly8_43_s36
  | 37 => poly8_43_s37
  | 38 => poly8_43_s38
  | 39 => poly8_43_s39
  | 40 => poly8_43_s40
  | 41 => poly8_43_s41
  | 42 => poly8_43_s42
  | 43 => poly8_43_s43
  | 44 => poly8_43_s44
  | 45 => poly8_43_s45
  | 46 => poly8_43_s46
  | 47 => []
  | 48 => polyD8_43
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_43 : OrbitCert where
  a := 8
  b := 43
  k := 1
  n := 47
  node := node8_43
  win := winIdx8_43
  lose := loseIdx8_43
  dist := dist8_43
  poly := poly8_43
  polyD := polyD8_43

theorem orbit8_43_graph : orbit8_43.checkGraph = true := by
  decide +kernel

theorem orbit8_43_harmonic_part1 :
    (List.range' 0 20).all orbit8_43.harmonicAt = true := by
  decide +kernel

theorem orbit8_43_harmonic_part2 :
    (List.range' 20 20).all orbit8_43.harmonicAt = true := by
  decide +kernel

theorem orbit8_43_harmonic_part3 :
    (List.range' 40 7).all orbit8_43.harmonicAt = true := by
  decide +kernel

theorem orbit8_43_harmonic : ∀ i < orbit8_43.n, orbit8_43.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_43.n = 47 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 47)) with h | h | h
  · exact range'_all_apply orbit8_43_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_43_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit8_43_harmonic_part3 (by omega) (by omega)

theorem orbit8_43_excess :
    zpolyEq (orbit8_43.excessPoly 12 20 4)
      (zpolyShift 6 (zpolyMulOneSub2W polyR8_43)) = true := by
  decide +kernel

theorem polyR8_43_bern : bernCert polyR8_43 bernR8_43 = true := by
  decide +kernel

theorem polyD8_43_bern : bernCert polyD8_43 bernD8_43 = true := by
  decide +kernel

theorem polyR8_43_quarter : homogQuarter polyR8_43 = (92191795319505579516, 37) := by
  decide +kernel

theorem polyD8_43_quarter : homogQuarter polyD8_43 = (5890522286721022742105080, 45) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/43} ⊆ S_{8/43}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_43 :
    CoarseGrid 43 ⊆ ReachableOneSubL ((8 : ℝ) / 43) := by
  have hmem : (8, 43) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 43) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/43`. -/
theorem no_schweinsberg_8_43 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 43) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 43)
    (by omega) (by omega) coarseGrid_subset_8_43

theorem fortune_8_43_mem :
    ((23 : ℝ) / 86) ∈ Set.Ioo ((8 : ℝ) / 43) (1 - ((8 : ℝ) / 43)) := by
  constructor <;> norm_num

theorem stake_8_43_lt_boldStake :
    ((15 : ℝ) / 86) < boldStake ((8 : ℝ) / 43) ((23 : ℝ) / 86) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_43 :
    IsValidStake ((8 : ℝ) / 43) ((23 : ℝ) / 86) ((15 : ℝ) / 86) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_43 w :=
  zpolyEval_pos_of_bernCert polyR8_43_bern hw

lemma polyD8_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_43 w :=
  zpolyEval_pos_of_bernCert polyD8_43_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/43` at
`(23/86, 15/86)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_43_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 43) w Q) :
    bellmanExcess w Q ((23 : ℝ) / 86) ((15 : ℝ) / 86) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR8_43 w / zpolyEval polyD8_43 w :=
  orbit8_43.excess_eq orbit8_43_graph orbit8_43_harmonic
    (ix := 12) (ip := 20) (im := 4) (by decide) (by decide) (by decide)
    orbit8_43_excess
    (by rw [show orbit8_43.a = 8 from rfl, show orbit8_43.b = 43 from rfl]; norm_num)
    (by rw [show orbit8_43.node 12 = 23 from rfl, show orbit8_43.M = 86 from rfl]; norm_num)
    (by rw [show orbit8_43.node 20 = 38 from rfl, show orbit8_43.M = 86 from rfl]; norm_num)
    (by rw [show orbit8_43.node 4 = 8 from rfl, show orbit8_43.M = 86 from rfl]; norm_num)
    hw (polyD8_43_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_43_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 43) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((23 : ℝ) / 86) ((15 : ℝ) / 86) =
      7091676563038890732 / 56639637372317526366395 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_43_eq_rat hw hQ, zpolyEval_quarter polyR8_43_quarter,
    zpolyEval_quarter polyD8_43_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/86` strictly beats bold play at `23/86`. -/
theorem bellmanExcess_8_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 43) w Q) :
    0 < bellmanExcess w Q ((23 : ℝ) / 86) ((15 : ℝ) / 86) := by
  rw [bellmanExcess_8_43_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_43_pos hw
  have hD_pos := polyD8_43_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/43) w` has strictly positive
one-step Bellman excess at `(23/86, 15/86)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_43_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 43) w) ((23 : ℝ) / 86) ((15 : ℝ) / 86) :=
  bellmanExcess_8_43_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/43` (used in `Sturm50`). -/
theorem witness_8_43 :
    ∃ x s : ℝ, x ∈ DyadicOver 43 ∧ s ∈ DyadicOver 43 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 43) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 43) w) x s :=
  ⟨((23 : ℝ) / 86), ((15 : ℝ) / 86),
    ⟨1, 23, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_43_lt_boldStake, fun _ hw => boldValue_8_43_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/43` (used in `Sturm50`). -/
theorem valid_witness_8_43 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 43) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 43) w) x s :=
  ⟨((23 : ℝ) / 86), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 86), isValidStake_8_43,
    fun _ hw => boldValue_8_43_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

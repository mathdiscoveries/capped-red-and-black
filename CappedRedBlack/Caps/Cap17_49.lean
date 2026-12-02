module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 17/49`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 33/98` (bold stake `17/49`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 51 states `node i / 98`
(`98 = 2^1 · 49`). Each state's bold value is `poly i / D` with `D` of degree
48; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 45. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node17_49 : ℕ → ℕ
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
  | 17 => 34
  | 18 => 36
  | 19 => 38
  | 20 => 40
  | 21 => 42
  | 22 => 44
  | 23 => 46
  | 24 => 48
  | 25 => 49
  | 26 => 50
  | 27 => 52
  | 28 => 54
  | 29 => 56
  | 30 => 58
  | 31 => 60
  | 32 => 62
  | 33 => 64
  | 34 => 66
  | 35 => 68
  | 36 => 70
  | 37 => 72
  | 38 => 74
  | 39 => 76
  | 40 => 78
  | 41 => 80
  | 42 => 82
  | 43 => 83
  | 44 => 84
  | 45 => 86
  | 46 => 88
  | 47 => 90
  | 48 => 92
  | 49 => 94
  | 50 => 96
  | 51 => 0
  | 52 => 98
  | _ => 0

noncomputable def winIdx17_49 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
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
  | 13 => 27
  | 14 => 29
  | 15 => 31
  | 16 => 33
  | 17 => 35
  | 18 => 36
  | 19 => 37
  | 20 => 38
  | 21 => 39
  | 22 => 40
  | 23 => 41
  | 24 => 42
  | 25 => 43
  | 26 => 44
  | 27 => 45
  | 28 => 46
  | 29 => 47
  | 30 => 48
  | 31 => 49
  | 32 => 50
  | 33 => 52
  | 34 => 52
  | 35 => 52
  | 36 => 52
  | 37 => 52
  | 38 => 52
  | 39 => 52
  | 40 => 52
  | 41 => 52
  | 42 => 52
  | 43 => 52
  | 44 => 52
  | 45 => 52
  | 46 => 52
  | 47 => 52
  | 48 => 52
  | 49 => 52
  | 50 => 52
  | _ => 51

noncomputable def loseIdx17_49 : ℕ → ℕ
  | 0 => 51
  | 1 => 51
  | 2 => 51
  | 3 => 51
  | 4 => 51
  | 5 => 51
  | 6 => 51
  | 7 => 51
  | 8 => 51
  | 9 => 51
  | 10 => 51
  | 11 => 51
  | 12 => 51
  | 13 => 51
  | 14 => 51
  | 15 => 51
  | 16 => 51
  | 17 => 51
  | 18 => 0
  | 19 => 1
  | 20 => 2
  | 21 => 3
  | 22 => 4
  | 23 => 5
  | 24 => 6
  | 25 => 7
  | 26 => 8
  | 27 => 9
  | 28 => 10
  | 29 => 11
  | 30 => 12
  | 31 => 13
  | 32 => 14
  | 33 => 15
  | 34 => 17
  | 35 => 19
  | 36 => 21
  | 37 => 23
  | 38 => 26
  | 39 => 28
  | 40 => 30
  | 41 => 32
  | 42 => 34
  | 43 => 35
  | 44 => 36
  | 45 => 38
  | 46 => 40
  | 47 => 42
  | 48 => 45
  | 49 => 47
  | 50 => 49
  | _ => 51

noncomputable def dist17_49 : ℕ → ℕ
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
  | 15 => 1
  | 16 => 1
  | 17 => 1
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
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
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | _ => 0

/-- Common denominator `D` (degree 48) of every orbit value. -/
noncomputable def polyD17_49 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 2, .ofNat 17, .negSucc 44, .ofNat 71, .negSucc 60, .negSucc 12, .ofNat 169, .negSucc 481, .ofNat 1088, .negSucc 1951, .ofNat 2657, .negSucc 2726, .ofNat 2410, .negSucc 2923, .ofNat 4960, .negSucc 5404, .negSucc 5462, .ofNat 42351, .negSucc 116224, .ofNat 221102, .negSucc 325564, .ofNat 378890, .negSucc 330889, .ofNat 149978, .ofNat 175952, .negSucc 652065, .ofNat 1282632, .negSucc 2057041, .ofNat 2921324, .negSucc 3753871, .ofNat 4370367, .negSucc 4579116, .ofNat 4276688, .negSucc 3524594, .ofNat 2538154, .negSucc 1581654, .ofNat 844153, .negSucc 381334, .ofNat 143684, .negSucc 44296, .ofNat 10880, .negSucc 2046, .ofNat 277, .negSucc 23, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 45). -/
noncomputable def polyR17_49 : List ℤ := [.ofNat 1, .negSucc 2, .ofNat 1, .ofNat 11, .negSucc 31, .ofNat 53, .negSucc 71, .ofNat 88, .negSucc 1, .negSucc 466, .ofNat 1546, .negSucc 2825, .ofNat 2954, .negSucc 452, .negSucc 4286, .ofNat 7448, .negSucc 3224, .negSucc 10756, .ofNat 26896, .negSucc 25466, .negSucc 19056, .ofNat 124140, .negSucc 283689, .ofNat 458305, .negSucc 575890, .ofNat 543732, .negSucc 271482, .negSucc 297600, .ofNat 1154638, .negSucc 2202981, .ofNat 3256877, .negSucc 4073553, .ofNat 4427917, .negSucc 4212047, .ofNat 3501890, .negSucc 2531784, .ofNat 1580285, .negSucc 843940, .ofNat 381314, .negSucc 143682, .ofNat 44297, .negSucc 10879, .ofNat 2047, .negSucc 276, .ofNat 24, .negSucc 0]

noncomputable def bernR17_49 : List ℕ := [3998529914419, 191929435892112, 4498971196074132, 68635528219828024, 766275534666795872, 6674538277797352864, 47222057790051043904, 278955497470840701184, 1403704546170468204800, 6108298899168504930816, 23257341109396052986880, 78205563097561046142976, 233999434663101743243264, 626835775477444616462336, 1510928523997973158100992, 3290732808160961394802688, 6498180435913464427970560, 11667213900837340754739200, 19090423702970519359062016, 28518886431343732379353088, 38952321007293527146627072, 48693158120504440859394048, 55748339988657665579417600, 58475399747682017487093760, 56194675022298757841551360, 49460309505572087869210624, 39844595410150430192173056, 29348747743089438207508480, 19738249115846787133865984, 12098661489209451166564352, 6743494421285566372904960, 3408251804778154382327808, 1556649964188574892949504, 639824229791928068079616, 235481213285426465341440, 77129390799438001209344, 22314841748940248842240, 5649876255170233368576, 1237276878915728572416, 230848557545989079040, 35969732353831469056, 4553227184201793536, 449766226458050560, 32519155903102976, 1530520185864192, 35184372088832]

noncomputable def bernD17_49 : List ℕ := [279360675203981, 13409312409791088, 315126362221451948, 4832168185530678856, 54365774742242435296, 478464157127025727328, 3429396378497272325248, 20579253803425475908736, 105485661512916774341376, 468910181596399096683008, 1829116339420221224656896, 6320145015014216087808000, 19491687563693831058956288, 53990450002316155905040384, 135011580155672141483196416, 306110110308223786671407104, 631531101340437249596588032, 1189110410020965886399873024, 2048519699158634661076271104, 3235475179525694923335532544, 4692852903849927201368571904, 6259018372481604486392971264, 7683810254312963564170641408, 8688590813395290636970622976, 9053204248016336241064673280, 8693485268576223557452824576, 7692440496393911834685472768, 6269507309996732669145120768, 4703259683566388121404702720, 3244356412780521620217266176, 2055186796944192993312636928, 1193561704211038189637337088, 634188888059913639064240128, 307532716307435919899623424, 135694451198788449637236736, 54284061523982772472905728, 19604486610907850367565824, 6358719481887246482669568, 1840798702260877386579968, 472022543916570270236672, 106208816153298519195648, 20724169226338026127360, 3454079859812447813632, 481968555886586626048, 54769348191801311232, 4868391197187506176, 317503773729619968, 13510798882111488, 281474976710656]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly17_49_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 6, .ofNat 1, .ofNat 12, .negSucc 45, .ofNat 127, .negSucc 273, .ofNat 488, .negSucc 653, .ofNat 492, .ofNat 123, .negSucc 701, .ofNat 257, .ofNat 1487, .negSucc 1789, .negSucc 6735, .ofNat 33482, .negSucc 81621, .ofNat 138089, .negSucc 167973, .ofNat 121016, .ofNat 43007, .negSucc 317930, .ofNat 633234, .negSucc 878308, .ofNat 955974, .negSucc 828600, .ofNat 534626, .negSucc 174252, .negSucc 132163, .ofNat 300277, .negSucc 319526, .ofNat 243615, .negSucc 143978, .ofNat 67276, .negSucc 24792, .ofNat 7084, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 6, .ofNat 1, .ofNat 12, .negSucc 45, .ofNat 127, .negSucc 273, .ofNat 488, .negSucc 653, .ofNat 492, .ofNat 123, .negSucc 701, .ofNat 257, .ofNat 1487, .negSucc 1789, .negSucc 6735, .ofNat 33482, .negSucc 81621, .ofNat 138089, .negSucc 167973, .ofNat 121016, .ofNat 43007, .negSucc 317930, .ofNat 633234, .negSucc 878308, .ofNat 955974, .negSucc 828600, .ofNat 534626, .negSucc 174252, .negSucc 132163, .ofNat 300277, .negSucc 319526, .ofNat 243615, .negSucc 143978, .ofNat 67276, .negSucc 24792, .ofNat 7084, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 0, .ofNat 6, .negSucc 27, .ofNat 92, .negSucc 191, .ofNat 338, .negSucc 642, .ofNat 1327, .negSucc 2529, .ofNat 3944, .negSucc 4536, .ofNat 2559, .ofNat 4597, .negSucc 20843, .ofNat 50150, .negSucc 91626, .ofNat 134885, .negSucc 162484, .ofNat 157430, .negSucc 105742, .negSucc 7214, .ofNat 196380, .negSucc 468089, .ofNat 810444, .negSucc 1188097, .ofNat 1539138, .negSucc 1779408, .ofNat 1828619, .negSucc 1655085, .ofNat 1305683, .negSucc 888418, .ofNat 515735, .negSucc 252303, .ofNat 102468, .negSucc 33878, .ofNat 8877, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 6, .ofNat 1, .ofNat 12, .negSucc 45, .ofNat 127, .negSucc 273, .ofNat 488, .negSucc 653, .ofNat 492, .ofNat 123, .negSucc 701, .ofNat 257, .ofNat 1487, .negSucc 1789, .negSucc 6735, .ofNat 33482, .negSucc 81621, .ofNat 138089, .negSucc 167973, .ofNat 121016, .ofNat 43007, .negSucc 317930, .ofNat 633234, .negSucc 878308, .ofNat 955974, .negSucc 828600, .ofNat 534626, .negSucc 174252, .negSucc 132163, .ofNat 300277, .negSucc 319526, .ofNat 243615, .negSucc 143978, .ofNat 67276, .negSucc 24792, .ofNat 7084, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .ofNat 0, .negSucc 0, .negSucc 10, .ofNat 35, .negSucc 55, .ofNat 55, .negSucc 7, .negSucc 94, .ofNat 285, .negSucc 711, .ofNat 1448, .negSucc 1898, .ofNat 969, .ofNat 1338, .negSucc 3212, .ofNat 3596, .negSucc 4966, .ofNat 11257, .negSucc 22948, .ofNat 36390, .negSucc 45797, .ofNat 40295, .negSucc 1984, .negSucc 80323, .ofNat 190794, .negSucc 288232, .ofNat 331742, .negSucc 300285, .ofNat 193896, .negSucc 34755, .negSucc 128589, .ofNat 236969, .negSucc 257584, .ofNat 205828, .negSucc 127391, .ofNat 61899, .negSucc 23524, .ofNat 6877, .negSucc 1496, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 0, .ofNat 6, .negSucc 27, .ofNat 92, .negSucc 191, .ofNat 338, .negSucc 642, .ofNat 1327, .negSucc 2529, .ofNat 3944, .negSucc 4536, .ofNat 2559, .ofNat 4597, .negSucc 20843, .ofNat 50150, .negSucc 91626, .ofNat 134885, .negSucc 162484, .ofNat 157430, .negSucc 105742, .negSucc 7214, .ofNat 196380, .negSucc 468089, .ofNat 810444, .negSucc 1188097, .ofNat 1539138, .negSucc 1779408, .ofNat 1828619, .negSucc 1655085, .ofNat 1305683, .negSucc 888418, .ofNat 515735, .negSucc 252303, .ofNat 102468, .negSucc 33878, .ofNat 8877, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .ofNat 1, .negSucc 3, .negSucc 8, .ofNat 40, .negSucc 77, .ofNat 120, .negSucc 161, .ofNat 209, .negSucc 302, .ofNat 552, .negSucc 1143, .ofNat 1904, .negSucc 971, .negSucc 5664, .ofNat 20683, .negSucc 39425, .ofNat 48749, .negSucc 34764, .negSucc 6594, .ofNat 66143, .negSucc 128384, .ofNat 182572, .negSucc 227049, .ofNat 260808, .negSucc 267739, .ofNat 207529, .negSucc 26068, .negSucc 309832, .ofNat 766491, .negSucc 1223640, .ofNat 1518286, .negSucc 1538736, .ofNat 1296690, .negSucc 914034, .ofNat 538761, .negSucc 264194, .ofNat 106723, .negSucc 34957, .ofNat 9064, .negSucc 1791, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .ofNat 1, .negSucc 3, .negSucc 4, .ofNat 51, .negSucc 161, .ofNat 339, .negSucc 483, .ofNat 490, .negSucc 474, .ofNat 775, .negSucc 1624, .ofNat 2589, .negSucc 1610, .negSucc 5422, .ofNat 23099, .negSucc 53117, .ofNat 90434, .negSucc 119890, .ofNat 117350, .negSucc 60744, .negSucc 53110, .ofNat 201233, .negSucc 346185, .ofNat 459810, .negSucc 544742, .ofNat 641949, .negSucc 814935, .ofNat 1109942, .negSucc 1511104, .ofNat 1923240, .negSucc 2203511, .ofNat 2231626, .negSucc 1977785, .ofNat 1522016, .negSucc 1009053, .ofNat 571083, .negSucc 272839, .ofNat 108473, .negSucc 35209, .ofNat 9087, .negSucc 1792, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 6, .ofNat 1, .ofNat 12, .negSucc 45, .ofNat 127, .negSucc 273, .ofNat 488, .negSucc 653, .ofNat 492, .ofNat 123, .negSucc 701, .ofNat 257, .ofNat 1487, .negSucc 1789, .negSucc 6735, .ofNat 33482, .negSucc 81621, .ofNat 138089, .negSucc 167973, .ofNat 121016, .ofNat 43007, .negSucc 317930, .ofNat 633234, .negSucc 878308, .ofNat 955974, .negSucc 828600, .ofNat 534626, .negSucc 174252, .negSucc 132163, .ofNat 300277, .negSucc 319526, .ofNat 243615, .negSucc 143978, .ofNat 67276, .negSucc 24792, .ofNat 7084, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 11, .ofNat 21, .negSucc 11, .negSucc 1, .negSucc 17, .ofNat 92, .negSucc 163, .ofNat 105, .ofNat 92, .negSucc 154, .negSucc 68, .ofNat 263, .negSucc 423, .ofNat 1329, .negSucc 2492, .negSucc 465, .ofNat 15869, .negSucc 53194, .ofNat 115512, .negSucc 185416, .ofNat 216667, .negSucc 149624, .negSucc 55124, .ofNat 391383, .negSucc 801560, .ofNat 1185951, .negSucc 1434367, .ofNat 1482311, .negSucc 1351198, .ofNat 1125369, .negSucc 884727, .ofNat 663158, .negSucc 463335, .ofNat 289598, .negSucc 155532, .ofNat 69469, .negSucc 25087, .ofNat 7109, .negSucc 1518, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .ofNat 0, .negSucc 0, .negSucc 10, .ofNat 35, .negSucc 55, .ofNat 55, .negSucc 7, .negSucc 94, .ofNat 285, .negSucc 711, .ofNat 1448, .negSucc 1898, .ofNat 969, .ofNat 1338, .negSucc 3212, .ofNat 3596, .negSucc 4966, .ofNat 11257, .negSucc 22948, .ofNat 36390, .negSucc 45797, .ofNat 40295, .negSucc 1984, .negSucc 80323, .ofNat 190794, .negSucc 288232, .ofNat 331742, .negSucc 300285, .ofNat 193896, .negSucc 34755, .negSucc 128589, .ofNat 236969, .negSucc 257584, .ofNat 205828, .negSucc 127391, .ofNat 61899, .negSucc 23524, .ofNat 6877, .negSucc 1496, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 0, .negSucc 5, .ofNat 4, .ofNat 5, .negSucc 11, .ofNat 4, .ofNat 12, .ofNat 41, .negSucc 241, .ofNat 500, .negSucc 750, .ofNat 1550, .negSucc 3739, .ofNat 6571, .negSucc 6306, .negSucc 2470, .ofNat 23489, .negSucc 55870, .ofNat 93602, .negSucc 126788, .ofNat 142422, .negSucc 124856, .ofNat 58951, .ofNat 65992, .negSucc 257510, .ofNat 522604, .negSucc 858581, .ofNat 1234957, .negSucc 1589835, .ofNat 1850919, .negSucc 1961170, .ofNat 1891313, .negSucc 1646708, .ofNat 1275853, .negSucc 864670, .ofNat 503766, .negSucc 248044, .ofNat 101389, .negSucc 33691, .ofNat 8857, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 0, .ofNat 6, .negSucc 27, .ofNat 92, .negSucc 191, .ofNat 338, .negSucc 642, .ofNat 1327, .negSucc 2529, .ofNat 3944, .negSucc 4536, .ofNat 2559, .ofNat 4597, .negSucc 20843, .ofNat 50150, .negSucc 91626, .ofNat 134885, .negSucc 162484, .ofNat 157430, .negSucc 105742, .negSucc 7214, .ofNat 196380, .negSucc 468089, .ofNat 810444, .negSucc 1188097, .ofNat 1539138, .negSucc 1779408, .ofNat 1828619, .negSucc 1655085, .ofNat 1305683, .negSucc 888418, .ofNat 515735, .negSucc 252303, .ofNat 102468, .negSucc 33878, .ofNat 8877, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 2, .negSucc 0, .negSucc 0, .negSucc 8, .ofNat 43, .negSucc 64, .ofNat 59, .negSucc 51, .ofNat 38, .ofNat 46, .negSucc 453, .ofNat 1706, .negSucc 3887, .ofNat 6054, .negSucc 7219, .ofNat 6793, .negSucc 2054, .negSucc 12731, .ofNat 40267, .negSucc 71954, .ofNat 86821, .negSucc 60667, .negSucc 16518, .ofNat 121409, .negSucc 192432, .ofNat 153895, .ofNat 38366, .negSucc 356969, .ofNat 695112, .negSucc 906102, .ofNat 883573, .negSucc 635432, .ofNat 285919, .ofNat 7965, .negSucc 156486, .ofNat 170562, .negSucc 117876, .ofNat 59983, .negSucc 23253, .ofNat 6853, .negSucc 1495, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .ofNat 1, .negSucc 3, .negSucc 8, .ofNat 40, .negSucc 77, .ofNat 120, .negSucc 161, .ofNat 209, .negSucc 302, .ofNat 552, .negSucc 1143, .ofNat 1904, .negSucc 971, .negSucc 5664, .ofNat 20683, .negSucc 39425, .ofNat 48749, .negSucc 34764, .negSucc 6594, .ofNat 66143, .negSucc 128384, .ofNat 182572, .negSucc 227049, .ofNat 260808, .negSucc 267739, .ofNat 207529, .negSucc 26068, .negSucc 309832, .ofNat 766491, .negSucc 1223640, .ofNat 1518286, .negSucc 1538736, .ofNat 1296690, .negSucc 914034, .ofNat 538761, .negSucc 264194, .ofNat 106723, .negSucc 34957, .ofNat 9064, .negSucc 1791, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .ofNat 1, .negSucc 3, .negSucc 4, .ofNat 51, .negSucc 161, .ofNat 339, .negSucc 483, .ofNat 490, .negSucc 474, .ofNat 775, .negSucc 1624, .ofNat 2589, .negSucc 1610, .negSucc 5422, .ofNat 23099, .negSucc 53117, .ofNat 90434, .negSucc 119890, .ofNat 117350, .negSucc 60744, .negSucc 53110, .ofNat 201233, .negSucc 346185, .ofNat 459810, .negSucc 544742, .ofNat 641949, .negSucc 814935, .ofNat 1109942, .negSucc 1511104, .ofNat 1923240, .negSucc 2203511, .ofNat 2231626, .negSucc 1977785, .ofNat 1522016, .negSucc 1009053, .ofNat 571083, .negSucc 272839, .ofNat 108473, .negSucc 35209, .ofNat 9087, .negSucc 1792, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 6, .ofNat 1, .ofNat 12, .negSucc 45, .ofNat 127, .negSucc 273, .ofNat 488, .negSucc 653, .ofNat 492, .ofNat 123, .negSucc 701, .ofNat 257, .ofNat 1487, .negSucc 1789, .negSucc 6735, .ofNat 33482, .negSucc 81621, .ofNat 138089, .negSucc 167973, .ofNat 121016, .ofNat 43007, .negSucc 317930, .ofNat 633234, .negSucc 878308, .ofNat 955974, .negSucc 828600, .ofNat 534626, .negSucc 174252, .negSucc 132163, .ofNat 300277, .negSucc 319526, .ofNat 243615, .negSucc 143978, .ofNat 67276, .negSucc 24792, .ofNat 7084, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 19, .ofNat 41, .negSucc 41, .negSucc 5, .ofNat 135, .negSucc 435, .ofNat 1082, .negSucc 2075, .ofNat 2847, .negSucc 2336, .ofNat 101, .ofNat 2465, .negSucc 3063, .ofNat 2365, .negSucc 7953, .ofNat 33958, .negSucc 93265, .ofNat 183571, .negSucc 276501, .ofNat 322970, .negSucc 275479, .ofNat 108272, .ofNat 183764, .negSucc 602219, .ofNat 1155749, .negSucc 1849422, .ofNat 2654504, .negSucc 3472668, .ofNat 4125041, .negSucc 4402200, .ofNat 4171916, .negSucc 3474190, .ofNat 2518773, .negSucc 1575840, .ofNat 842842, .negSucc 381125, .ofNat 143663, .negSucc 44295, .ofNat 10880, .negSucc 2046, .ofNat 277, .negSucc 23, .ofNat 1]
noncomputable def poly17_49_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 11, .ofNat 21, .negSucc 11, .negSucc 1, .negSucc 17, .ofNat 92, .negSucc 163, .ofNat 105, .ofNat 92, .negSucc 154, .negSucc 68, .ofNat 263, .negSucc 423, .ofNat 1329, .negSucc 2492, .negSucc 465, .ofNat 15869, .negSucc 53194, .ofNat 115512, .negSucc 185416, .ofNat 216667, .negSucc 149624, .negSucc 55124, .ofNat 391383, .negSucc 801560, .ofNat 1185951, .negSucc 1434367, .ofNat 1482311, .negSucc 1351198, .ofNat 1125369, .negSucc 884727, .ofNat 663158, .negSucc 463335, .ofNat 289598, .negSucc 155532, .ofNat 69469, .negSucc 25087, .ofNat 7109, .negSucc 1518, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 4, .negSucc 12, .ofNat 11, .ofNat 14, .negSucc 62, .ofNat 133, .negSucc 289, .ofNat 623, .negSucc 970, .ofNat 788, .ofNat 403, .negSucc 2152, .ofNat 3039, .negSucc 2434, .ofNat 2854, .negSucc 10059, .ofNat 29303, .negSucc 58499, .ofNat 82720, .negSucc 77556, .ofNat 24311, .ofNat 74396, .negSucc 196221, .ofNat 318432, .negSucc 433765, .ofNat 546031, .negSucc 651325, .ofNat 720546, .negSucc 695080, .ofNat 508636, .negSucc 139692, .negSucc 338143, .ofNat 766782, .negSucc 991132, .ofNat 957621, .negSucc 737690, .ofNat 462838, .negSucc 237651, .ofNat 99387, .negSucc 33416, .ofNat 8833, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .ofNat 0, .negSucc 0, .negSucc 10, .ofNat 35, .negSucc 55, .ofNat 55, .negSucc 7, .negSucc 94, .ofNat 285, .negSucc 711, .ofNat 1448, .negSucc 1898, .ofNat 969, .ofNat 1338, .negSucc 3212, .ofNat 3596, .negSucc 4966, .ofNat 11257, .negSucc 22948, .ofNat 36390, .negSucc 45797, .ofNat 40295, .negSucc 1984, .negSucc 80323, .ofNat 190794, .negSucc 288232, .ofNat 331742, .negSucc 300285, .ofNat 193896, .negSucc 34755, .negSucc 128589, .ofNat 236969, .negSucc 257584, .ofNat 205828, .negSucc 127391, .ofNat 61899, .negSucc 23524, .ofNat 6877, .negSucc 1496, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 2, .negSucc 7, .negSucc 2, .ofNat 26, .negSucc 35, .negSucc 0, .ofNat 93, .negSucc 181, .ofNat 232, .negSucc 362, .ofNat 672, .negSucc 911, .ofNat 932, .negSucc 1532, .ofNat 3545, .negSucc 4866, .negSucc 1157, .ofNat 23451, .negSucc 67148, .ofNat 124370, .negSucc 167044, .ofNat 155476, .negSucc 66975, .negSucc 80200, .ofNat 239213, .negSucc 377361, .ofNat 509490, .negSucc 695966, .ofNat 1009103, .negSucc 1478844, .ofNat 2037169, .negSucc 2509046, .ofNat 2691139, .negSucc 2481325, .ofNat 1952671, .negSucc 1304157, .ofNat 734560, .negSucc 345935, .ofNat 134577, .negSucc 42502, .ofNat 10626, .negSucc 2023, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly17_49_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 0, .negSucc 5, .ofNat 4, .ofNat 5, .negSucc 11, .ofNat 4, .ofNat 12, .ofNat 41, .negSucc 241, .ofNat 500, .negSucc 750, .ofNat 1550, .negSucc 3739, .ofNat 6571, .negSucc 6306, .negSucc 2470, .ofNat 23489, .negSucc 55870, .ofNat 93602, .negSucc 126788, .ofNat 142422, .negSucc 124856, .ofNat 58951, .ofNat 65992, .negSucc 257510, .ofNat 522604, .negSucc 858581, .ofNat 1234957, .negSucc 1589835, .ofNat 1850919, .negSucc 1961170, .ofNat 1891313, .negSucc 1646708, .ofNat 1275853, .negSucc 864670, .ofNat 503766, .negSucc 248044, .ofNat 101389, .negSucc 33691, .ofNat 8857, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 8, .ofNat 6, .negSucc 0, .negSucc 7, .ofNat 46, .negSucc 193, .ofNat 500, .negSucc 812, .ofNat 858, .negSucc 588, .ofNat 352, .negSucc 411, .ofNat 249, .ofNat 1518, .negSucc 6576, .ofNat 16536, .negSucc 33281, .ofNat 59847, .negSucc 100278, .ofNat 155361, .negSucc 211055, .ofNat 224350, .negSucc 125097, .negSucc 149964, .ofNat 607026, .negSucc 1171416, .ofNat 1712738, .negSucc 2099257, .ofNat 2250995, .negSucc 2173248, .ofNat 1951358, .negSucc 1694315, .ofNat 1461227, .negSucc 1238035, .ofNat 985726, .negSucc 701995, .ofNat 430752, .negSucc 221944, .ofNat 94096, .negSucc 32152, .ofNat 8626, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 0, .ofNat 6, .negSucc 27, .ofNat 92, .negSucc 191, .ofNat 338, .negSucc 642, .ofNat 1327, .negSucc 2529, .ofNat 3944, .negSucc 4536, .ofNat 2559, .ofNat 4597, .negSucc 20843, .ofNat 50150, .negSucc 91626, .ofNat 134885, .negSucc 162484, .ofNat 157430, .negSucc 105742, .negSucc 7214, .ofNat 196380, .negSucc 468089, .ofNat 810444, .negSucc 1188097, .ofNat 1539138, .negSucc 1779408, .ofNat 1828619, .negSucc 1655085, .ofNat 1305683, .negSucc 888418, .ofNat 515735, .negSucc 252303, .ofNat 102468, .negSucc 33878, .ofNat 8877, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 3, .negSucc 3, .negSucc 21, .ofNat 73, .negSucc 128, .ofNat 163, .negSucc 132, .negSucc 82, .ofNat 864, .negSucc 2665, .ofNat 5046, .negSucc 5885, .ofNat 2695, .ofNat 3851, .negSucc 7318, .negSucc 1306, .ofNat 23163, .negSucc 39709, .ofNat 10865, .ofNat 108863, .negSucc 339056, .ofNat 642479, .negSucc 916380, .ofNat 1016986, .negSucc 802816, .ofNat 169990, .ofNat 929368, .negSucc 2470545, .ofNat 4329674, .negSucc 6259336, .ofNat 7897987, .negSucc 8846768, .ofNat 8817732, .negSucc 7790085, .ofNat 6060240, .negSucc 4119406, .ofNat 2425767, .negSucc 1225485, .ofNat 525019, .negSucc 187980, .ofNat 55177, .negSucc 12926, .ofNat 2324, .negSucc 300, .ofNat 25, .negSucc 0]
noncomputable def poly17_49_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 26, .ofNat 60, .negSucc 71, .ofNat 38, .ofNat 77, .negSucc 306, .ofNat 744, .negSucc 1585, .ofNat 2795, .negSucc 3730, .ofNat 3822, .negSucc 3723, .ofNat 4468, .negSucc 3991, .negSucc 5591, .ofNat 36569, .negSucc 99724, .ofNat 194667, .negSucc 298744, .ofNat 364485, .negSucc 336304, .ofNat 177434, .ofNat 119722, .negSucc 548057, .ofNat 1100220, .negSucc 1761231, .ofNat 2488248, .negSucc 3195067, .ofNat 3748761, .negSucc 3992664, .ofNat 3812572, .negSucc 3219056, .ofNat 2372248, .negSucc 1508160, .ofNat 818008, .negSucc 374039, .ofNat 142145, .negSucc 44065, .ofNat 10858, .negSucc 2045, .ofNat 277, .negSucc 23, .ofNat 1]
noncomputable def poly17_49_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 2, .negSucc 0, .negSucc 0, .negSucc 8, .ofNat 43, .negSucc 64, .ofNat 59, .negSucc 51, .ofNat 38, .ofNat 46, .negSucc 453, .ofNat 1706, .negSucc 3887, .ofNat 6054, .negSucc 7219, .ofNat 6793, .negSucc 2054, .negSucc 12731, .ofNat 40267, .negSucc 71954, .ofNat 86821, .negSucc 60667, .negSucc 16518, .ofNat 121409, .negSucc 192432, .ofNat 153895, .ofNat 38366, .negSucc 356969, .ofNat 695112, .negSucc 906102, .ofNat 883573, .negSucc 635432, .ofNat 285919, .ofNat 7965, .negSucc 156486, .ofNat 170562, .negSucc 117876, .ofNat 59983, .negSucc 23253, .ofNat 6853, .negSucc 1495, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 3, .negSucc 3, .negSucc 7, .ofNat 12, .ofNat 13, .negSucc 69, .ofNat 142, .negSucc 199, .ofNat 264, .negSucc 378, .ofNat 347, .ofNat 241, .negSucc 1114, .ofNat 904, .ofNat 1080, .negSucc 2092, .negSucc 4933, .ofNat 28868, .negSucc 73035, .ofNat 124087, .negSucc 146443, .ofNat 93993, .ofNat 63592, .negSucc 317489, .ofNat 613551, .negSucc 864953, .ofNat 980127, .negSucc 898056, .ofNat 612989, .negSucc 172040, .negSucc 347316, .ofNat 855419, .negSucc 1256249, .ofNat 1461345, .negSucc 1425813, .ofNat 1182217, .negSucc 832631, .ofNat 495156, .negSucc 246296, .ofNat 101137, .negSucc 33668, .ofNat 8856, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .ofNat 1, .negSucc 3, .negSucc 8, .ofNat 40, .negSucc 77, .ofNat 120, .negSucc 161, .ofNat 209, .negSucc 302, .ofNat 552, .negSucc 1143, .ofNat 1904, .negSucc 971, .negSucc 5664, .ofNat 20683, .negSucc 39425, .ofNat 48749, .negSucc 34764, .negSucc 6594, .ofNat 66143, .negSucc 128384, .ofNat 182572, .negSucc 227049, .ofNat 260808, .negSucc 267739, .ofNat 207529, .negSucc 26068, .negSucc 309832, .ofNat 766491, .negSucc 1223640, .ofNat 1518286, .negSucc 1538736, .ofNat 1296690, .negSucc 914034, .ofNat 538761, .negSucc 264194, .ofNat 106723, .negSucc 34957, .ofNat 9064, .negSucc 1791, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 5, .ofNat 4, .negSucc 8, .ofNat 25, .negSucc 31, .negSucc 4, .ofNat 140, .negSucc 381, .ofNat 663, .negSucc 1088, .ofNat 2033, .negSucc 3366, .ofNat 3771, .negSucc 1598, .negSucc 4013, .ofNat 14146, .negSucc 31768, .ofNat 60487, .negSucc 100089, .ofNat 142333, .negSucc 169419, .ofNat 155757, .negSucc 74952, .negSucc 87666, .ofNat 327239, .negSucc 628955, .ofNat 986949, .negSucc 1406491, .ofNat 1881494, .negSucc 2368972, .ofNat 2782030, .negSucc 3006393, .ofNat 2942410, .negSucc 2564507, .ofNat 1958407, .negSucc 1291204, .ofNat 725059, .negSucc 342076, .ofNat 133539, .negSucc 42317, .ofNat 10606, .negSucc 2022, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly17_49_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .ofNat 1, .negSucc 3, .negSucc 4, .ofNat 51, .negSucc 161, .ofNat 339, .negSucc 483, .ofNat 490, .negSucc 474, .ofNat 775, .negSucc 1624, .ofNat 2589, .negSucc 1610, .negSucc 5422, .ofNat 23099, .negSucc 53117, .ofNat 90434, .negSucc 119890, .ofNat 117350, .negSucc 60744, .negSucc 53110, .ofNat 201233, .negSucc 346185, .ofNat 459810, .negSucc 544742, .ofNat 641949, .negSucc 814935, .ofNat 1109942, .negSucc 1511104, .ofNat 1923240, .negSucc 2203511, .ofNat 2231626, .negSucc 1977785, .ofNat 1522016, .negSucc 1009053, .ofNat 571083, .negSucc 272839, .ofNat 108473, .negSucc 35209, .ofNat 9087, .negSucc 1792, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 5, .ofNat 2, .ofNat 2, .negSucc 15, .ofNat 70, .negSucc 200, .ofNat 394, .negSucc 525, .ofNat 447, .negSucc 189, .ofNat 55, .negSucc 374, .ofNat 1074, .negSucc 1154, .negSucc 1660, .ofNat 10703, .negSucc 29576, .ofNat 61116, .negSucc 104693, .ofNat 150093, .negSucc 171249, .ofNat 129368, .ofNat 9920, .negSucc 255761, .ofNat 583626, .negSucc 941363, .ofNat 1259892, .negSucc 1465833, .ofNat 1501071, .negSucc 1342371, .ofNat 1006209, .negSucc 542262, .ofNat 32302, .ofNat 412614, .negSucc 684245, .ofNat 734199, .negSucc 605163, .ofNat 399774, .negSucc 213935, .ofNat 92490, .negSucc 31918, .ofNat 8604, .negSucc 1747, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 6, .ofNat 1, .ofNat 12, .negSucc 45, .ofNat 127, .negSucc 273, .ofNat 488, .negSucc 653, .ofNat 492, .ofNat 123, .negSucc 701, .ofNat 257, .ofNat 1487, .negSucc 1789, .negSucc 6735, .ofNat 33482, .negSucc 81621, .ofNat 138089, .negSucc 167973, .ofNat 121016, .ofNat 43007, .negSucc 317930, .ofNat 633234, .negSucc 878308, .ofNat 955974, .negSucc 828600, .ofNat 534626, .negSucc 174252, .negSucc 132163, .ofNat 300277, .negSucc 319526, .ofNat 243615, .negSucc 143978, .ofNat 67276, .negSucc 24792, .ofNat 7084, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_49_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 0, .negSucc 5, .ofNat 16, .negSucc 11, .negSucc 24, .ofNat 128, .negSucc 401, .ofNat 1036, .negSucc 2069, .ofNat 2971, .negSucc 2526, .negSucc 288, .ofNat 4774, .negSucc 8452, .ofNat 10389, .negSucc 15723, .ofNat 36449, .negSucc 84872, .ofNat 160612, .negSucc 238970, .ofNat 273907, .negSucc 219559, .ofNat 52862, .ofNat 225470, .negSucc 610031, .ofNat 1105903, .negSucc 1722539, .ofNat 2446885, .negSucc 3205848, .ofNat 3843838, .negSucc 4156874, .ofNat 3995000, .negSucc 3369418, .ofNat 2468369, .negSucc 1556459, .ofNat 837028, .negSucc 379814, .ofNat 143454, .negSucc 44274, .ofNat 10879, .negSucc 2046, .ofNat 277, .negSucc 23, .ofNat 1]
noncomputable def poly17_49_s35 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 19, .ofNat 41, .negSucc 41, .negSucc 5, .ofNat 135, .negSucc 435, .ofNat 1082, .negSucc 2075, .ofNat 2847, .negSucc 2336, .ofNat 101, .ofNat 2465, .negSucc 3063, .ofNat 2365, .negSucc 7953, .ofNat 33958, .negSucc 93265, .ofNat 183571, .negSucc 276501, .ofNat 322970, .negSucc 275479, .ofNat 108272, .ofNat 183764, .negSucc 602219, .ofNat 1155749, .negSucc 1849422, .ofNat 2654504, .negSucc 3472668, .ofNat 4125041, .negSucc 4402200, .ofNat 4171916, .negSucc 3474190, .ofNat 2518773, .negSucc 1575840, .ofNat 842842, .negSucc 381125, .ofNat 143663, .negSucc 44295, .ofNat 10880, .negSucc 2046, .ofNat 277, .negSucc 23, .ofNat 1]
noncomputable def poly17_49_s36 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 12, .ofNat 22, .negSucc 15, .ofNat 9, .negSucc 25, .ofNat 81, .negSucc 105, .negSucc 67, .ofNat 493, .negSucc 916, .ofNat 1073, .negSucc 882, .negSucc 54, .ofNat 2154, .negSucc 3451, .negSucc 1695, .ofNat 19146, .negSucc 48248, .ofNat 75294, .negSucc 70312, .negSucc 3043, .ofNat 156438, .negSucc 344114, .ofNat 469392, .negSucc 440622, .ofNat 234786, .ofNat 77175, .negSucc 351971, .ofNat 433376, .negSucc 237857, .negSucc 175848, .ofNat 621069, .negSucc 895776, .ofNat 909402, .negSucc 718674, .ofNat 457063, .negSucc 236342, .ofNat 99178, .negSucc 33395, .ofNat 8832, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 4, .negSucc 13, .ofNat 12, .ofNat 10, .negSucc 51, .ofNat 125, .negSucc 300, .ofNat 681, .negSucc 1143, .ofNat 1189, .negSucc 358, .negSucc 1010, .ofNat 1893, .negSucc 2065, .ofNat 3679, .negSucc 11018, .ofNat 28073, .negSucc 55222, .ofNat 87666, .negSucc 117774, .ofNat 139415, .negSucc 145314, .ofNat 109841, .ofNat 29442, .negSucc 355756, .ofNat 906969, .negSucc 1602490, .ofNat 2232089, .negSucc 2529363, .ofNat 2293211, .negSucc 1502919, .ofNat 370735, .ofNat 724693, .negSucc 1423573, .ofNat 1577425, .negSucc 1300832, .ofNat 850432, .negSucc 448906, .ofNat 191456, .negSucc 65293, .ofNat 17435, .negSucc 3517, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly17_49_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 1, .ofNat 1, .negSucc 12, .ofNat 42, .negSucc 60, .ofNat 49, .ofNat 26, .negSucc 214, .ofNat 569, .negSucc 1241, .ofNat 2429, .negSucc 3868, .ofNat 4826, .negSucc 5135, .ofNat 5268, .negSucc 3499, .negSucc 7004, .ofNat 36698, .negSucc 93942, .ofNat 178167, .negSucc 272309, .ofNat 337665, .negSucc 321899, .ofNat 182849, .ofNat 92266, .negSucc 491827, .ofNat 996212, .negSucc 1578819, .ofNat 2192438, .negSucc 2761991, .ofNat 3189957, .negSucc 3371058, .ofNat 3226120, .negSucc 2754940, .ofNat 2066710, .negSucc 1342254, .ofNat 744514, .negSucc 347894, .ofNat 134850, .negSucc 42526, .ofNat 10627, .negSucc 2023, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly17_49_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .ofNat 1, .negSucc 6, .negSucc 6, .ofNat 37, .negSucc 43, .negSucc 11, .ofNat 151, .negSucc 354, .ofNat 633, .negSucc 1124, .ofNat 1814, .negSucc 2057, .ofNat 1301, .negSucc 707, .ofNat 2586, .negSucc 6096, .ofNat 2119, .ofNat 28397, .negSucc 107366, .ofNat 239474, .negSucc 386755, .ofNat 461539, .negSucc 355965, .negSucc 2191, .ofNat 600151, .negSucc 1328526, .ofNat 2021033, .negSucc 2530249, .ofNat 2793678, .negSucc 2842071, .ofNat 2746048, .negSucc 2551135, .ofNat 2258698, .negSucc 1861521, .ofNat 1389529, .negSucc 916563, .ofNat 523305, .negSucc 253866, .ofNat 102700, .negSucc 33900, .ofNat 8878, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 1, .negSucc 6, .ofNat 7, .ofNat 4, .negSucc 10, .ofNat 14, .negSucc 33, .ofNat 132, .negSucc 352, .ofNat 563, .negSucc 663, .ofNat 1170, .negSucc 2742, .ofNat 4411, .negSucc 2959, .negSucc 5338, .ofNat 23120, .negSucc 51319, .ofNat 86793, .negSucc 118225, .ofNat 126198, .negSucc 90650, .negSucc 387, .ofNat 148180, .negSucc 343603, .ofNat 564884, .negSucc 780242, .ofNat 963839, .negSucc 1110808, .ofNat 1230944, .negSucc 1329142, .ofNat 1397131, .negSucc 1418056, .ofNat 1369687, .negSucc 1230229, .ofNat 998320, .negSucc 711457, .ofNat 434609, .negSucc 222982, .ofNat 94281, .negSucc 32172, .ofNat 8627, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 5, .negSucc 10, .ofNat 8, .negSucc 2, .negSucc 0, .ofNat 41, .negSucc 199, .ofNat 534, .negSucc 932, .ofNat 1142, .negSucc 1118, .ofNat 1333, .negSucc 2381, .ofNat 4106, .negSucc 4955, .ofNat 1904, .ofNat 9440, .negSucc 35319, .ofNat 85288, .negSucc 171272, .ofNat 297138, .negSucc 437567, .ofNat 521720, .negSucc 445012, .ofNat 113208, .ofNat 508498, .negSucc 1375011, .ofNat 2377208, .negSucc 3377791, .ofNat 4249537, .negSucc 4900484, .ofNat 5269905, .negSucc 5302343, .ofNat 4944932, .negSucc 4198804, .ofNat 3179828, .negSucc 2106149, .ofNat 1198791, .negSucc 576716, .ofNat 230443, .negSucc 74908, .ofNat 19275, .negSucc 3773, .ofNat 528, .negSucc 46, .ofNat 2]
noncomputable def poly17_49_s42 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .negSucc 0, .negSucc 1, .ofNat 11, .negSucc 22, .ofNat 43, .negSucc 73, .ofNat 140, .negSucc 360, .ofNat 956, .negSucc 2017, .ofNat 3089, .negSucc 2840, .negSucc 488, .ofNat 7473, .negSucc 16150, .ofNat 23802, .negSucc 31517, .ofNat 46710, .negSucc 78970, .ofNat 129260, .negSucc 178480, .ofNat 187313, .negSucc 114576, .negSucc 58467, .ofNat 322586, .negSucc 659549, .ofNat 1063869, .negSucc 1545810, .ofNat 2112383, .negSucc 2731409, .ofNat 3295815, .negSucc 3630345, .ofNat 3572758, .negSucc 3087730, .ofNat 2313193, .negSucc 1486674, .ofNat 811833, .negSucc 372689, .ofNat 141934, .negSucc 44044, .ofNat 10857, .negSucc 2045, .ofNat 277, .negSucc 23, .ofNat 1]
noncomputable def poly17_49_s43 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .ofNat 3, .negSucc 25, .ofNat 78, .negSucc 127, .ofNat 107, .ofNat 80, .negSucc 583, .ofNat 1687, .negSucc 3639, .ofNat 6011, .negSucc 7135, .ofNat 5095, .negSucc 362, .negSucc 3118, .ofNat 2505, .negSucc 5358, .ofNat 36507, .negSucc 132686, .ofNat 319188, .negSucc 576297, .ofNat 820574, .negSucc 924014, .ofNat 762642, .negSucc 255397, .negSucc 636005, .ofNat 1933921, .negSucc 3657237, .ofNat 5786559, .negSucc 8184214, .ofNat 10519034, .negSucc 12281113, .ofNat 12944484, .negSucc 12225223, .ofNat 10269652, .negSucc 7619208, .ofNat 4956837, .negSucc 2805622, .ofNat 1368942, .negSucc 569293, .ofNat 198860, .negSucc 57223, .ofNat 13204, .negSucc 2347, .ofNat 302, .negSucc 24, .ofNat 1]
noncomputable def poly17_49_s44 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .negSucc 0, .negSucc 15, .ofNat 52, .negSucc 82, .ofNat 96, .negSucc 95, .ofNat 94, .negSucc 17, .negSucc 443, .ofNat 1649, .negSucc 3361, .ofNat 4647, .negSucc 4682, .ofNat 3238, .negSucc 714, .negSucc 645, .negSucc 3648, .ofNat 15379, .negSucc 25043, .ofNat 7318, .ofNat 75495, .negSucc 258295, .ofNat 538372, .negSucc 831442, .ofNat 963485, .negSucc 734062, .ofNat 23343, .ofNat 1125021, .negSucc 2486188, .ofNat 3706672, .negSucc 4425105, .ofNat 4432376, .negSucc 3782198, .ofNat 2759842, .negSucc 1719415, .ofNat 910077, .negSucc 405916, .ofNat 150747, .negSucc 45813, .ofNat 11110, .negSucc 2068, .ofNat 278, .negSucc 23, .ofNat 1]
noncomputable def poly17_49_s45 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 2, .negSucc 0, .ofNat 0, .ofNat 3, .ofNat 10, .negSucc 31, .ofNat 49, .negSucc 35, .negSucc 71, .ofNat 302, .negSucc 722, .ofNat 1719, .negSucc 3640, .ofNat 5968, .negSucc 7551, .ofNat 7480, .negSucc 3807, .negSucc 8909, .ofNat 38240, .negSucc 88289, .ofNat 155885, .negSucc 229374, .ofNat 284410, .negSucc 280674, .ofNat 173859, .ofNat 59395, .negSucc 408141, .ofNat 835974, .negSucc 1292399, .ofNat 1714216, .negSucc 2033105, .ofNat 2198077, .negSucc 2190648, .ofNat 2018062, .negSucc 1704372, .ofNat 1297056, .negSucc 870810, .ofNat 505114, .negSucc 248255, .ofNat 101410, .negSucc 33692, .ofNat 8857, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s46 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 4, .negSucc 4, .ofNat 11, .ofNat 14, .negSucc 59, .ofNat 96, .negSucc 108, .ofNat 153, .negSucc 315, .ofNat 434, .negSucc 138, .negSucc 117, .negSucc 1255, .ofNat 4427, .negSucc 4960, .negSucc 5302, .ofNat 33419, .negSucc 79844, .ofNat 132650, .negSucc 162667, .ofNat 128199, .ofNat 4253, .negSucc 235301, .ofNat 527458, .negSucc 822673, .ofNat 1058466, .negSucc 1169174, .ofNat 1092016, .negSucc 792015, .ofNat 284711, .ofNat 361237, .negSucc 1027597, .ofNat 1555179, .negSucc 1791372, .ofNat 1676771, .negSucc 1296044, .ofNat 828376, .negSucc 435587, .ofNat 186561, .negSucc 64070, .ofNat 17230, .negSucc 3496, .ofNat 504, .negSucc 45, .ofNat 2]
noncomputable def poly17_49_s47 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 0, .ofNat 0, .negSucc 3, .ofNat 30, .negSucc 78, .ofNat 137, .negSucc 177, .ofNat 201, .negSucc 331, .ofNat 835, .negSucc 1885, .ofNat 3155, .negSucc 3272, .negSucc 374, .ofNat 10372, .negSucc 26547, .ofNat 44913, .negSucc 60724, .ofNat 72765, .negSucc 83329, .ofNat 92006, .negSucc 86638, .ofNat 40229, .ofNat 77000, .negSucc 274780, .ofNat 531032, .negSucc 806183, .ofNat 1071353, .negSucc 1327047, .ofNat 1601152, .negSucc 1922468, .ofNat 2273353, .negSucc 2555793, .ofNat 2623987, .negSucc 2383800, .ofNat 1876329, .negSucc 1261713, .ofNat 716853, .negSucc 340369, .ofNat 133289, .negSucc 42294, .ofNat 10605, .negSucc 2022, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly17_49_s48 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 0, .negSucc 3, .ofNat 2, .negSucc 1, .ofNat 20, .negSucc 37, .ofNat 29, .ofNat 20, .negSucc 97, .ofNat 133, .negSucc 107, .ofNat 63, .ofNat 490, .negSucc 2702, .ofNat 6882, .negSucc 11109, .ofNat 12108, .negSucc 6327, .negSucc 10506, .ofNat 41687, .negSucc 84178, .ofNat 127950, .negSucc 164157, .ofNat 188220, .negSucc 186194, .ofNat 123644, .ofNat 35514, .negSucc 291584, .ofNat 592050, .negSucc 845741, .ofNat 949574, .negSucc 825997, .ofNat 477311, .negSucc 18358, .negSucc 370405, .ofNat 554253, .negSucc 523165, .ofNat 370287, .negSucc 205729, .ofNat 90783, .negSucc 31668, .ofNat 8581, .negSucc 1746, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s49 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 4, .ofNat 1, .ofNat 1, .negSucc 6, .ofNat 51, .negSucc 153, .ofNat 287, .negSucc 375, .ofNat 366, .negSucc 363, .ofNat 685, .negSucc 1632, .ofNat 3089, .negSucc 3770, .ofNat 171, .ofNat 13157, .negSucc 39843, .ofNat 76421, .negSucc 111042, .ofNat 128027, .negSucc 113743, .ofNat 59111, .ofNat 42457, .negSucc 198696, .ofNat 415661, .negSucc 682670, .ofNat 955791, .negSucc 1161263, .ofNat 1225471, .negSucc 1115768, .ofNat 871158, .negSucc 602296, .ofNat 441950, .negSucc 458779, .ofNat 600664, .negSucc 731099, .ofNat 735535, .negSucc 599888, .ofNat 396912, .negSucc 213069, .ofNat 92324, .negSucc 31899, .ofNat 8603, .negSucc 1747, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly17_49_s50 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 8, .ofNat 6, .ofNat 0, .negSucc 10, .ofNat 75, .negSucc 249, .ofNat 512, .negSucc 723, .ofNat 729, .negSucc 560, .ofNat 567, .negSucc 1229, .ofNat 2770, .negSucc 4202, .ofNat 1215, .ofNat 15396, .negSucc 55924, .ofNat 121225, .negSucc 192868, .ofNat 233607, .negSucc 199419, .ofNat 56630, .ofNat 204448, .negSucc 566718, .ofNat 993248, .negSucc 1429221, .ofNat 1788440, .negSucc 1941102, .ofNat 1734669, .negSucc 1058607, .negSucc 70114, .ofNat 1447869, .negSucc 2709624, .ofNat 3469637, .negSucc 3519672, .ofNat 2944924, .negSucc 2057959, .ofNat 1202730, .negSucc 584853, .ofNat 234171, .negSucc 75940, .ofNat 19460, .negSucc 3793, .ofNat 529, .negSucc 46, .ofNat 2]

noncomputable def poly17_49 : ℕ → List ℤ
  | 0 => poly17_49_s0
  | 1 => poly17_49_s1
  | 2 => poly17_49_s2
  | 3 => poly17_49_s3
  | 4 => poly17_49_s4
  | 5 => poly17_49_s5
  | 6 => poly17_49_s6
  | 7 => poly17_49_s7
  | 8 => poly17_49_s8
  | 9 => poly17_49_s9
  | 10 => poly17_49_s10
  | 11 => poly17_49_s11
  | 12 => poly17_49_s12
  | 13 => poly17_49_s13
  | 14 => poly17_49_s14
  | 15 => poly17_49_s15
  | 16 => poly17_49_s16
  | 17 => poly17_49_s17
  | 18 => poly17_49_s18
  | 19 => poly17_49_s19
  | 20 => poly17_49_s20
  | 21 => poly17_49_s21
  | 22 => poly17_49_s22
  | 23 => poly17_49_s23
  | 24 => poly17_49_s24
  | 25 => poly17_49_s25
  | 26 => poly17_49_s26
  | 27 => poly17_49_s27
  | 28 => poly17_49_s28
  | 29 => poly17_49_s29
  | 30 => poly17_49_s30
  | 31 => poly17_49_s31
  | 32 => poly17_49_s32
  | 33 => poly17_49_s33
  | 34 => poly17_49_s34
  | 35 => poly17_49_s35
  | 36 => poly17_49_s36
  | 37 => poly17_49_s37
  | 38 => poly17_49_s38
  | 39 => poly17_49_s39
  | 40 => poly17_49_s40
  | 41 => poly17_49_s41
  | 42 => poly17_49_s42
  | 43 => poly17_49_s43
  | 44 => poly17_49_s44
  | 45 => poly17_49_s45
  | 46 => poly17_49_s46
  | 47 => poly17_49_s47
  | 48 => poly17_49_s48
  | 49 => poly17_49_s49
  | 50 => poly17_49_s50
  | 51 => []
  | 52 => polyD17_49
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit17_49 : OrbitCert where
  a := 17
  b := 49
  k := 1
  n := 51
  node := node17_49
  win := winIdx17_49
  lose := loseIdx17_49
  dist := dist17_49
  poly := poly17_49
  polyD := polyD17_49

theorem orbit17_49_graph : orbit17_49.checkGraph = true := by
  decide +kernel

theorem orbit17_49_harmonic_part1 :
    (List.range' 0 20).all orbit17_49.harmonicAt = true := by
  decide +kernel

theorem orbit17_49_harmonic_part2 :
    (List.range' 20 20).all orbit17_49.harmonicAt = true := by
  decide +kernel

theorem orbit17_49_harmonic_part3 :
    (List.range' 40 11).all orbit17_49.harmonicAt = true := by
  decide +kernel

theorem orbit17_49_harmonic : ∀ i < orbit17_49.n, orbit17_49.harmonicAt i = true := by
  intro i hi
  have hn : orbit17_49.n = 51 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 51)) with h | h | h
  · exact range'_all_apply orbit17_49_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit17_49_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit17_49_harmonic_part3 (by omega) (by omega)

theorem orbit17_49_excess :
    zpolyEq (orbit17_49.excessPoly 25 42 8)
      (zpolyShift 3 (zpolyMulOneSub2W polyR17_49)) = true := by
  decide +kernel

theorem polyR17_49_bern : bernCert polyR17_49 bernR17_49 = true := by
  decide +kernel

theorem polyD17_49_bern : bernCert polyD17_49 bernD17_49 = true := by
  decide +kernel

theorem polyR17_49_quarter : homogQuarter polyR17_49 = (1971165086549604893848210236, 46) := by
  decide +kernel

theorem polyD17_49_quarter : homogQuarter polyD17_49 = (316069479039485338460499195076, 49) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{17/49} ⊆ S_{17/49}`: the cap is obstructed. -/
theorem coarseGrid_subset_17_49 :
    CoarseGrid 49 ⊆ ReachableOneSubL ((17 : ℝ) / 49) := by
  have hmem : (17, 49) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (17, 49) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 17/49`. -/
theorem no_schweinsberg_17_49 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((17 : ℝ) / 49) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 17) (b := 49)
    (by omega) (by omega) coarseGrid_subset_17_49

theorem fortune_17_49_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((17 : ℝ) / 49) (1 - ((17 : ℝ) / 49)) := by
  constructor <;> norm_num

theorem stake_17_49_lt_boldStake :
    ((33 : ℝ) / 98) < boldStake ((17 : ℝ) / 49) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_17_49 :
    IsValidStake ((17 : ℝ) / 49) ((1 : ℝ) / 2) ((33 : ℝ) / 98) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR17_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR17_49 w :=
  zpolyEval_pos_of_bernCert polyR17_49_bern hw

lemma polyD17_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD17_49 w :=
  zpolyEval_pos_of_bernCert polyD17_49_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 17/49` at
`(1/2, 33/98)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_17_49_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((17 : ℝ) / 49) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((33 : ℝ) / 98) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR17_49 w / zpolyEval polyD17_49 w :=
  orbit17_49.excess_eq orbit17_49_graph orbit17_49_harmonic
    (ix := 25) (ip := 42) (im := 8) (by decide) (by decide) (by decide)
    orbit17_49_excess
    (by rw [show orbit17_49.a = 17 from rfl, show orbit17_49.b = 49 from rfl]; norm_num)
    (by rw [show orbit17_49.node 25 = 49 from rfl, show orbit17_49.M = 98 from rfl]; norm_num)
    (by rw [show orbit17_49.node 42 = 82 from rfl, show orbit17_49.M = 98 from rfl]; norm_num)
    (by rw [show orbit17_49.node 8 = 16 from rfl, show orbit17_49.M = 98 from rfl]; norm_num)
    hw (polyD17_49_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_17_49_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((17 : ℝ) / 49) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((33 : ℝ) / 98) =
      492791271637401223462052559 / 158034739519742669230249597538 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_17_49_eq_rat hw hQ, zpolyEval_quarter polyR17_49_quarter,
    zpolyEval_quarter polyD17_49_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `33/98` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_17_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((17 : ℝ) / 49) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((33 : ℝ) / 98) := by
  rw [bellmanExcess_17_49_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR17_49_pos hw
  have hD_pos := polyD17_49_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (17/49) w` has strictly positive
one-step Bellman excess at `(1/2, 33/98)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_17_49_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((17 : ℝ) / 49) w) ((1 : ℝ) / 2) ((33 : ℝ) / 98) :=
  bellmanExcess_17_49_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 17/49` (used in `Sturm50`). -/
theorem witness_17_49 :
    ∃ x s : ℝ, x ∈ DyadicOver 49 ∧ s ∈ DyadicOver 49 ∧
      0 < s ∧ s < boldStake ((17 : ℝ) / 49) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((17 : ℝ) / 49) w) x s :=
  ⟨((1 : ℝ) / 2), ((33 : ℝ) / 98),
    ⟨1, 49, by push_cast; norm_num⟩,
    ⟨1, 33, by push_cast; norm_num⟩,
    by norm_num, stake_17_49_lt_boldStake, fun _ hw => boldValue_17_49_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 17/49` (used in `Sturm50`). -/
theorem valid_witness_17_49 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((17 : ℝ) / 49) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((17 : ℝ) / 49) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((33 : ℝ) / 98), isValidStake_17_49,
    fun _ hw => boldValue_17_49_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

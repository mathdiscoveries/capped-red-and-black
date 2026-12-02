module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/41`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 17/82` and stake `s = 11/82` (bold stake `6/41`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 47 states `node i / 82`
(`82 = 2^1 · 41`). Each state's bold value is `poly i / D` with `D` of degree
40; the excess numerator is `w^7 (1 - 2w) R(w)` with `R` of degree 33. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_41 : ℕ → ℕ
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
  | 40 => 70
  | 41 => 72
  | 42 => 74
  | 43 => 76
  | 44 => 77
  | 45 => 78
  | 46 => 80
  | 47 => 0
  | 48 => 82
  | _ => 0

noncomputable def winIdx6_41 : ℕ → ℕ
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
  | 33 => 40
  | 34 => 41
  | 35 => 42
  | 36 => 43
  | 37 => 44
  | 38 => 45
  | 39 => 46
  | 40 => 48
  | 41 => 48
  | 42 => 48
  | 43 => 48
  | 44 => 48
  | 45 => 48
  | 46 => 48
  | _ => 47

noncomputable def loseIdx6_41 : ℕ → ℕ
  | 0 => 47
  | 1 => 47
  | 2 => 47
  | 3 => 47
  | 4 => 47
  | 5 => 47
  | 6 => 47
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
  | 34 => 27
  | 35 => 28
  | 36 => 29
  | 37 => 30
  | 38 => 31
  | 39 => 32
  | 40 => 33
  | 41 => 35
  | 42 => 38
  | 43 => 40
  | 44 => 41
  | 45 => 42
  | 46 => 45
  | _ => 47

noncomputable def dist6_41 : ℕ → ℕ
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
  | 21 => 4
  | 22 => 4
  | 23 => 4
  | 24 => 4
  | 25 => 4
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 3
  | 30 => 3
  | 31 => 3
  | 32 => 3
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | _ => 0

/-- Common denominator `D` (degree 40) of every orbit value. -/
noncomputable def polyD6_41 : List ℤ := [.ofNat 1, .negSucc 24, .ofNat 306, .negSucc 2436, .ofNat 14164, .negSucc 63890, .ofNat 232253, .negSucc 697306, .ofNat 1757623, .negSucc 3758215, .ofNat 6853550, .negSucc 10660091, .ofNat 14043346, .negSucc 15364897, .ofNat 13281308, .negSucc 7698858, .ofNat 163949, .ofNat 6765702, .negSucc 10858780, .ofNat 11341262, .negSucc 9056851, .ofNat 5678856, .negSucc 2675231, .ofNat 733137, .ofNat 180204, .negSucc 427184, .ofNat 361179, .negSucc 197246, .ofNat 34155, .ofNat 86953, .negSucc 149454, .ofNat 154992, .negSucc 122073, .ofNat 76602, .negSucc 38600, .ofNat 15486, .negSucc 4843, .ofNat 1140, .negSucc 189, .ofNat 20, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 33). -/
noncomputable def polyR6_41 : List ℤ := [.ofNat 1, .negSucc 22, .ofNat 256, .negSucc 1831, .ofNat 9447, .negSucc 37284, .ofNat 116735, .negSucc 296357, .ofNat 617656, .negSucc 1061080, .ofNat 1494075, .negSucc 1687696, .ofNat 1442107, .negSucc 758871, .negSucc 91027, .ofNat 705759, .negSucc 817331, .ofNat 464344, .ofNat 72609, .negSucc 497593, .ofNat 679508, .negSucc 660382, .ofNat 546458, .negSucc 413671, .ofNat 290291, .negSucc 183998, .ofNat 101368, .negSucc 46876, .ofNat 17662, .negSucc 5259, .ofNat 1191, .negSucc 192, .ofNat 20, .negSucc 0]

noncomputable def bernR6_41 : List ℕ := [38171, 1649672, 34805988, 477766328, 4796639040, 37538393152, 238294634688, 1260568607744, 5664885421824, 21935884015104, 73977994375168, 219061091635200, 573096231342080, 1330768442032128, 2752019764412416, 5080030288838656, 8381522764365824, 12365624182308864, 16307056937795584, 19198550917251072, 20136537859555328, 18758905746161664, 15458268826566656, 11208107287904256, 7101594860519424, 3897980918693888, 1832755692306432, 727406264451072, 238959363883008, 63225676693504, 12945031430144, 1924145348608, 184683593728, 8589934592]

noncomputable def bernD6_41 : List ℕ := [29724303, 1188972120, 23817277480, 317704316960, 3166833463616, 25102165742400, 164456950495424, 914047950945536, 4390700791550464, 18480967090741248, 68878985957686272, 229159867401488384, 684910996616843264, 1848156977670791168, 4520133581941981184, 10050538230315974656, 20363492854550364160, 37658714124748718080, 63637423269160681472, 98323653581481181184, 138919064069826674688, 179427168730931527680, 211693554422647881728, 227873562159619244032, 223416376038149586944, 199075115902731026432, 160768367247855976448, 117270182871754080256, 76943895464024997888, 45182143382891266048, 23598996460570411008, 10881244239337881600, 4387957929278439424, 1529449029610504192, 453861271616356352, 112388402099257344, 22590703343239168, 3540290002485248, 405719790649344, 30236569763840, 1099511627776]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_41_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 432, .negSucc 2889, .ofNat 14100, .negSucc 53358, .ofNat 162700, .negSucc 410022, .ofNat 869484, .negSucc 1572187, .ofNat 2449432, .negSucc 3318196, .ofNat 3945021, .negSucc 4161860, .ofNat 3950697, .negSucc 3431177, .ofNat 2771008, .negSucc 2101957, .ofNat 1498089, .negSucc 998076, .ofNat 622352, .negSucc 369714, .ofNat 215153, .negSucc 123563, .ofNat 67514, .negSucc 32926, .ofNat 13471, .negSucc 4384, .ofNat 1077, .negSucc 185, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 432, .negSucc 2889, .ofNat 14100, .negSucc 53358, .ofNat 162700, .negSucc 410022, .ofNat 869484, .negSucc 1572187, .ofNat 2449432, .negSucc 3318196, .ofNat 3945021, .negSucc 4161860, .ofNat 3950697, .negSucc 3431177, .ofNat 2771008, .negSucc 2101957, .ofNat 1498089, .negSucc 998076, .ofNat 622352, .negSucc 369714, .ofNat 215153, .negSucc 123563, .ofNat 67514, .negSucc 32926, .ofNat 13471, .negSucc 4384, .ofNat 1077, .negSucc 185, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 61, .ofNat 622, .negSucc 4013, .ofNat 18628, .negSucc 65821, .ofNat 182672, .negSucc 403620, .ofNat 706948, .negSucc 946584, .ofNat 841480, .negSucc 97826, .negSucc 1360510, .ofNat 3221635, .negSucc 4865710, .ofNat 5700008, .negSucc 5509077, .ofNat 4541390, .negSucc 3285057, .ofNat 2150144, .negSucc 1306702, .ofNat 734291, .negSucc 355357, .ofNat 116347, .ofNat 10737, .negSucc 54005, .ofNat 49490, .negSucc 29767, .ofNat 13232, .negSucc 4422, .ofNat 1089, .negSucc 186, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 196, .negSucc 1249, .ofNat 5818, .negSucc 21013, .ofNat 61125, .negSucc 146546, .ofNat 293557, .negSucc 494030, .ofNat 696204, .negSucc 808411, .ofNat 741264, .negSucc 473435, .ofNat 93060, .ofNat 231652, .negSucc 348203, .ofNat 216230, .ofNat 71371, .negSucc 358456, .ofNat 526619, .negSucc 548704, .ofNat 469406, .negSucc 351181, .ofNat 236744, .negSucc 144210, .ofNat 77877, .negSucc 36154, .ofNat 13945, .negSucc 4308, .ofNat 1021, .negSucc 173, .ofNat 19, .negSucc 0]
noncomputable def poly6_41_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 432, .negSucc 2889, .ofNat 14100, .negSucc 53358, .ofNat 162700, .negSucc 410022, .ofNat 869484, .negSucc 1572187, .ofNat 2449432, .negSucc 3318196, .ofNat 3945021, .negSucc 4161860, .ofNat 3950697, .negSucc 3431177, .ofNat 2771008, .negSucc 2101957, .ofNat 1498089, .negSucc 998076, .ofNat 622352, .negSucc 369714, .ofNat 215153, .negSucc 123563, .ofNat 67514, .negSucc 32926, .ofNat 13471, .negSucc 4384, .ofNat 1077, .negSucc 185, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 61, .ofNat 622, .negSucc 4013, .ofNat 18628, .negSucc 65821, .ofNat 182672, .negSucc 403620, .ofNat 706948, .negSucc 946584, .ofNat 841480, .negSucc 97826, .negSucc 1360510, .ofNat 3221635, .negSucc 4865710, .ofNat 5700008, .negSucc 5509077, .ofNat 4541390, .negSucc 3285057, .ofNat 2150144, .negSucc 1306702, .ofNat 734291, .negSucc 355357, .ofNat 116347, .ofNat 10737, .negSucc 54005, .ofNat 49490, .negSucc 29767, .ofNat 13232, .negSucc 4422, .ofNat 1089, .negSucc 186, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 196, .negSucc 1249, .ofNat 5818, .negSucc 21013, .ofNat 61125, .negSucc 146546, .ofNat 293557, .negSucc 494030, .ofNat 696204, .negSucc 808411, .ofNat 741264, .negSucc 473435, .ofNat 93060, .ofNat 231652, .negSucc 348203, .ofNat 216230, .ofNat 71371, .negSucc 358456, .ofNat 526619, .negSucc 548704, .ofNat 469406, .negSucc 351181, .ofNat 236744, .negSucc 144210, .ofNat 77877, .negSucc 36154, .ofNat 13945, .negSucc 4308, .ofNat 1021, .negSucc 173, .ofNat 19, .negSucc 0]
noncomputable def poly6_41_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 174, .negSucc 1013, .ofNat 4178, .negSucc 12731, .ofNat 28781, .negSucc 44992, .ofNat 30292, .ofNat 80553, .negSucc 375916, .ofNat 924654, .negSucc 1717513, .ofNat 2634035, .negSucc 3471825, .ofNat 4032484, .negSucc 4209927, .ofNat 4020731, .negSucc 3564088, .ofNat 2956392, .negSucc 2294066, .ofNat 1654418, .negSucc 1103014, .ofNat 683591, .negSucc 402368, .ofNat 231153, .negSucc 130145, .ofNat 69225, .negSucc 32762, .ofNat 13024, .negSucc 4139, .ofNat 1002, .negSucc 172, .ofNat 19, .negSucc 0]
noncomputable def poly6_41_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 432, .negSucc 2889, .ofNat 14100, .negSucc 53358, .ofNat 162700, .negSucc 410022, .ofNat 869484, .negSucc 1572187, .ofNat 2449432, .negSucc 3318196, .ofNat 3945021, .negSucc 4161860, .ofNat 3950697, .negSucc 3431177, .ofNat 2771008, .negSucc 2101957, .ofNat 1498089, .negSucc 998076, .ofNat 622352, .negSucc 369714, .ofNat 215153, .negSucc 123563, .ofNat 67514, .negSucc 32926, .ofNat 13471, .negSucc 4384, .ofNat 1077, .negSucc 185, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 434, .negSucc 2931, .ofNat 14524, .negSucc 56079, .ofNat 175057, .negSucc 451729, .ofNat 975581, .negSucc 1769732, .ofNat 2678730, .negSucc 3302526, .ofNat 3094632, .negSucc 1662056, .negSucc 884134, .ofNat 3815484, .negSucc 6090772, .ofNat 6928911, .negSucc 6238670, .ofNat 4586109, .negSucc 2764710, .ofNat 1336831, .negSucc 461200, .ofNat 19390, .ofNat 168646, .negSucc 223918, .ofNat 206019, .negSucc 151221, .ofNat 90260, .negSucc 43645, .ofNat 16888, .negSucc 5118, .ofNat 1174, .negSucc 191, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 39, .ofNat 388, .negSucc 2417, .ofNat 10820, .negSucc 36799, .ofNat 98110, .negSucc 207855, .ofNat 348829, .negSucc 449767, .ofNat 399727, .negSucc 121979, .negSucc 332281, .ofNat 764234, .negSucc 940078, .ofNat 769170, .negSucc 389308, .ofNat 65900, .ofNat 12230, .ofNat 142854, .negSucc 370195, .ofNat 511740, .negSucc 515694, .ofNat 425902, .negSucc 309882, .ofNat 207852, .negSucc 129630, .ofNat 73127, .negSucc 35681, .ofNat 14393, .negSucc 4595, .ofNat 1107, .negSucc 187, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 61, .ofNat 622, .negSucc 4013, .ofNat 18628, .negSucc 65821, .ofNat 182672, .negSucc 403620, .ofNat 706948, .negSucc 946584, .ofNat 841480, .negSucc 97826, .negSucc 1360510, .ofNat 3221635, .negSucc 4865710, .ofNat 5700008, .negSucc 5509077, .ofNat 4541390, .negSucc 3285057, .ofNat 2150144, .negSucc 1306702, .ofNat 734291, .negSucc 355357, .ofNat 116347, .ofNat 10737, .negSucc 54005, .ofNat 49490, .negSucc 29767, .ofNat 13232, .negSucc 4422, .ofNat 1089, .negSucc 186, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 218, .negSucc 1485, .ofNat 7456, .negSucc 29247, .ofNat 92918, .negSucc 244057, .ofNat 535477, .negSucc 982144, .ofNat 1488495, .negSucc 1797910, .ofNat 1544956, .negSucc 447356, .negSucc 1450630, .ofNat 3676892, .negSucc 5510916, .ofNat 6364477, .negSucc 6093811, .ofNat 5015937, .negSucc 3649786, .ofNat 2412155, .negSucc 1479311, .ofNat 839978, .negSucc 419279, .ofNat 157036, .negSucc 16068, .negSucc 37189, .ofNat 40160, .negSucc 25391, .ofNat 11558, .negSucc 3923, .ofNat 981, .negSucc 171, .ofNat 19, .negSucc 0]
noncomputable def poly6_41_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 196, .negSucc 1249, .ofNat 5818, .negSucc 21013, .ofNat 61125, .negSucc 146546, .ofNat 293557, .negSucc 494030, .ofNat 696204, .negSucc 808411, .ofNat 741264, .negSucc 473435, .ofNat 93060, .ofNat 231652, .negSucc 348203, .ofNat 216230, .ofNat 71371, .negSucc 358456, .ofNat 526619, .negSucc 548704, .ofNat 469406, .negSucc 351181, .ofNat 236744, .negSucc 144210, .ofNat 77877, .negSucc 36154, .ofNat 13945, .negSucc 4308, .ofNat 1021, .negSucc 173, .ofNat 19, .negSucc 0]
noncomputable def poly6_41_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 174, .negSucc 1015, .ofNat 4222, .negSucc 13205, .ofNat 32103, .negSucc 61982, .ofNat 97751, .negSucc 135505, .ofNat 196806, .negSucc 354852, .ofNat 724158, .negSucc 1387584, .ofNat 2295803, .negSucc 3230733, .ofNat 3896954, .negSucc 4091826, .ofNat 3817786, .negSucc 3245793, .ofNat 2578899, .negSucc 1945628, .ofNat 1393151, .negSucc 936837, .ofNat 589698, .negSucc 353714, .ofNat 208571, .negSucc 121852, .ofNat 67678, .negSucc 33373, .ofNat 13716, .negSucc 4459, .ofNat 1090, .negSucc 186, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 430, .negSucc 2845, .ofNat 13626, .negSucc 50036, .ofNat 145710, .negSucc 342563, .ofNat 653425, .negSucc 999464, .ofNat 1169925, .negSucc 876524, .negSucc 76598, .ofNat 1605768, .negSucc 3312520, .ofNat 4675704, .negSucc 5341549, .ofNat 5279917, .negSucc 4704096, .ofNat 3874889, .negSucc 2977694, .ofNat 2126451, .negSucc 1405275, .ofNat 868503, .negSucc 517353, .ofNat 305790, .negSucc 177606, .ofNat 96056, .negSucc 45320, .ofNat 17670, .negSucc 5441, .ofNat 1262, .negSucc 205, .ofNat 21, .negSucc 0]
noncomputable def poly6_41_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 431, .negSucc 2866, .ofNat 13840, .negSucc 51443, .ofNat 152415, .negSucc 367279, .ofNat 727087, .negSucc 1183439, .ofNat 1568161, .negSucc 1648993, .ofNat 1306567, .negSucc 722749, .ofNat 378549, .negSucc 766661, .ofNat 1996573, .negSucc 3636807, .ofNat 4970415, .negSucc 5464358, .ofNat 5061737, .negSucc 4098370, .ofNat 2995646, .negSucc 2021603, .ofNat 1258295, .negSucc 695623, .ofNat 311629, .negSucc 86478, .negSucc 13235, .ofNat 35612, .negSucc 26111, .ofNat 12536, .negSucc 4337, .ofNat 1084, .negSucc 186, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 40, .ofNat 409, .negSucc 2633, .ofNat 12266, .negSucc 43867, .ofNat 124942, .negSucc 289994, .ofNat 556501, .negSucc 889871, .ofNat 1187315, .negSucc 1312214, .ofNat 1172334, .negSucc 785441, .ofNat 274621, .ofNat 202674, .negSucc 527900, .ofNat 645756, .negSucc 552203, .ofNat 287713, .ofNat 59632, .negSucc 373335, .ofNat 559629, .negSucc 592208, .ofNat 510705, .negSucc 380073, .ofNat 251324, .negSucc 148960, .ofNat 78350, .negSucc 35706, .ofNat 13658, .negSucc 4222, .ofNat 1007, .negSucc 172, .ofNat 19, .negSucc 0]
noncomputable def poly6_41_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 63, .ofNat 666, .negSucc 4487, .ofNat 21950, .negSucc 82811, .ofNat 250131, .negSucc 619679, .ofNat 1279671, .negSucc 2226091, .ofNat 3283152, .negSucc 4119446, .ofNat 4407118, .negSucc 4041582, .ofNat 3241171, .negSucc 2412549, .ofNat 1872797, .negSucc 1660795, .ofNat 1587908, .negSucc 1449902, .ofNat 1189463, .negSucc 886137, .ofNat 636709, .negSucc 468520, .ofNat 349454, .negSucc 245083, .ofNat 149931, .negSucc 76165, .ofNat 31088, .negSucc 9884, .ofNat 2352, .negSucc 392, .ofNat 41, .negSucc 1]
noncomputable def poly6_41_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 215, .negSucc 1420, .ofNat 6772, .negSucc 24611, .ofNat 70276, .negSucc 159607, .ofNat 286983, .negSucc 395851, .ofNat 377926, .negSucc 144377, .negSucc 243108, .ofNat 491950, .negSucc 187946, .negSucc 905253, .ofNat 2576429, .negSucc 4201241, .ofNat 5115274, .negSucc 5034530, .ofNat 4176661, .negSucc 3023046, .ofNat 1977535, .negSucc 1201015, .ofNat 670369, .negSucc 314668, .ofNat 89541, .ofNat 27553, .negSucc 63335, .ofNat 53866, .negSucc 31441, .ofNat 13731, .negSucc 4530, .ofNat 1104, .negSucc 187, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 217, .negSucc 1465, .ofNat 7264, .negSucc 28081, .ofNat 87957, .negSucc 228685, .ofNat 501229, .negSucc 934134, .ofNat 1483792, .negSucc 1998646, .ofNat 2245880, .negSucc 2023111, .ofNat 1307760, .negSucc 334843, .negSucc 486795, .ofNat 796086, .negSucc 493062, .negSucc 213597, .ofNat 956447, .negSucc 1433780, .ofNat 1544730, .negSucc 1369292, .ofNat 1057332, .negSucc 732136, .ofNat 458832, .negSucc 258242, .ofNat 127977, .negSucc 54408, .ofNat 19275, .negSucc 5503, .ofNat 1214, .negSucc 193, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 194, .negSucc 1208, .ofNat 5410, .negSucc 18397, .ofNat 49013, .negSucc 103495, .ofNat 171525, .negSucc 210790, .ofNat 146545, .ofNat 101617, .negSucc 576412, .ofNat 1254583, .negSucc 2055745, .ofNat 2875127, .negSucc 3607355, .ofNat 4150585, .negSucc 4412872, .ofNat 4339026, .negSucc 3941581, .ofNat 3304830, .negSucc 2555333, .ofNat 1820595, .negSucc 1196907, .ofNat 732245, .negSucc 424950, .ofNat 239446, .negSucc 131692, .ofNat 68614, .negSucc 32070, .ofNat 12704, .negSucc 4051, .ofNat 988, .negSucc 171, .ofNat 19, .negSucc 0]
noncomputable def poly6_41_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 43, .ofNat 474, .negSucc 3319, .ofNat 16948, .negSucc 67026, .ofNat 213169, .negSucc 558622, .ofNat 1226148, .negSucc 2278971, .ofNat 3611597, .negSucc 4898144, .ofNat 5691030, .negSucc 5657449, .ofNat 4794361, .negSucc 3436853, .ofNat 2040325, .negSucc 922268, .ofNat 168869, .ofNat 274842, .negSucc 481528, .ofNat 506022, .negSucc 413208, .ofNat 283635, .negSucc 178636, .ofNat 114712, .negSucc 77165, .ofNat 49658, .negSucc 27464, .ofNat 12208, .negSucc 4178, .ofNat 1056, .negSucc 184, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 43, .ofNat 475, .negSucc 3342, .ofNat 17206, .negSucc 68899, .ofNat 223019, .negSucc 598416, .ofNat 1353874, .negSucc 2610750, .ofNat 4313475, .negSucc 6097456, .ofNat 7287824, .negSucc 7119908, .ofNat 5135238, .negSucc 1544583, .negSucc 2703045, .ofNat 6269449, .negSucc 8049268, .ofNat 7703223, .negSucc 5763042, .ofNat 3252449, .negSucc 1105895, .negSucc 223571, .ofNat 777704, .negSucc 844879, .ofNat 704194, .negSucc 516416, .ofNat 344005, .negSucc 205869, .ofNat 107794, .negSucc 47997, .ofNat 17669, .negSucc 5208, .ofNat 1179, .negSucc 191, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 42, .ofNat 451, .negSucc 3061, .ofNat 15072, .negSucc 57105, .ofNat 172562, .negSucc 424904, .ofNat 862467, .negSucc 1446556, .ofNat 1985912, .negSucc 2161709, .ofNat 1694041, .negSucc 575139, .negSucc 821894, .ofNat 1906987, .negSucc 2237149, .ofNat 1804235, .negSucc 1007412, .ofNat 341383, .negSucc 70991, .ofNat 139714, .negSucc 322306, .ofNat 435226, .negSucc 430891, .ofNat 355711, .negSucc 266410, .ofNat 188522, .negSucc 124407, .ofNat 73102, .negSucc 36416, .ofNat 14766, .negSucc 4695, .ofNat 1122, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 66, .ofNat 731, .negSucc 5171, .ofNat 26586, .negSucc 105453, .ofNat 334581, .negSucc 868173, .ofNat 1865964, .negSucc 3336660, .ofNat 4936685, .negSucc 5907511, .ofNat 5346425, .negSucc 2778898, .negSucc 1340974, .ofNat 5674796, .negSucc 8692921, .ofNat 9548290, .negSucc 8462559, .ofNat 6376545, .negSucc 4245738, .ofNat 2570709, .negSucc 1404284, .ofNat 621128, .negSucc 122250, .negSucc 139473, .ofNat 214674, .negSucc 179661, .ofNat 110346, .negSucc 52884, .ofNat 20007, .negSucc 5904, .ofNat 1317, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly6_41_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 237, .negSucc 1659, .ofNat 8476, .negSucc 33553, .ofNat 106980, .negSucc 281773, .ofNat 623959, .negSucc 1175386, .ofNat 1895548, .negSucc 2615017, .ofNat 3043297, .negSucc 2850916, .ofNat 1804366, .ofNat 98020, .negSucc 2551093, .ofNat 4986567, .negSucc 6760119, .ofNat 7423758, .negSucc 6933087, .ofNat 5642677, .negSucc 4084406, .ofNat 2690451, .negSucc 1648920, .ofNat 944589, .negSucc 486774, .ofNat 200658, .negSucc 42214, .negSucc 23483, .ofNat 34110, .negSucc 23218, .ofNat 10951, .negSucc 3800, .ofNat 965, .negSucc 170, .ofNat 19, .negSucc 0]
noncomputable def poly6_41_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 238, .negSucc 1681, .ofNat 8710, .negSucc 35149, .ofNat 114789, .negSucc 310824, .ofNat 708901, .negSucc 1374238, .ofNat 2271380, .negSucc 3188881, .ofNat 3750496, .negSucc 3572787, .ofNat 2522460, .negSucc 901339, .negSucc 625387, .ofNat 1375942, .negSucc 1057496, .negSucc 68738, .ofNat 1386275, .negSucc 2318856, .ofNat 2620054, .negSucc 2387403, .ofNat 1877920, .negSucc 1320062, .ofNat 839787, .negSucc 480330, .ofNat 242009, .negSucc 104508, .ofNat 37529, .negSucc 10833, .ofNat 2409, .negSucc 386, .ofNat 40, .negSucc 1]
noncomputable def poly6_41_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 214, .negSucc 1401, .ofNat 6600, .negSucc 23635, .ofNat 66441, .negSucc 148804, .ofNat 265611, .negSucc 370524, .ofNat 379802, .negSucc 230694, .negSucc 24753, .ofNat 175572, .ofNat 55997, .negSucc 808260, .ofNat 1919181, .negSucc 2977102, .ofNat 3575908, .negSucc 3570586, .ofNat 3121998, .negSucc 2519862, .ofNat 1969194, .negSucc 1518184, .ofNat 1133081, .negSucc 794290, .ofNat 518462, .negSucc 322839, .ofNat 198731, .negSucc 120916, .ofNat 68981, .negSucc 34385, .ofNat 14124, .negSucc 4561, .ofNat 1105, .negSucc 187, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 45, .ofNat 518, .negSucc 3791, .ofNat 20224, .negSucc 83498, .ofNat 276832, .negSucc 754369, .ofNat 1714422, .negSucc 3274960, .ofNat 5264487, .negSucc 7067534, .ofNat 7737480, .negSucc 6457375, .ofNat 3111994, .ofNat 1481435, .negSucc 5947899, .ofNat 9094985, .negSucc 10452597, .ofNat 10258856, .negSucc 9060514, .ofNat 7358606, .negSucc 5517354, .ofNat 3815362, .negSucc 2452415, .ofNat 1500569, .negSucc 900309, .ofNat 533055, .negSucc 301127, .ofNat 153585, .negSucc 67169, .ofNat 24168, .negSucc 6888, .ofNat 1488, .negSucc 227, .ofNat 22, .negSucc 0]
noncomputable def poly6_41_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 45, .ofNat 519, .negSucc 3815, .ofNat 20504, .negSucc 85606, .ofNat 288303, .negSucc 802275, .ofNat 1873569, .negSucc 3705117, .ofNat 6224002, .negSucc 8849057, .ofNat 10504979, .negSucc 10075469, .ofNat 7164555, .negSucc 2645882, .negSucc 1557834, .ofNat 3506214, .negSucc 2415887, .negSucc 903999, .ofNat 4671731, .negSucc 7273646, .ofNat 8054212, .negSucc 7317588, .ofNat 5794954, .negSucc 4124778, .ofNat 2658113, .negSucc 1523669, .ofNat 742113, .negSucc 279112, .ofNat 58946, .ofNat 13726, .negSucc 20978, .ofNat 11665, .negSucc 4242, .ofNat 1079, .negSucc 186, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 44, .ofNat 494, .negSucc 3511, .ofNat 18115, .negSucc 72005, .ofNat 228696, .negSucc 593714, .ofNat 1277404, .negSucc 2293052, .ofNat 3432285, .negSucc 4238896, .ofNat 4193571, .negSucc 3059688, .ofNat 1135881, .ofNat 846924, .negSucc 2165202, .ofNat 2534810, .negSucc 2181069, .ofNat 1539343, .negSucc 910908, .ofNat 367795, .ofNat 110661, .negSucc 497738, .ofNat 720946, .negSucc 747202, .ofNat 624368, .negSucc 442875, .ofNat 275877, .negSucc 154208, .ofNat 77640, .negSucc 34598, .ofNat 13185, .negSucc 4107, .ofNat 991, .negSucc 171, .ofNat 19, .negSucc 0]
noncomputable def poly6_41_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 69, .ofNat 798, .negSucc 5901, .ofNat 31740, .negSucc 131891, .ofNat 439343, .negSucc 1201116, .ofNat 2735775, .negSucc 5236011, .ofNat 8442448, .negSucc 11416755, .ofNat 12749024, .negSucc 11305463, .ofNat 7107726, .negSucc 1607957, .negSucc 3039200, .ofNat 5262943, .negSucc 4928966, .ofNat 3127841, .negSucc 1207927, .negSucc 68656, .ofNat 671316, .negSucc 901718, .ofNat 982979, .negSucc 957448, .ofNat 809212, .negSucc 574676, .ofNat 336443, .negSucc 160138, .ofNat 60980, .negSucc 18141, .ofNat 4062, .negSucc 642, .ofNat 64, .negSucc 2]
noncomputable def poly6_41_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 259, .negSucc 1895, .ofNat 10112, .negSucc 41746, .ofNat 138364, .negSucc 376661, .ofNat 853843, .negSucc 1621977, .ofNat 2578383, .negSucc 3388795, .ofNat 3565601, .negSucc 2752185, .ofNat 1069307, .ofNat 777917, .negSucc 1833786, .ofNat 1504884, .ofNat 17551, .negSucc 1892757, .ofNat 3216717, .negSucc 3568514, .ofNat 3115301, .negSucc 2310130, .ofNat 1529630, .negSucc 926795, .ofNat 498263, .negSucc 203551, .ofNat 19773, .ofNat 67405, .negSucc 83091, .ofNat 62089, .negSucc 34221, .ofNat 14461, .negSucc 4669, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 260, .negSucc 1919, .ofNat 10393, .negSucc 43879, .ofNat 150135, .negSucc 426863, .ofNat 1025544, .negSucc 2104153, .ofNat 3706744, .negSucc 5606808, .ofNat 7232935, .negSucc 7817314, .ofNat 6791452, .negSucc 4232211, .ofNat 1017216, .ofNat 1527894, .negSucc 2340378, .ofNat 1220410, .ofNat 1106810, .negSucc 3488901, .ofNat 5010282, .negSucc 5365914, .ofNat 4791943, .negSucc 3746687, .ofNat 2629256, .negSucc 1671299, .ofNat 959084, .negSucc 490728, .ofNat 219915, .negSucc 84517, .ofNat 27188, .negSucc 7104, .ofNat 1448, .negSucc 215, .ofNat 21, .negSucc 0]
noncomputable def poly6_41_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 235, .negSucc 1615, .ofNat 8003, .negSucc 30254, .ofNat 90249, .negSucc 216215, .ofNat 418120, .negSucc 645545, .ofNat 762118, .negSucc 588030, .ofNat 20174, .ofNat 853602, .negSucc 1774998, .ofNat 2502068, .negSucc 3011691, .ofNat 3505380, .negSucc 4182032, .ofNat 4992871, .negSucc 5629900, .ofNat 5760745, .negSucc 5277217, .ofNat 4341979, .negSucc 3242847, .ofNat 2223212, .negSucc 1410690, .ofNat 834356, .negSucc 465665, .ofNat 250222, .negSucc 131325, .ofNat 66299, .negSucc 30650, .ofNat 12194, .negSucc 3934, .ofNat 972, .negSucc 170, .ofNat 19, .negSucc 0]
noncomputable def poly6_41_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 47, .ofNat 564, .negSucc 4309, .ofNat 24018, .negSucc 103766, .ofNat 360807, .negSucc 1034565, .ofNat 2486214, .negSucc 5059731, .ofNat 8769607, .negSucc 12958103, .ofNat 16247222, .negSucc 17046550, .ofNat 14460474, .negSucc 8970375, .ofNat 2283315, .ofNat 3617806, .negSucc 7490003, .ofNat 9167718, .negSucc 9166487, .ofNat 8114977, .negSucc 6504905, .ofNat 4734593, .negSucc 3149259, .ofNat 1962841, .negSucc 1193658, .ofNat 724933, .negSucc 427951, .ofNat 230708, .negSucc 106842, .ofNat 40555, .negSucc 12123, .ofNat 2729, .negSucc 432, .ofNat 43, .negSucc 1]
noncomputable def poly6_41_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 47, .ofNat 565, .negSucc 4334, .ofNat 24322, .negSucc 106155, .ofNat 374409, .negSucc 1094194, .ofNat 2695005, .negSucc 5657408, .ofNat 10188627, .negSucc 15773283, .ofNat 20915911, .negSucc 23460750, .ofNat 21572288, .negSucc 14901029, .ofNat 5121987, .ofNat 4664676, .negSucc 11388382, .ofNat 13414718, .negSucc 11080760, .ofNat 6192619, .negSucc 961279, .negSucc 2959243, .ofNat 4912630, .negSucc 5126054, .ofNat 4280697, .negSucc 3072743, .ofNat 1962724, .negSucc 1139534, .ofNat 608821, .negSucc 299937, .ofNat 134813, .negSucc 54001, .ofNat 18635, .negSucc 5308, .ofNat 1184, .negSucc 191, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 46, .ofNat 539, .negSucc 4005, .ofNat 21628, .negSucc 90139, .ofNat 300874, .negSucc 823382, .ofNat 1874871, .negSucc 3580424, .ofNat 5741309, .negSucc 7671365, .ofNat 8341193, .negSucc 6915439, .ofNat 3405062, .ofNat 1093679, .negSucc 4894084, .ofNat 6678947, .negSucc 6222454, .ofNat 4350991, .negSucc 2259704, .ofNat 780170, .negSucc 100044, .negSucc 35717, .negSucc 36586, .ofNat 118915, .negSucc 162234, .ofNat 179246, .negSucc 179055, .ofNat 158721, .negSucc 119869, .ofNat 74920, .negSucc 37997, .ofNat 15354, .negSucc 4826, .ofNat 1139, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 72, .ofNat 868, .negSucc 6699, .ofNat 37643, .negSucc 163649, .ofNat 571383, .negSucc 1641151, .ofNat 3938530, .negSucc 7970149, .ofNat 13645073, .negSucc 19690101, .ofNat 23593221, .negSucc 22559400, .ofNat 15233050, .negSucc 3045881, .negSucc 10054971, .ofNat 19630661, .negSucc 23170178, .ofNat 21138691, .negSucc 16047032, .ofNat 10553627, .negSucc 6145131, .ofNat 3073275, .negSucc 1042433, .negSucc 214069, .ofNat 826435, .negSucc 928824, .ofNat 730779, .negSucc 450146, .ofNat 224211, .negSucc 91033, .ofNat 29974, .negSucc 7864, .ofNat 1590, .negSucc 232, .ofNat 22, .negSucc 0]
noncomputable def poly6_41_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 23, .ofNat 282, .negSucc 2154, .ofNat 12009, .negSucc 51882, .ofNat 180394, .negSucc 517195, .ofNat 1242597, .negSucc 2527710, .ofNat 4377729, .negSucc 6459730, .ofNat 8076167, .negSucc 8410500, .ofNat 6963521, .negSucc 3877365, .negSucc 127440, .ofNat 4153998, .negSucc 7520109, .ofNat 9853929, .negSucc 10967160, .ofNat 10788331, .negSucc 9460463, .ofNat 7416953, .negSucc 5245227, .ofNat 3412576, .negSucc 2095246, .ofNat 1227812, .negSucc 667659, .ofNat 310278, .negSucc 101822, .ofNat 4495, .ofNat 23107, .negSucc 19708, .ofNat 10082, .negSucc 3644, .ofNat 947, .negSucc 169, .ofNat 19, .negSucc 0]
noncomputable def poly6_41_s41 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 23, .ofNat 283, .negSucc 2179, .ofNat 12313, .negSucc 54271, .ofNat 193995, .negSucc 576802, .ofNat 1451158, .negSucc 3123879, .ofNat 5789884, .negSucc 9252427, .ofNat 12693197, .negSucc 14756692, .ofNat 14114736, .negSucc 10327459, .ofNat 4441016, .ofNat 1251942, .negSucc 4341708, .ofNat 3653849, .ofNat 118052, .negSucc 4943915, .ofNat 8715414, .negSucc 10304825, .ofNat 9799401, .negSucc 8012011, .ofNat 5827239, .negSucc 3831149, .ofNat 2279202, .negSucc 1213068, .ofNat 566433, .negSucc 226555, .ofNat 75551, .negSucc 20347, .ofNat 4244, .negSucc 642, .ofNat 63, .negSucc 2]
noncomputable def poly6_41_s42 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 22, .ofNat 257, .negSucc 1850, .ofNat 9619, .negSucc 38256, .ofNat 120485, .negSucc 306292, .ofNat 633366, .negSucc 1059961, .ofNat 1398254, .negSucc 1338357, .ofNat 630671, .ofNat 647661, .negSucc 1975324, .ofNat 2621643, .negSucc 2147433, .ofNat 777938, .ofNat 714251, .negSucc 1560139, .ofNat 1516594, .negSucc 931839, .ofNat 364643, .negSucc 147077, .ofNat 244531, .negSucc 428053, .ofNat 516681, .negSucc 478396, .ofNat 375636, .negSucc 271348, .ofNat 188322, .negSucc 123598, .ofNat 72716, .negSucc 36315, .ofNat 14751, .negSucc 4694, .ofNat 1122, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 49, .ofNat 612, .negSucc 4873, .ofNat 28328, .negSucc 127782, .ofNat 464530, .negSucc 1394896, .ofNat 3517416, .negSucc 7528523, .ofNat 13758990, .negSucc 21497551, .ofNat 28579244, .negSucc 31851565, .ofNat 28655330, .negSucc 18539745, .ofNat 3913874, .ofNat 11047141, .negSucc 22532888, .ofNat 28715301, .negSucc 29877941, .ofNat 27434348, .negSucc 22924026, .ofNat 17610554, .negSucc 12481976, .ofNat 8230619, .negSucc 5146643, .ofNat 3125812, .negSucc 1861316, .ofNat 1064891, .negSucc 561555, .ofNat 261310, .negSucc 103461, .ofNat 33786, .negSucc 8809, .ofNat 1759, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly6_41_s44 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 49, .ofNat 613, .negSucc 4899, .ofNat 28657, .negSucc 130475, .ofNat 480520, .negSucc 1468104, .ofNat 3785584, .negSucc 8333253, .ofNat 15767314, .negSucc 25702403, .ofNat 35988971, .negSucc 42814787, .ofNat 42152737, .negSucc 32141054, .ofNat 14932425, .ofNat 3576628, .negSucc 16452431, .ofNat 19336820, .negSucc 12592648, .ofNat 616888, .ofNat 10984098, .negSucc 18287102, .ofNat 20284431, .negSucc 18238597, .ofNat 14200430, .negSucc 9855635, .ofNat 6144507, .negSucc 3405317, .ofNat 1630047, .negSucc 637996, .ofNat 180033, .negSucc 19296, .negSucc 14008, .ofNat 10599, .negSucc 4137, .ofNat 1074, .negSucc 186, .ofNat 20, .negSucc 0]
noncomputable def poly6_41_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 48, .ofNat 586, .negSucc 4544, .ofNat 25634, .negSucc 111766, .ofNat 390995, .negSucc 1124084, .ofNat 2697282, .negSucc 5451543, .ofNat 9311766, .negSucc 13396703, .ofNat 16012375, .negSucc 15347907, .ofNat 10658322, .negSucc 3101890, .negSucc 4605127, .ofNat 9691074, .negSucc 10922467, .ofNat 9066871, .negSucc 5980117, .ofNat 3230422, .negSucc 1378748, .ofNat 221416, .ofNat 571813, .negSucc 1099769, .ofNat 1305914, .negSucc 1192324, .ofNat 888188, .negSucc 560031, .ofNat 310216, .negSucc 156928, .ofNat 74241, .negSucc 32429, .ofNat 12466, .negSucc 3959, .ofNat 973, .negSucc 170, .ofNat 19, .negSucc 0]
noncomputable def poly6_41_s46 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 75, .ofNat 941, .negSucc 7567, .ofNat 44343, .negSucc 201291, .ofNat 735015, .negSucc 2212386, .ofNat 5578990, .negSucc 11907041, .ofNat 21616860, .negSucc 33368561, .ofNat 43452425, .negSucc 46725180, .ofNat 39287538, .negSucc 21459071, .negSucc 1339287, .ofNat 21061904, .negSucc 31472322, .ofNat 31330601, .negSucc 24103840, .ofNat 14889396, .negSucc 7284402, .ofNat 2333302, .ofNat 530601, .negSucc 2098767, .ofNat 2766863, .negSucc 2695485, .ofNat 2114668, .negSucc 1361266, .ofNat 720793, .negSucc 312152, .ofNat 109096, .negSucc 30068, .ofNat 6295, .negSucc 939, .ofNat 89, .negSucc 3]

noncomputable def poly6_41 : ℕ → List ℤ
  | 0 => poly6_41_s0
  | 1 => poly6_41_s1
  | 2 => poly6_41_s2
  | 3 => poly6_41_s3
  | 4 => poly6_41_s4
  | 5 => poly6_41_s5
  | 6 => poly6_41_s6
  | 7 => poly6_41_s7
  | 8 => poly6_41_s8
  | 9 => poly6_41_s9
  | 10 => poly6_41_s10
  | 11 => poly6_41_s11
  | 12 => poly6_41_s12
  | 13 => poly6_41_s13
  | 14 => poly6_41_s14
  | 15 => poly6_41_s15
  | 16 => poly6_41_s16
  | 17 => poly6_41_s17
  | 18 => poly6_41_s18
  | 19 => poly6_41_s19
  | 20 => poly6_41_s20
  | 21 => poly6_41_s21
  | 22 => poly6_41_s22
  | 23 => poly6_41_s23
  | 24 => poly6_41_s24
  | 25 => poly6_41_s25
  | 26 => poly6_41_s26
  | 27 => poly6_41_s27
  | 28 => poly6_41_s28
  | 29 => poly6_41_s29
  | 30 => poly6_41_s30
  | 31 => poly6_41_s31
  | 32 => poly6_41_s32
  | 33 => poly6_41_s33
  | 34 => poly6_41_s34
  | 35 => poly6_41_s35
  | 36 => poly6_41_s36
  | 37 => poly6_41_s37
  | 38 => poly6_41_s38
  | 39 => poly6_41_s39
  | 40 => poly6_41_s40
  | 41 => poly6_41_s41
  | 42 => poly6_41_s42
  | 43 => poly6_41_s43
  | 44 => poly6_41_s44
  | 45 => poly6_41_s45
  | 46 => poly6_41_s46
  | 47 => []
  | 48 => polyD6_41
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_41 : OrbitCert where
  a := 6
  b := 41
  k := 1
  n := 47
  node := node6_41
  win := winIdx6_41
  lose := loseIdx6_41
  dist := dist6_41
  poly := poly6_41
  polyD := polyD6_41

theorem orbit6_41_graph : orbit6_41.checkGraph = true := by
  decide +kernel

theorem orbit6_41_harmonic_part1 :
    (List.range' 0 20).all orbit6_41.harmonicAt = true := by
  decide +kernel

theorem orbit6_41_harmonic_part2 :
    (List.range' 20 20).all orbit6_41.harmonicAt = true := by
  decide +kernel

theorem orbit6_41_harmonic_part3 :
    (List.range' 40 7).all orbit6_41.harmonicAt = true := by
  decide +kernel

theorem orbit6_41_harmonic : ∀ i < orbit6_41.n, orbit6_41.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_41.n = 47 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 47)) with h | h | h
  · exact range'_all_apply orbit6_41_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit6_41_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit6_41_harmonic_part3 (by omega) (by omega)

theorem orbit6_41_excess :
    zpolyEq (orbit6_41.excessPoly 9 15 3)
      (zpolyShift 7 (zpolyMulOneSub2W polyR6_41)) = true := by
  decide +kernel

theorem polyR6_41_bern : bernCert polyR6_41 bernR6_41 = true := by
  decide +kernel

theorem polyD6_41_bern : bernCert polyD6_41 bernD6_41 = true := by
  decide +kernel

theorem polyR6_41_quarter : homogQuarter polyR6_41 = (582998624173484028, 34) := by
  decide +kernel

theorem polyD6_41_quarter : homogQuarter polyD6_41 = (7435875747706127267260, 41) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/41} ⊆ S_{6/41}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_41 :
    CoarseGrid 41 ⊆ ReachableOneSubL ((6 : ℝ) / 41) := by
  have hmem : (6, 41) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 41) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/41`. -/
theorem no_schweinsberg_6_41 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 41) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 41)
    (by omega) (by omega) coarseGrid_subset_6_41

theorem fortune_6_41_mem :
    ((17 : ℝ) / 82) ∈ Set.Ioo ((6 : ℝ) / 41) (1 - ((6 : ℝ) / 41)) := by
  constructor <;> norm_num

theorem stake_6_41_lt_boldStake :
    ((11 : ℝ) / 82) < boldStake ((6 : ℝ) / 41) ((17 : ℝ) / 82) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_41 :
    IsValidStake ((6 : ℝ) / 41) ((17 : ℝ) / 82) ((11 : ℝ) / 82) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_41 w :=
  zpolyEval_pos_of_bernCert polyR6_41_bern hw

lemma polyD6_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_41 w :=
  zpolyEval_pos_of_bernCert polyD6_41_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/41` at
`(17/82, 11/82)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_41_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 41) w Q) :
    bellmanExcess w Q ((17 : ℝ) / 82) ((11 : ℝ) / 82) =
      w ^ 7 * (1 - 2 * w) * zpolyEval polyR6_41 w / zpolyEval polyD6_41 w :=
  orbit6_41.excess_eq orbit6_41_graph orbit6_41_harmonic
    (ix := 9) (ip := 15) (im := 3) (by decide) (by decide) (by decide)
    orbit6_41_excess
    (by rw [show orbit6_41.a = 6 from rfl, show orbit6_41.b = 41 from rfl]; norm_num)
    (by rw [show orbit6_41.node 9 = 17 from rfl, show orbit6_41.M = 82 from rfl]; norm_num)
    (by rw [show orbit6_41.node 15 = 28 from rfl, show orbit6_41.M = 82 from rfl]; norm_num)
    (by rw [show orbit6_41.node 3 = 6 from rfl, show orbit6_41.M = 82 from rfl]; norm_num)
    hw (polyD6_41_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_41_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 41) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((17 : ℝ) / 82) ((11 : ℝ) / 82) =
      145749656043371007 / 3717937873853063633630 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_41_eq_rat hw hQ, zpolyEval_quarter polyR6_41_quarter,
    zpolyEval_quarter polyD6_41_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `11/82` strictly beats bold play at `17/82`. -/
theorem bellmanExcess_6_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 41) w Q) :
    0 < bellmanExcess w Q ((17 : ℝ) / 82) ((11 : ℝ) / 82) := by
  rw [bellmanExcess_6_41_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_41_pos hw
  have hD_pos := polyD6_41_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/41) w` has strictly positive
one-step Bellman excess at `(17/82, 11/82)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_41_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 41) w) ((17 : ℝ) / 82) ((11 : ℝ) / 82) :=
  bellmanExcess_6_41_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/41` (used in `Sturm50`). -/
theorem witness_6_41 :
    ∃ x s : ℝ, x ∈ DyadicOver 41 ∧ s ∈ DyadicOver 41 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 41) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 41) w) x s :=
  ⟨((17 : ℝ) / 82), ((11 : ℝ) / 82),
    ⟨1, 17, by push_cast; norm_num⟩,
    ⟨1, 11, by push_cast; norm_num⟩,
    by norm_num, stake_6_41_lt_boldStake, fun _ hw => boldValue_6_41_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/41` (used in `Sturm50`). -/
theorem valid_witness_6_41 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 41) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 41) w) x s :=
  ⟨((17 : ℝ) / 82), ⟨by norm_num, by norm_num⟩, ((11 : ℝ) / 82), isValidStake_6_41,
    fun _ hw => boldValue_6_41_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

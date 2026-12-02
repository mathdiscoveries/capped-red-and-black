module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/37`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 27/74` and stake `s = 15/74` (bold stake `8/37`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 40 states `node i / 74`
(`74 = 2^1 · 37`). Each state's bold value is `poly i / D` with `D` of degree
38; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 31. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_37 : ℕ → ℕ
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
  | 14 => 27
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 43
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
  | 34 => 62
  | 35 => 64
  | 36 => 66
  | 37 => 68
  | 38 => 70
  | 39 => 72
  | 40 => 0
  | 41 => 74
  | _ => 0

noncomputable def winIdx8_37 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 12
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
  | 31 => 41
  | 32 => 41
  | 33 => 41
  | 34 => 41
  | 35 => 41
  | 36 => 41
  | 37 => 41
  | 38 => 41
  | 39 => 41
  | _ => 40

noncomputable def loseIdx8_37 : ℕ → ℕ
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
  | 32 => 24
  | 33 => 25
  | 34 => 27
  | 35 => 29
  | 36 => 31
  | 37 => 34
  | 38 => 36
  | 39 => 38
  | _ => 40

noncomputable def dist8_37 : ℕ → ℕ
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
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | 35 => 1
  | 36 => 1
  | 37 => 1
  | 38 => 1
  | 39 => 1
  | _ => 0

/-- Common denominator `D` (degree 38) of every orbit value. -/
noncomputable def polyD8_37 : List ℤ := [.ofNat 1, .negSucc 14, .ofNat 114, .negSucc 575, .ofNat 2158, .negSucc 6358, .ofNat 15303, .negSucc 30900, .ofNat 53504, .negSucc 80962, .ofNat 109057, .negSucc 133387, .ofNat 151843, .negSucc 166270, .ofNat 182164, .negSucc 205928, .ofNat 241074, .negSucc 286030, .ofNat 335380, .negSucc 383224, .ofNat 425735, .negSucc 461067, .ofNat 487373, .negSucc 501004, .ofNat 496885, .negSucc 471055, .ofNat 423251, .negSucc 357360, .ofNat 280268, .negSucc 200778, .ofNat 128573, .negSucc 71811, .ofNat 34081, .negSucc 13361, .ofNat 4188, .negSucc 1004, .ofNat 173, .negSucc 18, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 31). -/
noncomputable def polyR8_37 : List ℤ := [.ofNat 1, .negSucc 15, .ofNat 125, .negSucc 630, .ofNat 2302, .negSucc 6447, .ofNat 14424, .negSucc 26575, .ofNat 41557, .negSucc 57077, .ofNat 71666, .negSucc 85457, .ofNat 98926, .negSucc 111060, .ofNat 119434, .negSucc 122304, .ofNat 120373, .negSucc 116087, .ofNat 111310, .negSucc 105924, .ofNat 98499, .negSucc 87598, .ofNat 72602, .negSucc 54336, .ofNat 35465, .negSucc 19500, .ofNat 8737, .negSucc 3078, .ofNat 817, .negSucc 152, .ofNat 18, .negSucc 0]

noncomputable def bernR8_37 : List ℕ := [987959, 36713172, 662574740, 7736962440, 65702781680, 432365666080, 2293987385408, 10080091921536, 37392586510080, 118762327639040, 326394690120704, 782451292985344, 1646032616550400, 3052191618449408, 5004072369750016, 7267986048712704, 9359701211807744, 10685760843546624, 10802956064260096, 9649647055273984, 7590081558740992, 5232468827308032, 3141696434995200, 1629431311368192, 722148821827584, 269603150233600, 83165330800640, 20632754454528, 3956470185984, 550292684800, 49392123904, 2147483648]

noncomputable def bernD8_37 : List ℕ := [1750312935, 66511891530, 1242994755132, 15216531345432, 137128596870720, 969296393835840, 5591575558184512, 27044559152004608, 111817912337026816, 400964930608714240, 1260871495477524480, 3507110320878467072, 8687431752778477568, 19267660473721225216, 38423850382791000064, 69125681588254375936, 112468946243071574016, 165793805487856680960, 221699533686893182976, 269085978831904833536, 296468280358643695616, 296362323048084275200, 268524417771502567424, 220175544471491969024, 163010991212644532224, 108658517204619231232, 64968143371988107264, 34682428343193698304, 16435313546511777792, 6863946961813241856, 2503614615980605440, 788434110816190464, 211203062570680320, 47180464854663168, 8551417325289472, 1208088401018880, 124794569752576, 8383776161792, 274877906944]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_37_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 45, .negSucc 93, .negSucc 79, .ofNat 1356, .negSucc 5695, .ofNat 16143, .negSucc 36098, .ofNat 68215, .negSucc 113401, .ofNat 170022, .negSucc 233299, .ofNat 295782, .negSucc 349373, .ofNat 387643, .negSucc 406532, .ofNat 404019, .negSucc 380520, .ofNat 339609, .negSucc 286919, .ofNat 227913, .negSucc 167357, .ofNat 110685, .negSucc 63975, .ofNat 31351, .negSucc 12634, .ofNat 4049, .negSucc 987, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 45, .negSucc 93, .negSucc 79, .ofNat 1356, .negSucc 5695, .ofNat 16143, .negSucc 36098, .ofNat 68215, .negSucc 113401, .ofNat 170022, .negSucc 233299, .ofNat 295782, .negSucc 349373, .ofNat 387643, .negSucc 406532, .ofNat 404019, .negSucc 380520, .ofNat 339609, .negSucc 286919, .ofNat 227913, .negSucc 167357, .ofNat 110685, .negSucc 63975, .ofNat 31351, .negSucc 12634, .ofNat 4049, .negSucc 987, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 55, .ofNat 401, .negSucc 1923, .ofNat 6902, .negSucc 19663, .ofNat 46305, .negSucc 92859, .ofNat 162515, .negSucc 253405, .ofNat 358208, .negSucc 465531, .ofNat 562545, .negSucc 638021, .ofNat 684504, .negSucc 698341, .ofNat 678478, .negSucc 626452, .ofNat 548239, .negSucc 454970, .ofNat 359893, .negSucc 273170, .ofNat 199062, .negSucc 137520, .ofNat 87778, .negSucc 50085, .ofNat 24682, .negSucc 10147, .ofNat 3354, .negSucc 850, .ofNat 155, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 45, .negSucc 93, .negSucc 79, .ofNat 1356, .negSucc 5695, .ofNat 16143, .negSucc 36098, .ofNat 68215, .negSucc 113401, .ofNat 170022, .negSucc 233299, .ofNat 295782, .negSucc 349373, .ofNat 387643, .negSucc 406532, .ofNat 404019, .negSucc 380520, .ofNat 339609, .negSucc 286919, .ofNat 227913, .negSucc 167357, .ofNat 110685, .negSucc 63975, .ofNat 31351, .negSucc 12634, .ofNat 4049, .negSucc 987, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 24, .ofNat 158, .negSucc 653, .ofNat 1952, .negSucc 4356, .ofNat 7194, .negSucc 7778, .ofNat 1142, .ofNat 18751, .negSucc 56595, .ofNat 113423, .negSucc 185460, .ofNat 264688, .negSucc 341111, .ofNat 406137, .negSucc 455014, .ofNat 486337, .negSucc 499225, .ofNat 491708, .negSucc 462281, .ofNat 412442, .negSucc 346952, .ofNat 272318, .negSucc 195997, .ofNat 126356, .negSucc 71046, .ofNat 33896, .negSucc 13333, .ofNat 4186, .negSucc 1004, .ofNat 173, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 40, .ofNat 288, .negSucc 1362, .ofNat 4861, .negSucc 13916, .ofNat 33380, .negSucc 69217, .ofNat 127084, .negSucc 210236, .ofNat 317324, .negSucc 441080, .ofNat 569185, .negSucc 687199, .ofNat 781850, .negSucc 842999, .ofNat 864595, .negSucc 845336, .ofNat 788716, .negSucc 701964, .ofNat 594963, .negSucc 479726, .ofNat 368961, .negSucc 272535, .ofNat 194305, .negSucc 132712, .ofNat 84692, .negSucc 48671, .ofNat 24216, .negSucc 10041, .ofNat 3339, .negSucc 849, .ofNat 155, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 55, .ofNat 401, .negSucc 1923, .ofNat 6902, .negSucc 19663, .ofNat 46305, .negSucc 92859, .ofNat 162515, .negSucc 253405, .ofNat 358208, .negSucc 465531, .ofNat 562545, .negSucc 638021, .ofNat 684504, .negSucc 698341, .ofNat 678478, .negSucc 626452, .ofNat 548239, .negSucc 454970, .ofNat 359893, .negSucc 273170, .ofNat 199062, .negSucc 137520, .ofNat 87778, .negSucc 50085, .ofNat 24682, .negSucc 10147, .ofNat 3354, .negSucc 850, .ofNat 155, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 91, .negSucc 447, .ofNat 1725, .negSucc 5461, .ofNat 14576, .negSucc 33187, .ofNat 64981, .negSucc 110284, .ofNat 164086, .negSucc 217694, .ofNat 263741, .negSucc 299849, .ofNat 326893, .negSucc 344076, .ofNat 347657, .negSucc 335457, .ofNat 311113, .negSucc 281785, .ofNat 252060, .negSucc 221780, .ofNat 189627, .negSucc 156440, .ofNat 124228, .negSucc 93867, .ofNat 65550, .negSucc 40630, .ofNat 21465, .negSucc 9313, .ofNat 3200, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 45, .negSucc 93, .negSucc 79, .ofNat 1356, .negSucc 5695, .ofNat 16143, .negSucc 36098, .ofNat 68215, .negSucc 113401, .ofNat 170022, .negSucc 233299, .ofNat 295782, .negSucc 349373, .ofNat 387643, .negSucc 406532, .ofNat 404019, .negSucc 380520, .ofNat 339609, .negSucc 286919, .ofNat 227913, .negSucc 167357, .ofNat 110685, .negSucc 63975, .ofNat 31351, .negSucc 12634, .ofNat 4049, .negSucc 987, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 25, .ofNat 172, .negSucc 755, .ofNat 2463, .negSucc 6327, .ofNat 13405, .negSucc 24327, .ofNat 39230, .negSucc 58122, .ofNat 81256, .negSucc 109093, .ofNat 142218, .negSucc 181211, .ofNat 225857, .negSucc 273649, .ofNat 319440, .negSucc 357310, .ofNat 382830, .negSucc 393238, .ofNat 386582, .negSucc 362332, .ofNat 322887, .negSucc 273032, .ofNat 217631, .negSucc 160784, .ofNat 107197, .negSucc 62503, .ofNat 30881, .negSucc 12528, .ofNat 4034, .negSucc 986, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 24, .ofNat 158, .negSucc 653, .ofNat 1952, .negSucc 4356, .ofNat 7194, .negSucc 7778, .ofNat 1142, .ofNat 18751, .negSucc 56595, .ofNat 113423, .negSucc 185460, .ofNat 264688, .negSucc 341111, .ofNat 406137, .negSucc 455014, .ofNat 486337, .negSucc 499225, .ofNat 491708, .negSucc 462281, .ofNat 412442, .negSucc 346952, .ofNat 272318, .negSucc 195997, .ofNat 126356, .negSucc 71046, .ofNat 33896, .negSucc 13333, .ofNat 4186, .negSucc 1004, .ofNat 173, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 40, .ofNat 288, .negSucc 1362, .ofNat 4861, .negSucc 13916, .ofNat 33380, .negSucc 69217, .ofNat 127084, .negSucc 210236, .ofNat 317324, .negSucc 441080, .ofNat 569185, .negSucc 687199, .ofNat 781850, .negSucc 842999, .ofNat 864595, .negSucc 845336, .ofNat 788716, .negSucc 701964, .ofNat 594963, .negSucc 479726, .ofNat 368961, .negSucc 272535, .ofNat 194305, .negSucc 132712, .ofNat 84692, .negSucc 48671, .ofNat 24216, .negSucc 10041, .ofNat 3339, .negSucc 849, .ofNat 155, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 55, .ofNat 401, .negSucc 1923, .ofNat 6902, .negSucc 19663, .ofNat 46305, .negSucc 92859, .ofNat 162515, .negSucc 253405, .ofNat 358208, .negSucc 465531, .ofNat 562545, .negSucc 638021, .ofNat 684504, .negSucc 698341, .ofNat 678478, .negSucc 626452, .ofNat 548239, .negSucc 454970, .ofNat 359893, .negSucc 273170, .ofNat 199062, .negSucc 137520, .ofNat 87778, .negSucc 50085, .ofNat 24682, .negSucc 10147, .ofNat 3354, .negSucc 850, .ofNat 155, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 88, .negSucc 402, .ofNat 1388, .negSucc 3798, .ofNat 8530, .negSucc 15969, .ofNat 24970, .negSucc 31915, .ofNat 30730, .negSucc 14380, .negSucc 22413, .ofNat 80638, .negSucc 155981, .ofNat 239883, .negSucc 322028, .ofNat 393343, .negSucc 448076, .ofNat 483688, .negSucc 498801, .ofNat 491801, .negSucc 461907, .ofNat 411225, .negSucc 344957, .ofNat 269968, .negSucc 193878, .ofNat 124886, .negSucc 70274, .ofNat 33599, .negSucc 13254, .ofNat 4173, .negSucc 1003, .ofNat 173, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 89, .negSucc 417, .ofNat 1505, .negSucc 4430, .ofNat 11186, .negSucc 25174, .ofNat 52068, .negSucc 100683, .ofNat 182475, .negSucc 307718, .ofNat 478725, .negSucc 684330, .ofNat 901137, .negSucc 1101919, .ofNat 1264741, .negSucc 1375578, .ofNat 1424912, .negSucc 1405760, .ofNat 1317967, .negSucc 1173797, .ofNat 996597, .negSucc 811965, .ofNat 638870, .negSucc 486344, .ofNat 355597, .negSucc 244900, .ofNat 154157, .negSucc 85620, .ofNat 40502, .negSucc 15764, .ofNat 4869, .negSucc 1140, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly8_37_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 91, .negSucc 447, .ofNat 1725, .negSucc 5461, .ofNat 14576, .negSucc 33187, .ofNat 64981, .negSucc 110284, .ofNat 164086, .negSucc 217694, .ofNat 263741, .negSucc 299849, .ofNat 326893, .negSucc 344076, .ofNat 347657, .negSucc 335457, .ofNat 311113, .negSucc 281785, .ofNat 252060, .negSucc 221780, .ofNat 189627, .negSucc 156440, .ofNat 124228, .negSucc 93867, .ofNat 65550, .negSucc 40630, .ofNat 21465, .negSucc 9313, .ofNat 3200, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 58, .negSucc 174, .ofNat 231, .ofNat 577, .negSucc 4541, .ofNat 15955, .negSucc 40172, .ofNat 80680, .negSucc 135511, .ofNat 196190, .negSucc 251236, .ofNat 292223, .negSucc 317127, .ofNat 328233, .negSucc 327794, .ofNat 316937, .negSucc 298112, .ofNat 276105, .negSucc 254713, .ofNat 233262, .negSucc 208204, .ofNat 178222, .negSucc 146151, .ofNat 115681, .negSucc 87907, .ofNat 62216, .negSucc 39183, .ofNat 20997, .negSucc 9207, .ofNat 3185, .negSucc 831, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 45, .negSucc 93, .negSucc 79, .ofNat 1356, .negSucc 5695, .ofNat 16143, .negSucc 36098, .ofNat 68215, .negSucc 113401, .ofNat 170022, .negSucc 233299, .ofNat 295782, .negSucc 349373, .ofNat 387643, .negSucc 406532, .ofNat 404019, .negSucc 380520, .ofNat 339609, .negSucc 286919, .ofNat 227913, .negSucc 167357, .ofNat 110685, .negSucc 63975, .ofNat 31351, .negSucc 12634, .ofNat 4049, .negSucc 987, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 25, .ofNat 172, .negSucc 756, .ofNat 2474, .negSucc 6382, .ofNat 13544, .negSucc 24341, .ofNat 37794, .negSucc 51070, .ofNat 59417, .negSucc 56851, .ofNat 37904, .ofNat 405, .negSucc 57566, .ofNat 129672, .negSucc 209641, .ofNat 287845, .negSucc 354186, .ofNat 400937, .negSucc 423969, .ofNat 422207, .negSucc 397242, .ofNat 353496, .negSucc 297201, .ofNat 234486, .negSucc 170845, .ofNat 112157, .negSucc 64445, .ofNat 31457, .negSucc 12649, .ofNat 4050, .negSucc 987, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 24, .ofNat 157, .negSucc 642, .ofNat 1897, .negSucc 4217, .ofNat 7180, .negSucc 9214, .ofNat 8194, .negSucc 3087, .negSucc 4353, .ofNat 9109, .negSucc 3843, .negSucc 18735, .ofNat 62210, .negSucc 122944, .ofNat 190141, .negSucc 250679, .ofNat 294950, .negSucc 318843, .ofNat 322258, .negSucc 307687, .ofNat 279576, .negSucc 242514, .ofNat 199273, .negSucc 151686, .ofNat 103614, .negSucc 61430, .ofNat 30652, .negSucc 12497, .ofNat 4032, .negSucc 986, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 40, .ofNat 284, .negSucc 1302, .ofNat 4404, .negSucc 11591, .ofNat 24554, .negSucc 42651, .ofNat 61115, .negSucc 71071, .ofNat 61949, .negSucc 25159, .negSucc 42428, .ofNat 136540, .negSucc 246226, .ofNat 357567, .negSucc 457930, .ofNat 537509, .negSucc 588103, .ofNat 602966, .negSucc 579728, .ofNat 523483, .negSucc 445902, .ofNat 360528, .negSucc 277927, .ofNat 203870, .negSucc 140606, .ofNat 89192, .negSucc 50551, .ofNat 24788, .negSucc 10162, .ofNat 3355, .negSucc 850, .ofNat 155, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 56, .ofNat 412, .negSucc 1978, .ofNat 7041, .negSucc 19677, .ofNat 44869, .negSucc 85807, .ofNat 140676, .negSucc 201163, .ofNat 253894, .negSucc 283914, .ofNat 279121, .negSucc 234699, .ofNat 155422, .negSucc 53185, .negSucc 58538, .ofNat 167723, .negSucc 262312, .ofNat 329569, .negSucc 360236, .ofNat 353358, .negSucc 315770, .ofNat 257750, .negSucc 190264, .ofNat 124575, .negSucc 70644, .ofNat 33838, .negSucc 13329, .ofNat 4186, .negSucc 1004, .ofNat 173, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 86, .negSucc 375, .ofNat 1205, .negSucc 2986, .ofNat 5924, .negSucc 9660, .ofNat 13419, .negSucc 16942, .ofNat 21809, .negSucc 31989, .ofNat 52933, .negSucc 89380, .ofNat 142902, .negSucc 210265, .ofNat 283771, .negSucc 353905, .ofNat 413075, .negSucc 457663, .ofNat 486761, .negSucc 499132, .ofNat 492082, .negSucc 463498, .ofNat 414437, .negSucc 349302, .ofNat 274437, .negSucc 197467, .ofNat 127128, .negSucc 71343, .ofNat 33975, .negSucc 13346, .ofNat 4187, .negSucc 1004, .ofNat 173, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 86, .negSucc 373, .ofNat 1176, .negSucc 2779, .ofNat 4962, .negSucc 6396, .ofNat 4771, .ofNat 1914, .negSucc 13826, .ofNat 29602, .negSucc 48835, .ofNat 74074, .negSucc 109128, .ofNat 154465, .negSucc 204308, .ofNat 249271, .negSucc 282682, .ofNat 304171, .negSucc 316085, .ofNat 316883, .negSucc 300330, .ofNat 262724, .negSucc 209817, .ofNat 155152, .negSucc 111243, .ofNat 82117, .negSucc 63247, .ofNat 47743, .negSucc 32385, .ofNat 18493, .negSucc 8511, .ofNat 3048, .negSucc 814, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 87, .negSucc 387, .ofNat 1268, .negSucc 3136, .ofNat 5750, .negSucc 6621, .negSucc 987, .ofNat 28880, .negSucc 91288, .ofNat 198226, .negSucc 347872, .ofNat 523890, .negSucc 701183, .ofNat 856490, .negSucc 974868, .ofNat 1047388, .negSucc 1065706, .ofNat 1023145, .negSucc 922631, .ofNat 781429, .negSucc 625236, .ofNat 476623, .negSucc 348004, .ofNat 242715, .negSucc 159748, .ofNat 97233, .negSucc 53302, .ofNat 25516, .negSucc 10301, .ofNat 3372, .negSucc 851, .ofNat 155, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 72, .negSucc 278, .ofNat 770, .negSucc 1595, .ofNat 2645, .negSucc 4082, .ofNat 7591, .negSucc 17488, .ofNat 39754, .negSucc 78180, .ofNat 130544, .negSucc 189212, .ofNat 246463, .negSucc 298509, .ofNat 343175, .negSucc 374796, .ofNat 385002, .negSucc 370465, .ofNat 338185, .negSucc 300583, .ofNat 265636, .negSucc 233185, .ofNat 199916, .negSucc 164987, .ofNat 130188, .negSucc 97201, .ofNat 66997, .negSucc 41098, .ofNat 21571, .negSucc 9328, .ofNat 3201, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 56, .negSucc 148, .ofNat 59, .ofNat 1342, .negSucc 7131, .ofNat 23195, .negSucc 57937, .ofNat 120457, .negSucc 217715, .ofNat 351639, .negSucc 516723, .ofNat 699104, .negSucc 878455, .ofNat 1032799, .negSucc 1143549, .ofNat 1198195, .negSucc 1191072, .ofNat 1124149, .negSucc 1007049, .ofNat 854442, .negSucc 682190, .ofNat 505956, .negSucc 342018, .ofNat 206012, .negSucc 107961, .ofNat 48035, .negSucc 17671, .ofNat 5209, .negSucc 1178, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly8_37_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 200, .negSucc 954, .ofNat 3402, .negSucc 9601, .ofNat 22335, .negSucc 44074, .ofNat 75527, .negSucc 114628, .ofNat 156770, .negSucc 196230, .ofNat 228254, .negSucc 250906, .ofNat 265863, .negSucc 277396, .ofNat 289865, .negSucc 305244, .ofNat 322564, .negSucc 339203, .ofNat 352099, .negSucc 357613, .ofNat 351672, .negSucc 331723, .ofNat 298718, .negSucc 256177, .ofNat 207570, .negSucc 155824, .ofNat 105255, .negSucc 61927, .ofNat 30760, .negSucc 12512, .ofNat 4033, .negSucc 986, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 26, .ofNat 184, .negSucc 825, .ofNat 2709, .negSucc 6823, .ofNat 13489, .negSucc 20765, .ofNat 23167, .negSucc 12008, .negSucc 21962, .ofNat 84456, .negSucc 173862, .ofNat 280148, .negSucc 387938, .ofNat 482855, .negSucc 557107, .ofNat 610472, .negSucc 646401, .ofNat 666719, .negSucc 668675, .ofNat 646302, .negSucc 595147, .ofNat 516880, .negSucc 419997, .ofNat 316629, .negSucc 218739, .ofNat 135972, .negSucc 74290, .ofNat 34732, .negSucc 13487, .ofNat 4204, .negSucc 1005, .ofNat 173, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 43, .ofNat 328, .negSucc 1631, .ofNat 6055, .negSucc 17815, .ofNat 43332, .negSucc 89948, .ofNat 163713, .negSucc 267373, .ofNat 399270, .negSucc 552720, .ofNat 715976, .negSucc 873725, .ofNat 1010158, .negSucc 1111482, .ofNat 1166919, .negSucc 1170085, .ofNat 1121828, .negSucc 1031086, .ofNat 910952, .negSucc 773444, .ofNat 628787, .negSucc 488159, .ofNat 363569, .negSucc 262970, .ofNat 186411, .negSucc 128212, .ofNat 82812, .negSucc 48099, .ofNat 24095, .negSucc 10025, .ofNat 3338, .negSucc 849, .ofNat 155, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 60, .ofNat 472, .negSucc 2435, .ofNat 9366, .negSucc 28503, .ofNat 71435, .negSucc 151776, .ofNat 279841, .negSucc 456538, .ofNat 669815, .negSucc 895528, .ofNat 1102861, .negSucc 1262776, .ofNat 1355989, .negSucc 1375711, .ofNat 1324307, .negSucc 1209096, .ofNat 1042618, .negSucc 845122, .ofNat 642973, .negSucc 461505, .ofNat 317293, .negSucc 214482, .ofNat 146318, .negSucc 100723, .ofNat 67219, .negSucc 40929, .ofNat 21500, .negSucc 9315, .ofNat 3200, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 100, .negSucc 476, .ofNat 1696, .negSucc 4777, .ofNat 11111, .negSucc 21989, .ofNat 37919, .negSucc 57882, .ofNat 78695, .negSucc 94635, .ofNat 98044, .negSucc 81347, .ofNat 39850, .ofNat 26354, .negSucc 112093, .ofNat 208006, .negSucc 302296, .ofNat 383756, .negSucc 445003, .ofNat 483357, .negSucc 498520, .ofNat 490210, .negSucc 458695, .ofNat 406880, .negSucc 340488, .ofNat 266379, .negSucc 191636, .ofNat 123817, .negSucc 69898, .ofNat 33507, .negSucc 13240, .ofNat 4172, .negSucc 1003, .ofNat 173, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 100, .negSucc 475, .ofNat 1683, .negSucc 4702, .ofNat 10898, .negSucc 22013, .ofNat 41132, .negSucc 75328, .ofNat 138925, .negSucc 253556, .ofNat 441358, .negSucc 712369, .ofNat 1053927, .negSucc 1431002, .ofNat 1798748, .negSucc 2117389, .ofNat 2357637, .negSucc 2496319, .ofNat 2514587, .negSucc 2406844, .ofNat 2191434, .negSucc 1907670, .ofNat 1598745, .negSucc 1295683, .ofNat 1013971, .negSucc 759824, .ofNat 537250, .negSucc 351314, .ofNat 207392, .negSucc 107629, .ofNat 47755, .negSucc 17585, .ofNat 5195, .negSucc 1177, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly8_37_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 101, .negSucc 491, .ofNat 1807, .negSucc 5309, .ofNat 12937, .negSucc 26659, .ofNat 46776, .negSucc 69288, .ofNat 83977, .negSucc 76144, .ofNat 33908, .ofNat 42454, .negSucc 137592, .ofNat 229747, .negSucc 303898, .ofNat 355654, .negSucc 382591, .ofNat 376574, .negSucc 329732, .ofNat 247583, .negSucc 151395, .ofNat 65215, .negSucc 1936, .negSucc 37953, .ofNat 58347, .negSucc 62184, .ofNat 52878, .negSucc 36579, .ofNat 20477, .negSucc 9141, .ofNat 3181, .negSucc 831, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 12, .ofNat 84, .negSucc 347, .ofNat 1003, .negSucc 2001, .ofNat 2299, .ofNat 1036, .negSucc 12905, .ofNat 38639, .negSucc 81098, .ofNat 138011, .negSucc 201157, .ofNat 258214, .negSucc 296996, .ofNat 310841, .negSucc 302185, .ofNat 281231, .negSucc 259729, .ofNat 244584, .negSucc 236032, .ofNat 230235, .negSucc 222339, .ofNat 208281, .negSucc 186510, .ofNat 159386, .negSucc 131644, .ofNat 106387, .negSucc 83126, .ofNat 60301, .negSucc 38609, .ofNat 20876, .negSucc 9191, .ofNat 3184, .negSucc 831, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 11, .ofNat 67, .negSucc 203, .ofNat 198, .ofNat 1328, .negSucc 8567, .ofNat 30247, .negSucc 79776, .ofNat 172699, .negSucc 322029, .ofNat 533256, .negSucc 800147, .ofNat 1102426, .negSucc 1407537, .ofNat 1677955, .negSucc 1880566, .ofNat 1992371, .negSucc 2001624, .ofNat 1908689, .negSucc 1727179, .ofNat 1480971, .negSucc 1197023, .ofNat 901227, .negSucc 620061, .ofNat 380673, .negSucc 203288, .ofNat 92021, .negSucc 34355, .ofNat 10246, .negSucc 2338, .ofNat 383, .negSucc 39, .ofNat 2]
noncomputable def poly8_37_s36 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 29, .ofNat 228, .negSucc 1152, .ofNat 4331, .negSucc 12832, .ofNat 31192, .negSucc 64001, .ofNat 113413, .negSucc 176764, .ofNat 245635, .negSucc 306718, .ofNat 344523, .negSucc 345662, .ofNat 303362, .negSucc 219424, .ofNat 102626, .ofNat 34069, .negSucc 174922, .ofNat 302828, .negSucc 403024, .ofNat 467293, .negSucc 494504, .ofNat 487726, .negSucc 452020, .ofNat 394520, .negSucc 324117, .ofNat 249507, .negSucc 177747, .ofNat 114675, .negSucc 65142, .ofNat 31594, .negSucc 12666, .ofNat 4051, .negSucc 987, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 28, .ofNat 211, .negSucc 1007, .ofNat 3509, .negSucc 9363, .ofNat 19604, .negSucc 32163, .ofNat 39562, .negSucc 29417, .negSucc 10680, .ofNat 85722, .negSucc 187325, .ofNat 293101, .negSucc 373046, .ofNat 401909, .negSucc 371952, .ofNat 297386, .negSucc 205580, .ofNat 121089, .negSucc 54881, .ofNat 5200, .ofNat 34798, .negSucc 70383, .ofNat 102093, .negSucc 125158, .ofNat 132220, .negSucc 119328, .ofNat 90754, .negSucc 57350, .ofNat 29662, .negSucc 12325, .ofNat 4013, .negSucc 985, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly8_37_s38 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 46, .ofNat 372, .negSucc 1956, .ofNat 7642, .negSucc 23522, .ofNat 59328, .negSucc 126094, .ofNat 230919, .negSucc 371140, .ofNat 531457, .negSucc 685741, .ofNat 803085, .negSucc 856456, .ofNat 831189, .negSucc 728715, .ofNat 563125, .negSucc 354587, .ofNat 126388, .ofNat 94526, .negSucc 280117, .ofNat 409250, .negSucc 474424, .ofNat 481226, .negSucc 442861, .ofNat 375485, .negSucc 295386, .ofNat 216264, .negSucc 146986, .ofNat 91644, .negSucc 51244, .ofNat 24925, .negSucc 10179, .ofNat 3356, .negSucc 850, .ofNat 155, .negSucc 17, .ofNat 1]
noncomputable def poly8_37_s39 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 64, .ofNat 533, .negSucc 2904, .ofNat 11757, .negSucc 37523, .ofNat 98154, .negSucc 216323, .ofNat 410518, .negSucc 683022, .ofNat 1011655, .negSucc 1350586, .ofNat 1640670, .negSucc 1825812, .ofNat 1869810, .negSucc 1765833, .ofNat 1532915, .negSucc 1203743, .ofNat 816356, .negSucc 415086, .ofNat 51091, .ofNat 228300, .negSucc 396301, .ofNat 454646, .negSucc 427202, .ofNat 347291, .negSucc 247620, .ofNat 154290, .negSucc 82982, .ofNat 37852, .negSucc 14315, .ofNat 4358, .negSucc 1023, .ofNat 174, .negSucc 18, .ofNat 1]

noncomputable def poly8_37 : ℕ → List ℤ
  | 0 => poly8_37_s0
  | 1 => poly8_37_s1
  | 2 => poly8_37_s2
  | 3 => poly8_37_s3
  | 4 => poly8_37_s4
  | 5 => poly8_37_s5
  | 6 => poly8_37_s6
  | 7 => poly8_37_s7
  | 8 => poly8_37_s8
  | 9 => poly8_37_s9
  | 10 => poly8_37_s10
  | 11 => poly8_37_s11
  | 12 => poly8_37_s12
  | 13 => poly8_37_s13
  | 14 => poly8_37_s14
  | 15 => poly8_37_s15
  | 16 => poly8_37_s16
  | 17 => poly8_37_s17
  | 18 => poly8_37_s18
  | 19 => poly8_37_s19
  | 20 => poly8_37_s20
  | 21 => poly8_37_s21
  | 22 => poly8_37_s22
  | 23 => poly8_37_s23
  | 24 => poly8_37_s24
  | 25 => poly8_37_s25
  | 26 => poly8_37_s26
  | 27 => poly8_37_s27
  | 28 => poly8_37_s28
  | 29 => poly8_37_s29
  | 30 => poly8_37_s30
  | 31 => poly8_37_s31
  | 32 => poly8_37_s32
  | 33 => poly8_37_s33
  | 34 => poly8_37_s34
  | 35 => poly8_37_s35
  | 36 => poly8_37_s36
  | 37 => poly8_37_s37
  | 38 => poly8_37_s38
  | 39 => poly8_37_s39
  | 40 => []
  | 41 => polyD8_37
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_37 : OrbitCert where
  a := 8
  b := 37
  k := 1
  n := 40
  node := node8_37
  win := winIdx8_37
  lose := loseIdx8_37
  dist := dist8_37
  poly := poly8_37
  polyD := polyD8_37

theorem orbit8_37_graph : orbit8_37.checkGraph = true := by
  decide +kernel

theorem orbit8_37_harmonic_part1 :
    (List.range' 0 20).all orbit8_37.harmonicAt = true := by
  decide +kernel

theorem orbit8_37_harmonic_part2 :
    (List.range' 20 20).all orbit8_37.harmonicAt = true := by
  decide +kernel

theorem orbit8_37_harmonic : ∀ i < orbit8_37.n, orbit8_37.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_37.n = 40 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40)) with h | h
  · exact range'_all_apply orbit8_37_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_37_harmonic_part2 (by omega) (by omega)

theorem orbit8_37_excess :
    zpolyEq (orbit8_37.excessPoly 14 22 6)
      (zpolyShift 5 (zpolyMulOneSub2W polyR8_37)) = true := by
  decide +kernel

theorem polyR8_37_bern : bernCert polyR8_37 bernR8_37 = true := by
  decide +kernel

theorem polyD8_37_bern : bernCert polyD8_37 bernD8_37 = true := by
  decide +kernel

theorem polyR8_37_quarter : homogQuarter polyR8_37 = (309760063211225052, 32) := by
  decide +kernel

theorem polyD8_37_quarter : homogQuarter polyD8_37 = (9558310574790910594324, 39) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/37} ⊆ S_{8/37}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_37 :
    CoarseGrid 37 ⊆ ReachableOneSubL ((8 : ℝ) / 37) := by
  have hmem : (8, 37) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 37) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/37`. -/
theorem no_schweinsberg_8_37 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 37) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 37)
    (by omega) (by omega) coarseGrid_subset_8_37

theorem fortune_8_37_mem :
    ((27 : ℝ) / 74) ∈ Set.Ioo ((8 : ℝ) / 37) (1 - ((8 : ℝ) / 37)) := by
  constructor <;> norm_num

theorem stake_8_37_lt_boldStake :
    ((15 : ℝ) / 74) < boldStake ((8 : ℝ) / 37) ((27 : ℝ) / 74) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_37 :
    IsValidStake ((8 : ℝ) / 37) ((27 : ℝ) / 74) ((15 : ℝ) / 74) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_37 w :=
  zpolyEval_pos_of_bernCert polyR8_37_bern hw

lemma polyD8_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_37 w :=
  zpolyEval_pos_of_bernCert polyD8_37_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/37` at
`(27/74, 15/74)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_37_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 37) w Q) :
    bellmanExcess w Q ((27 : ℝ) / 74) ((15 : ℝ) / 74) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR8_37 w / zpolyEval polyD8_37 w :=
  orbit8_37.excess_eq orbit8_37_graph orbit8_37_harmonic
    (ix := 14) (ip := 22) (im := 6) (by decide) (by decide) (by decide)
    orbit8_37_excess
    (by rw [show orbit8_37.a = 8 from rfl, show orbit8_37.b = 37 from rfl]; norm_num)
    (by rw [show orbit8_37.node 14 = 27 from rfl, show orbit8_37.M = 74 from rfl]; norm_num)
    (by rw [show orbit8_37.node 22 = 42 from rfl, show orbit8_37.M = 74 from rfl]; norm_num)
    (by rw [show orbit8_37.node 6 = 12 from rfl, show orbit8_37.M = 74 from rfl]; norm_num)
    hw (polyD8_37_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_37_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 37) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((27 : ℝ) / 74) ((15 : ℝ) / 74) =
      619520126422450104 / 2389577643697727648581 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_37_eq_rat hw hQ, zpolyEval_quarter polyR8_37_quarter,
    zpolyEval_quarter polyD8_37_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `15/74` strictly beats bold play at `27/74`. -/
theorem bellmanExcess_8_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 37) w Q) :
    0 < bellmanExcess w Q ((27 : ℝ) / 74) ((15 : ℝ) / 74) := by
  rw [bellmanExcess_8_37_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_37_pos hw
  have hD_pos := polyD8_37_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/37) w` has strictly positive
one-step Bellman excess at `(27/74, 15/74)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_37_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 37) w) ((27 : ℝ) / 74) ((15 : ℝ) / 74) :=
  bellmanExcess_8_37_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/37` (used in `Sturm50`). -/
theorem witness_8_37 :
    ∃ x s : ℝ, x ∈ DyadicOver 37 ∧ s ∈ DyadicOver 37 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 37) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 37) w) x s :=
  ⟨((27 : ℝ) / 74), ((15 : ℝ) / 74),
    ⟨1, 27, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_37_lt_boldStake, fun _ hw => boldValue_8_37_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/37` (used in `Sturm50`). -/
theorem valid_witness_8_37 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 37) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 37) w) x s :=
  ⟨((27 : ℝ) / 74), ⟨by norm_num, by norm_num⟩, ((15 : ℝ) / 74), isValidStake_8_37,
    fun _ hw => boldValue_8_37_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

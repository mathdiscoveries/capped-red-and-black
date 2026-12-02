module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 17/41`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 639/1312` and stake `s = 543/1312` (bold stake `17/41`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 60 states `node i / 1312`
(`1312 = 2^5 · 41`). Each state's bold value is `poly i / D` with `D` of degree
40; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 42. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node17_41 : ℕ → ℕ
  | 0 => 16
  | 1 => 32
  | 2 => 64
  | 3 => 95
  | 4 => 96
  | 5 => 128
  | 6 => 160
  | 7 => 190
  | 8 => 192
  | 9 => 216
  | 10 => 224
  | 11 => 256
  | 12 => 272
  | 13 => 280
  | 14 => 288
  | 15 => 320
  | 16 => 352
  | 17 => 380
  | 18 => 384
  | 19 => 416
  | 20 => 432
  | 21 => 448
  | 22 => 480
  | 23 => 512
  | 24 => 544
  | 25 => 560
  | 26 => 576
  | 27 => 608
  | 28 => 639
  | 29 => 640
  | 30 => 672
  | 31 => 704
  | 32 => 736
  | 33 => 760
  | 34 => 768
  | 35 => 792
  | 36 => 796
  | 37 => 800
  | 38 => 832
  | 39 => 864
  | 40 => 896
  | 41 => 928
  | 42 => 960
  | 43 => 992
  | 44 => 1024
  | 45 => 1052
  | 46 => 1054
  | 47 => 1056
  | 48 => 1088
  | 49 => 1104
  | 50 => 1120
  | 51 => 1152
  | 52 => 1182
  | 53 => 1183
  | 54 => 1184
  | 55 => 1216
  | 56 => 1248
  | 57 => 1280
  | 58 => 1296
  | 59 => 1304
  | 60 => 0
  | 61 => 1312
  | _ => 0

noncomputable def winIdx17_41 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 7
  | 4 => 8
  | 5 => 11
  | 6 => 15
  | 7 => 17
  | 8 => 18
  | 9 => 20
  | 10 => 21
  | 11 => 23
  | 12 => 24
  | 13 => 25
  | 14 => 26
  | 15 => 29
  | 16 => 31
  | 17 => 33
  | 18 => 34
  | 19 => 38
  | 20 => 39
  | 21 => 40
  | 22 => 42
  | 23 => 44
  | 24 => 48
  | 25 => 49
  | 26 => 50
  | 27 => 51
  | 28 => 53
  | 29 => 54
  | 30 => 55
  | 31 => 56
  | 32 => 57
  | 33 => 59
  | 34 => 61
  | 35 => 61
  | 36 => 61
  | 37 => 61
  | 38 => 61
  | 39 => 61
  | 40 => 61
  | 41 => 61
  | 42 => 61
  | 43 => 61
  | 44 => 61
  | 45 => 61
  | 46 => 61
  | 47 => 61
  | 48 => 61
  | 49 => 61
  | 50 => 61
  | 51 => 61
  | 52 => 61
  | 53 => 61
  | 54 => 61
  | 55 => 61
  | 56 => 61
  | 57 => 61
  | 58 => 61
  | 59 => 61
  | _ => 60

noncomputable def loseIdx17_41 : ℕ → ℕ
  | 0 => 60
  | 1 => 60
  | 2 => 60
  | 3 => 60
  | 4 => 60
  | 5 => 60
  | 6 => 60
  | 7 => 60
  | 8 => 60
  | 9 => 60
  | 10 => 60
  | 11 => 60
  | 12 => 60
  | 13 => 60
  | 14 => 60
  | 15 => 60
  | 16 => 60
  | 17 => 60
  | 18 => 60
  | 19 => 60
  | 20 => 60
  | 21 => 60
  | 22 => 60
  | 23 => 60
  | 24 => 60
  | 25 => 0
  | 26 => 1
  | 27 => 2
  | 28 => 3
  | 29 => 4
  | 30 => 5
  | 31 => 6
  | 32 => 8
  | 33 => 9
  | 34 => 10
  | 35 => 12
  | 36 => 13
  | 37 => 14
  | 38 => 16
  | 39 => 19
  | 40 => 22
  | 41 => 24
  | 42 => 27
  | 43 => 30
  | 44 => 32
  | 45 => 35
  | 46 => 36
  | 47 => 37
  | 48 => 39
  | 49 => 40
  | 50 => 41
  | 51 => 43
  | 52 => 45
  | 53 => 46
  | 54 => 47
  | 55 => 50
  | 56 => 54
  | 57 => 56
  | 58 => 57
  | 59 => 58
  | _ => 60

noncomputable def dist17_41 : ℕ → ℕ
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
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 2
  | 26 => 2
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
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 59 => 1
  | _ => 0

/-- Common denominator `D` (degree 40) of every orbit value. -/
noncomputable def polyD17_41 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 8, .negSucc 29, .ofNat 70, .negSucc 112, .ofNat 132, .negSucc 112, .ofNat 69, .negSucc 16, .negSucc 67, .ofNat 253, .negSucc 472, .ofNat 136, .ofNat 2152, .negSucc 8081, .ofNat 18255, .negSucc 31040, .ofNat 42892, .negSucc 49390, .ofNat 45193, .negSucc 23742, .negSucc 19253, .ofNat 78362, .negSucc 134985, .ofNat 165950, .negSucc 159359, .ofNat 122908, .negSucc 76703, .ofNat 38607, .negSucc 15485, .ofNat 4844, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 42). -/
noncomputable def polyR17_41 : List ℤ := [.ofNat 1, .negSucc 5, .ofNat 14, .negSucc 15, .ofNat 14, .negSucc 11, .negSucc 56, .ofNat 302, .negSucc 674, .ofNat 865, .negSucc 334, .negSucc 1757, .ofNat 6517, .negSucc 14366, .ofNat 23213, .negSucc 27461, .ofNat 20519, .negSucc 632, .negSucc 25350, .ofNat 46659, .negSucc 61044, .ofNat 86254, .negSucc 157689, .ofNat 302269, .negSucc 497544, .ofNat 654185, .negSucc 657124, .ofNat 446419, .negSucc 69546, .negSucc 341477, .ofNat 646101, .negSucc 764897, .ofNat 703685, .negSucc 531431, .ofNat 334494, .negSucc 175307, .ofNat 75749, .negSucc 26523, .ofNat 7335, .negSucc 1540, .ofNat 231, .negSucc 21, .ofNat 1]

noncomputable def bernR17_41 : List ℕ := [73441173369, 3407035278420, 77261427533700, 1141235414670744, 12344520426225072, 104223451387577856, 714866935609474880, 4093615946083797504, 19959878551785058816, 84097451867450443776, 309683018998750725120, 1005638261341021843456, 2900349902330982027264, 7471950127894154067968, 17274553808382702895104, 35974756574912603324416, 67688747029824969703424, 115345643724790063824896, 178342682515469407354880, 250537482535868501065728, 320078417768681354297344, 372074951022768040181760, 393592567796566557982720, 378780658502826289266688, 331407669120441341968384, 263330134117800094990336, 189731126109672990310400, 123709223698573079609344, 72807991699813554978816, 38555327008775505707008, 18298337481976214192128, 7745819930653387390976, 2907242849378903261184, 960461573908823277568, 276761916699400208384, 68762542613595160576, 14512583098912210944, 2550818048172883968, 363291286200909824, 40277309948690432, 3261151487983616, 171523813933056, 4398046511104]

noncomputable def bernD17_41 : List ℕ := [1099360617969, 43974424718760, 857502087512920, 10861713514423520, 100471131461800000, 723394816243545792, 4219822210508579776, 20496388023489900544, 84548107759611053056, 300617478406550831104, 931920798090798565376, 2541621197352944807936, 6142298830432689201152, 13229671143768238407680, 25514567696608116064256, 44225596193272902221824, 69103018916019233947648, 97557912466459647803392, 124658186403805223190528, 144341973878028180652032, 151559947993582707671040, 144343552263627936366592, 124660903256700045230080, 97561083509850775748608, 69105989933190042615808, 44227948916300264243200, 25516176558086579814400, 13230630484735202164736, 6142799559811796041728, 2541850023228950446080, 932012125772188745728, 300649157552748101632, 84557587888937631744, 20498810487743447040, 4220343424642973696, 723487447169630208, 100484367662448640, 10863174882426880, 857619069665280, 43980465111040, 1099511627776]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly17_41_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 23, .ofNat 24, .negSucc 1, .negSucc 39, .ofNat 20, .ofNat 129, .negSucc 285, .ofNat 263, .negSucc 176, .ofNat 639, .negSucc 2670, .ofNat 7555, .negSucc 16526, .ofNat 30220, .negSucc 48355, .ofNat 69857, .negSucc 92136, .ofNat 109225, .negSucc 112087, .ofNat 94418, .negSucc 59934, .ofNat 22355, .ofNat 4009, .negSucc 13975, .ofNat 12306, .negSucc 6918, .ofNat 2753, .negSucc 779, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly17_41_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 23, .ofNat 24, .negSucc 1, .negSucc 39, .ofNat 20, .ofNat 129, .negSucc 285, .ofNat 263, .negSucc 176, .ofNat 639, .negSucc 2670, .ofNat 7555, .negSucc 16526, .ofNat 30220, .negSucc 48355, .ofNat 69857, .negSucc 92136, .ofNat 109225, .negSucc 112087, .ofNat 94418, .negSucc 59934, .ofNat 22355, .ofNat 4009, .negSucc 13975, .ofNat 12306, .negSucc 6918, .ofNat 2753, .negSucc 779, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly17_41_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 23, .ofNat 24, .negSucc 1, .negSucc 39, .ofNat 20, .ofNat 129, .negSucc 285, .ofNat 263, .negSucc 176, .ofNat 639, .negSucc 2670, .ofNat 7555, .negSucc 16526, .ofNat 30220, .negSucc 48355, .ofNat 69857, .negSucc 92136, .ofNat 109225, .negSucc 112087, .ofNat 94418, .negSucc 59934, .ofNat 22355, .ofNat 4009, .negSucc 13975, .ofNat 12306, .negSucc 6918, .ofNat 2753, .negSucc 779, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly17_41_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 7, .negSucc 19, .ofNat 37, .negSucc 49, .ofNat 57, .negSucc 45, .negSucc 5, .ofNat 50, .negSucc 14, .negSucc 2, .negSucc 138, .ofNat 178, .ofNat 680, .negSucc 3254, .ofNat 7781, .negSucc 13757, .ofNat 20613, .negSucc 29708, .ofNat 46860, .negSucc 79847, .ofNat 124589, .negSucc 148163, .ofNat 95984, .ofNat 62016, .negSucc 278718, .ofNat 428406, .negSucc 374940, .ofNat 64753, .ofNat 422226, .negSucc 902275, .ofNat 1186227, .negSucc 1185691, .ofNat 952648, .negSucc 626371, .ofNat 337950, .negSucc 148690, .ofNat 52610, .negSucc 14626, .ofNat 3080, .negSucc 461, .ofNat 44, .negSucc 1]
noncomputable def poly17_41_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 2, .negSucc 7, .ofNat 35, .negSucc 40, .negSucc 14, .ofNat 116, .negSucc 109, .negSucc 368, .ofNat 1865, .negSucc 4800, .ofNat 8855, .negSucc 12192, .ofNat 11700, .negSucc 5831, .negSucc 1473, .ofNat 1642, .ofNat 10493, .negSucc 28866, .ofNat 38545, .negSucc 27773, .negSucc 1503, .ofNat 34496, .negSucc 54685, .ofNat 55236, .negSucc 41444, .ofNat 24023, .negSucc 10808, .ofNat 3723, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 23, .ofNat 24, .negSucc 1, .negSucc 39, .ofNat 20, .ofNat 129, .negSucc 285, .ofNat 263, .negSucc 176, .ofNat 639, .negSucc 2670, .ofNat 7555, .negSucc 16526, .ofNat 30220, .negSucc 48355, .ofNat 69857, .negSucc 92136, .ofNat 109225, .negSucc 112087, .ofNat 94418, .negSucc 59934, .ofNat 22355, .ofNat 4009, .negSucc 13975, .ofNat 12306, .negSucc 6918, .ofNat 2753, .negSucc 779, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly17_41_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 4, .negSucc 5, .ofNat 0, .ofNat 12, .negSucc 5, .negSucc 27, .ofNat 47, .negSucc 23, .ofNat 37, .negSucc 223, .ofNat 637, .negSucc 1074, .ofNat 910, .ofNat 930, .negSucc 5255, .ofNat 10952, .negSucc 13873, .ofNat 8884, .ofNat 4779, .negSucc 19220, .ofNat 21157, .negSucc 3472, .negSucc 25144, .ofNat 45102, .negSucc 43072, .ofNat 23453, .negSucc 1992, .negSucc 9452, .ofNat 10234, .negSucc 6274, .ofNat 2619, .negSucc 762, .ofNat 150, .negSucc 17, .ofNat 1]
noncomputable def poly17_41_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 7, .negSucc 19, .ofNat 37, .negSucc 49, .ofNat 57, .negSucc 45, .negSucc 5, .ofNat 50, .negSucc 14, .negSucc 2, .negSucc 138, .ofNat 178, .ofNat 680, .negSucc 3254, .ofNat 7781, .negSucc 13757, .ofNat 20613, .negSucc 29708, .ofNat 46860, .negSucc 79847, .ofNat 124589, .negSucc 148163, .ofNat 95984, .ofNat 62016, .negSucc 278718, .ofNat 428406, .negSucc 374940, .ofNat 64753, .ofNat 422226, .negSucc 902275, .ofNat 1186227, .negSucc 1185691, .ofNat 952648, .negSucc 626371, .ofNat 337950, .negSucc 148690, .ofNat 52610, .negSucc 14626, .ofNat 3080, .negSucc 461, .ofNat 44, .negSucc 1]
noncomputable def poly17_41_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 2, .negSucc 7, .ofNat 35, .negSucc 40, .negSucc 14, .ofNat 116, .negSucc 109, .negSucc 368, .ofNat 1865, .negSucc 4800, .ofNat 8855, .negSucc 12192, .ofNat 11700, .negSucc 5831, .negSucc 1473, .ofNat 1642, .ofNat 10493, .negSucc 28866, .ofNat 38545, .negSucc 27773, .negSucc 1503, .ofNat 34496, .negSucc 54685, .ofNat 55236, .negSucc 41444, .ofNat 24023, .negSucc 10808, .ofNat 3723, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 13, .ofNat 25, .negSucc 38, .ofNat 55, .negSucc 52, .ofNat 21, .ofNat 20, .negSucc 37, .ofNat 4, .ofNat 137, .negSucc 491, .ofNat 1296, .negSucc 3054, .ofNat 6508, .negSucc 12113, .ofNat 19081, .negSucc 24789, .ofNat 25935, .negSucc 20749, .ofNat 9482, .ofNat 7018, .negSucc 26449, .ofNat 41543, .negSucc 41243, .ofNat 20364, .ofNat 12221, .negSucc 38711, .ofNat 46868, .negSucc 38231, .ofNat 23138, .negSucc 10642, .ofNat 3704, .negSucc 949, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 8, .ofNat 18, .ofNat 7, .negSucc 77, .ofNat 151, .negSucc 90, .negSucc 346, .ofNat 1449, .negSucc 3334, .ofNat 5588, .negSucc 6857, .ofNat 5315, .negSucc 652, .negSucc 4278, .ofNat 5445, .negSucc 2316, .negSucc 142, .negSucc 4489, .ofNat 17127, .negSucc 29569, .ofNat 28669, .negSucc 6762, .negSucc 29888, .ofNat 63652, .negSucc 78274, .ofNat 70276, .negSucc 48908, .ofNat 26844, .negSucc 11592, .ofNat 3874, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 23, .ofNat 24, .negSucc 1, .negSucc 39, .ofNat 20, .ofNat 129, .negSucc 285, .ofNat 263, .negSucc 176, .ofNat 639, .negSucc 2670, .ofNat 7555, .negSucc 16526, .ofNat 30220, .negSucc 48355, .ofNat 69857, .negSucc 92136, .ofNat 109225, .negSucc 112087, .ofNat 94418, .negSucc 59934, .ofNat 22355, .ofNat 4009, .negSucc 13975, .ofNat 12306, .negSucc 6918, .ofNat 2753, .negSucc 779, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly17_41_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 5, .negSucc 17, .ofNat 39, .negSucc 64, .ofNat 102, .negSucc 137, .ofNat 144, .negSucc 113, .ofNat 74, .negSucc 70, .ofNat 202, .negSucc 645, .ofNat 1720, .negSucc 4097, .ofNat 9090, .negSucc 18485, .ofNat 33347, .negSucc 51952, .ofNat 68980, .negSucc 77725, .ofNat 73124, .negSucc 51854, .ofNat 11725, .ofNat 44250, .negSucc 102040, .ofNat 139970, .negSucc 143128, .ofNat 115017, .negSucc 73779, .ofNat 37808, .negSucc 15333, .ofNat 4826, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .negSucc 2, .negSucc 6, .ofNat 28, .negSucc 7, .negSucc 95, .ofNat 233, .negSucc 215, .negSucc 320, .ofNat 1902, .negSucc 4934, .ofNat 9052, .negSucc 12353, .ofNat 11690, .negSucc 5165, .negSucc 4538, .ofNat 10676, .negSucc 8919, .ofNat 4318, .negSucc 10173, .ofNat 37323, .negSucc 82380, .ofNat 127061, .negSucc 152232, .ofNat 154493, .negSucc 147025, .ofNat 142941, .negSucc 140787, .ofNat 129055, .negSucc 101952, .ofNat 66486, .negSucc 34954, .ofNat 14539, .negSucc 4673, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly17_41_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 3, .ofNat 0, .ofNat 10, .negSucc 25, .ofNat 59, .negSucc 109, .ofNat 159, .negSucc 188, .ofNat 200, .negSucc 200, .ofNat 148, .ofNat 27, .negSucc 99, .negSucc 690, .ofNat 3348, .negSucc 8566, .ofNat 16441, .negSucc 26369, .ofNat 37011, .negSucc 45793, .ofNat 47320, .negSucc 32600, .negSucc 6111, .ofNat 65310, .negSucc 125432, .ofNat 160686, .negSucc 157190, .ofNat 122258, .negSucc 76569, .ofNat 38590, .negSucc 15484, .ofNat 4844, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 4, .negSucc 5, .ofNat 0, .ofNat 12, .negSucc 5, .negSucc 27, .ofNat 47, .negSucc 23, .ofNat 37, .negSucc 223, .ofNat 637, .negSucc 1074, .ofNat 910, .ofNat 930, .negSucc 5255, .ofNat 10952, .negSucc 13873, .ofNat 8884, .ofNat 4779, .negSucc 19220, .ofNat 21157, .negSucc 3472, .negSucc 25144, .ofNat 45102, .negSucc 43072, .ofNat 23453, .negSucc 1992, .negSucc 9452, .ofNat 10234, .negSucc 6274, .ofNat 2619, .negSucc 762, .ofNat 150, .negSucc 17, .ofNat 1]
noncomputable def poly17_41_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 9, .negSucc 13, .ofNat 11, .ofNat 4, .negSucc 13, .ofNat 1, .ofNat 29, .negSucc 70, .ofNat 142, .negSucc 301, .ofNat 704, .negSucc 1546, .ofNat 2862, .negSucc 4252, .ofNat 4952, .negSucc 4566, .ofNat 3828, .negSucc 3822, .ofNat 4412, .negSucc 4876, .ofNat 6474, .negSucc 11472, .ofNat 17526, .negSucc 15961, .ofNat 141, .ofNat 24930, .negSucc 44988, .ofNat 49262, .negSucc 38912, .ofNat 23274, .negSucc 10659, .ofNat 3705, .negSucc 949, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 7, .negSucc 19, .ofNat 37, .negSucc 49, .ofNat 57, .negSucc 45, .negSucc 5, .ofNat 50, .negSucc 14, .negSucc 2, .negSucc 138, .ofNat 178, .ofNat 680, .negSucc 3254, .ofNat 7781, .negSucc 13757, .ofNat 20613, .negSucc 29708, .ofNat 46860, .negSucc 79847, .ofNat 124589, .negSucc 148163, .ofNat 95984, .ofNat 62016, .negSucc 278718, .ofNat 428406, .negSucc 374940, .ofNat 64753, .ofNat 422226, .negSucc 902275, .ofNat 1186227, .negSucc 1185691, .ofNat 952648, .negSucc 626371, .ofNat 337950, .negSucc 148690, .ofNat 52610, .negSucc 14626, .ofNat 3080, .negSucc 461, .ofNat 44, .negSucc 1]
noncomputable def poly17_41_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 2, .negSucc 7, .ofNat 35, .negSucc 40, .negSucc 14, .ofNat 116, .negSucc 109, .negSucc 368, .ofNat 1865, .negSucc 4800, .ofNat 8855, .negSucc 12192, .ofNat 11700, .negSucc 5831, .negSucc 1473, .ofNat 1642, .ofNat 10493, .negSucc 28866, .ofNat 38545, .negSucc 27773, .negSucc 1503, .ofNat 34496, .negSucc 54685, .ofNat 55236, .negSucc 41444, .ofNat 24023, .negSucc 10808, .ofNat 3723, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 9, .ofNat 15, .negSucc 22, .ofNat 24, .ofNat 1, .negSucc 47, .ofNat 85, .negSucc 84, .ofNat 32, .ofNat 100, .negSucc 374, .ofNat 989, .negSucc 2318, .ofNat 4662, .negSucc 7587, .ofNat 9341, .negSucc 7366, .ofNat 313, .ofNat 10604, .negSucc 22805, .ofNat 33603, .negSucc 38039, .ofNat 27246, .ofNat 5256, .negSucc 52741, .ofNat 94465, .negSucc 110196, .ofNat 96031, .negSucc 65108, .ofNat 34733, .negSucc 14516, .ofNat 4673, .negSucc 1120, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 13, .ofNat 25, .negSucc 38, .ofNat 55, .negSucc 52, .ofNat 21, .ofNat 20, .negSucc 37, .ofNat 4, .ofNat 137, .negSucc 491, .ofNat 1296, .negSucc 3054, .ofNat 6508, .negSucc 12113, .ofNat 19081, .negSucc 24789, .ofNat 25935, .negSucc 20749, .ofNat 9482, .ofNat 7018, .negSucc 26449, .ofNat 41543, .negSucc 41243, .ofNat 20364, .ofNat 12221, .negSucc 38711, .ofNat 46868, .negSucc 38231, .ofNat 23138, .negSucc 10642, .ofNat 3704, .negSucc 949, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 8, .ofNat 18, .ofNat 7, .negSucc 77, .ofNat 151, .negSucc 90, .negSucc 346, .ofNat 1449, .negSucc 3334, .ofNat 5588, .negSucc 6857, .ofNat 5315, .negSucc 652, .negSucc 4278, .ofNat 5445, .negSucc 2316, .negSucc 142, .negSucc 4489, .ofNat 17127, .negSucc 29569, .ofNat 28669, .negSucc 6762, .negSucc 29888, .ofNat 63652, .negSucc 78274, .ofNat 70276, .negSucc 48908, .ofNat 26844, .negSucc 11592, .ofNat 3874, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 0, .negSucc 8, .ofNat 9, .ofNat 17, .negSucc 68, .ofNat 112, .negSucc 48, .negSucc 282, .ofNat 1034, .negSucc 2187, .ofNat 3331, .negSucc 3509, .ofNat 1873, .ofNat 967, .negSucc 2838, .ofNat 2470, .negSucc 1998, .ofNat 5940, .negSucc 16804, .ofNat 31363, .negSucc 41098, .ofNat 36961, .negSucc 14994, .negSucc 21140, .ofNat 61765, .negSucc 94871, .ofNat 110390, .negSucc 104468, .ofNat 81735, .negSucc 52765, .ofNat 27812, .negSucc 11763, .ofNat 3893, .negSucc 969, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 23, .ofNat 24, .negSucc 1, .negSucc 39, .ofNat 20, .ofNat 129, .negSucc 285, .ofNat 263, .negSucc 176, .ofNat 639, .negSucc 2670, .ofNat 7555, .negSucc 16526, .ofNat 30220, .negSucc 48355, .ofNat 69857, .negSucc 92136, .ofNat 109225, .negSucc 112087, .ofNat 94418, .negSucc 59934, .ofNat 22355, .ofNat 4009, .negSucc 13975, .ofNat 12306, .negSucc 6918, .ofNat 2753, .negSucc 779, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly17_41_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 5, .negSucc 17, .ofNat 39, .negSucc 64, .ofNat 102, .negSucc 137, .ofNat 144, .negSucc 113, .ofNat 74, .negSucc 70, .ofNat 202, .negSucc 645, .ofNat 1720, .negSucc 4097, .ofNat 9090, .negSucc 18485, .ofNat 33347, .negSucc 51952, .ofNat 68980, .negSucc 77725, .ofNat 73124, .negSucc 51854, .ofNat 11725, .ofNat 44250, .negSucc 102040, .ofNat 139970, .negSucc 143128, .ofNat 115017, .negSucc 73779, .ofNat 37808, .negSucc 15333, .ofNat 4826, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .negSucc 2, .negSucc 6, .ofNat 28, .negSucc 7, .negSucc 95, .ofNat 233, .negSucc 215, .negSucc 320, .ofNat 1902, .negSucc 4934, .ofNat 9052, .negSucc 12353, .ofNat 11690, .negSucc 5165, .negSucc 4538, .ofNat 10676, .negSucc 8919, .ofNat 4318, .negSucc 10173, .ofNat 37323, .negSucc 82380, .ofNat 127061, .negSucc 152232, .ofNat 154493, .negSucc 147025, .ofNat 142941, .negSucc 140787, .ofNat 129055, .negSucc 101952, .ofNat 66486, .negSucc 34954, .ofNat 14539, .negSucc 4673, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly17_41_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 3, .ofNat 0, .ofNat 10, .negSucc 25, .ofNat 59, .negSucc 109, .ofNat 159, .negSucc 188, .ofNat 200, .negSucc 200, .ofNat 148, .ofNat 27, .negSucc 99, .negSucc 690, .ofNat 3348, .negSucc 8566, .ofNat 16441, .negSucc 26369, .ofNat 37011, .negSucc 45793, .ofNat 47320, .negSucc 32600, .negSucc 6111, .ofNat 65310, .negSucc 125432, .ofNat 160686, .negSucc 157190, .ofNat 122258, .negSucc 76569, .ofNat 38590, .negSucc 15484, .ofNat 4844, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 6, .ofNat 2, .ofNat 19, .negSucc 48, .ofNat 55, .ofNat 36, .negSucc 316, .ofNat 830, .negSucc 1489, .ofNat 1954, .negSucc 1624, .ofNat 265, .ofNat 1300, .negSucc 1791, .ofNat 1151, .negSucc 983, .ofNat 2804, .negSucc 5918, .ofNat 7189, .negSucc 2868, .negSucc 8799, .ofNat 25596, .negSucc 40737, .ofNat 44770, .negSucc 30847, .ofNat 1180, .ofNat 31697, .negSucc 52517, .ofNat 54076, .negSucc 41019, .ofNat 23920, .negSucc 10793, .ofNat 3722, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .ofNat 1, .negSucc 20, .ofNat 52, .negSucc 87, .ofNat 174, .negSucc 327, .ofNat 367, .negSucc 53, .negSucc 454, .ofNat 286, .ofNat 2526, .negSucc 11441, .ofNat 30302, .negSucc 59205, .ofNat 89633, .negSucc 105808, .ofNat 98329, .negSucc 83782, .ofNat 108333, .negSucc 215032, .ofNat 383927, .negSucc 490923, .ofNat 341602, .ofNat 206180, .negSucc 1099956, .ofNat 2050986, .negSucc 2656909, .ofNat 2620595, .negSucc 1918624, .ofNat 815520, .ofNat 275884, .negSucc 1002779, .ofNat 1230030, .negSucc 1058607, .ofNat 711242, .negSucc 384091, .ofNat 167418, .negSucc 58359, .ofNat 15935, .negSucc 3288, .ofNat 483, .negSucc 44, .ofNat 2]
noncomputable def poly17_41_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 4, .negSucc 5, .ofNat 0, .ofNat 12, .negSucc 5, .negSucc 27, .ofNat 47, .negSucc 23, .ofNat 37, .negSucc 223, .ofNat 637, .negSucc 1074, .ofNat 910, .ofNat 930, .negSucc 5255, .ofNat 10952, .negSucc 13873, .ofNat 8884, .ofNat 4779, .negSucc 19220, .ofNat 21157, .negSucc 3472, .negSucc 25144, .ofNat 45102, .negSucc 43072, .ofNat 23453, .negSucc 1992, .negSucc 9452, .ofNat 10234, .negSucc 6274, .ofNat 2619, .negSucc 762, .ofNat 150, .negSucc 17, .ofNat 1]
noncomputable def poly17_41_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .negSucc 3, .ofNat 8, .negSucc 9, .negSucc 4, .ofNat 63, .negSucc 165, .ofNat 291, .negSucc 407, .ofNat 410, .negSucc 147, .negSucc 276, .ofNat 448, .negSucc 59, .negSucc 806, .ofNat 1971, .negSucc 3417, .ofNat 5188, .negSucc 7447, .ofNat 11031, .negSucc 17165, .ofNat 25402, .negSucc 32455, .ofNat 35992, .negSucc 40234, .ofNat 53836, .negSucc 78663, .ofNat 102998, .negSucc 110164, .ofNat 94040, .negSucc 63785, .ofNat 34238, .negSucc 14400, .ofNat 4657, .negSucc 1119, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 9, .negSucc 13, .ofNat 11, .ofNat 4, .negSucc 13, .ofNat 1, .ofNat 29, .negSucc 70, .ofNat 142, .negSucc 301, .ofNat 704, .negSucc 1546, .ofNat 2862, .negSucc 4252, .ofNat 4952, .negSucc 4566, .ofNat 3828, .negSucc 3822, .ofNat 4412, .negSucc 4876, .ofNat 6474, .negSucc 11472, .ofNat 17526, .negSucc 15961, .ofNat 141, .ofNat 24930, .negSucc 44988, .ofNat 49262, .negSucc 38912, .ofNat 23274, .negSucc 10659, .ofNat 3705, .negSucc 949, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 11, .negSucc 12, .ofNat 11, .ofNat 10, .negSucc 37, .ofNat 12, .ofNat 71, .negSucc 101, .ofNat 29, .negSucc 34, .ofNat 535, .negSucc 2118, .ofNat 5504, .negSucc 11275, .ofNat 19417, .negSucc 29074, .ofNat 38630, .negSucc 45424, .ofNat 45545, .negSucc 35501, .ofNat 16024, .ofNat 5480, .negSucc 17357, .ofNat 10394, .ofNat 15672, .negSucc 50383, .ofNat 77683, .negSucc 85513, .ofNat 73066, .negSucc 49690, .ofNat 26995, .negSucc 11610, .ofNat 3875, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 7, .negSucc 19, .ofNat 37, .negSucc 49, .ofNat 57, .negSucc 45, .negSucc 5, .ofNat 50, .negSucc 14, .negSucc 2, .negSucc 138, .ofNat 178, .ofNat 680, .negSucc 3254, .ofNat 7781, .negSucc 13757, .ofNat 20613, .negSucc 29708, .ofNat 46860, .negSucc 79847, .ofNat 124589, .negSucc 148163, .ofNat 95984, .ofNat 62016, .negSucc 278718, .ofNat 428406, .negSucc 374940, .ofNat 64753, .ofNat 422226, .negSucc 902275, .ofNat 1186227, .negSucc 1185691, .ofNat 952648, .negSucc 626371, .ofNat 337950, .negSucc 148690, .ofNat 52610, .negSucc 14626, .ofNat 3080, .negSucc 461, .ofNat 44, .negSucc 1]
noncomputable def poly17_41_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 2, .negSucc 7, .ofNat 35, .negSucc 40, .negSucc 14, .ofNat 116, .negSucc 109, .negSucc 368, .ofNat 1865, .negSucc 4800, .ofNat 8855, .negSucc 12192, .ofNat 11700, .negSucc 5831, .negSucc 1473, .ofNat 1642, .ofNat 10493, .negSucc 28866, .ofNat 38545, .negSucc 27773, .negSucc 1503, .ofNat 34496, .negSucc 54685, .ofNat 55236, .negSucc 41444, .ofNat 24023, .negSucc 10808, .ofNat 3723, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s35 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 1, .negSucc 1, .ofNat 7, .negSucc 23, .ofNat 65, .negSucc 133, .ofNat 237, .negSucc 352, .ofNat 414, .negSucc 370, .ofNat 257, .negSucc 161, .ofNat 205, .negSucc 594, .ofNat 1893, .negSucc 5681, .ofNat 15340, .negSucc 35657, .ofNat 70088, .negSucc 116340, .ofNat 163825, .negSucc 196096, .ofNat 196043, .negSucc 148721, .ofNat 44326, .ofNat 110887, .negSucc 281276, .ofNat 407961, .negSucc 442458, .ofNat 381054, .negSucc 265500, .ofNat 150195, .negSucc 68627, .ofNat 25004, .negSucc 7104, .ofNat 1519, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly17_41_s36 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 0, .negSucc 2, .negSucc 4, .ofNat 43, .negSucc 65, .negSucc 17, .ofNat 216, .negSucc 316, .negSucc 217, .ofNat 2292, .negSucc 6853, .ofNat 13919, .negSucc 21152, .ofNat 23571, .negSucc 16719, .ofNat 2779, .ofNat 7133, .negSucc 1340, .negSucc 17802, .ofNat 28400, .negSucc 1893, .negSucc 74510, .ofNat 185699, .negSucc 298547, .ofNat 385088, .negSucc 436504, .ofNat 455917, .negSucc 443088, .ofNat 392751, .negSucc 307711, .ofNat 207046, .negSucc 116926, .ofNat 54338, .negSucc 20352, .ofNat 5985, .negSucc 1329, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly17_41_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 4, .ofNat 4, .ofNat 9, .negSucc 27, .ofNat 55, .negSucc 98, .ofNat 156, .negSucc 215, .ofNat 276, .negSucc 331, .ofNat 332, .negSucc 188, .ofNat 126, .negSucc 1063, .ofNat 4175, .negSucc 9762, .ofNat 16926, .negSucc 24555, .ofNat 32340, .negSucc 39912, .ofNat 43723, .negSucc 34727, .ofNat 2746, .ofNat 52168, .negSucc 112380, .ofNat 151133, .negSucc 151926, .ofNat 120089, .negSucc 75919, .ofNat 38456, .negSucc 15467, .ofNat 4843, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 9, .ofNat 15, .negSucc 22, .ofNat 24, .ofNat 1, .negSucc 47, .ofNat 85, .negSucc 84, .ofNat 32, .ofNat 100, .negSucc 374, .ofNat 989, .negSucc 2318, .ofNat 4662, .negSucc 7587, .ofNat 9341, .negSucc 7366, .ofNat 313, .ofNat 10604, .negSucc 22805, .ofNat 33603, .negSucc 38039, .ofNat 27246, .ofNat 5256, .negSucc 52741, .ofNat 94465, .negSucc 110196, .ofNat 96031, .negSucc 65108, .ofNat 34733, .negSucc 14516, .ofNat 4673, .negSucc 1120, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 13, .ofNat 25, .negSucc 38, .ofNat 55, .negSucc 52, .ofNat 21, .ofNat 20, .negSucc 37, .ofNat 4, .ofNat 137, .negSucc 491, .ofNat 1296, .negSucc 3054, .ofNat 6508, .negSucc 12113, .ofNat 19081, .negSucc 24789, .ofNat 25935, .negSucc 20749, .ofNat 9482, .ofNat 7018, .negSucc 26449, .ofNat 41543, .negSucc 41243, .ofNat 20364, .ofNat 12221, .negSucc 38711, .ofNat 46868, .negSucc 38231, .ofNat 23138, .negSucc 10642, .ofNat 3704, .negSucc 949, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 8, .ofNat 18, .ofNat 7, .negSucc 77, .ofNat 151, .negSucc 90, .negSucc 346, .ofNat 1449, .negSucc 3334, .ofNat 5588, .negSucc 6857, .ofNat 5315, .negSucc 652, .negSucc 4278, .ofNat 5445, .negSucc 2316, .negSucc 142, .negSucc 4489, .ofNat 17127, .negSucc 29569, .ofNat 28669, .negSucc 6762, .negSucc 29888, .ofNat 63652, .negSucc 78274, .ofNat 70276, .negSucc 48908, .ofNat 26844, .negSucc 11592, .ofNat 3874, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 1, .ofNat 7, .negSucc 22, .ofNat 56, .negSucc 95, .ofNat 137, .negSucc 169, .ofNat 169, .negSucc 125, .ofNat 75, .negSucc 75, .ofNat 256, .negSucc 915, .ofNat 2619, .negSucc 6290, .ofNat 13324, .negSucc 25423, .ofNat 43751, .negSucc 67044, .ofNat 89892, .negSucc 103813, .ofNat 101459, .negSucc 79785, .ofNat 39837, .ofNat 13271, .negSucc 67928, .ofNat 107025, .negSucc 117148, .ofNat 98786, .negSucc 65888, .ofNat 34884, .negSucc 14534, .ofNat 4674, .negSucc 1120, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s42 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .ofNat 0, .negSucc 8, .ofNat 9, .ofNat 17, .negSucc 68, .ofNat 112, .negSucc 48, .negSucc 282, .ofNat 1034, .negSucc 2187, .ofNat 3331, .negSucc 3509, .ofNat 1873, .ofNat 967, .negSucc 2838, .ofNat 2470, .negSucc 1998, .ofNat 5940, .negSucc 16804, .ofNat 31363, .negSucc 41098, .ofNat 36961, .negSucc 14994, .negSucc 21140, .ofNat 61765, .negSucc 94871, .ofNat 110390, .negSucc 104468, .ofNat 81735, .negSucc 52765, .ofNat 27812, .negSucc 11763, .ofNat 3893, .negSucc 969, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s43 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .negSucc 2, .ofNat 12, .negSucc 17, .ofNat 4, .ofNat 76, .negSucc 258, .ofNat 527, .negSucc 811, .ofNat 950, .negSucc 670, .negSucc 59, .ofNat 708, .negSucc 575, .negSucc 493, .ofNat 2305, .negSucc 5252, .ofNat 10758, .negSucc 20717, .ofNat 36734, .negSucc 59237, .ofNat 85460, .negSucc 107248, .ofNat 113641, .negSucc 99969, .ofNat 74817, .negSucc 54137, .ofNat 46676, .negSucc 47212, .ofNat 44845, .negSucc 34917, .ofNat 21320, .negSucc 10031, .ofNat 3572, .negSucc 932, .ofNat 169, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s44 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 23, .ofNat 24, .negSucc 1, .negSucc 39, .ofNat 20, .ofNat 129, .negSucc 285, .ofNat 263, .negSucc 176, .ofNat 639, .negSucc 2670, .ofNat 7555, .negSucc 16526, .ofNat 30220, .negSucc 48355, .ofNat 69857, .negSucc 92136, .ofNat 109225, .negSucc 112087, .ofNat 94418, .negSucc 59934, .ofNat 22355, .ofNat 4009, .negSucc 13975, .ofNat 12306, .negSucc 6918, .ofNat 2753, .negSucc 779, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly17_41_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 3, .ofNat 0, .ofNat 9, .negSucc 31, .ofNat 97, .negSucc 228, .ofNat 441, .negSucc 702, .ofNat 899, .negSucc 897, .ofNat 697, .negSucc 435, .ofNat 299, .negSucc 546, .ofNat 2015, .negSucc 7438, .ofNat 23174, .negSucc 59079, .ofNat 124001, .negSucc 217469, .ofNat 323058, .negSucc 409312, .ofNat 437333, .negSucc 368507, .ofNat 173794, .ofNat 144923, .negSucc 527149, .ofNat 855188, .negSucc 1009779, .ofNat 946421, .negSucc 723258, .ofNat 454303, .negSucc 234308, .ofNat 98476, .negSucc 33248, .ofNat 8814, .negSucc 1768, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_41_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 3, .ofNat 2, .negSucc 2, .negSucc 2, .ofNat 56, .negSucc 138, .ofNat 118, .ofNat 121, .negSucc 400, .negSucc 13, .ofNat 2579, .negSucc 9162, .ofNat 20705, .negSucc 34818, .ofNat 44251, .negSucc 40154, .ofNat 21651, .negSucc 3727, .ofNat 9781, .negSucc 47502, .ofNat 89095, .negSucc 79684, .negSucc 27423, .ofNat 236467, .negSucc 503500, .ofNat 761998, .negSucc 956578, .ofNat 1058372, .negSucc 1058365, .ofNat 958748, .negSucc 777166, .ofNat 553365, .negSucc 339458, .ofNat 176109, .negSucc 75830, .ofNat 26528, .negSucc 7334, .ofNat 1541, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly17_41_s47 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 2, .negSucc 3, .ofNat 9, .ofNat 4, .negSucc 28, .ofNat 53, .negSucc 83, .ofNat 142, .negSucc 239, .ofNat 379, .negSucc 538, .ofNat 647, .negSucc 588, .ofNat 568, .negSucc 1662, .ofNat 5375, .negSucc 11785, .ofNat 18607, .negSucc 23226, .ofNat 25855, .negSucc 29360, .ofNat 34245, .negSucc 33257, .ofNat 13731, .ofNat 30168, .negSucc 86186, .ofNat 128528, .negSucc 137109, .ofNat 112656, .negSucc 73100, .ofNat 37672, .negSucc 15316, .ofNat 4825, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s48 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 5, .negSucc 17, .ofNat 39, .negSucc 64, .ofNat 102, .negSucc 137, .ofNat 144, .negSucc 113, .ofNat 74, .negSucc 70, .ofNat 202, .negSucc 645, .ofNat 1720, .negSucc 4097, .ofNat 9090, .negSucc 18485, .ofNat 33347, .negSucc 51952, .ofNat 68980, .negSucc 77725, .ofNat 73124, .negSucc 51854, .ofNat 11725, .ofNat 44250, .negSucc 102040, .ofNat 139970, .negSucc 143128, .ofNat 115017, .negSucc 73779, .ofNat 37808, .negSucc 15333, .ofNat 4826, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s49 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .negSucc 2, .negSucc 6, .ofNat 27, .negSucc 11, .negSucc 76, .ofNat 199, .negSucc 171, .negSucc 368, .ofNat 1928, .negSucc 4896, .ofNat 8992, .negSucc 12462, .ofNat 12105, .negSucc 5714, .negSucc 4098, .ofNat 9860, .negSucc 5609, .negSucc 5907, .ofNat 13908, .negSucc 9423, .negSucc 3804, .ofNat 8848, .ofNat 9761, .negSucc 46868, .ofNat 74287, .negSucc 63564, .ofNat 13565, .ofNat 46765, .negSucc 83606, .ofNat 84471, .negSucc 61236, .ofNat 33764, .negSucc 14345, .ofNat 4654, .negSucc 1119, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s50 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 3, .ofNat 0, .ofNat 9, .negSucc 29, .ofNat 78, .negSucc 143, .ofNat 203, .negSucc 236, .ofNat 226, .negSucc 162, .ofNat 88, .negSucc 81, .ofNat 315, .negSucc 1239, .ofNat 3788, .negSucc 9382, .ofNat 19751, .negSucc 36595, .ofNat 61093, .negSucc 92540, .ofNat 125896, .negSucc 150813, .ofNat 155882, .negSucc 136051, .ofNat 95880, .negSucc 45819, .negSucc 2837, .ofNat 39968, .negSucc 58223, .ofNat 56575, .negSucc 41766, .ofNat 24069, .negSucc 10811, .ofNat 3723, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s51 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 6, .ofNat 1, .ofNat 15, .negSucc 29, .ofNat 21, .ofNat 80, .negSucc 364, .ofNat 856, .negSucc 1451, .ofNat 1894, .negSucc 1733, .ofNat 680, .ofNat 751, .negSucc 1351, .ofNat 335, .ofNat 2326, .negSucc 7421, .ofNat 18163, .negSucc 39557, .ofNat 75707, .negSucc 127012, .ofNat 187590, .negSucc 242099, .ofNat 266083, .negSucc 237353, .ofNat 155533, .negSucc 50592, .negSucc 34171, .ofNat 72061, .negSucc 67301, .ofNat 43145, .negSucc 20465, .ofNat 7255, .negSucc 1881, .ofNat 339, .negSucc 37, .ofNat 2]
noncomputable def poly17_41_s52 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 5, .ofNat 4, .ofNat 9, .negSucc 41, .ofNat 137, .negSucc 355, .ofNat 740, .negSucc 1256, .ofNat 1734, .negSucc 1909, .ofNat 1664, .negSucc 1149, .ofNat 667, .negSucc 592, .ofNat 2089, .negSucc 9317, .ofNat 32765, .negSucc 90335, .ofNat 201336, .negSucc 372511, .ofNat 583420, .negSucc 781761, .ofNat 891839, .negSucc 829583, .ofNat 523048, .ofNat 49491, .negSucc 807058, .ofNat 1548288, .negSucc 2024327, .ofNat 2079109, .negSucc 1746383, .ofNat 1216169, .negSucc 704097, .ofNat 337629, .negSucc 132864, .ofNat 42253, .negSucc 10602, .ofNat 2023, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly17_41_s53 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 5, .ofNat 6, .negSucc 4, .negSucc 0, .ofNat 67, .negSucc 224, .ofNat 327, .negSucc 109, .negSucc 389, .ofNat 274, .ofNat 2662, .negSucc 11758, .ofNat 29800, .negSucc 55270, .ofNat 78597, .negSucc 84269, .ofNat 63958, .negSucc 33460, .ofNat 31764, .negSucc 88324, .ofNat 179490, .negSucc 218170, .ofNat 97454, .ofNat 240148, .negSucc 759221, .ofNat 1343861, .negSucc 1853562, .ofNat 2180901, .negSucc 2276097, .ofNat 2140022, .negSucc 1812618, .ofNat 1369139, .negSucc 908309, .ofNat 520412, .negSucc 253079, .ofNat 102549, .negSucc 33882, .ofNat 8877, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_41_s54 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 4, .negSucc 0, .ofNat 13, .negSucc 5, .negSucc 24, .ofNat 52, .negSucc 66, .ofNat 113, .negSucc 249, .ofNat 506, .negSucc 848, .ofNat 1169, .negSucc 1303, .ofNat 1410, .negSucc 2703, .ofNat 7174, .negSucc 15008, .ofNat 22311, .negSucc 23578, .ofNat 18041, .negSucc 12323, .ofNat 14215, .negSucc 22309, .ofNat 23246, .negSucc 2816, .negSucc 37992, .ofNat 79729, .negSucc 99687, .ofNat 90406, .negSucc 62848, .ofNat 34069, .negSucc 14381, .ofNat 4656, .negSucc 1119, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly17_41_s55 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 0, .negSucc 4, .ofNat 4, .ofNat 9, .negSucc 38, .ofNat 107, .negSucc 213, .ofNat 317, .negSucc 369, .ofNat 350, .negSucc 256, .ofNat 138, .negSucc 100, .ofNat 380, .negSucc 1622, .ofNat 5281, .negSucc 13643, .ofNat 29270, .negSucc 54194, .ofNat 89607, .negSucc 135378, .ofNat 187396, .negSucc 233817, .ofNat 257305, .negSucc 246740, .ofNat 208189, .negSucc 160953, .ofNat 121344, .negSucc 92179, .ofNat 67758, .negSucc 44560, .ofNat 24566, .negSucc 10867, .ofNat 3726, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s56 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 6, .negSucc 7, .ofNat 4, .ofNat 14, .negSucc 19, .negSucc 10, .ofNat 47, .negSucc 48, .ofNat 67, .negSucc 230, .ofNat 643, .negSucc 1285, .ofNat 2001, .negSucc 2540, .ofNat 2967, .negSucc 4586, .ofNat 10014, .negSucc 20030, .ofNat 29238, .negSucc 27634, .ofNat 10579, .ofNat 12527, .negSucc 22851, .ofNat 8668, .ofNat 21813, .negSucc 45316, .ofNat 43186, .negSucc 17263, .negSucc 13466, .ofNat 30734, .negSucc 30346, .ofNat 20214, .negSucc 9843, .ofNat 3552, .negSucc 931, .ofNat 169, .negSucc 18, .ofNat 1]
noncomputable def poly17_41_s57 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 12, .negSucc 13, .ofNat 12, .ofNat 10, .negSucc 34, .ofNat 17, .ofNat 28, .negSucc 25, .ofNat 3, .negSucc 165, .ofNat 761, .negSucc 1859, .ofNat 3270, .negSucc 4609, .ofNat 5761, .negSucc 8026, .ofNat 14737, .negSucc 27892, .ofNat 41187, .negSucc 38617, .ofNat 7173, .ofNat 44840, .negSucc 84769, .ofNat 76713, .negSucc 10597, .negSucc 86383, .ofNat 166865, .negSucc 195435, .ofNat 169747, .negSucc 115158, .ofNat 61827, .negSucc 26142, .ofNat 8549, .negSucc 2089, .ofNat 360, .negSucc 38, .ofNat 2]
noncomputable def poly17_41_s58 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 14, .ofNat 22, .negSucc 25, .ofNat 26, .negSucc 1, .negSucc 45, .ofNat 60, .negSucc 18, .ofNat 16, .negSucc 83, .negSucc 36, .ofNat 814, .negSucc 2551, .ofNat 5113, .negSucc 7947, .ofNat 10624, .negSucc 14260, .ofNat 22900, .negSucc 40477, .ofNat 60998, .negSucc 61549, .ofNat 14750, .ofNat 80559, .negSucc 179000, .ofNat 206676, .negSucc 111053, .negSucc 95039, .ofNat 331611, .negSucc 497286, .ofNat 531133, .negSucc 444265, .ofNat 299894, .negSucc 164673, .ofNat 73299, .negSucc 26124, .ofNat 7294, .negSucc 1538, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly17_41_s59 : List ℤ := [.ofNat 0, .ofNat 7, .negSucc 20, .ofNat 37, .negSucc 47, .ofNat 52, .negSucc 27, .negSucc 44, .ofNat 114, .negSucc 108, .ofNat 105, .negSucc 212, .ofNat 179, .ofNat 738, .negSucc 3296, .ofNat 7648, .negSucc 13128, .ofNat 18825, .negSucc 25357, .ofNat 37297, .negSucc 61225, .ofNat 93394, .negSucc 104292, .ofNat 45259, .ofNat 108701, .negSucc 308950, .ofNat 430870, .negSucc 341472, .negSucc 3239, .ofNat 505013, .negSucc 963883, .ofNat 1194370, .negSucc 1134758, .ofNat 867068, .negSucc 541271, .ofNat 276580, .negSucc 114909, .ofNat 38263, .negSucc 9972, .ofNat 1960, .negSucc 272, .ofNat 24, .negSucc 0]

noncomputable def poly17_41 : ℕ → List ℤ
  | 0 => poly17_41_s0
  | 1 => poly17_41_s1
  | 2 => poly17_41_s2
  | 3 => poly17_41_s3
  | 4 => poly17_41_s4
  | 5 => poly17_41_s5
  | 6 => poly17_41_s6
  | 7 => poly17_41_s7
  | 8 => poly17_41_s8
  | 9 => poly17_41_s9
  | 10 => poly17_41_s10
  | 11 => poly17_41_s11
  | 12 => poly17_41_s12
  | 13 => poly17_41_s13
  | 14 => poly17_41_s14
  | 15 => poly17_41_s15
  | 16 => poly17_41_s16
  | 17 => poly17_41_s17
  | 18 => poly17_41_s18
  | 19 => poly17_41_s19
  | 20 => poly17_41_s20
  | 21 => poly17_41_s21
  | 22 => poly17_41_s22
  | 23 => poly17_41_s23
  | 24 => poly17_41_s24
  | 25 => poly17_41_s25
  | 26 => poly17_41_s26
  | 27 => poly17_41_s27
  | 28 => poly17_41_s28
  | 29 => poly17_41_s29
  | 30 => poly17_41_s30
  | 31 => poly17_41_s31
  | 32 => poly17_41_s32
  | 33 => poly17_41_s33
  | 34 => poly17_41_s34
  | 35 => poly17_41_s35
  | 36 => poly17_41_s36
  | 37 => poly17_41_s37
  | 38 => poly17_41_s38
  | 39 => poly17_41_s39
  | 40 => poly17_41_s40
  | 41 => poly17_41_s41
  | 42 => poly17_41_s42
  | 43 => poly17_41_s43
  | 44 => poly17_41_s44
  | 45 => poly17_41_s45
  | 46 => poly17_41_s46
  | 47 => poly17_41_s47
  | 48 => poly17_41_s48
  | 49 => poly17_41_s49
  | 50 => poly17_41_s50
  | 51 => poly17_41_s51
  | 52 => poly17_41_s52
  | 53 => poly17_41_s53
  | 54 => poly17_41_s54
  | 55 => poly17_41_s55
  | 56 => poly17_41_s56
  | 57 => poly17_41_s57
  | 58 => poly17_41_s58
  | 59 => poly17_41_s59
  | 60 => []
  | 61 => polyD17_41
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit17_41 : OrbitCert where
  a := 17
  b := 41
  k := 5
  n := 60
  node := node17_41
  win := winIdx17_41
  lose := loseIdx17_41
  dist := dist17_41
  poly := poly17_41
  polyD := polyD17_41

theorem orbit17_41_graph : orbit17_41.checkGraph = true := by
  decide +kernel

theorem orbit17_41_harmonic_part1 :
    (List.range' 0 20).all orbit17_41.harmonicAt = true := by
  decide +kernel

theorem orbit17_41_harmonic_part2 :
    (List.range' 20 20).all orbit17_41.harmonicAt = true := by
  decide +kernel

theorem orbit17_41_harmonic_part3 :
    (List.range' 40 20).all orbit17_41.harmonicAt = true := by
  decide +kernel

theorem orbit17_41_harmonic : ∀ i < orbit17_41.n, orbit17_41.harmonicAt i = true := by
  intro i hi
  have hn : orbit17_41.n = 60 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60)) with h | h | h
  · exact range'_all_apply orbit17_41_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit17_41_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit17_41_harmonic_part3 (by omega) (by omega)

theorem orbit17_41_excess :
    zpolyEq (orbit17_41.excessPoly 28 52 4)
      (zpolyShift 4 (zpolyMulOneSub2W polyR17_41)) = true := by
  decide +kernel

theorem polyR17_41_bern : bernCert polyR17_41 bernR17_41 = true := by
  decide +kernel

theorem polyD17_41_bern : bernCert polyD17_41 bernD17_41 = true := by
  decide +kernel

theorem polyR17_41_quarter : homogQuarter polyR17_41 = (12765213578604115735891812, 43) := by
  decide +kernel

theorem polyD17_41_quarter : homogQuarter polyD17_41 = (4835564564849618199988804, 41) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{17/41} ⊆ S_{17/41}`: the cap is obstructed. -/
theorem coarseGrid_subset_17_41 :
    CoarseGrid 41 ⊆ ReachableOneSubL ((17 : ℝ) / 41) := by
  have hmem : (17, 41) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (17, 41) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 17/41`. -/
theorem no_schweinsberg_17_41 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((17 : ℝ) / 41) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 17) (b := 41)
    (by omega) (by omega) coarseGrid_subset_17_41

theorem fortune_17_41_mem :
    ((639 : ℝ) / 1312) ∈ Set.Ioo ((17 : ℝ) / 41) (1 - ((17 : ℝ) / 41)) := by
  constructor <;> norm_num

theorem stake_17_41_lt_boldStake :
    ((543 : ℝ) / 1312) < boldStake ((17 : ℝ) / 41) ((639 : ℝ) / 1312) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_17_41 :
    IsValidStake ((17 : ℝ) / 41) ((639 : ℝ) / 1312) ((543 : ℝ) / 1312) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR17_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR17_41 w :=
  zpolyEval_pos_of_bernCert polyR17_41_bern hw

lemma polyD17_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD17_41 w :=
  zpolyEval_pos_of_bernCert polyD17_41_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 17/41` at
`(639/1312, 543/1312)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_17_41_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((17 : ℝ) / 41) w Q) :
    bellmanExcess w Q ((639 : ℝ) / 1312) ((543 : ℝ) / 1312) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR17_41 w / zpolyEval polyD17_41 w :=
  orbit17_41.excess_eq orbit17_41_graph orbit17_41_harmonic
    (ix := 28) (ip := 52) (im := 4) (by decide) (by decide) (by decide)
    orbit17_41_excess
    (by rw [show orbit17_41.a = 17 from rfl, show orbit17_41.b = 41 from rfl]; norm_num)
    (by rw [show orbit17_41.node 28 = 639 from rfl, show orbit17_41.M = 1312 from rfl]; norm_num)
    (by rw [show orbit17_41.node 52 = 1182 from rfl, show orbit17_41.M = 1312 from rfl]; norm_num)
    (by rw [show orbit17_41.node 4 = 96 from rfl, show orbit17_41.M = 1312 from rfl]; norm_num)
    hw (polyD17_41_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_17_41_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((17 : ℝ) / 41) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((639 : ℝ) / 1312) ((543 : ℝ) / 1312) =
      3191303394651028933972953 / 9903236228812018073577070592 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_17_41_eq_rat hw hQ, zpolyEval_quarter polyR17_41_quarter,
    zpolyEval_quarter polyD17_41_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `543/1312` strictly beats bold play at `639/1312`. -/
theorem bellmanExcess_17_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((17 : ℝ) / 41) w Q) :
    0 < bellmanExcess w Q ((639 : ℝ) / 1312) ((543 : ℝ) / 1312) := by
  rw [bellmanExcess_17_41_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR17_41_pos hw
  have hD_pos := polyD17_41_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (17/41) w` has strictly positive
one-step Bellman excess at `(639/1312, 543/1312)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_17_41_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((17 : ℝ) / 41) w) ((639 : ℝ) / 1312) ((543 : ℝ) / 1312) :=
  bellmanExcess_17_41_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 17/41` (used in `Sturm50`). -/
theorem witness_17_41 :
    ∃ x s : ℝ, x ∈ DyadicOver 41 ∧ s ∈ DyadicOver 41 ∧
      0 < s ∧ s < boldStake ((17 : ℝ) / 41) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((17 : ℝ) / 41) w) x s :=
  ⟨((639 : ℝ) / 1312), ((543 : ℝ) / 1312),
    ⟨5, 639, by push_cast; norm_num⟩,
    ⟨5, 543, by push_cast; norm_num⟩,
    by norm_num, stake_17_41_lt_boldStake, fun _ hw => boldValue_17_41_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 17/41` (used in `Sturm50`). -/
theorem valid_witness_17_41 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((17 : ℝ) / 41) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((17 : ℝ) / 41) w) x s :=
  ⟨((639 : ℝ) / 1312), ⟨by norm_num, by norm_num⟩, ((543 : ℝ) / 1312), isValidStake_17_41,
    fun _ hw => boldValue_17_41_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

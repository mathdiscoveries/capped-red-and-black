module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 18/49`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 33/98` (bold stake `18/49`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 51 states `node i / 98`
(`98 = 2^1 · 49`). Each state's bold value is `poly i / D` with `D` of degree
48; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 41. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node18_49 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 12
  | 6 => 13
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
  | 43 => 84
  | 44 => 85
  | 45 => 86
  | 46 => 88
  | 47 => 90
  | 48 => 92
  | 49 => 94
  | 50 => 96
  | 51 => 0
  | 52 => 98
  | _ => 0

noncomputable def winIdx18_49 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 8
  | 4 => 10
  | 5 => 12
  | 6 => 13
  | 7 => 14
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
  | 18 => 37
  | 19 => 38
  | 20 => 39
  | 21 => 40
  | 22 => 41
  | 23 => 42
  | 24 => 43
  | 25 => 44
  | 26 => 45
  | 27 => 46
  | 28 => 47
  | 29 => 48
  | 30 => 49
  | 31 => 50
  | 32 => 52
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

noncomputable def loseIdx18_49 : ℕ → ℕ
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
  | 18 => 51
  | 19 => 0
  | 20 => 1
  | 21 => 2
  | 22 => 3
  | 23 => 4
  | 24 => 5
  | 25 => 6
  | 26 => 7
  | 27 => 8
  | 28 => 9
  | 29 => 10
  | 30 => 11
  | 31 => 12
  | 32 => 13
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
  | 43 => 36
  | 44 => 37
  | 45 => 38
  | 46 => 40
  | 47 => 42
  | 48 => 45
  | 49 => 47
  | 50 => 49
  | _ => 51

noncomputable def dist18_49 : ℕ → ℕ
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
  | 32 => 1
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
noncomputable def polyD18_49 : List ℤ := [.ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 7, .negSucc 20, .ofNat 34, .negSucc 31, .ofNat 23, .negSucc 30, .ofNat 56, .negSucc 68, .ofNat 41, .ofNat 79, .negSucc 475, .ofNat 1566, .negSucc 3909, .ofNat 7990, .negSucc 14238, .ofNat 23660, .negSucc 38633, .ofNat 62754, .negSucc 98719, .ofNat 144624, .negSucc 190258, .ofNat 214859, .negSucc 186147, .ofNat 61022, .ofNat 207852, .negSucc 654043, .ofNat 1271348, .negSucc 1995100, .ofNat 2705057, .negSucc 3250362, .ofNat 3489979, .negSucc 3343522, .ofNat 2837213, .negSucc 2110480, .ofNat 1360172, .negSucc 750100, .ofNat 349184, .negSucc 135057, .ofNat 42548, .negSucc 10627, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 41). -/
noncomputable def polyR18_49 : List ℤ := [.ofNat 1, .negSucc 5, .ofNat 16, .negSucc 22, .ofNat 7, .ofNat 62, .negSucc 218, .ofNat 497, .negSucc 886, .ofNat 1243, .negSucc 1246, .ofNat 528, .ofNat 1247, .negSucc 4449, .ofNat 9630, .negSucc 18063, .ofNat 33409, .negSucc 63336, .ofNat 117292, .negSucc 197850, .ofNat 291493, .negSucc 372264, .ofNat 422468, .negSucc 449507, .ofNat 474214, .negSucc 503797, .ofNat 530022, .negSucc 555325, .ofNat 599080, .negSucc 662880, .ofNat 704302, .negSucc 666984, .ofNat 537111, .negSucc 359040, .ofNat 196479, .negSucc 86946, .ofNat 30632, .negSucc 8395, .ofNat 1727, .negSucc 250, .ofNat 23, .negSucc 0]

noncomputable def bernR18_49 : List ℕ := [53396494905, 2456238765630, 55010073439676, 799325646029944, 8472475435863424, 69832486668259840, 465911989489674176, 2586278557375737728, 12184227868716763392, 49449418009648829952, 174898442385995172864, 544048160317978161152, 1499310033361048006656, 3682268543413316419584, 8098286772585469149184, 16010843698257498144768, 28545587388055616356352, 46009308792987040088064, 67168415589279036604416, 88941644103328125157376, 106922289910601430859776, 116751365899653583208448, 115798846549015262134272, 104285341435524418633728, 85202498095541259337728, 63069420672598136586240, 42220869427945608839168, 25499620492384072105984, 13851994270274603188224, 6742280562940345057280, 2926620611574188998656, 1126305299874308947968, 381532302135709925376, 112734674809476087808, 28723892435491487744, 6217677129098723328, 1121020274238554112, 163794659506651136, 18632598922199040, 1548112371908608, 83562883710976, 2199023255552]

noncomputable def bernD18_49 : List ℕ := [210827065514975, 10119699144718800, 237883607822081392, 3649716109521728832, 41095883585615154880, 362072985721535792000, 2598701884051656939392, 15619903331764383475712, 80217612872289911088896, 357364104076148752803840, 1397412521154726240277504, 4841602368444082921760768, 14976373012184207641735168, 41618384068492769785372672, 104439742247364976987652096, 237691610096285046018179072, 492364377604993603237249024, 931072242814898792689041408, 1611326385645309012669890560, 2557264447170251836731949056, 3728033401637832323892248576, 4998784739167278835204882432, 6171051213721048662686040064, 7018816872452095163110522880, 7357924914190335686375112704, 7110340794619032396760088576, 6332971957720301661390372864, 5196675328023063455426674688, 3925906593258275520978616320, 2727825743182660401402740736, 1740935564128006455034904576, 1018858344633980421924716544, 545653732315855926830563328, 266752908614865572631412736, 118682494026996427926798336, 47883796950866228794097664, 17443987780979921027858432, 5708391681378056623095808, 1667559068696373314453504, 431561551967672091017216, 98020534200162603499520, 19309839313813528117248, 3249709868829909188608, 457935571464147173376, 52560156652715638784, 4719490934507569152, 310959480521097216, 13370061393756160, 281474976710656]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly18_49_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 16, .ofNat 27, .negSucc 14, .negSucc 47, .ofNat 202, .negSucc 501, .ofNat 935, .negSucc 1271, .ofNat 1078, .ofNat 46, .negSucc 2216, .ofNat 5038, .negSucc 7120, .ofNat 6113, .negSucc 1153, .negSucc 2328, .negSucc 10634, .ofNat 62496, .negSucc 174722, .ofNat 352653, .negSucc 567469, .ofNat 749730, .negSucc 809175, .ofNat 674235, .negSucc 326713, .negSucc 181947, .ofNat 731681, .negSucc 1161575, .ofNat 1336980, .negSucc 1226120, .ofNat 919774, .negSucc 567886, .ofNat 287806, .negSucc 118674, .ofNat 39216, .negSucc 10142, .ofNat 1979, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 16, .ofNat 27, .negSucc 14, .negSucc 47, .ofNat 202, .negSucc 501, .ofNat 935, .negSucc 1271, .ofNat 1078, .ofNat 46, .negSucc 2216, .ofNat 5038, .negSucc 7120, .ofNat 6113, .negSucc 1153, .negSucc 2328, .negSucc 10634, .ofNat 62496, .negSucc 174722, .ofNat 352653, .negSucc 567469, .ofNat 749730, .negSucc 809175, .ofNat 674235, .negSucc 326713, .negSucc 181947, .ofNat 731681, .negSucc 1161575, .ofNat 1336980, .negSucc 1226120, .ofNat 919774, .negSucc 567886, .ofNat 287806, .negSucc 118674, .ofNat 39216, .negSucc 10142, .ofNat 1979, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 6, .negSucc 19, .ofNat 43, .negSucc 53, .ofNat 27, .ofNat 32, .negSucc 125, .ofNat 316, .negSucc 577, .ofNat 591, .ofNat 114, .negSucc 1600, .ofNat 3193, .negSucc 3779, .ofNat 2500, .ofNat 208, .negSucc 672, .negSucc 10338, .ofNat 48553, .negSucc 133811, .ofNat 282322, .negSucc 492476, .ofNat 732465, .negSucc 950637, .ofNat 1117816, .negSucc 1265324, .ofNat 1460916, .negSucc 1724424, .ofNat 1969910, .negSucc 2050814, .ofNat 1874660, .negSucc 1477456, .ofNat 994517, .negSucc 567592, .ofNat 272256, .negSucc 108411, .ofNat 35207, .negSucc 9086, .ofNat 1793, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 16, .ofNat 27, .negSucc 14, .negSucc 47, .ofNat 202, .negSucc 501, .ofNat 935, .negSucc 1271, .ofNat 1078, .ofNat 46, .negSucc 2216, .ofNat 5038, .negSucc 7120, .ofNat 6113, .negSucc 1153, .negSucc 2328, .negSucc 10634, .ofNat 62496, .negSucc 174722, .ofNat 352653, .negSucc 567469, .ofNat 749730, .negSucc 809175, .ofNat 674235, .negSucc 326713, .negSucc 181947, .ofNat 731681, .negSucc 1161575, .ofNat 1336980, .negSucc 1226120, .ofNat 919774, .negSucc 567886, .ofNat 287806, .negSucc 118674, .ofNat 39216, .negSucc 10142, .ofNat 1979, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 9, .negSucc 10, .ofNat 16, .negSucc 7, .negSucc 66, .ofNat 245, .negSucc 474, .ofNat 695, .negSucc 907, .ofNat 905, .ofNat 4, .negSucc 2497, .ofNat 6406, .negSucc 10721, .ofNat 14240, .negSucc 15115, .ofNat 9469, .ofNat 7085, .negSucc 31852, .ofNat 46078, .negSucc 13627, .negSucc 110799, .ofNat 369359, .negSucc 785171, .ofNat 1340417, .negSucc 1959807, .ofNat 2521835, .negSucc 2900591, .ofNat 3010200, .negSucc 2826252, .ofNat 2388447, .negSucc 1795300, .ofNat 1181270, .negSucc 668632, .ofNat 319825, .negSucc 126868, .ofNat 40842, .negSucc 10377, .ofNat 2001, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 6, .negSucc 19, .ofNat 43, .negSucc 53, .ofNat 27, .ofNat 32, .negSucc 125, .ofNat 316, .negSucc 577, .ofNat 591, .ofNat 114, .negSucc 1600, .ofNat 3193, .negSucc 3779, .ofNat 2500, .ofNat 208, .negSucc 672, .negSucc 10338, .ofNat 48553, .negSucc 133811, .ofNat 282322, .negSucc 492476, .ofNat 732465, .negSucc 950637, .ofNat 1117816, .negSucc 1265324, .ofNat 1460916, .negSucc 1724424, .ofNat 1969910, .negSucc 2050814, .ofNat 1874660, .negSucc 1477456, .ofNat 994517, .negSucc 567592, .ofNat 272256, .negSucc 108411, .ofNat 35207, .negSucc 9086, .ofNat 1793, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 13, .ofNat 29, .negSucc 36, .ofNat 33, .ofNat 5, .negSucc 162, .ofNat 536, .negSucc 1035, .ofNat 1311, .negSucc 956, .negSucc 208, .ofNat 2008, .negSucc 3617, .ofNat 3152, .ofNat 1939, .negSucc 12733, .ofNat 25362, .negSucc 27919, .ofNat 1455, .ofNat 69903, .negSucc 178780, .ofNat 275360, .negSucc 269676, .ofNat 65904, .ofNat 389281, .negSucc 1075812, .ofNat 1898817, .negSucc 2708630, .ofNat 3339274, .negSucc 3661321, .ofNat 3623059, .negSucc 3254872, .ofNat 2647642, .negSucc 1929524, .ofNat 1239868, .negSucc 689719, .ofNat 325889, .negSucc 128202, .ofNat 41052, .negSucc 10398, .ofNat 2002, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .negSucc 1, .ofNat 3, .ofNat 11, .negSucc 41, .ofNat 73, .negSucc 114, .ofNat 254, .negSucc 590, .ofNat 1052, .negSucc 1252, .ofNat 495, .ofNat 2246, .negSucc 8058, .ofNat 16970, .negSucc 26352, .ofNat 30823, .negSucc 25502, .ofNat 12231, .negSucc 5294, .ofNat 31877, .negSucc 122960, .ofNat 293627, .negSucc 520148, .ofNat 731163, .negSucc 827376, .ofNat 725026, .negSucc 400684, .negSucc 85254, .ofNat 599521, .negSucc 984454, .ofNat 1129481, .negSucc 1025941, .ofNat 763853, .negSucc 470478, .ofNat 239299, .negSucc 99633, .ofNat 33440, .negSucc 8833, .ofNat 1770, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 16, .ofNat 27, .negSucc 14, .negSucc 47, .ofNat 202, .negSucc 501, .ofNat 935, .negSucc 1271, .ofNat 1078, .ofNat 46, .negSucc 2216, .ofNat 5038, .negSucc 7120, .ofNat 6113, .negSucc 1153, .negSucc 2328, .negSucc 10634, .ofNat 62496, .negSucc 174722, .ofNat 352653, .negSucc 567469, .ofNat 749730, .negSucc 809175, .ofNat 674235, .negSucc 326713, .negSucc 181947, .ofNat 731681, .negSucc 1161575, .ofNat 1336980, .negSucc 1226120, .ofNat 919774, .negSucc 567886, .ofNat 287806, .negSucc 118674, .ofNat 39216, .negSucc 10142, .ofNat 1979, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 4, .negSucc 0, .negSucc 9, .ofNat 34, .negSucc 81, .ofNat 145, .negSucc 136, .negSucc 96, .ofNat 699, .negSucc 1700, .ofNat 2870, .negSucc 3595, .ofNat 2943, .ofNat 422, .negSucc 8092, .ofNat 20403, .negSucc 34695, .ofNat 47235, .negSucc 57814, .ofNat 68726, .negSucc 76103, .ofNat 69333, .negSucc 51857, .ofNat 63462, .negSucc 166498, .ofNat 398040, .negSucc 738467, .ofNat 1127517, .negSucc 1495995, .ofNat 1772571, .negSucc 1880614, .ofNat 1765522, .negSucc 1443034, .ofNat 1011191, .negSucc 599204, .ofNat 296268, .negSucc 120404, .ofNat 39467, .negSucc 10165, .ofNat 1980, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 9, .negSucc 10, .ofNat 16, .negSucc 7, .negSucc 66, .ofNat 245, .negSucc 474, .ofNat 695, .negSucc 907, .ofNat 905, .ofNat 4, .negSucc 2497, .ofNat 6406, .negSucc 10721, .ofNat 14240, .negSucc 15115, .ofNat 9469, .ofNat 7085, .negSucc 31852, .ofNat 46078, .negSucc 13627, .negSucc 110799, .ofNat 369359, .negSucc 785171, .ofNat 1340417, .negSucc 1959807, .ofNat 2521835, .negSucc 2900591, .ofNat 3010200, .negSucc 2826252, .ofNat 2388447, .negSucc 1795300, .ofNat 1181270, .negSucc 668632, .ofNat 319825, .negSucc 126868, .ofNat 40842, .negSucc 10377, .ofNat 2001, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 6, .negSucc 4, .negSucc 10, .ofNat 51, .negSucc 113, .ofNat 183, .negSucc 228, .ofNat 188, .ofNat 78, .negSucc 690, .ofNat 1518, .negSucc 2113, .ofNat 2101, .negSucc 1824, .ofNat 3020, .negSucc 9148, .ofNat 25141, .negSucc 57194, .ofNat 113153, .negSucc 200611, .ofNat 319930, .negSucc 458339, .ofNat 598212, .negSucc 742439, .ofNat 937999, .negSucc 1265442, .ofNat 1779399, .negSucc 2434737, .ofNat 3068550, .negSucc 3471708, .ofNat 3500546, .negSucc 3144729, .ofNat 2516093, .negSucc 1786096, .ofNat 1115761, .negSucc 606039, .ofNat 281904, .negSucc 110264, .ofNat 35464, .negSucc 9109, .ofNat 1794, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 6, .negSucc 19, .ofNat 43, .negSucc 53, .ofNat 27, .ofNat 32, .negSucc 125, .ofNat 316, .negSucc 577, .ofNat 591, .ofNat 114, .negSucc 1600, .ofNat 3193, .negSucc 3779, .ofNat 2500, .ofNat 208, .negSucc 672, .negSucc 10338, .ofNat 48553, .negSucc 133811, .ofNat 282322, .negSucc 492476, .ofNat 732465, .negSucc 950637, .ofNat 1117816, .negSucc 1265324, .ofNat 1460916, .negSucc 1724424, .ofNat 1969910, .negSucc 2050814, .ofNat 1874660, .negSucc 1477456, .ofNat 994517, .negSucc 567592, .ofNat 272256, .negSucc 108411, .ofNat 35207, .negSucc 9086, .ofNat 1793, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 13, .ofNat 29, .negSucc 36, .ofNat 33, .ofNat 5, .negSucc 162, .ofNat 536, .negSucc 1035, .ofNat 1311, .negSucc 956, .negSucc 208, .ofNat 2008, .negSucc 3617, .ofNat 3152, .ofNat 1939, .negSucc 12733, .ofNat 25362, .negSucc 27919, .ofNat 1455, .ofNat 69903, .negSucc 178780, .ofNat 275360, .negSucc 269676, .ofNat 65904, .ofNat 389281, .negSucc 1075812, .ofNat 1898817, .negSucc 2708630, .ofNat 3339274, .negSucc 3661321, .ofNat 3623059, .negSucc 3254872, .ofNat 2647642, .negSucc 1929524, .ofNat 1239868, .negSucc 689719, .ofNat 325889, .negSucc 128202, .ofNat 41052, .negSucc 10398, .ofNat 2002, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .negSucc 1, .ofNat 3, .ofNat 11, .negSucc 41, .ofNat 73, .negSucc 114, .ofNat 254, .negSucc 590, .ofNat 1052, .negSucc 1252, .ofNat 495, .ofNat 2246, .negSucc 8058, .ofNat 16970, .negSucc 26352, .ofNat 30823, .negSucc 25502, .ofNat 12231, .negSucc 5294, .ofNat 31877, .negSucc 122960, .ofNat 293627, .negSucc 520148, .ofNat 731163, .negSucc 827376, .ofNat 725026, .negSucc 400684, .negSucc 85254, .ofNat 599521, .negSucc 984454, .ofNat 1129481, .negSucc 1025941, .ofNat 763853, .negSucc 470478, .ofNat 239299, .negSucc 99633, .ofNat 33440, .negSucc 8833, .ofNat 1770, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 11, .ofNat 16, .negSucc 5, .negSucc 32, .ofNat 135, .negSucc 334, .ofNat 577, .negSucc 663, .ofNat 358, .ofNat 473, .negSucc 1784, .ofNat 3174, .negSucc 3470, .ofNat 1076, .ofNat 3832, .negSucc 6486, .negSucc 2882, .ofNat 35953, .negSucc 100135, .ofNat 189763, .negSucc 278986, .ofNat 326119, .negSucc 292797, .ofNat 166578, .ofNat 26012, .negSucc 216957, .ofNat 306871, .negSucc 200660, .negSucc 135028, .ofNat 633951, .negSucc 1151331, .ofNat 1531144, .negSucc 1671028, .ofNat 1553819, .negSucc 1244177, .ofNat 856160, .negSucc 502032, .ofNat 247794, .negSucc 101365, .ofNat 33691, .negSucc 8856, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 16, .ofNat 27, .negSucc 14, .negSucc 47, .ofNat 202, .negSucc 501, .ofNat 935, .negSucc 1271, .ofNat 1078, .ofNat 46, .negSucc 2216, .ofNat 5038, .negSucc 7120, .ofNat 6113, .negSucc 1153, .negSucc 2328, .negSucc 10634, .ofNat 62496, .negSucc 174722, .ofNat 352653, .negSucc 567469, .ofNat 749730, .negSucc 809175, .ofNat 674235, .negSucc 326713, .negSucc 181947, .ofNat 731681, .negSucc 1161575, .ofNat 1336980, .negSucc 1226120, .ofNat 919774, .negSucc 567886, .ofNat 287806, .negSucc 118674, .ofNat 39216, .negSucc 10142, .ofNat 1979, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 3, .ofNat 2, .negSucc 13, .ofNat 33, .negSucc 63, .ofNat 130, .negSucc 212, .ofNat 183, .ofNat 71, .negSucc 511, .ofNat 1152, .negSucc 2157, .ofNat 3559, .negSucc 5397, .ofNat 8814, .negSucc 16694, .ofNat 32593, .negSucc 58806, .ofNat 94704, .negSucc 133503, .ofNat 155919, .negSucc 125030, .negSucc 9534, .ofNat 295430, .negSucc 755184, .ofNat 1367712, .negSucc 2062754, .ofNat 2730102, .negSucc 3237815, .ofNat 3458720, .negSucc 3312832, .ofNat 2816901, .negSucc 2100621, .ofNat 1356619, .negSucc 749168, .ofNat 349015, .negSucc 135038, .ofNat 42547, .negSucc 10627, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 4, .negSucc 0, .negSucc 9, .ofNat 34, .negSucc 81, .ofNat 145, .negSucc 136, .negSucc 96, .ofNat 699, .negSucc 1700, .ofNat 2870, .negSucc 3595, .ofNat 2943, .ofNat 422, .negSucc 8092, .ofNat 20403, .negSucc 34695, .ofNat 47235, .negSucc 57814, .ofNat 68726, .negSucc 76103, .ofNat 69333, .negSucc 51857, .ofNat 63462, .negSucc 166498, .ofNat 398040, .negSucc 738467, .ofNat 1127517, .negSucc 1495995, .ofNat 1772571, .negSucc 1880614, .ofNat 1765522, .negSucc 1443034, .ofNat 1011191, .negSucc 599204, .ofNat 296268, .negSucc 120404, .ofNat 39467, .negSucc 10165, .ofNat 1980, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 2, .ofNat 4, .ofNat 3, .negSucc 28, .ofNat 78, .negSucc 103, .ofNat 23, .ofNat 163, .negSucc 389, .ofNat 683, .negSucc 998, .ofNat 994, .negSucc 493, .ofNat 330, .negSucc 2125, .ofNat 6807, .negSucc 13365, .ofNat 18584, .negSucc 16199, .negSucc 4904, .ofNat 60323, .negSucc 164070, .ofNat 317507, .negSucc 498699, .ofNat 661160, .negSucc 747550, .ofNat 711203, .negSucc 531511, .ofNat 222151, .ofNat 159681, .negSucc 513396, .ofNat 729504, .negSucc 751089, .ofNat 610222, .negSucc 400934, .ofNat 214127, .negSucc 92509, .ofNat 31920, .negSucc 8603, .ofNat 1748, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 9, .negSucc 10, .ofNat 16, .negSucc 7, .negSucc 66, .ofNat 245, .negSucc 474, .ofNat 695, .negSucc 907, .ofNat 905, .ofNat 4, .negSucc 2497, .ofNat 6406, .negSucc 10721, .ofNat 14240, .negSucc 15115, .ofNat 9469, .ofNat 7085, .negSucc 31852, .ofNat 46078, .negSucc 13627, .negSucc 110799, .ofNat 369359, .negSucc 785171, .ofNat 1340417, .negSucc 1959807, .ofNat 2521835, .negSucc 2900591, .ofNat 3010200, .negSucc 2826252, .ofNat 2388447, .negSucc 1795300, .ofNat 1181270, .negSucc 668632, .ofNat 319825, .negSucc 126868, .ofNat 40842, .negSucc 10377, .ofNat 2001, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 9, .ofNat 14, .negSucc 4, .negSucc 10, .ofNat 23, .negSucc 51, .ofNat 106, .negSucc 70, .negSucc 241, .ofNat 789, .negSucc 1100, .ofNat 562, .ofNat 1191, .negSucc 4081, .ofNat 7212, .negSucc 8336, .ofNat 4535, .ofNat 5282, .negSucc 17188, .ofNat 19628, .ofNat 6527, .negSucc 78210, .ofNat 186354, .negSucc 276183, .ofNat 266211, .negSucc 107123, .negSucc 176424, .ofNat 513883, .negSucc 858022, .ofNat 1211946, .negSucc 1580031, .ofNat 1902815, .negSucc 2060134, .ofNat 1954222, .negSucc 1595671, .ofNat 1107967, .negSucc 647637, .ofNat 315305, .negSucc 126180, .ofNat 40776, .negSucc 10374, .ofNat 2001, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 6, .negSucc 4, .negSucc 10, .ofNat 51, .negSucc 113, .ofNat 183, .negSucc 228, .ofNat 188, .ofNat 78, .negSucc 690, .ofNat 1518, .negSucc 2113, .ofNat 2101, .negSucc 1824, .ofNat 3020, .negSucc 9148, .ofNat 25141, .negSucc 57194, .ofNat 113153, .negSucc 200611, .ofNat 319930, .negSucc 458339, .ofNat 598212, .negSucc 742439, .ofNat 937999, .negSucc 1265442, .ofNat 1779399, .negSucc 2434737, .ofNat 3068550, .negSucc 3471708, .ofNat 3500546, .negSucc 3144729, .ofNat 2516093, .negSucc 1786096, .ofNat 1115761, .negSucc 606039, .ofNat 281904, .negSucc 110264, .ofNat 35464, .negSucc 9109, .ofNat 1794, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .ofNat 2, .negSucc 14, .ofNat 40, .negSucc 75, .ofNat 101, .negSucc 58, .negSucc 124, .ofNat 518, .negSucc 1113, .ofNat 1715, .negSucc 1959, .ofNat 1459, .ofNat 315, .negSucc 3867, .ofNat 8545, .negSucc 11911, .ofNat 11663, .negSucc 7517, .negSucc 1545, .ofNat 21070, .negSucc 54220, .ofNat 84180, .negSucc 67216, .negSucc 47567, .ofNat 289450, .negSucc 656869, .ofNat 1124691, .negSucc 1642652, .ofNat 2125019, .negSucc 2460652, .ofNat 2555232, .negSucc 2377781, .ofNat 1976932, .negSucc 1459485, .ofNat 947263, .negSucc 533313, .ofNat 256254, .negSucc 103095, .ofNat 33942, .negSucc 8879, .ofNat 1772, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 6, .negSucc 19, .ofNat 43, .negSucc 53, .ofNat 27, .ofNat 32, .negSucc 125, .ofNat 316, .negSucc 577, .ofNat 591, .ofNat 114, .negSucc 1600, .ofNat 3193, .negSucc 3779, .ofNat 2500, .ofNat 208, .negSucc 672, .negSucc 10338, .ofNat 48553, .negSucc 133811, .ofNat 282322, .negSucc 492476, .ofNat 732465, .negSucc 950637, .ofNat 1117816, .negSucc 1265324, .ofNat 1460916, .negSucc 1724424, .ofNat 1969910, .negSucc 2050814, .ofNat 1874660, .negSucc 1477456, .ofNat 994517, .negSucc 567592, .ofNat 272256, .negSucc 108411, .ofNat 35207, .negSucc 9086, .ofNat 1793, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 0, .ofNat 7, .negSucc 21, .ofNat 41, .negSucc 42, .negSucc 11, .ofNat 167, .negSucc 426, .ofNat 708, .negSucc 719, .negSucc 121, .ofNat 2344, .negSucc 5638, .ofNat 8280, .negSucc 6580, .negSucc 5654, .ofNat 35273, .negSucc 84010, .ofNat 143687, .negSucc 196965, .ofNat 218670, .negSucc 175101, .ofNat 41377, .ofNat 142691, .negSucc 214857, .negSucc 80527, .ofNat 948938, .negSucc 2393749, .ofNat 4186571, .negSucc 5959612, .ofNat 7321371, .negSucc 7948724, .ofNat 7680155, .negSucc 6596509, .ofNat 5013218, .negSucc 3350349, .ofNat 1954385, .negSucc 986088, .ofNat 425380, .negSucc 154540, .ofNat 46343, .negSucc 11156, .ofNat 2071, .negSucc 277, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .negSucc 2, .ofNat 14, .negSucc 25, .ofNat 40, .negSucc 44, .ofNat 42, .negSucc 100, .ofNat 282, .negSucc 512, .ofNat 616, .negSucc 263, .negSucc 1291, .ofNat 5211, .negSucc 12159, .ofNat 21045, .negSucc 29214, .ofNat 35270, .negSucc 42508, .ofNat 59612, .negSucc 97819, .ofNat 165587, .negSucc 259140, .ofNat 348430, .negSucc 368631, .ofNat 234871, .ofNat 116707, .negSucc 685203, .ofNat 1387282, .negSucc 2071722, .ofNat 2558500, .negSucc 2700530, .ofNat 2455003, .negSucc 1917882, .ofNat 1279324, .negSucc 722413, .ofNat 341658, .negSucc 133496, .ofNat 42316, .negSucc 10605, .ofNat 2023, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 13, .ofNat 29, .negSucc 36, .ofNat 33, .ofNat 5, .negSucc 162, .ofNat 536, .negSucc 1035, .ofNat 1311, .negSucc 956, .negSucc 208, .ofNat 2008, .negSucc 3617, .ofNat 3152, .ofNat 1939, .negSucc 12733, .ofNat 25362, .negSucc 27919, .ofNat 1455, .ofNat 69903, .negSucc 178780, .ofNat 275360, .negSucc 269676, .ofNat 65904, .ofNat 389281, .negSucc 1075812, .ofNat 1898817, .negSucc 2708630, .ofNat 3339274, .negSucc 3661321, .ofNat 3623059, .negSucc 3254872, .ofNat 2647642, .negSucc 1929524, .ofNat 1239868, .negSucc 689719, .ofNat 325889, .negSucc 128202, .ofNat 41052, .negSucc 10398, .ofNat 2002, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 3, .ofNat 4, .negSucc 3, .negSucc 1, .ofNat 34, .negSucc 110, .ofNat 208, .negSucc 256, .ofNat 219, .negSucc 40, .negSucc 503, .ofNat 1666, .negSucc 3260, .ofNat 4653, .negSucc 5371, .ofNat 5523, .negSucc 5423, .ofNat 5050, .negSucc 4257, .ofNat 3698, .negSucc 4671, .ofNat 7289, .negSucc 10915, .ofNat 21326, .negSucc 58581, .ofNat 150783, .negSucc 311140, .ofNat 519431, .negSucc 726167, .ofNat 867918, .negSucc 876862, .ofNat 699784, .negSucc 343709, .negSucc 89317, .ofNat 439677, .negSucc 590049, .ofNat 537869, .negSucc 374979, .ofNat 206852, .negSucc 90971, .ofNat 31689, .negSucc 8581, .ofNat 1747, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .negSucc 1, .ofNat 3, .ofNat 11, .negSucc 41, .ofNat 73, .negSucc 114, .ofNat 254, .negSucc 590, .ofNat 1052, .negSucc 1252, .ofNat 495, .ofNat 2246, .negSucc 8058, .ofNat 16970, .negSucc 26352, .ofNat 30823, .negSucc 25502, .ofNat 12231, .negSucc 5294, .ofNat 31877, .negSucc 122960, .ofNat 293627, .negSucc 520148, .ofNat 731163, .negSucc 827376, .ofNat 725026, .negSucc 400684, .negSucc 85254, .ofNat 599521, .negSucc 984454, .ofNat 1129481, .negSucc 1025941, .ofNat 763853, .negSucc 470478, .ofNat 239299, .negSucc 99633, .ofNat 33440, .negSucc 8833, .ofNat 1770, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 6, .ofNat 5, .ofNat 5, .negSucc 20, .ofNat 49, .negSucc 99, .ofNat 135, .negSucc 39, .negSucc 255, .ofNat 635, .negSucc 838, .ofNat 576, .ofNat 519, .negSucc 2609, .ofNat 4751, .negSucc 4469, .negSucc 951, .ofNat 12289, .negSucc 26267, .ofNat 32875, .negSucc 13685, .negSucc 52068, .ofNat 172026, .negSucc 330032, .ofNat 496118, .negSucc 649799, .ofNat 795856, .negSucc 966566, .ofNat 1212595, .negSucc 1573047, .ofNat 2027362, .negSucc 2469214, .ofNat 2741738, .negSucc 2719493, .ofNat 2380474, .negSucc 1820745, .ofNat 1204207, .negSucc 680508, .ofNat 324079, .negSucc 127947, .ofNat 41029, .negSucc 10397, .ofNat 2002, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 11, .ofNat 16, .negSucc 5, .negSucc 32, .ofNat 135, .negSucc 334, .ofNat 577, .negSucc 663, .ofNat 358, .ofNat 473, .negSucc 1784, .ofNat 3174, .negSucc 3470, .ofNat 1076, .ofNat 3832, .negSucc 6486, .negSucc 2882, .ofNat 35953, .negSucc 100135, .ofNat 189763, .negSucc 278986, .ofNat 326119, .negSucc 292797, .ofNat 166578, .ofNat 26012, .negSucc 216957, .ofNat 306871, .negSucc 200660, .negSucc 135028, .ofNat 633951, .negSucc 1151331, .ofNat 1531144, .negSucc 1671028, .ofNat 1553819, .negSucc 1244177, .ofNat 856160, .negSucc 502032, .ofNat 247794, .negSucc 101365, .ofNat 33691, .negSucc 8856, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .ofNat 0, .negSucc 16, .ofNat 50, .negSucc 86, .ofNat 104, .negSucc 59, .negSucc 144, .ofNat 668, .negSucc 1515, .ofNat 2278, .negSucc 2226, .ofNat 827, .ofNat 1741, .negSucc 4059, .ofNat 2860, .ofNat 6777, .negSucc 28911, .ofNat 61756, .negSucc 91915, .ofNat 92129, .negSucc 30271, .negSucc 104059, .ofNat 263882, .negSucc 330177, .ofNat 149433, .ofNat 384399, .negSucc 1257241, .ofNat 2320586, .negSucc 3336099, .ofNat 4052804, .negSucc 4295538, .ofNat 4034018, .negSucc 3387952, .ofNat 2558992, .negSucc 1739953, .ofNat 1058912, .negSucc 569415, .ofNat 265508, .negSucc 104907, .ofNat 34197, .negSucc 8902, .ofNat 1773, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 16, .ofNat 27, .negSucc 14, .negSucc 47, .ofNat 202, .negSucc 501, .ofNat 935, .negSucc 1271, .ofNat 1078, .ofNat 46, .negSucc 2216, .ofNat 5038, .negSucc 7120, .ofNat 6113, .negSucc 1153, .negSucc 2328, .negSucc 10634, .ofNat 62496, .negSucc 174722, .ofNat 352653, .negSucc 567469, .ofNat 749730, .negSucc 809175, .ofNat 674235, .negSucc 326713, .negSucc 181947, .ofNat 731681, .negSucc 1161575, .ofNat 1336980, .negSucc 1226120, .ofNat 919774, .negSucc 567886, .ofNat 287806, .negSucc 118674, .ofNat 39216, .negSucc 10142, .ofNat 1979, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 13, .negSucc 21, .ofNat 18, .ofNat 15, .negSucc 73, .ofNat 163, .negSucc 286, .ofNat 327, .negSucc 70, .negSucc 503, .ofNat 1188, .negSucc 1743, .ofNat 1807, .negSucc 966, .negSucc 26, .negSucc 1848, .ofNat 10654, .negSucc 28645, .ofNat 54791, .negSucc 83583, .ofNat 99164, .negSucc 66090, .negSucc 70651, .ofNat 365987, .negSucc 842762, .ofNat 1468853, .negSucc 2159118, .ofNat 2797756, .negSucc 3262860, .ofNat 3446173, .negSucc 3281573, .ofNat 2786211, .negSucc 2080309, .ofNat 1346760, .negSucc 745615, .ofNat 348083, .negSucc 134869, .ofNat 42528, .negSucc 10626, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s35 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 3, .ofNat 2, .negSucc 13, .ofNat 33, .negSucc 63, .ofNat 130, .negSucc 212, .ofNat 183, .ofNat 71, .negSucc 511, .ofNat 1152, .negSucc 2157, .ofNat 3559, .negSucc 5397, .ofNat 8814, .negSucc 16694, .ofNat 32593, .negSucc 58806, .ofNat 94704, .negSucc 133503, .ofNat 155919, .negSucc 125030, .negSucc 9534, .ofNat 295430, .negSucc 755184, .ofNat 1367712, .negSucc 2062754, .ofNat 2730102, .negSucc 3237815, .ofNat 3458720, .negSucc 3312832, .ofNat 2816901, .negSucc 2100621, .ofNat 1356619, .negSucc 749168, .ofNat 349015, .negSucc 135038, .ofNat 42547, .negSucc 10627, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s36 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 12, .ofNat 23, .negSucc 11, .negSucc 26, .ofNat 68, .negSucc 106, .ofNat 181, .negSucc 207, .negSucc 114, .ofNat 962, .negSucc 1848, .ofNat 1742, .ofNat 153, .negSucc 3706, .ofNat 7384, .negSucc 7558, .negSucc 1366, .ofNat 24407, .negSucc 61104, .ofNat 99571, .negSucc 111820, .ofNat 59886, .ofNat 74306, .negSucc 247678, .ofNat 356247, .negSucc 312312, .ofNat 138551, .ofNat 36264, .negSucc 100557, .ofNat 74868, .negSucc 86920, .ofNat 232484, .negSucc 472970, .ofNat 670834, .negSucc 712680, .ofNat 593158, .negSucc 395432, .ofNat 212842, .negSucc 92301, .ofNat 31899, .negSucc 8602, .ofNat 1748, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 4, .negSucc 0, .negSucc 9, .ofNat 34, .negSucc 81, .ofNat 145, .negSucc 136, .negSucc 96, .ofNat 699, .negSucc 1700, .ofNat 2870, .negSucc 3595, .ofNat 2943, .ofNat 422, .negSucc 8092, .ofNat 20403, .negSucc 34695, .ofNat 47235, .negSucc 57814, .ofNat 68726, .negSucc 76103, .ofNat 69333, .negSucc 51857, .ofNat 63462, .negSucc 166498, .ofNat 398040, .negSucc 738467, .ofNat 1127517, .negSucc 1495995, .ofNat 1772571, .negSucc 1880614, .ofNat 1765522, .negSucc 1443034, .ofNat 1011191, .negSucc 599204, .ofNat 296268, .negSucc 120404, .ofNat 39467, .negSucc 10165, .ofNat 1980, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 3, .ofNat 6, .negSucc 3, .negSucc 5, .ofNat 34, .negSucc 61, .ofNat 56, .negSucc 86, .ofNat 314, .negSucc 753, .ofNat 1208, .negSucc 1355, .ofNat 538, .ofNat 2593, .negSucc 9380, .ofNat 18966, .negSucc 26599, .ofNat 25851, .negSucc 15024, .ofNat 3401, .negSucc 12807, .ofNat 73148, .negSucc 209868, .ofNat 421423, .negSucc 656039, .ofNat 811355, .negSucc 772207, .ofNat 469437, .ofNat 77385, .negSucc 753947, .ofNat 1379860, .negSucc 1769051, .ofNat 1812011, .negSucc 1535672, .ofNat 1086726, .negSucc 641565, .ofNat 313971, .negSucc 125970, .ofNat 40755, .negSucc 10373, .ofNat 2001, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 8, .negSucc 8, .ofNat 9, .ofNat 15, .negSucc 110, .ofNat 287, .negSucc 441, .ofNat 445, .negSucc 203, .negSucc 531, .ofNat 2211, .negSucc 4847, .ofNat 7438, .negSucc 8458, .ofNat 6985, .negSucc 2956, .negSucc 3764, .ofNat 14352, .negSucc 30677, .ofNat 54384, .negSucc 86758, .ofNat 126419, .negSucc 158016, .ofNat 134951, .ofNat 23217, .negSucc 400901, .ofNat 1038424, .negSucc 1899642, .ofNat 2865434, .negSucc 3739881, .ofNat 4281704, .negSucc 4293856, .ofNat 3744371, .negSucc 2814527, .ofNat 1807486, .negSucc 982561, .ofNat 447323, .negSucc 168268, .ofNat 51360, .negSucc 12396, .ofNat 2277, .negSucc 298, .ofNat 25, .negSucc 0]
noncomputable def poly18_49_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 9, .ofNat 12, .negSucc 0, .negSucc 18, .ofNat 49, .negSucc 114, .ofNat 203, .negSucc 151, .negSucc 246, .ofNat 947, .negSucc 1542, .ofNat 1456, .ofNat 22, .negSucc 3604, .ofNat 8927, .negSucc 13130, .ofNat 11508, .negSucc 997, .negSucc 14896, .ofNat 20509, .ofNat 16193, .negSucc 137102, .ofNat 368719, .negSucc 692317, .ofNat 1041010, .negSucc 1332065, .ofNat 1506678, .negSucc 1554570, .ofNat 1525118, .negSucc 1514294, .ofNat 1605309, .negSucc 1791519, .ofNat 1960590, .negSucc 1971252, .ofNat 1756445, .negSucc 1364006, .ofNat 914472, .negSucc 524543, .ofNat 254487, .negSucc 102842, .ofNat 33919, .negSucc 8878, .ofNat 1772, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s41 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 2, .negSucc 17, .ofNat 74, .negSucc 157, .ofNat 225, .negSucc 195, .negSucc 61, .ofNat 782, .negSucc 2127, .ofNat 3725, .negSucc 4463, .ofNat 3133, .ofNat 438, .negSucc 4234, .ofNat 3010, .ofNat 11907, .negSucc 49927, .ofNat 114328, .negSucc 192305, .ofNat 246799, .negSucc 221120, .ofNat 70836, .ofNat 177683, .negSucc 379200, .ofNat 293463, .ofNat 295988, .negSucc 1433788, .ofNat 2923784, .negSucc 4385337, .ofNat 5393803, .negSucc 5643285, .ofNat 5079194, .negSucc 3931991, .ofNat 2603422, .negSucc 1461732, .ofNat 688385, .negSucc 268155, .ofNat 84823, .negSucc 21231, .ofNat 4047, .negSucc 551, .ofNat 48, .negSucc 1]
noncomputable def poly18_49_s42 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 1, .ofNat 1, .negSucc 6, .ofNat 25, .negSucc 55, .ofNat 74, .negSucc 34, .negSucc 65, .ofNat 206, .negSucc 393, .ofNat 545, .negSucc 356, .negSucc 353, .ofNat 1216, .negSucc 1365, .negSucc 358, .ofNat 5216, .negSucc 13298, .ofNat 21838, .negSucc 26130, .ofNat 23454, .negSucc 15282, .ofNat 6249, .negSucc 7510, .ofNat 49604, .negSucc 190708, .ofNat 497661, .negSucc 1000897, .ofNat 1657572, .negSucc 2356623, .ofNat 2961774, .negSucc 3355559, .ofNat 3458671, .negSucc 3237767, .ofNat 2724262, .negSucc 2029307, .ofNat 1316589, .negSucc 732203, .ofNat 343598, .negSucc 133768, .ofNat 42340, .negSucc 10606, .ofNat 2023, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 15, .ofNat 35, .negSucc 27, .negSucc 35, .ofNat 129, .negSucc 206, .ofNat 311, .negSucc 419, .ofNat 149, .ofNat 1008, .negSucc 2769, .ofNat 3670, .negSucc 2064, .negSucc 2293, .ofNat 7181, .negSucc 6952, .negSucc 8046, .ofNat 49434, .negSucc 124145, .ofNat 223430, .negSucc 310111, .ofNat 316331, .negSucc 175838, .negSucc 107125, .ofNat 417778, .negSucc 607537, .ofNat 658716, .negSucc 756330, .ofNat 1134526, .negSucc 1819674, .ofNat 2543268, .negSucc 2930957, .ofNat 2784524, .negSucc 2199717, .ofNat 1453698, .negSucc 804641, .ofNat 371581, .negSucc 141825, .ofNat 44040, .negSucc 10856, .ofNat 2046, .negSucc 276, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s44 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .negSucc 2, .ofNat 7, .negSucc 5, .negSucc 1, .ofNat 23, .negSucc 81, .ofNat 195, .negSucc 258, .ofNat 9, .ofNat 852, .negSucc 2468, .ofNat 4612, .negSucc 6386, .ofNat 6063, .negSucc 954, .negSucc 12424, .ofNat 36486, .negSucc 69337, .ofNat 105591, .negSucc 143683, .ofNat 189295, .negSucc 243549, .ofNat 290061, .negSucc 311449, .ofNat 330179, .negSucc 416108, .ofNat 625561, .negSucc 928655, .ofNat 1211941, .negSucc 1352164, .ofNat 1273466, .negSucc 948128, .ofNat 395774, .ofNat 281422, .negSucc 889296, .ofNat 1226817, .negSucc 1215007, .ofNat 943499, .negSucc 590228, .ofNat 299551, .negSucc 122911, .ofNat 40294, .negSucc 10329, .ofNat 1999, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .negSucc 1, .ofNat 4, .negSucc 6, .ofNat 17, .negSucc 30, .ofNat 32, .ofNat 8, .negSucc 72, .ofNat 87, .negSucc 86, .ofNat 332, .negSucc 1026, .ofNat 2041, .negSucc 3039, .ofNat 3460, .negSucc 1854, .negSucc 3983, .ofNat 14108, .negSucc 21905, .ofNat 13817, .ofNat 21878, .negSucc 80293, .ofNat 128415, .negSucc 104302, .negSucc 68157, .ofNat 445144, .negSucc 1016440, .ofNat 1675247, .negSucc 2237606, .ofNat 2512993, .negSucc 2387152, .ofNat 1873724, .negSucc 1116554, .ofNat 341067, .ofNat 237540, .negSucc 510470, .ofNat 511918, .negSucc 368119, .ofNat 205436, .negSucc 90757, .ofNat 31668, .negSucc 8580, .ofNat 1747, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s46 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 11, .ofNat 22, .negSucc 13, .negSucc 10, .ofNat 47, .negSucc 129, .ofNat 286, .negSucc 331, .negSucc 125, .ofNat 1250, .negSucc 2558, .ofNat 3040, .negSucc 1354, .negSucc 4102, .ofNat 14098, .negSucc 25967, .ofNat 32629, .negSucc 26744, .ofNat 9761, .negSucc 3227, .ofNat 58438, .negSucc 252015, .ofNat 650446, .negSucc 1251295, .ofNat 1948187, .negSucc 2559223, .ofNat 2899766, .negSucc 2853396, .ofNat 2425645, .negSucc 1768064, .ofNat 1124503, .negSucc 691771, .ofNat 501747, .negSucc 441863, .ofNat 384175, .negSucc 283238, .ofNat 167998, .negSucc 78843, .ofNat 28930, .negSucc 8145, .ofNat 1704, .negSucc 249, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s47 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 4, .ofNat 0, .negSucc 8, .ofNat 39, .negSucc 101, .ofNat 164, .negSucc 140, .negSucc 7, .ofNat 241, .negSucc 543, .ofNat 870, .negSucc 860, .ofNat 82, .ofNat 1094, .negSucc 1015, .negSucc 2902, .ofNat 13565, .negSucc 32753, .ofNat 58797, .negSucc 86602, .ofNat 112339, .negSucc 137456, .ofNat 166156, .negSucc 204018, .ofNat 271974, .negSucc 426460, .ofNat 749392, .negSucc 1290706, .ofNat 2004426, .negSucc 2742847, .ofNat 3323297, .negSucc 3612276, .ofNat 3563868, .negSucc 3206459, .ofNat 2618507, .negSucc 1916356, .ofNat 1235416, .negSucc 688620, .ofNat 325701, .negSucc 128182, .ofNat 41051, .negSucc 10398, .ofNat 2002, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly18_49_s48 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 3, .ofNat 0, .ofNat 6, .negSucc 11, .ofNat 31, .negSucc 68, .ofNat 97, .negSucc 55, .negSucc 57, .ofNat 129, .negSucc 117, .ofNat 350, .negSucc 1317, .ofNat 3147, .negSucc 5556, .ofNat 8066, .negSucc 9224, .ofNat 5861, .ofNat 3853, .negSucc 12353, .negSucc 2910, .ofNat 70815, .negSucc 200891, .ofNat 353333, .negSucc 422976, .ofNat 251004, .ofNat 327154, .negSucc 1400562, .ofNat 2899540, .negSucc 4566897, .ofNat 6021948, .negSucc 6895246, .ofNat 6965934, .negSucc 6240641, .ofNat 4947601, .negSucc 3447049, .ofNat 2089202, .negSucc 1088091, .ofNat 480134, .negSucc 176544, .ofNat 52990, .negSucc 12631, .ofNat 2299, .negSucc 299, .ofNat 25, .negSucc 0]
noncomputable def poly18_49_s49 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 8, .ofNat 10, .negSucc 3, .negSucc 9, .ofNat 55, .negSucc 161, .ofNat 300, .negSucc 336, .ofNat 156, .ofNat 218, .negSucc 728, .ofNat 1345, .negSucc 1689, .ofNat 1022, .ofNat 536, .negSucc 543, .negSucc 5796, .ofNat 24458, .negSucc 60557, .ofNat 115211, .negSucc 184033, .ofNat 261696, .negSucc 348515, .ofNat 448237, .negSucc 560433, .ofNat 690852, .negSucc 884582, .ofNat 1236875, .negSucc 1832246, .ofNat 2641089, .negSucc 3475925, .ofNat 4071044, .negSucc 4230516, .ofNat 3925782, .negSucc 3280348, .ofNat 2481444, .negSucc 1697650, .ofNat 1041292, .negSucc 563864, .ofNat 264221, .negSucc 104699, .ofNat 34176, .negSucc 8901, .ofNat 1773, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly18_49_s50 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 13, .ofNat 20, .negSucc 13, .negSucc 6, .ofNat 72, .negSucc 237, .ofNat 496, .negSucc 668, .ofNat 516, .ofNat 31, .negSucc 890, .ofNat 2005, .negSucc 2993, .ofNat 2791, .negSucc 961, .ofNat 486, .negSucc 9162, .ofNat 38245, .negSucc 99254, .ofNat 199429, .negSucc 337878, .ofNat 508484, .negSucc 708931, .ofNat 941377, .negSucc 1198929, .ofNat 1466145, .negSucc 1761582, .ofNat 2182480, .negSucc 2861269, .ofNat 3819292, .negSucc 4845666, .ofNat 5551869, .negSucc 5596503, .ofNat 4905936, .negSucc 3716151, .ofNat 2418270, .negSucc 1341881, .ofNat 628462, .negSucc 244984, .ofNat 77985, .negSucc 19736, .ofNat 3818, .negSucc 529, .ofNat 47, .negSucc 1]

noncomputable def poly18_49 : ℕ → List ℤ
  | 0 => poly18_49_s0
  | 1 => poly18_49_s1
  | 2 => poly18_49_s2
  | 3 => poly18_49_s3
  | 4 => poly18_49_s4
  | 5 => poly18_49_s5
  | 6 => poly18_49_s6
  | 7 => poly18_49_s7
  | 8 => poly18_49_s8
  | 9 => poly18_49_s9
  | 10 => poly18_49_s10
  | 11 => poly18_49_s11
  | 12 => poly18_49_s12
  | 13 => poly18_49_s13
  | 14 => poly18_49_s14
  | 15 => poly18_49_s15
  | 16 => poly18_49_s16
  | 17 => poly18_49_s17
  | 18 => poly18_49_s18
  | 19 => poly18_49_s19
  | 20 => poly18_49_s20
  | 21 => poly18_49_s21
  | 22 => poly18_49_s22
  | 23 => poly18_49_s23
  | 24 => poly18_49_s24
  | 25 => poly18_49_s25
  | 26 => poly18_49_s26
  | 27 => poly18_49_s27
  | 28 => poly18_49_s28
  | 29 => poly18_49_s29
  | 30 => poly18_49_s30
  | 31 => poly18_49_s31
  | 32 => poly18_49_s32
  | 33 => poly18_49_s33
  | 34 => poly18_49_s34
  | 35 => poly18_49_s35
  | 36 => poly18_49_s36
  | 37 => poly18_49_s37
  | 38 => poly18_49_s38
  | 39 => poly18_49_s39
  | 40 => poly18_49_s40
  | 41 => poly18_49_s41
  | 42 => poly18_49_s42
  | 43 => poly18_49_s43
  | 44 => poly18_49_s44
  | 45 => poly18_49_s45
  | 46 => poly18_49_s46
  | 47 => poly18_49_s47
  | 48 => poly18_49_s48
  | 49 => poly18_49_s49
  | 50 => poly18_49_s50
  | 51 => []
  | 52 => polyD18_49
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit18_49 : OrbitCert where
  a := 18
  b := 49
  k := 1
  n := 51
  node := node18_49
  win := winIdx18_49
  lose := loseIdx18_49
  dist := dist18_49
  poly := poly18_49
  polyD := polyD18_49

theorem orbit18_49_graph : orbit18_49.checkGraph = true := by
  decide +kernel

theorem orbit18_49_harmonic_part1 :
    (List.range' 0 20).all orbit18_49.harmonicAt = true := by
  decide +kernel

theorem orbit18_49_harmonic_part2 :
    (List.range' 20 20).all orbit18_49.harmonicAt = true := by
  decide +kernel

theorem orbit18_49_harmonic_part3 :
    (List.range' 40 11).all orbit18_49.harmonicAt = true := by
  decide +kernel

theorem orbit18_49_harmonic : ∀ i < orbit18_49.n, orbit18_49.harmonicAt i = true := by
  intro i hi
  have hn : orbit18_49.n = 51 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 51)) with h | h | h
  · exact range'_all_apply orbit18_49_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit18_49_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit18_49_harmonic_part3 (by omega) (by omega)

theorem orbit18_49_excess :
    zpolyEq (orbit18_49.excessPoly 25 42 8)
      (zpolyShift 5 (zpolyMulOneSub2W polyR18_49)) = true := by
  decide +kernel

theorem polyR18_49_bern : bernCert polyR18_49 bernR18_49 = true := by
  decide +kernel

theorem polyD18_49_bern : bernCert polyD18_49 bernD18_49 = true := by
  decide +kernel

theorem polyR18_49_quarter : homogQuarter polyR18_49 = (3782669373512191014080940, 42) := by
  decide +kernel

theorem polyD18_49_quarter : homogQuarter polyD18_49 = (257319679117148291592245499004, 49) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{18/49} ⊆ S_{18/49}`: the cap is obstructed. -/
theorem coarseGrid_subset_18_49 :
    CoarseGrid 49 ⊆ ReachableOneSubL ((18 : ℝ) / 49) := by
  have hmem : (18, 49) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (18, 49) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 18/49`. -/
theorem no_schweinsberg_18_49 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((18 : ℝ) / 49) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 18) (b := 49)
    (by omega) (by omega) coarseGrid_subset_18_49

theorem fortune_18_49_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((18 : ℝ) / 49) (1 - ((18 : ℝ) / 49)) := by
  constructor <;> norm_num

theorem stake_18_49_lt_boldStake :
    ((33 : ℝ) / 98) < boldStake ((18 : ℝ) / 49) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_18_49 :
    IsValidStake ((18 : ℝ) / 49) ((1 : ℝ) / 2) ((33 : ℝ) / 98) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR18_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR18_49 w :=
  zpolyEval_pos_of_bernCert polyR18_49_bern hw

lemma polyD18_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD18_49 w :=
  zpolyEval_pos_of_bernCert polyD18_49_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 18/49` at
`(1/2, 33/98)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_18_49_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((18 : ℝ) / 49) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((33 : ℝ) / 98) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR18_49 w / zpolyEval polyD18_49 w :=
  orbit18_49.excess_eq orbit18_49_graph orbit18_49_harmonic
    (ix := 25) (ip := 42) (im := 8) (by decide) (by decide) (by decide)
    orbit18_49_excess
    (by rw [show orbit18_49.a = 18 from rfl, show orbit18_49.b = 49 from rfl]; norm_num)
    (by rw [show orbit18_49.node 25 = 49 from rfl, show orbit18_49.M = 98 from rfl]; norm_num)
    (by rw [show orbit18_49.node 42 = 82 from rfl, show orbit18_49.M = 98 from rfl]; norm_num)
    (by rw [show orbit18_49.node 8 = 16 from rfl, show orbit18_49.M = 98 from rfl]; norm_num)
    hw (polyD18_49_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_18_49_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((18 : ℝ) / 49) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((33 : ℝ) / 98) =
      7565338747024382028161880 / 64329919779287072898061374751 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_18_49_eq_rat hw hQ, zpolyEval_quarter polyR18_49_quarter,
    zpolyEval_quarter polyD18_49_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `33/98` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_18_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((18 : ℝ) / 49) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((33 : ℝ) / 98) := by
  rw [bellmanExcess_18_49_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR18_49_pos hw
  have hD_pos := polyD18_49_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (18/49) w` has strictly positive
one-step Bellman excess at `(1/2, 33/98)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_18_49_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((18 : ℝ) / 49) w) ((1 : ℝ) / 2) ((33 : ℝ) / 98) :=
  bellmanExcess_18_49_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 18/49` (used in `Sturm50`). -/
theorem witness_18_49 :
    ∃ x s : ℝ, x ∈ DyadicOver 49 ∧ s ∈ DyadicOver 49 ∧
      0 < s ∧ s < boldStake ((18 : ℝ) / 49) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((18 : ℝ) / 49) w) x s :=
  ⟨((1 : ℝ) / 2), ((33 : ℝ) / 98),
    ⟨1, 49, by push_cast; norm_num⟩,
    ⟨1, 33, by push_cast; norm_num⟩,
    by norm_num, stake_18_49_lt_boldStake, fun _ hw => boldValue_18_49_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 18/49` (used in `Sturm50`). -/
theorem valid_witness_18_49 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((18 : ℝ) / 49) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((18 : ℝ) / 49) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((33 : ℝ) / 98), isValidStake_18_49,
    fun _ hw => boldValue_18_49_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

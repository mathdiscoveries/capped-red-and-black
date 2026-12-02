module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 17/37`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 4613/9472` and stake `s = 4351/9472` (bold stake `17/37`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 68 states `node i / 9472`
(`9472 = 2^8 · 37`). Each state's bold value is `poly i / D` with `D` of degree
36; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 37. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node17_37 : ℕ → ℕ
  | 0 => 256
  | 1 => 261
  | 2 => 262
  | 3 => 512
  | 4 => 522
  | 5 => 524
  | 6 => 640
  | 7 => 768
  | 8 => 1024
  | 9 => 1044
  | 10 => 1048
  | 11 => 1280
  | 12 => 1344
  | 13 => 1360
  | 14 => 1408
  | 15 => 1536
  | 16 => 1792
  | 17 => 2048
  | 18 => 2088
  | 19 => 2096
  | 20 => 2304
  | 21 => 2560
  | 22 => 2688
  | 23 => 2720
  | 24 => 2816
  | 25 => 3072
  | 26 => 3328
  | 27 => 3584
  | 28 => 3840
  | 29 => 4096
  | 30 => 4176
  | 31 => 4192
  | 32 => 4352
  | 33 => 4608
  | 34 => 4613
  | 35 => 4864
  | 36 => 4992
  | 37 => 5120
  | 38 => 5376
  | 39 => 5408
  | 40 => 5416
  | 41 => 5440
  | 42 => 5632
  | 43 => 5888
  | 44 => 6144
  | 45 => 6400
  | 46 => 6656
  | 47 => 6912
  | 48 => 7168
  | 49 => 7232
  | 50 => 7296
  | 51 => 7424
  | 52 => 7440
  | 53 => 7444
  | 54 => 7680
  | 55 => 7936
  | 56 => 8192
  | 57 => 8352
  | 58 => 8384
  | 59 => 8448
  | 60 => 8456
  | 61 => 8458
  | 62 => 8704
  | 63 => 8960
  | 64 => 8964
  | 65 => 8965
  | 66 => 9216
  | 67 => 9344
  | 68 => 0
  | 69 => 9472
  | _ => 0

noncomputable def winIdx17_37 : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 11
  | 7 => 15
  | 8 => 17
  | 9 => 18
  | 10 => 19
  | 11 => 21
  | 12 => 22
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 27
  | 17 => 29
  | 18 => 30
  | 19 => 31
  | 20 => 33
  | 21 => 37
  | 22 => 38
  | 23 => 41
  | 24 => 42
  | 25 => 44
  | 26 => 46
  | 27 => 48
  | 28 => 54
  | 29 => 56
  | 30 => 57
  | 31 => 58
  | 32 => 62
  | 33 => 63
  | 34 => 65
  | 35 => 66
  | 36 => 67
  | 37 => 69
  | 38 => 69
  | 39 => 69
  | 40 => 69
  | 41 => 69
  | 42 => 69
  | 43 => 69
  | 44 => 69
  | 45 => 69
  | 46 => 69
  | 47 => 69
  | 48 => 69
  | 49 => 69
  | 50 => 69
  | 51 => 69
  | 52 => 69
  | 53 => 69
  | 54 => 69
  | 55 => 69
  | 56 => 69
  | 57 => 69
  | 58 => 69
  | 59 => 69
  | 60 => 69
  | 61 => 69
  | 62 => 69
  | 63 => 69
  | 64 => 69
  | 65 => 69
  | 66 => 69
  | 67 => 69
  | _ => 68

noncomputable def loseIdx17_37 : ℕ → ℕ
  | 0 => 68
  | 1 => 68
  | 2 => 68
  | 3 => 68
  | 4 => 68
  | 5 => 68
  | 6 => 68
  | 7 => 68
  | 8 => 68
  | 9 => 68
  | 10 => 68
  | 11 => 68
  | 12 => 68
  | 13 => 68
  | 14 => 68
  | 15 => 68
  | 16 => 68
  | 17 => 68
  | 18 => 68
  | 19 => 68
  | 20 => 68
  | 21 => 68
  | 22 => 68
  | 23 => 68
  | 24 => 68
  | 25 => 68
  | 26 => 68
  | 27 => 68
  | 28 => 68
  | 29 => 68
  | 30 => 68
  | 31 => 68
  | 32 => 68
  | 33 => 0
  | 34 => 1
  | 35 => 3
  | 36 => 6
  | 37 => 7
  | 38 => 11
  | 39 => 12
  | 40 => 13
  | 41 => 14
  | 42 => 16
  | 43 => 20
  | 44 => 24
  | 45 => 26
  | 46 => 28
  | 47 => 32
  | 48 => 35
  | 49 => 36
  | 50 => 37
  | 51 => 38
  | 52 => 39
  | 53 => 40
  | 54 => 43
  | 55 => 45
  | 56 => 47
  | 57 => 49
  | 58 => 50
  | 59 => 51
  | 60 => 52
  | 61 => 53
  | 62 => 55
  | 63 => 59
  | 64 => 60
  | 65 => 61
  | 66 => 63
  | 67 => 66
  | _ => 68

noncomputable def dist17_37 : ℕ → ℕ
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
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 2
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
  | 60 => 1
  | 61 => 1
  | 62 => 1
  | 63 => 1
  | 64 => 1
  | 65 => 1
  | 66 => 1
  | 67 => 1
  | _ => 0

/-- Common denominator `D` (degree 36) of every orbit value. -/
noncomputable def polyD17_37 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 1, .ofNat 18, .negSucc 71, .ofNat 168, .negSucc 251, .ofNat 252, .negSucc 167, .ofNat 72, .negSucc 18, .ofNat 20, .negSucc 153, .ofNat 833, .negSucc 3195, .ofNat 9248, .negSucc 20943, .ofNat 38012, .negSucc 56133, .ofNat 68068, .negSucc 68067, .ofNat 56134, .negSucc 38011, .ofNat 20944, .negSucc 9247, .ofNat 3196, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 37). -/
noncomputable def polyR17_37 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 21, .negSucc 40, .ofNat 79, .negSucc 166, .ofNat 300, .negSucc 399, .ofNat 377, .negSucc 193, .negSucc 118, .ofNat 387, .negSucc 71, .negSucc 1946, .ofNat 7537, .negSucc 19646, .ofNat 42319, .negSucc 78376, .ofNat 123495, .negSucc 159220, .ofNat 151030, .negSucc 57362, .negSucc 148463, .ofNat 450548, .negSucc 776171, .ofNat 1016699, .negSucc 1082867, .ofNat 958764, .negSucc 710172, .ofNat 439481, .negSucc 225723, .ofNat 95130, .negSucc 32337, .ofNat 8646, .negSucc 1749, .ofNat 252, .negSucc 22, .ofNat 1]

noncomputable def bernR17_37 : List ℕ := [159377075, 10208523490, 282410513184, 4735823121488, 55392984517280, 487708059095744, 3389326419683456, 19197781295858176, 90685705853554432, 363401810125784576, 1251586286160719872, 3742618772655284224, 9795277377329901568, 22581480592949411840, 46087212783326003200, 83604813471664308224, 135220017275119403008, 195435197006871265280, 252814867715125936128, 292982803652515725312, 304264415963331428352, 283067946013831462912, 235692949288945451008, 175353118399857164288, 116296680717322027008, 68536785602296676352, 35741944756687601664, 16406672934384435200, 6584351236768661504, 2290408190073896960, 682980021463154688, 172070640579248128, 35922878830477312, 6048611032891392, 789397809135616, 74938589380608, 4604204941312, 137438953472]

noncomputable def bernD17_37 : List ℕ := [68718952445, 2473882288020, 43292944758992, 490653480891128, 4047892522056128, 25906522952506880, 133850435334654464, 573645045638984192, 2079464551905943040, 6469449341855893504, 17467524220145696768, 41286900595053088768, 86014425378947842048, 158795944549966938112, 260879170448104751104, 382622930905142001664, 502192755102408048640, 590815152260071555072, 623638332361312567296, 590815341018205388800, 502193085268031963136, 382623325071725297664, 260879548680291483648, 158796249929399402496, 86014636135953727488, 41287025496107778048, 17467587731449184256, 6469476939542298624, 2079474730653450240, 573648201559572480, 133851247030566912, 25906692973658112, 4047920777134080, 490657063895040, 43293270343680, 2473901162496, 68719476736]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly17_37_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 7, .ofNat 7, .negSucc 7, .ofNat 31, .negSucc 87, .ofNat 214, .negSucc 463, .ofNat 808, .negSucc 1099, .ofNat 1221, .negSucc 1204, .ofNat 1225, .negSucc 1543, .ofNat 2571, .negSucc 4970, .ofNat 9310, .negSucc 14856, .ofNat 18787, .negSucc 17808, .ofNat 11453, .negSucc 3146, .negSucc 2703, .ofNat 4368, .negSucc 3247, .ofNat 1580, .negSucc 527, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly17_37_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 5, .negSucc 26, .ofNat 58, .negSucc 80, .ofNat 87, .negSucc 82, .ofNat 67, .negSucc 29, .negSucc 6, .ofNat 8, .ofNat 45, .negSucc 332, .ofNat 1635, .negSucc 5347, .ofNat 12430, .negSucc 21952, .ofNat 30693, .negSucc 34071, .ofNat 27520, .negSucc 7362, .negSucc 29179, .ofNat 84395, .negSucc 158024, .ofNat 240318, .negSucc 306182, .ofNat 323460, .negSucc 276401, .ofNat 183006, .negSucc 84809, .ofNat 17020, .ofNat 11731, .negSucc 14549, .ofNat 8551, .negSucc 3343, .ofNat 911, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly17_37_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 6, .negSucc 3, .negSucc 28, .ofNat 130, .negSucc 258, .ofNat 226, .ofNat 131, .negSucc 625, .ofNat 775, .negSucc 311, .negSucc 594, .ofNat 1982, .negSucc 5204, .ofNat 13987, .negSucc 34302, .ofNat 70495, .negSucc 117110, .ofNat 153770, .negSucc 153723, .ofNat 104780, .negSucc 23907, .negSucc 51751, .ofNat 91322, .negSucc 89538, .ofNat 63428, .negSucc 34423, .ofNat 14481, .negSucc 4670, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly17_37_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 7, .ofNat 7, .negSucc 7, .ofNat 31, .negSucc 87, .ofNat 214, .negSucc 463, .ofNat 808, .negSucc 1099, .ofNat 1221, .negSucc 1204, .ofNat 1225, .negSucc 1543, .ofNat 2571, .negSucc 4970, .ofNat 9310, .negSucc 14856, .ofNat 18787, .negSucc 17808, .ofNat 11453, .negSucc 3146, .negSucc 2703, .ofNat 4368, .negSucc 3247, .ofNat 1580, .negSucc 527, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly17_37_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 5, .negSucc 26, .ofNat 58, .negSucc 80, .ofNat 87, .negSucc 82, .ofNat 67, .negSucc 29, .negSucc 6, .ofNat 8, .ofNat 45, .negSucc 332, .ofNat 1635, .negSucc 5347, .ofNat 12430, .negSucc 21952, .ofNat 30693, .negSucc 34071, .ofNat 27520, .negSucc 7362, .negSucc 29179, .ofNat 84395, .negSucc 158024, .ofNat 240318, .negSucc 306182, .ofNat 323460, .negSucc 276401, .ofNat 183006, .negSucc 84809, .ofNat 17020, .ofNat 11731, .negSucc 14549, .ofNat 8551, .negSucc 3343, .ofNat 911, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly17_37_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 6, .negSucc 3, .negSucc 28, .ofNat 130, .negSucc 258, .ofNat 226, .ofNat 131, .negSucc 625, .ofNat 775, .negSucc 311, .negSucc 594, .ofNat 1982, .negSucc 5204, .ofNat 13987, .negSucc 34302, .ofNat 70495, .negSucc 117110, .ofNat 153770, .negSucc 153723, .ofNat 104780, .negSucc 23907, .negSucc 51751, .ofNat 91322, .negSucc 89538, .ofNat 63428, .negSucc 34423, .ofNat 14481, .negSucc 4670, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly17_37_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 2, .ofNat 2, .negSucc 26, .ofNat 78, .negSucc 113, .ofNat 82, .ofNat 1, .negSucc 33, .negSucc 49, .ofNat 210, .negSucc 436, .ofNat 1008, .negSucc 2810, .ofNat 7685, .negSucc 17941, .ofNat 34151, .negSucc 52558, .ofNat 65637, .negSucc 66858, .ofNat 55705, .negSucc 37908, .ofNat 20929, .negSucc 9246, .ofNat 3196, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 23, .ofNat 56, .negSucc 75, .ofNat 78, .negSucc 88, .ofNat 129, .negSucc 172, .ofNat 205, .negSucc 303, .ofNat 723, .negSucc 2107, .ofNat 5731, .negSucc 13043, .ofNat 24303, .negSucc 37503, .ofNat 49077, .negSucc 55793, .ofNat 56045, .negSucc 49931, .ofNat 39065, .negSucc 26315, .ofNat 14892, .negSucc 6884, .ofNat 2517, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 7, .ofNat 7, .negSucc 7, .ofNat 31, .negSucc 87, .ofNat 214, .negSucc 463, .ofNat 808, .negSucc 1099, .ofNat 1221, .negSucc 1204, .ofNat 1225, .negSucc 1543, .ofNat 2571, .negSucc 4970, .ofNat 9310, .negSucc 14856, .ofNat 18787, .negSucc 17808, .ofNat 11453, .negSucc 3146, .negSucc 2703, .ofNat 4368, .negSucc 3247, .ofNat 1580, .negSucc 527, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly17_37_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 5, .negSucc 26, .ofNat 58, .negSucc 80, .ofNat 87, .negSucc 82, .ofNat 67, .negSucc 29, .negSucc 6, .ofNat 8, .ofNat 45, .negSucc 332, .ofNat 1635, .negSucc 5347, .ofNat 12430, .negSucc 21952, .ofNat 30693, .negSucc 34071, .ofNat 27520, .negSucc 7362, .negSucc 29179, .ofNat 84395, .negSucc 158024, .ofNat 240318, .negSucc 306182, .ofNat 323460, .negSucc 276401, .ofNat 183006, .negSucc 84809, .ofNat 17020, .ofNat 11731, .negSucc 14549, .ofNat 8551, .negSucc 3343, .ofNat 911, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly17_37_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 6, .negSucc 3, .negSucc 28, .ofNat 130, .negSucc 258, .ofNat 226, .ofNat 131, .negSucc 625, .ofNat 775, .negSucc 311, .negSucc 594, .ofNat 1982, .negSucc 5204, .ofNat 13987, .negSucc 34302, .ofNat 70495, .negSucc 117110, .ofNat 153770, .negSucc 153723, .ofNat 104780, .negSucc 23907, .negSucc 51751, .ofNat 91322, .negSucc 89538, .ofNat 63428, .negSucc 34423, .ofNat 14481, .negSucc 4670, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly17_37_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 2, .ofNat 2, .negSucc 26, .ofNat 78, .negSucc 113, .ofNat 82, .ofNat 1, .negSucc 33, .negSucc 49, .ofNat 210, .negSucc 436, .ofNat 1008, .negSucc 2810, .ofNat 7685, .negSucc 17941, .ofNat 34151, .negSucc 52558, .ofNat 65637, .negSucc 66858, .ofNat 55705, .negSucc 37908, .ofNat 20929, .negSucc 9246, .ofNat 3196, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 4, .negSucc 1, .negSucc 10, .ofNat 33, .negSucc 23, .negSucc 55, .ofNat 171, .negSucc 202, .ofNat 56, .ofNat 241, .negSucc 626, .ofNat 1291, .negSucc 2985, .ofNat 7300, .negSucc 16378, .ofNat 31149, .negSucc 48697, .ofNat 62062, .negSucc 64427, .ofNat 54496, .negSucc 37479, .ofNat 20826, .negSucc 9231, .ofNat 3195, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 23, .ofNat 56, .negSucc 75, .ofNat 76, .negSucc 68, .ofNat 39, .ofNat 67, .negSucc 214, .ofNat 200, .ofNat 303, .negSucc 1867, .ofNat 5640, .negSucc 13004, .ofNat 24129, .negSucc 36516, .ofNat 45048, .negSucc 43349, .ofNat 25853, .ofNat 9024, .negSucc 55080, .ofNat 97886, .negSucc 121243, .ofNat 117317, .negSucc 91628, .ofNat 58259, .negSucc 30054, .ofNat 12427, .negSucc 4027, .ofNat 987, .negSucc 171, .ofNat 19, .negSucc 0]
noncomputable def poly17_37_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 19, .ofNat 36, .negSucc 39, .ofNat 38, .negSucc 48, .ofNat 62, .negSucc 38, .negSucc 1, .negSucc 53, .ofNat 417, .negSucc 1522, .ofNat 4136, .negSucc 8888, .ofNat 15394, .negSucc 21955, .ofNat 26288, .negSucc 26309, .ofNat 20487, .negSucc 8500, .negSucc 7447, .ofNat 22370, .negSucc 30805, .ofNat 30377, .negSucc 23239, .ofNat 14075, .negSucc 6731, .ofNat 2499, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 23, .ofNat 56, .negSucc 75, .ofNat 78, .negSucc 88, .ofNat 129, .negSucc 172, .ofNat 205, .negSucc 303, .ofNat 723, .negSucc 2107, .ofNat 5731, .negSucc 13043, .ofNat 24303, .negSucc 37503, .ofNat 49077, .negSucc 55793, .ofNat 56045, .negSucc 49931, .ofNat 39065, .negSucc 26315, .ofNat 14892, .negSucc 6884, .ofNat 2517, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 14, .ofNat 21, .negSucc 18, .ofNat 19, .negSucc 29, .ofNat 34, .negSucc 22, .ofNat 47, .negSucc 174, .ofNat 494, .negSucc 1280, .ofNat 3023, .negSucc 5937, .ofNat 9475, .negSucc 12500, .ofNat 13941, .negSucc 13201, .ofNat 10481, .negSucc 7267, .ofNat 6228, .negSucc 9413, .ofNat 15914, .negSucc 21776, .ofNat 23051, .negSucc 19007, .ofNat 12272, .negSucc 6172, .ofNat 2379, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 7, .ofNat 7, .negSucc 7, .ofNat 31, .negSucc 87, .ofNat 214, .negSucc 463, .ofNat 808, .negSucc 1099, .ofNat 1221, .negSucc 1204, .ofNat 1225, .negSucc 1543, .ofNat 2571, .negSucc 4970, .ofNat 9310, .negSucc 14856, .ofNat 18787, .negSucc 17808, .ofNat 11453, .negSucc 3146, .negSucc 2703, .ofNat 4368, .negSucc 3247, .ofNat 1580, .negSucc 527, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly17_37_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 5, .negSucc 26, .ofNat 58, .negSucc 80, .ofNat 87, .negSucc 82, .ofNat 67, .negSucc 29, .negSucc 6, .ofNat 8, .ofNat 45, .negSucc 332, .ofNat 1635, .negSucc 5347, .ofNat 12430, .negSucc 21952, .ofNat 30693, .negSucc 34071, .ofNat 27520, .negSucc 7362, .negSucc 29179, .ofNat 84395, .negSucc 158024, .ofNat 240318, .negSucc 306182, .ofNat 323460, .negSucc 276401, .ofNat 183006, .negSucc 84809, .ofNat 17020, .ofNat 11731, .negSucc 14549, .ofNat 8551, .negSucc 3343, .ofNat 911, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly17_37_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 6, .negSucc 3, .negSucc 28, .ofNat 130, .negSucc 258, .ofNat 226, .ofNat 131, .negSucc 625, .ofNat 775, .negSucc 311, .negSucc 594, .ofNat 1982, .negSucc 5204, .ofNat 13987, .negSucc 34302, .ofNat 70495, .negSucc 117110, .ofNat 153770, .negSucc 153723, .ofNat 104780, .negSucc 23907, .negSucc 51751, .ofNat 91322, .negSucc 89538, .ofNat 63428, .negSucc 34423, .ofNat 14481, .negSucc 4670, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly17_37_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 4, .ofNat 8, .negSucc 2, .negSucc 12, .ofNat 19, .negSucc 8, .ofNat 14, .negSucc 49, .ofNat 86, .negSucc 93, .ofNat 66, .ofNat 6, .negSucc 50, .negSucc 219, .ofNat 1282, .negSucc 3558, .ofNat 7413, .negSucc 13541, .ofNat 22798, .negSucc 34529, .ofNat 45044, .negSucc 49061, .ofNat 43862, .negSucc 31838, .ofNat 18565, .negSucc 8567, .ofNat 3060, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 2, .ofNat 2, .negSucc 26, .ofNat 78, .negSucc 113, .ofNat 82, .ofNat 1, .negSucc 33, .negSucc 49, .ofNat 210, .negSucc 436, .ofNat 1008, .negSucc 2810, .ofNat 7685, .negSucc 17941, .ofNat 34151, .negSucc 52558, .ofNat 65637, .negSucc 66858, .ofNat 55705, .negSucc 37908, .ofNat 20929, .negSucc 9246, .ofNat 3196, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 4, .negSucc 1, .negSucc 10, .ofNat 33, .negSucc 23, .negSucc 55, .ofNat 171, .negSucc 202, .ofNat 56, .ofNat 241, .negSucc 626, .ofNat 1291, .negSucc 2985, .ofNat 7300, .negSucc 16378, .ofNat 31149, .negSucc 48697, .ofNat 62062, .negSucc 64427, .ofNat 54496, .negSucc 37479, .ofNat 20826, .negSucc 9231, .ofNat 3195, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 23, .ofNat 56, .negSucc 75, .ofNat 76, .negSucc 68, .ofNat 39, .ofNat 67, .negSucc 214, .ofNat 200, .ofNat 303, .negSucc 1867, .ofNat 5640, .negSucc 13004, .ofNat 24129, .negSucc 36516, .ofNat 45048, .negSucc 43349, .ofNat 25853, .ofNat 9024, .negSucc 55080, .ofNat 97886, .negSucc 121243, .ofNat 117317, .negSucc 91628, .ofNat 58259, .negSucc 30054, .ofNat 12427, .negSucc 4027, .ofNat 987, .negSucc 171, .ofNat 19, .negSucc 0]
noncomputable def poly17_37_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 19, .ofNat 36, .negSucc 39, .ofNat 38, .negSucc 48, .ofNat 62, .negSucc 38, .negSucc 1, .negSucc 53, .ofNat 417, .negSucc 1522, .ofNat 4136, .negSucc 8888, .ofNat 15394, .negSucc 21955, .ofNat 26288, .negSucc 26309, .ofNat 20487, .negSucc 8500, .negSucc 7447, .ofNat 22370, .negSucc 30805, .ofNat 30377, .negSucc 23239, .ofNat 14075, .negSucc 6731, .ofNat 2499, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 23, .ofNat 56, .negSucc 75, .ofNat 78, .negSucc 88, .ofNat 129, .negSucc 172, .ofNat 205, .negSucc 303, .ofNat 723, .negSucc 2107, .ofNat 5731, .negSucc 13043, .ofNat 24303, .negSucc 37503, .ofNat 49077, .negSucc 55793, .ofNat 56045, .negSucc 49931, .ofNat 39065, .negSucc 26315, .ofNat 14892, .negSucc 6884, .ofNat 2517, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 17, .ofNat 35, .negSucc 41, .ofNat 44, .negSucc 46, .ofNat 23, .ofNat 55, .negSucc 131, .ofNat 79, .ofNat 180, .negSucc 540, .ofNat 744, .negSucc 615, .ofNat 321, .negSucc 178, .negSucc 99, .ofNat 2229, .negSucc 9061, .ofNat 22359, .negSucc 39766, .ofNat 54406, .negSucc 58992, .ofNat 51390, .negSucc 36099, .ofNat 20370, .negSucc 9126, .ofNat 3180, .negSucc 831, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 14, .ofNat 21, .negSucc 18, .ofNat 19, .negSucc 29, .ofNat 34, .negSucc 22, .ofNat 47, .negSucc 174, .ofNat 494, .negSucc 1280, .ofNat 3023, .negSucc 5937, .ofNat 9475, .negSucc 12500, .ofNat 13941, .negSucc 13201, .ofNat 10481, .negSucc 7267, .ofNat 6228, .negSucc 9413, .ofNat 15914, .negSucc 21776, .ofNat 23051, .negSucc 19007, .ofNat 12272, .negSucc 6172, .ofNat 2379, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 4, .negSucc 13, .ofNat 21, .negSucc 20, .ofNat 23, .negSucc 23, .ofNat 1, .ofNat 38, .negSucc 21, .negSucc 110, .ofNat 321, .negSucc 471, .ofNat 440, .negSucc 247, .ofNat 92, .negSucc 106, .negSucc 52, .ofNat 1343, .negSucc 4522, .ofNat 8588, .negSucc 10234, .ofNat 6159, .ofNat 3300, .negSucc 13377, .ofNat 18590, .negSucc 17173, .ofNat 11711, .negSucc 6052, .ofNat 2363, .negSucc 678, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 7, .ofNat 7, .negSucc 7, .ofNat 31, .negSucc 87, .ofNat 214, .negSucc 463, .ofNat 808, .negSucc 1099, .ofNat 1221, .negSucc 1204, .ofNat 1225, .negSucc 1543, .ofNat 2571, .negSucc 4970, .ofNat 9310, .negSucc 14856, .ofNat 18787, .negSucc 17808, .ofNat 11453, .negSucc 3146, .negSucc 2703, .ofNat 4368, .negSucc 3247, .ofNat 1580, .negSucc 527, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly17_37_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 5, .negSucc 26, .ofNat 58, .negSucc 80, .ofNat 87, .negSucc 82, .ofNat 67, .negSucc 29, .negSucc 6, .ofNat 8, .ofNat 45, .negSucc 332, .ofNat 1635, .negSucc 5347, .ofNat 12430, .negSucc 21952, .ofNat 30693, .negSucc 34071, .ofNat 27520, .negSucc 7362, .negSucc 29179, .ofNat 84395, .negSucc 158024, .ofNat 240318, .negSucc 306182, .ofNat 323460, .negSucc 276401, .ofNat 183006, .negSucc 84809, .ofNat 17020, .ofNat 11731, .negSucc 14549, .ofNat 8551, .negSucc 3343, .ofNat 911, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly17_37_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 6, .negSucc 3, .negSucc 28, .ofNat 130, .negSucc 258, .ofNat 226, .ofNat 131, .negSucc 625, .ofNat 775, .negSucc 311, .negSucc 594, .ofNat 1982, .negSucc 5204, .ofNat 13987, .negSucc 34302, .ofNat 70495, .negSucc 117110, .ofNat 153770, .negSucc 153723, .ofNat 104780, .negSucc 23907, .negSucc 51751, .ofNat 91322, .negSucc 89538, .ofNat 63428, .negSucc 34423, .ofNat 14481, .negSucc 4670, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly17_37_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 0, .negSucc 5, .ofNat 19, .negSucc 43, .ofNat 107, .negSucc 205, .ofNat 293, .negSucc 345, .ofNat 398, .negSucc 470, .ofNat 557, .negSucc 714, .ofNat 1172, .negSucc 2223, .ofNat 3800, .negSucc 5091, .ofNat 5131, .negSucc 4274, .ofNat 4997, .negSucc 10569, .ofNat 22295, .negSucc 37439, .ofNat 49857, .negSucc 53535, .ofNat 46747, .negSucc 33187, .ofNat 19019, .negSucc 8672, .ofNat 3075, .negSucc 816, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 4, .ofNat 8, .negSucc 2, .negSucc 12, .ofNat 19, .negSucc 8, .ofNat 14, .negSucc 49, .ofNat 86, .negSucc 93, .ofNat 66, .ofNat 6, .negSucc 50, .negSucc 219, .ofNat 1282, .negSucc 3558, .ofNat 7413, .negSucc 13541, .ofNat 22798, .negSucc 34529, .ofNat 45044, .negSucc 49061, .ofNat 43862, .negSucc 31838, .ofNat 18565, .negSucc 8567, .ofNat 3060, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 4, .ofNat 9, .negSucc 5, .negSucc 19, .ofNat 74, .negSucc 163, .ofNat 325, .negSucc 540, .ofNat 561, .ofNat 4, .negSucc 1167, .ofNat 2396, .negSucc 3219, .ofNat 3415, .negSucc 1479, .negSucc 7285, .ofNat 30809, .negSucc 77812, .ofNat 151992, .negSucc 240601, .ofNat 302261, .negSucc 269147, .ofNat 72289, .ofNat 324446, .negSucc 903258, .ofNat 1585285, .negSucc 2229209, .ofNat 2653052, .negSucc 2705685, .ofNat 2361007, .negSucc 1751636, .ofNat 1095510, .negSucc 571543, .ofNat 245420, .negSucc 85181, .ofNat 23295, .negSucc 4830, .ofNat 714, .negSucc 66, .ofNat 3]
noncomputable def poly17_37_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 9, .ofNat 11, .negSucc 7, .ofNat 11, .negSucc 18, .ofNat 15, .negSucc 7, .ofNat 41, .negSucc 151, .ofNat 414, .negSucc 1034, .ofNat 2240, .negSucc 3949, .ofNat 5693, .negSucc 6879, .ofNat 7080, .negSucc 6141, .ofNat 4493, .negSucc 3607, .ofNat 5816, .negSucc 12845, .ofNat 24012, .negSucc 35776, .ofNat 43408, .negSucc 43667, .ofNat 36672, .negSucc 25634, .ofNat 14756, .negSucc 6867, .ofNat 2516, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 6, .negSucc 14, .ofNat 22, .negSucc 21, .ofNat 21, .negSucc 18, .ofNat 8, .ofNat 5, .negSucc 0, .negSucc 36, .ofNat 134, .negSucc 435, .ofNat 1301, .negSucc 3065, .ofNat 5585, .negSucc 8028, .ofNat 9160, .negSucc 7781, .ofNat 3124, .ofNat 4847, .negSucc 15384, .ofNat 27086, .negSucc 37331, .ofNat 41600, .negSucc 35370, .ofNat 18848, .ofNat 869, .negSucc 14439, .ofNat 17599, .negSucc 13241, .ofNat 7088, .negSucc 2771, .ofNat 781, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly17_37_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 2, .ofNat 2, .negSucc 26, .ofNat 78, .negSucc 113, .ofNat 82, .ofNat 1, .negSucc 33, .negSucc 49, .ofNat 210, .negSucc 436, .ofNat 1008, .negSucc 2810, .ofNat 7685, .negSucc 17941, .ofNat 34151, .negSucc 52558, .ofNat 65637, .negSucc 66858, .ofNat 55705, .negSucc 37908, .ofNat 20929, .negSucc 9246, .ofNat 3196, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 4, .negSucc 1, .negSucc 10, .ofNat 33, .negSucc 23, .negSucc 55, .ofNat 171, .negSucc 202, .ofNat 56, .ofNat 241, .negSucc 626, .ofNat 1291, .negSucc 2985, .ofNat 7300, .negSucc 16378, .ofNat 31149, .negSucc 48697, .ofNat 62062, .negSucc 64427, .ofNat 54496, .negSucc 37479, .ofNat 20826, .negSucc 9231, .ofNat 3195, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 2, .ofNat 24, .negSucc 77, .ofNat 159, .negSucc 207, .ofNat 195, .negSucc 199, .ofNat 299, .negSucc 392, .ofNat 279, .ofNat 31, .negSucc 34, .negSucc 1277, .ofNat 4971, .negSucc 10657, .ofNat 14333, .negSucc 8605, .negSucc 11778, .ofNat 42692, .negSucc 70355, .ofNat 80912, .negSucc 71031, .ofNat 49058, .negSucc 26861, .ofNat 11594, .negSucc 3873, .ofNat 969, .negSucc 170, .ofNat 19, .negSucc 0]
noncomputable def poly17_37_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 2, .negSucc 26, .ofNat 78, .negSucc 113, .ofNat 80, .ofNat 23, .negSucc 143, .ofNat 280, .negSucc 449, .ofNat 487, .ofNat 84, .negSucc 2150, .ofNat 7354, .negSucc 17811, .ofNat 33938, .negSucc 51397, .ofNat 60621, .negSucc 50385, .ofNat 13069, .ofNat 51239, .negSucc 132172, .ofNat 209101, .negSucc 257141, .ofNat 259505, .negSucc 218193, .ofNat 153084, .negSucc 89146, .ofNat 42636, .negSucc 16472, .ofNat 5016, .negSucc 1158, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly17_37_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 23, .ofNat 56, .negSucc 75, .ofNat 76, .negSucc 68, .ofNat 39, .ofNat 67, .negSucc 214, .ofNat 200, .ofNat 303, .negSucc 1867, .ofNat 5640, .negSucc 13004, .ofNat 24129, .negSucc 36516, .ofNat 45048, .negSucc 43349, .ofNat 25853, .ofNat 9024, .negSucc 55080, .ofNat 97886, .negSucc 121243, .ofNat 117317, .negSucc 91628, .ofNat 58259, .negSucc 30054, .ofNat 12427, .negSucc 4027, .ofNat 987, .negSucc 171, .ofNat 19, .negSucc 0]
noncomputable def poly17_37_s42 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 19, .ofNat 36, .negSucc 39, .ofNat 38, .negSucc 48, .ofNat 62, .negSucc 38, .negSucc 1, .negSucc 53, .ofNat 417, .negSucc 1522, .ofNat 4136, .negSucc 8888, .ofNat 15394, .negSucc 21955, .ofNat 26288, .negSucc 26309, .ofNat 20487, .negSucc 8500, .negSucc 7447, .ofNat 22370, .negSucc 30805, .ofNat 30377, .negSucc 23239, .ofNat 14075, .negSucc 6731, .ofNat 2499, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s43 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 9, .ofNat 11, .negSucc 9, .ofNat 13, .negSucc 10, .negSucc 9, .ofNat 30, .negSucc 9, .negSucc 48, .ofNat 104, .negSucc 115, .ofNat 72, .negSucc 7, .ofNat 12, .negSucc 75, .negSucc 148, .ofNat 1348, .negSucc 4007, .ofNat 7776, .negSucc 11706, .ofNat 15396, .negSucc 19315, .ofNat 23440, .negSucc 26037, .ofNat 24856, .negSucc 19566, .ofNat 12392, .negSucc 6188, .ofNat 2380, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s44 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 23, .ofNat 56, .negSucc 75, .ofNat 78, .negSucc 88, .ofNat 129, .negSucc 172, .ofNat 205, .negSucc 303, .ofNat 723, .negSucc 2107, .ofNat 5731, .negSucc 13043, .ofNat 24303, .negSucc 37503, .ofNat 49077, .negSucc 55793, .ofNat 56045, .negSucc 49931, .ofNat 39065, .negSucc 26315, .ofNat 14892, .negSucc 6884, .ofNat 2517, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s45 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 4, .ofNat 8, .negSucc 22, .ofNat 53, .negSucc 76, .ofNat 86, .negSucc 92, .ofNat 88, .negSucc 39, .negSucc 18, .negSucc 40, .ofNat 353, .negSucc 888, .ofNat 1357, .negSucc 1378, .ofNat 957, .negSucc 653, .ofNat 912, .negSucc 866, .negSucc 2042, .ofNat 10477, .negSucc 24113, .ofNat 38039, .negSucc 45330, .ofNat 42315, .negSucc 31355, .ofNat 18458, .negSucc 8552, .ofNat 3059, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s46 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 17, .ofNat 35, .negSucc 41, .ofNat 44, .negSucc 46, .ofNat 23, .ofNat 55, .negSucc 131, .ofNat 79, .ofNat 180, .negSucc 540, .ofNat 744, .negSucc 615, .ofNat 321, .negSucc 178, .negSucc 99, .ofNat 2229, .negSucc 9061, .ofNat 22359, .negSucc 39766, .ofNat 54406, .negSucc 58992, .ofNat 51390, .negSucc 36099, .ofNat 20370, .negSucc 9126, .ofNat 3180, .negSucc 831, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s47 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 4, .ofNat 2, .negSucc 5, .ofNat 25, .negSucc 62, .ofNat 151, .negSucc 312, .ofNat 497, .negSucc 620, .ofNat 672, .negSucc 700, .ofNat 776, .negSucc 1019, .ofNat 1719, .negSucc 3323, .ofNat 6005, .negSucc 8871, .ofNat 10069, .negSucc 8572, .ofNat 6076, .negSucc 6318, .ofNat 11921, .negSucc 21722, .ofNat 31163, .negSucc 35324, .ofNat 32215, .negSucc 23800, .ofNat 14195, .negSucc 6747, .ofNat 2500, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s48 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 5, .negSucc 14, .ofNat 21, .negSucc 18, .ofNat 19, .negSucc 29, .ofNat 34, .negSucc 22, .ofNat 47, .negSucc 174, .ofNat 494, .negSucc 1280, .ofNat 3023, .negSucc 5937, .ofNat 9475, .negSucc 12500, .ofNat 13941, .negSucc 13201, .ofNat 10481, .negSucc 7267, .ofNat 6228, .negSucc 9413, .ofNat 15914, .negSucc 21776, .ofNat 23051, .negSucc 19007, .ofNat 12272, .negSucc 6172, .ofNat 2379, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s49 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 6, .negSucc 20, .ofNat 37, .negSucc 43, .ofNat 43, .negSucc 39, .ofNat 27, .negSucc 2, .negSucc 7, .negSucc 17, .ofNat 99, .negSucc 401, .ofNat 1485, .negSucc 4114, .ofNat 8483, .negSucc 13541, .ofNat 17170, .negSucc 16921, .ofNat 10752, .ofNat 2556, .negSucc 23427, .ofNat 51719, .negSucc 85361, .ofNat 116944, .negSucc 133104, .ofNat 122287, .negSucc 86046, .ofNat 40825, .negSucc 5972, .negSucc 9896, .ofNat 11082, .negSucc 6663, .ofNat 2720, .negSucc 777, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s50 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 4, .ofNat 0, .negSucc 28, .ofNat 103, .negSucc 173, .ofNat 124, .ofNat 87, .negSucc 286, .ofNat 236, .ofNat 92, .negSucc 574, .ofNat 1426, .negSucc 3798, .ofNat 10342, .negSucc 24793, .ofNat 48897, .negSucc 77461, .ofNat 97252, .negSucc 94483, .ofNat 66430, .negSucc 25545, .negSucc 9229, .ofNat 25958, .negSucc 25568, .ofNat 16915, .negSucc 8260, .ofNat 3024, .negSucc 813, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s51 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 6, .negSucc 7, .ofNat 9, .negSucc 27, .ofNat 111, .negSucc 283, .ofNat 479, .negSucc 541, .ofNat 331, .ofNat 166, .negSucc 847, .ofNat 1764, .negSucc 3443, .ofNat 7090, .negSucc 14430, .ofNat 26584, .negSucc 41834, .ofNat 54626, .negSucc 58421, .ofNat 50856, .negSucc 35841, .ofNat 20294, .negSucc 9113, .ofNat 3179, .negSucc 831, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s52 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 2, .ofNat 3, .ofNat 0, .negSucc 2, .negSucc 2, .ofNat 45, .negSucc 173, .ofNat 405, .negSucc 618, .ofNat 655, .negSucc 562, .ofNat 571, .negSucc 710, .ofNat 692, .negSucc 401, .ofNat 767, .negSucc 4438, .ofNat 15497, .negSucc 36572, .ofNat 63003, .negSucc 79072, .ofNat 64895, .negSucc 13596, .negSucc 56913, .ofNat 113256, .negSucc 130999, .ofNat 110842, .negSucc 72723, .ofNat 37623, .negSucc 15313, .ofNat 4825, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_37_s53 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 2, .ofNat 4, .ofNat 0, .negSucc 28, .ofNat 103, .negSucc 173, .ofNat 122, .ofNat 111, .negSucc 418, .ofNat 676, .negSucc 897, .ofNat 1009, .negSucc 421, .negSucc 2214, .ofNat 9351, .negSucc 24332, .ofNat 48554, .negSucc 76087, .ofNat 91075, .negSucc 72994, .ofNat 7321, .ofNat 106238, .negSucc 251479, .ofNat 397408, .negSucc 504254, .ofNat 537591, .negSucc 486946, .ofNat 374474, .negSucc 243063, .ofNat 131937, .negSucc 59126, .ofNat 21490, .negSucc 6174, .ofNat 1350, .negSucc 210, .ofNat 21, .negSucc 0]
noncomputable def poly17_37_s54 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 4, .negSucc 13, .ofNat 21, .negSucc 20, .ofNat 23, .negSucc 23, .ofNat 1, .ofNat 38, .negSucc 21, .negSucc 110, .ofNat 321, .negSucc 471, .ofNat 440, .negSucc 247, .ofNat 92, .negSucc 106, .negSucc 52, .ofNat 1343, .negSucc 4522, .ofNat 8588, .negSucc 10234, .ofNat 6159, .ofNat 3300, .negSucc 13377, .ofNat 18590, .negSucc 17173, .ofNat 11711, .negSucc 6052, .ofNat 2363, .negSucc 678, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s55 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .negSucc 5, .ofNat 13, .negSucc 30, .ofNat 76, .negSucc 129, .ofNat 163, .negSucc 180, .ofNat 199, .negSucc 199, .ofNat 189, .negSucc 273, .ofNat 646, .negSucc 1409, .ofNat 2318, .negSucc 2754, .ofNat 2356, .negSucc 1764, .ofNat 2399, .negSucc 4974, .ofNat 8072, .negSucc 8423, .ofNat 3421, .ofNat 6019, .negSucc 15301, .ofNat 19578, .negSucc 17536, .ofNat 11802, .negSucc 6066, .ofNat 2364, .negSucc 678, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s56 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 7, .ofNat 7, .negSucc 7, .ofNat 31, .negSucc 87, .ofNat 214, .negSucc 463, .ofNat 808, .negSucc 1099, .ofNat 1221, .negSucc 1204, .ofNat 1225, .negSucc 1543, .ofNat 2571, .negSucc 4970, .ofNat 9310, .negSucc 14856, .ofNat 18787, .negSucc 17808, .ofNat 11453, .negSucc 3146, .negSucc 2703, .ofNat 4368, .negSucc 3247, .ofNat 1580, .negSucc 527, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly17_37_s57 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 5, .negSucc 26, .ofNat 58, .negSucc 80, .ofNat 87, .negSucc 82, .ofNat 67, .negSucc 29, .negSucc 6, .ofNat 8, .ofNat 45, .negSucc 332, .ofNat 1635, .negSucc 5347, .ofNat 12430, .negSucc 21952, .ofNat 30693, .negSucc 34071, .ofNat 27520, .negSucc 7362, .negSucc 29179, .ofNat 84395, .negSucc 158024, .ofNat 240318, .negSucc 306182, .ofNat 323460, .negSucc 276401, .ofNat 183006, .negSucc 84809, .ofNat 17020, .ofNat 11731, .negSucc 14549, .ofNat 8551, .negSucc 3343, .ofNat 911, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly17_37_s58 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 6, .negSucc 3, .negSucc 28, .ofNat 130, .negSucc 258, .ofNat 226, .ofNat 131, .negSucc 625, .ofNat 775, .negSucc 311, .negSucc 594, .ofNat 1982, .negSucc 5204, .ofNat 13987, .negSucc 34302, .ofNat 70495, .negSucc 117110, .ofNat 153770, .negSucc 153723, .ofNat 104780, .negSucc 23907, .negSucc 51751, .ofNat 91322, .negSucc 89538, .ofNat 63428, .negSucc 34423, .ofNat 14481, .negSucc 4670, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly17_37_s59 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 2, .ofNat 3, .ofNat 0, .negSucc 2, .ofNat 1, .ofNat 7, .negSucc 15, .ofNat 35, .negSucc 108, .ofNat 307, .negSucc 646, .ofNat 1015, .negSucc 1188, .ofNat 945, .negSucc 183, .negSucc 993, .ofNat 2458, .negSucc 4374, .ofNat 7338, .negSucc 12272, .ofNat 20071, .negSucc 30406, .ofNat 40327, .negSucc 44979, .ofNat 41210, .negSucc 30563, .ofNat 18124, .negSucc 8463, .ofNat 3045, .negSucc 814, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s60 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 4, .ofNat 6, .negSucc 2, .negSucc 2, .negSucc 1, .ofNat 66, .negSucc 290, .ofNat 747, .negSucc 1275, .ofNat 1526, .negSucc 1385, .ofNat 1206, .negSucc 1300, .ofNat 1423, .negSucc 1247, .ofNat 2002, .negSucc 8401, .ofNat 29184, .negSucc 73013, .ofNat 137588, .negSucc 198209, .ofNat 212036, .negSucc 146559, .ofNat 12817, .ofNat 132158, .negSucc 223311, .ofNat 232594, .negSucc 180369, .ofNat 109514, .negSucc 52782, .ofNat 20121, .negSucc 5962, .ofNat 1329, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly17_37_s61 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 4, .ofNat 7, .negSucc 3, .negSucc 28, .ofNat 130, .negSucc 258, .ofNat 224, .ofNat 157, .negSucc 781, .ofNat 1347, .negSucc 1741, .ofNat 1979, .negSucc 1449, .negSucc 1772, .ofNat 11412, .negSucc 32850, .ofNat 69691, .negSucc 115393, .ofNat 146219, .negSucc 126057, .ofNat 24182, .ofNat 166985, .negSucc 425785, .ofNat 705022, .negSucc 939674, .ofNat 1062790, .negSucc 1033785, .ofNat 864617, .negSucc 618370, .ofNat 375155, .negSucc 191081, .ofNat 80618, .negSucc 27664, .ofNat 7525, .negSucc 1560, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly17_37_s62 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .ofNat 0, .negSucc 5, .ofNat 19, .negSucc 43, .ofNat 107, .negSucc 205, .ofNat 293, .negSucc 345, .ofNat 398, .negSucc 470, .ofNat 557, .negSucc 714, .ofNat 1172, .negSucc 2223, .ofNat 3800, .negSucc 5091, .ofNat 5131, .negSucc 4274, .ofNat 4997, .negSucc 10569, .ofNat 22295, .negSucc 37439, .ofNat 49857, .negSucc 53535, .ofNat 46747, .negSucc 33187, .ofNat 19019, .negSucc 8672, .ofNat 3075, .negSucc 816, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly17_37_s63 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 4, .ofNat 6, .negSucc 2, .negSucc 2, .ofNat 4, .ofNat 6, .negSucc 24, .ofNat 69, .negSucc 215, .ofNat 584, .negSucc 1205, .ofNat 1914, .negSucc 2371, .ofNat 2206, .negSucc 1147, .negSucc 789, .ofNat 3298, .negSucc 5999, .ofNat 8517, .negSucc 10362, .ofNat 11400, .negSucc 12465, .ofNat 14600, .negSucc 17238, .ofNat 18122, .negSucc 15639, .ofNat 10676, .negSucc 5643, .ofNat 2261, .negSucc 663, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly17_37_s64 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 4, .ofNat 7, .negSucc 8, .ofNat 11, .negSucc 8, .ofNat 0, .negSucc 0, .ofNat 86, .negSucc 428, .ofNat 1206, .negSucc 2274, .ofNat 3054, .negSucc 3079, .ofNat 2664, .negSucc 2525, .ofNat 2744, .negSucc 2824, .ofNat 4083, .negSucc 13599, .ofNat 46834, .negSucc 123141, .ofNat 248614, .negSucc 391931, .ofNat 478314, .negSucc 426663, .ofNat 215511, .ofNat 81329, .negSucc 334525, .ofNat 446658, .negSucc 409767, .ofNat 289051, .negSucc 162142, .ofNat 72886, .negSucc 26082, .ofNat 7292, .negSucc 1538, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly17_37_s65 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 4, .ofNat 7, .negSucc 8, .ofNat 12, .negSucc 10, .negSucc 24, .ofNat 157, .negSucc 370, .ofNat 411, .ofNat 101, .negSucc 1190, .ofNat 2381, .negSucc 3256, .ofNat 3793, .negSucc 3447, .negSucc 302, .ofNat 13031, .negSucc 43429, .ofNat 99346, .negSucc 175836, .ofNat 240669, .negSucc 234264, .ofNat 94106, .ofNat 210871, .negSucc 660838, .ofNat 1186942, .negSucc 1682708, .ofNat 2023409, .negSucc 2105823, .ofNat 1901599, .negSucc 1483820, .ofNat 993680, .negSucc 566254, .ofNat 271701, .negSucc 108282, .ofNat 35190, .negSucc 9085, .ofNat 1793, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly17_37_s66 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 11, .negSucc 9, .ofNat 11, .negSucc 8, .ofNat 0, .ofNat 7, .ofNat 2, .negSucc 32, .ofNat 112, .negSucc 356, .ofNat 968, .negSucc 2041, .ofNat 3372, .negSucc 4453, .ofNat 4650, .negSucc 3372, .ofNat 378, .ofNat 3934, .negSucc 8464, .ofNat 11321, .negSucc 9631, .ofNat 819, .ofNat 14146, .negSucc 29067, .ofNat 36229, .negSucc 32706, .ofNat 22372, .negSucc 11695, .ofNat 4624, .negSucc 1342, .ofNat 271, .negSucc 33, .ofNat 2]
noncomputable def poly17_37_s67 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 14, .ofNat 21, .negSucc 20, .ofNat 21, .negSucc 19, .ofNat 9, .ofNat 7, .negSucc 4, .negSucc 36, .ofNat 163, .negSucc 540, .ofNat 1493, .negSucc 3261, .ofNat 5666, .negSucc 7993, .ofNat 9176, .negSucc 8041, .ofNat 3771, .ofNat 3402, .negSucc 11565, .ofNat 16590, .negSucc 11704, .negSucc 10492, .ofNat 51339, .negSucc 99347, .ofNat 133365, .negSucc 137003, .ofNat 111213, .negSucc 72079, .ofNat 37264, .negSucc 15214, .ofNat 4810, .negSucc 1137, .ofNat 190, .negSucc 19, .ofNat 1]

noncomputable def poly17_37 : ℕ → List ℤ
  | 0 => poly17_37_s0
  | 1 => poly17_37_s1
  | 2 => poly17_37_s2
  | 3 => poly17_37_s3
  | 4 => poly17_37_s4
  | 5 => poly17_37_s5
  | 6 => poly17_37_s6
  | 7 => poly17_37_s7
  | 8 => poly17_37_s8
  | 9 => poly17_37_s9
  | 10 => poly17_37_s10
  | 11 => poly17_37_s11
  | 12 => poly17_37_s12
  | 13 => poly17_37_s13
  | 14 => poly17_37_s14
  | 15 => poly17_37_s15
  | 16 => poly17_37_s16
  | 17 => poly17_37_s17
  | 18 => poly17_37_s18
  | 19 => poly17_37_s19
  | 20 => poly17_37_s20
  | 21 => poly17_37_s21
  | 22 => poly17_37_s22
  | 23 => poly17_37_s23
  | 24 => poly17_37_s24
  | 25 => poly17_37_s25
  | 26 => poly17_37_s26
  | 27 => poly17_37_s27
  | 28 => poly17_37_s28
  | 29 => poly17_37_s29
  | 30 => poly17_37_s30
  | 31 => poly17_37_s31
  | 32 => poly17_37_s32
  | 33 => poly17_37_s33
  | 34 => poly17_37_s34
  | 35 => poly17_37_s35
  | 36 => poly17_37_s36
  | 37 => poly17_37_s37
  | 38 => poly17_37_s38
  | 39 => poly17_37_s39
  | 40 => poly17_37_s40
  | 41 => poly17_37_s41
  | 42 => poly17_37_s42
  | 43 => poly17_37_s43
  | 44 => poly17_37_s44
  | 45 => poly17_37_s45
  | 46 => poly17_37_s46
  | 47 => poly17_37_s47
  | 48 => poly17_37_s48
  | 49 => poly17_37_s49
  | 50 => poly17_37_s50
  | 51 => poly17_37_s51
  | 52 => poly17_37_s52
  | 53 => poly17_37_s53
  | 54 => poly17_37_s54
  | 55 => poly17_37_s55
  | 56 => poly17_37_s56
  | 57 => poly17_37_s57
  | 58 => poly17_37_s58
  | 59 => poly17_37_s59
  | 60 => poly17_37_s60
  | 61 => poly17_37_s61
  | 62 => poly17_37_s62
  | 63 => poly17_37_s63
  | 64 => poly17_37_s64
  | 65 => poly17_37_s65
  | 66 => poly17_37_s66
  | 67 => poly17_37_s67
  | 68 => []
  | 69 => polyD17_37
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit17_37 : OrbitCert where
  a := 17
  b := 37
  k := 8
  n := 68
  node := node17_37
  win := winIdx17_37
  lose := loseIdx17_37
  dist := dist17_37
  poly := poly17_37
  polyD := polyD17_37

theorem orbit17_37_graph : orbit17_37.checkGraph = true := by
  decide +kernel

theorem orbit17_37_harmonic_part1 :
    (List.range' 0 20).all orbit17_37.harmonicAt = true := by
  decide +kernel

theorem orbit17_37_harmonic_part2 :
    (List.range' 20 20).all orbit17_37.harmonicAt = true := by
  decide +kernel

theorem orbit17_37_harmonic_part3 :
    (List.range' 40 20).all orbit17_37.harmonicAt = true := by
  decide +kernel

theorem orbit17_37_harmonic_part4 :
    (List.range' 60 8).all orbit17_37.harmonicAt = true := by
  decide +kernel

theorem orbit17_37_harmonic : ∀ i < orbit17_37.n, orbit17_37.harmonicAt i = true := by
  intro i hi
  have hn : orbit17_37.n = 68 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 68)) with h | h | h | h
  · exact range'_all_apply orbit17_37_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit17_37_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit17_37_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit17_37_harmonic_part4 (by omega) (by omega)

theorem orbit17_37_excess :
    zpolyEq (orbit17_37.excessPoly 34 64 2)
      (zpolyShift 6 (zpolyMulOneSub2W polyR17_37)) = true := by
  decide +kernel

theorem polyR17_37_bern : bernCert polyR17_37 bernR17_37 = true := by
  decide +kernel

theorem polyD17_37_bern : bernCert polyD17_37 bernD17_37 = true := by
  decide +kernel

theorem polyR17_37_quarter : homogQuarter polyR17_37 = (9156505048082019901332, 38) := by
  decide +kernel

theorem polyD17_37_quarter : homogQuarter polyD17_37 = (18889455110628180808804, 37) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{17/37} ⊆ S_{17/37}`: the cap is obstructed. -/
theorem coarseGrid_subset_17_37 :
    CoarseGrid 37 ⊆ ReachableOneSubL ((17 : ℝ) / 37) := by
  have hmem : (17, 37) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (17, 37) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 17/37`. -/
theorem no_schweinsberg_17_37 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((17 : ℝ) / 37) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 17) (b := 37)
    (by omega) (by omega) coarseGrid_subset_17_37

theorem fortune_17_37_mem :
    ((4613 : ℝ) / 9472) ∈ Set.Ioo ((17 : ℝ) / 37) (1 - ((17 : ℝ) / 37)) := by
  constructor <;> norm_num

theorem stake_17_37_lt_boldStake :
    ((4351 : ℝ) / 9472) < boldStake ((17 : ℝ) / 37) ((4613 : ℝ) / 9472) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_17_37 :
    IsValidStake ((17 : ℝ) / 37) ((4613 : ℝ) / 9472) ((4351 : ℝ) / 9472) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR17_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR17_37 w :=
  zpolyEval_pos_of_bernCert polyR17_37_bern hw

lemma polyD17_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD17_37 w :=
  zpolyEval_pos_of_bernCert polyD17_37_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 17/37` at
`(4613/9472, 4351/9472)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_17_37_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((17 : ℝ) / 37) w Q) :
    bellmanExcess w Q ((4613 : ℝ) / 9472) ((4351 : ℝ) / 9472) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR17_37 w / zpolyEval polyD17_37 w :=
  orbit17_37.excess_eq orbit17_37_graph orbit17_37_harmonic
    (ix := 34) (ip := 64) (im := 2) (by decide) (by decide) (by decide)
    orbit17_37_excess
    (by rw [show orbit17_37.a = 17 from rfl, show orbit17_37.b = 37 from rfl]; norm_num)
    (by rw [show orbit17_37.node 34 = 4613 from rfl, show orbit17_37.M = 9472 from rfl]; norm_num)
    (by rw [show orbit17_37.node 64 = 8964 from rfl, show orbit17_37.M = 9472 from rfl]; norm_num)
    (by rw [show orbit17_37.node 2 = 262 from rfl, show orbit17_37.M = 9472 from rfl]; norm_num)
    hw (polyD17_37_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_17_37_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((17 : ℝ) / 37) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((4613 : ℝ) / 9472) ((4351 : ℝ) / 9472) =
      2289126262020504975333 / 154742416266266057185722368 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_17_37_eq_rat hw hQ, zpolyEval_quarter polyR17_37_quarter,
    zpolyEval_quarter polyD17_37_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `4351/9472` strictly beats bold play at `4613/9472`. -/
theorem bellmanExcess_17_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((17 : ℝ) / 37) w Q) :
    0 < bellmanExcess w Q ((4613 : ℝ) / 9472) ((4351 : ℝ) / 9472) := by
  rw [bellmanExcess_17_37_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR17_37_pos hw
  have hD_pos := polyD17_37_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (17/37) w` has strictly positive
one-step Bellman excess at `(4613/9472, 4351/9472)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_17_37_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((17 : ℝ) / 37) w) ((4613 : ℝ) / 9472) ((4351 : ℝ) / 9472) :=
  bellmanExcess_17_37_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 17/37` (used in `Sturm50`). -/
theorem witness_17_37 :
    ∃ x s : ℝ, x ∈ DyadicOver 37 ∧ s ∈ DyadicOver 37 ∧
      0 < s ∧ s < boldStake ((17 : ℝ) / 37) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((17 : ℝ) / 37) w) x s :=
  ⟨((4613 : ℝ) / 9472), ((4351 : ℝ) / 9472),
    ⟨8, 4613, by push_cast; norm_num⟩,
    ⟨8, 4351, by push_cast; norm_num⟩,
    by norm_num, stake_17_37_lt_boldStake, fun _ hw => boldValue_17_37_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 17/37` (used in `Sturm50`). -/
theorem valid_witness_17_37 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((17 : ℝ) / 37) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((17 : ℝ) / 37) w) x s :=
  ⟨((4613 : ℝ) / 9472), ⟨by norm_num, by norm_num⟩, ((4351 : ℝ) / 9472), isValidStake_17_37,
    fun _ hw => boldValue_17_37_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

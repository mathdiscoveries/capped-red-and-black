module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 14/37`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 315/592` and stake `s = 223/592` (bold stake `14/37`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 55 states `node i / 592`
(`592 = 2^4 · 37`). Each state's bold value is `poly i / D` with `D` of degree
34; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 35. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node14_37 : ℕ → ℕ
  | 0 => 16
  | 1 => 32
  | 2 => 48
  | 3 => 56
  | 4 => 64
  | 5 => 80
  | 6 => 91
  | 7 => 92
  | 8 => 96
  | 9 => 112
  | 10 => 128
  | 11 => 140
  | 12 => 144
  | 13 => 160
  | 14 => 168
  | 15 => 176
  | 16 => 182
  | 17 => 184
  | 18 => 192
  | 19 => 208
  | 20 => 224
  | 21 => 240
  | 22 => 256
  | 23 => 272
  | 24 => 280
  | 25 => 288
  | 26 => 304
  | 27 => 315
  | 28 => 320
  | 29 => 336
  | 30 => 352
  | 31 => 364
  | 32 => 368
  | 33 => 376
  | 34 => 380
  | 35 => 384
  | 36 => 400
  | 37 => 416
  | 38 => 432
  | 39 => 448
  | 40 => 464
  | 41 => 480
  | 42 => 484
  | 43 => 486
  | 44 => 496
  | 45 => 504
  | 46 => 512
  | 47 => 528
  | 48 => 538
  | 49 => 539
  | 50 => 544
  | 51 => 560
  | 52 => 576
  | 53 => 584
  | 54 => 588
  | 55 => 0
  | 56 => 592
  | _ => 0

noncomputable def winIdx14_37 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 8
  | 3 => 9
  | 4 => 10
  | 5 => 13
  | 6 => 16
  | 7 => 17
  | 8 => 18
  | 9 => 20
  | 10 => 22
  | 11 => 24
  | 12 => 25
  | 13 => 28
  | 14 => 29
  | 15 => 30
  | 16 => 31
  | 17 => 32
  | 18 => 35
  | 19 => 37
  | 20 => 39
  | 21 => 40
  | 22 => 41
  | 23 => 44
  | 24 => 45
  | 25 => 46
  | 26 => 47
  | 27 => 49
  | 28 => 50
  | 29 => 51
  | 30 => 52
  | 31 => 54
  | 32 => 56
  | 33 => 56
  | 34 => 56
  | 35 => 56
  | 36 => 56
  | 37 => 56
  | 38 => 56
  | 39 => 56
  | 40 => 56
  | 41 => 56
  | 42 => 56
  | 43 => 56
  | 44 => 56
  | 45 => 56
  | 46 => 56
  | 47 => 56
  | 48 => 56
  | 49 => 56
  | 50 => 56
  | 51 => 56
  | 52 => 56
  | 53 => 56
  | 54 => 56
  | _ => 55

noncomputable def loseIdx14_37 : ℕ → ℕ
  | 0 => 55
  | 1 => 55
  | 2 => 55
  | 3 => 55
  | 4 => 55
  | 5 => 55
  | 6 => 55
  | 7 => 55
  | 8 => 55
  | 9 => 55
  | 10 => 55
  | 11 => 55
  | 12 => 55
  | 13 => 55
  | 14 => 55
  | 15 => 55
  | 16 => 55
  | 17 => 55
  | 18 => 55
  | 19 => 55
  | 20 => 55
  | 21 => 0
  | 22 => 1
  | 23 => 2
  | 24 => 3
  | 25 => 4
  | 26 => 5
  | 27 => 6
  | 28 => 8
  | 29 => 9
  | 30 => 10
  | 31 => 11
  | 32 => 12
  | 33 => 13
  | 34 => 14
  | 35 => 15
  | 36 => 19
  | 37 => 21
  | 38 => 23
  | 39 => 26
  | 40 => 29
  | 41 => 32
  | 42 => 33
  | 43 => 34
  | 44 => 36
  | 45 => 37
  | 46 => 38
  | 47 => 40
  | 48 => 42
  | 49 => 43
  | 50 => 44
  | 51 => 47
  | 52 => 51
  | 53 => 52
  | 54 => 53
  | _ => 55

noncomputable def dist14_37 : ℕ → ℕ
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
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | _ => 0

/-- Common denominator `D` (degree 34) of every orbit value. -/
noncomputable def polyD14_37 : List ℤ := [.ofNat 1, .negSucc 1, .ofNat 6, .negSucc 12, .ofNat 25, .negSucc 43, .ofNat 71, .negSucc 108, .ofNat 170, .negSucc 264, .ofNat 398, .negSucc 578, .ofNat 848, .negSucc 1278, .ofNat 1984, .negSucc 3187, .ofNat 5305, .negSucc 8793, .ofNat 13857, .negSucc 20393, .ofNat 28293, .negSucc 37471, .ofNat 47209, .negSucc 55323, .ofNat 58517, .negSucc 54339, .ofNat 43333, .negSucc 29135, .ofNat 16229, .negSucc 7337, .ofNat 2622, .negSucc 711, .ofNat 138, .negSucc 16, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 35). -/
noncomputable def polyR14_37 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 22, .negSucc 46, .ofNat 95, .negSucc 201, .ofNat 400, .negSucc 698, .ofNat 1126, .negSucc 1747, .ofNat 2612, .negSucc 3721, .ofNat 5226, .negSucc 7655, .ofNat 11718, .negSucc 17610, .ofNat 24977, .negSucc 34314, .ofNat 48194, .negSucc 69408, .ofNat 96712, .negSucc 123053, .ofNat 139530, .negSucc 141537, .ofNat 130796, .negSucc 111945, .ofNat 88719, .negSucc 63727, .ofNat 40114, .negSucc 21355, .ofNat 9299, .negSucc 3198, .ofNat 833, .negSucc 153, .ofNat 18, .negSucc 0]

noncomputable def bernR14_37 : List ℕ := [70671923, 4132767884, 104738573264, 1610895517960, 17286218626544, 139608066333024, 889546259733504, 4616375304982784, 19960593827386880, 73130005983292928, 229947382241015808, 626724713183928320, 1492127666815082496, 3122143413173239808, 5768597032260894720, 9445543008844120064, 13742876901971525632, 17799597495903584256, 20543566836277182464, 21135177267114672128, 19373821861158715392, 15804998940396355584, 11452170441502752768, 7349485851241349120, 4161258718891081728, 2068200773690327040, 896441214092443648, 336013766099468288, 107736949564899328, 29128874075881472, 6514185487777792, 1172970600923136, 163453570383872, 16544214024192, 1082331758592, 34359738368]

noncomputable def bernD14_37 : List ℕ := [11878132903, 403856518702, 6666371556584, 71166395227584, 552220909470304, 3318809427710528, 16074345711244608, 64459794565906432, 218200834216956160, 632538694286041088, 1587605026381894656, 3479385488775962624, 6702375642146885632, 11406148041137750016, 17215786510566965248, 23112318968129060864, 27653695536635117568, 29523571783043907584, 28136670165865857024, 23928861069984923648, 18140250591486541824, 12235218367641812992, 7321763352605097984, 3872586324980531200, 1801315173886066688, 732082115453124608, 257793071696052224, 77804141497286656, 19840078243168256, 4193019804778496, 714943477317632, 94530082701312, 9096740732928, 566935683072, 17179869184]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly14_37_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 16, .negSucc 36, .ofNat 72, .negSucc 127, .ofNat 205, .negSucc 312, .ofNat 486, .negSucc 755, .ofNat 1149, .negSucc 1719, .ofNat 2567, .negSucc 3845, .ofNat 5921, .negSucc 9544, .ofNat 15489, .negSucc 23351, .ofNat 30659, .negSucc 33848, .ofNat 30891, .negSucc 23047, .ofNat 13899, .negSucc 6668, .ofNat 2487, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 16, .negSucc 36, .ofNat 72, .negSucc 127, .ofNat 205, .negSucc 312, .ofNat 486, .negSucc 755, .ofNat 1149, .negSucc 1719, .ofNat 2567, .negSucc 3845, .ofNat 5921, .negSucc 9544, .ofNat 15489, .negSucc 23351, .ofNat 30659, .negSucc 33848, .ofNat 30891, .negSucc 23047, .ofNat 13899, .negSucc 6668, .ofNat 2487, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 10, .negSucc 25, .ofNat 50, .negSucc 87, .ofNat 145, .negSucc 212, .ofNat 269, .negSucc 294, .ofNat 313, .negSucc 388, .ofNat 634, .negSucc 1261, .ofNat 2676, .negSucc 5349, .ofNat 9342, .negSucc 13965, .ofNat 18301, .negSucc 21889, .ofNat 24411, .negSucc 24914, .ofNat 22325, .negSucc 16884, .ofNat 10471, .negSucc 5200, .ofNat 2017, .negSucc 588, .ofNat 122, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 0, .ofNat 15, .negSucc 36, .ofNat 50, .negSucc 12, .negSucc 96, .ofNat 275, .negSucc 500, .ofNat 630, .negSucc 345, .negSucc 531, .ofNat 1832, .negSucc 3564, .ofNat 6700, .negSucc 12787, .ofNat 22171, .negSucc 32472, .ofNat 39361, .negSucc 39435, .ofNat 32726, .negSucc 22486, .ofNat 12729, .negSucc 5864, .ofNat 2152, .negSucc 605, .ofNat 123, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 16, .negSucc 36, .ofNat 72, .negSucc 127, .ofNat 205, .negSucc 312, .ofNat 486, .negSucc 755, .ofNat 1149, .negSucc 1719, .ofNat 2567, .negSucc 3845, .ofNat 5921, .negSucc 9544, .ofNat 15489, .negSucc 23351, .ofNat 30659, .negSucc 33848, .ofNat 30891, .negSucc 23047, .ofNat 13899, .negSucc 6668, .ofNat 2487, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 6, .ofNat 18, .negSucc 34, .ofNat 46, .negSucc 47, .ofNat 39, .negSucc 0, .negSucc 49, .ofNat 26, .ofNat 173, .negSucc 625, .ofNat 1513, .negSucc 3206, .ofNat 6152, .negSucc 10669, .ofNat 16824, .negSucc 24267, .ofNat 32072, .negSucc 38622, .ofNat 41847, .negSucc 40066, .ofNat 33229, .negSucc 23388, .ofNat 13680, .negSucc 6490, .ofNat 2424, .negSucc 682, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 21, .ofNat 57, .negSucc 119, .ofNat 233, .negSucc 418, .ofNat 656, .negSucc 908, .ofNat 1232, .negSucc 1798, .ofNat 2879, .negSucc 4877, .ofNat 8531, .negSucc 14918, .ofNat 24826, .negSucc 38292, .ofNat 55921, .negSucc 80384, .ofNat 113968, .negSucc 152365, .ofNat 182118, .negSucc 187628, .ofNat 163351, .negSucc 119379, .ofNat 74186, .negSucc 41377, .ofNat 23061, .negSucc 13838, .ofNat 8316, .negSucc 4360, .ofNat 1811, .negSucc 558, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 8, .negSucc 17, .ofNat 36, .negSucc 68, .ofNat 118, .negSucc 194, .ofNat 321, .negSucc 502, .ofNat 766, .negSucc 1173, .ofNat 1787, .negSucc 2684, .ofNat 4121, .negSucc 6522, .ofNat 10074, .negSucc 14250, .ofNat 18017, .negSucc 20471, .ofNat 20967, .negSucc 18619, .ofNat 12578, .negSucc 3506, .negSucc 5597, .ofNat 11100, .negSucc 11527, .ofNat 8435, .negSucc 4610, .ofNat 1895, .negSucc 572, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 10, .negSucc 25, .ofNat 50, .negSucc 87, .ofNat 145, .negSucc 212, .ofNat 269, .negSucc 294, .ofNat 313, .negSucc 388, .ofNat 634, .negSucc 1261, .ofNat 2676, .negSucc 5349, .ofNat 9342, .negSucc 13965, .ofNat 18301, .negSucc 21889, .ofNat 24411, .negSucc 24914, .ofNat 22325, .negSucc 16884, .ofNat 10471, .negSucc 5200, .ofNat 2017, .negSucc 588, .ofNat 122, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 0, .ofNat 15, .negSucc 36, .ofNat 50, .negSucc 12, .negSucc 96, .ofNat 275, .negSucc 500, .ofNat 630, .negSucc 345, .negSucc 531, .ofNat 1832, .negSucc 3564, .ofNat 6700, .negSucc 12787, .ofNat 22171, .negSucc 32472, .ofNat 39361, .negSucc 39435, .ofNat 32726, .negSucc 22486, .ofNat 12729, .negSucc 5864, .ofNat 2152, .negSucc 605, .ofNat 123, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 16, .negSucc 36, .ofNat 72, .negSucc 127, .ofNat 205, .negSucc 312, .ofNat 486, .negSucc 755, .ofNat 1149, .negSucc 1719, .ofNat 2567, .negSucc 3845, .ofNat 5921, .negSucc 9544, .ofNat 15489, .negSucc 23351, .ofNat 30659, .negSucc 33848, .ofNat 30891, .negSucc 23047, .ofNat 13899, .negSucc 6668, .ofNat 2487, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 14, .negSucc 35, .ofNat 72, .negSucc 131, .ofNat 219, .negSucc 326, .ofNat 467, .negSucc 668, .ofNat 966, .negSucc 1373, .ofNat 1897, .negSucc 2578, .ofNat 3577, .negSucc 5328, .ofNat 8852, .negSucc 15676, .ofNat 26890, .negSucc 41901, .ofNat 58150, .negSucc 71830, .ofNat 79026, .negSucc 77091, .ofNat 66103, .negSucc 49249, .ofNat 31439, .negSucc 16895, .ofNat 7473, .negSucc 2638, .ofNat 713, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly14_37_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 8, .negSucc 16, .ofNat 30, .negSucc 55, .ofNat 95, .negSucc 142, .ofNat 225, .negSucc 369, .ofNat 569, .negSucc 836, .ofNat 1300, .negSucc 2034, .ofNat 2734, .negSucc 2722, .ofNat 1437, .ofNat 1359, .negSucc 5966, .ofNat 12885, .negSucc 21745, .ofNat 30071, .negSucc 34043, .ofNat 31396, .negSucc 23464, .ofNat 14106, .negSucc 6733, .ofNat 2499, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 6, .ofNat 18, .negSucc 34, .ofNat 46, .negSucc 47, .ofNat 39, .negSucc 0, .negSucc 49, .ofNat 26, .ofNat 173, .negSucc 625, .ofNat 1513, .negSucc 3206, .ofNat 6152, .negSucc 10669, .ofNat 16824, .negSucc 24267, .ofNat 32072, .negSucc 38622, .ofNat 41847, .negSucc 40066, .ofNat 33229, .negSucc 23388, .ofNat 13680, .negSucc 6490, .ofNat 2424, .negSucc 682, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 10, .negSucc 22, .ofNat 42, .negSucc 68, .ofNat 111, .negSucc 168, .ofNat 244, .negSucc 323, .ofNat 401, .negSucc 549, .ofNat 934, .negSucc 1717, .ofNat 3090, .negSucc 5384, .ofNat 9084, .negSucc 14654, .ofNat 22371, .negSucc 32061, .ofNat 42653, .negSucc 51725, .ofNat 55928, .negSucc 52740, .ofNat 42538, .negSucc 28836, .ofNat 16150, .negSucc 7324, .ofNat 2621, .negSucc 711, .ofNat 138, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 16, .negSucc 27, .ofNat 46, .negSucc 57, .ofNat 41, .ofNat 11, .negSucc 73, .ofNat 116, .negSucc 97, .negSucc 80, .ofNat 611, .negSucc 1550, .ofNat 2486, .negSucc 2685, .ofNat 1758, .ofNat 262, .negSucc 3619, .ofNat 8937, .negSucc 15946, .ofNat 22492, .negSucc 25553, .ofNat 23585, .negSucc 17730, .ofNat 10816, .negSucc 5290, .ofNat 2031, .negSucc 589, .ofNat 122, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 21, .ofNat 57, .negSucc 119, .ofNat 233, .negSucc 418, .ofNat 656, .negSucc 908, .ofNat 1232, .negSucc 1798, .ofNat 2879, .negSucc 4877, .ofNat 8531, .negSucc 14918, .ofNat 24826, .negSucc 38292, .ofNat 55921, .negSucc 80384, .ofNat 113968, .negSucc 152365, .ofNat 182118, .negSucc 187628, .ofNat 163351, .negSucc 119379, .ofNat 74186, .negSucc 41377, .ofNat 23061, .negSucc 13838, .ofNat 8316, .negSucc 4360, .ofNat 1811, .negSucc 558, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 8, .negSucc 17, .ofNat 36, .negSucc 68, .ofNat 118, .negSucc 194, .ofNat 321, .negSucc 502, .ofNat 766, .negSucc 1173, .ofNat 1787, .negSucc 2684, .ofNat 4121, .negSucc 6522, .ofNat 10074, .negSucc 14250, .ofNat 18017, .negSucc 20471, .ofNat 20967, .negSucc 18619, .ofNat 12578, .negSucc 3506, .negSucc 5597, .ofNat 11100, .negSucc 11527, .ofNat 8435, .negSucc 4610, .ofNat 1895, .negSucc 572, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 10, .negSucc 25, .ofNat 50, .negSucc 87, .ofNat 145, .negSucc 212, .ofNat 269, .negSucc 294, .ofNat 313, .negSucc 388, .ofNat 634, .negSucc 1261, .ofNat 2676, .negSucc 5349, .ofNat 9342, .negSucc 13965, .ofNat 18301, .negSucc 21889, .ofNat 24411, .negSucc 24914, .ofNat 22325, .negSucc 16884, .ofNat 10471, .negSucc 5200, .ofNat 2017, .negSucc 588, .ofNat 122, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 15, .ofNat 29, .negSucc 51, .ofNat 91, .negSucc 141, .ofNat 207, .negSucc 283, .ofNat 347, .negSucc 363, .ofNat 313, .negSucc 210, .ofNat 251, .negSucc 913, .ofNat 2819, .negSucc 6427, .ofNat 12002, .negSucc 19770, .ofNat 29574, .negSucc 39743, .ofNat 46717, .negSucc 46884, .ofNat 39498, .negSucc 27573, .ofNat 15745, .negSucc 7230, .ofNat 2607, .negSucc 710, .ofNat 138, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 0, .ofNat 15, .negSucc 36, .ofNat 50, .negSucc 12, .negSucc 96, .ofNat 275, .negSucc 500, .ofNat 630, .negSucc 345, .negSucc 531, .ofNat 1832, .negSucc 3564, .ofNat 6700, .negSucc 12787, .ofNat 22171, .negSucc 32472, .ofNat 39361, .negSucc 39435, .ofNat 32726, .negSucc 22486, .ofNat 12729, .negSucc 5864, .ofNat 2152, .negSucc 605, .ofNat 123, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 5, .ofNat 14, .negSucc 18, .ofNat 18, .negSucc 0, .negSucc 51, .ofNat 163, .negSucc 371, .ofNat 696, .negSucc 1036, .ofNat 1237, .negSucc 1248, .ofNat 1117, .negSucc 737, .negSucc 114, .ofNat 1166, .negSucc 1105, .negSucc 1597, .ofNat 6841, .negSucc 12177, .ofNat 14588, .negSucc 12999, .ofNat 8905, .negSucc 4716, .ofNat 1910, .negSucc 573, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 16, .negSucc 36, .ofNat 72, .negSucc 127, .ofNat 205, .negSucc 312, .ofNat 486, .negSucc 755, .ofNat 1149, .negSucc 1719, .ofNat 2567, .negSucc 3845, .ofNat 5921, .negSucc 9544, .ofNat 15489, .negSucc 23351, .ofNat 30659, .negSucc 33848, .ofNat 30891, .negSucc 23047, .ofNat 13899, .negSucc 6668, .ofNat 2487, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 12, .negSucc 25, .ofNat 46, .negSucc 81, .ofNat 136, .negSucc 202, .ofNat 306, .negSucc 475, .ofNat 703, .negSucc 997, .ofNat 1541, .negSucc 2719, .ofNat 5069, .negSucc 9269, .ofNat 16109, .negSucc 26020, .ofNat 38220, .negSucc 50275, .ofNat 59044, .negSucc 62309, .ofNat 59528, .negSucc 51403, .ofNat 39535, .negSucc 26421, .ofNat 14907, .negSucc 6885, .ofNat 2517, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 14, .negSucc 35, .ofNat 72, .negSucc 131, .ofNat 219, .negSucc 326, .ofNat 467, .negSucc 668, .ofNat 966, .negSucc 1373, .ofNat 1897, .negSucc 2578, .ofNat 3577, .negSucc 5328, .ofNat 8852, .negSucc 15676, .ofNat 26890, .negSucc 41901, .ofNat 58150, .negSucc 71830, .ofNat 79026, .negSucc 77091, .ofNat 66103, .negSucc 49249, .ofNat 31439, .negSucc 16895, .ofNat 7473, .negSucc 2638, .ofNat 713, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly14_37_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 8, .negSucc 16, .ofNat 30, .negSucc 55, .ofNat 95, .negSucc 142, .ofNat 225, .negSucc 369, .ofNat 569, .negSucc 836, .ofNat 1300, .negSucc 2034, .ofNat 2734, .negSucc 2722, .ofNat 1437, .ofNat 1359, .negSucc 5966, .ofNat 12885, .negSucc 21745, .ofNat 30071, .negSucc 34043, .ofNat 31396, .negSucc 23464, .ofNat 14106, .negSucc 6733, .ofNat 2499, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 6, .negSucc 18, .ofNat 40, .negSucc 67, .ofNat 91, .negSucc 91, .ofNat 76, .negSucc 46, .ofNat 31, .negSucc 186, .ofNat 746, .negSucc 1769, .ofNat 3250, .negSucc 5619, .ofNat 9874, .negSucc 16770, .ofNat 25794, .negSucc 34971, .ofNat 41861, .negSucc 44783, .ofNat 43266, .negSucc 37737, .ofNat 29331, .negSucc 19866, .ofNat 11421, .negSucc 5413, .ofNat 2047, .negSucc 590, .ofNat 122, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 8, .ofNat 34, .negSucc 100, .ofNat 233, .negSucc 467, .ofNat 869, .negSucc 1509, .ofNat 2450, .negSucc 3729, .ofNat 5453, .negSucc 7900, .ofNat 11631, .negSucc 17685, .ofNat 28157, .negSucc 46815, .ofNat 78804, .negSucc 129346, .ofNat 203699, .negSucc 309004, .ofNat 453244, .negSucc 636246, .ofNat 837427, .negSucc 1013059, .ofNat 1110839, .negSucc 1094981, .ofNat 965373, .negSucc 757912, .ofNat 526883, .negSucc 321560, .ofNat 170147, .negSucc 76716, .ofNat 28806, .negSucc 8734, .ofNat 2049, .negSucc 347, .ofNat 38, .negSucc 1]
noncomputable def poly14_37_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 6, .ofNat 18, .negSucc 34, .ofNat 46, .negSucc 47, .ofNat 39, .negSucc 0, .negSucc 49, .ofNat 26, .ofNat 173, .negSucc 625, .ofNat 1513, .negSucc 3206, .ofNat 6152, .negSucc 10669, .ofNat 16824, .negSucc 24267, .ofNat 32072, .negSucc 38622, .ofNat 41847, .negSucc 40066, .ofNat 33229, .negSucc 23388, .ofNat 13680, .negSucc 6490, .ofNat 2424, .negSucc 682, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 10, .negSucc 22, .ofNat 42, .negSucc 68, .ofNat 111, .negSucc 168, .ofNat 244, .negSucc 323, .ofNat 401, .negSucc 549, .ofNat 934, .negSucc 1717, .ofNat 3090, .negSucc 5384, .ofNat 9084, .negSucc 14654, .ofNat 22371, .negSucc 32061, .ofNat 42653, .negSucc 51725, .ofNat 55928, .negSucc 52740, .ofNat 42538, .negSucc 28836, .ofNat 16150, .negSucc 7324, .ofNat 2621, .negSucc 711, .ofNat 138, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 16, .negSucc 27, .ofNat 46, .negSucc 57, .ofNat 41, .ofNat 11, .negSucc 73, .ofNat 116, .negSucc 97, .negSucc 80, .ofNat 611, .negSucc 1550, .ofNat 2486, .negSucc 2685, .ofNat 1758, .ofNat 262, .negSucc 3619, .ofNat 8937, .negSucc 15946, .ofNat 22492, .negSucc 25553, .ofNat 23585, .negSucc 17730, .ofNat 10816, .negSucc 5290, .ofNat 2031, .negSucc 589, .ofNat 122, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 6, .negSucc 21, .ofNat 57, .negSucc 119, .ofNat 233, .negSucc 418, .ofNat 656, .negSucc 908, .ofNat 1232, .negSucc 1798, .ofNat 2879, .negSucc 4877, .ofNat 8531, .negSucc 14918, .ofNat 24826, .negSucc 38292, .ofNat 55921, .negSucc 80384, .ofNat 113968, .negSucc 152365, .ofNat 182118, .negSucc 187628, .ofNat 163351, .negSucc 119379, .ofNat 74186, .negSucc 41377, .ofNat 23061, .negSucc 13838, .ofNat 8316, .negSucc 4360, .ofNat 1811, .negSucc 558, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 8, .negSucc 17, .ofNat 36, .negSucc 68, .ofNat 118, .negSucc 194, .ofNat 321, .negSucc 502, .ofNat 766, .negSucc 1173, .ofNat 1787, .negSucc 2684, .ofNat 4121, .negSucc 6522, .ofNat 10074, .negSucc 14250, .ofNat 18017, .negSucc 20471, .ofNat 20967, .negSucc 18619, .ofNat 12578, .negSucc 3506, .negSucc 5597, .ofNat 11100, .negSucc 11527, .ofNat 8435, .negSucc 4610, .ofNat 1895, .negSucc 572, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 9, .negSucc 22, .ofNat 50, .negSucc 96, .ofNat 152, .negSucc 202, .ofNat 257, .negSucc 304, .ofNat 349, .negSucc 502, .ofNat 995, .negSucc 2077, .ofNat 4123, .negSucc 7907, .ofNat 14664, .negSucc 25615, .ofNat 41351, .negSucc 61485, .ofNat 84633, .negSucc 108166, .ofNat 127679, .negSucc 137237, .ofNat 131813, .negSucc 110957, .ofNat 80402, .negSucc 49306, .ofNat 25144, .negSucc 10444, .ofNat 3441, .negSucc 864, .ofNat 156, .negSucc 17, .ofNat 1]
noncomputable def poly14_37_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 9, .negSucc 20, .ofNat 40, .negSucc 76, .ofNat 136, .negSucc 219, .ofNat 350, .negSucc 544, .ofNat 811, .negSucc 1146, .ofNat 1573, .negSucc 2229, .ofNat 3468, .negSucc 5839, .ofNat 10113, .negSucc 17268, .ofNat 28326, .negSucc 44132, .ofNat 65319, .negSucc 91904, .ofNat 121924, .negSucc 149702, .ofNat 166171, .negSucc 163008, .ofNat 138612, .negSucc 100510, .ofNat 61216, .negSucc 30812, .ofNat 12568, .negSucc 4044, .ofNat 988, .negSucc 171, .ofNat 19, .negSucc 0]
noncomputable def poly14_37_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 10, .negSucc 25, .ofNat 50, .negSucc 87, .ofNat 145, .negSucc 212, .ofNat 269, .negSucc 294, .ofNat 313, .negSucc 388, .ofNat 634, .negSucc 1261, .ofNat 2676, .negSucc 5349, .ofNat 9342, .negSucc 13965, .ofNat 18301, .negSucc 21889, .ofNat 24411, .negSucc 24914, .ofNat 22325, .negSucc 16884, .ofNat 10471, .negSucc 5200, .ofNat 2017, .negSucc 588, .ofNat 122, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 5, .ofNat 3, .ofNat 1, .negSucc 9, .ofNat 34, .negSucc 62, .ofNat 84, .negSucc 92, .ofNat 52, .ofNat 137, .negSucc 601, .ofNat 1460, .negSucc 2725, .ofNat 4140, .negSucc 5060, .ofNat 4610, .negSucc 1963, .negSucc 3479, .ofNat 11873, .negSucc 22108, .ofNat 31137, .negSucc 35084, .ofNat 32043, .negSucc 23738, .ofNat 14183, .negSucc 6746, .ofNat 2500, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s37 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 15, .ofNat 29, .negSucc 51, .ofNat 91, .negSucc 141, .ofNat 207, .negSucc 283, .ofNat 347, .negSucc 363, .ofNat 313, .negSucc 210, .ofNat 251, .negSucc 913, .ofNat 2819, .negSucc 6427, .ofNat 12002, .negSucc 19770, .ofNat 29574, .negSucc 39743, .ofNat 46717, .negSucc 46884, .ofNat 39498, .negSucc 27573, .ofNat 15745, .negSucc 7230, .ofNat 2607, .negSucc 710, .ofNat 138, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 12, .ofNat 28, .negSucc 56, .ofNat 109, .negSucc 168, .ofNat 244, .negSucc 383, .ofNat 600, .negSucc 852, .ofNat 1260, .negSucc 2276, .ofNat 4601, .negSucc 9033, .ofNat 16585, .negSucc 28272, .ofNat 43847, .negSucc 60202, .ofNat 71848, .negSucc 74144, .ofNat 66514, .negSucc 52414, .ofNat 36599, .negSucc 22623, .ofNat 12193, .negSucc 5563, .ofNat 2065, .negSucc 591, .ofNat 122, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 0, .ofNat 15, .negSucc 36, .ofNat 50, .negSucc 12, .negSucc 96, .ofNat 275, .negSucc 500, .ofNat 630, .negSucc 345, .negSucc 531, .ofNat 1832, .negSucc 3564, .ofNat 6700, .negSucc 12787, .ofNat 22171, .negSucc 32472, .ofNat 39361, .negSucc 39435, .ofNat 32726, .negSucc 22486, .ofNat 12729, .negSucc 5864, .ofNat 2152, .negSucc 605, .ofNat 123, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 7, .ofNat 21, .negSucc 39, .ofNat 71, .negSucc 109, .ofNat 148, .negSucc 169, .ofNat 146, .negSucc 102, .ofNat 205, .negSucc 667, .ofNat 1620, .negSucc 3169, .ofNat 5675, .negSucc 9881, .ofNat 16632, .negSucc 26139, .ofNat 37243, .negSucc 47169, .ofNat 52330, .negSucc 50151, .ofNat 40939, .negSucc 28041, .ofNat 15851, .negSucc 7245, .ofNat 2608, .negSucc 710, .ofNat 138, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s41 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 4, .ofNat 16, .negSucc 38, .ofNat 79, .negSucc 148, .ofNat 258, .negSucc 421, .ofNat 686, .negSucc 1088, .ofNat 1667, .negSucc 2518, .ofNat 3809, .negSucc 5750, .ofNat 8790, .negSucc 13831, .ofNat 21902, .negSucc 33118, .ofNat 46125, .negSucc 58882, .ofNat 69732, .negSucc 77058, .ofNat 78407, .negSucc 71408, .ofNat 56426, .negSucc 37641, .ofNat 20705, .negSucc 9172, .ofNat 3183, .negSucc 831, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly14_37_s42 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 4, .ofNat 17, .negSucc 44, .ofNat 98, .negSucc 190, .ofNat 320, .negSucc 463, .ofNat 630, .negSucc 826, .ofNat 1052, .negSucc 1430, .ofNat 2346, .negSucc 4351, .ofNat 8185, .negSucc 15218, .ofNat 27877, .negSucc 49073, .ofNat 80824, .negSucc 123230, .ofNat 174412, .negSucc 230271, .ofNat 283055, .negSucc 320240, .ofNat 327568, .negSucc 297110, .ofNat 234693, .negSucc 158844, .ofNat 90680, .negSucc 42926, .ofNat 16508, .negSucc 5017, .ofNat 1159, .negSucc 190, .ofNat 20, .negSucc 0]
noncomputable def poly14_37_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 4, .ofNat 17, .negSucc 42, .ofNat 86, .negSucc 160, .ofNat 284, .negSucc 464, .ofNat 740, .negSucc 1159, .ofNat 1754, .negSucc 2536, .ofNat 3568, .negSucc 5081, .ofNat 7682, .negSucc 12495, .ofNat 21258, .negSucc 36175, .ofNat 59452, .negSucc 92852, .ofNat 137745, .negSucc 194695, .ofNat 261038, .negSucc 326950, .ofNat 374391, .negSucc 383519, .ofNat 344954, .negSucc 268258, .ofNat 177956, .negSucc 99366, .ofNat 46003, .negSucc 17324, .ofNat 5171, .negSucc 1176, .ofNat 192, .negSucc 19, .ofNat 1]
noncomputable def poly14_37_s44 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 11, .negSucc 22, .ofNat 34, .negSucc 45, .ofNat 60, .negSucc 64, .ofNat 73, .negSucc 117, .ofNat 221, .negSucc 433, .ofNat 933, .negSucc 2017, .ofNat 4046, .negSucc 7373, .ofNat 12171, .negSucc 17994, .ofNat 23528, .negSucc 26967, .ofNat 26777, .negSucc 22118, .ofNat 13227, .negSucc 2077, .negSucc 7704, .ofNat 12788, .negSucc 12448, .ofNat 8786, .negSucc 4700, .ofNat 1909, .negSucc 573, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 13, .negSucc 34, .ofNat 70, .negSucc 124, .ofNat 214, .negSucc 341, .ofNat 519, .negSucc 755, .ofNat 1029, .negSucc 1289, .ofNat 1525, .negSucc 1802, .ofNat 2446, .negSucc 4352, .ofNat 9038, .negSucc 18040, .ofNat 32287, .negSucc 52166, .ofNat 77638, .negSucc 106789, .ofNat 133670, .negSucc 148925, .ofNat 144900, .negSucc 121411, .ofNat 86652, .negSucc 52111, .ofNat 26067, .negSucc 10655, .ofNat 3471, .negSucc 866, .ofNat 156, .negSucc 17, .ofNat 1]
noncomputable def poly14_37_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 6, .negSucc 9, .ofNat 9, .negSucc 2, .negSucc 13, .ofNat 57, .negSucc 107, .ofNat 148, .negSucc 229, .ofNat 405, .negSucc 604, .ofNat 834, .negSucc 1552, .ofNat 3690, .negSucc 8329, .ofNat 16825, .negSucc 31000, .ofNat 51726, .negSucc 75756, .ofNat 94579, .negSucc 98783, .ofNat 85335, .negSucc 60411, .ofNat 34674, .negSucc 15889, .ofNat 5681, .negSucc 1527, .ofNat 291, .negSucc 34, .ofNat 2]
noncomputable def poly14_37_s47 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 8, .ofNat 15, .negSucc 14, .ofNat 10, .ofNat 2, .negSucc 10, .negSucc 6, .ofNat 80, .negSucc 262, .ofNat 599, .negSucc 970, .ofNat 1111, .negSucc 899, .ofNat 515, .ofNat 51, .negSucc 1699, .ofNat 6120, .negSucc 14478, .ofNat 25911, .negSucc 37203, .ofNat 44176, .negSucc 43964, .ofNat 36751, .negSucc 25647, .ofNat 14757, .negSucc 6867, .ofNat 2516, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s48 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 8, .ofNat 28, .negSucc 74, .ofNat 168, .negSucc 332, .ofNat 582, .negSucc 892, .ofNat 1264, .negSucc 1721, .ofNat 2277, .negSucc 3061, .ofNat 4625, .negSucc 7976, .ofNat 14521, .negSucc 26591, .ofNat 48401, .negSucc 85744, .ofNat 143755, .negSucc 224448, .ofNat 325936, .negSucc 442155, .ofNat 560536, .negSucc 658619, .ofNat 706326, .negSucc 679018, .ofNat 575137, .negSucc 422673, .ofNat 265754, .negSucc 140944, .ofNat 62057, .negSucc 22237, .ofNat 6315, .negSucc 1366, .ofNat 212, .negSucc 20, .ofNat 1]
noncomputable def poly14_37_s49 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 8, .ofNat 28, .negSucc 72, .ofNat 154, .negSucc 290, .ofNat 516, .negSucc 857, .ofNat 1375, .negSucc 2164, .ofNat 3312, .negSucc 4869, .ofNat 6953, .negSucc 9928, .ofNat 14748, .negSucc 23365, .ofNat 39059, .negSucc 66227, .ofNat 109485, .negSucc 172698, .ofNat 258891, .negSucc 369912, .ofNat 502943, .negSucc 643312, .ofNat 759859, .negSucc 812250, .ofNat 771807, .negSucc 642348, .ofNat 462444, .negSucc 284660, .ofNat 147992, .negSucc 64039, .ofNat 22634, .negSucc 6364, .ofNat 1370, .negSucc 211, .ofNat 21, .negSucc 0]
noncomputable def poly14_37_s50 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 7, .ofNat 21, .negSucc 46, .ofNat 82, .negSucc 123, .ofNat 177, .negSucc 233, .ofNat 308, .negSucc 455, .ofNat 737, .negSucc 1233, .ofNat 2215, .negSucc 4229, .ofNat 8048, .negSucc 14607, .ofNat 24850, .negSucc 38959, .ofNat 55380, .negSucc 70889, .ofNat 82038, .negSucc 86367, .ofNat 82555, .negSucc 70628, .ofNat 52890, .negSucc 33846, .ofNat 18096, .negSucc 7900, .ofNat 2742, .negSucc 727, .ofNat 139, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s51 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 5, .ofNat 11, .negSucc 24, .ofNat 49, .negSucc 73, .ofNat 96, .negSucc 116, .ofNat 157, .negSucc 260, .ofNat 485, .negSucc 921, .ofNat 1710, .negSucc 2848, .ofNat 4066, .negSucc 5198, .ofNat 6720, .negSucc 9257, .ofNat 12106, .negSucc 12573, .ofNat 7694, .ofNat 2918, .negSucc 15905, .ofNat 26056, .negSucc 29623, .ofNat 26376, .negSucc 19065, .ofNat 11269, .negSucc 5395, .ofNat 2046, .negSucc 590, .ofNat 122, .negSucc 15, .ofNat 1]
noncomputable def poly14_37_s52 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 10, .ofNat 23, .negSucc 48, .ofNat 99, .negSucc 166, .ofNat 241, .negSucc 321, .ofNat 444, .negSucc 682, .ofNat 1144, .negSucc 1985, .ofNat 3480, .negSucc 5837, .ofNat 8899, .negSucc 12452, .ofNat 17224, .negSucc 24771, .ofNat 35221, .negSucc 45073, .ofNat 48561, .negSucc 42247, .ofNat 28385, .negSucc 13361, .ofNat 2837, .ofNat 1660, .negSucc 2108, .ofNat 1199, .negSucc 435, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly14_37_s53 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 16, .ofNat 40, .negSucc 84, .ofNat 173, .negSucc 309, .ofNat 479, .negSucc 671, .ofNat 936, .negSucc 1391, .ofNat 2225, .negSucc 3708, .ofNat 6314, .negSucc 10596, .ofNat 16721, .negSucc 24539, .ofNat 34982, .negSucc 50789, .ofNat 73850, .negSucc 100688, .ofNat 121928, .negSucc 128280, .ofNat 117842, .negSucc 97070, .ofNat 74716, .negSucc 55516, .ofNat 39564, .negSucc 25827, .ofNat 14594, .negSucc 6797, .ofNat 2503, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly14_37_s54 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 23, .ofNat 63, .negSucc 137, .ofNat 283, .negSucc 526, .ofNat 860, .negSucc 1259, .ofNat 1778, .negSucc 2592, .ofNat 4015, .negSucc 6512, .ofNat 10871, .negSucc 18189, .ofNat 29302, .negSucc 44448, .ofNat 64827, .negSucc 94565, .ofNat 138497, .negSucc 194932, .ofNat 250910, .negSucc 287680, .ofNat 293332, .negSucc 270236, .ofNat 230304, .negSucc 184572, .ofNat 138414, .negSucc 94527, .ofNat 56651, .negSucc 28729, .ofNat 11923, .negSucc 3910, .ofNat 971, .negSucc 170, .ofNat 19, .negSucc 0]

noncomputable def poly14_37 : ℕ → List ℤ
  | 0 => poly14_37_s0
  | 1 => poly14_37_s1
  | 2 => poly14_37_s2
  | 3 => poly14_37_s3
  | 4 => poly14_37_s4
  | 5 => poly14_37_s5
  | 6 => poly14_37_s6
  | 7 => poly14_37_s7
  | 8 => poly14_37_s8
  | 9 => poly14_37_s9
  | 10 => poly14_37_s10
  | 11 => poly14_37_s11
  | 12 => poly14_37_s12
  | 13 => poly14_37_s13
  | 14 => poly14_37_s14
  | 15 => poly14_37_s15
  | 16 => poly14_37_s16
  | 17 => poly14_37_s17
  | 18 => poly14_37_s18
  | 19 => poly14_37_s19
  | 20 => poly14_37_s20
  | 21 => poly14_37_s21
  | 22 => poly14_37_s22
  | 23 => poly14_37_s23
  | 24 => poly14_37_s24
  | 25 => poly14_37_s25
  | 26 => poly14_37_s26
  | 27 => poly14_37_s27
  | 28 => poly14_37_s28
  | 29 => poly14_37_s29
  | 30 => poly14_37_s30
  | 31 => poly14_37_s31
  | 32 => poly14_37_s32
  | 33 => poly14_37_s33
  | 34 => poly14_37_s34
  | 35 => poly14_37_s35
  | 36 => poly14_37_s36
  | 37 => poly14_37_s37
  | 38 => poly14_37_s38
  | 39 => poly14_37_s39
  | 40 => poly14_37_s40
  | 41 => poly14_37_s41
  | 42 => poly14_37_s42
  | 43 => poly14_37_s43
  | 44 => poly14_37_s44
  | 45 => poly14_37_s45
  | 46 => poly14_37_s46
  | 47 => poly14_37_s47
  | 48 => poly14_37_s48
  | 49 => poly14_37_s49
  | 50 => poly14_37_s50
  | 51 => poly14_37_s51
  | 52 => poly14_37_s52
  | 53 => poly14_37_s53
  | 54 => poly14_37_s54
  | 55 => []
  | 56 => polyD14_37
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit14_37 : OrbitCert where
  a := 14
  b := 37
  k := 4
  n := 55
  node := node14_37
  win := winIdx14_37
  lose := loseIdx14_37
  dist := dist14_37
  poly := poly14_37
  polyD := polyD14_37

theorem orbit14_37_graph : orbit14_37.checkGraph = true := by
  decide +kernel

theorem orbit14_37_harmonic_part1 :
    (List.range' 0 20).all orbit14_37.harmonicAt = true := by
  decide +kernel

theorem orbit14_37_harmonic_part2 :
    (List.range' 20 20).all orbit14_37.harmonicAt = true := by
  decide +kernel

theorem orbit14_37_harmonic_part3 :
    (List.range' 40 15).all orbit14_37.harmonicAt = true := by
  decide +kernel

theorem orbit14_37_harmonic : ∀ i < orbit14_37.n, orbit14_37.harmonicAt i = true := by
  intro i hi
  have hn : orbit14_37.n = 55 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 55)) with h | h | h
  · exact range'_all_apply orbit14_37_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit14_37_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit14_37_harmonic_part3 (by omega) (by omega)

theorem orbit14_37_excess :
    zpolyEq (orbit14_37.excessPoly 27 48 7)
      (zpolyShift 3 (zpolyMulOneSub2W polyR14_37)) = true := by
  decide +kernel

theorem polyR14_37_bern : bernCert polyR14_37 bernR14_37 = true := by
  decide +kernel

theorem polyD14_37_bern : bernCert polyD14_37 bernD14_37 = true := by
  decide +kernel

theorem polyR14_37_quarter : homogQuarter polyR14_37 = (622368730058244050844, 36) := by
  decide +kernel

theorem polyD14_37_quarter : homogQuarter polyD14_37 = (872581226287991419252, 35) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{14/37} ⊆ S_{14/37}`: the cap is obstructed. -/
theorem coarseGrid_subset_14_37 :
    CoarseGrid 37 ⊆ ReachableOneSubL ((14 : ℝ) / 37) := by
  have hmem : (14, 37) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (14, 37) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 14/37`. -/
theorem no_schweinsberg_14_37 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((14 : ℝ) / 37) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 14) (b := 37)
    (by omega) (by omega) coarseGrid_subset_14_37

theorem fortune_14_37_mem :
    ((315 : ℝ) / 592) ∈ Set.Ioo ((14 : ℝ) / 37) (1 - ((14 : ℝ) / 37)) := by
  constructor <;> norm_num

theorem stake_14_37_lt_boldStake :
    ((223 : ℝ) / 592) < boldStake ((14 : ℝ) / 37) ((315 : ℝ) / 592) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_14_37 :
    IsValidStake ((14 : ℝ) / 37) ((315 : ℝ) / 592) ((223 : ℝ) / 592) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR14_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR14_37 w :=
  zpolyEval_pos_of_bernCert polyR14_37_bern hw

lemma polyD14_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD14_37 w :=
  zpolyEval_pos_of_bernCert polyD14_37_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 14/37` at
`(315/592, 223/592)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_14_37_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((14 : ℝ) / 37) w Q) :
    bellmanExcess w Q ((315 : ℝ) / 592) ((223 : ℝ) / 592) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR14_37 w / zpolyEval polyD14_37 w :=
  orbit14_37.excess_eq orbit14_37_graph orbit14_37_harmonic
    (ix := 27) (ip := 48) (im := 7) (by decide) (by decide) (by decide)
    orbit14_37_excess
    (by rw [show orbit14_37.a = 14 from rfl, show orbit14_37.b = 37 from rfl]; norm_num)
    (by rw [show orbit14_37.node 27 = 315 from rfl, show orbit14_37.M = 592 from rfl]; norm_num)
    (by rw [show orbit14_37.node 48 = 538 from rfl, show orbit14_37.M = 592 from rfl]; norm_num)
    (by rw [show orbit14_37.node 7 = 92 from rfl, show orbit14_37.M = 592 from rfl]; norm_num)
    hw (polyD14_37_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_14_37_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((14 : ℝ) / 37) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((315 : ℝ) / 592) ((223 : ℝ) / 592) =
      155592182514561012711 / 111690396964862901664256 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_14_37_eq_rat hw hQ, zpolyEval_quarter polyR14_37_quarter,
    zpolyEval_quarter polyD14_37_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `223/592` strictly beats bold play at `315/592`. -/
theorem bellmanExcess_14_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((14 : ℝ) / 37) w Q) :
    0 < bellmanExcess w Q ((315 : ℝ) / 592) ((223 : ℝ) / 592) := by
  rw [bellmanExcess_14_37_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR14_37_pos hw
  have hD_pos := polyD14_37_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (14/37) w` has strictly positive
one-step Bellman excess at `(315/592, 223/592)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_14_37_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((14 : ℝ) / 37) w) ((315 : ℝ) / 592) ((223 : ℝ) / 592) :=
  bellmanExcess_14_37_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 14/37` (used in `Sturm50`). -/
theorem witness_14_37 :
    ∃ x s : ℝ, x ∈ DyadicOver 37 ∧ s ∈ DyadicOver 37 ∧
      0 < s ∧ s < boldStake ((14 : ℝ) / 37) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((14 : ℝ) / 37) w) x s :=
  ⟨((315 : ℝ) / 592), ((223 : ℝ) / 592),
    ⟨4, 315, by push_cast; norm_num⟩,
    ⟨4, 223, by push_cast; norm_num⟩,
    by norm_num, stake_14_37_lt_boldStake, fun _ hw => boldValue_14_37_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 14/37` (used in `Sturm50`). -/
theorem valid_witness_14_37 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((14 : ℝ) / 37) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((14 : ℝ) / 37) w) x s :=
  ⟨((315 : ℝ) / 592), ⟨by norm_num, by norm_num⟩, ((223 : ℝ) / 592), isValidStake_14_37,
    fun _ hw => boldValue_14_37_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 15/37`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 327/592` and stake `s = 239/592` (bold stake `15/37`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 49 states `node i / 592`
(`592 = 2^4 · 37`). Each state's bold value is `poly i / D` with `D` of degree
33; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 35. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node15_37 : ℕ → ℕ
  | 0 => 16
  | 1 => 32
  | 2 => 48
  | 3 => 64
  | 4 => 87
  | 5 => 88
  | 6 => 96
  | 7 => 108
  | 8 => 112
  | 9 => 128
  | 10 => 144
  | 11 => 174
  | 12 => 176
  | 13 => 192
  | 14 => 208
  | 15 => 216
  | 16 => 224
  | 17 => 240
  | 18 => 256
  | 19 => 272
  | 20 => 288
  | 21 => 304
  | 22 => 327
  | 23 => 336
  | 24 => 348
  | 25 => 352
  | 26 => 368
  | 27 => 384
  | 28 => 392
  | 29 => 400
  | 30 => 416
  | 31 => 432
  | 32 => 448
  | 33 => 464
  | 34 => 480
  | 35 => 488
  | 36 => 492
  | 37 => 496
  | 38 => 512
  | 39 => 528
  | 40 => 540
  | 41 => 542
  | 42 => 544
  | 43 => 560
  | 44 => 566
  | 45 => 567
  | 46 => 576
  | 47 => 584
  | 48 => 588
  | 49 => 0
  | 50 => 592
  | _ => 0

noncomputable def winIdx15_37 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 9
  | 4 => 11
  | 5 => 12
  | 6 => 13
  | 7 => 15
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 24
  | 12 => 25
  | 13 => 27
  | 14 => 30
  | 15 => 31
  | 16 => 32
  | 17 => 34
  | 18 => 37
  | 19 => 38
  | 20 => 39
  | 21 => 42
  | 22 => 45
  | 23 => 46
  | 24 => 48
  | 25 => 50
  | 26 => 50
  | 27 => 50
  | 28 => 50
  | 29 => 50
  | 30 => 50
  | 31 => 50
  | 32 => 50
  | 33 => 50
  | 34 => 50
  | 35 => 50
  | 36 => 50
  | 37 => 50
  | 38 => 50
  | 39 => 50
  | 40 => 50
  | 41 => 50
  | 42 => 50
  | 43 => 50
  | 44 => 50
  | 45 => 50
  | 46 => 50
  | 47 => 50
  | 48 => 50
  | _ => 49

noncomputable def loseIdx15_37 : ℕ → ℕ
  | 0 => 49
  | 1 => 49
  | 2 => 49
  | 3 => 49
  | 4 => 49
  | 5 => 49
  | 6 => 49
  | 7 => 49
  | 8 => 49
  | 9 => 49
  | 10 => 49
  | 11 => 49
  | 12 => 49
  | 13 => 49
  | 14 => 49
  | 15 => 49
  | 16 => 49
  | 17 => 49
  | 18 => 0
  | 19 => 1
  | 20 => 2
  | 21 => 3
  | 22 => 4
  | 23 => 6
  | 24 => 7
  | 25 => 8
  | 26 => 10
  | 27 => 12
  | 28 => 13
  | 29 => 14
  | 30 => 17
  | 31 => 19
  | 32 => 21
  | 33 => 23
  | 34 => 26
  | 35 => 27
  | 36 => 28
  | 37 => 29
  | 38 => 31
  | 39 => 33
  | 40 => 35
  | 41 => 36
  | 42 => 37
  | 43 => 39
  | 44 => 40
  | 45 => 41
  | 46 => 43
  | 47 => 46
  | 48 => 47
  | _ => 49

noncomputable def dist15_37 : ℕ → ℕ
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
  | _ => 0

/-- Common denominator `D` (degree 33) of every orbit value. -/
noncomputable def polyD15_37 : List ℤ := [.ofNat 1, .negSucc 1, .ofNat 7, .negSucc 12, .ofNat 18, .negSucc 17, .ofNat 6, .ofNat 14, .negSucc 30, .ofNat 40, .negSucc 37, .ofNat 46, .negSucc 160, .ofNat 630, .negSucc 1922, .ofNat 4678, .negSucc 9345, .ofNat 15555, .negSucc 21576, .ofNat 24507, .negSucc 21513, .ofNat 11731, .ofNat 2504, .negSucc 16303, .ofNat 24735, .negSucc 25567, .ofNat 20301, .negSucc 12721, .ofNat 6278, .negSucc 2393, .ofNat 681, .negSucc 135, .ofNat 17, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 35). -/
noncomputable def polyR15_37 : List ℤ := [.ofNat 1, .negSucc 7, .ofNat 30, .negSucc 72, .ofNat 127, .negSucc 134, .negSucc 55, .ofNat 734, .negSucc 2322, .ofNat 5306, .negSucc 10090, .ofNat 16862, .negSucc 25245, .ofNat 33813, .negSucc 40214, .ofNat 42860, .negSucc 43569, .ofNat 48555, .negSucc 64611, .ofNat 91098, .negSucc 114073, .ofNat 110679, .negSucc 64903, .negSucc 16049, .ofNat 100959, .negSucc 153901, .ofNat 158288, .negSucc 124659, .ofNat 77995, .negSucc 39099, .ofNat 15602, .negSucc 4859, .ofNat 1141, .negSucc 189, .ofNat 20, .negSucc 0]

noncomputable def bernR15_37 : List ℕ := [38748631, 2471850480, 65891498624, 1050479611816, 11595964317440, 95890005022656, 623589715957632, 3295153541653888, 14480971540630528, 53843265998075904, 171613886392594432, 473647650092840960, 1140984472684994560, 2413938790932054016, 4507177588190527488, 7454797730008989696, 10952739437421658112, 14321829131463950336, 16686191547728527360, 17328888788615692288, 16035858422039576576, 13208336094617141248, 9665323715746856960, 6265991092345241600, 3585248151000317952, 1801488555105583104, 789785779437043712, 299581924920262656, 97259131227865088, 26640462366375936, 6039199685804032, 1102945454129152, 155971737354240, 16028817948672, 1065151889408, 34359738368]

noncomputable def bernD15_37 : List ℕ := [7053760105, 231766403450, 3692171135096, 37987631335368, 283692202637856, 1638554486895168, 7615782246611200, 29262427336334976, 94761305949904384, 262360867190603264, 627829809761361920, 1309482309529206784, 2395996502556127232, 3865121908040450048, 5517690206084612096, 6989396199372193792, 7870066111868239872, 7884435963253096448, 7028419839703121920, 5570894183455522816, 3920002415998271488, 2442601275697659904, 1343006339122593792, 648457116834594816, 273229162448158720, 99644377319604224, 31117621235548160, 8204240891674624, 1791580646146048, 315475011567616, 43058120884224, 4275639943168, 274877906944, 8589934592]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly15_37_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 14, .negSucc 31, .ofNat 61, .negSucc 117, .ofNat 207, .negSucc 305, .ofNat 363, .negSucc 304, .ofNat 110, .ofNat 188, .negSucc 612, .ofNat 1209, .negSucc 1785, .ofNat 1821, .negSucc 782, .negSucc 1333, .ofNat 3793, .negSucc 5499, .ofNat 5719, .negSucc 4550, .ofNat 2793, .negSucc 1299, .ofNat 443, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly15_37_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 14, .negSucc 31, .ofNat 61, .negSucc 117, .ofNat 207, .negSucc 305, .ofNat 363, .negSucc 304, .ofNat 110, .ofNat 188, .negSucc 612, .ofNat 1209, .negSucc 1785, .ofNat 1821, .negSucc 782, .negSucc 1333, .ofNat 3793, .negSucc 5499, .ofNat 5719, .negSucc 4550, .ofNat 2793, .negSucc 1299, .ofNat 443, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly15_37_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 2, .negSucc 2, .ofNat 8, .ofNat 1, .negSucc 83, .ofNat 321, .negSucc 782, .ofNat 1568, .negSucc 2730, .ofNat 4140, .negSucc 5308, .ofNat 5265, .negSucc 2928, .negSucc 1862, .ofNat 7581, .negSucc 11405, .ofNat 10930, .negSucc 6175, .negSucc 2, .ofNat 4122, .negSucc 4833, .ofNat 3354, .negSucc 1594, .ofNat 529, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 14, .negSucc 31, .ofNat 61, .negSucc 117, .ofNat 207, .negSucc 305, .ofNat 363, .negSucc 304, .ofNat 110, .ofNat 188, .negSucc 612, .ofNat 1209, .negSucc 1785, .ofNat 1821, .negSucc 782, .negSucc 1333, .ofNat 3793, .negSucc 5499, .ofNat 5719, .negSucc 4550, .ofNat 2793, .negSucc 1299, .ofNat 443, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly15_37_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 21, .ofNat 58, .negSucc 104, .ofNat 138, .negSucc 124, .ofNat 17, .ofNat 189, .negSucc 360, .ofNat 186, .ofNat 785, .negSucc 2887, .ofNat 5990, .negSucc 8897, .ofNat 8236, .ofNat 2301, .negSucc 30163, .ofNat 78413, .negSucc 138577, .ofNat 187827, .negSucc 196456, .ofNat 145399, .negSucc 43236, .negSucc 72672, .ofNat 156577, .negSucc 182181, .ofNat 155483, .negSucc 104071, .ofNat 55571, .negSucc 23575, .ofNat 7798, .negSucc 1940, .ofNat 342, .negSucc 37, .ofNat 2]
noncomputable def poly15_37_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 8, .negSucc 12, .ofNat 13, .ofNat 8, .negSucc 89, .ofNat 262, .negSucc 560, .ofNat 1045, .negSucc 1731, .ofNat 2569, .negSucc 3369, .ofNat 3818, .negSucc 3788, .ofNat 3694, .negSucc 4279, .ofNat 5891, .negSucc 7685, .ofNat 7652, .negSucc 4081, .negSucc 2463, .ofNat 9006, .negSucc 12374, .ofNat 11598, .negSucc 8173, .ofNat 4430, .negSucc 1831, .ofNat 561, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 2, .negSucc 2, .ofNat 8, .ofNat 1, .negSucc 83, .ofNat 321, .negSucc 782, .ofNat 1568, .negSucc 2730, .ofNat 4140, .negSucc 5308, .ofNat 5265, .negSucc 2928, .negSucc 1862, .ofNat 7581, .negSucc 11405, .ofNat 10930, .negSucc 6175, .negSucc 2, .ofNat 4122, .negSucc 4833, .ofNat 3354, .negSucc 1594, .ofNat 529, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 4, .ofNat 4, .ofNat 7, .negSucc 31, .ofNat 74, .negSucc 131, .ofNat 225, .negSucc 306, .ofNat 216, .ofNat 141, .negSucc 646, .ofNat 1075, .negSucc 1113, .ofNat 243, .ofNat 2053, .negSucc 5569, .ofNat 8926, .negSucc 10117, .ofNat 7887, .negSucc 2901, .negSucc 2354, .ofNat 5318, .negSucc 5261, .ofNat 3457, .negSucc 1609, .ofNat 530, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 22, .negSucc 73, .ofNat 174, .negSucc 355, .ofNat 649, .negSucc 1044, .ofNat 1478, .negSucc 1730, .ofNat 1457, .negSucc 408, .negSucc 1392, .ofNat 3673, .negSucc 5990, .ofNat 7900, .negSucc 8954, .ofNat 8477, .negSucc 5717, .ofNat 784, .ofNat 4713, .negSucc 8423, .ofNat 8970, .negSucc 6900, .ofNat 3989, .negSucc 1727, .ofNat 546, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 14, .negSucc 31, .ofNat 61, .negSucc 117, .ofNat 207, .negSucc 305, .ofNat 363, .negSucc 304, .ofNat 110, .ofNat 188, .negSucc 612, .ofNat 1209, .negSucc 1785, .ofNat 1821, .negSucc 782, .negSucc 1333, .ofNat 3793, .negSucc 5499, .ofNat 5719, .negSucc 4550, .ofNat 2793, .negSucc 1299, .ofNat 443, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly15_37_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 4, .negSucc 9, .ofNat 12, .negSucc 17, .ofNat 15, .ofNat 52, .negSucc 279, .ofNat 826, .negSucc 1865, .ofNat 3572, .negSucc 6092, .ofNat 9373, .negSucc 12872, .ofNat 15357, .negSucc 15044, .ofNat 10531, .negSucc 2072, .negSucc 7904, .ofNat 15767, .negSucc 18666, .ofNat 16312, .negSucc 10993, .ofNat 5732, .negSucc 2274, .ofNat 665, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly15_37_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 21, .ofNat 58, .negSucc 104, .ofNat 138, .negSucc 124, .ofNat 17, .ofNat 189, .negSucc 360, .ofNat 186, .ofNat 785, .negSucc 2887, .ofNat 5990, .negSucc 8897, .ofNat 8236, .ofNat 2301, .negSucc 30163, .ofNat 78413, .negSucc 138577, .ofNat 187827, .negSucc 196456, .ofNat 145399, .negSucc 43236, .negSucc 72672, .ofNat 156577, .negSucc 182181, .ofNat 155483, .negSucc 104071, .ofNat 55571, .negSucc 23575, .ofNat 7798, .negSucc 1940, .ofNat 342, .negSucc 37, .ofNat 2]
noncomputable def poly15_37_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 8, .negSucc 12, .ofNat 13, .ofNat 8, .negSucc 89, .ofNat 262, .negSucc 560, .ofNat 1045, .negSucc 1731, .ofNat 2569, .negSucc 3369, .ofNat 3818, .negSucc 3788, .ofNat 3694, .negSucc 4279, .ofNat 5891, .negSucc 7685, .ofNat 7652, .negSucc 4081, .negSucc 2463, .ofNat 9006, .negSucc 12374, .ofNat 11598, .negSucc 8173, .ofNat 4430, .negSucc 1831, .ofNat 561, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 2, .negSucc 2, .ofNat 8, .ofNat 1, .negSucc 83, .ofNat 321, .negSucc 782, .ofNat 1568, .negSucc 2730, .ofNat 4140, .negSucc 5308, .ofNat 5265, .negSucc 2928, .negSucc 1862, .ofNat 7581, .negSucc 11405, .ofNat 10930, .negSucc 6175, .negSucc 2, .ofNat 4122, .negSucc 4833, .ofNat 3354, .negSucc 1594, .ofNat 529, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 10, .negSucc 37, .ofNat 73, .negSucc 97, .ofNat 77, .ofNat 15, .negSucc 145, .ofNat 264, .negSucc 239, .negSucc 287, .ofNat 1939, .negSucc 5369, .ofNat 10709, .negSucc 16823, .ofNat 21140, .negSucc 20593, .ofNat 13530, .negSucc 1321, .negSucc 11784, .ofNat 20857, .negSucc 23050, .ofNat 19078, .negSucc 12291, .ofNat 6175, .negSucc 2378, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly15_37_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 4, .ofNat 4, .ofNat 7, .negSucc 31, .ofNat 74, .negSucc 131, .ofNat 225, .negSucc 306, .ofNat 216, .ofNat 141, .negSucc 646, .ofNat 1075, .negSucc 1113, .ofNat 243, .ofNat 2053, .negSucc 5569, .ofNat 8926, .negSucc 10117, .ofNat 7887, .negSucc 2901, .negSucc 2354, .ofNat 5318, .negSucc 5261, .ofNat 3457, .negSucc 1609, .ofNat 530, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 22, .negSucc 73, .ofNat 174, .negSucc 355, .ofNat 649, .negSucc 1044, .ofNat 1478, .negSucc 1730, .ofNat 1457, .negSucc 408, .negSucc 1392, .ofNat 3673, .negSucc 5990, .ofNat 7900, .negSucc 8954, .ofNat 8477, .negSucc 5717, .ofNat 784, .ofNat 4713, .negSucc 8423, .ofNat 8970, .negSucc 6900, .ofNat 3989, .negSucc 1727, .ofNat 546, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 4, .ofNat 18, .negSucc 37, .ofNat 53, .negSucc 50, .ofNat 12, .ofNat 58, .negSucc 127, .ofNat 174, .negSucc 111, .negSucc 238, .ofNat 1070, .negSucc 2376, .ofNat 3654, .negSucc 3823, .ofNat 1761, .ofNat 2744, .negSucc 8232, .ofNat 11959, .negSucc 11556, .ofNat 6796, .ofNat 49, .negSucc 5607, .ofNat 7668, .negSucc 6457, .ofNat 3885, .negSucc 1712, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 14, .negSucc 31, .ofNat 61, .negSucc 117, .ofNat 207, .negSucc 305, .ofNat 363, .negSucc 304, .ofNat 110, .ofNat 188, .negSucc 612, .ofNat 1209, .negSucc 1785, .ofNat 1821, .negSucc 782, .negSucc 1333, .ofNat 3793, .negSucc 5499, .ofNat 5719, .negSucc 4550, .ofNat 2793, .negSucc 1299, .ofNat 443, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly15_37_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 9, .negSucc 13, .ofNat 8, .ofNat 9, .negSucc 36, .ofNat 68, .negSucc 103, .ofNat 159, .negSucc 193, .ofNat 183, .negSucc 305, .ofNat 970, .negSucc 2632, .ofNat 5599, .negSucc 9712, .ofNat 13917, .negSucc 16159, .ofNat 14280, .negSucc 7568, .negSucc 2185, .ofNat 11216, .negSucc 15873, .ofNat 15012, .negSucc 10550, .ofNat 5628, .negSucc 2259, .ofNat 664, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly15_37_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 4, .negSucc 9, .ofNat 12, .negSucc 17, .ofNat 15, .ofNat 52, .negSucc 279, .ofNat 826, .negSucc 1865, .ofNat 3572, .negSucc 6092, .ofNat 9373, .negSucc 12872, .ofNat 15357, .negSucc 15044, .ofNat 10531, .negSucc 2072, .negSucc 7904, .ofNat 15767, .negSucc 18666, .ofNat 16312, .negSucc 10993, .ofNat 5732, .negSucc 2274, .ofNat 665, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly15_37_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 7, .ofNat 27, .negSucc 64, .ofNat 127, .negSucc 234, .ofNat 400, .negSucc 613, .ofNat 824, .negSucc 868, .ofNat 542, .ofNat 294, .negSucc 1728, .ofNat 3867, .negSucc 6801, .ofNat 10444, .negSucc 14065, .ofNat 15988, .negSucc 14236, .ofNat 8061, .ofNat 1043, .negSucc 9884, .ofNat 15389, .negSucc 16246, .ofNat 13310, .negSucc 8718, .ofNat 4549, .negSucc 1847, .ofNat 562, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 12, .ofNat 45, .negSucc 116, .ofNat 231, .negSucc 363, .ofNat 445, .negSucc 365, .negSucc 54, .ofNat 1196, .negSucc 3646, .ofNat 8113, .negSucc 15581, .ofNat 27960, .negSucc 48593, .ofNat 81876, .negSucc 131773, .ofNat 199815, .negSucc 283074, .ofNat 371706, .negSucc 445388, .ofNat 471499, .negSucc 411730, .ofNat 242006, .ofNat 20707, .negSucc 306579, .ofNat 518600, .negSucc 587968, .ofNat 515827, .negSucc 364591, .ofNat 210081, .negSucc 98529, .ofNat 37188, .negSucc 11049, .ofNat 2492, .negSucc 400, .ofNat 41, .negSucc 1]
noncomputable def poly15_37_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 17, .negSucc 20, .ofNat 14, .ofNat 1, .negSucc 29, .ofNat 74, .negSucc 127, .ofNat 207, .negSucc 349, .ofNat 682, .negSucc 1500, .ofNat 3294, .negSucc 6613, .ofNat 11631, .negSucc 17430, .ofNat 21681, .negSucc 21314, .ofNat 14306, .negSucc 1617, .negSucc 12379, .ofNat 22109, .negSucc 24294, .ofNat 19860, .negSucc 12617, .ofNat 6263, .negSucc 2392, .ofNat 681, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly15_37_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 6, .negSucc 21, .ofNat 58, .negSucc 104, .ofNat 138, .negSucc 124, .ofNat 17, .ofNat 189, .negSucc 360, .ofNat 186, .ofNat 785, .negSucc 2887, .ofNat 5990, .negSucc 8897, .ofNat 8236, .ofNat 2301, .negSucc 30163, .ofNat 78413, .negSucc 138577, .ofNat 187827, .negSucc 196456, .ofNat 145399, .negSucc 43236, .negSucc 72672, .ofNat 156577, .negSucc 182181, .ofNat 155483, .negSucc 104071, .ofNat 55571, .negSucc 23575, .ofNat 7798, .negSucc 1940, .ofNat 342, .negSucc 37, .ofNat 2]
noncomputable def poly15_37_s25 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 8, .negSucc 12, .ofNat 13, .ofNat 8, .negSucc 89, .ofNat 262, .negSucc 560, .ofNat 1045, .negSucc 1731, .ofNat 2569, .negSucc 3369, .ofNat 3818, .negSucc 3788, .ofNat 3694, .negSucc 4279, .ofNat 5891, .negSucc 7685, .ofNat 7652, .negSucc 4081, .negSucc 2463, .ofNat 9006, .negSucc 12374, .ofNat 11598, .negSucc 8173, .ofNat 4430, .negSucc 1831, .ofNat 561, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 9, .negSucc 15, .ofNat 19, .negSucc 13, .negSucc 7, .ofNat 36, .negSucc 60, .ofNat 73, .negSucc 0, .negSucc 285, .ofNat 945, .negSucc 2061, .ofNat 3515, .negSucc 4986, .ofNat 6120, .negSucc 6690, .ofNat 6653, .negSucc 5894, .ofNat 4062, .negSucc 872, .negSucc 3327, .ofNat 7368, .negSucc 9698, .ofNat 9411, .negSucc 7004, .ofNat 4004, .negSucc 1728, .ofNat 546, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 2, .negSucc 2, .ofNat 8, .ofNat 1, .negSucc 83, .ofNat 321, .negSucc 782, .ofNat 1568, .negSucc 2730, .ofNat 4140, .negSucc 5308, .ofNat 5265, .negSucc 2928, .negSucc 1862, .ofNat 7581, .negSucc 11405, .ofNat 10930, .negSucc 6175, .negSucc 2, .ofNat 4122, .negSucc 4833, .ofNat 3354, .negSucc 1594, .ofNat 529, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 7, .ofNat 11, .negSucc 17, .ofNat 17, .ofNat 7, .negSucc 115, .ofNat 445, .negSucc 1141, .ofNat 2397, .negSucc 4459, .ofNat 7501, .negSucc 11371, .ofNat 15252, .negSucc 17539, .ofNat 16621, .negSucc 12132, .ofNat 5520, .ofNat 822, .negSucc 5374, .ofNat 8677, .negSucc 12178, .ofNat 15779, .negSucc 17379, .ofNat 15352, .negSucc 10597, .ofNat 5631, .negSucc 2259, .ofNat 664, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly15_37_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 6, .negSucc 12, .ofNat 28, .negSucc 65, .ofNat 117, .negSucc 156, .ofNat 144, .negSucc 21, .negSucc 198, .ofNat 456, .negSucc 664, .ofNat 582, .ofNat 304, .negSucc 2630, .ofNat 6733, .negSucc 11977, .ofNat 16387, .negSucc 17226, .ofNat 12610, .negSucc 3120, .negSucc 7958, .ofNat 16338, .negSucc 19172, .ofNat 16561, .negSucc 11068, .ofNat 5745, .negSucc 2275, .ofNat 665, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly15_37_s30 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 10, .negSucc 37, .ofNat 73, .negSucc 97, .ofNat 77, .ofNat 15, .negSucc 145, .ofNat 264, .negSucc 239, .negSucc 287, .ofNat 1939, .negSucc 5369, .ofNat 10709, .negSucc 16823, .ofNat 21140, .negSucc 20593, .ofNat 13530, .negSucc 1321, .negSucc 11784, .ofNat 20857, .negSucc 23050, .ofNat 19078, .negSucc 12291, .ofNat 6175, .negSucc 2378, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly15_37_s31 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 4, .ofNat 4, .ofNat 7, .negSucc 31, .ofNat 74, .negSucc 131, .ofNat 225, .negSucc 306, .ofNat 216, .ofNat 141, .negSucc 646, .ofNat 1075, .negSucc 1113, .ofNat 243, .ofNat 2053, .negSucc 5569, .ofNat 8926, .negSucc 10117, .ofNat 7887, .negSucc 2901, .negSucc 2354, .ofNat 5318, .negSucc 5261, .ofNat 3457, .negSucc 1609, .ofNat 530, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s32 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 3, .ofNat 22, .negSucc 73, .ofNat 174, .negSucc 355, .ofNat 649, .negSucc 1044, .ofNat 1478, .negSucc 1730, .ofNat 1457, .negSucc 408, .negSucc 1392, .ofNat 3673, .negSucc 5990, .ofNat 7900, .negSucc 8954, .ofNat 8477, .negSucc 5717, .ofNat 784, .ofNat 4713, .negSucc 8423, .ofNat 8970, .negSucc 6900, .ofNat 3989, .negSucc 1727, .ofNat 546, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 5, .ofNat 13, .negSucc 19, .ofNat 17, .negSucc 6, .negSucc 16, .ofNat 73, .negSucc 161, .ofNat 297, .negSucc 510, .ofNat 871, .negSucc 1552, .ofNat 2872, .negSucc 5229, .ofNat 8899, .negSucc 13506, .ofNat 17535, .negSucc 18488, .ofNat 14107, .negSucc 4192, .negSucc 8257, .ofNat 18185, .negSucc 21668, .ofNat 18587, .negSucc 12176, .ofNat 6159, .negSucc 2377, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly15_37_s34 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 4, .ofNat 18, .negSucc 37, .ofNat 53, .negSucc 50, .ofNat 12, .ofNat 58, .negSucc 127, .ofNat 174, .negSucc 111, .negSucc 238, .ofNat 1070, .negSucc 2376, .ofNat 3654, .negSucc 3823, .ofNat 1761, .ofNat 2744, .negSucc 8232, .ofNat 11959, .negSucc 11556, .ofNat 6796, .ofNat 49, .negSucc 5607, .ofNat 7668, .negSucc 6457, .ofNat 3885, .negSucc 1712, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s35 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 12, .negSucc 19, .ofNat 18, .negSucc 6, .negSucc 0, .negSucc 70, .ofNat 374, .negSucc 1063, .ofNat 2313, .negSucc 4252, .ofNat 6710, .negSucc 8818, .ofNat 8651, .negSucc 3515, .negSucc 8279, .ofNat 24999, .negSucc 40563, .ofNat 46843, .negSucc 38619, .ofNat 17904, .ofNat 6629, .negSucc 25259, .ofNat 32923, .negSucc 30516, .ofNat 22425, .negSucc 13368, .ofNat 6412, .negSucc 2410, .ofNat 682, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly15_37_s36 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 13, .negSucc 25, .ofNat 37, .negSucc 46, .ofNat 41, .ofNat 4, .negSucc 153, .ofNat 601, .negSucc 1624, .ofNat 3585, .negSucc 7017, .ofNat 12591, .negSucc 20795, .ofNat 31302, .negSucc 42137, .ofNat 49716, .negSucc 50330, .ofNat 42160, .negSucc 26211, .ofNat 5534, .ofNat 16556, .negSucc 37159, .ofNat 52693, .negSucc 58726, .ofNat 53033, .negSucc 38671, .ofNat 22507, .negSucc 10284, .ofNat 3605, .negSucc 934, .ofNat 169, .negSucc 18, .ofNat 1]
noncomputable def poly15_37_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 14, .negSucc 31, .ofNat 59, .negSucc 111, .ofNat 189, .negSucc 259, .ofNat 270, .negSucc 125, .negSucc 214, .ofNat 701, .negSucc 1281, .ofNat 1877, .negSucc 2200, .ofNat 1743, .ofNat 18, .negSucc 3155, .ofNat 6788, .negSucc 9106, .ofNat 8323, .negSucc 3999, .negSucc 2333, .ofNat 7993, .negSucc 10775, .ofNat 10166, .negSucc 7328, .ofNat 4092, .negSucc 1742, .ofNat 547, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 9, .negSucc 15, .ofNat 14, .negSucc 8, .ofNat 9, .negSucc 24, .ofNat 75, .negSucc 165, .ofNat 319, .negSucc 485, .ofNat 362, .ofNat 555, .negSucc 2710, .ofNat 6400, .negSucc 11534, .ofNat 16912, .negSucc 19766, .ofNat 16884, .negSucc 7017, .negSucc 7312, .ofNat 20509, .negSucc 27092, .ofNat 25282, .negSucc 17894, .ofNat 9721, .negSucc 4002, .ofNat 1211, .negSucc 253, .ofNat 33, .negSucc 1]
noncomputable def poly15_37_s39 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .negSucc 0, .ofNat 6, .negSucc 14, .ofNat 19, .negSucc 17, .ofNat 4, .ofNat 59, .negSucc 194, .ofNat 421, .negSucc 761, .ofNat 1221, .negSucc 1793, .ofNat 2502, .negSucc 3423, .ofNat 4783, .negSucc 6850, .ofNat 9465, .negSucc 11516, .ofNat 11082, .negSucc 6568, .negSucc 1560, .ofNat 10139, .negSucc 15118, .ofNat 14688, .negSucc 10462, .ofNat 5614, .negSucc 2258, .ofNat 664, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly15_37_s40 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 7, .ofNat 23, .negSucc 44, .ofNat 56, .negSucc 42, .ofNat 12, .negSucc 55, .ofNat 414, .negSucc 1397, .ofNat 3339, .negSucc 6519, .ofNat 10802, .negSucc 14898, .ofNat 15547, .negSucc 7488, .negSucc 14109, .ofNat 48834, .negSucc 87139, .ofNat 111914, .negSucc 106976, .ofNat 68255, .negSucc 8770, .negSucc 48192, .ofNat 82918, .negSucc 89007, .ofNat 73243, .negSucc 48515, .ofNat 26059, .negSucc 11216, .ofNat 3774, .negSucc 953, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly15_37_s41 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 7, .ofNat 24, .negSucc 51, .ofNat 81, .negSucc 101, .ofNat 94, .negSucc 22, .negSucc 188, .ofNat 795, .negSucc 2263, .ofNat 5256, .negSucc 10763, .ofNat 20239, .negSucc 35309, .ofNat 56776, .negSucc 82785, .ofNat 107409, .negSucc 121623, .ofNat 116998, .negSucc 89885, .ofNat 43477, .ofNat 13526, .negSucc 70019, .ofNat 114588, .negSucc 136987, .ofNat 132061, .negSucc 104426, .ofNat 67457, .negSucc 35185, .ofNat 14571, .negSucc 4675, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly15_37_s42 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 7, .ofNat 25, .negSucc 58, .ofNat 109, .negSucc 188, .ofNat 307, .negSucc 434, .ofNat 499, .negSucc 355, .negSucc 126, .ofNat 962, .negSucc 2143, .ofNat 3789, .negSucc 6000, .ofNat 8622, .negSucc 11070, .ofNat 12381, .negSucc 11632, .ofNat 8612, .negSucc 4083, .negSucc 591, .ofNat 4170, .negSucc 5976, .ofNat 5966, .negSucc 4625, .ofNat 2806, .negSucc 1300, .ofNat 443, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly15_37_s43 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 7, .negSucc 5, .negSucc 2, .ofNat 16, .negSucc 30, .ofNat 36, .ofNat 24, .negSucc 213, .ofNat 578, .negSucc 1136, .ofNat 1822, .negSucc 2384, .ofNat 2373, .negSucc 1247, .negSucc 1138, .ofNat 3921, .negSucc 5260, .ofNat 3525, .ofNat 1085, .negSucc 5919, .ofNat 7512, .negSucc 4603, .negSucc 522, .ofNat 4239, .negSucc 4849, .ofNat 3355, .negSucc 1594, .ofNat 529, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly15_37_s44 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 12, .ofNat 38, .negSucc 80, .ofNat 119, .negSucc 116, .ofNat 61, .negSucc 53, .ofNat 439, .negSucc 1771, .ofNat 4699, .negSucc 9812, .ofNat 17161, .negSucc 25070, .ofNat 28523, .negSucc 18357, .negSucc 15966, .ofNat 78499, .negSucc 157550, .ofNat 223561, .negSucc 240404, .ofNat 186963, .negSucc 74521, .negSucc 55725, .ofNat 155846, .negSucc 197493, .ofNat 182552, .negSucc 134480, .ofNat 80853, .negSucc 39669, .ofNat 15672, .negSucc 4863, .ofNat 1141, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly15_37_s45 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 12, .ofNat 39, .negSucc 88, .ofNat 151, .negSucc 200, .ofNat 202, .negSucc 102, .negSucc 196, .ofNat 1024, .negSucc 3096, .ofNat 7566, .negSucc 16180, .ofNat 31633, .negSucc 57471, .ofNat 96764, .negSucc 148907, .ofNat 205750, .negSucc 250609, .ofNat 263129, .negSucc 228397, .ofNat 145094, .negSucc 27446, .negSucc 99849, .ofNat 209343, .negSucc 277143, .ofNat 289350, .negSucc 249209, .ofNat 178162, .negSucc 105036, .ofNat 50438, .negSucc 19382, .ofNat 5814, .negSucc 1310, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly15_37_s46 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 9, .ofNat 19, .negSucc 25, .ofNat 21, .ofNat 1, .negSucc 40, .ofNat 81, .negSucc 42, .negSucc 197, .ofNat 754, .negSucc 1668, .ofNat 2798, .negSucc 3576, .ofNat 2835, .ofNat 1057, .negSucc 9236, .ofNat 20615, .negSucc 30758, .ofNat 33293, .negSucc 23953, .ofNat 4726, .ofNat 15936, .negSucc 28419, .ofNat 28816, .negSucc 20805, .ofNat 11212, .negSucc 4516, .ofNat 1328, .negSucc 269, .ofNat 34, .negSucc 1]
noncomputable def poly15_37_s47 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 15, .ofNat 36, .negSucc 57, .ofNat 65, .negSucc 37, .negSucc 35, .ofNat 136, .negSucc 154, .negSucc 114, .ofNat 914, .negSucc 2376, .ofNat 4306, .negSucc 5744, .ofNat 4489, .ofNat 2900, .negSucc 19639, .ofNat 45407, .negSucc 72950, .ofNat 88559, .negSucc 78760, .ofNat 40411, .ofNat 13714, .negSucc 60659, .ofNat 81971, .negSucc 75189, .ofNat 52319, .negSucc 28450, .ofNat 12123, .negSucc 3991, .ofNat 985, .negSucc 171, .ofNat 19, .negSucc 0]
noncomputable def poly15_37_s48 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 22, .ofNat 59, .negSucc 106, .ofNat 141, .negSucc 120, .ofNat 8, .ofNat 186, .negSucc 321, .ofNat 80, .ofNat 991, .negSucc 3244, .ofNat 6522, .negSucc 9420, .ofNat 8311, .ofNat 3089, .negSucc 31885, .ofNat 80602, .negSucc 139934, .ofNat 186017, .negSucc 188833, .ofNat 130903, .negSucc 24192, .negSucc 90677, .ofNat 167366, .negSucc 182728, .ofNat 147810, .negSucc 93491, .ofNat 46852, .negSucc 18508, .ofNat 5658, .negSucc 1292, .ofNat 208, .negSucc 20, .ofNat 1]

noncomputable def poly15_37 : ℕ → List ℤ
  | 0 => poly15_37_s0
  | 1 => poly15_37_s1
  | 2 => poly15_37_s2
  | 3 => poly15_37_s3
  | 4 => poly15_37_s4
  | 5 => poly15_37_s5
  | 6 => poly15_37_s6
  | 7 => poly15_37_s7
  | 8 => poly15_37_s8
  | 9 => poly15_37_s9
  | 10 => poly15_37_s10
  | 11 => poly15_37_s11
  | 12 => poly15_37_s12
  | 13 => poly15_37_s13
  | 14 => poly15_37_s14
  | 15 => poly15_37_s15
  | 16 => poly15_37_s16
  | 17 => poly15_37_s17
  | 18 => poly15_37_s18
  | 19 => poly15_37_s19
  | 20 => poly15_37_s20
  | 21 => poly15_37_s21
  | 22 => poly15_37_s22
  | 23 => poly15_37_s23
  | 24 => poly15_37_s24
  | 25 => poly15_37_s25
  | 26 => poly15_37_s26
  | 27 => poly15_37_s27
  | 28 => poly15_37_s28
  | 29 => poly15_37_s29
  | 30 => poly15_37_s30
  | 31 => poly15_37_s31
  | 32 => poly15_37_s32
  | 33 => poly15_37_s33
  | 34 => poly15_37_s34
  | 35 => poly15_37_s35
  | 36 => poly15_37_s36
  | 37 => poly15_37_s37
  | 38 => poly15_37_s38
  | 39 => poly15_37_s39
  | 40 => poly15_37_s40
  | 41 => poly15_37_s41
  | 42 => poly15_37_s42
  | 43 => poly15_37_s43
  | 44 => poly15_37_s44
  | 45 => poly15_37_s45
  | 46 => poly15_37_s46
  | 47 => poly15_37_s47
  | 48 => poly15_37_s48
  | 49 => []
  | 50 => polyD15_37
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit15_37 : OrbitCert where
  a := 15
  b := 37
  k := 4
  n := 49
  node := node15_37
  win := winIdx15_37
  lose := loseIdx15_37
  dist := dist15_37
  poly := poly15_37
  polyD := polyD15_37

theorem orbit15_37_graph : orbit15_37.checkGraph = true := by
  decide +kernel

theorem orbit15_37_harmonic_part1 :
    (List.range' 0 20).all orbit15_37.harmonicAt = true := by
  decide +kernel

theorem orbit15_37_harmonic_part2 :
    (List.range' 20 20).all orbit15_37.harmonicAt = true := by
  decide +kernel

theorem orbit15_37_harmonic_part3 :
    (List.range' 40 9).all orbit15_37.harmonicAt = true := by
  decide +kernel

theorem orbit15_37_harmonic : ∀ i < orbit15_37.n, orbit15_37.harmonicAt i = true := by
  intro i hi
  have hn : orbit15_37.n = 49 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 49)) with h | h | h
  · exact range'_all_apply orbit15_37_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit15_37_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit15_37_harmonic_part3 (by omega) (by omega)

theorem orbit15_37_excess :
    zpolyEq (orbit15_37.excessPoly 22 44 5)
      (zpolyShift 3 (zpolyMulOneSub2W polyR15_37)) = true := by
  decide +kernel

theorem polyR15_37_bern : bernCert polyR15_37 bernR15_37 = true := by
  decide +kernel

theorem polyD15_37_bern : bernCert polyD15_37 bernD15_37 = true := by
  decide +kernel

theorem polyR15_37_quarter : homogQuarter polyR15_37 = (509227956732769302204, 36) := by
  decide +kernel

theorem polyD15_37_quarter : homogQuarter polyD15_37 = (232894859216376168460, 34) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{15/37} ⊆ S_{15/37}`: the cap is obstructed. -/
theorem coarseGrid_subset_15_37 :
    CoarseGrid 37 ⊆ ReachableOneSubL ((15 : ℝ) / 37) := by
  have hmem : (15, 37) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (15, 37) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 15/37`. -/
theorem no_schweinsberg_15_37 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((15 : ℝ) / 37) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 15) (b := 37)
    (by omega) (by omega) coarseGrid_subset_15_37

theorem fortune_15_37_mem :
    ((327 : ℝ) / 592) ∈ Set.Ioo ((15 : ℝ) / 37) (1 - ((15 : ℝ) / 37)) := by
  constructor <;> norm_num

theorem stake_15_37_lt_boldStake :
    ((239 : ℝ) / 592) < boldStake ((15 : ℝ) / 37) ((327 : ℝ) / 592) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_15_37 :
    IsValidStake ((15 : ℝ) / 37) ((327 : ℝ) / 592) ((239 : ℝ) / 592) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR15_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR15_37 w :=
  zpolyEval_pos_of_bernCert polyR15_37_bern hw

lemma polyD15_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD15_37 w :=
  zpolyEval_pos_of_bernCert polyD15_37_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 15/37` at
`(327/592, 239/592)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_15_37_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((15 : ℝ) / 37) w Q) :
    bellmanExcess w Q ((327 : ℝ) / 592) ((239 : ℝ) / 592) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR15_37 w / zpolyEval polyD15_37 w :=
  orbit15_37.excess_eq orbit15_37_graph orbit15_37_harmonic
    (ix := 22) (ip := 44) (im := 5) (by decide) (by decide) (by decide)
    orbit15_37_excess
    (by rw [show orbit15_37.a = 15 from rfl, show orbit15_37.b = 37 from rfl]; norm_num)
    (by rw [show orbit15_37.node 22 = 327 from rfl, show orbit15_37.M = 592 from rfl]; norm_num)
    (by rw [show orbit15_37.node 44 = 566 from rfl, show orbit15_37.M = 592 from rfl]; norm_num)
    (by rw [show orbit15_37.node 5 = 88 from rfl, show orbit15_37.M = 592 from rfl]; norm_num)
    hw (polyD15_37_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_15_37_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((15 : ℝ) / 37) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((327 : ℝ) / 592) ((239 : ℝ) / 592) =
      11573362653017484141 / 10840197083525872568320 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_15_37_eq_rat hw hQ, zpolyEval_quarter polyR15_37_quarter,
    zpolyEval_quarter polyD15_37_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `239/592` strictly beats bold play at `327/592`. -/
theorem bellmanExcess_15_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((15 : ℝ) / 37) w Q) :
    0 < bellmanExcess w Q ((327 : ℝ) / 592) ((239 : ℝ) / 592) := by
  rw [bellmanExcess_15_37_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR15_37_pos hw
  have hD_pos := polyD15_37_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (15/37) w` has strictly positive
one-step Bellman excess at `(327/592, 239/592)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_15_37_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((15 : ℝ) / 37) w) ((327 : ℝ) / 592) ((239 : ℝ) / 592) :=
  bellmanExcess_15_37_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 15/37` (used in `Sturm50`). -/
theorem witness_15_37 :
    ∃ x s : ℝ, x ∈ DyadicOver 37 ∧ s ∈ DyadicOver 37 ∧
      0 < s ∧ s < boldStake ((15 : ℝ) / 37) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((15 : ℝ) / 37) w) x s :=
  ⟨((327 : ℝ) / 592), ((239 : ℝ) / 592),
    ⟨4, 327, by push_cast; norm_num⟩,
    ⟨4, 239, by push_cast; norm_num⟩,
    by norm_num, stake_15_37_lt_boldStake, fun _ hw => boldValue_15_37_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 15/37` (used in `Sturm50`). -/
theorem valid_witness_15_37 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((15 : ℝ) / 37) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((15 : ℝ) / 37) w) x s :=
  ⟨((327 : ℝ) / 592), ⟨by norm_num, by norm_num⟩, ((239 : ℝ) / 592), isValidStake_15_37,
    fun _ hw => boldValue_15_37_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

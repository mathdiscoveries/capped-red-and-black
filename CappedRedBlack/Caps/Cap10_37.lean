module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 10/37`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 18/37` and stake `s = 9/37` (bold stake `10/37`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 36 states `node i / 37`
(`37 = 2^0 · 37`). Each state's bold value is `poly i / D` with `D` of degree
36; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 32. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node10_37 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 7
  | 7 => 8
  | 8 => 9
  | 9 => 10
  | 10 => 11
  | 11 => 12
  | 12 => 13
  | 13 => 14
  | 14 => 15
  | 15 => 16
  | 16 => 17
  | 17 => 18
  | 18 => 19
  | 19 => 20
  | 20 => 21
  | 21 => 22
  | 22 => 23
  | 23 => 24
  | 24 => 25
  | 25 => 26
  | 26 => 27
  | 27 => 28
  | 28 => 29
  | 29 => 30
  | 30 => 31
  | 31 => 32
  | 32 => 33
  | 33 => 34
  | 34 => 35
  | 35 => 36
  | 36 => 0
  | 37 => 37
  | _ => 0

noncomputable def winIdx10_37 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 13
  | 7 => 15
  | 8 => 17
  | 9 => 19
  | 10 => 20
  | 11 => 21
  | 12 => 22
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 26
  | 17 => 27
  | 18 => 28
  | 19 => 29
  | 20 => 30
  | 21 => 31
  | 22 => 32
  | 23 => 33
  | 24 => 34
  | 25 => 35
  | 26 => 37
  | 27 => 37
  | 28 => 37
  | 29 => 37
  | 30 => 37
  | 31 => 37
  | 32 => 37
  | 33 => 37
  | 34 => 37
  | 35 => 37
  | _ => 36

noncomputable def loseIdx10_37 : ℕ → ℕ
  | 0 => 36
  | 1 => 36
  | 2 => 36
  | 3 => 36
  | 4 => 36
  | 5 => 36
  | 6 => 36
  | 7 => 36
  | 8 => 36
  | 9 => 36
  | 10 => 0
  | 11 => 1
  | 12 => 2
  | 13 => 3
  | 14 => 4
  | 15 => 5
  | 16 => 6
  | 17 => 7
  | 18 => 8
  | 19 => 9
  | 20 => 10
  | 21 => 11
  | 22 => 12
  | 23 => 13
  | 24 => 14
  | 25 => 15
  | 26 => 16
  | 27 => 18
  | 28 => 20
  | 29 => 22
  | 30 => 24
  | 31 => 26
  | 32 => 28
  | 33 => 30
  | 34 => 32
  | 35 => 34
  | _ => 36

noncomputable def dist10_37 : ℕ → ℕ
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
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 36) of every orbit value. -/
noncomputable def polyD10_37 : List ℤ := [.ofNat 1, .negSucc 7, .ofNat 34, .negSucc 91, .ofNat 162, .negSucc 142, .negSucc 134, .ofNat 773, .negSucc 1593, .ofNat 2111, .negSucc 1836, .ofNat 737, .ofNat 723, .negSucc 2190, .ofNat 4223, .negSucc 8224, .ofNat 15001, .negSucc 22811, .ofNat 27145, .negSucc 23614, .ofNat 12174, .ofNat 1849, .negSucc 12148, .ofNat 17385, .negSucc 21914, .ofNat 29991, .negSucc 40016, .ofNat 45645, .negSucc 42254, .ofNat 31309, .negSucc 18446, .ofNat 8552, .negSucc 3058, .ofNat 816, .negSucc 152, .ofNat 18, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 32). -/
noncomputable def polyR10_37 : List ℤ := [.ofNat 1, .negSucc 10, .ofNat 59, .negSucc 203, .ofNat 505, .negSucc 939, .ofNat 1349, .negSucc 1522, .ofNat 1412, .negSucc 1163, .ofNat 747, .ofNat 525, .negSucc 3707, .ofNat 8821, .negSucc 13494, .ofNat 13767, .negSucc 7478, .negSucc 2621, .ofNat 10086, .negSucc 10346, .ofNat 5294, .negSucc 1470, .ofNat 3437, .negSucc 9527, .ofNat 14330, .negSucc 14318, .ofNat 10364, .negSucc 5598, .ofNat 2258, .negSucc 663, .ofNat 135, .negSucc 16, .ofNat 1]

noncomputable def bernR10_37 : List ℕ := [10234875, 406135926, 7761834844, 95237183104, 843675439168, 5752411865248, 31422299474560, 141313178814592, 533552209384960, 1716030156550144, 4753452438195200, 11436652002560000, 24055377623023616, 44451764446470144, 72428224115671040, 104318959968387072, 133019600714661888, 150251615661457408, 150290320483680256, 132954591119015936, 103790214989742080, 71257436599615488, 42826046902370304, 22392445270491136, 10103674374193152, 3892304481878016, 1262234315522048, 338034864160768, 72781710491648, 12109660291072, 1461362622464, 113816633344, 4294967296]

noncomputable def bernD10_37 : List ℕ := [6074193615, 218670970140, 3844450072892, 43971817656128, 367756964828944, 2396602791052032, 12663596799505856, 55744125355042432, 208433306772754176, 671671333824240128, 1886174651802502144, 4655689060604721152, 10169438946343432192, 19761712899633717248, 34305345828790616064, 53367913100778176512, 74574003397181308928, 93749311332405608448, 106123184285153492992, 108198381909815853056, 99318378201909035008, 81994571636918976512, 60776872645719228416, 40347474635893243904, 23910061367925669888, 12594113233402462208, 5864115896758304768, 2397055219880951808, 852660223905628160, 260977385413804032, 67729734808633344, 14614126588329984, 2551150444281856, 346174364057600, 34256659152896, 2199023255552, 68719476736]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly10_37_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 30, .ofNat 129, .negSucc 354, .ofNat 696, .negSucc 955, .ofNat 731, .ofNat 458, .negSucc 2899, .ofNat 6402, .negSucc 10059, .ofNat 12404, .negSucc 12325, .ofNat 10442, .negSucc 9190, .ofNat 10401, .negSucc 12217, .ofNat 9541, .ofNat 1005, .negSucc 16463, .ofNat 28966, .negSucc 32226, .ofNat 26352, .negSucc 16504, .ofNat 7976, .negSucc 2937, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 30, .ofNat 129, .negSucc 354, .ofNat 696, .negSucc 955, .ofNat 731, .ofNat 458, .negSucc 2899, .ofNat 6402, .negSucc 10059, .ofNat 12404, .negSucc 12325, .ofNat 10442, .negSucc 9190, .ofNat 10401, .negSucc 12217, .ofNat 9541, .ofNat 1005, .negSucc 16463, .ofNat 28966, .negSucc 32226, .ofNat 26352, .negSucc 16504, .ofNat 7976, .negSucc 2937, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 51, .negSucc 105, .ofNat 90, .ofNat 190, .negSucc 862, .ofNat 1670, .negSucc 1856, .ofNat 720, .ofNat 1534, .negSucc 3743, .ofNat 5166, .negSucc 6887, .ofNat 11029, .negSucc 17626, .ofNat 22592, .negSucc 20294, .ofNat 9523, .ofNat 3528, .negSucc 9741, .ofNat 5292, .ofNat 5119, .negSucc 13263, .ofNat 14685, .negSucc 10867, .ofNat 5855, .negSucc 2333, .ofNat 677, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 30, .ofNat 129, .negSucc 354, .ofNat 696, .negSucc 955, .ofNat 731, .ofNat 458, .negSucc 2899, .ofNat 6402, .negSucc 10059, .ofNat 12404, .negSucc 12325, .ofNat 10442, .negSucc 9190, .ofNat 10401, .negSucc 12217, .ofNat 9541, .ofNat 1005, .negSucc 16463, .ofNat 28966, .negSucc 32226, .ofNat 26352, .negSucc 16504, .ofNat 7976, .negSucc 2937, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 12, .negSucc 6, .negSucc 46, .ofNat 184, .negSucc 357, .ofNat 407, .negSucc 180, .negSucc 209, .ofNat 411, .negSucc 331, .ofNat 669, .negSucc 2565, .ofNat 6504, .negSucc 11685, .ofNat 16740, .negSucc 20762, .ofNat 23152, .negSucc 22444, .ofNat 16311, .negSucc 3888, .negSucc 11668, .ofNat 24016, .negSucc 28035, .ofNat 23657, .negSucc 15219, .ofNat 7534, .negSucc 2833, .ofNat 785, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 51, .negSucc 105, .ofNat 90, .ofNat 190, .negSucc 862, .ofNat 1670, .negSucc 1856, .ofNat 720, .ofNat 1534, .negSucc 3743, .ofNat 5166, .negSucc 6887, .ofNat 11029, .negSucc 17626, .ofNat 22592, .negSucc 20294, .ofNat 9523, .ofNat 3528, .negSucc 9741, .ofNat 5292, .ofNat 5119, .negSucc 13263, .ofNat 14685, .negSucc 10867, .ofNat 5855, .negSucc 2333, .ofNat 677, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 37, .negSucc 59, .ofNat 9, .ofNat 224, .negSucc 627, .ofNat 875, .negSucc 395, .negSucc 1003, .ofNat 2464, .negSucc 2445, .ofNat 584, .ofNat 792, .ofNat 1854, .negSucc 8965, .ofNat 15294, .negSucc 13105, .negSucc 967, .ofNat 22480, .negSucc 42655, .ofNat 54709, .negSucc 56799, .ofNat 50670, .negSucc 39394, .ofNat 26405, .negSucc 14905, .ofNat 6886, .negSucc 2516, .ofNat 697, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 30, .ofNat 129, .negSucc 354, .ofNat 696, .negSucc 955, .ofNat 731, .ofNat 458, .negSucc 2899, .ofNat 6402, .negSucc 10059, .ofNat 12404, .negSucc 12325, .ofNat 10442, .negSucc 9190, .ofNat 10401, .negSucc 12217, .ofNat 9541, .ofNat 1005, .negSucc 16463, .ofNat 28966, .negSucc 32226, .ofNat 26352, .negSucc 16504, .ofNat 7976, .negSucc 2937, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 31, .negSucc 99, .ofNat 254, .negSucc 518, .ofNat 873, .negSucc 1241, .ofNat 1557, .negSucc 1758, .ofNat 1639, .negSucc 646, .negSucc 1867, .ofNat 5841, .negSucc 9827, .ofNat 11579, .negSucc 9759, .ofNat 5195, .negSucc 186, .negSucc 3573, .ofNat 6590, .negSucc 11116, .ofNat 18762, .negSucc 27995, .ofNat 34324, .negSucc 33772, .ofNat 26457, .negSucc 16379, .ofNat 7917, .negSucc 2925, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 12, .negSucc 6, .negSucc 46, .ofNat 184, .negSucc 357, .ofNat 407, .negSucc 180, .negSucc 209, .ofNat 411, .negSucc 331, .ofNat 669, .negSucc 2565, .ofNat 6504, .negSucc 11685, .ofNat 16740, .negSucc 20762, .ofNat 23152, .negSucc 22444, .ofNat 16311, .negSucc 3888, .negSucc 11668, .ofNat 24016, .negSucc 28035, .ofNat 23657, .negSucc 15219, .ofNat 7534, .negSucc 2833, .ofNat 785, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 3, .ofNat 33, .negSucc 155, .ofNat 368, .negSucc 482, .ofNat 104, .ofNat 1085, .negSucc 2794, .ofNat 3950, .negSucc 3337, .ofNat 777, .ofNat 2329, .negSucc 3844, .ofNat 2784, .negSucc 860, .ofNat 2217, .negSucc 10554, .ofNat 25018, .negSucc 38589, .ofNat 42072, .negSucc 31398, .ofNat 11522, .ofNat 7284, .negSucc 17161, .ofNat 17232, .negSucc 11897, .ofNat 6124, .negSucc 2375, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 51, .negSucc 105, .ofNat 90, .ofNat 190, .negSucc 862, .ofNat 1670, .negSucc 1856, .ofNat 720, .ofNat 1534, .negSucc 3743, .ofNat 5166, .negSucc 6887, .ofNat 11029, .negSucc 17626, .ofNat 22592, .negSucc 20294, .ofNat 9523, .ofNat 3528, .negSucc 9741, .ofNat 5292, .ofNat 5119, .negSucc 13263, .ofNat 14685, .negSucc 10867, .ofNat 5855, .negSucc 2333, .ofNat 677, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 56, .negSucc 151, .ofNat 296, .negSucc 379, .ofNat 149, .ofNat 701, .negSucc 2184, .ofNat 3678, .negSucc 4071, .ofNat 2721, .negSucc 417, .negSucc 993, .ofNat 663, .negSucc 371, .ofNat 3222, .negSucc 9840, .ofNat 16289, .negSucc 17082, .ofNat 11128, .negSucc 4004, .ofNat 3131, .negSucc 10370, .ofNat 20140, .negSucc 24965, .ofNat 22132, .negSucc 14702, .ofNat 7417, .negSucc 2817, .ofNat 784, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 37, .negSucc 59, .ofNat 9, .ofNat 224, .negSucc 627, .ofNat 875, .negSucc 395, .negSucc 1003, .ofNat 2464, .negSucc 2445, .ofNat 584, .ofNat 792, .ofNat 1854, .negSucc 8965, .ofNat 15294, .negSucc 13105, .negSucc 967, .ofNat 22480, .negSucc 42655, .ofNat 54709, .negSucc 56799, .ofNat 50670, .negSucc 39394, .ofNat 26405, .negSucc 14905, .ofNat 6886, .negSucc 2516, .ofNat 697, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 21, .ofNat 89, .negSucc 239, .ofNat 459, .negSucc 593, .ofNat 343, .ofNat 611, .negSucc 2316, .ofNat 4310, .negSucc 5677, .ofNat 5672, .negSucc 4588, .ofNat 3997, .negSucc 5519, .ofNat 9024, .negSucc 12329, .ofNat 13141, .negSucc 10974, .ofNat 6725, .negSucc 714, .negSucc 7737, .ofNat 18383, .negSucc 28348, .ofNat 33394, .negSucc 31226, .ofNat 23438, .negSucc 14103, .ofNat 6734, .negSucc 2498, .ofNat 696, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 30, .ofNat 129, .negSucc 354, .ofNat 696, .negSucc 955, .ofNat 731, .ofNat 458, .negSucc 2899, .ofNat 6402, .negSucc 10059, .ofNat 12404, .negSucc 12325, .ofNat 10442, .negSucc 9190, .ofNat 10401, .negSucc 12217, .ofNat 9541, .ofNat 1005, .negSucc 16463, .ofNat 28966, .negSucc 32226, .ofNat 26352, .negSucc 16504, .ofNat 7976, .negSucc 2937, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 28, .negSucc 70, .ofNat 112, .negSucc 56, .negSucc 234, .ofNat 810, .negSucc 1400, .ofNat 1403, .negSucc 303, .negSucc 1577, .ofNat 2917, .negSucc 2605, .ofNat 1730, .negSucc 3680, .ofNat 10652, .negSucc 19298, .ofNat 21454, .negSucc 11261, .negSucc 8403, .ofNat 28155, .negSucc 40725, .ofNat 45869, .negSucc 46828, .ofNat 44763, .negSucc 38489, .ofNat 28192, .negSucc 16883, .ofNat 8025, .negSucc 2940, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 31, .negSucc 99, .ofNat 254, .negSucc 518, .ofNat 873, .negSucc 1241, .ofNat 1557, .negSucc 1758, .ofNat 1639, .negSucc 646, .negSucc 1867, .ofNat 5841, .negSucc 9827, .ofNat 11579, .negSucc 9759, .ofNat 5195, .negSucc 186, .negSucc 3573, .ofNat 6590, .negSucc 11116, .ofNat 18762, .negSucc 27995, .ofNat 34324, .negSucc 33772, .ofNat 26457, .negSucc 16379, .ofNat 7917, .negSucc 2925, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 21, .negSucc 46, .ofNat 61, .ofNat 18, .negSucc 344, .ofNat 1119, .negSucc 2477, .ofNat 4356, .negSucc 6329, .ofNat 7541, .negSucc 6890, .ofNat 3788, .ofNat 824, .negSucc 4303, .ofNat 4111, .negSucc 601, .negSucc 2319, .ofNat 632, .ofNat 5135, .negSucc 9383, .ofNat 6428, .ofNat 4088, .negSucc 16818, .ofNat 25174, .negSucc 25936, .ofNat 20497, .negSucc 12785, .ofNat 6290, .negSucc 2394, .ofNat 681, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 12, .negSucc 6, .negSucc 46, .ofNat 184, .negSucc 357, .ofNat 407, .negSucc 180, .negSucc 209, .ofNat 411, .negSucc 331, .ofNat 669, .negSucc 2565, .ofNat 6504, .negSucc 11685, .ofNat 16740, .negSucc 20762, .ofNat 23152, .negSucc 22444, .ofNat 16311, .negSucc 3888, .negSucc 11668, .ofNat 24016, .negSucc 28035, .ofNat 23657, .negSucc 15219, .ofNat 7534, .negSucc 2833, .ofNat 785, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 3, .ofNat 33, .negSucc 159, .ofNat 403, .negSucc 642, .ofNat 588, .ofNat 34, .negSucc 1142, .ofNat 2263, .negSucc 3064, .ofNat 4135, .negSucc 6972, .ofNat 12617, .negSucc 19679, .ofNat 23869, .negSucc 20550, .ofNat 9078, .ofNat 5426, .negSucc 15970, .ofNat 20313, .negSucc 22862, .ofNat 28991, .negSucc 38145, .ofNat 44031, .negSucc 41346, .ofNat 30959, .negSucc 18356, .ofNat 8538, .negSucc 3057, .ofNat 816, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 51, .negSucc 109, .ofNat 125, .ofNat 30, .negSucc 378, .ofNat 619, .negSucc 204, .negSucc 966, .ofNat 1807, .negSucc 385, .negSucc 4135, .ofNat 9574, .negSucc 11434, .ofNat 7103, .negSucc 175, .negSucc 661, .negSucc 10068, .ofNat 26147, .negSucc 31500, .ofNat 13828, .ofNat 22588, .negSucc 58693, .ofNat 75878, .negSucc 69446, .ofNat 48712, .negSucc 26814, .ofNat 11591, .negSucc 3873, .ofNat 969, .negSucc 170, .ofNat 19, .negSucc 0]
noncomputable def poly10_37_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 54, .negSucc 135, .ofNat 231, .negSucc 222, .negSucc 46, .ofNat 601, .negSucc 1131, .ofNat 1145, .negSucc 544, .ofNat 144, .negSucc 1231, .ofNat 4284, .negSucc 8246, .ofNat 11682, .negSucc 14694, .ofNat 18815, .negSucc 23929, .ofNat 25804, .negSucc 18689, .ofNat 1990, .ofNat 16401, .negSucc 25404, .ofNat 20313, .negSucc 6582, .negSucc 5816, .ofNat 10850, .negSucc 9305, .ofNat 5371, .negSucc 2226, .ofNat 662, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 33, .negSucc 24, .negSucc 150, .ofNat 708, .negSucc 1678, .ofNat 2527, .negSucc 2082, .negSucc 730, .ofNat 5822, .negSucc 11747, .ofNat 17046, .negSucc 21671, .ofNat 26584, .negSucc 31733, .ofNat 34927, .negSucc 32697, .ofNat 21651, .ofNat 721, .negSucc 34119, .ofNat 72178, .negSucc 102229, .ofNat 111863, .negSucc 97973, .ofNat 69262, .negSucc 39386, .ofNat 17800, .negSucc 6254, .ofNat 1649, .negSucc 306, .ofNat 36, .negSucc 1]
noncomputable def poly10_37_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 22, .ofNat 95, .negSucc 256, .ofNat 478, .negSucc 553, .ofNat 112, .ofNat 1153, .negSucc 3081, .ofNat 4898, .negSucc 5648, .ofNat 5051, .negSucc 3845, .ofNat 2996, .negSucc 2284, .negSucc 45, .ofNat 5860, .negSucc 15284, .ofNat 26528, .negSucc 37189, .ofNat 44882, .negSucc 46493, .ofNat 38583, .negSucc 20568, .negSucc 2290, .ofNat 20825, .negSucc 28254, .ofNat 24773, .negSucc 16019, .ofNat 7869, .negSucc 2922, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 32, .ofNat 145, .negSucc 419, .ofNat 853, .negSucc 1151, .ofNat 631, .ofNat 1511, .negSucc 5432, .ofNat 9929, .negSucc 12636, .ofNat 11590, .negSucc 7047, .ofNat 1532, .ofNat 2863, .negSucc 7515, .ofNat 16438, .negSucc 30677, .ofNat 43892, .negSucc 46281, .ofNat 34961, .negSucc 18956, .ofNat 11318, .negSucc 16331, .ofNat 26359, .negSucc 30886, .ofNat 26353, .negSucc 16874, .ofNat 8207, .negSucc 3011, .ofNat 813, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 56, .ofNat 63, .ofNat 40, .negSucc 303, .ofNat 595, .negSucc 548, .negSucc 99, .ofNat 967, .negSucc 969, .negSucc 550, .ofNat 2304, .negSucc 1299, .negSucc 3888, .ofNat 9590, .negSucc 8478, .negSucc 2805, .ofNat 17138, .negSucc 20541, .ofNat 4707, .ofNat 24410, .negSucc 51495, .ofNat 64680, .negSucc 62706, .ofNat 51575, .negSucc 37607, .ofNat 24427, .negSucc 13766, .ofNat 6462, .negSucc 2413, .ofNat 682, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 64, .ofNat 94, .negSucc 34, .negSucc 177, .ofNat 410, .negSucc 129, .negSucc 1485, .ofNat 4997, .negSucc 9948, .ofNat 14594, .negSucc 16622, .ofNat 14902, .negSucc 11188, .ofNat 9873, .negSucc 14396, .ofNat 22432, .negSucc 25332, .ofNat 15126, .ofNat 6352, .negSucc 26667, .ofNat 33197, .negSucc 24254, .ofNat 9084, .ofNat 1976, .negSucc 5465, .ofNat 4179, .negSucc 1973, .ofNat 629, .negSucc 132, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 29, .negSucc 84, .ofNat 192, .negSucc 335, .ofNat 428, .negSucc 272, .negSucc 362, .ofNat 1557, .negSucc 3013, .ofNat 4143, .negSucc 4604, .ofNat 5009, .negSucc 6884, .ofNat 11365, .negSucc 17295, .ofNat 20737, .negSucc 17274, .ofNat 6014, .ofNat 8522, .negSucc 19547, .ofNat 24135, .negSucc 25790, .ofNat 29939, .negSucc 37145, .ofNat 42160, .negSucc 39732, .ofNat 30051, .negSucc 18006, .ofNat 8448, .negSucc 3043, .ofNat 815, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 18, .negSucc 23, .negSucc 27, .ofNat 224, .negSucc 588, .ofNat 949, .negSucc 945, .ofNat 378, .ofNat 440, .negSucc 952, .ofNat 1412, .negSucc 3566, .ofNat 9739, .negSucc 20755, .ofNat 34930, .negSucc 49188, .ofNat 60655, .negSucc 66359, .ofNat 61908, .negSucc 42644, .ofNat 8531, .ofNat 31796, .negSucc 63720, .ofNat 75709, .negSucc 66912, .ofNat 46411, .negSucc 25587, .ofNat 11153, .negSucc 3769, .ofNat 954, .negSucc 169, .ofNat 19, .negSucc 0]
noncomputable def poly10_37_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 8, .ofNat 26, .negSucc 189, .ofNat 592, .negSucc 1166, .ofNat 1439, .negSucc 552, .negSucc 2123, .ofNat 6143, .negSucc 9809, .ofNat 11423, .negSucc 11087, .ofNat 11065, .negSucc 13505, .ofNat 17240, .negSucc 16905, .ofNat 6000, .ofNat 18198, .negSucc 51543, .ofNat 83921, .negSucc 103524, .ofNat 102462, .negSucc 81066, .ofNat 48269, .negSucc 16900, .negSucc 3434, .ofNat 10773, .negSucc 9483, .ofNat 5442, .negSucc 2239, .ofNat 663, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s31 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 15, .ofNat 67, .negSucc 174, .ofNat 282, .negSucc 165, .negSucc 478, .ofNat 1672, .negSucc 2737, .ofNat 2560, .negSucc 769, .negSucc 1199, .ofNat 1142, .ofNat 664, .ofNat 619, .negSucc 10813, .ofNat 28480, .negSucc 40880, .ofNat 32818, .negSucc 3670, .negSucc 25505, .ofNat 27098, .ofNat 7554, .negSucc 58520, .ofNat 94261, .negSucc 97395, .ofNat 74265, .negSucc 43537, .ofNat 19780, .negSucc 6884, .ofNat 1782, .negSucc 323, .ofNat 37, .negSucc 1]
noncomputable def poly10_37_s32 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 15, .ofNat 70, .negSucc 205, .ofNat 439, .negSucc 670, .ofNat 629, .ofNat 72, .negSucc 1683, .ofNat 4031, .negSucc 6407, .ofNat 7894, .negSucc 8024, .ofNat 7423, .negSucc 7670, .ofNat 10025, .negSucc 13659, .ofNat 15221, .negSucc 10866, .negSucc 325, .ofNat 14682, .negSucc 26220, .ofNat 31534, .negSucc 32540, .ofNat 33815, .negSucc 37093, .ofNat 39289, .negSucc 36247, .ofNat 27529, .negSucc 16748, .ofNat 8008, .negSucc 2939, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s33 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 13, .ofNat 47, .negSucc 73, .negSucc 53, .ofNat 639, .negSucc 1893, .ofNat 3379, .negSucc 3585, .ofNat 540, .ofNat 6430, .negSucc 15215, .ofNat 21956, .negSucc 24701, .ofNat 26376, .negSucc 32795, .ofNat 45747, .negSucc 56957, .ofNat 50051, .negSucc 11416, .negSucc 57567, .ofNat 137314, .negSucc 199594, .ofNat 223372, .negSucc 205443, .ofNat 159327, .negSucc 105186, .ofNat 59111, .negSucc 28046, .ofNat 11052, .negSucc 3520, .ofNat 870, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly10_37_s34 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 25, .ofNat 120, .negSucc 367, .ofNat 807, .negSucc 1252, .ofNat 1165, .ofNat 216, .negSucc 3349, .ofNat 7826, .negSucc 12275, .ofNat 15039, .negSucc 15195, .ofNat 13257, .negSucc 10870, .ofNat 9471, .negSucc 8683, .ofNat 6069, .ofNat 1057, .negSucc 13073, .ofNat 27182, .negSucc 39053, .ofNat 45606, .negSucc 46689, .ofNat 44441, .negSucc 40917, .ofNat 36366, .negSucc 29891, .ofNat 21522, .negSucc 12968, .ofNat 6310, .negSucc 2395, .ofNat 681, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly10_37_s35 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 36, .ofNat 180, .negSucc 579, .ofNat 1337, .negSucc 2202, .ofNat 2283, .negSucc 175, .negSucc 5159, .ofNat 13287, .negSucc 21938, .ofNat 28052, .negSucc 29511, .ofNat 26262, .negSucc 19904, .ofNat 12117, .negSucc 3153, .negSucc 8058, .ofNat 22133, .negSucc 37745, .ofNat 52430, .negSucc 64386, .ofNat 72511, .negSucc 74910, .ofNat 69216, .negSucc 55367, .ofNat 37267, .negSucc 20612, .ofNat 9159, .negSucc 3181, .ofNat 832, .negSucc 153, .ofNat 18, .negSucc 0]

noncomputable def poly10_37 : ℕ → List ℤ
  | 0 => poly10_37_s0
  | 1 => poly10_37_s1
  | 2 => poly10_37_s2
  | 3 => poly10_37_s3
  | 4 => poly10_37_s4
  | 5 => poly10_37_s5
  | 6 => poly10_37_s6
  | 7 => poly10_37_s7
  | 8 => poly10_37_s8
  | 9 => poly10_37_s9
  | 10 => poly10_37_s10
  | 11 => poly10_37_s11
  | 12 => poly10_37_s12
  | 13 => poly10_37_s13
  | 14 => poly10_37_s14
  | 15 => poly10_37_s15
  | 16 => poly10_37_s16
  | 17 => poly10_37_s17
  | 18 => poly10_37_s18
  | 19 => poly10_37_s19
  | 20 => poly10_37_s20
  | 21 => poly10_37_s21
  | 22 => poly10_37_s22
  | 23 => poly10_37_s23
  | 24 => poly10_37_s24
  | 25 => poly10_37_s25
  | 26 => poly10_37_s26
  | 27 => poly10_37_s27
  | 28 => poly10_37_s28
  | 29 => poly10_37_s29
  | 30 => poly10_37_s30
  | 31 => poly10_37_s31
  | 32 => poly10_37_s32
  | 33 => poly10_37_s33
  | 34 => poly10_37_s34
  | 35 => poly10_37_s35
  | 36 => []
  | 37 => polyD10_37
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit10_37 : OrbitCert where
  a := 10
  b := 37
  k := 0
  n := 36
  node := node10_37
  win := winIdx10_37
  lose := loseIdx10_37
  dist := dist10_37
  poly := poly10_37
  polyD := polyD10_37

theorem orbit10_37_graph : orbit10_37.checkGraph = true := by
  decide +kernel

theorem orbit10_37_harmonic_part1 :
    (List.range' 0 20).all orbit10_37.harmonicAt = true := by
  decide +kernel

theorem orbit10_37_harmonic_part2 :
    (List.range' 20 16).all orbit10_37.harmonicAt = true := by
  decide +kernel

theorem orbit10_37_harmonic : ∀ i < orbit10_37.n, orbit10_37.harmonicAt i = true := by
  intro i hi
  have hn : orbit10_37.n = 36 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 36)) with h | h
  · exact range'_all_apply orbit10_37_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit10_37_harmonic_part2 (by omega) (by omega)

theorem orbit10_37_excess :
    zpolyEq (orbit10_37.excessPoly 17 26 8)
      (zpolyShift 3 (zpolyMulOneSub2W polyR10_37)) = true := by
  decide +kernel

theorem polyR10_37_bern : bernCert polyR10_37 bernR10_37 = true := by
  decide +kernel

theorem polyD10_37_bern : bernCert polyD10_37 bernD10_37 = true := by
  decide +kernel

theorem polyR10_37_quarter : homogQuarter polyR10_37 = (4345353754252075188, 33) := by
  decide +kernel

theorem polyD10_37_quarter : homogQuarter polyD10_37 = (3344576153337456951004, 37) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{10/37} ⊆ S_{10/37}`: the cap is obstructed. -/
theorem coarseGrid_subset_10_37 :
    CoarseGrid 37 ⊆ ReachableOneSubL ((10 : ℝ) / 37) := by
  have hmem : (10, 37) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (10, 37) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 10/37`. -/
theorem no_schweinsberg_10_37 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((10 : ℝ) / 37) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 10) (b := 37)
    (by omega) (by omega) coarseGrid_subset_10_37

theorem fortune_10_37_mem :
    ((18 : ℝ) / 37) ∈ Set.Ioo ((10 : ℝ) / 37) (1 - ((10 : ℝ) / 37)) := by
  constructor <;> norm_num

theorem stake_10_37_lt_boldStake :
    ((9 : ℝ) / 37) < boldStake ((10 : ℝ) / 37) ((18 : ℝ) / 37) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_10_37 :
    IsValidStake ((10 : ℝ) / 37) ((18 : ℝ) / 37) ((9 : ℝ) / 37) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR10_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR10_37 w :=
  zpolyEval_pos_of_bernCert polyR10_37_bern hw

lemma polyD10_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD10_37 w :=
  zpolyEval_pos_of_bernCert polyD10_37_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 10/37` at
`(18/37, 9/37)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_10_37_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 37) w Q) :
    bellmanExcess w Q ((18 : ℝ) / 37) ((9 : ℝ) / 37) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR10_37 w / zpolyEval polyD10_37 w :=
  orbit10_37.excess_eq orbit10_37_graph orbit10_37_harmonic
    (ix := 17) (ip := 26) (im := 8) (by decide) (by decide) (by decide)
    orbit10_37_excess
    (by rw [show orbit10_37.a = 10 from rfl, show orbit10_37.b = 37 from rfl]; norm_num)
    (by rw [show orbit10_37.node 17 = 18 from rfl, show orbit10_37.M = 37 from rfl]; norm_num)
    (by rw [show orbit10_37.node 26 = 27 from rfl, show orbit10_37.M = 37 from rfl]; norm_num)
    (by rw [show orbit10_37.node 8 = 9 from rfl, show orbit10_37.M = 37 from rfl]; norm_num)
    hw (polyD10_37_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_10_37_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((10 : ℝ) / 37) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((18 : ℝ) / 37) ((9 : ℝ) / 37) =
      8796262660429302 / 3385198535766656833 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_10_37_eq_rat hw hQ, zpolyEval_quarter polyR10_37_quarter,
    zpolyEval_quarter polyD10_37_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `9/37` strictly beats bold play at `18/37`. -/
theorem bellmanExcess_10_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 37) w Q) :
    0 < bellmanExcess w Q ((18 : ℝ) / 37) ((9 : ℝ) / 37) := by
  rw [bellmanExcess_10_37_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR10_37_pos hw
  have hD_pos := polyD10_37_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (10/37) w` has strictly positive
one-step Bellman excess at `(18/37, 9/37)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_10_37_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((10 : ℝ) / 37) w) ((18 : ℝ) / 37) ((9 : ℝ) / 37) :=
  bellmanExcess_10_37_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 10/37` (used in `Sturm50`). -/
theorem witness_10_37 :
    ∃ x s : ℝ, x ∈ DyadicOver 37 ∧ s ∈ DyadicOver 37 ∧
      0 < s ∧ s < boldStake ((10 : ℝ) / 37) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 37) w) x s :=
  ⟨((18 : ℝ) / 37), ((9 : ℝ) / 37),
    ⟨0, 18, by push_cast; norm_num⟩,
    ⟨0, 9, by push_cast; norm_num⟩,
    by norm_num, stake_10_37_lt_boldStake, fun _ hw => boldValue_10_37_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 10/37` (used in `Sturm50`). -/
theorem valid_witness_10_37 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((10 : ℝ) / 37) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 37) w) x s :=
  ⟨((18 : ℝ) / 37), ⟨by norm_num, by norm_num⟩, ((9 : ℝ) / 37), isValidStake_10_37,
    fun _ hw => boldValue_10_37_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

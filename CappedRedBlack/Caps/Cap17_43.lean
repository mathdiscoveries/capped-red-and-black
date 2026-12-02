module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 17/43`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 161/344` and stake `s = 135/344` (bold stake `17/43`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 53 states `node i / 344`
(`344 = 2^3 · 43`). Each state's bold value is `poly i / D` with `D` of degree
42; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 41. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node17_43 : ℕ → ℕ
  | 0 => 8
  | 1 => 16
  | 2 => 20
  | 3 => 24
  | 4 => 25
  | 5 => 26
  | 6 => 32
  | 7 => 40
  | 8 => 48
  | 9 => 50
  | 10 => 52
  | 11 => 56
  | 12 => 64
  | 13 => 72
  | 14 => 80
  | 15 => 88
  | 16 => 96
  | 17 => 100
  | 18 => 104
  | 19 => 112
  | 20 => 120
  | 21 => 128
  | 22 => 136
  | 23 => 144
  | 24 => 152
  | 25 => 156
  | 26 => 160
  | 27 => 161
  | 28 => 168
  | 29 => 176
  | 30 => 184
  | 31 => 192
  | 32 => 200
  | 33 => 208
  | 34 => 216
  | 35 => 224
  | 36 => 232
  | 37 => 240
  | 38 => 248
  | 39 => 250
  | 40 => 256
  | 41 => 264
  | 42 => 272
  | 43 => 280
  | 44 => 288
  | 45 => 292
  | 46 => 296
  | 47 => 297
  | 48 => 304
  | 49 => 312
  | 50 => 320
  | 51 => 328
  | 52 => 336
  | 53 => 0
  | 54 => 344
  | _ => 0

noncomputable def winIdx17_43 : ℕ → ℕ
  | 0 => 1
  | 1 => 6
  | 2 => 7
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 17
  | 10 => 18
  | 11 => 19
  | 12 => 21
  | 13 => 23
  | 14 => 26
  | 15 => 29
  | 16 => 31
  | 17 => 32
  | 18 => 33
  | 19 => 35
  | 20 => 37
  | 21 => 40
  | 22 => 42
  | 23 => 43
  | 24 => 44
  | 25 => 45
  | 26 => 46
  | 27 => 47
  | 28 => 48
  | 29 => 49
  | 30 => 50
  | 31 => 51
  | 32 => 52
  | 33 => 54
  | 34 => 54
  | 35 => 54
  | 36 => 54
  | 37 => 54
  | 38 => 54
  | 39 => 54
  | 40 => 54
  | 41 => 54
  | 42 => 54
  | 43 => 54
  | 44 => 54
  | 45 => 54
  | 46 => 54
  | 47 => 54
  | 48 => 54
  | 49 => 54
  | 50 => 54
  | 51 => 54
  | 52 => 54
  | _ => 53

noncomputable def loseIdx17_43 : ℕ → ℕ
  | 0 => 53
  | 1 => 53
  | 2 => 53
  | 3 => 53
  | 4 => 53
  | 5 => 53
  | 6 => 53
  | 7 => 53
  | 8 => 53
  | 9 => 53
  | 10 => 53
  | 11 => 53
  | 12 => 53
  | 13 => 53
  | 14 => 53
  | 15 => 53
  | 16 => 53
  | 17 => 53
  | 18 => 53
  | 19 => 53
  | 20 => 53
  | 21 => 53
  | 22 => 53
  | 23 => 0
  | 24 => 1
  | 25 => 2
  | 26 => 3
  | 27 => 4
  | 28 => 6
  | 29 => 7
  | 30 => 8
  | 31 => 11
  | 32 => 12
  | 33 => 13
  | 34 => 15
  | 35 => 18
  | 36 => 20
  | 37 => 22
  | 38 => 24
  | 39 => 25
  | 40 => 28
  | 41 => 30
  | 42 => 32
  | 43 => 34
  | 44 => 36
  | 45 => 37
  | 46 => 38
  | 47 => 39
  | 48 => 41
  | 49 => 43
  | 50 => 46
  | 51 => 49
  | 52 => 51
  | _ => 53

noncomputable def dist17_43 : ℕ → ℕ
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
  | 51 => 1
  | 52 => 1
  | _ => 0

/-- Common denominator `D` (degree 42) of every orbit value. -/
noncomputable def polyD17_43 : List ℤ := [.ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 5, .ofNat 15, .negSucc 13, .negSucc 26, .ofNat 115, .negSucc 140, .negSucc 168, .ofNat 1113, .negSucc 2732, .ofNat 4617, .negSucc 5844, .ofNat 5017, .negSucc 604, .negSucc 8028, .ofNat 19538, .negSucc 31013, .ofNat 40506, .negSucc 49558, .ofNat 63202, .negSucc 88087, .ofNat 131636, .negSucc 201272, .ofNat 298703, .negSucc 409506, .ofNat 499633, .negSucc 529923, .ofNat 481882, .negSucc 372282, .ofNat 242404, .negSucc 131801, .ofNat 59110, .negSucc 21488, .ofNat 6175, .negSucc 1349, .ofNat 211, .negSucc 20, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 41). -/
noncomputable def polyR17_43 : List ℤ := [.ofNat 1, .negSucc 7, .ofNat 32, .negSucc 85, .ofNat 170, .negSucc 257, .ofNat 314, .negSucc 310, .ofNat 170, .ofNat 396, .negSucc 1962, .ofNat 5152, .negSucc 10036, .ofNat 15575, .negSucc 19464, .ofNat 18416, .negSucc 8980, .negSucc 10140, .ofNat 34922, .negSucc 56211, .ofNat 66774, .negSucc 70407, .ofNat 83503, .negSucc 127554, .ofNat 222354, .negSucc 385186, .ofNat 625493, .negSucc 924191, .ofNat 1212916, .negSucc 1387762, .ofNat 1366765, .negSucc 1148757, .ofNat 818312, .negSucc 490502, .ofNat 245177, .negSucc 100947, .ofNat 33649, .negSucc 8854, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]

noncomputable def bernR17_43 : List ℕ := [7457515713, 468522092718, 13037391629876, 222943414329432, 2685277509873072, 24545508748750496, 178415262959316608, 1064565041147458688, 5334846046506862848, 22840845400201345024, 84657926604274548736, 274468712958707410944, 784850607172979707904, 1992762078131375636480, 4517068196777058729984, 9181350612414227972096, 16794006808779238998016, 27722819090570982719488, 41392544603173140824064, 55992917832888061788160, 68702687265163493507072, 76513793303616606437376, 77361786706398747295744, 70995470867221931098112, 59094382762756851892224, 44560983613093051367424, 30388495948186539524096, 18698614967456248102912, 10350669847537309974528, 5135295413765881724928, 2272905349281349632000, 892298056639621103616, 308483941859369943040, 93076103832004460544, 24230181643902517248, 5362247633760944128, 989071869518807040, 147950559511445504, 17243091102597120, 1468947534708736, 81363860455424, 2199023255552]

noncomputable def bernD17_43 : List ℕ := [4126382542659, 173308066791678, 3553349909475484, 47392253199568720, 462282692800702160, 3515453471969457632, 21694798026671687296, 111672552275691903744, 489071245104491689472, 1849761955474365045248, 6112162972046701570048, 17806276116817497677824, 46071020254535830466560, 106495388801065647316992, 220990587577431501586432, 413293330472251011858432, 698813863137571346055168, 1070984435461802857857024, 1490671427948096962691072, 1887125528600991823822848, 2175131318190569473179648, 2284003595302545192386560, 2185332754639474074320896, 1904825255265837680427008, 1511606908392710466437120, 1090970990723663942123520, 715031816963317632598016, 424724184273057805762560, 228059559426713188302848, 110347542481236966506496, 47922427475137927315456, 18589825359637811036160, 6403108560045516783616, 1944009858920807923712, 515495487245350076416, 118016648155855060992, 22980586318157840384, 3731218684820062208, 491458332993781760, 50446692993990656, 3785618534432768, 184717953466368, 4398046511104]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly17_43_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 7, .ofNat 14, .negSucc 2, .negSucc 9, .negSucc 56, .ofNat 388, .negSucc 1255, .ofNat 2790, .negSucc 4524, .ofNat 5326, .negSucc 4221, .ofNat 1459, .ofNat 1512, .negSucc 2989, .ofNat 1604, .ofNat 3555, .negSucc 12098, .ofNat 21640, .negSucc 30101, .ofNat 40319, .negSucc 60125, .ofNat 93716, .negSucc 132117, .ofNat 155858, .negSucc 150194, .ofNat 117554, .negSucc 74477, .ofNat 37945, .negSucc 15350, .ofNat 4827, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 7, .ofNat 14, .negSucc 2, .negSucc 9, .negSucc 56, .ofNat 388, .negSucc 1255, .ofNat 2790, .negSucc 4524, .ofNat 5326, .negSucc 4221, .ofNat 1459, .ofNat 1512, .negSucc 2989, .ofNat 1604, .ofNat 3555, .negSucc 12098, .ofNat 21640, .negSucc 30101, .ofNat 40319, .negSucc 60125, .ofNat 93716, .negSucc 132117, .ofNat 155858, .negSucc 150194, .ofNat 117554, .negSucc 74477, .ofNat 37945, .negSucc 15350, .ofNat 4827, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 5, .ofNat 8, .ofNat 1, .negSucc 33, .ofNat 112, .negSucc 253, .ofNat 447, .negSucc 668, .ofNat 897, .negSucc 923, .ofNat 133, .ofNat 2239, .negSucc 6269, .ofNat 10852, .negSucc 14380, .ofNat 16198, .negSucc 17498, .ofNat 21386, .negSucc 32923, .ofNat 58671, .negSucc 102595, .ofNat 157725, .negSucc 201208, .ofNat 203671, .negSucc 151295, .ofNat 61506, .ofNat 25906, .negSucc 76535, .ofNat 82669, .negSucc 60911, .ofNat 33727, .negSucc 14343, .ofNat 4654, .negSucc 1119, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 4, .ofNat 3, .negSucc 4, .ofNat 18, .negSucc 32, .ofNat 23, .ofNat 29, .negSucc 79, .negSucc 42, .ofNat 636, .negSucc 1922, .ofNat 3770, .negSucc 5650, .ofNat 7064, .negSucc 8060, .ofNat 9451, .negSucc 12874, .ofNat 21012, .negSucc 36677, .ofNat 59219, .negSucc 80677, .ofNat 88062, .negSucc 72754, .ofNat 37974, .ofNat 4002, .negSucc 40558, .ofNat 63733, .negSucc 70193, .ofNat 61233, .negSucc 43111, .ofNat 24340, .negSucc 10845, .ofNat 3725, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_43_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 9, .negSucc 5, .ofNat 7, .negSucc 16, .ofNat 21, .ofNat 34, .negSucc 220, .ofNat 542, .negSucc 893, .ofNat 1201, .negSucc 1502, .ofNat 1800, .negSucc 1936, .ofNat 1823, .negSucc 1549, .ofNat 909, .ofNat 1013, .negSucc 4890, .ofNat 9446, .negSucc 11866, .ofNat 11623, .negSucc 13521, .ofNat 24874, .negSucc 49109, .ofNat 83661, .negSucc 123307, .ofNat 161844, .negSucc 189683, .ofNat 194890, .negSucc 171546, .ofNat 126904, .negSucc 77688, .ofNat 38779, .negSucc 15504, .ofNat 4845, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 3, .ofNat 7, .negSucc 2, .negSucc 5, .negSucc 11, .ofNat 89, .negSucc 187, .ofNat 218, .negSucc 214, .ofNat 587, .negSucc 2283, .ofNat 6711, .negSucc 14820, .ofNat 25257, .negSucc 33350, .ofNat 33355, .negSucc 23129, .ofNat 7391, .ofNat 2984, .ofNat 5280, .negSucc 42431, .ofNat 109360, .negSucc 192875, .ofNat 267412, .negSucc 305627, .ofNat 293197, .negSucc 237320, .ofNat 161772, .negSucc 92222, .ofNat 43453, .negSucc 16625, .ofNat 5034, .negSucc 1159, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 7, .ofNat 14, .negSucc 2, .negSucc 9, .negSucc 56, .ofNat 388, .negSucc 1255, .ofNat 2790, .negSucc 4524, .ofNat 5326, .negSucc 4221, .ofNat 1459, .ofNat 1512, .negSucc 2989, .ofNat 1604, .ofNat 3555, .negSucc 12098, .ofNat 21640, .negSucc 30101, .ofNat 40319, .negSucc 60125, .ofNat 93716, .negSucc 132117, .ofNat 155858, .negSucc 150194, .ofNat 117554, .negSucc 74477, .ofNat 37945, .negSucc 15350, .ofNat 4827, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 5, .ofNat 8, .ofNat 1, .negSucc 33, .ofNat 112, .negSucc 253, .ofNat 447, .negSucc 668, .ofNat 897, .negSucc 923, .ofNat 133, .ofNat 2239, .negSucc 6269, .ofNat 10852, .negSucc 14380, .ofNat 16198, .negSucc 17498, .ofNat 21386, .negSucc 32923, .ofNat 58671, .negSucc 102595, .ofNat 157725, .negSucc 201208, .ofNat 203671, .negSucc 151295, .ofNat 61506, .ofNat 25906, .negSucc 76535, .ofNat 82669, .negSucc 60911, .ofNat 33727, .negSucc 14343, .ofNat 4654, .negSucc 1119, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 4, .ofNat 3, .negSucc 4, .ofNat 18, .negSucc 32, .ofNat 23, .ofNat 29, .negSucc 79, .negSucc 42, .ofNat 636, .negSucc 1922, .ofNat 3770, .negSucc 5650, .ofNat 7064, .negSucc 8060, .ofNat 9451, .negSucc 12874, .ofNat 21012, .negSucc 36677, .ofNat 59219, .negSucc 80677, .ofNat 88062, .negSucc 72754, .ofNat 37974, .ofNat 4002, .negSucc 40558, .ofNat 63733, .negSucc 70193, .ofNat 61233, .negSucc 43111, .ofNat 24340, .negSucc 10845, .ofNat 3725, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_43_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 9, .negSucc 5, .ofNat 7, .negSucc 16, .ofNat 21, .ofNat 34, .negSucc 220, .ofNat 542, .negSucc 893, .ofNat 1201, .negSucc 1502, .ofNat 1800, .negSucc 1936, .ofNat 1823, .negSucc 1549, .ofNat 909, .ofNat 1013, .negSucc 4890, .ofNat 9446, .negSucc 11866, .ofNat 11623, .negSucc 13521, .ofNat 24874, .negSucc 49109, .ofNat 83661, .negSucc 123307, .ofNat 161844, .negSucc 189683, .ofNat 194890, .negSucc 171546, .ofNat 126904, .negSucc 77688, .ofNat 38779, .negSucc 15504, .ofNat 4845, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 3, .ofNat 7, .negSucc 2, .negSucc 5, .negSucc 11, .ofNat 89, .negSucc 187, .ofNat 218, .negSucc 214, .ofNat 587, .negSucc 2283, .ofNat 6711, .negSucc 14820, .ofNat 25257, .negSucc 33350, .ofNat 33355, .negSucc 23129, .ofNat 7391, .ofNat 2984, .ofNat 5280, .negSucc 42431, .ofNat 109360, .negSucc 192875, .ofNat 267412, .negSucc 305627, .ofNat 293197, .negSucc 237320, .ofNat 161772, .negSucc 92222, .ofNat 43453, .negSucc 16625, .ofNat 5034, .negSucc 1159, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 10, .ofNat 26, .negSucc 23, .negSucc 29, .ofNat 109, .negSucc 39, .negSucc 445, .ofNat 1519, .negSucc 3165, .ofNat 5419, .negSucc 8715, .ofNat 14012, .negSucc 22136, .ofNat 32049, .negSucc 39069, .ofNat 35692, .negSucc 15978, .negSucc 19037, .ofNat 58795, .negSucc 85791, .ofNat 83924, .negSucc 49480, .negSucc 3532, .ofNat 50781, .negSucc 73406, .ofNat 68901, .negSucc 48635, .ofNat 26810, .negSucc 11590, .ofNat 3874, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly17_43_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 7, .ofNat 14, .negSucc 2, .negSucc 9, .negSucc 56, .ofNat 388, .negSucc 1255, .ofNat 2790, .negSucc 4524, .ofNat 5326, .negSucc 4221, .ofNat 1459, .ofNat 1512, .negSucc 2989, .ofNat 1604, .ofNat 3555, .negSucc 12098, .ofNat 21640, .negSucc 30101, .ofNat 40319, .negSucc 60125, .ofNat 93716, .negSucc 132117, .ofNat 155858, .negSucc 150194, .ofNat 117554, .negSucc 74477, .ofNat 37945, .negSucc 15350, .ofNat 4827, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 3, .ofNat 9, .negSucc 8, .negSucc 0, .ofNat 14, .negSucc 11, .negSucc 58, .ofNat 328, .negSucc 999, .ofNat 2320, .negSucc 4580, .ofNat 7975, .negSucc 11862, .ofNat 13999, .negSucc 11322, .ofNat 2494, .ofNat 10378, .negSucc 22736, .ofNat 29806, .negSucc 28115, .ofNat 17540, .negSucc 4735, .ofNat 3661, .negSucc 27629, .ofNat 76249, .negSucc 130186, .ofNat 162416, .negSucc 157693, .ofNat 122366, .negSucc 76584, .ofNat 38591, .negSucc 15484, .ofNat 4844, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 5, .ofNat 8, .ofNat 1, .negSucc 33, .ofNat 112, .negSucc 253, .ofNat 447, .negSucc 668, .ofNat 897, .negSucc 923, .ofNat 133, .ofNat 2239, .negSucc 6269, .ofNat 10852, .negSucc 14380, .ofNat 16198, .negSucc 17498, .ofNat 21386, .negSucc 32923, .ofNat 58671, .negSucc 102595, .ofNat 157725, .negSucc 201208, .ofNat 203671, .negSucc 151295, .ofNat 61506, .ofNat 25906, .negSucc 76535, .ofNat 82669, .negSucc 60911, .ofNat 33727, .negSucc 14343, .ofNat 4654, .negSucc 1119, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 3, .ofNat 4, .negSucc 2, .negSucc 0, .negSucc 0, .ofNat 77, .negSucc 400, .ofNat 1193, .negSucc 2544, .ofNat 4225, .negSucc 5519, .ofNat 5190, .negSucc 1753, .negSucc 5657, .ofNat 16216, .negSucc 27249, .ofNat 36062, .negSucc 42718, .ofNat 51318, .negSucc 69082, .ofNat 105297, .negSucc 169733, .ofNat 266111, .negSucc 380751, .ofNat 478352, .negSucc 516986, .ofNat 475574, .negSucc 369886, .ofNat 241723, .negSucc 131665, .ofNat 59093, .negSucc 21487, .ofNat 6175, .negSucc 1349, .ofNat 211, .negSucc 20, .ofNat 1]
noncomputable def poly17_43_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 4, .ofNat 3, .negSucc 4, .ofNat 18, .negSucc 32, .ofNat 23, .ofNat 29, .negSucc 79, .negSucc 42, .ofNat 636, .negSucc 1922, .ofNat 3770, .negSucc 5650, .ofNat 7064, .negSucc 8060, .ofNat 9451, .negSucc 12874, .ofNat 21012, .negSucc 36677, .ofNat 59219, .negSucc 80677, .ofNat 88062, .negSucc 72754, .ofNat 37974, .ofNat 4002, .negSucc 40558, .ofNat 63733, .negSucc 70193, .ofNat 61233, .negSucc 43111, .ofNat 24340, .negSucc 10845, .ofNat 3725, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_43_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 9, .negSucc 5, .ofNat 7, .negSucc 16, .ofNat 21, .ofNat 34, .negSucc 220, .ofNat 542, .negSucc 893, .ofNat 1201, .negSucc 1502, .ofNat 1800, .negSucc 1936, .ofNat 1823, .negSucc 1549, .ofNat 909, .ofNat 1013, .negSucc 4890, .ofNat 9446, .negSucc 11866, .ofNat 11623, .negSucc 13521, .ofNat 24874, .negSucc 49109, .ofNat 83661, .negSucc 123307, .ofNat 161844, .negSucc 189683, .ofNat 194890, .negSucc 171546, .ofNat 126904, .negSucc 77688, .ofNat 38779, .negSucc 15504, .ofNat 4845, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 3, .ofNat 7, .negSucc 2, .negSucc 5, .negSucc 11, .ofNat 89, .negSucc 187, .ofNat 218, .negSucc 214, .ofNat 587, .negSucc 2283, .ofNat 6711, .negSucc 14820, .ofNat 25257, .negSucc 33350, .ofNat 33355, .negSucc 23129, .ofNat 7391, .ofNat 2984, .ofNat 5280, .negSucc 42431, .ofNat 109360, .negSucc 192875, .ofNat 267412, .negSucc 305627, .ofNat 293197, .negSucc 237320, .ofNat 161772, .negSucc 92222, .ofNat 43453, .negSucc 16625, .ofNat 5034, .negSucc 1159, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 10, .ofNat 26, .negSucc 23, .negSucc 29, .ofNat 109, .negSucc 39, .negSucc 445, .ofNat 1519, .negSucc 3165, .ofNat 5419, .negSucc 8715, .ofNat 14012, .negSucc 22136, .ofNat 32049, .negSucc 39069, .ofNat 35692, .negSucc 15978, .negSucc 19037, .ofNat 58795, .negSucc 85791, .ofNat 83924, .negSucc 49480, .negSucc 3532, .ofNat 50781, .negSucc 73406, .ofNat 68901, .negSucc 48635, .ofNat 26810, .negSucc 11590, .ofNat 3874, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly17_43_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 17, .ofNat 34, .negSucc 34, .ofNat 24, .negSucc 28, .ofNat 69, .negSucc 80, .negSucc 165, .ofNat 1019, .negSucc 2623, .ofNat 4616, .negSucc 6249, .ofNat 6778, .negSucc 5534, .ofNat 2052, .ofNat 3124, .negSucc 7818, .ofNat 9759, .negSucc 9454, .ofNat 10195, .negSucc 13688, .ofNat 17940, .negSucc 23961, .ofNat 43887, .negSucc 93928, .ofNat 172549, .negSucc 249270, .ofNat 283544, .negSucc 257463, .ofNat 188427, .negSucc 111487, .ofNat 53127, .negSucc 20158, .ofNat 5965, .negSucc 1328, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly17_43_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 7, .ofNat 14, .negSucc 2, .negSucc 9, .negSucc 56, .ofNat 388, .negSucc 1255, .ofNat 2790, .negSucc 4524, .ofNat 5326, .negSucc 4221, .ofNat 1459, .ofNat 1512, .negSucc 2989, .ofNat 1604, .ofNat 3555, .negSucc 12098, .ofNat 21640, .negSucc 30101, .ofNat 40319, .negSucc 60125, .ofNat 93716, .negSucc 132117, .ofNat 155858, .negSucc 150194, .ofNat 117554, .negSucc 74477, .ofNat 37945, .negSucc 15350, .ofNat 4827, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 14, .ofNat 20, .negSucc 15, .ofNat 14, .negSucc 29, .ofNat 53, .negSucc 0, .negSucc 281, .ofNat 878, .negSucc 1576, .ofNat 1926, .negSucc 1590, .ofNat 570, .ofNat 880, .negSucc 2084, .ofNat 1644, .ofNat 1854, .negSucc 7924, .ofNat 13634, .negSucc 16676, .ofNat 19193, .negSucc 26068, .ofNat 38057, .negSucc 49691, .ofNat 57652, .negSucc 68501, .ofNat 91734, .negSucc 124354, .ofNat 148105, .negSucc 145349, .ofNat 115445, .negSucc 73831, .ofNat 37811, .negSucc 15333, .ofNat 4826, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 3, .ofNat 9, .negSucc 8, .negSucc 0, .ofNat 14, .negSucc 11, .negSucc 58, .ofNat 328, .negSucc 999, .ofNat 2320, .negSucc 4580, .ofNat 7975, .negSucc 11862, .ofNat 13999, .negSucc 11322, .ofNat 2494, .ofNat 10378, .negSucc 22736, .ofNat 29806, .negSucc 28115, .ofNat 17540, .negSucc 4735, .ofNat 3661, .negSucc 27629, .ofNat 76249, .negSucc 130186, .ofNat 162416, .negSucc 157693, .ofNat 122366, .negSucc 76584, .ofNat 38591, .negSucc 15484, .ofNat 4844, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 8, .negSucc 25, .ofNat 73, .negSucc 140, .ofNat 186, .negSucc 171, .ofNat 104, .negSucc 37, .ofNat 113, .negSucc 570, .ofNat 1613, .negSucc 3010, .ofNat 3712, .negSucc 1960, .negSucc 3780, .ofNat 13726, .negSucc 26469, .ofNat 39684, .negSucc 51093, .ofNat 59580, .negSucc 67020, .ofNat 80687, .negSucc 113443, .ofNat 177384, .negSucc 270588, .ofNat 367180, .negSucc 425446, .ofNat 414422, .negSucc 337096, .ofNat 227833, .negSucc 127125, .ofNat 57989, .negSucc 21299, .ofNat 6155, .negSucc 1348, .ofNat 211, .negSucc 20, .ofNat 1]
noncomputable def poly17_43_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 50, .negSucc 74, .ofNat 67, .negSucc 44, .ofNat 49, .negSucc 30, .negSucc 335, .ofNat 1745, .negSucc 4927, .ofNat 9919, .negSucc 15419, .ofNat 18702, .negSucc 16051, .ofNat 4095, .ofNat 17589, .negSucc 44204, .ofNat 67695, .negSucc 83924, .ofNat 99041, .negSucc 127752, .ofNat 186426, .negSucc 291256, .ofNat 459806, .negSucc 698022, .ofNat 970061, .negSucc 1186293, .ofNat 1245250, .negSucc 1106531, .ofNat 825331, .negSucc 512992, .ofNat 263438, .negSucc 110448, .ofNat 37163, .negSucc 9784, .ofNat 1940, .negSucc 271, .ofNat 24, .negSucc 0]
noncomputable def poly17_43_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 5, .ofNat 8, .ofNat 1, .negSucc 33, .ofNat 112, .negSucc 253, .ofNat 447, .negSucc 668, .ofNat 897, .negSucc 923, .ofNat 133, .ofNat 2239, .negSucc 6269, .ofNat 10852, .negSucc 14380, .ofNat 16198, .negSucc 17498, .ofNat 21386, .negSucc 32923, .ofNat 58671, .negSucc 102595, .ofNat 157725, .negSucc 201208, .ofNat 203671, .negSucc 151295, .ofNat 61506, .ofNat 25906, .negSucc 76535, .ofNat 82669, .negSucc 60911, .ofNat 33727, .negSucc 14343, .ofNat 4654, .negSucc 1119, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 5, .ofNat 13, .negSucc 36, .ofNat 106, .negSucc 219, .ofNat 316, .negSucc 320, .ofNat 204, .ofNat 96, .negSucc 876, .ofNat 2952, .negSucc 7794, .ofNat 17036, .negSucc 30922, .ofNat 46457, .negSucc 56733, .ofNat 52434, .negSucc 25478, .negSucc 25723, .ofNat 92232, .negSucc 157397, .ofNat 209299, .negSucc 255109, .ofNat 325085, .negSucc 465646, .ofNat 732960, .negSucc 1184196, .ofNat 1840967, .negSucc 2622634, .ofNat 3313570, .negSucc 3641165, .ofNat 3441771, .negSucc 2779532, .ofNat 1907198, .negSucc 1104888, .ofNat 535879, .negSucc 215004, .ofNat 70148, .negSucc 18149, .ofNat 3585, .negSucc 507, .ofNat 46, .negSucc 1]
noncomputable def poly17_43_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 7, .ofNat 7, .ofNat 3, .negSucc 0, .negSucc 72, .ofNat 329, .negSucc 899, .ofNat 1775, .negSucc 2608, .ofNat 2886, .negSucc 2448, .ofNat 1743, .negSucc 1361, .ofNat 1493, .negSucc 1919, .ofNat 2240, .negSucc 1829, .ofNat 272, .ofNat 1184, .ofNat 997, .negSucc 9569, .ofNat 20944, .negSucc 23085, .ofNat 1136, .ofNat 52214, .negSucc 128934, .ofNat 206094, .negSucc 255593, .ofNat 258979, .negSucc 218075, .ofNat 153068, .negSucc 89145, .ofNat 42636, .negSucc 16472, .ofNat 5016, .negSucc 1158, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 3, .ofNat 4, .negSucc 2, .negSucc 0, .negSucc 0, .ofNat 77, .negSucc 400, .ofNat 1193, .negSucc 2544, .ofNat 4225, .negSucc 5519, .ofNat 5190, .negSucc 1753, .negSucc 5657, .ofNat 16216, .negSucc 27249, .ofNat 36062, .negSucc 42718, .ofNat 51318, .negSucc 69082, .ofNat 105297, .negSucc 169733, .ofNat 266111, .negSucc 380751, .ofNat 478352, .negSucc 516986, .ofNat 475574, .negSucc 369886, .ofNat 241723, .negSucc 131665, .ofNat 59093, .negSucc 21487, .ofNat 6175, .negSucc 1349, .ofNat 211, .negSucc 20, .ofNat 1]
noncomputable def poly17_43_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .negSucc 3, .ofNat 3, .ofNat 13, .negSucc 58, .ofNat 179, .negSucc 432, .ofNat 817, .negSucc 1243, .ofNat 1622, .negSucc 1809, .ofNat 1421, .ofNat 18, .negSucc 2310, .ofNat 4066, .negSucc 3248, .negSucc 1664, .ofNat 11050, .negSucc 24106, .ofNat 38953, .negSucc 53321, .ofNat 66713, .negSucc 82721, .ofNat 108802, .negSucc 152661, .ofNat 216955, .negSucc 293988, .ofNat 363243, .negSucc 397067, .ofNat 376058, .negSucc 303858, .ofNat 206822, .negSucc 117129, .ofNat 54419, .negSucc 20366, .ofNat 5986, .negSucc 1329, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly17_43_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 4, .ofNat 3, .negSucc 4, .ofNat 18, .negSucc 32, .ofNat 23, .ofNat 29, .negSucc 79, .negSucc 42, .ofNat 636, .negSucc 1922, .ofNat 3770, .negSucc 5650, .ofNat 7064, .negSucc 8060, .ofNat 9451, .negSucc 12874, .ofNat 21012, .negSucc 36677, .ofNat 59219, .negSucc 80677, .ofNat 88062, .negSucc 72754, .ofNat 37974, .ofNat 4002, .negSucc 40558, .ofNat 63733, .negSucc 70193, .ofNat 61233, .negSucc 43111, .ofNat 24340, .negSucc 10845, .ofNat 3725, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_43_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 9, .negSucc 5, .ofNat 7, .negSucc 16, .ofNat 21, .ofNat 34, .negSucc 220, .ofNat 542, .negSucc 893, .ofNat 1201, .negSucc 1502, .ofNat 1800, .negSucc 1936, .ofNat 1823, .negSucc 1549, .ofNat 909, .ofNat 1013, .negSucc 4890, .ofNat 9446, .negSucc 11866, .ofNat 11623, .negSucc 13521, .ofNat 24874, .negSucc 49109, .ofNat 83661, .negSucc 123307, .ofNat 161844, .negSucc 189683, .ofNat 194890, .negSucc 171546, .ofNat 126904, .negSucc 77688, .ofNat 38779, .negSucc 15504, .ofNat 4845, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 3, .ofNat 7, .negSucc 2, .negSucc 5, .negSucc 11, .ofNat 89, .negSucc 187, .ofNat 218, .negSucc 214, .ofNat 587, .negSucc 2283, .ofNat 6711, .negSucc 14820, .ofNat 25257, .negSucc 33350, .ofNat 33355, .negSucc 23129, .ofNat 7391, .ofNat 2984, .ofNat 5280, .negSucc 42431, .ofNat 109360, .negSucc 192875, .ofNat 267412, .negSucc 305627, .ofNat 293197, .negSucc 237320, .ofNat 161772, .negSucc 92222, .ofNat 43453, .negSucc 16625, .ofNat 5034, .negSucc 1159, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 5, .negSucc 5, .ofNat 2, .ofNat 8, .negSucc 11, .negSucc 26, .ofNat 193, .negSucc 618, .ofNat 1425, .negSucc 2624, .ofNat 4037, .negSucc 5127, .ofNat 4865, .negSucc 1926, .negSucc 4508, .ofNat 13845, .negSucc 23927, .ofNat 32298, .negSucc 38274, .ofNat 44478, .negSucc 57198, .ofNat 86292, .negSucc 143394, .ofNat 234572, .negSucc 348159, .ofNat 449597, .negSucc 495705, .ofNat 462637, .negSucc 363578, .ofNat 239327, .negSucc 130984, .ofNat 58957, .negSucc 21470, .ofNat 6174, .negSucc 1349, .ofNat 211, .negSucc 20, .ofNat 1]
noncomputable def poly17_43_s35 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 10, .ofNat 26, .negSucc 23, .negSucc 29, .ofNat 109, .negSucc 39, .negSucc 445, .ofNat 1519, .negSucc 3165, .ofNat 5419, .negSucc 8715, .ofNat 14012, .negSucc 22136, .ofNat 32049, .negSucc 39069, .ofNat 35692, .negSucc 15978, .negSucc 19037, .ofNat 58795, .negSucc 85791, .ofNat 83924, .negSucc 49480, .negSucc 3532, .ofNat 50781, .negSucc 73406, .ofNat 68901, .negSucc 48635, .ofNat 26810, .negSucc 11590, .ofNat 3874, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly17_43_s36 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 21, .ofNat 53, .negSucc 74, .ofNat 74, .negSucc 66, .ofNat 71, .negSucc 34, .negSucc 225, .ofNat 1016, .negSucc 2529, .ofNat 4507, .negSucc 6248, .ofNat 7183, .negSucc 7295, .ofNat 6982, .negSucc 6956, .ofNat 8595, .negSucc 13435, .ofNat 21292, .negSucc 29908, .ofNat 39318, .negSucc 56458, .ofNat 89734, .negSucc 133423, .ofNat 160887, .negSucc 143028, .ofNat 77813, .ofNat 2891, .negSucc 59125, .ofNat 73608, .negSucc 57510, .ofNat 32813, .negSucc 14175, .ofNat 4635, .negSucc 1118, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 17, .ofNat 34, .negSucc 34, .ofNat 24, .negSucc 28, .ofNat 69, .negSucc 80, .negSucc 165, .ofNat 1019, .negSucc 2623, .ofNat 4616, .negSucc 6249, .ofNat 6778, .negSucc 5534, .ofNat 2052, .ofNat 3124, .negSucc 7818, .ofNat 9759, .negSucc 9454, .ofNat 10195, .negSucc 13688, .ofNat 17940, .negSucc 23961, .ofNat 43887, .negSucc 93928, .ofNat 172549, .negSucc 249270, .ofNat 283544, .negSucc 257463, .ofNat 188427, .negSucc 111487, .ofNat 53127, .negSucc 20158, .ofNat 5965, .negSucc 1328, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly17_43_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .negSucc 0, .ofNat 10, .negSucc 32, .ofNat 93, .negSucc 198, .ofNat 313, .negSucc 384, .ofNat 391, .negSucc 282, .negSucc 17, .ofNat 429, .negSucc 548, .negSucc 6, .ofNat 878, .negSucc 655, .negSucc 2424, .ofNat 9478, .negSucc 20657, .ofNat 35140, .negSucc 50271, .ofNat 61115, .negSucc 63398, .ofNat 59620, .negSucc 62494, .ofNat 89555, .negSucc 149269, .ofNat 228262, .negSucc 292993, .ofNat 309945, .negSucc 269636, .ofNat 192647, .negSucc 112554, .ofNat 53313, .negSucc 20178, .ofNat 5966, .negSucc 1328, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly17_43_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 3, .negSucc 18, .ofNat 68, .negSucc 130, .ofNat 157, .negSucc 125, .ofNat 67, .ofNat 35, .negSucc 445, .ofNat 1912, .negSucc 5559, .ofNat 12114, .negSucc 20721, .ofNat 28277, .negSucc 29736, .ofNat 19542, .ofNat 5465, .negSucc 42255, .ofNat 80886, .negSucc 111113, .ofNat 133407, .negSucc 163591, .ofNat 226091, .negSucc 346046, .ofNat 549790, .negSucc 859125, .ofNat 1258577, .negSucc 1656721, .ofNat 1901620, .negSucc 1869899, .ofNat 1559580, .negSucc 1095919, .ofNat 644629, .negSucc 314776, .ofNat 126123, .negSucc 40772, .ofNat 10375, .negSucc 2000, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly17_43_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 7, .ofNat 14, .negSucc 2, .negSucc 9, .negSucc 56, .ofNat 388, .negSucc 1255, .ofNat 2790, .negSucc 4524, .ofNat 5326, .negSucc 4221, .ofNat 1459, .ofNat 1512, .negSucc 2989, .ofNat 1604, .ofNat 3555, .negSucc 12098, .ofNat 21640, .negSucc 30101, .ofNat 40319, .negSucc 60125, .ofNat 93716, .negSucc 132117, .ofNat 155858, .negSucc 150194, .ofNat 117554, .negSucc 74477, .ofNat 37945, .negSucc 15350, .ofNat 4827, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 4, .negSucc 0, .ofNat 6, .ofNat 11, .negSucc 77, .ofNat 253, .negSucc 625, .ofNat 1223, .negSucc 1945, .ofNat 2725, .negSucc 3600, .ofNat 4344, .negSucc 4135, .ofNat 2288, .ofNat 532, .negSucc 2297, .ofNat 979, .ofNat 4686, .negSucc 15618, .ofNat 32046, .negSucc 51768, .ofNat 70476, .negSucc 86232, .ofNat 103436, .negSucc 129827, .ofNat 168344, .negSucc 212240, .ofNat 247725, .negSucc 260677, .ofNat 243202, .negSucc 198034, .ofNat 138398, .negSucc 81547, .ofNat 39747, .negSucc 15675, .ofNat 4864, .negSucc 1140, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s42 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 5, .negSucc 14, .ofNat 20, .negSucc 15, .ofNat 14, .negSucc 29, .ofNat 53, .negSucc 0, .negSucc 281, .ofNat 878, .negSucc 1576, .ofNat 1926, .negSucc 1590, .ofNat 570, .ofNat 880, .negSucc 2084, .ofNat 1644, .ofNat 1854, .negSucc 7924, .ofNat 13634, .negSucc 16676, .ofNat 19193, .negSucc 26068, .ofNat 38057, .negSucc 49691, .ofNat 57652, .negSucc 68501, .ofNat 91734, .negSucc 124354, .ofNat 148105, .negSucc 145349, .ofNat 115445, .negSucc 73831, .ofNat 37811, .negSucc 15333, .ofNat 4826, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 3, .ofNat 8, .negSucc 9, .ofNat 2, .ofNat 21, .negSucc 33, .negSucc 41, .ofNat 335, .negSucc 952, .ofNat 1875, .negSucc 2936, .ofNat 3929, .negSucc 4547, .ofNat 4148, .negSucc 1774, .negSucc 3186, .ofNat 10325, .negSucc 18234, .ofNat 25212, .negSucc 30066, .ofNat 33194, .negSucc 38474, .ofNat 55403, .negSucc 98050, .ofNat 176694, .negSucc 284028, .ofNat 388250, .negSucc 445669, .ofNat 428419, .negSucc 344333, .ofNat 230623, .negSucc 127907, .ofNat 58140, .negSucc 21317, .ofNat 6156, .negSucc 1348, .ofNat 211, .negSucc 20, .ofNat 1]
noncomputable def poly17_43_s44 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 7, .negSucc 26, .ofNat 76, .negSucc 133, .ofNat 164, .negSucc 154, .ofNat 111, .ofNat 9, .negSucc 331, .ofNat 1073, .negSucc 2432, .ofNat 4304, .negSucc 6138, .ofNat 7587, .negSucc 9461, .ofNat 13673, .negSucc 21967, .ofNat 35090, .negSucc 53044, .ofNat 75234, .negSucc 100759, .ofNat 132429, .negSucc 183864, .ofNat 277829, .negSucc 424430, .ofNat 593014, .negSucc 713422, .ofNat 720475, .negSucc 604845, .ofNat 419865, .negSucc 239548, .ofNat 111285, .negSucc 41477, .ofNat 12121, .negSucc 2677, .ofNat 421, .negSucc 41, .ofNat 2]
noncomputable def poly17_43_s45 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 51, .negSucc 67, .ofNat 53, .negSucc 37, .ofNat 84, .negSucc 176, .ofNat 30, .ofNat 1044, .negSucc 3811, .ofNat 8353, .negSucc 13598, .ofNat 17645, .negSucc 18157, .ofNat 12604, .ofNat 467, .negSucc 18971, .ofNat 37116, .negSucc 50227, .ofNat 60156, .negSucc 73442, .ofNat 94831, .negSucc 129989, .ofNat 199485, .negSucc 339088, .ofNat 565181, .negSucc 831326, .ofNat 1032448, .negSucc 1070931, .ofNat 927773, .negSucc 672197, .ofNat 407019, .negSucc 205087, .ofNat 85234, .negSucc 28782, .ofNat 7714, .negSucc 1580, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly17_43_s46 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 5, .ofNat 4, .ofNat 10, .negSucc 41, .ofNat 120, .negSucc 276, .ofNat 498, .negSucc 724, .ofNat 891, .negSucc 814, .ofNat 96, .ofNat 1560, .negSucc 3710, .ofNat 5159, .negSucc 4959, .ofNat 3483, .negSucc 2373, .ofNat 3874, .negSucc 10597, .ofNat 24784, .negSucc 44905, .ofNat 61828, .negSucc 61311, .ofNat 34931, .ofNat 9521, .negSucc 49222, .ofNat 59878, .negSucc 31974, .negSucc 21622, .ofNat 73015, .negSucc 97699, .ofNat 90001, .negSucc 62797, .ofNat 34066, .negSucc 14381, .ofNat 4656, .negSucc 1119, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s47 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 5, .ofNat 8, .negSucc 22, .ofNat 88, .negSucc 204, .ofNat 303, .negSucc 296, .ofNat 166, .ofNat 83, .negSucc 621, .ofNat 2189, .negSucc 6358, .ofNat 14941, .negSucc 28218, .ofNat 43154, .negSucc 52996, .ofNat 48674, .negSucc 22105, .negSucc 28182, .ofNat 92128, .negSucc 151493, .ofNat 194962, .negSucc 233796, .ofNat 301595, .negSucc 440501, .ofNat 694564, .negSucc 1110212, .ofNat 1708196, .negSucc 2415665, .ofNat 3028418, .negSucc 3289637, .ofNat 3057197, .negSucc 2413095, .ofNat 1608747, .negSucc 900295, .ofNat 419411, .negSucc 160720, .ofNat 49798, .negSucc 12164, .ofNat 2255, .negSucc 297, .ofNat 25, .negSucc 0]
noncomputable def poly17_43_s48 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 8, .ofNat 6, .ofNat 6, .ofNat 6, .negSucc 94, .ofNat 346, .negSucc 892, .ofNat 1822, .negSucc 3053, .ofNat 4530, .negSucc 6494, .ofNat 9058, .negSucc 11212, .ofNat 11041, .negSucc 7600, .ofNat 2187, .ofNat 2672, .negSucc 4321, .negSucc 766, .ofNat 16651, .negSucc 43308, .ofNat 72686, .negSucc 93506, .ofNat 101581, .negSucc 101627, .ofNat 96899, .negSucc 81881, .ofNat 50459, .negSucc 8769, .negSucc 26043, .ofNat 40645, .negSucc 35849, .ofNat 22458, .negSucc 10506, .ofNat 3687, .negSucc 948, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly17_43_s49 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .negSucc 2, .ofNat 11, .negSucc 16, .ofNat 6, .ofNat 34, .negSucc 68, .negSucc 34, .ofNat 492, .negSucc 1428, .ofNat 2659, .negSucc 3698, .ofNat 4133, .negSucc 3859, .ofNat 2851, .negSucc 905, .negSucc 2016, .ofNat 5483, .negSucc 9021, .ofNat 12433, .negSucc 14772, .ofNat 13702, .negSucc 8466, .ofNat 5790, .negSucc 21817, .ofNat 73472, .negSucc 162019, .ofNat 262772, .negSucc 334286, .ofNat 344165, .negSucc 290870, .ofNat 202674, .negSucc 116126, .ofNat 54246, .negSucc 20347, .ofNat 5985, .negSucc 1329, .ofNat 210, .negSucc 20, .ofNat 1]
noncomputable def poly17_43_s50 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 0, .negSucc 7, .ofNat 12, .ofNat 5, .negSucc 50, .ofNat 156, .negSucc 381, .ofNat 761, .negSucc 1249, .ofNat 1731, .negSucc 1846, .ofNat 742, .ofNat 2577, .negSucc 8003, .ofNat 13487, .negSucc 15963, .ofNat 13460, .negSucc 6461, .negSucc 1780, .ofNat 5066, .ofNat 4368, .negSucc 29183, .ofNat 57175, .negSucc 59937, .ofNat 8155, .ofNat 106226, .negSucc 260016, .ofNat 407804, .negSucc 501359, .ofNat 509985, .negSucc 435285, .ofNat 311167, .negSucc 184581, .ofNat 89605, .negSucc 34937, .ofNat 10662, .negSucc 2450, .ofNat 399, .negSucc 40, .ofNat 2]
noncomputable def poly17_43_s51 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 3, .negSucc 1, .ofNat 13, .negSucc 26, .ofNat 17, .ofNat 43, .negSucc 116, .ofNat 7, .ofNat 642, .negSucc 2061, .ofNat 3919, .negSucc 5244, .ofNat 5099, .negSucc 3375, .ofNat 866, .ofNat 1260, .negSucc 1715, .negSucc 528, .ofNat 5033, .negSucc 9558, .ofNat 13300, .negSucc 21083, .ofNat 41033, .negSucc 73830, .ofNat 104028, .negSucc 105982, .ofNat 63211, .ofNat 15285, .negSucc 97425, .ofNat 148528, .negSucc 153153, .ofNat 121262, .negSucc 76396, .ofNat 38571, .negSucc 15483, .ofNat 4844, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly17_43_s52 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 8, .negSucc 2, .ofNat 14, .negSucc 38, .ofNat 38, .ofNat 41, .negSucc 173, .ofNat 97, .ofNat 750, .negSucc 2844, .ofNat 5812, .negSucc 8050, .ofNat 7611, .negSucc 3857, .negSucc 1602, .ofNat 5411, .negSucc 3580, .negSucc 6841, .ofNat 25100, .negSucc 45605, .ofNat 63365, .negSucc 83942, .ofNat 125319, .negSucc 202951, .ofNat 309495, .negSucc 411283, .ofNat 467897, .negSucc 457432, .ofNat 386922, .negSucc 283969, .ofNat 180200, .negSucc 97866, .ofNat 44745, .negSucc 16833, .ofNat 5055, .negSucc 1160, .ofNat 191, .negSucc 19, .ofNat 1]

noncomputable def poly17_43 : ℕ → List ℤ
  | 0 => poly17_43_s0
  | 1 => poly17_43_s1
  | 2 => poly17_43_s2
  | 3 => poly17_43_s3
  | 4 => poly17_43_s4
  | 5 => poly17_43_s5
  | 6 => poly17_43_s6
  | 7 => poly17_43_s7
  | 8 => poly17_43_s8
  | 9 => poly17_43_s9
  | 10 => poly17_43_s10
  | 11 => poly17_43_s11
  | 12 => poly17_43_s12
  | 13 => poly17_43_s13
  | 14 => poly17_43_s14
  | 15 => poly17_43_s15
  | 16 => poly17_43_s16
  | 17 => poly17_43_s17
  | 18 => poly17_43_s18
  | 19 => poly17_43_s19
  | 20 => poly17_43_s20
  | 21 => poly17_43_s21
  | 22 => poly17_43_s22
  | 23 => poly17_43_s23
  | 24 => poly17_43_s24
  | 25 => poly17_43_s25
  | 26 => poly17_43_s26
  | 27 => poly17_43_s27
  | 28 => poly17_43_s28
  | 29 => poly17_43_s29
  | 30 => poly17_43_s30
  | 31 => poly17_43_s31
  | 32 => poly17_43_s32
  | 33 => poly17_43_s33
  | 34 => poly17_43_s34
  | 35 => poly17_43_s35
  | 36 => poly17_43_s36
  | 37 => poly17_43_s37
  | 38 => poly17_43_s38
  | 39 => poly17_43_s39
  | 40 => poly17_43_s40
  | 41 => poly17_43_s41
  | 42 => poly17_43_s42
  | 43 => poly17_43_s43
  | 44 => poly17_43_s44
  | 45 => poly17_43_s45
  | 46 => poly17_43_s46
  | 47 => poly17_43_s47
  | 48 => poly17_43_s48
  | 49 => poly17_43_s49
  | 50 => poly17_43_s50
  | 51 => poly17_43_s51
  | 52 => poly17_43_s52
  | 53 => []
  | 54 => polyD17_43
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit17_43 : OrbitCert where
  a := 17
  b := 43
  k := 3
  n := 53
  node := node17_43
  win := winIdx17_43
  lose := loseIdx17_43
  dist := dist17_43
  poly := poly17_43
  polyD := polyD17_43

theorem orbit17_43_graph : orbit17_43.checkGraph = true := by
  decide +kernel

theorem orbit17_43_harmonic_part1 :
    (List.range' 0 20).all orbit17_43.harmonicAt = true := by
  decide +kernel

theorem orbit17_43_harmonic_part2 :
    (List.range' 20 20).all orbit17_43.harmonicAt = true := by
  decide +kernel

theorem orbit17_43_harmonic_part3 :
    (List.range' 40 13).all orbit17_43.harmonicAt = true := by
  decide +kernel

theorem orbit17_43_harmonic : ∀ i < orbit17_43.n, orbit17_43.harmonicAt i = true := by
  intro i hi
  have hn : orbit17_43.n = 53 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 53)) with h | h | h
  · exact range'_all_apply orbit17_43_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit17_43_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit17_43_harmonic_part3 (by omega) (by omega)

theorem orbit17_43_excess :
    zpolyEq (orbit17_43.excessPoly 27 46 5)
      (zpolyShift 4 (zpolyMulOneSub2W polyR17_43)) = true := by
  decide +kernel

theorem polyR17_43_bern : bernCert polyR17_43 bernR17_43 = true := by
  decide +kernel

theorem polyD17_43_bern : bernCert polyD17_43 bernD17_43 = true := by
  decide +kernel

theorem polyR17_43_quarter : homogQuarter polyR17_43 = (2496666340010324513218860, 42) := by
  decide +kernel

theorem polyD17_43_quarter : homogQuarter polyD17_43 = (74665577269942911680371060, 43) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{17/43} ⊆ S_{17/43}`: the cap is obstructed. -/
theorem coarseGrid_subset_17_43 :
    CoarseGrid 43 ⊆ ReachableOneSubL ((17 : ℝ) / 43) := by
  have hmem : (17, 43) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (17, 43) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 17/43`. -/
theorem no_schweinsberg_17_43 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((17 : ℝ) / 43) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 17) (b := 43)
    (by omega) (by omega) coarseGrid_subset_17_43

theorem fortune_17_43_mem :
    ((161 : ℝ) / 344) ∈ Set.Ioo ((17 : ℝ) / 43) (1 - ((17 : ℝ) / 43)) := by
  constructor <;> norm_num

theorem stake_17_43_lt_boldStake :
    ((135 : ℝ) / 344) < boldStake ((17 : ℝ) / 43) ((161 : ℝ) / 344) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_17_43 :
    IsValidStake ((17 : ℝ) / 43) ((161 : ℝ) / 344) ((135 : ℝ) / 344) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR17_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR17_43 w :=
  zpolyEval_pos_of_bernCert polyR17_43_bern hw

lemma polyD17_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD17_43 w :=
  zpolyEval_pos_of_bernCert polyD17_43_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 17/43` at
`(161/344, 135/344)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_17_43_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((17 : ℝ) / 43) w Q) :
    bellmanExcess w Q ((161 : ℝ) / 344) ((135 : ℝ) / 344) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR17_43 w / zpolyEval polyD17_43 w :=
  orbit17_43.excess_eq orbit17_43_graph orbit17_43_harmonic
    (ix := 27) (ip := 46) (im := 5) (by decide) (by decide) (by decide)
    orbit17_43_excess
    (by rw [show orbit17_43.a = 17 from rfl, show orbit17_43.b = 43 from rfl]; norm_num)
    (by rw [show orbit17_43.node 27 = 161 from rfl, show orbit17_43.M = 344 from rfl]; norm_num)
    (by rw [show orbit17_43.node 46 = 296 from rfl, show orbit17_43.M = 344 from rfl]; norm_num)
    (by rw [show orbit17_43.node 5 = 26 from rfl, show orbit17_43.M = 344 from rfl]; norm_num)
    hw (polyD17_43_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_17_43_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((17 : ℝ) / 43) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((161 : ℝ) / 344) ((135 : ℝ) / 344) =
      124833317000516225660943 / 477859694527634634754374784 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_17_43_eq_rat hw hQ, zpolyEval_quarter polyR17_43_quarter,
    zpolyEval_quarter polyD17_43_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `135/344` strictly beats bold play at `161/344`. -/
theorem bellmanExcess_17_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((17 : ℝ) / 43) w Q) :
    0 < bellmanExcess w Q ((161 : ℝ) / 344) ((135 : ℝ) / 344) := by
  rw [bellmanExcess_17_43_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR17_43_pos hw
  have hD_pos := polyD17_43_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (17/43) w` has strictly positive
one-step Bellman excess at `(161/344, 135/344)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_17_43_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((17 : ℝ) / 43) w) ((161 : ℝ) / 344) ((135 : ℝ) / 344) :=
  bellmanExcess_17_43_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 17/43` (used in `Sturm50`). -/
theorem witness_17_43 :
    ∃ x s : ℝ, x ∈ DyadicOver 43 ∧ s ∈ DyadicOver 43 ∧
      0 < s ∧ s < boldStake ((17 : ℝ) / 43) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((17 : ℝ) / 43) w) x s :=
  ⟨((161 : ℝ) / 344), ((135 : ℝ) / 344),
    ⟨3, 161, by push_cast; norm_num⟩,
    ⟨3, 135, by push_cast; norm_num⟩,
    by norm_num, stake_17_43_lt_boldStake, fun _ hw => boldValue_17_43_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 17/43` (used in `Sturm50`). -/
theorem valid_witness_17_43 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((17 : ℝ) / 43) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((17 : ℝ) / 43) w) x s :=
  ⟨((161 : ℝ) / 344), ⟨by norm_num, by norm_num⟩, ((135 : ℝ) / 344), isValidStake_17_43,
    fun _ hw => boldValue_17_43_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

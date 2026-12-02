module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 12/43`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 20/43` and stake `s = 11/43` (bold stake `12/43`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 42 states `node i / 43`
(`43 = 2^0 · 43`). Each state's bold value is `poly i / D` with `D` of degree
42; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 35. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node12_43 : ℕ → ℕ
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
  | 36 => 37
  | 37 => 38
  | 38 => 39
  | 39 => 40
  | 40 => 41
  | 41 => 42
  | 42 => 0
  | 43 => 43
  | _ => 0

noncomputable def winIdx12_43 : ℕ → ℕ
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
  | 10 => 21
  | 11 => 23
  | 12 => 24
  | 13 => 25
  | 14 => 26
  | 15 => 27
  | 16 => 28
  | 17 => 29
  | 18 => 30
  | 19 => 31
  | 20 => 32
  | 21 => 33
  | 22 => 34
  | 23 => 35
  | 24 => 36
  | 25 => 37
  | 26 => 38
  | 27 => 39
  | 28 => 40
  | 29 => 41
  | 30 => 43
  | 31 => 43
  | 32 => 43
  | 33 => 43
  | 34 => 43
  | 35 => 43
  | 36 => 43
  | 37 => 43
  | 38 => 43
  | 39 => 43
  | 40 => 43
  | 41 => 43
  | _ => 42

noncomputable def loseIdx12_43 : ℕ → ℕ
  | 0 => 42
  | 1 => 42
  | 2 => 42
  | 3 => 42
  | 4 => 42
  | 5 => 42
  | 6 => 42
  | 7 => 42
  | 8 => 42
  | 9 => 42
  | 10 => 42
  | 11 => 42
  | 12 => 0
  | 13 => 1
  | 14 => 2
  | 15 => 3
  | 16 => 4
  | 17 => 5
  | 18 => 6
  | 19 => 7
  | 20 => 8
  | 21 => 9
  | 22 => 10
  | 23 => 11
  | 24 => 12
  | 25 => 13
  | 26 => 14
  | 27 => 15
  | 28 => 16
  | 29 => 17
  | 30 => 18
  | 31 => 20
  | 32 => 22
  | 33 => 24
  | 34 => 26
  | 35 => 28
  | 36 => 30
  | 37 => 32
  | 38 => 34
  | 39 => 36
  | 40 => 38
  | 41 => 40
  | _ => 42

noncomputable def dist12_43 : ℕ → ℕ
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
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 42) of every orbit value. -/
noncomputable def polyD12_43 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 44, .negSucc 145, .ofNat 361, .negSucc 687, .ofNat 1002, .negSucc 985, .ofNat 114, .ofNat 2288, .negSucc 6817, .ofNat 13593, .negSucc 21916, .ofNat 30537, .negSucc 38474, .ofNat 45403, .negSucc 50612, .ofNat 51697, .negSucc 45317, .ofNat 29830, .negSucc 5842, .negSucc 26978, .ofNat 71599, .negSucc 127894, .ofNat 183905, .negSucc 215833, .ofNat 200294, .negSucc 128116, .ofNat 8913, .ofNat 132313, .negSucc 260606, .ofNat 340004, .negSucc 348835, .ofNat 293012, .negSucc 203330, .ofNat 116262, .negSucc 54262, .ofNat 20349, .negSucc 5984, .ofNat 1330, .negSucc 209, .ofNat 21, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 35). -/
noncomputable def polyR12_43 : List ℤ := [.ofNat 1, .negSucc 11, .ofNat 72, .negSucc 282, .ofNat 808, .negSucc 1761, .ofNat 2996, .negSucc 3903, .ofNat 3354, .ofNat 380, .negSucc 9771, .ofNat 27757, .negSucc 56065, .ofNat 92229, .negSucc 127180, .ofNat 146041, .negSucc 133037, .ofNat 79088, .ofNat 11497, .negSucc 119781, .ofNat 219368, .negSucc 288784, .ofNat 320147, .negSucc 317605, .ofNat 289260, .negSucc 241987, .ofNat 182887, .negSucc 121906, .ofNat 69922, .negSucc 33698, .ofNat 13313, .negSucc 4184, .ofNat 1005, .negSucc 172, .ofNat 19, .negSucc 0]

noncomputable def bernR12_43 : List ℕ := [156494505, 6203919318, 119492604196, 1490014322280, 13522802572496, 95206727339168, 541199797809728, 2552526394798336, 10186371689765632, 34902804188032512, 103837687122513920, 270571843517489152, 621731064844238848, 1266575524774469632, 2297004361731522560, 3720056899482419200, 5392227877079744512, 7005666780821716992, 8164070996355055616, 8533886502425329664, 7995946347086741504, 6705915510562750464, 5022873253559926784, 3349754242935029760, 1980903109848727552, 1033248871125352448, 472169945715703808, 187407143354236928, 63889575558250496, 18437485000392704, 4416890680115200, 854818750988288, 128423817117696, 14053132992512, 996432412672, 34359738368]

noncomputable def bernD12_43 : List ℕ := [303533857345, 12748422008490, 262313046556168, 3523384497605520, 34732807633273040, 267845519873799200, 1681911434866225984, 8838829663952886528, 39651566662327108864, 154122464546022066176, 525063599756666630144, 1582140785488521601024, 4247430749699753242624, 10219049959042396463104, 22139763935078796148736, 43360959181206990454784, 77010270222354207342592, 124338594968853738684416, 182857612356975702310912, 245299429311108769906688, 300459399957156977442816, 336221265211485822386176, 343780371363808149504000, 321102873172206606614528, 273796072355791678472192, 212891219250453344681984, 150718310624138731978752, 96954162287867158593536, 56523868750035820740608, 29768577320448994312192, 14106388674365817356288, 5985296009077708554240, 2260308493912688820224, 754147630176349978624, 220272025173124710400, 55671191474561613824, 11993823992306728960, 2159201693173022720, 316003215235612672, 36115658437558272, 3023656976384000, 164926744166400, 4398046511104]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly12_43_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 123, .negSucc 394, .ofNat 941, .negSucc 1706, .ofNat 2288, .negSucc 1802, .negSucc 1000, .ofNat 7306, .negSucc 17400, .ofNat 29960, .negSucc 42723, .ofNat 55715, .negSucc 75258, .ofNat 113447, .negSucc 178945, .ofNat 263910, .negSucc 339997, .ofNat 371765, .negSucc 338921, .ofNat 248608, .negSucc 128637, .ofNat 11225, .ofNat 78596, .negSucc 126890, .ofNat 132403, .negSucc 106696, .ofNat 68866, .negSucc 35694, .ofNat 14688, .negSucc 4691, .ofNat 1122, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 123, .negSucc 394, .ofNat 941, .negSucc 1706, .ofNat 2288, .negSucc 1802, .negSucc 1000, .ofNat 7306, .negSucc 17400, .ofNat 29960, .negSucc 42723, .ofNat 55715, .negSucc 75258, .ofNat 113447, .negSucc 178945, .ofNat 263910, .negSucc 339997, .ofNat 371765, .negSucc 338921, .ofNat 248608, .negSucc 128637, .ofNat 11225, .ofNat 78596, .negSucc 126890, .ofNat 132403, .negSucc 106696, .ofNat 68866, .negSucc 35694, .ofNat 14688, .negSucc 4691, .ofNat 1122, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 10, .ofNat 6, .negSucc 94, .ofNat 323, .negSucc 715, .ofNat 1187, .negSucc 1400, .ofNat 575, .ofNat 2537, .negSucc 8987, .ofNat 18464, .negSucc 28812, .ofNat 37103, .negSucc 40719, .ofNat 36539, .negSucc 20015, .negSucc 11281, .ofNat 50659, .negSucc 80553, .ofNat 81326, .negSucc 42831, .negSucc 31958, .ofNat 129831, .negSucc 228494, .ofNat 298334, .negSucc 313962, .ofNat 271461, .negSucc 193215, .ofNat 112676, .negSucc 53328, .ofNat 20180, .negSucc 5965, .ofNat 1329, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 123, .negSucc 394, .ofNat 941, .negSucc 1706, .ofNat 2288, .negSucc 1802, .negSucc 1000, .ofNat 7306, .negSucc 17400, .ofNat 29960, .negSucc 42723, .ofNat 55715, .negSucc 75258, .ofNat 113447, .negSucc 178945, .ofNat 263910, .negSucc 339997, .ofNat 371765, .negSucc 338921, .ofNat 248608, .negSucc 128637, .ofNat 11225, .ofNat 78596, .negSucc 126890, .ofNat 132403, .negSucc 106696, .ofNat 68866, .negSucc 35694, .ofNat 14688, .negSucc 4691, .ofNat 1122, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 125, .ofNat 310, .negSucc 551, .ofNat 602, .ofNat 89, .negSucc 2210, .ofNat 6194, .negSucc 11863, .ofNat 18417, .negSucc 24359, .ofNat 27014, .negSucc 22436, .ofNat 7605, .ofNat 15398, .negSucc 37108, .ofNat 43828, .negSucc 23845, .negSucc 28747, .ofNat 113030, .negSucc 218512, .ofNat 322299, .negSucc 395312, .ofNat 418664, .negSucc 394974, .ofNat 341837, .negSucc 275948, .ofNat 206159, .negSucc 138446, .ofNat 80582, .negSucc 39290, .ofNat 15562, .negSucc 4847, .ofNat 1140, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 10, .ofNat 6, .negSucc 94, .ofNat 323, .negSucc 715, .ofNat 1187, .negSucc 1400, .ofNat 575, .ofNat 2537, .negSucc 8987, .ofNat 18464, .negSucc 28812, .ofNat 37103, .negSucc 40719, .ofNat 36539, .negSucc 20015, .negSucc 11281, .ofNat 50659, .negSucc 80553, .ofNat 81326, .negSucc 42831, .negSucc 31958, .ofNat 129831, .negSucc 228494, .ofNat 298334, .negSucc 313962, .ofNat 271461, .negSucc 193215, .ofNat 112676, .negSucc 53328, .ofNat 20180, .negSucc 5965, .ofNat 1329, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 71, .negSucc 212, .ofNat 462, .negSucc 696, .ofNat 519, .ofNat 761, .negSucc 3761, .ofNat 8187, .negSucc 11764, .ofNat 9950, .ofNat 2285, .negSucc 26189, .ofNat 55109, .negSucc 75675, .ofNat 76991, .negSucc 61760, .ofNat 47407, .negSucc 52445, .ofNat 79446, .negSucc 111158, .ofNat 122540, .negSucc 95599, .ofNat 26192, .ofNat 75048, .negSucc 182845, .ofNat 262829, .negSucc 287351, .ofNat 252774, .negSucc 181724, .ofNat 106879, .negSucc 51049, .ofNat 19515, .negSucc 5830, .ofNat 1312, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 123, .negSucc 394, .ofNat 941, .negSucc 1706, .ofNat 2288, .negSucc 1802, .negSucc 1000, .ofNat 7306, .negSucc 17400, .ofNat 29960, .negSucc 42723, .ofNat 55715, .negSucc 75258, .ofNat 113447, .negSucc 178945, .ofNat 263910, .negSucc 339997, .ofNat 371765, .negSucc 338921, .ofNat 248608, .negSucc 128637, .ofNat 11225, .ofNat 78596, .negSucc 126890, .ofNat 132403, .negSucc 106696, .ofNat 68866, .negSucc 35694, .ofNat 14688, .negSucc 4691, .ofNat 1122, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 34, .ofNat 166, .negSucc 535, .ofNat 1291, .negSucc 2396, .ofNat 3382, .negSucc 3113, .negSucc 287, .ofNat 9295, .negSucc 26185, .ofNat 51410, .negSucc 81928, .ofNat 111411, .negSucc 132710, .ofNat 139857, .negSucc 126877, .ofNat 86441, .negSucc 14279, .negSucc 82261, .ofNat 182637, .negSucc 263718, .ofNat 311663, .negSucc 321930, .ofNat 291775, .negSucc 220143, .ofNat 117336, .negSucc 9934, .negSucc 69922, .ofNat 103440, .negSucc 95009, .ofNat 65160, .negSucc 34795, .ofNat 14530, .negSucc 4673, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 125, .ofNat 310, .negSucc 551, .ofNat 602, .ofNat 89, .negSucc 2210, .ofNat 6194, .negSucc 11863, .ofNat 18417, .negSucc 24359, .ofNat 27014, .negSucc 22436, .ofNat 7605, .ofNat 15398, .negSucc 37108, .ofNat 43828, .negSucc 23845, .negSucc 28747, .ofNat 113030, .negSucc 218512, .ofNat 322299, .negSucc 395312, .ofNat 418664, .negSucc 394974, .ofNat 341837, .negSucc 275948, .ofNat 206159, .negSucc 138446, .ofNat 80582, .negSucc 39290, .ofNat 15562, .negSucc 4847, .ofNat 1140, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 17, .negSucc 14, .negSucc 68, .ofNat 346, .negSucc 829, .ofNat 1163, .negSucc 387, .negSucc 2859, .ofNat 9556, .negSucc 19177, .ofNat 29076, .negSucc 35004, .ofNat 32902, .negSucc 21206, .ofNat 2327, .ofNat 18564, .negSucc 37861, .ofNat 57681, .negSucc 84114, .ofNat 118766, .negSucc 151645, .ofNat 164160, .negSucc 139838, .ofNat 72909, .ofNat 28770, .negSucc 142719, .ofNat 234882, .negSucc 273707, .ofNat 250037, .negSucc 183903, .ofNat 109476, .negSucc 52495, .ofNat 20026, .negSucc 5947, .ofNat 1328, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 10, .ofNat 6, .negSucc 94, .ofNat 323, .negSucc 715, .ofNat 1187, .negSucc 1400, .ofNat 575, .ofNat 2537, .negSucc 8987, .ofNat 18464, .negSucc 28812, .ofNat 37103, .negSucc 40719, .ofNat 36539, .negSucc 20015, .negSucc 11281, .ofNat 50659, .negSucc 80553, .ofNat 81326, .negSucc 42831, .negSucc 31958, .ofNat 129831, .negSucc 228494, .ofNat 298334, .negSucc 313962, .ofNat 271461, .negSucc 193215, .ofNat 112676, .negSucc 53328, .ofNat 20180, .negSucc 5965, .ofNat 1329, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 69, .negSucc 196, .ofNat 404, .negSucc 597, .ofNat 575, .negSucc 80, .negSucc 1074, .ofNat 2910, .negSucc 5159, .ofNat 7466, .negSucc 10405, .ofNat 17102, .negSucc 33070, .ofNat 61895, .negSucc 99075, .ofNat 132010, .negSucc 150488, .ofNat 158593, .negSucc 171858, .ofNat 198367, .negSucc 224798, .ofNat 226316, .negSucc 189778, .ofNat 122937, .negSucc 42802, .negSucc 36536, .ofNat 102736, .negSucc 141585, .ofNat 143893, .negSucc 115217, .ofNat 73810, .negSucc 37809, .ofNat 15334, .negSucc 4825, .ofNat 1139, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 71, .negSucc 212, .ofNat 462, .negSucc 696, .ofNat 519, .ofNat 761, .negSucc 3761, .ofNat 8187, .negSucc 11764, .ofNat 9950, .ofNat 2285, .negSucc 26189, .ofNat 55109, .negSucc 75675, .ofNat 76991, .negSucc 61760, .ofNat 47407, .negSucc 52445, .ofNat 79446, .negSucc 111158, .ofNat 122540, .negSucc 95599, .ofNat 26192, .ofNat 75048, .negSucc 182845, .ofNat 262829, .negSucc 287351, .ofNat 252774, .negSucc 181724, .ofNat 106879, .negSucc 51049, .ofNat 19515, .negSucc 5830, .ofNat 1312, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 62, .negSucc 171, .ofNat 346, .negSucc 498, .ofNat 423, .ofNat 211, .negSucc 1786, .ofNat 4557, .negSucc 8224, .ofNat 11505, .negSucc 12277, .ofNat 8748, .negSucc 726, .negSucc 10435, .ofNat 23050, .negSucc 35056, .ofNat 42158, .negSucc 37860, .ofNat 18861, .ofNat 8186, .negSucc 27025, .ofNat 21103, .ofNat 16770, .negSucc 82363, .ofNat 163208, .negSucc 240461, .ofNat 290893, .negSucc 295474, .ofNat 252087, .negSucc 179416, .ofNat 105468, .negSucc 50540, .ofNat 19398, .negSucc 5814, .ofNat 1311, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 123, .negSucc 394, .ofNat 941, .negSucc 1706, .ofNat 2288, .negSucc 1802, .negSucc 1000, .ofNat 7306, .negSucc 17400, .ofNat 29960, .negSucc 42723, .ofNat 55715, .negSucc 75258, .ofNat 113447, .negSucc 178945, .ofNat 263910, .negSucc 339997, .ofNat 371765, .negSucc 338921, .ofNat 248608, .negSucc 128637, .ofNat 11225, .ofNat 78596, .negSucc 126890, .ofNat 132403, .negSucc 106696, .ofNat 68866, .negSucc 35694, .ofNat 14688, .negSucc 4691, .ofNat 1122, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 23, .ofNat 103, .negSucc 293, .ofNat 608, .negSucc 927, .ofNat 986, .negSucc 415, .negSucc 1207, .ofNat 4384, .negSucc 9453, .ofNat 15989, .negSucc 22473, .ofNat 27323, .negSucc 30564, .ofNat 33585, .negSucc 35893, .ofNat 32448, .negSucc 15756, .negSucc 18964, .ofNat 71942, .negSucc 141596, .ofNat 225177, .negSucc 313090, .ofNat 384813, .negSucc 417244, .ofNat 401669, .negSucc 351101, .ofNat 288396, .negSucc 228241, .ofNat 172427, .negSucc 119265, .ofNat 71882, .negSucc 36213, .ofNat 14745, .negSucc 4694, .ofNat 1122, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 34, .ofNat 166, .negSucc 535, .ofNat 1291, .negSucc 2396, .ofNat 3382, .negSucc 3113, .negSucc 287, .ofNat 9295, .negSucc 26185, .ofNat 51410, .negSucc 81928, .ofNat 111411, .negSucc 132710, .ofNat 139857, .negSucc 126877, .ofNat 86441, .negSucc 14279, .negSucc 82261, .ofNat 182637, .negSucc 263718, .ofNat 311663, .negSucc 321930, .ofNat 291775, .negSucc 220143, .ofNat 117336, .negSucc 9934, .negSucc 69922, .ofNat 103440, .negSucc 95009, .ofNat 65160, .negSucc 34795, .ofNat 14530, .negSucc 4673, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 37, .negSucc 118, .ofNat 292, .negSucc 560, .ofNat 824, .negSucc 759, .negSucc 253, .ofNat 3036, .negSucc 8050, .ofNat 14455, .negSucc 19362, .ofNat 18434, .negSucc 8342, .negSucc 9848, .ofNat 29180, .negSucc 40058, .ofNat 38110, .negSucc 30752, .ofNat 34462, .negSucc 61616, .ofNat 107412, .negSucc 149470, .ofNat 160721, .negSucc 123781, .ofNat 37583, .ofNat 82104, .negSucc 204459, .ofNat 291424, .negSucc 314903, .ofNat 273802, .negSucc 194628, .ofNat 113185, .negSucc 53445, .ofNat 20196, .negSucc 5966, .ofNat 1329, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 125, .ofNat 310, .negSucc 551, .ofNat 602, .ofNat 89, .negSucc 2210, .ofNat 6194, .negSucc 11863, .ofNat 18417, .negSucc 24359, .ofNat 27014, .negSucc 22436, .ofNat 7605, .ofNat 15398, .negSucc 37108, .ofNat 43828, .negSucc 23845, .negSucc 28747, .ofNat 113030, .negSucc 218512, .ofNat 322299, .negSucc 395312, .ofNat 418664, .negSucc 394974, .ofNat 341837, .negSucc 275948, .ofNat 206159, .negSucc 138446, .ofNat 80582, .negSucc 39290, .ofNat 15562, .negSucc 4847, .ofNat 1140, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 41, .negSucc 158, .ofNat 495, .negSucc 1240, .ofNat 2482, .negSucc 3837, .ofNat 4159, .negSucc 1688, .negSucc 5171, .ofNat 17092, .negSucc 33791, .ofNat 54930, .negSucc 81306, .ofNat 115678, .negSucc 161833, .ofNat 219705, .negSucc 276826, .ofNat 304176, .negSucc 267577, .ofNat 152997, .ofNat 15661, .negSucc 186310, .ofNat 308324, .negSucc 354315, .ofNat 321125, .negSucc 223030, .ofNat 89915, .ofNat 36512, .negSucc 118348, .ofNat 140813, .negSucc 117256, .ofNat 75412, .negSucc 38398, .ofNat 15465, .negSucc 4842, .ofNat 1140, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 17, .negSucc 14, .negSucc 68, .ofNat 346, .negSucc 829, .ofNat 1163, .negSucc 387, .negSucc 2859, .ofNat 9556, .negSucc 19177, .ofNat 29076, .negSucc 35004, .ofNat 32902, .negSucc 21206, .ofNat 2327, .ofNat 18564, .negSucc 37861, .ofNat 57681, .negSucc 84114, .ofNat 118766, .negSucc 151645, .ofNat 164160, .negSucc 139838, .ofNat 72909, .ofNat 28770, .negSucc 142719, .ofNat 234882, .negSucc 273707, .ofNat 250037, .negSucc 183903, .ofNat 109476, .negSucc 52495, .ofNat 20026, .negSucc 5947, .ofNat 1328, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 20, .negSucc 46, .ofNat 102, .negSucc 244, .ofNat 591, .negSucc 1142, .ofNat 1376, .ofNat 196, .negSucc 5887, .ofNat 17718, .negSucc 35484, .ofNat 55022, .negSucc 68042, .ofNat 64858, .negSucc 39701, .negSucc 4475, .ofNat 56551, .negSucc 104462, .ofNat 143495, .negSucc 177341, .ofNat 210598, .negSucc 240364, .ofNat 254747, .negSucc 238127, .ofNat 178877, .negSucc 77600, .negSucc 46130, .ofNat 156115, .negSucc 216438, .ofNat 213590, .negSucc 164179, .ofNat 100708, .negSucc 49414, .ofNat 19209, .negSucc 5794, .ofNat 1310, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 10, .ofNat 6, .negSucc 94, .ofNat 323, .negSucc 715, .ofNat 1187, .negSucc 1400, .ofNat 575, .ofNat 2537, .negSucc 8987, .ofNat 18464, .negSucc 28812, .ofNat 37103, .negSucc 40719, .ofNat 36539, .negSucc 20015, .negSucc 11281, .ofNat 50659, .negSucc 80553, .ofNat 81326, .negSucc 42831, .negSucc 31958, .ofNat 129831, .negSucc 228494, .ofNat 298334, .negSucc 313962, .ofNat 271461, .negSucc 193215, .ofNat 112676, .negSucc 53328, .ofNat 20180, .negSucc 5965, .ofNat 1329, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 69, .negSucc 196, .ofNat 401, .negSucc 568, .ofNat 426, .ofNat 437, .negSucc 2410, .ofNat 5558, .negSucc 9154, .ofNat 11557, .negSucc 11207, .ofNat 8795, .negSucc 8363, .ofNat 14534, .negSucc 26391, .ofNat 33571, .negSucc 19514, .negSucc 30112, .ofNat 120534, .negSucc 244488, .ofNat 379109, .negSucc 485446, .ofNat 520908, .negSucc 464592, .ofNat 334443, .negSucc 176399, .ofNat 35365, .ofNat 63901, .negSucc 115400, .ofNat 123882, .negSucc 101752, .ofNat 66751, .negSucc 35048, .ofNat 14554, .negSucc 4674, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 71, .negSucc 215, .ofNat 491, .negSucc 845, .ofNat 1037, .negSucc 574, .negSucc 1113, .ofNat 4192, .negSucc 7673, .ofNat 9148, .negSucc 6021, .negSucc 1482, .ofNat 7748, .negSucc 2991, .negSucc 21447, .ofNat 69213, .negSucc 141298, .ofNat 239947, .negSucc 363409, .ofNat 492749, .negSucc 589222, .ofNat 615087, .negSucc 561337, .ofNat 452294, .negSucc 322708, .ofNat 195458, .negSucc 81864, .negSucc 6519, .ofNat 57375, .negSucc 68683, .ofNat 53511, .negSucc 30867, .ofNat 13549, .negSucc 4501, .ofNat 1102, .negSucc 187, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 61, .negSucc 165, .ofNat 331, .negSucc 494, .ofNat 524, .negSucc 206, .negSucc 747, .ofNat 2654, .negSucc 5636, .ofNat 9529, .negSucc 14239, .ofNat 20273, .negSucc 28178, .ofNat 36841, .negSucc 42865, .ofNat 42766, .negSucc 35100, .ofNat 18694, .ofNat 10127, .negSucc 53754, .ofNat 104187, .negSucc 140776, .ofNat 140928, .negSucc 93236, .ofNat 1418, .ofNat 117864, .negSucc 235935, .ofNat 316822, .negSucc 333336, .ofNat 285260, .negSucc 200423, .ofNat 115464, .negSucc 54110, .ofNat 20331, .negSucc 5983, .ofNat 1330, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 120, .negSucc 365, .ofNat 792, .negSucc 1188, .ofNat 952, .ofNat 845, .negSucc 4995, .ofNat 11397, .negSucc 18202, .ofNat 21653, .negSucc 18016, .ofNat 8354, .negSucc 2574, .ofNat 15008, .negSucc 47971, .ofNat 75204, .negSucc 47604, .negSucc 71090, .ofNat 264986, .negSucc 463154, .ofNat 582049, .negSucc 576304, .ofNat 455842, .negSucc 266753, .ofNat 65032, .ofNat 98790, .negSucc 190427, .ofNat 203405, .negSucc 160874, .ofNat 99869, .negSucc 49260, .ofNat 19191, .negSucc 5793, .ofNat 1310, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 24, .ofNat 112, .negSucc 339, .ofNat 772, .negSucc 1363, .ofNat 1848, .negSucc 1569, .negSucc 694, .ofNat 6684, .negSucc 17858, .ofNat 34047, .negSucc 52754, .ofNat 70100, .negSucc 81938, .ofNat 83036, .negSucc 65935, .ofNat 24655, .ofNat 36750, .negSucc 99901, .ofNat 139616, .negSucc 136694, .ofNat 83399, .ofNat 18452, .negSucc 155998, .ofNat 300367, .negSucc 412307, .ofNat 462537, .negSucc 448415, .ofNat 389544, .negSucc 309680, .ofNat 225340, .negSucc 147146, .ofNat 83659, .negSucc 40107, .ofNat 15715, .negSucc 4865, .ofNat 1141, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 35, .ofNat 172, .negSucc 550, .ofNat 1295, .negSucc 2295, .ofNat 2964, .negSucc 2074, .negSucc 2190, .ofNat 11883, .negSucc 28161, .ofNat 49448, .negSucc 70403, .ofNat 83959, .negSucc 85433, .ofNat 73941, .negSucc 49054, .ofNat 9182, .ofNat 42275, .negSucc 90995, .ofNat 120696, .negSucc 132505, .ofNat 149783, .negSucc 197772, .ofNat 280902, .negSucc 381933, .ofNat 475662, .negSucc 536763, .ofNat 542374, .negSucc 481983, .ofNat 369667, .negSucc 240731, .ofNat 131209, .negSucc 58978, .ofNat 21472, .negSucc 6173, .ofNat 1350, .negSucc 210, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 100, .ofNat 205, .negSucc 276, .ofNat 149, .ofNat 399, .negSucc 1469, .ofNat 2794, .negSucc 3527, .ofNat 2506, .ofNat 589, .negSucc 3280, .negSucc 677, .ofNat 18626, .negSucc 52118, .ofNat 90726, .negSucc 114556, .ofNat 107999, .negSucc 74705, .ofNat 38236, .negSucc 24479, .ofNat 41134, .negSucc 72977, .ofNat 94358, .negSucc 84208, .ofNat 33248, .ofNat 53434, .negSucc 154250, .ofNat 235277, .negSucc 266323, .ofNat 239870, .negSucc 175418, .ofNat 104483, .negSucc 50368, .ofNat 19379, .negSucc 5813, .ofNat 1311, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 96, .ofNat 161, .negSucc 33, .negSucc 733, .ofNat 2737, .negSucc 6205, .ofNat 10285, .negSucc 12665, .ofNat 10110, .ofNat 347, .negSucc 20346, .ofNat 50247, .negSucc 90833, .ofNat 146372, .negSucc 225814, .ofNat 336221, .negSucc 466701, .ofNat 575160, .negSucc 598732, .ofNat 492174, .negSucc 265230, .negSucc 18066, .ofNat 278801, .negSucc 462345, .ofNat 547324, .negSucc 535242, .ofNat 445259, .negSucc 314009, .ofNat 185143, .negSucc 89673, .ofNat 34942, .negSucc 10661, .ofNat 2451, .negSucc 398, .ofNat 41, .negSucc 1]
noncomputable def poly12_43_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 37, .negSucc 119, .ofNat 294, .negSucc 538, .ofNat 655, .negSucc 149, .negSucc 1619, .ofNat 4807, .negSucc 7997, .ofNat 7509, .ofNat 1689, .negSucc 22665, .ofNat 52032, .negSucc 77661, .ofNat 82288, .negSucc 52862, .negSucc 10091, .ofNat 90857, .negSucc 166856, .ofNat 220979, .negSucc 249237, .ofNat 260045, .negSucc 267057, .ofNat 279278, .negSucc 292580, .ofNat 288888, .negSucc 247564, .ofNat 163783, .negSucc 58360, .negSucc 32549, .ofNat 81193, .negSucc 84757, .ofNat 61557, .negSucc 33860, .ofNat 14361, .negSucc 4654, .ofNat 1120, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 60, .ofNat 95, .negSucc 89, .ofNat 32, .ofNat 9, .ofNat 125, .negSucc 559, .ofNat 1151, .negSucc 1119, .negSucc 1204, .ofNat 7772, .negSucc 18471, .ofNat 28244, .negSucc 27714, .ofNat 10771, .ofNat 14645, .negSucc 23255, .negSucc 16440, .ofNat 123668, .negSucc 293423, .ofNat 495703, .negSucc 680650, .ofNat 790521, .negSucc 785206, .ofNat 670919, .negSucc 501929, .ofNat 344078, .negSucc 232070, .ofNat 160702, .negSucc 109552, .ofNat 67377, .negSucc 34826, .ofNat 14462, .negSucc 4659, .ofNat 1120, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 69, .ofNat 134, .negSucc 190, .ofNat 176, .ofNat 33, .negSucc 616, .ofNat 1747, .negSucc 3415, .ofNat 5302, .negSucc 6750, .ofNat 6768, .negSucc 3961, .negSucc 3048, .ofNat 14407, .negSucc 28009, .ofNat 40314, .negSucc 48036, .ofNat 47952, .negSucc 35545, .ofNat 7717, .ofNat 30047, .negSucc 61058, .ofNat 65871, .negSucc 33870, .negSucc 33461, .ofNat 125359, .negSucc 221486, .ofNat 292151, .negSucc 310154, .ofNat 269761, .negSucc 192671, .ofNat 112557, .negSucc 53312, .ofNat 20179, .negSucc 5965, .ofNat 1329, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 16, .negSucc 8, .negSucc 90, .ofNat 424, .negSucc 1133, .ofNat 2226, .negSucc 3303, .ofNat 3163, .ofNat 561, .negSucc 10949, .ofNat 29989, .negSucc 56264, .ofNat 84380, .negSucc 106635, .ofNat 114362, .negSucc 97274, .ofNat 45273, .ofNat 41925, .negSucc 142494, .ofNat 212539, .negSucc 204711, .ofNat 92199, .ofNat 118958, .negSucc 390284, .ofNat 656660, .negSucc 840791, .ofNat 883758, .negSucc 778639, .ofNat 577353, .negSucc 359220, .ofNat 186185, .negSucc 79474, .ofNat 27475, .negSucc 7504, .ofNat 1560, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly12_43_s36 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 87, .negSucc 281, .ofNat 667, .negSucc 1169, .ofNat 1428, .negSucc 735, .negSucc 1754, .ofNat 6552, .negSucc 13139, .ofNat 19627, .negSucc 23833, .ofNat 26667, .negSucc 35871, .ofNat 64707, .negSucc 121357, .ofNat 194542, .negSucc 250600, .ofNat 252386, .negSucc 188547, .ofNat 85963, .ofNat 8883, .negSucc 62280, .ofNat 69793, .negSucc 48497, .ofNat 21727, .negSucc 10659, .ofNat 29099, .negSucc 75371, .ofNat 128921, .negSucc 161596, .ofNat 157358, .negSucc 122276, .ofNat 76571, .negSucc 38589, .ofNat 15485, .negSucc 4843, .ofNat 1140, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 89, .negSucc 302, .ofNat 775, .negSucc 1520, .ofNat 2196, .negSucc 1790, .negSucc 1355, .ofNat 8715, .negSucc 19622, .ofNat 29100, .negSucc 27736, .ofNat 6182, .ofNat 36223, .negSucc 84290, .ofNat 109337, .negSucc 83453, .negSucc 2546, .ofNat 130779, .negSucc 263556, .ofNat 360857, .negSucc 398617, .ofNat 381388, .negSucc 343197, .ofNat 330502, .negSucc 371564, .ofNat 453352, .negSucc 527539, .ofNat 543661, .negSucc 482750, .ofNat 365815, .negSucc 235092, .ofNat 127061, .negSucc 57015, .ofNat 20844, .negSucc 6040, .ofNat 1333, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 16, .ofNat 78, .negSucc 242, .ofNat 565, .negSucc 1012, .ofNat 1369, .negSucc 1128, .negSucc 535, .ofNat 4652, .negSucc 11980, .ofNat 22311, .negSucc 33969, .ofNat 44056, .negSucc 49204, .ofNat 46316, .negSucc 33156, .ofNat 9280, .ofNat 23006, .negSucc 58520, .ofNat 90146, .negSucc 110476, .ofNat 114862, .negSucc 105564, .ofNat 92799, .negSucc 88903, .ofNat 100552, .negSucc 127707, .ofNat 167734, .negSucc 214532, .ofNat 253031, .negSucc 262301, .ofNat 231080, .negSucc 169420, .ofNat 101898, .negSucc 49607, .ofNat 19229, .negSucc 5795, .ofNat 1310, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly12_43_s39 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 28, .ofNat 149, .negSucc 514, .ofNat 1310, .negSucc 2524, .ofNat 3600, .negSucc 3149, .negSucc 904, .ofNat 10595, .negSucc 26509, .ofNat 46360, .negSucc 65377, .ofNat 81038, .negSucc 101013, .ofNat 145982, .negSucc 236677, .ofNat 367597, .negSucc 490460, .ofNat 532817, .negSucc 446776, .ofNat 247532, .negSucc 5480, .negSucc 199058, .ofNat 315979, .negSucc 334124, .ofNat 270519, .negSucc 160503, .ofNat 48672, .ofNat 27842, .negSucc 56313, .ofNat 49486, .negSucc 29880, .ofNat 13377, .negSucc 4482, .ofNat 1101, .negSucc 187, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s40 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 27, .ofNat 139, .negSucc 466, .ofNat 1169, .negSucc 2265, .ofNat 3384, .negSucc 3483, .ofNat 707, .ofNat 7476, .negSucc 23450, .ofNat 47885, .negSucc 78197, .ofNat 108563, .negSucc 131735, .ofNat 140924, .negSucc 130085, .ofNat 94134, .negSucc 31591, .negSucc 51696, .ofNat 142824, .negSucc 227601, .ofNat 296938, .negSucc 348321, .ofNat 382269, .negSucc 397536, .ofNat 389750, .negSucc 356376, .ofNat 304355, .negSucc 249953, .ofNat 206957, .negSucc 175328, .ofNat 144546, .negSucc 107488, .ofNat 67988, .negSucc 35243, .ofNat 14574, .negSucc 4675, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly12_43_s41 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 39, .ofNat 211, .negSucc 751, .ofNat 1997, .negSucc 4122, .ofNat 6652, .negSucc 7853, .ofNat 4305, .ofNat 9057, .negSucc 37744, .ofNat 84929, .negSucc 147999, .ofNat 217298, .negSucc 278773, .ofNat 318063, .negSucc 321622, .ofNat 275917, .negSucc 171043, .ofNat 9725, .ofNat 188678, .negSucc 397404, .ofNat 596139, .negSucc 773154, .ofNat 914496, .negSucc 995639, .ofNat 987581, .negSucc 874243, .ofNat 669645, .negSucc 421995, .ofNat 196304, .negSucc 42281, .negSucc 28960, .ofNat 40977, .negSucc 27853, .ofNat 13030, .negSucc 4444, .ofNat 1099, .negSucc 187, .ofNat 20, .negSucc 0]

noncomputable def poly12_43 : ℕ → List ℤ
  | 0 => poly12_43_s0
  | 1 => poly12_43_s1
  | 2 => poly12_43_s2
  | 3 => poly12_43_s3
  | 4 => poly12_43_s4
  | 5 => poly12_43_s5
  | 6 => poly12_43_s6
  | 7 => poly12_43_s7
  | 8 => poly12_43_s8
  | 9 => poly12_43_s9
  | 10 => poly12_43_s10
  | 11 => poly12_43_s11
  | 12 => poly12_43_s12
  | 13 => poly12_43_s13
  | 14 => poly12_43_s14
  | 15 => poly12_43_s15
  | 16 => poly12_43_s16
  | 17 => poly12_43_s17
  | 18 => poly12_43_s18
  | 19 => poly12_43_s19
  | 20 => poly12_43_s20
  | 21 => poly12_43_s21
  | 22 => poly12_43_s22
  | 23 => poly12_43_s23
  | 24 => poly12_43_s24
  | 25 => poly12_43_s25
  | 26 => poly12_43_s26
  | 27 => poly12_43_s27
  | 28 => poly12_43_s28
  | 29 => poly12_43_s29
  | 30 => poly12_43_s30
  | 31 => poly12_43_s31
  | 32 => poly12_43_s32
  | 33 => poly12_43_s33
  | 34 => poly12_43_s34
  | 35 => poly12_43_s35
  | 36 => poly12_43_s36
  | 37 => poly12_43_s37
  | 38 => poly12_43_s38
  | 39 => poly12_43_s39
  | 40 => poly12_43_s40
  | 41 => poly12_43_s41
  | 42 => []
  | 43 => polyD12_43
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit12_43 : OrbitCert where
  a := 12
  b := 43
  k := 0
  n := 42
  node := node12_43
  win := winIdx12_43
  lose := loseIdx12_43
  dist := dist12_43
  poly := poly12_43
  polyD := polyD12_43

theorem orbit12_43_graph : orbit12_43.checkGraph = true := by
  decide +kernel

theorem orbit12_43_harmonic_part1 :
    (List.range' 0 20).all orbit12_43.harmonicAt = true := by
  decide +kernel

theorem orbit12_43_harmonic_part2 :
    (List.range' 20 20).all orbit12_43.harmonicAt = true := by
  decide +kernel

theorem orbit12_43_harmonic_part3 :
    (List.range' 40 2).all orbit12_43.harmonicAt = true := by
  decide +kernel

theorem orbit12_43_harmonic : ∀ i < orbit12_43.n, orbit12_43.harmonicAt i = true := by
  intro i hi
  have hn : orbit12_43.n = 42 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 42)) with h | h | h
  · exact range'_all_apply orbit12_43_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit12_43_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit12_43_harmonic_part3 (by omega) (by omega)

theorem orbit12_43_excess :
    zpolyEq (orbit12_43.excessPoly 19 30 8)
      (zpolyShift 4 (zpolyMulOneSub2W polyR12_43)) = true := by
  decide +kernel

theorem polyR12_43_bern : bernCert polyR12_43 bernR12_43 = true := by
  decide +kernel

theorem polyD12_43_bern : bernCert polyD12_43 bernD12_43 = true := by
  decide +kernel

theorem polyR12_43_quarter : homogQuarter polyR12_43 = (257039533950170541804, 36) := by
  decide +kernel

theorem polyD12_43_quarter : homogQuarter polyD12_43 = (11429590515496256695667404, 43) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{12/43} ⊆ S_{12/43}`: the cap is obstructed. -/
theorem coarseGrid_subset_12_43 :
    CoarseGrid 43 ⊆ ReachableOneSubL ((12 : ℝ) / 43) := by
  have hmem : (12, 43) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (12, 43) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 12/43`. -/
theorem no_schweinsberg_12_43 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((12 : ℝ) / 43) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 12) (b := 43)
    (by omega) (by omega) coarseGrid_subset_12_43

theorem fortune_12_43_mem :
    ((20 : ℝ) / 43) ∈ Set.Ioo ((12 : ℝ) / 43) (1 - ((12 : ℝ) / 43)) := by
  constructor <;> norm_num

theorem stake_12_43_lt_boldStake :
    ((11 : ℝ) / 43) < boldStake ((12 : ℝ) / 43) ((20 : ℝ) / 43) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_12_43 :
    IsValidStake ((12 : ℝ) / 43) ((20 : ℝ) / 43) ((11 : ℝ) / 43) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR12_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR12_43 w :=
  zpolyEval_pos_of_bernCert polyR12_43_bern hw

lemma polyD12_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD12_43 w :=
  zpolyEval_pos_of_bernCert polyD12_43_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 12/43` at
`(20/43, 11/43)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_12_43_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((12 : ℝ) / 43) w Q) :
    bellmanExcess w Q ((20 : ℝ) / 43) ((11 : ℝ) / 43) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR12_43 w / zpolyEval polyD12_43 w :=
  orbit12_43.excess_eq orbit12_43_graph orbit12_43_harmonic
    (ix := 19) (ip := 30) (im := 8) (by decide) (by decide) (by decide)
    orbit12_43_excess
    (by rw [show orbit12_43.a = 12 from rfl, show orbit12_43.b = 43 from rfl]; norm_num)
    (by rw [show orbit12_43.node 19 = 20 from rfl, show orbit12_43.M = 43 from rfl]; norm_num)
    (by rw [show orbit12_43.node 30 = 31 from rfl, show orbit12_43.M = 43 from rfl]; norm_num)
    (by rw [show orbit12_43.node 8 = 9 from rfl, show orbit12_43.M = 43 from rfl]; norm_num)
    hw (polyD12_43_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_12_43_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((12 : ℝ) / 43) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((20 : ℝ) / 43) ((11 : ℝ) / 43) =
      2056316271601364334432 / 2857397628874064173916851 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_12_43_eq_rat hw hQ, zpolyEval_quarter polyR12_43_quarter,
    zpolyEval_quarter polyD12_43_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `11/43` strictly beats bold play at `20/43`. -/
theorem bellmanExcess_12_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((12 : ℝ) / 43) w Q) :
    0 < bellmanExcess w Q ((20 : ℝ) / 43) ((11 : ℝ) / 43) := by
  rw [bellmanExcess_12_43_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR12_43_pos hw
  have hD_pos := polyD12_43_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (12/43) w` has strictly positive
one-step Bellman excess at `(20/43, 11/43)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_12_43_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((12 : ℝ) / 43) w) ((20 : ℝ) / 43) ((11 : ℝ) / 43) :=
  bellmanExcess_12_43_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 12/43` (used in `Sturm50`). -/
theorem witness_12_43 :
    ∃ x s : ℝ, x ∈ DyadicOver 43 ∧ s ∈ DyadicOver 43 ∧
      0 < s ∧ s < boldStake ((12 : ℝ) / 43) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((12 : ℝ) / 43) w) x s :=
  ⟨((20 : ℝ) / 43), ((11 : ℝ) / 43),
    ⟨0, 20, by push_cast; norm_num⟩,
    ⟨0, 11, by push_cast; norm_num⟩,
    by norm_num, stake_12_43_lt_boldStake, fun _ hw => boldValue_12_43_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 12/43` (used in `Sturm50`). -/
theorem valid_witness_12_43 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((12 : ℝ) / 43) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((12 : ℝ) / 43) w) x s :=
  ⟨((20 : ℝ) / 43), ⟨by norm_num, by norm_num⟩, ((11 : ℝ) / 43), isValidStake_12_43,
    fun _ hw => boldValue_12_43_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

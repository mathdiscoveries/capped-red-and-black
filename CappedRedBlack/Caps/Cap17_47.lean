module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 17/47`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 23/47` and stake `s = 16/47` (bold stake `17/47`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 46 states `node i / 47`
(`47 = 2^0 · 47`). Each state's bold value is `poly i / D` with `D` of degree
46; the excess numerator is `w^7 (1 - 2w) R(w)` with `R` of degree 38. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node17_47 : ℕ → ℕ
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
  | 42 => 43
  | 43 => 44
  | 44 => 45
  | 45 => 46
  | 46 => 0
  | 47 => 47
  | _ => 0

noncomputable def winIdx17_47 : ℕ → ℕ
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
  | 12 => 25
  | 13 => 27
  | 14 => 29
  | 15 => 31
  | 16 => 33
  | 17 => 34
  | 18 => 35
  | 19 => 36
  | 20 => 37
  | 21 => 38
  | 22 => 39
  | 23 => 40
  | 24 => 41
  | 25 => 42
  | 26 => 43
  | 27 => 44
  | 28 => 45
  | 29 => 47
  | 30 => 47
  | 31 => 47
  | 32 => 47
  | 33 => 47
  | 34 => 47
  | 35 => 47
  | 36 => 47
  | 37 => 47
  | 38 => 47
  | 39 => 47
  | 40 => 47
  | 41 => 47
  | 42 => 47
  | 43 => 47
  | 44 => 47
  | 45 => 47
  | _ => 46

noncomputable def loseIdx17_47 : ℕ → ℕ
  | 0 => 46
  | 1 => 46
  | 2 => 46
  | 3 => 46
  | 4 => 46
  | 5 => 46
  | 6 => 46
  | 7 => 46
  | 8 => 46
  | 9 => 46
  | 10 => 46
  | 11 => 46
  | 12 => 46
  | 13 => 46
  | 14 => 46
  | 15 => 46
  | 16 => 46
  | 17 => 0
  | 18 => 1
  | 19 => 2
  | 20 => 3
  | 21 => 4
  | 22 => 5
  | 23 => 6
  | 24 => 7
  | 25 => 8
  | 26 => 9
  | 27 => 10
  | 28 => 11
  | 29 => 12
  | 30 => 14
  | 31 => 16
  | 32 => 18
  | 33 => 20
  | 34 => 22
  | 35 => 24
  | 36 => 26
  | 37 => 28
  | 38 => 30
  | 39 => 32
  | 40 => 34
  | 41 => 36
  | 42 => 38
  | 43 => 40
  | 44 => 42
  | 45 => 44
  | _ => 46

noncomputable def dist17_47 : ℕ → ℕ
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
  | _ => 0

/-- Common denominator `D` (degree 46) of every orbit value. -/
noncomputable def polyD17_47 : List ℤ := [.ofNat 1, .ofNat 0, .negSucc 0, .ofNat 0, .ofNat 4, .ofNat 4, .negSucc 34, .ofNat 72, .negSucc 96, .ofNat 149, .negSucc 295, .ofNat 503, .negSucc 598, .ofNat 392, .ofNat 313, .negSucc 1766, .ofNat 3908, .negSucc 5657, .ofNat 5006, .negSucc 151, .negSucc 9974, .ofNat 26591, .negSucc 50869, .ofNat 81272, .negSucc 112405, .ofNat 138953, .negSucc 159115, .ofNat 169092, .negSucc 151654, .ofNat 72774, .ofNat 104938, .negSucc 396001, .ofNat 765574, .negSucc 1121574, .ofNat 1344476, .negSucc 1350157, .ofNat 1143725, .negSucc 817151, .ofNat 490312, .negSucc 245156, .ofNat 100947, .negSucc 33648, .ofNat 8855, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 38). -/
noncomputable def polyR17_47 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 39, .negSucc 91, .ofNat 75, .ofNat 209, .negSucc 762, .ofNat 1065, .negSucc 479, .negSucc 819, .ofNat 1939, .negSucc 2514, .ofNat 2996, .negSucc 2912, .negSucc 453, .ofNat 10464, .negSucc 27545, .ofNat 47072, .negSucc 60950, .ofNat 62000, .negSucc 46789, .ofNat 11978, .ofNat 54905, .negSucc 177998, .ofNat 374360, .negSucc 620347, .ofNat 838607, .negSucc 934965, .ofNat 863838, .negSucc 662300, .ofNat 420564, .negSucc 219963, .ofNat 93822, .negSucc 32128, .ofNat 8625, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]

noncomputable def bernR17_47 : List ℕ := [3518335883, 152929288282, 3226185708440, 44014573525080, 436590352037104, 3356174551345888, 20811948213798272, 106996771005544960, 465168421046157824, 1735743049363482112, 5623170122553182208, 15959703239176949760, 39971642824699736064, 88855888604383739904, 176141781588672086016, 312546168272318922752, 497892897383143243776, 713717328887073210368, 922184290744723308544, 1075215929883087601664, 1131898800859834744832, 1075880647636335722496, 922852124868233658368, 713542423435024531456, 496423567176641806336, 309982806148598726656, 173148120116388429824, 86139943168184942592, 37956781931700944896, 14710188041620684800, 4969500308645347328, 1446788340287275008, 357625515667881984, 73578742605152256, 12258094360821760, 1588381985275904, 150152056668160, 9208409882624, 274877906944]

noncomputable def bernD17_47 : List ℕ := [63893286303231, 2939091169948626, 66144082935918604, 970539477014325416, 10440164031949834896, 87774064908066781664, 600441953123179379520, 3435548128656777080192, 16773449347720475991040, 70941648187034584766464, 262980711071543951467520, 862450772597763147649024, 2521144026653415652712448, 6609697088052473356558336, 15620073766152326088916992, 33413336335374406353092608, 64922737103647405023821824, 114909551027547159418634240, 185701099819401525456011264, 274531090387891530760192000, 371818790362886420295581696, 461868353555851299719741440, 526609046603046025579986944, 551362788109955682675982336, 530182705098852828132147200, 468142669191733104558997504, 379389476683361198769438720, 281965711607592448803471360, 191960954571940683059298304, 119530100623540762682851328, 67944820500960425269002240, 35173888878267397268570112, 16535401394968755148161024, 7034325600431503898050560, 2696587987496177697292288, 926794402498254011891712, 283825454008333240369152, 76867756037329282662400, 18239364710330819149824, 3747566930687812435968, 656758602150858194944, 96225994312444280832, 11466498902820126720, 1067423480430985216, 72814058037837824, 3236962232172544, 70368744177664]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly17_47_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 15, .ofNat 43, .negSucc 41, .negSucc 16, .ofNat 70, .negSucc 155, .ofNat 840, .negSucc 2956, .ofNat 6156, .negSucc 7996, .ofNat 5989, .negSucc 893, .negSucc 4001, .ofNat 8358, .negSucc 17684, .ofNat 38549, .negSucc 71715, .ofNat 111191, .negSucc 148295, .ofNat 175754, .negSucc 189730, .ofNat 187184, .negSucc 158272, .ofNat 86711, .ofNat 30238, .negSucc 160684, .ofNat 249813, .negSucc 261664, .ofNat 206818, .negSucc 127563, .ofNat 61918, .negSucc 23525, .ofNat 6877, .negSucc 1496, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 15, .ofNat 43, .negSucc 41, .negSucc 16, .ofNat 70, .negSucc 155, .ofNat 840, .negSucc 2956, .ofNat 6156, .negSucc 7996, .ofNat 5989, .negSucc 893, .negSucc 4001, .ofNat 8358, .negSucc 17684, .ofNat 38549, .negSucc 71715, .ofNat 111191, .negSucc 148295, .ofNat 175754, .negSucc 189730, .ofNat 187184, .negSucc 158272, .ofNat 86711, .ofNat 30238, .negSucc 160684, .ofNat 249813, .negSucc 261664, .ofNat 206818, .negSucc 127563, .ofNat 61918, .negSucc 23525, .ofNat 6877, .negSucc 1496, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 1, .negSucc 3, .ofNat 2, .ofNat 23, .negSucc 45, .ofNat 58, .negSucc 199, .ofNat 641, .negSucc 1165, .ofNat 1080, .ofNat 240, .negSucc 2776, .ofNat 5695, .negSucc 7126, .ofNat 4454, .ofNat 3717, .negSucc 15296, .ofNat 25396, .negSucc 29492, .ofNat 25317, .negSucc 13302, .negSucc 667, .ofNat 1761, .ofNat 29489, .negSucc 102445, .ofNat 203981, .negSucc 303061, .ofNat 368710, .negSucc 384083, .ofNat 348805, .negSucc 275858, .ofNat 187511, .negSucc 107503, .ofNat 50898, .negSucc 19436, .ofNat 5817, .negSucc 1310, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly17_47_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 15, .ofNat 43, .negSucc 41, .negSucc 16, .ofNat 70, .negSucc 155, .ofNat 840, .negSucc 2956, .ofNat 6156, .negSucc 7996, .ofNat 5989, .negSucc 893, .negSucc 4001, .ofNat 8358, .negSucc 17684, .ofNat 38549, .negSucc 71715, .ofNat 111191, .negSucc 148295, .ofNat 175754, .negSucc 189730, .ofNat 187184, .negSucc 158272, .ofNat 86711, .ofNat 30238, .negSucc 160684, .ofNat 249813, .negSucc 261664, .ofNat 206818, .negSucc 127563, .ofNat 61918, .negSucc 23525, .ofNat 6877, .negSucc 1496, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .negSucc 3, .ofNat 11, .ofNat 5, .negSucc 21, .negSucc 31, .ofNat 152, .negSucc 257, .ofNat 483, .negSucc 1315, .ofNat 3007, .negSucc 4671, .ofNat 4467, .negSucc 1113, .negSucc 4857, .ofNat 11495, .negSucc 16590, .ofNat 18462, .negSucc 16489, .ofNat 11197, .negSucc 3191, .negSucc 6991, .ofNat 16402, .negSucc 19896, .ofNat 19492, .negSucc 34585, .ofNat 94223, .negSucc 208883, .ofNat 347732, .negSucc 449805, .ofNat 465389, .negSucc 391339, .ofNat 269097, .negSucc 151128, .ofNat 68797, .negSucc 25022, .ofNat 7106, .negSucc 1518, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 1, .negSucc 3, .ofNat 2, .ofNat 23, .negSucc 45, .ofNat 58, .negSucc 199, .ofNat 641, .negSucc 1165, .ofNat 1080, .ofNat 240, .negSucc 2776, .ofNat 5695, .negSucc 7126, .ofNat 4454, .ofNat 3717, .negSucc 15296, .ofNat 25396, .negSucc 29492, .ofNat 25317, .negSucc 13302, .negSucc 667, .ofNat 1761, .ofNat 29489, .negSucc 102445, .ofNat 203981, .negSucc 303061, .ofNat 368710, .negSucc 384083, .ofNat 348805, .negSucc 275858, .ofNat 187511, .negSucc 107503, .ofNat 50898, .negSucc 19436, .ofNat 5817, .negSucc 1310, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly17_47_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .negSucc 5, .ofNat 10, .ofNat 5, .ofNat 10, .negSucc 150, .ofNat 386, .negSucc 504, .ofNat 414, .negSucc 327, .ofNat 297, .ofNat 204, .negSucc 1413, .ofNat 2120, .negSucc 465, .negSucc 3720, .ofNat 8243, .negSucc 10459, .ofNat 9445, .negSucc 6918, .ofNat 7771, .negSucc 19549, .ofNat 48997, .negSucc 97905, .ofNat 163849, .negSucc 243698, .ofNat 329214, .negSucc 394968, .ofNat 400175, .negSucc 318513, .ofNat 170850, .negSucc 19683, .negSucc 75868, .ofNat 99634, .negSucc 76702, .ofNat 42483, .negSucc 17708, .ofNat 5566, .negSucc 1287, .ofNat 208, .negSucc 20, .ofNat 1]
noncomputable def poly17_47_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 15, .ofNat 43, .negSucc 41, .negSucc 16, .ofNat 70, .negSucc 155, .ofNat 840, .negSucc 2956, .ofNat 6156, .negSucc 7996, .ofNat 5989, .negSucc 893, .negSucc 4001, .ofNat 8358, .negSucc 17684, .ofNat 38549, .negSucc 71715, .ofNat 111191, .negSucc 148295, .ofNat 175754, .negSucc 189730, .ofNat 187184, .negSucc 158272, .ofNat 86711, .ofNat 30238, .negSucc 160684, .ofNat 249813, .negSucc 261664, .ofNat 206818, .negSucc 127563, .ofNat 61918, .negSucc 23525, .ofNat 6877, .negSucc 1496, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 0, .ofNat 2, .ofNat 4, .negSucc 3, .negSucc 17, .ofNat 19, .ofNat 51, .negSucc 71, .negSucc 303, .ofNat 1339, .negSucc 2767, .ofNat 3929, .negSucc 4605, .ofNat 5316, .negSucc 5988, .ofNat 5102, .negSucc 2182, .ofNat 777, .negSucc 4933, .ofNat 10594, .negSucc 3758, .negSucc 28769, .ofNat 86391, .negSucc 152429, .ofNat 204241, .negSucc 229152, .ofNat 236270, .negSucc 250940, .ofNat 289163, .negSucc 335037, .ofNat 350234, .negSucc 309790, .ofNat 225474, .negSucc 133229, .ofNat 63211, .negSucc 23733, .ofNat 6898, .negSucc 1497, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .negSucc 3, .ofNat 11, .ofNat 5, .negSucc 21, .negSucc 31, .ofNat 152, .negSucc 257, .ofNat 483, .negSucc 1315, .ofNat 3007, .negSucc 4671, .ofNat 4467, .negSucc 1113, .negSucc 4857, .ofNat 11495, .negSucc 16590, .ofNat 18462, .negSucc 16489, .ofNat 11197, .negSucc 3191, .negSucc 6991, .ofNat 16402, .negSucc 19896, .ofNat 19492, .negSucc 34585, .ofNat 94223, .negSucc 208883, .ofNat 347732, .negSucc 449805, .ofNat 465389, .negSucc 391339, .ofNat 269097, .negSucc 151128, .ofNat 68797, .negSucc 25022, .ofNat 7106, .negSucc 1518, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 6, .negSucc 6, .ofNat 15, .negSucc 53, .ofNat 117, .negSucc 121, .negSucc 64, .ofNat 525, .negSucc 1267, .ofNat 2382, .negSucc 4105, .ofNat 6442, .negSucc 8300, .ofNat 7215, .negSucc 855, .negSucc 10428, .ofNat 22586, .negSucc 29070, .ofNat 23121, .negSucc 1241, .negSucc 33014, .ofNat 70448, .negSucc 103349, .ofNat 126741, .negSucc 128231, .ofNat 84582, .ofNat 18399, .negSucc 160862, .ofNat 292126, .negSucc 363068, .ofNat 355909, .negSucc 288096, .ofNat 195335, .negSucc 110699, .ofNat 51791, .negSucc 19603, .ofNat 5836, .negSucc 1311, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly17_47_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 1, .negSucc 3, .ofNat 2, .ofNat 23, .negSucc 45, .ofNat 58, .negSucc 199, .ofNat 641, .negSucc 1165, .ofNat 1080, .ofNat 240, .negSucc 2776, .ofNat 5695, .negSucc 7126, .ofNat 4454, .ofNat 3717, .negSucc 15296, .ofNat 25396, .negSucc 29492, .ofNat 25317, .negSucc 13302, .negSucc 667, .ofNat 1761, .ofNat 29489, .negSucc 102445, .ofNat 203981, .negSucc 303061, .ofNat 368710, .negSucc 384083, .ofNat 348805, .negSucc 275858, .ofNat 187511, .negSucc 107503, .ofNat 50898, .negSucc 19436, .ofNat 5817, .negSucc 1310, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly17_47_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .negSucc 3, .ofNat 3, .ofNat 3, .ofNat 21, .negSucc 116, .ofNat 256, .negSucc 328, .ofNat 226, .ofNat 132, .negSucc 818, .ofNat 1668, .negSucc 1912, .ofNat 632, .ofNat 2189, .negSucc 5928, .ofNat 10913, .negSucc 17708, .ofNat 23857, .negSucc 24477, .ofNat 18604, .negSucc 10938, .ofNat 2388, .ofNat 18780, .negSucc 70444, .ofNat 158942, .negSucc 265008, .ofNat 342142, .negSucc 333335, .ofNat 208212, .ofNat 1692, .negSucc 209239, .ofNat 327356, .negSucc 326990, .ofNat 245173, .negSucc 144210, .ofNat 67298, .negSucc 24793, .ofNat 7084, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .negSucc 5, .ofNat 10, .ofNat 5, .ofNat 10, .negSucc 150, .ofNat 386, .negSucc 504, .ofNat 414, .negSucc 327, .ofNat 297, .ofNat 204, .negSucc 1413, .ofNat 2120, .negSucc 465, .negSucc 3720, .ofNat 8243, .negSucc 10459, .ofNat 9445, .negSucc 6918, .ofNat 7771, .negSucc 19549, .ofNat 48997, .negSucc 97905, .ofNat 163849, .negSucc 243698, .ofNat 329214, .negSucc 394968, .ofNat 400175, .negSucc 318513, .ofNat 170850, .negSucc 19683, .negSucc 75868, .ofNat 99634, .negSucc 76702, .ofNat 42483, .negSucc 17708, .ofNat 5566, .negSucc 1287, .ofNat 208, .negSucc 20, .ofNat 1]
noncomputable def poly17_47_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 1, .ofNat 11, .negSucc 34, .ofNat 90, .negSucc 234, .ofNat 522, .negSucc 880, .ofNat 1058, .negSucc 692, .negSucc 558, .ofNat 2800, .negSucc 5347, .ofNat 6453, .negSucc 4100, .negSucc 3111, .ofNat 16690, .negSucc 38596, .ofNat 68157, .negSucc 99204, .ofNat 124354, .negSucc 141948, .ofNat 152280, .negSucc 142723, .ofNat 79867, .ofNat 77732, .negSucc 351176, .ofNat 712089, .negSucc 1071479, .ofNat 1307122, .negSucc 1328094, .ofNat 1133544, .negSucc 813561, .ofNat 489378, .negSucc 244987, .ofNat 100928, .negSucc 33647, .ofNat 8855, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_47_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 15, .ofNat 43, .negSucc 41, .negSucc 16, .ofNat 70, .negSucc 155, .ofNat 840, .negSucc 2956, .ofNat 6156, .negSucc 7996, .ofNat 5989, .negSucc 893, .negSucc 4001, .ofNat 8358, .negSucc 17684, .ofNat 38549, .negSucc 71715, .ofNat 111191, .negSucc 148295, .ofNat 175754, .negSucc 189730, .ofNat 187184, .negSucc 158272, .ofNat 86711, .ofNat 30238, .negSucc 160684, .ofNat 249813, .negSucc 261664, .ofNat 206818, .negSucc 127563, .ofNat 61918, .negSucc 23525, .ofNat 6877, .negSucc 1496, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 16, .ofNat 22, .ofNat 15, .negSucc 73, .ofNat 93, .negSucc 211, .ofNat 924, .negSucc 2535, .ofNat 4219, .negSucc 4169, .ofNat 1506, .ofNat 2379, .negSucc 5530, .ofNat 8485, .negSucc 14205, .ofNat 24495, .negSucc 37245, .ofNat 47354, .negSucc 50071, .ofNat 44410, .negSucc 32914, .ofNat 15316, .ofNat 16159, .negSucc 66221, .ofNat 115671, .negSucc 117787, .ofNat 27087, .ofNat 161424, .negSucc 397331, .ofNat 596679, .negSucc 685878, .ofNat 640753, .negSucc 496094, .ofNat 319560, .negSucc 170522, .ofNat 74612, .negSucc 26333, .ofNat 7315, .negSucc 1539, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 0, .ofNat 2, .ofNat 4, .negSucc 3, .negSucc 17, .ofNat 19, .ofNat 51, .negSucc 71, .negSucc 303, .ofNat 1339, .negSucc 2767, .ofNat 3929, .negSucc 4605, .ofNat 5316, .negSucc 5988, .ofNat 5102, .negSucc 2182, .ofNat 777, .negSucc 4933, .ofNat 10594, .negSucc 3758, .negSucc 28769, .ofNat 86391, .negSucc 152429, .ofNat 204241, .negSucc 229152, .ofNat 236270, .negSucc 250940, .ofNat 289163, .negSucc 335037, .ofNat 350234, .negSucc 309790, .ofNat 225474, .negSucc 133229, .ofNat 63211, .negSucc 23733, .ofNat 6898, .negSucc 1497, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 0, .negSucc 9, .ofNat 8, .ofNat 31, .negSucc 74, .ofNat 68, .negSucc 64, .ofNat 192, .negSucc 451, .ofNat 720, .negSucc 808, .ofNat 154, .ofNat 2162, .negSucc 5881, .ofNat 8233, .negSucc 5937, .negSucc 1236, .ofNat 11216, .negSucc 23733, .ofNat 39718, .negSucc 55970, .ofNat 66658, .negSucc 73872, .ofNat 91238, .negSucc 129805, .ofNat 178941, .negSucc 200909, .ofNat 144393, .ofNat 25940, .negSucc 293062, .ofNat 572810, .negSucc 751028, .ofNat 757267, .negSucc 611571, .ofNat 401146, .negSucc 214147, .ofNat 92511, .negSucc 31919, .ofNat 8604, .negSucc 1747, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly17_47_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .negSucc 3, .ofNat 11, .ofNat 5, .negSucc 21, .negSucc 31, .ofNat 152, .negSucc 257, .ofNat 483, .negSucc 1315, .ofNat 3007, .negSucc 4671, .ofNat 4467, .negSucc 1113, .negSucc 4857, .ofNat 11495, .negSucc 16590, .ofNat 18462, .negSucc 16489, .ofNat 11197, .negSucc 3191, .negSucc 6991, .ofNat 16402, .negSucc 19896, .ofNat 19492, .negSucc 34585, .ofNat 94223, .negSucc 208883, .ofNat 347732, .negSucc 449805, .ofNat 465389, .negSucc 391339, .ofNat 269097, .negSucc 151128, .ofNat 68797, .negSucc 25022, .ofNat 7106, .negSucc 1518, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 11, .ofNat 6, .ofNat 17, .negSucc 21, .negSucc 0, .negSucc 115, .ofNat 659, .negSucc 1580, .ofNat 2135, .negSucc 1435, .negSucc 321, .ofNat 1744, .negSucc 2019, .ofNat 2557, .negSucc 5990, .ofNat 13498, .negSucc 23595, .ofNat 33733, .negSucc 42929, .ofNat 52350, .negSucc 61836, .ofNat 65885, .negSucc 56908, .ofNat 35985, .negSucc 17435, .ofNat 16431, .negSucc 29255, .ofNat 27230, .ofNat 25900, .negSucc 142994, .ofNat 292701, .negSucc 411021, .ofNat 443041, .negSucc 381123, .ofNat 265505, .negSucc 150194, .ofNat 68628, .negSucc 25003, .ofNat 7105, .negSucc 1518, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 6, .negSucc 6, .ofNat 15, .negSucc 53, .ofNat 117, .negSucc 121, .negSucc 64, .ofNat 525, .negSucc 1267, .ofNat 2382, .negSucc 4105, .ofNat 6442, .negSucc 8300, .ofNat 7215, .negSucc 855, .negSucc 10428, .ofNat 22586, .negSucc 29070, .ofNat 23121, .negSucc 1241, .negSucc 33014, .ofNat 70448, .negSucc 103349, .ofNat 126741, .negSucc 128231, .ofNat 84582, .ofNat 18399, .negSucc 160862, .ofNat 292126, .negSucc 363068, .ofNat 355909, .negSucc 288096, .ofNat 195335, .negSucc 110699, .ofNat 51791, .negSucc 19603, .ofNat 5836, .negSucc 1311, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly17_47_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .negSucc 2, .negSucc 2, .ofNat 30, .negSucc 62, .ofNat 71, .negSucc 85, .ofNat 223, .negSucc 608, .ofNat 1242, .negSucc 1691, .ofNat 928, .ofNat 1886, .negSucc 5818, .ofNat 8003, .negSucc 5886, .negSucc 1034, .ofNat 12825, .negSucc 31059, .ofNat 56447, .negSucc 84817, .ofNat 109083, .negSucc 126385, .ofNat 139787, .negSucc 149113, .ofNat 138873, .negSucc 74545, .negSucc 84967, .ofNat 355213, .negSucc 688925, .ofNat 973806, .negSucc 1090958, .ofNat 996151, .negSucc 749286, .ofNat 465458, .negSucc 238069, .ofNat 99429, .negSucc 33418, .ofNat 8833, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_47_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 1, .negSucc 3, .ofNat 2, .ofNat 23, .negSucc 45, .ofNat 58, .negSucc 199, .ofNat 641, .negSucc 1165, .ofNat 1080, .ofNat 240, .negSucc 2776, .ofNat 5695, .negSucc 7126, .ofNat 4454, .ofNat 3717, .negSucc 15296, .ofNat 25396, .negSucc 29492, .ofNat 25317, .negSucc 13302, .negSucc 667, .ofNat 1761, .ofNat 29489, .negSucc 102445, .ofNat 203981, .negSucc 303061, .ofNat 368710, .negSucc 384083, .ofNat 348805, .negSucc 275858, .ofNat 187511, .negSucc 107503, .ofNat 50898, .negSucc 19436, .ofNat 5817, .negSucc 1310, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly17_47_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 3, .negSucc 7, .negSucc 3, .ofNat 25, .negSucc 17, .negSucc 3, .negSucc 30, .ofNat 97, .negSucc 83, .ofNat 46, .ofNat 62, .negSucc 1171, .ofNat 4474, .negSucc 8753, .ofNat 9724, .negSucc 4541, .negSucc 3901, .ofNat 10574, .negSucc 15544, .ofNat 23625, .negSucc 37709, .ofNat 57941, .negSucc 86432, .ofNat 125339, .negSucc 169400, .ofNat 205933, .negSucc 220236, .ofNat 196839, .negSucc 127142, .ofNat 32269, .ofNat 30428, .negSucc 9523, .negSucc 85254, .ofNat 184848, .negSucc 223348, .ofNat 190173, .negSucc 122183, .ofNat 60650, .negSucc 23318, .ofNat 6856, .negSucc 1495, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .negSucc 3, .ofNat 3, .ofNat 3, .ofNat 21, .negSucc 116, .ofNat 256, .negSucc 328, .ofNat 226, .ofNat 132, .negSucc 818, .ofNat 1668, .negSucc 1912, .ofNat 632, .ofNat 2189, .negSucc 5928, .ofNat 10913, .negSucc 17708, .ofNat 23857, .negSucc 24477, .ofNat 18604, .negSucc 10938, .ofNat 2388, .ofNat 18780, .negSucc 70444, .ofNat 158942, .negSucc 265008, .ofNat 342142, .negSucc 333335, .ofNat 208212, .ofNat 1692, .negSucc 209239, .ofNat 327356, .negSucc 326990, .ofNat 245173, .negSucc 144210, .ofNat 67298, .negSucc 24793, .ofNat 7084, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 5, .ofNat 2, .ofNat 6, .ofNat 21, .negSucc 88, .ofNat 139, .negSucc 198, .ofNat 476, .negSucc 1084, .ofNat 1680, .negSucc 1576, .ofNat 331, .ofNat 1824, .negSucc 3924, .ofNat 4756, .negSucc 4018, .ofNat 3014, .negSucc 2763, .ofNat 856, .ofNat 7841, .negSucc 25533, .ofNat 48464, .negSucc 71765, .ofNat 94207, .negSucc 111899, .ofNat 106250, .negSucc 43472, .negSucc 107105, .ofNat 346133, .negSucc 625823, .ofNat 857205, .negSucc 951062, .ofNat 872630, .negSucc 665667, .ofNat 421476, .negSucc 220131, .ofNat 93841, .negSucc 32129, .ofNat 8625, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly17_47_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .negSucc 5, .ofNat 10, .ofNat 5, .ofNat 10, .negSucc 150, .ofNat 386, .negSucc 504, .ofNat 414, .negSucc 327, .ofNat 297, .ofNat 204, .negSucc 1413, .ofNat 2120, .negSucc 465, .negSucc 3720, .ofNat 8243, .negSucc 10459, .ofNat 9445, .negSucc 6918, .ofNat 7771, .negSucc 19549, .ofNat 48997, .negSucc 97905, .ofNat 163849, .negSucc 243698, .ofNat 329214, .negSucc 394968, .ofNat 400175, .negSucc 318513, .ofNat 170850, .negSucc 19683, .negSucc 75868, .ofNat 99634, .negSucc 76702, .ofNat 42483, .negSucc 17708, .ofNat 5566, .negSucc 1287, .ofNat 208, .negSucc 20, .ofNat 1]
noncomputable def poly17_47_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 6, .negSucc 0, .ofNat 14, .negSucc 14, .ofNat 37, .negSucc 209, .ofNat 631, .negSucc 1123, .ofNat 1220, .negSucc 492, .negSucc 1211, .ofNat 3937, .negSucc 7508, .ofNat 10968, .negSucc 12916, .ofNat 13122, .negSucc 12371, .ofNat 9153, .ofNat 2241, .negSucc 28233, .ofNat 71064, .negSucc 127229, .ofNat 187754, .negSucc 239263, .ofNat 267901, .negSucc 261674, .ofNat 206181, .negSucc 84346, .negSucc 106911, .ofNat 337018, .negSucc 546352, .ofNat 675678, .negSucc 694239, .ofNat 609176, .negSucc 458525, .ofNat 293875, .negSucc 158211, .ofNat 70315, .negSucc 25252, .ofNat 7128, .negSucc 1519, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s29 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 1, .ofNat 11, .negSucc 34, .ofNat 90, .negSucc 234, .ofNat 522, .negSucc 880, .ofNat 1058, .negSucc 692, .negSucc 558, .ofNat 2800, .negSucc 5347, .ofNat 6453, .negSucc 4100, .negSucc 3111, .ofNat 16690, .negSucc 38596, .ofNat 68157, .negSucc 99204, .ofNat 124354, .negSucc 141948, .ofNat 152280, .negSucc 142723, .ofNat 79867, .ofNat 77732, .negSucc 351176, .ofNat 712089, .negSucc 1071479, .ofNat 1307122, .negSucc 1328094, .ofNat 1133544, .negSucc 813561, .ofNat 489378, .negSucc 244987, .ofNat 100928, .negSucc 33647, .ofNat 8855, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_47_s30 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 1, .ofNat 9, .negSucc 24, .ofNat 26, .ofNat 28, .negSucc 175, .ofNat 461, .negSucc 899, .ofNat 1340, .negSucc 1358, .ofNat 447, .ofNat 1592, .negSucc 4239, .ofNat 6143, .negSucc 5547, .ofNat 837, .ofNat 9827, .negSucc 28695, .ofNat 55884, .negSucc 86089, .ofNat 111153, .negSucc 127349, .ofNat 135113, .negSucc 125911, .ofNat 70936, .ofNat 70639, .negSucc 323970, .ofNat 667264, .negSucc 1017994, .ofNat 1257027, .negSucc 1290740, .ofNat 1111481, .negSucc 803380, .ofNat 485788, .negSucc 244053, .ofNat 100759, .negSucc 33628, .ofNat 8854, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_47_s31 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 15, .ofNat 43, .negSucc 41, .negSucc 16, .ofNat 70, .negSucc 155, .ofNat 840, .negSucc 2956, .ofNat 6156, .negSucc 7996, .ofNat 5989, .negSucc 893, .negSucc 4001, .ofNat 8358, .negSucc 17684, .ofNat 38549, .negSucc 71715, .ofNat 111191, .negSucc 148295, .ofNat 175754, .negSucc 189730, .ofNat 187184, .negSucc 158272, .ofNat 86711, .ofNat 30238, .negSucc 160684, .ofNat 249813, .negSucc 261664, .ofNat 206818, .negSucc 127563, .ofNat 61918, .negSucc 23525, .ofNat 6877, .negSucc 1496, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s32 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 1, .negSucc 5, .ofNat 22, .negSucc 11, .negSucc 33, .ofNat 46, .ofNat 16, .negSucc 38, .negSucc 140, .ofNat 573, .negSucc 1136, .ofNat 1276, .ofNat 241, .negSucc 4135, .ofNat 8457, .negSucc 9164, .ofNat 4549, .ofNat 2478, .negSucc 8358, .ofNat 12582, .negSucc 14416, .ofNat 10223, .negSucc 1577, .ofNat 5995, .negSucc 51951, .ofNat 157092, .negSucc 307076, .ofNat 450241, .negSucc 514454, .ofNat 446571, .negSucc 255701, .ofNat 20637, .ofNat 158138, .negSucc 225113, .ofNat 195566, .negSucc 124981, .ofNat 61502, .negSucc 23483, .ofNat 6875, .negSucc 1496, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 16, .ofNat 22, .ofNat 15, .negSucc 73, .ofNat 93, .negSucc 211, .ofNat 924, .negSucc 2535, .ofNat 4219, .negSucc 4169, .ofNat 1506, .ofNat 2379, .negSucc 5530, .ofNat 8485, .negSucc 14205, .ofNat 24495, .negSucc 37245, .ofNat 47354, .negSucc 50071, .ofNat 44410, .negSucc 32914, .ofNat 15316, .ofNat 16159, .negSucc 66221, .ofNat 115671, .negSucc 117787, .ofNat 27087, .ofNat 161424, .negSucc 397331, .ofNat 596679, .negSucc 685878, .ofNat 640753, .negSucc 496094, .ofNat 319560, .negSucc 170522, .ofNat 74612, .negSucc 26333, .ofNat 7315, .negSucc 1539, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 1, .negSucc 20, .ofNat 37, .negSucc 7, .ofNat 13, .negSucc 328, .ofNat 1252, .negSucc 2541, .ofNat 2933, .negSucc 808, .negSucc 3796, .ofNat 8164, .negSucc 8883, .ofNat 4700, .ofNat 3885, .negSucc 17293, .ofNat 36637, .negSucc 59992, .ofNat 81495, .negSucc 96515, .ofNat 107057, .negSucc 119808, .ofNat 136332, .negSucc 140644, .ofNat 94516, .ofNat 44179, .negSucc 278564, .ofNat 541157, .negSucc 720288, .ofNat 736952, .negSucc 601712, .ofNat 397593, .negSucc 213215, .ofNat 92342, .negSucc 31900, .ofNat 8603, .negSucc 1747, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly17_47_s35 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .ofNat 0, .negSucc 10, .ofNat 8, .ofNat 33, .negSucc 77, .ofNat 86, .negSucc 123, .ofNat 277, .negSucc 476, .ofNat 633, .negSucc 582, .negSucc 841, .ofNat 5959, .negSucc 14994, .ofNat 22386, .negSucc 19923, .ofNat 5646, .ofNat 14324, .negSucc 36093, .ofNat 65761, .negSucc 112204, .ofNat 176923, .negSucc 256779, .ofNat 350725, .negSucc 453855, .ofNat 544426, .negSucc 577824, .ofNat 489850, .negSucc 219043, .negSucc 236589, .ofNat 763733, .negSucc 1161526, .ofNat 1268745, .negSucc 1080054, .ofNat 735528, .negSucc 403629, .ofNat 177955, .negSucc 62322, .ofNat 16978, .negSucc 3473, .ofNat 503, .negSucc 45, .ofNat 2]
noncomputable def poly17_47_s36 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .negSucc 5, .ofNat 12, .ofNat 8, .negSucc 19, .negSucc 37, .ofNat 131, .negSucc 188, .ofNat 379, .negSucc 1057, .ofNat 2166, .negSucc 2864, .ofNat 2221, .negSucc 273, .negSucc 1840, .ofNat 3023, .negSucc 3768, .ofNat 6881, .negSucc 15752, .ofNat 30211, .negSucc 43884, .ofNat 47897, .negSucc 38407, .ofNat 18723, .ofNat 6857, .negSucc 37014, .ofNat 66495, .negSucc 76948, .ofNat 41305, .ofNat 57237, .negSucc 206382, .ofNat 361454, .negSucc 463791, .ofNat 473535, .negSucc 394572, .ofNat 269992, .negSucc 151295, .ofNat 68816, .negSucc 25023, .ofNat 7106, .negSucc 1518, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 5, .negSucc 12, .ofNat 6, .ofNat 19, .negSucc 24, .ofNat 17, .negSucc 174, .ofNat 744, .negSucc 1605, .ofNat 2048, .negSucc 1209, .negSucc 1317, .ofNat 5541, .negSucc 11132, .ofNat 16710, .negSucc 19976, .ofNat 20381, .negSucc 20487, .ofNat 21373, .negSucc 16886, .negSucc 3883, .ofNat 48428, .negSucc 117021, .ofNat 202578, .negSucc 288064, .ofNat 348049, .negSucc 360483, .ofNat 316201, .negSucc 217753, .ofNat 82373, .ofNat 47928, .negSucc 117796, .ofNat 100456, .negSucc 25441, .negSucc 46741, .ofNat 76023, .negSucc 64750, .ofNat 38225, .negSucc 16629, .ofNat 5379, .negSucc 1267, .ofNat 207, .negSucc 20, .ofNat 1]
noncomputable def poly17_47_s38 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 3, .ofNat 4, .ofNat 0, .ofNat 15, .negSucc 68, .ofNat 123, .negSucc 94, .negSucc 54, .ofNat 341, .negSucc 857, .ofNat 1641, .negSucc 2306, .ofNat 2119, .negSucc 621, .negSucc 1923, .ofNat 4725, .negSucc 6684, .ofNat 6233, .negSucc 984, .negSucc 11931, .ofNat 33710, .negSucc 60701, .ofNat 84837, .negSucc 99549, .ofNat 103347, .negSucc 91932, .ofNat 45193, .ofNat 72477, .negSucc 289671, .ofNat 595233, .negSucc 919684, .ofNat 1153447, .negSucc 1203291, .ofNat 1052064, .negSucc 771136, .ofNat 472017, .negSucc 239529, .ofNat 99656, .negSucc 33440, .ofNat 8834, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly17_47_s39 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .negSucc 1, .ofNat 0, .ofNat 32, .negSucc 68, .ofNat 50, .negSucc 16, .ofNat 119, .negSucc 350, .ofNat 401, .ofNat 115, .negSucc 1317, .ofNat 2726, .negSucc 2801, .negSucc 468, .ofNat 6935, .negSucc 12615, .ofNat 13562, .negSucc 12045, .ofNat 15754, .negSucc 29928, .ofNat 54273, .negSucc 87765, .ofNat 127152, .negSucc 151542, .ofNat 111145, .ofNat 57389, .negSucc 391394, .ofNat 862256, .negSucc 1360697, .ofNat 1726600, .negSucc 1823847, .ofNat 1620815, .negSucc 1212656, .ofNat 760473, .negSucc 396471, .ofNat 169764, .negSucc 58672, .ofNat 15961, .negSucc 3289, .ofNat 483, .negSucc 44, .ofNat 2]
noncomputable def poly17_47_s40 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 5, .ofNat 3, .ofNat 5, .ofNat 7, .negSucc 40, .ofNat 53, .negSucc 38, .ofNat 104, .negSucc 274, .ofNat 161, .ofNat 982, .negSucc 3401, .ofNat 5788, .negSucc 5508, .ofNat 920, .ofNat 6303, .negSucc 12041, .ofNat 13432, .negSucc 10789, .ofNat 5412, .ofNat 3061, .negSucc 15357, .ofNat 29082, .negSucc 39057, .ofNat 44457, .negSucc 57773, .ofNat 104486, .negSucc 204202, .ofNat 340099, .negSucc 446338, .ofNat 442830, .negSucc 301852, .ofNat 83030, .ofNat 107083, .negSucc 194939, .ofNat 182154, .negSucc 120496, .ofNat 60401, .negSucc 23295, .ofNat 6855, .negSucc 1495, .ofNat 229, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s41 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 7, .negSucc 1, .ofNat 22, .ofNat 0, .negSucc 62, .ofNat 54, .ofNat 72, .negSucc 170, .ofNat 272, .negSucc 933, .ofNat 2625, .negSucc 4638, .ofNat 5399, .negSucc 4261, .ofNat 2341, .negSucc 793, .negSucc 1785, .ofNat 10498, .negSucc 32608, .ofNat 72555, .negSucc 124965, .ofNat 173054, .negSucc 198710, .ofNat 196084, .negSucc 170981, .ofNat 125220, .negSucc 48144, .negSucc 70669, .ofNat 223192, .negSucc 380069, .ofNat 501954, .negSucc 553737, .ofNat 519230, .negSucc 412830, .ofNat 275617, .negSucc 152586, .ofNat 69024, .negSucc 25044, .ofNat 7107, .negSucc 1518, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s42 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 4, .ofNat 8, .ofNat 0, .ofNat 19, .negSucc 118, .ofNat 264, .negSucc 314, .ofNat 189, .ofNat 100, .negSucc 695, .ofNat 1900, .negSucc 3555, .ofNat 4739, .negSucc 4507, .ofNat 2606, .ofNat 991, .negSucc 6403, .ofNat 12766, .negSucc 17192, .ofNat 15644, .negSucc 5227, .negSucc 13139, .ofNat 33133, .negSucc 45433, .ofNat 43781, .negSucc 26187, .negSucc 14528, .ofNat 100058, .negSucc 257210, .ofNat 488903, .negSucc 749343, .ofNat 951557, .negSucc 1012262, .ofNat 905198, .negSucc 679475, .ofNat 426002, .negSucc 221234, .ofNat 94029, .negSucc 32149, .ofNat 8626, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly17_47_s43 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 0, .negSucc 7, .ofNat 9, .ofNat 6, .ofNat 6, .negSucc 82, .ofNat 166, .negSucc 188, .ofNat 292, .negSucc 674, .ofNat 939, .ofNat 222, .negSucc 3991, .ofNat 9503, .negSucc 13063, .ofNat 10337, .negSucc 274, .negSucc 13338, .ofNat 25322, .negSucc 34196, .ofNat 42793, .negSucc 53220, .ofNat 62853, .negSucc 67965, .ofNat 70813, .negSucc 75600, .ofNat 66861, .ofNat 10605, .negSucc 235914, .ofNat 649240, .negSucc 1182439, .ofNat 1654743, .negSucc 1866257, .ofNat 1729359, .negSucc 1326104, .ofNat 841702, .negSucc 440057, .ofNat 187661, .negSucc 64258, .ofNat 17250, .negSucc 3497, .ofNat 504, .negSucc 45, .ofNat 2]
noncomputable def poly17_47_s44 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 4, .negSucc 3, .ofNat 13, .negSucc 3, .ofNat 23, .negSucc 172, .ofNat 455, .negSucc 675, .ofNat 653, .negSucc 384, .negSucc 292, .ofNat 1997, .negSucc 5063, .ofNat 8608, .negSucc 11013, .ofNat 11022, .negSucc 7272, .negSucc 2388, .ofNat 19018, .negSucc 39933, .ofNat 59428, .negSucc 71741, .ofNat 73360, .negSucc 66132, .ofNat 60386, .negSucc 69900, .ofNat 99123, .negSucc 139995, .ofNat 187361, .negSucc 252330, .ofNat 350112, .negSucc 472672, .ofNat 579326, .negSucc 619343, .ofNat 567303, .negSucc 440948, .ofNat 288326, .negSucc 156924, .ofNat 70107, .negSucc 25231, .ofNat 7127, .negSucc 1519, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly17_47_s45 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 8, .ofNat 0, .ofNat 17, .negSucc 12, .ofNat 31, .negSucc 230, .ofNat 700, .negSucc 1227, .ofNat 1478, .negSucc 1333, .ofNat 595, .ofNat 1691, .negSucc 6668, .ofNat 13985, .negSucc 21388, .ofNat 25944, .negSucc 23952, .ofNat 9890, .ofNat 21255, .negSucc 68926, .ofNat 125953, .negSucc 182039, .ofNat 226374, .negSucc 251898, .ofNat 265472, .negSucc 289402, .ofNat 338116, .negSucc 390773, .ofNat 400131, .negSucc 334753, .ofNat 206441, .negSucc 57210, .negSucc 69575, .ofNat 145806, .negSucc 163510, .ofNat 135473, .negSucc 87876, .ofNat 45061, .negSucc 18124, .ofNat 5608, .negSucc 1289, .ofNat 208, .negSucc 20, .ofNat 1]

noncomputable def poly17_47 : ℕ → List ℤ
  | 0 => poly17_47_s0
  | 1 => poly17_47_s1
  | 2 => poly17_47_s2
  | 3 => poly17_47_s3
  | 4 => poly17_47_s4
  | 5 => poly17_47_s5
  | 6 => poly17_47_s6
  | 7 => poly17_47_s7
  | 8 => poly17_47_s8
  | 9 => poly17_47_s9
  | 10 => poly17_47_s10
  | 11 => poly17_47_s11
  | 12 => poly17_47_s12
  | 13 => poly17_47_s13
  | 14 => poly17_47_s14
  | 15 => poly17_47_s15
  | 16 => poly17_47_s16
  | 17 => poly17_47_s17
  | 18 => poly17_47_s18
  | 19 => poly17_47_s19
  | 20 => poly17_47_s20
  | 21 => poly17_47_s21
  | 22 => poly17_47_s22
  | 23 => poly17_47_s23
  | 24 => poly17_47_s24
  | 25 => poly17_47_s25
  | 26 => poly17_47_s26
  | 27 => poly17_47_s27
  | 28 => poly17_47_s28
  | 29 => poly17_47_s29
  | 30 => poly17_47_s30
  | 31 => poly17_47_s31
  | 32 => poly17_47_s32
  | 33 => poly17_47_s33
  | 34 => poly17_47_s34
  | 35 => poly17_47_s35
  | 36 => poly17_47_s36
  | 37 => poly17_47_s37
  | 38 => poly17_47_s38
  | 39 => poly17_47_s39
  | 40 => poly17_47_s40
  | 41 => poly17_47_s41
  | 42 => poly17_47_s42
  | 43 => poly17_47_s43
  | 44 => poly17_47_s44
  | 45 => poly17_47_s45
  | 46 => []
  | 47 => polyD17_47
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit17_47 : OrbitCert where
  a := 17
  b := 47
  k := 0
  n := 46
  node := node17_47
  win := winIdx17_47
  lose := loseIdx17_47
  dist := dist17_47
  poly := poly17_47
  polyD := polyD17_47

theorem orbit17_47_graph : orbit17_47.checkGraph = true := by
  decide +kernel

theorem orbit17_47_harmonic_part1 :
    (List.range' 0 20).all orbit17_47.harmonicAt = true := by
  decide +kernel

theorem orbit17_47_harmonic_part2 :
    (List.range' 20 20).all orbit17_47.harmonicAt = true := by
  decide +kernel

theorem orbit17_47_harmonic_part3 :
    (List.range' 40 6).all orbit17_47.harmonicAt = true := by
  decide +kernel

theorem orbit17_47_harmonic : ∀ i < orbit17_47.n, orbit17_47.harmonicAt i = true := by
  intro i hi
  have hn : orbit17_47.n = 46 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 46)) with h | h | h
  · exact range'_all_apply orbit17_47_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit17_47_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit17_47_harmonic_part3 (by omega) (by omega)

theorem orbit17_47_excess :
    zpolyEq (orbit17_47.excessPoly 22 38 6)
      (zpolyShift 7 (zpolyMulOneSub2W polyR17_47)) = true := by
  decide +kernel

theorem polyR17_47_bern : bernCert polyR17_47 bernR17_47 = true := by
  decide +kernel

theorem polyD17_47_bern : bernCert polyD17_47 bernD17_47 = true := by
  decide +kernel

theorem polyR17_47_quarter : homogQuarter polyR17_47 = (35279353057212126436500, 39) := by
  decide +kernel

theorem polyD17_47_quarter : homogQuarter polyD17_47 = (18851887489158525811768975060, 47) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{17/47} ⊆ S_{17/47}`: the cap is obstructed. -/
theorem coarseGrid_subset_17_47 :
    CoarseGrid 47 ⊆ ReachableOneSubL ((17 : ℝ) / 47) := by
  have hmem : (17, 47) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (17, 47) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 17/47`. -/
theorem no_schweinsberg_17_47 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((17 : ℝ) / 47) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 17) (b := 47)
    (by omega) (by omega) coarseGrid_subset_17_47

theorem fortune_17_47_mem :
    ((23 : ℝ) / 47) ∈ Set.Ioo ((17 : ℝ) / 47) (1 - ((17 : ℝ) / 47)) := by
  constructor <;> norm_num

theorem stake_17_47_lt_boldStake :
    ((16 : ℝ) / 47) < boldStake ((17 : ℝ) / 47) ((23 : ℝ) / 47) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_17_47 :
    IsValidStake ((17 : ℝ) / 47) ((23 : ℝ) / 47) ((16 : ℝ) / 47) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR17_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR17_47 w :=
  zpolyEval_pos_of_bernCert polyR17_47_bern hw

lemma polyD17_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD17_47 w :=
  zpolyEval_pos_of_bernCert polyD17_47_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 17/47` at
`(23/47, 16/47)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_17_47_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((17 : ℝ) / 47) w Q) :
    bellmanExcess w Q ((23 : ℝ) / 47) ((16 : ℝ) / 47) =
      w ^ 7 * (1 - 2 * w) * zpolyEval polyR17_47 w / zpolyEval polyD17_47 w :=
  orbit17_47.excess_eq orbit17_47_graph orbit17_47_harmonic
    (ix := 22) (ip := 38) (im := 6) (by decide) (by decide) (by decide)
    orbit17_47_excess
    (by rw [show orbit17_47.a = 17 from rfl, show orbit17_47.b = 47 from rfl]; norm_num)
    (by rw [show orbit17_47.node 22 = 23 from rfl, show orbit17_47.M = 47 from rfl]; norm_num)
    (by rw [show orbit17_47.node 38 = 39 from rfl, show orbit17_47.M = 47 from rfl]; norm_num)
    (by rw [show orbit17_47.node 6 = 7 from rfl, show orbit17_47.M = 47 from rfl]; norm_num)
    hw (polyD17_47_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_17_47_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((17 : ℝ) / 47) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((23 : ℝ) / 47) ((16 : ℝ) / 47) =
      3527935305721212643650 / 942594374457926290588448753 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_17_47_eq_rat hw hQ, zpolyEval_quarter polyR17_47_quarter,
    zpolyEval_quarter polyD17_47_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `16/47` strictly beats bold play at `23/47`. -/
theorem bellmanExcess_17_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((17 : ℝ) / 47) w Q) :
    0 < bellmanExcess w Q ((23 : ℝ) / 47) ((16 : ℝ) / 47) := by
  rw [bellmanExcess_17_47_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR17_47_pos hw
  have hD_pos := polyD17_47_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (17/47) w` has strictly positive
one-step Bellman excess at `(23/47, 16/47)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_17_47_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((17 : ℝ) / 47) w) ((23 : ℝ) / 47) ((16 : ℝ) / 47) :=
  bellmanExcess_17_47_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 17/47` (used in `Sturm50`). -/
theorem witness_17_47 :
    ∃ x s : ℝ, x ∈ DyadicOver 47 ∧ s ∈ DyadicOver 47 ∧
      0 < s ∧ s < boldStake ((17 : ℝ) / 47) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((17 : ℝ) / 47) w) x s :=
  ⟨((23 : ℝ) / 47), ((16 : ℝ) / 47),
    ⟨0, 23, by push_cast; norm_num⟩,
    ⟨0, 16, by push_cast; norm_num⟩,
    by norm_num, stake_17_47_lt_boldStake, fun _ hw => boldValue_17_47_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 17/47` (used in `Sturm50`). -/
theorem valid_witness_17_47 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((17 : ℝ) / 47) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((17 : ℝ) / 47) w) x s :=
  ⟨((23 : ℝ) / 47), ⟨by norm_num, by norm_num⟩, ((16 : ℝ) / 47), isValidStake_17_47,
    fun _ hw => boldValue_17_47_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

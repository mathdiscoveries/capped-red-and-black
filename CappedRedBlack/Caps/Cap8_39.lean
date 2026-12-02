module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/39`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 23/78` and stake `s = 5/26` (bold stake `8/39`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 35 states `node i / 78`
(`78 = 2^1 · 39`). Each state's bold value is `poly i / D` with `D` of degree
30; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 23. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_39 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 12
  | 6 => 14
  | 7 => 16
  | 8 => 18
  | 9 => 22
  | 10 => 23
  | 11 => 24
  | 12 => 28
  | 13 => 30
  | 14 => 32
  | 15 => 34
  | 16 => 38
  | 17 => 39
  | 18 => 40
  | 19 => 44
  | 20 => 46
  | 21 => 48
  | 22 => 50
  | 23 => 54
  | 24 => 55
  | 25 => 56
  | 26 => 60
  | 27 => 62
  | 28 => 64
  | 29 => 66
  | 30 => 70
  | 31 => 71
  | 32 => 72
  | 33 => 74
  | 34 => 76
  | 35 => 0
  | 36 => 78
  | _ => 0

noncomputable def winIdx8_39 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 11
  | 6 => 12
  | 7 => 14
  | 8 => 15
  | 9 => 16
  | 10 => 17
  | 11 => 18
  | 12 => 19
  | 13 => 20
  | 14 => 21
  | 15 => 22
  | 16 => 23
  | 17 => 24
  | 18 => 25
  | 19 => 26
  | 20 => 27
  | 21 => 28
  | 22 => 29
  | 23 => 30
  | 24 => 31
  | 25 => 32
  | 26 => 34
  | 27 => 36
  | 28 => 36
  | 29 => 36
  | 30 => 36
  | 31 => 36
  | 32 => 36
  | 33 => 36
  | 34 => 36
  | _ => 35

noncomputable def loseIdx8_39 : ℕ → ℕ
  | 0 => 35
  | 1 => 35
  | 2 => 35
  | 3 => 35
  | 4 => 35
  | 5 => 35
  | 6 => 35
  | 7 => 35
  | 8 => 0
  | 9 => 2
  | 10 => 3
  | 11 => 4
  | 12 => 5
  | 13 => 6
  | 14 => 7
  | 15 => 8
  | 16 => 9
  | 17 => 10
  | 18 => 11
  | 19 => 12
  | 20 => 13
  | 21 => 14
  | 22 => 15
  | 23 => 16
  | 24 => 17
  | 25 => 18
  | 26 => 19
  | 27 => 20
  | 28 => 22
  | 29 => 23
  | 30 => 27
  | 31 => 28
  | 32 => 29
  | 33 => 30
  | 34 => 33
  | _ => 35

noncomputable def dist8_39 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 3
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | 32 => 1
  | 33 => 1
  | 34 => 1
  | _ => 0

/-- Common denominator `D` (degree 30) of every orbit value. -/
noncomputable def polyD8_39 : List ℤ := [.ofNat 1, .negSucc 11, .ofNat 72, .negSucc 279, .ofNat 779, .negSucc 1618, .ofNat 2540, .negSucc 2909, .ofNat 2038, .ofNat 296, .negSucc 3569, .ofNat 6807, .negSucc 9207, .ofNat 10664, .negSucc 11725, .ofNat 12955, .negSucc 14141, .ofNat 14257, .negSucc 12297, .ofNat 8190, .negSucc 2907, .negSucc 2034, .ofNat 5245, .negSucc 6064, .ofNat 4920, .negSucc 2989, .ofNat 1364, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 23). -/
noncomputable def polyR8_39 : List ℤ := [.ofNat 1, .negSucc 12, .ofNat 81, .negSucc 318, .ofNat 884, .negSucc 1822, .ofNat 2906, .negSucc 3726, .ofNat 4090, .negSucc 4179, .ofNat 4164, .negSucc 3746, .ofNat 2428, .negSucc 198, .negSucc 2231, .ofNat 3924, .negSucc 4322, .ofNat 3547, .negSucc 2232, .ofNat 1068, .negSucc 375, .ofNat 92, .negSucc 13, .ofNat 1]

noncomputable def bernR8_39 : List ℕ := [7797, 236772, 3436848, 31750784, 209686496, 1053970912, 4190950464, 13525356160, 36057155584, 80380680192, 151086179328, 240685785088, 325770825728, 374650404864, 365208928256, 300227035136, 206436892672, 117293449216, 54110978048, 19757268992, 5493489664, 1092616192, 138412032, 8388608]

noncomputable def bernD8_39 : List ℕ := [16539471, 496184130, 7295418492, 69971213256, 491599493888, 2693586550720, 11965891040896, 44236710254464, 138625358882560, 373205444372992, 871781856534528, 1779997208981504, 3193909720317952, 5055530970554368, 7076478005739520, 8770468421926912, 9626155732303872, 9347772662153216, 8015085289603072, 6048579713499136, 3999051152359424, 2302160704372736, 1144572621094912, 486200112578560, 173965804830720, 51430387875840, 12228510089216, 2247341637632, 299573968896, 25769803776, 1073741824]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_39_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 42, .negSucc 129, .ofNat 298, .negSucc 538, .ofNat 812, .negSucc 1079, .ofNat 1364, .negSucc 1733, .ofNat 2192, .negSucc 2503, .ofNat 2218, .negSucc 1006, .negSucc 889, .ofNat 2655, .negSucc 3455, .ofNat 3088, .negSucc 2043, .ofNat 1011, .negSucc 364, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_39_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 42, .negSucc 129, .ofNat 298, .negSucc 538, .ofNat 812, .negSucc 1079, .ofNat 1364, .negSucc 1733, .ofNat 2192, .negSucc 2503, .ofNat 2218, .negSucc 1006, .negSucc 889, .ofNat 2655, .negSucc 3455, .ofNat 3088, .negSucc 2043, .ofNat 1011, .negSucc 364, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_39_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 17, .ofNat 79, .negSucc 207, .ofNat 324, .negSucc 144, .negSucc 730, .ofNat 2541, .negSucc 5120, .ofNat 7936, .negSucc 10216, .ofNat 11107, .negSucc 10007, .ofNat 7054, .negSucc 3119, .negSucc 687, .ofNat 3446, .negSucc 4567, .ofNat 4063, .negSucc 2650, .ofNat 1275, .negSucc 440, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 42, .ofNat 234, .negSucc 831, .ofNat 2140, .negSucc 4200, .ofNat 6539, .negSucc 8402, .ofNat 9474, .negSucc 10204, .ofNat 11215, .negSucc 12380, .ofNat 12778, .negSucc 11476, .ofNat 8242, .negSucc 3640, .negSucc 1117, .ofNat 4564, .negSucc 5726, .ofNat 4809, .negSucc 2967, .ofNat 1362, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 42, .negSucc 129, .ofNat 298, .negSucc 538, .ofNat 812, .negSucc 1079, .ofNat 1364, .negSucc 1733, .ofNat 2192, .negSucc 2503, .ofNat 2218, .negSucc 1006, .negSucc 889, .ofNat 2655, .negSucc 3455, .ofNat 3088, .negSucc 2043, .ofNat 1011, .negSucc 364, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_39_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 17, .ofNat 79, .negSucc 207, .ofNat 324, .negSucc 144, .negSucc 730, .ofNat 2541, .negSucc 5120, .ofNat 7936, .negSucc 10216, .ofNat 11107, .negSucc 10007, .ofNat 7054, .negSucc 3119, .negSucc 687, .ofNat 3446, .negSucc 4567, .ofNat 4063, .negSucc 2650, .ofNat 1275, .negSucc 440, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 42, .ofNat 234, .negSucc 831, .ofNat 2140, .negSucc 4200, .ofNat 6539, .negSucc 8402, .ofNat 9474, .negSucc 10204, .ofNat 11215, .negSucc 12380, .ofNat 12778, .negSucc 11476, .ofNat 8242, .negSucc 3640, .negSucc 1117, .ofNat 4564, .negSucc 5726, .ofNat 4809, .negSucc 2967, .ofNat 1362, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 42, .negSucc 129, .ofNat 298, .negSucc 538, .ofNat 812, .negSucc 1079, .ofNat 1364, .negSucc 1733, .ofNat 2192, .negSucc 2503, .ofNat 2218, .negSucc 1006, .negSucc 889, .ofNat 2655, .negSucc 3455, .ofNat 3088, .negSucc 2043, .ofNat 1011, .negSucc 364, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_39_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 30, .negSucc 58, .ofNat 27, .ofNat 209, .negSucc 789, .ofNat 1739, .negSucc 2915, .ofNat 4046, .negSucc 4742, .ofNat 4660, .negSucc 3804, .ofNat 2637, .negSucc 1611, .ofNat 711, .ofNat 389, .negSucc 1747, .ofNat 2950, .negSucc 3437, .ofNat 3009, .negSucc 2002, .ofNat 1001, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_39_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 19, .ofNat 102, .negSucc 338, .ofNat 809, .negSucc 1446, .ofNat 1964, .negSucc 1944, .ofNat 1062, .ofNat 819, .negSucc 3620, .ofNat 6932, .negSucc 9849, .ofNat 11242, .negSucc 10412, .ofNat 7545, .negSucc 3502, .negSucc 583, .ofNat 3600, .negSucc 4789, .ofNat 4206, .negSucc 2703, .ofNat 1286, .negSucc 441, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 19, .ofNat 105, .negSucc 374, .ofNat 1021, .negSucc 2253, .ofNat 4186, .negSucc 6676, .ofNat 9295, .negSucc 11552, .ofNat 13303, .negSucc 14722, .ofNat 15682, .negSucc 15281, .ofNat 12532, .negSucc 7565, .ofNat 1828, .ofNat 3044, .negSucc 6182, .ofNat 7419, .negSucc 6903, .ofNat 5146, .negSucc 3027, .ofNat 1367, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 17, .ofNat 79, .negSucc 207, .ofNat 324, .negSucc 144, .negSucc 730, .ofNat 2541, .negSucc 5120, .ofNat 7936, .negSucc 10216, .ofNat 11107, .negSucc 10007, .ofNat 7054, .negSucc 3119, .negSucc 687, .ofNat 3446, .negSucc 4567, .ofNat 4063, .negSucc 2650, .ofNat 1275, .negSucc 440, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 42, .ofNat 234, .negSucc 831, .ofNat 2140, .negSucc 4200, .ofNat 6539, .negSucc 8402, .ofNat 9474, .negSucc 10204, .ofNat 11215, .negSucc 12380, .ofNat 12778, .negSucc 11476, .ofNat 8242, .negSucc 3640, .negSucc 1117, .ofNat 4564, .negSucc 5726, .ofNat 4809, .negSucc 2967, .ofNat 1362, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 54, .negSucc 202, .ofNat 593, .negSucc 1416, .ofNat 2835, .negSucc 4784, .ofNat 6851, .negSucc 8454, .ofNat 9377, .negSucc 10026, .ofNat 10960, .negSucc 12056, .ofNat 12415, .negSucc 11110, .ofNat 7939, .negSucc 3499, .negSucc 1050, .ofNat 4364, .negSucc 5527, .ofNat 4690, .negSucc 2922, .ofNat 1352, .negSucc 453, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 42, .negSucc 129, .ofNat 298, .negSucc 538, .ofNat 812, .negSucc 1079, .ofNat 1364, .negSucc 1733, .ofNat 2192, .negSucc 2503, .ofNat 2218, .negSucc 1006, .negSucc 889, .ofNat 2655, .negSucc 3455, .ofNat 3088, .negSucc 2043, .ofNat 1011, .negSucc 364, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_39_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 30, .negSucc 59, .ofNat 37, .ofNat 158, .negSucc 617, .ofNat 1311, .negSucc 2078, .ofNat 2695, .negSucc 2850, .ofNat 2216, .negSucc 706, .negSucc 1288, .ofNat 3084, .negSucc 4010, .ofNat 3614, .negSucc 1864, .negSucc 594, .ofNat 2673, .negSucc 3534, .ofNat 3129, .negSucc 2053, .ofNat 1012, .negSucc 364, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_39_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 19, .ofNat 100, .negSucc 318, .ofNat 712, .negSucc 1159, .ofNat 1432, .negSucc 1475, .ofNat 1648, .negSucc 2452, .ofNat 4041, .negSucc 6124, .ofNat 8303, .negSucc 10081, .ofNat 10702, .negSucc 9516, .ofNat 6671, .negSucc 3015, .negSucc 533, .ofNat 3224, .negSucc 4424, .ofNat 4010, .negSucc 2639, .ofNat 1274, .negSucc 440, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 19, .ofNat 101, .negSucc 327, .ofNat 744, .negSucc 1187, .ofNat 1214, .negSucc 335, .negSucc 1444, .ofNat 3389, .negSucc 4573, .ofNat 4956, .negSucc 5737, .ofNat 8314, .negSucc 12626, .ofNat 16689, .negSucc 17890, .ofNat 14927, .negSucc 8705, .ofNat 1737, .ofNat 3387, .negSucc 5389, .ofNat 4749, .negSucc 2962, .ofNat 1362, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 18, .ofNat 89, .negSucc 258, .ofNat 496, .negSucc 572, .ofNat 106, .ofNat 1190, .negSucc 3228, .ofNat 5492, .negSucc 7118, .ofNat 7181, .negSucc 5311, .ofNat 2332, .ofNat 105, .negSucc 804, .negSucc 98, .ofNat 1543, .negSucc 2480, .ofNat 2481, .negSucc 1779, .ofNat 935, .negSucc 351, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly8_39_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 44, .ofNat 254, .negSucc 928, .ofNat 2427, .negSucc 4732, .ofNat 7008, .negSucc 7816, .ofNat 6202, .negSucc 2542, .negSucc 1841, .ofNat 5772, .negSucc 8545, .ofNat 9638, .negSucc 8819, .ofNat 6533, .negSucc 3549, .ofNat 430, .ofNat 2287, .negSucc 3821, .ofNat 3746, .negSucc 2563, .ofNat 1261, .negSucc 439, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 50, .negSucc 155, .ofNat 316, .negSucc 350, .negSucc 136, .ofNat 1556, .negSucc 3888, .ofNat 6487, .negSucc 8499, .ofNat 9652, .negSucc 10459, .ofNat 11539, .negSucc 12743, .ofNat 13144, .negSucc 11779, .ofNat 8383, .negSucc 3573, .negSucc 1317, .ofNat 4763, .negSucc 5845, .ofNat 4854, .negSucc 2977, .ofNat 1363, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 52, .negSucc 180, .ofNat 470, .negSucc 966, .ofNat 1649, .negSucc 2430, .ofNat 3256, .negSucc 4177, .ofNat 5290, .negSucc 6429, .ofNat 6914, .negSucc 5728, .ofNat 2335, .ofNat 2538, .negSucc 7000, .ofNat 9199, .negSucc 8587, .ofNat 6143, .negSucc 3419, .ofNat 1467, .negSucc 469, .ofNat 106, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 39, .negSucc 97, .ofNat 126, .ofNat 72, .negSucc 799, .ofNat 2310, .negSucc 4607, .ofNat 7350, .negSucc 9812, .ofNat 11005, .negSucc 10109, .ofNat 7176, .negSucc 3357, .ofNat 238, .ofNat 1291, .negSucc 1542, .ofNat 1542, .negSucc 2024, .ofNat 2853, .negSucc 3317, .ofNat 2958, .negSucc 1991, .ofNat 1000, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_39_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 122, .negSucc 440, .ofNat 1153, .negSucc 2307, .ofNat 3688, .negSucc 4886, .ofNat 5557, .negSucc 5459, .ofNat 4284, .negSucc 1684, .negSucc 2249, .ofNat 6700, .negSucc 10389, .ofNat 12138, .negSucc 11286, .ofNat 8032, .negSucc 3452, .negSucc 959, .ofNat 3965, .negSucc 4985, .ofNat 4270, .negSucc 2715, .ofNat 1287, .negSucc 441, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 123, .negSucc 452, .ofNat 1224, .negSucc 2583, .ofNat 4489, .negSucc 6775, .ofNat 9418, .negSucc 12582, .ofNat 16274, .negSucc 19899, .ofNat 22288, .negSucc 22090, .ofNat 18337, .negSucc 11124, .ofNat 2207, .ofNat 5533, .negSucc 9921, .ofNat 10964, .negSucc 10214, .ofNat 8933, .negSucc 7300, .ofNat 5211, .negSucc 3032, .ofNat 1367, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 20, .ofNat 109, .negSucc 355, .ofNat 783, .negSucc 1104, .ofNat 575, .ofNat 1776, .negSucc 6500, .ofNat 13154, .negSucc 20175, .ofNat 25334, .negSucc 26635, .ofNat 23447, .negSucc 16956, .ofNat 9369, .negSucc 2530, .negSucc 2590, .ofNat 5533, .negSucc 6149, .ofNat 4934, .negSucc 2990, .ofNat 1364, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 48, .ofNat 301, .negSucc 1205, .ofNat 3493, .negSucc 7704, .ofNat 13349, .negSucc 18556, .ofNat 21144, .negSucc 20419, .ofNat 17837, .negSucc 15647, .ofNat 15050, .negSucc 15520, .ofNat 15435, .negSucc 13185, .ofNat 8333, .negSucc 2092, .negSucc 3394, .ofNat 6469, .negSucc 6789, .ofNat 5213, .negSucc 3068, .ofNat 1377, .negSucc 455, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 61, .negSucc 219, .ofNat 573, .negSucc 1146, .ofNat 1873, .negSucc 2695, .ofNat 3731, .negSucc 5148, .ofNat 6806, .negSucc 8179, .ofNat 8944, .negSucc 9447, .ofNat 10273, .negSucc 11327, .ofNat 11746, .negSucc 10666, .ofNat 7865, .negSucc 3766, .negSucc 651, .ofNat 4046, .negSucc 5363, .ofNat 4635, .negSucc 2911, .ofNat 1351, .negSucc 453, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 62, .negSucc 231, .ofNat 642, .negSucc 1394, .ofNat 2486, .negSucc 3781, .ofNat 5148, .negSucc 6621, .ofNat 8388, .negSucc 10355, .ofNat 11610, .negSucc 10450, .ofNat 5560, .ofNat 2421, .negSucc 10545, .ofNat 15310, .negSucc 15131, .ofNat 11275, .negSucc 6474, .ofNat 2843, .negSucc 925, .ofNat 211, .negSucc 29, .ofNat 2]
noncomputable def poly8_39_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 48, .negSucc 135, .ofNat 216, .negSucc 24, .negSucc 920, .ofNat 3086, .negSucc 6536, .ofNat 10740, .negSucc 14586, .ofNat 16551, .negSucc 15176, .ofNat 10099, .negSucc 2775, .negSucc 4134, .ofNat 8386, .negSucc 9167, .ofNat 7021, .negSucc 3294, .negSucc 414, .ofNat 2890, .negSucc 3705, .ofNat 3191, .negSucc 2065, .ofNat 1013, .negSucc 364, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly8_39_s30 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 23, .ofNat 144, .negSucc 560, .ofNat 1572, .negSucc 3338, .ofNat 5560, .negSucc 7478, .ofNat 8465, .negSucc 8583, .ofNat 8385, .negSucc 8178, .ofNat 7916, .negSucc 7727, .ofNat 7995, .negSucc 8645, .ofNat 8932, .negSucc 8155, .ofNat 6234, .negSucc 3441, .ofNat 207, .ofNat 2663, .negSucc 4164, .ofNat 3934, .negSucc 2626, .ofNat 1273, .negSucc 440, .ofNat 104, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s31 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 23, .ofNat 145, .negSucc 573, .ofNat 1653, .negSucc 3655, .ofNat 6421, .negSucc 9177, .ofNat 10968, .negSucc 11473, .ofNat 11440, .negSucc 11936, .ofNat 12758, .negSucc 11396, .ofNat 4285, .ofNat 9816, .negSucc 27108, .ofNat 40113, .negSucc 42739, .ofNat 34597, .negSucc 20657, .ofNat 7283, .ofNat 1476, .negSucc 4927, .ofNat 4679, .negSucc 2957, .ofNat 1362, .negSucc 454, .ofNat 105, .negSucc 14, .ofNat 1]
noncomputable def poly8_39_s32 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 22, .ofNat 130, .negSucc 463, .ofNat 1131, .negSucc 1859, .ofNat 1644, .ofNat 1097, .negSucc 7584, .ofNat 17573, .negSucc 28896, .ofNat 37945, .negSucc 40935, .ofNat 35940, .negSucc 24600, .ofNat 11596, .negSucc 1620, .negSucc 3296, .ofNat 3891, .negSucc 2125, .negSucc 27, .ofNat 1270, .negSucc 1350, .ofNat 832, .negSucc 336, .ofNat 89, .negSucc 13, .ofNat 1]
noncomputable def poly8_39_s33 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 37, .ofNat 240, .negSucc 984, .ofNat 2912, .negSucc 6529, .ofNat 11439, .negSucc 15948, .ofNat 17982, .negSucc 16752, .ofNat 13399, .negSucc 9756, .ofNat 6887, .negSucc 4979, .ofNat 3997, .negSucc 3685, .ofNat 3436, .negSucc 2830, .ofNat 2092, .negSucc 1485, .ofNat 741, .ofNat 421, .negSucc 1582, .ofNat 2034, .negSucc 1640, .ofNat 910, .negSucc 349, .ofNat 90, .negSucc 13, .ofNat 1]
noncomputable def poly8_39_s34 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 52, .ofNat 350, .negSucc 1504, .ofNat 4676, .negSucc 11060, .ofNat 20509, .negSucc 30297, .ofNat 35969, .negSucc 34438, .ofNat 26582, .negSucc 16348, .ofNat 7436, .negSucc 1202, .negSucc 2748, .ofNat 5272, .negSucc 7019, .ofNat 7990, .negSucc 7374, .ofNat 4612, .negSucc 680, .negSucc 2354, .ofNat 3241, .negSucc 2447, .ofNat 1245, .negSucc 438, .ofNat 104, .negSucc 14, .ofNat 1]

noncomputable def poly8_39 : ℕ → List ℤ
  | 0 => poly8_39_s0
  | 1 => poly8_39_s1
  | 2 => poly8_39_s2
  | 3 => poly8_39_s3
  | 4 => poly8_39_s4
  | 5 => poly8_39_s5
  | 6 => poly8_39_s6
  | 7 => poly8_39_s7
  | 8 => poly8_39_s8
  | 9 => poly8_39_s9
  | 10 => poly8_39_s10
  | 11 => poly8_39_s11
  | 12 => poly8_39_s12
  | 13 => poly8_39_s13
  | 14 => poly8_39_s14
  | 15 => poly8_39_s15
  | 16 => poly8_39_s16
  | 17 => poly8_39_s17
  | 18 => poly8_39_s18
  | 19 => poly8_39_s19
  | 20 => poly8_39_s20
  | 21 => poly8_39_s21
  | 22 => poly8_39_s22
  | 23 => poly8_39_s23
  | 24 => poly8_39_s24
  | 25 => poly8_39_s25
  | 26 => poly8_39_s26
  | 27 => poly8_39_s27
  | 28 => poly8_39_s28
  | 29 => poly8_39_s29
  | 30 => poly8_39_s30
  | 31 => poly8_39_s31
  | 32 => poly8_39_s32
  | 33 => poly8_39_s33
  | 34 => poly8_39_s34
  | 35 => []
  | 36 => polyD8_39
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_39 : OrbitCert where
  a := 8
  b := 39
  k := 1
  n := 35
  node := node8_39
  win := winIdx8_39
  lose := loseIdx8_39
  dist := dist8_39
  poly := poly8_39
  polyD := polyD8_39

theorem orbit8_39_graph : orbit8_39.checkGraph = true := by
  decide +kernel

theorem orbit8_39_harmonic_part1 :
    (List.range' 0 20).all orbit8_39.harmonicAt = true := by
  decide +kernel

theorem orbit8_39_harmonic_part2 :
    (List.range' 20 15).all orbit8_39.harmonicAt = true := by
  decide +kernel

theorem orbit8_39_harmonic : ∀ i < orbit8_39.n, orbit8_39.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_39.n = 35 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 35)) with h | h
  · exact range'_all_apply orbit8_39_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_39_harmonic_part2 (by omega) (by omega)

theorem orbit8_39_excess :
    zpolyEq (orbit8_39.excessPoly 10 16 4)
      (zpolyShift 5 (zpolyMulOneSub2W polyR8_39)) = true := by
  decide +kernel

theorem polyR8_39_bern : bernCert polyR8_39 bernR8_39 = true := by
  decide +kernel

theorem polyD8_39_bern : bernCert polyD8_39 bernD8_39 = true := by
  decide +kernel

theorem polyR8_39_quarter : homogQuarter polyR8_39 = (9189655543332, 24) := by
  decide +kernel

theorem polyD8_39_quarter : homogQuarter polyD8_39 = (274116956015673940, 31) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/39} ⊆ S_{8/39}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_39 :
    CoarseGrid 39 ⊆ ReachableOneSubL ((8 : ℝ) / 39) := by
  have hmem : (8, 39) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 39) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/39`. -/
theorem no_schweinsberg_8_39 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 39) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 39)
    (by omega) (by omega) coarseGrid_subset_8_39

theorem fortune_8_39_mem :
    ((23 : ℝ) / 78) ∈ Set.Ioo ((8 : ℝ) / 39) (1 - ((8 : ℝ) / 39)) := by
  constructor <;> norm_num

theorem stake_8_39_lt_boldStake :
    ((5 : ℝ) / 26) < boldStake ((8 : ℝ) / 39) ((23 : ℝ) / 78) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_39 :
    IsValidStake ((8 : ℝ) / 39) ((23 : ℝ) / 78) ((5 : ℝ) / 26) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_39_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_39 w :=
  zpolyEval_pos_of_bernCert polyR8_39_bern hw

lemma polyD8_39_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_39 w :=
  zpolyEval_pos_of_bernCert polyD8_39_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/39` at
`(23/78, 5/26)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_39_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 39) w Q) :
    bellmanExcess w Q ((23 : ℝ) / 78) ((5 : ℝ) / 26) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR8_39 w / zpolyEval polyD8_39 w :=
  orbit8_39.excess_eq orbit8_39_graph orbit8_39_harmonic
    (ix := 10) (ip := 16) (im := 4) (by decide) (by decide) (by decide)
    orbit8_39_excess
    (by rw [show orbit8_39.a = 8 from rfl, show orbit8_39.b = 39 from rfl]; norm_num)
    (by rw [show orbit8_39.node 10 = 23 from rfl, show orbit8_39.M = 78 from rfl]; norm_num)
    (by rw [show orbit8_39.node 16 = 38 from rfl, show orbit8_39.M = 78 from rfl]; norm_num)
    (by rw [show orbit8_39.node 4 = 8 from rfl, show orbit8_39.M = 78 from rfl]; norm_num)
    hw (polyD8_39_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_39_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 39) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((23 : ℝ) / 78) ((5 : ℝ) / 26) =
      967332162456 / 3606802052837815 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_39_eq_rat hw hQ, zpolyEval_quarter polyR8_39_quarter,
    zpolyEval_quarter polyD8_39_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `5/26` strictly beats bold play at `23/78`. -/
theorem bellmanExcess_8_39_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 39) w Q) :
    0 < bellmanExcess w Q ((23 : ℝ) / 78) ((5 : ℝ) / 26) := by
  rw [bellmanExcess_8_39_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_39_pos hw
  have hD_pos := polyD8_39_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/39) w` has strictly positive
one-step Bellman excess at `(23/78, 5/26)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_39_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 39) w) ((23 : ℝ) / 78) ((5 : ℝ) / 26) :=
  bellmanExcess_8_39_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/39` (used in `Sturm50`). -/
theorem witness_8_39 :
    ∃ x s : ℝ, x ∈ DyadicOver 39 ∧ s ∈ DyadicOver 39 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 39) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 39) w) x s :=
  ⟨((23 : ℝ) / 78), ((5 : ℝ) / 26),
    ⟨1, 23, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_39_lt_boldStake, fun _ hw => boldValue_8_39_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/39` (used in `Sturm50`). -/
theorem valid_witness_8_39 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 39) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 39) w) x s :=
  ⟨((23 : ℝ) / 78), ⟨by norm_num, by norm_num⟩, ((5 : ℝ) / 26), isValidStake_8_39,
    fun _ hw => boldValue_8_39_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

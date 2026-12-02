module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 10/39`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 29/78` and stake `s = 19/78` (bold stake `10/39`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 42 states `node i / 78`
(`78 = 2^1 · 39`). Each state's bold value is `poly i / D` with `D` of degree
36; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 32. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node10_39 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 24
  | 13 => 26
  | 14 => 28
  | 15 => 29
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 44
  | 24 => 46
  | 25 => 48
  | 26 => 49
  | 27 => 50
  | 28 => 52
  | 29 => 54
  | 30 => 56
  | 31 => 58
  | 32 => 60
  | 33 => 62
  | 34 => 64
  | 35 => 66
  | 36 => 68
  | 37 => 69
  | 38 => 70
  | 39 => 72
  | 40 => 74
  | 41 => 76
  | 42 => 0
  | 43 => 78
  | _ => 0

noncomputable def winIdx10_39 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 17
  | 9 => 19
  | 10 => 21
  | 11 => 22
  | 12 => 23
  | 13 => 24
  | 14 => 25
  | 15 => 26
  | 16 => 27
  | 17 => 28
  | 18 => 29
  | 19 => 30
  | 20 => 31
  | 21 => 32
  | 22 => 33
  | 23 => 34
  | 24 => 35
  | 25 => 36
  | 26 => 37
  | 27 => 38
  | 28 => 39
  | 29 => 40
  | 30 => 41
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

noncomputable def loseIdx10_39 : ℕ → ℕ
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
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 3
  | 15 => 4
  | 16 => 5
  | 17 => 6
  | 18 => 7
  | 19 => 8
  | 20 => 9
  | 21 => 10
  | 22 => 11
  | 23 => 12
  | 24 => 13
  | 25 => 14
  | 26 => 15
  | 27 => 16
  | 28 => 17
  | 29 => 18
  | 30 => 19
  | 31 => 20
  | 32 => 22
  | 33 => 24
  | 34 => 27
  | 35 => 29
  | 36 => 31
  | 37 => 32
  | 38 => 33
  | 39 => 35
  | 40 => 38
  | 41 => 40
  | _ => 42

noncomputable def dist10_39 : ℕ → ℕ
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
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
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

/-- Common denominator `D` (degree 36) of every orbit value. -/
noncomputable def polyD10_39 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 44, .negSucc 144, .ofNat 351, .negSucc 639, .ofNat 868, .negSucc 807, .ofNat 374, .ofNat 89, .ofNat 239, .negSucc 2184, .ofNat 5809, .negSucc 9976, .ofNat 12868, .negSucc 13216, .ofNat 11323, .negSucc 8869, .ofNat 7626, .negSucc 8115, .ofNat 9324, .negSucc 9523, .ofNat 7747, .negSucc 5200, .ofNat 5278, .negSucc 10906, .ofNat 20906, .negSucc 29640, .ofNat 31488, .negSucc 25650, .ofNat 16185, .negSucc 7887, .ofNat 2924, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 32). -/
noncomputable def polyR10_39 : List ℤ := [.ofNat 1, .negSucc 10, .ofNat 60, .negSucc 213, .ofNat 554, .negSucc 1094, .ofNat 1708, .negSucc 2212, .ofNat 2726, .negSucc 3957, .ofNat 6847, .negSucc 11353, .ofNat 15491, .negSucc 16297, .ofNat 12969, .negSucc 9323, .ofNat 11848, .negSucc 23403, .ofNat 38690, .negSucc 47795, .ofNat 45619, .negSucc 36689, .ofNat 29428, .negSucc 26984, .ofNat 25703, .negSucc 21383, .ofNat 14197, .negSucc 7257, .ofNat 2791, .negSucc 781, .ofNat 151, .negSucc 17, .ofNat 1]

noncomputable def bernR10_39 : List ℕ := [18295609, 685381188, 12438371820, 145671929296, 1237322678000, 8121519742016, 42859859238208, 186808415308800, 685518197593344, 2148291390152192, 5811504085041152, 13682822323154944, 28215423517995008, 51201930193174528, 82051846900711424, 116394082049851392, 146361136232792064, 163224535049437184, 161373269001502720, 141249298903859200, 109205533389488128, 74323429204951040, 44319601948884992, 23011928183930880, 10319411151896576, 3954198383165440, 1276477299490816, 340562049761280, 73106248957952, 12136503836672, 1462436364288, 113816633344, 4294967296]

noncomputable def bernD10_39 : List ℕ := [4850858181, 174630894516, 3071205397048, 35150728674952, 294268103954944, 1920148772632576, 10162117033423808, 44817168004820608, 167941928090512896, 542529339817801216, 1527742324682924032, 3782523335055435776, 8289962753975943168, 16168437562616471552, 28178974098840010752, 44024888631297966080, 61801405464384897024, 78075384049161469952, 88846151701853896704, 91092829290386948096, 84117682056728674304, 69888132582366773248, 52154506196620935168, 34872934386578227200, 20824036440386043904, 11057789126630703104, 5193213224010383360, 2142269485896171520, 769446455000694784, 237941982767349760, 62429484246106112, 13627621992562688, 2408432976003072, 331116208717824, 33225867001856, 2164663517184, 68719476736]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly10_39_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 43, .negSucc 72, .negSucc 10, .ofNat 474, .negSucc 1651, .ofNat 3670, .negSucc 6067, .ofNat 7675, .negSucc 7006, .ofNat 3108, .ofNat 3765, .negSucc 12288, .ofNat 21021, .negSucc 29023, .ofNat 35146, .negSucc 36882, .ofNat 31309, .negSucc 18390, .ofNat 2906, .ofNat 8411, .negSucc 12057, .ofNat 9708, .negSucc 5464, .ofNat 2241, .negSucc 662, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 43, .negSucc 72, .negSucc 10, .ofNat 474, .negSucc 1651, .ofNat 3670, .negSucc 6067, .ofNat 7675, .negSucc 7006, .ofNat 3108, .ofNat 3765, .negSucc 12288, .ofNat 21021, .negSucc 29023, .ofNat 35146, .negSucc 36882, .ofNat 31309, .negSucc 18390, .ofNat 2906, .ofNat 8411, .negSucc 12057, .ofNat 9708, .negSucc 5464, .ofNat 2241, .negSucc 662, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 19, .negSucc 28, .negSucc 18, .ofNat 241, .negSucc 741, .ofNat 1436, .negSucc 1867, .ofNat 1303, .ofNat 783, .negSucc 4009, .ofNat 6770, .negSucc 6805, .ofNat 2701, .ofNat 4639, .negSucc 11988, .ofNat 15977, .negSucc 15969, .ofNat 14878, .negSucc 16549, .ofNat 21831, .negSucc 27271, .ofNat 28217, .negSucc 23193, .ofNat 14939, .negSucc 7448, .ofNat 2820, .negSucc 783, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 43, .negSucc 72, .negSucc 10, .ofNat 474, .negSucc 1651, .ofNat 3670, .negSucc 6067, .ofNat 7675, .negSucc 7006, .ofNat 3108, .ofNat 3765, .negSucc 12288, .ofNat 21021, .negSucc 29023, .ofNat 35146, .negSucc 36882, .ofNat 31309, .negSucc 18390, .ofNat 2906, .ofNat 8411, .negSucc 12057, .ofNat 9708, .negSucc 5464, .ofNat 2241, .negSucc 662, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 34, .ofNat 171, .negSucc 583, .ofNat 1539, .negSucc 3301, .ofNat 6015, .negSucc 9681, .ofNat 14330, .negSucc 20038, .ofNat 26435, .negSucc 31868, .ofNat 33495, .negSucc 29147, .ofNat 19783, .negSucc 9531, .ofNat 2261, .ofNat 2220, .negSucc 7657, .ofNat 16282, .negSucc 24729, .ofNat 26371, .negSucc 18165, .ofNat 4395, .ofNat 7022, .negSucc 11285, .ofNat 9410, .negSucc 5385, .ofNat 2228, .negSucc 661, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 28, .negSucc 72, .ofNat 126, .negSucc 107, .negSucc 118, .ofNat 654, .negSucc 1375, .ofNat 1859, .negSucc 1587, .ofNat 479, .ofNat 728, .negSucc 766, .negSucc 1042, .ofNat 3612, .negSucc 4048, .negSucc 532, .ofNat 10423, .negSucc 22414, .ofNat 32008, .negSucc 36707, .ofNat 36905, .negSucc 33898, .ofNat 28289, .negSucc 20656, .ofNat 12630, .negSucc 6220, .ofNat 2382, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 19, .negSucc 28, .negSucc 18, .ofNat 241, .negSucc 741, .ofNat 1436, .negSucc 1867, .ofNat 1303, .ofNat 783, .negSucc 4009, .ofNat 6770, .negSucc 6805, .ofNat 2701, .ofNat 4639, .negSucc 11988, .ofNat 15977, .negSucc 15969, .ofNat 14878, .negSucc 16549, .ofNat 21831, .negSucc 27271, .ofNat 28217, .negSucc 23193, .ofNat 14939, .negSucc 7448, .ofNat 2820, .negSucc 783, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 71, .negSucc 205, .ofNat 403, .negSucc 443, .negSucc 184, .ofNat 2128, .negSucc 5638, .ofNat 10089, .negSucc 14147, .ofNat 16798, .negSucc 18168, .ofNat 18890, .negSucc 18230, .ofNat 13435, .negSucc 2193, .negSucc 13475, .ofNat 26751, .negSucc 31136, .ofNat 26670, .negSucc 20006, .ofNat 17661, .negSucc 19861, .ofNat 21702, .negSucc 19262, .ofNat 13215, .negSucc 6902, .ofNat 2701, .negSucc 767, .ofNat 150, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 43, .negSucc 72, .negSucc 10, .ofNat 474, .negSucc 1651, .ofNat 3670, .negSucc 6067, .ofNat 7675, .negSucc 7006, .ofNat 3108, .ofNat 3765, .negSucc 12288, .ofNat 21021, .negSucc 29023, .ofNat 35146, .negSucc 36882, .ofNat 31309, .negSucc 18390, .ofNat 2906, .ofNat 8411, .negSucc 12057, .ofNat 9708, .negSucc 5464, .ofNat 2241, .negSucc 662, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 34, .ofNat 171, .negSucc 583, .ofNat 1539, .negSucc 3301, .ofNat 6015, .negSucc 9681, .ofNat 14330, .negSucc 20038, .ofNat 26435, .negSucc 31868, .ofNat 33495, .negSucc 29147, .ofNat 19783, .negSucc 9531, .ofNat 2261, .ofNat 2220, .negSucc 7657, .ofNat 16282, .negSucc 24729, .ofNat 26371, .negSucc 18165, .ofNat 4395, .ofNat 7022, .negSucc 11285, .ofNat 9410, .negSucc 5385, .ofNat 2228, .negSucc 661, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 28, .negSucc 72, .ofNat 126, .negSucc 107, .negSucc 118, .ofNat 654, .negSucc 1375, .ofNat 1859, .negSucc 1587, .ofNat 479, .ofNat 728, .negSucc 766, .negSucc 1042, .ofNat 3612, .negSucc 4048, .negSucc 532, .ofNat 10423, .negSucc 22414, .ofNat 32008, .negSucc 36707, .ofNat 36905, .negSucc 33898, .ofNat 28289, .negSucc 20656, .ofNat 12630, .negSucc 6220, .ofNat 2382, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 93, .ofNat 241, .negSucc 528, .ofNat 1015, .negSucc 1679, .ofNat 2298, .negSucc 2340, .ofNat 1159, .ofNat 1459, .negSucc 4639, .ofNat 6425, .negSucc 4894, .negSucc 124, .ofNat 6415, .negSucc 11014, .ofNat 13094, .negSucc 14738, .ofNat 17869, .negSucc 20455, .ofNat 17454, .negSucc 6622, .negSucc 7563, .ofNat 17314, .negSucc 18526, .ofNat 13453, .negSucc 7117, .ofNat 2774, .negSucc 780, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 19, .negSucc 28, .negSucc 18, .ofNat 241, .negSucc 741, .ofNat 1436, .negSucc 1867, .ofNat 1303, .ofNat 783, .negSucc 4009, .ofNat 6770, .negSucc 6805, .ofNat 2701, .ofNat 4639, .negSucc 11988, .ofNat 15977, .negSucc 15969, .ofNat 14878, .negSucc 16549, .ofNat 21831, .negSucc 27271, .ofNat 28217, .negSucc 23193, .ofNat 14939, .negSucc 7448, .ofNat 2820, .negSucc 783, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 10, .ofNat 14, .negSucc 162, .ofNat 625, .negSucc 1616, .ofNat 3190, .negSucc 4945, .ofNat 5900, .negSucc 4759, .ofNat 704, .ofNat 5771, .negSucc 12647, .ofNat 17222, .negSucc 17468, .ofNat 12983, .negSucc 4997, .negSucc 4250, .ofNat 12551, .negSucc 18872, .ofNat 23762, .negSucc 28145, .ofNat 31601, .negSucc 32225, .ofNat 28524, .negSucc 21206, .ofNat 12924, .negSucc 6306, .ofNat 2396, .negSucc 680, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 71, .negSucc 205, .ofNat 403, .negSucc 443, .negSucc 184, .ofNat 2128, .negSucc 5638, .ofNat 10089, .negSucc 14147, .ofNat 16798, .negSucc 18168, .ofNat 18890, .negSucc 18230, .ofNat 13435, .negSucc 2193, .negSucc 13475, .ofNat 26751, .negSucc 31136, .ofNat 26670, .negSucc 20006, .ofNat 17661, .negSucc 19861, .ofNat 21702, .negSucc 19262, .ofNat 13215, .negSucc 6902, .ofNat 2701, .negSucc 767, .ofNat 150, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 74, .negSucc 237, .ofNat 580, .negSucc 1110, .ofNat 1722, .negSucc 2265, .ofNat 2889, .negSucc 4414, .ofNat 8235, .negSucc 15154, .ofNat 23628, .negSucc 29174, .ofNat 26897, .negSucc 16351, .ofNat 4413, .negSucc 1587, .ofNat 13197, .negSucc 33649, .ofNat 50816, .negSucc 57094, .ofNat 55576, .negSucc 54561, .ofNat 57208, .negSucc 58513, .ofNat 52232, .negSucc 38286, .ofNat 22406, .negSucc 10269, .ofNat 3604, .negSucc 934, .ofNat 169, .negSucc 18, .ofNat 1]
noncomputable def poly10_39_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 65, .negSucc 198, .ofNat 480, .negSucc 973, .ofNat 1758, .negSucc 2923, .ofNat 4504, .negSucc 6247, .ofNat 7450, .negSucc 7220, .ofNat 5366, .negSucc 3157, .ofNat 2790, .negSucc 5186, .ofNat 7909, .negSucc 5923, .negSucc 3975, .ofNat 18771, .negSucc 30431, .ofNat 33129, .negSucc 28785, .ofNat 24077, .negSucc 22613, .ofNat 22124, .negSucc 18987, .ofNat 12998, .negSucc 6829, .ofNat 2688, .negSucc 766, .ofNat 150, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 43, .negSucc 72, .negSucc 10, .ofNat 474, .negSucc 1651, .ofNat 3670, .negSucc 6067, .ofNat 7675, .negSucc 7006, .ofNat 3108, .ofNat 3765, .negSucc 12288, .ofNat 21021, .negSucc 29023, .ofNat 35146, .negSucc 36882, .ofNat 31309, .negSucc 18390, .ofNat 2906, .ofNat 8411, .negSucc 12057, .ofNat 9708, .negSucc 5464, .ofNat 2241, .negSucc 662, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 23, .ofNat 107, .negSucc 330, .ofNat 795, .negSucc 1601, .ofNat 2922, .negSucc 5115, .ofNat 8707, .negSucc 13913, .ofNat 19959, .negSucc 24987, .ofNat 27250, .negSucc 26669, .ofNat 24810, .negSucc 22525, .ofNat 17743, .negSucc 6819, .negSucc 10518, .ofNat 27938, .negSucc 36314, .ofNat 32280, .negSucc 21874, .ofNat 14322, .negSucc 13099, .ofNat 14535, .negSucc 13830, .ofNat 10074, .negSucc 5512, .ofNat 2244, .negSucc 662, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 34, .ofNat 171, .negSucc 583, .ofNat 1539, .negSucc 3301, .ofNat 6015, .negSucc 9681, .ofNat 14330, .negSucc 20038, .ofNat 26435, .negSucc 31868, .ofNat 33495, .negSucc 29147, .ofNat 19783, .negSucc 9531, .ofNat 2261, .ofNat 2220, .negSucc 7657, .ofNat 16282, .negSucc 24729, .ofNat 26371, .negSucc 18165, .ofNat 4395, .ofNat 7022, .negSucc 11285, .ofNat 9410, .negSucc 5385, .ofNat 2228, .negSucc 661, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 39, .negSucc 136, .ofNat 381, .negSucc 876, .ofNat 1733, .negSucc 3038, .ofNat 4919, .negSucc 7649, .ofNat 11682, .negSucc 17221, .ofNat 23379, .negSucc 27679, .ofNat 27173, .negSucc 21006, .ofNat 12074, .negSucc 5103, .ofNat 2241, .negSucc 811, .negSucc 3606, .ofNat 11621, .negSucc 18036, .ofNat 16242, .negSucc 4979, .negSucc 9567, .ofNat 18945, .negSucc 19435, .ofNat 13803, .negSucc 7207, .ofNat 2788, .negSucc 781, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 28, .negSucc 72, .ofNat 126, .negSucc 107, .negSucc 118, .ofNat 654, .negSucc 1375, .ofNat 1859, .negSucc 1587, .ofNat 479, .ofNat 728, .negSucc 766, .negSucc 1042, .ofNat 3612, .negSucc 4048, .negSucc 532, .ofNat 10423, .negSucc 22414, .ofNat 32008, .negSucc 36707, .ofNat 36905, .negSucc 33898, .ofNat 28289, .negSucc 20656, .ofNat 12630, .negSucc 6220, .ofNat 2382, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 30, .negSucc 93, .ofNat 239, .negSucc 513, .ofNat 959, .negSucc 1563, .ofNat 2236, .negSucc 2825, .ofNat 3285, .negSucc 3862, .ofNat 5098, .negSucc 7317, .ofNat 9787, .negSucc 10239, .ofNat 5758, .ofNat 5039, .negSucc 20215, .ofNat 35306, .negSucc 46300, .ofNat 51573, .negSucc 50737, .ofNat 43077, .negSucc 28860, .ofNat 11809, .ofNat 1942, .negSucc 8312, .ofNat 8055, .negSucc 4931, .ofNat 2123, .negSucc 646, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 19, .negSucc 30, .negSucc 3, .ofNat 185, .negSucc 625, .ofNat 1374, .negSucc 2352, .ofNat 3429, .negSucc 4538, .ofNat 5728, .negSucc 6972, .ofNat 7876, .negSucc 7413, .ofNat 3982, .ofNat 4065, .negSucc 17332, .ofNat 34075, .negSucc 49291, .ofNat 55479, .negSucc 46360, .ofNat 22428, .ofNat 6920, .negSucc 28698, .ofNat 35408, .negSucc 29214, .ofNat 17993, .negSucc 8489, .ofNat 3055, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 9, .ofNat 21, .negSucc 187, .ofNat 673, .negSucc 1626, .ofNat 2930, .negSucc 3962, .ofNat 3722, .negSucc 1455, .negSucc 2466, .ofNat 6291, .negSucc 7854, .ofNat 6442, .negSucc 3892, .ofNat 3476, .negSucc 6935, .ofNat 12377, .negSucc 15414, .ofNat 13074, .negSucc 7085, .ofNat 3282, .negSucc 6779, .ofNat 16877, .negSucc 26964, .ofNat 30204, .negSucc 25208, .ofNat 16081, .negSucc 7872, .ofNat 2923, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 69, .negSucc 190, .ofNat 347, .negSucc 327, .negSucc 246, .ofNat 1643, .negSucc 3512, .ofNat 4767, .negSucc 4409, .ofNat 3055, .negSucc 3486, .ofNat 8775, .negSucc 18887, .ofNat 29489, .negSucc 35503, .ofNat 36569, .negSucc 37418, .ofNat 40892, .negSucc 41521, .ofNat 29693, .negSucc 3635, .negSucc 25366, .ofNat 42171, .negSucc 41028, .ofNat 28388, .negSucc 14608, .ofNat 5605, .negSucc 1565, .ofNat 302, .negSucc 35, .ofNat 2]
noncomputable def poly10_39_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 70, .negSucc 198, .ofNat 374, .negSucc 355, .negSucc 400, .ofNat 2575, .negSucc 6427, .ofNat 11282, .negSucc 15776, .ofNat 19214, .negSucc 22845, .ofNat 29129, .negSucc 38466, .ofNat 46291, .negSucc 44517, .ofNat 27727, .ofNat 1404, .negSucc 33608, .ofNat 60694, .negSucc 81034, .ofNat 96588, .negSucc 105662, .ofNat 101745, .negSucc 81074, .ofNat 49605, .negSucc 19978, .ofNat 1710, .ofNat 4526, .negSucc 4009, .ofNat 1955, .negSucc 627, .ofNat 133, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 73, .negSucc 233, .ofNat 581, .negSucc 1172, .ofNat 1992, .negSucc 2912, .ofNat 3731, .negSucc 4217, .ofNat 4215, .negSucc 3773, .ofNat 3299, .negSucc 3406, .ofNat 4285, .negSucc 4910, .ofNat 3254, .ofNat 1737, .negSucc 7491, .ofNat 7815, .ofNat 2406, .negSucc 21293, .ofNat 39930, .negSucc 49535, .ofNat 48190, .negSucc 40063, .ofNat 29958, .negSucc 20288, .ofNat 12021, .negSucc 5914, .ofNat 2295, .negSucc 665, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 50, .negSucc 97, .ofNat 37, .ofNat 464, .negSucc 1911, .ofNat 4653, .negSucc 8245, .ofNat 10979, .negSucc 10177, .ofNat 3628, .ofNat 8558, .negSucc 23068, .ofNat 34597, .negSucc 38530, .ofNat 33208, .negSucc 20254, .ofNat 3343, .ofNat 13556, .negSucc 27941, .ofNat 39839, .negSucc 50438, .ofNat 58811, .negSucc 60953, .ofNat 53652, .negSucc 38795, .ofNat 22523, .negSucc 10285, .ofNat 3605, .negSucc 934, .ofNat 169, .negSucc 18, .ofNat 1]
noncomputable def poly10_39_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 25, .ofNat 125, .negSucc 417, .ofNat 1072, .negSucc 2210, .ofNat 3769, .negSucc 5374, .ofNat 6394, .negSucc 6146, .ofNat 4231, .negSucc 750, .negSucc 3695, .ofNat 8297, .negSucc 12248, .ofNat 14595, .negSucc 13922, .ofNat 8809, .ofNat 763, .negSucc 12288, .ofNat 21573, .negSucc 25526, .ofNat 24802, .negSucc 23345, .ofNat 24423, .negSucc 27028, .ofNat 27134, .negSucc 22403, .ofNat 14605, .negSucc 7359, .ofNat 2806, .negSucc 782, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 36, .ofNat 186, .negSucc 639, .ofNat 1655, .negSucc 3363, .ofNat 5530, .negSucc 7555, .ofNat 9008, .negSucc 10300, .ofNat 12692, .negSucc 17186, .ofNat 23380, .negSucc 29804, .ofNat 35837, .negSucc 42841, .ofNat 52306, .negSucc 61949, .ofNat 64371, .negSucc 51909, .ofNat 24970, .ofNat 5074, .negSucc 23670, .ofNat 24864, .negSucc 14743, .ofNat 3887, .ofNat 1704, .negSucc 2481, .ofNat 1430, .negSucc 509, .ofNat 117, .negSucc 15, .ofNat 1]
noncomputable def poly10_39_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 35, .negSucc 97, .ofNat 175, .negSucc 121, .negSucc 389, .ofNat 1802, .negSucc 4397, .ofNat 8047, .negSucc 12329, .ofNat 17147, .negSucc 23094, .ofNat 30624, .negSucc 38190, .ofNat 41636, .negSucc 36856, .ofNat 24211, .negSucc 9551, .negSucc 770, .ofNat 6271, .negSucc 12318, .ofNat 22975, .negSucc 34858, .ofNat 39557, .negSucc 32128, .ofNat 16318, .negSucc 1127, .negSucc 6892, .ofNat 7588, .negSucc 4825, .ofNat 2108, .negSucc 645, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 36, .negSucc 107, .ofNat 227, .negSucc 306, .ofNat 115, .ofNat 665, .negSucc 2148, .ofNat 3889, .negSucc 4822, .ofNat 3926, .negSucc 1338, .negSucc 1015, .ofNat 452, .ofNat 3888, .negSucc 8703, .ofNat 7128, .ofNat 6907, .negSucc 33370, .ofNat 64846, .negSucc 91130, .ofNat 105621, .negSucc 107511, .ofNat 99093, .negSucc 82844, .ofNat 61576, .negSucc 39507, .ofNat 21233, .negSucc 9282, .ofNat 3198, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 38, .negSucc 130, .ofNat 363, .negSucc 848, .ofNat 1729, .negSucc 3107, .ofNat 4931, .negSucc 6803, .ofNat 7924, .negSucc 7362, .ofNat 4798, .negSucc 1218, .negSucc 1277, .ofNat 1080, .ofNat 988, .negSucc 1500, .negSucc 2785, .ofNat 11197, .negSucc 18467, .ofNat 18965, .negSucc 12412, .ofNat 5167, .negSucc 4783, .ofNat 12750, .negSucc 22935, .ofNat 27528, .negSucc 23924, .ofNat 15639, .negSucc 7768, .ofNat 2908, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 26, .negSucc 55, .ofNat 44, .ofNat 175, .negSucc 885, .ofNat 2357, .negSucc 4530, .ofNat 6733, .negSucc 7709, .ofNat 6248, .negSucc 2179, .negSucc 2903, .ofNat 6162, .negSucc 5524, .ofNat 2127, .negSucc 704, .ofNat 6109, .negSucc 17344, .ofNat 24631, .negSucc 14932, .negSucc 15952, .ofNat 56023, .negSucc 84187, .ofNat 86819, .negSucc 67347, .ofNat 40381, .negSucc 18758, .ofNat 6659, .negSucc 1750, .ofNat 322, .negSucc 36, .ofNat 2]
noncomputable def poly10_39_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 15, .ofNat 6, .negSucc 191, .ofNat 850, .negSucc 2414, .ofNat 5172, .negSucc 8769, .ofNat 11858, .negSucc 12301, .ofNat 8193, .ofNat 827, .negSucc 12921, .ofNat 24861, .negSucc 33762, .ofNat 38167, .negSucc 37387, .ofNat 30358, .negSucc 16161, .negSucc 3727, .ofNat 24338, .negSucc 39352, .ofNat 45128, .negSucc 42869, .ofNat 36862, .negSucc 30545, .ofNat 24522, .negSucc 18049, .ofNat 11358, .negSucc 5779, .ofNat 2278, .negSucc 664, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s36 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 87, .negSucc 277, .ofNat 624, .negSucc 936, .ofNat 600, .ofNat 1384, .negSucc 5825, .ofNat 12534, .negSucc 20137, .ofNat 27292, .negSucc 34432, .ofNat 43742, .negSucc 55946, .ofNat 66610, .negSucc 67169, .ofNat 52198, .negSucc 26136, .ofNat 665, .ofNat 16366, .negSucc 28113, .ofNat 43041, .negSucc 63034, .ofNat 79694, .negSucc 82592, .ofNat 69353, .negSucc 47086, .ofNat 25723, .negSucc 11169, .ofNat 3771, .negSucc 953, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly10_39_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 88, .negSucc 288, .ofNat 686, .negSucc 1173, .ofNat 1290, .negSucc 257, .negSucc 2439, .ofNat 6127, .negSucc 8472, .ofNat 6564, .ofNat 544, .negSucc 9653, .ofNat 14336, .negSucc 9780, .negSucc 1268, .ofNat 6962, .ofNat 7405, .negSucc 48393, .ofNat 107541, .negSucc 165500, .ofNat 204499, .negSucc 218333, .ofNat 211883, .negSucc 192844, .ofNat 165327, .negSucc 130724, .ofNat 92229, .negSucc 56166, .ofNat 28666, .negSucc 11918, .ofNat 3911, .negSucc 970, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly10_39_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 17, .ofNat 90, .negSucc 313, .ofNat 845, .negSucc 1851, .ofNat 3446, .negSucc 5644, .ofNat 8413, .negSucc 11645, .ofNat 14967, .negSucc 17471, .ofNat 17970, .negSucc 15993, .ofNat 12809, .negSucc 10858, .ofNat 11231, .negSucc 11358, .ofNat 6341, .ofNat 5867, .negSucc 20340, .ofNat 27909, .negSucc 23630, .ofNat 12379, .negSucc 4672, .ofNat 6627, .negSucc 14779, .ofNat 20823, .negSucc 19964, .ofNat 13913, .negSucc 7222, .ofNat 2789, .negSucc 781, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly10_39_s39 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 15, .ofNat 65, .negSucc 153, .ofNat 153, .ofNat 402, .negSucc 2396, .ofNat 6779, .negSucc 13567, .ofNat 20717, .negSucc 23920, .ofNat 18310, .negSucc 1556, .negSucc 23725, .ofNat 50651, .negSucc 71840, .ofNat 83253, .negSucc 84424, .ofNat 75372, .negSucc 54635, .ofNat 21758, .ofNat 18542, .negSucc 55943, .ofNat 79280, .negSucc 82719, .ofNat 68825, .negSucc 46501, .ofNat 25427, .negSucc 11083, .ofNat 3757, .negSucc 952, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly10_39_s40 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 28, .ofNat 152, .negSucc 548, .ofNat 1510, .negSucc 3336, .ofNat 6166, .negSucc 9898, .ofNat 14432, .negSucc 19969, .ofNat 26852, .negSucc 34623, .ofNat 41251, .negSucc 43940, .ofNat 41671, .negSucc 36884, .ofNat 33413, .negSucc 31459, .ofNat 25326, .negSucc 8589, .negSucc 16883, .ofNat 38726, .negSucc 43792, .ofNat 30809, .negSucc 11773, .ofNat 393, .negSucc 500, .ofNat 5962, .negSucc 9299, .ofNat 8227, .negSucc 4950, .ofNat 2124, .negSucc 646, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly10_39_s41 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 40, .ofNat 225, .negSucc 845, .ofNat 2410, .negSucc 5486, .ofNat 10371, .negSucc 16872, .ofNat 24705, .negSucc 34312, .ofNat 47061, .negSucc 63660, .ofNat 81684, .negSucc 95168, .ofNat 98480, .negSucc 91772, .ofNat 81621, .negSucc 73742, .ofNat 64412, .negSucc 42031, .ofNat 1030, .ofNat 46086, .negSucc 74771, .ofNat 69401, .negSucc 37304, .ofNat 1260, .ofNat 20012, .negSucc 23177, .ofNat 16226, .negSucc 8123, .ofNat 3007, .negSucc 812, .ofNat 153, .negSucc 17, .ofNat 1]

noncomputable def poly10_39 : ℕ → List ℤ
  | 0 => poly10_39_s0
  | 1 => poly10_39_s1
  | 2 => poly10_39_s2
  | 3 => poly10_39_s3
  | 4 => poly10_39_s4
  | 5 => poly10_39_s5
  | 6 => poly10_39_s6
  | 7 => poly10_39_s7
  | 8 => poly10_39_s8
  | 9 => poly10_39_s9
  | 10 => poly10_39_s10
  | 11 => poly10_39_s11
  | 12 => poly10_39_s12
  | 13 => poly10_39_s13
  | 14 => poly10_39_s14
  | 15 => poly10_39_s15
  | 16 => poly10_39_s16
  | 17 => poly10_39_s17
  | 18 => poly10_39_s18
  | 19 => poly10_39_s19
  | 20 => poly10_39_s20
  | 21 => poly10_39_s21
  | 22 => poly10_39_s22
  | 23 => poly10_39_s23
  | 24 => poly10_39_s24
  | 25 => poly10_39_s25
  | 26 => poly10_39_s26
  | 27 => poly10_39_s27
  | 28 => poly10_39_s28
  | 29 => poly10_39_s29
  | 30 => poly10_39_s30
  | 31 => poly10_39_s31
  | 32 => poly10_39_s32
  | 33 => poly10_39_s33
  | 34 => poly10_39_s34
  | 35 => poly10_39_s35
  | 36 => poly10_39_s36
  | 37 => poly10_39_s37
  | 38 => poly10_39_s38
  | 39 => poly10_39_s39
  | 40 => poly10_39_s40
  | 41 => poly10_39_s41
  | 42 => []
  | 43 => polyD10_39
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit10_39 : OrbitCert where
  a := 10
  b := 39
  k := 1
  n := 42
  node := node10_39
  win := winIdx10_39
  lose := loseIdx10_39
  dist := dist10_39
  poly := poly10_39
  polyD := polyD10_39

theorem orbit10_39_graph : orbit10_39.checkGraph = true := by
  decide +kernel

theorem orbit10_39_harmonic_part1 :
    (List.range' 0 20).all orbit10_39.harmonicAt = true := by
  decide +kernel

theorem orbit10_39_harmonic_part2 :
    (List.range' 20 20).all orbit10_39.harmonicAt = true := by
  decide +kernel

theorem orbit10_39_harmonic_part3 :
    (List.range' 40 2).all orbit10_39.harmonicAt = true := by
  decide +kernel

theorem orbit10_39_harmonic : ∀ i < orbit10_39.n, orbit10_39.harmonicAt i = true := by
  intro i hi
  have hn : orbit10_39.n = 42 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 42)) with h | h | h
  · exact range'_all_apply orbit10_39_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit10_39_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit10_39_harmonic_part3 (by omega) (by omega)

theorem orbit10_39_excess :
    zpolyEq (orbit10_39.excessPoly 15 25 5)
      (zpolyShift 4 (zpolyMulOneSub2W polyR10_39)) = true := by
  decide +kernel

theorem polyR10_39_bern : bernCert polyR10_39 bernR10_39 = true := by
  decide +kernel

theorem polyD10_39_bern : bernCert polyD10_39 bernD10_39 = true := by
  decide +kernel

theorem polyR10_39_quarter : homogQuarter polyR10_39 = (4717907234754155172, 33) := by
  decide +kernel

theorem polyD10_39_quarter : homogQuarter polyD10_39 = (2815571146540617102820, 37) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{10/39} ⊆ S_{10/39}`: the cap is obstructed. -/
theorem coarseGrid_subset_10_39 :
    CoarseGrid 39 ⊆ ReachableOneSubL ((10 : ℝ) / 39) := by
  have hmem : (10, 39) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (10, 39) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 10/39`. -/
theorem no_schweinsberg_10_39 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((10 : ℝ) / 39) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 10) (b := 39)
    (by omega) (by omega) coarseGrid_subset_10_39

theorem fortune_10_39_mem :
    ((29 : ℝ) / 78) ∈ Set.Ioo ((10 : ℝ) / 39) (1 - ((10 : ℝ) / 39)) := by
  constructor <;> norm_num

theorem stake_10_39_lt_boldStake :
    ((19 : ℝ) / 78) < boldStake ((10 : ℝ) / 39) ((29 : ℝ) / 78) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_10_39 :
    IsValidStake ((10 : ℝ) / 39) ((29 : ℝ) / 78) ((19 : ℝ) / 78) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR10_39_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR10_39 w :=
  zpolyEval_pos_of_bernCert polyR10_39_bern hw

lemma polyD10_39_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD10_39 w :=
  zpolyEval_pos_of_bernCert polyD10_39_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 10/39` at
`(29/78, 19/78)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_10_39_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 39) w Q) :
    bellmanExcess w Q ((29 : ℝ) / 78) ((19 : ℝ) / 78) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR10_39 w / zpolyEval polyD10_39 w :=
  orbit10_39.excess_eq orbit10_39_graph orbit10_39_harmonic
    (ix := 15) (ip := 25) (im := 5) (by decide) (by decide) (by decide)
    orbit10_39_excess
    (by rw [show orbit10_39.a = 10 from rfl, show orbit10_39.b = 39 from rfl]; norm_num)
    (by rw [show orbit10_39.node 15 = 29 from rfl, show orbit10_39.M = 78 from rfl]; norm_num)
    (by rw [show orbit10_39.node 25 = 48 from rfl, show orbit10_39.M = 78 from rfl]; norm_num)
    (by rw [show orbit10_39.node 5 = 10 from rfl, show orbit10_39.M = 78 from rfl]; norm_num)
    hw (polyD10_39_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_10_39_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((10 : ℝ) / 39) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((29 : ℝ) / 78) ((19 : ℝ) / 78) =
      1179476808688538793 / 1407785573270308551410 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_10_39_eq_rat hw hQ, zpolyEval_quarter polyR10_39_quarter,
    zpolyEval_quarter polyD10_39_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `19/78` strictly beats bold play at `29/78`. -/
theorem bellmanExcess_10_39_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 39) w Q) :
    0 < bellmanExcess w Q ((29 : ℝ) / 78) ((19 : ℝ) / 78) := by
  rw [bellmanExcess_10_39_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR10_39_pos hw
  have hD_pos := polyD10_39_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (10/39) w` has strictly positive
one-step Bellman excess at `(29/78, 19/78)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_10_39_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((10 : ℝ) / 39) w) ((29 : ℝ) / 78) ((19 : ℝ) / 78) :=
  bellmanExcess_10_39_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 10/39` (used in `Sturm50`). -/
theorem witness_10_39 :
    ∃ x s : ℝ, x ∈ DyadicOver 39 ∧ s ∈ DyadicOver 39 ∧
      0 < s ∧ s < boldStake ((10 : ℝ) / 39) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 39) w) x s :=
  ⟨((29 : ℝ) / 78), ((19 : ℝ) / 78),
    ⟨1, 29, by push_cast; norm_num⟩,
    ⟨1, 19, by push_cast; norm_num⟩,
    by norm_num, stake_10_39_lt_boldStake, fun _ hw => boldValue_10_39_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 10/39` (used in `Sturm50`). -/
theorem valid_witness_10_39 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((10 : ℝ) / 39) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 39) w) x s :=
  ⟨((29 : ℝ) / 78), ⟨by norm_num, by norm_num⟩, ((19 : ℝ) / 78), isValidStake_10_39,
    fun _ hw => boldValue_10_39_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

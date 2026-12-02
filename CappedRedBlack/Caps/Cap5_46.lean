module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/46`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 27/184` and stake `s = 17/184` (bold stake `5/46`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 64 states `node i / 184`
(`184 = 2^2 · 46`). Each state's bold value is `poly i / D` with `D` of degree
40; the excess numerator is `w^10 (1 - 2w) R(w)` with `R` of degree 34. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_46 : ℕ → ℕ
  | 0 => 4
  | 1 => 7
  | 2 => 8
  | 3 => 10
  | 4 => 12
  | 5 => 14
  | 6 => 16
  | 7 => 20
  | 8 => 24
  | 9 => 27
  | 10 => 28
  | 11 => 30
  | 12 => 32
  | 13 => 36
  | 14 => 40
  | 15 => 44
  | 16 => 47
  | 17 => 48
  | 18 => 50
  | 19 => 52
  | 20 => 56
  | 21 => 60
  | 22 => 64
  | 23 => 67
  | 24 => 68
  | 25 => 70
  | 26 => 72
  | 27 => 76
  | 28 => 80
  | 29 => 84
  | 30 => 87
  | 31 => 88
  | 32 => 90
  | 33 => 92
  | 34 => 96
  | 35 => 100
  | 36 => 104
  | 37 => 107
  | 38 => 108
  | 39 => 110
  | 40 => 112
  | 41 => 116
  | 42 => 120
  | 43 => 124
  | 44 => 127
  | 45 => 128
  | 46 => 130
  | 47 => 132
  | 48 => 136
  | 49 => 140
  | 50 => 144
  | 51 => 147
  | 52 => 148
  | 53 => 150
  | 54 => 152
  | 55 => 156
  | 56 => 160
  | 57 => 164
  | 58 => 167
  | 59 => 168
  | 60 => 170
  | 61 => 172
  | 62 => 176
  | 63 => 180
  | 64 => 0
  | 65 => 184
  | _ => 0

noncomputable def winIdx5_46 : ℕ → ℕ
  | 0 => 2
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 10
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
  | 26 => 33
  | 27 => 34
  | 28 => 35
  | 29 => 36
  | 30 => 37
  | 31 => 38
  | 32 => 39
  | 33 => 40
  | 34 => 41
  | 35 => 42
  | 36 => 43
  | 37 => 44
  | 38 => 45
  | 39 => 46
  | 40 => 47
  | 41 => 48
  | 42 => 49
  | 43 => 50
  | 44 => 51
  | 45 => 52
  | 46 => 53
  | 47 => 54
  | 48 => 55
  | 49 => 56
  | 50 => 57
  | 51 => 58
  | 52 => 59
  | 53 => 60
  | 54 => 61
  | 55 => 62
  | 56 => 63
  | 57 => 65
  | 58 => 65
  | 59 => 65
  | 60 => 65
  | 61 => 65
  | 62 => 65
  | 63 => 65
  | _ => 64

noncomputable def loseIdx5_46 : ℕ → ℕ
  | 0 => 64
  | 1 => 64
  | 2 => 64
  | 3 => 64
  | 4 => 64
  | 5 => 64
  | 6 => 64
  | 7 => 64
  | 8 => 0
  | 9 => 1
  | 10 => 2
  | 11 => 3
  | 12 => 4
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
  | 28 => 21
  | 29 => 22
  | 30 => 23
  | 31 => 24
  | 32 => 25
  | 33 => 26
  | 34 => 27
  | 35 => 28
  | 36 => 29
  | 37 => 30
  | 38 => 31
  | 39 => 32
  | 40 => 33
  | 41 => 34
  | 42 => 35
  | 43 => 36
  | 44 => 37
  | 45 => 38
  | 46 => 39
  | 47 => 40
  | 48 => 41
  | 49 => 42
  | 50 => 43
  | 51 => 44
  | 52 => 45
  | 53 => 46
  | 54 => 47
  | 55 => 48
  | 56 => 49
  | 57 => 50
  | 58 => 53
  | 59 => 54
  | 60 => 55
  | 61 => 56
  | 62 => 59
  | 63 => 62
  | _ => 64

noncomputable def dist5_46 : ℕ → ℕ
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
  | 20 => 3
  | 21 => 3
  | 22 => 4
  | 23 => 4
  | 24 => 4
  | 25 => 4
  | 26 => 4
  | 27 => 4
  | 28 => 4
  | 29 => 5
  | 30 => 5
  | 31 => 5
  | 32 => 5
  | 33 => 5
  | 34 => 5
  | 35 => 5
  | 36 => 4
  | 37 => 4
  | 38 => 4
  | 39 => 4
  | 40 => 4
  | 41 => 4
  | 42 => 4
  | 43 => 3
  | 44 => 3
  | 45 => 3
  | 46 => 3
  | 47 => 3
  | 48 => 3
  | 49 => 3
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 2
  | 56 => 2
  | 57 => 1
  | 58 => 1
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 1
  | 63 => 1
  | _ => 0

/-- Common denominator `D` (degree 40) of every orbit value. -/
noncomputable def polyD5_46 : List ℤ := [.ofNat 1, .negSucc 31, .ofNat 500, .negSucc 5075, .ofNat 37583, .negSucc 215919, .ofNat 999551, .negSucc 3819853, .ofNat 12236894, .negSucc 33130280, .ofNat 75858250, .negSucc 145401879, .ofNat 225796685, .negSucc 256317087, .ofNat 115487080, .ofNat 360846600, .negSucc 1306894771, .ofNat 2712231023, .negSucc 4325035312, .ofNat 5657304054, .negSucc 6139487099, .ofNat 5379234522, .negSucc 3389449333, .ofNat 640277024, .ofNat 2116857348, .negSucc 4165211235, .ofNat 5104989964, .negSucc 4957991687, .ofNat 4068603104, .negSucc 2891779703, .ofNat 1798157960, .negSucc 980754687, .ofNat 468125392, .negSucc 194283071, .ofNat 69355968, .negSucc 20952191, .ofNat 5228288, .negSucc 1038463, .ofNat 154496, .negSucc 15359, .ofNat 768]

/-- Stripped excess numerator core `R` (degree 34). -/
noncomputable def polyR5_46 : List ℤ := [.ofNat 1, .negSucc 25, .ofNat 326, .negSucc 2618, .ofNat 15101, .negSucc 66285, .ofNat 228938, .negSucc 632381, .ofNat 1397788, .negSucc 2413285, .ofNat 2968817, .negSucc 1525201, .negSucc 3899605, .ofNat 14459674, .negSucc 28832414, .ofNat 42495790, .negSucc 49110654, .ofNat 43791527, .negSucc 26329289, .ofNat 1990465, .ofNat 20958991, .negSucc 35478139, .ofNat 38952848, .negSucc 33519999, .ofNat 23850603, .negSucc 14309725, .ofNat 7282524, .negSucc 3138463, .ofNat 1136648, .negSucc 341151, .ofNat 82963, .negSucc 15763, .ofNat 2201, .negSucc 200, .ofNat 9]

noncomputable def bernR5_46 : List ℕ := [8043, 357910, 7849380, 113023008, 1200653104, 10023129088, 68383050240, 391476461568, 1915935472640, 8126506564608, 30178798857216, 98881217396736, 287512401035264, 745081818677248, 1726266696482816, 3583293931945984, 6672077281558528, 11148952106041344, 16713594887733248, 22455506365841408, 26991528074280960, 28952009826631680, 27618260518174720, 23327537178345472, 17348871399145472, 11280902395002880, 6356472678055936, 3068610520023040, 1250510329872384, 421758272274432, 114541409075200, 24062554275840, 3667902070784, 360777252864, 17179869184]

noncomputable def bernD5_46 : List ℕ := [300288, 12011520, 246297088, 3425598464, 36138414080, 306928939008, 2176908267520, 13213017235456, 69828096274432, 325411295592448, 1350073770565632, 5023235530833920, 16856628295106560, 51242229461090304, 141588955305148416, 356529507824173056, 819695455427100672, 1722957767028768768, 3313707527049838592, 5833415409001299968, 9398651733564981248, 13852464216809668608, 18660089776819929088, 22942939044712022016, 25701766588843163648, 26174283225459851264, 24163949660826763264, 20153694975931973632, 15122659399794950144, 10157725797536759808, 6070048653479772160, 3202915766571630592, 1478437342258659328, 590008505084149760, 200511458746826752, 56876911871131648, 13098963058032640, 2352405127626752, 308962767405056, 26388279066624, 1099511627776]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_46_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 223, .negSucc 1326, .ofNat 4598, .negSucc 4169, .negSucc 55510, .ofNat 415808, .negSucc 1791310, .ofNat 5742658, .negSucc 14790340, .ofNat 31704401, .negSucc 57688985, .ofNat 90169220, .negSucc 121927453, .ofNat 143149114, .negSucc 145997023, .ofNat 128987756, .negSucc 98014163, .ofNat 63157388, .negSucc 33561847, .ofNat 13805920, .negSucc 3568807, .negSucc 222807, .ofNat 880688, .negSucc 576431, .ofNat 240960, .negSucc 71583, .ofNat 14912, .negSucc 1983, .ofNat 128]
noncomputable def poly5_46_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 306, .negSucc 2441, .ofNat 14274, .negSucc 65054, .ofNat 240085, .negSucc 734557, .ofNat 1888687, .negSucc 4100798, .ofNat 7477949, .negSucc 11192121, .ofNat 12838485, .negSucc 8472067, .negSucc 6032048, .ofNat 32460704, .negSucc 67977824, .ofNat 104954753, .negSucc 133677622, .ofNat 146585642, .negSucc 141441376, .ofNat 121636122, .negSucc 93913595, .ofNat 65281368, .negSucc 40786231, .ofNat 22760076, .negSucc 11220915, .ofNat 4811320, .negSucc 1756675, .ofNat 530728, .negSucc 127375, .ofNat 22784, .negSucc 2703, .ofNat 160]
noncomputable def poly5_46_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 223, .negSucc 1326, .ofNat 4598, .negSucc 4169, .negSucc 55510, .ofNat 415808, .negSucc 1791310, .ofNat 5742658, .negSucc 14790340, .ofNat 31704401, .negSucc 57688985, .ofNat 90169220, .negSucc 121927453, .ofNat 143149114, .negSucc 145997023, .ofNat 128987756, .negSucc 98014163, .ofNat 63157388, .negSucc 33561847, .ofNat 13805920, .negSucc 3568807, .negSucc 222807, .ofNat 880688, .negSucc 576431, .ofNat 240960, .negSucc 71583, .ofNat 14912, .negSucc 1983, .ofNat 128]
noncomputable def poly5_46_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 76, .ofNat 961, .negSucc 7757, .ofNat 45468, .negSucc 205842, .ofNat 747743, .negSucc 2234353, .ofNat 5583412, .negSucc 11788848, .ofNat 21131475, .negSucc 32103761, .ofNat 40865417, .negSucc 42212072, .ofNat 32219454, .negSucc 11221767, .negSucc 15112889, .ofNat 37958190, .negSucc 49769367, .ofNat 48119244, .negSucc 36390635, .ofNat 21135140, .negSucc 8245607, .ofNat 507504, .ofNat 2432888, .negSucc 2507703, .ofNat 1596464, .negSucc 754287, .ofNat 273984, .negSucc 75679, .ofNat 15168, .negSucc 1983, .ofNat 128]
noncomputable def poly5_46_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 303, .negSucc 2363, .ofNat 13294, .negSucc 57150, .ofNat 194250, .negSucc 531852, .ofNat 1182018, .negSucc 2126448, .ofNat 3053239, .negSucc 3423041, .ofNat 3080220, .negSucc 3332957, .ofNat 7644778, .negSucc 20675799, .ofNat 45302404, .negSucc 79217795, .ofNat 113991324, .negSucc 138261191, .ofNat 143534320, .negSucc 128686119, .ofNat 100076968, .negSucc 67561295, .ofNat 39495344, .negSucc 19876543, .ofNat 8527552, .negSucc 3072255, .ofNat 908544, .negSucc 212863, .ofNat 37248, .negSucc 4351, .ofNat 256]
noncomputable def poly5_46_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 306, .negSucc 2441, .ofNat 14274, .negSucc 65054, .ofNat 240085, .negSucc 734557, .ofNat 1888687, .negSucc 4100798, .ofNat 7477949, .negSucc 11192121, .ofNat 12838485, .negSucc 8472067, .negSucc 6032048, .ofNat 32460704, .negSucc 67977824, .ofNat 104954753, .negSucc 133677622, .ofNat 146585642, .negSucc 141441376, .ofNat 121636122, .negSucc 93913595, .ofNat 65281368, .negSucc 40786231, .ofNat 22760076, .negSucc 11220915, .ofNat 4811320, .negSucc 1756675, .ofNat 530728, .negSucc 127375, .ofNat 22784, .negSucc 2703, .ofNat 160]
noncomputable def poly5_46_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 223, .negSucc 1326, .ofNat 4598, .negSucc 4169, .negSucc 55510, .ofNat 415808, .negSucc 1791310, .ofNat 5742658, .negSucc 14790340, .ofNat 31704401, .negSucc 57688985, .ofNat 90169220, .negSucc 121927453, .ofNat 143149114, .negSucc 145997023, .ofNat 128987756, .negSucc 98014163, .ofNat 63157388, .negSucc 33561847, .ofNat 13805920, .negSucc 3568807, .negSucc 222807, .ofNat 880688, .negSucc 576431, .ofNat 240960, .negSucc 71583, .ofNat 14912, .negSucc 1983, .ofNat 128]
noncomputable def poly5_46_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 76, .ofNat 961, .negSucc 7757, .ofNat 45468, .negSucc 205842, .ofNat 747743, .negSucc 2234353, .ofNat 5583412, .negSucc 11788848, .ofNat 21131475, .negSucc 32103761, .ofNat 40865417, .negSucc 42212072, .ofNat 32219454, .negSucc 11221767, .negSucc 15112889, .ofNat 37958190, .negSucc 49769367, .ofNat 48119244, .negSucc 36390635, .ofNat 21135140, .negSucc 8245607, .ofNat 507504, .ofNat 2432888, .negSucc 2507703, .ofNat 1596464, .negSucc 754287, .ofNat 273984, .negSucc 75679, .ofNat 15168, .negSucc 1983, .ofNat 128]
noncomputable def poly5_46_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 303, .negSucc 2363, .ofNat 13294, .negSucc 57150, .ofNat 194250, .negSucc 531852, .ofNat 1182018, .negSucc 2126448, .ofNat 3053239, .negSucc 3423041, .ofNat 3080220, .negSucc 3332957, .ofNat 7644778, .negSucc 20675799, .ofNat 45302404, .negSucc 79217795, .ofNat 113991324, .negSucc 138261191, .ofNat 143534320, .negSucc 128686119, .ofNat 100076968, .negSucc 67561295, .ofNat 39495344, .negSucc 19876543, .ofNat 8527552, .negSucc 3072255, .ofNat 908544, .negSucc 212863, .ofNat 37248, .negSucc 4351, .ofNat 256]
noncomputable def poly5_46_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 305, .negSucc 2416, .ofNat 13977, .negSucc 62843, .ofNat 228687, .negSucc 692600, .ofNat 1782862, .negSucc 3966946, .ofNat 7737134, .negSucc 13379321, .ofNat 20671186, .negSucc 28572359, .ofNat 34968417, .negSucc 36618788, .ofNat 29627488, .negSucc 10722963, .negSucc 20874130, .ofNat 61943189, .negSucc 105265673, .ofNat 141555367, .negSucc 162582524, .ofNat 164079838, .negSucc 147162299, .ofNat 117676992, .negSucc 83783666, .ofNat 52894588, .negSucc 29432143, .ofNat 14322504, .negSucc 6035511, .ofNat 2173936, .negSucc 657266, .ofNat 162426, .negSucc 31488, .ofNat 4475, .negSucc 410, .ofNat 18]
noncomputable def poly5_46_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 306, .negSucc 2441, .ofNat 14274, .negSucc 65054, .ofNat 240085, .negSucc 734557, .ofNat 1888687, .negSucc 4100798, .ofNat 7477949, .negSucc 11192121, .ofNat 12838485, .negSucc 8472067, .negSucc 6032048, .ofNat 32460704, .negSucc 67977824, .ofNat 104954753, .negSucc 133677622, .ofNat 146585642, .negSucc 141441376, .ofNat 121636122, .negSucc 93913595, .ofNat 65281368, .negSucc 40786231, .ofNat 22760076, .negSucc 11220915, .ofNat 4811320, .negSucc 1756675, .ofNat 530728, .negSucc 127375, .ofNat 22784, .negSucc 2703, .ofNat 160]
noncomputable def poly5_46_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 279, .negSucc 2086, .ofNat 11249, .negSucc 46295, .ofNat 149950, .negSucc 385704, .ofNat 772479, .negSucc 1094253, .ofNat 573821, .ofNat 2436610, .negSucc 10375602, .ofNat 25567294, .negSucc 48416922, .ofNat 75450341, .negSucc 98708657, .ofNat 107855862, .negSucc 94837189, .ofNat 58812010, .negSucc 8109568, .negSucc 42656071, .ofNat 79078806, .negSucc 93304015, .ofNat 86549587, .negSucc 66793339, .ofNat 43742121, .negSucc 24437304, .ofNat 11614059, .negSucc 4653899, .ofNat 1548638, .negSucc 418061, .ofNat 88314, .negSucc 13755, .ofNat 1412, .negSucc 71]
noncomputable def poly5_46_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 223, .negSucc 1326, .ofNat 4598, .negSucc 4169, .negSucc 55510, .ofNat 415808, .negSucc 1791310, .ofNat 5742658, .negSucc 14790340, .ofNat 31704401, .negSucc 57688985, .ofNat 90169220, .negSucc 121927453, .ofNat 143149114, .negSucc 145997023, .ofNat 128987756, .negSucc 98014163, .ofNat 63157388, .negSucc 33561847, .ofNat 13805920, .negSucc 3568807, .negSucc 222807, .ofNat 880688, .negSucc 576431, .ofNat 240960, .negSucc 71583, .ofNat 14912, .negSucc 1983, .ofNat 128]
noncomputable def poly5_46_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 50, .ofNat 636, .negSucc 5169, .ofNat 30825, .negSucc 143870, .ofNat 547996, .negSucc 1753413, .ofNat 4813033, .negSucc 11509243, .ofNat 24236939, .negSucc 45264032, .ofNat 75240738, .negSucc 111391923, .ofNat 146554047, .negSucc 170435273, .ofNat 173485185, .negSucc 151780709, .ofNat 109894813, .negSucc 59464196, .ofNat 13983925, .ofNat 16999090, .negSucc 30909443, .ofNat 31245460, .negSucc 24235799, .ofNat 15508728, .negSucc 8373219, .ofNat 3824796, .negSucc 1464187, .ofNat 459992, .negSucc 114415, .ofNat 21200, .negSucc 2607, .ofNat 160]
noncomputable def poly5_46_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 76, .ofNat 961, .negSucc 7757, .ofNat 45468, .negSucc 205842, .ofNat 747743, .negSucc 2234353, .ofNat 5583412, .negSucc 11788848, .ofNat 21131475, .negSucc 32103761, .ofNat 40865417, .negSucc 42212072, .ofNat 32219454, .negSucc 11221767, .negSucc 15112889, .ofNat 37958190, .negSucc 49769367, .ofNat 48119244, .negSucc 36390635, .ofNat 21135140, .negSucc 8245607, .ofNat 507504, .ofNat 2432888, .negSucc 2507703, .ofNat 1596464, .negSucc 754287, .ofNat 273984, .negSucc 75679, .ofNat 15168, .negSucc 1983, .ofNat 128]
noncomputable def poly5_46_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 303, .negSucc 2364, .ofNat 13317, .negSucc 57395, .ofNat 195800, .negSucc 537777, .ofNat 1190786, .negSucc 2075107, .ofNat 2581920, .negSucc 1215922, .negSucc 4453748, .ofNat 17200041, .negSucc 38849963, .ofNat 68717587, .negSucc 102555801, .ofNat 132878878, .negSucc 151085243, .ofNat 150884946, .negSucc 131450459, .ofNat 98315800, .negSucc 61094583, .ofNat 29157940, .negSucc 7872423, .negSucc 2501815, .ofNat 5181552, .negSucc 4175751, .ofNat 2365664, .negSucc 1030255, .ofNat 349792, .negSucc 90847, .ofNat 17152, .negSucc 2111, .ofNat 128]
noncomputable def poly5_46_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 304, .negSucc 2390, .ofNat 13646, .negSucc 60095, .ofNat 211971, .negSucc 613271, .ofNat 1477722, .negSucc 2992303, .ofNat 5113889, .negSucc 7389835, .ofNat 9092438, .negSucc 9902288, .ofNat 10937810, .negSucc 15308235, .ofNat 27187469, .negSucc 49215716, .ofNat 79564398, .negSucc 110989388, .ofNat 133366702, .negSucc 138707897, .ofNat 125444494, .negSucc 98997660, .ofNat 68387418, .negSucc 41517971, .ofNat 22283933, .negSucc 10651719, .ofNat 4548848, .negSucc 1709731, .ofNat 532484, .negSucc 113467, .ofNat 837, .ofNat 12266, .negSucc 6000, .ofNat 1611, .negSucc 250, .ofNat 18]
noncomputable def poly5_46_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 305, .negSucc 2418, .ofNat 14029, .negSucc 63504, .ofNat 234160, .negSucc 725789, .ofNat 1940028, .negSucc 4572117, .ofNat 9685068, .negSucc 18726090, .ofNat 33371484, .negSucc 54966809, .ofNat 83361338, .negSucc 115397501, .ofNat 144118849, .negSucc 160121814, .ofNat 155468515, .negSucc 128399137, .ofNat 85560543, .negSucc 39535429, .ofNat 2805640, .ofNat 17913600, .negSucc 23411503, .ofNat 19414076, .negSucc 12324411, .ofNat 6268440, .negSucc 2574067, .ofNat 843272, .negSucc 213871, .ofNat 39680, .negSucc 4815, .ofNat 288]
noncomputable def poly5_46_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 276, .negSucc 2006, .ofNat 10211, .negSucc 37576, .ofNat 96724, .negSucc 134393, .negSucc 181106, .ofNat 1887843, .negSucc 7243944, .ofNat 19808871, .negSucc 43295926, .ofNat 78802531, .negSucc 121386101, .ofNat 158527831, .negSucc 173140184, .ofNat 151297084, .negSucc 90946067, .ofNat 5740930, .ofNat 79617989, .negSucc 140544683, .ofNat 163588686, .negSucc 150829791, .ofNat 115930335, .negSucc 75546451, .ofNat 41816737, .negSucc 19496712, .ofNat 7509891, .negSucc 2303147, .ofNat 520366, .negSucc 68397, .negSucc 2533, .ofNat 3396, .negSucc 699, .ofNat 56]
noncomputable def poly5_46_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 249, .negSucc 1654, .ofNat 7265, .negSucc 19827, .ofNat 14934, .ofNat 164407, .negSucc 1065207, .ofNat 4028787, .negSucc 11481873, .ofNat 26524713, .negSucc 51212704, .ofNat 83665958, .negSucc 115514275, .ofNat 132171378, .negSucc 117676445, .ofNat 63009552, .ofNat 26506036, .negSucc 130051731, .ofNat 218690668, .negSucc 267989591, .ofNat 268651632, .negSucc 228985895, .ofNat 168518952, .negSucc 107633071, .ofNat 59612848, .negSucc 28475679, .ofNat 11614720, .negSucc 3982783, .ofNat 1121536, .negSucc 250111, .ofNat 41600, .negSucc 4607, .ofNat 256]
noncomputable def poly5_46_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 51, .ofNat 659, .negSucc 5414, .ofNat 32375, .negSucc 149795, .ofNat 556764, .negSucc 1702072, .ofNat 4341714, .negSucc 9302124, .ofNat 16702970, .negSucc 24731033, .ofNat 28745996, .negSucc 21998536, .negSucc 1304158, .ofNat 41661400, .negSucc 91591382, .ofNat 137365428, .negSucc 165089966, .ofNat 167537723, .negSucc 147187626, .ofNat 113718326, .negSucc 78277211, .ofNat 48620188, .negSucc 27581799, .ofNat 14405232, .negSucc 6916099, .ofNat 3007404, .negSucc 1151643, .ofNat 373496, .negSucc 97519, .ofNat 19088, .negSucc 2479, .ofNat 160]
noncomputable def poly5_46_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 79, .ofNat 1041, .negSucc 8795, .ofNat 54187, .negSucc 259068, .ofNat 999054, .negSucc 3187939, .ofNat 8565509, .negSucc 19606614, .ofNat 38503736, .negSucc 65024085, .ofNat 94100654, .negSucc 115181251, .ofNat 115296944, .negSucc 85653294, .ofNat 28328332, .ofNat 41849312, .negSucc 102840447, .ofNat 135846802, .negSucc 134279247, .ofNat 105645020, .negSucc 65771383, .ofNat 29888252, .negSucc 6320223, .negSucc 4433087, .ofNat 6537056, .negSucc 4858455, .ofNat 2624736, .negSucc 1103951, .ofNat 364832, .negSucc 92831, .ofNat 17280, .negSucc 2111, .ofNat 128]
noncomputable def poly5_46_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 329, .negSucc 2692, .ofNat 15984, .negSucc 73053, .ofNat 266245, .negSucc 789178, .ofNat 1916889, .negSucc 3788978, .ofNat 5890387, .negSucc 6395610, .ofNat 2022532, .ofNat 10696779, .negSucc 32436785, .ofNat 57739851, .negSucc 74235223, .ofNat 66900674, .negSucc 26565043, .negSucc 42324173, .ofNat 120802056, .negSucc 183479711, .ofNat 211125856, .negSucc 199605147, .ofNat 159765840, .negSucc 109558455, .ofNat 64553440, .negSucc 32579847, .ofNat 13965472, .negSucc 5011055, .ofNat 1471200, .negSucc 340959, .ofNat 58752, .negSucc 6719, .ofNat 384]
noncomputable def poly5_46_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 330, .negSucc 2720, .ofNat 16368, .negSucc 76489, .ofNat 288792, .negSucc 904802, .ofNat 2399010, .negSucc 5467766, .ofNat 10863698, .negSucc 19093916, .ofNat 30208894, .negSucc 43952796, .ofNat 60181356, .negSucc 78849012, .ofNat 98774675, .negSucc 115461993, .ofNat 119914850, .negSucc 100838221, .ofNat 50549382, .ofNat 28500965, .negSucc 121376546, .ofNat 205140231, .negSucc 258274944, .ofNat 269724166, .negSucc 242555358, .ofNat 190808939, .negSucc 132129406, .ofNat 80617000, .negSucc 43222163, .ofNat 20244548, .negSucc 8208610, .ofNat 2843469, .negSucc 825693, .ofNat 195526, .negSucc 36214, .ofNat 4904, .negSucc 428, .ofNat 18]
noncomputable def poly5_46_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 331, .negSucc 2749, .ofNat 16777, .negSucc 80220, .ofNat 313489, .negSucc 1030929, .ofNat 2914671, .negSucc 7195362, .ofNat 15674554, .negSucc 30304838, .ofNat 52041555, .negSucc 78997416, .ofNat 104671891, .negSucc 117837520, .ofNat 105626096, .negSucc 59683285, .negSucc 17464062, .ofNat 110233238, .negSucc 194702721, .ofNat 248491589, .negSucc 260271858, .ofNat 233463318, .negSucc 182606467, .ofNat 125481676, .negSucc 75870719, .ofNat 40249432, .negSucc 18606303, .ofNat 7411268, .negSucc 2501275, .ofNat 697784, .negSucc 154975, .ofNat 25776, .negSucc 2863, .ofNat 160]
noncomputable def poly5_46_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 301, .negSucc 2309, .ofNat 12577, .negSucc 50912, .ofNat 154269, .negSucc 330639, .ofNat 354548, .ofNat 729659, .negSucc 5377211, .ofNat 18140796, .negSucc 45158715, .ofNat 91614744, .negSucc 157328998, .ofNat 232512048, .negSucc 297007448, .ofNat 325456083, .negSucc 297510587, .ofNat 208433982, .negSucc 74031210, .negSucc 73623104, .ofNat 198135189, .negSucc 272564669, .ofNat 288313157, .negSucc 255400054, .ofNat 195159664, .negSucc 130032173, .ofNat 75689317, .negSucc 38354511, .ofNat 16788325, .negSucc 6270935, .ofNat 1964166, .negSucc 502979, .ofNat 101370, .negSucc 15111, .ofNat 1484, .negSucc 71]
noncomputable def poly5_46_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 272, .negSucc 1899, .ofNat 8815, .negSucc 25752, .ofNat 23702, .ofNat 215748, .negSucc 1536526, .ofNat 6235906, .negSucc 19015842, .ofNat 47057712, .negSucc 97707446, .ofNat 173059345, .negSucc 263372481, .ofNat 344268052, .negSucc 382753013, .ofNat 352155690, .negSucc 248478743, .ofNat 96950188, .ofNat 57519116, .negSucc 171270355, .ofNat 221283864, .negSucc 211611167, .ofNat 165172952, .negSucc 108736567, .ofNat 61069968, .negSucc 29293071, .ofNat 11927264, .negSucc 4069279, .ofNat 1138432, .negSucc 252223, .ofNat 41728, .negSucc 4607, .ofNat 256]
noncomputable def poly5_46_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 53, .ofNat 712, .negSucc 6101, .ofNat 38181, .negSucc 185790, .ofNat 731460, .negSucc 2393939, .ofNat 6643124, .negSucc 15868571, .ofNat 33025247, .negSucc 60477216, .ofNat 98246968, .negSucc 142503307, .ofNat 185328503, .negSucc 216284570, .ofNat 225397938, .negSucc 206555030, .ofNat 160175928, .negSucc 94137799, .ofNat 22171383, .ofNat 40270204, .negSucc 81292376, .ofNat 96528722, .negSucc 89736703, .ofNat 69886492, .negSucc 46660627, .ofNat 26889352, .negSucc 13349659, .ofNat 5662480, .negSucc 2021699, .ofNat 593496, .negSucc 138095, .ofNat 23968, .negSucc 2767, .ofNat 160]
noncomputable def poly5_46_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 82, .ofNat 1121, .negSucc 9833, .ofNat 62906, .negSucc 312294, .ofNat 1250365, .negSucc 4141525, .ofNat 11547606, .negSucc 27424380, .ofNat 55875997, .negSucc 97944409, .ofNat 147335891, .negSucc 188150430, .ofNat 198374434, .negSucc 160084821, .ofNat 71769554, .ofNat 45740434, .negSucc 155911527, .ofNat 223574360, .negSucc 232167859, .ofNat 190154900, .negSucc 123297159, .ofNat 59269000, .negSucc 15073335, .negSucc 6358471, .ofNat 11477648, .negSucc 8962623, .ofNat 4975488, .negSucc 2132223, .ofNat 714496, .negSucc 183679, .ofNat 34432, .negSucc 4223, .ofNat 256]
noncomputable def poly5_46_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 355, .negSucc 3020, .ofNat 18652, .negSucc 88735, .ofNat 336958, .negSucc 1042374, .ofNat 2650467, .negSucc 5517542, .ofNat 9156281, .negSucc 11052638, .ofNat 5820375, .ofNat 13934605, .negSucc 54090575, .ofNat 113789856, .negSucc 181802774, .ofNat 238174063, .negSucc 261999723, .ofNat 241639948, .negSucc 181168133, .ofNat 98855694, .negSucc 18640403, .negSucc 40194763, .ofNat 69513316, .negSucc 72528091, .ofNat 59182832, .negSucc 40263215, .ofNat 23322776, .negSucc 11552471, .ofNat 4867120, .negSucc 1721007, .ofNat 499392, .negSucc 114719, .ofNat 19648, .negSucc 2239, .ofNat 128]
noncomputable def poly5_46_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 356, .negSucc 3049, .ofNat 19063, .negSucc 92526, .ofNat 362534, .negSucc 1176869, .ofNat 3224253, .negSucc 7558760, .ofNat 15333724, .negSucc 27200109, .ofNat 42712619, .negSucc 60435070, .ofNat 79176083, .negSucc 99689111, .ofNat 125020721, .negSucc 157957698, .ofNat 196318036, .negSucc 229618336, .ofNat 241103169, .negSucc 215855125, .ofNat 150698053, .negSucc 59012160, .negSucc 33832789, .ofNat 102339087, .negSucc 132649968, .ofNat 127007034, .negSucc 99193753, .ofNat 65416432, .negSucc 36963583, .ofNat 18002332, .negSucc 7562658, .ofNat 2729164, .negSucc 837122, .ofNat 213793, .negSucc 43826, .ofNat 6766, .negSucc 697, .ofNat 36]
noncomputable def poly5_46_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 357, .negSucc 3079, .ofNat 19501, .negSucc 96668, .ofNat 391023, .negSucc 1328594, .ofNat 3874621, .negSucc 9861180, .ofNat 22186700, .negSucc 44562024, .ofNat 80452714, .negSucc 131094991, .ofNat 193010185, .negSucc 256165668, .ofNat 304384936, .negSucc 319199636, .ofNat 286776601, .negSucc 205357091, .ofNat 89164931, .ofNat 34531908, .negSucc 135175885, .ofNat 191122248, .negSucc 197714427, .ofNat 166806780, .negSucc 118696299, .ofNat 71987920, .negSucc 37199155, .ofNat 16253776, .negSucc 5918615, .ofNat 1754928, .negSucc 408527, .ofNat 70272, .negSucc 7967, .ofNat 448]
noncomputable def poly5_46_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 326, .negSucc 2609, .ofNat 14860, .negSucc 63130, .ofNat 202057, .negSucc 464940, .ofNat 585666, .ofNat 776372, .negSucc 7446161, .ofNat 27272584, .negSucc 72211531, .ofNat 154719542, .negSucc 279427456, .ofNat 432700681, .negSucc 576921381, .ofNat 657124099, .negSucc 621947856, .ofNat 450677134, .negSucc 170718208, .negSucc 147500163, .ofNat 418297862, .negSucc 576698039, .ofNat 602731635, .negSucc 522160181, .ofNat 386636451, .negSucc 247395362, .ofNat 137002767, .negSucc 65361115, .ofNat 26601364, .negSucc 9094449, .ofNat 2552930, .negSucc 568843, .ofNat 95440, .negSucc 11015, .ofNat 728, .negSucc 15]
noncomputable def poly5_46_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 296, .negSucc 2171, .ofNat 10719, .negSucc 34672, .ofNat 50795, .ofNat 180986, .negSucc 1685999, .ofNat 7465521, .negSucc 24109837, .ofNat 62568373, .negSucc 135714033, .ofNat 250796763, .negSucc 398251144, .ofNat 543448286, .negSucc 630438667, .ofNat 602003514, .negSucc 429164741, .ofNat 133453704, .ofNat 214076884, .negSucc 520012755, .ofNat 707964124, .negSucc 748252391, .ofNat 662810480, .negSucc 506241415, .ofNat 337221992, .negSucc 196538991, .ofNat 100015792, .negSucc 44159679, .ofNat 16735936, .negSucc 5356543, .ofNat 1413376, .negSucc 296319, .ofNat 46464, .negSucc 4863, .ofNat 256]
noncomputable def poly5_46_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 55, .ofNat 766, .negSucc 6812, .ofNat 44255, .negSucc 223580, .ofNat 913631, .negSucc 3100499, .ofNat 8901961, .negSucc 21912358, .ofNat 46669086, .negSucc 86482311, .ofNat 139680972, .negSucc 195980337, .ofNat 236073036, .negSucc 236978948, .ofNat 182432379, .negSucc 73302247, .negSucc 68780882, .ofNat 208317595, .negSucc 310456306, .ofNat 354995554, .negSucc 342198329, .ofNat 288524260, .negSucc 216634103, .ofNat 146088480, .negSucc 88647659, .ofNat 48210684, .negSucc 23273163, .ofNat 9821528, .negSucc 3546839, .ofNat 1064512, .negSucc 254703, .ofNat 45536, .negSucc 5407, .ofNat 320]
noncomputable def poly5_46_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 85, .ofNat 1204, .negSucc 10954, .ofNat 72743, .negSucc 375277, .ofNat 1563621, .negSucc 5399648, .ofNat 15734600, .negSucc 39177829, .ofNat 84048121, .negSucc 156054760, .ofNat 250863713, .negSucc 347275170, .ofNat 407656340, .negSucc 390563017, .ofNat 272719793, .negSucc 68241192, .negSucc 169432507, .ofNat 368264120, .negSucc 470855109, .ofNat 460280950, .negSucc 363221427, .ofNat 230685404, .negSucc 110732971, .ofNat 29850004, .ofNat 9590512, .negSucc 19932767, .ofNat 16371000, .negSucc 9615415, .ofNat 4443184, .negSucc 1652463, .ofNat 492096, .negSucc 114335, .ofNat 19648, .negSucc 2239, .ofNat 128]
noncomputable def poly5_46_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 382, .negSucc 3375, .ofNat 21674, .negSucc 107412, .ofNat 425996, .negSucc 1381673, .ofNat 3705891, .negSucc 8223610, .ofNat 14862149, .negSucc 20732004, .ofNat 18106373, .ofNat 5516462, .negSucc 62764822, .ofNat 156923421, .negSucc 271979411, .ofNat 370149138, .negSucc 403135621, .ofNat 335105666, .negSucc 165409003, .negSucc 64270535, .ofNat 285641364, .negSucc 434800331, .ofNat 480244320, .negSucc 431899079, .ofNat 328507128, .negSucc 214375111, .ofNat 120456064, .negSucc 58097791, .ofNat 23843648, .negSucc 8203263, .ofNat 2311552, .negSucc 514431, .ofNat 85120, .negSucc 9343, .ofNat 512]
noncomputable def poly5_46_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 383, .negSucc 3405, .ofNat 22114, .negSucc 111615, .ofNat 455392, .negSucc 1542151, .ofNat 4417848, .negSucc 10862573, .ofNat 23200501, .negSucc 43531574, .ofNat 72670234, .negSucc 109737881, .ofNat 153337774, .negSucc 203823264, .ofNat 264051090, .negSucc 335581386, .ofNat 410554705, .negSucc 464995180, .ofNat 461856241, .negSucc 367242729, .ofNat 172746470, .ofNat 90865351, .negSucc 360349567, .ofNat 565754263, .negSucc 660649079, .ofNat 639286559, .negSucc 532558051, .ofNat 388354778, .negSucc 249709990, .ofNat 141841496, .negSucc 71029370, .ofNat 31182323, .negSucc 11889202, .ofNat 3882956, .negSucc 1065046, .ofNat 238507, .negSucc 41816, .ofNat 5369, .negSucc 446, .ofNat 18]
noncomputable def poly5_46_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 384, .negSucc 3436, .ofNat 22582, .negSucc 116195, .ofNat 488021, .negSucc 1722304, .ofNat 5219040, .negSucc 13806781, .ofNat 32296734, .negSucc 67431941, .ofNat 126432107, .negSucc 213441385, .ofNat 324049157, .negSucc 439834976, .ofNat 526894348, .negSucc 542663253, .ofNat 452085983, .negSucc 247576314, .negSucc 38532369, .ofNat 339467868, .negSucc 578370196, .ofNat 699885696, .negSucc 691449604, .ofNat 582876566, .negSucc 426784443, .ofNat 273340316, .negSucc 153319307, .ofNat 75109512, .negSucc 31936187, .ofNat 11667472, .negSucc 3607587, .ofNat 923032, .negSucc 188719, .ofNat 29088, .negSucc 3023, .ofNat 160]
noncomputable def poly5_46_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 352, .negSucc 2935, .ofNat 17471, .negSucc 78017, .ofNat 265547, .negSucc 670122, .ofNat 1070575, .ofNat 91184, .negSucc 7821272, .ofNat 33379455, .negSucc 95729539, .ofNat 218019054, .negSucc 416200916, .ofNat 681644424, .negSucc 966762428, .ofNat 1186643596, .negSucc 1244411388, .ofNat 1073643805, .negSucc 676662778, .ofNat 134965029, .ofNat 417889756, .negSucc 848456333, .ofNat 1073431494, .negSucc 1083038008, .ofNat 930349663, .negSucc 697955081, .ofNat 462194605, .negSucc 271082606, .ofNat 140645193, .negSucc 64237286, .ofNat 25612191, .negSucc 8803945, .ofNat 2562586, .negSucc 615365, .ofNat 117210, .negSucc 16611, .ofNat 1556, .negSucc 71]
noncomputable def poly5_46_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 321, .negSucc 2467, .ofNat 12891, .negSucc 45387, .ofNat 85363, .ofNat 131531, .negSucc 1878045, .ofNat 9217796, .negSucc 31882270, .ofNat 87820122, .negSucc 201787588, .ofNat 395561922, .negSucc 669017936, .ofNat 979880113, .negSucc 1238079201, .ofNat 1329024580, .negSucc 1164073445, .ofNat 734088138, .negSucc 131352047, .negSucc 480581683, .ofNat 936753596, .negSucc 1140806611, .ofNat 1095705512, .negSucc 883025535, .ofNat 611131512, .negSucc 366345527, .ofNat 190378832, .negSucc 85380015, .ofNat 32732480, .negSucc 10564255, .ofNat 2804032, .negSucc 590271, .ofNat 92800, .negSucc 9727, .ofNat 512]
noncomputable def poly5_46_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 57, .ofNat 822, .negSucc 7578, .ofNat 51069, .negSucc 267863, .ofNat 1137603, .negSucc 4017750, .ofNat 12027361, .negSucc 30949422, .ofNat 69180782, .negSucc 135376130, .ofNat 233183436, .negSucc 354704522, .ofNat 476823312, .negSucc 564810759, .ofNat 584045453, .negSucc 514984756, .ofNat 363172086, .negSucc 158413363, .negSucc 56142578, .ofNat 238686371, .negSucc 360297150, .ofNat 410086841, .negSucc 394455202, .ofNat 332353906, .negSucc 248270855, .ofNat 164757804, .negSucc 96823143, .ofNat 50060540, .negSucc 22558979, .ofNat 8748692, .negSucc 2869899, .ofNat 777128, .negSucc 167471, .ofNat 27056, .negSucc 2927, .ofNat 160]
noncomputable def poly5_46_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 88, .ofNat 1290, .negSucc 12158, .ofNat 83698, .negSucc 448017, .ofNat 1938822, .negSucc 6962308, .ofNat 21126491, .negSucc 54866961, .ofNat 123020108, .negSucc 239355138, .ofNat 404684120, .negSucc 592555471, .ofNat 743142662, .negSucc 777087882, .ofNat 631179049, .negSucc 300095568, .negSucc 143403387, .ofNat 569916082, .negSucc 850340997, .ofNat 916023170, .negSucc 785544187, .ofNat 544137464, .negSucc 293299131, .ofNat 104192340, .ofNat 875648, .negSucc 37768887, .ofNat 36811272, .negSucc 23553527, .ofNat 11550896, .negSucc 4499183, .ofNat 1390272, .negSucc 332447, .ofNat 58304, .negSucc 6719, .ofNat 384]
noncomputable def poly5_46_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 410, .negSucc 3757, .ofNat 25050, .negSucc 129085, .ofNat 533384, .negSucc 1807367, .ofNat 5085224, .negSucc 11916452, .ofNat 23030159, .negSucc 35405828, .ofNat 38315293, .negSucc 11356551, .negSucc 70879052, .ofNat 224948602, .negSucc 439859843, .ofNat 665741769, .negSucc 823112459, .ofNat 835279453, .negSucc 669048675, .ofNat 358537546, .ofNat 5617536, .negSucc 317304233, .ofNat 501798680, .negSucc 541607159, .ofNat 470548536, .negSucc 346086035, .ofNat 219902112, .negSucc 121683783, .ofNat 58718896, .negSucc 24622855, .ofNat 8899680, .negSucc 2734831, .ofNat 699232, .negSucc 143711, .ofNat 22400, .negSucc 2367, .ofNat 128]
noncomputable def poly5_46_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 411, .negSucc 3788, .ofNat 25520, .negSucc 133728, .ofNat 566982, .negSucc 1997212, .ofNat 5957252, .negSucc 15263696, .ofNat 33983515, .negSucc 66424059, .ofNat 115204068, .negSucc 179650610, .ofNat 256485464, .negSucc 343434418, .ofNat 442916285, .negSucc 560291219, .ofNat 693533125, .negSucc 819270915, .ofNat 887792614, .negSucc 837964235, .ofNat 629704765, .negSucc 275687827, .negSucc 150639353, .ofNat 540574892, .negSucc 796820956, .ofNat 874275615, .negSucc 792215054, .ofNat 614555566, .negSucc 414320176, .ofNat 244221512, .negSucc 125995286, .ofNat 56747314, .negSucc 22181025, .ofNat 7449243, .negSucc 2115962, .ofNat 496127, .negSucc 92409, .ofNat 12833, .negSucc 1180, .ofNat 54]
noncomputable def poly5_46_s45 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 412, .negSucc 3820, .ofNat 26019, .negSucc 138776, .ofNat 604191, .negSucc 2209996, .ofNat 6938658, .negSucc 19009997, .ofNat 46032536, .negSucc 99479822, .ofNat 193180832, .negSucc 338456124, .ofNat 535596863, .negSucc 763940153, .ofNat 976070202, .negSucc 1103213858, .ofNat 1075670556, .negSucc 853552552, .ofNat 453601323, .ofNat 44945845, .negSucc 523737173, .ofNat 869593490, .negSucc 1017747738, .ofNat 971713242, .negSucc 791305651, .ofNat 558843396, .negSucc 344003527, .ofNat 184296588, .negSucc 85389119, .ofNat 33839864, .negSucc 11281131, .ofNat 3086488, .negSucc 667519, .ofNat 107328, .negSucc 11439, .ofNat 608]
noncomputable def poly5_46_s46 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 379, .negSucc 3287, .ofNat 20407, .negSucc 95487, .ofNat 343538, .negSucc 935310, .ofNat 1737573, .negSucc 959422, .negSucc 8011978, .ofNat 41601989, .negSucc 130448285, .ofNat 317503170, .negSucc 643131990, .ofNat 1115791423, .negSucc 1678890566, .ofNat 2196265659, .negSucc 2478456869, .ofNat 2352715761, .negSucc 1749287769, .ofNat 756360372, .ofNat 394671711, .negSucc 1414254359, .ofNat 2068427396, .negSucc 2262467683, .ofNat 2055241480, .negSucc 1606751714, .ofNat 1096226419, .negSucc 655480736, .ofNat 343009076, .negSucc 156199766, .ofNat 61308005, .negSucc 20451325, .ofNat 5684360, .negSucc 1279649, .ofNat 223666, .negSucc 28355, .ofNat 2300, .negSucc 87]
noncomputable def poly5_46_s47 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 347, .negSucc 2788, .ofNat 15359, .negSucc 58278, .ofNat 130755, .ofNat 46063, .negSucc 2008236, .ofNat 11084782, .negSucc 41033791, .ofNat 119395481, .negSucc 288465799, .ofNat 593844329, .negSucc 1055528733, .ofNat 1628928021, .negSucc 2179778632, .ofNat 2502911534, .negSucc 2396515627, .ofNat 1765256394, .negSucc 693970493, .negSucc 561204863, .ofNat 1670843236, .negSucc 2368783491, .ofNat 2551922028, .negSucc 2294088407, .ofNat 1780183408, .negSucc 1209808935, .ofNat 724139816, .negSucc 381934799, .ofNat 176907952, .negSucc 71459871, .ofNat 24896512, .negSucc 7360191, .ofNat 1802496, .negSucc 352511, .ofNat 51840, .negSucc 5119, .ofNat 256]
noncomputable def poly5_46_s48 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 59, .ofNat 880, .negSucc 8400, .ofNat 58648, .negSucc 318931, .ofNat 1405439, .negSucc 5154962, .ofNat 16041492, .negSucc 42951883, .ofNat 99995102, .negSucc 203957575, .ofNat 366334834, .negSucc 580867806, .ofNat 812484622, .negSucc 996864133, .ofNat 1057097438, .negSucc 934396084, .ofNat 618906713, .negSucc 162934728, .negSucc 333241056, .ofNat 757460273, .negSucc 1025749011, .ofNat 1107280725, .negSucc 1025177792, .ofNat 837512270, .negSucc 610993439, .ofNat 399493944, .negSucc 233681487, .ofNat 121544388, .negSucc 55653671, .ofNat 22117060, .negSucc 7481251, .ofNat 2096344, .negSucc 467711, .ofNat 78000, .negSucc 8655, .ofNat 480]
noncomputable def poly5_46_s49 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 91, .ofNat 1379, .negSucc 13448, .ofNat 95857, .negSucc 531715, .ofNat 2386843, .negSucc 8901207, .ofNat 28089761, .negSucc 76001210, .ofNat 177932538, .negSucc 362581089, .ofNat 644787002, .negSucc 999473945, .ofNat 1341281546, .negSucc 1532019393, .ofNat 1429398407, .negSucc 963378379, .ofNat 197557598, .ofNat 671107397, .negSucc 1388037625, .ofNat 1755142400, .negSucc 1716680247, .ofNat 1367639842, .negSucc 887205963, .ofNat 445610716, .negSucc 139707327, .negSucc 17509395, .ofNat 66334552, .negSucc 59857295, .ofNat 37537312, .negSucc 18557783, .ofNat 7485920, .negSucc 2477007, .ofNat 664736, .negSucc 140703, .ofNat 22272, .negSucc 2367, .ofNat 128]
noncomputable def poly5_46_s50 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 439, .negSucc 4167, .ofNat 28808, .negSucc 154135, .ofNat 662471, .negSucc 2340776, .ofNat 6892894, .negSucc 17004017, .ofNat 34959661, .negSucc 58491588, .ofNat 73909447, .negSucc 50194929, .negSucc 58289141, .ofNat 293229887, .negSucc 659548087, .ofNat 1094644602, .negSucc 1465241009, .ofNat 1608564213, .negSucc 1407289963, .ofNat 859052216, .negSucc 95520931, .negSucc 667216133, .ofNat 1222240376, .negSucc 1456651811, .ofNat 1382691936, .negSucc 1106492243, .ofNat 762784352, .negSucc 456514959, .ofNat 237272752, .negSucc 106564295, .ofNat 40946592, .negSucc 13249647, .ofNat 3525216, .negSucc 743263, .ofNat 116864, .negSucc 12223, .ofNat 640]
noncomputable def poly5_46_s51 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 440, .negSucc 4199, .ofNat 29309, .negSucc 159248, .ofNat 700712, .negSucc 2564220, .ofNat 7954796, .negSucc 21223696, .ofNat 49263937, .negSucc 100487134, .ofNat 181936144, .negSucc 295852419, .ofNat 438893580, .negSucc 606510074, .ofNat 800077324, .negSucc 1028165574, .ofNat 1293165602, .negSucc 1565407007, .ofNat 1763342500, .negSucc 1764815657, .ofNat 1458803736, .negSucc 815677027, .negSucc 68758234, .ofNat 991789811, .negSucc 1722924787, .ofNat 2100678958, .negSucc 2092150693, .ofNat 1786400177, .negSucc 1335233006, .ofNat 882286281, .negSucc 517546773, .ofNat 269618181, .negSucc 124392719, .ofNat 50520769, .negSucc 17888121, .ofNat 5444130, .negSucc 1395963, .ofNat 293157, .negSucc 48366, .ofNat 5870, .negSucc 464, .ofNat 18]
noncomputable def poly5_46_s52 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 441, .negSucc 4232, .ofNat 29840, .negSucc 164795, .ofNat 742969, .negSucc 2814213, .ofNat 9148984, .negSucc 25951342, .ofNat 65058358, .negSucc 145583338, .ofNat 292909508, .negSucc 532320173, .ofNat 875470356, .negSucc 1301430696, .ofNat 1739954336, .negSucc 2069943183, .ofNat 2145228158, .negSucc 1848301789, .ofNat 1153263621, .negSucc 164098099, .negSucc 901737411, .ofNat 1787431555, .negSucc 2296003631, .ofNat 2363048543, .negSucc 2065631822, .ofNat 1568504406, .negSucc 1044128287, .ofNat 610956212, .negSucc 313817939, .ofNat 140885564, .negSucc 54884791, .ofNat 18361548, .negSucc 5198139, .ofNat 1219080, .negSucc 229247, .ofNat 32720, .negSucc 3183, .ofNat 160]
noncomputable def poly5_46_s53 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 407, .negSucc 3666, .ofNat 23695, .negSucc 115894, .ofNat 439027, .negSucc 1278875, .ofNat 2673243, .negSucc 2700120, .negSucc 7032587, .ofNat 49514446, .negSucc 171649013, .ofNat 446612165, .negSucc 956880584, .ofNat 1750011394, .negSucc 2776735907, .ofNat 3844672512, .negSucc 4631862894, .ofNat 4783770746, .negSucc 4067342963, .ofNat 2506666956, .negSucc 416956096, .negSucc 1697179086, .ofNat 3334773486, .negSucc 4184355511, .ofNat 4211710983, .negSucc 3620139386, .ofNat 2724531164, .negSucc 1815630423, .ofNat 1076286288, .negSucc 567927566, .ofNat 266190485, .negSucc 110300803, .ofNat 40100497, .negSucc 12646181, .ofNat 3401618, .negSucc 760931, .ofNat 136122, .negSucc 18255, .ofNat 1628, .negSucc 71]
noncomputable def poly5_46_s54 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 374, .negSucc 3135, .ofNat 18148, .negSucc 73637, .ofNat 189034, .negSucc 84687, .negSucc 2054404, .ofNat 13094359, .negSucc 52129633, .ofNat 160495548, .negSucc 408168192, .ofNat 883452040, .negSucc 1652878244, .ofNat 2693507880, .negSucc 3828676682, .ofNat 4720870849, .negSucc 4963619409, .ofNat 4258354420, .negSucc 2592132077, .ofNat 304235322, .ofNat 2020072872, .negSucc 3786118771, .ofNat 4629482236, .negSucc 4530600531, .ofNat 3758914456, .negSucc 2703965983, .ofNat 1701616856, .negSucc 938659159, .ofNat 452666800, .negSucc 189572367, .ofNat 68193248, .negSucc 20728479, .ofNat 5196800, .negSucc 1035583, .ofNat 154368, .negSucc 15359, .ofNat 768]
noncomputable def poly5_46_s55 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 61, .ofNat 940, .negSucc 9280, .ofNat 67049, .negSucc 377579, .ofNat 1724372, .negSucc 6560429, .ofNat 21196846, .negSucc 58996995, .ofNat 142971886, .negSucc 304087780, .ofNat 570891747, .negSucc 949427373, .ofNat 1400372581, .negSucc 1828391968, .ofNat 2098731510, .negSucc 2083252297, .ofNat 1717936923, .negSucc 1041091571, .ofNat 188344393, .ofNat 655189488, .negSucc 1320577961, .ofNat 1706264247, .negSucc 1795561784, .ofNat 1642054314, .negSucc 1337802548, .ofNat 980118706, .negSucc 646710147, .ofNat 383125336, .negSucc 202537355, .ofNat 94736580, .negSucc 38788923, .ofNat 13714936, .negSucc 4114739, .ofNat 1022600, .negSucc 203183, .ofNat 30464, .negSucc 3087, .ofNat 160]
noncomputable def poly5_46_s56 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 94, .ofNat 1471, .negSucc 14827, .ofNat 109306, .negSucc 627572, .ofNat 2918559, .negSucc 11288047, .ofNat 36990892, .negSucc 104090010, .ofNat 253925991, .negSucc 540468159, .ofNat 1007162249, .negSucc 1643513204, .ofNat 2338521138, .negSucc 2867717527, .ofNat 2949628952, .negSucc 2371645311, .ofNat 1128832216, .ofNat 514415216, .negSucc 2101357095, .ofNat 3175399480, .negSucc 3483044415, .ofNat 3069207200, .negSucc 2216887615, .ofNat 1283047312, .negSucc 537198799, .ofNat 85807296, .ofNat 104979088, .negSucc 134437455, .ofNat 97902112, .negSucc 53662207, .ofNat 23536000, .negSucc 8366463, .ofNat 2387456, .negSucc 531455, .ofNat 87296, .negSucc 9471, .ofNat 512]
noncomputable def poly5_46_s57 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 30, .ofNat 469, .negSucc 4606, .ofNat 32976, .negSucc 182943, .ofNat 816607, .negSucc 3003246, .ofNat 9233646, .negSucc 23896609, .ofNat 51961338, .negSucc 93438200, .ofNat 132345435, .negSucc 123916051, .negSucc 8617296, .ofNat 352752388, .negSucc 955375742, .ofNat 1759453048, .negSucc 2570842622, .ofNat 3097418442, .negSucc 3065681876, .ofNat 2363380345, .negSucc 1123107153, .negSucc 314296123, .ofNat 1545162146, .negSucc 2275754725, .ofNat 2426097776, .negSucc 2118647939, .ofNat 1579418924, .negSucc 1022503107, .ofNat 578858648, .negSucc 286966975, .ofNat 124288344, .negSucc 46772183, .ofNat 15159728, .negSucc 4177327, .ofNat 959808, .negSucc 178335, .ofNat 25408, .negSucc 2495, .ofNat 128]
noncomputable def poly5_46_s58 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 30, .ofNat 470, .negSucc 4639, .ofNat 33509, .negSucc 188557, .ofNat 859961, .negSucc 3264931, .ofNat 10518991, .negSucc 29178161, .ofNat 70484886, .negSucc 149734346, .ofNat 282343719, .negSucc 477480547, .ofNat 733748259, .negSucc 1042646149, .ofNat 1399997207, .negSucc 1814516278, .ofNat 2296373107, .negSucc 2819231352, .ofNat 3276146541, .negSucc 3471879187, .ofNat 3184560586, .negSucc 2283346028, .ofNat 836634358, .ofNat 866741337, .negSucc 2414139033, .ofNat 3438074807, .negSucc 3763247265, .ofNat 3452890847, .negSucc 2742003627, .ofNat 1911162024, .negSucc 1176088462, .ofNat 639834980, .negSucc 307135320, .ofNat 129449109, .negSucc 47518390, .ofNat 15009336, .negSucc 4008053, .ofNat 881694, .negSucc 153609, .ofNat 19884, .negSucc 1699, .ofNat 72]
noncomputable def poly5_46_s59 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 30, .ofNat 471, .negSucc 4673, .ofNat 34073, .negSucc 194635, .ofNat 907765, .negSucc 3557181, .ofNat 11963172, .negSucc 35099997, .ofNat 91007014, .negSucc 210625872, .ofNat 438421867, .negSucc 824980828, .ofNat 1407107313, .negSucc 2175483684, .ofNat 3039491353, .negSucc 3809953539, .ofNat 4224512219, .negSucc 4027186204, .ofNat 3082486730, .negSucc 1471251975, .negSucc 493081933, .ofNat 2356114574, .negSucc 3689334295, .ofNat 4250389772, .negSucc 4055092803, .ofNat 3331523300, .negSucc 2394277335, .ofNat 1513803136, .negSucc 842118055, .ofNat 410571272, .negSucc 174113775, .ofNat 63482544, .negSucc 19565759, .ofNat 4973088, .negSucc 1004095, .ofNat 151488, .negSucc 15231, .ofNat 768]
noncomputable def poly5_46_s60 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 29, .ofNat 436, .negSucc 4073, .ofNat 27362, .negSucc 139589, .ofNat 554922, .negSucc 1717901, .ofNat 3952092, .negSucc 5373004, .negSucc 4335591, .ofNat 56567002, .negSucc 221262981, .ofNat 618662440, .negSucc 1404832040, .ofNat 2710646555, .negSucc 4535659321, .ofNat 6639354502, .negSucc 8507019120, .ofNat 9458493275, .negSucc 8898515594, .ofNat 6608670487, .negSucc 2922604238, .negSucc 1335490425, .ofNat 5143699557, .negSucc 7667037267, .ofNat 8542606063, .negSucc 7937848550, .ofNat 6386524359, .negSucc 4518608557, .ofNat 2827993444, .negSucc 1566417379, .ofNat 765399328, .negSucc 327808575, .ofNat 121859828, .negSucc 38781867, .ofNat 10365628, .negSucc 2264247, .ofNat 388144, .negSucc 48911, .ofNat 4016, .negSucc 159]
noncomputable def poly5_46_s61 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 28, .ofNat 402, .negSucc 3509, .ofNat 21284, .negSucc 91785, .ofNat 262672, .negSucc 273721, .negSucc 1969712, .ofNat 15148659, .negSucc 65222652, .ofNat 212614122, .negSucc 568597465, .ofNat 1291313321, .negSucc 2535188373, .ofNat 4342880943, .negSucc 6513133437, .ofNat 8529577503, .negSucc 9646309576, .ofNat 9157781582, .negSucc 6753904099, .ofNat 2763462210, .ofNat 1887307242, .negSucc 6018166871, .ofNat 8669108964, .negSucc 9451306051, .ofNat 8604924892, .negSucc 6778237799, .ofNat 4691609200, .negSucc 2872607911, .ofNat 1558741416, .negSucc 748415119, .ofNat 316561072, .negSucc 117084863, .ofNat 37453504, .negSucc 10198271, .ofNat 2309376, .negSucc 419711, .ofNat 57728, .negSucc 5375, .ofNat 256]
noncomputable def poly5_46_s62 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 63, .ofNat 1002, .negSucc 10220, .ofNat 76330, .negSucc 444628, .ofNat 2101952, .negSucc 8284800, .ofNat 27757248, .negSucc 80193450, .ofNat 201965262, .negSucc 447034766, .ofNat 874844425, .negSucc 1519719783, .ofNat 2347575222, .negSucc 3221744397, .ofNat 3908080266, .negSucc 4137213869, .ofNat 3709430446, .negSucc 2594394369, .ofNat 970185835, .ofNat 825495816, .negSucc 2411279291, .ofNat 3489473532, .negSucc 3928591521, .ofNat 3774512832, .negSucc 3200492611, .ofNat 2428624416, .negSucc 1657197531, .ofNat 1016300768, .negSucc 557763231, .ofNat 271934640, .negSucc 116559655, .ofNat 43313248, .negSucc 13692335, .ofNat 3586656, .negSucc 748895, .ofNat 117120, .negSucc 12223, .ofNat 640]
noncomputable def poly5_46_s63 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 97, .ofNat 1566, .negSucc 16298, .ofNat 124134, .negSucc 736878, .ofNat 3546132, .negSucc 14206606, .ofNat 48278943, .negSucc 141080979, .ofNat 358016963, .negSucc 794401908, .ofNat 1547675877, .negSucc 2650881296, .ofNat 3982782086, .negSucc 5208473019, .ofNat 5822929892, .negSucc 5333063112, .ofNat 3521609003, .negSucc 646520761, .negSucc 2574906894, .ofNat 5234544503, .negSucc 6626224441, .ofNat 6541029848, .negSucc 5301207705, .ofNat 3537893118, .negSucc 1870015479, .ofNat 671125340, .negSucc 17218843, .negSucc 218281403, .ofNat 224093960, .negSucc 151056815, .ofNat 79631096, .negSucc 34410167, .ofNat 12350384, .negSucc 3673199, .ofNat 892736, .negSucc 172447, .ofNat 25152, .negSucc 2495, .ofNat 128]

noncomputable def poly5_46 : ℕ → List ℤ
  | 0 => poly5_46_s0
  | 1 => poly5_46_s1
  | 2 => poly5_46_s2
  | 3 => poly5_46_s3
  | 4 => poly5_46_s4
  | 5 => poly5_46_s5
  | 6 => poly5_46_s6
  | 7 => poly5_46_s7
  | 8 => poly5_46_s8
  | 9 => poly5_46_s9
  | 10 => poly5_46_s10
  | 11 => poly5_46_s11
  | 12 => poly5_46_s12
  | 13 => poly5_46_s13
  | 14 => poly5_46_s14
  | 15 => poly5_46_s15
  | 16 => poly5_46_s16
  | 17 => poly5_46_s17
  | 18 => poly5_46_s18
  | 19 => poly5_46_s19
  | 20 => poly5_46_s20
  | 21 => poly5_46_s21
  | 22 => poly5_46_s22
  | 23 => poly5_46_s23
  | 24 => poly5_46_s24
  | 25 => poly5_46_s25
  | 26 => poly5_46_s26
  | 27 => poly5_46_s27
  | 28 => poly5_46_s28
  | 29 => poly5_46_s29
  | 30 => poly5_46_s30
  | 31 => poly5_46_s31
  | 32 => poly5_46_s32
  | 33 => poly5_46_s33
  | 34 => poly5_46_s34
  | 35 => poly5_46_s35
  | 36 => poly5_46_s36
  | 37 => poly5_46_s37
  | 38 => poly5_46_s38
  | 39 => poly5_46_s39
  | 40 => poly5_46_s40
  | 41 => poly5_46_s41
  | 42 => poly5_46_s42
  | 43 => poly5_46_s43
  | 44 => poly5_46_s44
  | 45 => poly5_46_s45
  | 46 => poly5_46_s46
  | 47 => poly5_46_s47
  | 48 => poly5_46_s48
  | 49 => poly5_46_s49
  | 50 => poly5_46_s50
  | 51 => poly5_46_s51
  | 52 => poly5_46_s52
  | 53 => poly5_46_s53
  | 54 => poly5_46_s54
  | 55 => poly5_46_s55
  | 56 => poly5_46_s56
  | 57 => poly5_46_s57
  | 58 => poly5_46_s58
  | 59 => poly5_46_s59
  | 60 => poly5_46_s60
  | 61 => poly5_46_s61
  | 62 => poly5_46_s62
  | 63 => poly5_46_s63
  | 64 => []
  | 65 => polyD5_46
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_46 : OrbitCert where
  a := 5
  b := 46
  k := 2
  n := 64
  node := node5_46
  win := winIdx5_46
  lose := loseIdx5_46
  dist := dist5_46
  poly := poly5_46
  polyD := polyD5_46

theorem orbit5_46_graph : orbit5_46.checkGraph = true := by
  decide +kernel

theorem orbit5_46_harmonic_part1 :
    (List.range' 0 20).all orbit5_46.harmonicAt = true := by
  decide +kernel

theorem orbit5_46_harmonic_part2 :
    (List.range' 20 20).all orbit5_46.harmonicAt = true := by
  decide +kernel

theorem orbit5_46_harmonic_part3 :
    (List.range' 40 20).all orbit5_46.harmonicAt = true := by
  decide +kernel

theorem orbit5_46_harmonic_part4 :
    (List.range' 60 4).all orbit5_46.harmonicAt = true := by
  decide +kernel

theorem orbit5_46_harmonic : ∀ i < orbit5_46.n, orbit5_46.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_46.n = 64 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 64)) with h | h | h | h
  · exact range'_all_apply orbit5_46_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_46_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit5_46_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit5_46_harmonic_part4 (by omega) (by omega)

theorem orbit5_46_excess :
    zpolyEq (orbit5_46.excessPoly 9 15 3)
      (zpolyShift 10 (zpolyMulOneSub2W polyR5_46)) = true := by
  decide +kernel

theorem polyR5_46_bern : bernCert polyR5_46 bernR5_46 = true := by
  decide +kernel

theorem polyD5_46_bern : bernCert polyD5_46 bernD5_46 = true := by
  decide +kernel

theorem polyR5_46_quarter : homogQuarter polyR5_46 = (840923880665960916, 35) := by
  decide +kernel

theorem polyD5_46_quarter : homogQuarter polyD5_46 = (840822354567275392000, 41) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/46} ⊆ S_{5/46}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_46 :
    CoarseGrid 46 ⊆ ReachableOneSubL ((5 : ℝ) / 46) := by
  have hmem : (5, 46) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 46) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/46`. -/
theorem no_schweinsberg_5_46 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 46) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 46)
    (by omega) (by omega) coarseGrid_subset_5_46

theorem fortune_5_46_mem :
    ((27 : ℝ) / 184) ∈ Set.Ioo ((5 : ℝ) / 46) (1 - ((5 : ℝ) / 46)) := by
  constructor <;> norm_num

theorem stake_5_46_lt_boldStake :
    ((17 : ℝ) / 184) < boldStake ((5 : ℝ) / 46) ((27 : ℝ) / 184) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_46 :
    IsValidStake ((5 : ℝ) / 46) ((27 : ℝ) / 184) ((17 : ℝ) / 184) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_46_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_46 w :=
  zpolyEval_pos_of_bernCert polyR5_46_bern hw

lemma polyD5_46_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_46 w :=
  zpolyEval_pos_of_bernCert polyD5_46_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/46` at
`(27/184, 17/184)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_46_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 46) w Q) :
    bellmanExcess w Q ((27 : ℝ) / 184) ((17 : ℝ) / 184) =
      w ^ 10 * (1 - 2 * w) * zpolyEval polyR5_46 w / zpolyEval polyD5_46 w :=
  orbit5_46.excess_eq orbit5_46_graph orbit5_46_harmonic
    (ix := 9) (ip := 15) (im := 3) (by decide) (by decide) (by decide)
    orbit5_46_excess
    (by rw [show orbit5_46.a = 5 from rfl, show orbit5_46.b = 46 from rfl]; norm_num)
    (by rw [show orbit5_46.node 9 = 27 from rfl, show orbit5_46.M = 184 from rfl]; norm_num)
    (by rw [show orbit5_46.node 15 = 44 from rfl, show orbit5_46.M = 184 from rfl]; norm_num)
    (by rw [show orbit5_46.node 3 = 10 from rfl, show orbit5_46.M = 184 from rfl]; norm_num)
    hw (polyD5_46_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_46_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 46) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((27 : ℝ) / 184) ((17 : ℝ) / 184) =
      210230970166490229 / 107625261384611250176000 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_46_eq_rat hw hQ, zpolyEval_quarter polyR5_46_quarter,
    zpolyEval_quarter polyD5_46_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `17/184` strictly beats bold play at `27/184`. -/
theorem bellmanExcess_5_46_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 46) w Q) :
    0 < bellmanExcess w Q ((27 : ℝ) / 184) ((17 : ℝ) / 184) := by
  rw [bellmanExcess_5_46_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_46_pos hw
  have hD_pos := polyD5_46_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/46) w` has strictly positive
one-step Bellman excess at `(27/184, 17/184)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_46_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 46) w) ((27 : ℝ) / 184) ((17 : ℝ) / 184) :=
  bellmanExcess_5_46_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/46` (used in `Sturm50`). -/
theorem witness_5_46 :
    ∃ x s : ℝ, x ∈ DyadicOver 46 ∧ s ∈ DyadicOver 46 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 46) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 46) w) x s :=
  ⟨((27 : ℝ) / 184), ((17 : ℝ) / 184),
    ⟨2, 27, by push_cast; norm_num⟩,
    ⟨2, 17, by push_cast; norm_num⟩,
    by norm_num, stake_5_46_lt_boldStake, fun _ hw => boldValue_5_46_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/46` (used in `Sturm50`). -/
theorem valid_witness_5_46 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 46) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 46) w) x s :=
  ⟨((27 : ℝ) / 184), ⟨by norm_num, by norm_num⟩, ((17 : ℝ) / 184), isValidStake_5_46,
    fun _ hw => boldValue_5_46_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

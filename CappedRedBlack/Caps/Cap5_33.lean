module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/33`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 67/264` and stake `s = 37/264` (bold stake `5/33`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 66 states `node i / 264`
(`264 = 2^3 · 33`). Each state's bold value is `poly i / D` with `D` of degree
36; the excess numerator is `w^7 (1 - 2w) R(w)` with `R` of degree 31. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_33 : ℕ → ℕ
  | 0 => 8
  | 1 => 14
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 27
  | 6 => 28
  | 7 => 30
  | 8 => 32
  | 9 => 36
  | 10 => 40
  | 11 => 48
  | 12 => 54
  | 13 => 56
  | 14 => 60
  | 15 => 64
  | 16 => 67
  | 17 => 70
  | 18 => 72
  | 19 => 76
  | 20 => 80
  | 21 => 88
  | 22 => 94
  | 23 => 96
  | 24 => 100
  | 25 => 104
  | 26 => 107
  | 27 => 110
  | 28 => 112
  | 29 => 116
  | 30 => 120
  | 31 => 128
  | 32 => 134
  | 33 => 136
  | 34 => 140
  | 35 => 144
  | 36 => 147
  | 37 => 150
  | 38 => 152
  | 39 => 156
  | 40 => 160
  | 41 => 168
  | 42 => 174
  | 43 => 176
  | 44 => 180
  | 45 => 184
  | 46 => 187
  | 47 => 190
  | 48 => 192
  | 49 => 196
  | 50 => 200
  | 51 => 208
  | 52 => 214
  | 53 => 216
  | 54 => 220
  | 55 => 224
  | 56 => 227
  | 57 => 230
  | 58 => 232
  | 59 => 236
  | 60 => 240
  | 61 => 244
  | 62 => 248
  | 63 => 254
  | 64 => 256
  | 65 => 260
  | 66 => 0
  | 67 => 264
  | _ => 0

noncomputable def winIdx5_33 : ℕ → ℕ
  | 0 => 2
  | 1 => 6
  | 2 => 8
  | 3 => 10
  | 4 => 11
  | 5 => 12
  | 6 => 13
  | 7 => 14
  | 8 => 15
  | 9 => 18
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
  | 26 => 36
  | 27 => 37
  | 28 => 38
  | 29 => 39
  | 30 => 40
  | 31 => 41
  | 32 => 42
  | 33 => 43
  | 34 => 44
  | 35 => 45
  | 36 => 46
  | 37 => 47
  | 38 => 48
  | 39 => 49
  | 40 => 50
  | 41 => 51
  | 42 => 52
  | 43 => 53
  | 44 => 54
  | 45 => 55
  | 46 => 56
  | 47 => 57
  | 48 => 58
  | 49 => 59
  | 50 => 60
  | 51 => 62
  | 52 => 63
  | 53 => 64
  | 54 => 65
  | 55 => 67
  | 56 => 67
  | 57 => 67
  | 58 => 67
  | 59 => 67
  | 60 => 67
  | 61 => 67
  | 62 => 67
  | 63 => 67
  | 64 => 67
  | 65 => 67
  | _ => 66

noncomputable def loseIdx5_33 : ℕ → ℕ
  | 0 => 66
  | 1 => 66
  | 2 => 66
  | 3 => 66
  | 4 => 66
  | 5 => 66
  | 6 => 66
  | 7 => 66
  | 8 => 66
  | 9 => 66
  | 10 => 66
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 3
  | 15 => 4
  | 16 => 5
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
  | 27 => 17
  | 28 => 18
  | 29 => 19
  | 30 => 20
  | 31 => 21
  | 32 => 22
  | 33 => 23
  | 34 => 24
  | 35 => 25
  | 36 => 26
  | 37 => 27
  | 38 => 28
  | 39 => 29
  | 40 => 30
  | 41 => 31
  | 42 => 32
  | 43 => 33
  | 44 => 34
  | 45 => 35
  | 46 => 36
  | 47 => 37
  | 48 => 38
  | 49 => 39
  | 50 => 40
  | 51 => 41
  | 52 => 42
  | 53 => 43
  | 54 => 44
  | 55 => 45
  | 56 => 47
  | 57 => 49
  | 58 => 50
  | 59 => 51
  | 60 => 53
  | 61 => 55
  | 62 => 58
  | 63 => 61
  | 64 => 62
  | 65 => 64
  | _ => 66

noncomputable def dist5_33 : ℕ → ℕ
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
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 3
  | 30 => 3
  | 31 => 4
  | 32 => 4
  | 33 => 4
  | 34 => 4
  | 35 => 3
  | 36 => 3
  | 37 => 3
  | 38 => 3
  | 39 => 3
  | 40 => 3
  | 41 => 3
  | 42 => 3
  | 43 => 3
  | 44 => 3
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 36) of every orbit value. -/
noncomputable def polyD5_33 : List ℤ := [.ofNat 1, .negSucc 24, .ofNat 306, .negSucc 2434, .ofNat 14115, .negSucc 63298, .ofNat 227557, .negSucc 669817, .ofNat 1631053, .negSucc 3281047, .ofNat 5339799, .negSucc 6539502, .ofNat 4280046, .ofNat 4985004, .negSucc 24324418, .ofNat 54268053, .negSucc 91262633, .ofNat 127896207, .negSucc 155257293, .ofNat 166422390, .negSucc 159225174, .ofNat 136836263, .negSucc 106010967, .ofNat 74166585, .negSucc 46867499, .ofNat 26721630, .negSucc 13713014, .ofNat 6309739, .negSucc 2588759, .ofNat 939793, .negSucc 298690, .ofNat 81888, .negSucc 18955, .ofNat 3587, .negSucc 525, .ofNat 54, .negSucc 2]

/-- Stripped excess numerator core `R` (degree 31). -/
noncomputable def polyR5_33 : List ℤ := [.ofNat 1, .negSucc 23, .ofNat 282, .negSucc 2158, .ofNat 12098, .negSucc 52855, .ofNat 187336, .negSucc 553435, .ofNat 1389785, .negSucc 3010680, .ofNat 5690638, .negSucc 9469057, .ofNat 13968059, .negSucc 18364680, .ofNat 21605222, .negSucc 22802781, .ofNat 21619463, .negSucc 18416220, .ofNat 14083099, .negSucc 9652941, .ofNat 5918428, .negSucc 3238779, .ofNat 1578548, .negSucc 683929, .ofNat 262963, .negSucc 89515, .ofNat 26835, .negSucc 6986, .ofNat 1531, .negSucc 264, .ofNat 32, .negSucc 1]

noncomputable def bernR5_33 : List ℕ := [15906, 614688, 11641220, 143955288, 1306376880, 9268514784, 53473390464, 257600170368, 1055748816384, 3731672975360, 11491209015296, 31061099552768, 74108667412480, 156693180538880, 294387229474816, 492199236304896, 732712891711488, 970712282824704, 1142827184816128, 1192699421523968, 1099471402303488, 890891690573824, 630481087365120, 386462977622016, 202965457567744, 90034325684224, 33090307096576, 9808899997696, 2254052524032, 376883380224, 40802189312, 2147483648]

noncomputable def bernD5_33 : List ℕ := [2231625, 80338500, 1450594000, 17452591000, 156903433600, 1121077235200, 6613529348800, 33049108816000, 142466283819520, 536904968220160, 1786854699381760, 5292109626552320, 14030822090498048, 33451567056330752, 71962826027466752, 140034220505661440, 246901290961272832, 394817594257047552, 572783974581010432, 753657018232340480, 898557957472518144, 969251597586530304, 943811876226072576, 827213546055008256, 650131019520802816, 456022216664940544, 283805939146948608, 155571996158066688, 74428294920929280, 30718279337115648, 10774229330952192, 3148032786825216, 745387279253504, 137378823929856, 18485539241984, 1614907703296, 68719476736]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_33_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 217, .negSucc 1463, .ofNat 7226, .negSucc 27731, .ofNat 85891, .negSucc 219975, .ofNat 473597, .negSucc 866676, .ofNat 1357601, .negSucc 1826843, .ofNat 2111758, .negSucc 2087298, .ofNat 1742485, .negSucc 1193995, .ofNat 623266, .negSucc 182585, .negSucc 65776, .ofNat 147792, .negSucc 132678, .ofNat 85432, .negSucc 43444, .ofNat 17887, .negSucc 5948, .ofNat 1564, .negSucc 309, .ofNat 42, .negSucc 2]
noncomputable def poly5_33_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 63, .ofNat 668, .negSucc 4527, .ofNat 22345, .negSucc 85370, .ofNat 262326, .negSucc 665096, .ofNat 1416650, .negSucc 2567899, .ofNat 3997207, .negSucc 5373325, .ofNat 6250188, .negSucc 6272217, .ofNat 5369372, .negSucc 3808385, .ofNat 2062946, .negSucc 589881, .negSucc 350573, .ofNat 743127, .negSucc 743319, .ofNat 555566, .negSucc 338953, .ofNat 173522, .negSucc 74996, .ofNat 27207, .negSucc 8150, .ofNat 1958, .negSucc 357, .ofNat 45, .negSucc 2]
noncomputable def poly5_33_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 217, .negSucc 1463, .ofNat 7226, .negSucc 27731, .ofNat 85891, .negSucc 219975, .ofNat 473597, .negSucc 866676, .ofNat 1357601, .negSucc 1826843, .ofNat 2111758, .negSucc 2087298, .ofNat 1742485, .negSucc 1193995, .ofNat 623266, .negSucc 182585, .negSucc 65776, .ofNat 147792, .negSucc 132678, .ofNat 85432, .negSucc 43444, .ofNat 17887, .negSucc 5948, .ofNat 1564, .negSucc 309, .ofNat 42, .negSucc 2]
noncomputable def poly5_33_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 150, .negSucc 732, .ofNat 2048, .negSucc 1010, .negSucc 21049, .ofNat 125235, .negSucc 449805, .ofNat 1220873, .negSucc 2691681, .ofNat 4993112, .negSucc 7957172, .ofNat 11043726, .negSucc 13475026, .ofNat 14549725, .negSucc 13964635, .ofNat 11946805, .negSucc 9121587, .ofNat 6214768, .negSucc 3772580, .ofNat 2034080, .negSucc 969383, .ofNat 405457, .negSucc 147353, .ofNat 45876, .negSucc 11985, .ofNat 2547, .negSucc 417, .ofNat 48, .negSucc 2]
noncomputable def poly5_33_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 433, .negSucc 2911, .ofNat 14342, .negSucc 55115, .ofNat 172084, .negSucc 449021, .ofNat 999908, .negSucc 1931013, .ofNat 3274236, .negSucc 4920239, .ofNat 6596831, .negSucc 7926791, .ofNat 8558200, .negSucc 8310349, .ofNat 7255869, .negSucc 5688842, .ofNat 3996256, .negSucc 2507277, .ofNat 1399040, .negSucc 690403, .ofNat 299084, .negSucc 112600, .ofNat 36335, .negSucc 9850, .ofNat 2177, .negSucc 372, .ofNat 45, .negSucc 2]
noncomputable def poly5_33_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 690, .negSucc 4759, .ofNat 23891, .negSucc 92574, .ofNat 286652, .negSucc 723242, .ofNat 1497797, .negSucc 2526553, .ofNat 3343950, .negSucc 3022845, .ofNat 418208, .ofNat 5234186, .negSucc 13646204, .ofNat 23212687, .negSucc 31469678, .ofNat 36118535, .negSucc 36037769, .ofNat 31690878, .negSucc 24746833, .ofNat 17226671, .negSucc 10705038, .ofNat 5935047, .negSucc 2928498, .ofNat 1280331, .negSucc 492593, .ofNat 165125, .negSucc 47534, .ofNat 11503, .negSucc 2263, .ofNat 343, .negSucc 35, .ofNat 2]
noncomputable def poly5_33_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 63, .ofNat 668, .negSucc 4527, .ofNat 22345, .negSucc 85370, .ofNat 262326, .negSucc 665096, .ofNat 1416650, .negSucc 2567899, .ofNat 3997207, .negSucc 5373325, .ofNat 6250188, .negSucc 6272217, .ofNat 5369372, .negSucc 3808385, .ofNat 2062946, .negSucc 589881, .negSucc 350573, .ofNat 743127, .negSucc 743319, .ofNat 555566, .negSucc 338953, .ofNat 173522, .negSucc 74996, .ofNat 27207, .negSucc 8150, .ofNat 1958, .negSucc 357, .ofNat 45, .negSucc 2]
noncomputable def poly5_33_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 87, .ofNat 951, .negSucc 6705, .ofNat 34614, .negSucc 139177, .ofNat 453193, .negSucc 1226957, .ofNat 2814400, .negSucc 5545932, .ofNat 9486003, .negSucc 14191026, .ofNat 18666734, .negSucc 21657382, .ofNat 22180433, .negSucc 20009428, .ofNat 15798803, .negSucc 10769029, .ofNat 6155035, .negSucc 2744510, .ofNat 724019, .ofNat 173938, .negSucc 391941, .ofNat 317246, .negSucc 183480, .ofNat 83998, .negSucc 31207, .ofNat 9378, .negSucc 2225, .ofNat 397, .negSucc 47, .ofNat 3]
noncomputable def poly5_33_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 217, .negSucc 1463, .ofNat 7226, .negSucc 27731, .ofNat 85891, .negSucc 219975, .ofNat 473597, .negSucc 866676, .ofNat 1357601, .negSucc 1826843, .ofNat 2111758, .negSucc 2087298, .ofNat 1742485, .negSucc 1193995, .ofNat 623266, .negSucc 182585, .negSucc 65776, .ofNat 147792, .negSucc 132678, .ofNat 85432, .negSucc 43444, .ofNat 17887, .negSucc 5948, .ofNat 1564, .negSucc 309, .ofNat 42, .negSucc 2]
noncomputable def poly5_33_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 196, .negSucc 1251, .ofNat 5868, .negSucc 21605, .ofNat 65578, .negSucc 170556, .ofNat 392682, .negSucc 820611, .ofNat 1579350, .negSucc 2808476, .ofNat 4591302, .negSucc 6843107, .ofNat 9226313, .negSucc 11189125, .ofNat 12163026, .negSucc 11828396, .ofNat 10279445, .negSucc 7975888, .ofNat 5518578, .negSucc 3398382, .ofNat 1856898, .negSucc 896132, .ofNat 379404, .negSucc 139561, .ofNat 43984, .negSucc 11633, .ofNat 2502, .negSucc 414, .ofNat 48, .negSucc 2]
noncomputable def poly5_33_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 150, .negSucc 732, .ofNat 2048, .negSucc 1010, .negSucc 21049, .ofNat 125235, .negSucc 449805, .ofNat 1220873, .negSucc 2691681, .ofNat 4993112, .negSucc 7957172, .ofNat 11043726, .negSucc 13475026, .ofNat 14549725, .negSucc 13964635, .ofNat 11946805, .negSucc 9121587, .ofNat 6214768, .negSucc 3772580, .ofNat 2034080, .negSucc 969383, .ofNat 405457, .negSucc 147353, .ofNat 45876, .negSucc 11985, .ofNat 2547, .negSucc 417, .ofNat 48, .negSucc 2]
noncomputable def poly5_33_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 433, .negSucc 2911, .ofNat 14342, .negSucc 55115, .ofNat 172084, .negSucc 449021, .ofNat 999908, .negSucc 1931013, .ofNat 3274236, .negSucc 4920239, .ofNat 6596831, .negSucc 7926791, .ofNat 8558200, .negSucc 8310349, .ofNat 7255869, .negSucc 5688842, .ofNat 3996256, .negSucc 2507277, .ofNat 1399040, .negSucc 690403, .ofNat 299084, .negSucc 112600, .ofNat 36335, .negSucc 9850, .ofNat 2177, .negSucc 372, .ofNat 45, .negSucc 2]
noncomputable def poly5_33_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 690, .negSucc 4759, .ofNat 23891, .negSucc 92574, .ofNat 286652, .negSucc 723242, .ofNat 1497797, .negSucc 2526553, .ofNat 3343950, .negSucc 3022845, .ofNat 418208, .ofNat 5234186, .negSucc 13646204, .ofNat 23212687, .negSucc 31469678, .ofNat 36118535, .negSucc 36037769, .ofNat 31690878, .negSucc 24746833, .ofNat 17226671, .negSucc 10705038, .ofNat 5935047, .negSucc 2928498, .ofNat 1280331, .negSucc 492593, .ofNat 165125, .negSucc 47534, .ofNat 11503, .negSucc 2263, .ofNat 343, .negSucc 35, .ofNat 2]
noncomputable def poly5_33_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 63, .ofNat 668, .negSucc 4527, .ofNat 22345, .negSucc 85370, .ofNat 262326, .negSucc 665096, .ofNat 1416650, .negSucc 2567899, .ofNat 3997207, .negSucc 5373325, .ofNat 6250188, .negSucc 6272217, .ofNat 5369372, .negSucc 3808385, .ofNat 2062946, .negSucc 589881, .negSucc 350573, .ofNat 743127, .negSucc 743319, .ofNat 555566, .negSucc 338953, .ofNat 173522, .negSucc 74996, .ofNat 27207, .negSucc 8150, .ofNat 1958, .negSucc 357, .ofNat 45, .negSucc 2]
noncomputable def poly5_33_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 87, .ofNat 951, .negSucc 6705, .ofNat 34614, .negSucc 139177, .ofNat 453193, .negSucc 1226957, .ofNat 2814400, .negSucc 5545932, .ofNat 9486003, .negSucc 14191026, .ofNat 18666734, .negSucc 21657382, .ofNat 22180433, .negSucc 20009428, .ofNat 15798803, .negSucc 10769029, .ofNat 6155035, .negSucc 2744510, .ofNat 724019, .ofNat 173938, .negSucc 391941, .ofNat 317246, .negSucc 183480, .ofNat 83998, .negSucc 31207, .ofNat 9378, .negSucc 2225, .ofNat 397, .negSucc 47, .ofNat 3]
noncomputable def poly5_33_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 217, .negSucc 1463, .ofNat 7226, .negSucc 27731, .ofNat 85891, .negSucc 219975, .ofNat 473597, .negSucc 866676, .ofNat 1357601, .negSucc 1826843, .ofNat 2111758, .negSucc 2087298, .ofNat 1742485, .negSucc 1193995, .ofNat 623266, .negSucc 182585, .negSucc 65776, .ofNat 147792, .negSucc 132678, .ofNat 85432, .negSucc 43444, .ofNat 17887, .negSucc 5948, .ofNat 1564, .negSucc 309, .ofNat 42, .negSucc 2]
noncomputable def poly5_33_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 218, .negSucc 1485, .ofNat 7460, .negSucc 29320, .ofNat 93541, .negSucc 247257, .ofNat 545720, .negSucc 997613, .ofNat 1453372, .negSucc 1466003, .ofNat 226444, .ofNat 3280481, .negSucc 9822999, .ofNat 19306309, .negSucc 30358493, .ofNat 40509328, .negSucc 47048790, .ofNat 48179818, .negSucc 43809253, .ofNat 35508560, .negSucc 25705544, .ofNat 16632886, .negSucc 9617424, .ofNat 4963463, .negSucc 2280795, .ofNat 929149, .negSucc 333103, .ofNat 103793, .negSucc 27526, .ofNat 5998, .negSucc 1009, .ofNat 117, .negSucc 6]
noncomputable def poly5_33_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 220, .negSucc 1532, .ofNat 8003, .negSucc 33425, .ofNat 116363, .negSucc 346739, .ofNat 899848, .negSucc 2056498, .ofNat 4168275, .negSucc 7527644, .ofNat 12150713, .negSucc 17568178, .ofNat 22783357, .negSucc 26512487, .ofNat 27660042, .negSucc 25802839, .ofNat 21407721, .negSucc 15645611, .ofNat 9901212, .negSucc 5248129, .ofNat 2152400, .negSucc 501146, .negSucc 143626, .ofNat 258714, .negSucc 185133, .ofNat 94028, .negSucc 37023, .ofNat 11454, .negSucc 2728, .ofNat 475, .negSucc 53, .ofNat 3]
noncomputable def poly5_33_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 196, .negSucc 1251, .ofNat 5868, .negSucc 21605, .ofNat 65578, .negSucc 170556, .ofNat 392682, .negSucc 820611, .ofNat 1579350, .negSucc 2808476, .ofNat 4591302, .negSucc 6843107, .ofNat 9226313, .negSucc 11189125, .ofNat 12163026, .negSucc 11828396, .ofNat 10279445, .negSucc 7975888, .ofNat 5518578, .negSucc 3398382, .ofNat 1856898, .negSucc 896132, .ofNat 379404, .negSucc 139561, .ofNat 43984, .negSucc 11633, .ofNat 2502, .negSucc 414, .ofNat 48, .negSucc 2]
noncomputable def poly5_33_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 172, .negSucc 966, .ofNat 3640, .negSucc 8728, .ofNat 6985, .ofNat 47698, .negSucc 290504, .ofNat 1009820, .negSucc 2674397, .ofNat 5849909, .negSucc 10958001, .ofNat 17929250, .negSucc 25928707, .ofNat 33385565, .negSucc 38443142, .ofNat 39685625, .negSucc 36766524, .ofNat 30565704, .negSucc 22776970, .ofNat 15181262, .negSucc 9020581, .ofNat 4755779, .negSucc 2210131, .ofNat 897234, .negSucc 314249, .ofNat 93312, .negSucc 22903, .ofNat 4472, .negSucc 651, .ofNat 63, .negSucc 2]
noncomputable def poly5_33_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 150, .negSucc 732, .ofNat 2048, .negSucc 1010, .negSucc 21049, .ofNat 125235, .negSucc 449805, .ofNat 1220873, .negSucc 2691681, .ofNat 4993112, .negSucc 7957172, .ofNat 11043726, .negSucc 13475026, .ofNat 14549725, .negSucc 13964635, .ofNat 11946805, .negSucc 9121587, .ofNat 6214768, .negSucc 3772580, .ofNat 2034080, .negSucc 969383, .ofNat 405457, .negSucc 147353, .ofNat 45876, .negSucc 11985, .ofNat 2547, .negSucc 417, .ofNat 48, .negSucc 2]
noncomputable def poly5_33_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 432, .negSucc 2889, .ofNat 14104, .negSucc 53434, .ofNat 163394, .negSucc 414063, .ofNat 886285, .negSucc 1625146, .ofNat 2580663, .negSucc 3579965, .ofNat 4372553, .negSucc 4742346, .ofNat 4619598, .negSucc 4111292, .ofNat 3426085, .negSucc 2752361, .ofNat 2178994, .negSucc 1701425, .ofNat 1282231, .negSucc 903972, .ofNat 579555, .negSucc 330711, .ofNat 165212, .negSucc 71182, .ofNat 26013, .negSucc 7885, .ofNat 1919, .negSucc 354, .ofNat 45, .negSucc 2]
noncomputable def poly5_33_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 687, .negSucc 4692, .ofNat 23159, .negSucc 87378, .ofNat 259779, .negSucc 615526, .ofNat 1150100, .negSucc 1599130, .ofNat 1262203, .ofNat 961704, .negSucc 6146898, .ofNat 14604719, .negSucc 25269718, .ofNat 35735093, .negSucc 43111268, .ofNat 45296293, .negSucc 41909101, .ofNat 34343706, .negSucc 24986141, .ofNat 16132970, .negSucc 9218591, .ofNat 4636161, .negSucc 2033978, .ofNat 767855, .negSucc 244074, .ofNat 62921, .negSucc 12176, .ofNat 1394, .ofNat 52, .negSucc 59, .ofNat 12, .negSucc 0]
noncomputable def poly5_33_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 690, .negSucc 4765, .ofNat 24026, .negSucc 94060, .ofNat 297284, .negSucc 778719, .ofNat 1722517, .negSucc 3261472, .ofNat 5337481, .negSucc 7597603, .ofNat 9434633, .negSucc 10210819, .ofNat 9568429, .negSucc 7638169, .ofNat 4999427, .negSucc 2407143, .ofNat 455278, .ofNat 626318, .negSucc 956888, .ofNat 836037, .negSucc 557064, .ofNat 302399, .negSucc 136328, .ofNat 51043, .negSucc 15663, .ofNat 3832, .negSucc 709, .ofNat 90, .negSucc 5]
noncomputable def poly5_33_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 88, .ofNat 970, .negSucc 6873, .ofNat 35497, .negSucc 141958, .ofNat 456252, .negSucc 1206918, .ofNat 2668115, .negSucc 4970891, .ofNat 7815324, .negSucc 10278471, .ofNat 10981940, .negSucc 8707097, .ofNat 3179534, .ofNat 4509324, .negSucc 12225948, .ofNat 17745331, .negSucc 19756405, .ofNat 18323882, .negSucc 14612336, .ofNat 10161287, .negSucc 6198602, .ofNat 3320710, .negSucc 1558321, .ofNat 636809, .negSucc 224437, .ofNat 67240, .negSucc 16758, .ofNat 3362, .negSucc 513, .ofNat 54, .negSucc 2]
noncomputable def poly5_33_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 215, .negSucc 1419, .ofNat 6751, .negSucc 24386, .ofNat 68637, .negSucc 150517, .ofNat 246397, .negSucc 245570, .negSucc 91328, .ofNat 1104078, .negSucc 3093491, .ofNat 6107177, .negSucc 9774585, .ofNat 13329627, .negSucc 15861725, .ofNat 16685964, .negSucc 15631995, .ofNat 13092504, .negSucc 9817777, .ofNat 6588966, .negSucc 3949762, .ofNat 2107331, .negSucc 995436, .ofNat 413249, .negSucc 149245, .ofNat 46228, .negSucc 12030, .ofNat 2550, .negSucc 417, .ofNat 48, .negSucc 2]
noncomputable def poly5_33_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 215, .negSucc 1417, .ofNat 6705, .negSucc 23870, .ofNat 64890, .negSucc 130791, .ofNat 166493, .ofNat 12281, .negSucc 767667, .ofNat 2558347, .negSucc 5644059, .ofNat 9647277, .negSucc 13264053, .ofNat 14490331, .negSucc 11478102, .ofNat 3650436, .ofNat 7633575, .negSucc 19408395, .ofNat 28347051, .negSucc 32220087, .ofNat 30732167, .negSucc 25340618, .ofNat 18314285, .negSucc 11676622, .ofNat 6582750, .negSucc 3279680, .ofNat 1439821, .negSucc 553925, .ofNat 185133, .negSucc 53039, .ofNat 12757, .negSucc 2489, .ofNat 372, .negSucc 37, .ofNat 2]
noncomputable def poly5_33_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 216, .negSucc 1440, .ofNat 6964, .negSucc 25768, .ofNat 75043, .negSucc 172947, .ofNat 307477, .negSucc 376347, .ofNat 126917, .ofNat 832688, .negSucc 2881222, .ofNat 6108851, .negSucc 10074403, .ofNat 13811629, .negSucc 16177773, .ofNat 16387022, .negSucc 14400510, .ofNat 10922221, .negSucc 7022852, .ofNat 3651416, .negSucc 1316129, .ofNat 48934, .ofNat 422253, .negSucc 450473, .ofNat 315593, .negSucc 173450, .ofNat 78182, .negSucc 29131, .ofNat 8875, .negSucc 2147, .ofNat 391, .negSucc 47, .ofNat 3]
noncomputable def poly5_33_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 218, .negSucc 1489, .ofNat 7549, .negSucc 30295, .ofNat 100536, .negSucc 284179, .ofNat 698549, .negSucc 1514184, .ofNat 2919624, .negSucc 5032754, .ofNat 7775747, .negSucc 10781709, .ofNat 13425370, .negSucc 15018909, .ofNat 15099507, .negSucc 13645658, .ofNat 11085297, .negSucc 8092697, .ofNat 5305009, .negSucc 3117911, .ofNat 1638787, .negSucc 767255, .ofNat 318072, .negSucc 115725, .ofNat 36471, .negSucc 9759, .ofNat 2150, .negSucc 369, .ofNat 45, .negSucc 2]
noncomputable def poly5_33_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 193, .negSucc 1182, .ofNat 5088, .negSucc 15848, .ofNat 34459, .negSucc 39485, .negSucc 54369, .ofNat 446581, .negSucc 1461103, .ofNat 3449947, .negSucc 6570174, .ofNat 10529471, .negSucc 14494297, .ofNat 17316144, .negSucc 18027703, .ofNat 16333473, .negSucc 12775101, .ofNat 8457862, .negSucc 4521636, .ofNat 1686795, .negSucc 103620, .negSucc 499501, .ofNat 542899, .negSucc 378302, .ofNat 204716, .negSucc 90233, .ofNat 32714, .negSucc 9663, .ofNat 2265, .negSucc 399, .ofNat 48, .negSucc 2]
noncomputable def poly5_33_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 169, .negSucc 900, .ofNat 2931, .negSucc 3791, .negSucc 17990, .ofNat 145274, .negSucc 596090, .ofNat 1795914, .negSucc 4362360, .ofNat 8905667, .negSucc 15641966, .ofNat 23994011, .negSucc 32475925, .ofNat 39068478, .negSucc 41989387, .ofNat 40461166, .negSucc 35033028, .ofNat 27283161, .negSucc 19108936, .ofNat 12021429, .negSucc 6776044, .ofNat 3408921, .negSucc 1522194, .ofNat 598687, .negSucc 205215, .ofNat 60409, .negSucc 14950, .ofNat 3013, .negSucc 468, .ofNat 51, .negSucc 2]
noncomputable def poly5_33_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 43, .ofNat 476, .negSucc 3364, .ofNat 17449, .negSucc 70688, .ofNat 232852, .negSucc 641263, .ofNat 1507391, .negSucc 3074076, .ofNat 5511585, .negSucc 8785215, .ofNat 12567029, .negSucc 16259417, .ofNat 19143221, .negSucc 20596284, .ofNat 20294635, .negSucc 18318580, .ofNat 15123706, .negSucc 11386524, .ofNat 7785765, .negSucc 4810290, .ofNat 2668999, .negSucc 1320199, .ofNat 576897, .negSucc 220118, .ofNat 72199, .negSucc 19913, .ofNat 4469, .negSucc 772, .ofNat 93, .negSucc 5]
noncomputable def poly5_33_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 67, .ofNat 755, .negSucc 5447, .ofNat 28609, .negSucc 116029, .ofNat 376245, .negSucc 994753, .ofNat 2159995, .negSucc 3820170, .ofNat 5286554, .negSucc 4908799, .ofNat 219897, .ofNat 11163665, .negSucc 30085696, .ofNat 54615484, .negSucc 79970160, .ofNat 99978659, .negSucc 109497315, .ofNat 106500011, .negSucc 92714789, .ofNat 72570682, .negSucc 51192096, .ofNat 32567871, .negSucc 18674064, .ofNat 9631401, .negSucc 4452904, .ofNat 1835846, .negSucc 669895, .ofNat 214054, .negSucc 58985, .ofNat 13707, .negSucc 2594, .ofNat 378, .negSucc 37, .ofNat 2]
noncomputable def poly5_33_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 67, .ofNat 757, .negSucc 5497, .ofNat 29222, .negSucc 120933, .ofNat 405000, .negSucc 1126416, .ofNat 2649940, .negSucc 5343219, .ofNat 9322031, .negSucc 14162710, .ofNat 18805166, .negSucc 21834333, .ofNat 22090835, .negSucc 19279759, .ofNat 14177185, .negSucc 8278475, .ofNat 3108106, .ofNat 387010, .negSucc 2050589, .ofNat 2322484, .negSucc 1855950, .ofNat 1196919, .negSucc 648804, .ofNat 299562, .negSucc 117867, .ofNat 39190, .negSucc 10818, .ofNat 2406, .negSucc 408, .ofNat 48, .negSucc 2]
noncomputable def poly5_33_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 92, .ofNat 1062, .negSucc 7912, .ofNat 43154, .negSucc 183278, .ofNat 630044, .negSucc 1799289, .ofNat 4348266, .negSucc 9012249, .ofNat 16175657, .negSucc 25310407, .ofNat 34658970, .negSucc 41564858, .ofNat 43503651, .negSucc 39328491, .ofNat 29963913, .negSucc 18062900, .ofNat 6811427, .ofNat 1399817, .negSucc 5712790, .ofNat 6692757, .negSucc 5648521, .ofNat 3886590, .negSucc 2267509, .ofNat 1137536, .negSucc 491916, .ofNat 182446, .negSucc 57344, .ofNat 14966, .negSucc 3136, .ofNat 499, .negSucc 53, .ofNat 3]
noncomputable def poly5_33_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 237, .negSucc 1657, .ofNat 8432, .negSucc 33076, .ofNat 103595, .negSucc 264140, .ofNat 552264, .negSucc 939143, .ofNat 1248945, .negSucc 1120199, .ofNat 90953, .ofNat 2168575, .negSucc 5575528, .ofNat 9499843, .negSucc 12925244, .ofNat 14868702, .negSucc 14826143, .ofNat 12975695, .negSucc 10031346, .ofNat 6869437, .negSucc 4167873, .ofNat 2236208, .negSucc 1056768, .ofNat 437085, .negSucc 156758, .ofNat 48102, .negSucc 12382, .ofNat 2595, .negSucc 420, .ofNat 48, .negSucc 2]
noncomputable def poly5_33_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 237, .negSucc 1656, .ofNat 8409, .negSucc 32816, .ofNat 101671, .negSucc 253653, .ofNat 507292, .negSucc 780696, .ofNat 775666, .ofNat 107361, .negSucc 2724683, .ofNat 7954829, .negSucc 16318090, .ofNat 27593812, .negSucc 40607411, .ofNat 53315239, .negSucc 63234246, .ofNat 68149723, .negSucc 66881557, .ofNat 59768984, .negSucc 48585646, .ofNat 35873486, .negSucc 24024145, .ofNat 14573688, .negSucc 7998137, .ofNat 3964578, .negSucc 1770123, .ofNat 708327, .negSucc 251763, .ofNat 78280, .negSucc 20767, .ofNat 4518, .negSucc 754, .ofNat 86, .negSucc 4]
noncomputable def poly5_33_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 238, .negSucc 1681, .ofNat 8717, .negSucc 35304, .ofNat 116472, .negSucc 322736, .ofNat 770580, .negSucc 1622935, .ofNat 3083264, .negSucc 5392085, .ofNat 8814697, .negSucc 13569506, .ofNat 19644488, .negSucc 26539906, .ofNat 33118071, .negSucc 37785507, .ofNat 39062371, .negSucc 36288339, .ofNat 30030480, .negSucc 21895407, .ofNat 13833212, .negSucc 7351595, .ofNat 3075800, .negSucc 807993, .negSucc 86747, .ofNat 270397, .negSucc 200979, .ofNat 101920, .negSucc 39602, .ofNat 12035, .negSucc 2812, .ofNat 481, .negSucc 53, .ofNat 3]
noncomputable def poly5_33_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 239, .negSucc 1705, .ofNat 8997, .negSucc 37415, .ofNat 128010, .negSucc 371363, .ofNat 934684, .negSucc 2077423, .ofNat 4132918, .negSucc 7432716, .ofNat 12163574, .negSucc 18181488, .ofNat 24859780, .negSucc 31088330, .ofNat 35514946, .negSucc 36997810, .ofNat 35076720, .negSucc 30200539, .ofNat 23560343, .negSucc 16612378, .ofNat 10555748, .negSucc 6022536, .ofNat 3071103, .negSucc 1391262, .ofNat 555437, .negSucc 193305, .ofNat 57768, .negSucc 14505, .ofNat 2962, .negSucc 465, .ofNat 51, .negSucc 2]
noncomputable def poly5_33_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 213, .negSucc 1373, .ofNat 6227, .negSucc 20455, .ofNat 46828, .negSucc 55199, .negSucc 95082, .ofNat 784784, .negSucc 2761428, .ofNat 7134165, .negSucc 15094481, .ofNat 27337382, .negSucc 43381549, .ofNat 61174102, .negSucc 77341976, .ofNat 88162181, .negSucc 90903869, .ofNat 84910012, .negSucc 71853865, .ofNat 55029470, .negSucc 38061853, .ofNat 23702342, .negSucc 13233461, .ofNat 6587608, .negSucc 2902649, .ofNat 1121250, .negSucc 374847, .ofNat 106552, .negSucc 25110, .ofNat 4724, .negSucc 666, .ofNat 63, .negSucc 2]
noncomputable def poly5_33_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 188, .negSucc 1068, .ofNat 3814, .negSucc 6572, .negSucc 14931, .ofNat 165313, .negSucc 742375, .ofNat 2370955, .negSucc 6033039, .ofNat 12818222, .negSucc 23326760, .ofNat 36944296, .negSucc 51476824, .ofNat 63587231, .negSucc 70014139, .ofNat 68975527, .negSucc 60944469, .ofNat 48351554, .negSucc 34445292, .ofNat 22008778, .negSucc 12582705, .ofNat 6412385, .negSucc 2897035, .ofNat 1151498, .negSucc 398445, .ofNat 118271, .negSucc 29483, .ofNat 5978, .negSucc 934, .ofNat 102, .negSucc 5]
noncomputable def poly5_33_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 45, .ofNat 520, .negSucc 3838, .ofNat 20771, .negSucc 87682, .ofNat 300391, .negSucc 858092, .ofNat 2084849, .negSucc 4374425, .ofNat 8023017, .negSucc 12991025, .ofNat 18727658, .negSucc 24211936, .ofNat 28258121, .negSucc 29958229, .ofNat 29025526, .negSucc 25855958, .ofNat 21302153, .negSucc 16317880, .ofNat 11666185, .negSucc 7793947, .ofNat 4855203, .negSucc 2803727, .ofNat 1487164, .negSucc 716042, .ofNat 308594, .negSucc 117109, .ofNat 38368, .negSucc 10577, .ofNat 2367, .negSucc 405, .ofNat 48, .negSucc 2]
noncomputable def poly5_33_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 70, .ofNat 823, .negSucc 6199, .ofNat 33989, .negSucc 143881, .ofNat 486783, .negSucc 1341911, .ofNat 3035301, .negSucc 5585797, .ofNat 8035785, .negSucc 7770133, .ofNat 520396, .ofNat 18272268, .negSucc 50837314, .ofNat 94489922, .negSucc 140974972, .ofNat 178825021, .negSucc 197904877, .ofNat 193705406, .negSucc 168967597, .ofNat 131900530, .negSucc 92311208, .ofNat 57919433, .negSucc 32528817, .ofNat 16301541, .negSucc 7254738, .ofNat 2847776, .negSucc 976891, .ofNat 289152, .negSucc 72556, .ofNat 15049, .negSucc 2482, .ofNat 306, .negSucc 24, .ofNat 1]
noncomputable def poly5_33_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 70, .ofNat 825, .negSucc 6252, .ofNat 34678, .negSucc 149725, .ofNat 523087, .negSucc 1517761, .ofNat 3725944, .negSucc 7844456, .ofNat 14306021, .negSucc 22761664, .ofNat 31740251, .negSucc 38866570, .ofNat 41736288, .negSucc 39059008, .ofNat 31383784, .negSucc 20916072, .ofNat 10514677, .negSucc 2475411, .negSucc 2221629, .ofNat 3905691, .negSucc 3648876, .ofNat 2590021, .negSucc 1508268, .ofNat 738290, .negSucc 305239, .ofNat 105897, .negSucc 30314, .ofNat 6948, .negSucc 1208, .ofNat 144, .negSucc 8]
noncomputable def poly5_33_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 96, .ofNat 1155, .negSucc 8971, .ofNat 50998, .negSucc 225649, .ofNat 807500, .negSucc 2397500, .ofNat 6011437, .negSucc 12887283, .ofNat 23814664, .negSucc 38096623, .ofNat 52752766, .negSucc 62825270, .ofNat 63192689, .negSucc 51215123, .ofNat 28634123, .negSucc 1327627, .negSucc 23159852, .ofNat 38901554, .negSucc 43793078, .ofNat 39628976, .negSucc 30422145, .ofNat 20246480, .negSucc 11786822, .ofNat 6016568, .negSucc 2687047, .ofNat 1043693, .negSucc 349022, .ofNat 98965, .negSucc 23257, .ofNat 4375, .negSucc 621, .ofNat 60, .negSucc 2]
noncomputable def poly5_33_s45 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 259, .negSucc 1893, .ofNat 10067, .negSucc 41247, .ofNat 134733, .negSucc 357164, .ofNat 771419, .negSucc 1336058, .ofNat 1740913, .negSucc 1274441, .negSucc 1104453, .ofNat 6366145, .negSucc 14776197, .ofNat 25381606, .negSucc 36029457, .ofNat 44060055, .negSucc 47373833, .ofNat 45293655, .negSucc 38755846, .ofNat 29779719, .negSucc 20574617, .ofNat 12774937, .negSucc 7113862, .ofNat 3539853, .negSucc 1565444, .ofNat 610597, .negSucc 207856, .ofNat 60854, .negSucc 15001, .ofNat 3016, .negSucc 468, .ofNat 51, .negSucc 2]
noncomputable def poly5_33_s46 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 259, .negSucc 1892, .ofNat 10042, .negSucc 40939, .ofNat 132247, .negSucc 342414, .ofNat 702974, .negSucc 1077981, .ofNat 929878, .ofNat 887310, .negSucc 6050698, .ofNat 16157236, .negSucc 31609427, .ofNat 50505143, .negSucc 68361796, .ofNat 79283673, .negSucc 78362785, .ofNat 64166584, .negSucc 39839586, .ofNat 12013537, .ofNat 11981492, .negSucc 27078768, .ofNat 32048640, .negSucc 29081215, .ofNat 21992770, .negSucc 14294794, .ofNat 8092307, .negSucc 4011174, .ofNat 1741983, .negSucc 660778, .ofNat 217405, .negSucc 61278, .ofNat 14492, .negSucc 2775, .ofNat 405, .negSucc 39, .ofNat 2]
noncomputable def poly5_33_s47 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 260, .negSucc 1918, .ofNat 10374, .negSucc 43709, .ofNat 149205, .negSucc 423548, .ofNat 1018571, .negSucc 2103360, .ofNat 3767089, .negSucc 5895350, .ofNat 8108926, .negSucc 9855595, .ofNat 10654414, .negSucc 10356651, .ofNat 9232038, .negSucc 7796104, .ofNat 6497575, .negSucc 5500806, .ofNat 4707748, .negSucc 3950333, .ofNat 3158943, .negSucc 2384049, .ofNat 1710736, .negSucc 1181312, .ofNat 785979, .negSucc 495669, .ofNat 288064, .negSucc 149712, .ofNat 67711, .negSucc 25971, .ofNat 8210, .negSucc 2057, .ofNat 385, .negSucc 47, .ofNat 3]
noncomputable def poly5_33_s48 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 22, .ofNat 261, .negSucc 1944, .ofNat 10705, .negSucc 46454, .ofNat 165855, .negSucc 502195, .ofNat 1319400, .negSucc 3060152, .ofNat 6345652, .negSucc 11866525, .ofNat 20115953, .negSucc 30989990, .ofNat 43417237, .negSucc 55295410, .ofNat 63959226, .negSucc 67116227, .ofNat 63821886, .negSucc 54931495, .ofNat 42738338, .negSucc 30010085, .ofNat 18978669, .negSucc 10779235, .ofNat 5477146, .negSucc 2476590, .ofNat 989235, .negSucc 345502, .ofNat 103999, .negSucc 26415, .ofNat 5482, .negSucc 880, .ofNat 99, .negSucc 5]
noncomputable def poly5_33_s49 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 234, .negSucc 1586, .ofNat 7603, .negSucc 26726, .ofNat 67765, .negSucc 105507, .negSucc 21137, .ofNat 799668, .negSucc 3262379, .ofNat 9041850, .negSucc 20005532, .ofNat 37357504, .negSucc 60481195, .ofNat 86197871, .negSucc 109152418, .ofNat 123506029, .negSucc 125265046, .ofNat 114018587, .negSucc 93086829, .ofNat 68008969, .negSucc 44270285, .ofNat 25492758, .negSucc 12837580, .ofNat 5545207, .negSucc 1981447, .ofNat 538231, .negSucc 79897, .negSucc 16395, .ofNat 17267, .negSucc 7204, .ofNat 1998, .negSucc 384, .ofNat 48, .negSucc 2]
noncomputable def poly5_33_s50 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 208, .negSucc 1256, .ofNat 4884, .negSucc 10404, .negSucc 8208, .ofNat 179512, .negSucc 905640, .ofNat 3112320, .negSucc 8425044, .ofNat 18976497, .negSucc 36594788, .ofNat 61491930, .negSucc 91112802, .ofNat 120057168, .negSucc 141558543, .ofNat 150033393, .negSucc 143395023, .ofNat 123845749, .negSucc 96761482, .ofNat 68400876, .negSucc 43713071, .ofNat 25209859, .negSucc 13082001, .ofNat 6082614, .negSucc 2519327, .ofNat 922174, .negSucc 295108, .ofNat 81338, .negSucc 18898, .ofNat 3584, .negSucc 525, .ofNat 54, .negSucc 2]
noncomputable def poly5_33_s51 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 47, .ofNat 566, .negSucc 4358, .ofNat 24612, .negSucc 108496, .ofNat 388529, .negSucc 1161633, .ofNat 2958965, .negSucc 6523080, .ofNat 12604485, .negSucc 21576687, .ofNat 33024459, .negSucc 45564181, .ofNat 57084568, .negSucc 65360868, .ofNat 68765032, .negSucc 66746878, .ofNat 59915369, .negSucc 49760167, .ofNat 38176416, .negSucc 26966237, .ofNat 17451259, .negSucc 10283017, .ofNat 5476363, .negSucc 2613139, .ofNat 1105610, .negSucc 409427, .ofNat 130481, .negSucc 34960, .ofNat 7609, .negSucc 1271, .ofNat 147, .negSucc 8]
noncomputable def poly5_33_s52 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 73, .ofNat 894, .negSucc 7022, .ofNat 40192, .negSucc 177938, .ofNat 631422, .negSucc 1834186, .ofNat 4406300, .negSucc 8740546, .ofNat 14015951, .negSucc 16876858, .ofNat 10715750, .ofNat 13143571, .negSucc 61781082, .ofNat 135739284, .negSucc 225676153, .ofNat 313410666, .negSucc 377853697, .ofNat 403181381, .negSucc 384964924, .ofNat 331115331, .negSucc 257596680, .ofNat 181682212, .negSucc 116288785, .ofNat 67543477, .negSucc 35560204, .ofNat 16932082, .negSucc 7265642, .ofNat 2794894, .negSucc 956506, .ofNat 288089, .negSucc 75175, .ofNat 16608, .negSucc 2997, .ofNat 417, .negSucc 39, .ofNat 2]
noncomputable def poly5_33_s53 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 73, .ofNat 896, .negSucc 7077, .ofNat 40933, .negSucc 184445, .ofNat 673243, .negSucc 2043695, .ofNat 5257361, .negSucc 11620813, .ofNat 22299181, .negSucc 37426915, .ofNat 55224993, .negSucc 71834447, .ofNat 82375788, .negSucc 82984177, .ofNat 72754379, .negSucc 54373017, .ofNat 32970338, .negSucc 13861993, .ofNat 499466, .ofNat 6343291, .negSucc 8021950, .ofNat 6768456, .negSucc 4561138, .ofNat 2584014, .negSucc 1253606, .ofNat 523327, .negSucc 187372, .ofNat 56957, .negSucc 14433, .ofNat 2959, .negSucc 465, .ofNat 51, .negSucc 2]
noncomputable def poly5_33_s54 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 100, .ofNat 1252, .negSucc 10126, .ofNat 59973, .negSucc 276716, .ofNat 1033933, .negSucc 3210823, .ofNat 8440771, .negSucc 19034839, .ofNat 37175180, .negSucc 63284530, .ofNat 94238831, .negSucc 122794648, .ofNat 139416518, .negSucc 136283633, .ofNat 111466266, .negSucc 70620032, .ofNat 24866961, .ofNat 14027226, .negSucc 38381468, .ofNat 46741584, .negSucc 42827693, .ofNat 32587759, .negSucc 21321934, .ofNat 12170668, .negSucc 6092093, .ofNat 2673146, .negSucc 1023385, .ofNat 338756, .negSucc 95568, .ofNat 22478, .negSucc 4257, .ofNat 613, .negSucc 59, .ofNat 3]
noncomputable def poly5_33_s55 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 23, .ofNat 282, .negSucc 2152, .ofNat 11962, .negSucc 51337, .ofNat 176242, .negSucc 493836, .ofNat 1139155, .negSucc 2152463, .ofNat 3232321, .negSucc 3462530, .ofNat 1264691, .ofNat 5154992, .negSucc 16853819, .ofNat 33125710, .negSucc 51104829, .ofNat 66485143, .negSucc 75167780, .ofNat 74988501, .negSucc 66557685, .ofNat 52786761, .negSucc 37475401, .ofNat 23812248, .negSucc 13517944, .ofNat 6832830, .negSucc 3059298, .ofNat 1204441, .negSucc 412717, .ofNat 121339, .negSucc 29979, .ofNat 6032, .negSucc 937, .ofNat 102, .negSucc 5]
noncomputable def poly5_33_s56 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 23, .ofNat 282, .negSucc 2151, .ofNat 11936, .negSucc 51005, .ofNat 173473, .negSucc 476902, .ofNat 1058299, .negSucc 1838927, .ofNat 2217867, .negSucc 669052, .negSucc 5382393, .ofNat 18989281, .negSucc 42288940, .ofNat 74778063, .negSucc 112273699, .ofNat 147484897, .negSucc 172285436, .ofNat 180716070, .negSucc 171223556, .ofNat 147044818, .negSucc 114669049, .ofNat 81275862, .negSucc 52410492, .ofNat 30816416, .negSucc 16605063, .ofNat 8277031, .negSucc 3870408, .ofNat 1723527, .negSucc 736467, .ofNat 299312, .negSucc 112638, .ofNat 37769, .negSucc 10793, .ofNat 2497, .negSucc 435, .ofNat 51, .negSucc 2]
noncomputable def poly5_33_s57 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 23, .ofNat 283, .negSucc 2178, .ofNat 12294, .negSucc 54108, .ofNat 193227, .negSucc 575325, .ofNat 1457780, .negSucc 3196677, .ofNat 6160605, .negSucc 10601550, .ofNat 16584276, .negSucc 24062378, .ofNat 33038618, .negSucc 43570646, .ofNat 55416433, .negSucc 67454082, .ofNat 77401154, .negSucc 82348685, .ofNat 80058459, .negSucc 70269153, .ofNat 55084831, .negSucc 38112669, .ofNat 22895544, .negSucc 11608708, .ofNat 4669773, .negSucc 1216915, .negSucc 69080, .ofNat 321664, .negSucc 235188, .ofNat 115551, .negSucc 43427, .ofNat 12790, .negSucc 2908, .ofNat 487, .negSucc 53, .ofNat 3]
noncomputable def poly5_33_s58 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 23, .ofNat 284, .negSucc 2205, .ofNat 12650, .negSucc 57157, .ofNat 212268, .negSucc 667621, .ofNat 1818774, .negSucc 4366200, .ofNat 9357760, .negSucc 18076867, .ofNat 31681588, .negSucc 50586281, .ofNat 73762300, .negSucc 98336679, .ofNat 119907337, .negSucc 133719504, .ofNat 136334643, .negSucc 127006026, .ofNat 108015598, .negSucc 83770968, .ofNat 59151391, .negSucc 37947362, .ofNat 22055431, .negSucc 11570230, .ofNat 5451601, .negSucc 2292202, .ofNat 852742, .negSucc 277489, .ofNat 77756, .negSucc 18348, .ofNat 3527, .negSucc 522, .ofNat 54, .negSucc 2]
noncomputable def poly5_33_s59 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 22, .ofNat 256, .negSucc 1820, .ofNat 9190, .negSucc 34327, .ofNat 94448, .negSucc 172791, .ofNat 80890, .ofNat 839551, .negSucc 4142246, .ofNat 12588063, .negSucc 29901126, .ofNat 59586151, .negSucc 102913059, .ofNat 156916803, .negSucc 213708070, .ofNat 262022108, .negSucc 290769204, .ofNat 293084638, .negSucc 268900711, .ofNat 224772847, .negSucc 171153621, .ofNat 118584082, .negSucc 74601776, .ofNat 42481011, .negSucc 21802517, .ofNat 10028489, .negSucc 4103797, .ofNat 1479702, .negSucc 464132, .ofNat 124458, .negSucc 27836, .ofNat 5006, .negSucc 681, .ofNat 63, .negSucc 2]
noncomputable def poly5_33_s60 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 21, .ofNat 229, .negSucc 1464, .ofNat 6141, .negSucc 15287, .ofNat 2178, .ofNat 187871, .negSucc 1085885, .ofNat 4020009, .negSucc 11538375, .ofNat 27380492, .negSucc 55446050, .ofNat 97636913, .negSucc 151383859, .ofNat 208478289, .negSucc 256622599, .ofNat 283634764, .negSucc 282384690, .ofNat 253765746, .negSucc 206057506, .ofNat 151197723, .negSucc 100167142, .ofNat 59801343, .negSucc 32077092, .ofNat 15392035, .negSucc 6567861, .ofNat 2472118, .negSucc 811825, .ofNat 229093, .negSucc 54360, .ofNat 10497, .negSucc 1562, .ofNat 162, .negSucc 8]
noncomputable def poly5_33_s61 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 49, .ofNat 612, .negSucc 4869, .ofNat 28230, .negSucc 126598, .ofNat 455137, .negSucc 1339896, .ofNat 3264045, .negSucc 6572666, .ofNat 10724584, .negSucc 13234354, .ofNat 9007268, .ofNat 8875305, .negSucc 46333230, .ofNat 104247583, .negSucc 175493173, .ofNat 245486180, .negSucc 296910217, .ofNat 316578672, .negSucc 300771361, .ofNat 256180710, .negSucc 196273130, .ofNat 135454235, .negSucc 84197692, .ofNat 47072405, .negSucc 23605143, .ofNat 10573479, .negSucc 4205918, .ofNat 1473850, .negSucc 450009, .ofNat 117900, .negSucc 25925, .ofNat 4627, .negSucc 633, .ofNat 60, .negSucc 2]
noncomputable def poly5_33_s62 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 49, .ofNat 614, .negSucc 4924, .ofNat 28971, .negSucc 133106, .ofNat 496983, .negSucc 1549707, .ofNat 4117449, .negSucc 9466022, .ofNat 19063760, .negSucc 33974130, .ofNat 54038502, .negSucc 77282865, .ofNat 100024163, .negSucc 117830926, .ofNat 126981383, .negSucc 125730634, .ofNat 114796854, .negSucc 96918279, .ofNat 75796450, .negSucc 54950303, .ofNat 36911392, .negSucc 22932168, .ofNat 13135294, .negSucc 6904031, .ofNat 3308817, .negSucc 1434064, .ofNat 556185, .negSucc 190438, .ofNat 56555, .negSucc 14216, .ofNat 2920, .negSucc 462, .ofNat 51, .negSucc 2]
noncomputable def poly5_33_s63 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 76, .ofNat 968, .negSucc 7916, .ofNat 47215, .negSucc 218127, .ofNat 809293, .negSucc 2464851, .ofNat 6234995, .negSucc 13117759, .ofNat 22637050, .negSucc 30498441, .ofNat 26521669, .ofNat 4853041, .negSucc 79532954, .ofNat 204848867, .negSucc 371003390, .ofNat 548875561, .negSucc 697653691, .ofNat 779911280, .negSucc 776575208, .ofNat 693788335, .negSucc 558464808, .ofNat 405893951, .negSucc 266519427, .ofNat 157991728, .negSucc 84390563, .ofNat 40488362, .negSucc 17368157, .ofNat 6619562, .negSucc 2222550, .ofNat 649798, .negSucc 162781, .ofNat 34140, .negSucc 5786, .ofNat 748, .negSucc 65, .ofNat 3]
noncomputable def poly5_33_s64 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 76, .ofNat 970, .negSucc 7973, .ofNat 48011, .negSucc 225376, .ofNat 857647, .negSucc 2716508, .ofNat 7298210, .negSucc 16864519, .ofNat 33869582, .negSucc 59577393, .ofNat 92292679, .negSucc 126336363, .ofNat 152982610, .negSucc 163587036, .ofNat 153549676, .negSucc 124815810, .ofNat 85270195, .negSucc 45292743, .ofNat 13489555, .ofNat 6089509, .negSucc 14149271, .ofNat 14323024, .negSucc 10800036, .ofNat 6682304, .negSucc 3500165, .ofNat 1566857, .negSucc 598509, .ofNat 193169, .negSucc 51696, .ofNat 11116, .negSucc 1818, .ofNat 204, .negSucc 11]
noncomputable def poly5_33_s65 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 104, .ofNat 1353, .negSucc 11378, .ofNat 70100, .negSucc 336686, .ofNat 1310581, .negSucc 4243973, .ofNat 11645772, .negSucc 27443777, .ofNat 56073901, .negSucc 99986478, .ofNat 156150119, .negSucc 213644038, .ofNat 254994555, .negSucc 262301593, .ofNat 225874079, .negSucc 150469279, .ofNat 54828712, .ofNat 35859451, .negSucc 100442875, .ofNat 129436217, .negSucc 126249748, .ofNat 102638881, .negSucc 71990560, .ofNat 44203971, .negSucc 23895484, .ofNat 11376762, .negSucc 4754126, .ofNat 1731472, .negSucc 543556, .ofNat 144701, .negSucc 31890, .ofNat 5610, .negSucc 741, .ofNat 66, .negSucc 2]

noncomputable def poly5_33 : ℕ → List ℤ
  | 0 => poly5_33_s0
  | 1 => poly5_33_s1
  | 2 => poly5_33_s2
  | 3 => poly5_33_s3
  | 4 => poly5_33_s4
  | 5 => poly5_33_s5
  | 6 => poly5_33_s6
  | 7 => poly5_33_s7
  | 8 => poly5_33_s8
  | 9 => poly5_33_s9
  | 10 => poly5_33_s10
  | 11 => poly5_33_s11
  | 12 => poly5_33_s12
  | 13 => poly5_33_s13
  | 14 => poly5_33_s14
  | 15 => poly5_33_s15
  | 16 => poly5_33_s16
  | 17 => poly5_33_s17
  | 18 => poly5_33_s18
  | 19 => poly5_33_s19
  | 20 => poly5_33_s20
  | 21 => poly5_33_s21
  | 22 => poly5_33_s22
  | 23 => poly5_33_s23
  | 24 => poly5_33_s24
  | 25 => poly5_33_s25
  | 26 => poly5_33_s26
  | 27 => poly5_33_s27
  | 28 => poly5_33_s28
  | 29 => poly5_33_s29
  | 30 => poly5_33_s30
  | 31 => poly5_33_s31
  | 32 => poly5_33_s32
  | 33 => poly5_33_s33
  | 34 => poly5_33_s34
  | 35 => poly5_33_s35
  | 36 => poly5_33_s36
  | 37 => poly5_33_s37
  | 38 => poly5_33_s38
  | 39 => poly5_33_s39
  | 40 => poly5_33_s40
  | 41 => poly5_33_s41
  | 42 => poly5_33_s42
  | 43 => poly5_33_s43
  | 44 => poly5_33_s44
  | 45 => poly5_33_s45
  | 46 => poly5_33_s46
  | 47 => poly5_33_s47
  | 48 => poly5_33_s48
  | 49 => poly5_33_s49
  | 50 => poly5_33_s50
  | 51 => poly5_33_s51
  | 52 => poly5_33_s52
  | 53 => poly5_33_s53
  | 54 => poly5_33_s54
  | 55 => poly5_33_s55
  | 56 => poly5_33_s56
  | 57 => poly5_33_s57
  | 58 => poly5_33_s58
  | 59 => poly5_33_s59
  | 60 => poly5_33_s60
  | 61 => poly5_33_s61
  | 62 => poly5_33_s62
  | 63 => poly5_33_s63
  | 64 => poly5_33_s64
  | 65 => poly5_33_s65
  | 66 => []
  | 67 => polyD5_33
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_33 : OrbitCert where
  a := 5
  b := 33
  k := 3
  n := 66
  node := node5_33
  win := winIdx5_33
  lose := loseIdx5_33
  dist := dist5_33
  poly := poly5_33
  polyD := polyD5_33

theorem orbit5_33_graph : orbit5_33.checkGraph = true := by
  decide +kernel

theorem orbit5_33_harmonic_part1 :
    (List.range' 0 20).all orbit5_33.harmonicAt = true := by
  decide +kernel

theorem orbit5_33_harmonic_part2 :
    (List.range' 20 20).all orbit5_33.harmonicAt = true := by
  decide +kernel

theorem orbit5_33_harmonic_part3 :
    (List.range' 40 20).all orbit5_33.harmonicAt = true := by
  decide +kernel

theorem orbit5_33_harmonic_part4 :
    (List.range' 60 6).all orbit5_33.harmonicAt = true := by
  decide +kernel

theorem orbit5_33_harmonic : ∀ i < orbit5_33.n, orbit5_33.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_33.n = 66 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 66)) with h | h | h | h
  · exact range'_all_apply orbit5_33_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_33_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit5_33_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit5_33_harmonic_part4 (by omega) (by omega)

theorem orbit5_33_excess :
    zpolyEq (orbit5_33.excessPoly 16 25 7)
      (zpolyShift 7 (zpolyMulOneSub2W polyR5_33)) = true := by
  decide +kernel

theorem polyR5_33_bern : bernCert polyR5_33 bernR5_33 = true := by
  decide +kernel

theorem polyD5_33_bern : bernCert polyD5_33 bernD5_33 = true := by
  decide +kernel

theorem polyR5_33_quarter : homogQuarter polyR5_33 = (33799526653738680, 32) := by
  decide +kernel

theorem polyD5_33_quarter : homogQuarter polyD5_33 = (30159106117482025684, 37) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/33} ⊆ S_{5/33}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_33 :
    CoarseGrid 33 ⊆ ReachableOneSubL ((5 : ℝ) / 33) := by
  have hmem : (5, 33) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 33) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/33`. -/
theorem no_schweinsberg_5_33 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 33) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 33)
    (by omega) (by omega) coarseGrid_subset_5_33

theorem fortune_5_33_mem :
    ((67 : ℝ) / 264) ∈ Set.Ioo ((5 : ℝ) / 33) (1 - ((5 : ℝ) / 33)) := by
  constructor <;> norm_num

theorem stake_5_33_lt_boldStake :
    ((37 : ℝ) / 264) < boldStake ((5 : ℝ) / 33) ((67 : ℝ) / 264) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_33 :
    IsValidStake ((5 : ℝ) / 33) ((67 : ℝ) / 264) ((37 : ℝ) / 264) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_33_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_33 w :=
  zpolyEval_pos_of_bernCert polyR5_33_bern hw

lemma polyD5_33_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_33 w :=
  zpolyEval_pos_of_bernCert polyD5_33_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/33` at
`(67/264, 37/264)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_33_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 33) w Q) :
    bellmanExcess w Q ((67 : ℝ) / 264) ((37 : ℝ) / 264) =
      w ^ 7 * (1 - 2 * w) * zpolyEval polyR5_33 w / zpolyEval polyD5_33 w :=
  orbit5_33.excess_eq orbit5_33_graph orbit5_33_harmonic
    (ix := 16) (ip := 25) (im := 7) (by decide) (by decide) (by decide)
    orbit5_33_excess
    (by rw [show orbit5_33.a = 5 from rfl, show orbit5_33.b = 33 from rfl]; norm_num)
    (by rw [show orbit5_33.node 16 = 67 from rfl, show orbit5_33.M = 264 from rfl]; norm_num)
    (by rw [show orbit5_33.node 25 = 104 from rfl, show orbit5_33.M = 264 from rfl]; norm_num)
    (by rw [show orbit5_33.node 7 = 30 from rfl, show orbit5_33.M = 264 from rfl]; norm_num)
    hw (polyD5_33_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_33_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 33) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((67 : ℝ) / 264) ((37 : ℝ) / 264) =
      4224940831717335 / 120636424469928102736 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_33_eq_rat hw hQ, zpolyEval_quarter polyR5_33_quarter,
    zpolyEval_quarter polyD5_33_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `37/264` strictly beats bold play at `67/264`. -/
theorem bellmanExcess_5_33_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 33) w Q) :
    0 < bellmanExcess w Q ((67 : ℝ) / 264) ((37 : ℝ) / 264) := by
  rw [bellmanExcess_5_33_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_33_pos hw
  have hD_pos := polyD5_33_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/33) w` has strictly positive
one-step Bellman excess at `(67/264, 37/264)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_33_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 33) w) ((67 : ℝ) / 264) ((37 : ℝ) / 264) :=
  bellmanExcess_5_33_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/33` (used in `Sturm50`). -/
theorem witness_5_33 :
    ∃ x s : ℝ, x ∈ DyadicOver 33 ∧ s ∈ DyadicOver 33 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 33) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 33) w) x s :=
  ⟨((67 : ℝ) / 264), ((37 : ℝ) / 264),
    ⟨3, 67, by push_cast; norm_num⟩,
    ⟨3, 37, by push_cast; norm_num⟩,
    by norm_num, stake_5_33_lt_boldStake, fun _ hw => boldValue_5_33_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/33` (used in `Sturm50`). -/
theorem valid_witness_5_33 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 33) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 33) w) x s :=
  ⟨((67 : ℝ) / 264), ⟨by norm_num, by norm_num⟩, ((37 : ℝ) / 264), isValidStake_5_33,
    fun _ hw => boldValue_5_33_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

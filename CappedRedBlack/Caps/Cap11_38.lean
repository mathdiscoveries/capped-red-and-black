module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 11/38`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 35/76` and stake `s = 1/4` (bold stake `11/38`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 38 states `node i / 76`
(`76 = 2^1 · 38`). Each state's bold value is `poly i / D` with `D` of degree
26; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 24. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node11_38 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 12
  | 6 => 13
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 24
  | 13 => 26
  | 14 => 28
  | 15 => 30
  | 16 => 32
  | 17 => 35
  | 18 => 36
  | 19 => 38
  | 20 => 40
  | 21 => 44
  | 22 => 46
  | 23 => 48
  | 24 => 50
  | 25 => 52
  | 26 => 54
  | 27 => 56
  | 28 => 57
  | 29 => 58
  | 30 => 60
  | 31 => 62
  | 32 => 64
  | 33 => 66
  | 34 => 68
  | 35 => 70
  | 36 => 72
  | 37 => 74
  | 38 => 0
  | 39 => 76
  | _ => 0

noncomputable def winIdx11_38 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 8
  | 4 => 10
  | 5 => 12
  | 6 => 13
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 21
  | 12 => 22
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 26
  | 17 => 28
  | 18 => 29
  | 19 => 30
  | 20 => 31
  | 21 => 33
  | 22 => 34
  | 23 => 35
  | 24 => 36
  | 25 => 37
  | 26 => 39
  | 27 => 39
  | 28 => 39
  | 29 => 39
  | 30 => 39
  | 31 => 39
  | 32 => 39
  | 33 => 39
  | 34 => 39
  | 35 => 39
  | 36 => 39
  | 37 => 39
  | _ => 38

noncomputable def loseIdx11_38 : ℕ → ℕ
  | 0 => 38
  | 1 => 38
  | 2 => 38
  | 3 => 38
  | 4 => 38
  | 5 => 38
  | 6 => 38
  | 7 => 38
  | 8 => 38
  | 9 => 38
  | 10 => 38
  | 11 => 38
  | 12 => 0
  | 13 => 1
  | 14 => 2
  | 15 => 3
  | 16 => 4
  | 17 => 6
  | 18 => 7
  | 19 => 8
  | 20 => 9
  | 21 => 11
  | 22 => 12
  | 23 => 13
  | 24 => 14
  | 25 => 15
  | 26 => 16
  | 27 => 18
  | 28 => 19
  | 29 => 20
  | 30 => 21
  | 31 => 23
  | 32 => 25
  | 33 => 27
  | 34 => 30
  | 35 => 32
  | 36 => 34
  | 37 => 36
  | _ => 38

noncomputable def dist11_38 : ℕ → ℕ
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
  | _ => 0

/-- Common denominator `D` (degree 26) of every orbit value. -/
noncomputable def polyD11_38 : List ℤ := [.ofNat 1, .negSucc 5, .ofNat 20, .negSucc 41, .ofNat 55, .negSucc 18, .negSucc 108, .ofNat 331, .negSucc 540, .ofNat 504, .ofNat 47, .negSucc 1183, .ofNat 2641, .negSucc 3984, .ofNat 5003, .negSucc 5835, .ofNat 6637, .negSucc 7176, .ofNat 6964, .negSucc 5778, .ofNat 3978, .negSucc 2221, .ofNat 984, .negSucc 333, .ofNat 82, .negSucc 12, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 24). -/
noncomputable def polyR11_38 : List ℤ := [.ofNat 1, .negSucc 7, .ofNat 28, .negSucc 51, .ofNat 33, .ofNat 100, .negSucc 374, .ofNat 693, .negSucc 757, .ofNat 46, .ofNat 2057, .negSucc 5806, .ofNat 10581, .negSucc 14906, .ofNat 17275, .negSucc 17041, .ofNat 14605, .negSucc 10918, .ofNat 7017, .negSucc 3755, .ofNat 1603, .negSucc 515, .ofNat 116, .negSucc 15, .ofNat 1]

noncomputable def bernR11_38 : List ℕ := [46081, 1769824, 30168016, 312720416, 2246895088, 12015562368, 49977357760, 166495859840, 453382462720, 1023743118336, 1936236037120, 3088306513920, 4171250446336, 4779265794048, 4643026059264, 3814086606848, 2635348836352, 1518959984640, 721510727680, 277551775744, 84298170368, 19453181952, 3204448256, 335544320, 16777216]

noncomputable def bernD11_38 : List ℕ := [11140479, 289652454, 3644670840, 29541609360, 173199228352, 781886801344, 2824890519552, 8381289754240, 20791338698240, 43681161328128, 78440690447360, 121178641866752, 161731439742976, 186930246017024, 187230844633088, 162356789248000, 121563566505984, 78235940421632, 42988381405184, 19976217427968, 7747862003712, 2462679302144, 624963878912, 121785810944, 17112760320, 1543503872, 67108864]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly11_38_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 15, .negSucc 25, .ofNat 22, .ofNat 18, .negSucc 92, .ofNat 170, .negSucc 169, .negSucc 52, .ofNat 677, .negSucc 1709, .ofNat 2773, .negSucc 3234, .ofNat 2755, .negSucc 1655, .ofNat 622, .negSucc 69, .negSucc 64, .ofNat 40, .negSucc 9, .ofNat 1]
noncomputable def poly11_38_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 15, .negSucc 25, .ofNat 22, .ofNat 18, .negSucc 92, .ofNat 170, .negSucc 169, .negSucc 52, .ofNat 677, .negSucc 1709, .ofNat 2773, .negSucc 3234, .ofNat 2755, .negSucc 1655, .ofNat 622, .negSucc 69, .negSucc 64, .ofNat 40, .negSucc 9, .ofNat 1]
noncomputable def poly11_38_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 8, .ofNat 21, .negSucc 23, .ofNat 0, .ofNat 44, .negSucc 49, .negSucc 28, .ofNat 125, .negSucc 43, .negSucc 383, .ofNat 1181, .negSucc 2259, .ofNat 3463, .negSucc 4449, .ofNat 4718, .negSucc 4002, .ofNat 2637, .negSucc 1305, .ofNat 466, .negSucc 111, .ofNat 16, .negSucc 0]
noncomputable def poly11_38_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 15, .negSucc 25, .ofNat 22, .ofNat 18, .negSucc 92, .ofNat 170, .negSucc 169, .negSucc 52, .ofNat 677, .negSucc 1709, .ofNat 2773, .negSucc 3234, .ofNat 2755, .negSucc 1655, .ofNat 622, .negSucc 69, .negSucc 64, .ofNat 40, .negSucc 9, .ofNat 1]
noncomputable def poly11_38_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 5, .ofNat 14, .negSucc 35, .ofNat 72, .negSucc 144, .ofNat 368, .negSucc 887, .ofNat 1631, .negSucc 2101, .ofNat 1658, .negSucc 151, .negSucc 1755, .ofNat 3073, .negSucc 3263, .ofNat 2550, .negSucc 1542, .ofNat 730, .negSucc 264, .ofNat 70, .negSucc 11, .ofNat 1]
noncomputable def poly11_38_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 8, .ofNat 21, .negSucc 23, .ofNat 0, .ofNat 44, .negSucc 49, .negSucc 28, .ofNat 125, .negSucc 43, .negSucc 383, .ofNat 1181, .negSucc 2259, .ofNat 3463, .negSucc 4449, .ofNat 4718, .negSucc 4002, .ofNat 2637, .negSucc 1305, .ofNat 466, .negSucc 111, .ofNat 16, .negSucc 0]
noncomputable def poly11_38_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 6, .ofNat 30, .negSucc 119, .ofNat 229, .negSucc 266, .ofNat 174, .ofNat 40, .negSucc 396, .ofNat 1092, .negSucc 2436, .ofNat 4587, .negSucc 7241, .ofNat 9546, .negSucc 10385, .ofNat 9125, .negSucc 6250, .ofNat 3142, .negSucc 1002, .ofNat 85, .ofNat 92, .negSucc 48, .ofNat 11, .negSucc 0]
noncomputable def poly11_38_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 15, .ofNat 46, .negSucc 77, .ofNat 67, .ofNat 30, .negSucc 174, .ofNat 240, .negSucc 128, .negSucc 38, .negSucc 99, .ofNat 925, .negSucc 2476, .ofNat 4294, .negSucc 5626, .ofNat 5900, .negSucc 5059, .ofNat 3562, .negSucc 2037, .ofNat 927, .negSucc 322, .ofNat 81, .negSucc 12, .ofNat 1]
noncomputable def poly11_38_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 15, .negSucc 25, .ofNat 22, .ofNat 18, .negSucc 92, .ofNat 170, .negSucc 169, .negSucc 52, .ofNat 677, .negSucc 1709, .ofNat 2773, .negSucc 3234, .ofNat 2755, .negSucc 1655, .ofNat 622, .negSucc 69, .negSucc 64, .ofNat 40, .negSucc 9, .ofNat 1]
noncomputable def poly11_38_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 19, .negSucc 52, .ofNat 106, .negSucc 122, .negSucc 13, .ofNat 402, .negSucc 962, .ofNat 1432, .negSucc 1577, .ofNat 1425, .negSucc 1152, .ofNat 800, .negSucc 208, .negSucc 668, .ofNat 1545, .negSucc 1986, .ofNat 1818, .negSucc 1249, .ofNat 651, .negSucc 251, .ofNat 69, .negSucc 11, .ofNat 1]
noncomputable def poly11_38_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 5, .ofNat 14, .negSucc 35, .ofNat 72, .negSucc 144, .ofNat 368, .negSucc 887, .ofNat 1631, .negSucc 2101, .ofNat 1658, .negSucc 151, .negSucc 1755, .ofNat 3073, .negSucc 3263, .ofNat 2550, .negSucc 1542, .ofNat 730, .negSucc 264, .ofNat 70, .negSucc 11, .ofNat 1]
noncomputable def poly11_38_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 27, .negSucc 36, .negSucc 7, .ofNat 167, .negSucc 411, .ofNat 530, .negSucc 163, .negSucc 925, .ofNat 2588, .negSucc 4305, .ofNat 5585, .negSucc 6300, .ofNat 6636, .negSucc 6699, .ofNat 6323, .negSucc 5293, .ofNat 3742, .negSucc 2148, .ofNat 971, .negSucc 332, .ofNat 82, .negSucc 12, .ofNat 1]
noncomputable def poly11_38_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 8, .ofNat 21, .negSucc 23, .ofNat 0, .ofNat 44, .negSucc 49, .negSucc 28, .ofNat 125, .negSucc 43, .negSucc 383, .ofNat 1181, .negSucc 2259, .ofNat 3463, .negSucc 4449, .ofNat 4718, .negSucc 4002, .ofNat 2637, .negSucc 1305, .ofNat 466, .negSucc 111, .ofNat 16, .negSucc 0]
noncomputable def poly11_38_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 6, .ofNat 30, .negSucc 119, .ofNat 229, .negSucc 266, .ofNat 174, .ofNat 40, .negSucc 396, .ofNat 1092, .negSucc 2436, .ofNat 4587, .negSucc 7241, .ofNat 9546, .negSucc 10385, .ofNat 9125, .negSucc 6250, .ofNat 3142, .negSucc 1002, .ofNat 85, .ofNat 92, .negSucc 48, .ofNat 11, .negSucc 0]
noncomputable def poly11_38_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 15, .ofNat 46, .negSucc 77, .ofNat 67, .ofNat 30, .negSucc 174, .ofNat 240, .negSucc 128, .negSucc 38, .negSucc 99, .ofNat 925, .negSucc 2476, .ofNat 4294, .negSucc 5626, .ofNat 5900, .negSucc 5059, .ofNat 3562, .negSucc 2037, .ofNat 927, .negSucc 322, .ofNat 81, .negSucc 12, .ofNat 1]
noncomputable def poly11_38_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 22, .ofNat 69, .negSucc 121, .ofNat 113, .ofNat 33, .negSucc 284, .ofNat 465, .negSucc 378, .ofNat 79, .negSucc 30, .ofNat 935, .negSucc 3096, .ofNat 5759, .negSucc 7236, .ofNat 6213, .negSucc 3095, .negSucc 179, .ofNat 1895, .negSucc 1872, .ofNat 1083, .negSucc 411, .ofNat 102, .negSucc 14, .ofNat 1]
noncomputable def poly11_38_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 15, .negSucc 25, .ofNat 22, .ofNat 18, .negSucc 92, .ofNat 170, .negSucc 169, .negSucc 52, .ofNat 677, .negSucc 1709, .ofNat 2773, .negSucc 3234, .ofNat 2755, .negSucc 1655, .ofNat 622, .negSucc 69, .negSucc 64, .ofNat 40, .negSucc 9, .ofNat 1]
noncomputable def poly11_38_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 18, .negSucc 45, .ofNat 81, .negSucc 59, .negSucc 150, .ofNat 684, .negSucc 1457, .ofNat 1968, .negSucc 1280, .negSucc 1688, .ofNat 7788, .negSucc 17213, .ofNat 29056, .negSucc 40944, .ofNat 49407, .negSucc 51309, .ofNat 45709, .negSucc 34623, .ofNat 21978, .negSucc 11436, .ofNat 4728, .negSucc 1483, .ofNat 330, .negSucc 45, .ofNat 3]
noncomputable def poly11_38_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 19, .negSucc 52, .ofNat 106, .negSucc 122, .negSucc 13, .ofNat 402, .negSucc 962, .ofNat 1432, .negSucc 1577, .ofNat 1425, .negSucc 1152, .ofNat 800, .negSucc 208, .negSucc 668, .ofNat 1545, .negSucc 1986, .ofNat 1818, .negSucc 1249, .ofNat 651, .negSucc 251, .ofNat 69, .negSucc 11, .ofNat 1]
noncomputable def poly11_38_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 2, .ofNat 15, .negSucc 49, .ofNat 58, .ofNat 62, .negSucc 358, .ofNat 664, .negSucc 529, .negSucc 597, .ofNat 3060, .negSucc 6639, .ofNat 10389, .negSucc 12890, .ofNat 13091, .negSucc 11109, .ofNat 8124, .negSucc 5344, .ofNat 3262, .negSucc 1807, .ofNat 848, .negSucc 308, .ofNat 80, .negSucc 12, .ofNat 1]
noncomputable def poly11_38_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 5, .ofNat 14, .negSucc 35, .ofNat 72, .negSucc 144, .ofNat 368, .negSucc 887, .ofNat 1631, .negSucc 2101, .ofNat 1658, .negSucc 151, .negSucc 1755, .ofNat 3073, .negSucc 3263, .ofNat 2550, .negSucc 1542, .ofNat 730, .negSucc 264, .ofNat 70, .negSucc 11, .ofNat 1]
noncomputable def poly11_38_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 27, .negSucc 36, .negSucc 7, .ofNat 167, .negSucc 411, .ofNat 530, .negSucc 163, .negSucc 925, .ofNat 2588, .negSucc 4305, .ofNat 5585, .negSucc 6300, .ofNat 6636, .negSucc 6699, .ofNat 6323, .negSucc 5293, .ofNat 3742, .negSucc 2148, .ofNat 971, .negSucc 332, .ofNat 82, .negSucc 12, .ofNat 1]
noncomputable def poly11_38_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 8, .ofNat 21, .negSucc 24, .ofNat 6, .ofNat 24, .negSucc 8, .negSucc 76, .ofNat 129, .ofNat 67, .negSucc 646, .ofNat 1521, .negSucc 2376, .ofNat 2733, .negSucc 2062, .ofNat 235, .ofNat 2005, .negSucc 3352, .ofNat 3105, .negSucc 1811, .ofNat 580, .ofNat 11, .negSucc 105, .ofNat 50, .negSucc 10, .ofNat 1]
noncomputable def poly11_38_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 5, .ofNat 36, .negSucc 139, .ofNat 270, .negSucc 314, .ofNat 178, .ofNat 151, .negSucc 659, .ofNat 1432, .negSucc 2553, .ofNat 3857, .negSucc 4854, .ofNat 5063, .negSucc 4377, .ofNat 3135, .negSucc 1839, .ofNat 864, .negSucc 310, .ofNat 80, .negSucc 12, .ofNat 1]
noncomputable def poly11_38_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 15, .ofNat 44, .negSucc 66, .ofNat 37, .ofNat 75, .negSucc 198, .ofNat 196, .negSucc 34, .negSucc 59, .negSucc 253, .ofNat 1094, .negSucc 2136, .ofNat 2729, .negSucc 2185, .ofNat 177, .ofNat 2853, .negSucc 5605, .ofNat 6683, .negSucc 5712, .ofNat 3620, .negSucc 1690, .ofNat 565, .negSucc 126, .ofNat 17, .negSucc 0]
noncomputable def poly11_38_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 23, .ofNat 75, .negSucc 141, .ofNat 154, .negSucc 14, .negSucc 280, .ofNat 576, .negSucc 641, .ofNat 419, .negSucc 147, .ofNat 205, .negSucc 709, .ofNat 1276, .negSucc 1228, .ofNat 223, .ofNat 1315, .negSucc 2457, .ofNat 2587, .negSucc 1877, .ofNat 978, .negSucc 361, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly11_38_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 14, .negSucc 21, .ofNat 14, .ofNat 29, .negSucc 112, .ofNat 220, .negSucc 277, .ofNat 164, .ofNat 164, .negSucc 453, .ofNat 254, .ofNat 498, .negSucc 1004, .ofNat 154, .ofNat 2226, .negSucc 4898, .ofNat 6272, .negSucc 5773, .ofNat 4083, .negSucc 2271, .ofNat 995, .negSucc 334, .ofNat 82, .negSucc 12, .ofNat 1]
noncomputable def poly11_38_s27 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 14, .negSucc 17, .negSucc 16, .ofNat 140, .negSucc 337, .ofNat 440, .negSucc 124, .negSucc 860, .ofNat 2442, .negSucc 4193, .ofNat 5644, .negSucc 6562, .ofNat 6956, .negSucc 6844, .ofNat 6177, .negSucc 4962, .ofNat 3432, .negSucc 1973, .ofNat 910, .negSucc 320, .ofNat 81, .negSucc 12, .ofNat 1]
noncomputable def poly11_38_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 16, .negSucc 36, .ofNat 68, .negSucc 83, .negSucc 0, .ofNat 335, .negSucc 961, .ofNat 1527, .negSucc 1146, .negSucc 1251, .ofNat 6299, .negSucc 13684, .ofNat 22032, .negSucc 29115, .ofNat 32619, .negSucc 31377, .ofNat 26198, .negSucc 19247, .ofNat 12585, .negSucc 7291, .ofNat 3640, .negSucc 1490, .ofNat 471, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly11_38_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 16, .negSucc 33, .ofNat 44, .ofNat 1, .negSucc 158, .ofNat 439, .negSucc 757, .ofNat 1017, .negSucc 1208, .ofNat 1335, .negSucc 1091, .negSucc 224, .ofNat 3193, .negSucc 7439, .ofNat 11466, .negSucc 13513, .ofNat 12778, .negSucc 9871, .ofNat 6251, .negSucc 3216, .ofNat 1319, .negSucc 415, .ofNat 95, .negSucc 13, .ofNat 1]
noncomputable def poly11_38_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 8, .negSucc 4, .negSucc 8, .ofNat 10, .ofNat 66, .negSucc 247, .ofNat 401, .negSucc 189, .negSucc 714, .ofNat 2330, .negSucc 4252, .ofNat 5906, .negSucc 6882, .ofNat 7101, .negSucc 6698, .ofNat 5846, .negSucc 4652, .ofNat 3257, .negSucc 1912, .ofNat 898, .negSucc 319, .ofNat 81, .negSucc 12, .ofNat 1]
noncomputable def poly11_38_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 11, .negSucc 29, .ofNat 86, .negSucc 194, .ofNat 301, .negSucc 253, .negSucc 47, .ofNat 477, .negSucc 763, .ofNat 908, .negSucc 1344, .ofNat 2426, .negSucc 3708, .ofNat 4082, .negSucc 2803, .ofNat 336, .ofNat 1989, .negSucc 3074, .ofNat 2803, .negSucc 1830, .ofNat 891, .negSucc 319, .ofNat 81, .negSucc 12, .ofNat 1]
noncomputable def poly11_38_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .negSucc 7, .ofNat 57, .negSucc 161, .ofNat 277, .negSucc 277, .ofNat 65, .ofNat 316, .negSucc 713, .ofNat 1108, .negSucc 1750, .ofNat 2994, .negSucc 4899, .ofNat 6989, .negSucc 8340, .ofNat 8089, .negSucc 6084, .ofNat 3191, .negSucc 733, .negSucc 486, .ofNat 634, .negSucc 355, .ofNat 119, .negSucc 22, .ofNat 2]
noncomputable def poly11_38_s33 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 11, .ofNat 39, .negSucc 73, .ofNat 56, .ofNat 138, .negSucc 586, .ofNat 1109, .negSucc 1105, .negSucc 231, .ofNat 3350, .negSucc 7819, .ofNat 12479, .negSucc 16191, .ofNat 18522, .negSucc 19636, .ofNat 19659, .negSucc 18316, .ofNat 15359, .negSucc 11184, .ofNat 6862, .negSucc 3452, .ofNat 1386, .negSucc 427, .ofNat 96, .negSucc 13, .ofNat 1]
noncomputable def poly11_38_s34 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 10, .ofNat 32, .negSucc 54, .ofNat 51, .ofNat 0, .negSucc 52, .ofNat 17, .ofNat 108, .negSucc 86, .negSucc 477, .ofNat 1861, .negSucc 3941, .ofNat 6174, .negSucc 7785, .ofNat 8148, .negSucc 7162, .ofNat 5368, .negSucc 3534, .ofNat 2131, .negSucc 1191, .ofNat 589, .negSucc 233, .ofNat 67, .negSucc 11, .ofNat 1]
noncomputable def poly11_38_s35 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 8, .ofNat 14, .ofNat 23, .negSucc 163, .ofNat 420, .negSucc 663, .ofNat 674, .negSucc 289, .negSucc 525, .ofNat 1869, .negSucc 4042, .ofNat 7386, .negSucc 11878, .ofNat 16892, .negSucc 21165, .ofNat 23067, .negSucc 21350, .ofNat 16240, .negSucc 9703, .ofNat 4225, .negSucc 1100, .negSucc 5, .ofNat 141, .negSucc 59, .ofNat 12, .negSucc 0]
noncomputable def poly11_38_s36 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 18, .ofNat 63, .negSucc 128, .ofNat 161, .negSucc 69, .negSucc 161, .ofNat 401, .negSucc 449, .ofNat 309, .negSucc 343, .ofNat 1155, .negSucc 3161, .ofNat 6131, .negSucc 8956, .ofNat 10098, .negSucc 8673, .ofNat 5354, .negSucc 1938, .negSucc 112, .ofNat 655, .negSucc 440, .ofNat 161, .negSucc 32, .ofNat 3]
noncomputable def poly11_38_s37 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 27, .ofNat 102, .negSucc 233, .ofNat 345, .negSucc 249, .negSucc 200, .ofNat 894, .negSucc 1391, .ofNat 1263, .negSucc 605, .ofNat 315, .negSucc 1675, .ofNat 5308, .negSucc 10084, .ofNat 13219, .negSucc 12134, .ofNat 6851, .negSucc 328, .negSucc 3952, .ofNat 4746, .negSucc 3317, .ofNat 1586, .negSucc 527, .ofNat 118, .negSucc 15, .ofNat 1]

noncomputable def poly11_38 : ℕ → List ℤ
  | 0 => poly11_38_s0
  | 1 => poly11_38_s1
  | 2 => poly11_38_s2
  | 3 => poly11_38_s3
  | 4 => poly11_38_s4
  | 5 => poly11_38_s5
  | 6 => poly11_38_s6
  | 7 => poly11_38_s7
  | 8 => poly11_38_s8
  | 9 => poly11_38_s9
  | 10 => poly11_38_s10
  | 11 => poly11_38_s11
  | 12 => poly11_38_s12
  | 13 => poly11_38_s13
  | 14 => poly11_38_s14
  | 15 => poly11_38_s15
  | 16 => poly11_38_s16
  | 17 => poly11_38_s17
  | 18 => poly11_38_s18
  | 19 => poly11_38_s19
  | 20 => poly11_38_s20
  | 21 => poly11_38_s21
  | 22 => poly11_38_s22
  | 23 => poly11_38_s23
  | 24 => poly11_38_s24
  | 25 => poly11_38_s25
  | 26 => poly11_38_s26
  | 27 => poly11_38_s27
  | 28 => poly11_38_s28
  | 29 => poly11_38_s29
  | 30 => poly11_38_s30
  | 31 => poly11_38_s31
  | 32 => poly11_38_s32
  | 33 => poly11_38_s33
  | 34 => poly11_38_s34
  | 35 => poly11_38_s35
  | 36 => poly11_38_s36
  | 37 => poly11_38_s37
  | 38 => []
  | 39 => polyD11_38
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit11_38 : OrbitCert where
  a := 11
  b := 38
  k := 1
  n := 38
  node := node11_38
  win := winIdx11_38
  lose := loseIdx11_38
  dist := dist11_38
  poly := poly11_38
  polyD := polyD11_38

theorem orbit11_38_graph : orbit11_38.checkGraph = true := by
  decide +kernel

theorem orbit11_38_harmonic_part1 :
    (List.range' 0 20).all orbit11_38.harmonicAt = true := by
  decide +kernel

theorem orbit11_38_harmonic_part2 :
    (List.range' 20 18).all orbit11_38.harmonicAt = true := by
  decide +kernel

theorem orbit11_38_harmonic : ∀ i < orbit11_38.n, orbit11_38.harmonicAt i = true := by
  intro i hi
  have hn : orbit11_38.n = 38 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 38)) with h | h
  · exact range'_all_apply orbit11_38_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit11_38_harmonic_part2 (by omega) (by omega)

theorem orbit11_38_excess :
    zpolyEq (orbit11_38.excessPoly 17 26 8)
      (zpolyShift 3 (zpolyMulOneSub2W polyR11_38)) = true := by
  decide +kernel

theorem polyR11_38_bern : bernCert polyR11_38 bernR11_38 = true := by
  decide +kernel

theorem polyD11_38_bern : bernCert polyD11_38 bernD11_38 = true := by
  decide +kernel

theorem polyR11_38_quarter : homogQuarter polyR11_38 = (117604227458052, 25) := by
  decide +kernel

theorem polyD11_38_quarter : homogQuarter polyD11_38 = (4993104101950900, 27) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{11/38} ⊆ S_{11/38}`: the cap is obstructed. -/
theorem coarseGrid_subset_11_38 :
    CoarseGrid 38 ⊆ ReachableOneSubL ((11 : ℝ) / 38) := by
  have hmem : (11, 38) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (11, 38) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 11/38`. -/
theorem no_schweinsberg_11_38 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((11 : ℝ) / 38) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 11) (b := 38)
    (by omega) (by omega) coarseGrid_subset_11_38

theorem fortune_11_38_mem :
    ((35 : ℝ) / 76) ∈ Set.Ioo ((11 : ℝ) / 38) (1 - ((11 : ℝ) / 38)) := by
  constructor <;> norm_num

theorem stake_11_38_lt_boldStake :
    ((1 : ℝ) / 4) < boldStake ((11 : ℝ) / 38) ((35 : ℝ) / 76) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_11_38 :
    IsValidStake ((11 : ℝ) / 38) ((35 : ℝ) / 76) ((1 : ℝ) / 4) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR11_38_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR11_38 w :=
  zpolyEval_pos_of_bernCert polyR11_38_bern hw

lemma polyD11_38_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD11_38 w :=
  zpolyEval_pos_of_bernCert polyD11_38_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 11/38` at
`(35/76, 1/4)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_11_38_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 38) w Q) :
    bellmanExcess w Q ((35 : ℝ) / 76) ((1 : ℝ) / 4) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR11_38 w / zpolyEval polyD11_38 w :=
  orbit11_38.excess_eq orbit11_38_graph orbit11_38_harmonic
    (ix := 17) (ip := 26) (im := 8) (by decide) (by decide) (by decide)
    orbit11_38_excess
    (by rw [show orbit11_38.a = 11 from rfl, show orbit11_38.b = 38 from rfl]; norm_num)
    (by rw [show orbit11_38.node 17 = 35 from rfl, show orbit11_38.M = 76 from rfl]; norm_num)
    (by rw [show orbit11_38.node 26 = 54 from rfl, show orbit11_38.M = 76 from rfl]; norm_num)
    (by rw [show orbit11_38.node 8 = 16 from rfl, show orbit11_38.M = 76 from rfl]; norm_num)
    hw (polyD11_38_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_11_38_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((11 : ℝ) / 38) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((35 : ℝ) / 76) ((1 : ℝ) / 4) =
      29401056864513 / 9986208203901800 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_11_38_eq_rat hw hQ, zpolyEval_quarter polyR11_38_quarter,
    zpolyEval_quarter polyD11_38_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1/4` strictly beats bold play at `35/76`. -/
theorem bellmanExcess_11_38_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 38) w Q) :
    0 < bellmanExcess w Q ((35 : ℝ) / 76) ((1 : ℝ) / 4) := by
  rw [bellmanExcess_11_38_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR11_38_pos hw
  have hD_pos := polyD11_38_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (11/38) w` has strictly positive
one-step Bellman excess at `(35/76, 1/4)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_11_38_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((11 : ℝ) / 38) w) ((35 : ℝ) / 76) ((1 : ℝ) / 4) :=
  bellmanExcess_11_38_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 11/38` (used in `Sturm50`). -/
theorem witness_11_38 :
    ∃ x s : ℝ, x ∈ DyadicOver 38 ∧ s ∈ DyadicOver 38 ∧
      0 < s ∧ s < boldStake ((11 : ℝ) / 38) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 38) w) x s :=
  ⟨((35 : ℝ) / 76), ((1 : ℝ) / 4),
    ⟨1, 35, by push_cast; norm_num⟩,
    ⟨1, 19, by push_cast; norm_num⟩,
    by norm_num, stake_11_38_lt_boldStake, fun _ hw => boldValue_11_38_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 11/38` (used in `Sturm50`). -/
theorem valid_witness_11_38 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((11 : ℝ) / 38) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 38) w) x s :=
  ⟨((35 : ℝ) / 76), ⟨by norm_num, by norm_num⟩, ((1 : ℝ) / 4), isValidStake_11_38,
    fun _ hw => boldValue_11_38_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

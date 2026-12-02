module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 13/29`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1843/3712` and stake `s = 1663/3712` (bold stake `13/29`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 59 states `node i / 3712`
(`3712 = 2^7 · 29`). Each state's bold value is `poly i / D` with `D` of degree
28; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 31. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node13_29 : ℕ → ℕ
  | 0 => 64
  | 1 => 128
  | 2 => 179
  | 3 => 180
  | 4 => 256
  | 5 => 352
  | 6 => 358
  | 7 => 360
  | 8 => 384
  | 9 => 416
  | 10 => 432
  | 11 => 512
  | 12 => 640
  | 13 => 704
  | 14 => 716
  | 15 => 720
  | 16 => 768
  | 17 => 832
  | 18 => 864
  | 19 => 896
  | 20 => 1024
  | 21 => 1152
  | 22 => 1280
  | 23 => 1408
  | 24 => 1432
  | 25 => 1440
  | 26 => 1536
  | 27 => 1664
  | 28 => 1728
  | 29 => 1792
  | 30 => 1843
  | 31 => 1920
  | 32 => 2016
  | 33 => 2048
  | 34 => 2064
  | 35 => 2072
  | 36 => 2176
  | 37 => 2304
  | 38 => 2432
  | 39 => 2560
  | 40 => 2688
  | 41 => 2816
  | 42 => 2864
  | 43 => 2880
  | 44 => 2888
  | 45 => 2892
  | 46 => 2944
  | 47 => 3072
  | 48 => 3200
  | 49 => 3300
  | 50 => 3302
  | 51 => 3328
  | 52 => 3392
  | 53 => 3456
  | 54 => 3506
  | 55 => 3507
  | 56 => 3584
  | 57 => 3648
  | 58 => 3680
  | 59 => 0
  | 60 => 3712
  | _ => 0

noncomputable def winIdx13_29 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 11
  | 5 => 13
  | 6 => 14
  | 7 => 15
  | 8 => 16
  | 9 => 17
  | 10 => 18
  | 11 => 20
  | 12 => 22
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 26
  | 17 => 27
  | 18 => 28
  | 19 => 29
  | 20 => 33
  | 21 => 37
  | 22 => 39
  | 23 => 41
  | 24 => 42
  | 25 => 43
  | 26 => 47
  | 27 => 51
  | 28 => 52
  | 29 => 53
  | 30 => 55
  | 31 => 56
  | 32 => 58
  | 33 => 60
  | 34 => 60
  | 35 => 60
  | 36 => 60
  | 37 => 60
  | 38 => 60
  | 39 => 60
  | 40 => 60
  | 41 => 60
  | 42 => 60
  | 43 => 60
  | 44 => 60
  | 45 => 60
  | 46 => 60
  | 47 => 60
  | 48 => 60
  | 49 => 60
  | 50 => 60
  | 51 => 60
  | 52 => 60
  | 53 => 60
  | 54 => 60
  | 55 => 60
  | 56 => 60
  | 57 => 60
  | 58 => 60
  | _ => 59

noncomputable def loseIdx13_29 : ℕ → ℕ
  | 0 => 59
  | 1 => 59
  | 2 => 59
  | 3 => 59
  | 4 => 59
  | 5 => 59
  | 6 => 59
  | 7 => 59
  | 8 => 59
  | 9 => 59
  | 10 => 59
  | 11 => 59
  | 12 => 59
  | 13 => 59
  | 14 => 59
  | 15 => 59
  | 16 => 59
  | 17 => 59
  | 18 => 59
  | 19 => 59
  | 20 => 59
  | 21 => 59
  | 22 => 59
  | 23 => 59
  | 24 => 59
  | 25 => 59
  | 26 => 59
  | 27 => 59
  | 28 => 0
  | 29 => 1
  | 30 => 2
  | 31 => 4
  | 32 => 5
  | 33 => 8
  | 34 => 9
  | 35 => 10
  | 36 => 12
  | 37 => 19
  | 38 => 21
  | 39 => 23
  | 40 => 27
  | 41 => 31
  | 42 => 32
  | 43 => 33
  | 44 => 34
  | 45 => 35
  | 46 => 36
  | 47 => 38
  | 48 => 40
  | 49 => 44
  | 50 => 45
  | 51 => 46
  | 52 => 47
  | 53 => 48
  | 54 => 49
  | 55 => 50
  | 56 => 53
  | 57 => 56
  | 58 => 57
  | _ => 59

noncomputable def dist13_29 : ℕ → ℕ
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
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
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
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | _ => 0

/-- Common denominator `D` (degree 28) of every orbit value. -/
noncomputable def polyD13_29 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 9, .negSucc 35, .ofNat 84, .negSucc 126, .ofNat 131, .negSucc 93, .ofNat 46, .negSucc 14, .ofNat 16, .negSucc 91, .ofNat 377, .negSucc 1078, .ofNat 2288, .negSucc 3717, .ofNat 4719, .negSucc 4718, .ofNat 3718, .negSucc 2287, .ofNat 1079, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 31). -/
noncomputable def polyR13_29 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 19, .negSucc 19, .negSucc 11, .ofNat 60, .negSucc 93, .ofNat 192, .negSucc 558, .ofNat 1284, .negSucc 2058, .ofNat 2347, .negSucc 2035, .ofNat 1809, .negSucc 2605, .ofNat 4656, .negSucc 7046, .ofNat 8199, .negSucc 6771, .ofNat 2237, .ofNat 4994, .negSucc 13296, .ofNat 19761, .negSucc 21551, .ofNat 18158, .negSucc 11933, .ofNat 6084, .negSucc 2364, .ofNat 679, .negSucc 135, .ofNat 17, .negSucc 0]

noncomputable def bernR13_29 : List ℕ := [15750505, 579032266, 10320826920, 118769320440, 991261073200, 6389851126400, 33080740944256, 141205718793984, 506288110341632, 1545669797308928, 4058935327640576, 9238319685849088, 18328842650652672, 31831076656283648, 48529346184167424, 65069702071484416, 76793344241958912, 79757555410927616, 72818069281701888, 58317834960240640, 40836566000599040, 24889369355616256, 13123625641050112, 5938599077871616, 2282005580480512, 734270360387584, 194103799185408, 41044318093312, 6673842307072, 783294660608, 59055800320, 2147483648]

noncomputable def bernD13_29 : List ℕ := [268402685, 7515275180, 101456182200, 879286345080, 5495534960496, 26378545720704, 101117708534016, 317798589423744, 834222466177792, 1853833188322304, 3522300093429760, 5763803565950976, 8165461684490240, 10049908134969344, 10767891604668416, 10050165177614336, 8165868674875392, 5764216350048256, 3522616973590528, 1854026543529984, 834317949337600, 317836949979136, 101130218504192, 26381828227072, 5496215961600, 879394553856, 101468602368, 7516192768, 268435456]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly13_29_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .negSucc 2, .ofNat 15, .negSucc 48, .ofNat 89, .negSucc 53, .negSucc 124, .ofNat 394, .negSucc 562, .ofNat 440, .negSucc 65, .negSucc 220, .ofNat 131, .ofNat 209, .negSucc 428, .ofNat 376, .negSucc 196, .ofNat 64, .negSucc 11, .ofNat 1]
noncomputable def poly13_29_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .negSucc 2, .ofNat 15, .negSucc 48, .ofNat 89, .negSucc 53, .negSucc 124, .ofNat 394, .negSucc 562, .ofNat 440, .negSucc 65, .negSucc 220, .ofNat 131, .ofNat 209, .negSucc 428, .ofNat 376, .negSucc 196, .ofNat 64, .negSucc 11, .ofNat 1]
noncomputable def poly13_29_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 6, .negSucc 17, .ofNat 12, .ofNat 53, .negSucc 177, .ofNat 276, .negSucc 234, .negSucc 8, .ofNat 445, .negSucc 909, .ofNat 1072, .negSucc 688, .negSucc 88, .ofNat 858, .negSucc 1380, .ofNat 1615, .negSucc 1134, .negSucc 1592, .ofNat 9096, .negSucc 22738, .ofNat 39479, .negSucc 51741, .ofNat 52700, .negSucc 42184, .ofNat 26573, .negSucc 13075, .ofNat 4940, .negSucc 1387, .ofNat 274, .negSucc 33, .ofNat 2]
noncomputable def poly13_29_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 3, .negSucc 1, .ofNat 27, .negSucc 99, .ofNat 222, .negSucc 269, .ofNat 60, .ofNat 425, .negSucc 910, .ofNat 988, .negSucc 489, .negSucc 246, .ofNat 729, .negSucc 1000, .ofNat 1650, .negSucc 2912, .ofNat 4146, .negSucc 4457, .ofNat 3642, .negSucc 2274, .ofNat 1078, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .negSucc 2, .ofNat 15, .negSucc 48, .ofNat 89, .negSucc 53, .negSucc 124, .ofNat 394, .negSucc 562, .ofNat 440, .negSucc 65, .negSucc 220, .ofNat 131, .ofNat 209, .negSucc 428, .ofNat 376, .negSucc 196, .ofNat 64, .negSucc 11, .ofNat 1]
noncomputable def poly13_29_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 6, .negSucc 6, .ofNat 40, .negSucc 70, .ofNat 85, .negSucc 89, .ofNat 82, .negSucc 49, .ofNat 2, .ofNat 48, .negSucc 30, .negSucc 237, .ofNat 922, .negSucc 1927, .ofNat 2914, .negSucc 3542, .ofNat 3662, .negSucc 3277, .ofNat 2508, .negSucc 1585, .ofNat 794, .negSucc 298, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 6, .negSucc 17, .ofNat 12, .ofNat 53, .negSucc 177, .ofNat 276, .negSucc 234, .negSucc 8, .ofNat 445, .negSucc 909, .ofNat 1072, .negSucc 688, .negSucc 88, .ofNat 858, .negSucc 1380, .ofNat 1615, .negSucc 1134, .negSucc 1592, .ofNat 9096, .negSucc 22738, .ofNat 39479, .negSucc 51741, .ofNat 52700, .negSucc 42184, .ofNat 26573, .negSucc 13075, .ofNat 4940, .negSucc 1387, .ofNat 274, .negSucc 33, .ofNat 2]
noncomputable def poly13_29_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 3, .negSucc 1, .ofNat 27, .negSucc 99, .ofNat 222, .negSucc 269, .ofNat 60, .ofNat 425, .negSucc 910, .ofNat 988, .negSucc 489, .negSucc 246, .ofNat 729, .negSucc 1000, .ofNat 1650, .negSucc 2912, .ofNat 4146, .negSucc 4457, .ofNat 3642, .negSucc 2274, .ofNat 1078, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 4, .negSucc 8, .negSucc 3, .ofNat 69, .negSucc 186, .ofNat 301, .negSucc 307, .ofNat 147, .ofNat 65, .negSucc 63, .negSucc 309, .ofNat 978, .negSucc 1738, .ofNat 2355, .negSucc 2560, .ofNat 2222, .negSucc 1507, .ofNat 781, .negSucc 297, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 20, .ofNat 71, .negSucc 125, .ofNat 140, .negSucc 104, .ofNat 55, .negSucc 21, .ofNat 22, .negSucc 89, .ofNat 309, .negSucc 833, .ofNat 1832, .negSucc 3192, .ofNat 4322, .negSucc 4519, .ofNat 3654, .negSucc 2275, .ofNat 1078, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 6, .negSucc 11, .ofNat 3, .ofNat 82, .negSucc 289, .ofNat 568, .negSucc 736, .ofNat 604, .negSucc 239, .ofNat 55, .negSucc 403, .ofNat 1233, .negSucc 2289, .ofNat 3514, .negSucc 4991, .ofNat 6565, .negSucc 7602, .ofNat 7360, .negSucc 5719, .ofNat 3457, .negSucc 1574, .ofNat 520, .negSucc 116, .ofNat 16, .negSucc 0]
noncomputable def poly13_29_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .negSucc 2, .ofNat 15, .negSucc 48, .ofNat 89, .negSucc 53, .negSucc 124, .ofNat 394, .negSucc 562, .ofNat 440, .negSucc 65, .negSucc 220, .ofNat 131, .ofNat 209, .negSucc 428, .ofNat 376, .negSucc 196, .ofNat 64, .negSucc 11, .ofNat 1]
noncomputable def poly13_29_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 10, .ofNat 0, .ofNat 46, .negSucc 101, .ofNat 120, .negSucc 90, .ofNat 45, .negSucc 0, .negSucc 41, .ofNat 92, .negSucc 93, .negSucc 190, .ofNat 1068, .negSucc 2472, .ofNat 3763, .negSucc 4168, .ofNat 3487, .negSucc 2220, .ofNat 1067, .negSucc 375, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 6, .negSucc 6, .ofNat 40, .negSucc 70, .ofNat 85, .negSucc 89, .ofNat 82, .negSucc 49, .ofNat 2, .ofNat 48, .negSucc 30, .negSucc 237, .ofNat 922, .negSucc 1927, .ofNat 2914, .negSucc 3542, .ofNat 3662, .negSucc 3277, .ofNat 2508, .negSucc 1585, .ofNat 794, .negSucc 298, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 6, .negSucc 17, .ofNat 12, .ofNat 53, .negSucc 177, .ofNat 276, .negSucc 234, .negSucc 8, .ofNat 445, .negSucc 909, .ofNat 1072, .negSucc 688, .negSucc 88, .ofNat 858, .negSucc 1380, .ofNat 1615, .negSucc 1134, .negSucc 1592, .ofNat 9096, .negSucc 22738, .ofNat 39479, .negSucc 51741, .ofNat 52700, .negSucc 42184, .ofNat 26573, .negSucc 13075, .ofNat 4940, .negSucc 1387, .ofNat 274, .negSucc 33, .ofNat 2]
noncomputable def poly13_29_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 3, .negSucc 1, .ofNat 27, .negSucc 99, .ofNat 222, .negSucc 269, .ofNat 60, .ofNat 425, .negSucc 910, .ofNat 988, .negSucc 489, .negSucc 246, .ofNat 729, .negSucc 1000, .ofNat 1650, .negSucc 2912, .ofNat 4146, .negSucc 4457, .ofNat 3642, .negSucc 2274, .ofNat 1078, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 4, .negSucc 8, .negSucc 3, .ofNat 69, .negSucc 186, .ofNat 301, .negSucc 307, .ofNat 147, .ofNat 65, .negSucc 63, .negSucc 309, .ofNat 978, .negSucc 1738, .ofNat 2355, .negSucc 2560, .ofNat 2222, .negSucc 1507, .ofNat 781, .negSucc 297, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 20, .ofNat 71, .negSucc 125, .ofNat 140, .negSucc 104, .ofNat 55, .negSucc 21, .ofNat 22, .negSucc 89, .ofNat 309, .negSucc 833, .ofNat 1832, .negSucc 3192, .ofNat 4322, .negSucc 4519, .ofNat 3654, .negSucc 2275, .ofNat 1078, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 6, .negSucc 11, .ofNat 3, .ofNat 82, .negSucc 289, .ofNat 568, .negSucc 736, .ofNat 604, .negSucc 239, .ofNat 55, .negSucc 403, .ofNat 1233, .negSucc 2289, .ofNat 3514, .negSucc 4991, .ofNat 6565, .negSucc 7602, .ofNat 7360, .negSucc 5719, .ofNat 3457, .negSucc 1574, .ofNat 520, .negSucc 116, .ofNat 16, .negSucc 0]
noncomputable def poly13_29_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 10, .ofNat 21, .negSucc 20, .ofNat 15, .negSucc 5, .ofNat 5, .negSucc 36, .ofNat 101, .negSucc 179, .ofNat 252, .negSucc 233, .ofNat 10, .ofNat 381, .negSucc 628, .ofNat 373, .ofNat 385, .negSucc 1176, .ofNat 1486, .negSucc 1219, .ofNat 703, .negSucc 284, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .negSucc 2, .ofNat 15, .negSucc 48, .ofNat 89, .negSucc 53, .negSucc 124, .ofNat 394, .negSucc 562, .ofNat 440, .negSucc 65, .negSucc 220, .ofNat 131, .ofNat 209, .negSucc 428, .ofNat 376, .negSucc 196, .ofNat 64, .negSucc 11, .ofNat 1]
noncomputable def poly13_29_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 10, .ofNat 31, .negSucc 32, .ofNat 0, .ofNat 63, .negSucc 115, .ofNat 89, .ofNat 44, .negSucc 234, .ofNat 417, .negSucc 469, .ofNat 152, .ofNat 748, .negSucc 2088, .ofNat 3290, .negSucc 3705, .ofNat 3157, .negSucc 2055, .ofNat 1012, .negSucc 364, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 10, .ofNat 0, .ofNat 46, .negSucc 101, .ofNat 120, .negSucc 90, .ofNat 45, .negSucc 0, .negSucc 41, .ofNat 92, .negSucc 93, .negSucc 190, .ofNat 1068, .negSucc 2472, .ofNat 3763, .negSucc 4168, .ofNat 3487, .negSucc 2220, .ofNat 1067, .negSucc 375, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 6, .negSucc 6, .ofNat 40, .negSucc 70, .ofNat 85, .negSucc 89, .ofNat 82, .negSucc 49, .ofNat 2, .ofNat 48, .negSucc 30, .negSucc 237, .ofNat 922, .negSucc 1927, .ofNat 2914, .negSucc 3542, .ofNat 3662, .negSucc 3277, .ofNat 2508, .negSucc 1585, .ofNat 794, .negSucc 298, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 6, .negSucc 17, .ofNat 12, .ofNat 53, .negSucc 177, .ofNat 276, .negSucc 234, .negSucc 8, .ofNat 445, .negSucc 909, .ofNat 1072, .negSucc 688, .negSucc 88, .ofNat 858, .negSucc 1380, .ofNat 1615, .negSucc 1134, .negSucc 1592, .ofNat 9096, .negSucc 22738, .ofNat 39479, .negSucc 51741, .ofNat 52700, .negSucc 42184, .ofNat 26573, .negSucc 13075, .ofNat 4940, .negSucc 1387, .ofNat 274, .negSucc 33, .ofNat 2]
noncomputable def poly13_29_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 3, .negSucc 1, .ofNat 27, .negSucc 99, .ofNat 222, .negSucc 269, .ofNat 60, .ofNat 425, .negSucc 910, .ofNat 988, .negSucc 489, .negSucc 246, .ofNat 729, .negSucc 1000, .ofNat 1650, .negSucc 2912, .ofNat 4146, .negSucc 4457, .ofNat 3642, .negSucc 2274, .ofNat 1078, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 4, .negSucc 8, .negSucc 3, .ofNat 69, .negSucc 186, .ofNat 301, .negSucc 307, .ofNat 147, .ofNat 65, .negSucc 63, .negSucc 309, .ofNat 978, .negSucc 1738, .ofNat 2355, .negSucc 2560, .ofNat 2222, .negSucc 1507, .ofNat 781, .negSucc 297, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 20, .ofNat 71, .negSucc 125, .ofNat 140, .negSucc 104, .ofNat 55, .negSucc 21, .ofNat 22, .negSucc 89, .ofNat 309, .negSucc 833, .ofNat 1832, .negSucc 3192, .ofNat 4322, .negSucc 4519, .ofNat 3654, .negSucc 2275, .ofNat 1078, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 6, .negSucc 11, .ofNat 3, .ofNat 82, .negSucc 289, .ofNat 568, .negSucc 736, .ofNat 604, .negSucc 239, .ofNat 55, .negSucc 403, .ofNat 1233, .negSucc 2289, .ofNat 3514, .negSucc 4991, .ofNat 6565, .negSucc 7602, .ofNat 7360, .negSucc 5719, .ofNat 3457, .negSucc 1574, .ofNat 520, .negSucc 116, .ofNat 16, .negSucc 0]
noncomputable def poly13_29_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 10, .ofNat 21, .negSucc 20, .ofNat 15, .negSucc 5, .ofNat 5, .negSucc 36, .ofNat 101, .negSucc 179, .ofNat 252, .negSucc 233, .ofNat 10, .ofNat 381, .negSucc 628, .ofNat 373, .ofNat 385, .negSucc 1176, .ofNat 1486, .negSucc 1219, .ofNat 703, .negSucc 284, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 4, .ofNat 3, .negSucc 8, .negSucc 3, .ofNat 62, .negSucc 197, .ofNat 451, .negSucc 738, .ofNat 601, .ofNat 668, .negSucc 3220, .ofNat 6004, .negSucc 7225, .ofNat 5824, .negSucc 2477, .negSucc 1271, .ofNat 4881, .negSucc 8553, .ofNat 10541, .negSucc 6797, .negSucc 3691, .ofNat 13754, .negSucc 12176, .negSucc 4598, .ofNat 26910, .negSucc 40277, .ofNat 38396, .negSucc 26441, .ofNat 13612, .negSucc 5240, .ofNat 1475, .negSucc 287, .ofNat 35, .negSucc 1]
noncomputable def poly13_29_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 2, .negSucc 9, .ofNat 30, .negSucc 39, .ofNat 36, .negSucc 17, .negSucc 19, .ofNat 57, .negSucc 71, .ofNat 70, .negSucc 6, .negSucc 229, .ofNat 676, .negSucc 1159, .ofNat 1377, .negSucc 1086, .ofNat 287, .ofNat 727, .negSucc 1483, .ofNat 1649, .negSucc 1274, .ofNat 714, .negSucc 285, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 6, .negSucc 11, .ofNat 0, .ofNat 53, .negSucc 123, .ofNat 143, .negSucc 55, .negSucc 148, .ofNat 423, .negSucc 617, .ofNat 548, .negSucc 186, .negSucc 260, .ofNat 581, .negSucc 707, .ofNat 530, .ofNat 474, .negSucc 3406, .ofNat 9407, .negSucc 18050, .ofNat 26147, .negSucc 29312, .ofNat 25675, .negSucc 17588, .ofNat 9361, .negSucc 3806, .ofNat 1147, .negSucc 241, .ofNat 32, .negSucc 1]
noncomputable def poly13_29_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .negSucc 2, .ofNat 15, .negSucc 48, .ofNat 89, .negSucc 53, .negSucc 124, .ofNat 394, .negSucc 562, .ofNat 440, .negSucc 65, .negSucc 220, .ofNat 131, .ofNat 209, .negSucc 428, .ofNat 376, .negSucc 196, .ofNat 64, .negSucc 11, .ofNat 1]
noncomputable def poly13_29_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 4, .ofNat 5, .negSucc 30, .ofNat 60, .negSucc 34, .negSucc 65, .ofNat 172, .negSucc 198, .ofNat 145, .negSucc 60, .negSucc 47, .ofNat 265, .negSucc 679, .ofNat 1145, .negSucc 1051, .negSucc 305, .ofNat 2796, .negSucc 5123, .ofNat 5886, .negSucc 4850, .ofNat 2977, .negSucc 1362, .ofNat 455, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly13_29_s35 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .negSucc 0, .ofNat 17, .negSucc 53, .ofNat 99, .negSucc 47, .negSucc 240, .ofNat 764, .negSucc 1258, .ofNat 1326, .negSucc 827, .ofNat 203, .negSucc 81, .ofNat 558, .negSucc 1234, .ofNat 2086, .negSucc 3786, .ofNat 6838, .negSucc 10449, .ofNat 12675, .negSucc 12000, .ofNat 8800, .negSucc 4939, .ofNat 2081, .negSucc 635, .ofNat 133, .negSucc 16, .ofNat 1]
noncomputable def poly13_29_s36 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 14, .ofNat 20, .ofNat 10, .negSucc 63, .ofNat 95, .negSucc 79, .ofNat 42, .ofNat 0, .negSucc 55, .ofNat 150, .negSucc 277, .ofNat 280, .ofNat 180, .negSucc 1252, .ofNat 2518, .negSucc 3212, .ofNat 2937, .negSucc 1989, .ofNat 1000, .negSucc 363, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 10, .ofNat 31, .negSucc 32, .ofNat 0, .ofNat 63, .negSucc 115, .ofNat 89, .ofNat 44, .negSucc 234, .ofNat 417, .negSucc 469, .ofNat 152, .ofNat 748, .negSucc 2088, .ofNat 3290, .negSucc 3705, .ofNat 3157, .negSucc 2055, .ofNat 1012, .negSucc 364, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 5, .negSucc 8, .ofNat 51, .negSucc 99, .ofNat 117, .negSucc 63, .negSucc 47, .ofNat 111, .ofNat 1, .negSucc 293, .ofNat 668, .negSucc 978, .ofNat 999, .negSucc 482, .negSucc 548, .ofNat 1661, .negSucc 2276, .ofNat 2144, .negSucc 1494, .ofNat 780, .negSucc 297, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 3, .negSucc 10, .ofNat 0, .ofNat 46, .negSucc 101, .ofNat 120, .negSucc 90, .ofNat 45, .negSucc 0, .negSucc 41, .ofNat 92, .negSucc 93, .negSucc 190, .ofNat 1068, .negSucc 2472, .ofNat 3763, .negSucc 4168, .ofNat 3487, .negSucc 2220, .ofNat 1067, .negSucc 375, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 5, .negSucc 3, .ofNat 4, .negSucc 14, .ofNat 56, .negSucc 112, .ofNat 139, .negSucc 113, .ofNat 66, .negSucc 30, .ofNat 29, .negSucc 95, .ofNat 307, .negSucc 765, .ofNat 1587, .negSucc 2736, .ofNat 3797, .negSucc 4122, .ofNat 3455, .negSucc 2211, .ofNat 1066, .negSucc 375, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 6, .negSucc 6, .ofNat 40, .negSucc 70, .ofNat 85, .negSucc 89, .ofNat 82, .negSucc 49, .ofNat 2, .ofNat 48, .negSucc 30, .negSucc 237, .ofNat 922, .negSucc 1927, .ofNat 2914, .negSucc 3542, .ofNat 3662, .negSucc 3277, .ofNat 2508, .negSucc 1585, .ofNat 794, .negSucc 298, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s42 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 6, .negSucc 17, .ofNat 12, .ofNat 53, .negSucc 177, .ofNat 276, .negSucc 234, .negSucc 8, .ofNat 445, .negSucc 909, .ofNat 1072, .negSucc 688, .negSucc 88, .ofNat 858, .negSucc 1380, .ofNat 1615, .negSucc 1134, .negSucc 1592, .ofNat 9096, .negSucc 22738, .ofNat 39479, .negSucc 51741, .ofNat 52700, .negSucc 42184, .ofNat 26573, .negSucc 13075, .ofNat 4940, .negSucc 1387, .ofNat 274, .negSucc 33, .ofNat 2]
noncomputable def poly13_29_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 3, .negSucc 1, .ofNat 27, .negSucc 99, .ofNat 222, .negSucc 269, .ofNat 60, .ofNat 425, .negSucc 910, .ofNat 988, .negSucc 489, .negSucc 246, .ofNat 729, .negSucc 1000, .ofNat 1650, .negSucc 2912, .ofNat 4146, .negSucc 4457, .ofNat 3642, .negSucc 2274, .ofNat 1078, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s44 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 3, .negSucc 8, .ofNat 9, .ofNat 10, .negSucc 71, .ofNat 175, .negSucc 221, .ofNat 100, .ofNat 144, .negSucc 324, .ofNat 329, .negSucc 189, .negSucc 78, .ofNat 690, .negSucc 2023, .ofNat 4113, .negSucc 5914, .ofNat 5465, .negSucc 1616, .negSucc 4201, .ofNat 8722, .negSucc 9657, .ofNat 7451, .negSucc 4247, .ofNat 1804, .negSucc 558, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_29_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 3, .negSucc 7, .ofNat 3, .ofNat 27, .negSucc 106, .ofNat 237, .negSucc 273, .negSucc 61, .ofNat 911, .negSucc 1976, .ofNat 2570, .negSucc 2137, .ofNat 939, .ofNat 92, .negSucc 438, .ofNat 495, .negSucc 396, .negSucc 1153, .ofNat 5906, .negSucc 13569, .ofNat 20837, .negSucc 23596, .ofNat 20424, .negSucc 13647, .ofNat 7007, .negSucc 2715, .ofNat 769, .negSucc 149, .ofNat 18, .negSucc 0]
noncomputable def poly13_29_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 17, .ofNat 44, .negSucc 45, .ofNat 10, .ofNat 32, .negSucc 43, .ofNat 28, .ofNat 4, .negSucc 70, .ofNat 222, .negSucc 519, .ofNat 935, .negSucc 1178, .ofNat 855, .ofNat 53, .negSucc 1011, .ofNat 1431, .negSucc 1208, .ofNat 702, .negSucc 284, .ofNat 78, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s47 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 4, .negSucc 8, .negSucc 3, .ofNat 69, .negSucc 186, .ofNat 301, .negSucc 307, .ofNat 147, .ofNat 65, .negSucc 63, .negSucc 309, .ofNat 978, .negSucc 1738, .ofNat 2355, .negSucc 2560, .ofNat 2222, .negSucc 1507, .ofNat 781, .negSucc 297, .ofNat 79, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s48 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 8, .ofNat 7, .negSucc 9, .ofNat 35, .negSucc 84, .ofNat 125, .negSucc 121, .ofNat 86, .negSucc 50, .ofNat 45, .negSucc 108, .ofNat 311, .negSucc 695, .ofNat 1274, .negSucc 2035, .ofNat 2816, .negSucc 3200, .ofNat 2859, .negSucc 1948, .ofNat 990, .negSucc 362, .ofNat 91, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s49 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 3, .negSucc 11, .ofNat 17, .ofNat 10, .negSucc 117, .ofNat 331, .negSucc 523, .ofNat 453, .negSucc 49, .negSucc 422, .ofNat 639, .negSucc 502, .ofNat 19, .ofNat 1146, .negSucc 3792, .ofNat 8425, .negSucc 13745, .ofNat 16099, .negSucc 11800, .ofNat 1133, .ofNat 10636, .negSucc 17300, .ofNat 16732, .negSucc 11606, .ofNat 6038, .negSucc 2361, .ofNat 679, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly13_29_s50 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 3, .negSucc 10, .ofNat 10, .ofNat 33, .negSucc 169, .ofNat 428, .negSucc 637, .ofNat 343, .ofNat 879, .negSucc 2841, .ofNat 4532, .negSucc 4691, .ofNat 2985, .negSucc 469, .negSucc 1609, .ofNat 3222, .negSucc 4609, .ofNat 3962, .ofNat 2341, .negSucc 15757, .ofNat 32119, .negSucc 43354, .ofNat 43644, .negSucc 33979, .ofNat 20641, .negSucc 9721, .ofNat 3485, .negSucc 918, .ofNat 168, .negSucc 18, .ofNat 1]
noncomputable def poly13_29_s51 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 1, .ofNat 3, .negSucc 20, .ofNat 71, .negSucc 125, .ofNat 140, .negSucc 104, .ofNat 55, .negSucc 21, .ofNat 22, .negSucc 89, .ofNat 309, .negSucc 833, .ofNat 1832, .negSucc 3192, .ofNat 4322, .negSucc 4519, .ofNat 3654, .negSucc 2275, .ofNat 1078, .negSucc 376, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s52 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 6, .negSucc 12, .ofNat 4, .ofNat 82, .negSucc 291, .ofNat 572, .negSucc 735, .ofNat 586, .negSucc 175, .negSucc 82, .negSucc 260, .ofNat 1304, .negSucc 2808, .ofNat 4471, .negSucc 5994, .ofNat 7071, .negSucc 7447, .ofNat 7008, .negSucc 5797, .ofNat 4095, .negSucc 2379, .ofNat 1093, .negSucc 377, .ofNat 92, .negSucc 13, .ofNat 1]
noncomputable def poly13_29_s53 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 0, .negSucc 10, .ofNat 20, .negSucc 19, .ofNat 15, .negSucc 7, .ofNat 9, .negSucc 35, .ofNat 83, .negSucc 115, .ofNat 114, .negSucc 90, .ofNat 81, .negSucc 137, .ofNat 328, .negSucc 629, .ofNat 891, .negSucc 1021, .ofNat 1134, .negSucc 1297, .ofNat 1341, .negSucc 1089, .ofNat 651, .negSucc 273, .ofNat 77, .negSucc 12, .ofNat 1]
noncomputable def poly13_29_s54 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 4, .ofNat 2, .negSucc 14, .ofNat 28, .ofNat 2, .negSucc 163, .ofNat 533, .negSucc 981, .ofNat 1108, .negSucc 596, .negSucc 326, .ofNat 1047, .negSucc 1125, .ofNat 430, .ofNat 1504, .negSucc 6017, .ofNat 14506, .negSucc 25888, .ofNat 34564, .negSucc 32618, .ofNat 16652, .ofNat 7215, .negSucc 26857, .ofNat 33656, .negSucc 28246, .ofNat 17631, .negSucc 8398, .ofNat 3041, .negSucc 814, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly13_29_s55 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 4, .ofNat 2, .negSucc 13, .ofNat 20, .ofNat 32, .negSucc 238, .ofNat 682, .negSucc 1192, .ofNat 1112, .ofNat 442, .negSucc 3674, .ofNat 7359, .negSucc 9207, .ofNat 7585, .negSucc 3077, .negSucc 2218, .ofNat 7120, .negSucc 11549, .ofNat 13291, .negSucc 6339, .negSucc 14380, .ofNat 45589, .negSucc 74394, .ofNat 86622, .negSucc 77531, .ofNat 54607, .negSucc 30361, .ofNat 13207, .negSucc 4403, .ofNat 1087, .negSucc 186, .ofNat 20, .negSucc 0]
noncomputable def poly13_29_s56 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 2, .negSucc 10, .ofNat 31, .negSucc 39, .ofNat 34, .negSucc 13, .negSucc 18, .ofNat 39, .negSucc 7, .negSucc 67, .ofNat 136, .negSucc 158, .ofNat 157, .negSucc 202, .ofNat 374, .negSucc 580, .ofNat 442, .ofNat 375, .negSucc 1561, .ofNat 2287, .negSucc 2079, .ofNat 1287, .negSucc 546, .ofNat 154, .negSucc 25, .ofNat 2]
noncomputable def poly13_29_s57 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 6, .negSucc 7, .ofNat 42, .negSucc 70, .ofNat 73, .negSucc 38, .negSucc 40, .ofNat 142, .negSucc 173, .ofNat 71, .ofNat 110, .negSucc 248, .ofNat 301, .negSucc 343, .ofNat 485, .negSucc 577, .negSucc 55, .ofNat 2221, .negSucc 5654, .ofNat 8568, .negSucc 9085, .ofNat 7085, .negSucc 4121, .ofNat 1780, .negSucc 556, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly13_29_s58 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 11, .negSucc 0, .ofNat 50, .negSucc 112, .ofNat 143, .negSucc 102, .negSucc 37, .ofNat 267, .negSucc 442, .ofNat 376, .negSucc 54, .negSucc 312, .ofNat 535, .negSucc 628, .ofNat 737, .negSucc 685, .negSucc 556, .ofNat 4565, .negSucc 11593, .ofNat 18942, .negSucc 22372, .ofNat 19889, .negSucc 13494, .ofNat 6981, .negSucc 2713, .ofNat 769, .negSucc 149, .ofNat 18, .negSucc 0]

noncomputable def poly13_29 : ℕ → List ℤ
  | 0 => poly13_29_s0
  | 1 => poly13_29_s1
  | 2 => poly13_29_s2
  | 3 => poly13_29_s3
  | 4 => poly13_29_s4
  | 5 => poly13_29_s5
  | 6 => poly13_29_s6
  | 7 => poly13_29_s7
  | 8 => poly13_29_s8
  | 9 => poly13_29_s9
  | 10 => poly13_29_s10
  | 11 => poly13_29_s11
  | 12 => poly13_29_s12
  | 13 => poly13_29_s13
  | 14 => poly13_29_s14
  | 15 => poly13_29_s15
  | 16 => poly13_29_s16
  | 17 => poly13_29_s17
  | 18 => poly13_29_s18
  | 19 => poly13_29_s19
  | 20 => poly13_29_s20
  | 21 => poly13_29_s21
  | 22 => poly13_29_s22
  | 23 => poly13_29_s23
  | 24 => poly13_29_s24
  | 25 => poly13_29_s25
  | 26 => poly13_29_s26
  | 27 => poly13_29_s27
  | 28 => poly13_29_s28
  | 29 => poly13_29_s29
  | 30 => poly13_29_s30
  | 31 => poly13_29_s31
  | 32 => poly13_29_s32
  | 33 => poly13_29_s33
  | 34 => poly13_29_s34
  | 35 => poly13_29_s35
  | 36 => poly13_29_s36
  | 37 => poly13_29_s37
  | 38 => poly13_29_s38
  | 39 => poly13_29_s39
  | 40 => poly13_29_s40
  | 41 => poly13_29_s41
  | 42 => poly13_29_s42
  | 43 => poly13_29_s43
  | 44 => poly13_29_s44
  | 45 => poly13_29_s45
  | 46 => poly13_29_s46
  | 47 => poly13_29_s47
  | 48 => poly13_29_s48
  | 49 => poly13_29_s49
  | 50 => poly13_29_s50
  | 51 => poly13_29_s51
  | 52 => poly13_29_s52
  | 53 => poly13_29_s53
  | 54 => poly13_29_s54
  | 55 => poly13_29_s55
  | 56 => poly13_29_s56
  | 57 => poly13_29_s57
  | 58 => poly13_29_s58
  | 59 => []
  | 60 => polyD13_29
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit13_29 : OrbitCert where
  a := 13
  b := 29
  k := 7
  n := 59
  node := node13_29
  win := winIdx13_29
  lose := loseIdx13_29
  dist := dist13_29
  poly := poly13_29
  polyD := polyD13_29

theorem orbit13_29_graph : orbit13_29.checkGraph = true := by
  decide +kernel

theorem orbit13_29_harmonic_part1 :
    (List.range' 0 20).all orbit13_29.harmonicAt = true := by
  decide +kernel

theorem orbit13_29_harmonic_part2 :
    (List.range' 20 20).all orbit13_29.harmonicAt = true := by
  decide +kernel

theorem orbit13_29_harmonic_part3 :
    (List.range' 40 19).all orbit13_29.harmonicAt = true := by
  decide +kernel

theorem orbit13_29_harmonic : ∀ i < orbit13_29.n, orbit13_29.harmonicAt i = true := by
  intro i hi
  have hn : orbit13_29.n = 59 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 59)) with h | h | h
  · exact range'_all_apply orbit13_29_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit13_29_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit13_29_harmonic_part3 (by omega) (by omega)

theorem orbit13_29_excess :
    zpolyEq (orbit13_29.excessPoly 30 54 3)
      (zpolyShift 5 (zpolyMulOneSub2W polyR13_29)) = true := by
  decide +kernel

theorem polyR13_29_bern : bernCert polyR13_29 bernR13_29 = true := by
  decide +kernel

theorem polyD13_29_bern : bernCert polyD13_29 bernD13_29 = true := by
  decide +kernel

theorem polyR13_29_quarter : homogQuarter polyR13_29 = (2220095536435843596, 32) := by
  decide +kernel

theorem polyD13_29_quarter : homogQuarter polyD13_29 = (288208980689221924, 29) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{13/29} ⊆ S_{13/29}`: the cap is obstructed. -/
theorem coarseGrid_subset_13_29 :
    CoarseGrid 29 ⊆ ReachableOneSubL ((13 : ℝ) / 29) := by
  have hmem : (13, 29) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (13, 29) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 13/29`. -/
theorem no_schweinsberg_13_29 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((13 : ℝ) / 29) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 13) (b := 29)
    (by omega) (by omega) coarseGrid_subset_13_29

theorem fortune_13_29_mem :
    ((1843 : ℝ) / 3712) ∈ Set.Ioo ((13 : ℝ) / 29) (1 - ((13 : ℝ) / 29)) := by
  constructor <;> norm_num

theorem stake_13_29_lt_boldStake :
    ((1663 : ℝ) / 3712) < boldStake ((13 : ℝ) / 29) ((1843 : ℝ) / 3712) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_13_29 :
    IsValidStake ((13 : ℝ) / 29) ((1843 : ℝ) / 3712) ((1663 : ℝ) / 3712) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR13_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR13_29 w :=
  zpolyEval_pos_of_bernCert polyR13_29_bern hw

lemma polyD13_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD13_29 w :=
  zpolyEval_pos_of_bernCert polyD13_29_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 13/29` at
`(1843/3712, 1663/3712)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_13_29_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 29) w Q) :
    bellmanExcess w Q ((1843 : ℝ) / 3712) ((1663 : ℝ) / 3712) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR13_29 w / zpolyEval polyD13_29 w :=
  orbit13_29.excess_eq orbit13_29_graph orbit13_29_harmonic
    (ix := 30) (ip := 54) (im := 3) (by decide) (by decide) (by decide)
    orbit13_29_excess
    (by rw [show orbit13_29.a = 13 from rfl, show orbit13_29.b = 29 from rfl]; norm_num)
    (by rw [show orbit13_29.node 30 = 1843 from rfl, show orbit13_29.M = 3712 from rfl]; norm_num)
    (by rw [show orbit13_29.node 54 = 3506 from rfl, show orbit13_29.M = 3712 from rfl]; norm_num)
    (by rw [show orbit13_29.node 3 = 180 from rfl, show orbit13_29.M = 3712 from rfl]; norm_num)
    hw (polyD13_29_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_13_29_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((13 : ℝ) / 29) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1843 : ℝ) / 3712) ((1663 : ℝ) / 3712) =
      32648463771115347 / 555531287013201412096 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_13_29_eq_rat hw hQ, zpolyEval_quarter polyR13_29_quarter,
    zpolyEval_quarter polyD13_29_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1663/3712` strictly beats bold play at `1843/3712`. -/
theorem bellmanExcess_13_29_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 29) w Q) :
    0 < bellmanExcess w Q ((1843 : ℝ) / 3712) ((1663 : ℝ) / 3712) := by
  rw [bellmanExcess_13_29_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR13_29_pos hw
  have hD_pos := polyD13_29_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (13/29) w` has strictly positive
one-step Bellman excess at `(1843/3712, 1663/3712)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_13_29_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((13 : ℝ) / 29) w) ((1843 : ℝ) / 3712) ((1663 : ℝ) / 3712) :=
  bellmanExcess_13_29_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 13/29` (used in `Sturm50`). -/
theorem witness_13_29 :
    ∃ x s : ℝ, x ∈ DyadicOver 29 ∧ s ∈ DyadicOver 29 ∧
      0 < s ∧ s < boldStake ((13 : ℝ) / 29) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 29) w) x s :=
  ⟨((1843 : ℝ) / 3712), ((1663 : ℝ) / 3712),
    ⟨7, 1843, by push_cast; norm_num⟩,
    ⟨7, 1663, by push_cast; norm_num⟩,
    by norm_num, stake_13_29_lt_boldStake, fun _ hw => boldValue_13_29_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 13/29` (used in `Sturm50`). -/
theorem valid_witness_13_29 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((13 : ℝ) / 29) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 29) w) x s :=
  ⟨((1843 : ℝ) / 3712), ⟨by norm_num, by norm_num⟩, ((1663 : ℝ) / 3712), isValidStake_13_29,
    fun _ hw => boldValue_13_29_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

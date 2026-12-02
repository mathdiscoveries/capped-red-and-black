module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 16/43`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 63/172` (bold stake `16/43`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 45 states `node i / 172`
(`172 = 2^2 · 43`). Each state's bold value is `poly i / D` with `D` of degree
38; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 34. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node16_43 : ℕ → ℕ
  | 0 => 4
  | 1 => 8
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 22
  | 6 => 23
  | 7 => 24
  | 8 => 28
  | 9 => 32
  | 10 => 40
  | 11 => 44
  | 12 => 46
  | 13 => 48
  | 14 => 52
  | 15 => 56
  | 16 => 60
  | 17 => 64
  | 18 => 68
  | 19 => 76
  | 20 => 80
  | 21 => 84
  | 22 => 86
  | 23 => 88
  | 24 => 92
  | 25 => 96
  | 26 => 104
  | 27 => 108
  | 28 => 112
  | 29 => 116
  | 30 => 120
  | 31 => 124
  | 32 => 126
  | 33 => 128
  | 34 => 132
  | 35 => 140
  | 36 => 144
  | 37 => 148
  | 38 => 149
  | 39 => 150
  | 40 => 152
  | 41 => 156
  | 42 => 160
  | 43 => 164
  | 44 => 168
  | 45 => 0
  | 46 => 172
  | _ => 0

noncomputable def winIdx16_43 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 7
  | 3 => 9
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 15
  | 9 => 17
  | 10 => 20
  | 11 => 23
  | 12 => 24
  | 13 => 25
  | 14 => 26
  | 15 => 28
  | 16 => 30
  | 17 => 33
  | 18 => 34
  | 19 => 35
  | 20 => 36
  | 21 => 37
  | 22 => 39
  | 23 => 40
  | 24 => 41
  | 25 => 42
  | 26 => 44
  | 27 => 46
  | 28 => 46
  | 29 => 46
  | 30 => 46
  | 31 => 46
  | 32 => 46
  | 33 => 46
  | 34 => 46
  | 35 => 46
  | 36 => 46
  | 37 => 46
  | 38 => 46
  | 39 => 46
  | 40 => 46
  | 41 => 46
  | 42 => 46
  | 43 => 46
  | 44 => 46
  | _ => 45

noncomputable def loseIdx16_43 : ℕ → ℕ
  | 0 => 45
  | 1 => 45
  | 2 => 45
  | 3 => 45
  | 4 => 45
  | 5 => 45
  | 6 => 45
  | 7 => 45
  | 8 => 45
  | 9 => 45
  | 10 => 45
  | 11 => 45
  | 12 => 45
  | 13 => 45
  | 14 => 45
  | 15 => 45
  | 16 => 45
  | 17 => 45
  | 18 => 0
  | 19 => 2
  | 20 => 3
  | 21 => 4
  | 22 => 5
  | 23 => 7
  | 24 => 8
  | 25 => 9
  | 26 => 10
  | 27 => 11
  | 28 => 14
  | 29 => 16
  | 30 => 18
  | 31 => 19
  | 32 => 20
  | 33 => 21
  | 34 => 24
  | 35 => 27
  | 36 => 29
  | 37 => 31
  | 38 => 32
  | 39 => 33
  | 40 => 34
  | 41 => 35
  | 42 => 37
  | 43 => 41
  | 44 => 43
  | _ => 45

noncomputable def dist16_43 : ℕ → ℕ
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
  | 18 => 2
  | 19 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 38) of every orbit value. -/
noncomputable def polyD16_43 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 4, .negSucc 7, .ofNat 11, .negSucc 5, .negSucc 18, .ofNat 66, .negSucc 119, .ofNat 155, .negSucc 117, .negSucc 102, .ofNat 641, .negSucc 1525, .ofNat 2626, .negSucc 3718, .ofNat 4532, .negSucc 4729, .ofNat 4112, .negSucc 2997, .ofNat 2468, .negSucc 4459, .ofNat 11785, .negSucc 27157, .ofNat 50390, .negSucc 75581, .ofNat 92378, .negSucc 92377, .ofNat 75582, .negSucc 50387, .ofNat 27132, .negSucc 11627, .ofNat 3876, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 34). -/
noncomputable def polyR16_43 : List ℤ := [.ofNat 2, .negSucc 10, .ofNat 20, .ofNat 6, .negSucc 101, .ofNat 269, .negSucc 515, .ofNat 905, .negSucc 1473, .ofNat 2164, .negSucc 2932, .ofNat 3821, .negSucc 4669, .ofNat 4987, .negSucc 4695, .ofNat 5125, .negSucc 8425, .ofNat 15332, .negSucc 23670, .ofNat 28892, .negSucc 25006, .ofNat 5902, .ofNat 30161, .negSucc 74491, .ofNat 108936, .negSucc 117539, .ofNat 98836, .negSucc 65891, .ofNat 34884, .negSucc 14534, .ofNat 4674, .negSucc 1120, .ofNat 189, .negSucc 19, .ofNat 1]

noncomputable def bernR16_43 : List ℕ := [554132997, 22165319880, 428934287068, 5349834887864, 48337772562624, 337163642282784, 1889218313929472, 8736969697693184, 34002285166246912, 112978670955878400, 324045161585860608, 809152702345797632, 1770698895486390272, 3413303924387168256, 5818626881682817024, 8797009257906962432, 11819038640106962944, 14127688124403286016, 15030623070652989440, 14228109801344729088, 11970023487111692288, 8932629594710736896, 5896156862780276736, 3429156656645144576, 1748355985002463232, 776328211574292480, 297687350018834432, 97502603931287552, 26888107496308736, 6123213004210176, 1120829697949696, 158479998255104, 16243566313472, 1073741824000, 34359738368]

noncomputable def bernD16_43 : List ℕ := [271351619583, 10311361544154, 190770312019284, 2289486707089848, 20036188067491264, 136274732847010432, 749706252004606208, 3428286571430647296, 13289320724686021120, 44315349334490123264, 128570731063400241152, 327425965167379550208, 737081112776327061504, 1474949154167209771008, 2635305204442746863616, 4218915453258112303104, 6068263386355033702400, 7857737022714432192512, 9172861423124434911232, 9661413744272556949504, 9183755054405287673856, 7876326869201552670720, 6089647316786391023616, 4238539050928608116736, 2650426309942817325056, 1484940142100225196032, 742793342055914405888, 330260639379827458048, 129790757257126871040, 44769064428846972928, 13434170267123318784, 3467606910885167104, 758661661660807168, 137954590065688576, 20288978829705216, 2318835663241216, 193239168581632, 10445360463872, 274877906944]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly16_43_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 4, .ofNat 9, .negSucc 6, .negSucc 8, .ofNat 27, .negSucc 3, .negSucc 88, .ofNat 265, .negSucc 554, .ofNat 975, .negSucc 1472, .ofNat 1907, .negSucc 1948, .ofNat 969, .ofNat 1781, .negSucc 6437, .ofNat 11364, .negSucc 12697, .ofNat 6619, .ofNat 6306, .negSucc 19709, .ofNat 26167, .negSucc 23477, .ofNat 15535, .negSucc 7753, .ofNat 2907, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 4, .ofNat 9, .negSucc 6, .negSucc 8, .ofNat 27, .negSucc 3, .negSucc 88, .ofNat 265, .negSucc 554, .ofNat 975, .negSucc 1472, .ofNat 1907, .negSucc 1948, .ofNat 969, .ofNat 1781, .negSucc 6437, .ofNat 11364, .negSucc 12697, .ofNat 6619, .ofNat 6306, .negSucc 19709, .ofNat 26167, .negSucc 23477, .ofNat 15535, .negSucc 7753, .ofNat 2907, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .ofNat 5, .negSucc 0, .negSucc 13, .ofNat 34, .negSucc 12, .negSucc 116, .ofNat 425, .negSucc 948, .ofNat 1666, .negSucc 2541, .ofNat 3571, .negSucc 4721, .ofNat 5906, .negSucc 6923, .ofNat 7470, .negSucc 7840, .ofNat 10276, .negSucc 18863, .ofNat 36233, .negSucc 59084, .ofNat 77766, .negSucc 82305, .ofNat 70201, .negSucc 48202, .ofNat 26481, .negSucc 11493, .ofNat 3859, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 4, .ofNat 9, .negSucc 6, .negSucc 8, .ofNat 27, .negSucc 3, .negSucc 88, .ofNat 265, .negSucc 554, .ofNat 975, .negSucc 1472, .ofNat 1907, .negSucc 1948, .ofNat 969, .ofNat 1781, .negSucc 6437, .ofNat 11364, .negSucc 12697, .ofNat 6619, .ofNat 6306, .negSucc 19709, .ofNat 26167, .negSucc 23477, .ofNat 15535, .negSucc 7753, .ofNat 2907, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 5, .ofNat 8, .ofNat 1, .negSucc 10, .ofNat 11, .negSucc 30, .ofNat 161, .negSucc 524, .ofNat 1281, .negSucc 2621, .ofNat 4669, .negSucc 7280, .ofNat 10048, .negSucc 12657, .ofNat 15031, .negSucc 16734, .ofNat 17119, .negSucc 17183, .ofNat 20268, .negSucc 28616, .ofNat 39274, .negSucc 45355, .ofNat 42177, .negSucc 31295, .ofNat 18446, .negSucc 8551, .ofNat 3059, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 4, .ofNat 4, .negSucc 3, .negSucc 12, .ofNat 62, .negSucc 118, .ofNat 156, .negSucc 158, .ofNat 58, .ofNat 293, .negSucc 986, .ofNat 1939, .negSucc 2896, .ofNat 3549, .negSucc 3722, .ofNat 3536, .negSucc 3224, .ofNat 3071, .negSucc 4183, .ofNat 9510, .negSucc 22908, .ofNat 45383, .negSucc 71316, .ofNat 89663, .negSucc 91090, .ofNat 75140, .negSucc 50283, .ofNat 27117, .negSucc 11626, .ofNat 3876, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 2, .negSucc 1, .negSucc 8, .ofNat 22, .negSucc 29, .ofNat 58, .negSucc 116, .ofNat 176, .negSucc 209, .ofNat 182, .negSucc 13, .negSucc 283, .ofNat 575, .negSucc 773, .ofNat 849, .negSucc 705, .ofNat 408, .negSucc 304, .ofNat 483, .negSucc 431, .ofNat 327, .negSucc 2942, .ofNat 12700, .negSucc 30613, .ofNat 50259, .negSucc 61085, .ofNat 57136, .negSucc 41835, .ofNat 24073, .negSucc 10811, .ofNat 3723, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .ofNat 5, .negSucc 0, .negSucc 13, .ofNat 34, .negSucc 12, .negSucc 116, .ofNat 425, .negSucc 948, .ofNat 1666, .negSucc 2541, .ofNat 3571, .negSucc 4721, .ofNat 5906, .negSucc 6923, .ofNat 7470, .negSucc 7840, .ofNat 10276, .negSucc 18863, .ofNat 36233, .negSucc 59084, .ofNat 77766, .negSucc 82305, .ofNat 70201, .negSucc 48202, .ofNat 26481, .negSucc 11493, .ofNat 3859, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 22, .negSucc 35, .ofNat 65, .negSucc 108, .ofNat 158, .negSucc 186, .ofNat 150, .negSucc 46, .negSucc 16, .negSucc 22, .ofNat 86, .negSucc 193, .ofNat 617, .negSucc 1353, .ofNat 1597, .negSucc 426, .negSucc 1875, .ofNat 4549, .negSucc 9111, .ofNat 19447, .negSucc 36701, .ofNat 54831, .negSucc 63852, .ofNat 58427, .negSucc 42277, .ofNat 24177, .negSucc 10826, .ofNat 3724, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 4, .ofNat 9, .negSucc 6, .negSucc 8, .ofNat 27, .negSucc 3, .negSucc 88, .ofNat 265, .negSucc 554, .ofNat 975, .negSucc 1472, .ofNat 1907, .negSucc 1948, .ofNat 969, .ofNat 1781, .negSucc 6437, .ofNat 11364, .negSucc 12697, .ofNat 6619, .ofNat 6306, .negSucc 19709, .ofNat 26167, .negSucc 23477, .ofNat 15535, .negSucc 7753, .ofNat 2907, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 5, .ofNat 8, .ofNat 1, .negSucc 10, .ofNat 11, .negSucc 30, .ofNat 161, .negSucc 524, .ofNat 1281, .negSucc 2621, .ofNat 4669, .negSucc 7280, .ofNat 10048, .negSucc 12657, .ofNat 15031, .negSucc 16734, .ofNat 17119, .negSucc 17183, .ofNat 20268, .negSucc 28616, .ofNat 39274, .negSucc 45355, .ofNat 42177, .negSucc 31295, .ofNat 18446, .negSucc 8551, .ofNat 3059, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 4, .ofNat 4, .negSucc 3, .negSucc 12, .ofNat 62, .negSucc 118, .ofNat 156, .negSucc 158, .ofNat 58, .ofNat 293, .negSucc 986, .ofNat 1939, .negSucc 2896, .ofNat 3549, .negSucc 3722, .ofNat 3536, .negSucc 3224, .ofNat 3071, .negSucc 4183, .ofNat 9510, .negSucc 22908, .ofNat 45383, .negSucc 71316, .ofNat 89663, .negSucc 91090, .ofNat 75140, .negSucc 50283, .ofNat 27117, .negSucc 11626, .ofNat 3876, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 2, .negSucc 1, .negSucc 8, .ofNat 22, .negSucc 29, .ofNat 58, .negSucc 116, .ofNat 176, .negSucc 209, .ofNat 182, .negSucc 13, .negSucc 283, .ofNat 575, .negSucc 773, .ofNat 849, .negSucc 705, .ofNat 408, .negSucc 304, .ofNat 483, .negSucc 431, .ofNat 327, .negSucc 2942, .ofNat 12700, .negSucc 30613, .ofNat 50259, .negSucc 61085, .ofNat 57136, .negSucc 41835, .ofNat 24073, .negSucc 10811, .ofNat 3723, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .ofNat 5, .negSucc 0, .negSucc 13, .ofNat 34, .negSucc 12, .negSucc 116, .ofNat 425, .negSucc 948, .ofNat 1666, .negSucc 2541, .ofNat 3571, .negSucc 4721, .ofNat 5906, .negSucc 6923, .ofNat 7470, .negSucc 7840, .ofNat 10276, .negSucc 18863, .ofNat 36233, .negSucc 59084, .ofNat 77766, .negSucc 82305, .ofNat 70201, .negSucc 48202, .ofNat 26481, .negSucc 11493, .ofNat 3859, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 7, .ofNat 10, .negSucc 17, .ofNat 36, .negSucc 66, .ofNat 110, .negSucc 142, .ofNat 127, .negSucc 74, .ofNat 26, .ofNat 106, .negSucc 448, .ofNat 883, .negSucc 1125, .ofNat 1239, .negSucc 1695, .ofNat 2607, .negSucc 3380, .ofNat 4166, .negSucc 7413, .ofNat 16493, .negSucc 31993, .ofNat 49995, .negSucc 64247, .ofNat 69761, .negSucc 64894, .ofNat 51660, .negSucc 34748, .ofNat 19363, .negSucc 8719, .ofNat 3078, .negSucc 816, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 22, .negSucc 35, .ofNat 65, .negSucc 108, .ofNat 158, .negSucc 186, .ofNat 150, .negSucc 46, .negSucc 16, .negSucc 22, .ofNat 86, .negSucc 193, .ofNat 617, .negSucc 1353, .ofNat 1597, .negSucc 426, .negSucc 1875, .ofNat 4549, .negSucc 9111, .ofNat 19447, .negSucc 36701, .ofNat 54831, .negSucc 63852, .ofNat 58427, .negSucc 42277, .ofNat 24177, .negSucc 10826, .ofNat 3724, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 12, .negSucc 9, .negSucc 3, .ofNat 47, .negSucc 119, .ofNat 211, .negSucc 327, .ofNat 451, .negSucc 483, .ofNat 335, .ofNat 14, .negSucc 416, .ofNat 414, .ofNat 575, .negSucc 2818, .ofNat 6171, .negSucc 9716, .ofNat 10791, .negSucc 5246, .negSucc 9727, .ofNat 32552, .negSucc 56805, .ofNat 73739, .negSucc 76620, .ofNat 64890, .negSucc 44742, .ofNat 24871, .negSucc 10963, .ofNat 3741, .negSucc 951, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 4, .ofNat 9, .negSucc 6, .negSucc 8, .ofNat 27, .negSucc 3, .negSucc 88, .ofNat 265, .negSucc 554, .ofNat 975, .negSucc 1472, .ofNat 1907, .negSucc 1948, .ofNat 969, .ofNat 1781, .negSucc 6437, .ofNat 11364, .negSucc 12697, .ofNat 6619, .ofNat 6306, .negSucc 19709, .ofNat 26167, .negSucc 23477, .ofNat 15535, .negSucc 7753, .ofNat 2907, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 4, .ofNat 3, .ofNat 1, .negSucc 13, .ofNat 39, .negSucc 61, .ofNat 83, .negSucc 124, .ofNat 171, .negSucc 194, .ofNat 243, .negSucc 383, .ofNat 725, .negSucc 1486, .ofNat 2807, .negSucc 4543, .ofNat 6357, .negSucc 7471, .ofNat 6317, .negSucc 1397, .negSucc 6665, .ofNat 14101, .negSucc 15546, .ofNat 7802, .ofNat 6763, .negSucc 20724, .ofNat 26910, .negSucc 23800, .ofNat 15623, .negSucc 7767, .ofNat 2908, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 0, .negSucc 0, .negSucc 8, .ofNat 23, .negSucc 29, .ofNat 39, .negSucc 56, .ofNat 103, .negSucc 263, .ofNat 683, .negSucc 1443, .ofNat 2485, .negSucc 3694, .ofNat 5129, .negSucc 7074, .ofNat 9693, .negSucc 12290, .ofNat 13328, .negSucc 12361, .ofNat 12500, .negSucc 19578, .ofNat 37014, .negSucc 60707, .ofNat 79797, .negSucc 83945, .ofNat 71111, .negSucc 48552, .ofNat 26571, .negSucc 11507, .ofNat 3860, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 5, .ofNat 8, .ofNat 1, .negSucc 10, .ofNat 11, .negSucc 30, .ofNat 161, .negSucc 524, .ofNat 1281, .negSucc 2621, .ofNat 4669, .negSucc 7280, .ofNat 10048, .negSucc 12657, .ofNat 15031, .negSucc 16734, .ofNat 17119, .negSucc 17183, .ofNat 20268, .negSucc 28616, .ofNat 39274, .negSucc 45355, .ofNat 42177, .negSucc 31295, .ofNat 18446, .negSucc 8551, .ofNat 3059, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 2, .ofNat 2, .ofNat 3, .negSucc 16, .ofNat 16, .ofNat 31, .negSucc 123, .ofNat 261, .negSucc 448, .ofNat 644, .negSucc 725, .ofNat 540, .ofNat 117, .negSucc 1539, .ofNat 3960, .negSucc 7009, .ofNat 9084, .negSucc 7725, .ofNat 1891, .ofNat 5729, .negSucc 9520, .ofNat 4861, .ofNat 8541, .negSucc 26313, .ofNat 41514, .negSucc 47956, .ofNat 43623, .negSucc 31806, .ofNat 18563, .negSucc 8567, .ofNat 3060, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 4, .ofNat 11, .negSucc 14, .ofNat 1, .ofNat 21, .ofNat 25, .negSucc 199, .ofNat 509, .negSucc 979, .ofNat 1629, .negSucc 2315, .ofNat 2741, .negSucc 2455, .ofNat 708, .ofNat 3539, .negSucc 10958, .ofNat 20331, .negSucc 26710, .ofNat 22615, .negSucc 5099, .negSucc 16781, .ofNat 25243, .negSucc 8510, .negSucc 27296, .ofNat 62109, .negSucc 77714, .ofNat 70148, .negSucc 48891, .ofNat 26843, .negSucc 11592, .ofNat 3874, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 2, .negSucc 4, .ofNat 4, .negSucc 3, .negSucc 12, .ofNat 62, .negSucc 118, .ofNat 156, .negSucc 158, .ofNat 58, .ofNat 293, .negSucc 986, .ofNat 1939, .negSucc 2896, .ofNat 3549, .negSucc 3722, .ofNat 3536, .negSucc 3224, .ofNat 3071, .negSucc 4183, .ofNat 9510, .negSucc 22908, .ofNat 45383, .negSucc 71316, .ofNat 89663, .negSucc 91090, .ofNat 75140, .negSucc 50283, .ofNat 27117, .negSucc 11626, .ofNat 3876, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 2, .negSucc 1, .negSucc 8, .ofNat 22, .negSucc 29, .ofNat 58, .negSucc 116, .ofNat 176, .negSucc 209, .ofNat 182, .negSucc 13, .negSucc 283, .ofNat 575, .negSucc 773, .ofNat 849, .negSucc 705, .ofNat 408, .negSucc 304, .ofNat 483, .negSucc 431, .ofNat 327, .negSucc 2942, .ofNat 12700, .negSucc 30613, .ofNat 50259, .negSucc 61085, .ofNat 57136, .negSucc 41835, .ofNat 24073, .negSucc 10811, .ofNat 3723, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 4, .ofNat 5, .negSucc 0, .negSucc 13, .ofNat 34, .negSucc 12, .negSucc 116, .ofNat 425, .negSucc 948, .ofNat 1666, .negSucc 2541, .ofNat 3571, .negSucc 4721, .ofNat 5906, .negSucc 6923, .ofNat 7470, .negSucc 7840, .ofNat 10276, .negSucc 18863, .ofNat 36233, .negSucc 59084, .ofNat 77766, .negSucc 82305, .ofNat 70201, .negSucc 48202, .ofNat 26481, .negSucc 11493, .ofNat 3859, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 7, .ofNat 10, .negSucc 17, .ofNat 36, .negSucc 66, .ofNat 110, .negSucc 142, .ofNat 127, .negSucc 74, .ofNat 26, .ofNat 106, .negSucc 448, .ofNat 883, .negSucc 1125, .ofNat 1239, .negSucc 1695, .ofNat 2607, .negSucc 3380, .ofNat 4166, .negSucc 7413, .ofNat 16493, .negSucc 31993, .ofNat 49995, .negSucc 64247, .ofNat 69761, .negSucc 64894, .ofNat 51660, .negSucc 34748, .ofNat 19363, .negSucc 8719, .ofNat 3078, .negSucc 816, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s27 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 2, .ofNat 1, .ofNat 3, .negSucc 14, .ofNat 56, .negSucc 114, .ofNat 155, .negSucc 159, .ofNat 99, .ofNat 132, .negSucc 638, .ofNat 1400, .negSucc 2209, .ofNat 2727, .negSucc 2739, .ofNat 2529, .negSucc 2648, .ofNat 3298, .negSucc 4786, .ofNat 9234, .negSucc 20633, .ofNat 41134, .negSucc 66309, .ofNat 85398, .negSucc 88375, .ofNat 73853, .negSucc 49841, .ofNat 27013, .negSucc 11611, .ofNat 3875, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s28 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 22, .negSucc 35, .ofNat 65, .negSucc 108, .ofNat 158, .negSucc 186, .ofNat 150, .negSucc 46, .negSucc 16, .negSucc 22, .ofNat 86, .negSucc 193, .ofNat 617, .negSucc 1353, .ofNat 1597, .negSucc 426, .negSucc 1875, .ofNat 4549, .negSucc 9111, .ofNat 19447, .negSucc 36701, .ofNat 54831, .negSucc 63852, .ofNat 58427, .negSucc 42277, .ofNat 24177, .negSucc 10826, .ofNat 3724, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s29 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .ofNat 0, .negSucc 6, .ofNat 13, .negSucc 10, .ofNat 0, .ofNat 32, .negSucc 100, .ofNat 211, .negSucc 383, .ofNat 661, .negSucc 1037, .ofNat 1460, .negSucc 1846, .ofNat 2195, .negSucc 2887, .ofNat 4693, .negSucc 8123, .ofNat 13102, .negSucc 18885, .ofNat 22976, .negSucc 20497, .ofNat 7304, .ofNat 15122, .negSucc 38967, .ofNat 54963, .negSucc 57981, .ofNat 49133, .negSucc 34050, .ofNat 19226, .negSucc 8702, .ofNat 3077, .negSucc 816, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s30 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 12, .negSucc 9, .negSucc 3, .ofNat 47, .negSucc 119, .ofNat 211, .negSucc 327, .ofNat 451, .negSucc 483, .ofNat 335, .ofNat 14, .negSucc 416, .ofNat 414, .ofNat 575, .negSucc 2818, .ofNat 6171, .negSucc 9716, .ofNat 10791, .negSucc 5246, .negSucc 9727, .ofNat 32552, .negSucc 56805, .ofNat 73739, .negSucc 76620, .ofNat 64890, .negSucc 44742, .ofNat 24871, .negSucc 10963, .ofNat 3741, .negSucc 951, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s31 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 2, .ofNat 1, .negSucc 7, .ofNat 3, .ofNat 26, .negSucc 71, .ofNat 135, .negSucc 215, .ofNat 315, .negSucc 484, .ofNat 844, .negSucc 1485, .ofNat 2403, .negSucc 3553, .ofNat 5105, .negSucc 7671, .ofNat 12038, .negSucc 17871, .ofNat 22621, .negSucc 23221, .ofNat 20402, .negSucc 20293, .ofNat 29435, .negSucc 47331, .ofNat 64923, .negSucc 71364, .ofNat 62679, .negSucc 44081, .ofNat 24736, .negSucc 10946, .ofNat 3740, .negSucc 951, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s32 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 0, .ofNat 4, .negSucc 13, .ofNat 25, .negSucc 12, .negSucc 30, .ofNat 88, .negSucc 161, .ofNat 347, .negSucc 803, .ofNat 1703, .negSucc 3261, .ofNat 5765, .negSucc 9323, .ofNat 13610, .negSucc 18173, .ofNat 22959, .negSucc 27653, .ofNat 30856, .negSucc 31834, .ofNat 32992, .negSucc 37099, .ofNat 40733, .negSucc 34239, .ofNat 11951, .ofNat 18905, .negSucc 42635, .ofNat 48584, .negSucc 38776, .ofNat 23257, .negSucc 10658, .ofNat 3705, .negSucc 949, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 4, .ofNat 9, .negSucc 6, .negSucc 8, .ofNat 27, .negSucc 3, .negSucc 88, .ofNat 265, .negSucc 554, .ofNat 975, .negSucc 1472, .ofNat 1907, .negSucc 1948, .ofNat 969, .ofNat 1781, .negSucc 6437, .ofNat 11364, .negSucc 12697, .ofNat 6619, .ofNat 6306, .negSucc 19709, .ofNat 26167, .negSucc 23477, .ofNat 15535, .negSucc 7753, .ofNat 2907, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 4, .ofNat 3, .ofNat 0, .negSucc 14, .ofNat 42, .negSucc 57, .ofNat 69, .negSucc 108, .ofNat 173, .negSucc 230, .ofNat 274, .negSucc 298, .ofNat 371, .negSucc 666, .ofNat 1277, .negSucc 2095, .ofNat 2977, .negSucc 3615, .ofNat 3399, .negSucc 2209, .ofNat 1553, .negSucc 3700, .ofNat 8515, .negSucc 11514, .ofNat 7076, .ofNat 5291, .negSucc 18966, .ofNat 25844, .negSucc 23389, .ofNat 15521, .negSucc 7752, .ofNat 2907, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s35 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 3, .ofNat 2, .negSucc 3, .ofNat 13, .negSucc 23, .ofNat 52, .negSucc 104, .ofNat 150, .negSucc 159, .ofNat 141, .negSucc 69, .negSucc 129, .ofNat 513, .negSucc 983, .ofNat 1218, .negSucc 934, .ofNat 539, .negSucc 1065, .ofNat 2949, .negSucc 5616, .ofNat 9561, .negSucc 18082, .ofNat 34610, .negSucc 57053, .ofNat 76126, .negSucc 81395, .ofNat 69851, .negSucc 48112, .ofNat 26467, .negSucc 11492, .ofNat 3859, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s36 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .negSucc 0, .negSucc 2, .ofNat 12, .negSucc 12, .ofNat 5, .ofNat 13, .negSucc 66, .ofNat 192, .negSucc 439, .ofNat 927, .negSucc 1801, .ofNat 3139, .negSucc 4832, .ofNat 6668, .negSucc 8801, .ofNat 12113, .negSucc 17546, .ofNat 25338, .negSucc 34985, .ofNat 44330, .negSucc 47933, .ofNat 39587, .negSucc 19339, .negSucc 3699, .ofNat 18349, .negSucc 20566, .ofNat 14737, .negSucc 7601, .ofNat 2889, .negSucc 796, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s37 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 4, .ofNat 3, .negSucc 16, .ofNat 22, .ofNat 17, .negSucc 116, .ofNat 273, .negSucc 470, .ofNat 686, .negSucc 917, .ofNat 1226, .negSucc 1688, .ofNat 2363, .negSucc 3330, .ofNat 4940, .negSucc 8244, .ofNat 14980, .negSucc 25797, .ofNat 37495, .negSucc 43374, .ofNat 39164, .negSucc 28910, .ofNat 22571, .negSucc 26376, .ofNat 36673, .negSucc 43909, .ofNat 41666, .negSucc 31178, .ofNat 18430, .negSucc 8550, .ofNat 3059, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s38 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 3, .ofNat 0, .ofNat 9, .negSucc 25, .ofNat 50, .negSucc 43, .negSucc 36, .ofNat 185, .negSucc 369, .ofNat 664, .negSucc 1268, .ofNat 2404, .negSucc 4323, .ofNat 7501, .negSucc 12462, .ofNat 19215, .negSucc 27251, .ofNat 36403, .negSucc 46500, .ofNat 55512, .negSucc 60222, .ofNat 60367, .negSucc 58306, .ofNat 50675, .negSucc 24582, .negSucc 29390, .ofNat 99332, .negSucc 153918, .ofNat 166802, .negSucc 137748, .ofNat 89166, .negSucc 45543, .ofNat 18240, .negSucc 5623, .ofNat 1291, .negSucc 207, .ofNat 21, .negSucc 0]
noncomputable def poly16_43_s39 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 2, .negSucc 4, .ofNat 18, .negSucc 23, .ofNat 9, .ofNat 30, .negSucc 49, .negSucc 18, .ofNat 234, .negSucc 664, .ofNat 1412, .negSucc 2550, .ofNat 4021, .negSucc 5381, .ofNat 5544, .negSucc 2906, .negSucc 3686, .ofNat 13072, .negSucc 19949, .ofNat 16319, .ofNat 2155, .negSucc 30475, .ofNat 57662, .negSucc 76802, .ofNat 89403, .negSucc 98870, .ofNat 103039, .negSucc 96082, .ofNat 76532, .negSucc 50557, .ofNat 27151, .negSucc 11628, .ofNat 3876, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s40 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 7, .ofNat 7, .ofNat 1, .negSucc 22, .ofNat 68, .negSucc 105, .ofNat 108, .negSucc 111, .ofNat 162, .negSucc 248, .ofNat 387, .negSucc 675, .ofNat 1311, .negSucc 2563, .ofNat 4570, .negSucc 7091, .ofNat 9605, .negSucc 11322, .ofNat 11127, .negSucc 8606, .ofNat 6231, .negSucc 9713, .ofNat 24001, .negSucc 47187, .ofNat 68981, .negSucc 77366, .ofNat 68120, .negSucc 47566, .ofNat 26348, .negSucc 11476, .ofNat 3858, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s41 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 6, .ofNat 10, .negSucc 13, .ofNat 28, .negSucc 42, .ofNat 57, .negSucc 90, .ofNat 135, .negSucc 154, .ofNat 183, .negSucc 313, .ofNat 581, .negSucc 882, .ofNat 1129, .negSucc 1516, .ofNat 2379, .negSucc 3255, .ofNat 2507, .ofNat 1017, .negSucc 6097, .ofNat 10718, .negSucc 15858, .ofNat 25535, .negSucc 41273, .ofNat 57598, .negSucc 65143, .ofNat 58869, .negSucc 42381, .ofNat 24192, .negSucc 10827, .ofNat 3724, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly16_43_s42 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 0, .negSucc 5, .ofNat 8, .ofNat 3, .negSucc 27, .ofNat 50, .negSucc 10, .negSucc 152, .ofNat 456, .negSucc 863, .ofNat 1312, .negSucc 1721, .ofNat 2041, .negSucc 2273, .ofNat 2526, .negSucc 3067, .ofNat 4552, .negSucc 8652, .ofNat 18495, .negSucc 36665, .ofNat 60295, .negSucc 78401, .ofNat 78079, .negSucc 56289, .ofNat 24324, .ofNat 1442, .negSucc 12531, .ofNat 11795, .negSucc 6801, .ofNat 2737, .negSucc 778, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s43 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 6, .negSucc 10, .ofNat 21, .negSucc 31, .ofNat 53, .negSucc 76, .ofNat 81, .negSucc 81, .ofNat 106, .negSucc 134, .ofNat 220, .negSucc 599, .ofNat 1536, .negSucc 2989, .ofNat 4638, .negSucc 6364, .ofNat 8428, .negSucc 10364, .ofNat 9875, .negSucc 4487, .negSucc 4646, .ofNat 12356, .negSucc 14791, .ofNat 14236, .negSucc 16418, .ofNat 23290, .negSucc 30363, .ofNat 31635, .negSucc 25668, .ofNat 16186, .negSucc 7887, .ofNat 2924, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly16_43_s44 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 12, .negSucc 17, .ofNat 36, .negSucc 60, .ofNat 96, .negSucc 135, .ofNat 139, .negSucc 96, .ofNat 68, .negSucc 85, .ofNat 237, .negSucc 922, .ofNat 2777, .negSucc 6051, .ofNat 10254, .negSucc 14721, .ofNat 19325, .negSucc 23522, .ofNat 24352, .negSucc 17360, .ofNat 2309, .ofNat 12543, .negSucc 15362, .ofNat 1870, .ofNat 19735, .negSucc 35872, .ofNat 38724, .negSucc 30378, .ofNat 18278, .negSucc 8532, .ofNat 3058, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]

noncomputable def poly16_43 : ℕ → List ℤ
  | 0 => poly16_43_s0
  | 1 => poly16_43_s1
  | 2 => poly16_43_s2
  | 3 => poly16_43_s3
  | 4 => poly16_43_s4
  | 5 => poly16_43_s5
  | 6 => poly16_43_s6
  | 7 => poly16_43_s7
  | 8 => poly16_43_s8
  | 9 => poly16_43_s9
  | 10 => poly16_43_s10
  | 11 => poly16_43_s11
  | 12 => poly16_43_s12
  | 13 => poly16_43_s13
  | 14 => poly16_43_s14
  | 15 => poly16_43_s15
  | 16 => poly16_43_s16
  | 17 => poly16_43_s17
  | 18 => poly16_43_s18
  | 19 => poly16_43_s19
  | 20 => poly16_43_s20
  | 21 => poly16_43_s21
  | 22 => poly16_43_s22
  | 23 => poly16_43_s23
  | 24 => poly16_43_s24
  | 25 => poly16_43_s25
  | 26 => poly16_43_s26
  | 27 => poly16_43_s27
  | 28 => poly16_43_s28
  | 29 => poly16_43_s29
  | 30 => poly16_43_s30
  | 31 => poly16_43_s31
  | 32 => poly16_43_s32
  | 33 => poly16_43_s33
  | 34 => poly16_43_s34
  | 35 => poly16_43_s35
  | 36 => poly16_43_s36
  | 37 => poly16_43_s37
  | 38 => poly16_43_s38
  | 39 => poly16_43_s39
  | 40 => poly16_43_s40
  | 41 => poly16_43_s41
  | 42 => poly16_43_s42
  | 43 => poly16_43_s43
  | 44 => poly16_43_s44
  | 45 => []
  | 46 => polyD16_43
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit16_43 : OrbitCert where
  a := 16
  b := 43
  k := 2
  n := 45
  node := node16_43
  win := winIdx16_43
  lose := loseIdx16_43
  dist := dist16_43
  poly := poly16_43
  polyD := polyD16_43

theorem orbit16_43_graph : orbit16_43.checkGraph = true := by
  decide +kernel

theorem orbit16_43_harmonic_part1 :
    (List.range' 0 20).all orbit16_43.harmonicAt = true := by
  decide +kernel

theorem orbit16_43_harmonic_part2 :
    (List.range' 20 20).all orbit16_43.harmonicAt = true := by
  decide +kernel

theorem orbit16_43_harmonic_part3 :
    (List.range' 40 5).all orbit16_43.harmonicAt = true := by
  decide +kernel

theorem orbit16_43_harmonic : ∀ i < orbit16_43.n, orbit16_43.harmonicAt i = true := by
  intro i hi
  have hn : orbit16_43.n = 45 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 45)) with h | h | h
  · exact range'_all_apply orbit16_43_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit16_43_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit16_43_harmonic_part3 (by omega) (by omega)

theorem orbit16_43_excess :
    zpolyEq (orbit16_43.excessPoly 22 38 6)
      (zpolyShift 6 (zpolyMulOneSub2W polyR16_43)) = true := by
  decide +kernel

theorem polyR16_43_bern : bernCert polyR16_43 bernR16_43 = true := by
  decide +kernel

theorem polyD16_43_bern : bernCert polyD16_43 bernD16_43 = true := by
  decide +kernel

theorem polyR16_43_quarter : homogQuarter polyR16_43 = (437913774562318050564, 35) := by
  decide +kernel

theorem polyD16_43_quarter : homogQuarter polyD16_43 = (300534137654700497252500, 39) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{16/43} ⊆ S_{16/43}`: the cap is obstructed. -/
theorem coarseGrid_subset_16_43 :
    CoarseGrid 43 ⊆ ReachableOneSubL ((16 : ℝ) / 43) := by
  have hmem : (16, 43) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (16, 43) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 16/43`. -/
theorem no_schweinsberg_16_43 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((16 : ℝ) / 43) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 16) (b := 43)
    (by omega) (by omega) coarseGrid_subset_16_43

theorem fortune_16_43_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((16 : ℝ) / 43) (1 - ((16 : ℝ) / 43)) := by
  constructor <;> norm_num

theorem stake_16_43_lt_boldStake :
    ((63 : ℝ) / 172) < boldStake ((16 : ℝ) / 43) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_16_43 :
    IsValidStake ((16 : ℝ) / 43) ((1 : ℝ) / 2) ((63 : ℝ) / 172) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR16_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR16_43 w :=
  zpolyEval_pos_of_bernCert polyR16_43_bern hw

lemma polyD16_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD16_43 w :=
  zpolyEval_pos_of_bernCert polyD16_43_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 16/43` at
`(1/2, 63/172)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_16_43_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((16 : ℝ) / 43) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((63 : ℝ) / 172) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR16_43 w / zpolyEval polyD16_43 w :=
  orbit16_43.excess_eq orbit16_43_graph orbit16_43_harmonic
    (ix := 22) (ip := 38) (im := 6) (by decide) (by decide) (by decide)
    orbit16_43_excess
    (by rw [show orbit16_43.a = 16 from rfl, show orbit16_43.b = 43 from rfl]; norm_num)
    (by rw [show orbit16_43.node 22 = 86 from rfl, show orbit16_43.M = 172 from rfl]; norm_num)
    (by rw [show orbit16_43.node 38 = 149 from rfl, show orbit16_43.M = 172 from rfl]; norm_num)
    (by rw [show orbit16_43.node 6 = 23 from rfl, show orbit16_43.M = 172 from rfl]; norm_num)
    hw (polyD16_43_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_16_43_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((16 : ℝ) / 43) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((63 : ℝ) / 172) =
      109478443640579512641 / 2404273101237603978020000 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_16_43_eq_rat hw hQ, zpolyEval_quarter polyR16_43_quarter,
    zpolyEval_quarter polyD16_43_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `63/172` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_16_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((16 : ℝ) / 43) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((63 : ℝ) / 172) := by
  rw [bellmanExcess_16_43_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR16_43_pos hw
  have hD_pos := polyD16_43_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (16/43) w` has strictly positive
one-step Bellman excess at `(1/2, 63/172)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_16_43_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((16 : ℝ) / 43) w) ((1 : ℝ) / 2) ((63 : ℝ) / 172) :=
  bellmanExcess_16_43_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 16/43` (used in `Sturm50`). -/
theorem witness_16_43 :
    ∃ x s : ℝ, x ∈ DyadicOver 43 ∧ s ∈ DyadicOver 43 ∧
      0 < s ∧ s < boldStake ((16 : ℝ) / 43) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((16 : ℝ) / 43) w) x s :=
  ⟨((1 : ℝ) / 2), ((63 : ℝ) / 172),
    ⟨2, 86, by push_cast; norm_num⟩,
    ⟨2, 63, by push_cast; norm_num⟩,
    by norm_num, stake_16_43_lt_boldStake, fun _ hw => boldValue_16_43_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 16/43` (used in `Sturm50`). -/
theorem valid_witness_16_43 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((16 : ℝ) / 43) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((16 : ℝ) / 43) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((63 : ℝ) / 172), isValidStake_16_43,
    fun _ hw => boldValue_16_43_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

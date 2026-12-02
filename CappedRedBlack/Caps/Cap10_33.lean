module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 10/33`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 14/33` and stake `s = 3/11` (bold stake `10/33`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 32 states `node i / 33`
(`33 = 2^0 · 33`). Each state's bold value is `poly i / D` with `D` of degree
32; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 27. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node10_33 : ℕ → ℕ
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
  | 32 => 0
  | 33 => 33
  | _ => 0

noncomputable def winIdx10_33 : ℕ → ℕ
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
  | 22 => 33
  | 23 => 33
  | 24 => 33
  | 25 => 33
  | 26 => 33
  | 27 => 33
  | 28 => 33
  | 29 => 33
  | 30 => 33
  | 31 => 33
  | _ => 32

noncomputable def loseIdx10_33 : ℕ → ℕ
  | 0 => 32
  | 1 => 32
  | 2 => 32
  | 3 => 32
  | 4 => 32
  | 5 => 32
  | 6 => 32
  | 7 => 32
  | 8 => 32
  | 9 => 32
  | 10 => 0
  | 11 => 1
  | 12 => 2
  | 13 => 3
  | 14 => 4
  | 15 => 5
  | 16 => 6
  | 17 => 7
  | 18 => 8
  | 19 => 9
  | 20 => 10
  | 21 => 11
  | 22 => 12
  | 23 => 14
  | 24 => 16
  | 25 => 18
  | 26 => 20
  | 27 => 22
  | 28 => 24
  | 29 => 26
  | 30 => 28
  | 31 => 30
  | _ => 32

noncomputable def dist10_33 : ℕ → ℕ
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
  | 10 => 2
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
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | _ => 0

/-- Common denominator `D` (degree 32) of every orbit value. -/
noncomputable def polyD10_33 : List ℤ := [.ofNat 1, .negSucc 3, .ofNat 9, .negSucc 10, .ofNat 8, .negSucc 7, .ofNat 31, .negSucc 77, .ofNat 106, .negSucc 39, .negSucc 159, .ofNat 463, .negSucc 833, .ofNat 1369, .negSucc 2329, .ofNat 3940, .negSucc 6009, .ofNat 7739, .negSucc 8100, .ofNat 6805, .negSucc 5001, .ofNat 4665, .negSucc 6769, .ofNat 10070, .negSucc 12029, .ofNat 11102, .negSucc 7918, .ofNat 4354, .negSucc 1818, .ofNat 560, .negSucc 119, .ofNat 16, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 27). -/
noncomputable def polyR10_33 : List ℤ := [.ofNat 1, .negSucc 5, .ofNat 16, .negSucc 22, .ofNat 15, .negSucc 4, .ofNat 50, .negSucc 181, .ofNat 272, .negSucc 43, .negSucc 612, .ofNat 1367, .negSucc 1749, .ofNat 1865, .negSucc 2476, .ofNat 4108, .negSucc 6269, .ofNat 7923, .negSucc 8471, .ofNat 7974, .negSucc 6664, .ofNat 4799, .negSucc 2832, .ofNat 1303, .negSucc 442, .ofNat 104, .negSucc 14, .ofNat 1]

noncomputable def bernR10_33 : List ℕ := [3850299, 121355194, 1835601208, 17744150568, 123154297232, 653636787680, 2758803091520, 9506752310144, 27247643869696, 65833553876992, 135411585547264, 238808072867840, 362903565983744, 476724923916288, 542216947056640, 534011247394816, 454770311364608, 333885860085760, 210323001835520, 112886991028224, 51130170081280, 19285145550848, 5946906509312, 1460548927488, 274760466432, 37178310656, 3221225472, 134217728]

noncomputable def bernD10_33 : List ℕ := [1259577231, 40306471392, 626634235328, 6304020928320, 46114919272528, 261325740285120, 1193430974879040, 4511349832154880, 14388037753671168, 39264931442537472, 92668809476870144, 190680471482107904, 344193381377130496, 547564632337457152, 770310846061559808, 960462580073988096, 1062767963170275328, 1044000310863855616, 909991067757051904, 702779290370441216, 479723272691253248, 288417895730380800, 151995621652299776, 69769967418998784, 27666051063873536, 9375213997260800, 2676579528343552, 631516958818304, 119869852876800, 17592722915328, 1873679482880, 128849018880, 4294967296]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly10_33_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 5, .negSucc 14, .ofNat 36, .negSucc 42, .ofNat 1, .ofNat 52, .ofNat 36, .negSucc 346, .ofNat 631, .negSucc 422, .negSucc 389, .ofNat 1292, .negSucc 1772, .ofNat 2174, .negSucc 3406, .ofNat 5630, .negSucc 7624, .ofNat 7900, .negSucc 6216, .ofNat 3705, .negSucc 1649, .ofNat 533, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 5, .negSucc 14, .ofNat 36, .negSucc 42, .ofNat 1, .ofNat 52, .ofNat 36, .negSucc 346, .ofNat 631, .negSucc 422, .negSucc 389, .ofNat 1292, .negSucc 1772, .ofNat 2174, .negSucc 3406, .ofNat 5630, .negSucc 7624, .ofNat 7900, .negSucc 6216, .ofNat 3705, .negSucc 1649, .ofNat 533, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 40, .negSucc 63, .ofNat 105, .negSucc 222, .ofNat 472, .negSucc 808, .ofNat 1166, .negSucc 1673, .ofNat 2630, .negSucc 3955, .ofNat 4761, .negSucc 3933, .ofNat 1507, .ofNat 805, .negSucc 886, .negSucc 1788, .ofNat 5569, .negSucc 8035, .ofNat 7950, .negSucc 5891, .ofNat 3351, .negSucc 1454, .ofNat 469, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly10_33_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 5, .negSucc 14, .ofNat 36, .negSucc 42, .ofNat 1, .ofNat 52, .ofNat 36, .negSucc 346, .ofNat 631, .negSucc 422, .negSucc 389, .ofNat 1292, .negSucc 1772, .ofNat 2174, .negSucc 3406, .ofNat 5630, .negSucc 7624, .ofNat 7900, .negSucc 6216, .ofNat 3705, .negSucc 1649, .ofNat 533, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .negSucc 0, .ofNat 20, .negSucc 44, .ofNat 72, .negSucc 122, .ofNat 248, .negSucc 514, .ofNat 1024, .negSucc 1847, .ofNat 2894, .negSucc 3956, .ofNat 5058, .negSucc 6503, .ofNat 8314, .negSucc 9863, .ofNat 10582, .negSucc 10730, .ofNat 10868, .negSucc 10737, .ofNat 9477, .negSucc 6904, .ofNat 3954, .negSucc 1717, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 40, .negSucc 63, .ofNat 105, .negSucc 222, .ofNat 472, .negSucc 808, .ofNat 1166, .negSucc 1673, .ofNat 2630, .negSucc 3955, .ofNat 4761, .negSucc 3933, .ofNat 1507, .ofNat 805, .negSucc 886, .negSucc 1788, .ofNat 5569, .negSucc 8035, .ofNat 7950, .negSucc 5891, .ofNat 3351, .negSucc 1454, .ofNat 469, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly10_33_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 0, .negSucc 20, .ofNat 50, .negSucc 46, .ofNat 18, .negSucc 88, .ofNat 416, .negSucc 938, .ofNat 1311, .negSucc 1200, .ofNat 665, .negSucc 182, .ofNat 368, .negSucc 1527, .ofNat 3192, .negSucc 4047, .ofNat 2853, .ofNat 239, .negSucc 3499, .ofNat 5082, .negSucc 4550, .ofNat 2898, .negSucc 1349, .ofNat 454, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly10_33_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 5, .negSucc 14, .ofNat 36, .negSucc 42, .ofNat 1, .ofNat 52, .ofNat 36, .negSucc 346, .ofNat 631, .negSucc 422, .negSucc 389, .ofNat 1292, .negSucc 1772, .ofNat 2174, .negSucc 3406, .ofNat 5630, .negSucc 7624, .ofNat 7900, .negSucc 6216, .ofNat 3705, .negSucc 1649, .ofNat 533, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 14, .negSucc 11, .negSucc 4, .ofNat 13, .ofNat 57, .negSucc 246, .ofNat 457, .negSucc 458, .ofNat 154, .ofNat 165, .ofNat 74, .negSucc 1227, .ofNat 3020, .negSucc 4590, .ofNat 5046, .negSucc 4232, .ofNat 3144, .negSucc 3223, .ofNat 4887, .negSucc 6866, .ofNat 7408, .negSucc 5996, .ofNat 3639, .negSucc 1637, .ofNat 532, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .negSucc 0, .ofNat 20, .negSucc 44, .ofNat 72, .negSucc 122, .ofNat 248, .negSucc 514, .ofNat 1024, .negSucc 1847, .ofNat 2894, .negSucc 3956, .ofNat 5058, .negSucc 6503, .ofNat 8314, .negSucc 9863, .ofNat 10582, .negSucc 10730, .ofNat 10868, .negSucc 10737, .ofNat 9477, .negSucc 6904, .ofNat 3954, .negSucc 1717, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 10, .ofNat 23, .negSucc 34, .ofNat 63, .negSucc 134, .ofNat 260, .negSucc 422, .ofNat 666, .negSucc 1098, .ofNat 1700, .negSucc 2142, .ofNat 2051, .negSucc 1516, .ofNat 1188, .negSucc 1709, .ofNat 3226, .negSucc 5469, .ofNat 8063, .negSucc 10471, .ofNat 11890, .negSucc 11572, .ofNat 9462, .negSucc 6371, .ofNat 3458, .negSucc 1469, .ofNat 470, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly10_33_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 40, .negSucc 63, .ofNat 105, .negSucc 222, .ofNat 472, .negSucc 808, .ofNat 1166, .negSucc 1673, .ofNat 2630, .negSucc 3955, .ofNat 4761, .negSucc 3933, .ofNat 1507, .ofNat 805, .negSucc 886, .negSucc 1788, .ofNat 5569, .negSucc 8035, .ofNat 7950, .negSucc 5891, .ofNat 3351, .negSucc 1454, .ofNat 469, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly10_33_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .ofNat 1, .negSucc 16, .ofNat 31, .negSucc 24, .ofNat 35, .negSucc 161, .ofNat 458, .negSucc 820, .ofNat 1159, .negSucc 1693, .ofNat 2820, .negSucc 4401, .ofNat 5435, .negSucc 4867, .ofNat 2877, .negSucc 1057, .ofNat 1178, .negSucc 3667, .ofNat 7177, .negSucc 9529, .ofNat 9349, .negSucc 6992, .ofNat 4003, .negSucc 1728, .ofNat 546, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 6, .negSucc 0, .negSucc 20, .ofNat 50, .negSucc 46, .ofNat 18, .negSucc 88, .ofNat 416, .negSucc 938, .ofNat 1311, .negSucc 1200, .ofNat 665, .negSucc 182, .ofNat 368, .negSucc 1527, .ofNat 3192, .negSucc 4047, .ofNat 2853, .ofNat 239, .negSucc 3499, .ofNat 5082, .negSucc 4550, .ofNat 2898, .negSucc 1349, .ofNat 454, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly10_33_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 10, .negSucc 25, .ofNat 52, .negSucc 76, .ofNat 98, .negSucc 140, .ofNat 264, .negSucc 498, .ofNat 732, .negSucc 612, .negSucc 262, .ofNat 1851, .negSucc 3402, .ofNat 4144, .negSucc 4349, .ofNat 5284, .negSucc 7704, .ofNat 10791, .negSucc 12898, .ofNat 13070, .negSucc 11472, .ofNat 8810, .negSucc 5824, .ofNat 3199, .negSucc 1393, .ofNat 457, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly10_33_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 5, .negSucc 14, .ofNat 36, .negSucc 42, .ofNat 1, .ofNat 52, .ofNat 36, .negSucc 346, .ofNat 631, .negSucc 422, .negSucc 389, .ofNat 1292, .negSucc 1772, .ofNat 2174, .negSucc 3406, .ofNat 5630, .negSucc 7624, .ofNat 7900, .negSucc 6216, .ofNat 3705, .negSucc 1649, .ofNat 533, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 8, .ofNat 32, .negSucc 57, .ofNat 74, .negSucc 105, .ofNat 247, .negSucc 582, .ofNat 1072, .negSucc 1542, .ofNat 1900, .negSucc 2359, .ofNat 3418, .negSucc 5392, .ofNat 7829, .negSucc 9443, .ofNat 9130, .negSucc 7329, .ofNat 6086, .negSucc 7107, .ofNat 9795, .negSucc 11679, .ofNat 10907, .negSucc 7854, .ofNat 4342, .negSucc 1817, .ofNat 560, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 14, .negSucc 11, .negSucc 4, .ofNat 13, .ofNat 57, .negSucc 246, .ofNat 457, .negSucc 458, .ofNat 154, .ofNat 165, .ofNat 74, .negSucc 1227, .ofNat 3020, .negSucc 4590, .ofNat 5046, .negSucc 4232, .ofNat 3144, .negSucc 3223, .ofNat 4887, .negSucc 6866, .ofNat 7408, .negSucc 5996, .ofNat 3639, .negSucc 1637, .ofNat 532, .negSucc 117, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 11, .negSucc 17, .ofNat 51, .negSucc 147, .ofNat 310, .negSucc 454, .ofNat 519, .negSucc 664, .ofNat 1289, .negSucc 2570, .ofNat 3938, .negSucc 4221, .ofNat 2707, .negSucc 130, .negSucc 1537, .ofNat 630, .ofNat 2627, .negSucc 5945, .ofNat 6699, .negSucc 4166, .ofNat 138, .ofNat 2807, .negSucc 3472, .ofNat 2521, .negSucc 1257, .ofNat 440, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly10_33_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 3, .negSucc 0, .ofNat 20, .negSucc 44, .ofNat 72, .negSucc 122, .ofNat 248, .negSucc 514, .ofNat 1024, .negSucc 1847, .ofNat 2894, .negSucc 3956, .ofNat 5058, .negSucc 6503, .ofNat 8314, .negSucc 9863, .ofNat 10582, .negSucc 10730, .ofNat 10868, .negSucc 10737, .ofNat 9477, .negSucc 6904, .ofNat 3954, .negSucc 1717, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 10, .ofNat 23, .negSucc 35, .ofNat 66, .negSucc 141, .ofNat 280, .negSucc 473, .ofNat 745, .negSucc 1142, .ofNat 1649, .negSucc 2126, .ofNat 2434, .negSucc 2494, .ofNat 2242, .negSucc 1742, .ofNat 1544, .negSucc 2404, .ofNat 4116, .negSucc 4890, .ofNat 2853, .ofNat 1682, .negSucc 6062, .ofNat 7745, .negSucc 6463, .ofNat 3885, .negSucc 1712, .ofNat 545, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 39, .negSucc 60, .ofNat 98, .negSucc 202, .ofNat 421, .negSucc 729, .ofNat 1122, .negSucc 1724, .ofNat 2646, .negSucc 3572, .ofNat 3783, .negSucc 2879, .ofNat 1474, .negSucc 876, .ofNat 2178, .negSucc 5735, .ofNat 11150, .negSucc 17072, .ofNat 21205, .negSucc 21416, .ofNat 17468, .negSucc 11376, .ofNat 5824, .negSucc 2288, .ofNat 666, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly10_33_s22 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 2, .ofNat 4, .negSucc 25, .ofNat 79, .negSucc 133, .ofNat 166, .negSucc 236, .ofNat 460, .negSucc 815, .ofNat 1146, .negSucc 1483, .ofNat 2184, .negSucc 3281, .ofNat 3827, .negSucc 2563, .negSucc 355, .ofNat 2870, .negSucc 2765, .negSucc 180, .ofNat 4075, .negSucc 6636, .ofNat 6849, .negSucc 5239, .ofNat 3077, .negSucc 1377, .ofNat 456, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly10_33_s23 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 5, .ofNat 2, .negSucc 27, .ofNat 70, .negSucc 97, .ofNat 97, .negSucc 132, .ofNat 365, .negSucc 922, .ofNat 1694, .negSucc 2178, .ofNat 1719, .negSucc 215, .negSucc 1313, .ofNat 1537, .negSucc 754, .ofNat 1533, .negSucc 6183, .ofNat 13494, .negSucc 19024, .ofNat 19199, .negSucc 14472, .ofNat 8253, .negSucc 3532, .ofNat 1105, .negSucc 238, .ofNat 32, .negSucc 1]
noncomputable def poly10_33_s24 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 2, .ofNat 8, .negSucc 19, .ofNat 49, .negSucc 97, .ofNat 163, .negSucc 257, .ofNat 459, .negSucc 869, .ofNat 1495, .negSucc 2151, .ofNat 2609, .negSucc 2890, .ofNat 3448, .negSucc 4870, .ofNat 7212, .negSucc 9533, .ofNat 10473, .negSucc 9654, .ofNat 8414, .negSucc 8528, .ofNat 10133, .negSucc 11404, .ofNat 10557, .negSucc 7659, .ofNat 4278, .negSucc 1805, .ofNat 559, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s25 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 1, .ofNat 1, .ofNat 6, .negSucc 20, .ofNat 61, .negSucc 167, .ofNat 380, .negSucc 658, .ofNat 934, .negSucc 1343, .ofNat 2417, .negSucc 4693, .ofNat 7878, .negSucc 10489, .ofNat 10869, .negSucc 8847, .ofNat 6332, .negSucc 5932, .ofNat 8802, .negSucc 13574, .ofNat 17310, .negSucc 17635, .ofNat 14375, .negSucc 9360, .ofNat 4822, .negSucc 1924, .ofNat 575, .negSucc 120, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s26 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .negSucc 4, .ofNat 23, .negSucc 50, .ofNat 94, .negSucc 176, .ofNat 344, .negSucc 647, .ofNat 1179, .negSucc 2047, .ofNat 3255, .negSucc 4609, .ofNat 5930, .negSucc 7258, .ofNat 8677, .negSucc 9994, .ofNat 11026, .negSucc 12049, .ofNat 13326, .negSucc 14008, .ofNat 12409, .negSucc 7940, .ofNat 2325, .ofNat 1778, .negSucc 3106, .ofNat 2430, .negSucc 1243, .ofNat 439, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly10_33_s27 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 7, .ofNat 17, .negSucc 18, .ofNat 15, .negSucc 37, .ofNat 136, .negSucc 290, .ofNat 406, .negSucc 442, .ofNat 537, .negSucc 812, .ofNat 1128, .negSucc 1260, .ofNat 1338, .negSucc 1525, .ofNat 1099, .ofNat 1348, .negSucc 5892, .ofNat 10031, .negSucc 10637, .ofNat 7250, .negSucc 2513, .negSucc 641, .ofNat 1456, .negSucc 986, .ofNat 398, .negSucc 100, .ofNat 15, .negSucc 0]
noncomputable def poly10_33_s28 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 7, .ofNat 20, .negSucc 38, .ofNat 77, .negSucc 154, .ofNat 292, .negSucc 498, .ofNat 823, .negSucc 1368, .ofNat 2205, .negSucc 3183, .ofNat 3927, .negSucc 4130, .ofNat 4009, .negSucc 4378, .ofNat 6073, .negSucc 9006, .ofNat 11906, .negSucc 13322, .ofNat 13067, .negSucc 12277, .ofNat 11892, .negSucc 11467, .ofNat 9932, .negSucc 7114, .ofNat 4019, .negSucc 1729, .ofNat 546, .negSucc 118, .ofNat 16, .negSucc 0]
noncomputable def poly10_33_s29 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 5, .ofNat 5, .ofNat 17, .negSucc 65, .ofNat 137, .negSucc 239, .ofNat 443, .negSucc 885, .ofNat 1787, .negSucc 3386, .ofNat 5766, .negSucc 8698, .ofNat 11909, .negSucc 15518, .ofNat 19876, .negSucc 24681, .ofNat 28760, .negSucc 31176, .ofNat 32181, .negSucc 32336, .ofNat 31083, .negSucc 27119, .ofNat 20336, .negSucc 12576, .ofNat 6217, .negSucc 2381, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly10_33_s30 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 13, .ofNat 37, .negSucc 69, .ofNat 124, .negSucc 239, .ofNat 478, .negSucc 868, .ofNat 1428, .negSucc 2231, .ofNat 3414, .negSucc 4925, .ofNat 6277, .negSucc 6688, .ofNat 5810, .negSucc 4447, .ofNat 4442, .negSucc 7340, .ofNat 12812, .negSucc 18423, .ofNat 21388, .negSucc 20679, .ofNat 17400, .negSucc 13289, .ofNat 9370, .negSucc 5944, .ofNat 3215, .negSucc 1394, .ofNat 457, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly10_33_s31 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 20, .ofNat 60, .negSucc 117, .ofNat 202, .negSucc 371, .ofNat 749, .negSucc 1424, .ofNat 2403, .negSucc 3699, .ofNat 5486, .negSucc 7876, .ofNat 10369, .negSucc 11596, .ofNat 10169, .negSucc 6317, .ofNat 2880, .negSucc 4043, .ofNat 12052, .negSucc 24430, .ofNat 34810, .negSucc 37402, .ofNat 31310, .negSucc 20619, .ofNat 10630, .negSucc 4212, .ofNat 1241, .negSucc 255, .ofNat 33, .negSucc 1]

noncomputable def poly10_33 : ℕ → List ℤ
  | 0 => poly10_33_s0
  | 1 => poly10_33_s1
  | 2 => poly10_33_s2
  | 3 => poly10_33_s3
  | 4 => poly10_33_s4
  | 5 => poly10_33_s5
  | 6 => poly10_33_s6
  | 7 => poly10_33_s7
  | 8 => poly10_33_s8
  | 9 => poly10_33_s9
  | 10 => poly10_33_s10
  | 11 => poly10_33_s11
  | 12 => poly10_33_s12
  | 13 => poly10_33_s13
  | 14 => poly10_33_s14
  | 15 => poly10_33_s15
  | 16 => poly10_33_s16
  | 17 => poly10_33_s17
  | 18 => poly10_33_s18
  | 19 => poly10_33_s19
  | 20 => poly10_33_s20
  | 21 => poly10_33_s21
  | 22 => poly10_33_s22
  | 23 => poly10_33_s23
  | 24 => poly10_33_s24
  | 25 => poly10_33_s25
  | 26 => poly10_33_s26
  | 27 => poly10_33_s27
  | 28 => poly10_33_s28
  | 29 => poly10_33_s29
  | 30 => poly10_33_s30
  | 31 => poly10_33_s31
  | 32 => []
  | 33 => polyD10_33
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit10_33 : OrbitCert where
  a := 10
  b := 33
  k := 0
  n := 32
  node := node10_33
  win := winIdx10_33
  lose := loseIdx10_33
  dist := dist10_33
  poly := poly10_33
  polyD := polyD10_33

theorem orbit10_33_graph : orbit10_33.checkGraph = true := by
  decide +kernel

theorem orbit10_33_harmonic_part1 :
    (List.range' 0 20).all orbit10_33.harmonicAt = true := by
  decide +kernel

theorem orbit10_33_harmonic_part2 :
    (List.range' 20 12).all orbit10_33.harmonicAt = true := by
  decide +kernel

theorem orbit10_33_harmonic : ∀ i < orbit10_33.n, orbit10_33.harmonicAt i = true := by
  intro i hi
  have hn : orbit10_33.n = 32 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 32)) with h | h
  · exact range'_all_apply orbit10_33_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit10_33_harmonic_part2 (by omega) (by omega)

theorem orbit10_33_excess :
    zpolyEq (orbit10_33.excessPoly 13 22 4)
      (zpolyShift 4 (zpolyMulOneSub2W polyR10_33)) = true := by
  decide +kernel

theorem polyR10_33_bern : bernCert polyR10_33 bernR10_33 = true := by
  decide +kernel

theorem polyD10_33_bern : bernCert polyD10_33 bernD10_33 = true := by
  decide +kernel

theorem polyR10_33_quarter : homogQuarter polyR10_33 = (14344895286241812, 28) := by
  decide +kernel

theorem polyD10_33_quarter : homogQuarter polyD10_33 = (30861948417180960508, 33) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{10/33} ⊆ S_{10/33}`: the cap is obstructed. -/
theorem coarseGrid_subset_10_33 :
    CoarseGrid 33 ⊆ ReachableOneSubL ((10 : ℝ) / 33) := by
  have hmem : (10, 33) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (10, 33) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 10/33`. -/
theorem no_schweinsberg_10_33 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((10 : ℝ) / 33) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 10) (b := 33)
    (by omega) (by omega) coarseGrid_subset_10_33

theorem fortune_10_33_mem :
    ((14 : ℝ) / 33) ∈ Set.Ioo ((10 : ℝ) / 33) (1 - ((10 : ℝ) / 33)) := by
  constructor <;> norm_num

theorem stake_10_33_lt_boldStake :
    ((3 : ℝ) / 11) < boldStake ((10 : ℝ) / 33) ((14 : ℝ) / 33) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_10_33 :
    IsValidStake ((10 : ℝ) / 33) ((14 : ℝ) / 33) ((3 : ℝ) / 11) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR10_33_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR10_33 w :=
  zpolyEval_pos_of_bernCert polyR10_33_bern hw

lemma polyD10_33_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD10_33 w :=
  zpolyEval_pos_of_bernCert polyD10_33_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 10/33` at
`(14/33, 3/11)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_10_33_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 33) w Q) :
    bellmanExcess w Q ((14 : ℝ) / 33) ((3 : ℝ) / 11) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR10_33 w / zpolyEval polyD10_33 w :=
  orbit10_33.excess_eq orbit10_33_graph orbit10_33_harmonic
    (ix := 13) (ip := 22) (im := 4) (by decide) (by decide) (by decide)
    orbit10_33_excess
    (by rw [show orbit10_33.a = 10 from rfl, show orbit10_33.b = 33 from rfl]; norm_num)
    (by rw [show orbit10_33.node 13 = 14 from rfl, show orbit10_33.M = 33 from rfl]; norm_num)
    (by rw [show orbit10_33.node 22 = 23 from rfl, show orbit10_33.M = 33 from rfl]; norm_num)
    (by rw [show orbit10_33.node 4 = 5 from rfl, show orbit10_33.M = 33 from rfl]; norm_num)
    hw (polyD10_33_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_10_33_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((10 : ℝ) / 33) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((14 : ℝ) / 33) ((3 : ℝ) / 11) =
      135329200813602 / 145575228382929059 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_10_33_eq_rat hw hQ, zpolyEval_quarter polyR10_33_quarter,
    zpolyEval_quarter polyD10_33_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `3/11` strictly beats bold play at `14/33`. -/
theorem bellmanExcess_10_33_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 33) w Q) :
    0 < bellmanExcess w Q ((14 : ℝ) / 33) ((3 : ℝ) / 11) := by
  rw [bellmanExcess_10_33_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR10_33_pos hw
  have hD_pos := polyD10_33_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (10/33) w` has strictly positive
one-step Bellman excess at `(14/33, 3/11)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_10_33_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((10 : ℝ) / 33) w) ((14 : ℝ) / 33) ((3 : ℝ) / 11) :=
  bellmanExcess_10_33_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 10/33` (used in `Sturm50`). -/
theorem witness_10_33 :
    ∃ x s : ℝ, x ∈ DyadicOver 33 ∧ s ∈ DyadicOver 33 ∧
      0 < s ∧ s < boldStake ((10 : ℝ) / 33) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 33) w) x s :=
  ⟨((14 : ℝ) / 33), ((3 : ℝ) / 11),
    ⟨0, 14, by push_cast; norm_num⟩,
    ⟨0, 9, by push_cast; norm_num⟩,
    by norm_num, stake_10_33_lt_boldStake, fun _ hw => boldValue_10_33_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 10/33` (used in `Sturm50`). -/
theorem valid_witness_10_33 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((10 : ℝ) / 33) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 33) w) x s :=
  ⟨((14 : ℝ) / 33), ⟨by norm_num, by norm_num⟩, ((3 : ℝ) / 11), isValidStake_10_33,
    fun _ hw => boldValue_10_33_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

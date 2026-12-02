module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 13/46`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 21/46` and stake `s = 6/23` (bold stake `13/46`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 43 states `node i / 46`
(`46 = 2^0 · 46`). Each state's bold value is `poly i / D` with `D` of degree
32; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 28. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node13_46 : ℕ → ℕ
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
  | 22 => 24
  | 23 => 26
  | 24 => 27
  | 25 => 28
  | 26 => 29
  | 27 => 30
  | 28 => 31
  | 29 => 32
  | 30 => 33
  | 31 => 34
  | 32 => 35
  | 33 => 36
  | 34 => 37
  | 35 => 38
  | 36 => 39
  | 37 => 40
  | 38 => 41
  | 39 => 42
  | 40 => 43
  | 41 => 44
  | 42 => 45
  | 43 => 0
  | 44 => 46
  | _ => 0

noncomputable def winIdx13_46 : ℕ → ℕ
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
  | 22 => 34
  | 23 => 36
  | 24 => 37
  | 25 => 38
  | 26 => 39
  | 27 => 40
  | 28 => 41
  | 29 => 42
  | 30 => 44
  | 31 => 44
  | 32 => 44
  | 33 => 44
  | 34 => 44
  | 35 => 44
  | 36 => 44
  | 37 => 44
  | 38 => 44
  | 39 => 44
  | 40 => 44
  | 41 => 44
  | 42 => 44
  | _ => 43

noncomputable def loseIdx13_46 : ℕ → ℕ
  | 0 => 43
  | 1 => 43
  | 2 => 43
  | 3 => 43
  | 4 => 43
  | 5 => 43
  | 6 => 43
  | 7 => 43
  | 8 => 43
  | 9 => 43
  | 10 => 43
  | 11 => 43
  | 12 => 43
  | 13 => 0
  | 14 => 1
  | 15 => 2
  | 16 => 3
  | 17 => 4
  | 18 => 5
  | 19 => 6
  | 20 => 7
  | 21 => 8
  | 22 => 10
  | 23 => 12
  | 24 => 13
  | 25 => 14
  | 26 => 15
  | 27 => 16
  | 28 => 17
  | 29 => 18
  | 30 => 19
  | 31 => 21
  | 32 => 22
  | 33 => 23
  | 34 => 25
  | 35 => 27
  | 36 => 29
  | 37 => 31
  | 38 => 33
  | 39 => 35
  | 40 => 37
  | 41 => 39
  | 42 => 41
  | _ => 43

noncomputable def dist13_46 : ℕ → ℕ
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
  | 42 => 1
  | _ => 0

/-- Common denominator `D` (degree 32) of every orbit value. -/
noncomputable def polyD13_46 : List ℤ := [.ofNat 1, .negSucc 7, .ofNat 35, .negSucc 101, .ofNat 211, .negSucc 289, .ofNat 133, .ofNat 617, .negSucc 2395, .ofNat 5617, .negSucc 10652, .ofNat 17955, .negSucc 28076, .ofNat 41313, .negSucc 57006, .ofNat 73145, .negSucc 86763, .ofNat 94999, .negSucc 96065, .ofNat 89785, .negSucc 77705, .ofNat 62745, .negSucc 48044, .ofNat 35515, .negSucc 25324, .ofNat 16861, .negSucc 9936, .ofNat 4907, .negSucc 1930, .ofNat 575, .negSucc 120, .ofNat 16, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 28). -/
noncomputable def polyR13_46 : List ℤ := [.ofNat 1, .negSucc 9, .ofNat 49, .negSucc 157, .ofNat 383, .negSucc 774, .ofNat 1449, .negSucc 2659, .ofNat 4671, .negSucc 7218, .ofNat 8900, .negSucc 7345, .ofNat 640, .ofNat 11032, .negSucc 25169, .ofNat 38436, .negSucc 48209, .ofNat 52939, .negSucc 51853, .ofNat 45158, .negSucc 34501, .ofNat 22729, .negSucc 12655, .ofNat 5817, .negSucc 2140, .ofNat 605, .negSucc 122, .ofNat 16, .negSucc 0]

noncomputable def bernR13_46 : List ℕ := [225515, 14646496, 333163948, 4295919720, 37391690576, 240018077088, 1197615188864, 4807422448768, 15898173007360, 44057641649152, 103596373561344, 208587884189696, 362017304076288, 544073828106240, 710100752760832, 805920918208512, 795276151619584, 681242319388672, 504972309954560, 322306637824000, 175888384655360, 81270704963584, 31373356171264, 9933529546752, 2512941744128, 488485421056, 68518150144, 6174015488, 268435456]

noncomputable def bernD13_46 : List ℕ := [398545955, 12753470560, 198815241828, 2010881381240, 14827442273264, 84910063753312, 392824109917504, 1507926770290304, 4895269481544960, 13629839337244160, 32894474749764608, 69370781675063296, 128622848802488320, 210643953622425600, 305717763664248832, 394104362415915008, 451829065010249728, 460856120461885440, 417976460792037376, 336591227539947520, 240083563919179776, 151147452909486080, 83586700583895040, 40348216377475072, 16860743618002944, 6034061462077440, 1823194356908032, 456231558840320, 92039806976000, 14387066699776, 1635308797952, 120259084288, 4294967296]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly13_46_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 36, .negSucc 53, .negSucc 4, .ofNat 230, .negSucc 579, .ofNat 720, .ofNat 1, .negSucc 2382, .ofNat 7164, .negSucc 14743, .ofNat 24678, .negSucc 35161, .ofNat 43319, .negSucc 46590, .ofNat 44193, .negSucc 37303, .ofNat 28081, .negSucc 18659, .ofNat 10697, .negSucc 5120, .ofNat 1968, .negSucc 577, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly13_46_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 36, .negSucc 53, .negSucc 4, .ofNat 230, .negSucc 579, .ofNat 720, .ofNat 1, .negSucc 2382, .ofNat 7164, .negSucc 14743, .ofNat 24678, .negSucc 35161, .ofNat 43319, .negSucc 46590, .ofNat 44193, .negSucc 37303, .ofNat 28081, .negSucc 18659, .ofNat 10697, .negSucc 5120, .ofNat 1968, .negSucc 577, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly13_46_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 11, .ofNat 8, .negSucc 151, .ofNat 639, .negSucc 1707, .ofNat 3238, .negSucc 4203, .ofNat 2614, .ofNat 3450, .negSucc 14062, .ofNat 26530, .negSucc 36483, .ofNat 40288, .negSucc 36775, .ofNat 27298, .negSucc 14701, .ofNat 2293, .ofNat 6984, .negSucc 11390, .ofNat 11087, .negSucc 7953, .ofNat 4364, .negSucc 1819, .ofNat 560, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 36, .negSucc 53, .negSucc 4, .ofNat 230, .negSucc 579, .ofNat 720, .ofNat 1, .negSucc 2382, .ofNat 7164, .negSucc 14743, .ofNat 24678, .negSucc 35161, .ofNat 43319, .negSucc 46590, .ofNat 44193, .negSucc 37303, .ofNat 28081, .negSucc 18659, .ofNat 10697, .negSucc 5120, .ofNat 1968, .negSucc 577, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly13_46_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 29, .negSucc 81, .ofNat 167, .negSucc 218, .ofNat 40, .ofNat 741, .negSucc 2598, .ofNat 5954, .negSucc 11005, .ofNat 17624, .negSucc 25206, .ofNat 32527, .negSucc 37736, .ofNat 38745, .negSucc 34026, .ofNat 23726, .negSucc 10315, .negSucc 2159, .ofNat 10191, .negSucc 12628, .ofNat 10803, .negSucc 7161, .ofNat 3764, .negSucc 1549, .ofNat 483, .negSucc 106, .ofNat 15, .negSucc 0]
noncomputable def poly13_46_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 11, .ofNat 8, .negSucc 151, .ofNat 639, .negSucc 1707, .ofNat 3238, .negSucc 4203, .ofNat 2614, .ofNat 3450, .negSucc 14062, .ofNat 26530, .negSucc 36483, .ofNat 40288, .negSucc 36775, .ofNat 27298, .negSucc 14701, .ofNat 2293, .ofNat 6984, .negSucc 11390, .ofNat 11087, .negSucc 7953, .ofNat 4364, .negSucc 1819, .ofNat 560, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 53, .negSucc 124, .ofNat 168, .ofNat 33, .negSucc 870, .ofNat 2806, .negSucc 6099, .ofNat 10529, .negSucc 15230, .ofNat 18814, .negSucc 19649, .ofNat 16214, .negSucc 7530, .negSucc 6031, .ofNat 21965, .negSucc 35937, .ofNat 43803, .negSucc 43921, .ofNat 37746, .negSucc 28362, .ofNat 18691, .negSucc 10645, .ofNat 5088, .negSucc 1958, .ofNat 577, .negSucc 120, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 36, .negSucc 53, .negSucc 4, .ofNat 230, .negSucc 579, .ofNat 720, .ofNat 1, .negSucc 2382, .ofNat 7164, .negSucc 14743, .ofNat 24678, .negSucc 35161, .ofNat 43319, .negSucc 46590, .ofNat 44193, .negSucc 37303, .ofNat 28081, .negSucc 18659, .ofNat 10697, .negSucc 5120, .ofNat 1968, .negSucc 577, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly13_46_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 19, .ofNat 67, .negSucc 123, .ofNat 74, .ofNat 272, .negSucc 893, .ofNat 1104, .ofNat 612, .negSucc 5872, .ofNat 15015, .negSucc 26215, .ofNat 36181, .negSucc 41941, .ofNat 42241, .negSucc 37559, .ofNat 29306, .negSucc 19261, .ofNat 9647, .negSucc 2896, .ofNat 394, .negSucc 1224, .ofNat 2846, .negSucc 3287, .ofNat 2429, .negSucc 1236, .ofNat 438, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly13_46_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 29, .negSucc 81, .ofNat 167, .negSucc 218, .ofNat 40, .ofNat 741, .negSucc 2598, .ofNat 5954, .negSucc 11005, .ofNat 17624, .negSucc 25206, .ofNat 32527, .negSucc 37736, .ofNat 38745, .negSucc 34026, .ofNat 23726, .negSucc 10315, .negSucc 2159, .ofNat 10191, .negSucc 12628, .ofNat 10803, .negSucc 7161, .ofNat 3764, .negSucc 1549, .ofNat 483, .negSucc 106, .ofNat 15, .negSucc 0]
noncomputable def poly13_46_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 32, .negSucc 108, .ofNat 295, .negSucc 640, .ofNat 1122, .negSucc 1531, .ofNat 1384, .ofNat 173, .negSucc 4326, .ofNat 12306, .negSucc 24701, .ofNat 40675, .negSucc 57623, .ofNat 71794, .negSucc 79644, .ofNat 79272, .negSucc 71199, .ofNat 58212, .negSucc 44105, .ofNat 31826, .negSucc 22275, .ofNat 14855, .negSucc 8935, .ofNat 4543, .negSucc 1839, .ofNat 561, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 11, .ofNat 8, .negSucc 151, .ofNat 639, .negSucc 1707, .ofNat 3238, .negSucc 4203, .ofNat 2614, .ofNat 3450, .negSucc 14062, .ofNat 26530, .negSucc 36483, .ofNat 40288, .negSucc 36775, .ofNat 27298, .negSucc 14701, .ofNat 2293, .ofNat 6984, .negSucc 11390, .ofNat 11087, .negSucc 7953, .ofNat 4364, .negSucc 1819, .ofNat 560, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .negSucc 3, .ofNat 51, .negSucc 156, .ofNat 235, .negSucc 34, .negSucc 640, .ofNat 1410, .negSucc 848, .negSucc 3252, .ofNat 12718, .negSucc 27420, .ofNat 44435, .negSucc 58767, .ofNat 65627, .negSucc 62874, .ofNat 52003, .negSucc 37119, .ofNat 22932, .negSucc 12856, .ofNat 7833, .negSucc 6317, .ofNat 5773, .negSucc 4610, .ofNat 2874, .negSucc 1340, .ofNat 453, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly13_46_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 53, .negSucc 124, .ofNat 168, .ofNat 33, .negSucc 870, .ofNat 2806, .negSucc 6099, .ofNat 10529, .negSucc 15230, .ofNat 18814, .negSucc 19649, .ofNat 16214, .negSucc 7530, .negSucc 6031, .ofNat 21965, .negSucc 35937, .ofNat 43803, .negSucc 43921, .ofNat 37746, .negSucc 28362, .ofNat 18691, .negSucc 10645, .ofNat 5088, .negSucc 1958, .ofNat 577, .negSucc 120, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 57, .negSucc 162, .ofNat 346, .negSucc 496, .ofNat 223, .ofNat 1208, .negSucc 4524, .ofNat 9744, .negSucc 15663, .ofNat 20291, .negSucc 22162, .ofNat 21686, .negSucc 21390, .ofNat 24583, .negSucc 32940, .ofNat 44822, .negSucc 55897, .ofNat 61699, .negSucc 59921, .ofNat 51119, .negSucc 38055, .ofNat 24416, .negSucc 13268, .ofNat 5976, .negSucc 2166, .ofNat 607, .negSucc 122, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 36, .negSucc 53, .negSucc 4, .ofNat 230, .negSucc 579, .ofNat 720, .ofNat 1, .negSucc 2382, .ofNat 7164, .negSucc 14743, .ofNat 24678, .negSucc 35161, .ofNat 43319, .negSucc 46590, .ofNat 44193, .negSucc 37303, .ofNat 28081, .negSucc 18659, .ofNat 10697, .negSucc 5120, .ofNat 1968, .negSucc 577, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly13_46_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 22, .ofNat 96, .negSucc 257, .ofNat 441, .negSucc 270, .negSucc 1067, .ofNat 4639, .negSucc 11124, .ofNat 20179, .negSucc 30317, .ofNat 39398, .negSucc 45063, .ofNat 44981, .negSucc 37543, .ofNat 23343, .negSucc 5972, .negSucc 9365, .ofNat 18645, .negSucc 20678, .ofNat 16795, .negSucc 9742, .ofNat 2723, .ofNat 1789, .negSucc 3142, .ofNat 2440, .negSucc 1244, .ofNat 439, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly13_46_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 19, .ofNat 67, .negSucc 123, .ofNat 74, .ofNat 272, .negSucc 893, .ofNat 1104, .ofNat 612, .negSucc 5872, .ofNat 15015, .negSucc 26215, .ofNat 36181, .negSucc 41941, .ofNat 42241, .negSucc 37559, .ofNat 29306, .negSucc 19261, .ofNat 9647, .negSucc 2896, .ofNat 394, .negSucc 1224, .ofNat 2846, .negSucc 3287, .ofNat 2429, .negSucc 1236, .ofNat 438, .negSucc 103, .ofNat 15, .negSucc 0]
noncomputable def poly13_46_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 29, .ofNat 117, .negSucc 283, .ofNat 430, .negSucc 286, .negSucc 323, .ofNat 950, .negSucc 273, .negSucc 3002, .ofNat 8424, .negSucc 12872, .ofNat 12039, .negSucc 3471, .negSucc 11393, .ofNat 27886, .negSucc 40443, .ofNat 44762, .negSucc 39041, .ofNat 24750, .negSucc 6676, .negSucc 8705, .ofNat 16556, .negSucc 16339, .ofNat 11416, .negSucc 5974, .ofNat 2350, .negSucc 677, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly13_46_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 29, .negSucc 81, .ofNat 167, .negSucc 218, .ofNat 40, .ofNat 741, .negSucc 2598, .ofNat 5954, .negSucc 11005, .ofNat 17624, .negSucc 25206, .ofNat 32527, .negSucc 37736, .ofNat 38745, .negSucc 34026, .ofNat 23726, .negSucc 10315, .negSucc 2159, .ofNat 10191, .negSucc 12628, .ofNat 10803, .negSucc 7161, .ofNat 3764, .negSucc 1549, .ofNat 483, .negSucc 106, .ofNat 15, .negSucc 0]
noncomputable def poly13_46_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 29, .negSucc 76, .ofNat 118, .ofNat 24, .negSucc 753, .ofNat 2615, .negSucc 5859, .ofNat 9833, .negSucc 12582, .ofNat 11071, .negSucc 1896, .negSucc 17602, .ofNat 47792, .negSucc 84993, .ofNat 121135, .negSucc 146349, .ofNat 153635, .negSucc 142183, .ofNat 117091, .negSucc 86313, .ofNat 57244, .negSucc 34404, .ofNat 18895, .negSucc 9475, .ofNat 4241, .negSucc 1612, .ofNat 487, .negSucc 106, .ofNat 15, .negSucc 0]
noncomputable def poly13_46_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 32, .negSucc 108, .ofNat 295, .negSucc 640, .ofNat 1122, .negSucc 1531, .ofNat 1384, .ofNat 173, .negSucc 4326, .ofNat 12306, .negSucc 24701, .ofNat 40675, .negSucc 57623, .ofNat 71794, .negSucc 79644, .ofNat 79272, .negSucc 71199, .ofNat 58212, .negSucc 44105, .ofNat 31826, .negSucc 22275, .ofNat 14855, .negSucc 8935, .ofNat 4543, .negSucc 1839, .ofNat 561, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 11, .ofNat 8, .negSucc 151, .ofNat 639, .negSucc 1707, .ofNat 3238, .negSucc 4203, .ofNat 2614, .ofNat 3450, .negSucc 14062, .ofNat 26530, .negSucc 36483, .ofNat 40288, .negSucc 36775, .ofNat 27298, .negSucc 14701, .ofNat 2293, .ofNat 6984, .negSucc 11390, .ofNat 11087, .negSucc 7953, .ofNat 4364, .negSucc 1819, .ofNat 560, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 2, .negSucc 3, .ofNat 51, .negSucc 156, .ofNat 235, .negSucc 34, .negSucc 640, .ofNat 1410, .negSucc 848, .negSucc 3252, .ofNat 12718, .negSucc 27420, .ofNat 44435, .negSucc 58767, .ofNat 65627, .negSucc 62874, .ofNat 52003, .negSucc 37119, .ofNat 22932, .negSucc 12856, .ofNat 7833, .negSucc 6317, .ofNat 5773, .negSucc 4610, .ofNat 2874, .negSucc 1340, .ofNat 453, .negSucc 104, .ofNat 15, .negSucc 0]
noncomputable def poly13_46_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 53, .negSucc 124, .ofNat 166, .ofNat 47, .negSucc 918, .ofNat 2896, .negSucc 6148, .ofNat 10294, .negSucc 14420, .ofNat 17514, .negSucc 18930, .ofNat 18598, .negSucc 17077, .ofNat 15876, .negSucc 17456, .ofNat 23902, .negSucc 34677, .ofNat 45988, .negSucc 53037, .ofNat 53134, .negSucc 46693, .ofNat 36095, .negSucc 24268, .ofNat 13859, .negSucc 6511, .ofNat 2425, .negSucc 682, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly13_46_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 13, .ofNat 57, .negSucc 164, .ofNat 360, .negSucc 544, .ofNat 313, .ofNat 1159, .negSucc 4759, .ofNat 10554, .negSucc 16963, .ofNat 21010, .negSucc 19778, .ofNat 12139, .ofNat 517, .negSucc 14838, .ofNat 26899, .negSucc 33658, .ofNat 34012, .negSucc 29084, .ofNat 21575, .negSucc 14265, .ofNat 8685, .negSucc 4940, .ofNat 2549, .negSucc 1112, .ofNat 379, .negSucc 91, .ofNat 14, .negSucc 0]
noncomputable def poly13_46_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 35, .negSucc 47, .negSucc 20, .ofNat 233, .negSucc 419, .negSucc 70, .ofNat 2348, .negSucc 7328, .ofNat 14606, .negSucc 21561, .ofNat 23842, .negSucc 17648, .ofNat 2726, .ofNat 16423, .negSucc 32578, .ofNat 39760, .negSucc 35992, .ofNat 23340, .negSucc 6297, .negSucc 9811, .ofNat 20343, .negSucc 23055, .ofNat 19162, .negSucc 12333, .ofNat 6185, .negSucc 2379, .ofNat 680, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly13_46_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 22, .ofNat 94, .negSucc 243, .ofNat 393, .negSucc 180, .negSucc 1116, .ofNat 4404, .negSucc 10314, .ofNat 18879, .negSucc 29598, .ofNat 41782, .negSucc 54610, .ofNat 66889, .negSucc 76965, .ofNat 83183, .negSucc 84453, .ofNat 80544, .negSucc 72138, .ofNat 60818, .negSucc 48589, .ofNat 36998, .negSucc 26633, .ofNat 17607, .negSucc 10231, .ofNat 4986, .negSucc 1943, .ofNat 576, .negSucc 120, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 20, .ofNat 75, .negSucc 159, .ofNat 185, .ofNat 23, .negSucc 507, .ofNat 845, .negSucc 88, .negSucc 2532, .ofNat 6462, .negSucc 9255, .ofNat 7551, .ofNat 889, .negSucc 15492, .ofNat 32704, .negSucc 47175, .ofNat 53510, .negSucc 48105, .ofNat 31145, .negSucc 7761, .negSucc 13575, .ofNat 25666, .negSucc 26719, .ofNat 20394, .negSucc 12162, .ofNat 5752, .negSucc 2136, .ofNat 605, .negSucc 122, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 30, .ofNat 123, .negSucc 299, .ofNat 433, .negSucc 126, .negSucc 1114, .ofNat 3297, .negSucc 5219, .ofNat 4439, .ofNat 1606, .negSucc 13708, .ofNat 29552, .negSucc 44064, .ofNat 51620, .negSucc 48885, .ofNat 36620, .negSucc 19311, .ofNat 2958, .ofNat 7755, .negSucc 11367, .ofNat 9669, .negSucc 5921, .ofNat 2701, .negSucc 901, .ofNat 209, .negSucc 29, .ofNat 2]
noncomputable def poly13_46_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 65, .ofNat 100, .negSucc 40, .negSucc 252, .ofNat 876, .negSucc 1694, .ofNat 2277, .negSucc 2099, .ofNat 995, .ofNat 553, .negSucc 1517, .ofNat 727, .ofNat 2881, .negSucc 10281, .ofNat 22227, .negSucc 38312, .ofNat 55743, .negSucc 69549, .ofNat 75096, .negSucc 70864, .ofNat 58947, .negSucc 43289, .ofNat 27787, .negSucc 15250, .ofNat 6940, .negSucc 2520, .ofNat 697, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly13_46_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 27, .negSucc 62, .ofNat 70, .ofNat 114, .negSucc 802, .ofNat 2380, .negSucc 5049, .ofNat 8533, .negSucc 11863, .ofNat 13455, .negSucc 11443, .ofNat 4305, .ofNat 8370, .negSucc 25153, .ofNat 42654, .negSucc 56439, .ofNat 62851, .negSucc 60686, .ofNat 51706, .negSucc 39572, .ofNat 27887, .negSucc 18586, .ofNat 11806, .negSucc 6929, .ofNat 3542, .negSucc 1475, .ofNat 470, .negSucc 105, .ofNat 15, .negSucc 0]
noncomputable def poly13_46_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 29, .negSucc 85, .ofNat 208, .negSucc 449, .ofNat 924, .negSucc 1729, .ofNat 2550, .negSucc 1824, .negSucc 3834, .ofNat 18791, .negSucc 45589, .ofNat 81906, .negSucc 120020, .ofNat 149917, .negSucc 163827, .ofNat 159073, .negSucc 138065, .ofNat 106780, .negSucc 73014, .ofNat 44370, .negSucc 25566, .ofNat 16474, .negSucc 13006, .ofNat 10677, .negSucc 7556, .ofNat 4227, .negSucc 1794, .ofNat 558, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 6, .ofNat 31, .negSucc 102, .ofNat 266, .negSucc 497, .ofNat 525, .ofNat 347, .negSucc 3001, .ofNat 7668, .negSucc 12911, .ofNat 15551, .negSucc 12105, .ofNat 1174, .ofNat 14849, .negSucc 30057, .ofNat 37631, .negSucc 33502, .ofNat 18812, .ofNat 662, .negSucc 17653, .ofNat 26956, .negSucc 27354, .ofNat 21364, .negSucc 13233, .ofNat 6477, .negSucc 2451, .ofNat 692, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly13_46_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 19, .negSucc 30, .negSucc 10, .ofNat 235, .negSucc 771, .ofNat 1475, .negSucc 1549, .negSucc 301, .ofNat 4661, .negSucc 9562, .ofNat 9897, .ofNat 524, .negSucc 25088, .ofNat 61523, .negSucc 102119, .ofNat 136737, .negSucc 156623, .ofNat 157456, .negSucc 140802, .ofNat 113405, .negSucc 83885, .ofNat 58466, .negSucc 38950, .ofNat 24351, .negSucc 13598, .ofNat 6399, .negSucc 2401, .ofNat 681, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly13_46_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 9, .ofNat 15, .negSucc 126, .ofNat 347, .negSucc 440, .negSucc 318, .ofNat 3125, .negSucc 9101, .ofNat 18541, .negSucc 30522, .ofNat 43304, .negSucc 55079, .ofNat 64493, .negSucc 70709, .ofNat 73385, .negSucc 72637, .ofNat 68932, .negSucc 62897, .ofNat 55251, .negSucc 46662, .ofNat 37543, .negSucc 28116, .ofNat 18916, .negSucc 10977, .ofNat 5281, .negSucc 2022, .ofNat 589, .negSucc 121, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 0, .ofNat 52, .negSucc 211, .ofNat 443, .negSucc 426, .negSucc 370, .ofNat 2016, .negSucc 2899, .negSucc 993, .ofNat 15122, .negSucc 43391, .ofNat 84574, .negSucc 130623, .ofNat 168830, .negSucc 187269, .ofNat 180505, .negSucc 151997, .ofNat 112055, .negSucc 72908, .ofNat 43622, .negSucc 27007, .ofNat 19924, .negSucc 16701, .ofNat 13258, .negSucc 8825, .ofNat 4668, .negSucc 1898, .ofNat 573, .negSucc 120, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 15, .ofNat 69, .negSucc 191, .ofNat 344, .negSucc 245, .negSucc 783, .ofNat 3800, .negSucc 9825, .ofNat 19200, .negSucc 31049, .ofNat 43274, .negSucc 52975, .ofNat 57062, .negSucc 52941, .ofNat 39621, .negSucc 18955, .negSucc 4094, .ofNat 23225, .negSucc 33752, .ofNat 34687, .negSucc 28533, .ofNat 19415, .negSucc 10958, .ofNat 5068, .negSucc 1874, .ofNat 535, .negSucc 110, .ofNat 15, .negSucc 0]
noncomputable def poly13_46_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 15, .ofNat 73, .negSucc 235, .ofNat 580, .negSucc 1053, .ofNat 1156, .ofNat 439, .negSucc 5744, .ofNat 16287, .negSucc 31232, .ofNat 46418, .negSucc 55733, .ofNat 54593, .negSucc 43331, .ofNat 28238, .negSucc 19074, .ofNat 23865, .negSucc 43750, .ofNat 71635, .negSucc 96021, .ofNat 107355, .negSucc 102355, .ofNat 84234, .negSucc 59922, .ofNat 36572, .negSucc 18865, .ofNat 8051, .negSucc 2759, .ofNat 729, .negSucc 138, .ofNat 17, .negSucc 0]
noncomputable def poly13_46_s39 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 13, .ofNat 49, .negSucc 95, .ofNat 69, .ofNat 184, .negSucc 654, .ofNat 739, .ofNat 1048, .negSucc 6609, .ofNat 16990, .negSucc 31108, .ofNat 45750, .negSucc 57070, .ofNat 62566, .negSucc 62057, .ofNat 57331, .negSucc 51023, .ofNat 45504, .negSucc 42044, .ofNat 40443, .negSucc 39168, .ofNat 36161, .negSucc 30144, .ofNat 21708, .negSucc 13032, .ofNat 6322, .negSucc 2396, .ofNat 681, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly13_46_s40 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 25, .ofNat 120, .negSucc 362, .ofNat 747, .negSucc 879, .negSucc 404, .ofNat 5201, .negSucc 16021, .ofNat 34643, .negSucc 60902, .ofNat 92279, .negSucc 124326, .ofNat 151351, .negSucc 167010, .ofNat 165708, .negSucc 145340, .ofNat 109860, .negSucc 68745, .ofNat 32807, .negSucc 9265, .negSucc 475, .negSucc 95, .ofNat 5141, .negSucc 9297, .ofNat 9918, .negSucc 7526, .ofNat 4261, .negSucc 1804, .ofNat 559, .negSucc 119, .ofNat 16, .negSucc 0]
noncomputable def poly13_46_s41 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 23, .ofNat 98, .negSucc 246, .ofNat 376, .negSucc 174, .negSucc 705, .ofNat 2011, .negSucc 2086, .negSucc 2040, .ofNat 12947, .negSucc 30143, .ofNat 48782, .negSucc 61507, .ofNat 62630, .negSucc 51478, .ofNat 32625, .negSucc 13355, .ofNat 462, .ofNat 2236, .ofNat 4782, .negSucc 16866, .ofNat 27285, .negSucc 30790, .ofNat 26528, .negSucc 17879, .ofNat 9418, .negSucc 3811, .ofNat 1147, .negSucc 241, .ofNat 32, .negSucc 1]
noncomputable def poly13_46_s42 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 34, .ofNat 157, .negSucc 446, .ofNat 834, .negSucc 840, .negSucc 397, .ofNat 3334, .negSucc 6493, .ofNat 5663, .ofNat 4335, .negSucc 25135, .ofNat 50849, .negSucc 68976, .ofNat 67131, .negSucc 40963, .negSucc 2659, .ofNat 49018, .negSucc 82247, .ofNat 91559, .negSucc 75159, .ofNat 41096, .negSucc 3892, .negSucc 22560, .ofNat 31994, .negSucc 27546, .ofNat 17361, .negSucc 8322, .ofNat 3028, .negSucc 813, .ofNat 153, .negSucc 17, .ofNat 1]

noncomputable def poly13_46 : ℕ → List ℤ
  | 0 => poly13_46_s0
  | 1 => poly13_46_s1
  | 2 => poly13_46_s2
  | 3 => poly13_46_s3
  | 4 => poly13_46_s4
  | 5 => poly13_46_s5
  | 6 => poly13_46_s6
  | 7 => poly13_46_s7
  | 8 => poly13_46_s8
  | 9 => poly13_46_s9
  | 10 => poly13_46_s10
  | 11 => poly13_46_s11
  | 12 => poly13_46_s12
  | 13 => poly13_46_s13
  | 14 => poly13_46_s14
  | 15 => poly13_46_s15
  | 16 => poly13_46_s16
  | 17 => poly13_46_s17
  | 18 => poly13_46_s18
  | 19 => poly13_46_s19
  | 20 => poly13_46_s20
  | 21 => poly13_46_s21
  | 22 => poly13_46_s22
  | 23 => poly13_46_s23
  | 24 => poly13_46_s24
  | 25 => poly13_46_s25
  | 26 => poly13_46_s26
  | 27 => poly13_46_s27
  | 28 => poly13_46_s28
  | 29 => poly13_46_s29
  | 30 => poly13_46_s30
  | 31 => poly13_46_s31
  | 32 => poly13_46_s32
  | 33 => poly13_46_s33
  | 34 => poly13_46_s34
  | 35 => poly13_46_s35
  | 36 => poly13_46_s36
  | 37 => poly13_46_s37
  | 38 => poly13_46_s38
  | 39 => poly13_46_s39
  | 40 => poly13_46_s40
  | 41 => poly13_46_s41
  | 42 => poly13_46_s42
  | 43 => []
  | 44 => polyD13_46
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit13_46 : OrbitCert where
  a := 13
  b := 46
  k := 0
  n := 43
  node := node13_46
  win := winIdx13_46
  lose := loseIdx13_46
  dist := dist13_46
  poly := poly13_46
  polyD := polyD13_46

theorem orbit13_46_graph : orbit13_46.checkGraph = true := by
  decide +kernel

theorem orbit13_46_harmonic_part1 :
    (List.range' 0 20).all orbit13_46.harmonicAt = true := by
  decide +kernel

theorem orbit13_46_harmonic_part2 :
    (List.range' 20 20).all orbit13_46.harmonicAt = true := by
  decide +kernel

theorem orbit13_46_harmonic_part3 :
    (List.range' 40 3).all orbit13_46.harmonicAt = true := by
  decide +kernel

theorem orbit13_46_harmonic : ∀ i < orbit13_46.n, orbit13_46.harmonicAt i = true := by
  intro i hi
  have hn : orbit13_46.n = 43 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 43)) with h | h | h
  · exact range'_all_apply orbit13_46_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit13_46_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit13_46_harmonic_part3 (by omega) (by omega)

theorem orbit13_46_excess :
    zpolyEq (orbit13_46.excessPoly 20 30 8)
      (zpolyShift 4 (zpolyMulOneSub2W polyR13_46)) = true := by
  decide +kernel

theorem polyR13_46_bern : bernCert polyR13_46 bernR13_46 = true := by
  decide +kernel

theorem polyD13_46_bern : bernCert polyD13_46 bernD13_46 = true := by
  decide +kernel

theorem polyR13_46_quarter : homogQuarter polyR13_46 = (21623518995241788, 29) := by
  decide +kernel

theorem polyD13_46_quarter : homogQuarter polyD13_46 = (13478332921240315324, 33) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{13/46} ⊆ S_{13/46}`: the cap is obstructed. -/
theorem coarseGrid_subset_13_46 :
    CoarseGrid 46 ⊆ ReachableOneSubL ((13 : ℝ) / 46) := by
  have hmem : (13, 46) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (13, 46) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 13/46`. -/
theorem no_schweinsberg_13_46 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((13 : ℝ) / 46) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 13) (b := 46)
    (by omega) (by omega) coarseGrid_subset_13_46

theorem fortune_13_46_mem :
    ((21 : ℝ) / 46) ∈ Set.Ioo ((13 : ℝ) / 46) (1 - ((13 : ℝ) / 46)) := by
  constructor <;> norm_num

theorem stake_13_46_lt_boldStake :
    ((6 : ℝ) / 23) < boldStake ((13 : ℝ) / 46) ((21 : ℝ) / 46) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_13_46 :
    IsValidStake ((13 : ℝ) / 46) ((21 : ℝ) / 46) ((6 : ℝ) / 23) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR13_46_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR13_46 w :=
  zpolyEval_pos_of_bernCert polyR13_46_bern hw

lemma polyD13_46_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD13_46 w :=
  zpolyEval_pos_of_bernCert polyD13_46_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 13/46` at
`(21/46, 6/23)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_13_46_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 46) w Q) :
    bellmanExcess w Q ((21 : ℝ) / 46) ((6 : ℝ) / 23) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR13_46 w / zpolyEval polyD13_46 w :=
  orbit13_46.excess_eq orbit13_46_graph orbit13_46_harmonic
    (ix := 20) (ip := 30) (im := 8) (by decide) (by decide) (by decide)
    orbit13_46_excess
    (by rw [show orbit13_46.a = 13 from rfl, show orbit13_46.b = 46 from rfl]; norm_num)
    (by rw [show orbit13_46.node 20 = 21 from rfl, show orbit13_46.M = 46 from rfl]; norm_num)
    (by rw [show orbit13_46.node 30 = 33 from rfl, show orbit13_46.M = 46 from rfl]; norm_num)
    (by rw [show orbit13_46.node 8 = 9 from rfl, show orbit13_46.M = 46 from rfl]; norm_num)
    hw (polyD13_46_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_13_46_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((13 : ℝ) / 46) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((21 : ℝ) / 46) ((6 : ℝ) / 23) =
      5405879748810447 / 6739166460620157662 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_13_46_eq_rat hw hQ, zpolyEval_quarter polyR13_46_quarter,
    zpolyEval_quarter polyD13_46_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `6/23` strictly beats bold play at `21/46`. -/
theorem bellmanExcess_13_46_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 46) w Q) :
    0 < bellmanExcess w Q ((21 : ℝ) / 46) ((6 : ℝ) / 23) := by
  rw [bellmanExcess_13_46_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR13_46_pos hw
  have hD_pos := polyD13_46_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (13/46) w` has strictly positive
one-step Bellman excess at `(21/46, 6/23)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_13_46_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((13 : ℝ) / 46) w) ((21 : ℝ) / 46) ((6 : ℝ) / 23) :=
  bellmanExcess_13_46_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 13/46` (used in `Sturm50`). -/
theorem witness_13_46 :
    ∃ x s : ℝ, x ∈ DyadicOver 46 ∧ s ∈ DyadicOver 46 ∧
      0 < s ∧ s < boldStake ((13 : ℝ) / 46) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 46) w) x s :=
  ⟨((21 : ℝ) / 46), ((6 : ℝ) / 23),
    ⟨0, 21, by push_cast; norm_num⟩,
    ⟨0, 12, by push_cast; norm_num⟩,
    by norm_num, stake_13_46_lt_boldStake, fun _ hw => boldValue_13_46_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 13/46` (used in `Sturm50`). -/
theorem valid_witness_13_46 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((13 : ℝ) / 46) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 46) w) x s :=
  ⟨((21 : ℝ) / 46), ⟨by norm_num, by norm_num⟩, ((6 : ℝ) / 23), isValidStake_13_46,
    fun _ hw => boldValue_13_46_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 13/37`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 25/74` (bold stake `13/37`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 39 states `node i / 74`
(`74 = 2^1 · 37`). Each state's bold value is `poly i / D` with `D` of degree
36; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 33. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node13_37 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 12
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
  | 17 => 34
  | 18 => 36
  | 19 => 37
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 44
  | 24 => 46
  | 25 => 48
  | 26 => 50
  | 27 => 52
  | 28 => 54
  | 29 => 56
  | 30 => 58
  | 31 => 60
  | 32 => 62
  | 33 => 63
  | 34 => 64
  | 35 => 66
  | 36 => 68
  | 37 => 70
  | 38 => 72
  | 39 => 0
  | 40 => 74
  | _ => 0

noncomputable def winIdx13_37 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 21
  | 11 => 23
  | 12 => 25
  | 13 => 27
  | 14 => 28
  | 15 => 29
  | 16 => 30
  | 17 => 31
  | 18 => 32
  | 19 => 33
  | 20 => 34
  | 21 => 35
  | 22 => 36
  | 23 => 37
  | 24 => 38
  | 25 => 40
  | 26 => 40
  | 27 => 40
  | 28 => 40
  | 29 => 40
  | 30 => 40
  | 31 => 40
  | 32 => 40
  | 33 => 40
  | 34 => 40
  | 35 => 40
  | 36 => 40
  | 37 => 40
  | 38 => 40
  | _ => 39

noncomputable def loseIdx13_37 : ℕ → ℕ
  | 0 => 39
  | 1 => 39
  | 2 => 39
  | 3 => 39
  | 4 => 39
  | 5 => 39
  | 6 => 39
  | 7 => 39
  | 8 => 39
  | 9 => 39
  | 10 => 39
  | 11 => 39
  | 12 => 39
  | 13 => 39
  | 14 => 0
  | 15 => 1
  | 16 => 2
  | 17 => 3
  | 18 => 4
  | 19 => 5
  | 20 => 6
  | 21 => 7
  | 22 => 8
  | 23 => 9
  | 24 => 10
  | 25 => 11
  | 26 => 13
  | 27 => 15
  | 28 => 17
  | 29 => 20
  | 30 => 22
  | 31 => 24
  | 32 => 26
  | 33 => 27
  | 34 => 28
  | 35 => 30
  | 36 => 32
  | 37 => 35
  | 38 => 37
  | _ => 39

noncomputable def dist13_37 : ℕ → ℕ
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
  | 25 => 1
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
  | 38 => 1
  | _ => 0

/-- Common denominator `D` (degree 36) of every orbit value. -/
noncomputable def polyD13_37 : List ℤ := [.ofNat 1, .ofNat 0, .negSucc 0, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 7, .ofNat 18, .negSucc 44, .ofNat 83, .negSucc 108, .ofNat 119, .negSucc 142, .ofNat 243, .negSucc 553, .ofNat 1252, .negSucc 2206, .ofNat 2579, .negSucc 1262, .negSucc 1570, .ofNat 3487, .negSucc 1484, .negSucc 4211, .ofNat 8354, .negSucc 4176, .negSucc 10035, .ofNat 28015, .negSucc 39925, .ofNat 40121, .negSucc 30703, .ofNat 18324, .negSucc 8535, .ofNat 3058, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 33). -/
noncomputable def polyR13_37 : List ℤ := [.ofNat 1, .negSucc 2, .ofNat 1, .ofNat 9, .negSucc 19, .ofNat 21, .negSucc 16, .ofNat 20, .negSucc 8, .negSucc 65, .ofNat 191, .negSucc 133, .negSucc 644, .ofNat 2674, .negSucc 5507, .ofNat 7033, .negSucc 4849, .negSucc 490, .ofNat 4432, .negSucc 2796, .negSucc 2204, .ofNat 2500, .ofNat 7527, .negSucc 24095, .ofNat 36923, .negSucc 38615, .ofNat 30189, .negSucc 18206, .ofNat 8520, .negSucc 3056, .ofNat 816, .negSucc 152, .ofNat 18, .negSucc 0]

noncomputable def bernR13_37 : List ℕ := [940795375, 33868633500, 590140567036, 6630221324224, 53983016640816, 339411506411264, 1714677769493952, 7150489760071296, 25094130119902720, 75181620501487104, 194390119175251968, 437407950000912384, 862075136416768000, 1495506154207764480, 2292001191953219584, 3111457294778892288, 3747715724912951296, 4008477257174876160, 3807136811369889792, 3208191766903652352, 2394564555628871680, 1578890283039326208, 916287977770975232, 465718324068614144, 205980673658322944, 78616227437608960, 25612968079130624, 7021827939368960, 1588910534688768, 288868762910720, 40552007467008, 4125316087808, 270582939648, 8589934592]

noncomputable def bernD13_37 : List ℕ := [64131171041, 2308722157476, 40412441685412, 458229894838528, 3783140411253024, 24235405998504704, 125365763559792896, 538043670874324992, 1953593212029544704, 6089012715213458432, 16473702293273361408, 39023830806894256128, 81492507849168891904, 150826833048139186176, 248443723464760197120, 365390953758758371328, 480945595067115307008, 567476470405583732736, 600790402709211316224, 570886949186827714560, 486723447229258924032, 371956236549380636672, 254363914090261250048, 155284236401505206272, 84352516492185567232, 40600829507252781056, 17222530779343486976, 6394592910876082176, 2060173106554601472, 569531940336566272, 133144243874037760, 25812693319417856, 4038841216270336, 490090128211968, 43276090474496, 2473901162496, 68719476736]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly13_37_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 12, .negSucc 17, .ofNat 56, .negSucc 183, .ofNat 387, .negSucc 577, .ofNat 805, .negSucc 1243, .ofNat 1846, .negSucc 2117, .ofNat 1162, .ofNat 2117, .negSucc 8011, .ofNat 14411, .negSucc 17178, .ofNat 13802, .negSucc 6381, .negSucc 256, .ofNat 3123, .negSucc 2808, .ofNat 1476, .negSucc 512, .ofNat 117, .negSucc 15, .ofNat 1]
noncomputable def poly13_37_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 12, .negSucc 17, .ofNat 56, .negSucc 183, .ofNat 387, .negSucc 577, .ofNat 805, .negSucc 1243, .ofNat 1846, .negSucc 2117, .ofNat 1162, .ofNat 2117, .negSucc 8011, .ofNat 14411, .negSucc 17178, .ofNat 13802, .negSucc 6381, .negSucc 256, .ofNat 3123, .negSucc 2808, .ofNat 1476, .negSucc 512, .ofNat 117, .negSucc 15, .ofNat 1]
noncomputable def poly13_37_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 17, .ofNat 36, .negSucc 30, .negSucc 0, .ofNat 58, .negSucc 169, .ofNat 353, .negSucc 541, .ofNat 570, .negSucc 124, .negSucc 1154, .ofNat 3261, .negSucc 5474, .ofNat 6813, .negSucc 6996, .ofNat 6453, .negSucc 4866, .ofNat 660, .ofNat 6759, .negSucc 14700, .ofNat 18797, .negSucc 17105, .ofNat 11664, .negSucc 6041, .ofNat 2362, .negSucc 678, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 12, .negSucc 17, .ofNat 56, .negSucc 183, .ofNat 387, .negSucc 577, .ofNat 805, .negSucc 1243, .ofNat 1846, .negSucc 2117, .ofNat 1162, .ofNat 2117, .negSucc 8011, .ofNat 14411, .negSucc 17178, .ofNat 13802, .negSucc 6381, .negSucc 256, .ofNat 3123, .negSucc 2808, .ofNat 1476, .negSucc 512, .ofNat 117, .negSucc 15, .ofNat 1]
noncomputable def poly13_37_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 3, .negSucc 8, .ofNat 9, .negSucc 9, .negSucc 0, .ofNat 70, .negSucc 187, .ofNat 271, .negSucc 317, .ofNat 387, .negSucc 432, .ofNat 447, .negSucc 448, .ofNat 115, .ofNat 678, .negSucc 563, .negSucc 2332, .ofNat 6987, .negSucc 8934, .ofNat 5127, .ofNat 1812, .negSucc 6006, .ofNat 4502, .ofNat 335, .negSucc 4140, .ofNat 4828, .negSucc 3352, .ofNat 1595, .negSucc 528, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly13_37_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 2, .negSucc 13, .ofNat 18, .negSucc 4, .negSucc 23, .ofNat 79, .negSucc 173, .ofNat 288, .negSucc 372, .ofNat 340, .negSucc 27, .negSucc 628, .ofNat 1380, .negSucc 1887, .ofNat 2346, .negSucc 3387, .ofNat 4636, .negSucc 3717, .negSucc 1572, .ofNat 9398, .negSucc 13656, .ofNat 9317, .ofNat 2247, .negSucc 14103, .ofNat 19780, .negSucc 17978, .ofNat 12046, .negSucc 6141, .ofNat 2377, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 17, .ofNat 36, .negSucc 30, .negSucc 0, .ofNat 58, .negSucc 169, .ofNat 353, .negSucc 541, .ofNat 570, .negSucc 124, .negSucc 1154, .ofNat 3261, .negSucc 5474, .ofNat 6813, .negSucc 6996, .ofNat 6453, .negSucc 4866, .ofNat 660, .ofNat 6759, .negSucc 14700, .ofNat 18797, .negSucc 17105, .ofNat 11664, .negSucc 6041, .ofNat 2362, .negSucc 678, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 6, .negSucc 2, .ofNat 37, .negSucc 65, .ofNat 55, .negSucc 8, .negSucc 54, .ofNat 71, .ofNat 29, .negSucc 31, .negSucc 445, .ofNat 1137, .negSucc 834, .negSucc 1255, .ofNat 3971, .negSucc 4791, .ofNat 2340, .ofNat 1916, .negSucc 4464, .ofNat 2405, .ofNat 4109, .negSucc 11622, .ofNat 15863, .negSucc 14975, .ofNat 10541, .negSucc 5626, .ofNat 2260, .negSucc 663, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 12, .negSucc 17, .ofNat 56, .negSucc 183, .ofNat 387, .negSucc 577, .ofNat 805, .negSucc 1243, .ofNat 1846, .negSucc 2117, .ofNat 1162, .ofNat 2117, .negSucc 8011, .ofNat 14411, .negSucc 17178, .ofNat 13802, .negSucc 6381, .negSucc 256, .ofNat 3123, .negSucc 2808, .ofNat 1476, .negSucc 512, .ofNat 117, .negSucc 15, .ofNat 1]
noncomputable def poly13_37_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .ofNat 5, .negSucc 18, .ofNat 33, .negSucc 43, .ofNat 54, .ofNat 2, .negSucc 235, .ofNat 609, .negSucc 924, .ofNat 1089, .negSucc 1161, .ofNat 1366, .negSucc 2127, .ofNat 3249, .negSucc 2877, .negSucc 947, .ofNat 6796, .negSucc 9616, .ofNat 5774, .ofNat 2409, .negSucc 8516, .ofNat 8339, .negSucc 3405, .negSucc 1577, .ofNat 3567, .negSucc 2912, .ofNat 1491, .negSucc 513, .ofNat 117, .negSucc 15, .ofNat 1]
noncomputable def poly13_37_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 3, .negSucc 8, .ofNat 9, .negSucc 9, .negSucc 0, .ofNat 70, .negSucc 187, .ofNat 271, .negSucc 317, .ofNat 387, .negSucc 432, .ofNat 447, .negSucc 448, .ofNat 115, .ofNat 678, .negSucc 563, .negSucc 2332, .ofNat 6987, .negSucc 8934, .ofNat 5127, .ofNat 1812, .negSucc 6006, .ofNat 4502, .ofNat 335, .negSucc 4140, .ofNat 4828, .negSucc 3352, .ofNat 1595, .negSucc 528, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly13_37_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 2, .negSucc 13, .ofNat 18, .negSucc 4, .negSucc 23, .ofNat 79, .negSucc 173, .ofNat 288, .negSucc 372, .ofNat 340, .negSucc 27, .negSucc 628, .ofNat 1380, .negSucc 1887, .ofNat 2346, .negSucc 3387, .ofNat 4636, .negSucc 3717, .negSucc 1572, .ofNat 9398, .negSucc 13656, .ofNat 9317, .ofNat 2247, .negSucc 14103, .ofNat 19780, .negSucc 17978, .ofNat 12046, .negSucc 6141, .ofNat 2377, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 17, .ofNat 36, .negSucc 30, .negSucc 0, .ofNat 58, .negSucc 169, .ofNat 353, .negSucc 541, .ofNat 570, .negSucc 124, .negSucc 1154, .ofNat 3261, .negSucc 5474, .ofNat 6813, .negSucc 6996, .ofNat 6453, .negSucc 4866, .ofNat 660, .ofNat 6759, .negSucc 14700, .ofNat 18797, .negSucc 17105, .ofNat 11664, .negSucc 6041, .ofNat 2362, .negSucc 678, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 36, .negSucc 114, .ofNat 185, .negSucc 197, .ofNat 208, .negSucc 356, .ofNat 915, .negSucc 2102, .ofNat 3230, .negSucc 2242, .negSucc 2316, .ofNat 8053, .negSucc 9058, .ofNat 1982, .ofNat 8309, .negSucc 11485, .ofNat 1585, .ofNat 16636, .negSucc 31789, .ofNat 35694, .negSucc 28871, .ofNat 17763, .negSucc 8415, .ofNat 3042, .negSucc 814, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly13_37_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 6, .negSucc 2, .ofNat 37, .negSucc 65, .ofNat 55, .negSucc 8, .negSucc 54, .ofNat 71, .ofNat 29, .negSucc 31, .negSucc 445, .ofNat 1137, .negSucc 834, .negSucc 1255, .ofNat 3971, .negSucc 4791, .ofNat 2340, .ofNat 1916, .negSucc 4464, .ofNat 2405, .ofNat 4109, .negSucc 11622, .ofNat 15863, .negSucc 14975, .ofNat 10541, .negSucc 5626, .ofNat 2260, .negSucc 663, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 1, .negSucc 3, .ofNat 2, .ofNat 20, .negSucc 49, .ofNat 52, .negSucc 36, .ofNat 52, .negSucc 161, .ofNat 510, .negSucc 1038, .ofNat 939, .ofNat 903, .negSucc 3992, .ofNat 5323, .negSucc 2164, .negSucc 3669, .ofNat 6124, .negSucc 1149, .negSucc 7918, .ofNat 12894, .negSucc 8859, .negSucc 1180, .ofNat 9873, .negSucc 12484, .ofNat 9803, .negSucc 5478, .ofNat 2242, .negSucc 662, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 12, .negSucc 17, .ofNat 56, .negSucc 183, .ofNat 387, .negSucc 577, .ofNat 805, .negSucc 1243, .ofNat 1846, .negSucc 2117, .ofNat 1162, .ofNat 2117, .negSucc 8011, .ofNat 14411, .negSucc 17178, .ofNat 13802, .negSucc 6381, .negSucc 256, .ofNat 3123, .negSucc 2808, .ofNat 1476, .negSucc 512, .ofNat 117, .negSucc 15, .ofNat 1]
noncomputable def poly13_37_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 4, .negSucc 6, .ofNat 24, .negSucc 26, .ofNat 6, .ofNat 38, .negSucc 87, .ofNat 72, .ofNat 12, .ofNat 49, .negSucc 399, .ofNat 720, .negSucc 401, .negSucc 833, .ofNat 2607, .negSucc 4011, .ofNat 3863, .negSucc 987, .negSucc 4922, .ofNat 11823, .negSucc 14844, .ofNat 9299, .ofNat 4217, .negSucc 18589, .ofNat 25752, .negSucc 23375, .ofNat 15520, .negSucc 7752, .ofNat 2907, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly13_37_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .ofNat 5, .negSucc 18, .ofNat 33, .negSucc 43, .ofNat 54, .ofNat 2, .negSucc 235, .ofNat 609, .negSucc 924, .ofNat 1089, .negSucc 1161, .ofNat 1366, .negSucc 2127, .ofNat 3249, .negSucc 2877, .negSucc 947, .ofNat 6796, .negSucc 9616, .ofNat 5774, .ofNat 2409, .negSucc 8516, .ofNat 8339, .negSucc 3405, .negSucc 1577, .ofNat 3567, .negSucc 2912, .ofNat 1491, .negSucc 513, .ofNat 117, .negSucc 15, .ofNat 1]
noncomputable def poly13_37_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 14, .ofNat 34, .negSucc 31, .ofNat 37, .negSucc 92, .ofNat 130, .negSucc 29, .negSucc 135, .ofNat 5, .ofNat 1147, .negSucc 4172, .ofNat 8594, .negSucc 10947, .ofNat 6739, .ofNat 3373, .negSucc 10658, .ofNat 6174, .ofNat 6987, .negSucc 13035, .negSucc 1629, .ofNat 33848, .negSucc 65531, .ofNat 79148, .negSucc 70607, .ofNat 48997, .negSucc 26857, .ofNat 11594, .negSucc 3873, .ofNat 969, .negSucc 170, .ofNat 19, .negSucc 0]
noncomputable def poly13_37_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 4, .ofNat 0, .ofNat 24, .negSucc 47, .ofNat 61, .negSucc 78, .ofNat 112, .negSucc 242, .ofNat 650, .negSucc 1202, .ofNat 1255, .negSucc 476, .negSucc 213, .negSucc 559, .ofNat 2502, .negSucc 2876, .negSucc 1194, .ofNat 9269, .negSucc 16860, .ofNat 19269, .negSucc 16394, .ofNat 12644, .negSucc 11622, .ofNat 12438, .negSucc 11947, .ofNat 8992, .negSucc 5100, .ofNat 2142, .negSucc 647, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 3, .negSucc 8, .ofNat 9, .negSucc 9, .negSucc 0, .ofNat 70, .negSucc 187, .ofNat 271, .negSucc 317, .ofNat 387, .negSucc 432, .ofNat 447, .negSucc 448, .ofNat 115, .ofNat 678, .negSucc 563, .negSucc 2332, .ofNat 6987, .negSucc 8934, .ofNat 5127, .ofNat 1812, .negSucc 6006, .ofNat 4502, .ofNat 335, .negSucc 4140, .ofNat 4828, .negSucc 3352, .ofNat 1595, .negSucc 528, .ofNat 118, .negSucc 15, .ofNat 1]
noncomputable def poly13_37_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .negSucc 1, .ofNat 2, .negSucc 8, .ofNat 30, .negSucc 59, .ofNat 108, .negSucc 188, .ofNat 248, .negSucc 220, .ofNat 204, .negSucc 387, .ofNat 900, .negSucc 1774, .ofNat 2624, .negSucc 2253, .negSucc 266, .ofNat 3427, .negSucc 3428, .negSucc 1591, .ofNat 7558, .negSucc 6579, .negSucc 5378, .ofNat 23308, .negSucc 36728, .ofNat 38587, .negSucc 30186, .ofNat 18207, .negSucc 8519, .ofNat 3057, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly13_37_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 2, .negSucc 13, .ofNat 18, .negSucc 4, .negSucc 23, .ofNat 79, .negSucc 173, .ofNat 288, .negSucc 372, .ofNat 340, .negSucc 27, .negSucc 628, .ofNat 1380, .negSucc 1887, .ofNat 2346, .negSucc 3387, .ofNat 4636, .negSucc 3717, .negSucc 1572, .ofNat 9398, .negSucc 13656, .ofNat 9317, .ofNat 2247, .negSucc 14103, .ofNat 19780, .negSucc 17978, .ofNat 12046, .negSucc 6141, .ofNat 2377, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 0, .negSucc 11, .ofNat 21, .negSucc 13, .negSucc 3, .ofNat 28, .negSucc 34, .negSucc 15, .ofNat 31, .ofNat 201, .negSucc 626, .ofNat 815, .negSucc 415, .negSucc 452, .ofNat 1271, .negSucc 1355, .ofNat 490, .ofNat 118, .ofNat 1837, .negSucc 7277, .ofNat 13679, .negSucc 16356, .ofNat 12221, .negSucc 2457, .negSucc 8100, .ofNat 14381, .negSucc 14504, .ofNat 10435, .negSucc 5611, .ofNat 2259, .negSucc 663, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s25 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 17, .ofNat 36, .negSucc 30, .negSucc 0, .ofNat 58, .negSucc 169, .ofNat 353, .negSucc 541, .ofNat 570, .negSucc 124, .negSucc 1154, .ofNat 3261, .negSucc 5474, .ofNat 6813, .negSucc 6996, .ofNat 6453, .negSucc 4866, .ofNat 660, .ofNat 6759, .negSucc 14700, .ofNat 18797, .negSucc 17105, .ofNat 11664, .negSucc 6041, .ofNat 2362, .negSucc 678, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s26 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 3, .ofNat 7, .negSucc 9, .ofNat 17, .negSucc 6, .negSucc 67, .ofNat 191, .negSucc 263, .ofNat 263, .negSucc 321, .ofNat 718, .negSucc 1765, .ofNat 3126, .negSucc 2893, .negSucc 1336, .ofNat 8799, .negSucc 13624, .ofNat 9556, .ofNat 2115, .negSucc 11440, .ofNat 8894, .ofNat 5015, .negSucc 20410, .ofNat 27558, .negSucc 24444, .ofNat 15931, .negSucc 7854, .ofNat 2922, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly13_37_s27 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 36, .negSucc 114, .ofNat 185, .negSucc 197, .ofNat 208, .negSucc 356, .ofNat 915, .negSucc 2102, .ofNat 3230, .negSucc 2242, .negSucc 2316, .ofNat 8053, .negSucc 9058, .ofNat 1982, .ofNat 8309, .negSucc 11485, .ofNat 1585, .ofNat 16636, .negSucc 31789, .ofNat 35694, .negSucc 28871, .ofNat 17763, .negSucc 8415, .ofNat 3042, .negSucc 814, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly13_37_s28 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 6, .negSucc 3, .ofNat 35, .negSucc 58, .ofNat 51, .negSucc 12, .negSucc 42, .ofNat 51, .ofNat 59, .negSucc 105, .negSucc 205, .ofNat 566, .ofNat 130, .negSucc 2638, .ofNat 6020, .negSucc 7881, .ofNat 6304, .negSucc 1363, .negSucc 5419, .ofNat 12534, .negSucc 18313, .ofNat 19967, .negSucc 15117, .ofNat 5208, .ofNat 4416, .negSucc 9006, .ofNat 8192, .negSucc 4948, .ofNat 2124, .negSucc 646, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s29 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .ofNat 0, .negSucc 5, .ofNat 9, .ofNat 16, .negSucc 53, .ofNat 64, .negSucc 56, .ofNat 82, .negSucc 235, .ofNat 750, .negSucc 1609, .ofNat 1904, .negSucc 479, .negSucc 1943, .ofNat 2233, .ofNat 1799, .negSucc 6949, .ofNat 5169, .ofNat 8979, .negSucc 30341, .ofNat 44484, .negSucc 39840, .ofNat 19003, .ofNat 3748, .negSucc 15864, .ofNat 15735, .negSucc 9763, .ofNat 4231, .negSucc 1292, .ofNat 268, .negSucc 33, .ofNat 2]
noncomputable def poly13_37_s30 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 4, .ofNat 1, .ofNat 2, .negSucc 6, .ofNat 31, .negSucc 71, .ofNat 123, .negSucc 213, .ofNat 328, .negSucc 349, .ofNat 282, .negSucc 348, .ofNat 734, .negSucc 1422, .ofNat 2192, .negSucc 2298, .ofNat 724, .ofNat 2123, .negSucc 3368, .ofNat 352, .ofNat 4938, .negSucc 5783, .negSucc 2975, .ofNat 18651, .negSucc 32021, .ofNat 35390, .negSucc 28652, .ofNat 17690, .negSucc 8402, .ofNat 3041, .negSucc 814, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly13_37_s31 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 5, .negSucc 8, .ofNat 31, .negSucc 30, .ofNat 2, .ofNat 50, .negSucc 107, .ofNat 102, .negSucc 61, .ofNat 289, .negSucc 970, .ofNat 1685, .negSucc 1784, .ofNat 1215, .negSucc 482, .negSucc 47, .ofNat 583, .negSucc 1942, .ofNat 5206, .negSucc 10599, .ofNat 16745, .negSucc 21681, .ofNat 24401, .negSucc 24714, .ofNat 22372, .negSucc 17443, .ofNat 11235, .negSucc 5763, .ofNat 2277, .negSucc 664, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s32 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 4, .negSucc 6, .ofNat 15, .negSucc 24, .ofNat 45, .negSucc 68, .ofNat 22, .ofNat 150, .negSucc 335, .ofNat 384, .negSucc 341, .ofNat 486, .negSucc 1231, .ofNat 2685, .negSucc 3440, .ofNat 294, .ofNat 8565, .negSucc 18936, .ofNat 21696, .negSucc 11652, .negSucc 5201, .ofNat 16158, .negSucc 13914, .ofNat 2589, .ofNat 8043, .negSucc 11881, .ofNat 9672, .negSucc 5461, .ofNat 2241, .negSucc 662, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s33 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 56, .negSucc 195, .ofNat 383, .negSucc 491, .ofNat 525, .negSucc 707, .ofNat 1515, .negSucc 3571, .ofNat 6585, .negSucc 7679, .ofNat 2505, .ofNat 9107, .negSucc 18682, .ofNat 14528, .ofNat 4842, .negSucc 24006, .ofNat 21425, .ofNat 10874, .negSucc 58461, .ofNat 95499, .negSucc 104491, .ofNat 86756, .negSucc 56882, .ofNat 29782, .negSucc 12392, .ofNat 4026, .negSucc 986, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly13_37_s34 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .negSucc 6, .ofNat 1, .ofNat 43, .negSucc 101, .ofNat 128, .negSucc 108, .ofNat 53, .negSucc 14, .ofNat 127, .negSucc 307, .ofNat 143, .ofNat 218, .ofNat 816, .negSucc 4975, .ofNat 11238, .negSucc 15164, .ofNat 12615, .negSucc 4180, .negSucc 5540, .ofNat 13742, .negSucc 22493, .ofNat 34104, .negSucc 45120, .ofNat 48341, .negSucc 40717, .ofNat 26698, .negSucc 13504, .ofNat 5183, .negSucc 1462, .ofNat 287, .negSucc 34, .ofNat 2]
noncomputable def poly13_37_s35 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 2, .negSucc 8, .ofNat 8, .negSucc 0, .negSucc 4, .ofNat 30, .negSucc 84, .ofNat 150, .negSucc 253, .ofNat 433, .negSucc 558, .ofNat 489, .negSucc 387, .ofNat 529, .negSucc 904, .ofNat 1408, .negSucc 1911, .ofNat 1760, .negSucc 171, .negSucc 2004, .ofNat 2236, .ofNat 374, .negSucc 2367, .negSucc 1368, .ofNat 11591, .negSucc 22657, .ofNat 27486, .negSucc 23921, .ofNat 15639, .negSucc 7768, .ofNat 2908, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly13_37_s36 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 3, .ofNat 9, .negSucc 12, .ofNat 26, .negSucc 47, .ofNat 88, .negSucc 158, .ofNat 174, .ofNat 19, .negSucc 366, .ofNat 577, .negSucc 482, .ofNat 274, .negSucc 465, .ofNat 1710, .negSucc 3546, .ofNat 2472, .ofNat 6700, .negSucc 24014, .ofNat 39148, .negSucc 37560, .ofNat 14805, .ofNat 17183, .negSucc 40108, .ofNat 44519, .negSucc 34471, .ofNat 20196, .negSucc 9149, .ofNat 3190, .negSucc 832, .ofNat 154, .negSucc 17, .ofNat 1]
noncomputable def poly13_37_s37 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 0, .negSucc 11, .ofNat 19, .negSucc 10, .ofNat 0, .ofNat 27, .negSucc 96, .ofNat 190, .negSucc 320, .ofNat 578, .negSucc 872, .ofNat 905, .negSucc 633, .ofNat 363, .negSucc 181, .ofNat 106, .negSucc 740, .ofNat 2409, .negSucc 3502, .ofNat 1654, .ofNat 2756, .negSucc 6073, .ofNat 5612, .negSucc 3177, .ofNat 2924, .negSucc 6233, .ofNat 10218, .negSucc 11286, .ofNat 8857, .negSucc 5083, .ofNat 2141, .negSucc 647, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly13_37_s38 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 2, .negSucc 12, .ofNat 33, .negSucc 31, .ofNat 15, .ofNat 19, .negSucc 105, .ofNat 242, .negSucc 427, .ofNat 790, .negSucc 1331, .ofNat 1635, .negSucc 1295, .ofNat 443, .ofNat 707, .negSucc 1918, .ofNat 1732, .ofNat 1887, .negSucc 7482, .ofNat 8644, .negSucc 382, .negSucc 13041, .ofNat 20040, .negSucc 12966, .negSucc 3933, .ofNat 18857, .negSucc 23473, .ofNat 18616, .negSucc 10559, .ofNat 4383, .negSucc 1310, .ofNat 269, .negSucc 33, .ofNat 2]

noncomputable def poly13_37 : ℕ → List ℤ
  | 0 => poly13_37_s0
  | 1 => poly13_37_s1
  | 2 => poly13_37_s2
  | 3 => poly13_37_s3
  | 4 => poly13_37_s4
  | 5 => poly13_37_s5
  | 6 => poly13_37_s6
  | 7 => poly13_37_s7
  | 8 => poly13_37_s8
  | 9 => poly13_37_s9
  | 10 => poly13_37_s10
  | 11 => poly13_37_s11
  | 12 => poly13_37_s12
  | 13 => poly13_37_s13
  | 14 => poly13_37_s14
  | 15 => poly13_37_s15
  | 16 => poly13_37_s16
  | 17 => poly13_37_s17
  | 18 => poly13_37_s18
  | 19 => poly13_37_s19
  | 20 => poly13_37_s20
  | 21 => poly13_37_s21
  | 22 => poly13_37_s22
  | 23 => poly13_37_s23
  | 24 => poly13_37_s24
  | 25 => poly13_37_s25
  | 26 => poly13_37_s26
  | 27 => poly13_37_s27
  | 28 => poly13_37_s28
  | 29 => poly13_37_s29
  | 30 => poly13_37_s30
  | 31 => poly13_37_s31
  | 32 => poly13_37_s32
  | 33 => poly13_37_s33
  | 34 => poly13_37_s34
  | 35 => poly13_37_s35
  | 36 => poly13_37_s36
  | 37 => poly13_37_s37
  | 38 => poly13_37_s38
  | 39 => []
  | 40 => polyD13_37
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit13_37 : OrbitCert where
  a := 13
  b := 37
  k := 1
  n := 39
  node := node13_37
  win := winIdx13_37
  lose := loseIdx13_37
  dist := dist13_37
  poly := poly13_37
  polyD := polyD13_37

theorem orbit13_37_graph : orbit13_37.checkGraph = true := by
  decide +kernel

theorem orbit13_37_harmonic_part1 :
    (List.range' 0 20).all orbit13_37.harmonicAt = true := by
  decide +kernel

theorem orbit13_37_harmonic_part2 :
    (List.range' 20 19).all orbit13_37.harmonicAt = true := by
  decide +kernel

theorem orbit13_37_harmonic : ∀ i < orbit13_37.n, orbit13_37.harmonicAt i = true := by
  intro i hi
  have hn : orbit13_37.n = 39 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 39)) with h | h
  · exact range'_all_apply orbit13_37_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit13_37_harmonic_part2 (by omega) (by omega)

theorem orbit13_37_excess :
    zpolyEq (orbit13_37.excessPoly 19 32 6)
      (zpolyShift 3 (zpolyMulOneSub2W polyR13_37)) = true := by
  decide +kernel

theorem polyR13_37_bern : bernCert polyR13_37 bernR13_37 = true := by
  decide +kernel

theorem polyD13_37_bern : bernCert polyD13_37 bernD13_37 = true := by
  decide +kernel

theorem polyR13_37_quarter : homogQuarter polyR13_37 = (115794066192623011548, 34) := by
  decide +kernel

theorem polyD13_37_quarter : homogQuarter polyD13_37 = (18200708176828852878628, 37) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{13/37} ⊆ S_{13/37}`: the cap is obstructed. -/
theorem coarseGrid_subset_13_37 :
    CoarseGrid 37 ⊆ ReachableOneSubL ((13 : ℝ) / 37) := by
  have hmem : (13, 37) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (13, 37) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 13/37`. -/
theorem no_schweinsberg_13_37 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((13 : ℝ) / 37) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 13) (b := 37)
    (by omega) (by omega) coarseGrid_subset_13_37

theorem fortune_13_37_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((13 : ℝ) / 37) (1 - ((13 : ℝ) / 37)) := by
  constructor <;> norm_num

theorem stake_13_37_lt_boldStake :
    ((25 : ℝ) / 74) < boldStake ((13 : ℝ) / 37) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_13_37 :
    IsValidStake ((13 : ℝ) / 37) ((1 : ℝ) / 2) ((25 : ℝ) / 74) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR13_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR13_37 w :=
  zpolyEval_pos_of_bernCert polyR13_37_bern hw

lemma polyD13_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD13_37 w :=
  zpolyEval_pos_of_bernCert polyD13_37_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 13/37` at
`(1/2, 25/74)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_13_37_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 37) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((25 : ℝ) / 74) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR13_37 w / zpolyEval polyD13_37 w :=
  orbit13_37.excess_eq orbit13_37_graph orbit13_37_harmonic
    (ix := 19) (ip := 32) (im := 6) (by decide) (by decide) (by decide)
    orbit13_37_excess
    (by rw [show orbit13_37.a = 13 from rfl, show orbit13_37.b = 37 from rfl]; norm_num)
    (by rw [show orbit13_37.node 19 = 37 from rfl, show orbit13_37.M = 74 from rfl]; norm_num)
    (by rw [show orbit13_37.node 32 = 62 from rfl, show orbit13_37.M = 74 from rfl]; norm_num)
    (by rw [show orbit13_37.node 6 = 12 from rfl, show orbit13_37.M = 74 from rfl]; norm_num)
    hw (polyD13_37_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_13_37_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((13 : ℝ) / 37) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((25 : ℝ) / 74) =
      28948516548155752887 / 9100354088414426439314 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_13_37_eq_rat hw hQ, zpolyEval_quarter polyR13_37_quarter,
    zpolyEval_quarter polyD13_37_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `25/74` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_13_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 37) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((25 : ℝ) / 74) := by
  rw [bellmanExcess_13_37_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR13_37_pos hw
  have hD_pos := polyD13_37_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (13/37) w` has strictly positive
one-step Bellman excess at `(1/2, 25/74)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_13_37_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((13 : ℝ) / 37) w) ((1 : ℝ) / 2) ((25 : ℝ) / 74) :=
  bellmanExcess_13_37_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 13/37` (used in `Sturm50`). -/
theorem witness_13_37 :
    ∃ x s : ℝ, x ∈ DyadicOver 37 ∧ s ∈ DyadicOver 37 ∧
      0 < s ∧ s < boldStake ((13 : ℝ) / 37) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 37) w) x s :=
  ⟨((1 : ℝ) / 2), ((25 : ℝ) / 74),
    ⟨1, 37, by push_cast; norm_num⟩,
    ⟨1, 25, by push_cast; norm_num⟩,
    by norm_num, stake_13_37_lt_boldStake, fun _ hw => boldValue_13_37_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 13/37` (used in `Sturm50`). -/
theorem valid_witness_13_37 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((13 : ℝ) / 37) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 37) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((25 : ℝ) / 74), isValidStake_13_37,
    fun _ hw => boldValue_13_37_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

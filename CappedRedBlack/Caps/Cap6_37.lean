module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/37`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 8/37` and stake `s = 5/37` (bold stake `6/37`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 36 states `node i / 37`
(`37 = 2^0 · 37`). Each state's bold value is `poly i / D` with `D` of degree
36; the excess numerator is `w^7 (1 - 2w) R(w)` with `R` of degree 27. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_37 : ℕ → ℕ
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
  | 32 => 33
  | 33 => 34
  | 34 => 35
  | 35 => 36
  | 36 => 0
  | 37 => 37
  | _ => 0

noncomputable def winIdx6_37 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 14
  | 9 => 15
  | 10 => 16
  | 11 => 17
  | 12 => 18
  | 13 => 19
  | 14 => 20
  | 15 => 21
  | 16 => 22
  | 17 => 23
  | 18 => 24
  | 19 => 25
  | 20 => 26
  | 21 => 27
  | 22 => 28
  | 23 => 29
  | 24 => 30
  | 25 => 31
  | 26 => 32
  | 27 => 33
  | 28 => 34
  | 29 => 35
  | 30 => 37
  | 31 => 37
  | 32 => 37
  | 33 => 37
  | 34 => 37
  | 35 => 37
  | _ => 36

noncomputable def loseIdx6_37 : ℕ → ℕ
  | 0 => 36
  | 1 => 36
  | 2 => 36
  | 3 => 36
  | 4 => 36
  | 5 => 36
  | 6 => 0
  | 7 => 1
  | 8 => 2
  | 9 => 3
  | 10 => 4
  | 11 => 5
  | 12 => 6
  | 13 => 7
  | 14 => 8
  | 15 => 9
  | 16 => 10
  | 17 => 11
  | 18 => 12
  | 19 => 13
  | 20 => 14
  | 21 => 15
  | 22 => 16
  | 23 => 17
  | 24 => 18
  | 25 => 19
  | 26 => 20
  | 27 => 21
  | 28 => 22
  | 29 => 23
  | 30 => 24
  | 31 => 26
  | 32 => 28
  | 33 => 30
  | 34 => 32
  | 35 => 34
  | _ => 36

noncomputable def dist6_37 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 3
  | 13 => 3
  | 14 => 3
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 3
  | 23 => 3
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
  | _ => 0

/-- Common denominator `D` (degree 36) of every orbit value. -/
noncomputable def polyD6_37 : List ℤ := [.ofNat 1, .negSucc 20, .ofNat 216, .negSucc 1442, .ofNat 7011, .negSucc 26306, .ofNat 79033, .negSucc 194471, .ofNat 397398, .negSucc 678882, .ofNat 968664, .negSucc 1141064, .ofNat 1073682, .negSucc 732824, .ofNat 219694, .ofNat 273302, .negSucc 574681, .ofNat 630023, .negSucc 510203, .ofNat 337841, .negSucc 202457, .ofNat 127327, .negSucc 92369, .ofNat 73196, .negSucc 60262, .ofNat 53924, .negSucc 52954, .ofNat 51504, .negSucc 44398, .ofNat 31914, .negSucc 18569, .ofNat 8568, .negSucc 3059, .ofNat 816, .negSucc 152, .ofNat 18, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 27). -/
noncomputable def polyR6_37 : List ℤ := [.ofNat 1, .negSucc 17, .ofNat 156, .negSucc 861, .ofNat 3391, .negSucc 10038, .ofNat 23015, .negSucc 41243, .ofNat 57024, .negSucc 57290, .ofNat 32420, .ofNat 12295, .negSucc 53823, .ofNat 64203, .negSucc 31477, .negSucc 29213, .ofNat 85779, .negSucc 112251, .ofNat 104406, .negSucc 76376, .ofNat 45889, .negSucc 23185, .ofNat 9931, .negSucc 3555, .ofNat 1020, .negSucc 216, .ofNat 30, .negSucc 1]

noncomputable def bernR6_37 : List ℕ := [11990, 414580, 6952828, 75344928, 592867488, 3608258784, 17663369984, 71393900672, 242673670912, 702852609024, 1751040071680, 3777733892096, 7089815330816, 11605875605504, 16589326565376, 20696462786560, 22492137848832, 21217105936384, 17279531352064, 12058795966464, 7137747009536, 3534219116544, 1436377153536, 466532433920, 116400324608, 20937965568, 2415919104, 134217728]

noncomputable def bernD6_37 : List ℕ := [14708351, 529500636, 9496295452, 112838793088, 996980048704, 6970588152064, 40084139439232, 194575863315712, 812163517416704, 2954929507059712, 9468016428520448, 26927228113936384, 68386737349201920, 155817029783388160, 319627135198429184, 591795343364947968, 990741874233835520, 1501275447959879680, 2059844420810309632, 2558430148495409152, 2874091338496737280, 2915845975429873664, 2665788577832501248, 2189918923388878848, 1610492162712010752, 1055328963221520384, 612610634516791296, 312747608147755008, 139142907121631232, 53329255999733760, 17346512841342976, 4694221013385216, 1028202285760512, 175105816657920, 21749714386944, 1752346656768, 68719476736]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_37_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 143, .negSucc 788, .ofNat 3202, .negSucc 10170, .ofNat 26282, .negSucc 56689, .ofNat 103972, .negSucc 164549, .ofNat 227917, .negSucc 280652, .ofNat 312678, .negSucc 320217, .ofNat 303474, .negSucc 263502, .ofNat 203405, .negSucc 132128, .ofNat 64434, .negSucc 14525, .negSucc 11494, .ofNat 17638, .negSucc 13357, .ofNat 7051, .negSucc 2734, .ofNat 771, .negSucc 149, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 143, .negSucc 788, .ofNat 3202, .negSucc 10170, .ofNat 26282, .negSucc 56689, .ofNat 103972, .negSucc 164549, .ofNat 227917, .negSucc 280652, .ofNat 312678, .negSucc 320217, .ofNat 303474, .negSucc 263502, .ofNat 203405, .negSucc 132128, .ofNat 64434, .negSucc 14525, .negSucc 11494, .ofNat 17638, .negSucc 13357, .ofNat 7051, .negSucc 2734, .ofNat 771, .negSucc 149, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 51, .ofNat 438, .negSucc 2369, .ofNat 9199, .negSucc 27110, .ofNat 62627, .negSucc 115213, .ofNat 169062, .negSucc 194117, .ofNat 162942, .negSucc 74724, .negSucc 34928, .ofNat 112616, .negSucc 123061, .ofNat 72584, .ofNat 84, .negSucc 55373, .ofNat 77394, .negSucc 73612, .ofNat 58687, .negSucc 42084, .ofNat 27179, .negSucc 15210, .ofNat 7034, .negSucc 2569, .ofNat 708, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly6_37_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 143, .negSucc 788, .ofNat 3202, .negSucc 10170, .ofNat 26282, .negSucc 56689, .ofNat 103972, .negSucc 164549, .ofNat 227917, .negSucc 280652, .ofNat 312678, .negSucc 320217, .ofNat 303474, .negSucc 263502, .ofNat 203405, .negSucc 132128, .ofNat 64434, .negSucc 14525, .negSucc 11494, .ofNat 17638, .negSucc 13357, .ofNat 7051, .negSucc 2734, .ofNat 771, .negSucc 149, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 34, .ofNat 299, .negSucc 1646, .ofNat 6525, .negSucc 19643, .ofNat 46239, .negSucc 85912, .ofNat 124399, .negSucc 132008, .ofNat 77295, .ofNat 48432, .negSucc 215647, .ofNat 368181, .negSucc 456047, .ofNat 462635, .negSucc 405781, .ofNat 318498, .negSucc 229712, .ofNat 156436, .negSucc 104161, .ofNat 69966, .negSucc 47093, .ofNat 30030, .negSucc 16862, .ofNat 7839, .negSucc 2869, .ofNat 787, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 51, .ofNat 438, .negSucc 2369, .ofNat 9199, .negSucc 27110, .ofNat 62627, .negSucc 115213, .ofNat 169062, .negSucc 194117, .ofNat 162942, .negSucc 74724, .negSucc 34928, .ofNat 112616, .negSucc 123061, .ofNat 72584, .ofNat 84, .negSucc 55373, .ofNat 77394, .negSucc 73612, .ofNat 58687, .negSucc 42084, .ofNat 27179, .negSucc 15210, .ofNat 7034, .negSucc 2569, .ofNat 708, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly6_37_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 141, .negSucc 752, .ofNat 2886, .negSucc 8376, .ofNat 18896, .negSucc 33209, .ofNat 43954, .negSucc 37529, .ofNat 181, .ofNat 71850, .negSucc 165901, .ofNat 257371, .negSucc 323305, .ofNat 354134, .negSucc 353696, .ofNat 329659, .negSucc 285835, .ofNat 224030, .negSucc 150886, .ofNat 80019, .negSucc 25974, .negSucc 4109, .ofNat 13437, .negSucc 11252, .ofNat 6146, .negSucc 2420, .ofNat 691, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly6_37_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 143, .negSucc 788, .ofNat 3202, .negSucc 10170, .ofNat 26282, .negSucc 56689, .ofNat 103972, .negSucc 164549, .ofNat 227917, .negSucc 280652, .ofNat 312678, .negSucc 320217, .ofNat 303474, .negSucc 263502, .ofNat 203405, .negSucc 132128, .ofNat 64434, .negSucc 14525, .negSucc 11494, .ofNat 17638, .negSucc 13357, .ofNat 7051, .negSucc 2734, .ofNat 771, .negSucc 149, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 126, .negSucc 649, .ofNat 2479, .negSucc 7495, .ofNat 18794, .negSucc 40094, .ofNat 73397, .negSucc 114405, .ofNat 148365, .negSucc 152778, .ofNat 111329, .negSucc 31625, .negSucc 50731, .ofNat 91985, .negSucc 71269, .ofNat 5961, .ofNat 63046, .negSucc 102240, .ofNat 104902, .negSucc 85669, .ofNat 62002, .negSucc 42291, .ofNat 27134, .negSucc 15499, .ofNat 7378, .negSucc 2763, .ofNat 772, .negSucc 149, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 34, .ofNat 299, .negSucc 1646, .ofNat 6525, .negSucc 19643, .ofNat 46239, .negSucc 85912, .ofNat 124399, .negSucc 132008, .ofNat 77295, .ofNat 48432, .negSucc 215647, .ofNat 368181, .negSucc 456047, .ofNat 462635, .negSucc 405781, .ofNat 318498, .negSucc 229712, .ofNat 156436, .negSucc 104161, .ofNat 69966, .negSucc 47093, .ofNat 30030, .negSucc 16862, .ofNat 7839, .negSucc 2869, .ofNat 787, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 32, .ofNat 262, .negSucc 1316, .ofNat 4649, .negSucc 12065, .ofNat 23300, .negSucc 32591, .ofNat 29223, .negSucc 6754, .negSucc 23467, .ofNat 29639, .ofNat 21787, .negSucc 137027, .ofNat 282324, .negSucc 402239, .ofNat 454241, .negSucc 431005, .ofNat 356562, .negSucc 265704, .ofNat 184834, .negSucc 124483, .ofNat 82802, .negSucc 53535, .ofNat 32108, .negSucc 16914, .ofNat 7459, .negSucc 2636, .ofNat 713, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly6_37_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 51, .ofNat 438, .negSucc 2369, .ofNat 9199, .negSucc 27110, .ofNat 62627, .negSucc 115213, .ofNat 169062, .negSucc 194117, .ofNat 162942, .negSucc 74724, .negSucc 34928, .ofNat 112616, .negSucc 123061, .ofNat 72584, .ofNat 84, .negSucc 55373, .ofNat 77394, .negSucc 73612, .ofNat 58687, .negSucc 42084, .ofNat 27179, .negSucc 15210, .ofNat 7034, .negSucc 2569, .ofNat 708, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly6_37_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 141, .negSucc 753, .ofNat 2904, .negSucc 8536, .ofNat 19828, .negSucc 37200, .ofNat 57327, .negSucc 73982, .ofNat 83153, .negSucc 88811, .ofNat 102620, .negSucc 135095, .ofNat 185264, .negSucc 239196, .ofNat 279199, .negSucc 294032, .ofNat 281141, .negSucc 242877, .ofNat 184647, .negSucc 116543, .ofNat 52985, .negSucc 7140, .negSucc 15695, .ofNat 19743, .negSucc 14262, .ofNat 7365, .negSucc 2814, .ofNat 784, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 142, .negSucc 770, .ofNat 3042, .negSucc 9238, .ofNat 22291, .negSucc 43316, .ofNat 67519, .negSucc 81577, .ofNat 67255, .negSucc 12130, .negSucc 79788, .ofNat 188352, .negSucc 289856, .ofNat 369393, .negSucc 420286, .ofNat 434848, .negSucc 402473, .ofNat 321008, .negSucc 208057, .ofNat 96598, .negSucc 16388, .negSucc 22081, .ofNat 28261, .negSucc 19637, .ofNat 9636, .negSucc 3487, .ofNat 920, .negSucc 167, .ofNat 19, .negSucc 0]
noncomputable def poly6_37_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 123, .negSucc 594, .ofNat 1989, .negSucc 4687, .ofNat 7225, .negSucc 3784, .negSucc 16340, .ofNat 63435, .negSucc 135910, .ofNat 210401, .negSucc 245730, .ofNat 206041, .negSucc 90527, .negSucc 55559, .ofNat 164408, .negSucc 189684, .ofNat 135546, .negSucc 46782, .negSucc 27865, .ofNat 65337, .negSucc 70297, .ofNat 58480, .negSucc 42129, .ofNat 26890, .negSucc 14866, .ofNat 6840, .negSucc 2505, .ofNat 696, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly6_37_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 35, .ofNat 317, .negSucc 1806, .ofNat 7457, .negSucc 23634, .ofNat 59612, .negSucc 122365, .ofNat 207371, .negSucc 292670, .ofNat 345817, .negSucc 344034, .ofNat 292922, .negSucc 225149, .ofNat 176848, .negSucc 161056, .ofNat 161195, .negSucc 148409, .ofNat 105821, .negSucc 40126, .negSucc 25201, .ofNat 66935, .negSucc 76226, .ofNat 61026, .negSucc 37271, .ofNat 17625, .negSucc 6375, .ofNat 1708, .negSucc 318, .ofNat 37, .negSucc 1]
noncomputable def poly6_37_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 34, .ofNat 299, .negSucc 1650, .ofNat 6595, .negSucc 20237, .ofNat 49469, .negSucc 98474, .ofNat 161375, .negSucc 217066, .ofNat 232940, .negSucc 179664, .ofNat 50650, .ofNat 127052, .negSucc 301504, .ofNat 421989, .negSucc 464441, .ofNat 437411, .negSucc 367717, .ofNat 282506, .negSucc 201314, .ofNat 136114, .negSucc 91325, .ofNat 63524, .negSucc 45015, .ofNat 29978, .negSucc 17242, .ofNat 8072, .negSucc 2943, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 54, .ofNat 493, .negSucc 2859, .ofNat 12007, .negSucc 38679, .ofNat 98937, .negSucc 204951, .ofNat 346903, .negSucc 478393, .ofNat 526122, .negSucc 431784, .ofNat 202738, .ofNat 72820, .negSucc 270606, .ofNat 308262, .negSucc 195561, .ofNat 17126, .ofNat 132852, .negSucc 206380, .ofNat 209694, .negSucc 174384, .ofNat 127951, .negSucc 84474, .ofNat 49424, .negSucc 24814, .ofNat 10312, .negSucc 3415, .ofNat 863, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 159, .negSucc 911, .ofNat 3798, .negSucc 12175, .ofNat 31091, .negSucc 64473, .ofNat 109433, .negSucc 151146, .ofNat 164637, .negSucc 126522, .ofNat 30951, .ofNat 102656, .negSucc 238008, .ofNat 341480, .negSucc 398240, .ofNat 413798, .negSucc 402214, .ofNat 372617, .negSucc 325218, .ofNat 258373, .negSucc 177920, .ofNat 98853, .negSucc 37560, .ofNat 2196, .ofNat 10427, .negSucc 10033, .ofNat 5752, .negSucc 2327, .ofNat 677, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly6_37_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 160, .negSucc 930, .ofNat 3974, .negSucc 13229, .ofNat 35664, .negSucc 79769, .ofNat 150491, .negSucc 242239, .ofNat 335777, .negSucc 404597, .ofNat 428781, .negSucc 404978, .ofNat 343039, .negSucc 254298, .ofNat 146690, .negSucc 32059, .negSucc 66939, .ofNat 124445, .negSucc 129097, .ofNat 93567, .negSucc 45521, .ofNat 8914, .ofNat 7852, .negSucc 9851, .ofNat 6130, .negSucc 2566, .ofNat 752, .negSucc 148, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 140, .negSucc 736, .ofNat 2765, .negSucc 7816, .ofNat 17200, .negSucc 30074, .ofNat 42548, .negSucc 50056, .ofNat 51892, .negSucc 52369, .ofNat 55413, .negSucc 58066, .ofNat 52427, .negSucc 36453, .ofNat 21691, .negSucc 26429, .ofNat 58315, .negSucc 103867, .ofNat 137421, .negSucc 141805, .ofNat 120274, .negSucc 89191, .ofNat 62164, .negSucc 42535, .ofNat 27767, .negSucc 16037, .ofNat 7636, .negSucc 2839, .ofNat 785, .negSucc 150, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 37, .ofNat 354, .negSucc 2140, .ofNat 9403, .negSucc 31806, .ofNat 85781, .negSucc 188248, .ofNat 339523, .negSucc 502982, .ofNat 602225, .negSucc 553338, .ofNat 321785, .ofNat 38930, .negSucc 406980, .ofNat 663172, .negSucc 757487, .ofNat 720007, .negSucc 618458, .ofNat 508084, .negSucc 411350, .ofNat 327533, .negSucc 250354, .ofNat 178086, .negSucc 114395, .ofNat 64518, .negSucc 31077, .ofNat 12417, .negSucc 3975, .ofNat 975, .negSucc 170, .ofNat 19, .negSucc 0]
noncomputable def poly6_37_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 36, .ofNat 334, .negSucc 1945, .ofNat 8174, .negSucc 26203, .ofNat 66184, .negSucc 133840, .ofNat 217267, .negSucc 278881, .ofNat 268918, .negSucc 162951, .negSucc 2456, .ofNat 134904, .negSucc 142689, .ofNat 2637, .ofNat 220122, .negSucc 419069, .ofNat 517529, .negSucc 505061, .ofNat 420952, .negSucc 314424, .ofNat 217992, .negSucc 143761, .ofNat 91322, .negSucc 55665, .ofNat 31780, .negSucc 16301, .ofNat 7152, .negSucc 2549, .ofNat 699, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly6_37_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 57, .ofNat 548, .negSucc 3349, .ofNat 14815, .negSucc 50248, .ofNat 135247, .negSucc 294689, .ofNat 524744, .negSucc 762669, .ofNat 889302, .negSucc 788844, .ofNat 440405, .ofNat 33024, .negSucc 418151, .ofNat 543940, .negSucc 391207, .ofNat 89626, .ofNat 188310, .negSucc 339148, .ofNat 360701, .negSucc 306684, .ofNat 228723, .negSucc 153738, .ofNat 91814, .negSucc 47059, .ofNat 19916, .negSucc 6693, .ofNat 1709, .negSucc 310, .ofNat 36, .negSucc 1]
noncomputable def poly6_37_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 177, .negSucc 1069, .ofNat 4693, .negSucc 15833, .ofNat 42532, .negSucc 92838, .ofNat 166462, .negSucc 245674, .ofNat 295947, .negSucc 283658, .ofNat 202916, .negSucc 88775, .negSucc 292, .ofNat 21120, .ofNat 26220, .negSucc 104597, .ofNat 171017, .negSucc 202556, .ofNat 198800, .negSucc 169151, .ofNat 123270, .negSucc 70675, .ofNat 22565, .ofNat 10751, .negSucc 25011, .ofNat 23972, .negSucc 15875, .ofNat 7852, .negSucc 2921, .ofNat 799, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 178, .negSucc 1089, .ofNat 4887, .negSucc 17042, .ofNat 47945, .negSucc 111299, .ofNat 216099, .negSucc 353075, .ofNat 484874, .negSucc 553430, .ofNat 508167, .negSucc 337320, .ofNat 74898, .ofNat 223910, .negSucc 512559, .ofNat 757620, .negSucc 922074, .ofNat 961767, .negSucc 852579, .ofNat 622633, .negSucc 350177, .ofNat 121901, .ofNat 13545, .negSucc 60194, .ofNat 54029, .negSucc 31840, .ofNat 13876, .negSucc 4556, .ofNat 1106, .negSucc 187, .ofNat 20, .negSucc 0]
noncomputable def poly6_37_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 157, .negSucc 875, .ofNat 3483, .negSucc 10400, .ofNat 23877, .negSucc 41987, .ofNat 53558, .negSucc 37500, .negSucc 27883, .ofNat 146976, .negSucc 290898, .ofNat 398065, .negSucc 399344, .ofNat 260115, .negSucc 13276, .negSucc 246397, .ofNat 412408, .negSucc 429098, .ofNat 319750, .negSucc 160722, .ofNat 27071, .ofNat 46443, .negSucc 66613, .ofNat 58074, .negSucc 41252, .ofNat 25719, .negSucc 14070, .ofNat 6506, .negSucc 2416, .ofNat 682, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly6_37_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 39, .ofNat 392, .negSucc 2493, .ofNat 11527, .negSucc 41070, .ofNat 116873, .negSucc 271495, .ofNat 521501, .negSucc 832719, .ofNat 1102267, .negSucc 1191826, .ofNat 1011637, .negSucc 598026, .ofNat 111091, .ofNat 261174, .negSucc 419582, .ofNat 397755, .negSucc 308853, .ofNat 253853, .negSucc 265402, .ofNat 312608, .negSucc 342491, .ofNat 321248, .negSucc 251648, .ofNat 162816, .negSucc 85974, .ofNat 36418, .negSucc 12059, .ofNat 3002, .negSucc 526, .ofNat 58, .negSucc 2]
noncomputable def poly6_37_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 38, .ofNat 371, .negSucc 2279, .ofNat 10124, .negSucc 34449, .ofNat 93017, .negSucc 203547, .ofNat 365211, .negSucc 538731, .ofNat 647360, .negSucc 612958, .ofNat 410148, .negSucc 95410, .negSucc 219091, .ofNat 431194, .negSucc 503371, .ofNat 467361, .negSucc 384323, .ofNat 300067, .negSucc 229271, .ofNat 169396, .negSucc 119436, .ofNat 83678, .negSucc 63527, .ofNat 52874, .negSucc 43213, .ofNat 30919, .negSucc 18162, .ofNat 8466, .negSucc 3044, .ofNat 815, .negSucc 152, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 60, .ofNat 606, .negSucc 3897, .ofNat 18168, .negSucc 65115, .ofNat 185934, .negSucc 432306, .ofNat 828633, .negSucc 1314524, .ofNat 1714599, .negSucc 1793360, .ofNat 1398312, .negSucc 601498, .negSucc 288233, .ofNat 887367, .negSucc 970076, .ofNat 593450, .negSucc 24377, .negSucc 454874, .ofNat 699934, .negSucc 722759, .ofNat 612802, .negSucc 456074, .ofNat 304240, .negSucc 180958, .ofNat 94155, .negSucc 41820, .ofNat 15437, .negSucc 4589, .ofNat 1055, .negSucc 175, .ofNat 19, .negSucc 0]
noncomputable def poly6_37_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 19, .ofNat 196, .negSucc 1246, .ofNat 5764, .negSucc 20543, .ofNat 58506, .negSucc 136105, .ofNat 262027, .negSucc 419581, .ofNat 556527, .negSucc 599442, .ofNat 494076, .negSucc 246249, .negSucc 71997, .ofNat 361785, .negSucc 553268, .ofNat 635123, .negSucc 641021, .ofNat 613456, .negSucc 576031, .ofNat 528684, .negSucc 460321, .ofNat 365618, .negSucc 254208, .ofNat 147165, .negSucc 64768, .ofNat 15741, .ofNat 4585, .negSucc 7933, .ofNat 5158, .negSucc 2205, .ofNat 661, .negSucc 134, .ofNat 17, .negSucc 0]
noncomputable def poly6_37_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 19, .ofNat 197, .negSucc 1267, .ofNat 5978, .negSucc 21947, .ofNat 65149, .negSucc 160193, .ofNat 331533, .negSucc 583336, .ofNat 877605, .negSucc 1131447, .ofNat 1248542, .negSucc 1170699, .ofNat 908658, .negSucc 524107, .ofNat 84778, .ofNat 356631, .negSucc 743324, .ofNat 996647, .negSucc 1043964, .ofNat 876176, .negSucc 572842, .ofNat 260990, .negSucc 40890, .negSucc 59132, .ofNat 71733, .negSucc 47822, .ofNat 22573, .negSucc 7875, .ofNat 2007, .negSucc 354, .ofNat 39, .negSucc 1]
noncomputable def poly6_37_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 18, .ofNat 175, .negSucc 1032, .ofNat 4360, .negSucc 13902, .ofNat 34459, .negSucc 67004, .ofNat 100833, .negSucc 110123, .ofNat 64721, .ofNat 45027, .negSucc 186636, .ofNat 290282, .negSucc 285864, .ofNat 149621, .ofNat 75604, .negSucc 304542, .ofNat 460529, .negSucc 513843, .ofNat 481933, .negSucc 402011, .ofNat 306298, .negSucc 215636, .ofNat 142852, .negSucc 93281, .ofNat 63447, .negSucc 44583, .ofNat 29734, .negSucc 17167, .ofNat 8059, .negSucc 2942, .ofNat 800, .negSucc 151, .ofNat 18, .negSucc 0]
noncomputable def poly6_37_s33 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 41, .ofNat 432, .negSucc 2885, .ofNat 14022, .negSucc 52614, .ofNat 158083, .negSucc 389083, .ofNat 795531, .negSucc 1360491, .ofNat 1944773, .negSucc 2297034, .ofNat 2167201, .negSucc 1473150, .ofNat 393946, .ofNat 707085, .negSucc 1489735, .ofNat 1818415, .negSucc 1786348, .ofNat 1592319, .negSucc 1391945, .ofNat 1232043, .negSucc 1081375, .ofNat 899136, .negSucc 680089, .ofNat 455298, .negSucc 264888, .ofNat 132014, .negSucc 55554, .ofNat 19395, .negSucc 5477, .ofNat 1204, .negSucc 192, .ofNat 20, .negSucc 0]
noncomputable def poly6_37_s34 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 40, .ofNat 410, .negSucc 2650, .ofNat 12404, .negSucc 44569, .ofNat 127395, .negSucc 295935, .ofNat 565236, .negSucc 889839, .ofNat 1143509, .negSucc 1160758, .ofNat 842018, .negSucc 255905, .negSucc 356452, .ofNat 708788, .negSucc 648698, .ofNat 249876, .ofNat 254868, .negSucc 636531, .ofNat 793319, .negSucc 756617, .ofNat 615940, .negSucc 448738, .ofNat 298226, .negSucc 182209, .ofNat 103774, .negSucc 56526, .ofNat 29919, .negSucc 14987, .ofNat 6657, .negSucc 2433, .ofNat 683, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly6_37_s35 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 63, .ofNat 667, .negSucc 4503, .ofNat 22066, .negSucc 83280, .ofNat 250998, .negSucc 617802, .ofNat 1258570, .negSucc 2133958, .ofNat 3002013, .negSucc 3445332, .ofNat 3076459, .negSucc 1830748, .ofNat 119147, .ofNat 1338543, .negSucc 1932168, .ofNat 1528598, .negSucc 505211, .negSucc 553558, .ofNat 1227393, .negSucc 1422609, .ofNat 1280188, .negSucc 991482, .ofNat 686702, .negSucc 426511, .ofNat 233029, .negSucc 108796, .ofNat 42047, .negSucc 12992, .ofNat 3075, .negSucc 522, .ofNat 57, .negSucc 2]

noncomputable def poly6_37 : ℕ → List ℤ
  | 0 => poly6_37_s0
  | 1 => poly6_37_s1
  | 2 => poly6_37_s2
  | 3 => poly6_37_s3
  | 4 => poly6_37_s4
  | 5 => poly6_37_s5
  | 6 => poly6_37_s6
  | 7 => poly6_37_s7
  | 8 => poly6_37_s8
  | 9 => poly6_37_s9
  | 10 => poly6_37_s10
  | 11 => poly6_37_s11
  | 12 => poly6_37_s12
  | 13 => poly6_37_s13
  | 14 => poly6_37_s14
  | 15 => poly6_37_s15
  | 16 => poly6_37_s16
  | 17 => poly6_37_s17
  | 18 => poly6_37_s18
  | 19 => poly6_37_s19
  | 20 => poly6_37_s20
  | 21 => poly6_37_s21
  | 22 => poly6_37_s22
  | 23 => poly6_37_s23
  | 24 => poly6_37_s24
  | 25 => poly6_37_s25
  | 26 => poly6_37_s26
  | 27 => poly6_37_s27
  | 28 => poly6_37_s28
  | 29 => poly6_37_s29
  | 30 => poly6_37_s30
  | 31 => poly6_37_s31
  | 32 => poly6_37_s32
  | 33 => poly6_37_s33
  | 34 => poly6_37_s34
  | 35 => poly6_37_s35
  | 36 => []
  | 37 => polyD6_37
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_37 : OrbitCert where
  a := 6
  b := 37
  k := 0
  n := 36
  node := node6_37
  win := winIdx6_37
  lose := loseIdx6_37
  dist := dist6_37
  poly := poly6_37
  polyD := polyD6_37

theorem orbit6_37_graph : orbit6_37.checkGraph = true := by
  decide +kernel

theorem orbit6_37_harmonic_part1 :
    (List.range' 0 20).all orbit6_37.harmonicAt = true := by
  decide +kernel

theorem orbit6_37_harmonic_part2 :
    (List.range' 20 16).all orbit6_37.harmonicAt = true := by
  decide +kernel

theorem orbit6_37_harmonic : ∀ i < orbit6_37.n, orbit6_37.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_37.n = 36 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 36)) with h | h
  · exact range'_all_apply orbit6_37_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit6_37_harmonic_part2 (by omega) (by omega)

theorem orbit6_37_excess :
    zpolyEq (orbit6_37.excessPoly 7 12 2)
      (zpolyShift 7 (zpolyMulOneSub2W polyR6_37)) = true := by
  decide +kernel

theorem polyR6_37_bern : bernCert polyR6_37 bernR6_37 = true := by
  decide +kernel

theorem polyD6_37_bern : bernCert polyD6_37 bernD6_37 = true := by
  decide +kernel

theorem polyR6_37_quarter : homogQuarter polyR6_37 = (593245827590040, 28) := by
  decide +kernel

theorem polyD6_37_quarter : homogQuarter polyD6_37 = (90955548739270752988, 37) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/37} ⊆ S_{6/37}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_37 :
    CoarseGrid 37 ⊆ ReachableOneSubL ((6 : ℝ) / 37) := by
  have hmem : (6, 37) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 37) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/37`. -/
theorem no_schweinsberg_6_37 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 37) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 37)
    (by omega) (by omega) coarseGrid_subset_6_37

theorem fortune_6_37_mem :
    ((8 : ℝ) / 37) ∈ Set.Ioo ((6 : ℝ) / 37) (1 - ((6 : ℝ) / 37)) := by
  constructor <;> norm_num

theorem stake_6_37_lt_boldStake :
    ((5 : ℝ) / 37) < boldStake ((6 : ℝ) / 37) ((8 : ℝ) / 37) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_37 :
    IsValidStake ((6 : ℝ) / 37) ((8 : ℝ) / 37) ((5 : ℝ) / 37) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_37 w :=
  zpolyEval_pos_of_bernCert polyR6_37_bern hw

lemma polyD6_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_37 w :=
  zpolyEval_pos_of_bernCert polyD6_37_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/37` at
`(8/37, 5/37)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_37_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 37) w Q) :
    bellmanExcess w Q ((8 : ℝ) / 37) ((5 : ℝ) / 37) =
      w ^ 7 * (1 - 2 * w) * zpolyEval polyR6_37 w / zpolyEval polyD6_37 w :=
  orbit6_37.excess_eq orbit6_37_graph orbit6_37_harmonic
    (ix := 7) (ip := 12) (im := 2) (by decide) (by decide) (by decide)
    orbit6_37_excess
    (by rw [show orbit6_37.a = 6 from rfl, show orbit6_37.b = 37 from rfl]; norm_num)
    (by rw [show orbit6_37.node 7 = 8 from rfl, show orbit6_37.M = 37 from rfl]; norm_num)
    (by rw [show orbit6_37.node 12 = 13 from rfl, show orbit6_37.M = 37 from rfl]; norm_num)
    (by rw [show orbit6_37.node 2 = 3 from rfl, show orbit6_37.M = 37 from rfl]; norm_num)
    hw (polyD6_37_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_37_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 37) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((8 : ℝ) / 37) ((5 : ℝ) / 37) =
      1186491655180080 / 22738887184817688247 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_37_eq_rat hw hQ, zpolyEval_quarter polyR6_37_quarter,
    zpolyEval_quarter polyD6_37_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `5/37` strictly beats bold play at `8/37`. -/
theorem bellmanExcess_6_37_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 37) w Q) :
    0 < bellmanExcess w Q ((8 : ℝ) / 37) ((5 : ℝ) / 37) := by
  rw [bellmanExcess_6_37_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_37_pos hw
  have hD_pos := polyD6_37_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/37) w` has strictly positive
one-step Bellman excess at `(8/37, 5/37)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_37_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 37) w) ((8 : ℝ) / 37) ((5 : ℝ) / 37) :=
  bellmanExcess_6_37_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/37` (used in `Sturm50`). -/
theorem witness_6_37 :
    ∃ x s : ℝ, x ∈ DyadicOver 37 ∧ s ∈ DyadicOver 37 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 37) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 37) w) x s :=
  ⟨((8 : ℝ) / 37), ((5 : ℝ) / 37),
    ⟨0, 8, by push_cast; norm_num⟩,
    ⟨0, 5, by push_cast; norm_num⟩,
    by norm_num, stake_6_37_lt_boldStake, fun _ hw => boldValue_6_37_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/37` (used in `Sturm50`). -/
theorem valid_witness_6_37 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 37) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 37) w) x s :=
  ⟨((8 : ℝ) / 37), ⟨by norm_num, by norm_num⟩, ((5 : ℝ) / 37), isValidStake_6_37,
    fun _ hw => boldValue_6_37_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

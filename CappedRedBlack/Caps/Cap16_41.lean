module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 16/41`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 177/328` and stake `s = 127/328` (bold stake `16/41`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 45 states `node i / 328`
(`328 = 2^3 · 41`). Each state's bold value is `poly i / D` with `D` of degree
34; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 33. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node16_41 : ℕ → ℕ
  | 0 => 8
  | 1 => 16
  | 2 => 24
  | 3 => 32
  | 4 => 48
  | 5 => 49
  | 6 => 50
  | 7 => 56
  | 8 => 64
  | 9 => 68
  | 10 => 72
  | 11 => 88
  | 12 => 96
  | 13 => 98
  | 14 => 100
  | 15 => 104
  | 16 => 112
  | 17 => 120
  | 18 => 128
  | 19 => 136
  | 20 => 144
  | 21 => 152
  | 22 => 176
  | 23 => 177
  | 24 => 184
  | 25 => 192
  | 26 => 196
  | 27 => 200
  | 28 => 208
  | 29 => 216
  | 30 => 224
  | 31 => 232
  | 32 => 236
  | 33 => 240
  | 34 => 256
  | 35 => 264
  | 36 => 272
  | 37 => 280
  | 38 => 282
  | 39 => 296
  | 40 => 304
  | 41 => 305
  | 42 => 312
  | 43 => 320
  | 44 => 324
  | 45 => 0
  | 46 => 328
  | _ => 0

noncomputable def winIdx16_41 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 8
  | 4 => 12
  | 5 => 13
  | 6 => 14
  | 7 => 16
  | 8 => 18
  | 9 => 19
  | 10 => 20
  | 11 => 22
  | 12 => 25
  | 13 => 26
  | 14 => 27
  | 15 => 28
  | 16 => 30
  | 17 => 33
  | 18 => 34
  | 19 => 35
  | 20 => 36
  | 21 => 37
  | 22 => 40
  | 23 => 41
  | 24 => 42
  | 25 => 43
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

noncomputable def loseIdx16_41 : ℕ → ℕ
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
  | 18 => 45
  | 19 => 0
  | 20 => 1
  | 21 => 2
  | 22 => 4
  | 23 => 5
  | 24 => 7
  | 25 => 8
  | 26 => 9
  | 27 => 10
  | 28 => 11
  | 29 => 15
  | 30 => 17
  | 31 => 19
  | 32 => 20
  | 33 => 21
  | 34 => 24
  | 35 => 27
  | 36 => 29
  | 37 => 31
  | 38 => 32
  | 39 => 35
  | 40 => 37
  | 41 => 38
  | 42 => 39
  | 43 => 42
  | 44 => 43
  | _ => 45

noncomputable def dist16_41 : ℕ → ℕ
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

/-- Common denominator `D` (degree 34) of every orbit value. -/
noncomputable def polyD16_41 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 1, .ofNat 13, .negSucc 34, .ofNat 44, .ofNat 0, .negSucc 101, .ofNat 212, .negSucc 286, .ofNat 360, .negSucc 521, .ofNat 878, .negSucc 1566, .ofNat 2756, .negSucc 4578, .ofNat 7274, .negSucc 11477, .ofNat 17915, .negSucc 26103, .ofNat 33397, .negSucc 36126, .ofNat 32410, .negSucc 23829, .ofNat 14197, .negSucc 6747, .ofNat 2500, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 33). -/
noncomputable def polyR16_41 : List ℤ := [.ofNat 1, .negSucc 5, .ofNat 16, .negSucc 27, .ofNat 35, .negSucc 13, .negSucc 56, .ofNat 158, .negSucc 272, .ofNat 454, .negSucc 724, .ofNat 945, .negSucc 857, .ofNat 229, .ofNat 1275, .negSucc 4493, .ofNat 10960, .negSucc 22659, .ofNat 41941, .negSucc 71125, .ofNat 109994, .negSucc 151763, .ofNat 182636, .negSucc 188563, .ofNat 165118, .negSucc 121436, .ofNat 74210, .negSucc 37167, .ofNat 14975, .negSucc 4726, .ofNat 1124, .negSucc 188, .ofNat 20, .negSucc 0]

noncomputable def bernR16_41 : List ℕ := [51682499, 2454181952, 53672263052, 731715952416, 7053358833904, 51521487551712, 297878457839360, 1404231967848704, 5513661456404224, 18319830261218304, 52133639372656640, 128254009784950784, 274736814027964416, 515324823960207360, 849979829945630720, 1236669920981975040, 1590523037525737472, 1810494044090400768, 1824656557618495488, 1627335380868530176, 1282585088802947072, 891242336799948800, 544161833108373504, 290577114564919296, 134869502776049664, 53972117946892288, 18425439227740160, 5291098926743552, 1253928586969088, 238776022466560, 35119947579392, 3745211482112, 257698037760, 8589934592]

noncomputable def bernD16_41 : List ℕ := [17172983619, 583881443046, 9634083244836, 102764395882560, 796433756137600, 4778678573570304, 23097392635066432, 92391629231254784, 311829456125362176, 900864571494910464, 2252223909426066432, 4914081947043790848, 9418921825135292416, 15940149315362799616, 23910844242816401408, 31881892591484960768, 37860571323137130496, 40088432295043792896, 37861918547877822464, 31884154839885676544, 23913376565237383168, 15942384386450653184, 9420557535338823680, 4915094283893080064, 2252757676284968960, 901104510670209024, 311921051422425088, 92421085852598272, 23105274248167424, 4780401679663104, 796733613277184, 102804337197056, 9637906612224, 584115552256, 17179869184]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly16_41_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 8, .ofNat 11, .negSucc 14, .ofNat 15, .negSucc 4, .negSucc 7, .ofNat 37, .negSucc 126, .ofNat 297, .negSucc 492, .ofNat 664, .negSucc 965, .ofNat 1982, .negSucc 4768, .ofNat 10378, .negSucc 18624, .ofNat 27017, .negSucc 31601, .ofNat 29822, .negSucc 22671, .ofNat 13807, .negSucc 6654, .ofNat 2486, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 8, .ofNat 11, .negSucc 14, .ofNat 15, .negSucc 4, .negSucc 7, .ofNat 37, .negSucc 126, .ofNat 297, .negSucc 492, .ofNat 664, .negSucc 965, .ofNat 1982, .negSucc 4768, .ofNat 10378, .negSucc 18624, .ofNat 27017, .negSucc 31601, .ofNat 29822, .negSucc 22671, .ofNat 13807, .negSucc 6654, .ofNat 2486, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 15, .negSucc 27, .ofNat 39, .negSucc 30, .negSucc 21, .ofNat 166, .negSucc 437, .ofNat 798, .negSucc 1114, .ofNat 1264, .negSucc 1243, .ofNat 1116, .negSucc 789, .ofNat 112, .ofNat 595, .negSucc 278, .negSucc 2089, .ofNat 6293, .negSucc 10516, .ofNat 12519, .negSucc 11349, .ofNat 7994, .negSucc 4366, .ofNat 1820, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 8, .ofNat 11, .negSucc 14, .ofNat 15, .negSucc 4, .negSucc 7, .ofNat 37, .negSucc 126, .ofNat 297, .negSucc 492, .ofNat 664, .negSucc 965, .ofNat 1982, .negSucc 4768, .ofNat 10378, .negSucc 18624, .ofNat 27017, .negSucc 31601, .ofNat 29822, .negSucc 22671, .ofNat 13807, .negSucc 6654, .ofNat 2486, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 15, .negSucc 27, .ofNat 39, .negSucc 30, .negSucc 21, .ofNat 166, .negSucc 437, .ofNat 798, .negSucc 1114, .ofNat 1264, .negSucc 1243, .ofNat 1116, .negSucc 789, .ofNat 112, .ofNat 595, .negSucc 278, .negSucc 2089, .ofNat 6293, .negSucc 10516, .ofNat 12519, .negSucc 11349, .ofNat 7994, .negSucc 4366, .ofNat 1820, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 12, .ofNat 19, .negSucc 23, .ofNat 28, .negSucc 18, .negSucc 37, .ofNat 203, .negSucc 554, .ofNat 1065, .negSucc 1454, .ofNat 1362, .negSucc 709, .negSucc 234, .ofNat 1417, .negSucc 3743, .ofNat 9290, .negSucc 20583, .ofNat 38911, .negSucc 61798, .ofNat 81574, .negSucc 88167, .ofNat 76034, .negSucc 49375, .ofNat 19970, .ofNat 973, .negSucc 9518, .ofNat 9044, .negSucc 5337, .ofNat 2225, .negSucc 661, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 1, .negSucc 1, .ofNat 7, .negSucc 13, .ofNat 18, .negSucc 22, .ofNat 50, .negSucc 109, .ofNat 187, .negSucc 238, .ofNat 219, .negSucc 103, .negSucc 100, .ofNat 310, .negSucc 230, .negSucc 630, .ofNat 2852, .negSucc 7098, .ofNat 13922, .negSucc 22737, .ofNat 30875, .negSucc 34539, .ofNat 31616, .negSucc 23530, .ofNat 14118, .negSucc 6734, .ofNat 2499, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 2, .negSucc 4, .ofNat 22, .negSucc 51, .ofNat 103, .negSucc 153, .ofNat 149, .negSucc 37, .negSucc 237, .ofNat 938, .negSucc 2612, .ofNat 5650, .negSucc 9612, .ofNat 13244, .negSucc 15078, .ofNat 13916, .negSucc 9110, .ofNat 1181, .ofNat 7693, .negSucc 14324, .ofNat 16391, .negSucc 13971, .ofNat 9267, .negSucc 4807, .ofNat 1924, .negSucc 574, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 8, .ofNat 11, .negSucc 14, .ofNat 15, .negSucc 4, .negSucc 7, .ofNat 37, .negSucc 126, .ofNat 297, .negSucc 492, .ofNat 664, .negSucc 965, .ofNat 1982, .negSucc 4768, .ofNat 10378, .negSucc 18624, .ofNat 27017, .negSucc 31601, .ofNat 29822, .negSucc 22671, .ofNat 13807, .negSucc 6654, .ofNat 2486, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 3, .ofNat 1, .ofNat 12, .negSucc 35, .ofNat 65, .negSucc 101, .ofNat 147, .negSucc 179, .ofNat 192, .negSucc 168, .ofNat 7, .ofNat 461, .negSucc 1308, .ofNat 2446, .negSucc 3737, .ofNat 5304, .negSucc 7846, .ofNat 12470, .negSucc 19459, .ofNat 26897, .negSucc 31109, .ofNat 29406, .negSucc 22464, .ofNat 13742, .negSucc 6642, .ofNat 2485, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 5, .negSucc 6, .negSucc 1, .ofNat 10, .ofNat 16, .negSucc 93, .ofNat 195, .negSucc 255, .ofNat 250, .negSucc 213, .ofNat 207, .negSucc 360, .ofNat 975, .negSucc 2411, .ofNat 5019, .negSucc 9353, .ofNat 16046, .negSucc 24606, .ofNat 32372, .negSucc 35564, .ofNat 32178, .negSucc 23762, .ofNat 14185, .negSucc 6746, .ofNat 2500, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .negSucc 0, .negSucc 2, .ofNat 9, .negSucc 22, .ofNat 56, .negSucc 89, .ofNat 71, .ofNat 21, .negSucc 86, .negSucc 17, .ofNat 304, .negSucc 651, .ofNat 915, .negSucc 831, .ofNat 152, .ofNat 794, .negSucc 1133, .ofNat 719, .negSucc 914, .ofNat 3209, .negSucc 7071, .ofNat 10035, .negSucc 10101, .ofNat 7555, .negSucc 4262, .ofNat 1805, .negSucc 558, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 15, .negSucc 27, .ofNat 39, .negSucc 30, .negSucc 21, .ofNat 166, .negSucc 437, .ofNat 798, .negSucc 1114, .ofNat 1264, .negSucc 1243, .ofNat 1116, .negSucc 789, .ofNat 112, .ofNat 595, .negSucc 278, .negSucc 2089, .ofNat 6293, .negSucc 10516, .ofNat 12519, .negSucc 11349, .ofNat 7994, .negSucc 4366, .ofNat 1820, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 12, .ofNat 19, .negSucc 23, .ofNat 28, .negSucc 18, .negSucc 37, .ofNat 203, .negSucc 554, .ofNat 1065, .negSucc 1454, .ofNat 1362, .negSucc 709, .negSucc 234, .ofNat 1417, .negSucc 3743, .ofNat 9290, .negSucc 20583, .ofNat 38911, .negSucc 61798, .ofNat 81574, .negSucc 88167, .ofNat 76034, .negSucc 49375, .ofNat 19970, .ofNat 973, .negSucc 9518, .ofNat 9044, .negSucc 5337, .ofNat 2225, .negSucc 661, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 1, .negSucc 1, .ofNat 7, .negSucc 13, .ofNat 18, .negSucc 22, .ofNat 50, .negSucc 109, .ofNat 187, .negSucc 238, .ofNat 219, .negSucc 103, .negSucc 100, .ofNat 310, .negSucc 230, .negSucc 630, .ofNat 2852, .negSucc 7098, .ofNat 13922, .negSucc 22737, .ofNat 30875, .negSucc 34539, .ofNat 31616, .negSucc 23530, .ofNat 14118, .negSucc 6734, .ofNat 2499, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 3, .ofNat 0, .negSucc 1, .ofNat 10, .negSucc 18, .ofNat 44, .negSucc 101, .ofNat 161, .negSucc 151, .ofNat 104, .negSucc 217, .ofNat 682, .negSucc 1477, .ofNat 2445, .negSucc 3313, .ofNat 3740, .negSucc 3936, .ofNat 5346, .negSucc 9624, .ofNat 16281, .negSucc 21979, .ofNat 23116, .negSucc 19019, .ofNat 12273, .negSucc 6172, .ofNat 2379, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 2, .negSucc 4, .ofNat 22, .negSucc 51, .ofNat 103, .negSucc 153, .ofNat 149, .negSucc 37, .negSucc 237, .ofNat 938, .negSucc 2612, .ofNat 5650, .negSucc 9612, .ofNat 13244, .negSucc 15078, .ofNat 13916, .negSucc 9110, .ofNat 1181, .ofNat 7693, .negSucc 14324, .ofNat 16391, .negSucc 13971, .ofNat 9267, .negSucc 4807, .ofNat 1924, .negSucc 574, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 5, .ofNat 16, .negSucc 33, .ofNat 56, .negSucc 62, .ofNat 42, .ofNat 4, .negSucc 131, .ofNat 594, .negSucc 1731, .ofNat 3558, .negSucc 5532, .ofNat 6833, .negSucc 6678, .ofNat 4481, .negSucc 50, .negSucc 6143, .ofNat 13027, .negSucc 19212, .ofNat 23282, .negSucc 24086, .ofNat 21307, .negSucc 15910, .ofNat 9843, .negSucc 4928, .ofNat 1940, .negSucc 575, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 8, .ofNat 11, .negSucc 14, .ofNat 15, .negSucc 4, .negSucc 7, .ofNat 37, .negSucc 126, .ofNat 297, .negSucc 492, .ofNat 664, .negSucc 965, .ofNat 1982, .negSucc 4768, .ofNat 10378, .negSucc 18624, .ofNat 27017, .negSucc 31601, .ofNat 29822, .negSucc 22671, .ofNat 13807, .negSucc 6654, .ofNat 2486, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 3, .ofNat 1, .ofNat 12, .negSucc 35, .ofNat 65, .negSucc 101, .ofNat 147, .negSucc 179, .ofNat 192, .negSucc 168, .ofNat 7, .ofNat 461, .negSucc 1308, .ofNat 2446, .negSucc 3737, .ofNat 5304, .negSucc 7846, .ofNat 12470, .negSucc 19459, .ofNat 26897, .negSucc 31109, .ofNat 29406, .negSucc 22464, .ofNat 13742, .negSucc 6642, .ofNat 2485, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 5, .negSucc 6, .negSucc 1, .ofNat 10, .ofNat 16, .negSucc 93, .ofNat 195, .negSucc 255, .ofNat 250, .negSucc 213, .ofNat 207, .negSucc 360, .ofNat 975, .negSucc 2411, .ofNat 5019, .negSucc 9353, .ofNat 16046, .negSucc 24606, .ofNat 32372, .negSucc 35564, .ofNat 32178, .negSucc 23762, .ofNat 14185, .negSucc 6746, .ofNat 2500, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 11, .negSucc 22, .ofNat 35, .negSucc 40, .ofNat 36, .negSucc 3, .negSucc 135, .ofNat 560, .negSucc 1383, .ofNat 2461, .negSucc 3431, .ofNat 3923, .negSucc 3633, .ofNat 2414, .negSucc 392, .negSucc 1957, .ofNat 3795, .negSucc 3939, .ofNat 1427, .ofNat 3444, .negSucc 8645, .ofNat 11570, .negSucc 10996, .ofNat 7904, .negSucc 4352, .ofNat 1819, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .negSucc 0, .negSucc 2, .ofNat 9, .negSucc 22, .ofNat 56, .negSucc 89, .ofNat 71, .ofNat 21, .negSucc 86, .negSucc 17, .ofNat 304, .negSucc 651, .ofNat 915, .negSucc 831, .ofNat 152, .ofNat 794, .negSucc 1133, .ofNat 719, .negSucc 914, .ofNat 3209, .negSucc 7071, .ofNat 10035, .negSucc 10101, .ofNat 7555, .negSucc 4262, .ofNat 1805, .negSucc 558, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .ofNat 1, .negSucc 14, .ofNat 41, .negSucc 70, .ofNat 82, .negSucc 11, .negSucc 177, .ofNat 381, .negSucc 409, .ofNat 219, .ofNat 119, .negSucc 708, .ofNat 1936, .negSucc 4331, .ofNat 9105, .negSucc 19644, .ofNat 42422, .negSucc 86067, .ofNat 159387, .negSucc 267370, .ofNat 402511, .negSucc 535824, .ofNat 621216, .negSucc 619449, .ofNat 525927, .negSucc 376612, .ofNat 225058, .negSucc 110723, .ofNat 44031, .negSucc 13788, .ofNat 3271, .negSucc 551, .ofNat 59, .negSucc 2]
noncomputable def poly16_41_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 4, .ofNat 6, .negSucc 8, .ofNat 6, .ofNat 3, .negSucc 17, .ofNat 54, .negSucc 116, .ofNat 180, .negSucc 210, .ofNat 241, .negSucc 437, .ofNat 1184, .negSucc 3062, .ofNat 6437, .negSucc 10620, .ofNat 13640, .negSucc 13382, .ofNat 9165, .negSucc 2028, .negSucc 6136, .ofNat 13312, .negSucc 17598, .ofNat 17833, .negSucc 14439, .ofNat 9373, .negSucc 4822, .ofNat 1925, .negSucc 574, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 15, .negSucc 27, .ofNat 39, .negSucc 30, .negSucc 21, .ofNat 166, .negSucc 437, .ofNat 798, .negSucc 1114, .ofNat 1264, .negSucc 1243, .ofNat 1116, .negSucc 789, .ofNat 112, .ofNat 595, .negSucc 278, .negSucc 2089, .ofNat 6293, .negSucc 10516, .ofNat 12519, .negSucc 11349, .ofNat 7994, .negSucc 4366, .ofNat 1820, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 6, .negSucc 12, .ofNat 19, .negSucc 23, .ofNat 28, .negSucc 18, .negSucc 37, .ofNat 203, .negSucc 554, .ofNat 1065, .negSucc 1454, .ofNat 1362, .negSucc 709, .negSucc 234, .ofNat 1417, .negSucc 3743, .ofNat 9290, .negSucc 20583, .ofNat 38911, .negSucc 61798, .ofNat 81574, .negSucc 88167, .ofNat 76034, .negSucc 49375, .ofNat 19970, .ofNat 973, .negSucc 9518, .ofNat 9044, .negSucc 5337, .ofNat 2225, .negSucc 661, .ofNat 135, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s27 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 1, .negSucc 1, .ofNat 7, .negSucc 13, .ofNat 18, .negSucc 22, .ofNat 50, .negSucc 109, .ofNat 187, .negSucc 238, .ofNat 219, .negSucc 103, .negSucc 100, .ofNat 310, .negSucc 230, .negSucc 630, .ofNat 2852, .negSucc 7098, .ofNat 13922, .negSucc 22737, .ofNat 30875, .negSucc 34539, .ofNat 31616, .negSucc 23530, .ofNat 14118, .negSucc 6734, .ofNat 2499, .negSucc 695, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s28 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 3, .ofNat 0, .negSucc 1, .ofNat 10, .negSucc 18, .ofNat 44, .negSucc 101, .ofNat 161, .negSucc 151, .ofNat 104, .negSucc 217, .ofNat 682, .negSucc 1477, .ofNat 2445, .negSucc 3313, .ofNat 3740, .negSucc 3936, .ofNat 5346, .negSucc 9624, .ofNat 16281, .negSucc 21979, .ofNat 23116, .negSucc 19019, .ofNat 12273, .negSucc 6172, .ofNat 2379, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s29 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 6, .ofNat 4, .negSucc 3, .ofNat 25, .negSucc 63, .ofNat 107, .negSucc 145, .ofNat 161, .negSucc 100, .negSucc 30, .ofNat 38, .ofNat 378, .negSucc 1281, .ofNat 2356, .negSucc 3002, .ofNat 2475, .negSucc 402, .negSucc 2194, .ofNat 2944, .negSucc 197, .negSucc 4863, .ofNat 8969, .negSucc 9725, .ofNat 7463, .negSucc 4248, .ofNat 1804, .negSucc 558, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s30 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 2, .negSucc 4, .ofNat 22, .negSucc 51, .ofNat 103, .negSucc 153, .ofNat 149, .negSucc 37, .negSucc 237, .ofNat 938, .negSucc 2612, .ofNat 5650, .negSucc 9612, .ofNat 13244, .negSucc 15078, .ofNat 13916, .negSucc 9110, .ofNat 1181, .ofNat 7693, .negSucc 14324, .ofNat 16391, .negSucc 13971, .ofNat 9267, .negSucc 4807, .ofNat 1924, .negSucc 574, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s31 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 3, .negSucc 5, .ofNat 5, .ofNat 9, .negSucc 34, .ofNat 66, .negSucc 122, .ofNat 249, .negSucc 428, .ofNat 584, .negSucc 647, .ofNat 536, .negSucc 67, .negSucc 891, .ofNat 2188, .negSucc 3427, .ofNat 4463, .negSucc 5876, .ofNat 8839, .negSucc 14014, .ofNat 20253, .negSucc 24609, .ofNat 24389, .negSucc 19460, .ofNat 12377, .negSucc 6187, .ofNat 2380, .negSucc 679, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s32 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 1, .ofNat 7, .negSucc 11, .ofNat 3, .ofNat 25, .negSucc 28, .negSucc 65, .ofNat 289, .negSucc 552, .ofNat 718, .negSucc 750, .ofNat 781, .negSucc 1089, .ofNat 2214, .negSucc 4953, .ofNat 10187, .negSucc 18951, .ofNat 32674, .negSucc 52130, .ofNat 74894, .negSucc 94040, .ofNat 101140, .negSucc 92067, .ofNat 70358, .negSucc 44761, .ofNat 23444, .negSucc 9943, .ofNat 3333, .negSucc 849, .ofNat 155, .negSucc 17, .ofNat 1]
noncomputable def poly16_41_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 5, .ofNat 16, .negSucc 33, .ofNat 56, .negSucc 62, .ofNat 42, .ofNat 4, .negSucc 131, .ofNat 594, .negSucc 1731, .ofNat 3558, .negSucc 5532, .ofNat 6833, .negSucc 6678, .ofNat 4481, .negSucc 50, .negSucc 6143, .ofNat 13027, .negSucc 19212, .ofNat 23282, .negSucc 24086, .ofNat 21307, .negSucc 15910, .ofNat 9843, .negSucc 4928, .ofNat 1940, .negSucc 575, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 8, .ofNat 11, .negSucc 14, .ofNat 15, .negSucc 4, .negSucc 7, .ofNat 37, .negSucc 126, .ofNat 297, .negSucc 492, .ofNat 664, .negSucc 965, .ofNat 1982, .negSucc 4768, .ofNat 10378, .negSucc 18624, .ofNat 27017, .negSucc 31601, .ofNat 29822, .negSucc 22671, .ofNat 13807, .negSucc 6654, .ofNat 2486, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s35 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 3, .ofNat 0, .ofNat 9, .negSucc 22, .ofNat 45, .negSucc 75, .ofNat 117, .negSucc 159, .ofNat 195, .negSucc 213, .ofNat 171, .ofNat 37, .negSucc 518, .ofNat 1289, .negSucc 2107, .ofNat 2356, .negSucc 1095, .negSucc 2676, .ofNat 9543, .negSucc 18744, .ofNat 27509, .negSucc 32017, .ofNat 30029, .negSucc 22736, .ofNat 13819, .negSucc 6655, .ofNat 2486, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s36 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 4, .negSucc 9, .ofNat 11, .negSucc 9, .ofNat 42, .negSucc 123, .ofNat 215, .negSucc 252, .ofNat 205, .negSucc 49, .negSucc 216, .ofNat 429, .negSucc 181, .negSucc 781, .ofNat 2071, .negSucc 2602, .ofNat 899, .ofNat 4396, .negSucc 13269, .ofNat 23054, .negSucc 29245, .ofNat 28731, .negSucc 22293, .ofNat 13715, .negSucc 6640, .ofNat 2485, .negSucc 694, .ofNat 137, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s37 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 6, .negSucc 8, .ofNat 11, .ofNat 2, .negSucc 30, .ofNat 66, .negSucc 144, .ofNat 372, .negSucc 779, .ofNat 1225, .negSucc 1518, .ofNat 1544, .negSucc 1125, .ofNat 54, .ofNat 1513, .negSucc 2859, .ofNat 3312, .negSucc 3065, .ofNat 3238, .negSucc 4938, .ofNat 8164, .negSucc 11465, .ofNat 12872, .negSucc 11439, .ofNat 8008, .negSucc 4367, .ofNat 1820, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s38 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 3, .ofNat 0, .ofNat 9, .negSucc 18, .ofNat 13, .ofNat 35, .negSucc 88, .ofNat 7, .ofNat 355, .negSucc 943, .ofNat 1483, .negSucc 1755, .ofNat 1892, .negSucc 2392, .ofNat 4182, .negSucc 8734, .ofNat 17897, .negSucc 33717, .ofNat 58900, .negSucc 96282, .ofNat 144940, .negSucc 195038, .ofNat 228578, .negSucc 229334, .ofNat 194836, .negSucc 138949, .ofNat 82403, .negSucc 40135, .ofNat 15777, .negSucc 4878, .ofNat 1142, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly16_41_s39 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 5, .ofNat 4, .ofNat 9, .negSucc 33, .ofNat 81, .negSucc 155, .ofNat 237, .negSucc 276, .ofNat 253, .negSucc 196, .ofNat 98, .ofNat 226, .negSucc 1077, .ofNat 2686, .negSucc 4963, .ofNat 7220, .negSucc 8030, .ofNat 5693, .ofNat 742, .negSucc 10372, .ofNat 20150, .negSucc 26129, .ofNat 25920, .negSucc 20355, .ofNat 12726, .negSucc 6277, .ofNat 2394, .negSucc 680, .ofNat 136, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s40 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 0, .negSucc 5, .ofNat 11, .negSucc 14, .ofNat 20, .negSucc 10, .negSucc 19, .ofNat 62, .negSucc 166, .ofNat 517, .negSucc 1253, .ofNat 2217, .negSucc 3030, .ofNat 3423, .negSucc 3191, .ofNat 2058, .negSucc 107, .negSucc 1616, .ofNat 1593, .ofNat 896, .negSucc 5173, .ofNat 9738, .negSucc 13000, .ofNat 13767, .negSucc 11788, .ofNat 8098, .negSucc 4381, .ofNat 1821, .negSucc 559, .ofNat 120, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s41 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 0, .negSucc 4, .ofNat 4, .ofNat 9, .negSucc 27, .ofNat 30, .ofNat 35, .negSucc 158, .ofNat 140, .ofNat 348, .negSucc 1400, .ofNat 2639, .negSucc 3525, .ofNat 4008, .negSucc 4806, .ofNat 7453, .negSucc 14483, .ofNat 29388, .negSucc 56193, .ofNat 99892, .negSucc 166660, .ofNat 259138, .negSucc 366082, .ofNat 457014, .negSucc 494039, .ofNat 456581, .negSucc 357615, .ofNat 235550, .negSucc 129286, .ofNat 58413, .negSucc 21351, .ofNat 6158, .negSucc 1348, .ofNat 211, .negSucc 20, .ofNat 1]
noncomputable def poly16_41_s42 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 6, .negSucc 8, .ofNat 10, .ofNat 5, .negSucc 44, .ofNat 128, .negSucc 271, .ofNat 437, .negSucc 513, .ofNat 428, .negSucc 237, .ofNat 8, .ofNat 488, .negSucc 1825, .ofNat 4642, .negSucc 9216, .ofNat 14940, .negSucc 19829, .ofNat 20998, .negSucc 16428, .ofNat 6800, .ofNat 4419, .negSucc 12882, .ofNat 15923, .negSucc 13865, .ofNat 9252, .negSucc 4806, .ofNat 1924, .negSucc 574, .ofNat 121, .negSucc 15, .ofNat 1]
noncomputable def poly16_41_s43 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 9, .ofNat 12, .negSucc 14, .ofNat 19, .negSucc 4, .negSucc 51, .ofNat 186, .negSucc 434, .ofNat 753, .negSucc 950, .ofNat 840, .negSucc 453, .negSucc 40, .ofNat 840, .negSucc 2835, .ofNat 7346, .negSucc 15425, .ofNat 26913, .negSucc 39348, .ofNat 48102, .negSucc 48904, .ofNat 41144, .negSucc 28484, .ofNat 16095, .negSucc 7320, .ofNat 2621, .negSucc 711, .ofNat 138, .negSucc 16, .ofNat 1]
noncomputable def poly16_41_s44 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 14, .ofNat 22, .negSucc 26, .ofNat 34, .negSucc 23, .negSucc 48, .ofNat 251, .negSucc 655, .ofNat 1232, .negSucc 1703, .ofNat 1689, .negSucc 1081, .ofNat 126, .ofNat 1241, .negSucc 4197, .ofNat 11060, .negSucc 24338, .ofNat 45095, .negSucc 70840, .ofNat 94725, .negSucc 108484, .ofNat 107964, .negSucc 95732, .ofNat 77977, .negSucc 59542, .ofNat 42352, .negSucc 27162, .ofNat 15047, .negSucc 6902, .ofNat 2518, .negSucc 696, .ofNat 137, .negSucc 16, .ofNat 1]

noncomputable def poly16_41 : ℕ → List ℤ
  | 0 => poly16_41_s0
  | 1 => poly16_41_s1
  | 2 => poly16_41_s2
  | 3 => poly16_41_s3
  | 4 => poly16_41_s4
  | 5 => poly16_41_s5
  | 6 => poly16_41_s6
  | 7 => poly16_41_s7
  | 8 => poly16_41_s8
  | 9 => poly16_41_s9
  | 10 => poly16_41_s10
  | 11 => poly16_41_s11
  | 12 => poly16_41_s12
  | 13 => poly16_41_s13
  | 14 => poly16_41_s14
  | 15 => poly16_41_s15
  | 16 => poly16_41_s16
  | 17 => poly16_41_s17
  | 18 => poly16_41_s18
  | 19 => poly16_41_s19
  | 20 => poly16_41_s20
  | 21 => poly16_41_s21
  | 22 => poly16_41_s22
  | 23 => poly16_41_s23
  | 24 => poly16_41_s24
  | 25 => poly16_41_s25
  | 26 => poly16_41_s26
  | 27 => poly16_41_s27
  | 28 => poly16_41_s28
  | 29 => poly16_41_s29
  | 30 => poly16_41_s30
  | 31 => poly16_41_s31
  | 32 => poly16_41_s32
  | 33 => poly16_41_s33
  | 34 => poly16_41_s34
  | 35 => poly16_41_s35
  | 36 => poly16_41_s36
  | 37 => poly16_41_s37
  | 38 => poly16_41_s38
  | 39 => poly16_41_s39
  | 40 => poly16_41_s40
  | 41 => poly16_41_s41
  | 42 => poly16_41_s42
  | 43 => poly16_41_s43
  | 44 => poly16_41_s44
  | 45 => []
  | 46 => polyD16_41
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit16_41 : OrbitCert where
  a := 16
  b := 41
  k := 3
  n := 45
  node := node16_41
  win := winIdx16_41
  lose := loseIdx16_41
  dist := dist16_41
  poly := poly16_41
  polyD := polyD16_41

theorem orbit16_41_graph : orbit16_41.checkGraph = true := by
  decide +kernel

theorem orbit16_41_harmonic_part1 :
    (List.range' 0 20).all orbit16_41.harmonicAt = true := by
  decide +kernel

theorem orbit16_41_harmonic_part2 :
    (List.range' 20 20).all orbit16_41.harmonicAt = true := by
  decide +kernel

theorem orbit16_41_harmonic_part3 :
    (List.range' 40 5).all orbit16_41.harmonicAt = true := by
  decide +kernel

theorem orbit16_41_harmonic : ∀ i < orbit16_41.n, orbit16_41.harmonicAt i = true := by
  intro i hi
  have hn : orbit16_41.n = 45 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 45)) with h | h | h
  · exact range'_all_apply orbit16_41_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit16_41_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit16_41_harmonic_part3 (by omega) (by omega)

theorem orbit16_41_excess :
    zpolyEq (orbit16_41.excessPoly 23 40 6)
      (zpolyShift 3 (zpolyMulOneSub2W polyR16_41)) = true := by
  decide +kernel

theorem polyR16_41_bern : bernCert polyR16_41 bernR16_41 = true := by
  decide +kernel

theorem polyD16_41_bern : bernCert polyD16_41 bernD16_41 = true := by
  decide +kernel

theorem polyR16_41_quarter : homogQuarter polyR16_41 = (52633437565081635324, 34) := by
  decide +kernel

theorem polyD16_41_quarter : homogQuarter polyD16_41 = (1180501898187176278324, 35) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{16/41} ⊆ S_{16/41}`: the cap is obstructed. -/
theorem coarseGrid_subset_16_41 :
    CoarseGrid 41 ⊆ ReachableOneSubL ((16 : ℝ) / 41) := by
  have hmem : (16, 41) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (16, 41) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 16/41`. -/
theorem no_schweinsberg_16_41 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((16 : ℝ) / 41) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 16) (b := 41)
    (by omega) (by omega) coarseGrid_subset_16_41

theorem fortune_16_41_mem :
    ((177 : ℝ) / 328) ∈ Set.Ioo ((16 : ℝ) / 41) (1 - ((16 : ℝ) / 41)) := by
  constructor <;> norm_num

theorem stake_16_41_lt_boldStake :
    ((127 : ℝ) / 328) < boldStake ((16 : ℝ) / 41) ((177 : ℝ) / 328) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_16_41 :
    IsValidStake ((16 : ℝ) / 41) ((177 : ℝ) / 328) ((127 : ℝ) / 328) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR16_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR16_41 w :=
  zpolyEval_pos_of_bernCert polyR16_41_bern hw

lemma polyD16_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD16_41 w :=
  zpolyEval_pos_of_bernCert polyD16_41_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 16/41` at
`(177/328, 127/328)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_16_41_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((16 : ℝ) / 41) w Q) :
    bellmanExcess w Q ((177 : ℝ) / 328) ((127 : ℝ) / 328) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR16_41 w / zpolyEval polyD16_41 w :=
  orbit16_41.excess_eq orbit16_41_graph orbit16_41_harmonic
    (ix := 23) (ip := 40) (im := 6) (by decide) (by decide) (by decide)
    orbit16_41_excess
    (by rw [show orbit16_41.a = 16 from rfl, show orbit16_41.b = 41 from rfl]; norm_num)
    (by rw [show orbit16_41.node 23 = 177 from rfl, show orbit16_41.M = 328 from rfl]; norm_num)
    (by rw [show orbit16_41.node 40 = 304 from rfl, show orbit16_41.M = 328 from rfl]; norm_num)
    (by rw [show orbit16_41.node 6 = 50 from rfl, show orbit16_41.M = 328 from rfl]; norm_num)
    hw (polyD16_41_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_16_41_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((16 : ℝ) / 41) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((177 : ℝ) / 328) ((127 : ℝ) / 328) =
      13158359391270408831 / 9444015185497410226592 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_16_41_eq_rat hw hQ, zpolyEval_quarter polyR16_41_quarter,
    zpolyEval_quarter polyD16_41_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `127/328` strictly beats bold play at `177/328`. -/
theorem bellmanExcess_16_41_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((16 : ℝ) / 41) w Q) :
    0 < bellmanExcess w Q ((177 : ℝ) / 328) ((127 : ℝ) / 328) := by
  rw [bellmanExcess_16_41_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR16_41_pos hw
  have hD_pos := polyD16_41_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (16/41) w` has strictly positive
one-step Bellman excess at `(177/328, 127/328)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_16_41_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((16 : ℝ) / 41) w) ((177 : ℝ) / 328) ((127 : ℝ) / 328) :=
  bellmanExcess_16_41_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 16/41` (used in `Sturm50`). -/
theorem witness_16_41 :
    ∃ x s : ℝ, x ∈ DyadicOver 41 ∧ s ∈ DyadicOver 41 ∧
      0 < s ∧ s < boldStake ((16 : ℝ) / 41) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((16 : ℝ) / 41) w) x s :=
  ⟨((177 : ℝ) / 328), ((127 : ℝ) / 328),
    ⟨3, 177, by push_cast; norm_num⟩,
    ⟨3, 127, by push_cast; norm_num⟩,
    by norm_num, stake_16_41_lt_boldStake, fun _ hw => boldValue_16_41_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 16/41` (used in `Sturm50`). -/
theorem valid_witness_16_41 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((16 : ℝ) / 41) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((16 : ℝ) / 41) w) x s :=
  ⟨((177 : ℝ) / 328), ⟨by norm_num, by norm_num⟩, ((127 : ℝ) / 328), isValidStake_16_41,
    fun _ hw => boldValue_16_41_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

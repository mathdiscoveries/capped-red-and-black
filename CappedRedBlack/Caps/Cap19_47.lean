module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 19/47`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 1/2` and stake `s = 151/376` (bold stake `19/47`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 55 states `node i / 376`
(`376 = 2^3 · 47`). Each state's bold value is `poly i / D` with `D` of degree
46; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 43. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node19_47 : ℕ → ℕ
  | 0 => 8
  | 1 => 16
  | 2 => 24
  | 3 => 32
  | 4 => 36
  | 5 => 37
  | 6 => 40
  | 7 => 48
  | 8 => 56
  | 9 => 64
  | 10 => 72
  | 11 => 74
  | 12 => 80
  | 13 => 88
  | 14 => 96
  | 15 => 104
  | 16 => 112
  | 17 => 120
  | 18 => 128
  | 19 => 136
  | 20 => 144
  | 21 => 148
  | 22 => 152
  | 23 => 160
  | 24 => 168
  | 25 => 176
  | 26 => 184
  | 27 => 188
  | 28 => 192
  | 29 => 200
  | 30 => 208
  | 31 => 216
  | 32 => 224
  | 33 => 228
  | 34 => 232
  | 35 => 240
  | 36 => 248
  | 37 => 256
  | 38 => 264
  | 39 => 272
  | 40 => 280
  | 41 => 288
  | 42 => 296
  | 43 => 302
  | 44 => 304
  | 45 => 312
  | 46 => 320
  | 47 => 328
  | 48 => 336
  | 49 => 339
  | 50 => 340
  | 51 => 344
  | 52 => 352
  | 53 => 360
  | 54 => 368
  | 55 => 0
  | 56 => 376
  | _ => 0

noncomputable def winIdx19_47 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 7
  | 3 => 9
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 21
  | 12 => 23
  | 13 => 25
  | 14 => 28
  | 15 => 30
  | 16 => 32
  | 17 => 35
  | 18 => 37
  | 19 => 39
  | 20 => 41
  | 21 => 42
  | 22 => 44
  | 23 => 45
  | 24 => 46
  | 25 => 47
  | 26 => 48
  | 27 => 50
  | 28 => 51
  | 29 => 52
  | 30 => 53
  | 31 => 54
  | 32 => 56
  | 33 => 56
  | 34 => 56
  | 35 => 56
  | 36 => 56
  | 37 => 56
  | 38 => 56
  | 39 => 56
  | 40 => 56
  | 41 => 56
  | 42 => 56
  | 43 => 56
  | 44 => 56
  | 45 => 56
  | 46 => 56
  | 47 => 56
  | 48 => 56
  | 49 => 56
  | 50 => 56
  | 51 => 56
  | 52 => 56
  | 53 => 56
  | 54 => 56
  | _ => 55

noncomputable def loseIdx19_47 : ℕ → ℕ
  | 0 => 55
  | 1 => 55
  | 2 => 55
  | 3 => 55
  | 4 => 55
  | 5 => 55
  | 6 => 55
  | 7 => 55
  | 8 => 55
  | 9 => 55
  | 10 => 55
  | 11 => 55
  | 12 => 55
  | 13 => 55
  | 14 => 55
  | 15 => 55
  | 16 => 55
  | 17 => 55
  | 18 => 55
  | 19 => 55
  | 20 => 55
  | 21 => 55
  | 22 => 55
  | 23 => 0
  | 24 => 1
  | 25 => 2
  | 26 => 3
  | 27 => 4
  | 28 => 6
  | 29 => 7
  | 30 => 8
  | 31 => 9
  | 32 => 10
  | 33 => 12
  | 34 => 13
  | 35 => 15
  | 36 => 17
  | 37 => 19
  | 38 => 22
  | 39 => 24
  | 40 => 26
  | 41 => 29
  | 42 => 31
  | 43 => 33
  | 44 => 34
  | 45 => 36
  | 46 => 38
  | 47 => 40
  | 48 => 42
  | 49 => 43
  | 50 => 44
  | 51 => 45
  | 52 => 47
  | 53 => 51
  | 54 => 53
  | _ => 55

noncomputable def dist19_47 : ℕ → ℕ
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
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 46) of every orbit value. -/
noncomputable def polyD19_47 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 5, .negSucc 10, .ofNat 13, .negSucc 7, .ofNat 1, .ofNat 10, .negSucc 40, .ofNat 75, .ofNat 12, .negSucc 355, .ofNat 673, .ofNat 59, .negSucc 2890, .ofNat 7266, .negSucc 10285, .ofNat 8621, .negSucc 2387, .negSucc 1727, .negSucc 9505, .ofNat 52034, .negSucc 137516, .ofNat 265301, .negSucc 418480, .ofNat 571452, .negSucc 710833, .ofNat 856212, .negSucc 1055441, .ofNat 1342490, .negSucc 1683713, .ofNat 1965200, .negSucc 2049725, .ofNat 1867981, .negSucc 1469197, .ofNat 988931, .negSucc 565119, .ofNat 271511, .negSucc 108262, .ofNat 35189, .negSucc 9085, .ofNat 1793, .negSucc 253, .ofNat 23, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 43). -/
noncomputable def polyR19_47 : List ℤ := [.ofNat 1, .negSucc 7, .ofNat 31, .negSucc 68, .ofNat 74, .ofNat 22, .negSucc 142, .negSucc 7, .ofNat 645, .negSucc 1497, .ofNat 2003, .negSucc 2281, .ofNat 3991, .negSucc 9363, .ofNat 18400, .negSucc 27588, .ofNat 33363, .negSucc 37645, .ofNat 49751, .negSucc 85189, .ofNat 167714, .negSucc 330628, .ofNat 598343, .negSucc 945311, .ofNat 1278391, .negSucc 1501520, .ofNat 1639824, .negSucc 1890261, .ofNat 2484414, .negSucc 3437216, .ofNat 4424759, .negSucc 4955958, .ofNat 4717966, .negSucc 3792191, .ofNat 2566430, .negSucc 1456946, .ofNat 689191, .negSucc 268732, .ofNat 84964, .negSucc 21249, .ofNat 4048, .negSucc 551, .ofNat 48, .negSucc 1]

noncomputable def bernR19_47 : List ℕ := [151491383262, 7271586396576, 170133558382560, 2585753755798656, 28703884603632160, 248104914466183808, 1738376997550937408, 10149198873122261888, 50369795071366195456, 215724620439325649920, 806676551887064002560, 2658272420571538747392, 7777654623712711290880, 20328021389702528131072, 47699346998876437004288, 100899653400052767850496, 193062026157331870253056, 335068201150096370302976, 528643351594137624510464, 759522314701670245203968, 995018694670004623769600, 1189658175434527856394240, 1298766570200874803527680, 1294820120209855371804672, 1178532779411995675852800, 978679073764318151442432, 740690241397960380252160, 510113065432276038320128, 319043659847437813547008, 180744585012867508469760, 92450756496535372955648, 42526154311590932905984, 17505669898156722094080, 6410186560806661914624, 2072593239012762714112, 586273777479768342528, 143404764613530615808, 29879101078902931456, 5198020934904053760, 734514449284595712, 80977931874074624, 6533298092244992, 343047627866112, 8796093022208]

noncomputable def bernD19_47 : List ℕ := [69818708464317, 3211660589358582, 72263464062193248, 1059896429759838792, 11394407298878969216, 95718852910284114336, 654128638630791417536, 3738219461126756037504, 18225761866232914462208, 76962583471012713967104, 284800517430251613126656, 932215913048141282076672, 2719416197410715398807552, 7113608714772273558454272, 16771072863192995413000192, 35785790808259279784312832, 69350448242897347229384704, 122412056024143812292509696, 197268443640172431036383232, 290786989867290589619290112, 392668654296311141051138048, 486297306967230141580705792, 552769783929901580709527552, 576973276251979182556315648, 553098499157873845960966144, 486874188427105268561608704, 393364224047637006926217216, 291469353047874446626390016, 197842204122769415850688512, 122834839884763433298558976, 69626396238644746943201280, 35946149057740025890865152, 16854201997314581115961344, 7152043174476515033219072, 2735235040596408433377280, 937992193635214040236032, 286662708668016525049856, 77489164320987546648576, 18355261891803699216384, 3765612168299430281216, 659040693509888671744, 96451194085022105600, 11482767276864700416, 1068188740523917312, 72831650223882240, 3236962232172544, 70368744177664]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly19_47_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 3, .negSucc 0, .ofNat 11, .negSucc 16, .ofNat 15, .negSucc 53, .ofNat 331, .negSucc 1138, .ofNat 2452, .negSucc 3409, .ofNat 2663, .negSucc 103, .negSucc 1492, .negSucc 3038, .ofNat 19096, .negSucc 49678, .ofNat 91478, .negSucc 131825, .ofNat 155321, .negSucc 162801, .ofNat 185716, .negSucc 273340, .ofNat 454507, .negSucc 703863, .ofNat 942713, .negSucc 1077646, .ofNat 1052405, .negSucc 878716, .ofNat 625839, .negSucc 378026, .ofNat 191878, .negSucc 80769, .ofNat 27683, .negSucc 7525, .ofNat 1561, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 3, .negSucc 0, .ofNat 11, .negSucc 16, .ofNat 15, .negSucc 53, .ofNat 331, .negSucc 1138, .ofNat 2452, .negSucc 3409, .ofNat 2663, .negSucc 103, .negSucc 1492, .negSucc 3038, .ofNat 19096, .negSucc 49678, .ofNat 91478, .negSucc 131825, .ofNat 155321, .negSucc 162801, .ofNat 185716, .negSucc 273340, .ofNat 454507, .negSucc 703863, .ofNat 942713, .negSucc 1077646, .ofNat 1052405, .negSucc 878716, .ofNat 625839, .negSucc 378026, .ofNat 191878, .negSucc 80769, .ofNat 27683, .negSucc 7525, .ofNat 1561, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 3, .ofNat 10, .negSucc 16, .negSucc 3, .ofNat 107, .negSucc 420, .ofNat 1082, .negSucc 2036, .ofNat 2856, .negSucc 2885, .ofNat 1968, .negSucc 1438, .ofNat 4894, .negSucc 17705, .ofNat 43977, .negSucc 82020, .ofNat 123084, .negSucc 156865, .ofNat 181548, .negSucc 210546, .ofNat 265665, .negSucc 353002, .ofNat 439655, .negSucc 463757, .ofNat 383471, .negSucc 220441, .ofNat 48602, .ofNat 62948, .negSucc 95264, .ofNat 75618, .negSucc 42295, .ofNat 17689, .negSucc 5564, .ofNat 1288, .negSucc 207, .ofNat 21, .negSucc 0]
noncomputable def poly19_47_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 3, .negSucc 0, .ofNat 11, .negSucc 16, .ofNat 15, .negSucc 53, .ofNat 331, .negSucc 1138, .ofNat 2452, .negSucc 3409, .ofNat 2663, .negSucc 103, .negSucc 1492, .negSucc 3038, .ofNat 19096, .negSucc 49678, .ofNat 91478, .negSucc 131825, .ofNat 155321, .negSucc 162801, .ofNat 185716, .negSucc 273340, .ofNat 454507, .negSucc 703863, .ofNat 942713, .negSucc 1077646, .ofNat 1052405, .negSucc 878716, .ofNat 625839, .negSucc 378026, .ofNat 191878, .negSucc 80769, .ofNat 27683, .negSucc 7525, .ofNat 1561, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .ofNat 2, .negSucc 27, .ofNat 125, .negSucc 268, .ofNat 293, .negSucc 45, .negSucc 213, .negSucc 216, .ofNat 1740, .negSucc 3576, .ofNat 4169, .negSucc 3263, .ofNat 3376, .negSucc 7591, .ofNat 15546, .negSucc 23450, .ofNat 28602, .negSucc 30769, .ofNat 27296, .negSucc 11071, .negSucc 20611, .ofNat 57061, .negSucc 84681, .ofNat 114314, .negSucc 191998, .ofNat 366343, .negSucc 633108, .ofNat 912290, .negSucc 1088541, .ofNat 1085346, .negSucc 911662, .ofNat 647499, .negSucc 388381, .ofNat 195547, .negSucc 81717, .ofNat 27853, .negSucc 7544, .ofNat 1562, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 12, .ofNat 12, .ofNat 4, .negSucc 22, .ofNat 7, .ofNat 73, .negSucc 185, .ofNat 231, .negSucc 69, .negSucc 389, .ofNat 1047, .negSucc 1403, .ofNat 602, .ofNat 1704, .negSucc 3914, .ofNat 2499, .ofNat 5620, .negSucc 20810, .ofNat 40596, .negSucc 59583, .ofNat 69630, .negSucc 66654, .ofNat 64681, .negSucc 100953, .ofNat 215231, .negSucc 412698, .ofNat 645621, .negSucc 839098, .ofNat 943736, .negSucc 965656, .ofNat 943720, .negSucc 900643, .ofNat 823324, .negSucc 690555, .ofNat 510224, .negSucc 322583, .ofNat 170982, .negSucc 74655, .ofNat 26336, .negSucc 7314, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 3, .negSucc 4, .ofNat 3, .ofNat 8, .negSucc 13, .negSucc 15, .ofNat 112, .negSucc 305, .ofNat 633, .negSucc 1098, .ofNat 1628, .negSucc 2053, .ofNat 2189, .negSucc 2129, .ofNat 3190, .negSucc 8750, .ofNat 22663, .negSucc 45185, .ofNat 71893, .negSucc 98527, .ofNat 123839, .negSucc 143230, .ofNat 145217, .negSucc 127504, .ofNat 118891, .negSucc 168885, .ofNat 298882, .negSucc 464559, .ofNat 578732, .negSucc 578100, .ofNat 468554, .negSucc 310442, .ofNat 168303, .negSucc 74234, .ofNat 26294, .negSucc 7312, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 3, .ofNat 10, .negSucc 16, .negSucc 3, .ofNat 107, .negSucc 420, .ofNat 1082, .negSucc 2036, .ofNat 2856, .negSucc 2885, .ofNat 1968, .negSucc 1438, .ofNat 4894, .negSucc 17705, .ofNat 43977, .negSucc 82020, .ofNat 123084, .negSucc 156865, .ofNat 181548, .negSucc 210546, .ofNat 265665, .negSucc 353002, .ofNat 439655, .negSucc 463757, .ofNat 383471, .negSucc 220441, .ofNat 48602, .ofNat 62948, .negSucc 95264, .ofNat 75618, .negSucc 42295, .ofNat 17689, .negSucc 5564, .ofNat 1288, .negSucc 207, .ofNat 21, .negSucc 0]
noncomputable def poly19_47_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 4, .negSucc 16, .ofNat 145, .negSucc 392, .ofNat 572, .negSucc 379, .negSucc 92, .ofNat 9, .ofNat 1601, .negSucc 4643, .ofNat 7805, .negSucc 10323, .ofNat 13906, .negSucc 21253, .ofNat 31759, .negSucc 41384, .ofNat 50325, .negSucc 68877, .ofNat 110100, .negSucc 175884, .ofNat 255761, .negSucc 340807, .ofNat 429709, .negSucc 511837, .ofNat 549899, .negSucc 497099, .ofNat 343038, .negSucc 138314, .negSucc 35631, .ofNat 124162, .negSucc 129027, .ofNat 89964, .negSucc 46949, .ofNat 18809, .negSucc 5753, .ofNat 1308, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly19_47_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 3, .negSucc 0, .ofNat 11, .negSucc 16, .ofNat 15, .negSucc 53, .ofNat 331, .negSucc 1138, .ofNat 2452, .negSucc 3409, .ofNat 2663, .negSucc 103, .negSucc 1492, .negSucc 3038, .ofNat 19096, .negSucc 49678, .ofNat 91478, .negSucc 131825, .ofNat 155321, .negSucc 162801, .ofNat 185716, .negSucc 273340, .ofNat 454507, .negSucc 703863, .ofNat 942713, .negSucc 1077646, .ofNat 1052405, .negSucc 878716, .ofNat 625839, .negSucc 378026, .ofNat 191878, .negSucc 80769, .ofNat 27683, .negSucc 7525, .ofNat 1561, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .ofNat 2, .negSucc 27, .ofNat 125, .negSucc 268, .ofNat 293, .negSucc 45, .negSucc 213, .negSucc 216, .ofNat 1740, .negSucc 3576, .ofNat 4169, .negSucc 3263, .ofNat 3376, .negSucc 7591, .ofNat 15546, .negSucc 23450, .ofNat 28602, .negSucc 30769, .ofNat 27296, .negSucc 11071, .negSucc 20611, .ofNat 57061, .negSucc 84681, .ofNat 114314, .negSucc 191998, .ofNat 366343, .negSucc 633108, .ofNat 912290, .negSucc 1088541, .ofNat 1085346, .negSucc 911662, .ofNat 647499, .negSucc 388381, .ofNat 195547, .negSucc 81717, .ofNat 27853, .negSucc 7544, .ofNat 1562, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 12, .ofNat 12, .ofNat 4, .negSucc 22, .ofNat 7, .ofNat 73, .negSucc 185, .ofNat 231, .negSucc 69, .negSucc 389, .ofNat 1047, .negSucc 1403, .ofNat 602, .ofNat 1704, .negSucc 3914, .ofNat 2499, .ofNat 5620, .negSucc 20810, .ofNat 40596, .negSucc 59583, .ofNat 69630, .negSucc 66654, .ofNat 64681, .negSucc 100953, .ofNat 215231, .negSucc 412698, .ofNat 645621, .negSucc 839098, .ofNat 943736, .negSucc 965656, .ofNat 943720, .negSucc 900643, .ofNat 823324, .negSucc 690555, .ofNat 510224, .negSucc 322583, .ofNat 170982, .negSucc 74655, .ofNat 26336, .negSucc 7314, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 3, .negSucc 4, .ofNat 3, .ofNat 8, .negSucc 13, .negSucc 15, .ofNat 112, .negSucc 305, .ofNat 633, .negSucc 1098, .ofNat 1628, .negSucc 2053, .ofNat 2189, .negSucc 2129, .ofNat 3190, .negSucc 8750, .ofNat 22663, .negSucc 45185, .ofNat 71893, .negSucc 98527, .ofNat 123839, .negSucc 143230, .ofNat 145217, .negSucc 127504, .ofNat 118891, .negSucc 168885, .ofNat 298882, .negSucc 464559, .ofNat 578732, .negSucc 578100, .ofNat 468554, .negSucc 310442, .ofNat 168303, .negSucc 74234, .ofNat 26294, .negSucc 7312, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .ofNat 0, .negSucc 21, .ofNat 68, .negSucc 92, .ofNat 26, .ofNat 92, .negSucc 45, .negSucc 353, .ofNat 982, .negSucc 1410, .ofNat 1481, .negSucc 1963, .ofNat 4171, .negSucc 8445, .ofNat 13436, .negSucc 17246, .ofNat 19095, .negSucc 20448, .ofNat 26974, .negSucc 50784, .ofNat 107485, .negSucc 204273, .ofNat 327374, .negSucc 445522, .ofNat 535839, .negSucc 612734, .ofNat 725352, .negSucc 910387, .ofNat 1136771, .negSucc 1302980, .ofNat 1304463, .negSucc 1114522, .ofNat 803851, .negSucc 485832, .ofNat 244056, .negSucc 100758, .ofNat 33629, .negSucc 8853, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_47_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 3, .ofNat 10, .negSucc 16, .negSucc 3, .ofNat 107, .negSucc 420, .ofNat 1082, .negSucc 2036, .ofNat 2856, .negSucc 2885, .ofNat 1968, .negSucc 1438, .ofNat 4894, .negSucc 17705, .ofNat 43977, .negSucc 82020, .ofNat 123084, .negSucc 156865, .ofNat 181548, .negSucc 210546, .ofNat 265665, .negSucc 353002, .ofNat 439655, .negSucc 463757, .ofNat 383471, .negSucc 220441, .ofNat 48602, .ofNat 62948, .negSucc 95264, .ofNat 75618, .negSucc 42295, .ofNat 17689, .negSucc 5564, .ofNat 1288, .negSucc 207, .ofNat 21, .negSucc 0]
noncomputable def poly19_47_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 3, .negSucc 0, .ofNat 6, .negSucc 2, .negSucc 11, .ofNat 30, .negSucc 62, .ofNat 179, .negSucc 389, .ofNat 376, .ofNat 496, .negSucc 2273, .ofNat 3282, .negSucc 805, .negSucc 5790, .ofNat 12560, .negSucc 12454, .negSucc 93, .ofNat 25505, .negSucc 58111, .ofNat 86878, .negSucc 98482, .ofNat 86317, .negSucc 63133, .ofNat 62740, .negSucc 116065, .ofNat 212023, .negSucc 282559, .ofNat 242776, .negSucc 63444, .negSucc 191009, .ofNat 401980, .negSucc 481099, .ofNat 423965, .negSucc 293626, .ofNat 163249, .negSucc 73073, .ofNat 26103, .negSucc 7292, .ofNat 1539, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 4, .negSucc 16, .ofNat 145, .negSucc 392, .ofNat 572, .negSucc 379, .negSucc 92, .ofNat 9, .ofNat 1601, .negSucc 4643, .ofNat 7805, .negSucc 10323, .ofNat 13906, .negSucc 21253, .ofNat 31759, .negSucc 41384, .ofNat 50325, .negSucc 68877, .ofNat 110100, .negSucc 175884, .ofNat 255761, .negSucc 340807, .ofNat 429709, .negSucc 511837, .ofNat 549899, .negSucc 497099, .ofNat 343038, .negSucc 138314, .negSucc 35631, .ofNat 124162, .negSucc 129027, .ofNat 89964, .negSucc 46949, .ofNat 18809, .negSucc 5753, .ofNat 1308, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly19_47_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 8, .negSucc 3, .ofNat 4, .negSucc 16, .ofNat 43, .negSucc 82, .ofNat 201, .negSucc 493, .ofNat 778, .negSucc 235, .negSucc 2096, .ofNat 5615, .negSucc 6978, .ofNat 2281, .ofNat 8065, .negSucc 16393, .ofNat 9973, .ofNat 23871, .negSucc 93122, .ofNat 197024, .negSucc 322877, .ofNat 450101, .negSucc 567931, .ofNat 697326, .negSucc 889639, .ofNat 1184301, .negSucc 1550024, .ofNat 1867826, .negSucc 1989934, .ofNat 1837635, .negSucc 1456735, .ofNat 984901, .negSucc 564132, .ofNat 271339, .negSucc 108243, .ofNat 35188, .negSucc 9085, .ofNat 1793, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly19_47_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 3, .negSucc 0, .ofNat 11, .negSucc 16, .ofNat 15, .negSucc 53, .ofNat 331, .negSucc 1138, .ofNat 2452, .negSucc 3409, .ofNat 2663, .negSucc 103, .negSucc 1492, .negSucc 3038, .ofNat 19096, .negSucc 49678, .ofNat 91478, .negSucc 131825, .ofNat 155321, .negSucc 162801, .ofNat 185716, .negSucc 273340, .ofNat 454507, .negSucc 703863, .ofNat 942713, .negSucc 1077646, .ofNat 1052405, .negSucc 878716, .ofNat 625839, .negSucc 378026, .ofNat 191878, .negSucc 80769, .ofNat 27683, .negSucc 7525, .ofNat 1561, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 6, .ofNat 15, .negSucc 14, .ofNat 8, .negSucc 46, .ofNat 274, .negSucc 823, .ofNat 1553, .negSucc 1868, .ofNat 1150, .ofNat 373, .negSucc 1178, .negSucc 1326, .ofNat 10503, .negSucc 28889, .ofNat 53967, .negSucc 75470, .ofNat 81578, .negSucc 71717, .ofNat 61964, .negSucc 73859, .ofNat 115346, .negSucc 170036, .ofNat 201224, .negSucc 165588, .ofNat 30604, .ofNat 207329, .negSucc 509321, .ofNat 796365, .negSucc 976956, .ofNat 991999, .negSucc 848298, .ofNat 613373, .negSucc 373996, .ofNat 190891, .negSucc 80597, .ofNat 27664, .negSucc 7524, .ofNat 1561, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .ofNat 2, .negSucc 27, .ofNat 125, .negSucc 268, .ofNat 293, .negSucc 45, .negSucc 213, .negSucc 216, .ofNat 1740, .negSucc 3576, .ofNat 4169, .negSucc 3263, .ofNat 3376, .negSucc 7591, .ofNat 15546, .negSucc 23450, .ofNat 28602, .negSucc 30769, .ofNat 27296, .negSucc 11071, .negSucc 20611, .ofNat 57061, .negSucc 84681, .ofNat 114314, .negSucc 191998, .ofNat 366343, .negSucc 633108, .ofNat 912290, .negSucc 1088541, .ofNat 1085346, .negSucc 911662, .ofNat 647499, .negSucc 388381, .ofNat 195547, .negSucc 81717, .ofNat 27853, .negSucc 7544, .ofNat 1562, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 12, .ofNat 12, .ofNat 4, .negSucc 22, .ofNat 7, .ofNat 73, .negSucc 185, .ofNat 231, .negSucc 69, .negSucc 389, .ofNat 1047, .negSucc 1403, .ofNat 602, .ofNat 1704, .negSucc 3914, .ofNat 2499, .ofNat 5620, .negSucc 20810, .ofNat 40596, .negSucc 59583, .ofNat 69630, .negSucc 66654, .ofNat 64681, .negSucc 100953, .ofNat 215231, .negSucc 412698, .ofNat 645621, .negSucc 839098, .ofNat 943736, .negSucc 965656, .ofNat 943720, .negSucc 900643, .ofNat 823324, .negSucc 690555, .ofNat 510224, .negSucc 322583, .ofNat 170982, .negSucc 74655, .ofNat 26336, .negSucc 7314, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 4, .ofNat 11, .negSucc 47, .ofNat 149, .negSucc 279, .ofNat 290, .negSucc 33, .negSucc 295, .ofNat 21, .ofNat 1593, .negSucc 4452, .ofNat 6987, .negSucc 6891, .ofNat 3739, .negSucc 1328, .ofNat 6661, .negSucc 25036, .ofNat 53628, .negSucc 76953, .ofNat 69683, .negSucc 11607, .negSucc 91038, .ofNat 198090, .negSucc 258855, .ofNat 256840, .negSucc 238860, .ofNat 293322, .negSucc 480434, .ofNat 766595, .negSucc 1027018, .ofNat 1127203, .negSucc 1017455, .ofNat 759258, .negSucc 469016, .ofNat 239002, .negSucc 99597, .ofNat 33438, .negSucc 8833, .ofNat 1770, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_47_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 3, .negSucc 4, .ofNat 3, .ofNat 8, .negSucc 13, .negSucc 15, .ofNat 112, .negSucc 305, .ofNat 633, .negSucc 1098, .ofNat 1628, .negSucc 2053, .ofNat 2189, .negSucc 2129, .ofNat 3190, .negSucc 8750, .ofNat 22663, .negSucc 45185, .ofNat 71893, .negSucc 98527, .ofNat 123839, .negSucc 143230, .ofNat 145217, .negSucc 127504, .ofNat 118891, .negSucc 168885, .ofNat 298882, .negSucc 464559, .ofNat 578732, .negSucc 578100, .ofNat 468554, .negSucc 310442, .ofNat 168303, .negSucc 74234, .ofNat 26294, .negSucc 7312, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 5, .ofNat 1, .negSucc 3, .negSucc 42, .ofNat 230, .negSucc 603, .ofNat 990, .negSucc 953, .ofNat 184, .ofNat 913, .negSucc 938, .negSucc 2324, .ofNat 11069, .negSucc 25086, .ofNat 39166, .negSucc 44925, .ofNat 39040, .negSucc 30949, .ofNat 40520, .negSucc 85373, .ofNat 167489, .negSucc 267848, .ofNat 351856, .negSucc 385184, .ofNat 356253, .negSucc 292629, .ofNat 253490, .negSucc 292634, .ofNat 414122, .negSucc 559078, .ofNat 642348, .negSucc 612259, .ofNat 482941, .negSucc 315098, .ofNat 169423, .negSucc 74423, .ofNat 26314, .negSucc 7313, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .ofNat 0, .negSucc 21, .ofNat 68, .negSucc 92, .ofNat 26, .ofNat 92, .negSucc 45, .negSucc 353, .ofNat 982, .negSucc 1410, .ofNat 1481, .negSucc 1963, .ofNat 4171, .negSucc 8445, .ofNat 13436, .negSucc 17246, .ofNat 19095, .negSucc 20448, .ofNat 26974, .negSucc 50784, .ofNat 107485, .negSucc 204273, .ofNat 327374, .negSucc 445522, .ofNat 535839, .negSucc 612734, .ofNat 725352, .negSucc 910387, .ofNat 1136771, .negSucc 1302980, .ofNat 1304463, .negSucc 1114522, .ofNat 803851, .negSucc 485832, .ofNat 244056, .negSucc 100758, .ofNat 33629, .negSucc 8853, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_47_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 4, .negSucc 16, .ofNat 24, .negSucc 2, .negSucc 42, .ofNat 46, .ofNat 70, .negSucc 285, .ofNat 459, .negSucc 410, .ofNat 140, .negSucc 20, .ofNat 784, .negSucc 3182, .ofNat 7234, .negSucc 11276, .ofNat 12291, .negSucc 8710, .ofNat 4325, .negSucc 9755, .ofNat 39249, .negSucc 103595, .ofNat 202896, .negSucc 324303, .ofNat 448184, .negSucc 561352, .ofNat 671370, .negSucc 810884, .ofNat 1018069, .negSucc 1292966, .ofNat 1563149, .negSucc 1705458, .ofNat 1625392, .negSucc 1329623, .ofNat 924006, .negSucc 541065, .ofNat 264576, .negSucc 106762, .ofNat 34960, .negSucc 9063, .ofNat 1792, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly19_47_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 4, .negSucc 5, .ofNat 14, .negSucc 63, .ofNat 180, .negSucc 283, .ofNat 177, .ofNat 248, .negSucc 641, .ofNat 224, .ofNat 1581, .negSucc 4444, .ofNat 6796, .negSucc 6073, .ofNat 307, .ofNat 8838, .negSucc 13263, .ofNat 61, .ofNat 37280, .negSucc 80256, .ofNat 77759, .ofNat 28809, .negSucc 255315, .ofNat 544890, .negSucc 797753, .ofNat 945405, .negSucc 1007538, .ofNat 1082082, .negSucc 1270856, .ofNat 1590068, .negSucc 1931928, .ofNat 2118590, .negSucc 2020496, .ofNat 1647686, .negSucc 1138310, .ofNat 661069, .negSucc 319790, .ofNat 127282, .negSucc 40963, .ofNat 10395, .negSucc 2001, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly19_47_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 0, .ofNat 2, .negSucc 5, .ofNat 3, .ofNat 10, .negSucc 16, .negSucc 3, .ofNat 107, .negSucc 420, .ofNat 1082, .negSucc 2036, .ofNat 2856, .negSucc 2885, .ofNat 1968, .negSucc 1438, .ofNat 4894, .negSucc 17705, .ofNat 43977, .negSucc 82020, .ofNat 123084, .negSucc 156865, .ofNat 181548, .negSucc 210546, .ofNat 265665, .negSucc 353002, .ofNat 439655, .negSucc 463757, .ofNat 383471, .negSucc 220441, .ofNat 48602, .ofNat 62948, .negSucc 95264, .ofNat 75618, .negSucc 42295, .ofNat 17689, .negSucc 5564, .ofNat 1288, .negSucc 207, .ofNat 21, .negSucc 0]
noncomputable def poly19_47_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 0, .ofNat 2, .negSucc 30, .ofNat 105, .negSucc 176, .ofNat 124, .ofNat 77, .negSucc 146, .negSucc 322, .ofNat 1342, .negSucc 2246, .ofNat 2278, .negSucc 1658, .ofNat 1658, .negSucc 3042, .ofNat 5237, .negSucc 7927, .ofNat 12053, .negSucc 16328, .ofNat 12695, .ofNat 11129, .negSucc 61516, .ofNat 133061, .negSucc 216921, .ofNat 315873, .negSucc 447577, .ofNat 629599, .negSucc 859721, .ofNat 1108010, .negSucc 1323021, .ofNat 1446038, .negSucc 1430824, .ofNat 1266400, .negSucc 989962, .ofNat 674782, .negSucc 395866, .ofNat 197106, .negSucc 81949, .ofNat 27875, .negSucc 7545, .ofNat 1562, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 3, .negSucc 0, .ofNat 6, .negSucc 2, .negSucc 11, .ofNat 30, .negSucc 62, .ofNat 179, .negSucc 389, .ofNat 376, .ofNat 496, .negSucc 2273, .ofNat 3282, .negSucc 805, .negSucc 5790, .ofNat 12560, .negSucc 12454, .negSucc 93, .ofNat 25505, .negSucc 58111, .ofNat 86878, .negSucc 98482, .ofNat 86317, .negSucc 63133, .ofNat 62740, .negSucc 116065, .ofNat 212023, .negSucc 282559, .ofNat 242776, .negSucc 63444, .negSucc 191009, .ofNat 401980, .negSucc 481099, .ofNat 423965, .negSucc 293626, .ofNat 163249, .negSucc 73073, .ofNat 26103, .negSucc 7292, .ofNat 1539, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 7, .ofNat 5, .ofNat 4, .negSucc 7, .negSucc 13, .ofNat 67, .negSucc 119, .ofNat 101, .ofNat 72, .negSucc 392, .ofNat 642, .negSucc 405, .negSucc 476, .ofNat 1168, .ofNat 144, .negSucc 4622, .ofNat 11283, .negSucc 18148, .ofNat 24835, .negSucc 33020, .ofNat 46115, .negSucc 72573, .ofNat 129624, .negSucc 236630, .ofNat 397081, .negSucc 587069, .ofNat 769385, .negSucc 925925, .ofNat 1073252, .negSucc 1234894, .ofNat 1392539, .negSucc 1473304, .ofNat 1399745, .negSucc 1158791, .ofNat 820630, .negSucc 490884, .ofNat 245217, .negSucc 100949, .ofNat 33649, .negSucc 8854, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_47_s32 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 4, .negSucc 16, .ofNat 145, .negSucc 392, .ofNat 572, .negSucc 379, .negSucc 92, .ofNat 9, .ofNat 1601, .negSucc 4643, .ofNat 7805, .negSucc 10323, .ofNat 13906, .negSucc 21253, .ofNat 31759, .negSucc 41384, .ofNat 50325, .negSucc 68877, .ofNat 110100, .negSucc 175884, .ofNat 255761, .negSucc 340807, .ofNat 429709, .negSucc 511837, .ofNat 549899, .negSucc 497099, .ofNat 343038, .negSucc 138314, .negSucc 35631, .ofNat 124162, .negSucc 129027, .ofNat 89964, .negSucc 46949, .ofNat 18809, .negSucc 5753, .ofNat 1308, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly19_47_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 3, .negSucc 5, .ofNat 5, .ofNat 0, .ofNat 6, .negSucc 11, .negSucc 42, .ofNat 203, .negSucc 405, .ofNat 583, .negSucc 1058, .ofNat 2786, .negSucc 6572, .ofNat 11509, .negSucc 14604, .ofNat 13941, .negSucc 14328, .ofNat 29686, .negSucc 77354, .ofNat 169113, .negSucc 307937, .ofNat 487668, .negSucc 685550, .ofNat 859900, .negSucc 983555, .ofNat 1102608, .negSucc 1343218, .ofNat 1810258, .negSucc 2447155, .ofNat 3008492, .negSucc 3206558, .ofNat 2914636, .negSucc 2248194, .ofNat 1467677, .negSucc 807657, .ofNat 372040, .negSucc 141869, .ofNat 44042, .negSucc 10856, .ofNat 2046, .negSucc 276, .ofNat 24, .negSucc 0]
noncomputable def poly19_47_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 32, .ofNat 103, .negSucc 168, .ofNat 120, .ofNat 76, .negSucc 178, .negSucc 232, .ofNat 1348, .negSucc 2748, .ofNat 3565, .negSucc 3385, .ofNat 3244, .negSucc 5350, .ofNat 11596, .negSucc 22061, .ofNat 33954, .negSucc 41271, .ofNat 37917, .negSucc 25724, .ofNat 20753, .negSucc 46457, .ofNat 113167, .negSucc 201444, .ofNat 270528, .negSucc 292361, .ofNat 282645, .negSucc 293249, .ofNat 363445, .negSucc 474551, .ofNat 557718, .negSucc 551004, .ofNat 449176, .negSucc 300752, .ofNat 164769, .negSucc 73303, .ofNat 26125, .negSucc 7293, .ofNat 1539, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s35 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 8, .ofNat 8, .negSucc 3, .ofNat 4, .negSucc 16, .ofNat 43, .negSucc 82, .ofNat 201, .negSucc 493, .ofNat 778, .negSucc 235, .negSucc 2096, .ofNat 5615, .negSucc 6978, .ofNat 2281, .ofNat 8065, .negSucc 16393, .ofNat 9973, .ofNat 23871, .negSucc 93122, .ofNat 197024, .negSucc 322877, .ofNat 450101, .negSucc 567931, .ofNat 697326, .negSucc 889639, .ofNat 1184301, .negSucc 1550024, .ofNat 1867826, .negSucc 1989934, .ofNat 1837635, .negSucc 1456735, .ofNat 984901, .negSucc 564132, .ofNat 271339, .negSucc 108243, .ofNat 35188, .negSucc 9085, .ofNat 1793, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly19_47_s36 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 7, .ofNat 6, .ofNat 1, .ofNat 0, .negSucc 19, .ofNat 70, .negSucc 166, .ofNat 359, .negSucc 682, .ofNat 916, .negSucc 340, .negSucc 1801, .ofNat 4821, .negSucc 5327, .negSucc 1025, .ofNat 14405, .negSucc 26846, .ofNat 24639, .ofNat 4392, .negSucc 64959, .ofNat 152630, .negSucc 254600, .ofNat 354498, .negSucc 446580, .ofNat 554424, .negSucc 730753, .ofNat 1018499, .negSucc 1391835, .ofNat 1734137, .negSucc 1892560, .ofNat 1777844, .negSucc 1426389, .ofNat 972439, .negSucc 560102, .ofNat 270352, .negSucc 108071, .ofNat 35169, .negSucc 9084, .ofNat 1793, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly19_47_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 3, .negSucc 0, .ofNat 11, .negSucc 16, .ofNat 15, .negSucc 53, .ofNat 331, .negSucc 1138, .ofNat 2452, .negSucc 3409, .ofNat 2663, .negSucc 103, .negSucc 1492, .negSucc 3038, .ofNat 19096, .negSucc 49678, .ofNat 91478, .negSucc 131825, .ofNat 155321, .negSucc 162801, .ofNat 185716, .negSucc 273340, .ofNat 454507, .negSucc 703863, .ofNat 942713, .negSucc 1077646, .ofNat 1052405, .negSucc 878716, .ofNat 625839, .negSucc 378026, .ofNat 191878, .negSucc 80769, .ofNat 27683, .negSucc 7525, .ofNat 1561, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 2, .negSucc 1, .ofNat 5, .negSucc 45, .ofNat 189, .negSucc 427, .ofNat 580, .negSucc 364, .negSucc 186, .ofNat 329, .ofNat 1216, .negSucc 5372, .ofNat 11499, .negSucc 16769, .ofNat 17897, .negSucc 15353, .ofNat 16611, .negSucc 34085, .ofNat 76937, .negSucc 140087, .ofNat 198671, .negSucc 218807, .ofNat 185870, .negSucc 129351, .ofNat 114506, .negSucc 195137, .ofNat 360511, .negSucc 523258, .ofNat 568733, .negSucc 436683, .ofNat 171586, .ofNat 104496, .negSucc 276677, .ofNat 307516, .negSucc 239343, .ofNat 142899, .negSucc 67088, .ofNat 24773, .negSucc 7082, .ofNat 1518, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 0, .negSucc 6, .ofNat 15, .negSucc 14, .ofNat 8, .negSucc 46, .ofNat 274, .negSucc 823, .ofNat 1553, .negSucc 1868, .ofNat 1150, .ofNat 373, .negSucc 1178, .negSucc 1326, .ofNat 10503, .negSucc 28889, .ofNat 53967, .negSucc 75470, .ofNat 81578, .negSucc 71717, .ofNat 61964, .negSucc 73859, .ofNat 115346, .negSucc 170036, .ofNat 201224, .negSucc 165588, .ofNat 30604, .ofNat 207329, .negSucc 509321, .ofNat 796365, .negSucc 976956, .ofNat 991999, .negSucc 848298, .ofNat 613373, .negSucc 373996, .ofNat 190891, .negSucc 80597, .ofNat 27664, .negSucc 7524, .ofNat 1561, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .ofNat 2, .negSucc 21, .ofNat 46, .negSucc 37, .negSucc 26, .ofNat 81, .ofNat 25, .negSucc 345, .ofNat 704, .negSucc 794, .ofNat 563, .negSucc 516, .ofNat 1478, .negSucc 3907, .ofNat 7526, .negSucc 11244, .ofNat 13282, .negSucc 12380, .ofNat 10648, .negSucc 15808, .ofNat 39499, .negSucc 90810, .ofNat 168975, .negSucc 261898, .ofNat 354007, .negSucc 438084, .ofNat 521889, .negSucc 626042, .ofNat 773512, .negSucc 968545, .ofNat 1172402, .negSucc 1303407, .ofNat 1281125, .negSucc 1087034, .ofNat 784432, .negSucc 476140, .ofNat 240522, .negSucc 99827, .ofNat 33460, .negSucc 8834, .ofNat 1770, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_47_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .ofNat 2, .negSucc 27, .ofNat 125, .negSucc 268, .ofNat 293, .negSucc 45, .negSucc 213, .negSucc 216, .ofNat 1740, .negSucc 3576, .ofNat 4169, .negSucc 3263, .ofNat 3376, .negSucc 7591, .ofNat 15546, .negSucc 23450, .ofNat 28602, .negSucc 30769, .ofNat 27296, .negSucc 11071, .negSucc 20611, .ofNat 57061, .negSucc 84681, .ofNat 114314, .negSucc 191998, .ofNat 366343, .negSucc 633108, .ofNat 912290, .negSucc 1088541, .ofNat 1085346, .negSucc 911662, .ofNat 647499, .negSucc 388381, .ofNat 195547, .negSucc 81717, .ofNat 27853, .negSucc 7544, .ofNat 1562, .negSucc 231, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s42 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 5, .negSucc 12, .ofNat 12, .ofNat 4, .negSucc 22, .ofNat 7, .ofNat 73, .negSucc 185, .ofNat 231, .negSucc 69, .negSucc 389, .ofNat 1047, .negSucc 1403, .ofNat 602, .ofNat 1704, .negSucc 3914, .ofNat 2499, .ofNat 5620, .negSucc 20810, .ofNat 40596, .negSucc 59583, .ofNat 69630, .negSucc 66654, .ofNat 64681, .negSucc 100953, .ofNat 215231, .negSucc 412698, .ofNat 645621, .negSucc 839098, .ofNat 943736, .negSucc 965656, .ofNat 943720, .negSucc 900643, .ofNat 823324, .negSucc 690555, .ofNat 510224, .negSucc 322583, .ofNat 170982, .negSucc 74655, .ofNat 26336, .negSucc 7314, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 5, .ofNat 11, .negSucc 19, .ofNat 24, .negSucc 12, .ofNat 7, .negSucc 7, .negSucc 71, .ofNat 321, .negSucc 596, .ofNat 633, .negSucc 968, .ofNat 3904, .negSucc 12249, .ofNat 25348, .negSucc 36399, .ofNat 37167, .negSucc 30657, .ofNat 42287, .negSucc 116546, .ofNat 298502, .negSucc 614567, .ofNat 1060907, .negSucc 1591699, .ofNat 2116903, .negSucc 2554289, .ofNat 2942376, .negSucc 3501268, .ofNat 4495967, .negSucc 5941127, .ofNat 7420848, .negSucc 8264776, .ofNat 7989176, .negSucc 6632028, .ofNat 4704803, .negSucc 2840454, .ofNat 1451209, .negSucc 622172, .ofNat 221101, .negSucc 63984, .ofNat 14696, .negSucc 2576, .ofNat 324, .negSucc 25, .ofNat 1]
noncomputable def poly19_47_s44 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 2, .negSucc 4, .ofNat 11, .negSucc 47, .ofNat 149, .negSucc 279, .ofNat 290, .negSucc 33, .negSucc 295, .ofNat 21, .ofNat 1593, .negSucc 4452, .ofNat 6987, .negSucc 6891, .ofNat 3739, .negSucc 1328, .ofNat 6661, .negSucc 25036, .ofNat 53628, .negSucc 76953, .ofNat 69683, .negSucc 11607, .negSucc 91038, .ofNat 198090, .negSucc 258855, .ofNat 256840, .negSucc 238860, .ofNat 293322, .negSucc 480434, .ofNat 766595, .negSucc 1027018, .ofNat 1127203, .negSucc 1017455, .ofNat 759258, .negSucc 469016, .ofNat 239002, .negSucc 99597, .ofNat 33438, .negSucc 8833, .ofNat 1770, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_47_s45 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 3, .negSucc 5, .ofNat 3, .ofNat 8, .negSucc 8, .negSucc 18, .ofNat 100, .negSucc 277, .ofNat 601, .negSucc 1029, .ofNat 1243, .negSucc 583, .negSucc 1401, .ofNat 3732, .negSucc 2882, .negSucc 5983, .ofNat 24052, .negSucc 43639, .ofNat 49758, .negSucc 29752, .negSucc 17317, .ofNat 80073, .negSucc 141929, .ofNat 190618, .negSucc 229626, .ofNat 290171, .negSucc 428965, .ofNat 693811, .negSucc 1067844, .ofNat 1442259, .negSucc 1661497, .ofNat 1620679, .negSucc 1336252, .ofNat 929631, .negSucc 543610, .ofNat 265335, .negSucc 106912, .ofNat 34978, .negSucc 9064, .ofNat 1792, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly19_47_s46 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 4, .ofNat 1, .negSucc 3, .negSucc 37, .ofNat 227, .negSucc 615, .ofNat 1018, .negSucc 985, .ofNat 253, .ofNat 528, .ofNat 531, .negSucc 5915, .ofNat 16931, .negSucc 31159, .ofNat 41933, .negSucc 43536, .ofNat 40586, .negSucc 53084, .ofNat 109295, .negSucc 226530, .ofNat 390793, .negSucc 554995, .ofNat 669979, .negSucc 733702, .ofNat 815310, .negSucc 1020477, .ofNat 1411861, .negSucc 1939211, .ofNat 2434482, .negSucc 2689130, .ofNat 2573470, .negSucc 2116815, .ofNat 1486807, .negSucc 885003, .ofNat 442071, .negSucc 182876, .ofNat 61523, .negSucc 16400, .ofNat 3333, .negSucc 484, .ofNat 45, .negSucc 1]
noncomputable def poly19_47_s47 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .ofNat 0, .negSucc 24, .ofNat 73, .negSucc 94, .ofNat 24, .ofNat 100, .negSucc 54, .negSucc 360, .ofNat 1009, .negSucc 1423, .ofNat 1370, .negSucc 1435, .ofNat 2668, .negSucc 5326, .ofNat 8543, .negSucc 11504, .ofNat 14241, .negSucc 17041, .ofNat 20641, .negSucc 28184, .ofNat 45802, .negSucc 78275, .ofNat 122269, .negSucc 165572, .ofNat 197425, .negSucc 220639, .ofNat 249140, .negSucc 291719, .ofNat 344113, .negSucc 399567, .ofNat 457234, .negSucc 510609, .ofNat 534807, .negSucc 500178, .ofNat 402269, .negSucc 271641, .ofNat 151543, .negSucc 68838, .ofNat 25025, .negSucc 7105, .ofNat 1519, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s48 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 4, .negSucc 17, .ofNat 24, .negSucc 2, .negSucc 37, .ofNat 43, .ofNat 58, .negSucc 257, .ofNat 427, .negSucc 341, .negSucc 244, .ofNat 1449, .negSucc 2806, .ofNat 2679, .ofNat 1161, .negSucc 8509, .ofNat 13680, .negSucc 7164, .negSucc 17809, .ofNat 59019, .negSucc 101907, .ofNat 119708, .negSucc 84250, .negSucc 6180, .ofNat 99666, .negSucc 102295, .negSucc 56477, .ofNat 347486, .negSucc 628507, .ofNat 727393, .negSucc 566902, .ofNat 225663, .ofNat 120836, .negSucc 325757, .ofNat 354101, .negSucc 268417, .ofNat 156123, .negSucc 71553, .ofNat 25873, .negSucc 7270, .ofNat 1538, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s49 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 8, .ofNat 22, .negSucc 41, .ofNat 57, .negSucc 44, .ofNat 21, .negSucc 4, .negSucc 104, .ofNat 468, .negSucc 905, .ofNat 874, .negSucc 928, .ofNat 4932, .negSucc 19044, .ofNat 44864, .negSucc 72033, .ofNat 82188, .negSucc 70212, .ofNat 71217, .negSucc 168339, .ofNat 467083, .negSucc 1050586, .ofNat 1940776, .negSucc 3071087, .ofNat 4280055, .negSucc 5382026, .ofNat 6352878, .negSucc 7499086, .ofNat 9339726, .negSucc 12120808, .ofNat 15327176, .negSucc 17735350, .ofNat 18121934, .negSucc 16090402, .ofNat 12325763, .negSucc 8110377, .ofNat 4563175, .negSucc 2181644, .ofNat 878463, .negSucc 294171, .ofNat 80474, .negSucc 17526, .ofNat 2924, .negSucc 350, .ofNat 27, .negSucc 0]
noncomputable def poly19_47_s50 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 3, .negSucc 7, .ofNat 21, .negSucc 69, .ofNat 210, .negSucc 436, .ofNat 571, .negSucc 313, .negSucc 302, .ofNat 392, .ofNat 1584, .negSucc 6401, .ofNat 12113, .negSucc 13819, .ofNat 7740, .ofNat 2198, .negSucc 2295, .negSucc 23076, .ofNat 76277, .negSucc 132309, .ofNat 137131, .negSucc 29256, .negSucc 216947, .ofNat 554430, .negSucc 875426, .ofNat 1087148, .negSucc 1206534, .ofNat 1388395, .negSucc 1829198, .ofNat 2589520, .negSucc 3477327, .ofNat 4119422, .negSucc 4194384, .ofNat 3644695, .negSucc 2697472, .ofNat 1696950, .negSucc 903719, .ofNat 404547, .negSucc 150534, .ofNat 45793, .negSucc 11108, .ofNat 2069, .negSucc 277, .ofNat 24, .negSucc 0]
noncomputable def poly19_47_s51 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 4, .negSucc 3, .negSucc 1, .ofNat 18, .negSucc 24, .negSucc 8, .ofNat 129, .negSucc 418, .ofNat 954, .negSucc 1618, .ofNat 1917, .negSucc 1153, .negSucc 758, .ofNat 2243, .ofNat 651, .negSucc 13386, .ofNat 38657, .negSucc 70079, .ofNat 91670, .negSucc 89016, .ofNat 64469, .negSucc 40125, .ofNat 43298, .negSucc 85932, .ofNat 151207, .negSucc 191035, .ofNat 137075, .ofNat 67335, .negSucc 419165, .ofNat 826390, .negSucc 1138556, .ofNat 1232451, .negSucc 1088950, .ofNat 796686, .negSucc 484310, .ofNat 243826, .negSucc 100736, .ofNat 33628, .negSucc 8853, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_47_s52 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 0, .negSucc 0, .negSucc 25, .ofNat 103, .negSucc 178, .ofNat 132, .ofNat 68, .negSucc 153, .negSucc 295, .ofNat 1329, .negSucc 2357, .ofNat 2806, .negSucc 3161, .ofNat 4777, .negSucc 7935, .ofNat 10979, .negSucc 12781, .ofNat 15460, .negSucc 22661, .ofNat 35295, .negSucc 50553, .ofNat 64481, .negSucc 72043, .ofNat 63028, .negSucc 22540, .negSucc 55482, .ofNat 153387, .negSucc 241053, .ofNat 315352, .negSucc 419608, .ofNat 598809, .negSucc 826911, .ofNat 997356, .negSucc 1004308, .ofNat 832995, .negSucc 566749, .ofNat 315020, .negSucc 141934, .ofNat 51129, .negSucc 14398, .ofNat 3058, .negSucc 460, .ofNat 44, .negSucc 1]
noncomputable def poly19_47_s53 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 4, .ofNat 0, .ofNat 5, .negSucc 2, .negSucc 8, .ofNat 33, .negSucc 50, .ofNat 17, .ofNat 148, .negSucc 588, .ofNat 1448, .negSucc 2560, .ofNat 3180, .negSucc 2397, .ofNat 454, .ofNat 111, .ofNat 5674, .negSucc 24323, .ofNat 60665, .negSucc 111124, .ofNat 160022, .negSucc 190192, .ofNat 205520, .negSucc 242111, .ofNat 348725, .negSucc 547711, .ofNat 808592, .negSucc 1053076, .ofNat 1184323, .negSucc 1125181, .ofNat 855989, .negSucc 438157, .ofNat 253, .ofNat 321282, .negSucc 453420, .ofNat 416439, .negSucc 292065, .ofNat 163017, .negSucc 73051, .ofNat 26102, .negSucc 7292, .ofNat 1539, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly19_47_s54 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 8, .ofNat 5, .ofNat 4, .negSucc 2, .negSucc 16, .ofNat 55, .negSucc 91, .ofNat 69, .ofNat 141, .negSucc 777, .ofNat 2112, .negSucc 3996, .ofNat 5385, .negSucc 4904, .ofNat 2911, .negSucc 3233, .ofNat 12829, .negSucc 40283, .ofNat 93610, .negSucc 174177, .ofNat 269419, .negSucc 359720, .ofNat 447747, .negSucc 585148, .ofNat 856138, .negSucc 1314917, .ofNat 1927756, .negSucc 2572502, .ofNat 3093612, .negSucc 3364946, .ofNat 3323661, .negSucc 2977860, .ofNat 2403611, .negSucc 1728696, .ofNat 1093278, .negSucc 599337, .ofNat 280426, .negSucc 110036, .ofNat 35442, .negSucc 9108, .ofNat 1794, .negSucc 253, .ofNat 23, .negSucc 0]

noncomputable def poly19_47 : ℕ → List ℤ
  | 0 => poly19_47_s0
  | 1 => poly19_47_s1
  | 2 => poly19_47_s2
  | 3 => poly19_47_s3
  | 4 => poly19_47_s4
  | 5 => poly19_47_s5
  | 6 => poly19_47_s6
  | 7 => poly19_47_s7
  | 8 => poly19_47_s8
  | 9 => poly19_47_s9
  | 10 => poly19_47_s10
  | 11 => poly19_47_s11
  | 12 => poly19_47_s12
  | 13 => poly19_47_s13
  | 14 => poly19_47_s14
  | 15 => poly19_47_s15
  | 16 => poly19_47_s16
  | 17 => poly19_47_s17
  | 18 => poly19_47_s18
  | 19 => poly19_47_s19
  | 20 => poly19_47_s20
  | 21 => poly19_47_s21
  | 22 => poly19_47_s22
  | 23 => poly19_47_s23
  | 24 => poly19_47_s24
  | 25 => poly19_47_s25
  | 26 => poly19_47_s26
  | 27 => poly19_47_s27
  | 28 => poly19_47_s28
  | 29 => poly19_47_s29
  | 30 => poly19_47_s30
  | 31 => poly19_47_s31
  | 32 => poly19_47_s32
  | 33 => poly19_47_s33
  | 34 => poly19_47_s34
  | 35 => poly19_47_s35
  | 36 => poly19_47_s36
  | 37 => poly19_47_s37
  | 38 => poly19_47_s38
  | 39 => poly19_47_s39
  | 40 => poly19_47_s40
  | 41 => poly19_47_s41
  | 42 => poly19_47_s42
  | 43 => poly19_47_s43
  | 44 => poly19_47_s44
  | 45 => poly19_47_s45
  | 46 => poly19_47_s46
  | 47 => poly19_47_s47
  | 48 => poly19_47_s48
  | 49 => poly19_47_s49
  | 50 => poly19_47_s50
  | 51 => poly19_47_s51
  | 52 => poly19_47_s52
  | 53 => poly19_47_s53
  | 54 => poly19_47_s54
  | 55 => []
  | 56 => polyD19_47
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit19_47 : OrbitCert where
  a := 19
  b := 47
  k := 3
  n := 55
  node := node19_47
  win := winIdx19_47
  lose := loseIdx19_47
  dist := dist19_47
  poly := poly19_47
  polyD := polyD19_47

theorem orbit19_47_graph : orbit19_47.checkGraph = true := by
  decide +kernel

theorem orbit19_47_harmonic_part1 :
    (List.range' 0 20).all orbit19_47.harmonicAt = true := by
  decide +kernel

theorem orbit19_47_harmonic_part2 :
    (List.range' 20 20).all orbit19_47.harmonicAt = true := by
  decide +kernel

theorem orbit19_47_harmonic_part3 :
    (List.range' 40 15).all orbit19_47.harmonicAt = true := by
  decide +kernel

theorem orbit19_47_harmonic : ∀ i < orbit19_47.n, orbit19_47.harmonicAt i = true := by
  intro i hi
  have hn : orbit19_47.n = 55 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 55)) with h | h | h
  · exact range'_all_apply orbit19_47_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit19_47_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit19_47_harmonic_part3 (by omega) (by omega)

theorem orbit19_47_excess :
    zpolyEq (orbit19_47.excessPoly 27 49 5)
      (zpolyShift 5 (zpolyMulOneSub2W polyR19_47)) = true := by
  decide +kernel

theorem polyR19_47_bern : bernCert polyR19_47 bernR19_47 = true := by
  decide +kernel

theorem polyD19_47_bern : bernCert polyD19_47 bernD19_47 = true := by
  decide +kernel

theorem polyR19_47_quarter : homogQuarter polyR19_47 = (43378166737925522951323896, 44) := by
  decide +kernel

theorem polyD19_47_quarter : homogQuarter polyD19_47 = (19725423681730564311863876332, 47) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{19/47} ⊆ S_{19/47}`: the cap is obstructed. -/
theorem coarseGrid_subset_19_47 :
    CoarseGrid 47 ⊆ ReachableOneSubL ((19 : ℝ) / 47) := by
  have hmem : (19, 47) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (19, 47) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 19/47`. -/
theorem no_schweinsberg_19_47 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((19 : ℝ) / 47) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 19) (b := 47)
    (by omega) (by omega) coarseGrid_subset_19_47

theorem fortune_19_47_mem :
    ((1 : ℝ) / 2) ∈ Set.Ioo ((19 : ℝ) / 47) (1 - ((19 : ℝ) / 47)) := by
  constructor <;> norm_num

theorem stake_19_47_lt_boldStake :
    ((151 : ℝ) / 376) < boldStake ((19 : ℝ) / 47) ((1 : ℝ) / 2) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_19_47 :
    IsValidStake ((19 : ℝ) / 47) ((1 : ℝ) / 2) ((151 : ℝ) / 376) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR19_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR19_47 w :=
  zpolyEval_pos_of_bernCert polyR19_47_bern hw

lemma polyD19_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD19_47 w :=
  zpolyEval_pos_of_bernCert polyD19_47_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 19/47` at
`(1/2, 151/376)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_19_47_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((19 : ℝ) / 47) w Q) :
    bellmanExcess w Q ((1 : ℝ) / 2) ((151 : ℝ) / 376) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR19_47 w / zpolyEval polyD19_47 w :=
  orbit19_47.excess_eq orbit19_47_graph orbit19_47_harmonic
    (ix := 27) (ip := 49) (im := 5) (by decide) (by decide) (by decide)
    orbit19_47_excess
    (by rw [show orbit19_47.a = 19 from rfl, show orbit19_47.b = 47 from rfl]; norm_num)
    (by rw [show orbit19_47.node 27 = 188 from rfl, show orbit19_47.M = 376 from rfl]; norm_num)
    (by rw [show orbit19_47.node 49 = 339 from rfl, show orbit19_47.M = 376 from rfl]; norm_num)
    (by rw [show orbit19_47.node 5 = 37 from rfl, show orbit19_47.M = 376 from rfl]; norm_num)
    hw (polyD19_47_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_19_47_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((19 : ℝ) / 47) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((1 : ℝ) / 2) ((151 : ℝ) / 376) =
      5422270842240690368915487 / 78901694726922257247455505328 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_19_47_eq_rat hw hQ, zpolyEval_quarter polyR19_47_quarter,
    zpolyEval_quarter polyD19_47_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `151/376` strictly beats bold play at `1/2`. -/
theorem bellmanExcess_19_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((19 : ℝ) / 47) w Q) :
    0 < bellmanExcess w Q ((1 : ℝ) / 2) ((151 : ℝ) / 376) := by
  rw [bellmanExcess_19_47_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR19_47_pos hw
  have hD_pos := polyD19_47_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (19/47) w` has strictly positive
one-step Bellman excess at `(1/2, 151/376)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_19_47_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((19 : ℝ) / 47) w) ((1 : ℝ) / 2) ((151 : ℝ) / 376) :=
  bellmanExcess_19_47_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 19/47` (used in `Sturm50`). -/
theorem witness_19_47 :
    ∃ x s : ℝ, x ∈ DyadicOver 47 ∧ s ∈ DyadicOver 47 ∧
      0 < s ∧ s < boldStake ((19 : ℝ) / 47) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((19 : ℝ) / 47) w) x s :=
  ⟨((1 : ℝ) / 2), ((151 : ℝ) / 376),
    ⟨3, 188, by push_cast; norm_num⟩,
    ⟨3, 151, by push_cast; norm_num⟩,
    by norm_num, stake_19_47_lt_boldStake, fun _ hw => boldValue_19_47_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 19/47` (used in `Sturm50`). -/
theorem valid_witness_19_47 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((19 : ℝ) / 47) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((19 : ℝ) / 47) w) x s :=
  ⟨((1 : ℝ) / 2), ⟨by norm_num, by norm_num⟩, ((151 : ℝ) / 376), isValidStake_19_47,
    fun _ hw => boldValue_19_47_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 11/49`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 65/196` and stake `s = 43/196` (bold stake `11/49`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 55 states `node i / 196`
(`196 = 2^2 · 49`). Each state's bold value is `poly i / D` with `D` of degree
48; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 43. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node11_49 : ℕ → ℕ
  | 0 => 4
  | 1 => 8
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 21
  | 6 => 22
  | 7 => 24
  | 8 => 28
  | 9 => 32
  | 10 => 36
  | 11 => 40
  | 12 => 42
  | 13 => 44
  | 14 => 48
  | 15 => 52
  | 16 => 56
  | 17 => 60
  | 18 => 64
  | 19 => 65
  | 20 => 66
  | 21 => 68
  | 22 => 72
  | 23 => 80
  | 24 => 84
  | 25 => 88
  | 26 => 92
  | 27 => 96
  | 28 => 100
  | 29 => 104
  | 30 => 108
  | 31 => 109
  | 32 => 110
  | 33 => 112
  | 34 => 116
  | 35 => 124
  | 36 => 128
  | 37 => 132
  | 38 => 136
  | 39 => 140
  | 40 => 144
  | 41 => 148
  | 42 => 152
  | 43 => 153
  | 44 => 154
  | 45 => 156
  | 46 => 160
  | 47 => 164
  | 48 => 168
  | 49 => 172
  | 50 => 176
  | 51 => 180
  | 52 => 184
  | 53 => 188
  | 54 => 192
  | 55 => 0
  | 56 => 196
  | _ => 0

noncomputable def winIdx11_49 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 7
  | 3 => 9
  | 4 => 11
  | 5 => 12
  | 6 => 13
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 22
  | 11 => 23
  | 12 => 24
  | 13 => 25
  | 14 => 26
  | 15 => 27
  | 16 => 28
  | 17 => 29
  | 18 => 30
  | 19 => 31
  | 20 => 32
  | 21 => 33
  | 22 => 34
  | 23 => 35
  | 24 => 36
  | 25 => 37
  | 26 => 38
  | 27 => 39
  | 28 => 40
  | 29 => 41
  | 30 => 42
  | 31 => 43
  | 32 => 44
  | 33 => 45
  | 34 => 46
  | 35 => 48
  | 36 => 49
  | 37 => 50
  | 38 => 51
  | 39 => 52
  | 40 => 53
  | 41 => 54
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

noncomputable def loseIdx11_49 : ℕ → ℕ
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
  | 14 => 0
  | 15 => 1
  | 16 => 2
  | 17 => 3
  | 18 => 4
  | 19 => 5
  | 20 => 6
  | 21 => 7
  | 22 => 8
  | 23 => 10
  | 24 => 11
  | 25 => 13
  | 26 => 14
  | 27 => 15
  | 28 => 16
  | 29 => 17
  | 30 => 18
  | 31 => 19
  | 32 => 20
  | 33 => 21
  | 34 => 22
  | 35 => 23
  | 36 => 24
  | 37 => 25
  | 38 => 26
  | 39 => 27
  | 40 => 28
  | 41 => 29
  | 42 => 30
  | 43 => 32
  | 44 => 33
  | 45 => 34
  | 46 => 35
  | 47 => 37
  | 48 => 39
  | 49 => 41
  | 50 => 45
  | 51 => 47
  | 52 => 49
  | 53 => 51
  | 54 => 53
  | _ => 55

noncomputable def dist11_49 : ℕ → ℕ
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
  | 25 => 2
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 3
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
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

/-- Common denominator `D` (degree 48) of every orbit value. -/
noncomputable def polyD11_49 : List ℤ := [.ofNat 1, .negSucc 16, .ofNat 147, .negSucc 850, .ofNat 3683, .negSucc 12646, .ofNat 35786, .negSucc 85772, .ofNat 178361, .negSucc 330279, .ofNat 563467, .negSucc 925847, .ofNat 1531946, .negSucc 2604233, .ofNat 4467852, .negSucc 7445898, .ofNat 11651520, .negSucc 16771536, .ofNat 22015477, .negSucc 26363030, .ofNat 29047250, .negSucc 29970174, .ofNat 29674759, .negSucc 28734432, .ofNat 26875353, .negSucc 22492698, .ofNat 13130509, .ofNat 3087257, .negSucc 25815936, .ofNat 51717289, .negSucc 75243066, .ofNat 90733840, .negSucc 94743589, .ofNat 87338673, .negSucc 71756192, .ofNat 52775355, .negSucc 34791806, .ofNat 20537157, .negSucc 10821542, .ofNat 5064330, .negSucc 2089626, .ofNat 752622, .negSucc 233417, .ofNat 61182, .negSucc 13199, .ofNat 2254, .negSucc 285, .ofNat 24, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 43). -/
noncomputable def polyR11_49 : List ℤ := [.ofNat 1, .negSucc 17, .ofNat 161, .negSucc 947, .ofNat 4111, .negSucc 13934, .ofNat 38299, .negSucc 87539, .ofNat 169856, .negSucc 285619, .ofNat 427071, .negSucc 587907, .ofNat 777379, .negSucc 1025423, .ofNat 1371450, .negSucc 1844159, .ofNat 2443867, .negSucc 3128805, .ofNat 3805894, .negSucc 4341608, .ofNat 4605183, .negSucc 4511336, .ofNat 3998373, .negSucc 2938058, .ofNat 1092461, .ofNat 1746334, .negSucc 5463596, .ofNat 9419553, .negSucc 12589339, .ofNat 14036013, .negSucc 13406881, .ofNat 11100030, .negSucc 8004730, .ofNat 5031766, .negSucc 2750334, .ofNat 1300107, .negSucc 526881, .ofNat 180740, .negSucc 51535, .ofNat 11899, .negSucc 2138, .ofNat 281, .negSucc 23, .ofNat 1]

noncomputable def bernR11_49 : List ℕ := [2708331533, 131746622928, 3141727206396, 48941389091048, 559946147606448, 5015569418382080, 36611924930364928, 223854277180284672, 1169399660095339776, 5297791785876146688, 21056011220593053696, 74091711394978736128, 232516814246243360768, 654645368586187784192, 1661589531934767267840, 3816978007065034358784, 7961326370011573846016, 15116124639387378909184, 26179901333847652958208, 41423018919273603530752, 59943924066842584285184, 79393506499083125129216, 96271917418000920084480, 106871850583426091450368, 108564071796935948763136, 100834607174837499592704, 85526049270088136130560, 66134278271905334034432, 46522000234056077279232, 29690750343728896933888, 17134431400452799070208, 8905067576430421868544, 4147340602904145821696, 1720423882285404651520, 630955759905869398016, 202693418543988342784, 56374771370357161984, 13372003543607672832, 2651565473992278016, 427595124239761408, 53865074644746240, 4971991580803072, 299067162755072, 8796093022208]

noncomputable def bernD11_49 : List ℕ := [1011268756071, 48540900291408, 1148591404641240, 17853395803489008, 204955897028219712, 1852417001859982272, 13721488490356056704, 85622738381273227008, 459148942144945702144, 2147924698680724714496, 8868562609382183779328, 32619727738451346434048, 107683554006232410664960, 321008111191657527926784, 868499603543979794579456, 2141533741364432688676864, 4829354397572100478337024, 9988770083076162686287872, 18994350883752714718412800, 33271082611636553388654592, 53766531089524907358289920, 80256688740885949690413056, 110753578100296159214960640, 141382493844912956648718336, 167003664705480522117152768, 182541130091056796320923648, 184583817759834736540254208, 172583453899590733100220416, 149083256023175234318237696, 118851611539013200221569024, 87319575185029796647141376, 59017545012912493839777792, 36616613260637512715468800, 20800648166920923299971072, 10785293346587614937874432, 5085582622329535798968320, 2171164082470801522032640, 834838182200942801190912, 287288195941558147612672, 87799797017329799266304, 23605246444151452467200, 5516938550844621586432, 1103928005344962281472, 185347973629083648000, 25398067690741956608, 2727949921163411456, 215398725927829504, 11118261580070912, 281474976710656]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly11_49_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 116, .negSucc 603, .ofNat 2357, .negSucc 7306, .ofNat 18729, .negSucc 41151, .ofNat 81012, .negSucc 151579, .ofNat 286343, .negSucc 558331, .ofNat 1086326, .negSucc 1992491, .ofNat 3285417, .negSucc 4699486, .ofNat 5607185, .negSucc 5157805, .ofNat 2698422, .ofNat 1691107, .negSucc 6910623, .ofNat 11115593, .negSucc 12534744, .ofNat 10394433, .negSucc 5367834, .negSucc 752911, .ofNat 5951813, .negSucc 8892399, .ofNat 9332900, .negSucc 7934850, .ofNat 5721667, .negSucc 3564327, .ofNat 1930914, .negSucc 909344, .ofNat 370183, .negSucc 128857, .ofNat 37707, .negSucc 9041, .ofNat 1709, .negSucc 238, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 116, .negSucc 603, .ofNat 2357, .negSucc 7306, .ofNat 18729, .negSucc 41151, .ofNat 81012, .negSucc 151579, .ofNat 286343, .negSucc 558331, .ofNat 1086326, .negSucc 1992491, .ofNat 3285417, .negSucc 4699486, .ofNat 5607185, .negSucc 5157805, .ofNat 2698422, .ofNat 1691107, .negSucc 6910623, .ofNat 11115593, .negSucc 12534744, .ofNat 10394433, .negSucc 5367834, .negSucc 752911, .ofNat 5951813, .negSucc 8892399, .ofNat 9332900, .negSucc 7934850, .ofNat 5721667, .negSucc 3564327, .ofNat 1930914, .negSucc 909344, .ofNat 370183, .negSucc 128857, .ofNat 37707, .negSucc 9041, .ofNat 1709, .negSucc 238, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 28, .ofNat 213, .negSucc 1035, .ofNat 3704, .negSucc 10245, .ofNat 22459, .negSucc 38996, .ofNat 51287, .negSucc 40655, .negSucc 20997, .ofNat 167351, .negSucc 434281, .ofNat 861596, .negSucc 1501190, .ofNat 2424167, .negSucc 3705050, .ofNat 5353062, .negSucc 7184404, .ofNat 8699884, .negSucc 9104982, .ofNat 7588539, .negSucc 3806447, .negSucc 1707500, .ofNat 7548119, .negSucc 11982637, .ofNat 13762732, .negSucc 12702329, .ofNat 9662652, .negSucc 6000745, .ofNat 2880870, .negSucc 861845, .negSucc 96048, .ofNat 353332, .negSucc 293973, .ofNat 166668, .negSucc 72759, .ofNat 25139, .negSucc 6838, .ofNat 1425, .negSucc 214, .ofNat 21, .negSucc 0]
noncomputable def poly11_49_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 116, .negSucc 603, .ofNat 2357, .negSucc 7306, .ofNat 18729, .negSucc 41151, .ofNat 81012, .negSucc 151579, .ofNat 286343, .negSucc 558331, .ofNat 1086326, .negSucc 1992491, .ofNat 3285417, .negSucc 4699486, .ofNat 5607185, .negSucc 5157805, .ofNat 2698422, .ofNat 1691107, .negSucc 6910623, .ofNat 11115593, .negSucc 12534744, .ofNat 10394433, .negSucc 5367834, .negSucc 752911, .ofNat 5951813, .negSucc 8892399, .ofNat 9332900, .negSucc 7934850, .ofNat 5721667, .negSucc 3564327, .ofNat 1930914, .negSucc 909344, .ofNat 370183, .negSucc 128857, .ofNat 37707, .negSucc 9041, .ofNat 1709, .negSucc 238, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 86, .negSucc 382, .ofNat 1320, .negSucc 3958, .ofNat 11472, .negSucc 33445, .ofNat 94265, .negSucc 241435, .ofNat 538882, .negSucc 1022672, .ofNat 1610655, .negSucc 2003867, .ofNat 1673754, .negSucc 33713, .negSucc 3205876, .ofNat 7671110, .negSucc 12222983, .ofNat 15295165, .negSucc 15554529, .ofNat 12507168, .negSucc 6682982, .negSucc 670508, .ofNat 8123574, .negSucc 14483923, .ofNat 18951758, .negSucc 21107801, .ofNat 20897192, .negSucc 18649457, .ofNat 15045392, .negSucc 10951609, .ofNat 7163432, .negSucc 4187792, .ofNat 2173536, .negSucc 993238, .ofNat 395407, .negSucc 135242, .ofNat 39006, .negSucc 9239, .ofNat 1729, .negSucc 239, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 49, .negSucc 37, .negSucc 828, .ofNat 6065, .negSucc 25780, .ofNat 81177, .negSucc 205048, .ofNat 431828, .negSucc 773264, .ofNat 1182879, .negSucc 1521020, .ofNat 1542444, .negSucc 938089, .negSucc 542860, .ofNat 2910441, .negSucc 5788650, .ofNat 8443194, .negSucc 10033035, .ofNat 9956427, .negSucc 8052887, .ofNat 4532311, .ofNat 240877, .negSucc 5842816, .ofNat 11657617, .negSucc 16719224, .ofNat 19843783, .negSucc 20122903, .ofNat 17468030, .negSucc 12770465, .ofNat 7512041, .negSucc 3078333, .ofNat 218558, .ofNat 1067404, .negSucc 1263304, .ofNat 952746, .negSucc 555949, .ofNat 263545, .negSucc 102660, .ofNat 32667, .negSucc 8328, .ofNat 1643, .negSucc 235, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 230, .negSucc 1181, .ofNat 4545, .negSucc 13909, .ofNat 35427, .negSucc 78212, .ofNat 156414, .negSucc 296459, .ofNat 550015, .negSucc 1002742, .ofNat 1758514, .negSucc 2884675, .ofNat 4335807, .negSucc 5912144, .ofNat 7312502, .negSucc 8283307, .ofNat 8774698, .negSucc 8967547, .ofNat 9094120, .negSucc 9124696, .ofNat 8536373, .negSucc 6397731, .ofNat 1838260, .ofNat 5304320, .negSucc 14064939, .ofNat 22505950, .negSucc 28456448, .ofNat 30452817, .negSucc 28343025, .ofNat 23232024, .negSucc 16865690, .ofNat 10861523, .negSucc 6196946, .ofNat 3120391, .negSucc 1377933, .ofNat 528704, .negSucc 173987, .ofNat 48223, .negSucc 10967, .ofNat 1969, .negSucc 261, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 28, .ofNat 213, .negSucc 1035, .ofNat 3704, .negSucc 10245, .ofNat 22459, .negSucc 38996, .ofNat 51287, .negSucc 40655, .negSucc 20997, .ofNat 167351, .negSucc 434281, .ofNat 861596, .negSucc 1501190, .ofNat 2424167, .negSucc 3705050, .ofNat 5353062, .negSucc 7184404, .ofNat 8699884, .negSucc 9104982, .ofNat 7588539, .negSucc 3806447, .negSucc 1707500, .ofNat 7548119, .negSucc 11982637, .ofNat 13762732, .negSucc 12702329, .ofNat 9662652, .negSucc 6000745, .ofNat 2880870, .negSucc 861845, .negSucc 96048, .ofNat 353332, .negSucc 293973, .ofNat 166668, .negSucc 72759, .ofNat 25139, .negSucc 6838, .ofNat 1425, .negSucc 214, .ofNat 21, .negSucc 0]
noncomputable def poly11_49_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 45, .ofNat 359, .negSucc 1869, .ofNat 7240, .negSucc 22041, .ofNat 54553, .negSucc 111966, .ofNat 192479, .negSucc 276927, .ofNat 327452, .negSucc 299285, .ofNat 164058, .ofNat 67728, .negSucc 345071, .ofNat 614603, .negSucc 899528, .ofNat 1381951, .negSucc 2408038, .ofNat 4334011, .negSucc 7215774, .ofNat 10497498, .negSucc 12960657, .ofNat 13117552, .negSucc 9952671, .ofNat 3609125, .ofNat 4449894, .negSucc 11988433, .ofNat 16976847, .negSucc 18437988, .ofNat 16702600, .negSucc 13019420, .ofNat 8848327, .negSucc 5268038, .ofNat 2746563, .negSucc 1248575, .ofNat 490952, .negSucc 164943, .ofNat 46514, .negSucc 10728, .ofNat 1947, .negSucc 260, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 116, .negSucc 603, .ofNat 2357, .negSucc 7306, .ofNat 18729, .negSucc 41151, .ofNat 81012, .negSucc 151579, .ofNat 286343, .negSucc 558331, .ofNat 1086326, .negSucc 1992491, .ofNat 3285417, .negSucc 4699486, .ofNat 5607185, .negSucc 5157805, .ofNat 2698422, .ofNat 1691107, .negSucc 6910623, .ofNat 11115593, .negSucc 12534744, .ofNat 10394433, .negSucc 5367834, .negSucc 752911, .ofNat 5951813, .negSucc 8892399, .ofNat 9332900, .negSucc 7934850, .ofNat 5721667, .negSucc 3564327, .ofNat 1930914, .negSucc 909344, .ofNat 370183, .negSucc 128857, .ofNat 37707, .negSucc 9041, .ofNat 1709, .negSucc 238, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 119, .negSucc 649, .ofNat 2700, .negSucc 8919, .ofNat 23878, .negSucc 51855, .ofNat 89886, .negSucc 118814, .ofNat 106035, .negSucc 39643, .negSucc 4458, .negSucc 191929, .ofNat 948338, .negSucc 2501682, .ofNat 4753492, .negSucc 7138560, .ofNat 8781083, .negSucc 8908772, .ofNat 7273856, .negSucc 4285690, .ofNat 754639, .ofNat 2571195, .negSucc 5353649, .ofNat 7678523, .negSucc 9773638, .ofNat 11675556, .negSucc 13101197, .ofNat 13605844, .negSucc 12891444, .ofNat 11032769, .negSucc 8471457, .ofNat 5805964, .negSucc 3533806, .ofNat 1898898, .negSucc 894081, .ofNat 365208, .negSucc 127689, .ofNat 37515, .negSucc 9021, .ofNat 1708, .negSucc 238, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 86, .negSucc 382, .ofNat 1320, .negSucc 3958, .ofNat 11472, .negSucc 33445, .ofNat 94265, .negSucc 241435, .ofNat 538882, .negSucc 1022672, .ofNat 1610655, .negSucc 2003867, .ofNat 1673754, .negSucc 33713, .negSucc 3205876, .ofNat 7671110, .negSucc 12222983, .ofNat 15295165, .negSucc 15554529, .ofNat 12507168, .negSucc 6682982, .negSucc 670508, .ofNat 8123574, .negSucc 14483923, .ofNat 18951758, .negSucc 21107801, .ofNat 20897192, .negSucc 18649457, .ofNat 15045392, .negSucc 10951609, .ofNat 7163432, .negSucc 4187792, .ofNat 2173536, .negSucc 993238, .ofNat 395407, .negSucc 135242, .ofNat 39006, .negSucc 9239, .ofNat 1729, .negSucc 239, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 49, .negSucc 37, .negSucc 828, .ofNat 6065, .negSucc 25780, .ofNat 81177, .negSucc 205048, .ofNat 431828, .negSucc 773264, .ofNat 1182879, .negSucc 1521020, .ofNat 1542444, .negSucc 938089, .negSucc 542860, .ofNat 2910441, .negSucc 5788650, .ofNat 8443194, .negSucc 10033035, .ofNat 9956427, .negSucc 8052887, .ofNat 4532311, .ofNat 240877, .negSucc 5842816, .ofNat 11657617, .negSucc 16719224, .ofNat 19843783, .negSucc 20122903, .ofNat 17468030, .negSucc 12770465, .ofNat 7512041, .negSucc 3078333, .ofNat 218558, .ofNat 1067404, .negSucc 1263304, .ofNat 952746, .negSucc 555949, .ofNat 263545, .negSucc 102660, .ofNat 32667, .negSucc 8328, .ofNat 1643, .negSucc 235, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 230, .negSucc 1181, .ofNat 4545, .negSucc 13909, .ofNat 35427, .negSucc 78212, .ofNat 156414, .negSucc 296459, .ofNat 550015, .negSucc 1002742, .ofNat 1758514, .negSucc 2884675, .ofNat 4335807, .negSucc 5912144, .ofNat 7312502, .negSucc 8283307, .ofNat 8774698, .negSucc 8967547, .ofNat 9094120, .negSucc 9124696, .ofNat 8536373, .negSucc 6397731, .ofNat 1838260, .ofNat 5304320, .negSucc 14064939, .ofNat 22505950, .negSucc 28456448, .ofNat 30452817, .negSucc 28343025, .ofNat 23232024, .negSucc 16865690, .ofNat 10861523, .negSucc 6196946, .ofNat 3120391, .negSucc 1377933, .ofNat 528704, .negSucc 173987, .ofNat 48223, .negSucc 10967, .ofNat 1969, .negSucc 261, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 28, .ofNat 213, .negSucc 1035, .ofNat 3704, .negSucc 10245, .ofNat 22459, .negSucc 38996, .ofNat 51287, .negSucc 40655, .negSucc 20997, .ofNat 167351, .negSucc 434281, .ofNat 861596, .negSucc 1501190, .ofNat 2424167, .negSucc 3705050, .ofNat 5353062, .negSucc 7184404, .ofNat 8699884, .negSucc 9104982, .ofNat 7588539, .negSucc 3806447, .negSucc 1707500, .ofNat 7548119, .negSucc 11982637, .ofNat 13762732, .negSucc 12702329, .ofNat 9662652, .negSucc 6000745, .ofNat 2880870, .negSucc 861845, .negSucc 96048, .ofNat 353332, .negSucc 293973, .ofNat 166668, .negSucc 72759, .ofNat 25139, .negSucc 6838, .ofNat 1425, .negSucc 214, .ofNat 21, .negSucc 0]
noncomputable def poly11_49_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 26, .ofNat 178, .negSucc 729, .ofNat 1939, .negSucc 2749, .negSucc 2328, .ofNat 26712, .negSucc 89576, .ofNat 198993, .negSucc 316095, .ofNat 311432, .ofNat 56417, .negSucc 1100827, .ofNat 3080570, .negSucc 6004170, .ofNat 9446052, .negSucc 12505191, .ofNat 14017563, .negSucc 13010173, .ofNat 9204962, .negSucc 3275600, .negSucc 3351970, .ofNat 9099361, .negSucc 12909954, .ofNat 14605487, .negSucc 14739779, .ofNat 14100196, .negSucc 13219745, .ofNat 12199465, .negSucc 10874879, .ofNat 9118323, .negSucc 7027140, .ofNat 4895211, .negSucc 3045887, .ofNat 1676444, .negSucc 808403, .ofNat 337756, .negSucc 120550, .ofNat 36065, .negSucc 8805, .ofNat 1687, .negSucc 237, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 45, .ofNat 359, .negSucc 1869, .ofNat 7240, .negSucc 22041, .ofNat 54553, .negSucc 111966, .ofNat 192479, .negSucc 276927, .ofNat 327452, .negSucc 299285, .ofNat 164058, .ofNat 67728, .negSucc 345071, .ofNat 614603, .negSucc 899528, .ofNat 1381951, .negSucc 2408038, .ofNat 4334011, .negSucc 7215774, .ofNat 10497498, .negSucc 12960657, .ofNat 13117552, .negSucc 9952671, .ofNat 3609125, .ofNat 4449894, .negSucc 11988433, .ofNat 16976847, .negSucc 18437988, .ofNat 16702600, .negSucc 13019420, .ofNat 8848327, .negSucc 5268038, .ofNat 2746563, .negSucc 1248575, .ofNat 490952, .negSucc 164943, .ofNat 46514, .negSucc 10728, .ofNat 1947, .negSucc 260, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 62, .ofNat 503, .negSucc 2672, .ofNat 10534, .negSucc 32583, .ofNat 81831, .negSucc 170385, .ofNat 297688, .negSucc 437883, .ofNat 537216, .negSucc 529152, .ofNat 364030, .negSucc 41968, .negSucc 358676, .ofNat 658501, .negSucc 568678, .negSucc 271638, .ofNat 2173162, .negSucc 5190599, .ofNat 8914813, .negSucc 12405258, .ofNat 14377466, .negSucc 13635501, .ofNat 9588248, .negSucc 2609149, .negSucc 5955420, .ofNat 14175093, .negSucc 20184625, .ofNat 22822971, .negSucc 21980916, .ofNat 18511618, .negSucc 13779253, .ofNat 9096506, .negSucc 5321197, .ofNat 2747162, .negSucc 1243146, .ofNat 488224, .negSucc 164144, .ofNat 46361, .negSucc 10710, .ofNat 1946, .negSucc 260, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 116, .negSucc 603, .ofNat 2357, .negSucc 7306, .ofNat 18729, .negSucc 41151, .ofNat 81012, .negSucc 151579, .ofNat 286343, .negSucc 558331, .ofNat 1086326, .negSucc 1992491, .ofNat 3285417, .negSucc 4699486, .ofNat 5607185, .negSucc 5157805, .ofNat 2698422, .ofNat 1691107, .negSucc 6910623, .ofNat 11115593, .negSucc 12534744, .ofNat 10394433, .negSucc 5367834, .negSucc 752911, .ofNat 5951813, .negSucc 8892399, .ofNat 9332900, .negSucc 7934850, .ofNat 5721667, .negSucc 3564327, .ofNat 1930914, .negSucc 909344, .ofNat 370183, .negSucc 128857, .ofNat 37707, .negSucc 9041, .ofNat 1709, .negSucc 238, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 116, .negSucc 601, .ofNat 2321, .negSucc 6979, .ofNat 16746, .negSucc 32170, .ofNat 48749, .negSucc 56163, .ofNat 48323, .negSucc 50172, .ofNat 154172, .negSucc 541644, .ofNat 1460151, .negSucc 3147971, .ofNat 5727748, .negSucc 9111229, .ofNat 12963045, .negSucc 16765149, .ofNat 19977970, .negSucc 22191404, .ofNat 23088217, .negSucc 22164378, .ofNat 18462339, .negSucc 10764685, .negSucc 1574856, .ofNat 17619746, .negSucc 34515776, .ofNat 48348852, .negSucc 55817279, .ofNat 55676895, .negSucc 49080870, .ofNat 38748913, .negSucc 27637782, .ofNat 17908353, .negSucc 10568224, .ofNat 5674294, .negSucc 2758165, .ofNat 1202545, .negSucc 463902, .ofNat 155485, .negSucc 44222, .ofNat 10347, .negSucc 1906, .ofNat 259, .negSucc 22, .ofNat 1]
noncomputable def poly11_49_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 117, .negSucc 620, .ofNat 2502, .negSucc 8117, .ofNat 22003, .negSucc 51027, .ofNat 103002, .negSucc 183979, .ofNat 298598, .negSucc 463087, .ofNat 738361, .negSucc 1268855, .ofNat 2277825, .negSucc 3961736, .ofNat 6291294, .negSucc 8843896, .ofNat 10851400, .negSucc 11541986, .ofNat 10623709, .negSucc 8583172, .ofNat 6520488, .negSucc 5505613, .ofNat 5767002, .negSucc 6222819, .ofNat 4789503, .ofNat 501970, .negSucc 10129271, .ofNat 22338723, .negSucc 33676312, .ofNat 40602392, .negSucc 41217217, .ofNat 36032676, .negSucc 27417286, .ofNat 18236242, .negSucc 10605017, .ofNat 5375597, .negSucc 2360694, .ofNat 889786, .negSucc 284026, .ofNat 75355, .negSucc 16177, .ofNat 2701, .negSucc 328, .ofNat 26, .negSucc 0]
noncomputable def poly11_49_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 117, .negSucc 618, .ofNat 2472, .negSucc 7908, .ofNat 21159, .negSucc 49195, .ofNat 103369, .negSucc 203305, .ofNat 381490, .negSucc 679110, .ofNat 1119177, .negSucc 1656198, .ofNat 2134490, .negSucc 2309145, .ofNat 1954750, .negSucc 1010637, .negSucc 343656, .ofNat 1755514, .negSucc 2876513, .ofNat 3536185, .negSucc 3808995, .ofNat 3946074, .negSucc 4211066, .ofNat 4695691, .negSucc 5211305, .ofNat 5345775, .negSucc 4696311, .ofNat 3154414, .negSucc 1041219, .negSucc 1026089, .ofNat 2457487, .negSucc 2980117, .ofNat 2712031, .negSucc 2012654, .ofNat 1253020, .negSucc 660473, .ofNat 294566, .negSucc 110295, .ofNat 34162, .negSucc 8546, .ofNat 1664, .negSucc 236, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 119, .negSucc 649, .ofNat 2700, .negSucc 8919, .ofNat 23878, .negSucc 51855, .ofNat 89886, .negSucc 118814, .ofNat 106035, .negSucc 39643, .negSucc 4458, .negSucc 191929, .ofNat 948338, .negSucc 2501682, .ofNat 4753492, .negSucc 7138560, .ofNat 8781083, .negSucc 8908772, .ofNat 7273856, .negSucc 4285690, .ofNat 754639, .ofNat 2571195, .negSucc 5353649, .ofNat 7678523, .negSucc 9773638, .ofNat 11675556, .negSucc 13101197, .ofNat 13605844, .negSucc 12891444, .ofNat 11032769, .negSucc 8471457, .ofNat 5805964, .negSucc 3533806, .ofNat 1898898, .negSucc 894081, .ofNat 365208, .negSucc 127689, .ofNat 37515, .negSucc 9021, .ofNat 1708, .negSucc 238, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 86, .negSucc 382, .ofNat 1320, .negSucc 3958, .ofNat 11472, .negSucc 33445, .ofNat 94265, .negSucc 241435, .ofNat 538882, .negSucc 1022672, .ofNat 1610655, .negSucc 2003867, .ofNat 1673754, .negSucc 33713, .negSucc 3205876, .ofNat 7671110, .negSucc 12222983, .ofNat 15295165, .negSucc 15554529, .ofNat 12507168, .negSucc 6682982, .negSucc 670508, .ofNat 8123574, .negSucc 14483923, .ofNat 18951758, .negSucc 21107801, .ofNat 20897192, .negSucc 18649457, .ofNat 15045392, .negSucc 10951609, .ofNat 7163432, .negSucc 4187792, .ofNat 2173536, .negSucc 993238, .ofNat 395407, .negSucc 135242, .ofNat 39006, .negSucc 9239, .ofNat 1729, .negSucc 239, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 49, .negSucc 37, .negSucc 828, .ofNat 6065, .negSucc 25780, .ofNat 81177, .negSucc 205048, .ofNat 431828, .negSucc 773264, .ofNat 1182879, .negSucc 1521020, .ofNat 1542444, .negSucc 938089, .negSucc 542860, .ofNat 2910441, .negSucc 5788650, .ofNat 8443194, .negSucc 10033035, .ofNat 9956427, .negSucc 8052887, .ofNat 4532311, .ofNat 240877, .negSucc 5842816, .ofNat 11657617, .negSucc 16719224, .ofNat 19843783, .negSucc 20122903, .ofNat 17468030, .negSucc 12770465, .ofNat 7512041, .negSucc 3078333, .ofNat 218558, .ofNat 1067404, .negSucc 1263304, .ofNat 952746, .negSucc 555949, .ofNat 263545, .negSucc 102660, .ofNat 32667, .negSucc 8328, .ofNat 1643, .negSucc 235, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 29, .ofNat 230, .negSucc 1181, .ofNat 4545, .negSucc 13909, .ofNat 35427, .negSucc 78212, .ofNat 156414, .negSucc 296459, .ofNat 550015, .negSucc 1002742, .ofNat 1758514, .negSucc 2884675, .ofNat 4335807, .negSucc 5912144, .ofNat 7312502, .negSucc 8283307, .ofNat 8774698, .negSucc 8967547, .ofNat 9094120, .negSucc 9124696, .ofNat 8536373, .negSucc 6397731, .ofNat 1838260, .ofNat 5304320, .negSucc 14064939, .ofNat 22505950, .negSucc 28456448, .ofNat 30452817, .negSucc 28343025, .ofNat 23232024, .negSucc 16865690, .ofNat 10861523, .negSucc 6196946, .ofNat 3120391, .negSucc 1377933, .ofNat 528704, .negSucc 173987, .ofNat 48223, .negSucc 10967, .ofNat 1969, .negSucc 261, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 28, .ofNat 213, .negSucc 1036, .ofNat 3720, .negSucc 10376, .ofNat 23179, .negSucc 41957, .ofNat 60951, .negSucc 66691, .ofNat 38883, .ofNat 45187, .negSucc 201689, .ofNat 423673, .negSucc 656515, .ofNat 779509, .negSucc 626232, .ofNat 75153, .ofNat 800499, .negSucc 1606787, .ofNat 1660008, .negSucc 267688, .negSucc 2799132, .ofNat 6894230, .negSucc 10478097, .ofNat 11667700, .negSucc 9166445, .ofNat 3059938, .ofNat 5047729, .negSucc 12705470, .ofNat 17725083, .negSucc 19087145, .ofNat 17171702, .negSucc 13303185, .ofNat 8992021, .negSucc 5328573, .ofNat 2767499, .negSucc 1254388, .ofNat 492202, .negSucc 165139, .ofNat 46534, .negSucc 10729, .ofNat 1947, .negSucc 260, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 26, .ofNat 177, .negSucc 713, .ofNat 1808, .negSucc 2029, .negSucc 5289, .ofNat 36376, .negSucc 115612, .ofNat 258874, .negSucc 438259, .ofNat 544024, .negSucc 381505, .negSucc 256152, .ofNat 1435912, .negSucc 2925352, .ofNat 4168143, .negSucc 4520287, .ofNat 3710891, .negSucc 2245182, .ofNat 1348734, .negSucc 2268285, .ofNat 5249760, .negSucc 8926855, .ofNat 10740383, .negSucc 8323690, .ofNat 1022488, .ofNat 9485273, .negSucc 19924470, .ofNat 27043678, .negSucc 29100179, .ofNat 26386074, .negSucc 20683658, .ofNat 14181206, .negSucc 8541129, .ofNat 4516703, .negSucc 2087931, .ofNat 836797, .negSucc 287115, .ofNat 82814, .negSucc 19556, .ofNat 3635, .negSucc 498, .ofNat 45, .negSucc 1]
noncomputable def poly11_49_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 45, .ofNat 357, .negSucc 1838, .ofNat 6998, .negSucc 20792, .ofNat 49813, .negSucc 98016, .ofNat 159774, .negSucc 215471, .ofNat 237168, .negSucc 207342, .ofNat 144400, .negSucc 120620, .ofNat 256561, .negSucc 681274, .ofNat 1463258, .negSucc 2543406, .ofNat 3721179, .negSucc 4724101, .ofNat 5321692, .negSucc 5386790, .ofNat 4844209, .negSucc 3575969, .ofNat 1442315, .ofNat 1510178, .negSucc 4805725, .ofNat 7542323, .negSucc 8768522, .ofNat 8027073, .negSucc 5662381, .ofNat 2643977, .negSucc 33288, .negSucc 1525322, .ofNat 1980766, .negSucc 1697956, .ofNat 1138258, .negSucc 625585, .ofNat 285942, .negSucc 108627, .ofNat 33925, .negSucc 8524, .ofNat 1663, .negSucc 236, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 63, .ofNat 519, .negSucc 2803, .ofNat 11254, .negSucc 35544, .ofNat 91495, .negSucc 196421, .ofNat 357569, .negSucc 560047, .ofNat 769808, .negSucc 967075, .ofNat 1208705, .negSucc 1686626, .ofNat 2720141, .negSucc 4619407, .ofNat 7416225, .negSucc 10578310, .ofNat 12938153, .negSucc 13046827, .ofNat 9922128, .negSucc 3803527, .negSucc 3648750, .ofNat 10014836, .negSucc 13340929, .ofNat 13153118, .negSucc 10570343, .ofNat 7470368, .negSucc 5340412, .ofNat 4597671, .negSucc 4713165, .ofNat 4855100, .negSucc 4493258, .ofNat 3601264, .negSucc 2480938, .ofNat 1467634, .negSucc 744105, .ofNat 321659, .negSucc 117395, .ofNat 35610, .negSucc 8762, .ofNat 1685, .negSucc 237, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 115, .negSucc 589, .ofNat 2258, .negSucc 6837, .ofNat 17026, .negSucc 35872, .ofNat 65581, .negSucc 106661, .ofNat 158632, .negSucc 222630, .ofNat 306008, .negSucc 430936, .ofNat 652089, .negSucc 1084963, .ofNat 1929563, .negSucc 3450337, .ofNat 5870585, .negSucc 9185879, .ofNat 12983470, .negSucc 16402555, .ofNat 18314950, .negSucc 17667264, .ofNat 13822316, .negSucc 6765385, .negSucc 2842269, .ofNat 13715098, .negSucc 24102781, .ofNat 32124709, .negSucc 36283326, .ofNat 35982322, .negSucc 31763935, .ofNat 25087657, .negSucc 17744858, .ofNat 11222367, .negSucc 6323621, .ofNat 3157733, .negSucc 1386936, .ofNat 530411, .negSucc 174226, .ofNat 48245, .negSucc 10968, .ofNat 1969, .negSucc 261, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 115, .negSucc 589, .ofNat 2261, .negSucc 6892, .ofNat 17537, .negSucc 39064, .ofNat 80595, .negSucc 163121, .ofNat 334549, .negSucc 687049, .ofNat 1359265, .negSucc 2497788, .ofNat 4164051, .negSucc 6211436, .ofNat 8208282, .negSucc 9506458, .ofNat 9509743, .negSucc 8066057, .ofNat 5746125, .negSucc 3715174, .ofNat 3098754, .negSucc 4155063, .ofNat 5877140, .negSucc 6473251, .ofNat 4508837, .ofNat 119312, .negSucc 6138934, .ofNat 11785844, .negSucc 15850592, .ofNat 18085961, .negSucc 18842374, .ofNat 18466406, .negSucc 17047407, .ofNat 14611461, .negSucc 11417070, .ofNat 8005003, .negSucc 4974216, .ofNat 2711241, .negSucc 1283397, .ofNat 521691, .negSucc 179550, .ofNat 51343, .negSucc 11878, .ofNat 2138, .negSucc 280, .ofNat 24, .negSucc 0]
noncomputable def poly11_49_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 115, .negSucc 588, .ofNat 2242, .negSucc 6705, .ofNat 16276, .negSucc 32572, .ofNat 53665, .negSucc 70339, .ofNat 63971, .negSucc 10213, .negSucc 108113, .ofNat 283902, .negSucc 483431, .ofNat 681453, .negSucc 929188, .ofNat 1404055, .negSucc 2373246, .ofNat 4053823, .negSucc 6434296, .ofNat 9159073, .negSucc 11541179, .ofNat 12713203, .negSucc 11894067, .ofNat 8711285, .negSucc 3446488, .negSucc 2964089, .ofNat 9239988, .negSucc 14232166, .ofNat 17286086, .negSucc 18306873, .ofNat 17578625, .negSucc 15542373, .ofNat 12680428, .negSucc 9490971, .ofNat 6453452, .negSucc 3941740, .ofNat 2137630, .negSucc 1016851, .ofNat 418665, .negSucc 146855, .ofNat 43013, .negSucc 10235, .ofNat 1902, .negSucc 258, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 115, .negSucc 587, .ofNat 2230, .negSucc 6659, .ofNat 16419, .negSucc 35245, .ofNat 70664, .negSucc 141849, .ofNat 291206, .negSucc 587167, .ofNat 1099519, .negSucc 1844547, .ofNat 2736123, .negSucc 3605023, .ofNat 4317537, .negSucc 4935995, .ofNat 5785561, .negSucc 7302598, .ofNat 9660953, .negSucc 12348103, .ofNat 13995871, .negSucc 12747447, .ofNat 7183920, .ofNat 2596744, .negSucc 14466925, .ofNat 24876532, .negSucc 30441681, .ofNat 29619476, .negSucc 23406201, .ofNat 14637308, .negSucc 6424128, .ofNat 762598, .ofNat 1946234, .negSucc 2462035, .ofNat 1900326, .negSucc 1121115, .ofNat 533994, .negSucc 208194, .ofNat 66140, .negSucc 16810, .ofNat 3304, .negSucc 472, .ofNat 44, .negSucc 1]
noncomputable def poly11_49_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 116, .negSucc 600, .ofNat 2295, .negSucc 6690, .ofNat 14768, .negSucc 22573, .ofNat 13291, .ofNat 47705, .negSucc 198410, .ofNat 429763, .negSucc 608838, .ofNat 434808, .ofNat 484994, .negSucc 2405352, .ofNat 5166292, .negSucc 8098235, .ofNat 10295215, .negSucc 11190252, .ofNat 11063846, .negSucc 11027740, .ofNat 12304425, .negSucc 15142077, .ofNat 18104506, .negSucc 18399686, .ofNat 13296585, .negSucc 1886240, .negSucc 13941966, .ofNat 30044172, .negSucc 41856725, .ofNat 46447605, .negSucc 43612046, .ofNat 35527985, .negSucc 25401554, .ofNat 16015264, .negSucc 8908683, .ofNat 4360347, .negSucc 1867217, .ofNat 693411, .negSucc 220479, .ofNat 58951, .negSucc 12914, .ofNat 2230, .negSucc 284, .ofNat 24, .negSucc 0]
noncomputable def poly11_49_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 13, .ofNat 102, .negSucc 516, .ofNat 2089, .negSucc 7308, .ofNat 23092, .negSucc 66243, .ofNat 169999, .negSucc 383177, .ofNat 747583, .negSucc 1247522, .ofNat 1756334, .negSucc 2039052, .ofNat 1861225, .negSucc 1173981, .ofNat 244144, .ofNat 415935, .negSucc 330930, .negSucc 624478, .ofNat 2135326, .negSucc 3675460, .ofNat 4876564, .negSucc 5710838, .ofNat 6307018, .negSucc 6559078, .ofNat 5919585, .negSucc 3655639, .negSucc 552002, .ofNat 6127296, .negSucc 11661649, .ofNat 15545679, .negSucc 16760781, .ofNat 15316434, .negSucc 12103885, .ofNat 8346532, .negSucc 5037297, .ofNat 2657737, .negSucc 1220283, .ofNat 483658, .negSucc 163475, .ofNat 46297, .negSucc 10707, .ofNat 1946, .negSucc 260, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 63, .negSucc 136, .negSucc 359, .ofNat 4362, .negSucc 20501, .ofNat 65746, .negSucc 160130, .ofNat 304117, .negSucc 437563, .ofNat 402561, .ofNat 40534, .negSucc 1090883, .ofNat 2676433, .negSucc 4220482, .ofNat 4617909, .negSucc 2616487, .negSucc 2433792, .ofNat 9861058, .negSucc 17561721, .ofNat 22796807, .negSucc 23529386, .ofNat 19431028, .negSucc 11855290, .ofNat 2863534, .ofNat 5888273, .negSucc 13591898, .ofNat 19936656, .negSucc 24536963, .ofNat 26776184, .negSucc 26182808, .ofNat 22918668, .negSucc 17896483, .ofNat 12418629, .negSucc 7624633, .ofNat 4119521, .negSucc 1944595, .ofNat 794195, .negSucc 276909, .ofNat 80913, .negSucc 19297, .ofNat 3612, .negSucc 497, .ofNat 45, .negSucc 1]
noncomputable def poly11_49_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 31, .ofNat 262, .negSucc 1441, .ofNat 5957, .negSucc 19636, .ofNat 53882, .negSucc 127549, .ofNat 270054, .negSucc 531086, .ofNat 1002889, .negSucc 1849217, .ofNat 3311272, .negSucc 5645932, .ofNat 8978997, .negSucc 13132627, .ofNat 17560454, .negSucc 21507954, .ofNat 24370508, .negSucc 26025553, .ofNat 26836366, .negSucc 27186364, .ofNat 26755190, .negSucc 24058801, .ofNat 16772365, .negSucc 2931671, .negSucc 17530999, .ofNat 41875210, .negSucc 65027338, .ofNat 81415216, .negSucc 87252291, .ofNat 82027867, .negSucc 68440740, .ofNat 50959238, .negSucc 33924160, .ofNat 20178861, .negSucc 10695271, .ofNat 5027029, .negSucc 2080625, .ofNat 750915, .negSucc 233178, .ofNat 61160, .negSucc 13198, .ofNat 2254, .negSucc 285, .ofNat 24, .negSucc 0]
noncomputable def poly11_49_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 30, .ofNat 244, .negSucc 1278, .ofNat 4969, .negSucc 15116, .ofNat 37129, .negSucc 74662, .ofNat 122407, .negSucc 156975, .ofNat 130826, .ofNat 25529, .negSucc 390038, .ofNat 1025306, .negSucc 1952393, .ofNat 3142296, .negSucc 4551590, .ofNat 6204371, .negSucc 8257613, .ofNat 10930679, .negSucc 14224280, .ofNat 17537178, .negSucc 19492654, .ofNat 18289217, .negSucc 12577044, .ofNat 2412080, .ofNat 10364311, .negSucc 22685431, .ofNat 31512791, .negSucc 35070452, .ofNat 33388481, .negSucc 27968761, .ofNat 20914418, .negSucc 14068982, .ofNat 8542640, .negSucc 4681267, .ofNat 2306857, .negSucc 1014960, .ofNat 394303, .negSucc 133161, .ofNat 38270, .negSucc 9089, .ofNat 1711, .negSucc 238, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 28, .ofNat 206, .negSucc 918, .ofNat 2716, .negSucc 4698, .negSucc 600, .ofNat 35955, .negSucc 144653, .ofNat 375163, .negSucc 726829, .ofNat 1059113, .negSucc 1009033, .negSucc 1137, .ofNat 2593157, .negSucc 7106750, .ofNat 13252884, .negSucc 19970510, .ofNat 25662135, .negSucc 28767937, .ofNat 28376471, .negSucc 24483421, .ofNat 17730323, .negSucc 8850485, .negSucc 1710948, .ofNat 13685625, .negSucc 26492953, .ofNat 38830540, .negSucc 48764446, .ofNat 54363620, .negSucc 54519390, .ofNat 49460419, .negSucc 40676861, .ofNat 30326670, .negSucc 20463481, .ofNat 12457802, .negSucc 6810263, .ofNat 3321645, .negSucc 1433275, .ofNat 541121, .negSucc 176172, .ofNat 48506, .negSucc 10991, .ofNat 1970, .negSucc 261, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 48, .ofNat 406, .negSucc 2243, .ofNat 9227, .negSucc 29902, .ofNat 79095, .negSucc 174611, .ofNat 326294, .negSucc 519917, .ofNat 706575, .negSucc 811722, .ofNat 771138, .negSucc 583964, .ofNat 352891, .negSucc 268474, .ofNat 503583, .negSucc 1029274, .ofNat 1439699, .negSucc 934111, .negSucc 1420357, .ofNat 6162995, .negSucc 12869063, .ofNat 19882186, .negSucc 24635894, .ofNat 24580402, .negSucc 18367522, .ofNat 6701554, .ofNat 7669805, .negSucc 20938207, .ofNat 29752454, .negSucc 32496611, .ofNat 29688732, .negSucc 23393070, .ofNat 16097132, .negSucc 9712558, .ofNat 5133397, .negSucc 2365113, .ofNat 941838, .negSucc 320085, .ofNat 91168, .negSucc 21200, .ofNat 3871, .negSucc 520, .ofNat 46, .negSucc 1]
noncomputable def poly11_49_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 67, .ofNat 586, .negSucc 3369, .ofNat 14430, .negSucc 48751, .ofNat 134613, .negSucc 310836, .ofNat 609786, .negSucc 1028121, .ofNat 1505380, .negSucc 1942175, .ofNat 2275074, .negSucc 2579809, .ofNat 3126140, .negSucc 4302699, .ofNat 6399047, .negSucc 9351130, .ofNat 12641113, .negSucc 15491628, .ofNat 17285890, .negSucc 17908940, .ofNat 17671321, .negSucc 16767888, .ofNat 14672038, .negSucc 10070631, .ofNat 1627054, .ofNat 10816639, .negSucc 25470926, .ofNat 38957390, .negSucc 47720762, .ofNat 49658988, .negSucc 44985793, .ofNat 35892136, .negSucc 25356698, .ofNat 15885338, .negSucc 8812465, .ofNat 4311968, .negSucc 1848766, .ofNat 687979, .negSucc 219268, .ofNat 58757, .negSucc 12894, .ofNat 2229, .negSucc 284, .ofNat 24, .negSucc 0]
noncomputable def poly11_49_s42 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 131, .negSucc 720, .ofNat 2978, .negSucc 9798, .ofNat 26690, .negSucc 61908, .ofNat 125462, .negSucc 228825, .ofNat 391224, .negSucc 660553, .ofNat 1150683, .negSucc 2075594, .ofNat 3730907, .negSucc 6362872, .ofNat 9914467, .negSucc 13757009, .ofNat 16635576, .negSucc 17042107, .ofNat 13990785, .negSucc 7800824, .ofNat 288733, .ofNat 5983073, .negSucc 9106861, .ofNat 8996882, .negSucc 7457192, .ofNat 7010373, .negSucc 9258568, .ofNat 13899409, .negSucc 19015575, .ofNat 22325804, .negSucc 22477940, .ofNat 19592415, .negSucc 14904599, .ofNat 9942839, .negSucc 5824580, .ofNat 2991168, .negSucc 1340187, .ofNat 519660, .negSucc 172278, .ofNat 47984, .negSucc 10945, .ofNat 1968, .negSucc 261, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s43 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 131, .negSucc 720, .ofNat 2979, .negSucc 9815, .ofNat 26838, .negSucc 62790, .ofNat 129512, .negSucc 244041, .ofNat 439462, .negSucc 791536, .ofNat 1457761, .negSucc 2702133, .ofNat 4859868, .negSucc 8213232, .ofNat 12816405, .negSucc 18382178, .ofNat 24348721, .negSucc 30140332, .ofNat 35474320, .negSucc 40458294, .ofNat 45268129, .negSucc 49434685, .ofNat 51129736, .negSucc 47099969, .ofNat 33735862, .negSucc 9070516, .negSucc 25333537, .ofNat 63921367, .negSucc 98715221, .ofNat 122252093, .negSucc 130336549, .ofNat 123224172, .negSucc 104877191, .ofNat 80998157, .negSucc 56963206, .ofNat 36481581, .negSucc 21216735, .ofNat 11143701, .negSucc 5244108, .ofNat 2188139, .negSucc 798938, .ofNat 251051, .negSucc 66448, .ofNat 14392, .negSucc 2446, .ofNat 306, .negSucc 24, .ofNat 1]
noncomputable def poly11_49_s44 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 131, .negSucc 720, .ofNat 2980, .negSucc 9828, .ofNat 26896, .negSucc 62693, .ofNat 126696, .negSucc 224369, .ofNat 350953, .negSucc 492791, .ofNat 653572, .negSucc 917546, .ofNat 1523785, .negSucc 2865227, .ofNat 5310373, .negSucc 8848975, .ofNat 12761944, .negSucc 15641473, .ofNat 15959090, .negSucc 13006622, .ofNat 7665702, .negSucc 2390457, .ofNat 132034, .negSucc 2561330, .ofNat 8543333, .negSucc 13976412, .ofNat 13527521, .negSucc 3600924, .negSucc 15181908, .ofNat 37708162, .negSucc 56700079, .ofNat 66277236, .negSucc 64569465, .ofNat 53958991, .negSucc 39200076, .ofNat 24899519, .negSucc 13842984, .ofNat 6719440, .negSucc 2831815, .ofNat 1026957, .negSucc 316368, .ofNat 81297, .negSucc 16976, .ofNat 2771, .negSucc 331, .ofNat 26, .negSucc 0]
noncomputable def poly11_49_s45 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 131, .negSucc 719, .ofNat 2966, .negSucc 9750, .ofNat 26800, .negSucc 64313, .ofNat 141019, .negSucc 294414, .ofNat 597881, .negSucc 1171963, .ofNat 2160120, .negSucc 3642835, .ofNat 5511499, .negSucc 7395712, .ofNat 8761173, .negSucc 9199891, .ofNat 8750949, .negSucc 7969579, .ofNat 7561782, .negSucc 7716075, .ofNat 7583172, .negSucc 5402266, .negSucc 571149, .ofNat 10753885, .negSucc 23373683, .ofNat 34783529, .negSucc 40998762, .ofNat 39661563, .negSucc 31256927, .ofNat 18832942, .negSucc 6439258, .negSucc 2720978, .ofNat 7383839, .negSucc 8154184, .ofNat 6625012, .negSucc 4386790, .ofNat 2447488, .negSucc 1163234, .ofNat 471002, .negSucc 161268, .ofNat 46013, .negSucc 10683, .ofNat 1945, .negSucc 260, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s46 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 15, .ofNat 132, .negSucc 734, .ofNat 3064, .negSucc 10040, .ofNat 26388, .negSucc 55371, .ofNat 89025, .negSucc 94036, .ofNat 10290, .ofNat 204913, .negSucc 463159, .ofNat 399623, .ofNat 672465, .negSucc 3545620, .ofNat 8616313, .negSucc 15353410, .ofNat 22187268, .negSucc 27109896, .ofNat 28753702, .negSucc 27210369, .ofNat 23863972, .negSucc 20182407, .ofNat 16287950, .negSucc 10474841, .ofNat 264412, .ofNat 15565921, .negSucc 35391161, .ofNat 54820926, .negSucc 68563767, .ofNat 72944894, .negSucc 67536260, .ofNat 55032212, .negSucc 39678976, .ofNat 25355035, .negSucc 14341388, .ofNat 7153327, .negSucc 3126507, .ofNat 1186309, .negSucc 385684, .ofNat 105488, .negSucc 23644, .ofNat 4177, .negSucc 545, .ofNat 47, .negSucc 1]
noncomputable def poly11_49_s47 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 14, .ofNat 113, .negSucc 556, .ofNat 1979, .negSucc 5247, .ofNat 10192, .negSucc 12253, .negSucc 3070, .ofNat 67324, .negSucc 237673, .ofNat 608128, .negSucc 1320160, .ofNat 2556256, .negSucc 4489352, .ofNat 7179031, .negSucc 10460104, .ofNat 13921545, .negSucc 17052931, .ofNat 19515432, .negSucc 21348811, .ofNat 22891745, .negSucc 24347971, .ofNat 25207122, .negSucc 23938638, .ofNat 18338468, .negSucc 6573527, .negSucc 11512070, .ofNat 33590273, .negSucc 55185259, .ofNat 71199488, .negSucc 77933667, .ofNat 74536569, .negSucc 63129934, .ofNat 47643786, .negSucc 32108043, .ofNat 19311215, .negSucc 10336975, .ofNat 4900758, .negSucc 2043324, .ofNat 741914, .negSucc 231471, .ofNat 60921, .negSucc 13176, .ofNat 2253, .negSucc 285, .ofNat 24, .negSucc 0]
noncomputable def poly11_49_s48 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 14, .ofNat 116, .negSucc 615, .ofNat 2558, .negSucc 9011, .ofNat 28371, .negSucc 81674, .ofNat 214917, .negSucc 510888, .ofNat 1083284, .negSucc 2027840, .ofNat 3317889, .negSucc 4672380, .ofNat 5475748, .negSucc 4851603, .ofNat 1951612, .ofNat 3588098, .negSucc 11207917, .ofNat 19269615, .negSucc 25382822, .ofNat 27174234, .negSucc 23185133, .ofNat 13479312, .ofNat 294544, .negSucc 15353161, .ofNat 28527083, .negSucc 37091321, .ofNat 39507557, .negSucc 35877697, .ofNat 27885000, .negSucc 18149170, .ofNat 9236220, .negSucc 2798607, .negSucc 752660, .ofNat 1985203, .negSucc 1870522, .ofNat 1269091, .negSucc 689633, .ofNat 309409, .negSucc 115229, .ofNat 35328, .negSucc 8738, .ofNat 1684, .negSucc 237, .ofNat 22, .negSucc 0]
noncomputable def poly11_49_s49 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 12, .ofNat 75, .negSucc 196, .negSucc 272, .ofNat 5153, .negSucc 27395, .ofNat 97592, .negSucc 267088, .ofNat 590343, .negSucc 1074440, .ofNat 1607654, .negSucc 1915609, .ofNat 1613016, .negSucc 387031, .negSucc 1739948, .ofNat 4222680, .negSucc 6069789, .ofNat 6265299, .negSucc 4370786, .ofNat 914508, .ofNat 2807344, .negSucc 5520071, .ofNat 6845829, .negSucc 7563856, .ofNat 8947228, .negSucc 11612160, .ofNat 14784943, .negSucc 16626351, .ofNat 15429723, .negSucc 10814749, .ofNat 4055687, .ofNat 2636161, .negSucc 7306108, .ofNat 9121737, .negSucc 8473479, .ofNat 6450230, .negSucc 4160646, .ofNat 2302891, .negSucc 1096404, .ofNat 447119, .negSucc 154625, .ofNat 44608, .negSucc 10469, .ofNat 1924, .negSucc 259, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s50 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 33, .ofNat 294, .negSucc 1701, .ofNat 7369, .negSucc 25363, .ofNat 72337, .negSucc 176886, .ofNat 383694, .negSucc 765713, .ofNat 1455763, .negSucc 2695692, .ofNat 4864030, .negSucc 8407189, .ofNat 13622187, .negSucc 20353110, .ofNat 27808406, .negSucc 34732601, .ofNat 39966318, .negSucc 43083559, .ofNat 44578612, .negSucc 45248032, .ofNat 44974007, .negSucc 41719871, .ofNat 31706470, .negSucc 11167663, .negSucc 20997059, .ofNat 61244470, .negSucc 101598228, .ofNat 132377615, .negSucc 146161557, .ofNat 140823710, .negSucc 120015790, .ofNat 91056953, .negSucc 61651374, .ofNat 37237331, .negSucc 20012609, .ofNat 9525354, .negSucc 3987263, .ofNat 1453607, .negSucc 455389, .ofNat 120351, .negSucc 26135, .ofNat 4485, .negSucc 570, .ofNat 48, .negSucc 1]
noncomputable def poly11_49_s51 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 32, .ofNat 275, .negSucc 1520, .ofNat 6219, .negSucc 19873, .ofNat 51226, .negSucc 108218, .ofNat 187544, .negSucc 259884, .ofNat 258469, .negSucc 80045, .negSucc 396342, .ofNat 1272183, .negSucc 2577756, .ofNat 4222485, .negSucc 5987615, .ofNat 7610113, .negSucc 8958999, .ofNat 10205333, .negSucc 11816993, .ofNat 14270382, .negSucc 17564957, .ofNat 20820661, .negSucc 22270407, .ofNat 19784408, .negSucc 11781486, .negSucc 1851285, .ofNat 19286407, .negSucc 37058243, .ofNat 51141681, .negSucc 58399315, .ofNat 57726647, .negSucc 50327830, .ofNat 39017528, .negSucc 26976474, .ofNat 16627452, .negSucc 9111033, .ofNat 4416191, .negSucc 1879752, .ofNat 695612, .negSucc 220763, .ofNat 58975, .negSucc 12915, .ofNat 2230, .negSucc 284, .ofNat 24, .negSucc 0]
noncomputable def poly11_49_s52 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 30, .ofNat 235, .negSucc 1122, .ofNat 3607, .negSucc 7220, .ofNat 3237, .ofNat 39215, .negSucc 186319, .ofNat 527152, .negSucc 1101316, .ofNat 1756247, .negSucc 1991317, .ofNat 924392, .ofNat 2467804, .negSucc 8798815, .ofNat 17614149, .negSucc 27064006, .ofNat 34350566, .negSucc 36999116, .ofNat 34332545, .negSucc 28077338, .ofNat 21347343, .negSucc 16368531, .ofNat 12465667, .negSucc 5981613, .negSucc 7428879, .ofNat 29484361, .negSucc 57227231, .ofNat 83773364, .negSucc 101487539, .ofNat 105604277, .negSucc 96163115, .ofNat 77396403, .negSucc 55328346, .ofNat 35180138, .negSucc 19868096, .ofNat 9926280, .negSucc 4358004, .ofNat 1665034, .negSucc 546102, .ofNat 150877, .negSucc 34183, .ofNat 6104, .negSucc 805, .ofNat 70, .negSucc 2]
noncomputable def poly11_49_s53 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 51, .ofNat 455, .negSucc 2646, .ofNat 11423, .negSucc 38739, .ofNat 106886, .negSucc 245217, .ofNat 474124, .negSucc 777708, .ofNat 1081821, .negSucc 1264362, .ofNat 1215649, .negSucc 935707, .ofNat 617912, .negSucc 645656, .ofNat 1441419, .negSucc 3173807, .ofNat 5446364, .negSucc 7198697, .ofNat 7024923, .negSucc 3882798, .negSucc 2160580, .ofNat 9651186, .negSucc 16215715, .ofNat 19562117, .negSucc 18435385, .ofNat 13017458, .negSucc 4678243, .negSucc 4627361, .ofNat 12956858, .negSucc 18807156, .ofNat 21382373, .negSucc 20715804, .ofNat 17589166, .negSucc 13218647, .ofNat 8812120, .negSucc 5201328, .ofNat 2705682, .negSucc 1231613, .ofNat 485738, .negSucc 163753, .ofNat 46321, .negSucc 10708, .ofNat 1946, .negSucc 260, .ofNat 23, .negSucc 0]
noncomputable def poly11_49_s54 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 71, .ofNat 654, .negSucc 3952, .ofNat 17753, .negSucc 62809, .ofNat 181412, .negSucc 437876, .ofNat 897703, .negSucc 1582112, .ofNat 2422997, .negSucc 3272031, .ofNat 4011958, .negSucc 4755590, .ofNat 6021472, .negSucc 8709467, .ofNat 13738596, .negSucc 21386763, .ofNat 30635649, .negSucc 39008092, .ofNat 43270871, .negSucc 40877896, .ofNat 31396977, .negSucc 16922665, .ofNat 1008451, .ofNat 13285134, .negSucc 24866993, .ofNat 34540101, .negSucc 43511638, .ofNat 51768171, .negSucc 57658846, .ofNat 58969825, .negSucc 54554059, .ofNat 45240495, .negSucc 33451221, .ofNat 21967541, .negSucc 12761038, .ofNat 6523708, .negSucc 2914531, .ofNat 1127034, .negSucc 372274, .ofNat 103130, .negSucc 23342, .ofNat 4152, .negSucc 544, .ofNat 47, .negSucc 1]

noncomputable def poly11_49 : ℕ → List ℤ
  | 0 => poly11_49_s0
  | 1 => poly11_49_s1
  | 2 => poly11_49_s2
  | 3 => poly11_49_s3
  | 4 => poly11_49_s4
  | 5 => poly11_49_s5
  | 6 => poly11_49_s6
  | 7 => poly11_49_s7
  | 8 => poly11_49_s8
  | 9 => poly11_49_s9
  | 10 => poly11_49_s10
  | 11 => poly11_49_s11
  | 12 => poly11_49_s12
  | 13 => poly11_49_s13
  | 14 => poly11_49_s14
  | 15 => poly11_49_s15
  | 16 => poly11_49_s16
  | 17 => poly11_49_s17
  | 18 => poly11_49_s18
  | 19 => poly11_49_s19
  | 20 => poly11_49_s20
  | 21 => poly11_49_s21
  | 22 => poly11_49_s22
  | 23 => poly11_49_s23
  | 24 => poly11_49_s24
  | 25 => poly11_49_s25
  | 26 => poly11_49_s26
  | 27 => poly11_49_s27
  | 28 => poly11_49_s28
  | 29 => poly11_49_s29
  | 30 => poly11_49_s30
  | 31 => poly11_49_s31
  | 32 => poly11_49_s32
  | 33 => poly11_49_s33
  | 34 => poly11_49_s34
  | 35 => poly11_49_s35
  | 36 => poly11_49_s36
  | 37 => poly11_49_s37
  | 38 => poly11_49_s38
  | 39 => poly11_49_s39
  | 40 => poly11_49_s40
  | 41 => poly11_49_s41
  | 42 => poly11_49_s42
  | 43 => poly11_49_s43
  | 44 => poly11_49_s44
  | 45 => poly11_49_s45
  | 46 => poly11_49_s46
  | 47 => poly11_49_s47
  | 48 => poly11_49_s48
  | 49 => poly11_49_s49
  | 50 => poly11_49_s50
  | 51 => poly11_49_s51
  | 52 => poly11_49_s52
  | 53 => poly11_49_s53
  | 54 => poly11_49_s54
  | 55 => []
  | 56 => polyD11_49
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit11_49 : OrbitCert where
  a := 11
  b := 49
  k := 2
  n := 55
  node := node11_49
  win := winIdx11_49
  lose := loseIdx11_49
  dist := dist11_49
  poly := poly11_49
  polyD := polyD11_49

theorem orbit11_49_graph : orbit11_49.checkGraph = true := by
  decide +kernel

theorem orbit11_49_harmonic_part1 :
    (List.range' 0 20).all orbit11_49.harmonicAt = true := by
  decide +kernel

theorem orbit11_49_harmonic_part2 :
    (List.range' 20 20).all orbit11_49.harmonicAt = true := by
  decide +kernel

theorem orbit11_49_harmonic_part3 :
    (List.range' 40 15).all orbit11_49.harmonicAt = true := by
  decide +kernel

theorem orbit11_49_harmonic : ∀ i < orbit11_49.n, orbit11_49.harmonicAt i = true := by
  intro i hi
  have hn : orbit11_49.n = 55 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 55)) with h | h | h
  · exact range'_all_apply orbit11_49_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit11_49_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit11_49_harmonic_part3 (by omega) (by omega)

theorem orbit11_49_excess :
    zpolyEq (orbit11_49.excessPoly 19 30 6)
      (zpolyShift 5 (zpolyMulOneSub2W polyR11_49)) = true := by
  decide +kernel

theorem polyR11_49_bern : bernCert polyR11_49 bernR11_49 = true := by
  decide +kernel

theorem polyD11_49_bern : bernCert polyD11_49 bernD11_49 = true := by
  decide +kernel

theorem polyR11_49_quarter : homogQuarter polyR11_49 = (3638858941488872616875460, 44) := by
  decide +kernel

theorem polyD11_49_quarter : homogQuarter polyD11_49 = (6617637972921574209355360252, 49) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{11/49} ⊆ S_{11/49}`: the cap is obstructed. -/
theorem coarseGrid_subset_11_49 :
    CoarseGrid 49 ⊆ ReachableOneSubL ((11 : ℝ) / 49) := by
  have hmem : (11, 49) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (11, 49) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 11/49`. -/
theorem no_schweinsberg_11_49 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((11 : ℝ) / 49) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 11) (b := 49)
    (by omega) (by omega) coarseGrid_subset_11_49

theorem fortune_11_49_mem :
    ((65 : ℝ) / 196) ∈ Set.Ioo ((11 : ℝ) / 49) (1 - ((11 : ℝ) / 49)) := by
  constructor <;> norm_num

theorem stake_11_49_lt_boldStake :
    ((43 : ℝ) / 196) < boldStake ((11 : ℝ) / 49) ((65 : ℝ) / 196) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_11_49 :
    IsValidStake ((11 : ℝ) / 49) ((65 : ℝ) / 196) ((43 : ℝ) / 196) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR11_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR11_49 w :=
  zpolyEval_pos_of_bernCert polyR11_49_bern hw

lemma polyD11_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD11_49 w :=
  zpolyEval_pos_of_bernCert polyD11_49_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 11/49` at
`(65/196, 43/196)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_11_49_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 49) w Q) :
    bellmanExcess w Q ((65 : ℝ) / 196) ((43 : ℝ) / 196) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR11_49 w / zpolyEval polyD11_49 w :=
  orbit11_49.excess_eq orbit11_49_graph orbit11_49_harmonic
    (ix := 19) (ip := 30) (im := 6) (by decide) (by decide) (by decide)
    orbit11_49_excess
    (by rw [show orbit11_49.a = 11 from rfl, show orbit11_49.b = 49 from rfl]; norm_num)
    (by rw [show orbit11_49.node 19 = 65 from rfl, show orbit11_49.M = 196 from rfl]; norm_num)
    (by rw [show orbit11_49.node 30 = 108 from rfl, show orbit11_49.M = 196 from rfl]; norm_num)
    (by rw [show orbit11_49.node 6 = 22 from rfl, show orbit11_49.M = 196 from rfl]; norm_num)
    hw (polyD11_49_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_11_49_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((11 : ℝ) / 49) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((65 : ℝ) / 196) ((43 : ℝ) / 196) =
      909714735372218154218865 / 3308818986460787104677680126 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_11_49_eq_rat hw hQ, zpolyEval_quarter polyR11_49_quarter,
    zpolyEval_quarter polyD11_49_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `43/196` strictly beats bold play at `65/196`. -/
theorem bellmanExcess_11_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 49) w Q) :
    0 < bellmanExcess w Q ((65 : ℝ) / 196) ((43 : ℝ) / 196) := by
  rw [bellmanExcess_11_49_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR11_49_pos hw
  have hD_pos := polyD11_49_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (11/49) w` has strictly positive
one-step Bellman excess at `(65/196, 43/196)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_11_49_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((11 : ℝ) / 49) w) ((65 : ℝ) / 196) ((43 : ℝ) / 196) :=
  bellmanExcess_11_49_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 11/49` (used in `Sturm50`). -/
theorem witness_11_49 :
    ∃ x s : ℝ, x ∈ DyadicOver 49 ∧ s ∈ DyadicOver 49 ∧
      0 < s ∧ s < boldStake ((11 : ℝ) / 49) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 49) w) x s :=
  ⟨((65 : ℝ) / 196), ((43 : ℝ) / 196),
    ⟨2, 65, by push_cast; norm_num⟩,
    ⟨2, 43, by push_cast; norm_num⟩,
    by norm_num, stake_11_49_lt_boldStake, fun _ hw => boldValue_11_49_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 11/49` (used in `Sturm50`). -/
theorem valid_witness_11_49 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((11 : ℝ) / 49) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 49) w) x s :=
  ⟨((65 : ℝ) / 196), ⟨by norm_num, by norm_num⟩, ((43 : ℝ) / 196), isValidStake_11_49,
    fun _ hw => boldValue_11_49_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/49`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 8/49` and stake `s = 5/49` (bold stake `6/49`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 48 states `node i / 49`
(`49 = 2^0 · 49`). Each state's bold value is `poly i / D` with `D` of degree
48; the excess numerator is `w^9 (1 - 2w) R(w)` with `R` of degree 37. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_49 : ℕ → ℕ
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
  | 36 => 37
  | 37 => 38
  | 38 => 39
  | 39 => 40
  | 40 => 41
  | 41 => 42
  | 42 => 43
  | 43 => 44
  | 44 => 45
  | 45 => 46
  | 46 => 47
  | 47 => 48
  | 48 => 0
  | 49 => 49
  | _ => 0

noncomputable def winIdx6_49 : ℕ → ℕ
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
  | 30 => 36
  | 31 => 37
  | 32 => 38
  | 33 => 39
  | 34 => 40
  | 35 => 41
  | 36 => 42
  | 37 => 43
  | 38 => 44
  | 39 => 45
  | 40 => 46
  | 41 => 47
  | 42 => 49
  | 43 => 49
  | 44 => 49
  | 45 => 49
  | 46 => 49
  | 47 => 49
  | _ => 48

noncomputable def loseIdx6_49 : ℕ → ℕ
  | 0 => 48
  | 1 => 48
  | 2 => 48
  | 3 => 48
  | 4 => 48
  | 5 => 48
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
  | 31 => 25
  | 32 => 26
  | 33 => 27
  | 34 => 28
  | 35 => 29
  | 36 => 30
  | 37 => 31
  | 38 => 32
  | 39 => 33
  | 40 => 34
  | 41 => 35
  | 42 => 36
  | 43 => 38
  | 44 => 40
  | 45 => 42
  | 46 => 44
  | 47 => 46
  | _ => 48

noncomputable def dist6_49 : ℕ → ℕ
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
  | 18 => 4
  | 19 => 4
  | 20 => 4
  | 21 => 4
  | 22 => 4
  | 23 => 4
  | 24 => 4
  | 25 => 4
  | 26 => 4
  | 27 => 4
  | 28 => 4
  | 29 => 4
  | 30 => 3
  | 31 => 3
  | 32 => 3
  | 33 => 3
  | 34 => 3
  | 35 => 3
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
  | _ => 0

/-- Common denominator `D` (degree 48) of every orbit value. -/
noncomputable def polyD6_49 : List ℤ := [.ofNat 1, .negSucc 32, .ofNat 534, .negSucc 5640, .ofNat 43698, .negSucc 264380, .ofNat 1299298, .negSucc 5326031, .ofNat 18555555, .negSucc 55701335, .ofNat 145527297, .negSucc 333313271, .ofNat 672496569, .negSucc 1198268945, .ofNat 1885467726, .negSucc 2610701663, .ofNat 3152289635, .negSucc 3253463643, .ofNat 2737838995, .negSucc 1620758619, .ofNat 143388287, .ofNat 1307488170, .negSucc 2359810269, .ofNat 2808133280, .negSucc 2674127000, .ofNat 2154071264, .negSucc 1500628825, .ofNat 913569784, .negSucc 489552459, .ofNat 233652004, .negSucc 102259115, .ofNat 43772456, .negSucc 20216887, .ofNat 10819786, .negSucc 6704910, .ofNat 4695384, .negSucc 3590496, .ofNat 2793950, .negSucc 2041877, .ofNat 1324384, .negSucc 738036, .ofNat 346356, .negSucc 134607, .ofNat 42504, .negSucc 10625, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 37). -/
noncomputable def polyR6_49 : List ℤ := [.ofNat 1, .negSucc 27, .ofNat 381, .negSucc 3351, .ofNat 21403, .negSucc 105539, .ofNat 417533, .negSucc 1358874, .ofNat 3700123, .negSucc 8523219, .ofNat 16712390, .negSucc 27929412, .ofNat 39570456, .negSucc 46744573, .ofNat 44101334, .negSucc 29048043, .ofNat 4366846, .ofNat 21996445, .negSucc 40474814, .ofNat 44765445, .negSucc 34932938, .ofNat 16832481, .ofNat 1489921, .negSucc 13910173, .ofNat 18434653, .negSucc 16745241, .ofNat 12105500, .negSucc 7315409, .ofNat 3782876, .negSucc 1698499, .ofNat 668860, .negSucc 231878, .ofNat 70185, .negSucc 18058, .ofNat 3760, .negSucc 585, .ofNat 60, .negSucc 2]

noncomputable def bernR6_49 : List ℕ := [49533, 2307336, 53021240, 800873728, 8937687216, 78523482272, 565045575744, 3420724665856, 17758705904640, 80187449337856, 318313971177472, 1120044576710656, 3515714239627264, 9893081536995328, 25051167999918080, 57243563200643072, 118276681423585280, 221262776648728576, 375006452748386304, 575857452118441984, 800776926033608704, 1007287125609021440, 1144214484676509696, 1171024896365428736, 1076508888322277376, 885530960865525760, 648722423792795648, 420749508742217728, 239839863854071808, 119063912464252928, 50882283208441856, 18440590261747712, 5555943924301824, 1353833821241344, 256289288486912, 35356170780672, 3161095929856, 137438953472]

noncomputable def bernD6_49 : List ℕ := [96992511, 4655640528, 112842691760, 1835598880448, 22481449652448, 220570295759616, 1801684810139136, 12575808605090304, 76421567201202944, 409966902516752384, 1962262135138097152, 8450085844233236480, 32956548260898975744, 117035141440114753536, 380068834100197670912, 1132674767499886395392, 3106586405112658788352, 7859517112125649584128, 18375469640864087670784, 39758654620374312943616, 79696938010295241015296, 148113941319949607763968, 255326376121058606448640, 408341964011995664482304, 605831531381711620276224, 833568259424112965844992, 1063030127624463841230848, 1255477579410674494210048, 1371707232052668379693056, 1384562826077602760884224, 1288968705486834311888896, 1104554508281795852632064, 869206925983256378605568, 626388146521589149597696, 412029864142316463194112, 246438199441701262589952, 133416331993770736222208, 65026360561763503570944, 28349513053774087716864, 10969436959392919453696, 3731134728311188488192, 1102326368747013537792, 278569046643281231872, 59009918249528721408, 10190942269297655808, 1377925564114927616, 136796838681378816, 8866461766385664, 281474976710656]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_49_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 358, .negSucc 3103, .ofNat 19777, .negSucc 98674, .ofNat 401220, .negSucc 1366132, .ofNat 3972060, .negSucc 10005507, .ofNat 22075745, .negSucc 43019944, .ofNat 74521870, .negSucc 115323233, .ofNat 160070681, .negSucc 199990390, .ofNat 225731137, .negSucc 231185805, .ofNat 216080412, .negSucc 185696020, .ofNat 148021837, .negSucc 110331996, .ofNat 77196528, .negSucc 50465652, .ofNat 30319277, .negSucc 16214001, .ofNat 7271962, .negSucc 2354070, .ofNat 174599, .ofNat 461153, .negSucc 436843, .ofNat 254092, .negSucc 110637, .ofNat 37490, .negSucc 9843, .ofNat 1944, .negSucc 271, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 358, .negSucc 3103, .ofNat 19777, .negSucc 98674, .ofNat 401220, .negSucc 1366132, .ofNat 3972060, .negSucc 10005507, .ofNat 22075745, .negSucc 43019944, .ofNat 74521870, .negSucc 115323233, .ofNat 160070681, .negSucc 199990390, .ofNat 225731137, .negSucc 231185805, .ofNat 216080412, .negSucc 185696020, .ofNat 148021837, .negSucc 110331996, .ofNat 77196528, .negSucc 50465652, .ofNat 30319277, .negSucc 16214001, .ofNat 7271962, .negSucc 2354070, .ofNat 174599, .ofNat 461153, .negSucc 436843, .ofNat 254092, .negSucc 110637, .ofNat 37490, .negSucc 9843, .ofNat 1944, .negSucc 271, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 81, .ofNat 1093, .negSucc 9449, .ofNat 59479, .negSucc 289977, .ofNat 1137615, .negSucc 3682758, .ofNat 10007283, .negSucc 23088109, .ofNat 45538767, .negSucc 76980699, .ofNat 111213573, .negSucc 135771925, .ofNat 136090804, .negSucc 103455330, .ofNat 42051255, .ofNat 30483502, .negSucc 90707066, .ofNat 120881200, .negSucc 116990472, .ofNat 88588044, .negSucc 51680370, .ofNat 20079699, .negSucc 375400, .negSucc 7900590, .ofNat 8880215, .negSucc 6834250, .ofNat 4397068, .negSucc 2551379, .ofNat 1375029, .negSucc 683377, .ofNat 303721, .negSucc 116231, .ofNat 36923, .negSucc 9385, .ofNat 1828, .negSucc 255, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 358, .negSucc 3103, .ofNat 19777, .negSucc 98674, .ofNat 401220, .negSucc 1366132, .ofNat 3972060, .negSucc 10005507, .ofNat 22075745, .negSucc 43019944, .ofNat 74521870, .negSucc 115323233, .ofNat 160070681, .negSucc 199990390, .ofNat 225731137, .negSucc 231185805, .ofNat 216080412, .negSucc 185696020, .ofNat 148021837, .negSucc 110331996, .ofNat 77196528, .negSucc 50465652, .ofNat 30319277, .negSucc 16214001, .ofNat 7271962, .negSucc 2354070, .ofNat 174599, .ofNat 461153, .negSucc 436843, .ofNat 254092, .negSucc 110637, .ofNat 37490, .negSucc 9843, .ofNat 1944, .negSucc 271, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 54, .ofNat 739, .negSucc 6451, .ofNat 41070, .negSucc 202736, .ofNat 805843, .negSucc 2642695, .ofNat 7264309, .negSucc 16895346, .ofNat 33360027, .negSucc 55692991, .ofNat 77309162, .negSucc 85155794, .ofNat 63477479, .negSucc 2240523, .negSucc 94101007, .ofNat 204164556, .negSucc 297185915, .ofNat 347120769, .negSucc 344516528, .ofNat 298789997, .negSucc 230655793, .ofNat 160979770, .negSucc 103128642, .ofNat 61571939, .negSucc 34771081, .ofNat 18855872, .negSucc 9991986, .ofNat 5271198, .negSucc 2791709, .ofNat 1459595, .negSucc 722770, .ofNat 322608, .negSucc 124130, .ofNat 39622, .negSucc 10102, .ofNat 1966, .negSucc 272, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 81, .ofNat 1093, .negSucc 9449, .ofNat 59479, .negSucc 289977, .ofNat 1137615, .negSucc 3682758, .ofNat 10007283, .negSucc 23088109, .ofNat 45538767, .negSucc 76980699, .ofNat 111213573, .negSucc 135771925, .ofNat 136090804, .negSucc 103455330, .ofNat 42051255, .ofNat 30483502, .negSucc 90707066, .ofNat 120881200, .negSucc 116990472, .ofNat 88588044, .negSucc 51680370, .ofNat 20079699, .negSucc 375400, .negSucc 7900590, .ofNat 8880215, .negSucc 6834250, .ofNat 4397068, .negSucc 2551379, .ofNat 1375029, .negSucc 683377, .ofNat 303721, .negSucc 116231, .ofNat 36923, .negSucc 9385, .ofNat 1828, .negSucc 255, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 356, .negSucc 3047, .ofNat 19011, .negSucc 91860, .ofNat 356936, .negSucc 1142140, .ofNat 3054628, .negSucc 6879179, .ofNat 13036223, .negSucc 20509824, .ofNat 25676255, .negSucc 22076706, .ofNat 2210000, .ofNat 38651437, .negSucc 98386214, .ofNat 166503532, .negSucc 227024311, .ofNat 264856013, .negSucc 272172241, .ofNat 251061029, .negSucc 211172060, .ofNat 164372047, .negSucc 119941182, .ofNat 82664437, .negSucc 53680117, .ofNat 32341501, .negSucc 17543501, .ofNat 8135173, .negSucc 2880499, .ofNat 466958, .ofNat 315367, .negSucc 371698, .ofNat 227936, .negSucc 101261, .ofNat 34579, .negSucc 9106, .ofNat 1805, .negSucc 254, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 358, .negSucc 3103, .ofNat 19777, .negSucc 98674, .ofNat 401220, .negSucc 1366132, .ofNat 3972060, .negSucc 10005507, .ofNat 22075745, .negSucc 43019944, .ofNat 74521870, .negSucc 115323233, .ofNat 160070681, .negSucc 199990390, .ofNat 225731137, .negSucc 231185805, .ofNat 216080412, .negSucc 185696020, .ofNat 148021837, .negSucc 110331996, .ofNat 77196528, .negSucc 50465652, .ofNat 30319277, .negSucc 16214001, .ofNat 7271962, .negSucc 2354070, .ofNat 174599, .ofNat 461153, .negSucc 436843, .ofNat 254092, .negSucc 110637, .ofNat 37490, .negSucc 9843, .ofNat 1944, .negSucc 271, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 331, .negSucc 2749, .ofNat 16779, .negSucc 80265, .ofNat 313979, .negSucc 1034359, .ofNat 2931968, .negSucc 7262130, .ofNat 15879408, .negSucc 30818489, .ofNat 53124082, .negSucc 80996569, .ofNat 108142103, .negSucc 124025392, .ofNat 117444505, .negSucc 82759452, .ofNat 25252407, .ofNat 38808126, .negSucc 88923120, .ofNat 110394681, .negSucc 101203178, .ofNat 71433976, .negSucc 36368217, .ofNat 8404119, .ofNat 7316834, .negSucc 12264128, .ofNat 10970632, .negSucc 7639152, .ofNat 4613255, .negSucc 2566938, .ofNat 1354978, .negSucc 672775, .ofNat 302835, .negSucc 118121, .ofNat 38273, .negSucc 9890, .ofNat 1945, .negSucc 271, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 54, .ofNat 739, .negSucc 6451, .ofNat 41070, .negSucc 202736, .ofNat 805843, .negSucc 2642695, .ofNat 7264309, .negSucc 16895346, .ofNat 33360027, .negSucc 55692991, .ofNat 77309162, .negSucc 85155794, .ofNat 63477479, .negSucc 2240523, .negSucc 94101007, .ofNat 204164556, .negSucc 297185915, .ofNat 347120769, .negSucc 344516528, .ofNat 298789997, .negSucc 230655793, .ofNat 160979770, .negSucc 103128642, .ofNat 61571939, .negSucc 34771081, .ofNat 18855872, .negSucc 9991986, .ofNat 5271198, .negSucc 2791709, .ofNat 1459595, .negSucc 722770, .ofNat 322608, .negSucc 124130, .ofNat 39622, .negSucc 10102, .ofNat 1966, .negSucc 272, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 52, .ofNat 682, .negSucc 5661, .ofNat 33989, .negSucc 156688, .ofNat 574838, .negSucc 1714997, .ofNat 4211286, .negSucc 8543445, .ofNat 14241551, .negSucc 19142151, .ofNat 19855408, .negSucc 14372146, .ofNat 5884537, .negSucc 4517376, .ofNat 23601741, .negSucc 70994939, .ofNat 141158450, .negSucc 214869481, .ofNat 268188637, .negSucc 284846462, .ofNat 263532945, .negSucc 216032759, .ofNat 159162770, .negSucc 106784757, .ofNat 66101091, .negSucc 38287950, .ofNat 21099586, .negSucc 11281379, .ofNat 5959061, .negSucc 3124478, .ofNat 1596129, .negSucc 764955, .ofNat 329421, .negSucc 122565, .ofNat 38049, .negSucc 9513, .ofNat 1835, .negSucc 255, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 81, .ofNat 1093, .negSucc 9449, .ofNat 59479, .negSucc 289977, .ofNat 1137615, .negSucc 3682758, .ofNat 10007283, .negSucc 23088109, .ofNat 45538767, .negSucc 76980699, .ofNat 111213573, .negSucc 135771925, .ofNat 136090804, .negSucc 103455330, .ofNat 42051255, .ofNat 30483502, .negSucc 90707066, .ofNat 120881200, .negSucc 116990472, .ofNat 88588044, .negSucc 51680370, .ofNat 20079699, .negSucc 375400, .negSucc 7900590, .ofNat 8880215, .negSucc 6834250, .ofNat 4397068, .negSucc 2551379, .ofNat 1375029, .negSucc 683377, .ofNat 303721, .negSucc 116231, .ofNat 36923, .negSucc 9385, .ofNat 1828, .negSucc 255, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 356, .negSucc 3048, .ofNat 19039, .negSucc 92245, .ofNat 360398, .negSucc 1165021, .ofNat 3173080, .negSucc 7379074, .ofNat 14803576, .negSucc 25848017, .ofNat 39653823, .negSucc 54157959, .ofNat 67305690, .negSucc 78890377, .ofNat 91458889, .negSucc 108890382, .ofNat 133036760, .negSucc 160865514, .ofNat 184744701, .negSucc 196205188, .ofNat 190604372, .negSucc 169345810, .ofNat 138412651, .negSucc 104864087, .ofNat 73982063, .negSucc 48443428, .ofNat 28989777, .negSucc 15350790, .ofNat 6745533, .negSucc 2061711, .ofNat 28813, .ofNat 526298, .negSucc 462999, .ofNat 263468, .negSucc 113548, .ofNat 38227, .negSucc 9982, .ofNat 1961, .negSucc 272, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 357, .negSucc 3075, .ofNat 19392, .negSucc 95212, .ofNat 378339, .negSucc 1247680, .ofNat 3472165, .negSucc 8238154, .ofNat 16737552, .negSucc 29042376, .ofNat 42440617, .negSucc 50227543, .ofNat 42528866, .negSucc 10145286, .negSucc 49662777, .ofNat 128875266, .negSucc 209641115, .ofNat 271220922, .negSucc 299244380, .ofNat 291444436, .negSucc 256521329, .ofNat 207888181, .negSucc 157209247, .ofNat 111448179, .negSucc 73512967, .ofNat 44179208, .negSucc 23311364, .ofNat 10087186, .negSucc 2965513, .negSucc 32461, .ofNat 787359, .negSucc 653445, .ofNat 354886, .negSucc 146183, .ofNat 47062, .negSucc 11763, .ofNat 2215, .negSucc 295, .ofNat 25, .negSucc 0]
noncomputable def poly6_49_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 328, .negSucc 2664, .ofNat 15604, .negSucc 69722, .ofNat 245050, .negSucc 684902, .ofNat 1504375, .negSucc 2441756, .ofNat 2189366, .ofNat 2276903, .negSucc 15502794, .ofNat 41522897, .negSucc 80052169, .ofNat 122960106, .negSucc 154418224, .ofNat 156786682, .negSucc 120254178, .ofNat 50375879, .ofNat 32267448, .negSucc 101193585, .ofNat 136668494, .negSucc 134144540, .ofNat 103900197, .negSucc 63355950, .ofNat 27771934, .negSucc 4738938, .negSucc 5810173, .ofNat 8075313, .negSucc 6618063, .ofNat 4381509, .negSucc 2571430, .ofNat 1385631, .negSucc 684263, .ofNat 301831, .negSucc 114881, .ofNat 36418, .negSucc 9268, .ofNat 1812, .negSucc 254, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 55, .ofNat 767, .negSucc 6836, .ofNat 44532, .negSucc 225617, .ofNat 924295, .negSucc 3142590, .ofNat 9031662, .negSucc 22233539, .ofNat 47337595, .negSucc 87774244, .ofNat 142404852, .negSucc 202697609, .ofNat 253322583, .negSucc 277634438, .ofNat 265960064, .negSucc 221556971, .ofNat 159731027, .negSucc 100145448, .ofNat 57259904, .negSucc 34927860, .ofNat 27698040, .negSucc 26548754, .ofNat 24533538, .negSucc 19212990, .ofNat 11762197, .negSucc 4630091, .negSucc 365953, .ofNat 2742528, .negSucc 3078263, .ofNat 2357592, .negSucc 1413706, .ofNat 687338, .negSucc 272258, .ofNat 86956, .negSucc 21890, .ofNat 4182, .negSucc 568, .ofNat 49, .negSucc 1]
noncomputable def poly6_49_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 54, .ofNat 739, .negSucc 6455, .ofNat 41180, .negSucc 204210, .ofNat 818645, .negSucc 2723577, .ofNat 7659825, .negSucc 18450450, .ofNat 38401207, .negSucc 69397525, .ofNat 108908427, .negSucc 147374300, .ofNat 168349494, .negSucc 153150650, .ofNat 89319744, .ofNat 20865544, .negSucc 157107113, .ofNat 286480990, .negSucc 376118047, .ofNat 406790835, .negSucc 379773580, .ofNat 313413031, .negSucc 232472793, .ofNat 157323655, .negSucc 98599490, .ofNat 58055070, .negSucc 32527367, .ofNat 17566479, .negSucc 9304123, .ofNat 4938429, .negSucc 2655175, .ofNat 1417410, .negSucc 715957, .ofNat 324173, .negSucc 125703, .ofNat 40211, .negSucc 10233, .ofNat 1983, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 84, .ofNat 1178, .negSucc 10624, .ofNat 70022, .negSucc 358906, .ofNat 1487072, .negSucc 5110351, .ofNat 14827657, .negSucc 36778151, .ofNat 78634160, .negSucc 145607576, .ofNat 233733040, .negSucc 323966198, .ofNat 383076303, .negSucc 375318060, .ofNat 281597390, .negSucc 115023083, .negSucc 79139313, .ofNat 242071769, .negSucc 328578739, .ofNat 326459717, .negSucc 257258887, .ofNat 160348114, .negSucc 72135470, .ofNat 12554509, .ofNat 16405405, .negSucc 23615056, .ofNat 20111534, .negSucc 13782698, .ofNat 8323477, .negSucc 4609786, .ofNat 2362128, .negSucc 1103330, .ofNat 456876, .negSucc 162540, .ofNat 48137, .negSucc 11469, .ofNat 2107, .negSucc 279, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 384, .negSucc 3431, .ofNat 22443, .negSucc 114304, .ofNat 471270, .negSucc 1613818, .ofNat 4672157, .negSucc 11575843, .ofNat 24737384, .negSucc 45763420, .ofNat 73199871, .negSucc 100344039, .ofNat 115058652, .negSucc 103177084, .ofNat 55017452, .ofNat 28147269, .negSucc 131852986, .ofNat 232662329, .negSucc 307135623, .ofNat 340823066, .negSucc 332628898, .ofNat 292887279, .negSucc 237131456, .ofNat 179449142, .negSucc 128623556, .ofNat 87901126, .negSucc 57031841, .ofNat 34534212, .negSucc 18933141, .ofNat 8953961, .negSucc 3318644, .ofNat 677889, .ofNat 224066, .negSucc 336166, .ofNat 215649, .negSucc 97613, .ofNat 33703, .negSucc 8950, .ofNat 1787, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 385, .negSucc 3460, .ofNat 22854, .negSucc 118093, .ofNat 496791, .negSucc 1747575, .ofNat 5239518, .negSucc 13576347, .ofNat 30715120, .negSucc 61123629, .ofNat 107536307, .negSucc 167769358, .ofNat 232373970, .negSucc 285539201, .ofNat 310398294, .negSucc 296846261, .ofNat 247275827, .negSucc 176045295, .ofNat 102532052, .negSucc 42273421, .ofNat 1832504, .ofNat 20359656, .negSucc 29547066, .ofNat 30663249, .negSucc 26979688, .ofNat 20693244, .negSucc 13685331, .ofNat 7558516, .negSucc 3252067, .ofNat 865535, .ofNat 96423, .negSucc 288715, .ofNat 206758, .negSucc 98849, .ofNat 35274, .negSucc 9547, .ofNat 1919, .negSucc 270, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 355, .negSucc 3021, .ofNat 18685, .negSucc 89251, .ofNat 342095, .negSucc 1079147, .ofNat 2852714, .negSucc 6408084, .ofNat 12383465, .negSucc 20864635, .ofNat 31195103, .negSucc 42419674, .ofNat 54068482, .negSucc 66178566, .ofNat 77749271, .negSucc 84683215, .ofNat 79949779, .negSucc 57635980, .ofNat 18711729, .ofNat 26537661, .negSucc 62649307, .ofNat 77453319, .negSucc 68736957, .ofNat 44446243, .negSucc 17000402, .negSucc 3651653, .ofNat 13770789, .negSucc 15159447, .ofNat 11991721, .negSucc 7870898, .ofNat 4608763, .negSucc 2536285, .ofNat 1343490, .negSucc 673779, .ofNat 306075, .negSucc 119976, .ofNat 38895, .negSucc 10023, .ofNat 1962, .negSucc 272, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 57, .ofNat 824, .negSucc 7630, .ofNat 51723, .negSucc 273139, .ofNat 1168102, .negSucc 4151170, .ofNat 12480201, .negSucc 32140544, .ofNat 71497251, .negSucc 138029618, .ofNat 231457871, .negSucc 335699763, .ofNat 415787540, .negSucc 426267712, .ofNat 331678067, .negSucc 129696487, .negSucc 138534536, .ofNat 401205023, .negSucc 587046780, .ofNat 656709437, .negSucc 615608485, .ofNat 502897036, .negSucc 367102025, .ofNat 244895422, .negSucc 152938384, .ofNat 91712929, .negSucc 53992907, .ofNat 31590387, .negSucc 18341448, .ofNat 10420500, .negSucc 5665011, .ofNat 2869704, .negSucc 1317637, .ofNat 533695, .negSucc 185643, .ofNat 53907, .negSucc 12637, .ofNat 2288, .negSucc 298, .ofNat 25, .negSucc 0]
noncomputable def poly6_49_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 56, .ofNat 794, .negSucc 7190, .ofNat 47524, .negSucc 243861, .ofNat 1009323, .negSucc 3455104, .ofNat 9949661, .negSucc 24376734, .ofNat 51155939, .negSucc 92182522, .ofNat 142292130, .negSucc 186371860, .ofNat 202577049, .negSucc 173407334, .ofNat 99721658, .negSucc 7253573, .negSucc 62510432, .ofNat 74327600, .negSucc 20090115, .negSucc 76267283, .ofNat 173261519, .negSucc 234966376, .ofNat 247092911, .negSucc 217871874, .ofNat 167348037, .negSucc 114830778, .ofNat 71861674, .negSucc 41821057, .ofNat 23076842, .negSucc 12302011, .ofNat 6428364, .negSucc 3303197, .ofNat 1645127, .negSucc 770203, .ofNat 326283, .negSucc 120403, .ofNat 37329, .negSucc 9365, .ofNat 1817, .negSucc 254, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 87, .ofNat 1263, .negSucc 11799, .ofNat 80565, .negSucc 427835, .ofNat 1836529, .negSucc 6537944, .ofNat 19648031, .negSucc 50468193, .ofNat 111729553, .negSucc 214234453, .ofNat 356252507, .negSucc 512160471, .ofNat 630061802, .negSucc 647180790, .ofNat 521143525, .negSucc 260529669, .negSucc 67571560, .ofNat 363262338, .negSucc 540167006, .ofNat 564331390, .negSucc 462837404, .ofNat 300616529, .negSucc 143895540, .ofNat 33009609, .ofNat 23930595, .negSucc 40395862, .ofNat 35826000, .negSucc 25014017, .ofNat 15271925, .negSucc 8536195, .ofNat 4420535, .negSucc 2090429, .ofNat 876829, .negSucc 315695, .ofNat 94446, .negSucc 22683, .ofNat 4191, .negSucc 558, .ofNat 48, .negSucc 1]
noncomputable def poly6_49_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 412, .negSucc 3814, .ofNat 25848, .negSucc 136392, .ofNat 582555, .negSucc 2066462, .ofNat 6197577, .negSucc 15913945, .ofNat 35289539, .negSucc 67946071, .ofNat 113851465, .negSucc 165845880, .ofNat 208870435, .negSucc 224640734, .ofNat 201213520, .negSucc 142201997, .ofNat 68496285, .negSucc 9264813, .negSucc 13233348, .negSucc 4787149, .ofNat 48320991, .negSucc 93922281, .ofNat 122818726, .negSucc 128309319, .ofNat 114653182, .negSucc 90945024, .ofNat 65393650, .negSucc 42898993, .ofNat 25407426, .negSucc 13142362, .ofNat 5488600, .negSucc 1412635, .negSucc 273418, .ofNat 653131, .negSucc 510818, .ofNat 279403, .negSucc 118072, .ofNat 39259, .negSucc 10156, .ofNat 1980, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 413, .negSucc 3844, .ofNat 26287, .negSucc 140561, .ofNat 611396, .negSucc 2221127, .ofNat 6865538, .negSucc 18296193, .ofNat 42425440, .negSucc 86099336, .ofNat 153316236, .negSucc 239252352, .ofNat 325042131, .negSucc 378295611, .ofNat 363072447, .negSucc 257328770, .ofNat 68737783, .ofNat 162471086, .negSucc 378329985, .ofNat 528191881, .negSucc 588856312, .ofNat 568325422, .negSucc 493956577, .ofNat 395760678, .negSucc 295637115, .ofNat 205654391, .negSucc 131377507, .ofNat 75049089, .negSucc 36650618, .ofNat 13918235, .negSucc 2836628, .negSucc 1108536, .ofNat 1647563, .negSucc 1107181, .ofNat 536344, .negSucc 202793, .ofNat 60745, .negSucc 14249, .ofNat 2535, .negSucc 321, .ofNat 26, .negSucc 0]
noncomputable def poly6_49_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 382, .negSucc 3375, .ofNat 21678, .negSucc 107520, .ofNat 427422, .negSucc 1393920, .ofNat 3782667, .negSucc 8597362, .ofNat 16329597, .negSucc 25495758, .ofNat 31107566, .negSucc 24639976, .negSucc 2957209, .ofNat 55396500, .negSucc 125263004, .ofNat 192695115, .negSucc 231255127, .ofNat 219404880, .negSucc 151918328, .ofNat 44646092, .ofNat 70811726, .negSucc 160408760, .ofNat 202076077, .negSucc 193598494, .ofNat 150255745, .negSucc 94779538, .ofNat 46281662, .negSucc 14088212, .negSucc 1893765, .ofNat 6822478, .negSucc 6390809, .ofNat 4416654, .negSucc 2613571, .ofNat 1396115, .negSucc 680019, .ofNat 296736, .negSucc 112404, .ofNat 35663, .negSucc 9118, .ofNat 1794, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 59, .ofNat 882, .negSucc 8453, .ofNat 59327, .negSucc 324508, .ofNat 1438252, .negSucc 5301083, .ofNat 16547087, .negSucc 44314797, .ofNat 102762453, .negSucc 207600753, .ofNat 366569711, .negSucc 565878860, .ofNat 760890002, .negSucc 882287905, .ofNat 862635089, .negSucc 673290990, .ofNat 348982499, .ofNat 19917024, .negSucc 327170304, .ofNat 499304084, .negSucc 523420720, .ofNat 440271135, .negSucc 312855230, .ofNat 193813129, .negSucc 109191855, .ofNat 60737741, .negSucc 37600618, .ofNat 27326249, .negSucc 21449930, .ofNat 16241292, .negSucc 11100867, .ofNat 6641003, .negSucc 3418682, .ofNat 1493292, .negSucc 544858, .ofNat 162754, .negSucc 38710, .ofNat 7039, .negSucc 916, .ofNat 76, .negSucc 2]
noncomputable def poly6_49_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 58, .ofNat 851, .negSucc 7984, .ofNat 54719, .negSucc 291497, .ofNat 1254714, .negSucc 4477960, .ofNat 13491884, .negSucc 34760137, .ofNat 77266215, .negSucc 149034180, .ofNat 250090863, .negSucc 364677813, .ofNat 458859777, .negSucc 489131129, .ofNat 421221803, .negSucc 249723968, .ofNat 5943767, .ofNat 252300258, .negSucc 463678219, .ofNat 586331754, .negSucc 609647363, .ofNat 551598039, .negSucc 446093700, .ofNat 328013950, .negSucc 222448411, .ofNat 141092367, .negSucc 84792886, .ofNat 48761380, .negSucc 27017004, .ofNat 14568591, .negSucc 7814188, .ofNat 4290407, .negSucc 2427458, .ofNat 1363164, .negSucc 713847, .ofNat 329473, .negSucc 128585, .ofNat 41079, .negSucc 10399, .ofNat 2002, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 90, .ofNat 1351, .negSucc 13062, .ofNat 92368, .negSucc 508482, .ofNat 2265458, .negSucc 8383923, .ofNat 26245455, .negSucc 70406202, .ofNat 163335362, .negSucc 329646765, .ofNat 580494244, .negSucc 891501088, .ofNat 1187761041, .negSucc 1354223292, .ofNat 1279537889, .negSucc 917445120, .ofNat 329048913, .ofNat 327378568, .negSucc 861378089, .ofNat 1134981899, .negSucc 1117875861, .ofNat 884335134, .negSucc 561502542, .ofNat 265493194, .negSucc 60759384, .negSucc 44246758, .ofNat 75846462, .negSucc 68740608, .ofNat 49166158, .negSucc 30642371, .ofNat 17353799, .negSucc 9062344, .ofNat 4342288, .negSucc 1875902, .ofNat 713863, .negSucc 233361, .ofNat 63798, .negSucc 14135, .ofNat 2435, .negSucc 305, .ofNat 25, .negSucc 0]
noncomputable def poly6_49_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 441, .negSucc 4226, .ofNat 29664, .negSucc 162267, .ofNat 719303, .negSucc 2652037, .ofNat 8282666, .negSucc 22199921, .ofNat 51537540, .negSucc 104259299, .ofNat 184352270, .negSucc 284809172, .ofNat 382414346, .negSucc 440043426, .ofNat 419449257, .negSucc 300396534, .ofNat 95366468, .ofNat 150735442, .negSucc 377748664, .ofNat 535010803, .negSucc 599637698, .ofNat 579529683, .negSucc 502697451, .ofNat 401709416, .negSucc 301927416, .ofNat 217127674, .negSucc 151131032, .ofNat 102033974, .negSucc 66158627, .ofNat 40324991, .negSucc 22398502, .ofNat 10859970, .negSucc 4269952, .ofNat 1106954, .ofNat 49414, .negSucc 272412, .ofNat 195190, .negSucc 92057, .ofNat 32497, .negSucc 8757, .ofNat 1767, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 442, .negSucc 4257, .ofNat 30133, .negSucc 166876, .ofNat 752344, .negSucc 2836012, .ofNat 9109905, .negSucc 25283287, .ofNat 61241306, .negSucc 130390804, .ofNat 245154986, .negSucc 407912289, .ofNat 600347797, .negSucc 778438940, .ofNat 880985619, .negSucc 853266266, .ofNat 675982339, .negSucc 381651002, .ofNat 44991137, .ofNat 249614533, .negSucc 444050838, .ofNat 524219496, .negSucc 512483729, .ofNat 445667401, .negSucc 355847431, .ofNat 263297329, .negSucc 179050440, .ofNat 109427665, .negSucc 57894466, .ofNat 24728819, .negSucc 6954231, .negSucc 339424, .ofNat 2032702, .negSucc 1602655, .ofNat 841952, .negSucc 336917, .ofNat 105567, .negSucc 25716, .ofNat 4725, .negSucc 616, .ofNat 51, .negSucc 1]
noncomputable def poly6_49_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 410, .negSucc 3757, .ofNat 25055, .negSucc 129227, .ofNat 535359, .negSucc 1825267, .ofNat 5203910, .negSucc 12529224, .ofNat 25590396, .negSucc 44287308, .ofNat 64355667, .negSucc 76699715, .ofNat 70657568, .negSucc 41091656, .negSucc 5015955, .ofNat 48767277, .negSucc 68822640, .ofNat 54771885, .negSucc 14332568, .negSucc 31701617, .ofNat 62985794, .negSucc 71221791, .ofNat 61973450, .negSucc 47408217, .ofNat 37072544, .negSucc 33332892, .ofNat 32932913, .negSucc 31510655, .ofNat 27036471, .negSucc 20328690, .ofNat 13471810, .negSucc 8063007, .ofNat 4531477, .negSucc 2483660, .ofNat 1337250, .negSucc 683118, .ofNat 313647, .negSucc 123208, .ofNat 39800, .negSucc 10191, .ofNat 1981, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 61, .ofNat 942, .negSucc 9335, .ofNat 67782, .negSucc 383862, .ofNat 1763115, .negSucc 6742325, .ofNat 21866360, .negSucc 60946169, .ofNat 147383199, .negSucc 311238549, .ofNat 576096581, .negSucc 935366350, .ofNat 1328047637, .negSucc 1633775209, .ofNat 1704690342, .negSucc 1431236770, .ofNat 810357054, .ofNat 28755073, .negSucc 866909864, .ofNat 1487555888, .negSucc 1767176938, .ofNat 1712589058, .negSucc 1431360752, .ofNat 1063812191, .negSucc 721189303, .ofNat 458571548, .negSucc 282251932, .ofNat 173032086, .negSucc 107033225, .ofNat 66173128, .negSucc 39862816, .ofNat 22726515, .negSucc 11953398, .ofNat 5680634, .negSucc 2396191, .ofNat 882093, .negSucc 278261, .ofNat 73584, .negSucc 15842, .ofNat 2663, .negSucc 326, .ofNat 26, .negSucc 0]
noncomputable def poly6_49_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 60, .ofNat 910, .negSucc 8835, .ofNat 62704, .negSucc 346212, .ofNat 1546100, .negSucc 5731145, .ofNat 17956312, .negSucc 48164903, .ofNat 111592611, .negSucc 224566854, .ofNat 393429325, .negSucc 599152466, .ofNat 787523768, .negSucc 878080039, .ofNat 797206187, .negSucc 522852961, .ofNat 112918999, .ofNat 307557117, .negSucc 600516252, .ofNat 680749470, .negSucc 553470195, .ofNat 302069236, .negSucc 37865804, .negSucc 154045337, .ofNat 242516374, .negSucc 244127544, .ofNat 197385929, .negSucc 137931072, .ofNat 86665727, .negSucc 50329308, .ofNat 27564665, .negSucc 14439968, .ofNat 7304103, .negSucc 3585160, .ofNat 1701483, .negSucc 767013, .ofNat 318101, .negSucc 116653, .ofNat 36295, .negSucc 9180, .ofNat 1797, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 93, .ofNat 1442, .negSucc 14413, .ofNat 105431, .negSucc 600847, .ofNat 2773859, .negSucc 10648288, .ofNat 34619929, .negSucc 96592178, .ofNat 233451587, .negSucc 491844512, .ofNat 906458251, .negSucc 1461988049, .ofNat 2056174020, .negSucc 2496445566, .ofNat 2556780482, .negSucc 2085769436, .ofNat 1110722108, .ofNat 134420459, .negSucc 1292211988, .ofNat 2038411244, .negSucc 2222374258, .ofNat 1911503929, .negSucc 1324956476, .ofNat 710005264, .negSucc 237664534, .negSucc 35167744, .ofNat 140172920, .negSucc 144962471, .ofNat 110006176, .negSucc 70928314, .ofNat 41161920, .negSucc 22019075, .ofNat 10853253, .negSucc 4843161, .ofNat 1906388, .negSucc 643503, .ofNat 180928, .negSucc 41010, .ofNat 7185, .negSucc 912, .ofNat 75, .negSucc 2]
noncomputable def poly6_49_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 471, .negSucc 4667, .ofNat 33891, .negSucc 191930, .ofNat 881544, .negSucc 3370985, .ofNat 10931684, .negSucc 30463961, .ofNat 73649063, .negSucc 155462784, .ofNat 287587881, .negSucc 466606709, .ofNat 662111692, .negSucc 814759742, .ofNat 852960427, .negSucc 726250789, .ofNat 438781986, .negSucc 59962840, .negSucc 299987565, .ofNat 538979338, .negSucc 608083897, .ofNat 526421542, .negSucc 360454178, .ofNat 184968408, .negSucc 50799370, .negSucc 25834827, .ofNat 54467174, .negSucc 54304700, .ofNat 42134016, .negSucc 27981428, .ofNat 16151286, .negSucc 7770992, .ofNat 2631283, .negSucc 32262, .negSucc 877135, .ofNat 891537, .negSucc 595031, .ofNat 305418, .negSucc 124834, .ofNat 40658, .negSucc 10369, .ofNat 2001, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 30, .ofNat 472, .negSucc 4699, .ofNat 34391, .negSucc 197008, .ofNat 919193, .negSucc 3587970, .ofNat 11942429, .negSucc 34369953, .ofNat 86403038, .negSucc 191112438, .ofNat 373679763, .negSucc 647327862, .ofNat 992916386, .negSucc 1342733424, .ofNat 1584323362, .negSucc 1594634325, .ofNat 1296383557, .negSucc 707717556, .negSucc 48742165, .ofNat 790415605, .negSucc 1350572705, .ofNat 1641267690, .negSucc 1669665464, .ofNat 1507949401, .negSucc 1245564687, .ofNat 954695123, .negSucc 680341947, .ofNat 446459564, .negSucc 264321063, .ofNat 136428527, .negSucc 57523085, .ofNat 16415439, .ofNat 304610, .negSucc 4358755, .ofNat 3596697, .negSucc 1980443, .ofNat 844705, .negSucc 289255, .ofNat 79720, .negSucc 17401, .ofNat 2908, .negSucc 349, .ofNat 27, .negSucc 0]
noncomputable def poly6_49_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 29, .ofNat 439, .negSucc 4167, .ofNat 28813, .negSucc 154281, .ofNat 664558, .negSucc 2360210, .ofNat 7025253, .negSucc 17705812, .ofNat 37970426, .negSucc 69214268, .ofNat 106181023, .negSucc 133303040, .ofNat 126405111, .negSucc 62774423, .negSucc 63369665, .ofNat 229426782, .negSucc 386780760, .ofNat 478722128, .negSucc 464992576, .ofNat 339621591, .negSucc 133578626, .negSucc 97387425, .ofNat 293193937, .negSucc 409893055, .ofNat 432747116, .negSucc 377187132, .ofNat 277968197, .negSucc 172571856, .ofNat 87406346, .negSucc 32523137, .ofNat 4755566, .ofNat 5150280, .negSucc 6275986, .ofNat 4546565, .negSucc 2672436, .ofNat 1393016, .negSucc 663108, .ofNat 285932, .negSucc 108267, .ofNat 34590, .negSucc 8931, .ofNat 1774, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 63, .ofNat 1004, .negSucc 10277, .ofNat 77118, .negSucc 451643, .ofNat 2146951, .negSucc 8505086, .ofNat 28605696, .negSucc 82794340, .ofNat 208245084, .negSucc 458315800, .ofNat 886459788, .negSucc 1509536815, .ofNat 2260496209, .negSucc 2960544072, .ofNat 3347868250, .negSucc 3176159765, .ofNat 2346283134, .negSucc 993518416, .negSucc 537844389, .ofNat 1834643217, .negSucc 2593651327, .ofNat 2735313863, .negSucc 2395052608, .ofNat 1816938557, .negSucc 1227857663, .ofNat 761576533, .negSucc 452181529, .ofNat 271370446, .negSucc 171960093, .ofNat 114949308, .negSucc 77554039, .ofNat 50068675, .negSucc 29695269, .ofNat 15740320, .negSucc 7308166, .ofNat 2920244, .negSucc 985874, .ofNat 275049, .negSucc 61592, .ofNat 10619, .negSucc 1319, .ofNat 105, .negSucc 3]
noncomputable def poly6_49_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 62, .ofNat 971, .negSucc 9745, .ofNat 71540, .negSucc 408916, .ofNat 1892317, .negSucc 7277357, .ofNat 23688987, .negSucc 66134748, .ofNat 159844633, .negSucc 336593207, .ofNat 619729721, .negSucc 998277510, .ofNat 1402292445, .negSucc 1701617630, .ofNat 1745197094, .negSucc 1433205894, .ofNat 783864771, .ofNat 51889381, .negSucc 846872743, .ofNat 1396727948, .negSucc 1603480169, .ofNat 1498048354, .negSucc 1199111207, .ofNat 843646402, .negSucc 531591276, .ofNat 306334817, .negSucc 166154849, .ofNat 87954181, .negSucc 46888539, .ofNat 25449076, .negSucc 14020930, .ofNat 7942811, .negSucc 4800492, .ofNat 3132705, .negSucc 2089139, .ofNat 1309998, .negSucc 725219, .ofNat 341405, .negSucc 133369, .ofNat 42298, .negSucc 10604, .ofNat 2023, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 96, .ofNat 1536, .negSucc 15855, .ofNat 119845, .negSucc 706278, .ofNat 3374710, .negSucc 13422229, .ofNat 45269311, .negSucc 131221557, .ofNat 330103245, .negSucc 725586077, .ofNat 1399440379, .negSucc 2372129059, .ofNat 3528169353, .negSucc 4575707696, .ofNat 5098764816, .negSucc 4719530618, .ofNat 3307705118, .negSucc 1112073574, .negSucc 1290541643, .ofNat 3227167902, .negSucc 4218734247, .ofNat 4164361690, .negSucc 3327167472, .ofNat 2155842941, .negSucc 1064660271, .ofNat 291084834, .ofNat 123660294, .negSucc 265055692, .ofNat 254593247, .negSucc 188835081, .ofNat 120970450, .negSucc 70015246, .ofNat 37269397, .negSucc 18247794, .ofNat 8124579, .negSucc 3233269, .ofNat 1128153, .negSucc 338170, .ofNat 85119, .negSucc 17483, .ofNat 2816, .negSucc 333, .ofNat 26, .negSucc 0]
noncomputable def poly6_49_s42 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 31, .ofNat 502, .negSucc 5138, .ofNat 38559, .negSucc 225821, .ofNat 1073476, .negSucc 4252556, .ofNat 14303025, .negSucc 41398665, .ofNat 104131651, .negSucc 229200246, .ofNat 443384721, .negSucc 755218279, .ofNat 1131273135, .negSucc 1481983261, .ofNat 1675418200, .negSucc 1585743473, .ofNat 1158627778, .negSucc 455725843, .negSucc 355356539, .ofNat 1067463445, .negSucc 1520843365, .ofNat 1661070044, .negSucc 1539621560, .ofNat 1267195543, .negSucc 955206238, .ofNat 677802005, .negSucc 464587916, .ofNat 313954006, .negSucc 211030990, .ofNat 140211173, .negSucc 90332332, .ofNat 54952501, .negSucc 30627189, .ofNat 15097660, .negSucc 6254042, .ofNat 1949077, .negSucc 273204, .negSucc 162184, .ofNat 162413, .negSucc 83896, .ofNat 30885, .negSucc 8523, .ofNat 1745, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s43 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 31, .ofNat 503, .negSucc 5171, .ofNat 39091, .negSucc 231399, .ofNat 1116203, .negSucc 4507191, .ofNat 15530786, .negSucc 46315871, .ofNat 120796231, .negSucc 277637032, .ofNat 565311874, .negSucc 1022873653, .ofNat 1645983662, .negSucc 2350993511, .ofNat 2963110100, .negSucc 3254058885, .ofNat 3030635443, .negSucc 2236966162, .ofNat 1008891176, .ofNat 363773465, .negSucc 1555196101, .ofNat 2334933062, .negSucc 2637935799, .ofNat 2544652627, .negSucc 2203715818, .ofNat 1756209956, .negSucc 1299486708, .ofNat 888807334, .negSucc 552799169, .ofNat 303750659, .negSucc 140146371, .ofNat 48098490, .negSucc 6310196, .negSucc 6730882, .ofNat 7232055, .negSucc 4425051, .ofNat 2023575, .negSucc 731740, .ofNat 211004, .negSucc 47843, .ofNat 8250, .negSucc 1017, .ofNat 80, .negSucc 2]
noncomputable def poly6_49_s44 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 30, .ofNat 469, .negSucc 4606, .ofNat 32981, .negSucc 183094, .ofNat 818841, .negSucc 3024797, .ofNat 9385880, .negSucc 24734990, .ofNat 55703561, .negSucc 107333889, .ofNat 176058728, .negSucc 241946016, .ofNat 267460494, .negSucc 210131707, .ofNat 48379559, .ofNat 193351081, .negSucc 440563993, .ofNat 596312046, .negSucc 588587102, .ofNat 408726045, .negSucc 116209577, .negSucc 192074837, .ofNat 427401523, .negSucc 543088297, .ofNat 542128784, .negSucc 461667894, .ofNat 348373634, .negSucc 238837662, .ofNat 151849915, .negSucc 91070264, .ofNat 52120728, .negSucc 28650220, .ofNat 15258831, .negSucc 8047919, .ofNat 4342701, .negSucc 2427894, .ofNat 1357260, .negSucc 710833, .ofNat 328588, .negSucc 128418, .ofNat 41060, .negSucc 10398, .ofNat 2002, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly6_49_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 65, .ofNat 1068, .negSucc 11281, .ofNat 87396, .negSucc 528761, .ofNat 2598596, .negSucc 10652064, .ofNat 37111137, .negSucc 111403026, .ofNat 291057614, .negSucc 666645169, .ofNat 1345081537, .negSucc 2396871946, .ofNat 3771959141, .negSucc 5223958060, .ofNat 6309691097, .negSucc 6514625317, .ofNat 5482210247, .negSucc 3235112241, .ofNat 243757591, .ofNat 2730308155, .negSucc 4948117080, .ofNat 5990046690, .negSucc 5874818605, .ofNat 4960888368, .negSucc 3723030607, .ofNat 2546578028, .negSucc 1631942381, .ofNat 1012193927, .negSucc 627244112, .ofNat 395014620, .negSucc 250760393, .ofNat 156104620, .negSucc 92284601, .ofNat 50420234, .negSucc 24942199, .ofNat 10997070, .negSucc 4264159, .ofNat 1435404, .negSucc 413438, .ofNat 100046, .negSucc 19825, .ofNat 3095, .negSucc 356, .ofNat 27, .negSucc 0]
noncomputable def poly6_49_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 64, .ofNat 1034, .negSucc 10716, .ofNat 81286, .negSucc 480456, .ofNat 2301234, .negSucc 9169670, .ofNat 30966233, .negSucc 89822206, .ofNat 225965849, .negSucc 496350722, .ofNat 955889187, .negSucc 1616273690, .ofNat 2394874237, .negSucc 3088293865, .ofNat 3410800902, .negSucc 3108492121, .ofNat 2103923920, .negSucc 583882579, .negSucc 1041510861, .ofNat 2304801318, .negSucc 2884745892, .ofNat 2732268020, .negSucc 2054650639, .ofNat 1183581443, .negSucc 415411743, .negSucc 90226894, .ofNat 320489069, .negSucc 353559292, .ofNat 288428462, .negSucc 199147723, .ofNat 122974105, .negSucc 69951162, .ofNat 37204141, .negSucc 18611366, .ofNat 8800124, .negSucc 3976645, .ofNat 1743277, .negSucc 743709, .ofNat 301385, .negSucc 110650, .ofNat 34871, .negSucc 8954, .ofNat 1775, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly6_49_s47 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 99, .ofNat 1633, .negSucc 17391, .ofNat 135701, .negSucc 826123, .ofNat 4080989, .negSucc 16796936, .ofNat 58691459, .negSucc 176489775, .ofNat 461315353, .negSucc 1055629843, .ofNat 2124736479, .negSucc 3770431823, .ofNat 5896615654, .negSucc 8093869766, .ofNat 9651384403, .negSucc 9772756667, .ofNat 7950255037, .negSucc 4308565119, .negSucc 314239994, .ofNat 4653800350, .negSucc 7549357480, .ofNat 8425147193, .negSucc 7461045660, .ofNat 5392303347, .negSucc 3099622012, .ofNat 1238754633, .negSucc 78836495, .negSucc 440396357, .ofNat 539728639, .negSucc 443803729, .ofNat 301904941, .negSucc 182105481, .ofNat 100450393, .negSucc 51120123, .ofNat 23820994, .negSucc 9982819, .ofNat 3678045, .negSucc 1162602, .ofNat 307058, .negSucc 65679, .ofNat 10914, .negSucc 1321, .ofNat 104, .negSucc 3]

noncomputable def poly6_49 : ℕ → List ℤ
  | 0 => poly6_49_s0
  | 1 => poly6_49_s1
  | 2 => poly6_49_s2
  | 3 => poly6_49_s3
  | 4 => poly6_49_s4
  | 5 => poly6_49_s5
  | 6 => poly6_49_s6
  | 7 => poly6_49_s7
  | 8 => poly6_49_s8
  | 9 => poly6_49_s9
  | 10 => poly6_49_s10
  | 11 => poly6_49_s11
  | 12 => poly6_49_s12
  | 13 => poly6_49_s13
  | 14 => poly6_49_s14
  | 15 => poly6_49_s15
  | 16 => poly6_49_s16
  | 17 => poly6_49_s17
  | 18 => poly6_49_s18
  | 19 => poly6_49_s19
  | 20 => poly6_49_s20
  | 21 => poly6_49_s21
  | 22 => poly6_49_s22
  | 23 => poly6_49_s23
  | 24 => poly6_49_s24
  | 25 => poly6_49_s25
  | 26 => poly6_49_s26
  | 27 => poly6_49_s27
  | 28 => poly6_49_s28
  | 29 => poly6_49_s29
  | 30 => poly6_49_s30
  | 31 => poly6_49_s31
  | 32 => poly6_49_s32
  | 33 => poly6_49_s33
  | 34 => poly6_49_s34
  | 35 => poly6_49_s35
  | 36 => poly6_49_s36
  | 37 => poly6_49_s37
  | 38 => poly6_49_s38
  | 39 => poly6_49_s39
  | 40 => poly6_49_s40
  | 41 => poly6_49_s41
  | 42 => poly6_49_s42
  | 43 => poly6_49_s43
  | 44 => poly6_49_s44
  | 45 => poly6_49_s45
  | 46 => poly6_49_s46
  | 47 => poly6_49_s47
  | 48 => []
  | 49 => polyD6_49
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_49 : OrbitCert where
  a := 6
  b := 49
  k := 0
  n := 48
  node := node6_49
  win := winIdx6_49
  lose := loseIdx6_49
  dist := dist6_49
  poly := poly6_49
  polyD := polyD6_49

theorem orbit6_49_graph : orbit6_49.checkGraph = true := by
  decide +kernel

theorem orbit6_49_harmonic_part1 :
    (List.range' 0 20).all orbit6_49.harmonicAt = true := by
  decide +kernel

theorem orbit6_49_harmonic_part2 :
    (List.range' 20 20).all orbit6_49.harmonicAt = true := by
  decide +kernel

theorem orbit6_49_harmonic_part3 :
    (List.range' 40 8).all orbit6_49.harmonicAt = true := by
  decide +kernel

theorem orbit6_49_harmonic : ∀ i < orbit6_49.n, orbit6_49.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_49.n = 48 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48)) with h | h | h
  · exact range'_all_apply orbit6_49_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit6_49_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit6_49_harmonic_part3 (by omega) (by omega)

theorem orbit6_49_excess :
    zpolyEq (orbit6_49.excessPoly 7 12 2)
      (zpolyShift 9 (zpolyMulOneSub2W polyR6_49)) = true := by
  decide +kernel

theorem polyR6_49_bern : bernCert polyR6_49 bernR6_49 = true := by
  decide +kernel

theorem polyD6_49_bern : bernCert polyD6_49 bernD6_49 = true := by
  decide +kernel

theorem polyR6_49_quarter : homogQuarter polyR6_49 = (35911575418570851636, 38) := by
  decide +kernel

theorem polyD6_49_quarter : homogQuarter polyD6_49 = (49067845596656051789110396, 49) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/49} ⊆ S_{6/49}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_49 :
    CoarseGrid 49 ⊆ ReachableOneSubL ((6 : ℝ) / 49) := by
  have hmem : (6, 49) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 49) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/49`. -/
theorem no_schweinsberg_6_49 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 49) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 49)
    (by omega) (by omega) coarseGrid_subset_6_49

theorem fortune_6_49_mem :
    ((8 : ℝ) / 49) ∈ Set.Ioo ((6 : ℝ) / 49) (1 - ((6 : ℝ) / 49)) := by
  constructor <;> norm_num

theorem stake_6_49_lt_boldStake :
    ((5 : ℝ) / 49) < boldStake ((6 : ℝ) / 49) ((8 : ℝ) / 49) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_49 :
    IsValidStake ((6 : ℝ) / 49) ((8 : ℝ) / 49) ((5 : ℝ) / 49) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_49 w :=
  zpolyEval_pos_of_bernCert polyR6_49_bern hw

lemma polyD6_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_49 w :=
  zpolyEval_pos_of_bernCert polyD6_49_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/49` at
`(8/49, 5/49)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_49_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 49) w Q) :
    bellmanExcess w Q ((8 : ℝ) / 49) ((5 : ℝ) / 49) =
      w ^ 9 * (1 - 2 * w) * zpolyEval polyR6_49 w / zpolyEval polyD6_49 w :=
  orbit6_49.excess_eq orbit6_49_graph orbit6_49_harmonic
    (ix := 7) (ip := 12) (im := 2) (by decide) (by decide) (by decide)
    orbit6_49_excess
    (by rw [show orbit6_49.a = 6 from rfl, show orbit6_49.b = 49 from rfl]; norm_num)
    (by rw [show orbit6_49.node 7 = 8 from rfl, show orbit6_49.M = 49 from rfl]; norm_num)
    (by rw [show orbit6_49.node 12 = 13 from rfl, show orbit6_49.M = 49 from rfl]; norm_num)
    (by rw [show orbit6_49.node 2 = 3 from rfl, show orbit6_49.M = 49 from rfl]; norm_num)
    hw (polyD6_49_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_49_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 49) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((8 : ℝ) / 49) ((5 : ℝ) / 49) =
      789265393814743992 / 134801773617186955464589 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_49_eq_rat hw hQ, zpolyEval_quarter polyR6_49_quarter,
    zpolyEval_quarter polyD6_49_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `5/49` strictly beats bold play at `8/49`. -/
theorem bellmanExcess_6_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 49) w Q) :
    0 < bellmanExcess w Q ((8 : ℝ) / 49) ((5 : ℝ) / 49) := by
  rw [bellmanExcess_6_49_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_49_pos hw
  have hD_pos := polyD6_49_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/49) w` has strictly positive
one-step Bellman excess at `(8/49, 5/49)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_49_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 49) w) ((8 : ℝ) / 49) ((5 : ℝ) / 49) :=
  bellmanExcess_6_49_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/49` (used in `Sturm50`). -/
theorem witness_6_49 :
    ∃ x s : ℝ, x ∈ DyadicOver 49 ∧ s ∈ DyadicOver 49 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 49) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 49) w) x s :=
  ⟨((8 : ℝ) / 49), ((5 : ℝ) / 49),
    ⟨0, 8, by push_cast; norm_num⟩,
    ⟨0, 5, by push_cast; norm_num⟩,
    by norm_num, stake_6_49_lt_boldStake, fun _ hw => boldValue_6_49_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/49` (used in `Sturm50`). -/
theorem valid_witness_6_49 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 49) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 49) w) x s :=
  ⟨((8 : ℝ) / 49), ⟨by norm_num, by norm_num⟩, ((5 : ℝ) / 49), isValidStake_6_49,
    fun _ hw => boldValue_6_49_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

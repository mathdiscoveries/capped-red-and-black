module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 6/47`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 17/94` and stake `s = 11/94` (bold stake `6/47`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 54 states `node i / 94`
(`94 = 2^1 · 47`). Each state's bold value is `poly i / D` with `D` of degree
46; the excess numerator is `w^8 (1 - 2w) R(w)` with `R` of degree 38. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node6_47 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 17
  | 10 => 18
  | 11 => 20
  | 12 => 22
  | 13 => 24
  | 14 => 26
  | 15 => 28
  | 16 => 29
  | 17 => 30
  | 18 => 32
  | 19 => 34
  | 20 => 36
  | 21 => 38
  | 22 => 40
  | 23 => 41
  | 24 => 42
  | 25 => 44
  | 26 => 46
  | 27 => 48
  | 28 => 50
  | 29 => 52
  | 30 => 53
  | 31 => 54
  | 32 => 56
  | 33 => 58
  | 34 => 60
  | 35 => 62
  | 36 => 64
  | 37 => 65
  | 38 => 66
  | 39 => 68
  | 40 => 70
  | 41 => 72
  | 42 => 74
  | 43 => 76
  | 44 => 77
  | 45 => 78
  | 46 => 80
  | 47 => 82
  | 48 => 84
  | 49 => 86
  | 50 => 88
  | 51 => 89
  | 52 => 90
  | 53 => 92
  | 54 => 0
  | 55 => 94
  | _ => 0

noncomputable def winIdx6_47 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 8
  | 5 => 11
  | 6 => 13
  | 7 => 14
  | 8 => 15
  | 9 => 16
  | 10 => 17
  | 11 => 18
  | 12 => 19
  | 13 => 20
  | 14 => 21
  | 15 => 22
  | 16 => 23
  | 17 => 24
  | 18 => 25
  | 19 => 26
  | 20 => 27
  | 21 => 28
  | 22 => 29
  | 23 => 30
  | 24 => 31
  | 25 => 32
  | 26 => 33
  | 27 => 34
  | 28 => 35
  | 29 => 36
  | 30 => 37
  | 31 => 38
  | 32 => 39
  | 33 => 40
  | 34 => 41
  | 35 => 42
  | 36 => 43
  | 37 => 44
  | 38 => 45
  | 39 => 46
  | 40 => 47
  | 41 => 48
  | 42 => 49
  | 43 => 50
  | 44 => 51
  | 45 => 52
  | 46 => 53
  | 47 => 55
  | 48 => 55
  | 49 => 55
  | 50 => 55
  | 51 => 55
  | 52 => 55
  | 53 => 55
  | _ => 54

noncomputable def loseIdx6_47 : ℕ → ℕ
  | 0 => 54
  | 1 => 54
  | 2 => 54
  | 3 => 54
  | 4 => 54
  | 5 => 54
  | 6 => 54
  | 7 => 0
  | 8 => 1
  | 9 => 2
  | 10 => 3
  | 11 => 4
  | 12 => 5
  | 13 => 6
  | 14 => 7
  | 15 => 8
  | 16 => 9
  | 17 => 10
  | 18 => 11
  | 19 => 12
  | 20 => 13
  | 21 => 14
  | 22 => 15
  | 23 => 16
  | 24 => 17
  | 25 => 18
  | 26 => 19
  | 27 => 20
  | 28 => 21
  | 29 => 22
  | 30 => 23
  | 31 => 24
  | 32 => 25
  | 33 => 26
  | 34 => 27
  | 35 => 28
  | 36 => 29
  | 37 => 30
  | 38 => 31
  | 39 => 32
  | 40 => 33
  | 41 => 34
  | 42 => 35
  | 43 => 36
  | 44 => 37
  | 45 => 38
  | 46 => 39
  | 47 => 40
  | 48 => 42
  | 49 => 45
  | 50 => 47
  | 51 => 48
  | 52 => 49
  | 53 => 52
  | _ => 54

noncomputable def dist6_47 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 3
  | 15 => 3
  | 16 => 3
  | 17 => 3
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 4
  | 22 => 4
  | 23 => 4
  | 24 => 4
  | 25 => 4
  | 26 => 4
  | 27 => 4
  | 28 => 4
  | 29 => 4
  | 30 => 4
  | 31 => 4
  | 32 => 4
  | 33 => 3
  | 34 => 3
  | 35 => 3
  | 36 => 3
  | 37 => 3
  | 38 => 3
  | 39 => 3
  | 40 => 2
  | 41 => 2
  | 42 => 2
  | 43 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 1
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | _ => 0

/-- Common denominator `D` (degree 46) of every orbit value. -/
noncomputable def polyD6_47 : List ℤ := [.ofNat 1, .negSucc 30, .ofNat 471, .negSucc 4667, .ofNat 33891, .negSucc 191930, .ofNat 881545, .negSucc 3371012, .ofNat 10932036, .negSucc 30466902, .ofNat 73666675, .negSucc 155542750, .ofNat 287870976, .negSucc 467392582, .ofNat 663777533, .negSucc 817149885, .ofNat 853743936, .negSucc 718150576, .ofNat 406780407, .ofNat 18973188, .negSucc 451980273, .ofNat 782917626, .negSucc 944030179, .ofNat 929722137, .negSucc 786629320, .ofNat 584139543, .negSucc 384206426, .ofNat 224200271, .negSucc 115439352, .ofNat 51599007, .negSucc 19199068, .ofNat 5139070, .negSucc 53664, .negSucc 1393489, .ofNat 1626040, .negSucc 1483297, .ofNat 1187209, .negSucc 827449, .ofNat 492024, .negSucc 245336, .ofNat 100956, .negSucc 33648, .ofNat 8855, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 38). -/
noncomputable def polyR6_47 : List ℤ := [.ofNat 1, .negSucc 27, .ofNat 381, .negSucc 3351, .ofNat 21403, .negSucc 105540, .ofNat 417558, .negSucc 1359178, .ofNat 3702512, .negSucc 8536814, .ofNat 16771858, .negSucc 28136404, .ofNat 40155135, .negSucc 48095380, .ofNat 46639516, .negSucc 32811123, .ofNat 8331797, .ofNat 20472502, .negSucc 45456606, .ofNat 60372050, .negSucc 63196445, .ofNat 56018129, .negSucc 43166790, .ofNat 29062779, .negSucc 16842721, .ofNat 7980345, .negSucc 2582437, .negSucc 55478, .ofNat 917275, .negSucc 890542, .ofNat 581348, .negSucc 295035, .ofNat 120180, .negSucc 39251, .ofNat 10086, .negSucc 1965, .ofNat 273, .negSucc 23, .ofNat 1]

noncomputable def bernR6_47 : List ℕ := [76677, 3773192, 91288116, 1447202064, 16902248160, 155010083200, 1161750006528, 7311171459584, 39394234677760, 184387789566464, 758006718301184, 2760342499166208, 8963932283682816, 26094379069448192, 68370967873323008, 161741731671146496, 346255696270131200, 671878229855961088, 1182837318752927744, 1890042188974260224, 2740710196431028224, 3604122835959676928, 4292836369438343168, 4622891306211868672, 4490111145775988736, 3921270064082321408, 3067139980196315136, 2138381538960605184, 1320986874507952128, 717754716485844992, 339881109540044800, 138643994593722368, 47992892278439936, 13819546901151744, 3220246219456512, 583290918535168, 77034533421056, 6597069766656, 274877906944]

noncomputable def bernD6_47 : List ℕ := [73959999, 3402159954, 78877863884, 1225200441256, 14304690562640, 133575576579424, 1036812592699264, 6866271641830272, 39526361760262144, 200549653948023808, 906436793646232576, 3679915730139705344, 13507729264768483328, 45067371212365185024, 137253588870114623488, 382873996139438211072, 980968093686440460288, 2313511437652734115840, 5030921792650289086464, 10100466709128566800384, 18739145471816234958848, 32145620938946951249920, 51000014004938147364864, 74830505513134782939136, 101509154187180339363840, 127228381137332152041472, 147205239617794567307264, 157036479052498432163840, 154224961209739880955904, 139179083802701601964032, 115154285360553293512704, 87117680913011928203264, 60071535008422614269952, 37612187510526837784576, 21288349843298738765824, 10834096064906343219200, 4926068083276279447552, 1985608297777501044736, 702792698246618677248, 215831297441696579584, 56638622412625149952, 12446684931680108544, 2227817266060197888, 311909458567495680, 32035370786881536, 2146246697418752, 70368744177664]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly6_47_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 51, .ofNat 662, .negSucc 5489, .ofNat 33300, .negSucc 157289, .ofNat 601579, .negSucc 1912823, .ofNat 5152381, .negSucc 11920679, .ofNat 23936459, .negSucc 42040015, .ofNat 64948465, .negSucc 88593068, .ofNat 106881355, .negSucc 113961317, .ofNat 106941726, .negSucc 87458884, .ofNat 61059393, .negSucc 34729615, .ofNat 14024394, .negSucc 1333680, .negSucc 4071445, .ofNat 4695425, .negSucc 3224589, .ofNat 1515191, .negSucc 377693, .negSucc 117580, .ofNat 210214, .negSucc 148126, .ofNat 72331, .negSucc 26643, .ofNat 7484, .negSucc 1568, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 51, .ofNat 662, .negSucc 5489, .ofNat 33300, .negSucc 157289, .ofNat 601579, .negSucc 1912823, .ofNat 5152381, .negSucc 11920679, .ofNat 23936459, .negSucc 42040015, .ofNat 64948465, .negSucc 88593068, .ofNat 106881355, .negSucc 113961317, .ofNat 106941726, .negSucc 87458884, .ofNat 61059393, .negSucc 34729615, .ofNat 14024394, .negSucc 1333680, .negSucc 4071445, .ofNat 4695425, .negSucc 3224589, .ofNat 1515191, .negSucc 377693, .negSucc 117580, .ofNat 210214, .negSucc 148126, .ofNat 72331, .negSucc 26643, .ofNat 7484, .negSucc 1568, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 76, .ofNat 962, .negSucc 7773, .ofNat 45553, .negSucc 205634, .ofNat 741390, .negSucc 2182505, .ofNat 5310501, .negSucc 10713691, .ofNat 17760283, .negSucc 23400607, .ofNat 21960333, .negSucc 7125394, .negSucc 24071878, .ofNat 67597847, .negSucc 112243398, .ofNat 144106718, .negSucc 153347469, .ofNat 138842063, .negSucc 107879526, .ofNat 71652843, .negSucc 39863261, .ofNat 17519603, .negSucc 4865315, .negSucc 659926, .ofNat 2177864, .negSucc 2016022, .ofNat 1418510, .negSucc 863513, .ofNat 466132, .negSucc 220202, .ofNat 88634, .negSucc 29486, .ofNat 7840, .negSucc 1596, .ofNat 234, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 306, .negSucc 2439, .ofNat 14233, .negSucc 64664, .ofNat 237880, .negSucc 727034, .ofNat 1878927, .negSucc 4154790, .ofNat 7916521, .negSucc 13028672, .ofNat 18458111, .negSucc 22230066, .ofNat 22037361, .negSucc 16391356, .ofNat 5680446, .ofNat 7649077, .negSucc 20069799, .ofNat 28549399, .negSucc 31728095, .ofNat 30068170, .negSucc 25152098, .ofNat 18794797, .negSucc 12480172, .ofNat 7179879, .negSucc 3361678, .ofNat 1053601, .ofNat 40073, .negSucc 362357, .ofNat 323002, .negSucc 191086, .ofNat 86095, .negSucc 30361, .ofNat 8314, .negSucc 1712, .ofNat 250, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 51, .ofNat 662, .negSucc 5489, .ofNat 33300, .negSucc 157289, .ofNat 601579, .negSucc 1912823, .ofNat 5152381, .negSucc 11920679, .ofNat 23936459, .negSucc 42040015, .ofNat 64948465, .negSucc 88593068, .ofNat 106881355, .negSucc 113961317, .ofNat 106941726, .negSucc 87458884, .ofNat 61059393, .negSucc 34729615, .ofNat 14024394, .negSucc 1333680, .negSucc 4071445, .ofNat 4695425, .negSucc 3224589, .ofNat 1515191, .negSucc 377693, .negSucc 117580, .ofNat 210214, .negSucc 148126, .ofNat 72331, .negSucc 26643, .ofNat 7484, .negSucc 1568, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 76, .ofNat 962, .negSucc 7773, .ofNat 45553, .negSucc 205634, .ofNat 741390, .negSucc 2182505, .ofNat 5310501, .negSucc 10713691, .ofNat 17760283, .negSucc 23400607, .ofNat 21960333, .negSucc 7125394, .negSucc 24071878, .ofNat 67597847, .negSucc 112243398, .ofNat 144106718, .negSucc 153347469, .ofNat 138842063, .negSucc 107879526, .ofNat 71652843, .negSucc 39863261, .ofNat 17519603, .negSucc 4865315, .negSucc 659926, .ofNat 2177864, .negSucc 2016022, .ofNat 1418510, .negSucc 863513, .ofNat 466132, .negSucc 220202, .ofNat 88634, .negSucc 29486, .ofNat 7840, .negSucc 1596, .ofNat 234, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 306, .negSucc 2439, .ofNat 14233, .negSucc 64664, .ofNat 237880, .negSucc 727034, .ofNat 1878927, .negSucc 4154790, .ofNat 7916521, .negSucc 13028672, .ofNat 18458111, .negSucc 22230066, .ofNat 22037361, .negSucc 16391356, .ofNat 5680446, .ofNat 7649077, .negSucc 20069799, .ofNat 28549399, .negSucc 31728095, .ofNat 30068170, .negSucc 25152098, .ofNat 18794797, .negSucc 12480172, .ofNat 7179879, .negSucc 3361678, .ofNat 1053601, .ofNat 40073, .negSucc 362357, .ofNat 323002, .negSucc 191086, .ofNat 86095, .negSucc 30361, .ofNat 8314, .negSucc 1712, .ofNat 250, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 279, .negSucc 2083, .ofNat 11183, .negSucc 45597, .ofNat 145255, .negSucc 363334, .ofNat 693113, .negSucc 881035, .ofNat 148315, .ofNat 3004024, .negSucc 10606460, .ofNat 24433744, .negSucc 44772472, .ofNat 69354601, .negSucc 93245708, .ofNat 110130387, .negSucc 114675623, .ofNat 104905232, .negSucc 83292074, .ofNat 55842228, .negSucc 29572005, .ofNat 9742993, .ofNat 1697115, .negSucc 5888006, .ofNat 5587671, .negSucc 3549914, .ofNat 1567125, .negSucc 337808, .negSucc 165515, .ofNat 241784, .negSucc 164022, .ofNat 78907, .negSucc 28891, .ofNat 8096, .negSucc 1691, .ofNat 249, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 51, .ofNat 662, .negSucc 5489, .ofNat 33300, .negSucc 157289, .ofNat 601579, .negSucc 1912823, .ofNat 5152381, .negSucc 11920679, .ofNat 23936459, .negSucc 42040015, .ofNat 64948465, .negSucc 88593068, .ofNat 106881355, .negSucc 113961317, .ofNat 106941726, .negSucc 87458884, .ofNat 61059393, .negSucc 34729615, .ofNat 14024394, .negSucc 1333680, .negSucc 4071445, .ofNat 4695425, .negSucc 3224589, .ofNat 1515191, .negSucc 377693, .negSucc 117580, .ofNat 210214, .negSucc 148126, .ofNat 72331, .negSucc 26643, .ofNat 7484, .negSucc 1568, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 51, .ofNat 664, .negSucc 5541, .ofNat 33954, .negSucc 162571, .ofNat 632238, .negSucc 2048328, .ofNat 5622892, .negSucc 13221184, .ofNat 26779375, .negSucc 46741130, .ofNat 69826253, .negSucc 87557754, .ofNat 87610347, .negSucc 58982633, .negSucc 871259, .ofNat 81501546, .negSucc 161683927, .ofNat 218353729, .negSucc 237159948, .ofNat 218118379, .negSucc 173440210, .ofNat 120036280, .negSucc 71936289, .ofNat 36441630, .negSucc 14463415, .ofNat 3144208, .ofNat 1408982, .negSucc 2450000, .ofNat 2067198, .negSucc 1345376, .ofNat 730669, .negSucc 335663, .ofNat 129260, .negSucc 40882, .ofNat 10310, .negSucc 1986, .ofNat 274, .negSucc 23, .ofNat 1]
noncomputable def poly6_47_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 49, .ofNat 608, .negSucc 4777, .ofNat 27200, .negSucc 119161, .ofNat 416480, .negSucc 1187279, .ofNat 2795566, .negSucc 5459306, .ofNat 8788332, .negSucc 11384364, .ofNat 11048028, .negSucc 5931370, .negSucc 3837547, .ofNat 15324801, .negSucc 23810232, .ofNat 25318498, .negSucc 18932348, .ofNat 7208016, .ofNat 5463129, .negSucc 15182949, .ofNat 20025591, .negSucc 20137237, .ofNat 16949016, .negSucc 12254041, .ofNat 7570906, .negSucc 3849617, .ofNat 1434184, .negSucc 196529, .negSucc 237774, .ofNat 265790, .negSucc 167685, .ofNat 77528, .negSucc 27631, .ofNat 7604, .negSucc 1575, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 76, .ofNat 962, .negSucc 7773, .ofNat 45553, .negSucc 205634, .ofNat 741390, .negSucc 2182505, .ofNat 5310501, .negSucc 10713691, .ofNat 17760283, .negSucc 23400607, .ofNat 21960333, .negSucc 7125394, .negSucc 24071878, .ofNat 67597847, .negSucc 112243398, .ofNat 144106718, .negSucc 153347469, .ofNat 138842063, .negSucc 107879526, .ofNat 71652843, .negSucc 39863261, .ofNat 17519603, .negSucc 4865315, .negSucc 659926, .ofNat 2177864, .negSucc 2016022, .ofNat 1418510, .negSucc 863513, .ofNat 466132, .negSucc 220202, .ofNat 88634, .negSucc 29486, .ofNat 7840, .negSucc 1596, .ofNat 234, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 333, .negSucc 2795, .ofNat 17281, .negSucc 83673, .ofNat 329693, .negSucc 1083413, .ofNat 3016930, .negSucc 7187466, .ofNat 14708063, .negSucc 25795936, .ofNat 38339469, .negSucc 46869576, .ofNat 43342919, .negSucc 20553915, .negSucc 22943062, .ofNat 79532915, .negSucc 133965050, .ofNat 169734530, .negSucc 176882453, .ofNat 156322113, .negSucc 118219941, .ofNat 76089384, .negSucc 40661319, .ofNat 16781578, .negSucc 3921857, .negSucc 1271071, .ofNat 2422510, .negSucc 2047569, .ofNat 1381838, .negSucc 831287, .ofNat 453487, .negSucc 219206, .ofNat 90584, .negSucc 30855, .ofNat 8347, .negSucc 1713, .ofNat 250, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 306, .negSucc 2439, .ofNat 14233, .negSucc 64664, .ofNat 237880, .negSucc 727034, .ofNat 1878927, .negSucc 4154790, .ofNat 7916521, .negSucc 13028672, .ofNat 18458111, .negSucc 22230066, .ofNat 22037361, .negSucc 16391356, .ofNat 5680446, .ofNat 7649077, .negSucc 20069799, .ofNat 28549399, .negSucc 31728095, .ofNat 30068170, .negSucc 25152098, .ofNat 18794797, .negSucc 12480172, .ofNat 7179879, .negSucc 3361678, .ofNat 1053601, .ofNat 40073, .negSucc 362357, .ofNat 323002, .negSucc 191086, .ofNat 86095, .negSucc 30361, .ofNat 8314, .negSucc 1712, .ofNat 250, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 23, .ofNat 279, .negSucc 2085, .ofNat 11237, .negSucc 46311, .ofNat 151407, .negSucc 402124, .ofNat 883703, .negSucc 1639904, .ofNat 2662718, .negSucc 4061180, .ofNat 6466600, .negSucc 11423394, .ofNat 21204002, .negSucc 37633879, .ofNat 60295825, .negSucc 85344036, .ofNat 106167049, .negSucc 115997811, .ofNat 111108536, .negSucc 92676049, .ofNat 66217003, .negSucc 39011016, .ofNat 17055190, .negSucc 3150241, .negSucc 3179199, .ofNat 4370100, .negSucc 3172655, .ofNat 1555076, .negSucc 425628, .negSucc 86010, .ofNat 194318, .negSucc 141550, .ofNat 70083, .negSucc 26031, .ofNat 7361, .negSucc 1552, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 51, .ofNat 660, .negSucc 5435, .ofNat 32586, .negSucc 151137, .ofNat 562789, .negSucc 1722233, .ofNat 4393512, .negSucc 9406276, .ofNat 16871254, .negSucc 24966954, .ofNat 29091326, .negSucc 22616593, .negSucc 107125, .ofNat 39580216, .negSucc 88532697, .ofNat 133383788, .negSucc 159843650, .ofNat 159670995, .negSucc 134493883, .ofNat 94455328, .negSucc 52825455, .ofNat 20053500, .negSucc 486824, .negSucc 7251679, .ofNat 7542321, .negSucc 4857361, .ofNat 2103099, .negSucc 408239, .negSucc 255463, .ofNat 331697, .negSucc 212973, .ofNat 97406, .negSucc 33894, .ofNat 9031, .negSucc 1800, .ofNat 255, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 51, .ofNat 661, .negSucc 5461, .ofNat 32915, .negSucc 153835, .ofNat 578911, .negSucc 1797140, .ofNat 4675867, .negSucc 10297288, .ofNat 19286368, .negSucc 30716937, .ofNat 41352278, .negSucc 46396863, .ofNat 42249406, .negSucc 29896905, .ofNat 16075224, .negSucc 10168179, .ofNat 18157318, .negSucc 37996387, .ofNat 60294239, .negSucc 74071153, .ofNat 73281379, .negSucc 59496089, .ofNat 39579815, .negSucc 20941234, .ofNat 7921503, .negSucc 1061180, .negSucc 1428808, .ofNat 1743886, .negSucc 1367334, .ofNat 936647, .negSucc 598976, .ofNat 350671, .negSucc 179576, .ofNat 77238, .negSucc 27016, .ofNat 7450, .negSucc 1556, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 50, .ofNat 634, .negSucc 5108, .ofNat 29946, .negSucc 135834, .ofNat 495378, .negSucc 1489824, .ofNat 3760481, .negSucc 8065268, .ofNat 14822050, .negSucc 23455676, .ofNat 31993222, .negSucc 37418154, .ofNat 36850630, .negSucc 28942626, .ofNat 14618485, .ofNat 3246695, .negSucc 20900979, .ofNat 34926893, .negSucc 43156069, .ofNat 45094545, .negSucc 41770674, .ofNat 35083031, .negSucc 26997879, .ofNat 19020928, .negSucc 12089145, .ofNat 6691940, .negSucc 2981095, .ofNat 816998, .ofNat 164656, .negSucc 419569, .ofNat 346403, .negSucc 199653, .ofNat 88825, .negSucc 31071, .ofNat 8451, .negSucc 1729, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 78, .ofNat 1016, .negSucc 8487, .ofNat 51705, .negSucc 244424, .ofNat 931980, .negSucc 2941374, .ofNat 7824904, .negSucc 17778896, .ofNat 34833344, .negSucc 59257746, .ofNat 87936808, .negSucc 114113875, .ofNat 129469655, .negSucc 127876576, .ofNat 108599274, .negSucc 76796325, .ofNat 41053141, .negSucc 9676214, .negSucc 12090517, .ofNat 22898833, .negSucc 24505186, .ofNat 20257368, .negSucc 13632186, .ofNat 7260088, .negSucc 2561916, .negSucc 123137, .ofNat 1158397, .negSucc 1191308, .ofNat 824473, .negSucc 440660, .ofNat 187609, .negSucc 63614, .ofNat 16893, .negSucc 3398, .ofNat 489, .negSucc 44, .ofNat 2]
noncomputable def poly6_47_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 330, .negSucc 2715, .ofNat 16242, .negSucc 74937, .ofNat 276366, .negSucc 832225, .ofNat 2069905, .negSucc 4263570, .ofNat 7215056, .negSucc 9771743, .ofNat 9865494, .negSucc 5708685, .negSucc 2018021, .ofNat 8531812, .negSucc 5996578, .negSucc 12136810, .ofNat 45876195, .negSucc 86615586, .ofNat 120571734, .negSucc 135867419, .ofNat 128501648, .negSucc 103442985, .ofNat 70854785, .negSucc 40601286, .ofNat 18463061, .negSucc 5476460, .negSucc 415280, .ofNat 2146317, .negSucc 2052694, .ofNat 1450736, .negSucc 876158, .ofNat 467128, .negSucc 218252, .ofNat 87265, .negSucc 28979, .ofNat 7723, .negSucc 1580, .ofNat 233, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 332, .negSucc 2770, .ofNat 16979, .negSucc 81337, .ofNat 316778, .negSucc 1029579, .ofNat 2843842, .negSucc 6760752, .ofNat 13950239, .negSucc 25099984, .ofNat 39403305, .negSucc 53716850, .ofNat 62725539, .negSucc 60658784, .ofNat 44109164, .negSucc 14422725, .negSucc 22038430, .ofNat 56268276, .negSucc 80347294, .ofNat 90345665, .negSucc 86948364, .ofNat 74015066, .negSucc 56427068, .ofNat 38454849, .negSucc 23021730, .ofNat 11595159, .negSucc 4375206, .ofNat 651170, .ofNat 725433, .negSucc 876446, .ofNat 600184, .negSucc 307543, .ofNat 124771, .negSucc 40388, .ofNat 10277, .negSucc 1985, .ofNat 274, .negSucc 23, .ofNat 1]
noncomputable def poly6_47_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 24, .ofNat 304, .negSucc 2388, .ofNat 13600, .negSucc 59578, .ofNat 208188, .negSucc 592977, .ofNat 1392293, .negSucc 2696352, .ofNat 4236867, .negSucc 5090531, .ofNat 3610891, .ofNat 2187090, .negSucc 13836202, .ofNat 31572337, .negSucc 53831248, .ofNat 77256273, .negSucc 97209046, .ofNat 108808199, .negSucc 108472319, .ofNat 95521257, .negSucc 72917299, .ofNat 46403217, .negSucc 22259808, .ofNat 4895636, .ofNat 4405922, .negSucc 7105577, .ofNat 5964930, .negSucc 3561963, .ofNat 1479305, .negSucc 258303, .negSucc 212981, .ofNat 264256, .negSucc 172846, .ofNat 81767, .negSucc 29626, .ofNat 8235, .negSucc 1708, .ofNat 250, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 53, .ofNat 714, .negSucc 6149, .ofNat 38738, .negSucc 189927, .ofNat 753379, .negSucc 2481102, .ofNat 6907915, .negSucc 16471481, .ofNat 33944315, .negSucc 60824093, .ofNat 95067801, .negSucc 129605074, .ofNat 153434408, .negSucc 155894207, .ofNat 132309975, .negSucc 87519255, .ofNat 34556960, .ofNat 11152717, .negSucc 38704874, .ofNat 45701318, .negSucc 37467380, .ofNat 22791265, .negSucc 9253695, .ofNat 668335, .ofNat 2802540, .negSucc 2964476, .ofNat 1842986, .negSucc 736034, .ofNat 102877, .ofNat 111239, .negSucc 113998, .ofNat 63278, .negSucc 24841, .ofNat 7229, .negSucc 1545, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 53, .ofNat 715, .negSucc 6177, .ofNat 39121, .negSucc 193331, .ofNat 775437, .negSucc 2591950, .ofNat 7356434, .negSucc 17968509, .ofNat 38130445, .negSucc 70717497, .ofNat 114872784, .negSucc 162964247, .ofNat 199633414, .negSucc 205065007, .ofNat 162668205, .negSucc 68279553, .negSucc 64215487, .ofNat 205189086, .negSucc 319743417, .ofNat 381442524, .negSucc 381996948, .ofNat 332062500, .negSucc 253896675, .ofNat 171031335, .negSucc 100456416, .ofNat 49843865, .negSucc 19036432, .ofNat 3479112, .ofNat 2491648, .negSucc 3580551, .ofNat 2813598, .negSucc 1725374, .ofNat 886756, .negSucc 387685, .ofNat 143126, .negSucc 43742, .ofNat 10740, .negSucc 2028, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly6_47_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 52, .ofNat 686, .negSucc 5766, .ofNat 35332, .negSucc 167812, .ofNat 641740, .negSucc 2025466, .ofNat 5364241, .negSucc 12048114, .ofNat 23076923, .negSucc 37703315, .ofNat 52165919, .negSucc 59850547, .ofNat 53830029, .negSucc 31036449, .negSucc 4543863, .ofNat 42381729, .negSucc 70029710, .ofNat 79177740, .negSucc 69296434, .ofNat 46839432, .negSucc 21124595, .negSucc 125509, .ofNat 13164949, .negSucc 18065325, .ofNat 17113912, .negSucc 13133007, .ofNat 8439428, .negSucc 4466803, .ofNat 1795370, .negSucc 378324, .negSucc 157161, .ofNat 233822, .negSucc 156388, .ofNat 74088, .negSucc 26784, .ofNat 7450, .negSucc 1557, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 81, .ofNat 1096, .negSucc 9526, .ofNat 60441, .negSucc 297751, .ofNat 1183168, .negSucc 3888399, .ofNat 10748800, .negSucc 25271903, .ofNat 50857537, .negSucc 87731721, .ofNat 129097699, .negSucc 159474816, .ofNat 158555383, .negSucc 110930092, .ofNat 16929548, .ofNat 103044920, .negSucc 215296975, .ofNat 287777973, .negSucc 304280050, .ofNat 269620423, .negSucc 204037556, .ofNat 131773473, .negSucc 71015051, .ofNat 29645007, .negSucc 6767305, .negSucc 2960928, .ofNat 5352284, .negSucc 4625841, .ofNat 3106497, .negSucc 1770306, .ofNat 873944, .negSucc 372451, .ofNat 135014, .negSucc 40725, .ofNat 9926, .negSucc 1875, .ofNat 258, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 357, .negSucc 3074, .ofNat 19371, .negSucc 95014, .ofNat 377321, .negSucc 1245592, .ofNat 3483012, .negSucc 8363914, .ofNat 17419453, .negSucc 31667273, .ofNat 50369494, .negSucc 69844091, .ofNat 83191024, .negSucc 81680683, .ofNat 57900256, .negSucc 9747663, .negSucc 56599782, .ofNat 126882379, .negSucc 183127846, .ofNat 210749564, .negSucc 204702918, .ofNat 171099069, .negSucc 123454540, .ofNat 76149417, .negSucc 38979836, .ofNat 15226975, .negSucc 3066066, .negSucc 1547264, .ofNat 2417385, .negSucc 1978671, .ofNat 1336967, .negSucc 817646, .ofNat 454441, .negSucc 222525, .ofNat 92460, .negSucc 31479, .ofNat 8480, .negSucc 1730, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 358, .negSucc 3101, .ofNat 19725, .negSucc 98010, .ofNat 395676, .negSucc 1332124, .ofNat 3808757, .negSucc 9366714, .ofNat 19983957, .negSucc 37171296, .ofNat 60348499, .negSucc 85203634, .ofNat 103413717, .negSucc 104926212, .ofNat 82537882, .negSucc 36494528, .negSucc 24007061, .ofNat 83987153, .negSucc 128966493, .ofNat 150623160, .negSucc 148744630, .ofNat 129235335, .negSucc 100373964, .ofNat 69729819, .negSucc 42681782, .ofNat 22136717, .negSucc 8790486, .ofNat 1664698, .ofNat 1127864, .negSucc 1561806, .ofNat 1114273, .negSucc 584725, .ofNat 241228, .negSucc 79064, .ofNat 20304, .negSucc 3948, .ofNat 547, .negSucc 47, .ofNat 2]
noncomputable def poly6_47_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 25, .ofNat 329, .negSucc 2691, .ofNat 15965, .negSucc 72901, .ofNat 265737, .negSucc 790696, .ofNat 1945825, .negSucc 3982180, .ofNat 6760475, .negSucc 9393154, .ofNat 10334790, .negSucc 8340690, .ofNat 4053792, .negSucc 1055059, .ofNat 5006633, .negSucc 20673431, .ofNat 48430815, .negSucc 82702886, .ofNat 113692541, .negSucc 131585090, .ofNat 130867286, .negSucc 112489835, .ofNat 82968211, .negSucc 51170570, .ofNat 24611354, .negSucc 7076619, .negSucc 1584369, .ofNat 3980792, .negSucc 3248426, .ofNat 1722401, .negSucc 552599, .negSucc 16072, .ofNat 163022, .negSucc 129866, .ofNat 66488, .negSucc 25157, .ofNat 7205, .negSucc 1534, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 55, .ofNat 768, .negSucc 6861, .ofNat 44834, .negSucc 227949, .ofNat 937103, .negSucc 3195029, .ofNat 9192938, .negSucc 22587227, .ofNat 47744104, .negSucc 87101624, .ofNat 136906010, .negSucc 183663355, .ofNat 205142328, .negSucc 178403675, .ofNat 92622633, .ofNat 40593658, .negSucc 187359525, .ofNat 304380156, .negSucc 358219520, .ofNat 339866197, .negSucc 266416592, .ofNat 170072049, .negSucc 82132651, .ofNat 21208660, .ofNat 9567395, .negSucc 17758477, .ofNat 14242669, .negSucc 7696495, .ofNat 2614216, .negSucc 41536, .negSucc 701159, .ofNat 607949, .negSucc 335221, .ofNat 138530, .negSucc 44471, .ofNat 11064, .negSucc 2077, .ofNat 279, .negSucc 23, .ofNat 1]
noncomputable def poly6_47_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 55, .ofNat 769, .negSucc 6890, .ofNat 45244, .negSucc 231708, .ofNat 962188, .negSucc 3324697, .ofNat 9732486, .negSucc 24441517, .ofNat 53103601, .negSucc 100301154, .ofNat 164876090, .negSucc 235033463, .ofNat 287382556, .negSucc 293711277, .ofNat 234814517, .negSucc 114251683, .negSucc 37972083, .ofNat 176863588, .negSucc 263589711, .ofNat 283151897, .negSucc 247631555, .ofNat 184709967, .negSucc 121119206, .ofNat 71955430, .negSucc 39935366, .ofNat 20981127, .negSucc 10053748, .ofNat 3846740, .negSucc 681046, .negSucc 469330, .ofNat 509616, .negSucc 189750, .negSucc 62891, .ofNat 142562, .negSucc 113688, .ofNat 60512, .negSucc 23726, .ofNat 6978, .negSucc 1512, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 54, .ofNat 739, .negSucc 6451, .ofNat 41075, .negSucc 202867, .ofNat 807521, .negSucc 2656679, .ofNat 7349444, .negSucc 17298420, .ofNat 34902673, .negSucc 60590634, .ofNat 90443646, .negSucc 115299446, .ofNat 123241406, .negSucc 105305234, .ofNat 61249393, .negSucc 1179382, .negSucc 58657920, .ofNat 103325415, .negSucc 125124307, .ofNat 124922395, .negSucc 109375210, .ofNat 86739710, .negSucc 63688756, .ofNat 44015585, .negSucc 28904895, .ofNat 17977066, .negSucc 10341657, .ofNat 5206232, .negSucc 2002723, .ofNat 274017, .ofNat 427064, .negSucc 532150, .ofNat 389668, .negSucc 214390, .ofNat 93112, .negSucc 32072, .ofNat 8623, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 84, .ofNat 1178, .negSucc 10621, .ofNat 69945, .negSucc 357944, .ofNat 1479298, .negSucc 5064804, .ofNat 14622155, .negSucc 36038182, .ofNat 76461338, .negSucc 140343962, .ofNat 223188790, .negSucc 306669371, .ofNat 360606067, .negSucc 354513623, .ofNat 274275780, .negSucc 133430930, .negSucc 29901375, .ofNat 169928506, .negSucc 253550694, .ofNat 272034726, .negSucc 239026907, .ofNat 179177493, .negSucc 115777606, .ofNat 63534562, .negSucc 27659580, .ofNat 6861076, .ofNat 2913505, .negSucc 5907376, .ofNat 5456203, .negSucc 3786088, .ofNat 2139078, .negSucc 1000721, .ofNat 386238, .negSucc 121233, .ofNat 30218, .negSucc 5763, .ofNat 792, .negSucc 69, .ofNat 3]
noncomputable def poly6_47_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 384, .negSucc 3430, .ofNat 22417, .negSucc 113972, .ofNat 468501, .negSucc 1596896, .ofNat 4591604, .negSucc 11266045, .ofNat 23752929, .negSucc 43145900, .ofNat 67356294, .negSucc 89481329, .ofNat 98765204, .negSucc 85371347, .ofNat 47350422, .ofNat 4780727, .negSucc 50459550, .ofNat 68869373, .negSucc 50636064, .ofNat 3562243, .ofNat 51736235, .negSucc 93269998, .ofNat 108490093, .negSucc 98148353, .ofNat 72476235, .negSucc 43837372, .ofNat 20873455, .negSucc 6608444, .negSucc 144212, .ofNat 2220340, .negSucc 2166463, .ofNat 1509248, .negSucc 888845, .ofNat 462855, .negSucc 213057, .ofNat 84765, .negSucc 28222, .ofNat 7573, .negSucc 1562, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 385, .negSucc 3459, .ofNat 22828, .negSucc 117760, .ofNat 493993, .negSucc 1730240, .ofNat 5155115, .negSucc 13240136, .ofNat 29588552, .negSucc 57882288, .ofNat 99398723, .negSucc 149706924, .ofNat 196533873, .negSucc 221368602, .ofNat 205922206, .negSucc 141262477, .ofNat 34524828, .ofNat 91602858, .negSucc 207273200, .ofNat 287238731, .negSucc 319437590, .ofNat 306529365, .negSucc 261337395, .ofNat 200171954, .negSucc 137563700, .ofNat 83613297, .negSucc 43407376, .ofNat 17635064, .negSucc 3898512, .negSucc 1636069, .ofNat 2716153, .negSucc 2061356, .ofNat 1148956, .negSucc 511379, .ofNat 185464, .negSucc 54614, .ofNat 12810, .negSucc 2307, .ofNat 300, .negSucc 24, .ofNat 1]
noncomputable def poly6_47_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 26, .ofNat 355, .negSucc 3020, .ofNat 18658, .negSucc 88890, .ofNat 338916, .negSucc 1058463, .ofNat 2746991, .negSucc 5967451, .ofNat 10849121, .negSucc 16326374, .ofNat 19662189, .negSucc 17042113, .ofNat 5477593, .ofNat 14968233, .negSucc 40401906, .ofNat 64730154, .negSucc 82656706, .ofNat 91762433, .negSucc 92324704, .ofNat 85695428, .negSucc 73126290, .ofNat 55948721, .negSucc 36352305, .ofNat 17492455, .negSucc 2544090, .negSucc 6586905, .ofNat 9927130, .negSucc 9089715, .ofNat 6278467, .negSucc 3318867, .ofNat 1185009, .negSucc 61394, .negSucc 314215, .ofNat 307236, .negSucc 188125, .ofNat 86236, .negSucc 30656, .ofNat 8409, .negSucc 1727, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 57, .ofNat 824, .negSucc 7629, .ofNat 51698, .negSucc 272837, .ofNat 1165769, .negSucc 4138336, .ofNat 12427420, .negSucc 31976245, .ofNat 71123501, .negSucc 137517421, .ofNat 231674419, .negSucc 339555250, .ofNat 429815204, .negSucc 461443158, .ofNat 401951249, .negSucc 247610524, .ofNat 32469705, .ofNat 182303940, .negSucc 334815277, .ofNat 389723789, .negSucc 350822785, .ofNat 253240748, .negSucc 142391297, .ofNat 53253621, .negSucc 354635, .negSucc 19892682, .ofNat 20009686, .negSucc 12503958, .ofNat 5193237, .negSucc 880448, .negSucc 709521, .ofNat 833187, .negSucc 512498, .ofNat 226650, .negSucc 76542, .ofNat 19839, .negSucc 3855, .ofNat 533, .negSucc 46, .ofNat 2]
noncomputable def poly6_47_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 57, .ofNat 825, .negSucc 7659, .ofNat 52137, .negSucc 277007, .ofNat 1194641, .negSucc 4293466, .ofNat 13099874, .negSucc 34389902, .ofNat 78428545, .negSucc 156400109, .ofNat 273724033, .negSucc 420623745, .ofNat 565219588, .negSucc 656308939, .ofNat 639512939, .negSucc 481984896, .ofNat 192975675, .ofNat 172799522, .negSucc 532994285, .ofNat 808084401, .negSucc 948817497, .ofNat 948149440, .negSucc 835178655, .ofNat 657914606, .negSucc 464863377, .ofNat 292468879, .negSucc 160354030, .ofNat 72727038, .negSucc 23196591, .ofNat 518133, .ofNat 6581816, .negSucc 6583900, .ofNat 4476081, .negSucc 2469568, .ofNat 1160753, .negSucc 470299, .ofNat 163142, .negSucc 47504, .ofNat 11256, .negSucc 2074, .ofNat 278, .negSucc 23, .ofNat 1]
noncomputable def poly6_47_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 56, .ofNat 794, .negSucc 7190, .ofNat 47528, .negSucc 243966, .ofNat 1010666, .negSucc 3466232, .ofNat 10016651, .negSucc 24688128, .ofNat 52315029, .negSucc 95715672, .ofNat 151223885, .negSucc 205168681, .ofNat 235257873, .negSucc 218985811, .ofNat 146115872, .negSucc 27671968, .negSucc 105583513, .ofNat 215736855, .negSucc 274331758, .ofNat 273396570, .negSucc 225511077, .ofNat 154703738, .negSucc 84687842, .ofNat 30725126, .ofNat 2325379, .negSucc 17202171, .ofNat 19905262, .negSucc 16366203, .ofNat 10903508, .negSucc 5988156, .ofNat 2600759, .negSucc 753313, .negSucc 1315, .ofNat 175820, .negSucc 137364, .ofNat 68800, .negSucc 25611, .ofNat 7259, .negSucc 1537, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 87, .ofNat 1263, .negSucc 11799, .ofNat 80568, .negSucc 427912, .ofNat 1837491, .negSucc 6545724, .ofNat 19693723, .negSucc 50675382, .ofNat 112482042, .negSucc 216473403, .ofNat 361778049, .negSucc 523498792, .ofNat 649178583, .negSucc 672543823, .ofNat 543761256, .negSucc 261290571, .negSucc 116016747, .ofNat 488270402, .negSucc 756625643, .ofNat 864092750, .negSucc 812927381, .ofNat 652835473, .negSucc 451588636, .ofNat 266323087, .negSucc 128319639, .ofNat 43273389, .negSucc 892871, .negSucc 14220589, .ofNat 15434329, .negSucc 11518427, .ofNat 7015882, .negSucc 3644972, .ofNat 1632634, .negSucc 628699, .ofNat 205958, .negSucc 56415, .ofNat 12594, .negSucc 2203, .ofNat 284, .negSucc 23, .ofNat 1]
noncomputable def poly6_47_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 412, .negSucc 3814, .ofNat 25849, .negSucc 136418, .ofNat 582887, .negSucc 2069232, .ofNat 6214518, .negSucc 15994650, .ofNat 35599856, .negSucc 68929268, .ofNat 116443021, .negSucc 171518097, .ofNat 218978790, .negSucc 238406463, .ofNat 212222130, .negSucc 134800212, .ofNat 17188369, .ofNat 115721492, .negSucc 234118226, .ofNat 313572469, .negSucc 342141175, .ofNat 322182484, .negSucc 267311894, .ofNat 196405256, .negSucc 127127722, .ofNat 71291881, .negSucc 33333356, .ofNat 11684597, .negSucc 1663014, .negSucc 1744309, .ofNat 2229593, .negSucc 1806390, .ofNat 1265768, .negSucc 809232, .ofNat 463909, .negSucc 230220, .ofNat 95717, .negSucc 32386, .ofNat 8648, .negSucc 1749, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 28, .ofNat 413, .negSucc 3844, .ofNat 26288, .negSucc 140587, .ofNat 611729, .negSucc 2223927, .ofNat 6882916, .negSucc 18381018, .ofNat 42764024, .negSucc 87232960, .ofNat 156553977, .negSucc 247226720, .ofNat 342086007, .negSucc 409985954, .ofNat 414262136, .negSucc 328726572, .ofNat 153557239, .ofNat 79115391, .negSucc 315267415, .ofNat 500192378, .negSucc 599027244, .ofNat 605897156, .negSucc 539317361, .ofNat 429781254, .negSucc 307667484, .ofNat 196024899, .negSucc 108225876, .ofNat 48562268, .negSucc 14353697, .negSucc 1099235, .ofNat 5405824, .negSucc 4737436, .ofNat 2847955, .negSucc 1337333, .ofNat 505757, .negSucc 153983, .ofNat 37063, .negSucc 6803, .ofNat 895, .negSucc 74, .ofNat 3]
noncomputable def poly6_47_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 27, .ofNat 382, .negSucc 3375, .ofNat 21679, .negSucc 107547, .ofNat 427783, .negSucc 1397102, .ofNat 3803425, .negSucc 8703973, .ofNat 16777127, .negSucc 27069030, .ofNat 35815819, .negSucc 36770058, .ofNat 24153074, .ofNat 2573750, .negSucc 35293054, .ofNat 58668461, .negSucc 56976641, .ofNat 22658186, .ofNat 38808997, .negSucc 110699999, .ofNat 172151341, .negSucc 206503655, .ofNat 207004816, .negSucc 177965591, .ofNat 131594691, .negSucc 82368830, .ofNat 41615104, .negSucc 14581965, .ofNat 713305, .ofNat 3910351, .negSucc 3785818, .ofNat 2213606, .negSucc 850742, .ofNat 128141, .ofNat 104763, .negSucc 110118, .ofNat 60989, .negSucc 23953, .ofNat 7012, .negSucc 1514, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 59, .ofNat 882, .negSucc 8453, .ofNat 59328, .negSucc 324533, .ofNat 1438553, .negSucc 5303389, .ofNat 16559553, .negSucc 44364213, .ofNat 102903667, .negSucc 207848753, .ofNat 366520148, .negSucc 563562885, .ofNat 750384570, .negSucc 850248842, .ofNat 785497253, .negSucc 518636833, .ofNat 84498680, .ofNat 410257124, .negSucc 826554959, .ofNat 1052323466, .negSucc 1048908503, .ofNat 859523538, .negSucc 578879939, .ofNat 305458322, .negSucc 103695947, .negSucc 8251417, .ofNat 47335559, .negSucc 44505105, .ofNat 27132402, .negSucc 11191160, .ofNat 1946231, .ofNat 1492810, .negSucc 1821607, .ofNat 1169821, .negSucc 550294, .ofNat 202841, .negSucc 59391, .ofNat 13675, .negSucc 2403, .ofNat 305, .negSucc 24, .ofNat 1]
noncomputable def poly6_47_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 59, .ofNat 883, .negSucc 8484, .ofNat 59797, .negSucc 329142, .ofNat 1471594, .negSucc 5487363, .ofNat 17386760, .negSucc 47447086, .ofNat 112602549, .negSucc 233945228, .ofNat 427128789, .negSucc 685800990, .ofNat 965129142, .negSucc 1178724959, .ofNat 1220606773, .negSucc 1010510691, .ofNat 542041876, .ofNat 96519922, .negSucc 747829957, .ofNat 1248537701, .negSucc 1495559106, .ofNat 1478932893, .negSucc 1267520178, .ofNat 963743780, .negSucc 657938014, .ofNat 404359676, .negSucc 221270524, .ofNat 103761914, .negSucc 37097080, .ofNat 5045920, .ofNat 6370100, .negSucc 7562847, .ofNat 5175448, .negSucc 2596427, .ofNat 955299, .negSucc 214048, .negSucc 11058, .ofNat 36734, .negSucc 19448, .ofNat 6416, .negSucc 1464, .ofNat 228, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s45 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 58, .ofNat 851, .negSucc 7984, .ofNat 54719, .negSucc 291493, .ofNat 1254609, .negSucc 4476621, .ofNat 13480852, .negSucc 34694252, .ofNat 76962894, .negSucc 147916766, .ofNat 246717193, .negSucc 356202962, .ofNat 441000966, .negSucc 457526664, .ofNat 374662513, .negSucc 194226596, .negSucc 43154737, .ofNat 273215393, .negSucc 436315094, .ofNat 501846293, .negSucc 475557780, .ofNat 389001344, .negSucc 280802763, .ofNat 181153593, .negSucc 105378962, .ofNat 55718309, .negSucc 26976699, .ofNat 11952520, .negSucc 4644381, .ofNat 1220799, .ofNat 324018, .negSucc 906360, .ofNat 957899, .negSucc 745998, .ofNat 466694, .negSucc 238702, .ofNat 99573, .negSucc 33436, .ofNat 8834, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s46 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 90, .ofNat 1351, .negSucc 13062, .ofNat 92368, .negSucc 508479, .ofNat 2265381, .negSucc 8382967, .ofNat 26237826, .negSucc 70362342, .ofNat 163142380, .negSucc 328972924, .ofNat 578583350, .negSucc 887031545, .ofNat 1179036745, .negSucc 1339819262, .ofNat 1258880947, .negSucc 890079975, .ofNat 291689963, .ofNat 384740847, .negSucc 956455525, .ofNat 1287571951, .negSucc 1338512802, .ofNat 1163897107, .negSucc 869793037, .ofNat 561278187, .negSucc 307631808, .ofNat 134467532, .negSucc 35413528, .negSucc 10273018, .ofNat 24255211, .negSucc 22882007, .ofNat 16258174, .negSucc 9570139, .ofNat 4772434, .negSucc 2015659, .ofNat 713430, .negSucc 207867, .ofNat 48576, .negSucc 8759, .ofNat 1146, .negSucc 96, .ofNat 4]
noncomputable def poly6_47_s47 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 29, .ofNat 441, .negSucc 4226, .ofNat 29664, .negSucc 162266, .ofNat 719277, .negSucc 2651706, .ofNat 8279916, .negSucc 22183151, .ofNat 51457506, .negSucc 103948243, .ofNat 183341851, .negSucc 282020292, .ofNat 375816414, .negSucc 426652997, .ofNat 396358682, .negSucc 267521982, .ofNat 59758064, .ofNat 170961770, .negSucc 353447150, .ofNat 433077907, .negSucc 396339483, .ofNat 274008492, .negSucc 122305660, .negSucc 5354835, .ofNat 79510724, .negSucc 99332707, .ofNat 82980251, .negSucc 53026230, .ofNat 25818885, .negSucc 8208541, .negSucc 134959, .ofNat 2580413, .negSucc 2409943, .ofNat 1588861, .negSucc 887791, .ofNat 445692, .negSucc 202105, .ofNat 80601, .negSucc 27147, .ofNat 7386, .negSucc 1542, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s48 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 29, .ofNat 442, .negSucc 4257, .ofNat 30133, .negSucc 166875, .ofNat 752318, .negSucc 2835681, .ofNat 9107150, .negSucc 25266374, .ofNat 61159276, .negSucc 130061649, .ofNat 244024818, .negSucc 404507732, .ofNat 591191655, .negSucc 756226752, .ofNat 832164612, .negSucc 756017381, .ofNat 500741923, .negSucc 96671914, .negSucc 372345445, .ofNat 799068437, .negSucc 1093539176, .ofNat 1212573478, .negSucc 1165284317, .ofNat 997648015, .negSucc 769176834, .ofNat 533760554, .negSucc 329402874, .ofNat 175582942, .negSucc 75396138, .ofNat 20434341, .ofNat 3143381, .negSucc 9089659, .ofNat 7625465, .negSucc 4547646, .ofNat 2166093, .negSucc 850827, .ofNat 277142, .negSucc 74228, .ofNat 16013, .negSucc 2682, .ofNat 328, .negSucc 25, .ofNat 1]
noncomputable def poly6_47_s49 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 28, .ofNat 410, .negSucc 3757, .ofNat 25055, .negSucc 129226, .ofNat 535332, .negSucc 1824909, .ofNat 5200805, .negSucc 12509428, .ofNat 25491570, .negSucc 43885603, .ofNat 62991315, .negSucc 72758622, .ofNat 60857377, .negSucc 19945956, .negSucc 44783694, .ofNat 114038601, .negSucc 162108702, .ofNat 170045047, .negSucc 135610142, .ofNat 73387138, .negSucc 5868791, .negSucc 47681936, .ofNat 77929804, .negSucc 85664564, .ofNat 77749930, .negSucc 62332284, .ofNat 45657919, .negSucc 31096001, .ofNat 19730151, .negSucc 11457831, .ofNat 5811516, .negSucc 2290270, .ofNat 395661, .ofNat 380962, .negSucc 516688, .ofNat 385243, .negSucc 213372, .ofNat 92939, .negSucc 32053, .ofNat 8622, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly6_47_s50 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 61, .ofNat 942, .negSucc 9335, .ofNat 67782, .negSucc 383861, .ofNat 1763089, .negSucc 6741996, .ofNat 21863659, .negSucc 60929970, .ofNat 147307333, .negSucc 310948500, .ofNat 575161071, .negSucc 932754726, .ofNat 1321614240, .negSucc 1619619297, .ofNat 1676755616, .negSucc 1382031241, .ofNat 734060454, .ofNat 130176894, .negSucc 976389194, .ofNat 1569442684, .negSucc 1773447570, .ofNat 1600070113, .negSucc 1182943473, .ofNat 701090368, .negSucc 299340866, .ofNat 45356839, .ofNat 66873606, .negSucc 84407474, .ofNat 59646047, .negSucc 28888356, .ofNat 8019917, .ofNat 1321883, .negSucc 3364316, .ofNat 2515507, .negSucc 1289443, .ofNat 506034, .negSucc 155773, .ofNat 37370, .negSucc 6792, .ofNat 885, .negSucc 73, .ofNat 3]
noncomputable def poly6_47_s51 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 61, .ofNat 943, .negSucc 9367, .ofNat 68282, .negSucc 388939, .ofNat 1800739, .negSucc 6959012, .ofNat 22874868, .negSucc 64840427, .ofNat 160092326, .negSucc 346763676, .ofNat 661957444, .negSucc 1115925133, .ofNat 1659476921, .negSucc 2164568293, .ofNat 2442135301, .negSucc 2306332570, .ofNat 1663539712, .negSucc 578440649, .negSucc 727653804, .ofNat 1954331509, .negSucc 2836637793, .ofNat 3235834792, .negSucc 3164487116, .ofNat 2747071876, .negSucc 2151031276, .ofNat 1527137660, .negSucc 978602781, .ofNat 556584824, .negSucc 270178149, .ofNat 100969550, .negSucc 17344624, .negSucc 13626530, .ofNat 18341165, .negSucc 13656409, .ofNat 7900949, .negSucc 3844370, .ofNat 1619994, .negSucc 596707, .ofNat 191198, .negSucc 52344, .ofNat 11866, .negSucc 2124, .ofNat 280, .negSucc 23, .ofNat 1]
noncomputable def poly6_47_s52 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 60, .ofNat 910, .negSucc 8835, .ofNat 62704, .negSucc 346212, .ofNat 1546104, .negSucc 5731254, .ofNat 17957751, .negSucc 48177136, .ofNat 111667674, .negSucc 224919924, .ofNat 394747895, .negSucc 603142520, .ofNat 797393533, .negSucc 897953219, .ofNat 828906198, .negSucc 559328280, .ofNat 130633103, .ofNat 351126938, .negSucc 757635463, .ofNat 991914907, .negSucc 1023286109, .ofNat 887908992, .negSucc 661017579, .ofNat 420545174, .negSucc 220791931, .ofNat 84118056, .negSucc 7449148, .negSucc 25154913, .ofNat 31627084, .negSucc 26048912, .ofNat 17215683, .negSucc 9495276, .ofNat 4311972, .negSucc 1497996, .ofNat 289558, .ofNat 74482, .negSucc 106591, .ofNat 60975, .negSucc 24036, .ofNat 7027, .negSucc 1515, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly6_47_s53 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 93, .ofNat 1442, .negSucc 14413, .ofNat 105431, .negSucc 600847, .ofNat 2773862, .negSucc 10648371, .ofNat 34621042, .negSucc 96601790, .ofNat 233511486, .negSucc 492130349, .ofNat 907538796, .negSucc 1465282998, .ofNat 2064313587, .negSucc 2512496638, .ofNat 2580603354, .negSucc 2106385055, .ofNat 1096741791, .ofNat 239467023, .negSucc 1560742675, .ofNat 2532467997, .negSucc 2959231196, .ofNat 2840917239, .negSucc 2335555892, .ofNat 1665702297, .negSucc 1025543532, .ofNat 529110259, .negSucc 207006557, .ofNat 33893242, .ofNat 37582929, .negSucc 52536926, .ofNat 43210931, .negSucc 28104449, .ofNat 15433289, .negSucc 7293266, .ofNat 2974764, .negSucc 1042525, .ofNat 310950, .negSucc 77769, .ofNat 15944, .negSucc 2584, .ofNat 312, .negSucc 24, .ofNat 1]

noncomputable def poly6_47 : ℕ → List ℤ
  | 0 => poly6_47_s0
  | 1 => poly6_47_s1
  | 2 => poly6_47_s2
  | 3 => poly6_47_s3
  | 4 => poly6_47_s4
  | 5 => poly6_47_s5
  | 6 => poly6_47_s6
  | 7 => poly6_47_s7
  | 8 => poly6_47_s8
  | 9 => poly6_47_s9
  | 10 => poly6_47_s10
  | 11 => poly6_47_s11
  | 12 => poly6_47_s12
  | 13 => poly6_47_s13
  | 14 => poly6_47_s14
  | 15 => poly6_47_s15
  | 16 => poly6_47_s16
  | 17 => poly6_47_s17
  | 18 => poly6_47_s18
  | 19 => poly6_47_s19
  | 20 => poly6_47_s20
  | 21 => poly6_47_s21
  | 22 => poly6_47_s22
  | 23 => poly6_47_s23
  | 24 => poly6_47_s24
  | 25 => poly6_47_s25
  | 26 => poly6_47_s26
  | 27 => poly6_47_s27
  | 28 => poly6_47_s28
  | 29 => poly6_47_s29
  | 30 => poly6_47_s30
  | 31 => poly6_47_s31
  | 32 => poly6_47_s32
  | 33 => poly6_47_s33
  | 34 => poly6_47_s34
  | 35 => poly6_47_s35
  | 36 => poly6_47_s36
  | 37 => poly6_47_s37
  | 38 => poly6_47_s38
  | 39 => poly6_47_s39
  | 40 => poly6_47_s40
  | 41 => poly6_47_s41
  | 42 => poly6_47_s42
  | 43 => poly6_47_s43
  | 44 => poly6_47_s44
  | 45 => poly6_47_s45
  | 46 => poly6_47_s46
  | 47 => poly6_47_s47
  | 48 => poly6_47_s48
  | 49 => poly6_47_s49
  | 50 => poly6_47_s50
  | 51 => poly6_47_s51
  | 52 => poly6_47_s52
  | 53 => poly6_47_s53
  | 54 => []
  | 55 => polyD6_47
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit6_47 : OrbitCert where
  a := 6
  b := 47
  k := 1
  n := 54
  node := node6_47
  win := winIdx6_47
  lose := loseIdx6_47
  dist := dist6_47
  poly := poly6_47
  polyD := polyD6_47

theorem orbit6_47_graph : orbit6_47.checkGraph = true := by
  decide +kernel

theorem orbit6_47_harmonic_part1 :
    (List.range' 0 20).all orbit6_47.harmonicAt = true := by
  decide +kernel

theorem orbit6_47_harmonic_part2 :
    (List.range' 20 20).all orbit6_47.harmonicAt = true := by
  decide +kernel

theorem orbit6_47_harmonic_part3 :
    (List.range' 40 14).all orbit6_47.harmonicAt = true := by
  decide +kernel

theorem orbit6_47_harmonic : ∀ i < orbit6_47.n, orbit6_47.harmonicAt i = true := by
  intro i hi
  have hn : orbit6_47.n = 54 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 54)) with h | h | h
  · exact range'_all_apply orbit6_47_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit6_47_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit6_47_harmonic_part3 (by omega) (by omega)

theorem orbit6_47_excess :
    zpolyEq (orbit6_47.excessPoly 9 15 3)
      (zpolyShift 8 (zpolyMulOneSub2W polyR6_47)) = true := by
  decide +kernel

theorem polyR6_47_bern : bernCert polyR6_47 bernR6_47 = true := by
  decide +kernel

theorem polyD6_47_bern : bernCert polyD6_47 bernD6_47 = true := by
  decide +kernel

theorem polyR6_47_quarter : homogQuarter polyR6_47 = (143281460949404478660, 39) := by
  decide +kernel

theorem polyD6_47_quarter : homogQuarter polyD6_47 = (5448352337996065482120916, 47) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{6/47} ⊆ S_{6/47}`: the cap is obstructed. -/
theorem coarseGrid_subset_6_47 :
    CoarseGrid 47 ⊆ ReachableOneSubL ((6 : ℝ) / 47) := by
  have hmem : (6, 47) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (6, 47) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 6/47`. -/
theorem no_schweinsberg_6_47 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((6 : ℝ) / 47) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 6) (b := 47)
    (by omega) (by omega) coarseGrid_subset_6_47

theorem fortune_6_47_mem :
    ((17 : ℝ) / 94) ∈ Set.Ioo ((6 : ℝ) / 47) (1 - ((6 : ℝ) / 47)) := by
  constructor <;> norm_num

theorem stake_6_47_lt_boldStake :
    ((11 : ℝ) / 94) < boldStake ((6 : ℝ) / 47) ((17 : ℝ) / 94) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_6_47 :
    IsValidStake ((6 : ℝ) / 47) ((17 : ℝ) / 94) ((11 : ℝ) / 94) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR6_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR6_47 w :=
  zpolyEval_pos_of_bernCert polyR6_47_bern hw

lemma polyD6_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD6_47 w :=
  zpolyEval_pos_of_bernCert polyD6_47_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 6/47` at
`(17/94, 11/94)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_6_47_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 47) w Q) :
    bellmanExcess w Q ((17 : ℝ) / 94) ((11 : ℝ) / 94) =
      w ^ 8 * (1 - 2 * w) * zpolyEval polyR6_47 w / zpolyEval polyD6_47 w :=
  orbit6_47.excess_eq orbit6_47_graph orbit6_47_harmonic
    (ix := 9) (ip := 15) (im := 3) (by decide) (by decide) (by decide)
    orbit6_47_excess
    (by rw [show orbit6_47.a = 6 from rfl, show orbit6_47.b = 47 from rfl]; norm_num)
    (by rw [show orbit6_47.node 9 = 17 from rfl, show orbit6_47.M = 94 from rfl]; norm_num)
    (by rw [show orbit6_47.node 15 = 28 from rfl, show orbit6_47.M = 94 from rfl]; norm_num)
    (by rw [show orbit6_47.node 3 = 6 from rfl, show orbit6_47.M = 94 from rfl]; norm_num)
    hw (polyD6_47_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_6_47_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((6 : ℝ) / 47) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((17 : ℝ) / 94) ((11 : ℝ) / 94) =
      35820365237351119665 / 2724176168998032741060458 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_6_47_eq_rat hw hQ, zpolyEval_quarter polyR6_47_quarter,
    zpolyEval_quarter polyD6_47_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `11/94` strictly beats bold play at `17/94`. -/
theorem bellmanExcess_6_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((6 : ℝ) / 47) w Q) :
    0 < bellmanExcess w Q ((17 : ℝ) / 94) ((11 : ℝ) / 94) := by
  rw [bellmanExcess_6_47_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR6_47_pos hw
  have hD_pos := polyD6_47_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (6/47) w` has strictly positive
one-step Bellman excess at `(17/94, 11/94)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_6_47_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((6 : ℝ) / 47) w) ((17 : ℝ) / 94) ((11 : ℝ) / 94) :=
  bellmanExcess_6_47_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 6/47` (used in `Sturm50`). -/
theorem witness_6_47 :
    ∃ x s : ℝ, x ∈ DyadicOver 47 ∧ s ∈ DyadicOver 47 ∧
      0 < s ∧ s < boldStake ((6 : ℝ) / 47) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 47) w) x s :=
  ⟨((17 : ℝ) / 94), ((11 : ℝ) / 94),
    ⟨1, 17, by push_cast; norm_num⟩,
    ⟨1, 11, by push_cast; norm_num⟩,
    by norm_num, stake_6_47_lt_boldStake, fun _ hw => boldValue_6_47_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 6/47` (used in `Sturm50`). -/
theorem valid_witness_6_47 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((6 : ℝ) / 47) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((6 : ℝ) / 47) w) x s :=
  ⟨((17 : ℝ) / 94), ⟨by norm_num, by norm_num⟩, ((11 : ℝ) / 94), isValidStake_6_47,
    fun _ hw => boldValue_6_47_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 18/47`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 201/376` and stake `s = 143/376` (bold stake `18/47`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 57 states `node i / 376`
(`376 = 2^3 · 47`). Each state's bold value is `poly i / D` with `D` of degree
46; the excess numerator is `w^3 (1 - 2w) R(w)` with `R` of degree 46. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node18_47 : ℕ → ℕ
  | 0 => 8
  | 1 => 16
  | 2 => 24
  | 3 => 32
  | 4 => 40
  | 5 => 48
  | 6 => 56
  | 7 => 57
  | 8 => 58
  | 9 => 64
  | 10 => 72
  | 11 => 80
  | 12 => 84
  | 13 => 88
  | 14 => 96
  | 15 => 104
  | 16 => 112
  | 17 => 114
  | 18 => 116
  | 19 => 120
  | 20 => 128
  | 21 => 136
  | 22 => 144
  | 23 => 152
  | 24 => 160
  | 25 => 168
  | 26 => 176
  | 27 => 184
  | 28 => 192
  | 29 => 200
  | 30 => 201
  | 31 => 208
  | 32 => 216
  | 33 => 224
  | 34 => 228
  | 35 => 232
  | 36 => 240
  | 37 => 248
  | 38 => 252
  | 39 => 256
  | 40 => 264
  | 41 => 272
  | 42 => 280
  | 43 => 288
  | 44 => 296
  | 45 => 304
  | 46 => 312
  | 47 => 314
  | 48 => 320
  | 49 => 328
  | 50 => 336
  | 51 => 344
  | 52 => 345
  | 53 => 352
  | 54 => 360
  | 55 => 368
  | 56 => 372
  | 57 => 0
  | 58 => 376
  | _ => 0

noncomputable def winIdx18_47 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 9
  | 4 => 11
  | 5 => 14
  | 6 => 16
  | 7 => 17
  | 8 => 18
  | 9 => 20
  | 10 => 22
  | 11 => 24
  | 12 => 25
  | 13 => 26
  | 14 => 28
  | 15 => 31
  | 16 => 33
  | 17 => 34
  | 18 => 35
  | 19 => 36
  | 20 => 39
  | 21 => 41
  | 22 => 43
  | 23 => 44
  | 24 => 45
  | 25 => 46
  | 26 => 48
  | 27 => 49
  | 28 => 50
  | 29 => 51
  | 30 => 52
  | 31 => 53
  | 32 => 54
  | 33 => 55
  | 34 => 56
  | 35 => 58
  | 36 => 58
  | 37 => 58
  | 38 => 58
  | 39 => 58
  | 40 => 58
  | 41 => 58
  | 42 => 58
  | 43 => 58
  | 44 => 58
  | 45 => 58
  | 46 => 58
  | 47 => 58
  | 48 => 58
  | 49 => 58
  | 50 => 58
  | 51 => 58
  | 52 => 58
  | 53 => 58
  | 54 => 58
  | 55 => 58
  | 56 => 58
  | _ => 57

noncomputable def loseIdx18_47 : ℕ → ℕ
  | 0 => 57
  | 1 => 57
  | 2 => 57
  | 3 => 57
  | 4 => 57
  | 5 => 57
  | 6 => 57
  | 7 => 57
  | 8 => 57
  | 9 => 57
  | 10 => 57
  | 11 => 57
  | 12 => 57
  | 13 => 57
  | 14 => 57
  | 15 => 57
  | 16 => 57
  | 17 => 57
  | 18 => 57
  | 19 => 57
  | 20 => 57
  | 21 => 57
  | 22 => 57
  | 23 => 0
  | 24 => 1
  | 25 => 2
  | 26 => 3
  | 27 => 4
  | 28 => 5
  | 29 => 6
  | 30 => 7
  | 31 => 9
  | 32 => 10
  | 33 => 11
  | 34 => 12
  | 35 => 13
  | 36 => 15
  | 37 => 19
  | 38 => 20
  | 39 => 21
  | 40 => 23
  | 41 => 25
  | 42 => 27
  | 43 => 29
  | 44 => 32
  | 45 => 35
  | 46 => 37
  | 47 => 38
  | 48 => 40
  | 49 => 42
  | 50 => 44
  | 51 => 46
  | 52 => 47
  | 53 => 49
  | 54 => 51
  | 55 => 54
  | 56 => 55
  | _ => 57

noncomputable def dist18_47 : ℕ → ℕ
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
  | 32 => 2
  | 33 => 2
  | 34 => 2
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
  | 55 => 1
  | 56 => 1
  | _ => 0

/-- Common denominator `D` (degree 46) of every orbit value. -/
noncomputable def polyD18_47 : List ℤ := [.ofNat 1, .negSucc 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 3, .negSucc 1, .ofNat 7, .negSucc 21, .ofNat 39, .negSucc 32, .negSucc 15, .ofNat 39, .ofNat 235, .negSucc 1259, .ofNat 3369, .negSucc 6339, .ofNat 9427, .negSucc 12362, .ofNat 16582, .negSucc 24491, .ofNat 35707, .negSucc 43217, .ofNat 35136, .negSucc 3672, .negSucc 45356, .ofNat 92490, .negSucc 117623, .ofNat 120147, .negSucc 133461, .ofNat 218102, .negSucc 425089, .ofNat 745887, .negSucc 1089852, .ofNat 1321073, .negSucc 1338511, .ofNat 1139563, .negSucc 816087, .ofNat 490126, .negSucc 245136, .ofNat 100946, .negSucc 33648, .ofNat 8855, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 46). -/
noncomputable def polyR18_47 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 20, .negSucc 27, .ofNat 10, .ofNat 36, .negSucc 77, .ofNat 94, .negSucc 165, .ofNat 476, .negSucc 1084, .ofNat 1746, .negSucc 2155, .ofNat 2630, .negSucc 4924, .ofNat 12996, .negSucc 32701, .ofNat 68758, .negSucc 119902, .ofNat 179054, .negSucc 245732, .ofNat 344448, .negSucc 524731, .ofNat 826687, .negSucc 1237958, .ofNat 1690434, .negSucc 2093855, .ofNat 2336451, .negSucc 2225720, .ofNat 1480089, .ofNat 96726, .negSucc 2336669, .ofNat 4614885, .negSucc 6131530, .ofNat 6389697, .negSucc 5475885, .ofNat 3933756, .negSucc 2386265, .ofNat 1222817, .negSucc 526702, .ofNat 188736, .negSucc 55337, .ofNat 12946, .negSucc 2324, .ofNat 301, .negSucc 24, .ofNat 1]

noncomputable def bernR18_47 : List ℕ := [32704156987, 4126730959102, 163600781581180, 3630776348133592, 54598336112076384, 611245342349847872, 5385873488803501952, 38738315311137955968, 233344086134546980096, 1199569806198037658624, 5339323521182675386368, 20810494264330173812736, 71669016573850316632064, 219689462577044480663552, 603000344894148562141184, 1489370048643310291058688, 3323843125212257898463232, 6725126075415537632018432, 12370625583746004331790336, 20734766167173415522795520, 31725623170312955462942720, 44374594664856857796935680, 56796109507530114098790400, 66566660761303939398238208, 71465554632832091661795328, 70281855503147567885058048, 63293248513039930667040768, 52161936027036028648816640, 39300026620978972642508800, 27031549774924765078749184, 16943543890848189358538752, 9656244104018616016437248, 4989645293780258483339264, 2329751195121453367296000, 978889287194443838914560, 368269467486063593259008, 123298338910153509699584, 36463638841273714999296, 9437246443292565962752, 2112689566255144763392, 402988218936878694400, 64201513088724238336, 8310557483475140608, 839604671155798016, 62100416736788480, 2990671627550720, 70368744177664]

noncomputable def bernD18_47 : List ℕ := [53862636293567, 2477681269504082, 55762200150568524, 818267168752320936, 8803172936036018384, 74022892124487940704, 506475200372214495488, 2898623714479295989632, 14156326679906572495360, 59894711628686453762048, 222126337297173684964352, 728841582700414794301440, 2131851969348645752811520, 5592989274092797222969344, 13228055097211702071574528, 28322788346250469719343104, 55090238435770572589105152, 97624763554071833414991872, 157984680038946502506971136, 233919122032546660663427072, 317367857945807339227447296, 395000627453941629245718528, 451349925832308666635649024, 473709976313981701378277376, 456732857316975091386417152, 404478265985771031404478464, 328857783328537595036565504, 245277374597819900278865920, 167629929908461682273812480, 104818748321093339968438272, 59853937722911474554241024, 31137867200173625036505088, 14715602679047638661201920, 6295760089675892388790272, 2428144374335066106494976, 839949098288676696227840, 259005482476274316214272, 70659483456144171597824, 16896104262118756319232, 3499930329769788309504, 618630084269004816384, 91456328264314781696, 11000864524550012928, 1034147860527972352, 71265945665929216, 3201777860083712, 70368744177664]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly18_47_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 3, .ofNat 7, .negSucc 37, .ofNat 66, .negSucc 10, .negSucc 188, .ofNat 481, .negSucc 676, .ofNat 537, .ofNat 57, .negSucc 925, .ofNat 1640, .negSucc 2071, .ofNat 3187, .negSucc 6103, .ofNat 6996, .ofNat 9529, .negSucc 68313, .ofNat 185413, .negSucc 344965, .ofNat 498095, .negSucc 596219, .ofNat 630783, .negSucc 633660, .ofNat 633624, .negSucc 620412, .ofNat 560438, .negSucc 442017, .ofNat 294101, .negSucc 161764, .ofNat 72431, .negSucc 25958, .ofNat 7275, .negSucc 1537, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 3, .ofNat 7, .negSucc 37, .ofNat 66, .negSucc 10, .negSucc 188, .ofNat 481, .negSucc 676, .ofNat 537, .ofNat 57, .negSucc 925, .ofNat 1640, .negSucc 2071, .ofNat 3187, .negSucc 6103, .ofNat 6996, .ofNat 9529, .negSucc 68313, .ofNat 185413, .negSucc 344965, .ofNat 498095, .negSucc 596219, .ofNat 630783, .negSucc 633660, .ofNat 633624, .negSucc 620412, .ofNat 560438, .negSucc 442017, .ofNat 294101, .negSucc 161764, .ofNat 72431, .negSucc 25958, .ofNat 7275, .negSucc 1537, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 10, .ofNat 30, .negSucc 48, .ofNat 41, .ofNat 6, .negSucc 57, .ofNat 80, .negSucc 117, .ofNat 324, .negSucc 844, .ofNat 1486, .negSucc 1335, .negSucc 1083, .ofNat 6997, .negSucc 16617, .ofNat 29676, .negSucc 47807, .ofNat 76490, .negSucc 120924, .ofNat 174289, .negSucc 209020, .ofNat 188429, .negSucc 101459, .negSucc 5978, .ofNat 42284, .ofNat 67792, .negSucc 315211, .ofNat 595718, .negSucc 774128, .ofNat 774181, .negSucc 620456, .ofNat 404518, .negSucc 215059, .ofNat 92679, .negSucc 31938, .ofNat 8605, .negSucc 1747, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 3, .ofNat 7, .negSucc 37, .ofNat 66, .negSucc 10, .negSucc 188, .ofNat 481, .negSucc 676, .ofNat 537, .ofNat 57, .negSucc 925, .ofNat 1640, .negSucc 2071, .ofNat 3187, .negSucc 6103, .ofNat 6996, .ofNat 9529, .negSucc 68313, .ofNat 185413, .negSucc 344965, .ofNat 498095, .negSucc 596219, .ofNat 630783, .negSucc 633660, .ofNat 633624, .negSucc 620412, .ofNat 560438, .negSucc 442017, .ofNat 294101, .negSucc 161764, .ofNat 72431, .negSucc 25958, .ofNat 7275, .negSucc 1537, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 3, .ofNat 3, .negSucc 17, .ofNat 64, .negSucc 127, .ofNat 134, .ofNat 57, .negSucc 546, .ofNat 1239, .negSucc 1874, .ofNat 2548, .negSucc 4400, .ofNat 9655, .negSucc 20442, .ofNat 37240, .negSucc 58985, .ofNat 85715, .negSucc 120602, .ofNat 168040, .negSucc 229594, .ofNat 301340, .negSucc 370045, .ofNat 405012, .negSucc 355424, .ofNat 172537, .ofNat 144118, .negSucc 515341, .ofNat 809417, .negSucc 919868, .ofNat 830805, .negSucc 615649, .ofNat 378538, .negSucc 193248, .ofNat 81337, .negSucc 27812, .ofNat 7543, .negSucc 1561, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 10, .ofNat 30, .negSucc 48, .ofNat 41, .ofNat 6, .negSucc 57, .ofNat 80, .negSucc 117, .ofNat 324, .negSucc 844, .ofNat 1486, .negSucc 1335, .negSucc 1083, .ofNat 6997, .negSucc 16617, .ofNat 29676, .negSucc 47807, .ofNat 76490, .negSucc 120924, .ofNat 174289, .negSucc 209020, .ofNat 188429, .negSucc 101459, .negSucc 5978, .ofNat 42284, .ofNat 67792, .negSucc 315211, .ofNat 595718, .negSucc 774128, .ofNat 774181, .negSucc 620456, .ofNat 404518, .negSucc 215059, .ofNat 92679, .negSucc 31938, .ofNat 8605, .negSucc 1747, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 11, .ofNat 14, .ofNat 7, .negSucc 62, .ofNat 135, .negSucc 172, .ofNat 148, .negSucc 90, .negSucc 6, .ofNat 365, .negSucc 1362, .ofNat 3058, .negSucc 4427, .ofNat 3077, .ofNat 3641, .negSucc 15543, .ofNat 25404, .negSucc 17682, .negSucc 23706, .ofNat 99365, .negSucc 183455, .ofNat 232720, .negSucc 213278, .ofNat 125484, .negSucc 9667, .negSucc 68035, .ofNat 42934, .ofNat 113624, .negSucc 366009, .ofNat 618226, .negSucc 762353, .ofNat 743531, .negSucc 589949, .ofNat 384235, .negSucc 205202, .ofNat 89126, .negSucc 31006, .ofNat 8436, .negSucc 1728, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 17, .ofNat 30, .negSucc 16, .negSucc 45, .ofNat 153, .negSucc 249, .ofNat 259, .negSucc 151, .negSucc 42, .ofNat 377, .negSucc 1036, .ofNat 2017, .negSucc 2265, .negSucc 1440, .ofNat 14795, .negSucc 43570, .ofNat 87980, .negSucc 137575, .ofNat 175198, .negSucc 194562, .ofNat 220121, .negSucc 306963, .ofNat 513868, .negSucc 867080, .ofNat 1328188, .negSucc 1759829, .ofNat 1904924, .negSucc 1446200, .ofNat 190591, .ofNat 1712193, .negSucc 3719668, .ofNat 5133148, .negSucc 5488864, .ofNat 4808443, .negSucc 3525239, .ofNat 2179695, .negSucc 1137009, .ofNat 497790, .negSucc 181004, .ofNat 53756, .negSucc 12712, .ofNat 2303, .negSucc 299, .ofNat 25, .negSucc 0]
noncomputable def poly18_47_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 2, .ofNat 4, .negSucc 17, .ofNat 52, .negSucc 88, .ofNat 63, .ofNat 126, .negSucc 491, .ofNat 840, .negSucc 895, .ofNat 747, .negSucc 1235, .ofNat 3836, .negSucc 9786, .ofNat 19009, .negSucc 30179, .ofNat 42665, .negSucc 58704, .ofNat 82919, .negSucc 116557, .ofNat 147113, .negSucc 141416, .ofNat 55225, .ofNat 137689, .negSucc 415210, .ofNat 703075, .negSucc 905807, .ofNat 949951, .negSucc 812112, .ofNat 526842, .negSucc 179805, .negSucc 119884, .ofNat 289259, .negSucc 313100, .ofNat 240978, .negSucc 143214, .ofNat 67126, .negSucc 24774, .ofNat 7083, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 3, .ofNat 7, .negSucc 37, .ofNat 66, .negSucc 10, .negSucc 188, .ofNat 481, .negSucc 676, .ofNat 537, .ofNat 57, .negSucc 925, .ofNat 1640, .negSucc 2071, .ofNat 3187, .negSucc 6103, .ofNat 6996, .ofNat 9529, .negSucc 68313, .ofNat 185413, .negSucc 344965, .ofNat 498095, .negSucc 596219, .ofNat 630783, .negSucc 633660, .ofNat 633624, .negSucc 620412, .ofNat 560438, .negSucc 442017, .ofNat 294101, .negSucc 161764, .ofNat 72431, .negSucc 25958, .ofNat 7275, .negSucc 1537, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 6, .ofNat 14, .negSucc 18, .ofNat 5, .ofNat 43, .negSucc 122, .ofNat 229, .negSucc 331, .ofNat 362, .negSucc 262, .negSucc 84, .ofNat 1254, .negSucc 4373, .ofNat 9913, .negSucc 15259, .ofNat 13854, .ofNat 440, .negSucc 24635, .ofNat 41164, .negSucc 22574, .negSucc 53445, .ofNat 183161, .negSucc 319770, .ofNat 380466, .negSucc 294099, .ofNat 69292, .ofNat 179495, .negSucc 295670, .ofNat 197927, .ofNat 53137, .negSucc 304760, .ofNat 429646, .negSucc 403144, .ofNat 287242, .negSucc 161807, .ofNat 72848, .negSucc 26080, .ofNat 7292, .negSucc 1538, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 3, .ofNat 3, .negSucc 17, .ofNat 64, .negSucc 127, .ofNat 134, .ofNat 57, .negSucc 546, .ofNat 1239, .negSucc 1874, .ofNat 2548, .negSucc 4400, .ofNat 9655, .negSucc 20442, .ofNat 37240, .negSucc 58985, .ofNat 85715, .negSucc 120602, .ofNat 168040, .negSucc 229594, .ofNat 301340, .negSucc 370045, .ofNat 405012, .negSucc 355424, .ofNat 172537, .ofNat 144118, .negSucc 515341, .ofNat 809417, .negSucc 919868, .ofNat 830805, .negSucc 615649, .ofNat 378538, .negSucc 193248, .ofNat 81337, .negSucc 27812, .ofNat 7543, .negSucc 1561, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 0, .ofNat 10, .negSucc 21, .ofNat 10, .ofNat 44, .negSucc 120, .ofNat 167, .negSucc 133, .ofNat 46, .negSucc 6, .ofNat 78, .negSucc 70, .negSucc 580, .ofNat 2378, .negSucc 4170, .ofNat 1484, .ofNat 12215, .negSucc 40000, .ofNat 76215, .negSucc 108745, .ofNat 129707, .negSucc 143893, .ofNat 162482, .negSucc 185025, .ofNat 191057, .negSucc 157581, .ofNat 89724, .negSucc 31461, .ofNat 38758, .negSucc 133910, .ofNat 280518, .negSucc 403425, .ofNat 439927, .negSucc 380244, .ofNat 265339, .negSucc 150175, .ofNat 68627, .negSucc 25003, .ofNat 7105, .negSucc 1518, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 5, .negSucc 15, .ofNat 38, .negSucc 57, .ofNat 27, .ofNat 114, .negSucc 344, .ofNat 511, .negSucc 423, .ofNat 88, .ofNat 112, .ofNat 579, .negSucc 2867, .ofNat 6714, .negSucc 11102, .ofNat 14980, .negSucc 19232, .ofNat 27979, .negSucc 45360, .ofNat 66616, .negSucc 71127, .ofNat 29454, .ofNat 74653, .negSucc 222933, .ofNat 359994, .negSucc 412351, .ofNat 319497, .negSucc 67525, .negSucc 286570, .ofNat 623476, .negSucc 817481, .ofNat 810289, .negSucc 642374, .ofNat 414691, .negSucc 218649, .ofNat 93613, .negSucc 32107, .ofNat 8624, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 10, .ofNat 30, .negSucc 48, .ofNat 41, .ofNat 6, .negSucc 57, .ofNat 80, .negSucc 117, .ofNat 324, .negSucc 844, .ofNat 1486, .negSucc 1335, .negSucc 1083, .ofNat 6997, .negSucc 16617, .ofNat 29676, .negSucc 47807, .ofNat 76490, .negSucc 120924, .ofNat 174289, .negSucc 209020, .ofNat 188429, .negSucc 101459, .negSucc 5978, .ofNat 42284, .ofNat 67792, .negSucc 315211, .ofNat 595718, .negSucc 774128, .ofNat 774181, .negSucc 620456, .ofNat 404518, .negSucc 215059, .ofNat 92679, .negSucc 31938, .ofNat 8605, .negSucc 1747, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 0, .ofNat 9, .negSucc 19, .ofNat 26, .negSucc 13, .negSucc 14, .ofNat 10, .ofNat 154, .negSucc 564, .ofNat 1055, .negSucc 1245, .ofNat 1108, .negSucc 1506, .ofNat 3720, .negSucc 7566, .ofNat 9384, .negSucc 2575, .negSucc 17167, .ofNat 44763, .negSucc 64311, .ofNat 58095, .negSucc 21870, .negSucc 23695, .ofNat 36906, .ofNat 19396, .negSucc 141261, .ofNat 267134, .negSucc 307935, .ofNat 211373, .negSucc 8603, .negSucc 202042, .ofNat 324293, .negSucc 326114, .ofNat 245007, .negSucc 144191, .ofNat 67297, .negSucc 24793, .ofNat 7084, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 11, .ofNat 14, .ofNat 7, .negSucc 62, .ofNat 135, .negSucc 172, .ofNat 148, .negSucc 90, .negSucc 6, .ofNat 365, .negSucc 1362, .ofNat 3058, .negSucc 4427, .ofNat 3077, .ofNat 3641, .negSucc 15543, .ofNat 25404, .negSucc 17682, .negSucc 23706, .ofNat 99365, .negSucc 183455, .ofNat 232720, .negSucc 213278, .ofNat 125484, .negSucc 9667, .negSucc 68035, .ofNat 42934, .ofNat 113624, .negSucc 366009, .ofNat 618226, .negSucc 762353, .ofNat 743531, .negSucc 589949, .ofNat 384235, .negSucc 205202, .ofNat 89126, .negSucc 31006, .ofNat 8436, .negSucc 1728, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 6, .negSucc 17, .ofNat 30, .negSucc 16, .negSucc 45, .ofNat 153, .negSucc 249, .ofNat 259, .negSucc 151, .negSucc 42, .ofNat 377, .negSucc 1036, .ofNat 2017, .negSucc 2265, .negSucc 1440, .ofNat 14795, .negSucc 43570, .ofNat 87980, .negSucc 137575, .ofNat 175198, .negSucc 194562, .ofNat 220121, .negSucc 306963, .ofNat 513868, .negSucc 867080, .ofNat 1328188, .negSucc 1759829, .ofNat 1904924, .negSucc 1446200, .ofNat 190591, .ofNat 1712193, .negSucc 3719668, .ofNat 5133148, .negSucc 5488864, .ofNat 4808443, .negSucc 3525239, .ofNat 2179695, .negSucc 1137009, .ofNat 497790, .negSucc 181004, .ofNat 53756, .negSucc 12712, .ofNat 2303, .negSucc 299, .ofNat 25, .negSucc 0]
noncomputable def poly18_47_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 2, .ofNat 4, .negSucc 17, .ofNat 52, .negSucc 88, .ofNat 63, .ofNat 126, .negSucc 491, .ofNat 840, .negSucc 895, .ofNat 747, .negSucc 1235, .ofNat 3836, .negSucc 9786, .ofNat 19009, .negSucc 30179, .ofNat 42665, .negSucc 58704, .ofNat 82919, .negSucc 116557, .ofNat 147113, .negSucc 141416, .ofNat 55225, .ofNat 137689, .negSucc 415210, .ofNat 703075, .negSucc 905807, .ofNat 949951, .negSucc 812112, .ofNat 526842, .negSucc 179805, .negSucc 119884, .ofNat 289259, .negSucc 313100, .ofNat 240978, .negSucc 143214, .ofNat 67126, .negSucc 24774, .ofNat 7083, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 4, .negSucc 0, .ofNat 13, .negSucc 30, .ofNat 53, .negSucc 61, .ofNat 38, .negSucc 7, .ofNat 128, .negSucc 679, .ofNat 1855, .negSucc 3560, .ofNat 5723, .negSucc 8954, .ofNat 14654, .negSucc 23649, .ofNat 33533, .negSucc 36451, .ofNat 21115, .ofNat 18713, .negSucc 73938, .ofNat 118734, .negSucc 125322, .ofNat 90665, .negSucc 57021, .ofNat 102637, .negSucc 294119, .ofNat 626498, .negSucc 1000159, .ofNat 1265196, .negSucc 1309829, .ofNat 1127634, .negSucc 812175, .ofNat 489155, .negSucc 244965, .ofNat 100927, .negSucc 33647, .ofNat 8855, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 3, .ofNat 7, .negSucc 37, .ofNat 66, .negSucc 10, .negSucc 188, .ofNat 481, .negSucc 676, .ofNat 537, .ofNat 57, .negSucc 925, .ofNat 1640, .negSucc 2071, .ofNat 3187, .negSucc 6103, .ofNat 6996, .ofNat 9529, .negSucc 68313, .ofNat 185413, .negSucc 344965, .ofNat 498095, .negSucc 596219, .ofNat 630783, .negSucc 633660, .ofNat 633624, .negSucc 620412, .ofNat 560438, .negSucc 442017, .ofNat 294101, .negSucc 161764, .ofNat 72431, .negSucc 25958, .ofNat 7275, .negSucc 1537, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 3, .ofNat 7, .negSucc 28, .ofNat 30, .ofNat 41, .negSucc 186, .ofNat 327, .negSucc 333, .ofNat 164, .negSucc 13, .ofNat 320, .negSucc 1408, .ofNat 2859, .negSucc 3380, .ofNat 2878, .negSucc 6707, .ofNat 27313, .negSucc 76707, .ofNat 151923, .negSucc 228178, .ofNat 273589, .negSucc 277273, .ofNat 261019, .negSucc 255017, .ofNat 258459, .negSucc 228491, .ofNat 113844, .ofNat 96916, .negSucc 354869, .ofNat 573218, .negSucc 675423, .ofNat 637129, .negSucc 495158, .ofNat 319391, .negSucc 170503, .ofNat 74611, .negSucc 26333, .ofNat 7315, .negSucc 1539, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 6, .ofNat 14, .negSucc 18, .ofNat 5, .ofNat 43, .negSucc 122, .ofNat 229, .negSucc 331, .ofNat 362, .negSucc 262, .negSucc 84, .ofNat 1254, .negSucc 4373, .ofNat 9913, .negSucc 15259, .ofNat 13854, .ofNat 440, .negSucc 24635, .ofNat 41164, .negSucc 22574, .negSucc 53445, .ofNat 183161, .negSucc 319770, .ofNat 380466, .negSucc 294099, .ofNat 69292, .ofNat 179495, .negSucc 295670, .ofNat 197927, .ofNat 53137, .negSucc 304760, .ofNat 429646, .negSucc 403144, .ofNat 287242, .negSucc 161807, .ofNat 72848, .negSucc 26080, .ofNat 7292, .negSucc 1538, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 10, .ofNat 19, .negSucc 13, .negSucc 18, .ofNat 70, .negSucc 89, .ofNat 57, .negSucc 37, .ofNat 132, .negSucc 349, .ofNat 474, .negSucc 28, .negSucc 1335, .ofNat 3286, .negSucc 4871, .ofNat 5602, .negSucc 6730, .ofNat 10432, .negSucc 14794, .ofNat 8460, .ofNat 25522, .negSucc 94007, .ofNat 180948, .negSucc 257499, .ofNat 313753, .negSucc 380417, .ofNat 509400, .negSucc 724303, .ofNat 987787, .negSucc 1215318, .ofNat 1319913, .negSucc 1255347, .ofNat 1038045, .negSucc 739045, .ofNat 447605, .negSucc 227425, .ofNat 95380, .negSucc 32360, .ofNat 8647, .negSucc 1749, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 3, .ofNat 3, .negSucc 17, .ofNat 64, .negSucc 127, .ofNat 134, .ofNat 57, .negSucc 546, .ofNat 1239, .negSucc 1874, .ofNat 2548, .negSucc 4400, .ofNat 9655, .negSucc 20442, .ofNat 37240, .negSucc 58985, .ofNat 85715, .negSucc 120602, .ofNat 168040, .negSucc 229594, .ofNat 301340, .negSucc 370045, .ofNat 405012, .negSucc 355424, .ofNat 172537, .ofNat 144118, .negSucc 515341, .ofNat 809417, .negSucc 919868, .ofNat 830805, .negSucc 615649, .ofNat 378538, .negSucc 193248, .ofNat 81337, .negSucc 27812, .ofNat 7543, .negSucc 1561, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 0, .ofNat 10, .negSucc 21, .ofNat 10, .ofNat 44, .negSucc 120, .ofNat 167, .negSucc 133, .ofNat 46, .negSucc 6, .ofNat 78, .negSucc 70, .negSucc 580, .ofNat 2378, .negSucc 4170, .ofNat 1484, .ofNat 12215, .negSucc 40000, .ofNat 76215, .negSucc 108745, .ofNat 129707, .negSucc 143893, .ofNat 162482, .negSucc 185025, .ofNat 191057, .negSucc 157581, .ofNat 89724, .negSucc 31461, .ofNat 38758, .negSucc 133910, .ofNat 280518, .negSucc 403425, .ofNat 439927, .negSucc 380244, .ofNat 265339, .negSucc 150175, .ofNat 68627, .negSucc 25003, .ofNat 7105, .negSucc 1518, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 5, .negSucc 15, .ofNat 38, .negSucc 57, .ofNat 27, .ofNat 114, .negSucc 344, .ofNat 511, .negSucc 423, .ofNat 88, .ofNat 112, .ofNat 579, .negSucc 2867, .ofNat 6714, .negSucc 11102, .ofNat 14980, .negSucc 19232, .ofNat 27979, .negSucc 45360, .ofNat 66616, .negSucc 71127, .ofNat 29454, .ofNat 74653, .negSucc 222933, .ofNat 359994, .negSucc 412351, .ofNat 319497, .negSucc 67525, .negSucc 286570, .ofNat 623476, .negSucc 817481, .ofNat 810289, .negSucc 642374, .ofNat 414691, .negSucc 218649, .ofNat 93613, .negSucc 32107, .ofNat 8624, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 4, .ofNat 26, .negSucc 55, .ofNat 44, .ofNat 106, .negSucc 547, .ofNat 1501, .negSucc 3165, .ofNat 5705, .negSucc 9459, .ofNat 15214, .negSucc 24411, .ofNat 38910, .negSucc 58843, .ofNat 79531, .negSucc 92331, .ofNat 91895, .negSucc 84026, .ofNat 83745, .negSucc 97354, .ofNat 98448, .negSucc 25615, .negSucc 178975, .ofNat 511951, .negSucc 883454, .ofNat 1155290, .negSucc 1220727, .ofNat 1067910, .negSucc 779895, .ofNat 475382, .negSucc 240441, .ofNat 99824, .negSucc 33459, .ofNat 8835, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 10, .ofNat 30, .negSucc 48, .ofNat 41, .ofNat 6, .negSucc 57, .ofNat 80, .negSucc 117, .ofNat 324, .negSucc 844, .ofNat 1486, .negSucc 1335, .negSucc 1083, .ofNat 6997, .negSucc 16617, .ofNat 29676, .negSucc 47807, .ofNat 76490, .negSucc 120924, .ofNat 174289, .negSucc 209020, .ofNat 188429, .negSucc 101459, .negSucc 5978, .ofNat 42284, .ofNat 67792, .negSucc 315211, .ofNat 595718, .negSucc 774128, .ofNat 774181, .negSucc 620456, .ofNat 404518, .negSucc 215059, .ofNat 92679, .negSucc 31938, .ofNat 8605, .negSucc 1747, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 8, .negSucc 7, .negSucc 5, .ofNat 39, .negSucc 90, .ofNat 160, .negSucc 210, .ofNat 184, .negSucc 62, .negSucc 186, .ofNat 832, .negSucc 2281, .ofNat 4262, .negSucc 4657, .negSucc 230, .ofNat 12572, .negSucc 28645, .ofNat 37010, .negSucc 21271, .negSucc 31499, .ofNat 116525, .negSucc 199572, .ofNat 226250, .negSucc 160339, .ofNat 26576, .ofNat 85924, .negSucc 76284, .negSucc 96459, .ofNat 381767, .negSucc 668880, .ofNat 850618, .negSucc 873599, .ofNat 752154, .negSucc 549216, .ofNat 339719, .negSucc 176487, .ofNat 75941, .negSucc 26543, .ofNat 7336, .negSucc 1540, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 10, .negSucc 20, .ofNat 30, .negSucc 12, .negSucc 58, .ofNat 182, .negSucc 293, .ofNat 369, .negSucc 568, .ofNat 1148, .negSucc 2123, .ofNat 3358, .negSucc 5457, .ofNat 11030, .negSucc 25509, .ofNat 57079, .negSucc 114826, .ofNat 204292, .negSucc 324199, .ofNat 476995, .negSucc 700836, .ofNat 1097399, .negSucc 1802405, .ofNat 2888462, .negSucc 4281896, .ofNat 5778264, .negSucc 7094979, .ofNat 7809479, .negSucc 7229336, .ofNat 4529964, .ofNat 634440, .negSucc 7442289, .ofNat 13900922, .negSucc 17808573, .ofNat 18029958, .negSucc 15074937, .ofNat 10589469, .negSucc 6285952, .ofNat 3150571, .negSucc 1325418, .ofNat 462919, .negSucc 131970, .ofNat 29942, .negSucc 5201, .ofNat 650, .negSucc 51, .ofNat 2]
noncomputable def poly18_47_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 0, .ofNat 9, .negSucc 19, .ofNat 26, .negSucc 13, .negSucc 14, .ofNat 10, .ofNat 154, .negSucc 564, .ofNat 1055, .negSucc 1245, .ofNat 1108, .negSucc 1506, .ofNat 3720, .negSucc 7566, .ofNat 9384, .negSucc 2575, .negSucc 17167, .ofNat 44763, .negSucc 64311, .ofNat 58095, .negSucc 21870, .negSucc 23695, .ofNat 36906, .ofNat 19396, .negSucc 141261, .ofNat 267134, .negSucc 307935, .ofNat 211373, .negSucc 8603, .negSucc 202042, .ofNat 324293, .negSucc 326114, .ofNat 245007, .negSucc 144191, .ofNat 67297, .negSucc 24793, .ofNat 7084, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 10, .negSucc 1, .negSucc 22, .ofNat 48, .negSucc 44, .ofNat 28, .negSucc 52, .ofNat 157, .negSucc 280, .ofNat 231, .ofNat 145, .negSucc 600, .ofNat 474, .ofNat 728, .negSucc 2616, .ofNat 3998, .negSucc 4717, .ofNat 8691, .negSucc 23814, .ofNat 54216, .negSucc 88027, .ofNat 94060, .negSucc 40239, .negSucc 72703, .ofNat 194881, .negSucc 258926, .ofNat 244546, .negSucc 212771, .ofNat 261443, .negSucc 431815, .ofNat 656726, .negSucc 807152, .ofNat 794769, .negSucc 633307, .ofNat 411220, .negSucc 217721, .ofNat 93444, .negSucc 32088, .ofNat 8623, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 11, .ofNat 14, .ofNat 7, .negSucc 62, .ofNat 135, .negSucc 172, .ofNat 148, .negSucc 90, .negSucc 6, .ofNat 365, .negSucc 1362, .ofNat 3058, .negSucc 4427, .ofNat 3077, .ofNat 3641, .negSucc 15543, .ofNat 25404, .negSucc 17682, .negSucc 23706, .ofNat 99365, .negSucc 183455, .ofNat 232720, .negSucc 213278, .ofNat 125484, .negSucc 9667, .negSucc 68035, .ofNat 42934, .ofNat 113624, .negSucc 366009, .ofNat 618226, .negSucc 762353, .ofNat 743531, .negSucc 589949, .ofNat 384235, .negSucc 205202, .ofNat 89126, .negSucc 31006, .ofNat 8436, .negSucc 1728, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 6, .negSucc 17, .ofNat 30, .negSucc 16, .negSucc 45, .ofNat 153, .negSucc 249, .ofNat 259, .negSucc 151, .negSucc 42, .ofNat 377, .negSucc 1036, .ofNat 2017, .negSucc 2265, .negSucc 1440, .ofNat 14795, .negSucc 43570, .ofNat 87980, .negSucc 137575, .ofNat 175198, .negSucc 194562, .ofNat 220121, .negSucc 306963, .ofNat 513868, .negSucc 867080, .ofNat 1328188, .negSucc 1759829, .ofNat 1904924, .negSucc 1446200, .ofNat 190591, .ofNat 1712193, .negSucc 3719668, .ofNat 5133148, .negSucc 5488864, .ofNat 4808443, .negSucc 3525239, .ofNat 2179695, .negSucc 1137009, .ofNat 497790, .negSucc 181004, .ofNat 53756, .negSucc 12712, .ofNat 2303, .negSucc 299, .ofNat 25, .negSucc 0]
noncomputable def poly18_47_s35 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 2, .ofNat 4, .negSucc 17, .ofNat 52, .negSucc 88, .ofNat 63, .ofNat 126, .negSucc 491, .ofNat 840, .negSucc 895, .ofNat 747, .negSucc 1235, .ofNat 3836, .negSucc 9786, .ofNat 19009, .negSucc 30179, .ofNat 42665, .negSucc 58704, .ofNat 82919, .negSucc 116557, .ofNat 147113, .negSucc 141416, .ofNat 55225, .ofNat 137689, .negSucc 415210, .ofNat 703075, .negSucc 905807, .ofNat 949951, .negSucc 812112, .ofNat 526842, .negSucc 179805, .negSucc 119884, .ofNat 289259, .negSucc 313100, .ofNat 240978, .negSucc 143214, .ofNat 67126, .negSucc 24774, .ofNat 7083, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 4, .negSucc 0, .ofNat 13, .negSucc 30, .ofNat 53, .negSucc 61, .ofNat 38, .negSucc 7, .ofNat 128, .negSucc 679, .ofNat 1855, .negSucc 3560, .ofNat 5723, .negSucc 8954, .ofNat 14654, .negSucc 23649, .ofNat 33533, .negSucc 36451, .ofNat 21115, .ofNat 18713, .negSucc 73938, .ofNat 118734, .negSucc 125322, .ofNat 90665, .negSucc 57021, .ofNat 102637, .negSucc 294119, .ofNat 626498, .negSucc 1000159, .ofNat 1265196, .negSucc 1309829, .ofNat 1127634, .negSucc 812175, .ofNat 489155, .negSucc 244965, .ofNat 100927, .negSucc 33647, .ofNat 8855, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 6, .negSucc 11, .ofNat 7, .ofNat 12, .negSucc 36, .ofNat 62, .negSucc 75, .ofNat 67, .negSucc 61, .ofNat 175, .negSucc 572, .ofNat 1275, .negSucc 2046, .ofNat 2944, .negSucc 5250, .ofNat 11246, .negSucc 21721, .ofNat 32691, .negSucc 34277, .ofNat 14349, .ofNat 32734, .negSucc 96324, .ofNat 147316, .negSucc 151566, .ofNat 98364, .negSucc 27539, .ofNat 26197, .negSucc 178654, .ofNat 495528, .negSucc 880770, .ofNat 1175503, .negSucc 1253952, .ofNat 1098952, .negSucc 800246, .ofNat 485243, .negSucc 243994, .ofNat 100756, .negSucc 33628, .ofNat 8854, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 6, .ofNat 9, .ofNat 2, .negSucc 37, .ofNat 82, .negSucc 37, .negSucc 210, .ofNat 654, .negSucc 1118, .ofNat 1449, .negSucc 1739, .ofNat 2386, .negSucc 3773, .ofNat 5715, .negSucc 7103, .ofNat 7291, .negSucc 11391, .ofNat 38240, .negSucc 121060, .ofNat 288863, .negSucc 534051, .ofNat 797704, .negSucc 1001824, .ofNat 1109379, .negSucc 1144296, .ofNat 1133823, .negSucc 1035934, .ofNat 755761, .negSucc 256568, .negSucc 353733, .ofNat 865207, .negSucc 1104315, .ofNat 1041173, .negSucc 782853, .ofNat 481313, .negSucc 243367, .ofNat 100693, .negSucc 33625, .ofNat 8854, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 2, .ofNat 3, .ofNat 7, .negSucc 37, .ofNat 66, .negSucc 10, .negSucc 188, .ofNat 481, .negSucc 676, .ofNat 537, .ofNat 57, .negSucc 925, .ofNat 1640, .negSucc 2071, .ofNat 3187, .negSucc 6103, .ofNat 6996, .ofNat 9529, .negSucc 68313, .ofNat 185413, .negSucc 344965, .ofNat 498095, .negSucc 596219, .ofNat 630783, .negSucc 633660, .ofNat 633624, .negSucc 620412, .ofNat 560438, .negSucc 442017, .ofNat 294101, .negSucc 161764, .ofNat 72431, .negSucc 25958, .ofNat 7275, .negSucc 1537, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 12, .ofNat 27, .negSucc 29, .negSucc 6, .ofNat 96, .negSucc 181, .ofNat 186, .negSucc 127, .ofNat 154, .negSucc 442, .ofNat 1059, .negSucc 1762, .ofNat 2062, .negSucc 1717, .ofNat 1269, .negSucc 1888, .ofNat 4249, .negSucc 7328, .ofNat 10480, .negSucc 19962, .ofNat 52198, .negSucc 123202, .ofNat 229599, .negSucc 345957, .ofNat 453629, .negSucc 574023, .ofNat 756356, .negSucc 1015601, .ofNat 1287001, .negSucc 1457218, .ofNat 1445379, .negSucc 1254187, .ofNat 954881, .negSucc 637527, .ofNat 370563, .negSucc 184904, .ofNat 77669, .negSucc 26794, .ofNat 7359, .negSucc 1541, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 3, .ofNat 7, .negSucc 28, .ofNat 30, .ofNat 41, .negSucc 186, .ofNat 327, .negSucc 333, .ofNat 164, .negSucc 13, .ofNat 320, .negSucc 1408, .ofNat 2859, .negSucc 3380, .ofNat 2878, .negSucc 6707, .ofNat 27313, .negSucc 76707, .ofNat 151923, .negSucc 228178, .ofNat 273589, .negSucc 277273, .ofNat 261019, .negSucc 255017, .ofNat 258459, .negSucc 228491, .ofNat 113844, .ofNat 96916, .negSucc 354869, .ofNat 573218, .negSucc 675423, .ofNat 637129, .negSucc 495158, .ofNat 319391, .negSucc 170503, .ofNat 74611, .negSucc 26333, .ofNat 7315, .negSucc 1539, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s42 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 2, .ofNat 3, .negSucc 1, .ofNat 7, .negSucc 26, .ofNat 70, .negSucc 114, .ofNat 84, .ofNat 101, .negSucc 418, .ofNat 789, .negSucc 1297, .ofNat 2531, .negSucc 5737, .ofNat 12311, .negSucc 23043, .ofNat 38830, .negSucc 62046, .ofNat 95157, .negSucc 136726, .ofNat 180554, .negSucc 221278, .ofNat 260262, .negSucc 298723, .ofNat 315950, .negSucc 257525, .ofNat 64742, .ofNat 265837, .negSucc 649518, .ofNat 948892, .negSucc 1054944, .ofNat 950126, .negSucc 708242, .ofNat 439190, .negSucc 225697, .ofNat 95129, .negSucc 32337, .ofNat 8646, .negSucc 1749, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s43 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 6, .ofNat 14, .negSucc 18, .ofNat 5, .ofNat 43, .negSucc 122, .ofNat 229, .negSucc 331, .ofNat 362, .negSucc 262, .negSucc 84, .ofNat 1254, .negSucc 4373, .ofNat 9913, .negSucc 15259, .ofNat 13854, .ofNat 440, .negSucc 24635, .ofNat 41164, .negSucc 22574, .negSucc 53445, .ofNat 183161, .negSucc 319770, .ofNat 380466, .negSucc 294099, .ofNat 69292, .ofNat 179495, .negSucc 295670, .ofNat 197927, .ofNat 53137, .negSucc 304760, .ofNat 429646, .negSucc 403144, .ofNat 287242, .negSucc 161807, .ofNat 72848, .negSucc 26080, .ofNat 7292, .negSucc 1538, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s44 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 10, .ofNat 19, .negSucc 14, .negSucc 17, .ofNat 69, .negSucc 85, .ofNat 51, .negSucc 41, .ofNat 177, .negSucc 453, .ofNat 551, .ofNat 149, .negSucc 2005, .ofNat 4444, .negSucc 6085, .ofNat 6082, .negSucc 5747, .ofNat 7866, .negSucc 11082, .ofNat 3201, .ofNat 34813, .negSucc 107107, .ofNat 178415, .negSucc 179656, .ofNat 60026, .ofNat 149961, .negSucc 333660, .ofNat 370011, .negSucc 239215, .ofNat 49125, .ofNat 52628, .negSucc 1310, .negSucc 142805, .ofNat 263410, .negSucc 288513, .ofNat 228440, .negSucc 138815, .ofNat 66029, .negSucc 24586, .ofNat 7063, .negSucc 1516, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 4, .ofNat 4, .negSucc 18, .ofNat 68, .negSucc 133, .ofNat 130, .ofNat 102, .negSucc 650, .ofNat 1316, .negSucc 1696, .ofNat 1878, .negSucc 3242, .ofNat 8441, .negSucc 19962, .ofNat 38223, .negSucc 61551, .ofNat 89427, .negSucc 125861, .ofNat 177331, .negSucc 242694, .ofNat 298807, .negSucc 292202, .ofNat 151285, .ofNat 174954, .negSucc 670523, .ofNat 1238433, .negSucc 1742344, .ofNat 2073861, .negSucc 2187153, .ofNat 2084842, .negSucc 1796500, .ofNat 1380994, .negSucc 929367, .ofNat 537203, .negSucc 262008, .ofNat 105933, .negSucc 34795, .ofNat 9045, .negSucc 1790, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 0, .ofNat 8, .negSucc 20, .ofNat 22, .ofNat 3, .negSucc 41, .ofNat 77, .negSucc 98, .ofNat 110, .negSucc 144, .ofNat 276, .negSucc 512, .ofNat 588, .ofNat 47, .negSucc 1348, .ofNat 1232, .ofNat 4134, .negSucc 16385, .ofNat 29921, .negSucc 31261, .ofNat 5409, .ofNat 53521, .negSucc 132731, .ofNat 198284, .negSucc 206392, .ofNat 132307, .negSucc 5756, .negSucc 79724, .ofNat 13250, .ofNat 249093, .negSucc 630411, .ofNat 966421, .negSucc 1108382, .ofNat 1014393, .negSucc 759635, .ofNat 469402, .negSucc 239111, .ofNat 99614, .negSucc 33438, .ofNat 8834, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s47 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 1, .ofNat 3, .negSucc 11, .ofNat 19, .negSucc 8, .negSucc 32, .ofNat 98, .negSucc 80, .negSucc 205, .ofNat 849, .negSucc 1733, .ofNat 2803, .negSucc 4448, .ofNat 7495, .negSucc 12499, .ofNat 18916, .negSucc 25181, .ofNat 30977, .negSucc 43174, .ofNat 85339, .negSucc 202518, .ofNat 445060, .negSucc 826587, .ofNat 1286399, .negSucc 1707038, .ofNat 1993580, .negSucc 2133528, .ofNat 2144658, .negSucc 1951655, .ofNat 1366606, .negSucc 266442, .negSucc 1187017, .ofNat 2540014, .negSucc 3308034, .ofNat 3285052, .negSucc 2640114, .ofNat 1754293, .negSucc 969817, .ofNat 445007, .negSucc 167967, .ofNat 51335, .negSucc 12395, .ofNat 2277, .negSucc 298, .ofNat 25, .negSucc 0]
noncomputable def poly18_47_s48 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 4, .negSucc 14, .ofNat 37, .negSucc 53, .ofNat 21, .ofNat 110, .negSucc 299, .ofNat 407, .negSucc 346, .ofNat 266, .negSucc 557, .ofNat 1737, .negSucc 4081, .ofNat 7194, .negSucc 10119, .ofNat 12414, .negSucc 15520, .ofNat 22720, .negSucc 36069, .ofNat 53516, .negSucc 73660, .ofNat 107297, .negSucc 179073, .ofNat 307445, .negSucc 483066, .ofNat 681963, .negSucc 907505, .ofNat 1196918, .negSucc 1553855, .ofNat 1877513, .negSucc 1998332, .ofNat 1812745, .negSucc 1378493, .ofNat 870557, .negSucc 452845, .ofNat 192003, .negSucc 65341, .ofNat 17437, .negSucc 3517, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly18_47_s49 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .negSucc 1, .ofNat 5, .negSucc 7, .ofNat 9, .negSucc 6, .ofNat 16, .negSucc 55, .ofNat 136, .negSucc 217, .ofNat 183, .ofNat 56, .negSucc 284, .negSucc 51, .ofNat 1282, .negSucc 2510, .ofNat 1158, .ofNat 5686, .negSucc 18772, .ofNat 37382, .negSucc 65169, .ofNat 113986, .negSucc 196747, .ofNat 313608, .negSucc 447189, .ofNat 574031, .negSucc 676609, .ofNat 734821, .negSucc 706937, .ofNat 540370, .negSucc 223994, .negSucc 169468, .ofNat 508558, .negSucc 682763, .ofNat 666559, .negSucc 518805, .ofNat 331345, .negSucc 174761, .ofNat 75690, .negSucc 26520, .ofNat 7335, .negSucc 1540, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s50 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 12, .ofNat 31, .negSucc 36, .ofNat 0, .ofNat 85, .negSucc 147, .ofNat 115, .negSucc 53, .ofNat 186, .negSucc 646, .ofNat 1044, .negSucc 166, .negSucc 3414, .ofNat 9819, .negSucc 16869, .ofNat 21595, .negSucc 24192, .ofNat 30196, .negSucc 43440, .ofNat 49991, .negSucc 11605, .negSucc 106784, .ofNat 281850, .negSucc 403428, .ofNat 332173, .negSucc 27688, .negSucc 363474, .ofNat 570210, .negSucc 391124, .negSucc 136748, .ofNat 749390, .negSucc 1143791, .ofNat 1179578, .negSucc 932295, .ofNat 587639, .negSucc 299133, .ofNat 122870, .negSucc 40291, .ofNat 10330, .negSucc 1998, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly18_47_s51 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 3, .ofNat 9, .negSucc 31, .ofNat 46, .negSucc 20, .negSucc 37, .ofNat 97, .negSucc 136, .ofNat 176, .negSucc 270, .ofNat 460, .negSucc 553, .negSucc 158, .ofNat 2828, .negSucc 7735, .ofNat 12008, .negSucc 9460, .negSucc 3937, .ofNat 21815, .negSucc 25475, .negSucc 6546, .ofNat 83248, .negSucc 189925, .ofNat 285659, .negSucc 312186, .ofNat 221076, .negSucc 17916, .negSucc 207429, .ofNat 311077, .negSucc 189246, .negSucc 133617, .ofNat 506980, .negSucc 753730, .ofNat 784264, .negSucc 634465, .ofNat 412950, .negSucc 218387, .ofNat 93589, .negSucc 32106, .ofNat 8624, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s52 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 4, .ofNat 4, .ofNat 3, .negSucc 17, .ofNat 34, .negSucc 29, .negSucc 16, .ofNat 109, .negSucc 139, .negSucc 157, .ofNat 1039, .negSucc 2543, .ofNat 4772, .negSucc 8511, .ofNat 15313, .negSucc 26334, .ofNat 40843, .negSucc 56460, .ofNat 72741, .negSucc 98643, .ofNat 164221, .negSucc 331075, .ofNat 682715, .negSucc 1275320, .ofNat 2067630, .negSucc 2900947, .ofNat 3582995, .negSucc 4006961, .ofNat 4144725, .negSucc 3878211, .ofNat 2893172, .negSucc 887161, .negSucc 2010427, .ofNat 5048105, .negSucc 7186560, .ofNat 7732650, .negSucc 6741254, .ofNat 4884534, .negSucc 2969247, .ofNat 1515771, .negSucc 646623, .ofNat 228158, .negSucc 65501, .ofNat 14926, .negSucc 2598, .ofNat 325, .negSucc 25, .ofNat 1]
noncomputable def poly18_47_s53 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 3, .ofNat 0, .ofNat 8, .negSucc 15, .ofNat 20, .negSucc 17, .ofNat 30, .negSucc 93, .ofNat 231, .negSucc 386, .ofNat 385, .negSucc 87, .negSucc 105, .negSucc 1026, .ofNat 4703, .negSucc 10132, .ofNat 13096, .negSucc 7834, .negSucc 7876, .ofNat 31663, .negSucc 66844, .ofNat 135938, .negSucc 275597, .ofNat 506683, .negSucc 806154, .ofNat 1113711, .negSucc 1368264, .ofNat 1531578, .negSucc 1575220, .ofNat 1465410, .negSucc 1189454, .ofNat 800413, .negSucc 411825, .ofNat 129751, .ofNat 10811, .negSucc 45801, .ofNat 34063, .negSucc 15980, .ofNat 5315, .negSucc 1264, .ofNat 207, .negSucc 20, .ofNat 1]
noncomputable def poly18_47_s54 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 8, .ofNat 9, .ofNat 7, .negSucc 43, .ofNat 81, .negSucc 68, .negSucc 9, .ofNat 113, .negSucc 194, .ofNat 280, .negSucc 462, .ofNat 770, .negSucc 778, .negSucc 864, .ofNat 6356, .negSucc 16903, .ofNat 29171, .negSucc 33831, .ofNat 22105, .ofNat 1261, .negSucc 11583, .negSucc 24288, .ofNat 124931, .negSucc 276846, .ofNat 430228, .negSucc 505355, .ofNat 415639, .negSucc 118845, .negSucc 322974, .ofNat 736609, .negSucc 925413, .ofNat 801516, .negSucc 449254, .ofNat 60362, .ofNat 199483, .negSucc 279166, .ofNat 231328, .negSucc 141211, .ofNat 66840, .negSucc 24749, .ofNat 7082, .negSucc 1517, .ofNat 230, .negSucc 21, .ofNat 1]
noncomputable def poly18_47_s55 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 13, .ofNat 19, .negSucc 0, .negSucc 53, .ofNat 128, .negSucc 151, .ofNat 66, .ofNat 101, .negSucc 268, .ofNat 442, .negSucc 758, .ofNat 1272, .negSucc 1313, .negSucc 1345, .ofNat 10590, .negSucc 29599, .ofNat 55502, .negSucc 75365, .ofNat 72519, .negSucc 45335, .ofNat 22862, .negSucc 55922, .ofNat 184356, .negSucc 405450, .ofNat 661718, .negSucc 843093, .ofNat 803371, .negSucc 414337, .negSucc 337590, .ofNat 1277686, .negSucc 2087112, .ofNat 2472817, .negSucc 2340623, .ofNat 1830690, .negSucc 1199390, .ofNat 660913, .negSucc 305592, .ofNat 117586, .negSucc 37084, .ofNat 9356, .negSucc 1816, .ofNat 255, .negSucc 22, .ofNat 1]
noncomputable def poly18_47_s56 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 19, .ofNat 34, .negSucc 18, .negSucc 55, .ofNat 185, .negSucc 281, .ofNat 225, .ofNat 13, .negSucc 330, .ofNat 678, .negSucc 1216, .ofNat 2070, .negSucc 2350, .negSucc 1291, .ofNat 15305, .negSucc 46529, .ofNat 94529, .negSucc 143230, .ofNat 164467, .negSucc 142346, .ofNat 103905, .negSucc 122002, .ofNat 275415, .negSucc 593479, .ofNat 1021812, .negSucc 1412321, .ofNat 1528841, .negSucc 1097561, .negSucc 56714, .ofNat 1833379, .negSucc 3789888, .ofNat 5305817, .negSucc 5903293, .ofNat 5492387, .negSucc 4368592, .ofNat 2999867, .negSucc 1782593, .ofNat 913305, .negSucc 399807, .ofNat 147387, .negSucc 44821, .ofNat 10927, .negSucc 2048, .ofNat 277, .negSucc 23, .ofNat 1]

noncomputable def poly18_47 : ℕ → List ℤ
  | 0 => poly18_47_s0
  | 1 => poly18_47_s1
  | 2 => poly18_47_s2
  | 3 => poly18_47_s3
  | 4 => poly18_47_s4
  | 5 => poly18_47_s5
  | 6 => poly18_47_s6
  | 7 => poly18_47_s7
  | 8 => poly18_47_s8
  | 9 => poly18_47_s9
  | 10 => poly18_47_s10
  | 11 => poly18_47_s11
  | 12 => poly18_47_s12
  | 13 => poly18_47_s13
  | 14 => poly18_47_s14
  | 15 => poly18_47_s15
  | 16 => poly18_47_s16
  | 17 => poly18_47_s17
  | 18 => poly18_47_s18
  | 19 => poly18_47_s19
  | 20 => poly18_47_s20
  | 21 => poly18_47_s21
  | 22 => poly18_47_s22
  | 23 => poly18_47_s23
  | 24 => poly18_47_s24
  | 25 => poly18_47_s25
  | 26 => poly18_47_s26
  | 27 => poly18_47_s27
  | 28 => poly18_47_s28
  | 29 => poly18_47_s29
  | 30 => poly18_47_s30
  | 31 => poly18_47_s31
  | 32 => poly18_47_s32
  | 33 => poly18_47_s33
  | 34 => poly18_47_s34
  | 35 => poly18_47_s35
  | 36 => poly18_47_s36
  | 37 => poly18_47_s37
  | 38 => poly18_47_s38
  | 39 => poly18_47_s39
  | 40 => poly18_47_s40
  | 41 => poly18_47_s41
  | 42 => poly18_47_s42
  | 43 => poly18_47_s43
  | 44 => poly18_47_s44
  | 45 => poly18_47_s45
  | 46 => poly18_47_s46
  | 47 => poly18_47_s47
  | 48 => poly18_47_s48
  | 49 => poly18_47_s49
  | 50 => poly18_47_s50
  | 51 => poly18_47_s51
  | 52 => poly18_47_s52
  | 53 => poly18_47_s53
  | 54 => poly18_47_s54
  | 55 => poly18_47_s55
  | 56 => poly18_47_s56
  | 57 => []
  | 58 => polyD18_47
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit18_47 : OrbitCert where
  a := 18
  b := 47
  k := 3
  n := 57
  node := node18_47
  win := winIdx18_47
  lose := loseIdx18_47
  dist := dist18_47
  poly := poly18_47
  polyD := polyD18_47

theorem orbit18_47_graph : orbit18_47.checkGraph = true := by
  decide +kernel

theorem orbit18_47_harmonic_part1 :
    (List.range' 0 20).all orbit18_47.harmonicAt = true := by
  decide +kernel

theorem orbit18_47_harmonic_part2 :
    (List.range' 20 20).all orbit18_47.harmonicAt = true := by
  decide +kernel

theorem orbit18_47_harmonic_part3 :
    (List.range' 40 17).all orbit18_47.harmonicAt = true := by
  decide +kernel

theorem orbit18_47_harmonic : ∀ i < orbit18_47.n, orbit18_47.harmonicAt i = true := by
  intro i hi
  have hn : orbit18_47.n = 57 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 57)) with h | h | h
  · exact range'_all_apply orbit18_47_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit18_47_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit18_47_harmonic_part3 (by omega) (by omega)

theorem orbit18_47_excess :
    zpolyEq (orbit18_47.excessPoly 30 51 8)
      (zpolyShift 3 (zpolyMulOneSub2W polyR18_47)) = true := by
  decide +kernel

theorem polyR18_47_bern : bernCert polyR18_47 bernR18_47 = true := by
  decide +kernel

theorem polyD18_47_bern : bernCert polyD18_47 bernD18_47 = true := by
  decide +kernel

theorem polyR18_47_quarter : homogQuarter polyR18_47 = (2416004032331893158856350900, 47) := by
  decide +kernel

theorem polyD18_47_quarter : homogQuarter polyD18_47 = (16223073551494815433076776660, 47) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{18/47} ⊆ S_{18/47}`: the cap is obstructed. -/
theorem coarseGrid_subset_18_47 :
    CoarseGrid 47 ⊆ ReachableOneSubL ((18 : ℝ) / 47) := by
  have hmem : (18, 47) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (18, 47) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 18/47`. -/
theorem no_schweinsberg_18_47 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((18 : ℝ) / 47) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 18) (b := 47)
    (by omega) (by omega) coarseGrid_subset_18_47

theorem fortune_18_47_mem :
    ((201 : ℝ) / 376) ∈ Set.Ioo ((18 : ℝ) / 47) (1 - ((18 : ℝ) / 47)) := by
  constructor <;> norm_num

theorem stake_18_47_lt_boldStake :
    ((143 : ℝ) / 376) < boldStake ((18 : ℝ) / 47) ((201 : ℝ) / 376) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_18_47 :
    IsValidStake ((18 : ℝ) / 47) ((201 : ℝ) / 376) ((143 : ℝ) / 376) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR18_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR18_47 w :=
  zpolyEval_pos_of_bernCert polyR18_47_bern hw

lemma polyD18_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD18_47 w :=
  zpolyEval_pos_of_bernCert polyD18_47_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 18/47` at
`(201/376, 143/376)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_18_47_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((18 : ℝ) / 47) w Q) :
    bellmanExcess w Q ((201 : ℝ) / 376) ((143 : ℝ) / 376) =
      w ^ 3 * (1 - 2 * w) * zpolyEval polyR18_47 w / zpolyEval polyD18_47 w :=
  orbit18_47.excess_eq orbit18_47_graph orbit18_47_harmonic
    (ix := 30) (ip := 51) (im := 8) (by decide) (by decide) (by decide)
    orbit18_47_excess
    (by rw [show orbit18_47.a = 18 from rfl, show orbit18_47.b = 47 from rfl]; norm_num)
    (by rw [show orbit18_47.node 30 = 201 from rfl, show orbit18_47.M = 376 from rfl]; norm_num)
    (by rw [show orbit18_47.node 51 = 344 from rfl, show orbit18_47.M = 376 from rfl]; norm_num)
    (by rw [show orbit18_47.node 8 = 58 from rfl, show orbit18_47.M = 376 from rfl]; norm_num)
    hw (polyD18_47_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_18_47_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((18 : ℝ) / 47) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((201 : ℝ) / 376) ((143 : ℝ) / 376) =
      120800201616594657942817545 / 103827670729566818771691370624 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_18_47_eq_rat hw hQ, zpolyEval_quarter polyR18_47_quarter,
    zpolyEval_quarter polyD18_47_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `143/376` strictly beats bold play at `201/376`. -/
theorem bellmanExcess_18_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((18 : ℝ) / 47) w Q) :
    0 < bellmanExcess w Q ((201 : ℝ) / 376) ((143 : ℝ) / 376) := by
  rw [bellmanExcess_18_47_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR18_47_pos hw
  have hD_pos := polyD18_47_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (18/47) w` has strictly positive
one-step Bellman excess at `(201/376, 143/376)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_18_47_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((18 : ℝ) / 47) w) ((201 : ℝ) / 376) ((143 : ℝ) / 376) :=
  bellmanExcess_18_47_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 18/47` (used in `Sturm50`). -/
theorem witness_18_47 :
    ∃ x s : ℝ, x ∈ DyadicOver 47 ∧ s ∈ DyadicOver 47 ∧
      0 < s ∧ s < boldStake ((18 : ℝ) / 47) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((18 : ℝ) / 47) w) x s :=
  ⟨((201 : ℝ) / 376), ((143 : ℝ) / 376),
    ⟨3, 201, by push_cast; norm_num⟩,
    ⟨3, 143, by push_cast; norm_num⟩,
    by norm_num, stake_18_47_lt_boldStake, fun _ hw => boldValue_18_47_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 18/47` (used in `Sturm50`). -/
theorem valid_witness_18_47 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((18 : ℝ) / 47) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((18 : ℝ) / 47) w) x s :=
  ⟨((201 : ℝ) / 376), ⟨by norm_num, by norm_num⟩, ((143 : ℝ) / 376), isValidStake_18_47,
    fun _ hw => boldValue_18_47_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

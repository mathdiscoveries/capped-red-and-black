module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 14/47`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 20/47` and stake `s = 13/47` (bold stake `14/47`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 42 states `node i / 47`
(`47 = 2^0 · 47`). Each state's bold value is `poly i / D` with `D` of degree
42; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 37. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node14_47 : ℕ → ℕ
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
  | 10 => 12
  | 11 => 13
  | 12 => 14
  | 13 => 15
  | 14 => 16
  | 15 => 17
  | 16 => 18
  | 17 => 19
  | 18 => 20
  | 19 => 21
  | 20 => 23
  | 21 => 24
  | 22 => 26
  | 23 => 27
  | 24 => 28
  | 25 => 29
  | 26 => 30
  | 27 => 31
  | 28 => 32
  | 29 => 33
  | 30 => 34
  | 31 => 35
  | 32 => 37
  | 33 => 38
  | 34 => 39
  | 35 => 40
  | 36 => 41
  | 37 => 42
  | 38 => 43
  | 39 => 44
  | 40 => 45
  | 41 => 46
  | 42 => 0
  | 43 => 47
  | _ => 0

noncomputable def winIdx14_47 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 21
  | 11 => 22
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
  | 22 => 35
  | 23 => 36
  | 24 => 37
  | 25 => 38
  | 26 => 39
  | 27 => 40
  | 28 => 41
  | 29 => 43
  | 30 => 43
  | 31 => 43
  | 32 => 43
  | 33 => 43
  | 34 => 43
  | 35 => 43
  | 36 => 43
  | 37 => 43
  | 38 => 43
  | 39 => 43
  | 40 => 43
  | 41 => 43
  | _ => 42

noncomputable def loseIdx14_47 : ℕ → ℕ
  | 0 => 42
  | 1 => 42
  | 2 => 42
  | 3 => 42
  | 4 => 42
  | 5 => 42
  | 6 => 42
  | 7 => 42
  | 8 => 42
  | 9 => 42
  | 10 => 42
  | 11 => 42
  | 12 => 42
  | 13 => 0
  | 14 => 1
  | 15 => 2
  | 16 => 3
  | 17 => 4
  | 18 => 5
  | 19 => 6
  | 20 => 8
  | 21 => 9
  | 22 => 10
  | 23 => 11
  | 24 => 12
  | 25 => 13
  | 26 => 14
  | 27 => 15
  | 28 => 16
  | 29 => 17
  | 30 => 19
  | 31 => 20
  | 32 => 23
  | 33 => 25
  | 34 => 27
  | 35 => 29
  | 36 => 31
  | 37 => 32
  | 38 => 34
  | 39 => 36
  | 40 => 38
  | 41 => 40
  | _ => 42

noncomputable def dist14_47 : ℕ → ℕ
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
  | _ => 0

/-- Common denominator `D` (degree 42) of every orbit value. -/
noncomputable def polyD14_47 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 28, .negSucc 74, .ofNat 144, .negSucc 190, .ofNat 130, .ofNat 146, .negSucc 755, .ofNat 1900, .negSucc 3927, .ofNat 7205, .negSucc 11657, .ofNat 16353, .negSucc 19701, .ofNat 20462, .negSucc 18836, .ofNat 16852, .negSucc 17938, .ofNat 26189, .negSucc 45130, .ofNat 75488, .negSucc 112764, .ofNat 147394, .negSucc 169201, .ofNat 174205, .negSucc 169239, .ofNat 170760, .negSucc 196342, .ofNat 251140, .negSucc 317979, .ofNat 362740, .negSucc 356053, .ofNat 294780, .negSucc 203644, .ofNat 116298, .negSucc 54264, .ofNat 20349, .negSucc 5984, .ofNat 1330, .negSucc 209, .ofNat 21, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 37). -/
noncomputable def polyR14_47 : List ℤ := [.ofNat 1, .negSucc 7, .ofNat 29, .negSucc 55, .ofNat 29, .ofNat 174, .negSucc 662, .ofNat 1390, .negSucc 2025, .ofNat 1875, .ofNat 339, .negSucc 6807, .ofNat 20486, .negSucc 43721, .ofNat 76205, .negSucc 114168, .ofNat 152009, .negSucc 184694, .ofNat 208654, .negSucc 222059, .ofNat 227348, .negSucc 233747, .ofNat 252269, .negSucc 282233, .ofNat 303171, .negSucc 286742, .ofNat 222125, .negSucc 129197, .ofNat 44376, .ofNat 6596, .negSucc 22437, .ofNat 18258, .negSucc 9500, .ofNat 3514, .negSucc 929, .ofNat 169, .negSucc 18, .ofNat 1]

noncomputable def bernR14_47 : List ℕ := [1769222895, 73385957458, 1481183076724, 19381624804912, 184827951524864, 1368998091077728, 8196552675377024, 40762989422664960, 171716013069087744, 621757810061359104, 1956921189918711808, 5400997604718012416, 13162142727355330560, 28477986630568239104, 54941167115981488128, 94831448440578670592, 146817580307862257664, 204252947753922461696, 255642940045919256576, 288018421414372573184, 292090383934040309760, 266475911511411785728, 218429033007150006272, 160568037942002450432, 105578658847342460928, 61883908576583352320, 32193122161248960512, 14781816331531452416, 5948954197784264704, 2080008853860122624, 624732847520874496, 158832514138374144, 33516756546879488, 5712315093614592, 755467567497216, 72739566125056, 4535485464576, 137438953472]

noncomputable def bernD14_47 : List ℕ := [614566562241, 25811795614122, 530482327228552, 7108844820088720, 69835370443756368, 536087024721386272, 3347331549815048384, 17473312506494262528, 77781621545692881664, 299696329172805609472, 1011114983738108037120, 3014346210620906446848, 7998932570161021288448, 19005736419219553910784, 40629262863522000158720, 78449965249005463273472, 137252287936110354104320, 218130460097614047739904, 315528439882899108921344, 416031556034838964207616, 500521262370758291619840, 549775349291799080337408, 551435201659660631277568, 504957103719032937250816, 421882429614148861034496, 321252323018265363218432, 222619050343904468533248, 140109259770514819252224, 79881290839394795651072, 41124899220835388096512, 19042696507295902203904, 7892366489963785617408, 2910393877875352666112, 947907177304802983936, 270187863542224388096, 66621370849533362176, 13999215416187027456, 2457505932297371648, 350627111272185856, 39057401797672960, 3186384697294848, 169324790677504, 4398046511104]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly14_47_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 19, .ofNat 75, .negSucc 181, .ofNat 282, .negSucc 158, .negSucc 560, .ofNat 2310, .negSucc 5506, .ofNat 10678, .negSucc 18503, .ofNat 29213, .negSucc 41328, .ofNat 51215, .negSucc 55097, .ofNat 52932, .negSucc 50630, .ofNat 57753, .negSucc 81502, .ofNat 120480, .negSucc 161263, .ofNat 180879, .negSucc 157957, .ofNat 89193, .ofNat 2298, .negSucc 78615, .ofNat 112213, .negSucc 102425, .ofNat 69733, .negSucc 36819, .ofNat 15162, .negSucc 4806, .ofNat 1138, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 19, .ofNat 75, .negSucc 181, .ofNat 282, .negSucc 158, .negSucc 560, .ofNat 2310, .negSucc 5506, .ofNat 10678, .negSucc 18503, .ofNat 29213, .negSucc 41328, .ofNat 51215, .negSucc 55097, .ofNat 52932, .negSucc 50630, .ofNat 57753, .negSucc 81502, .ofNat 120480, .negSucc 161263, .ofNat 180879, .negSucc 157957, .ofNat 89193, .ofNat 2298, .negSucc 78615, .ofNat 112213, .negSucc 102425, .ofNat 69733, .negSucc 36819, .ofNat 15162, .negSucc 4806, .ofNat 1138, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 9, .negSucc 9, .ofNat 1, .ofNat 11, .ofNat 4, .negSucc 28, .negSucc 188, .ofNat 1360, .negSucc 4570, .ofNat 10568, .negSucc 18488, .ofNat 24892, .negSucc 24191, .ofNat 10882, .ofNat 17359, .negSucc 57165, .ofNat 98766, .negSucc 127985, .ofNat 132137, .negSucc 109309, .ofNat 75494, .negSucc 60046, .ofNat 86420, .negSucc 150857, .ofNat 219906, .negSucc 253187, .ofNat 232703, .negSucc 172624, .ofNat 103700, .negSucc 50217, .ofNat 19361, .negSucc 5812, .ofNat 1311, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 19, .ofNat 75, .negSucc 181, .ofNat 282, .negSucc 158, .negSucc 560, .ofNat 2310, .negSucc 5506, .ofNat 10678, .negSucc 18503, .ofNat 29213, .negSucc 41328, .ofNat 51215, .negSucc 55097, .ofNat 52932, .negSucc 50630, .ofNat 57753, .negSucc 81502, .ofNat 120480, .negSucc 161263, .ofNat 180879, .negSucc 157957, .ofNat 89193, .ofNat 2298, .negSucc 78615, .ofNat 112213, .negSucc 102425, .ofNat 69733, .negSucc 36819, .ofNat 15162, .negSucc 4806, .ofNat 1138, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 22, .negSucc 49, .ofNat 68, .negSucc 26, .negSucc 70, .ofNat 24, .ofNat 635, .negSucc 2332, .ofNat 4785, .negSucc 6489, .ofNat 5046, .ofNat 1918, .negSucc 16174, .ofNat 38956, .negSucc 70259, .ofNat 106566, .negSucc 139715, .ofNat 161550, .negSucc 173193, .ofNat 189150, .negSucc 227729, .ofNat 293908, .negSucc 371359, .ofNat 431813, .negSucc 452009, .ofNat 423977, .negSucc 355103, .ofNat 263243, .negSucc 170238, .ofNat 94299, .negSucc 43811, .ofNat 16665, .negSucc 5035, .ofNat 1160, .negSucc 190, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 9, .negSucc 9, .ofNat 1, .ofNat 11, .ofNat 4, .negSucc 28, .negSucc 188, .ofNat 1360, .negSucc 4570, .ofNat 10568, .negSucc 18488, .ofNat 24892, .negSucc 24191, .ofNat 10882, .ofNat 17359, .negSucc 57165, .ofNat 98766, .negSucc 127985, .ofNat 132137, .negSucc 109309, .ofNat 75494, .negSucc 60046, .ofNat 86420, .negSucc 150857, .ofNat 219906, .negSucc 253187, .ofNat 232703, .negSucc 172624, .ofNat 103700, .negSucc 50217, .ofNat 19361, .negSucc 5812, .ofNat 1311, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 10, .ofNat 34, .negSucc 65, .ofNat 83, .negSucc 74, .ofNat 141, .negSucc 536, .ofNat 1578, .negSucc 3508, .ofNat 6703, .negSucc 12202, .ofNat 21904, .negSucc 37588, .ofNat 59366, .negSucc 85212, .ofNat 112001, .negSucc 135854, .ofNat 150808, .negSucc 149283, .ofNat 127984, .negSucc 94531, .ofNat 64477, .negSucc 46878, .ofNat 32471, .negSucc 372, .negSucc 59420, .ofNat 130411, .negSucc 179293, .ofNat 182902, .negSucc 145622, .ofNat 92089, .negSucc 46342, .ofNat 18392, .negSucc 5641, .ofNat 1292, .negSucc 207, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 19, .ofNat 75, .negSucc 181, .ofNat 282, .negSucc 158, .negSucc 560, .ofNat 2310, .negSucc 5506, .ofNat 10678, .negSucc 18503, .ofNat 29213, .negSucc 41328, .ofNat 51215, .negSucc 55097, .ofNat 52932, .negSucc 50630, .ofNat 57753, .negSucc 81502, .ofNat 120480, .negSucc 161263, .ofNat 180879, .negSucc 157957, .ofNat 89193, .ofNat 2298, .negSucc 78615, .ofNat 112213, .negSucc 102425, .ofNat 69733, .negSucc 36819, .ofNat 15162, .negSucc 4806, .ofNat 1138, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 26, .ofNat 100, .negSucc 244, .ofNat 425, .negSucc 493, .ofNat 198, .ofNat 828, .negSucc 3141, .ofNat 7616, .negSucc 15294, .ofNat 26797, .negSucc 41620, .ofNat 58133, .negSucc 74396, .ofNat 89011, .negSucc 101219, .ofNat 110864, .negSucc 119031, .ofNat 128441, .negSucc 141099, .ofNat 153605, .negSucc 156033, .ofNat 140174, .negSucc 111692, .ofNat 90833, .negSucc 95278, .ofNat 121265, .negSucc 144932, .ofNat 143732, .negSucc 114905, .ofNat 73713, .negSucc 37794, .ofNat 15333, .negSucc 4825, .ofNat 1139, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 22, .negSucc 49, .ofNat 68, .negSucc 26, .negSucc 70, .ofNat 24, .ofNat 635, .negSucc 2332, .ofNat 4785, .negSucc 6489, .ofNat 5046, .ofNat 1918, .negSucc 16174, .ofNat 38956, .negSucc 70259, .ofNat 106566, .negSucc 139715, .ofNat 161550, .negSucc 173193, .ofNat 189150, .negSucc 227729, .ofNat 293908, .negSucc 371359, .ofNat 431813, .negSucc 452009, .ofNat 423977, .negSucc 355103, .ofNat 263243, .negSucc 170238, .ofNat 94299, .negSucc 43811, .ofNat 16665, .negSucc 5035, .ofNat 1160, .negSucc 190, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 9, .negSucc 9, .ofNat 1, .ofNat 11, .ofNat 4, .negSucc 28, .negSucc 188, .ofNat 1360, .negSucc 4570, .ofNat 10568, .negSucc 18488, .ofNat 24892, .negSucc 24191, .ofNat 10882, .ofNat 17359, .negSucc 57165, .ofNat 98766, .negSucc 127985, .ofNat 132137, .negSucc 109309, .ofNat 75494, .negSucc 60046, .ofNat 86420, .negSucc 150857, .ofNat 219906, .negSucc 253187, .ofNat 232703, .negSucc 172624, .ofNat 103700, .negSucc 50217, .ofNat 19361, .negSucc 5812, .ofNat 1311, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 50, .negSucc 129, .ofNat 240, .negSucc 288, .ofNat 102, .ofNat 516, .negSucc 1678, .ofNat 3393, .negSucc 5575, .ofNat 7934, .negSucc 9619, .ofNat 9211, .negSucc 5838, .ofNat 1313, .negSucc 1083, .ofNat 11461, .negSucc 33612, .ofNat 59397, .negSucc 74388, .ofNat 67298, .negSucc 37615, .negSucc 6291, .ofNat 56673, .negSucc 112326, .ofNat 173364, .negSucc 231018, .ofNat 266382, .negSucc 262560, .ofNat 218967, .negSucc 153225, .ofNat 89164, .negSucc 42636, .ofNat 16473, .negSucc 5015, .ofNat 1159, .negSucc 190, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 10, .ofNat 34, .negSucc 65, .ofNat 83, .negSucc 74, .ofNat 141, .negSucc 536, .ofNat 1578, .negSucc 3508, .ofNat 6703, .negSucc 12202, .ofNat 21904, .negSucc 37588, .ofNat 59366, .negSucc 85212, .ofNat 112001, .negSucc 135854, .ofNat 150808, .negSucc 149283, .ofNat 127984, .negSucc 94531, .ofNat 64477, .negSucc 46878, .ofNat 32471, .negSucc 372, .negSucc 59420, .ofNat 130411, .negSucc 179293, .ofNat 182902, .negSucc 145622, .ofNat 92089, .negSucc 46342, .ofNat 18392, .negSucc 5641, .ofNat 1292, .negSucc 207, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 27, .negSucc 43, .ofNat 43, .negSucc 13, .negSucc 26, .ofNat 93, .negSucc 336, .ofNat 1083, .negSucc 2632, .ofNat 5084, .negSucc 8600, .ofNat 14039, .negSucc 22814, .ofNat 35149, .negSucc 47911, .ofNat 55053, .negSucc 51696, .ofNat 38648, .negSucc 22998, .ofNat 14863, .negSucc 23337, .ofNat 51885, .negSucc 91636, .ofNat 118223, .negSucc 102881, .ofNat 36165, .ofNat 57435, .negSucc 133250, .ofNat 159016, .negSucc 135574, .ofNat 88741, .negSucc 45491, .ofNat 18237, .negSucc 5623, .ofNat 1291, .negSucc 207, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 19, .ofNat 75, .negSucc 181, .ofNat 282, .negSucc 158, .negSucc 560, .ofNat 2310, .negSucc 5506, .ofNat 10678, .negSucc 18503, .ofNat 29213, .negSucc 41328, .ofNat 51215, .negSucc 55097, .ofNat 52932, .negSucc 50630, .ofNat 57753, .negSucc 81502, .ofNat 120480, .negSucc 161263, .ofNat 180879, .negSucc 157957, .ofNat 89193, .ofNat 2298, .negSucc 78615, .ofNat 112213, .negSucc 102425, .ofNat 69733, .negSucc 36819, .ofNat 15162, .negSucc 4806, .ofNat 1138, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 17, .ofNat 59, .negSucc 122, .ofNat 167, .negSucc 108, .negSucc 121, .ofNat 571, .negSucc 1353, .ofNat 2817, .negSucc 5521, .ofNat 9995, .negSucc 16501, .ofNat 25035, .negSucc 35033, .ofNat 44333, .negSucc 48173, .ofNat 40323, .negSucc 16883, .negSucc 19825, .ofNat 60710, .negSucc 92820, .ofNat 103757, .negSucc 87427, .ofNat 51198, .negSucc 17991, .ofNat 14530, .negSucc 49971, .ofNat 105083, .negSucc 145788, .ofNat 149519, .negSucc 119355, .ofNat 75772, .negSucc 38437, .ofNat 15467, .negSucc 4842, .ofNat 1140, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 26, .ofNat 100, .negSucc 244, .ofNat 425, .negSucc 493, .ofNat 198, .ofNat 828, .negSucc 3141, .ofNat 7616, .negSucc 15294, .ofNat 26797, .negSucc 41620, .ofNat 58133, .negSucc 74396, .ofNat 89011, .negSucc 101219, .ofNat 110864, .negSucc 119031, .ofNat 128441, .negSucc 141099, .ofNat 153605, .negSucc 156033, .ofNat 140174, .negSucc 111692, .ofNat 90833, .negSucc 95278, .ofNat 121265, .negSucc 144932, .ofNat 143732, .negSucc 114905, .ofNat 73713, .negSucc 37794, .ofNat 15333, .negSucc 4825, .ofNat 1139, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 22, .negSucc 53, .ofNat 96, .negSucc 112, .ofNat 39, .ofNat 203, .negSucc 635, .ofNat 1156, .negSucc 1524, .ofNat 1556, .negSucc 1458, .ofNat 2063, .negSucc 4643, .ofNat 10627, .negSucc 21658, .ofNat 39697, .negSucc 65798, .ofNat 97519, .negSucc 128094, .ofNat 151140, .negSucc 168273, .ofNat 190324, .negSucc 227483, .ofNat 278035, .negSucc 328988, .ofNat 366909, .negSucc 384267, .ofNat 375950, .negSucc 336842, .ofNat 268294, .negSucc 184398, .ofNat 106625, .negSucc 50731, .ofNat 19418, .negSucc 5815, .ofNat 1311, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 22, .negSucc 49, .ofNat 68, .negSucc 26, .negSucc 70, .ofNat 24, .ofNat 635, .negSucc 2332, .ofNat 4785, .negSucc 6489, .ofNat 5046, .ofNat 1918, .negSucc 16174, .ofNat 38956, .negSucc 70259, .ofNat 106566, .negSucc 139715, .ofNat 161550, .negSucc 173193, .ofNat 189150, .negSucc 227729, .ofNat 293908, .negSucc 371359, .ofNat 431813, .negSucc 452009, .ofNat 423977, .negSucc 355103, .ofNat 263243, .negSucc 170238, .ofNat 94299, .negSucc 43811, .ofNat 16665, .negSucc 5035, .ofNat 1160, .negSucc 190, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 5, .ofNat 24, .negSucc 64, .ofNat 118, .negSucc 93, .negSucc 225, .ofNat 1172, .negSucc 3027, .ofNat 5845, .negSucc 9398, .ofNat 13236, .negSucc 16337, .ofNat 16246, .negSucc 8640, .negSucc 10979, .ofNat 43660, .negSucc 84593, .ofNat 125292, .negSucc 158702, .ofNat 181711, .negSucc 193376, .ofNat 194584, .negSucc 192377, .ofNat 200771, .negSucc 228465, .ofNat 262029, .negSucc 267495, .ofNat 217701, .negSucc 120448, .ofNat 16438, .ofNat 52355, .negSucc 71841, .ofNat 57188, .negSucc 32775, .ofNat 14174, .negSucc 4634, .ofNat 1119, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 4, .ofNat 18, .negSucc 52, .ofNat 144, .negSucc 360, .ofNat 823, .negSucc 1664, .ofNat 2958, .negSucc 4627, .ofNat 6490, .negSucc 8401, .ofNat 10397, .negSucc 12648, .ofNat 15402, .negSucc 19055, .ofNat 24077, .negSucc 29905, .ofNat 33058, .negSucc 26762, .ofNat 4464, .ofNat 34545, .negSucc 82710, .ofNat 128253, .negSucc 163061, .ofNat 188857, .negSucc 216554, .ofNat 256537, .negSucc 304883, .ofNat 339239, .negSucc 333341, .ofNat 279395, .negSucc 195908, .ofNat 113392, .negSucc 53466, .ofNat 20197, .negSucc 5966, .ofNat 1329, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 3, .ofNat 9, .negSucc 9, .ofNat 1, .ofNat 11, .ofNat 4, .negSucc 28, .negSucc 188, .ofNat 1360, .negSucc 4570, .ofNat 10568, .negSucc 18488, .ofNat 24892, .negSucc 24191, .ofNat 10882, .ofNat 17359, .negSucc 57165, .ofNat 98766, .negSucc 127985, .ofNat 132137, .negSucc 109309, .ofNat 75494, .negSucc 60046, .ofNat 86420, .negSucc 150857, .ofNat 219906, .negSucc 253187, .ofNat 232703, .negSucc 172624, .ofNat 103700, .negSucc 50217, .ofNat 19361, .negSucc 5812, .ofNat 1311, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 12, .ofNat 50, .negSucc 129, .ofNat 240, .negSucc 288, .ofNat 102, .ofNat 516, .negSucc 1678, .ofNat 3393, .negSucc 5575, .ofNat 7934, .negSucc 9619, .ofNat 9211, .negSucc 5838, .ofNat 1313, .negSucc 1083, .ofNat 11461, .negSucc 33612, .ofNat 59397, .negSucc 74388, .ofNat 67298, .negSucc 37615, .negSucc 6291, .ofNat 56673, .negSucc 112326, .ofNat 173364, .negSucc 231018, .ofNat 266382, .negSucc 262560, .ofNat 218967, .negSucc 153225, .ofNat 89164, .negSucc 42636, .ofNat 16473, .negSucc 5015, .ofNat 1159, .negSucc 190, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 11, .ofNat 41, .negSucc 85, .ofNat 89, .ofNat 112, .negSucc 779, .ofNat 2242, .negSucc 4915, .ofNat 9472, .negSucc 16892, .ofNat 28073, .negSucc 43020, .ofNat 60501, .negSucc 78770, .ofNat 96673, .negSucc 113492, .ofNat 127735, .negSucc 137300, .ofNat 142190, .negSucc 146225, .ofNat 153369, .negSucc 160476, .ofNat 155302, .negSucc 126253, .ofNat 78298, .negSucc 38450, .ofNat 39120, .negSucc 89324, .ofNat 161511, .negSucc 210498, .ofNat 208284, .negSucc 161722, .ofNat 99963, .negSucc 49265, .ofNat 19191, .negSucc 5793, .ofNat 1310, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 10, .ofNat 34, .negSucc 65, .ofNat 83, .negSucc 74, .ofNat 141, .negSucc 536, .ofNat 1578, .negSucc 3508, .ofNat 6703, .negSucc 12202, .ofNat 21904, .negSucc 37588, .ofNat 59366, .negSucc 85212, .ofNat 112001, .negSucc 135854, .ofNat 150808, .negSucc 149283, .ofNat 127984, .negSucc 94531, .ofNat 64477, .negSucc 46878, .ofNat 32471, .negSucc 372, .negSucc 59420, .ofNat 130411, .negSucc 179293, .ofNat 182902, .negSucc 145622, .ofNat 92089, .negSucc 46342, .ofNat 18392, .negSucc 5641, .ofNat 1292, .negSucc 207, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 9, .ofNat 27, .negSucc 43, .ofNat 40, .ofNat 9, .negSucc 121, .ofNat 350, .negSucc 800, .ofNat 1524, .negSucc 2230, .ofNat 2213, .negSucc 783, .negSucc 2145, .ofNat 6367, .negSucc 12567, .ofNat 22630, .negSucc 37490, .ofNat 54616, .negSucc 69381, .ofNat 80564, .negSucc 93520, .ofNat 115918, .negSucc 150097, .ofNat 190107, .negSucc 223919, .ofNat 235955, .negSucc 210985, .ofNat 144330, .negSucc 52336, .negSucc 31812, .ofNat 79064, .negSucc 83417, .ofNat 61061, .negSucc 33744, .ofNat 14345, .negSucc 4653, .ofNat 1120, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 19, .ofNat 75, .negSucc 184, .ofNat 305, .negSucc 253, .negSucc 303, .ofNat 1846, .negSucc 5065, .ofNat 11080, .negSucc 21374, .ofNat 37030, .negSucc 57513, .ofNat 80397, .negSucc 102814, .ofNat 123474, .negSucc 143174, .ofNat 164066, .negSucc 189532, .ofNat 224043, .negSucc 269647, .ofNat 320135, .negSucc 359940, .ofNat 370937, .negSucc 339844, .ofNat 260221, .negSucc 134937, .negSucc 15530, .ofNat 150647, .negSucc 227648, .ofNat 229801, .negSucc 176965, .ofNat 107691, .negSucc 52171, .ofNat 19989, .negSucc 5945, .ofNat 1328, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 17, .ofNat 58, .negSucc 117, .ofNat 154, .negSucc 89, .negSucc 132, .ofNat 561, .negSucc 1346, .ofNat 2850, .negSucc 5361, .ofNat 8446, .negSucc 10570, .ofNat 9896, .negSucc 5976, .ofNat 952, .ofNat 910, .ofNat 5249, .negSucc 23360, .ofNat 54699, .negSucc 95221, .ofNat 133931, .negSucc 156365, .ofNat 154019, .negSucc 133605, .ofNat 117549, .negSucc 131936, .ofNat 187306, .negSucc 265680, .ofNat 327305, .negSucc 336371, .ofNat 285972, .negSucc 200552, .ofNat 115480, .negSucc 54111, .ofNat 20331, .negSucc 5983, .ofNat 1330, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 26, .ofNat 97, .negSucc 221, .ofNat 330, .negSucc 236, .negSucc 265, .ofNat 1269, .negSucc 2739, .ofNat 4745, .negSucc 7477, .ofNat 10612, .negSucc 12438, .ofNat 10416, .negSucc 3854, .negSucc 3532, .ofNat 5093, .ofNat 2834, .negSucc 15468, .ofNat 20057, .negSucc 1843, .negSucc 48377, .ofNat 125710, .negSucc 201968, .ofNat 227144, .negSucc 156317, .negSucc 8383, .ofNat 202179, .negSucc 335761, .ofNat 358371, .negSucc 287064, .ofNat 180266, .negSucc 89776, .ofNat 35302, .negSucc 10770, .ofNat 2467, .negSucc 399, .ofNat 41, .negSucc 1]
noncomputable def poly14_47_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 21, .negSucc 46, .ofNat 68, .negSucc 40, .negSucc 78, .ofNat 298, .negSucc 591, .ofNat 1061, .negSucc 2135, .ofNat 4524, .negSucc 8576, .ofNat 13338, .negSucc 16179, .ofNat 13755, .negSucc 3565, .negSucc 15433, .ofNat 43417, .negSucc 79306, .ofNat 118187, .negSucc 150125, .ofNat 166470, .negSucc 172019, .ofNat 189396, .negSucc 243602, .ofNat 336279, .negSucc 436263, .ofNat 499555, .negSucc 500036, .ofNat 442238, .negSucc 350052, .ofNat 249083, .negSucc 157912, .ofNat 87379, .negSucc 41058, .ofNat 15885, .negSucc 4884, .ofNat 1142, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 21, .negSucc 44, .ofNat 55, .negSucc 7, .negSucc 81, .ofNat 14, .ofNat 642, .negSucc 2299, .ofNat 4945, .negSucc 8038, .ofNat 10977, .negSucc 13220, .ofNat 12882, .negSucc 4424, .negSucc 21175, .ofNat 71492, .negSucc 146192, .ofNat 236075, .negSucc 329125, .ofNat 415902, .negSucc 487852, .ofNat 535355, .negSucc 556163, .ofNat 567354, .negSucc 598476, .ofNat 661255, .negSucc 725867, .ofNat 736337, .negSucc 656129, .ofNat 499627, .negSucc 320136, .ofNat 170583, .negSucc 74614, .ofNat 26334, .negSucc 7314, .ofNat 1540, .negSucc 230, .ofNat 22, .negSucc 0]
noncomputable def poly14_47_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 5, .ofNat 22, .negSucc 51, .ofNat 73, .ofNat 6, .negSucc 374, .ofNat 1330, .negSucc 3243, .ofNat 6523, .negSucc 11513, .ofNat 18323, .negSucc 26549, .ofNat 35152, .negSucc 42747, .ofNat 48513, .negSucc 53294, .ofNat 59985, .negSucc 71921, .ofNat 89153, .negSucc 104951, .ofNat 106715, .negSucc 82683, .ofNat 30138, .ofNat 41762, .negSucc 117109, .ofNat 182679, .negSucc 234651, .ofNat 276749, .negSucc 310280, .ofNat 326143, .negSucc 309840, .ofNat 256683, .negSucc 180523, .ofNat 105656, .negSucc 50560, .ofNat 19399, .negSucc 5814, .ofNat 1311, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 14, .negSucc 21, .ofNat 17, .negSucc 15, .ofNat 153, .negSucc 745, .ofNat 2266, .negSucc 5257, .ofNat 10460, .negSucc 19159, .ofNat 33308, .negSucc 54740, .ofNat 83820, .negSucc 118809, .ofNat 156607, .negSucc 193313, .ofNat 223289, .negSucc 238846, .ofNat 234360, .negSucc 212927, .ofNat 186830, .negSucc 166451, .ofNat 146577, .negSucc 107350, .ofNat 35312, .ofNat 54011, .negSucc 118771, .ofNat 122695, .negSucc 67143, .negSucc 9269, .ofNat 62729, .negSucc 75226, .ofNat 58041, .negSucc 32930, .ofNat 14192, .negSucc 4635, .ofNat 1119, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 4, .ofNat 16, .negSucc 37, .ofNat 73, .negSucc 106, .ofNat 99, .ofNat 15, .negSucc 283, .ofNat 749, .negSucc 1602, .ofNat 3450, .negSucc 7213, .ofNat 13356, .negSucc 21063, .ofNat 28975, .negSucc 37771, .ofNat 52050, .negSucc 78059, .ofNat 118296, .negSucc 169128, .ofNat 225434, .negSucc 286849, .ofNat 356833, .negSucc 435217, .ofNat 514410, .negSucc 583266, .ofNat 630635, .negSucc 643283, .ofNat 606456, .negSucc 514646, .ofNat 383264, .negSucc 245176, .ofNat 132298, .negSucc 59165, .ofNat 21492, .negSucc 6174, .ofNat 1350, .negSucc 210, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s34 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 3, .ofNat 7, .ofNat 1, .negSucc 31, .ofNat 81, .negSucc 113, .ofNat 103, .negSucc 61, .negSucc 7, .ofNat 269, .negSucc 1006, .ofNat 2150, .negSucc 2663, .ofNat 765, .ofNat 4589, .negSucc 11907, .ofNat 16810, .negSucc 13599, .negSucc 2420, .ofNat 32929, .negSucc 74432, .ofNat 116388, .negSucc 142902, .ofNat 141183, .negSucc 113419, .ofNat 81915, .negSucc 78725, .ofNat 122900, .negSucc 201846, .ofNat 275006, .negSucc 300936, .ofNat 266290, .negSucc 191744, .ofNat 112388, .negSucc 53293, .ofNat 20178, .negSucc 5965, .ofNat 1329, .negSucc 209, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s35 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 13, .ofNat 55, .negSucc 142, .ofNat 259, .negSucc 299, .ofNat 92, .ofNat 523, .negSucc 1645, .ofNat 3553, .negSucc 7124, .ofNat 13865, .negSucc 24758, .ofNat 38268, .negSucc 49219, .ofNat 50397, .negSucc 36157, .ofNat 4984, .ofNat 40912, .negSucc 96534, .ofNat 152363, .negSucc 192824, .ofNat 203831, .negSucc 191095, .ofNat 192214, .negSucc 258793, .ofNat 410642, .negSucc 601782, .ofNat 739476, .negSucc 748451, .ofNat 624295, .negSucc 429550, .ofNat 243082, .negSucc 112215, .ofNat 41647, .negSucc 12139, .ofNat 2679, .negSucc 420, .ofNat 42, .negSucc 1]
noncomputable def poly14_47_s36 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 13, .ofNat 56, .negSucc 148, .ofNat 269, .negSucc 257, .negSucc 250, .ofNat 1851, .negSucc 5329, .ofNat 11667, .negSucc 21964, .ofNat 37042, .negSucc 56530, .ofNat 78055, .negSucc 97601, .ofNat 111723, .negSucc 120644, .ofNat 130132, .negSucc 149845, .ofNat 187264, .negSucc 239235, .ofNat 287155, .negSucc 302163, .ofNat 260216, .negSucc 157577, .ofNat 15333, .ofNat 130549, .negSucc 246570, .ofNat 315058, .negSucc 335889, .ofNat 318444, .negSucc 273243, .ofNat 210470, .negSucc 142426, .ofNat 82535, .negSucc 39918, .ofNat 15695, .negSucc 4864, .ofNat 1141, .negSucc 189, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 12, .ofNat 47, .negSucc 110, .ofNat 183, .negSucc 223, .ofNat 299, .negSucc 752, .ofNat 2256, .negSucc 5623, .ofNat 11790, .negSucc 22414, .ofNat 40810, .negSucc 71695, .ofNat 118859, .negSucc 182167, .ofNat 256580, .negSucc 333068, .ofNat 398664, .negSucc 435946, .ofNat 428076, .negSucc 371799, .ofNat 286993, .negSucc 205887, .ofNat 143827, .negSucc 79722, .negSucc 26576, .ofNat 189459, .negSucc 369125, .ofNat 492607, .negSucc 507818, .ofNat 420614, .negSucc 284054, .ofNat 156824, .negSucc 70376, .ofNat 25326, .negSucc 7141, .ofNat 1521, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly14_47_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 11, .ofNat 39, .negSucc 80, .ofNat 111, .negSucc 77, .negSucc 64, .ofNat 363, .negSucc 920, .ofNat 1954, .negSucc 3650, .ofNat 5929, .negSucc 8500, .ofNat 11539, .negSucc 16272, .ofNat 24286, .negSucc 35333, .ofNat 45570, .negSucc 48348, .ofNat 37368, .negSucc 9780, .negSucc 31873, .ofNat 78056, .negSucc 111896, .ofNat 114884, .negSucc 80397, .ofNat 26095, .ofNat 10119, .ofNat 5283, .negSucc 73606, .ofNat 158873, .negSucc 213202, .ofNat 211173, .negSucc 163254, .ofNat 100488, .negSucc 49383, .ofNat 19207, .negSucc 5794, .ofNat 1310, .negSucc 208, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s39 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 22, .ofNat 98, .negSucc 279, .ofNat 562, .negSucc 717, .ofNat 137, .ofNat 2248, .negSucc 7936, .ofNat 18897, .negSucc 37559, .ofNat 66212, .negSucc 105230, .ofNat 150939, .negSucc 195358, .ofNat 229787, .negSucc 251204, .ofNat 267629, .negSucc 297916, .ofNat 363299, .negSucc 471630, .ofNat 601879, .negSucc 702083, .ofNat 709774, .negSucc 586995, .ofNat 347116, .negSucc 54023, .negSucc 206359, .ofNat 365286, .negSucc 399807, .ofNat 336354, .negSucc 228947, .ofNat 127660, .negSucc 58116, .ofNat 21317, .negSucc 6155, .ofNat 1349, .negSucc 210, .ofNat 21, .negSucc 0]
noncomputable def poly14_47_s40 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 20, .ofNat 79, .negSucc 194, .ofNat 336, .negSucc 379, .ofNat 143, .ofNat 574, .negSucc 2039, .ofNat 4775, .negSucc 9532, .ofNat 16785, .negSucc 26087, .ofNat 36393, .negSucc 47513, .ofNat 61021, .negSucc 78456, .ofNat 97756, .negSucc 111857, .ofNat 111906, .negSucc 92279, .ofNat 53395, .negSucc 2834, .negSucc 42558, .ofNat 57579, .negSucc 21076, .negSucc 62746, .ofNat 154784, .negSucc 201178, .ofNat 172250, .negSucc 85499, .negSucc 9335, .ofNat 68322, .negSucc 79647, .ofNat 60098, .negSucc 33573, .ofNat 14326, .negSucc 4652, .ofNat 1120, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly14_47_s41 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 30, .ofNat 128, .negSucc 348, .ofNat 675, .negSucc 906, .ofNat 653, .ofNat 577, .negSucc 3369, .ofNat 8715, .negSucc 18235, .ofNat 33523, .negSucc 54530, .ofNat 78834, .negSucc 103608, .ofNat 128997, .negSucc 158314, .ofNat 193065, .negSucc 227552, .ofNat 249953, .negSucc 249316, .ofNat 221163, .negSucc 168994, .ofNat 107670, .negSucc 69063, .ofNat 95549, .negSucc 210909, .ofNat 388291, .negSucc 552305, .ofNat 624569, .negSucc 575729, .ofNat 438904, .negSucc 278395, .ofNat 146810, .negSucc 63898, .ofNat 22626, .negSucc 6364, .ofNat 1370, .negSucc 211, .ofNat 21, .negSucc 0]

noncomputable def poly14_47 : ℕ → List ℤ
  | 0 => poly14_47_s0
  | 1 => poly14_47_s1
  | 2 => poly14_47_s2
  | 3 => poly14_47_s3
  | 4 => poly14_47_s4
  | 5 => poly14_47_s5
  | 6 => poly14_47_s6
  | 7 => poly14_47_s7
  | 8 => poly14_47_s8
  | 9 => poly14_47_s9
  | 10 => poly14_47_s10
  | 11 => poly14_47_s11
  | 12 => poly14_47_s12
  | 13 => poly14_47_s13
  | 14 => poly14_47_s14
  | 15 => poly14_47_s15
  | 16 => poly14_47_s16
  | 17 => poly14_47_s17
  | 18 => poly14_47_s18
  | 19 => poly14_47_s19
  | 20 => poly14_47_s20
  | 21 => poly14_47_s21
  | 22 => poly14_47_s22
  | 23 => poly14_47_s23
  | 24 => poly14_47_s24
  | 25 => poly14_47_s25
  | 26 => poly14_47_s26
  | 27 => poly14_47_s27
  | 28 => poly14_47_s28
  | 29 => poly14_47_s29
  | 30 => poly14_47_s30
  | 31 => poly14_47_s31
  | 32 => poly14_47_s32
  | 33 => poly14_47_s33
  | 34 => poly14_47_s34
  | 35 => poly14_47_s35
  | 36 => poly14_47_s36
  | 37 => poly14_47_s37
  | 38 => poly14_47_s38
  | 39 => poly14_47_s39
  | 40 => poly14_47_s40
  | 41 => poly14_47_s41
  | 42 => []
  | 43 => polyD14_47
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit14_47 : OrbitCert where
  a := 14
  b := 47
  k := 0
  n := 42
  node := node14_47
  win := winIdx14_47
  lose := loseIdx14_47
  dist := dist14_47
  poly := poly14_47
  polyD := polyD14_47

theorem orbit14_47_graph : orbit14_47.checkGraph = true := by
  decide +kernel

theorem orbit14_47_harmonic_part1 :
    (List.range' 0 20).all orbit14_47.harmonicAt = true := by
  decide +kernel

theorem orbit14_47_harmonic_part2 :
    (List.range' 20 20).all orbit14_47.harmonicAt = true := by
  decide +kernel

theorem orbit14_47_harmonic_part3 :
    (List.range' 40 2).all orbit14_47.harmonicAt = true := by
  decide +kernel

theorem orbit14_47_harmonic : ∀ i < orbit14_47.n, orbit14_47.harmonicAt i = true := by
  intro i hi
  have hn : orbit14_47.n = 42 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 42)) with h | h | h
  · exact range'_all_apply orbit14_47_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit14_47_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit14_47_harmonic_part3 (by omega) (by omega)

theorem orbit14_47_excess :
    zpolyEq (orbit14_47.excessPoly 18 29 6)
      (zpolyShift 4 (zpolyMulOneSub2W polyR14_47)) = true := by
  decide +kernel

theorem polyR14_47_bern : bernCert polyR14_47 bernR14_47 = true := by
  decide +kernel

theorem polyD14_47_bern : bernCert polyD14_47 bernD14_47 = true := by
  decide +kernel

theorem polyR14_47_quarter : homogQuarter polyR14_47 = (9020800096146976415508, 38) := by
  decide +kernel

theorem polyD14_47_quarter : homogQuarter polyD14_47 = (18408624829327073347046092, 43) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{14/47} ⊆ S_{14/47}`: the cap is obstructed. -/
theorem coarseGrid_subset_14_47 :
    CoarseGrid 47 ⊆ ReachableOneSubL ((14 : ℝ) / 47) := by
  have hmem : (14, 47) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (14, 47) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 14/47`. -/
theorem no_schweinsberg_14_47 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((14 : ℝ) / 47) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 14) (b := 47)
    (by omega) (by omega) coarseGrid_subset_14_47

theorem fortune_14_47_mem :
    ((20 : ℝ) / 47) ∈ Set.Ioo ((14 : ℝ) / 47) (1 - ((14 : ℝ) / 47)) := by
  constructor <;> norm_num

theorem stake_14_47_lt_boldStake :
    ((13 : ℝ) / 47) < boldStake ((14 : ℝ) / 47) ((20 : ℝ) / 47) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_14_47 :
    IsValidStake ((14 : ℝ) / 47) ((20 : ℝ) / 47) ((13 : ℝ) / 47) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR14_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR14_47 w :=
  zpolyEval_pos_of_bernCert polyR14_47_bern hw

lemma polyD14_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD14_47 w :=
  zpolyEval_pos_of_bernCert polyD14_47_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 14/47` at
`(20/47, 13/47)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_14_47_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((14 : ℝ) / 47) w Q) :
    bellmanExcess w Q ((20 : ℝ) / 47) ((13 : ℝ) / 47) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR14_47 w / zpolyEval polyD14_47 w :=
  orbit14_47.excess_eq orbit14_47_graph orbit14_47_harmonic
    (ix := 18) (ip := 29) (im := 6) (by decide) (by decide) (by decide)
    orbit14_47_excess
    (by rw [show orbit14_47.a = 14 from rfl, show orbit14_47.b = 47 from rfl]; norm_num)
    (by rw [show orbit14_47.node 18 = 20 from rfl, show orbit14_47.M = 47 from rfl]; norm_num)
    (by rw [show orbit14_47.node 29 = 33 from rfl, show orbit14_47.M = 47 from rfl]; norm_num)
    (by rw [show orbit14_47.node 6 = 7 from rfl, show orbit14_47.M = 47 from rfl]; norm_num)
    hw (polyD14_47_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_14_47_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((14 : ℝ) / 47) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((20 : ℝ) / 47) ((13 : ℝ) / 47) =
      4510400048073488207754 / 4602156207331768336761523 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_14_47_eq_rat hw hQ, zpolyEval_quarter polyR14_47_quarter,
    zpolyEval_quarter polyD14_47_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `13/47` strictly beats bold play at `20/47`. -/
theorem bellmanExcess_14_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((14 : ℝ) / 47) w Q) :
    0 < bellmanExcess w Q ((20 : ℝ) / 47) ((13 : ℝ) / 47) := by
  rw [bellmanExcess_14_47_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR14_47_pos hw
  have hD_pos := polyD14_47_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (14/47) w` has strictly positive
one-step Bellman excess at `(20/47, 13/47)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_14_47_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((14 : ℝ) / 47) w) ((20 : ℝ) / 47) ((13 : ℝ) / 47) :=
  bellmanExcess_14_47_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 14/47` (used in `Sturm50`). -/
theorem witness_14_47 :
    ∃ x s : ℝ, x ∈ DyadicOver 47 ∧ s ∈ DyadicOver 47 ∧
      0 < s ∧ s < boldStake ((14 : ℝ) / 47) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((14 : ℝ) / 47) w) x s :=
  ⟨((20 : ℝ) / 47), ((13 : ℝ) / 47),
    ⟨0, 20, by push_cast; norm_num⟩,
    ⟨0, 13, by push_cast; norm_num⟩,
    by norm_num, stake_14_47_lt_boldStake, fun _ hw => boldValue_14_47_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 14/47` (used in `Sturm50`). -/
theorem valid_witness_14_47 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((14 : ℝ) / 47) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((14 : ℝ) / 47) w) x s :=
  ⟨((20 : ℝ) / 47), ⟨by norm_num, by norm_num⟩, ((13 : ℝ) / 47), isValidStake_14_47,
    fun _ hw => boldValue_14_47_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

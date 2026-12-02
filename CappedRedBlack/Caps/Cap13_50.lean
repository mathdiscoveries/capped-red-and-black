module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 13/50`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 37/100` and stake `s = 1/4` (bold stake `13/50`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 52 states `node i / 100`
(`100 = 2^1 · 50`). Each state's bold value is `poly i / D` with `D` of degree
36; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 33. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node13_50 : ℕ → ℕ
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
  | 26 => 52
  | 27 => 54
  | 28 => 56
  | 29 => 58
  | 30 => 60
  | 31 => 62
  | 32 => 63
  | 33 => 64
  | 34 => 66
  | 35 => 68
  | 36 => 70
  | 37 => 72
  | 38 => 74
  | 39 => 76
  | 40 => 78
  | 41 => 80
  | 42 => 82
  | 43 => 84
  | 44 => 86
  | 45 => 88
  | 46 => 89
  | 47 => 90
  | 48 => 92
  | 49 => 94
  | 50 => 96
  | 51 => 98
  | 52 => 0
  | 53 => 100
  | _ => 0

noncomputable def winIdx13_50 : ℕ → ℕ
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
  | 13 => 26
  | 14 => 27
  | 15 => 28
  | 16 => 29
  | 17 => 30
  | 18 => 31
  | 19 => 32
  | 20 => 33
  | 21 => 34
  | 22 => 35
  | 23 => 36
  | 24 => 37
  | 25 => 38
  | 26 => 40
  | 27 => 41
  | 28 => 42
  | 29 => 43
  | 30 => 44
  | 31 => 45
  | 32 => 46
  | 33 => 47
  | 34 => 48
  | 35 => 49
  | 36 => 50
  | 37 => 51
  | 38 => 53
  | 39 => 53
  | 40 => 53
  | 41 => 53
  | 42 => 53
  | 43 => 53
  | 44 => 53
  | 45 => 53
  | 46 => 53
  | 47 => 53
  | 48 => 53
  | 49 => 53
  | 50 => 53
  | 51 => 53
  | _ => 52

noncomputable def loseIdx13_50 : ℕ → ℕ
  | 0 => 52
  | 1 => 52
  | 2 => 52
  | 3 => 52
  | 4 => 52
  | 5 => 52
  | 6 => 52
  | 7 => 52
  | 8 => 52
  | 9 => 52
  | 10 => 52
  | 11 => 52
  | 12 => 52
  | 13 => 52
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
  | 27 => 14
  | 28 => 15
  | 29 => 16
  | 30 => 17
  | 31 => 18
  | 32 => 19
  | 33 => 20
  | 34 => 21
  | 35 => 22
  | 36 => 23
  | 37 => 24
  | 38 => 25
  | 39 => 26
  | 40 => 28
  | 41 => 30
  | 42 => 33
  | 43 => 35
  | 44 => 37
  | 45 => 39
  | 46 => 40
  | 47 => 41
  | 48 => 43
  | 49 => 45
  | 50 => 48
  | 51 => 50
  | _ => 52

noncomputable def dist13_50 : ℕ → ℕ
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
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 2
  | 37 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 36) of every orbit value. -/
noncomputable def polyD13_50 : List ℤ := [.ofNat 1, .negSucc 11, .ofNat 78, .negSucc 352, .ofNat 1234, .negSucc 3520, .ofNat 8492, .negSucc 17725, .ofNat 32546, .negSucc 53041, .ofNat 76727, .negSucc 96990, .ofNat 101993, .negSucc 75544, .ofNat 2147, .ofNat 123239, .negSucc 284600, .ofNat 442097, .negSucc 544468, .ofNat 553784, .negSucc 466800, .ofNat 315532, .negSucc 145323, .negSucc 10620, .ofNat 138558, .negSucc 232218, .ofNat 281503, .negSucc 277584, .ofNat 226641, .negSucc 152652, .ofNat 83899, .negSucc 37007, .ofNat 12785, .negSucc 3331, .ofNat 616, .negSucc 71, .ofNat 4]

/-- Stripped excess numerator core `R` (degree 33). -/
noncomputable def polyR13_50 : List ℤ := [.ofNat 1, .negSucc 13, .ofNat 99, .negSucc 467, .ofNat 1655, .negSucc 4646, .ofNat 10729, .negSucc 20777, .ofNat 34006, .negSucc 46692, .ofNat 51992, .negSucc 41907, .ofNat 11517, .ofNat 36530, .negSucc 90800, .ofNat 135721, .negSucc 160072, .ofNat 162586, .negSucc 148771, .ofNat 121710, .negSucc 77619, .ofNat 13413, .ofNat 61127, .negSucc 122281, .ofNat 147438, .negSucc 132282, .ofNat 92829, .negSucc 51553, .ofNat 22538, .negSucc 7613, .ofNat 1921, .negSucc 340, .ofNat 38, .negSucc 1]

noncomputable def bernR13_50 : List ℕ := [18109278, 684347132, 12568686852, 149469137544, 1293735685216, 8685413232320, 47060898875648, 211439739164288, 803101752705280, 2616025526932480, 7387979561885696, 18241045047736320, 39628499426365440, 76125981273784320, 129782798350123008, 196874886753157120, 266179241956343808, 321007307657707520, 345301984788348928, 331019955719372800, 282315098255523840, 213642457389203456, 142924269662240768, 84109366021586944, 43261762849472512, 19286802770690048, 7372231101382656, 2381833304014848, 638010680934400, 137930190356480, 23130546372608, 2823940997120, 223338299392, 8589934592]

noncomputable def bernD13_50 : List ℕ := [2108492100, 75905715600, 1337055913056, 15350633855904, 129100816281808, 847495413774848, 4518644270988608, 20103798241872256, 76098441775411968, 248646455935004160, 709085743560471552, 1780147957112039424, 3960769512195604480, 7851742125157539840, 13925340952048107520, 22165013623377100800, 31736553514616422400, 40941862933684551680, 47630374227623018496, 49983022417366745088, 47295811537299570688, 40312991432086388736, 30899816286090428416, 21247147643473231872, 13063588201845751808, 7151594802054692864, 3467179853361446912, 1478456072342601728, 549690645812346880, 176219732532264960, 48004795780300800, 10897532473311232, 2006299483045888, 287857298112512, 30202210025472, 2061584302080, 68719476736]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly13_50_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 32, .negSucc 68, .ofNat 23, .ofNat 427, .negSucc 1890, .ofNat 5052, .negSucc 10068, .ofNat 15867, .negSucc 19803, .ofNat 18037, .negSucc 6554, .negSucc 17069, .ofNat 51101, .negSucc 87191, .ofNat 111065, .negSucc 108995, .ofNat 77764, .negSucc 29722, .negSucc 13772, .ofNat 36604, .negSucc 37238, .ofNat 25647, .negSucc 13055, .ofNat 4982, .negSucc 1398, .ofNat 275, .negSucc 33, .ofNat 2]
noncomputable def poly13_50_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 32, .negSucc 68, .ofNat 23, .ofNat 427, .negSucc 1890, .ofNat 5052, .negSucc 10068, .ofNat 15867, .negSucc 19803, .ofNat 18037, .negSucc 6554, .negSucc 17069, .ofNat 51101, .negSucc 87191, .ofNat 111065, .negSucc 108995, .ofNat 77764, .negSucc 29722, .negSucc 13772, .ofNat 36604, .negSucc 37238, .ofNat 25647, .negSucc 13055, .ofNat 4982, .negSucc 1398, .ofNat 275, .negSucc 33, .ofNat 2]
noncomputable def poly13_50_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 69, .negSucc 306, .ofNat 1058, .negSucc 2938, .ofNat 6720, .negSucc 12758, .ofNat 20097, .negSucc 25884, .ofNat 26109, .negSucc 17768, .ofNat 1044, .ofNat 20811, .negSucc 44286, .ofNat 68337, .negSucc 93192, .ofNat 115377, .negSucc 124426, .ofNat 107148, .negSucc 58236, .negSucc 11467, .ofNat 77707, .negSucc 116322, .ofNat 117767, .negSucc 91203, .ofNat 55654, .negSucc 26759, .ofNat 9969, .negSucc 2781, .ofNat 548, .negSucc 67, .ofNat 4]
noncomputable def poly13_50_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 32, .negSucc 68, .ofNat 23, .ofNat 427, .negSucc 1890, .ofNat 5052, .negSucc 10068, .ofNat 15867, .negSucc 19803, .ofNat 18037, .negSucc 6554, .negSucc 17069, .ofNat 51101, .negSucc 87191, .ofNat 111065, .negSucc 108995, .ofNat 77764, .negSucc 29722, .negSucc 13772, .ofNat 36604, .negSucc 37238, .ofNat 25647, .negSucc 13055, .ofNat 4982, .negSucc 1398, .ofNat 275, .negSucc 33, .ofNat 2]
noncomputable def poly13_50_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 18, .ofNat 95, .negSucc 306, .ofNat 656, .negSucc 720, .negSucc 848, .ofNat 6454, .negSucc 18327, .ofNat 35628, .negSucc 51319, .ofNat 52253, .negSucc 25104, .negSucc 33467, .ofNat 109357, .negSucc 173642, .ofNat 196381, .negSucc 163553, .ofNat 85726, .ofNat 7591, .negSucc 83812, .ofNat 122834, .negSucc 123262, .ofNat 97917, .negSucc 63979, .ofNat 34565, .negSucc 15251, .ofNat 5358, .negSucc 1438, .ofNat 277, .negSucc 33, .ofNat 2]
noncomputable def poly13_50_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 30, .ofNat 169, .negSucc 613, .ofNat 1611, .negSucc 3080, .ofNat 3949, .negSucc 1749, .negSucc 6385, .ofNat 20842, .negSucc 36228, .ofNat 41314, .negSucc 24886, .negSucc 14690, .ofNat 64093, .negSucc 101096, .ofNat 110375, .negSucc 96456, .ofNat 80532, .negSucc 81082, .ofNat 95179, .negSucc 99697, .ofNat 73541, .negSucc 19533, .negSucc 36411, .ofNat 67555, .negSucc 66702, .ofNat 46439, .negSucc 24160, .ofNat 9449, .negSucc 2715, .ofNat 544, .negSucc 67, .ofNat 4]
noncomputable def poly13_50_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 69, .negSucc 306, .ofNat 1058, .negSucc 2938, .ofNat 6720, .negSucc 12758, .ofNat 20097, .negSucc 25884, .ofNat 26109, .negSucc 17768, .ofNat 1044, .ofNat 20811, .negSucc 44286, .ofNat 68337, .negSucc 93192, .ofNat 115377, .negSucc 124426, .ofNat 107148, .negSucc 58236, .negSucc 11467, .ofNat 77707, .negSucc 116322, .ofNat 117767, .negSucc 91203, .ofNat 55654, .negSucc 26759, .ofNat 9969, .negSucc 2781, .ofNat 548, .negSucc 67, .ofNat 4]
noncomputable def poly13_50_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 59, .negSucc 257, .ofNat 912, .negSucc 2680, .ofNat 6600, .negSucc 13538, .ofNat 22775, .negSucc 30164, .ofNat 27741, .negSucc 6849, .negSucc 35204, .ofNat 88965, .negSucc 132808, .ofNat 141587, .negSucc 99754, .ofNat 11143, .ofNat 100078, .negSucc 197369, .ofNat 245775, .negSucc 227500, .ofNat 152182, .negSucc 53697, .negSucc 27848, .ofNat 68093, .negSucc 68300, .ofNat 47202, .negSucc 24361, .ofNat 9479, .negSucc 2717, .ofNat 544, .negSucc 67, .ofNat 4]
noncomputable def poly13_50_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 32, .negSucc 68, .ofNat 23, .ofNat 427, .negSucc 1890, .ofNat 5052, .negSucc 10068, .ofNat 15867, .negSucc 19803, .ofNat 18037, .negSucc 6554, .negSucc 17069, .ofNat 51101, .negSucc 87191, .ofNat 111065, .negSucc 108995, .ofNat 77764, .negSucc 29722, .negSucc 13772, .ofNat 36604, .negSucc 37238, .ofNat 25647, .negSucc 13055, .ofNat 4982, .negSucc 1398, .ofNat 275, .negSucc 33, .ofNat 2]
noncomputable def poly13_50_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 134, .negSucc 570, .ofNat 1873, .negSucc 4952, .ofNat 10813, .negSucc 19626, .ofNat 29305, .negSucc 34446, .ofNat 27298, .negSucc 1742, .negSucc 41019, .ofNat 89425, .negSucc 125450, .ofNat 135036, .negSucc 117768, .ofNat 87065, .negSucc 59403, .ofNat 41797, .negSucc 29017, .ofNat 12451, .ofNat 9334, .negSucc 28949, .ofNat 37809, .negSucc 34011, .ofNat 22962, .negSucc 11860, .ofNat 4651, .negSucc 1344, .ofNat 271, .negSucc 33, .ofNat 2]
noncomputable def poly13_50_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 18, .ofNat 95, .negSucc 306, .ofNat 656, .negSucc 720, .negSucc 848, .ofNat 6454, .negSucc 18327, .ofNat 35628, .negSucc 51319, .ofNat 52253, .negSucc 25104, .negSucc 33467, .ofNat 109357, .negSucc 173642, .ofNat 196381, .negSucc 163553, .ofNat 85726, .ofNat 7591, .negSucc 83812, .ofNat 122834, .negSucc 123262, .ofNat 97917, .negSucc 63979, .ofNat 34565, .negSucc 15251, .ofNat 5358, .negSucc 1438, .ofNat 277, .negSucc 33, .ofNat 2]
noncomputable def poly13_50_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 30, .ofNat 169, .negSucc 613, .ofNat 1611, .negSucc 3080, .ofNat 3949, .negSucc 1749, .negSucc 6385, .ofNat 20842, .negSucc 36228, .ofNat 41314, .negSucc 24886, .negSucc 14690, .ofNat 64093, .negSucc 101096, .ofNat 110375, .negSucc 96456, .ofNat 80532, .negSucc 81082, .ofNat 95179, .negSucc 99697, .ofNat 73541, .negSucc 19533, .negSucc 36411, .ofNat 67555, .negSucc 66702, .ofNat 46439, .negSucc 24160, .ofNat 9449, .negSucc 2715, .ofNat 544, .negSucc 67, .ofNat 4]
noncomputable def poly13_50_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 69, .negSucc 306, .ofNat 1058, .negSucc 2938, .ofNat 6720, .negSucc 12758, .ofNat 20097, .negSucc 25884, .ofNat 26109, .negSucc 17768, .ofNat 1044, .ofNat 20811, .negSucc 44286, .ofNat 68337, .negSucc 93192, .ofNat 115377, .negSucc 124426, .ofNat 107148, .negSucc 58236, .negSucc 11467, .ofNat 77707, .negSucc 116322, .ofNat 117767, .negSucc 91203, .ofNat 55654, .negSucc 26759, .ofNat 9969, .negSucc 2781, .ofNat 548, .negSucc 67, .ofNat 4]
noncomputable def poly13_50_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 57, .negSucc 232, .ofNat 758, .negSucc 2079, .ofNat 5010, .negSucc 10844, .ofNat 21248, .negSucc 37322, .ofNat 57371, .negSucc 73942, .ofNat 72955, .negSucc 38523, .negSucc 36058, .ofNat 137766, .negSucc 234333, .ofNat 290339, .negSucc 288823, .ofNat 239900, .negSucc 167839, .ofNat 89869, .negSucc 8983, .negSucc 73383, .ofNat 143261, .negSucc 178638, .ofNat 168754, .negSucc 125428, .ofNat 73868, .negSucc 34221, .ofNat 12237, .negSucc 3263, .ofNat 612, .negSucc 71, .ofNat 4]
noncomputable def poly13_50_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 59, .negSucc 257, .ofNat 912, .negSucc 2680, .ofNat 6600, .negSucc 13538, .ofNat 22775, .negSucc 30164, .ofNat 27741, .negSucc 6849, .negSucc 35204, .ofNat 88965, .negSucc 132808, .ofNat 141587, .negSucc 99754, .ofNat 11143, .ofNat 100078, .negSucc 197369, .ofNat 245775, .negSucc 227500, .ofNat 152182, .negSucc 53697, .negSucc 27848, .ofNat 68093, .negSucc 68300, .ofNat 47202, .negSucc 24361, .ofNat 9479, .negSucc 2717, .ofNat 544, .negSucc 67, .ofNat 4]
noncomputable def poly13_50_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 44, .negSucc 140, .ofNat 299, .negSucc 295, .negSucc 645, .ofNat 4104, .negSucc 11957, .ofNat 24535, .negSucc 37849, .ofNat 42362, .negSucc 26457, .negSucc 14791, .ofNat 70782, .negSucc 115208, .ofNat 119210, .negSucc 71131, .negSucc 12316, .ofNat 94470, .negSucc 141770, .ofNat 143681, .negSucc 114475, .ofNat 78064, .negSucc 50573, .ofNat 34357, .negSucc 24150, .ofNat 15670, .negSucc 8454, .ofNat 3554, .negSucc 1105, .ofNat 239, .negSucc 31, .ofNat 2]
noncomputable def poly13_50_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 32, .negSucc 68, .ofNat 23, .ofNat 427, .negSucc 1890, .ofNat 5052, .negSucc 10068, .ofNat 15867, .negSucc 19803, .ofNat 18037, .negSucc 6554, .negSucc 17069, .ofNat 51101, .negSucc 87191, .ofNat 111065, .negSucc 108995, .ofNat 77764, .negSucc 29722, .negSucc 13772, .ofNat 36604, .negSucc 37238, .ofNat 25647, .negSucc 13055, .ofNat 4982, .negSucc 1398, .ofNat 275, .negSucc 33, .ofNat 2]
noncomputable def poly13_50_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 20, .ofNat 4, .negSucc 267, .ofNat 1252, .negSucc 3547, .ofNat 7040, .negSucc 9522, .ofNat 6010, .ofNat 9238, .negSucc 37190, .ofNat 68131, .negSucc 81811, .ofNat 58036, .ofNat 7155, .negSucc 93255, .ofNat 165758, .negSucc 199487, .ofNat 193961, .negSucc 165334, .ofNat 124440, .negSucc 67395, .negSucc 9445, .ofNat 90420, .negSucc 144753, .ofNat 151952, .negSucc 119109, .ofNat 72129, .negSucc 33892, .ofNat 12199, .negSucc 3261, .ofNat 612, .negSucc 71, .ofNat 4]
noncomputable def poly13_50_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 134, .negSucc 570, .ofNat 1873, .negSucc 4952, .ofNat 10813, .negSucc 19626, .ofNat 29305, .negSucc 34446, .ofNat 27298, .negSucc 1742, .negSucc 41019, .ofNat 89425, .negSucc 125450, .ofNat 135036, .negSucc 117768, .ofNat 87065, .negSucc 59403, .ofNat 41797, .negSucc 29017, .ofNat 12451, .ofNat 9334, .negSucc 28949, .ofNat 37809, .negSucc 34011, .ofNat 22962, .negSucc 11860, .ofNat 4651, .negSucc 1344, .ofNat 271, .negSucc 33, .ofNat 2]
noncomputable def poly13_50_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 136, .negSucc 596, .ofNat 2049, .negSucc 5776, .ofNat 13810, .negSucc 28613, .ofNat 52190, .negSucc 84455, .ofNat 120803, .negSucc 149082, .ofNat 147942, .negSucc 90667, .negSucc 41821, .ofNat 242162, .negSucc 465292, .ofNat 640050, .negSucc 703589, .ofNat 635872, .negSucc 465976, .ofNat 246241, .negSucc 21145, .negSucc 180722, .ofNat 334412, .negSucc 413103, .ofNat 403047, .negSucc 320942, .ofNat 209266, .negSucc 110871, .ofNat 47007, .negSucc 15568, .ofNat 3880, .negSucc 683, .ofNat 76, .negSucc 3]
noncomputable def poly13_50_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 20, .ofNat 124, .negSucc 524, .ofNat 1764, .negSucc 4936, .ofNat 11789, .negSucc 24212, .ofNat 42606, .negSucc 63071, .ofNat 74949, .negSucc 61673, .ofNat 7698, .ofNat 89517, .negSucc 208958, .ofNat 306493, .negSucc 331603, .ofNat 255029, .negSucc 91256, .negSucc 101326, .ofNat 247682, .negSucc 296394, .ofNat 246651, .negSucc 142991, .ofNat 42860, .ofNat 17509, .negSucc 35085, .ofNat 27788, .negSucc 14770, .ofNat 5684, .negSucc 1579, .ofNat 303, .negSucc 35, .ofNat 2]
noncomputable def poly13_50_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 18, .ofNat 95, .negSucc 306, .ofNat 656, .negSucc 720, .negSucc 848, .ofNat 6454, .negSucc 18327, .ofNat 35628, .negSucc 51319, .ofNat 52253, .negSucc 25104, .negSucc 33467, .ofNat 109357, .negSucc 173642, .ofNat 196381, .negSucc 163553, .ofNat 85726, .ofNat 7591, .negSucc 83812, .ofNat 122834, .negSucc 123262, .ofNat 97917, .negSucc 63979, .ofNat 34565, .negSucc 15251, .ofNat 5358, .negSucc 1438, .ofNat 277, .negSucc 33, .ofNat 2]
noncomputable def poly13_50_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 33, .ofNat 212, .negSucc 928, .ofNat 3162, .negSucc 8796, .ofNat 20608, .negSucc 41330, .ofNat 71439, .negSucc 105947, .ofNat 131790, .negSucc 128199, .ofNat 72257, .ofNat 50480, .negSucc 233811, .ofNat 443931, .negSucc 624506, .ofNat 715867, .negSucc 681287, .ofNat 525852, .negSucc 294847, .ofNat 51682, .ofNat 149451, .negSucc 278443, .ofNat 328219, .negSucc 308399, .ofNat 241553, .negSucc 158072, .ofNat 85360, .negSucc 37286, .ofNat 12819, .negSucc 3333, .ofNat 616, .negSucc 71, .ofNat 4]
noncomputable def poly13_50_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 30, .ofNat 169, .negSucc 613, .ofNat 1611, .negSucc 3080, .ofNat 3949, .negSucc 1749, .negSucc 6385, .ofNat 20842, .negSucc 36228, .ofNat 41314, .negSucc 24886, .negSucc 14690, .ofNat 64093, .negSucc 101096, .ofNat 110375, .negSucc 96456, .ofNat 80532, .negSucc 81082, .ofNat 95179, .negSucc 99697, .ofNat 73541, .negSucc 19533, .negSucc 36411, .ofNat 67555, .negSucc 66702, .ofNat 46439, .negSucc 24160, .ofNat 9449, .negSucc 2715, .ofNat 544, .negSucc 67, .ofNat 4]
noncomputable def poly13_50_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 44, .ofNat 271, .negSucc 1119, .ofNat 3510, .negSucc 8776, .ofNat 18045, .negSucc 31044, .ofNat 45058, .negSucc 54927, .ofNat 54446, .negSucc 38219, .ofNat 2871, .ofNat 52364, .negSucc 124057, .ofNat 201185, .negSucc 262274, .ofNat 278459, .negSucc 226015, .ofNat 104456, .ofNat 52732, .negSucc 188333, .ofNat 252351, .negSucc 232637, .ofNat 159352, .negSucc 79398, .ofNat 24774, .negSucc 656, .negSucc 4382, .ofNat 2841, .negSucc 1027, .ofNat 235, .negSucc 31, .ofNat 2]
noncomputable def poly13_50_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 69, .negSucc 306, .ofNat 1058, .negSucc 2938, .ofNat 6720, .negSucc 12758, .ofNat 20097, .negSucc 25884, .ofNat 26109, .negSucc 17768, .ofNat 1044, .ofNat 20811, .negSucc 44286, .ofNat 68337, .negSucc 93192, .ofNat 115377, .negSucc 124426, .ofNat 107148, .negSucc 58236, .negSucc 11467, .ofNat 77707, .negSucc 116322, .ofNat 117767, .negSucc 91203, .ofNat 55654, .negSucc 26759, .ofNat 9969, .negSucc 2781, .ofNat 548, .negSucc 67, .ofNat 4]
noncomputable def poly13_50_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 57, .negSucc 232, .ofNat 758, .negSucc 2079, .ofNat 5010, .negSucc 10844, .ofNat 21248, .negSucc 37322, .ofNat 57371, .negSucc 73942, .ofNat 72955, .negSucc 38523, .negSucc 36058, .ofNat 137766, .negSucc 234333, .ofNat 290339, .negSucc 288823, .ofNat 239900, .negSucc 167839, .ofNat 89869, .negSucc 8983, .negSucc 73383, .ofNat 143261, .negSucc 178638, .ofNat 168754, .negSucc 125428, .ofNat 73868, .negSucc 34221, .ofNat 12237, .negSucc 3263, .ofNat 612, .negSucc 71, .ofNat 4]
noncomputable def poly13_50_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 59, .negSucc 257, .ofNat 911, .negSucc 2671, .ofNat 6560, .negSucc 13437, .ofNat 22683, .negSucc 30568, .ofNat 30059, .negSucc 13792, .negSucc 20083, .ofNat 63029, .negSucc 97137, .ofNat 103746, .negSucc 75162, .ofNat 21658, .ofNat 31907, .negSucc 59076, .ofNat 47518, .negSucc 7439, .negSucc 34577, .ofNat 53789, .negSucc 43798, .ofNat 17716, .ofNat 5542, .negSucc 15683, .ofNat 14341, .negSucc 8558, .ofNat 3663, .negSucc 1129, .ofNat 241, .negSucc 31, .ofNat 2]
noncomputable def poly13_50_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 44, .negSucc 141, .ofNat 308, .negSucc 335, .negSucc 544, .ofNat 4012, .negSucc 12361, .ofNat 26853, .negSucc 44792, .ofNat 57483, .negSucc 52393, .ofNat 20879, .ofNat 32941, .negSucc 90616, .ofNat 129725, .negSucc 139302, .ofNat 125976, .negSucc 103786, .ofNat 78290, .negSucc 43078, .negSucc 6988, .ofNat 62114, .negSucc 100950, .ofNat 108200, .negSucc 87036, .ofNat 54373, .negSucc 26492, .ofNat 9935, .negSucc 2779, .ofNat 548, .negSucc 67, .ofNat 4]
noncomputable def poly13_50_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 31, .negSucc 56, .negSucc 56, .ofNat 803, .negSucc 3255, .ofNat 9049, .negSucc 19727, .ofNat 35346, .negSucc 52659, .ofNat 64019, .negSucc 58548, .ofNat 26808, .ofNat 32288, .negSucc 106958, .ofNat 176163, .negSucc 221619, .ofNat 239294, .negSucc 238292, .ofNat 226031, .negSucc 194970, .ofNat 128146, .negSucc 21121, .negSucc 102230, .ofNat 199012, .negSucc 235488, .ofNat 209246, .negSucc 146891, .ofNat 82416, .negSucc 36728, .ofNat 12751, .negSucc 3329, .ofNat 616, .negSucc 71, .ofNat 4]
noncomputable def poly13_50_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 6, .ofNat 19, .ofNat 13, .negSucc 307, .ofNat 1353, .negSucc 3639, .ofNat 6636, .negSucc 7204, .negSucc 932, .ofNat 24359, .negSucc 63126, .ofNat 103802, .negSucc 119652, .ofNat 82628, .ofNat 17670, .negSucc 161426, .ofNat 304051, .negSucc 397744, .ofNat 414022, .negSucc 352094, .ofNat 231927, .negSucc 83345, .negSucc 59822, .ofNat 164263, .negSucc 207639, .ofNat 190655, .negSucc 137147, .ofNat 78510, .negSucc 35566, .ofNat 12508, .negSucc 3297, .ofNat 614, .negSucc 71, .ofNat 4]
noncomputable def poly13_50_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 132, .negSucc 549, .ofNat 1759, .negSucc 4550, .ofNat 9850, .negSucc 18249, .ofNat 29433, .negSucc 41749, .ofNat 52080, .negSucc 55698, .ofNat 45928, .negSucc 14147, .negSucc 48092, .ofNat 143399, .negSucc 260593, .ofNat 370065, .negSucc 429427, .ofNat 401732, .negSucc 278297, .ofNat 90586, .ofNat 100738, .negSucc 235596, .ofNat 283906, .negSucc 255191, .ofNat 184859, .negSucc 110405, .ofNat 54468, .negSucc 21954, .ofNat 7068, .negSucc 1749, .ofNat 313, .negSucc 35, .ofNat 2]
noncomputable def poly13_50_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 133, .negSucc 562, .ofNat 1849, .negSucc 4993, .ofNat 11585, .negSucc 23921, .ofNat 45160, .negSucc 78756, .ofNat 125439, .negSucc 176310, .ofNat 205013, .negSucc 168210, .ofNat 24379, .ofNat 231966, .negSucc 544076, .ofNat 805240, .negSucc 915061, .ofNat 842704, .negSucc 642965, .ofNat 407856, .negSucc 197407, .ofNat 14154, .ofNat 161173, .negSucc 320028, .ofNat 419925, .negSucc 424909, .ofNat 343524, .negSucc 224013, .ofNat 117607, .negSucc 49178, .ofNat 16045, .negSucc 3943, .ofNat 688, .negSucc 75, .ofNat 4]
noncomputable def poly13_50_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 136, .negSucc 604, .ofNat 2140, .negSucc 6301, .ofNat 15786, .negSucc 33871, .ofNat 62085, .negSucc 95927, .ofNat 120931, .negSucc 113667, .ofNat 51576, .ofNat 70704, .negSucc 228725, .ofNat 371591, .negSucc 444227, .ofNat 416559, .negSucc 299826, .ofNat 138477, .ofNat 16107, .negSucc 131009, .ofNat 199882, .negSucc 232166, .ofNat 236890, .negSucc 216580, .ofNat 173885, .negSucc 119069, .ofNat 67643, .negSucc 31044, .ofNat 11171, .negSucc 3026, .ofNat 580, .negSucc 69, .ofNat 4]
noncomputable def poly13_50_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 19, .ofNat 106, .negSucc 375, .ofNat 973, .negSucc 1890, .ofNat 2744, .negSucc 2826, .ofNat 1811, .negSucc 685, .ofNat 1620, .negSucc 5652, .ofNat 9486, .negSucc 5112, .negSucc 14812, .ofNat 48131, .negSucc 78014, .ofNat 77788, .negSucc 25171, .negSucc 81343, .ofNat 213635, .negSucc 320310, .ofNat 350013, .negSucc 281765, .ofNat 141900, .ofNat 8716, .negSucc 111193, .ofNat 141752, .negSucc 116941, .ofNat 71841, .negSucc 33874, .ofNat 12199, .negSucc 3261, .ofNat 612, .negSucc 71, .ofNat 4]
noncomputable def poly13_50_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 34, .ofNat 221, .negSucc 968, .ofNat 3263, .negSucc 8888, .ofNat 20204, .negSucc 39012, .ofNat 64496, .negSucc 90826, .ofNat 105854, .negSucc 92528, .ofNat 34416, .ofNat 75072, .negSucc 223296, .ofNat 375760, .negSucc 486213, .ofNat 517610, .negSucc 461226, .ofNat 339092, .negSucc 187360, .ofNat 35732, .ofNat 99074, .negSucc 204600, .ofNat 265333, .negSucc 269696, .ofNat 223515, .negSucc 151691, .ofNat 83686, .negSucc 36977, .ofNat 12783, .negSucc 3331, .ofNat 616, .negSucc 71, .ofNat 4]
noncomputable def poly13_50_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 32, .ofNat 193, .negSucc 769, .ofNat 2316, .negSucc 5524, .ofNat 10775, .negSucc 17515, .ofNat 24054, .negSucc 28089, .ofNat 27523, .negSucc 20430, .ofNat 4154, .ofNat 24586, .negSucc 66351, .ofNat 113779, .negSucc 150111, .ofNat 156348, .negSucc 124301, .ofNat 65386, .negSucc 6021, .negSucc 28882, .ofNat 32072, .negSucc 16416, .ofNat 1872, .ofNat 796, .ofNat 5118, .negSucc 10534, .ofNat 10662, .negSucc 7062, .ofNat 3280, .negSucc 1071, .ofNat 237, .negSucc 31, .ofNat 2]
noncomputable def poly13_50_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 46, .ofNat 292, .negSucc 1233, .ofNat 3912, .negSucc 9739, .ofNat 19422, .negSucc 30916, .ofNat 37755, .negSucc 30145, .ofNat 490, .ofNat 48728, .negSucc 100701, .ofNat 129722, .negSucc 115694, .ofNat 58360, .ofNat 20725, .negSucc 91564, .ofNat 133919, .negSucc 144823, .ofNat 130867, .negSucc 96929, .ofNat 45704, .ofNat 13459, .negSucc 61827, .ofNat 82498, .negSucc 73770, .ofNat 49160, .negSucc 24992, .ofNat 9638, .negSucc 2743, .ofNat 546, .negSucc 67, .ofNat 4]
noncomputable def poly13_50_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 66, .negSucc 272, .ofNat 858, .negSucc 2155, .ofNat 4495, .negSucc 8066, .ofNat 13067, .negSucc 20185, .ofNat 30745, .negSucc 44996, .ofNat 58115, .negSucc 56731, .ofNat 21914, .ofNat 58141, .negSucc 171976, .ofNat 280567, .negSucc 335898, .ofNat 313980, .negSucc 235225, .ofNat 150147, .negSucc 98554, .ofNat 78554, .negSucc 55471, .ofNat 1871, .ofNat 72532, .negSucc 130726, .ofNat 144227, .negSucc 115923, .ofNat 71148, .negSucc 33677, .ofNat 12169, .negSucc 3259, .ofNat 612, .negSucc 71, .ofNat 4]
noncomputable def poly13_50_s39 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 67, .negSucc 285, .ofNat 944, .negSucc 2529, .ofNat 5654, .negSucc 10635, .ofNat 16691, .negSucc 20948, .ofNat 18156, .negSucc 2296, .negSucc 29320, .ofNat 71353, .negSucc 109331, .ofNat 125704, .negSucc 110775, .ofNat 69997, .negSucc 19795, .negSucc 25378, .ofNat 61923, .negSucc 92207, .ofNat 112385, .negSucc 109473, .ofNat 74158, .negSucc 15573, .negSucc 40396, .ofNat 69808, .negSucc 67541, .ofNat 46644, .negSucc 24190, .ofNat 9451, .negSucc 2715, .ofNat 544, .negSucc 67, .ofNat 4]
noncomputable def poly13_50_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 68, .negSucc 299, .ofNat 1048, .negSucc 3070, .ofNat 7848, .negSucc 17934, .ofNat 37103, .negSucc 69415, .ofNat 115942, .negSucc 168636, .ofNat 204269, .negSucc 185421, .ofNat 75420, .ofNat 135301, .negSucc 408158, .ofNat 662439, .negSucc 813496, .ofNat 819063, .negSucc 696563, .ofNat 497609, .negSucc 266692, .ofNat 25469, .ofNat 207661, .negSucc 395283, .ofNat 490654, .negSucc 472821, .ofNat 368051, .negSucc 233518, .ofNat 120327, .negSucc 49722, .ofNat 16113, .negSucc 3947, .ofNat 688, .negSucc 75, .ofNat 4]
noncomputable def poly13_50_s41 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 70, .negSucc 326, .ofNat 1228, .negSucc 3841, .ofNat 10153, .negSucc 22718, .ofNat 42822, .negSucc 66882, .ofNat 82999, .negSucc 71698, .ofNat 14507, .ofNat 91384, .negSucc 221307, .ofNat 325520, .negSucc 349558, .ofNat 263000, .negSucc 78990, .negSucc 148011, .ofNat 344966, .negSucc 450584, .ofNat 438698, .negSucc 325893, .ofNat 162081, .negSucc 8132, .negSucc 90399, .ofNat 120710, .negSucc 101161, .ofNat 63005, .negSucc 30177, .ofNat 11067, .negSucc 3020, .ofNat 580, .negSucc 69, .ofNat 4]
noncomputable def poly13_50_s42 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 54, .negSucc 194, .ofNat 493, .negSucc 775, .ofNat 50, .ofNat 4362, .negSucc 17111, .ofNat 42915, .negSucc 81285, .ofNat 119868, .negSucc 132605, .ofNat 89699, .ofNat 21275, .negSucc 176190, .ofNat 315716, .negSucc 373721, .ofNat 316318, .negSucc 162601, .negSucc 28496, .ofNat 193162, .negSucc 292440, .ofNat 320271, .negSucc 293490, .ofNat 236838, .negSucc 171967, .ofNat 112881, .negSucc 66313, .ofNat 34060, .negSucc 14788, .ofNat 5208, .negSucc 1412, .ofNat 275, .negSucc 33, .ofNat 2]
noncomputable def poly13_50_s43 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 8, .ofNat 40, .negSucc 96, .ofNat 44, .ofNat 711, .negSucc 3659, .ofNat 11367, .negSucc 26670, .ofNat 50467, .negSucc 78595, .ofNat 99690, .negSucc 96389, .ofNat 51400, .ofNat 42803, .negSucc 175129, .ofNat 314456, .negSucc 419876, .ofNat 459355, .negSucc 425052, .ofNat 333518, .negSucc 210920, .ofNat 77769, .ofNat 52721, .negSucc 165116, .ofNat 237715, .negSucc 253526, .ofNat 215627, .negSucc 148565, .ofNat 82725, .negSucc 36764, .ofNat 12753, .negSucc 3329, .ofNat 616, .negSucc 71, .ofNat 4]
noncomputable def poly13_50_s44 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 27, .negSucc 13, .negSucc 291, .ofNat 1625, .negSucc 5159, .ofNat 11436, .negSucc 17792, .ofNat 15630, .ofNat 8826, .negSucc 66354, .ofNat 150231, .negSucc 224974, .ofNat 232571, .negSucc 122177, .negSucc 110545, .ofNat 404462, .negSucc 656758, .ofNat 779268, .negSucc 745543, .ofNat 591223, .negSucc 373120, .ofNat 132013, .ofNat 106313, .negSucc 307505, .ofNat 425829, .negSucc 433853, .ofNat 349572, .negSucc 226805, .ofNat 118530, .negSucc 49389, .ofNat 16075, .negSucc 3945, .ofNat 688, .negSucc 75, .ofNat 4]
noncomputable def poly13_50_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 23, .ofNat 156, .negSucc 705, .ofNat 2464, .negSucc 6994, .ofNat 16676, .negSucc 34015, .ofNat 59873, .negSucc 90681, .ofNat 115832, .negSucc 117443, .ofNat 74969, .ofNat 25129, .negSucc 178537, .ofNat 358275, .negSucc 521080, .ofNat 622870, .negSucc 634261, .ofNat 548201, .negSucc 379498, .ofNat 161401, .ofNat 59269, .negSucc 232479, .ofNat 322190, .negSucc 321950, .ofNat 256680, .negSucc 167379, .ofNat 89291, .negSucc 38466, .ofNat 13064, .negSucc 3365, .ofNat 618, .negSucc 71, .ofNat 4]
noncomputable def poly13_50_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 23, .ofNat 157, .negSucc 720, .ofNat 2582, .negSucc 7639, .ofNat 19411, .negSucc 43508, .ofNat 87584, .negSucc 159560, .ofNat 262085, .negSucc 381569, .ofNat 474899, .negSucc 465235, .ofNat 262989, .ofNat 183120, .negSucc 828060, .ofNat 1512695, .negSucc 2020404, .ofNat 2186344, .negSucc 1982427, .ofNat 1509705, .negSucc 909625, .ofNat 281541, .ofNat 320750, .negSucc 835163, .ofNat 1167441, .negSucc 1241060, .ofNat 1067514, .negSucc 754222, .ofNat 437745, .negSucc 207057, .ofNat 78621, .negSucc 23392, .ofNat 5252, .negSucc 835, .ofNat 84, .negSucc 3]
noncomputable def poly13_50_s47 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 23, .ofNat 159, .negSucc 749, .ofNat 2789, .negSucc 8590, .ofNat 22487, .negSucc 50597, .ofNat 98087, .negSucc 162746, .ofNat 226609, .negSucc 251688, .ofNat 188199, .ofNat 1332, .negSucc 310544, .ofNat 670067, .negSucc 959679, .ofNat 1054656, .negSucc 886459, .ofNat 484763, .ofNat 26177, .negSucc 480018, .ofNat 743959, .negSucc 775212, .ofNat 626533, .negSucc 402432, .ofNat 199236, .negSucc 66474, .ofNat 4769, .ofNat 11514, .negSucc 9283, .ofNat 4237, .negSucc 1302, .ofNat 269, .negSucc 33, .ofNat 2]
noncomputable def poly13_50_s48 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 21, .ofNat 127, .negSucc 489, .ofNat 1375, .negSucc 2853, .ofNat 4121, .negSucc 2698, .negSucc 5491, .ofNat 24096, .negSucc 52335, .ofNat 81295, .negSucc 94086, .ofNat 72245, .negSucc 6449, .negSucc 94693, .ofNat 204985, .negSucc 292235, .ofNat 334763, .negSucc 330623, .ofNat 291770, .negSucc 228906, .ofNat 143366, .negSucc 35668, .negSucc 79279, .ofNat 170613, .negSucc 209738, .ofNat 191569, .negSucc 137551, .ofNat 78638, .negSucc 35590, .ofNat 12510, .negSucc 3297, .ofNat 614, .negSucc 71, .ofNat 4]
noncomputable def poly13_50_s49 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 37, .ofNat 258, .negSucc 1214, .ofNat 4404, .negSucc 12979, .ofNat 32163, .negSucc 68417, .ofNat 126435, .negSucc 203596, .ofNat 283241, .negSucc 330266, .ofNat 294406, .negSucc 125384, .negSucc 201519, .ofNat 660052, .negSucc 1163956, .ofNat 1586048, .negSucc 1801600, .ofNat 1736247, .negSucc 1394500, .ofNat 856432, .negSucc 247455, .negSucc 302369, .ofNat 693228, .negSucc 876359, .ofNat 860134, .negSucc 701644, .ofNat 483312, .negSucc 280410, .ofNat 135430, .negSucc 53437, .ofNat 16769, .negSucc 4021, .ofNat 692, .negSucc 75, .ofNat 4]
noncomputable def poly13_50_s50 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 35, .ofNat 227, .negSucc 969, .ofNat 3099, .negSucc 7749, .ofNat 15467, .negSucc 24545, .ofNat 29753, .negSucc 23453, .ofNat 295, .ofNat 36640, .negSucc 73388, .ofNat 90787, .negSucc 76547, .ofNat 34995, .ofNat 15078, .negSucc 55123, .ofNat 82530, .negSucc 111602, .ofNat 155593, .negSucc 205144, .ofNat 226949, .negSucc 189655, .ofNat 94947, .ofNat 17674, .negSucc 98848, .ofNat 123723, .negSucc 102479, .ofNat 63537, .negSucc 30329, .ofNat 11093, .negSucc 3022, .ofNat 580, .negSucc 69, .ofNat 4]
noncomputable def poly13_50_s51 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 50, .ofNat 341, .negSucc 1549, .ofNat 5303, .negSucc 14369, .ofNat 31709, .negSucc 57738, .ofNat 86845, .negSucc 106248, .ofNat 100476, .negSucc 60645, .negSucc 8035, .ofNat 88631, .negSucc 165187, .ofNat 234782, .negSucc 304517, .ofNat 371895, .negSucc 406814, .ofNat 359651, .negSucc 199604, .negSucc 45205, .ofNat 286770, .negSucc 427225, .ofNat 423161, .negSucc 309491, .ofNat 164980, .negSucc 55012, .ofNat 438, .ofNat 13364, .negSucc 9967, .ofNat 4415, .negSucc 1330, .ofNat 271, .negSucc 33, .ofNat 2]

noncomputable def poly13_50 : ℕ → List ℤ
  | 0 => poly13_50_s0
  | 1 => poly13_50_s1
  | 2 => poly13_50_s2
  | 3 => poly13_50_s3
  | 4 => poly13_50_s4
  | 5 => poly13_50_s5
  | 6 => poly13_50_s6
  | 7 => poly13_50_s7
  | 8 => poly13_50_s8
  | 9 => poly13_50_s9
  | 10 => poly13_50_s10
  | 11 => poly13_50_s11
  | 12 => poly13_50_s12
  | 13 => poly13_50_s13
  | 14 => poly13_50_s14
  | 15 => poly13_50_s15
  | 16 => poly13_50_s16
  | 17 => poly13_50_s17
  | 18 => poly13_50_s18
  | 19 => poly13_50_s19
  | 20 => poly13_50_s20
  | 21 => poly13_50_s21
  | 22 => poly13_50_s22
  | 23 => poly13_50_s23
  | 24 => poly13_50_s24
  | 25 => poly13_50_s25
  | 26 => poly13_50_s26
  | 27 => poly13_50_s27
  | 28 => poly13_50_s28
  | 29 => poly13_50_s29
  | 30 => poly13_50_s30
  | 31 => poly13_50_s31
  | 32 => poly13_50_s32
  | 33 => poly13_50_s33
  | 34 => poly13_50_s34
  | 35 => poly13_50_s35
  | 36 => poly13_50_s36
  | 37 => poly13_50_s37
  | 38 => poly13_50_s38
  | 39 => poly13_50_s39
  | 40 => poly13_50_s40
  | 41 => poly13_50_s41
  | 42 => poly13_50_s42
  | 43 => poly13_50_s43
  | 44 => poly13_50_s44
  | 45 => poly13_50_s45
  | 46 => poly13_50_s46
  | 47 => poly13_50_s47
  | 48 => poly13_50_s48
  | 49 => poly13_50_s49
  | 50 => poly13_50_s50
  | 51 => poly13_50_s51
  | 52 => []
  | 53 => polyD13_50
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit13_50 : OrbitCert where
  a := 13
  b := 50
  k := 1
  n := 52
  node := node13_50
  win := winIdx13_50
  lose := loseIdx13_50
  dist := dist13_50
  poly := poly13_50
  polyD := polyD13_50

theorem orbit13_50_graph : orbit13_50.checkGraph = true := by
  decide +kernel

theorem orbit13_50_harmonic_part1 :
    (List.range' 0 20).all orbit13_50.harmonicAt = true := by
  decide +kernel

theorem orbit13_50_harmonic_part2 :
    (List.range' 20 20).all orbit13_50.harmonicAt = true := by
  decide +kernel

theorem orbit13_50_harmonic_part3 :
    (List.range' 40 12).all orbit13_50.harmonicAt = true := by
  decide +kernel

theorem orbit13_50_harmonic : ∀ i < orbit13_50.n, orbit13_50.harmonicAt i = true := by
  intro i hi
  have hn : orbit13_50.n = 52 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 52)) with h | h | h
  · exact range'_all_apply orbit13_50_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit13_50_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit13_50_harmonic_part3 (by omega) (by omega)

theorem orbit13_50_excess :
    zpolyEq (orbit13_50.excessPoly 19 31 6)
      (zpolyShift 4 (zpolyMulOneSub2W polyR13_50)) = true := by
  decide +kernel

theorem polyR13_50_bern : bernCert polyR13_50 bernR13_50 = true := by
  decide +kernel

theorem polyD13_50_bern : bernCert polyD13_50 bernD13_50 = true := by
  decide +kernel

theorem polyR13_50_quarter : homogQuarter polyR13_50 = (10125333595930842648, 34) := by
  decide +kernel

theorem polyD13_50_quarter : homogQuarter polyD13_50 = (1546951994933384844688, 37) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{13/50} ⊆ S_{13/50}`: the cap is obstructed. -/
theorem coarseGrid_subset_13_50 :
    CoarseGrid 50 ⊆ ReachableOneSubL ((13 : ℝ) / 50) := by
  have hmem : (13, 50) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (13, 50) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 13/50`. -/
theorem no_schweinsberg_13_50 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((13 : ℝ) / 50) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 13) (b := 50)
    (by omega) (by omega) coarseGrid_subset_13_50

theorem fortune_13_50_mem :
    ((37 : ℝ) / 100) ∈ Set.Ioo ((13 : ℝ) / 50) (1 - ((13 : ℝ) / 50)) := by
  constructor <;> norm_num

theorem stake_13_50_lt_boldStake :
    ((1 : ℝ) / 4) < boldStake ((13 : ℝ) / 50) ((37 : ℝ) / 100) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_13_50 :
    IsValidStake ((13 : ℝ) / 50) ((37 : ℝ) / 100) ((1 : ℝ) / 4) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR13_50_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR13_50 w :=
  zpolyEval_pos_of_bernCert polyR13_50_bern hw

lemma polyD13_50_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD13_50 w :=
  zpolyEval_pos_of_bernCert polyD13_50_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 13/50` at
`(37/100, 1/4)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_13_50_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 50) w Q) :
    bellmanExcess w Q ((37 : ℝ) / 100) ((1 : ℝ) / 4) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR13_50 w / zpolyEval polyD13_50 w :=
  orbit13_50.excess_eq orbit13_50_graph orbit13_50_harmonic
    (ix := 19) (ip := 31) (im := 6) (by decide) (by decide) (by decide)
    orbit13_50_excess
    (by rw [show orbit13_50.a = 13 from rfl, show orbit13_50.b = 50 from rfl]; norm_num)
    (by rw [show orbit13_50.node 19 = 37 from rfl, show orbit13_50.M = 100 from rfl]; norm_num)
    (by rw [show orbit13_50.node 31 = 62 from rfl, show orbit13_50.M = 100 from rfl]; norm_num)
    (by rw [show orbit13_50.node 6 = 12 from rfl, show orbit13_50.M = 100 from rfl]; norm_num)
    hw (polyD13_50_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_13_50_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((13 : ℝ) / 50) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((37 : ℝ) / 100) ((1 : ℝ) / 4) =
      1265666699491355331 / 1546951994933384844688 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_13_50_eq_rat hw hQ, zpolyEval_quarter polyR13_50_quarter,
    zpolyEval_quarter polyD13_50_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1/4` strictly beats bold play at `37/100`. -/
theorem bellmanExcess_13_50_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((13 : ℝ) / 50) w Q) :
    0 < bellmanExcess w Q ((37 : ℝ) / 100) ((1 : ℝ) / 4) := by
  rw [bellmanExcess_13_50_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR13_50_pos hw
  have hD_pos := polyD13_50_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (13/50) w` has strictly positive
one-step Bellman excess at `(37/100, 1/4)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_13_50_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((13 : ℝ) / 50) w) ((37 : ℝ) / 100) ((1 : ℝ) / 4) :=
  bellmanExcess_13_50_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 13/50` (used in `Sturm50`). -/
theorem witness_13_50 :
    ∃ x s : ℝ, x ∈ DyadicOver 50 ∧ s ∈ DyadicOver 50 ∧
      0 < s ∧ s < boldStake ((13 : ℝ) / 50) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 50) w) x s :=
  ⟨((37 : ℝ) / 100), ((1 : ℝ) / 4),
    ⟨1, 37, by push_cast; norm_num⟩,
    ⟨1, 25, by push_cast; norm_num⟩,
    by norm_num, stake_13_50_lt_boldStake, fun _ hw => boldValue_13_50_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 13/50` (used in `Sturm50`). -/
theorem valid_witness_13_50 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((13 : ℝ) / 50) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((13 : ℝ) / 50) w) x s :=
  ⟨((37 : ℝ) / 100), ⟨by norm_num, by norm_num⟩, ((1 : ℝ) / 4), isValidStake_13_50,
    fun _ hw => boldValue_13_50_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

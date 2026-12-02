module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/35`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 23/70` and stake `s = 3/14` (bold stake `8/35`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 38 states `node i / 70`
(`70 = 2^1 · 35`). Each state's bold value is `poly i / D` with `D` of degree
36; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 27. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_35 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 23
  | 13 => 24
  | 14 => 26
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 39
  | 22 => 40
  | 23 => 42
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 50
  | 28 => 52
  | 29 => 54
  | 30 => 55
  | 31 => 56
  | 32 => 58
  | 33 => 60
  | 34 => 62
  | 35 => 64
  | 36 => 66
  | 37 => 68
  | 38 => 0
  | 39 => 70
  | _ => 0

noncomputable def winIdx8_35 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 10
  | 6 => 13
  | 7 => 15
  | 8 => 17
  | 9 => 18
  | 10 => 19
  | 11 => 20
  | 12 => 21
  | 13 => 22
  | 14 => 23
  | 15 => 24
  | 16 => 25
  | 17 => 26
  | 18 => 27
  | 19 => 28
  | 20 => 29
  | 21 => 30
  | 22 => 31
  | 23 => 32
  | 24 => 33
  | 25 => 34
  | 26 => 35
  | 27 => 36
  | 28 => 37
  | 29 => 39
  | 30 => 39
  | 31 => 39
  | 32 => 39
  | 33 => 39
  | 34 => 39
  | 35 => 39
  | 36 => 39
  | 37 => 39
  | _ => 38

noncomputable def loseIdx8_35 : ℕ → ℕ
  | 0 => 38
  | 1 => 38
  | 2 => 38
  | 3 => 38
  | 4 => 38
  | 5 => 38
  | 6 => 38
  | 7 => 38
  | 8 => 38
  | 9 => 0
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | 13 => 4
  | 14 => 5
  | 15 => 6
  | 16 => 7
  | 17 => 8
  | 18 => 9
  | 19 => 10
  | 20 => 11
  | 21 => 12
  | 22 => 13
  | 23 => 14
  | 24 => 15
  | 25 => 16
  | 26 => 17
  | 27 => 18
  | 28 => 19
  | 29 => 20
  | 30 => 22
  | 31 => 23
  | 32 => 25
  | 33 => 27
  | 34 => 29
  | 35 => 32
  | 36 => 34
  | 37 => 36
  | _ => 38

noncomputable def dist8_35 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 3
  | 19 => 3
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
  | _ => 0

/-- Common denominator `D` (degree 36) of every orbit value. -/
noncomputable def polyD8_35 : List ℤ := [.ofNat 1, .negSucc 12, .ofNat 87, .negSucc 389, .ofNat 1301, .negSucc 3411, .ofNat 7273, .negSucc 12874, .ofNat 19197, .negSucc 24283, .ofNat 25994, .negSucc 22997, .ofNat 15459, .negSucc 5066, .negSucc 5623, .ofNat 14413, .negSucc 20561, .ofNat 24915, .negSucc 29001, .ofNat 34306, .negSucc 42421, .ofNat 55167, .negSucc 73389, .ofNat 95061, .negSucc 114642, .ofNat 124956, .negSucc 120776, .ofNat 102027, .negSucc 74287, .ofNat 45925, .negSucc 23686, .ofNat 9976, .negSucc 3334, .ofNat 850, .negSucc 154, .ofNat 18, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 27). -/
noncomputable def polyR8_35 : List ℤ := [.ofNat 1, .negSucc 12, .ofNat 84, .negSucc 357, .ofNat 1130, .negSucc 2819, .ofNat 5817, .negSucc 10263, .ofNat 15925, .negSucc 22176, .ofNat 28075, .negSucc 32567, .ofNat 35011, .negSucc 35695, .ofNat 35748, .negSucc 36281, .ofNat 37547, .negSucc 38635, .ofNat 37807, .negSucc 33492, .ofNat 25699, .negSucc 16463, .ofNat 8532, .negSucc 3462, .ofNat 1057, .negSucc 227, .ofNat 31, .negSucc 1]

noncomputable def bernR8_35 : List ℕ := [269892, 8765302, 137428328, 1385239752, 10084764304, 56474729984, 252967731840, 930443768192, 2862473339136, 7464549082624, 16660521768960, 32050217768960, 53398977994752, 77288845737984, 97322769481728, 106612739112960, 101446366396416, 83588240769024, 59348431929344, 36056030773248, 18562313879552, 7990822305792, 2823974551552, 798142496768, 173509967872, 27246198784, 2751463424, 134217728]

noncomputable def bernD8_35 : List ℕ := [1013107095, 36471855420, 644043296484, 7430302763856, 62936979600336, 417005494222080, 2248637022580672, 10137334082546304, 38952197044646400, 129411771296378368, 375836746840923136, 962251112208588800, 2186331786741215232, 4431276051389554688, 8043906178714763264, 13117462482675269632, 19259049911777099776, 25495229678623653888, 30455438391767990272, 32833443529536045056, 31930315067900297216, 27979207863993106432, 22051022601348710400, 15591120098516008960, 9856270293914353664, 5546813252857495552, 2763575079974469632, 1210506204002910208, 462056140889391104, 151965976512954368, 42435738247102464, 9865325130547200, 1857955607609344, 272352466173952, 29154238005248, 2027224563712, 68719476736]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_35_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 20, .ofNat 113, .negSucc 399, .ofNat 1026, .negSucc 1998, .ofNat 3068, .negSucc 3964, .ofNat 5099, .negSucc 8042, .ofNat 14863, .negSucc 26338, .ofNat 40632, .negSucc 53851, .ofNat 62189, .negSucc 63946, .ofNat 60298, .negSucc 54437, .ofNat 49381, .negSucc 45690, .ofNat 41323, .negSucc 34088, .ofNat 24218, .negSucc 14253, .ofNat 6752, .negSucc 2499, .ofNat 696, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 20, .ofNat 113, .negSucc 399, .ofNat 1026, .negSucc 1998, .ofNat 3068, .negSucc 3964, .ofNat 5099, .negSucc 8042, .ofNat 14863, .negSucc 26338, .ofNat 40632, .negSucc 53851, .ofNat 62189, .negSucc 63946, .ofNat 60298, .negSucc 54437, .ofNat 49381, .negSucc 45690, .ofNat 41323, .negSucc 34088, .ofNat 24218, .negSucc 14253, .ofNat 6752, .negSucc 2499, .ofNat 696, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 66, .negSucc 275, .ofNat 890, .negSucc 2331, .ofNat 5138, .negSucc 9761, .ofNat 16335, .negSucc 24515, .ofNat 33526, .negSucc 42313, .ofNat 49798, .negSucc 55210, .ofNat 58637, .negSucc 61501, .ofNat 66399, .negSucc 75745, .ofNat 89711, .negSucc 104789, .ofNat 114519, .negSucc 112651, .ofNat 97161, .negSucc 72050, .ofNat 45158, .negSucc 23501, .ofNat 9948, .negSucc 3332, .ofNat 850, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 25, .ofNat 7, .negSucc 406, .ofNat 2071, .negSucc 6605, .ofNat 15795, .negSucc 30314, .ofNat 48590, .negSucc 67023, .ofNat 81807, .negSucc 90911, .ofNat 94757, .negSucc 95339, .ofNat 94834, .negSucc 94598, .ofNat 95056, .negSucc 96262, .ofNat 98336, .negSucc 100800, .ofNat 101411, .negSucc 96405, .ofNat 83108, .negSucc 62735, .ofNat 40339, .negSucc 21576, .ofNat 9373, .negSucc 3211, .ofNat 834, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 20, .ofNat 113, .negSucc 399, .ofNat 1026, .negSucc 1998, .ofNat 3068, .negSucc 3964, .ofNat 5099, .negSucc 8042, .ofNat 14863, .negSucc 26338, .ofNat 40632, .negSucc 53851, .ofNat 62189, .negSucc 63946, .ofNat 60298, .negSucc 54437, .ofNat 49381, .negSucc 45690, .ofNat 41323, .negSucc 34088, .ofNat 24218, .negSucc 14253, .ofNat 6752, .negSucc 2499, .ofNat 696, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 48, .ofNat 311, .negSucc 1326, .ofNat 4225, .negSucc 10599, .ofNat 21671, .negSucc 36945, .ofNat 53510, .negSucc 67080, .ofNat 74634, .negSucc 76757, .ofNat 77822, .negSucc 83521, .ofNat 97151, .negSucc 116869, .ofNat 136103, .negSucc 147314, .ofNat 146547, .negSucc 135019, .ofNat 116840, .negSucc 95625, .ofNat 73330, .negSucc 51400, .ofNat 31897, .negSucc 16957, .ofNat 7477, .negSucc 2638, .ofNat 713, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 66, .negSucc 275, .ofNat 890, .negSucc 2331, .ofNat 5138, .negSucc 9761, .ofNat 16335, .negSucc 24515, .ofNat 33526, .negSucc 42313, .ofNat 49798, .negSucc 55210, .ofNat 58637, .negSucc 61501, .ofNat 66399, .negSucc 75745, .ofNat 89711, .negSucc 104789, .ofNat 114519, .negSucc 112651, .ofNat 97161, .negSucc 72050, .ofNat 45158, .negSucc 23501, .ofNat 9948, .negSucc 3332, .ofNat 850, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 25, .ofNat 7, .negSucc 406, .ofNat 2071, .negSucc 6605, .ofNat 15795, .negSucc 30314, .ofNat 48590, .negSucc 67023, .ofNat 81807, .negSucc 90911, .ofNat 94757, .negSucc 95339, .ofNat 94834, .negSucc 94598, .ofNat 95056, .negSucc 96262, .ofNat 98336, .negSucc 100800, .ofNat 101411, .negSucc 96405, .ofNat 83108, .negSucc 62735, .ofNat 40339, .negSucc 21576, .ofNat 9373, .negSucc 3211, .ofNat 834, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 20, .ofNat 113, .negSucc 399, .ofNat 1026, .negSucc 1998, .ofNat 3068, .negSucc 3964, .ofNat 5099, .negSucc 8042, .ofNat 14863, .negSucc 26338, .ofNat 40632, .negSucc 53851, .ofNat 62189, .negSucc 63946, .ofNat 60298, .negSucc 54437, .ofNat 49381, .negSucc 45690, .ofNat 41323, .negSucc 34088, .ofNat 24218, .negSucc 14253, .ofNat 6752, .negSucc 2499, .ofNat 696, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 34, .ofNat 211, .negSucc 850, .ofNat 2547, .negSucc 5970, .ofNat 11343, .negSucc 17898, .ofNat 23981, .negSucc 27876, .ofNat 28662, .negSucc 26205, .ofNat 20612, .negSucc 12029, .ofNat 1072, .ofNat 10917, .negSucc 22121, .ofNat 30748, .negSucc 35627, .ofNat 37030, .negSucc 36844, .ofNat 37120, .negSucc 37879, .ofNat 36846, .negSucc 31835, .ofNat 23260, .negSucc 13928, .ofNat 6671, .negSucc 2486, .ofNat 695, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 48, .ofNat 311, .negSucc 1326, .ofNat 4225, .negSucc 10599, .ofNat 21671, .negSucc 36945, .ofNat 53510, .negSucc 67080, .ofNat 74634, .negSucc 76757, .ofNat 77822, .negSucc 83521, .ofNat 97151, .negSucc 116869, .ofNat 136103, .negSucc 147314, .ofNat 146547, .negSucc 135019, .ofNat 116840, .negSucc 95625, .ofNat 73330, .negSucc 51400, .ofNat 31897, .negSucc 16957, .ofNat 7477, .negSucc 2638, .ofNat 713, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 64, .negSucc 252, .ofNat 757, .negSucc 1822, .ofNat 3698, .negSucc 6562, .ofNat 10533, .negSucc 15683, .ofNat 22027, .negSucc 29423, .ofNat 37547, .negSucc 45857, .ofNat 53560, .negSucc 59711, .ofNat 63863, .negSucc 66930, .ofNat 71298, .negSucc 79420, .ofNat 91643, .negSucc 104807, .ofNat 112975, .negSucc 110353, .ofNat 94992, .negSucc 70547, .ofNat 44377, .negSucc 23203, .ofNat 9869, .negSucc 3319, .ofNat 849, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 64, .negSucc 248, .ofNat 704, .negSucc 1467, .ofNat 2112, .negSucc 1285, .negSucc 3326, .ofNat 14081, .negSucc 31458, .ofNat 52312, .negSucc 70017, .ofNat 77498, .negSucc 71727, .ofNat 56531, .negSucc 41083, .ofNat 34850, .negSucc 42468, .ofNat 61718, .negSucc 85073, .ofNat 103728, .negSucc 112004, .ofNat 109267, .negSucc 97973, .ofNat 80719, .negSucc 59808, .ofNat 38546, .negSucc 20871, .ofNat 9192, .negSucc 3183, .ofNat 832, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 66, .negSucc 275, .ofNat 890, .negSucc 2331, .ofNat 5138, .negSucc 9761, .ofNat 16335, .negSucc 24515, .ofNat 33526, .negSucc 42313, .ofNat 49798, .negSucc 55210, .ofNat 58637, .negSucc 61501, .ofNat 66399, .negSucc 75745, .ofNat 89711, .negSucc 104789, .ofNat 114519, .negSucc 112651, .ofNat 97161, .negSucc 72050, .ofNat 45158, .negSucc 23501, .ofNat 9948, .negSucc 3332, .ofNat 850, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 54, .negSucc 205, .ofNat 634, .negSucc 1702, .ofNat 4155, .negSucc 9250, .ofNat 18549, .negSucc 33019, .ofNat 51837, .negSucc 71936, .ofNat 89315, .negSucc 101492, .ofNat 109200, .negSucc 115664, .ofNat 123926, .negSucc 134154, .ofNat 143022, .negSucc 145745, .ofNat 139478, .negSucc 125242, .ofNat 106671, .negSucc 86948, .ofNat 67278, .negSucc 48029, .ofNat 30441, .negSucc 16488, .ofNat 7371, .negSucc 2623, .ofNat 712, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 25, .ofNat 7, .negSucc 406, .ofNat 2071, .negSucc 6605, .ofNat 15795, .negSucc 30314, .ofNat 48590, .negSucc 67023, .ofNat 81807, .negSucc 90911, .ofNat 94757, .negSucc 95339, .ofNat 94834, .negSucc 94598, .ofNat 95056, .negSucc 96262, .ofNat 98336, .negSucc 100800, .ofNat 101411, .negSucc 96405, .ofNat 83108, .negSucc 62735, .ofNat 40339, .negSucc 21576, .ofNat 9373, .negSucc 3211, .ofNat 834, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 22, .ofNat 140, .negSucc 584, .ofNat 1871, .negSucc 4857, .ofNat 10625, .negSucc 20042, .ofNat 33116, .negSucc 48438, .ofNat 63371, .negSucc 75232, .ofNat 82926, .negSucc 87571, .ofNat 91389, .negSucc 95696, .ofNat 99934, .negSucc 102540, .ofNat 102736, .negSucc 101431, .ofNat 100419, .negSucc 100394, .ofNat 99496, .negSucc 93947, .ofNat 80901, .negSucc 61228, .ofNat 39558, .negSucc 21278, .ofNat 9294, .negSucc 3198, .ofNat 833, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 20, .ofNat 113, .negSucc 399, .ofNat 1026, .negSucc 1998, .ofNat 3068, .negSucc 3964, .ofNat 5099, .negSucc 8042, .ofNat 14863, .negSucc 26338, .ofNat 40632, .negSucc 53851, .ofNat 62189, .negSucc 63946, .ofNat 60298, .negSucc 54437, .ofNat 49381, .negSucc 45690, .ofNat 41323, .negSucc 34088, .ofNat 24218, .negSucc 14253, .ofNat 6752, .negSucc 2499, .ofNat 696, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 34, .ofNat 211, .negSucc 852, .ofNat 2570, .negSucc 6104, .ofNat 11856, .negSucc 19324, .ofNat 27006, .negSucc 32943, .ofNat 35695, .negSucc 35269, .ofNat 33754, .negSucc 34935, .ofNat 42274, .negSucc 56053, .ofNat 72362, .negSucc 85292, .ofNat 90508, .negSucc 87214, .ofNat 77891, .negSucc 66698, .ofNat 57192, .negSucc 50167, .ofNat 43576, .negSucc 35046, .ofNat 24543, .negSucc 14334, .ofNat 6765, .negSucc 2500, .ofNat 696, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 48, .ofNat 309, .negSucc 1303, .ofNat 4091, .negSucc 10086, .ofNat 20245, .negSucc 33920, .ofNat 48443, .negSucc 60047, .ofNat 65570, .negSucc 63615, .ofNat 54916, .negSucc 42319, .ofNat 30180, .negSucc 22385, .ofNat 20062, .negSucc 21178, .ofNat 22302, .negSucc 20283, .ofNat 13021, .negSucc 553, .negSucc 13683, .ofNat 24011, .negSucc 26409, .ofNat 21514, .negSucc 13528, .ofNat 6613, .negSucc 2482, .ofNat 695, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 63, .negSucc 240, .ofNat 680, .negSucc 1480, .ofNat 2532, .negSucc 3340, .ofNat 3063, .negSucc 783, .negSucc 4069, .ofNat 11427, .negSucc 20494, .ofNat 29982, .negSucc 38551, .ofNat 45297, .negSucc 49984, .ofNat 53208, .negSucc 56602, .ofNat 62724, .negSucc 73813, .ofNat 89693, .negSucc 106333, .ofNat 116817, .negSucc 114820, .ofNat 98664, .negSucc 72831, .ofNat 45456, .negSucc 23580, .ofNat 9961, .negSucc 3333, .ofNat 850, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 63, .negSucc 239, .ofNat 671, .negSucc 1449, .ofNat 2526, .negSucc 3763, .ofNat 5350, .negSucc 8319, .ofNat 14651, .negSucc 26592, .ofNat 45596, .negSucc 71332, .ofNat 100991, .negSucc 129137, .ofNat 149013, .negSucc 155323, .ofNat 146964, .negSucc 127936, .ofNat 106245, .negSucc 90870, .ofNat 87132, .negSucc 92944, .ofNat 99843, .negSucc 98794, .ofNat 86035, .negSucc 64528, .ofNat 41044, .negSucc 21757, .ofNat 9401, .negSucc 3213, .ofNat 834, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 64, .negSucc 252, .ofNat 756, .negSucc 1818, .ofNat 3712, .negSucc 6736, .ofNat 11268, .negSucc 17482, .ofNat 24462, .negSucc 29171, .ofNat 26892, .negSucc 14008, .negSucc 8333, .ofNat 32982, .negSucc 49641, .ofNat 50390, .negSucc 34533, .ofNat 9946, .ofNat 10700, .negSucc 17579, .ofNat 10147, .ofNat 3361, .negSucc 13148, .ofNat 14970, .negSucc 11057, .ofNat 5919, .negSucc 2345, .ofNat 678, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 50, .negSucc 152, .ofNat 274, .negSucc 64, .negSucc 1396, .ofNat 5574, .negSucc 13721, .ofNat 25597, .negSucc 38618, .ofNat 48654, .negSucc 52399, .ofNat 49899, .negSucc 45379, .ofNat 45679, .negSucc 56746, .ofNat 79866, .negSucc 109950, .ofNat 137672, .negSucc 154383, .ofNat 156324, .negSucc 145188, .ofNat 125517, .negSucc 101677, .ofNat 76701, .negSucc 52856, .ofNat 32366, .negSucc 17063, .ofNat 7492, .negSucc 2639, .ofNat 713, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 37, .negSucc 69, .negSucc 64, .ofNat 905, .negSucc 3383, .ofNat 8325, .negSucc 15414, .ofNat 22493, .negSucc 26172, .ofNat 23765, .negSucc 15071, .ofNat 2645, .ofNat 9669, .negSucc 19013, .ofNat 25540, .negSucc 32844, .ofNat 45882, .negSucc 67120, .ofNat 93700, .negSucc 117897, .ofNat 130765, .negSucc 126704, .ofNat 106476, .negSucc 76869, .ofNat 47083, .negSucc 24076, .ofNat 10069, .negSucc 3348, .ofNat 851, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 23, .ofNat 149, .negSucc 617, .ofNat 1889, .negSucc 4443, .ofNat 8147, .negSucc 11365, .ofNat 10715, .negSucc 2328, .negSucc 15533, .ofNat 40381, .negSucc 65904, .ofNat 85147, .negSucc 94279, .ofNat 94400, .negSucc 90239, .ofNat 86892, .negSucc 86918, .ofNat 89887, .negSucc 94179, .ofNat 98742, .negSucc 102715, .ofNat 103869, .negSucc 98612, .ofNat 84615, .negSucc 63516, .ofNat 40637, .negSucc 21655, .ofNat 9386, .negSucc 3212, .ofNat 834, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 22, .ofNat 136, .negSucc 533, .ofNat 1539, .negSucc 3424, .ofNat 6093, .negSucc 9031, .ofNat 12132, .negSucc 17106, .ofNat 28005, .negSucc 49244, .ofNat 81834, .negSucc 120822, .ofNat 156673, .negSucc 179987, .ofNat 186434, .negSucc 178682, .ofNat 164117, .negSucc 149509, .ofNat 136395, .negSucc 121102, .ofNat 99630, .negSucc 72560, .ofNat 45224, .negSucc 23505, .ofNat 9948, .negSucc 3332, .ofNat 850, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 37, .ofNat 249, .negSucc 1098, .ofNat 3632, .negSucc 9502, .ofNat 20374, .negSucc 36638, .ofNat 56248, .negSucc 74823, .ofNat 87553, .negSucc 91808, .ofNat 88622, .negSucc 81753, .ofNat 74916, .negSucc 69155, .ofNat 62517, .negSucc 52253, .ofNat 37638, .negSucc 20838, .ofNat 5233, .ofNat 7176, .negSucc 16772, .ofNat 24832, .negSucc 31149, .ofNat 33635, .negSucc 30552, .ofNat 22854, .negSucc 13834, .ofNat 6657, .negSucc 2485, .ofNat 695, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 52, .ofNat 362, .negSucc 1663, .ofNat 5729, .negSucc 15638, .ofNat 35070, .negSucc 66191, .ofNat 107060, .negSucc 150503, .ofNat 186161, .negSucc 205330, .ofNat 206308, .negSucc 196899, .ofNat 191524, .negSucc 203058, .ofNat 234083, .negSucc 274151, .ofNat 305720, .negSucc 314145, .ofNat 294588, .negSucc 252413, .ofNat 198782, .negSucc 144944, .ofNat 98321, .negSucc 61783, .ofNat 35326, .negSucc 17821, .ofNat 7633, .negSucc 2656, .ofNat 714, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 315, .ofNat 997, .negSucc 2490, .ofNat 5112, .negSucc 8861, .ofNat 13324, .negSucc 17879, .ofNat 22147, .negSucc 26283, .ofNat 30956, .negSucc 36988, .ofNat 44853, .negSucc 54120, .ofNat 63287, .negSucc 70366, .ofNat 74191, .negSucc 75504, .ofNat 76905, .negSucc 81370, .ofNat 90117, .negSucc 100965, .ofNat 108508, .negSucc 106681, .ofNat 92708, .negSucc 69468, .ofNat 44000, .negSucc 23111, .ofNat 9855, .negSucc 3318, .ofNat 849, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 314, .ofNat 984, .negSucc 2402, .ofNat 4698, .negSucc 7343, .ofNat 8748, .negSucc 6278, .negSucc 2756, .ofNat 18947, .negSucc 38174, .ofNat 50997, .negSucc 46524, .ofNat 20088, .ofNat 20754, .negSucc 57708, .ofNat 71030, .negSucc 50617, .ofNat 2058, .ofNat 55921, .negSucc 101669, .ofNat 122788, .negSucc 121428, .ofNat 108446, .negSucc 92657, .ofNat 75999, .negSucc 57310, .ofNat 37660, .negSucc 20662, .ofNat 9162, .negSucc 3181, .ofNat 832, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 11, .ofNat 76, .negSucc 329, .ofNat 1098, .negSucc 2984, .ofNat 6934, .negSucc 14206, .ofNat 26168, .negSucc 43579, .ofNat 65313, .negSucc 87213, .ofNat 102732, .negSucc 106120, .ofNat 96675, .negSucc 80865, .ofNat 70497, .negSucc 77510, .ofNat 107611, .negSucc 155510, .ofNat 205201, .negSucc 236888, .ofNat 237318, .negSucc 206451, .ofNat 156063, .negSucc 102238, .ofNat 57602, .negSucc 27530, .ofNat 10935, .negSucc 3504, .ofNat 869, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s32 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 61, .negSucc 216, .ofNat 534, .negSucc 904, .ofNat 940, .negSucc 283, .negSucc 315, .negSucc 2202, .ofNat 12950, .negSucc 36202, .ofNat 71374, .negSucc 111352, .ofNat 145428, .negSucc 165013, .ofNat 168118, .negSucc 159724, .ofNat 148130, .negSucc 139504, .ofNat 134384, .negSucc 128899, .ofNat 119532, .negSucc 106396, .ofNat 91942, .negSucc 77525, .ofNat 62451, .negSucc 46104, .ofNat 29866, .negSucc 16367, .ofNat 7355, .negSucc 2622, .ofNat 712, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s33 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 46, .negSucc 102, .negSucc 46, .ofNat 1319, .negSucc 5861, .ofNat 17002, .negSucc 37815, .ofNat 68603, .negSucc 105077, .ofNat 139379, .negSucc 163902, .ofNat 175364, .negSucc 175999, .ofNat 171083, .negSucc 164633, .ofNat 156588, .negSucc 143772, .ofNat 124198, .negSucc 100898, .ofNat 81239, .negSucc 71446, .ofNat 71112, .negSucc 73037, .ofNat 68974, .negSucc 55991, .ofNat 37839, .negSucc 20880, .ofNat 9236, .negSucc 3194, .ofNat 833, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s34 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 25, .ofNat 174, .negSucc 780, .ofNat 2614, .negSucc 6899, .ofNat 14876, .negSucc 26848, .ofNat 41383, .negSucc 55487, .ofNat 66021, .negSucc 71428, .ofNat 72699, .negSucc 73011, .ofNat 76218, .negSucc 84560, .ofNat 96846, .negSucc 108738, .ofNat 115556, .negSucc 115389, .ofNat 109988, .negSucc 103108, .ofNat 98098, .negSucc 96021, .ofNat 94831, .negSucc 90233, .ofNat 78613, .negSucc 60149, .ofNat 39181, .negSucc 21186, .ofNat 9280, .negSucc 3197, .ofNat 833, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly8_35_s35 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 24, .ofNat 159, .negSucc 667, .ofNat 2052, .negSucc 4850, .ofNat 9118, .negSucc 14098, .ofNat 19165, .negSucc 26170, .ofNat 41147, .negSucc 72150, .ofNat 123036, .negSucc 187793, .ofNat 251157, .negSucc 296028, .ofNat 312570, .negSucc 302927, .ofNat 278853, .negSucc 253328, .ofNat 231467, .negSucc 208116, .ofNat 175042, .negSucc 130867, .ofNat 83696, .negSucc 44511, .ofNat 19200, .negSucc 6528, .ofNat 1683, .negSucc 308, .ofNat 36, .negSucc 1]
noncomputable def poly8_35_s36 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 40, .ofNat 287, .negSucc 1344, .ofNat 4696, .negSucc 12925, .ofNat 29049, .negSucc 54599, .ofNat 87429, .negSucc 121154, .ofNat 147503, .negSucc 160447, .ofNat 159587, .negSucc 150777, .ofNat 143606, .negSucc 146365, .ofNat 160845, .negSucc 180669, .ofNat 195293, .negSucc 196639, .ofNat 182956, .negSucc 157929, .ofNat 127817, .negSucc 99058, .ofNat 76210, .negSucc 60108, .ofNat 48070, .negSucc 36735, .ofNat 25043, .negSucc 14442, .ofNat 6780, .negSucc 2501, .ofNat 696, .negSucc 136, .ofNat 17, .negSucc 0]
noncomputable def poly8_35_s37 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 56, .ofNat 415, .negSucc 2021, .ofNat 7342, .negSucc 21033, .ofNat 49248, .negSucc 96523, .ofNat 161226, .negSucc 232867, .ofNat 294652, .negSucc 330948, .ofNat 335494, .negSucc 315431, .ofNat 288760, .negSucc 275558, .ofNat 286649, .negSucc 316599, .ofNat 346961, .negSucc 357626, .ofNat 337174, .negSucc 285718, .ofNat 212357, .negSucc 131814, .ofNat 60626, .negSucc 11362, .negSucc 12597, .ofNat 17221, .negSucc 12508, .ofNat 6439, .negSucc 2463, .ofNat 694, .negSucc 136, .ofNat 17, .negSucc 0]

noncomputable def poly8_35 : ℕ → List ℤ
  | 0 => poly8_35_s0
  | 1 => poly8_35_s1
  | 2 => poly8_35_s2
  | 3 => poly8_35_s3
  | 4 => poly8_35_s4
  | 5 => poly8_35_s5
  | 6 => poly8_35_s6
  | 7 => poly8_35_s7
  | 8 => poly8_35_s8
  | 9 => poly8_35_s9
  | 10 => poly8_35_s10
  | 11 => poly8_35_s11
  | 12 => poly8_35_s12
  | 13 => poly8_35_s13
  | 14 => poly8_35_s14
  | 15 => poly8_35_s15
  | 16 => poly8_35_s16
  | 17 => poly8_35_s17
  | 18 => poly8_35_s18
  | 19 => poly8_35_s19
  | 20 => poly8_35_s20
  | 21 => poly8_35_s21
  | 22 => poly8_35_s22
  | 23 => poly8_35_s23
  | 24 => poly8_35_s24
  | 25 => poly8_35_s25
  | 26 => poly8_35_s26
  | 27 => poly8_35_s27
  | 28 => poly8_35_s28
  | 29 => poly8_35_s29
  | 30 => poly8_35_s30
  | 31 => poly8_35_s31
  | 32 => poly8_35_s32
  | 33 => poly8_35_s33
  | 34 => poly8_35_s34
  | 35 => poly8_35_s35
  | 36 => poly8_35_s36
  | 37 => poly8_35_s37
  | 38 => []
  | 39 => polyD8_35
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_35 : OrbitCert where
  a := 8
  b := 35
  k := 1
  n := 38
  node := node8_35
  win := winIdx8_35
  lose := loseIdx8_35
  dist := dist8_35
  poly := poly8_35
  polyD := polyD8_35

theorem orbit8_35_graph : orbit8_35.checkGraph = true := by
  decide +kernel

theorem orbit8_35_harmonic_part1 :
    (List.range' 0 20).all orbit8_35.harmonicAt = true := by
  decide +kernel

theorem orbit8_35_harmonic_part2 :
    (List.range' 20 18).all orbit8_35.harmonicAt = true := by
  decide +kernel

theorem orbit8_35_harmonic : ∀ i < orbit8_35.n, orbit8_35.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_35.n = 38 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 38)) with h | h
  · exact range'_all_apply orbit8_35_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_35_harmonic_part2 (by omega) (by omega)

theorem orbit8_35_excess :
    zpolyEq (orbit8_35.excessPoly 12 20 4)
      (zpolyShift 5 (zpolyMulOneSub2W polyR8_35)) = true := by
  decide +kernel

theorem polyR8_35_bern : bernCert polyR8_35 bernR8_35 = true := by
  decide +kernel

theorem polyD8_35_bern : bernCert polyD8_35 bernD8_35 = true := by
  decide +kernel

theorem polyR8_35_quarter : homogQuarter polyR8_35 = (2822922247736808, 28) := by
  decide +kernel

theorem polyD8_35_quarter : homogQuarter polyD8_35 = (1019755116262277107804, 37) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/35} ⊆ S_{8/35}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_35 :
    CoarseGrid 35 ⊆ ReachableOneSubL ((8 : ℝ) / 35) := by
  have hmem : (8, 35) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 35) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/35`. -/
theorem no_schweinsberg_8_35 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 35) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 35)
    (by omega) (by omega) coarseGrid_subset_8_35

theorem fortune_8_35_mem :
    ((23 : ℝ) / 70) ∈ Set.Ioo ((8 : ℝ) / 35) (1 - ((8 : ℝ) / 35)) := by
  constructor <;> norm_num

theorem stake_8_35_lt_boldStake :
    ((3 : ℝ) / 14) < boldStake ((8 : ℝ) / 35) ((23 : ℝ) / 70) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_35 :
    IsValidStake ((8 : ℝ) / 35) ((23 : ℝ) / 70) ((3 : ℝ) / 14) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_35 w :=
  zpolyEval_pos_of_bernCert polyR8_35_bern hw

lemma polyD8_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_35 w :=
  zpolyEval_pos_of_bernCert polyD8_35_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/35` at
`(23/70, 3/14)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_35_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 35) w Q) :
    bellmanExcess w Q ((23 : ℝ) / 70) ((3 : ℝ) / 14) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR8_35 w / zpolyEval polyD8_35 w :=
  orbit8_35.excess_eq orbit8_35_graph orbit8_35_harmonic
    (ix := 12) (ip := 20) (im := 4) (by decide) (by decide) (by decide)
    orbit8_35_excess
    (by rw [show orbit8_35.a = 8 from rfl, show orbit8_35.b = 35 from rfl]; norm_num)
    (by rw [show orbit8_35.node 12 = 23 from rfl, show orbit8_35.M = 70 from rfl]; norm_num)
    (by rw [show orbit8_35.node 20 = 38 from rfl, show orbit8_35.M = 70 from rfl]; norm_num)
    (by rw [show orbit8_35.node 4 = 8 from rfl, show orbit8_35.M = 70 from rfl]; norm_num)
    hw (polyD8_35_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_35_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 35) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((23 : ℝ) / 70) ((3 : ℝ) / 14) =
      12904787418225408 / 36419825580795610993 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_35_eq_rat hw hQ, zpolyEval_quarter polyR8_35_quarter,
    zpolyEval_quarter polyD8_35_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `3/14` strictly beats bold play at `23/70`. -/
theorem bellmanExcess_8_35_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 35) w Q) :
    0 < bellmanExcess w Q ((23 : ℝ) / 70) ((3 : ℝ) / 14) := by
  rw [bellmanExcess_8_35_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_35_pos hw
  have hD_pos := polyD8_35_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/35) w` has strictly positive
one-step Bellman excess at `(23/70, 3/14)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_35_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 35) w) ((23 : ℝ) / 70) ((3 : ℝ) / 14) :=
  bellmanExcess_8_35_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/35` (used in `Sturm50`). -/
theorem witness_8_35 :
    ∃ x s : ℝ, x ∈ DyadicOver 35 ∧ s ∈ DyadicOver 35 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 35) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 35) w) x s :=
  ⟨((23 : ℝ) / 70), ((3 : ℝ) / 14),
    ⟨1, 23, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_35_lt_boldStake, fun _ hw => boldValue_8_35_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/35` (used in `Sturm50`). -/
theorem valid_witness_8_35 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 35) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 35) w) x s :=
  ⟨((23 : ℝ) / 70), ⟨by norm_num, by norm_num⟩, ((3 : ℝ) / 14), isValidStake_8_35,
    fun _ hw => boldValue_8_35_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

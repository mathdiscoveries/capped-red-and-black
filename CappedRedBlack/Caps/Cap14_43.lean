module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 14/43`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 18/43` and stake `s = 11/43` (bold stake `14/43`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 42 states `node i / 43`
(`43 = 2^0 · 43`). Each state's bold value is `poly i / D` with `D` of degree
40; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 35. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node14_43 : ℕ → ℕ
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
  | 42 => 0
  | 43 => 43
  | _ => 0

noncomputable def winIdx14_43 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 13
  | 7 => 15
  | 8 => 17
  | 9 => 19
  | 10 => 21
  | 11 => 23
  | 12 => 25
  | 13 => 27
  | 14 => 28
  | 15 => 29
  | 16 => 30
  | 17 => 31
  | 18 => 32
  | 19 => 33
  | 20 => 34
  | 21 => 35
  | 22 => 36
  | 23 => 37
  | 24 => 38
  | 25 => 39
  | 26 => 40
  | 27 => 41
  | 28 => 43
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

noncomputable def loseIdx14_43 : ℕ → ℕ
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
  | 13 => 42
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
  | 26 => 12
  | 27 => 13
  | 28 => 14
  | 29 => 16
  | 30 => 18
  | 31 => 20
  | 32 => 22
  | 33 => 24
  | 34 => 26
  | 35 => 28
  | 36 => 30
  | 37 => 32
  | 38 => 34
  | 39 => 36
  | 40 => 38
  | 41 => 40
  | _ => 42

noncomputable def dist14_43 : ℕ → ℕ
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
  | _ => 0

/-- Common denominator `D` (degree 40) of every orbit value. -/
noncomputable def polyD14_43 : List ℤ := [.ofNat 1, .negSucc 1, .ofNat 4, .negSucc 3, .ofNat 0, .ofNat 9, .negSucc 22, .ofNat 69, .negSucc 221, .ofNat 579, .negSucc 1220, .ofNat 2234, .negSucc 3704, .ofNat 5626, .negSucc 7899, .ofNat 10507, .negSucc 13410, .ofNat 16099, .negSucc 17485, .ofNat 16556, .negSucc 12636, .ofNat 4256, .ofNat 11916, .negSucc 39148, .ofNat 76427, .negSucc 117202, .ofNat 154079, .negSucc 184028, .ofNat 206751, .negSucc 218332, .ofNat 210459, .negSucc 178567, .ofNat 129438, .negSucc 78386, .ofNat 38916, .negSucc 15521, .ofNat 4846, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 35). -/
noncomputable def polyR14_43 : List ℤ := [.ofNat 1, .negSucc 4, .ofNat 13, .negSucc 24, .ofNat 37, .negSucc 45, .ofNat 54, .negSucc 1, .negSucc 320, .ofNat 1263, .negSucc 3219, .ofNat 6582, .negSucc 11681, .ofNat 18540, .negSucc 26310, .ofNat 32712, .negSucc 33599, .ofNat 22865, .ofNat 6055, .negSucc 55584, .ofNat 118396, .negSucc 176899, .ofNat 211821, .negSucc 214428, .ofNat 190910, .negSucc 154775, .ofNat 116485, .negSucc 80632, .ofNat 49620, .negSucc 26012, .ofNat 11154, .negSucc 3760, .ofNat 953, .negSucc 169, .ofNat 19, .negSucc 0]

noncomputable def bernR14_43 : List ℕ := [1864144437, 73117425582, 1388578827280, 17011457021192, 151125734483824, 1037570608147648, 5729393963313856, 26146696057055744, 100562172593004800, 330751997921458688, 940751724150853632, 2334159787218497536, 5086683887731101696, 9788510434329206784, 16702802515794132992, 25353259383777001472, 34312794018499592192, 41469246312038137856, 44792097418367991808, 43245198744871763968, 37298386797902954496, 28701128934543065088, 19663842812597633024, 11959844791514038272, 6432253536058212352, 3043375000380768256, 1258453808065806336, 450949006630060032, 138504821010333696, 35941764875419648, 7729025577385984, 1340659009060864, 180272662315008, 17635135717376, 1116691496960, 34359738368]

noncomputable def bernD14_43 : List ℕ := [678889784145, 27155591365800, 529841940916824, 6719131620134112, 62260286474233888, 449315631294696000, 2628621314030288512, 12812110594064557696, 53065096015030120960, 189554437641150902272, 590700387855997654016, 1620401268705785485312, 3941145815171284701184, 8548271282957655957504, 16611728232355314352128, 29030823778107866382336, 45762076854992076079104, 65216989822383953412096, 84173981054995564331008, 98510105234747617705984, 104611434745276658614272, 100827171000744385970176, 88181698905041499324416, 69932502507735113269248, 50229923551281124737024, 32619852448798020206592, 19108959171649313177600, 10067922741384833925120, 4753011392016761749504, 2001263376585206005760, 747204279381197324288, 245615317296957358080, 70443661154769174528, 17427272674777759744, 3664191201860386816, 641961168230940672, 91188546605416448, 10089668452286464, 815837627809792, 42880953483264, 1099511627776]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly14_43_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 6, .ofNat 14, .negSucc 21, .ofNat 43, .negSucc 152, .ofNat 473, .negSucc 1041, .ofNat 1815, .negSucc 2843, .ofNat 4450, .negSucc 7444, .ofNat 13293, .negSucc 23177, .ofNat 35452, .negSucc 43614, .ofNat 38131, .negSucc 12263, .negSucc 32048, .ofNat 82873, .negSucc 123044, .ofNat 138716, .negSucc 126661, .ofNat 95435, .negSucc 59405, .ofNat 30297, .negSucc 12458, .ofNat 4030, .negSucc 986, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 6, .ofNat 14, .negSucc 21, .ofNat 43, .negSucc 152, .ofNat 473, .negSucc 1041, .ofNat 1815, .negSucc 2843, .ofNat 4450, .negSucc 7444, .ofNat 13293, .negSucc 23177, .ofNat 35452, .negSucc 43614, .ofNat 38131, .negSucc 12263, .negSucc 32048, .ofNat 82873, .negSucc 123044, .ofNat 138716, .negSucc 126661, .ofNat 95435, .negSucc 59405, .ofNat 30297, .negSucc 12458, .ofNat 4030, .negSucc 986, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .ofNat 6, .negSucc 31, .ofNat 55, .negSucc 57, .ofNat 95, .negSucc 253, .ofNat 602, .negSucc 1204, .ofNat 2038, .negSucc 2690, .ofNat 2342, .negSucc 406, .negSucc 2694, .ofNat 5552, .negSucc 6387, .ofNat 3423, .ofNat 4985, .negSucc 19612, .ofNat 39644, .negSucc 63244, .ofNat 88203, .negSucc 110381, .ofNat 122317, .negSucc 116775, .ofNat 93616, .negSucc 61744, .ofNat 32912, .negSucc 13905, .ofNat 4541, .negSucc 1103, .ofNat 188, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 6, .ofNat 14, .negSucc 21, .ofNat 43, .negSucc 152, .ofNat 473, .negSucc 1041, .ofNat 1815, .negSucc 2843, .ofNat 4450, .negSucc 7444, .ofNat 13293, .negSucc 23177, .ofNat 35452, .negSucc 43614, .ofNat 38131, .negSucc 12263, .negSucc 32048, .ofNat 82873, .negSucc 123044, .ofNat 138716, .negSucc 126661, .ofNat 95435, .negSucc 59405, .ofNat 30297, .negSucc 12458, .ofNat 4030, .negSucc 986, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 11, .ofNat 11, .ofNat 14, .negSucc 76, .ofNat 187, .negSucc 355, .ofNat 650, .negSucc 1272, .ofNat 2606, .negSucc 5002, .ofNat 8371, .negSucc 11882, .ofNat 14012, .negSucc 12935, .ofNat 7354, .ofNat 3103, .negSucc 18898, .ofNat 41165, .negSucc 68801, .ofNat 95459, .negSucc 113231, .ofNat 119983, .negSucc 119383, .ofNat 113548, .negSucc 100067, .ofNat 77609, .negSucc 50752, .ofNat 27172, .negSucc 11629, .ofNat 3876, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .ofNat 6, .negSucc 31, .ofNat 55, .negSucc 57, .ofNat 95, .negSucc 253, .ofNat 602, .negSucc 1204, .ofNat 2038, .negSucc 2690, .ofNat 2342, .negSucc 406, .negSucc 2694, .ofNat 5552, .negSucc 6387, .ofNat 3423, .ofNat 4985, .negSucc 19612, .ofNat 39644, .negSucc 63244, .ofNat 88203, .negSucc 110381, .ofNat 122317, .negSucc 116775, .ofNat 93616, .negSucc 61744, .ofNat 32912, .negSucc 13905, .ofNat 4541, .negSucc 1103, .ofNat 188, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 6, .ofNat 6, .negSucc 7, .ofNat 14, .negSucc 3, .negSucc 29, .ofNat 149, .negSucc 607, .ofNat 1754, .negSucc 3769, .ofNat 6700, .negSucc 10676, .ofNat 15995, .negSucc 22789, .ofNat 30216, .negSucc 35579, .ofNat 33979, .negSucc 18599, .negSucc 16677, .ofNat 70916, .negSucc 131277, .ofNat 178679, .negSucc 201690, .ofNat 203486, .negSucc 193614, .ofNat 175949, .negSucc 147950, .ofNat 109700, .negSucc 68831, .ofNat 35450, .negSucc 14603, .ofNat 4678, .negSucc 1120, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 6, .ofNat 14, .negSucc 21, .ofNat 43, .negSucc 152, .ofNat 473, .negSucc 1041, .ofNat 1815, .negSucc 2843, .ofNat 4450, .negSucc 7444, .ofNat 13293, .negSucc 23177, .ofNat 35452, .negSucc 43614, .ofNat 38131, .negSucc 12263, .negSucc 32048, .ofNat 82873, .negSucc 123044, .ofNat 138716, .negSucc 126661, .ofNat 95435, .negSucc 59405, .ofNat 30297, .negSucc 12458, .ofNat 4030, .negSucc 986, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 4, .negSucc 12, .ofNat 45, .negSucc 79, .ofNat 153, .negSucc 331, .ofNat 650, .negSucc 1110, .ofNat 1602, .negSucc 1565, .negSucc 119, .ofNat 4611, .negSucc 12155, .ofNat 21501, .negSucc 29925, .ofNat 33202, .negSucc 25566, .ofNat 2057, .ofNat 36686, .negSucc 82846, .ofNat 126708, .negSucc 162338, .ofNat 186472, .negSucc 194455, .ofNat 181537, .negSucc 148654, .ofNat 104825, .negSucc 62610, .ofNat 31130, .negSucc 12612, .ofNat 4048, .negSucc 987, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 11, .ofNat 11, .ofNat 14, .negSucc 76, .ofNat 187, .negSucc 355, .ofNat 650, .negSucc 1272, .ofNat 2606, .negSucc 5002, .ofNat 8371, .negSucc 11882, .ofNat 14012, .negSucc 12935, .ofNat 7354, .ofNat 3103, .negSucc 18898, .ofNat 41165, .negSucc 68801, .ofNat 95459, .negSucc 113231, .ofNat 119983, .negSucc 119383, .ofNat 113548, .negSucc 100067, .ofNat 77609, .negSucc 50752, .ofNat 27172, .negSucc 11629, .ofNat 3876, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 3, .negSucc 2, .ofNat 12, .negSucc 24, .ofNat 99, .negSucc 367, .ofNat 904, .negSucc 1626, .ofNat 2535, .negSucc 3780, .ofNat 5187, .negSucc 5895, .ofNat 4546, .ofNat 1146, .negSucc 14864, .ofNat 38716, .negSucc 67545, .ofNat 89131, .negSucc 94030, .ofNat 84187, .negSucc 68141, .ofNat 48624, .negSucc 19995, .negSucc 19934, .ofNat 59975, .negSucc 82313, .ofNat 78674, .negSucc 56794, .ofNat 31706, .negSucc 13702, .ofNat 4520, .negSucc 1102, .ofNat 188, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .ofNat 6, .negSucc 31, .ofNat 55, .negSucc 57, .ofNat 95, .negSucc 253, .ofNat 602, .negSucc 1204, .ofNat 2038, .negSucc 2690, .ofNat 2342, .negSucc 406, .negSucc 2694, .ofNat 5552, .negSucc 6387, .ofNat 3423, .ofNat 4985, .negSucc 19612, .ofNat 39644, .negSucc 63244, .ofNat 88203, .negSucc 110381, .ofNat 122317, .negSucc 116775, .ofNat 93616, .negSucc 61744, .ofNat 32912, .negSucc 13905, .ofNat 4541, .negSucc 1103, .ofNat 188, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 12, .negSucc 18, .ofNat 23, .negSucc 33, .ofNat 20, .ofNat 156, .negSucc 644, .ofNat 1540, .negSucc 2967, .ofNat 5108, .negSucc 8003, .ofNat 11355, .negSucc 14258, .ofNat 14681, .negSucc 9041, .negSucc 6714, .ofNat 33659, .negSucc 65967, .ofNat 91473, .negSucc 98937, .ofNat 86121, .negSucc 59616, .ofNat 26981, .ofNat 8238, .negSucc 42834, .ofNat 69202, .negSucc 78540, .ofNat 68933, .negSucc 47902, .ofNat 26437, .negSucc 11490, .ofNat 3859, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 6, .ofNat 6, .negSucc 7, .ofNat 14, .negSucc 3, .negSucc 29, .ofNat 149, .negSucc 607, .ofNat 1754, .negSucc 3769, .ofNat 6700, .negSucc 10676, .ofNat 15995, .negSucc 22789, .ofNat 30216, .negSucc 35579, .ofNat 33979, .negSucc 18599, .negSucc 16677, .ofNat 70916, .negSucc 131277, .ofNat 178679, .negSucc 201690, .ofNat 203486, .negSucc 193614, .ofNat 175949, .negSucc 147950, .ofNat 109700, .negSucc 68831, .ofNat 35450, .negSucc 14603, .ofNat 4678, .negSucc 1120, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 0, .negSucc 1, .ofNat 6, .negSucc 11, .ofNat 50, .negSucc 167, .ofNat 382, .negSucc 706, .ofNat 1210, .negSucc 1983, .ofNat 3058, .negSucc 4372, .ofNat 5933, .negSucc 7763, .ofNat 9696, .negSucc 11920, .ofNat 15677, .negSucc 21509, .ofNat 25699, .negSucc 19941, .negSucc 3043, .ofNat 42930, .negSucc 91013, .ofNat 135057, .negSucc 163875, .ofNat 169579, .negSucc 150255, .ofNat 112721, .negSucc 70431, .ofNat 35988, .negSucc 14722, .ofNat 4694, .negSucc 1121, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 1, .negSucc 6, .ofNat 14, .negSucc 21, .ofNat 43, .negSucc 152, .ofNat 473, .negSucc 1041, .ofNat 1815, .negSucc 2843, .ofNat 4450, .negSucc 7444, .ofNat 13293, .negSucc 23177, .ofNat 35452, .negSucc 43614, .ofNat 38131, .negSucc 12263, .negSucc 32048, .ofNat 82873, .negSucc 123044, .ofNat 138716, .negSucc 126661, .ofNat 95435, .negSucc 59405, .ofNat 30297, .negSucc 12458, .ofNat 4030, .negSucc 986, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 1, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 32, .negSucc 37, .ofNat 76, .negSucc 146, .ofNat 88, .ofNat 427, .negSucc 1974, .ofNat 5470, .negSucc 11590, .ofNat 19657, .negSucc 27209, .ofNat 30836, .negSucc 27420, .ofNat 15341, .ofNat 4552, .negSucc 28948, .ofNat 53125, .negSucc 71255, .ofNat 76018, .negSucc 61119, .ofNat 27804, .ofNat 11581, .negSucc 40006, .ofNat 47871, .negSucc 38638, .ofNat 23240, .negSucc 10657, .ofNat 3705, .negSucc 949, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 5, .negSucc 4, .negSucc 12, .ofNat 45, .negSucc 79, .ofNat 153, .negSucc 331, .ofNat 650, .negSucc 1110, .ofNat 1602, .negSucc 1565, .negSucc 119, .ofNat 4611, .negSucc 12155, .ofNat 21501, .negSucc 29925, .ofNat 33202, .negSucc 25566, .ofNat 2057, .ofNat 36686, .negSucc 82846, .ofNat 126708, .negSucc 162338, .ofNat 186472, .negSucc 194455, .ofNat 181537, .negSucc 148654, .ofNat 104825, .negSucc 62610, .ofNat 31130, .negSucc 12612, .ofNat 4048, .negSucc 987, .ofNat 172, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 6, .negSucc 3, .negSucc 2, .ofNat 94, .negSucc 295, .ofNat 625, .negSucc 1171, .ofNat 2104, .negSucc 3689, .ofNat 6437, .negSucc 10931, .ofNat 17103, .negSucc 23456, .ofNat 27153, .negSucc 25070, .ofNat 14847, .ofNat 5332, .negSucc 37094, .ofNat 79777, .negSucc 127162, .ofNat 168947, .negSucc 197699, .ofNat 212718, .negSucc 215150, .ofNat 202268, .negSucc 170711, .ofNat 124578, .negSucc 76276, .ofNat 38270, .negSucc 15387, .ofNat 4829, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 11, .ofNat 11, .ofNat 14, .negSucc 76, .ofNat 187, .negSucc 355, .ofNat 650, .negSucc 1272, .ofNat 2606, .negSucc 5002, .ofNat 8371, .negSucc 11882, .ofNat 14012, .negSucc 12935, .ofNat 7354, .ofNat 3103, .negSucc 18898, .ofNat 41165, .negSucc 68801, .ofNat 95459, .negSucc 113231, .ofNat 119983, .negSucc 119383, .ofNat 113548, .negSucc 100067, .ofNat 77609, .negSucc 50752, .ofNat 27172, .negSucc 11629, .ofNat 3876, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 13, .ofNat 23, .negSucc 25, .ofNat 37, .negSucc 36, .negSucc 30, .ofNat 275, .negSucc 982, .ofNat 2671, .negSucc 5931, .ofNat 11238, .negSucc 18718, .ofNat 28088, .negSucc 38674, .ofNat 48484, .negSucc 52268, .ofNat 41492, .negSucc 7823, .negSucc 52191, .ofNat 133450, .negSucc 220237, .ofNat 289355, .negSucc 320940, .ofNat 310003, .negSucc 267499, .ofNat 210499, .negSucc 152273, .ofNat 100180, .negSucc 58359, .ofNat 29092, .negSucc 11970, .ofNat 3914, .negSucc 970, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 3, .negSucc 2, .ofNat 12, .negSucc 24, .ofNat 99, .negSucc 367, .ofNat 904, .negSucc 1626, .ofNat 2535, .negSucc 3780, .ofNat 5187, .negSucc 5895, .ofNat 4546, .ofNat 1146, .negSucc 14864, .ofNat 38716, .negSucc 67545, .ofNat 89131, .negSucc 94030, .ofNat 84187, .negSucc 68141, .ofNat 48624, .negSucc 19995, .negSucc 19934, .ofNat 59975, .negSucc 82313, .ofNat 78674, .negSucc 56794, .ofNat 31706, .negSucc 13702, .ofNat 4520, .negSucc 1102, .ofNat 188, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 6, .negSucc 4, .negSucc 1, .negSucc 4, .ofNat 17, .ofNat 34, .negSucc 183, .ofNat 408, .negSucc 727, .ofNat 1210, .negSucc 1857, .ofNat 2719, .negSucc 4058, .ofNat 6149, .negSucc 8691, .ofNat 10671, .negSucc 11327, .ofNat 10892, .negSucc 8456, .negSucc 659, .ofNat 21293, .negSucc 50447, .ofNat 77746, .negSucc 96829, .ofNat 111415, .negSucc 125999, .ofNat 135237, .negSucc 128320, .ofNat 102332, .negSucc 66760, .ofNat 35040, .negSucc 14552, .ofNat 4675, .negSucc 1120, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 1, .ofNat 2, .ofNat 6, .negSucc 31, .ofNat 55, .negSucc 57, .ofNat 95, .negSucc 253, .ofNat 602, .negSucc 1204, .ofNat 2038, .negSucc 2690, .ofNat 2342, .negSucc 406, .negSucc 2694, .ofNat 5552, .negSucc 6387, .ofNat 3423, .ofNat 4985, .negSucc 19612, .ofNat 39644, .negSucc 63244, .ofNat 88203, .negSucc 110381, .ofNat 122317, .negSucc 116775, .ofNat 93616, .negSucc 61744, .ofNat 32912, .negSucc 13905, .ofNat 4541, .negSucc 1103, .ofNat 188, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 3, .ofNat 3, .ofNat 4, .negSucc 11, .ofNat 19, .negSucc 1, .negSucc 83, .ofNat 213, .negSucc 270, .ofNat 238, .negSucc 259, .ofNat 486, .negSucc 1041, .ofNat 2182, .negSucc 4274, .ofNat 8067, .negSucc 15447, .ofNat 28543, .negSucc 46076, .ofNat 62064, .negSucc 71275, .ofNat 75169, .negSucc 78459, .ofNat 79594, .negSucc 69143, .ofNat 40807, .negSucc 2004, .negSucc 29930, .ofNat 42350, .negSucc 36393, .ofNat 22577, .negSucc 10522, .ofNat 3688, .negSucc 948, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 5, .ofNat 12, .negSucc 18, .ofNat 23, .negSucc 33, .ofNat 20, .ofNat 156, .negSucc 644, .ofNat 1540, .negSucc 2967, .ofNat 5108, .negSucc 8003, .ofNat 11355, .negSucc 14258, .ofNat 14681, .negSucc 9041, .negSucc 6714, .ofNat 33659, .negSucc 65967, .ofNat 91473, .negSucc 98937, .ofNat 86121, .negSucc 59616, .ofNat 26981, .ofNat 8238, .negSucc 42834, .ofNat 69202, .negSucc 78540, .ofNat 68933, .negSucc 47902, .ofNat 26437, .negSucc 11490, .ofNat 3859, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .negSucc 1, .ofNat 8, .negSucc 12, .ofNat 25, .negSucc 62, .ofNat 154, .negSucc 328, .ofNat 666, .negSucc 1258, .ofNat 2038, .negSucc 2819, .ofNat 3738, .negSucc 5352, .ofNat 8168, .negSucc 12452, .ofNat 18560, .negSucc 26062, .ofNat 31329, .negSucc 27040, .ofNat 6899, .ofNat 28004, .negSucc 69024, .ofNat 107607, .negSucc 141645, .ofNat 171984, .negSucc 193831, .ofNat 196127, .negSucc 171802, .ofNat 126937, .negSucc 77690, .ofNat 38779, .negSucc 15504, .ofNat 4845, .negSucc 1139, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 6, .ofNat 6, .negSucc 7, .ofNat 14, .negSucc 3, .negSucc 29, .ofNat 149, .negSucc 607, .ofNat 1754, .negSucc 3769, .ofNat 6700, .negSucc 10676, .ofNat 15995, .negSucc 22789, .ofNat 30216, .negSucc 35579, .ofNat 33979, .negSucc 18599, .negSucc 16677, .ofNat 70916, .negSucc 131277, .ofNat 178679, .negSucc 201690, .ofNat 203486, .negSucc 193614, .ofNat 175949, .negSucc 147950, .ofNat 109700, .negSucc 68831, .ofNat 35450, .negSucc 14603, .ofNat 4678, .negSucc 1120, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s28 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 0, .negSucc 2, .ofNat 8, .negSucc 14, .ofNat 51, .negSucc 159, .ofNat 361, .negSucc 670, .ofNat 1145, .negSucc 1787, .ofNat 2432, .negSucc 2857, .ofNat 3076, .negSucc 3104, .ofNat 2402, .negSucc 25, .negSucc 5060, .ofNat 14961, .negSucc 32930, .ofNat 59125, .negSucc 84789, .ofNat 93325, .negSucc 71228, .ofNat 20135, .ofNat 42042, .negSucc 92181, .ofNat 115122, .negSucc 109375, .ofNat 84409, .negSucc 53714, .ofNat 28033, .negSucc 11794, .ofNat 3895, .negSucc 969, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s29 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 0, .negSucc 4, .ofNat 11, .negSucc 20, .ofNat 51, .negSucc 173, .ofNat 509, .negSucc 1106, .ofNat 2011, .negSucc 3469, .ofNat 5965, .negSucc 10301, .ofNat 17952, .negSucc 30471, .ofNat 47347, .negSucc 64352, .ofNat 74602, .negSucc 70893, .ofNat 47018, .ofNat 1127, .negSucc 72649, .ofNat 158501, .negSucc 241583, .ofNat 301353, .negSucc 321166, .ofNat 295675, .negSucc 234555, .ofNat 158871, .negSucc 90689, .ofNat 42928, .negSucc 16507, .ofNat 5018, .negSucc 1158, .ofNat 191, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s30 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .negSucc 3, .ofNat 4, .negSucc 1, .negSucc 19, .ofNat 70, .negSucc 124, .ofNat 189, .negSucc 299, .ofNat 437, .negSucc 428, .negSucc 167, .ofNat 2227, .negSucc 6861, .ofNat 14624, .negSucc 24460, .ofNat 33124, .negSucc 35667, .ofNat 27281, .negSucc 5258, .negSucc 30510, .ofNat 77723, .negSucc 130512, .ofNat 178907, .negSucc 212567, .ofNat 226389, .negSucc 221117, .ofNat 199086, .negSucc 162520, .ofNat 116722, .negSucc 71416, .ofNat 36160, .negSucc 14741, .ofNat 4695, .negSucc 1121, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s31 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 4, .negSucc 2, .negSucc 15, .ofNat 46, .negSucc 71, .ofNat 132, .negSucc 295, .ofNat 585, .negSucc 914, .ofNat 976, .negSucc 50, .negSucc 2976, .ofNat 9270, .negSucc 19449, .ofNat 33396, .negSucc 50663, .ofNat 69673, .negSucc 84196, .ofNat 81124, .negSucc 45059, .negSucc 32451, .ofNat 146493, .negSucc 277260, .ofNat 392390, .negSucc 456216, .ofNat 446915, .negSucc 370751, .ofNat 259666, .negSucc 152313, .ofNat 73886, .negSucc 29101, .ofNat 9065, .negSucc 2146, .ofNat 363, .negSucc 38, .ofNat 2]
noncomputable def poly14_43_s32 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 5, .negSucc 10, .ofNat 12, .negSucc 25, .ofNat 91, .negSucc 204, .ofNat 361, .negSucc 628, .ofNat 1098, .negSucc 1766, .ofNat 2558, .negSucc 3322, .ofNat 3729, .negSucc 3202, .ofNat 1258, .ofNat 1877, .negSucc 5442, .ofNat 9583, .negSucc 15092, .ofNat 19713, .negSucc 17195, .ofNat 4686, .ofNat 10991, .negSucc 20496, .ofNat 24216, .negSucc 30663, .ofNat 42904, .negSucc 53098, .ofNat 52085, .negSucc 39654, .ofNat 23414, .negSucc 10676, .ofNat 3706, .negSucc 949, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s33 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 7, .ofNat 7, .ofNat 10, .negSucc 38, .ofNat 100, .negSucc 242, .ofNat 497, .negSucc 923, .ofNat 1750, .negSucc 3195, .ofNat 5128, .negSucc 7153, .ofNat 8979, .negSucc 10186, .ofNat 9642, .negSucc 5143, .negSucc 6958, .ofNat 31354, .negSucc 70363, .ofNat 120057, .negSucc 172488, .ofNat 222872, .negSucc 270831, .ofNat 312133, .negSucc 332766, .ofNat 316702, .negSucc 261144, .ofNat 182533, .negSucc 106286, .ofNat 50694, .negSucc 19415, .ofNat 5816, .negSucc 1310, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly14_43_s34 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 2, .ofNat 10, .negSucc 11, .ofNat 15, .negSucc 18, .negSucc 4, .ofNat 96, .negSucc 225, .ofNat 309, .negSucc 407, .ofNat 768, .negSucc 1341, .ofNat 1416, .ofNat 110, .negSucc 4521, .ofNat 13527, .negSucc 28066, .ofNat 44755, .negSucc 54113, .ofNat 45856, .negSucc 18043, .negSucc 20601, .ofNat 59429, .negSucc 95173, .ofNat 129601, .negSucc 159064, .ofNat 171626, .negSucc 157470, .ofNat 120172, .negSucc 75189, .ofNat 38083, .negSucc 15367, .ofNat 4828, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s35 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 7, .negSucc 6, .negSucc 1, .ofNat 20, .negSucc 45, .ofNat 135, .negSucc 432, .ofNat 1100, .negSucc 2252, .ofNat 4050, .negSucc 6637, .ofNat 9846, .negSucc 13189, .ofNat 16441, .negSucc 19591, .ofNat 21606, .negSucc 19913, .ofNat 11521, .ofNat 7385, .negSucc 43635, .ofNat 103972, .negSucc 183063, .ofNat 254542, .negSucc 281756, .ofNat 245443, .negSucc 162121, .ofNat 72527, .negSucc 11028, .negSucc 14038, .ofNat 15217, .negSucc 8685, .ofNat 3361, .negSucc 911, .ofNat 168, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s36 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 8, .negSucc 10, .ofNat 8, .ofNat 3, .negSucc 40, .ofNat 159, .negSucc 416, .ofNat 893, .negSucc 1709, .ofNat 2971, .negSucc 4570, .ofNat 5887, .negSucc 5504, .ofNat 1418, .ofNat 8075, .negSucc 22985, .ofNat 40099, .negSucc 52235, .ofNat 50312, .negSucc 28283, .negSucc 13335, .ofNat 69085, .negSucc 131808, .ofNat 192217, .negSucc 237395, .ofNat 254928, .negSucc 240755, .ofNat 201871, .negSucc 151147, .ofNat 100675, .negSucc 58700, .ofNat 29190, .negSucc 11985, .ofNat 3915, .negSucc 970, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s37 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 3, .ofNat 2, .negSucc 15, .ofNat 32, .negSucc 60, .ofNat 186, .negSucc 517, .ofNat 1145, .negSucc 2210, .ofNat 3961, .negSucc 6569, .ofNat 9951, .negSucc 13780, .ofNat 17559, .negSucc 20342, .ofNat 20560, .negSucc 16866, .ofNat 9236, .ofNat 2389, .negSucc 20419, .ofNat 46722, .negSucc 76057, .ofNat 98309, .negSucc 110897, .ofNat 122591, .negSucc 139315, .ofNat 151871, .negSucc 144764, .ofNat 114456, .negSucc 73383, .ofNat 37698, .negSucc 15317, .ofNat 4825, .negSucc 1138, .ofNat 190, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s38 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 1, .ofNat 1, .negSucc 4, .ofNat 13, .negSucc 12, .ofNat 4, .ofNat 35, .negSucc 207, .ofNat 680, .negSucc 1542, .ofNat 2769, .negSucc 4421, .ofNat 6802, .negSucc 10009, .ofNat 13265, .negSucc 14716, .ofNat 11467, .ofNat 563, .negSucc 25037, .ofNat 60185, .negSucc 94612, .ofNat 111886, .negSucc 103048, .ofNat 73869, .negSucc 37171, .negSucc 523, .ofNat 40746, .negSucc 81914, .ofNat 112358, .negSucc 118637, .ofNat 99075, .negSucc 65923, .ofNat 34886, .negSucc 14534, .ofNat 4674, .negSucc 1120, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly14_43_s39 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 7, .ofNat 16, .negSucc 22, .ofNat 19, .ofNat 4, .negSucc 66, .ofNat 269, .negSucc 797, .ofNat 1889, .negSucc 3823, .ofNat 6915, .negSucc 11246, .ofNat 16084, .negSucc 19291, .ofNat 17430, .negSucc 6753, .negSucc 14961, .ofNat 45599, .negSucc 75778, .ofNat 89911, .negSucc 74339, .ofNat 26864, .ofNat 43272, .negSucc 124466, .ofNat 206823, .negSucc 275533, .ofNat 308295, .negSucc 288932, .ofNat 224294, .negSucc 142559, .ofNat 73255, .negSucc 29937, .ofNat 9504, .negSucc 2259, .ofNat 379, .negSucc 39, .ofNat 2]
noncomputable def poly14_43_s40 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 5, .ofNat 7, .negSucc 9, .ofNat 18, .negSucc 16, .negSucc 5, .ofNat 100, .negSucc 464, .ofNat 1467, .negSucc 3443, .ofNat 6546, .negSucc 10895, .ofNat 16850, .negSucc 24711, .ofNat 33782, .negSucc 41392, .ofNat 42283, .negSucc 28389, .negSucc 9044, .ofNat 72586, .negSucc 150541, .ofNat 218415, .negSucc 254083, .ofNat 253345, .negSucc 228243, .ofNat 190727, .negSucc 142758, .ofNat 84090, .negSucc 24059, .negSucc 20536, .ofNat 39145, .negSucc 35560, .ofNat 22423, .negSucc 10504, .ofNat 3687, .negSucc 948, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly14_43_s41 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 10, .ofNat 17, .negSucc 20, .ofNat 28, .negSucc 25, .negSucc 11, .ofNat 175, .negSucc 786, .ofNat 2511, .negSucc 6131, .ofNat 12224, .negSucc 21146, .ofNat 33372, .negSucc 49461, .ofNat 69001, .negSucc 88585, .ofNat 99775, .negSucc 88158, .ofNat 35901, .ofNat 68994, .negSucc 218871, .ofNat 380873, .negSucc 511647, .ofNat 583856, .negSucc 598791, .ofNat 573050, .negSucc 517514, .ofNat 433600, .negSucc 326482, .ofNat 213982, .negSucc 118885, .ofNat 54732, .negSucc 20402, .ofNat 5988, .negSucc 1329, .ofNat 210, .negSucc 20, .ofNat 1]

noncomputable def poly14_43 : ℕ → List ℤ
  | 0 => poly14_43_s0
  | 1 => poly14_43_s1
  | 2 => poly14_43_s2
  | 3 => poly14_43_s3
  | 4 => poly14_43_s4
  | 5 => poly14_43_s5
  | 6 => poly14_43_s6
  | 7 => poly14_43_s7
  | 8 => poly14_43_s8
  | 9 => poly14_43_s9
  | 10 => poly14_43_s10
  | 11 => poly14_43_s11
  | 12 => poly14_43_s12
  | 13 => poly14_43_s13
  | 14 => poly14_43_s14
  | 15 => poly14_43_s15
  | 16 => poly14_43_s16
  | 17 => poly14_43_s17
  | 18 => poly14_43_s18
  | 19 => poly14_43_s19
  | 20 => poly14_43_s20
  | 21 => poly14_43_s21
  | 22 => poly14_43_s22
  | 23 => poly14_43_s23
  | 24 => poly14_43_s24
  | 25 => poly14_43_s25
  | 26 => poly14_43_s26
  | 27 => poly14_43_s27
  | 28 => poly14_43_s28
  | 29 => poly14_43_s29
  | 30 => poly14_43_s30
  | 31 => poly14_43_s31
  | 32 => poly14_43_s32
  | 33 => poly14_43_s33
  | 34 => poly14_43_s34
  | 35 => poly14_43_s35
  | 36 => poly14_43_s36
  | 37 => poly14_43_s37
  | 38 => poly14_43_s38
  | 39 => poly14_43_s39
  | 40 => poly14_43_s40
  | 41 => poly14_43_s41
  | 42 => []
  | 43 => polyD14_43
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit14_43 : OrbitCert where
  a := 14
  b := 43
  k := 0
  n := 42
  node := node14_43
  win := winIdx14_43
  lose := loseIdx14_43
  dist := dist14_43
  poly := poly14_43
  polyD := polyD14_43

theorem orbit14_43_graph : orbit14_43.checkGraph = true := by
  decide +kernel

theorem orbit14_43_harmonic_part1 :
    (List.range' 0 20).all orbit14_43.harmonicAt = true := by
  decide +kernel

theorem orbit14_43_harmonic_part2 :
    (List.range' 20 20).all orbit14_43.harmonicAt = true := by
  decide +kernel

theorem orbit14_43_harmonic_part3 :
    (List.range' 40 2).all orbit14_43.harmonicAt = true := by
  decide +kernel

theorem orbit14_43_harmonic : ∀ i < orbit14_43.n, orbit14_43.harmonicAt i = true := by
  intro i hi
  have hn : orbit14_43.n = 42 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 42)) with h | h | h
  · exact range'_all_apply orbit14_43_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit14_43_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit14_43_harmonic_part3 (by omega) (by omega)

theorem orbit14_43_excess :
    zpolyEq (orbit14_43.excessPoly 17 28 6)
      (zpolyShift 4 (zpolyMulOneSub2W polyR14_43)) = true := by
  decide +kernel

theorem polyR14_43_bern : bernCert polyR14_43 bernR14_43 = true := by
  decide +kernel

theorem polyD14_43_bern : bernCert polyD14_43 bernD14_43 = true := by
  decide +kernel

theorem polyR14_43_quarter : homogQuarter polyR14_43 = (1333927406702748674988, 36) := by
  decide +kernel

theorem polyD14_43_quarter : homogQuarter polyD14_43 = (3350734566047948254433860, 41) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{14/43} ⊆ S_{14/43}`: the cap is obstructed. -/
theorem coarseGrid_subset_14_43 :
    CoarseGrid 43 ⊆ ReachableOneSubL ((14 : ℝ) / 43) := by
  have hmem : (14, 43) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (14, 43) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 14/43`. -/
theorem no_schweinsberg_14_43 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((14 : ℝ) / 43) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 14) (b := 43)
    (by omega) (by omega) coarseGrid_subset_14_43

theorem fortune_14_43_mem :
    ((18 : ℝ) / 43) ∈ Set.Ioo ((14 : ℝ) / 43) (1 - ((14 : ℝ) / 43)) := by
  constructor <;> norm_num

theorem stake_14_43_lt_boldStake :
    ((11 : ℝ) / 43) < boldStake ((14 : ℝ) / 43) ((18 : ℝ) / 43) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_14_43 :
    IsValidStake ((14 : ℝ) / 43) ((18 : ℝ) / 43) ((11 : ℝ) / 43) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR14_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR14_43 w :=
  zpolyEval_pos_of_bernCert polyR14_43_bern hw

lemma polyD14_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD14_43 w :=
  zpolyEval_pos_of_bernCert polyD14_43_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 14/43` at
`(18/43, 11/43)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_14_43_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((14 : ℝ) / 43) w Q) :
    bellmanExcess w Q ((18 : ℝ) / 43) ((11 : ℝ) / 43) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR14_43 w / zpolyEval polyD14_43 w :=
  orbit14_43.excess_eq orbit14_43_graph orbit14_43_harmonic
    (ix := 17) (ip := 28) (im := 6) (by decide) (by decide) (by decide)
    orbit14_43_excess
    (by rw [show orbit14_43.a = 14 from rfl, show orbit14_43.b = 43 from rfl]; norm_num)
    (by rw [show orbit14_43.node 17 = 18 from rfl, show orbit14_43.M = 43 from rfl]; norm_num)
    (by rw [show orbit14_43.node 28 = 29 from rfl, show orbit14_43.M = 43 from rfl]; norm_num)
    (by rw [show orbit14_43.node 6 = 7 from rfl, show orbit14_43.M = 43 from rfl]; norm_num)
    hw (polyD14_43_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_14_43_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((14 : ℝ) / 43) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((18 : ℝ) / 43) ((11 : ℝ) / 43) =
      666963703351374337494 / 837683641511987063608465 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_14_43_eq_rat hw hQ, zpolyEval_quarter polyR14_43_quarter,
    zpolyEval_quarter polyD14_43_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `11/43` strictly beats bold play at `18/43`. -/
theorem bellmanExcess_14_43_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((14 : ℝ) / 43) w Q) :
    0 < bellmanExcess w Q ((18 : ℝ) / 43) ((11 : ℝ) / 43) := by
  rw [bellmanExcess_14_43_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR14_43_pos hw
  have hD_pos := polyD14_43_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (14/43) w` has strictly positive
one-step Bellman excess at `(18/43, 11/43)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_14_43_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((14 : ℝ) / 43) w) ((18 : ℝ) / 43) ((11 : ℝ) / 43) :=
  bellmanExcess_14_43_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 14/43` (used in `Sturm50`). -/
theorem witness_14_43 :
    ∃ x s : ℝ, x ∈ DyadicOver 43 ∧ s ∈ DyadicOver 43 ∧
      0 < s ∧ s < boldStake ((14 : ℝ) / 43) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((14 : ℝ) / 43) w) x s :=
  ⟨((18 : ℝ) / 43), ((11 : ℝ) / 43),
    ⟨0, 18, by push_cast; norm_num⟩,
    ⟨0, 11, by push_cast; norm_num⟩,
    by norm_num, stake_14_43_lt_boldStake, fun _ hw => boldValue_14_43_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 14/43` (used in `Sturm50`). -/
theorem valid_witness_14_43 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((14 : ℝ) / 43) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((14 : ℝ) / 43) w) x s :=
  ⟨((18 : ℝ) / 43), ⟨by norm_num, by norm_num⟩, ((11 : ℝ) / 43), isValidStake_14_43,
    fun _ hw => boldValue_14_43_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

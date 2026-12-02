module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 4/27`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 29/108` and stake `s = 5/36` (bold stake `4/27`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 45 states `node i / 108`
(`108 = 2^2 · 27`). Each state's bold value is `poly i / D` with `D` of degree
34; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 28. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node4_27 : ℕ → ℕ
  | 0 => 4
  | 1 => 8
  | 2 => 10
  | 3 => 12
  | 4 => 13
  | 5 => 14
  | 6 => 16
  | 7 => 20
  | 8 => 24
  | 9 => 26
  | 10 => 28
  | 11 => 29
  | 12 => 30
  | 13 => 32
  | 14 => 36
  | 15 => 40
  | 16 => 42
  | 17 => 44
  | 18 => 45
  | 19 => 46
  | 20 => 48
  | 21 => 52
  | 22 => 56
  | 23 => 58
  | 24 => 60
  | 25 => 61
  | 26 => 62
  | 27 => 64
  | 28 => 68
  | 29 => 72
  | 30 => 74
  | 31 => 76
  | 32 => 77
  | 33 => 78
  | 34 => 80
  | 35 => 84
  | 36 => 88
  | 37 => 90
  | 38 => 92
  | 39 => 93
  | 40 => 94
  | 41 => 96
  | 42 => 100
  | 43 => 104
  | 44 => 106
  | 45 => 0
  | 46 => 108
  | _ => 0

noncomputable def winIdx4_27 : ℕ → ℕ
  | 0 => 1
  | 1 => 6
  | 2 => 7
  | 3 => 8
  | 4 => 9
  | 5 => 10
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
  | 38 => 46
  | 39 => 46
  | 40 => 46
  | 41 => 46
  | 42 => 46
  | 43 => 46
  | 44 => 46
  | _ => 45

noncomputable def loseIdx4_27 : ℕ → ℕ
  | 0 => 45
  | 1 => 45
  | 2 => 45
  | 3 => 45
  | 4 => 45
  | 5 => 45
  | 6 => 45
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
  | 39 => 33
  | 40 => 34
  | 41 => 35
  | 42 => 38
  | 43 => 42
  | 44 => 43
  | _ => 45

noncomputable def dist4_27 : ℕ → ℕ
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
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 3
  | 30 => 3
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
  | _ => 0

/-- Common denominator `D` (degree 34) of every orbit value. -/
noncomputable def polyD4_27 : List ℤ := [.ofNat 1, .negSucc 22, .ofNat 259, .negSucc 1896, .ofNat 10136, .negSucc 42028, .ofNat 140516, .negSucc 388604, .ofNat 905023, .negSucc 1797551, .ofNat 3071714, .negSucc 4540628, .ofNat 5817918, .negSucc 6446508, .ofNat 6118910, .negSucc 4854634, .ofNat 3009417, .negSucc 1105030, .negSucc 407892, .ofNat 1311247, .negSucc 1635329, .ofNat 1561093, .negSucc 1294043, .ofNat 981727, .negSucc 696650, .ofNat 461617, .negSucc 280317, .ofNat 151871, .negSucc 71343, .ofNat 28229, .negSucc 9106, .ofNat 2296, .negSucc 423, .ofNat 51, .negSucc 2]

/-- Stripped excess numerator core `R` (degree 28). -/
noncomputable def polyR4_27 : List ℤ := [.ofNat 1, .negSucc 21, .ofNat 235, .negSucc 1620, .ofNat 8105, .negSucc 31269, .ofNat 96788, .negSucc 246770, .ofNat 528131, .negSucc 962129, .ofNat 1507881, .negSucc 2049735, .ofNat 2432915, .negSucc 2537518, .ofNat 2344282, .negSucc 1943164, .ofNat 1476873, .negSucc 1061942, .ofNat 744272, .negSucc 511258, .ofNat 334078, .negSucc 197582, .ofNat 100708, .negSucc 42421, .ofNat 14197, .negSucc 3604, .ofNat 650, .negSucc 73, .ofNat 4]

noncomputable def bernR4_27 : List ℕ := [2816, 102596, 1827344, 21190296, 179713552, 1186852288, 6344721536, 28174434432, 105820311552, 340548592128, 947884046336, 2297281300480, 4870480621568, 9059469615104, 14806034546688, 21262891515904, 26799363260416, 29568470089728, 28443300593664, 23718511247360, 17012538474496, 10387321782272, 5323947507712, 2247559741440, 760930631680, 198608683008, 37513854976, 4563402752, 268435456]

noncomputable def bernD4_27 : List ℕ := [1234035, 41957190, 715464000, 8125917120, 68908313712, 463888818720, 2574701561984, 12084026705792, 48823937576960, 172053069320704, 533991349599232, 1470423124031488, 3612406680739840, 7950454465306624, 15722529445904384, 27993649403363328, 44926702214250496, 65016254918950912, 84812067124281344, 99619438716256256, 105170236285648896, 99534567569883136, 84154953509109760, 63280402990628864, 42081071759622144, 24572118859513856, 12486426700546048, 5458881287290880, 2022970935476224, 623018829152256, 155144956149760, 30011083980800, 4230542786560, 386547056640, 17179869184]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly4_27_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 138, .negSucc 701, .ofNat 2463, .negSucc 6111, .ofNat 10140, .negSucc 7283, .negSucc 16974, .ofNat 78757, .negSucc 182825, .ofNat 311699, .negSucc 428983, .ofNat 497956, .negSucc 501323, .ofNat 446840, .negSucc 357577, .ofNat 258301, .negSucc 167626, .ofNat 96357, .negSucc 48040, .ofNat 20239, .negSucc 6975, .ofNat 1884, .negSucc 372, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 138, .negSucc 701, .ofNat 2463, .negSucc 6111, .ofNat 10140, .negSucc 7283, .negSucc 16974, .ofNat 78757, .negSucc 182825, .ofNat 311699, .negSucc 428983, .ofNat 497956, .negSucc 501323, .ofNat 446840, .negSucc 357577, .ofNat 258301, .negSucc 167626, .ofNat 96357, .negSucc 48040, .ofNat 20239, .negSucc 6975, .ofNat 1884, .negSucc 372, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 37, .ofNat 353, .negSucc 2124, .ofNat 9280, .negSucc 31210, .ofNat 83783, .negSucc 183543, .ofNat 332474, .negSucc 500763, .ofNat 625470, .negSucc 637854, .ofNat 507566, .negSucc 269198, .ofNat 5348, .ofNat 202160, .negSucc 313088, .ofNat 333909, .negSucc 295220, .ofNat 228368, .negSucc 156190, .ofNat 93440, .negSucc 47891, .ofNat 20500, .negSucc 7105, .ofNat 1914, .negSucc 375, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 57, .ofNat 549, .negSucc 3375, .ofNat 15119, .negSucc 52441, .ofNat 146367, .negSucc 337232, .ofNat 653078, .negSucc 1077090, .ofNat 1528037, .negSucc 1880261, .ofNat 2023305, .negSucc 1923149, .ofNat 1637590, .negSucc 1274037, .ofNat 926612, .negSucc 640938, .ofNat 421510, .negSucc 258055, .ofNat 142264, .negSucc 68184, .ofNat 27476, .negSucc 8989, .ofNat 2287, .negSucc 423, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 78, .ofNat 763, .negSucc 4780, .ofNat 21781, .negSucc 76699, .ofNat 216823, .negSucc 504687, .ofNat 984753, .negSucc 1632027, .ofNat 2320537, .negSucc 2854221, .ofNat 3060505, .negSucc 2886988, .ofNat 2427417, .negSucc 1857557, .ofNat 1334414, .negSucc 932649, .ofNat 648453, .negSucc 444298, .ofNat 289296, .negSucc 171568, .ofNat 89434, .negSucc 39832, .ofNat 14770, .negSucc 4425, .ofNat 1029, .negSucc 173, .ofNat 19, .negSucc 0]
noncomputable def poly4_27_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 179, .negSucc 1111, .ofNat 5120, .negSucc 18629, .ofNat 55770, .negSucc 141079, .ofNat 307102, .negSucc 582259, .ofNat 969134, .negSucc 1423101, .ofNat 1849594, .negSucc 2133415, .ofNat 2191699, .negSucc 2017833, .ofNat 1683009, .negSucc 1292815, .ofNat 932650, .negSucc 640832, .ofNat 418563, .negSucc 254520, .ofNat 139549, .negSucc 66674, .ofNat 26860, .negSucc 8811, .ofNat 2254, .negSucc 420, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 138, .negSucc 701, .ofNat 2463, .negSucc 6111, .ofNat 10140, .negSucc 7283, .negSucc 16974, .ofNat 78757, .negSucc 182825, .ofNat 311699, .negSucc 428983, .ofNat 497956, .negSucc 501323, .ofNat 446840, .negSucc 357577, .ofNat 258301, .negSucc 167626, .ofNat 96357, .negSucc 48040, .ofNat 20239, .negSucc 6975, .ofNat 1884, .negSucc 372, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 37, .ofNat 353, .negSucc 2124, .ofNat 9280, .negSucc 31210, .ofNat 83783, .negSucc 183543, .ofNat 332474, .negSucc 500763, .ofNat 625470, .negSucc 637854, .ofNat 507566, .negSucc 269198, .ofNat 5348, .ofNat 202160, .negSucc 313088, .ofNat 333909, .negSucc 295220, .ofNat 228368, .negSucc 156190, .ofNat 93440, .negSucc 47891, .ofNat 20500, .negSucc 7105, .ofNat 1914, .negSucc 375, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 57, .ofNat 549, .negSucc 3375, .ofNat 15119, .negSucc 52441, .ofNat 146367, .negSucc 337232, .ofNat 653078, .negSucc 1077090, .ofNat 1528037, .negSucc 1880261, .ofNat 2023305, .negSucc 1923149, .ofNat 1637590, .negSucc 1274037, .ofNat 926612, .negSucc 640938, .ofNat 421510, .negSucc 258055, .ofNat 142264, .negSucc 68184, .ofNat 27476, .negSucc 8989, .ofNat 2287, .negSucc 423, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 78, .ofNat 763, .negSucc 4780, .ofNat 21781, .negSucc 76699, .ofNat 216823, .negSucc 504687, .ofNat 984753, .negSucc 1632027, .ofNat 2320537, .negSucc 2854221, .ofNat 3060505, .negSucc 2886988, .ofNat 2427417, .negSucc 1857557, .ofNat 1334414, .negSucc 932649, .ofNat 648453, .negSucc 444298, .ofNat 289296, .negSucc 171568, .ofNat 89434, .negSucc 39832, .ofNat 14770, .negSucc 4425, .ofNat 1029, .negSucc 173, .ofNat 19, .negSucc 0]
noncomputable def poly4_27_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 179, .negSucc 1111, .ofNat 5120, .negSucc 18629, .ofNat 55770, .negSucc 141079, .ofNat 307102, .negSucc 582259, .ofNat 969134, .negSucc 1423101, .ofNat 1849594, .negSucc 2133415, .ofNat 2191699, .negSucc 2017833, .ofNat 1683009, .negSucc 1292815, .ofNat 932650, .negSucc 640832, .ofNat 418563, .negSucc 254520, .ofNat 139549, .negSucc 66674, .ofNat 26860, .negSucc 8811, .ofNat 2254, .negSucc 420, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 180, .negSucc 1131, .ofNat 5313, .negSucc 19819, .ofNat 61005, .negSucc 158446, .ofNat 351790, .negSucc 672150, .ofNat 1107853, .negSucc 1573679, .ofNat 1917728, .negSucc 1984807, .ofNat 1708471, .negSucc 1165583, .ofNat 544465, .negSucc 43547, .negSucc 228135, .ofNat 284026, .negSucc 217565, .ofNat 127845, .negSucc 68115, .ofNat 41970, .negSucc 31186, .ofNat 22148, .negSucc 12695, .ofNat 5496, .negSucc 1724, .ofNat 371, .negSucc 48, .ofNat 3]
noncomputable def poly4_27_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 158, .negSucc 895, .ofNat 3673, .negSucc 11539, .ofNat 28700, .negSucc 57266, .ofNat 90869, .negSucc 108350, .ofNat 74555, .ofNat 45484, .negSucc 261008, .ofNat 534200, .negSucc 784927, .ofNat 929341, .negSucc 929566, .ofNat 814394, .negSucc 652120, .ofNat 500790, .negSucc 379901, .ofNat 280647, .negSucc 192490, .ofNat 116559, .negSucc 59940, .ofNat 25397, .negSucc 8601, .ofNat 2239, .negSucc 420, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 138, .negSucc 701, .ofNat 2463, .negSucc 6111, .ofNat 10140, .negSucc 7283, .negSucc 16974, .ofNat 78757, .negSucc 182825, .ofNat 311699, .negSucc 428983, .ofNat 497956, .negSucc 501323, .ofNat 446840, .negSucc 357577, .ofNat 258301, .negSucc 167626, .ofNat 96357, .negSucc 48040, .ofNat 20239, .negSucc 6975, .ofNat 1884, .negSucc 372, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 37, .ofNat 352, .negSucc 2106, .ofNat 9125, .negSucc 30370, .ofNat 80618, .negSucc 174968, .ofNat 316222, .negSucc 483339, .ofNat 635161, .negSucc 733586, .ofNat 769149, .negSucc 763723, .ofNat 746031, .negSucc 724779, .ofNat 686191, .negSucc 614254, .ofNat 509197, .negSucc 387510, .ofNat 269737, .negSucc 170543, .ofNat 96506, .negSucc 47779, .ofNat 20109, .negSucc 6945, .ofNat 1881, .negSucc 372, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 58, .ofNat 567, .negSucc 3530, .ofNat 15959, .negSucc 55606, .ofNat 154942, .negSucc 353484, .ofNat 670502, .negSucc 1067399, .ofNat 1432305, .negSucc 1618678, .ofNat 1528780, .negSucc 1182466, .ofNat 710650, .negSucc 274757, .negSucc 21551, .ofNat 163479, .negSucc 194368, .ofNat 167872, .negSucc 121719, .ofNat 76213, .negSucc 40803, .ofNat 18225, .negSucc 6572, .ofNat 1833, .negSucc 369, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 80, .ofNat 803, .negSucc 5171, .ofNat 24259, .negSucc 88104, .ofNat 257314, .negSucc 619681, .ofNat 1252080, .negSucc 2148045, .ofNat 3153775, .negSucc 3980455, .ofNat 4323830, .negSucc 4032409, .ofNat 3204182, .negSucc 2132104, .ofNat 1137602, .negSucc 417400, .ofNat 1455, .ofNat 184831, .negSucc 234292, .ofNat 212990, .negSucc 160196, .ofNat 101499, .negSucc 53621, .ofNat 23180, .negSucc 7990, .ofNat 2116, .negSucc 404, .ofNat 50, .negSucc 2]
noncomputable def poly4_27_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 176, .negSucc 1050, .ofNat 4513, .negSucc 14704, .ofNat 37275, .negSucc 73518, .ofNat 108293, .negSucc 98659, .negSucc 21176, .ofNat 307067, .negSucc 755533, .ofNat 1274883, .negSucc 1711867, .ofNat 1928621, .negSucc 1877730, .ofNat 1618812, .negSucc 1267999, .ofNat 926718, .negSucc 643885, .ofNat 425045, .negSucc 260770, .ofNat 143774, .negSucc 68800, .ofNat 27654, .negSucc 9022, .ofNat 2290, .negSucc 423, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 176, .negSucc 1048, .ofNat 4471, .negSucc 14275, .ofNat 34443, .negSucc 59965, .ofNat 58267, .ofNat 49360, .negSucc 381587, .ofNat 1043101, .negSucc 2034836, .ofNat 3189951, .negSucc 4206255, .ofNat 4781910, .negSucc 4769940, .ofNat 4241427, .negSucc 3420107, .ofNat 2551090, .negSucc 1798668, .ofNat 1220597, .negSucc 801710, .ofNat 502835, .negSucc 292189, .ofNat 151415, .negSucc 67298, .ofNat 24692, .negSucc 7179, .ofNat 1574, .negSucc 241, .ofNat 23, .negSucc 0]
noncomputable def poly4_27_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 178, .negSucc 1093, .ofNat 4964, .negSucc 17771, .ofNat 52450, .negSucc 131666, .ofNat 287719, .negSucc 556532, .ofNat 963917, .negSucc 1505909, .ofNat 2131227, .negSucc 2738495, .ofNat 3198082, .negSucc 3395773, .ofNat 3279966, .negSucc 2886448, .ofNat 2323704, .negSucc 1724675, .ofNat 1193581, .negSucc 778748, .ofNat 480593, .negSucc 277510, .ofNat 146283, .negSucc 68137, .ofNat 27070, .negSucc 8826, .ofNat 2254, .negSucc 420, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 156, .negSucc 856, .ofNat 3303, .negSucc 9276, .ofNat 18715, .negSucc 23535, .ofNat 449, .ofNat 88448, .negSucc 278557, .ofNat 573282, .negSucc 923508, .ofNat 1238639, .negSucc 1428263, .ofNat 1446120, .negSucc 1305741, .ofNat 1062719, .negSucc 783505, .ofNat 522285, .negSucc 312024, .ofNat 164637, .negSucc 75255, .ofNat 29099, .negSucc 9232, .ofNat 2305, .negSucc 423, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 39, .ofNat 392, .negSucc 2497, .ofNat 11603, .negSucc 41775, .ofNat 121109, .negSucc 289962, .ofNat 583549, .negSucc 999357, .ofNat 1468399, .negSucc 1859820, .ofNat 2032474, .negSucc 1909144, .ofNat 1522796, .negSucc 999326, .ofNat 489379, .negSucc 99005, .negSucc 137800, .ofNat 241619, .negSucc 253851, .ofNat 214015, .negSucc 153124, .ofNat 93552, .negSucc 48282, .ofNat 20660, .negSucc 7138, .ofNat 1917, .negSucc 375, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 61, .ofNat 628, .negSucc 4137, .ofNat 19884, .negSucc 74101, .ofNat 222503, .negSucc 552293, .ofNat 1154102, .negSucc 2057710, .ofNat 3162474, .negSucc 4223806, .ofNat 4937079, .negSucc 5086033, .ofNat 4657105, .negSucc 3835497, .ofNat 2890076, .negSucc 2037170, .ofNat 1373182, .negSucc 894576, .ofNat 557846, .negSucc 324106, .ofNat 169645, .negSucc 77435, .ofNat 29893, .negSucc 9443, .ofNat 2341, .negSucc 426, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 84, .ofNat 886, .negSucc 6013, .ofNat 29803, .negSucc 114666, .ofNat 355795, .negSucc 913204, .ofNat 1973591, .negSucc 3637486, .ofNat 5770556, .negSucc 7933020, .ofNat 9498589, .negSucc 9947136, .ofNat 9151676, .negSucc 7446510, .ofNat 5422577, .negSucc 3609372, .ofNat 2268519, .negSucc 1396271, .ofNat 858459, .negSucc 520604, .ofNat 300668, .negSucc 159503, .ofNat 75645, .negSucc 31422, .ofNat 11205, .negSucc 3338, .ofNat 798, .negSucc 142, .ofNat 17, .negSucc 0]
noncomputable def poly4_27_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 196, .negSucc 1248, .ofNat 5804, .negSucc 20936, .ofNat 61025, .negSucc 147918, .ofNat 305143, .negSucc 546841, .ofNat 868185, .negSucc 1244326, .ofNat 1636702, .negSucc 1997812, .ofNat 2271142, .negSucc 2396493, .ofNat 2331802, .negSucc 2082030, .ofNat 1707825, .negSucc 1298747, .ofNat 929597, .negSucc 634350, .ofNat 412313, .negSucc 250295, .ofNat 137423, .negSucc 65880, .ofNat 26649, .negSucc 8775, .ofNat 2251, .negSucc 420, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 196, .negSucc 1247, .ofNat 5783, .negSucc 20720, .ofNat 59576, .negSucc 140790, .ofNat 277719, .negSucc 460876, .ofNat 642353, .negSucc 736902, .ofNat 646696, .negSucc 301456, .negSucc 303719, .ofNat 1088631, .negSucc 1895885, .ofNat 2531378, .negSucc 2832094, .ofNat 2735678, .negSucc 2310830, .ofNat 1722189, .negSucc 1147121, .ofNat 698796, .negSucc 402275, .ofNat 224572, .negSucc 120633, .ofNat 59536, .negSucc 25371, .ofNat 8795, .negSucc 2337, .ofNat 443, .negSucc 52, .ofNat 3]
noncomputable def poly4_27_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 197, .negSucc 1269, .ofNat 6018, .negSucc 22340, .ofNat 67663, .negSucc 171906, .ofNat 373686, .negSucc 704668, .ofNat 1163137, .negSucc 1688815, .ofNat 2160298, .negSucc 2432002, .ofNat 2402873, .negSucc 2076645, .ofNat 1565697, .negSucc 1027540, .ofNat 579743, .negSucc 258160, .ofNat 40670, .ofNat 101943, .negSucc 179955, .ofNat 195627, .negSucc 162766, .ofNat 108362, .negSucc 58267, .ofNat 25172, .negSucc 8586, .ofNat 2239, .negSucc 420, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 174, .negSucc 1011, .ofNat 4143, .negSucc 12441, .ofNat 27290, .negSucc 39787, .ofNat 17873, .ofNat 98139, .negSucc 374289, .ofNat 834865, .negSucc 1418033, .ofNat 1979322, .negSucc 2355203, .ofNat 2445400, .negSucc 2253905, .ofNat 1867137, .negSucc 1399384, .ofNat 948213, .negSucc 576008, .ofNat 309035, .negSucc 143535, .ofNat 56314, .negSucc 18092, .ofNat 4562, .negSucc 844, .ofNat 102, .negSucc 5]
noncomputable def poly4_27_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 432, .negSucc 2887, .ofNat 14062, .negSucc 53007, .ofNat 160605, .negSucc 400951, .ofNat 839136, .negSucc 1490548, .ofNat 2267961, .negSucc 2978321, .ofNat 3401222, .negSucc 3411880, .ofNat 3055669, .negSucc 2509081, .ofNat 1960190, .negSucc 1509976, .ofNat 1162645, .negSucc 881832, .ofNat 642856, .negSucc 443232, .ofNat 287156, .negSucc 173497, .ofNat 96003, .negSucc 47228, .ofNat 19916, .negSucc 6909, .ofNat 1878, .negSucc 372, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 690, .negSucc 4763, .ofNat 23982, .negSucc 93591, .ofNat 294069, .negSucc 762842, .ofNat 1662529, .negSucc 3081697, .ofNat 4900376, .negSucc 6723511, .ofNat 7988063, .negSucc 8233492, .ofNat 7368352, .negSucc 5728614, .ofNat 3875484, .negSucc 2290376, .ofNat 1188151, .negSucc 536728, .ofNat 195605, .negSucc 34514, .negSucc 28287, .ofNat 39581, .negSucc 29135, .ofNat 15354, .negSucc 6064, .ofNat 1776, .negSucc 366, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 88, .ofNat 971, .negSucc 6897, .ofNat 35778, .negSucc 144097, .ofNat 468159, .negSucc 1258623, .ofNat 2850587, .negSucc 5509248, .ofNat 9170682, .negSucc 13234841, .ofNat 16632820, .negSucc 18251422, .ofNat 17507916, .negSucc 14683102, .ofNat 10758864, .negSucc 6879079, .ofNat 3823522, .negSucc 1815127, .ofNat 675083, .negSucc 101480, .negSucc 146614, .ofNat 213683, .negSucc 186050, .ofNat 123698, .negSucc 65596, .ofNat 27832, .negSucc 9308, .ofNat 2378, .negSucc 437, .ofNat 52, .negSucc 2]
noncomputable def poly4_27_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 216, .negSucc 1443, .ofNat 7031, .negSucc 26500, .ofNat 80243, .negSucc 199898, .ofNat 415937, .negSucc 728653, .ofNat 1075138, .negSucc 1321809, .ofNat 1308458, .negSucc 935211, .ofNat 240725, .ofNat 590257, .negSucc 1308686, .ofNat 1724321, .negSucc 1788717, .ofNat 1588064, .negSucc 1265120, .ofNat 936253, .negSucc 656617, .ofNat 435520, .negSucc 267121, .ofNat 146694, .negSucc 69805, .ofNat 27901, .negSucc 9061, .ofNat 2293, .negSucc 423, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 216, .negSucc 1442, .ofNat 7008, .negSucc 26240, .ofNat 78323, .negSucc 189509, .ofNat 372128, .negSucc 579109, .ofNat 651260, .negSucc 305954, .negSucc 777992, .ofNat 2776481, .negSucc 5528507, .ofNat 8484838, .negSucc 10884051, .ofNat 12083229, .negSucc 11843462, .ofNat 10397213, .negSucc 8282028, .ofNat 6071948, .negSucc 4166387, .ofNat 2721104, .negSucc 1706821, .ofNat 1019597, .negSucc 564238, .ofNat 278250, .negSucc 117362, .ofNat 40667, .negSucc 11091, .ofNat 2259, .negSucc 317, .ofNat 27, .negSucc 0]
noncomputable def poly4_27_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 217, .negSucc 1466, .ofNat 7290, .negSucc 28398, .ofNat 90399, .negSucc 242128, .ofNat 557803, .negSucc 1124054, .ofNat 2007389, .negSucc 3209265, .ofNat 4630125, .negSucc 6069139, .ofNat 7272596, .negSucc 8013223, .ofNat 8159553, .negSucc 7703280, .ofNat 6746158, .negSucc 5468313, .ofNat 4089050, .negSucc 2816313, .ofNat 1792374, .negSucc 1063714, .ofNat 595337, .negSucc 315431, .ofNat 156153, .negSucc 70035, .ofNat 27310, .negSucc 8841, .ofNat 2254, .negSucc 420, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 193, .negSucc 1185, .ofNat 5156, .negSucc 16601, .ofNat 39870, .negSucc 67779, .ofNat 60124, .ofNat 74154, .negSucc 462288, .ofNat 1201871, .negSucc 2269873, .ofNat 3476113, .negSucc 4517351, .ofNat 5112303, .negSucc 5128289, .ofNat 4618999, .negSucc 3767845, .ofNat 2794438, .negSucc 1881799, .ofNat 1143345, .negSucc 620197, .ofNat 296207, .negSucc 122447, .ofNat 42894, .negSucc 12382, .ofNat 2831, .negSucc 480, .ofNat 54, .negSucc 2]
noncomputable def poly4_27_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 43, .ofNat 474, .negSucc 3319, .ofNat 16952, .negSucc 67108, .ofNat 213984, .negSucc 563836, .ofNat 1250208, .negSucc 2364060, .ofNat 3850868, .negSucc 5446078, .ofNat 6729442, .negSucc 7304175, .ofNat 6997288, .negSucc 5941022, .ofNat 4482313, .negSucc 2998682, .ofNat 1751030, .negSucc 843037, .ofNat 263436, .ofNat 52238, .negSucc 180710, .ofNat 193642, .negSucc 150673, .ofNat 94606, .negSucc 49026, .ofNat 20889, .negSucc 7177, .ofNat 1920, .negSucc 375, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 67, .ofNat 755, .negSucc 5453, .ofNat 28748, .negSucc 117613, .ofNat 388055, .negSucc 1059447, .ofNat 2437326, .negSucc 4788093, .ofNat 8112189, .negSucc 11943696, .ofNat 15374344, .negSucc 17394378, .ofNat 17391465, .negSucc 15471753, .ofNat 12368087, .negSucc 9015950, .ofNat 6115398, .negSucc 3947081, .ofNat 2463364, .negSucc 1486937, .ofNat 853665, .negSucc 454170, .ofNat 217945, .negSucc 91974, .ofNat 33272, .negSucc 10008, .ofNat 2401, .negSucc 429, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 92, .ofNat 1060, .negSucc 7868, .ofNat 42678, .negSucc 179914, .ofNat 612629, .negSucc 1729085, .ofNat 4119587, .negSucc 8396044, .ofNat 14781760, .negSucc 22642884, .ofNat 30336397, .negSucc 35683032, .ofNat 36953642, .negSucc 33781915, .ofNat 27357051, .negSucc 19748167, .ofNat 12855472, .negSucc 7693019, .ofNat 4339874, .negSucc 2356211, .ofNat 1232449, .negSucc 607589, .ofNat 274121, .negSucc 111450, .ofNat 41471, .negSucc 14795, .ofNat 5235, .negSucc 1758, .ofNat 503, .negSucc 107, .ofNat 15, .negSucc 0]
noncomputable def poly4_27_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 21, .ofNat 237, .negSucc 1659, .ofNat 8476, .negSucc 33553, .ofNat 106984, .negSucc 281860, .ofNat 624881, .negSucc 1181715, .ofNat 1927123, .negSucc 2736836, .ofNat 3420970, .negSucc 3816240, .ofNat 3875240, .negSucc 3678697, .ofNat 3358949, .negSucc 3003974, .ofNat 2625115, .negSucc 2201791, .ofNat 1741452, .negSucc 1292091, .ofNat 907330, .negSucc 611143, .ofNat 395487, .negSucc 241024, .ofNat 133498, .negSucc 64628, .ofNat 26363, .negSucc 8733, .ofNat 2248, .negSucc 420, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s39 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 21, .ofNat 237, .negSucc 1658, .ofNat 8452, .negSucc 33271, .ofNat 104827, .negSucc 269806, .ofNat 572495, .negSucc 997619, .ofNat 1389856, .negSucc 1409184, .ofNat 601263, .ofNat 1392882, .negSucc 4580354, .ofNat 8487101, .negSucc 12276402, .ofNat 15067746, .negSucc 16270726, .ofNat 15760686, .negSucc 13849801, .ofNat 11118457, .negSucc 8199407, .ofNat 5590415, .negSucc 3552739, .ofNat 2120669, .negSucc 1191086, .ofNat 623456, .negSucc 297532, .ofNat 125575, .negSucc 45258, .ofNat 13392, .negSucc 3098, .ofNat 523, .negSucc 56, .ofNat 3]
noncomputable def poly4_27_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 21, .ofNat 238, .negSucc 1683, .ofNat 8757, .negSucc 35686, .ofNat 118758, .negSucc 332132, .ofNat 797373, .negSucc 1669647, .ofNat 3085744, .negSucc 5077071, .ofNat 7482078, .negSucc 9918253, .ofNat 11864897, .negSucc 12848099, .ofNat 12639072, .negSucc 11345623, .ofNat 9339396, .negSucc 7075597, .ofNat 4926954, .negSucc 3115144, .ofNat 1731101, .negSucc 781815, .ofNat 219754, .ofNat 42962, .negSucc 114975, .ofNat 96594, .negSucc 56129, .ofNat 24917, .negSucc 8571, .ofNat 2239, .negSucc 420, .ofNat 51, .negSucc 2]
noncomputable def poly4_27_s41 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 20, .ofNat 213, .negSucc 1378, .ofNat 6342, .negSucc 21756, .ofNat 56455, .negSucc 107511, .ofNat 127202, .ofNat 16493, .negSucc 542554, .ofNat 1674300, .negSucc 3479028, .ofNat 5729012, .negSucc 7914707, .ofNat 9446829, .negSucc 9928893, .ofNat 9318305, .negSucc 7888888, .ofNat 6060960, .negSucc 4229397, .ofNat 2667567, .negSucc 1505241, .ofNat 748778, .negSucc 322297, .ofNat 117301, .negSucc 35037, .ofNat 8238, .negSucc 1427, .ofNat 162, .negSucc 8]
noncomputable def poly4_27_s42 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 45, .ofNat 518, .negSucc 3793, .ofNat 20272, .negSucc 84058, .ofNat 281054, .negSucc 777449, .ofNat 1811765, .negSucc 3604148, .ofNat 6180553, .negSucc 9204588, .ofNat 11975725, .negSucc 13683719, .ofNat 13810391, .negSucc 12408572, .ofNat 10047064, .negSucc 7467954, .ofNat 5221197, .negSucc 3515659, .ofNat 2307914, .negSucc 1472450, .ofNat 905378, .negSucc 536746, .ofNat 309980, .negSucc 174894, .ofNat 94205, .negSucc 46255, .ofNat 19648, .negSucc 6867, .ofNat 1875, .negSucc 372, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s43 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 70, .ofNat 823, .negSucc 6208, .ofNat 34202, .negSucc 146359, .ofNat 505629, .negSucc 1447108, .ofNat 3494238, .negSucc 7213465, .ofNat 12856416, .negSucc 19925770, .ofNat 26998232, .negSucc 32105953, .ofNat 33613021, .negSucc 31073598, .ofNat 25465054, .negSucc 18620049, .ofNat 12281259, .negSucc 7425609, .ofNat 4188244, .negSucc 2219271, .ofNat 1083785, .negSucc 460397, .ofNat 150076, .negSucc 23257, .negSucc 11217, .ofNat 11410, .negSucc 5439, .ofNat 1713, .negSucc 363, .ofNat 48, .negSucc 2]
noncomputable def poly4_27_s44 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 96, .ofNat 1153, .negSucc 8928, .ofNat 50547, .negSucc 222590, .ofNat 792505, .negSucc 2341342, .ofNat 5846370, .negSucc 12505255, .ofNat 23141596, .negSucc 37322815, .ofNat 52741921, .negSucc 65550694, .ofNat 71837885, .negSucc 69541254, .ofNat 59548070, .negSucc 45190134, .ofNat 30493416, .negSucc 18395621, .ofNat 9978524, .negSucc 4846422, .ofNat 2009013, .negSucc 562455, .negSucc 86176, .ofNat 288283, .negSucc 268277, .ofNat 174499, .negSucc 88193, .ofNat 35382, .negSucc 11183, .ofNat 2708, .negSucc 474, .ofNat 54, .negSucc 2]

noncomputable def poly4_27 : ℕ → List ℤ
  | 0 => poly4_27_s0
  | 1 => poly4_27_s1
  | 2 => poly4_27_s2
  | 3 => poly4_27_s3
  | 4 => poly4_27_s4
  | 5 => poly4_27_s5
  | 6 => poly4_27_s6
  | 7 => poly4_27_s7
  | 8 => poly4_27_s8
  | 9 => poly4_27_s9
  | 10 => poly4_27_s10
  | 11 => poly4_27_s11
  | 12 => poly4_27_s12
  | 13 => poly4_27_s13
  | 14 => poly4_27_s14
  | 15 => poly4_27_s15
  | 16 => poly4_27_s16
  | 17 => poly4_27_s17
  | 18 => poly4_27_s18
  | 19 => poly4_27_s19
  | 20 => poly4_27_s20
  | 21 => poly4_27_s21
  | 22 => poly4_27_s22
  | 23 => poly4_27_s23
  | 24 => poly4_27_s24
  | 25 => poly4_27_s25
  | 26 => poly4_27_s26
  | 27 => poly4_27_s27
  | 28 => poly4_27_s28
  | 29 => poly4_27_s29
  | 30 => poly4_27_s30
  | 31 => poly4_27_s31
  | 32 => poly4_27_s32
  | 33 => poly4_27_s33
  | 34 => poly4_27_s34
  | 35 => poly4_27_s35
  | 36 => poly4_27_s36
  | 37 => poly4_27_s37
  | 38 => poly4_27_s38
  | 39 => poly4_27_s39
  | 40 => poly4_27_s40
  | 41 => poly4_27_s41
  | 42 => poly4_27_s42
  | 43 => poly4_27_s43
  | 44 => poly4_27_s44
  | 45 => []
  | 46 => polyD4_27
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit4_27 : OrbitCert where
  a := 4
  b := 27
  k := 2
  n := 45
  node := node4_27
  win := winIdx4_27
  lose := loseIdx4_27
  dist := dist4_27
  poly := poly4_27
  polyD := polyD4_27

theorem orbit4_27_graph : orbit4_27.checkGraph = true := by
  decide +kernel

theorem orbit4_27_harmonic_part1 :
    (List.range' 0 20).all orbit4_27.harmonicAt = true := by
  decide +kernel

theorem orbit4_27_harmonic_part2 :
    (List.range' 20 20).all orbit4_27.harmonicAt = true := by
  decide +kernel

theorem orbit4_27_harmonic_part3 :
    (List.range' 40 5).all orbit4_27.harmonicAt = true := by
  decide +kernel

theorem orbit4_27_harmonic : ∀ i < orbit4_27.n, orbit4_27.harmonicAt i = true := by
  intro i hi
  have hn : orbit4_27.n = 45 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 45)) with h | h | h
  · exact range'_all_apply orbit4_27_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit4_27_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit4_27_harmonic_part3 (by omega) (by omega)

theorem orbit4_27_excess :
    zpolyEq (orbit4_27.excessPoly 11 17 5)
      (zpolyShift 6 (zpolyMulOneSub2W polyR4_27)) = true := by
  decide +kernel

theorem polyR4_27_bern : bernCert polyR4_27 bernR4_27 = true := by
  decide +kernel

theorem polyD4_27_bern : bernCert polyD4_27 bernD4_27 = true := by
  decide +kernel

theorem polyR4_27_quarter : homogQuarter polyR4_27 = (792916868398320, 29) := by
  decide +kernel

theorem polyD4_27_quarter : homogQuarter polyD4_27 = (3165873735585076516, 35) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{4/27} ⊆ S_{4/27}`: the cap is obstructed. -/
theorem coarseGrid_subset_4_27 :
    CoarseGrid 27 ⊆ ReachableOneSubL ((4 : ℝ) / 27) := by
  have hmem : (4, 27) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (4, 27) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 4/27`. -/
theorem no_schweinsberg_4_27 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((4 : ℝ) / 27) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 4) (b := 27)
    (by omega) (by omega) coarseGrid_subset_4_27

theorem fortune_4_27_mem :
    ((29 : ℝ) / 108) ∈ Set.Ioo ((4 : ℝ) / 27) (1 - ((4 : ℝ) / 27)) := by
  constructor <;> norm_num

theorem stake_4_27_lt_boldStake :
    ((5 : ℝ) / 36) < boldStake ((4 : ℝ) / 27) ((29 : ℝ) / 108) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_4_27 :
    IsValidStake ((4 : ℝ) / 27) ((29 : ℝ) / 108) ((5 : ℝ) / 36) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR4_27_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR4_27 w :=
  zpolyEval_pos_of_bernCert polyR4_27_bern hw

lemma polyD4_27_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD4_27 w :=
  zpolyEval_pos_of_bernCert polyD4_27_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 4/27` at
`(29/108, 5/36)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_4_27_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 27) w Q) :
    bellmanExcess w Q ((29 : ℝ) / 108) ((5 : ℝ) / 36) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR4_27 w / zpolyEval polyD4_27 w :=
  orbit4_27.excess_eq orbit4_27_graph orbit4_27_harmonic
    (ix := 11) (ip := 17) (im := 5) (by decide) (by decide) (by decide)
    orbit4_27_excess
    (by rw [show orbit4_27.a = 4 from rfl, show orbit4_27.b = 27 from rfl]; norm_num)
    (by rw [show orbit4_27.node 11 = 29 from rfl, show orbit4_27.M = 108 from rfl]; norm_num)
    (by rw [show orbit4_27.node 17 = 44 from rfl, show orbit4_27.M = 108 from rfl]; norm_num)
    (by rw [show orbit4_27.node 5 = 14 from rfl, show orbit4_27.M = 108 from rfl]; norm_num)
    hw (polyD4_27_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_4_27_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((4 : ℝ) / 27) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((29 : ℝ) / 108) ((5 : ℝ) / 36) =
      99114608549790 / 791468433896269129 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_4_27_eq_rat hw hQ, zpolyEval_quarter polyR4_27_quarter,
    zpolyEval_quarter polyD4_27_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `5/36` strictly beats bold play at `29/108`. -/
theorem bellmanExcess_4_27_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 27) w Q) :
    0 < bellmanExcess w Q ((29 : ℝ) / 108) ((5 : ℝ) / 36) := by
  rw [bellmanExcess_4_27_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR4_27_pos hw
  have hD_pos := polyD4_27_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (4/27) w` has strictly positive
one-step Bellman excess at `(29/108, 5/36)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_4_27_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((4 : ℝ) / 27) w) ((29 : ℝ) / 108) ((5 : ℝ) / 36) :=
  bellmanExcess_4_27_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 4/27` (used in `Sturm50`). -/
theorem witness_4_27 :
    ∃ x s : ℝ, x ∈ DyadicOver 27 ∧ s ∈ DyadicOver 27 ∧
      0 < s ∧ s < boldStake ((4 : ℝ) / 27) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 27) w) x s :=
  ⟨((29 : ℝ) / 108), ((5 : ℝ) / 36),
    ⟨2, 29, by push_cast; norm_num⟩,
    ⟨2, 15, by push_cast; norm_num⟩,
    by norm_num, stake_4_27_lt_boldStake, fun _ hw => boldValue_4_27_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 4/27` (used in `Sturm50`). -/
theorem valid_witness_4_27 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((4 : ℝ) / 27) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 27) w) x s :=
  ⟨((29 : ℝ) / 108), ⟨by norm_num, by norm_num⟩, ((5 : ℝ) / 36), isValidStake_4_27,
    fun _ hw => boldValue_4_27_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

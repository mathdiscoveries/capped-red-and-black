module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 12/49`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 2/7` and stake `s = 11/49` (bold stake `12/49`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 48 states `node i / 49`
(`49 = 2^0 · 49`). Each state's bold value is `poly i / D` with `D` of degree
48; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 39. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node12_49 : ℕ → ℕ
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

noncomputable def winIdx12_49 : ℕ → ℕ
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
  | 35 => 47
  | 36 => 49
  | 37 => 49
  | 38 => 49
  | 39 => 49
  | 40 => 49
  | 41 => 49
  | 42 => 49
  | 43 => 49
  | 44 => 49
  | 45 => 49
  | 46 => 49
  | 47 => 49
  | _ => 48

noncomputable def loseIdx12_49 : ℕ → ℕ
  | 0 => 48
  | 1 => 48
  | 2 => 48
  | 3 => 48
  | 4 => 48
  | 5 => 48
  | 6 => 48
  | 7 => 48
  | 8 => 48
  | 9 => 48
  | 10 => 48
  | 11 => 48
  | 12 => 0
  | 13 => 1
  | 14 => 2
  | 15 => 3
  | 16 => 4
  | 17 => 5
  | 18 => 6
  | 19 => 7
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
  | 30 => 18
  | 31 => 19
  | 32 => 20
  | 33 => 21
  | 34 => 22
  | 35 => 23
  | 36 => 24
  | 37 => 26
  | 38 => 28
  | 39 => 30
  | 40 => 32
  | 41 => 34
  | 42 => 36
  | 43 => 38
  | 44 => 40
  | 45 => 42
  | 46 => 44
  | 47 => 46
  | _ => 48

noncomputable def dist12_49 : ℕ → ℕ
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
  | 12 => 2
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
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 48) of every orbit value. -/
noncomputable def polyD12_49 : List ℤ := [.ofNat 1, .negSucc 14, .ofNat 117, .negSucc 618, .ofNat 2467, .negSucc 7813, .ofNat 20267, .negSucc 43713, .ofNat 78688, .negSucc 116907, .ofNat 137829, .negSucc 113180, .ofNat 22718, .ofNat 124468, .negSucc 278352, .ofNat 362002, .negSucc 312709, .ofNat 128881, .ofNat 112263, .negSucc 288712, .ofNat 305923, .negSucc 159491, .negSucc 60119, .ofNat 228854, .negSucc 273320, .ofNat 217667, .negSucc 163432, .ofNat 221984, .negSucc 444127, .ofNat 780900, .negSucc 1086901, .ofNat 1166604, .negSucc 859250, .ofNat 138363, .ofNat 830570, .negSucc 1735209, .ofNat 2266171, .negSucc 2282621, .ofNat 1874293, .negSucc 1278469, .ofNat 727734, .negSucc 344521, .ofNat 134363, .negSucc 42481, .ofNat 10625, .negSucc 2023, .ofNat 276, .negSucc 23, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 39). -/
noncomputable def polyR12_49 : List ℤ := [.ofNat 2, .negSucc 29, .ofNat 226, .negSucc 1128, .ofNat 4167, .negSucc 11986, .ofNat 27595, .negSucc 51186, .ofNat 75238, .negSucc 81786, .ofNat 47838, .ofNat 39043, .negSucc 162704, .ofNat 273810, .negSucc 310385, .ofNat 237432, .negSucc 80150, .negSucc 77986, .ofNat 140656, .negSucc 62620, .negSucc 112303, .ofNat 269119, .negSucc 285253, .ofNat 98797, .ofNat 258345, .negSucc 676236, .ofNat 1018505, .negSucc 1181997, .ofNat 1136532, .negSucc 928187, .ofNat 648019, .negSucc 385601, .ofNat 193797, .negSucc 81110, .ofNat 27721, .negSucc 7527, .ofNat 1561, .negSucc 231, .ofNat 22, .negSucc 0]

noncomputable def bernR12_49 : List ℕ := [1324204211, 58925290468, 1279387664696, 18061157219976, 186386045276256, 1498788912733984, 9775471216442304, 53149140513622656, 245697419074405376, 980146188046796288, 3412962954082791424, 10467026908577095680, 28475368629604417536, 69112241193015320576, 150339229874522701824, 294176924518972686336, 519289560365341147136, 828753384176706387968, 1197684959659396169728, 1568943769663827869696, 1863969178132767834112, 2008332429823385272320, 1961448663677780623360, 1734662820420019814400, 1386953215259896184832, 1000383145812267368448, 649057091948862504960, 377420059998009950208, 195795291711937183744, 90101531014263209984, 36518721800598716416, 12919839089015914496, 3944562006903750656, 1024019872377470976, 221620845049544704, 38906734344929280, 5322941948493824, 532438505750528, 34634616274944, 1099511627776]

noncomputable def bernD12_49 : List ℕ := [2711653969521, 130159390537008, 3074725758869680, 47635850794334848, 544215243543132944, 4887611694641346880, 35923819479318066112, 222123394961518828288, 1178712142220435222016, 5449684856069045332992, 22211436963009515447296, 80551028908905884831744, 261894697370018694656000, 768106998132295326973952, 2042527043329184685162496, 4945402023793675014602752, 10940870759516969301245952, 22181450395188498281267200, 41311175744409364869939200, 70818400364822846156832768, 111922862691768741348245504, 163277973481343611205320704, 220077635971853586098290688, 274244462283302042922385408, 316056374360579836167061504, 336889639769930442244882432, 332063108983950560924270592, 302522377944475559742406656, 254547731478586354252644352, 197604752765444304142336000, 141333438272557201221484544, 92974410601743762491179008, 56135315195983375282208768, 31028141435627047913259008, 15652912773013265843224576, 7180744937428364927434752, 2982536439790882701443072, 1115772074928739201318912, 373596878126820909645824, 111106447574698611965952, 29072186237541681201152, 6614058896960859930624, 1288552328799155388416, 210689737528390451200, 28123167677766172672, 2943278278347063296, 226516987507900416, 11399736556781568, 281474976710656]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly12_49_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 311, .ofNat 941, .negSucc 2089, .ofNat 3189, .negSucc 2004, .negSucc 5831, .ofNat 25199, .negSucc 56580, .ofNat 89313, .negSucc 97880, .ofNat 47436, .ofNat 89121, .negSucc 307932, .ofNat 557816, .negSucc 745817, .ofNat 772829, .negSucc 589803, .ofNat 243353, .ofNat 128669, .negSucc 367331, .ofNat 395697, .negSucc 285119, .ofNat 226287, .negSucc 406440, .ofNat 867051, .negSucc 1448701, .ofNat 1880586, .negSucc 1957983, .ofNat 1669415, .negSucc 1177406, .ofNat 688584, .negSucc 332782, .ofNat 131725, .negSucc 42062, .ofNat 10583, .negSucc 2021, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 311, .ofNat 941, .negSucc 2089, .ofNat 3189, .negSucc 2004, .negSucc 5831, .ofNat 25199, .negSucc 56580, .ofNat 89313, .negSucc 97880, .ofNat 47436, .ofNat 89121, .negSucc 307932, .ofNat 557816, .negSucc 745817, .ofNat 772829, .negSucc 589803, .ofNat 243353, .ofNat 128669, .negSucc 367331, .ofNat 395697, .negSucc 285119, .ofNat 226287, .negSucc 406440, .ofNat 867051, .negSucc 1448701, .ofNat 1880586, .negSucc 1957983, .ofNat 1669415, .negSucc 1177406, .ofNat 688584, .negSucc 332782, .ofNat 131725, .negSucc 42062, .ofNat 10583, .negSucc 2021, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 55, .ofNat 407, .negSucc 2002, .ofNat 7410, .negSucc 21722, .ofNat 51924, .negSucc 102509, .ofNat 166915, .negSucc 219206, .ofNat 215876, .negSucc 116320, .negSucc 82060, .ofNat 317091, .negSucc 474057, .ofNat 448867, .negSucc 232453, .negSucc 47201, .ofNat 178571, .negSucc 4138, .negSucc 446544, .ofNat 937142, .negSucc 1155111, .ofNat 911969, .negSucc 267636, .negSucc 515346, .ofNat 1149699, .negSucc 1492161, .ofNat 1579228, .negSucc 1528658, .ofNat 1418634, .negSucc 1252680, .ofNat 1013461, .negSucc 722486, .ofNat 440916, .negSucc 225593, .ofNat 95043, .negSucc 32322, .ofNat 8645, .negSucc 1749, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 311, .ofNat 941, .negSucc 2089, .ofNat 3189, .negSucc 2004, .negSucc 5831, .ofNat 25199, .negSucc 56580, .ofNat 89313, .negSucc 97880, .ofNat 47436, .ofNat 89121, .negSucc 307932, .ofNat 557816, .negSucc 745817, .ofNat 772829, .negSucc 589803, .ofNat 243353, .ofNat 128669, .negSucc 367331, .ofNat 395697, .negSucc 285119, .ofNat 226287, .negSucc 406440, .ofNat 867051, .negSucc 1448701, .ofNat 1880586, .negSucc 1957983, .ofNat 1669415, .negSucc 1177406, .ofNat 688584, .negSucc 332782, .ofNat 131725, .negSucc 42062, .ofNat 10583, .negSucc 2021, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 26, .ofNat 193, .negSucc 947, .ofNat 3550, .negSucc 10689, .ofNat 26696, .negSucc 56297, .ofNat 101235, .negSucc 155653, .ofNat 203625, .negSucc 222702, .ofNat 194205, .negSucc 115046, .ofNat 2775, .ofNat 111091, .negSucc 195837, .ofNat 234694, .negSucc 228535, .ofNat 191275, .negSucc 144591, .ofNat 115860, .negSucc 133282, .ofNat 212225, .negSucc 342294, .ofNat 496345, .negSucc 664798, .ofNat 881324, .negSucc 1196638, .ofNat 1605792, .negSucc 1998507, .ofNat 2201089, .negSucc 2092869, .ofNat 1697250, .negSucc 1165289, .ofNat 672679, .negSucc 323665, .ofNat 128251, .negSucc 41134, .ofNat 10414, .negSucc 2002, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 55, .ofNat 407, .negSucc 2002, .ofNat 7410, .negSucc 21722, .ofNat 51924, .negSucc 102509, .ofNat 166915, .negSucc 219206, .ofNat 215876, .negSucc 116320, .negSucc 82060, .ofNat 317091, .negSucc 474057, .ofNat 448867, .negSucc 232453, .negSucc 47201, .ofNat 178571, .negSucc 4138, .negSucc 446544, .ofNat 937142, .negSucc 1155111, .ofNat 911969, .negSucc 267636, .negSucc 515346, .ofNat 1149699, .negSucc 1492161, .ofNat 1579228, .negSucc 1528658, .ofNat 1418634, .negSucc 1252680, .ofNat 1013461, .negSucc 722486, .ofNat 440916, .negSucc 225593, .ofNat 95043, .negSucc 32322, .ofNat 8645, .negSucc 1749, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 89, .negSucc 412, .ofNat 1433, .negSucc 3887, .ofNat 8376, .negSucc 14085, .ofNat 16844, .negSucc 7729, .negSucc 25439, .ofNat 91792, .negSucc 186889, .ofNat 283486, .negSucc 333366, .ofNat 289006, .negSucc 141587, .negSucc 48299, .ofNat 162221, .negSucc 93336, .negSucc 158940, .ofNat 442760, .negSucc 517289, .ofNat 211531, .ofNat 426135, .negSucc 1116704, .ofNat 1518266, .negSucc 1462823, .ofNat 1074205, .negSucc 665968, .ofNat 504421, .negSucc 632048, .ofNat 879964, .negSucc 1028963, .ofNat 969014, .negSucc 740824, .ofNat 463587, .negSucc 237790, .ofNat 99404, .negSucc 33417, .ofNat 8833, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 311, .ofNat 941, .negSucc 2089, .ofNat 3189, .negSucc 2004, .negSucc 5831, .ofNat 25199, .negSucc 56580, .ofNat 89313, .negSucc 97880, .ofNat 47436, .ofNat 89121, .negSucc 307932, .ofNat 557816, .negSucc 745817, .ofNat 772829, .negSucc 589803, .ofNat 243353, .ofNat 128669, .negSucc 367331, .ofNat 395697, .negSucc 285119, .ofNat 226287, .negSucc 406440, .ofNat 867051, .negSucc 1448701, .ofNat 1880586, .negSucc 1957983, .ofNat 1669415, .negSucc 1177406, .ofNat 688584, .negSucc 332782, .ofNat 131725, .negSucc 42062, .ofNat 10583, .negSucc 2021, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 63, .negSucc 240, .ofNat 675, .negSucc 1417, .ofNat 2120, .negSucc 1528, .negSucc 2853, .ofNat 14239, .negSucc 34240, .ofNat 58733, .negSucc 73872, .ofNat 56578, .ofNat 16564, .negSucc 152689, .ofNat 326753, .negSucc 479254, .ofNat 535878, .negSucc 443127, .ofNat 199277, .ofNat 143191, .negSucc 511312, .ofNat 859628, .negSucc 1189479, .ofNat 1511647, .negSucc 1776663, .ofNat 1843477, .negSucc 1541903, .ofNat 804858, .ofNat 230410, .negSucc 1249164, .ofNat 1917170, .negSucc 2063484, .ofNat 1756058, .negSucc 1224831, .ofNat 707803, .negSucc 338648, .ofNat 133049, .negSucc 42272, .ofNat 10604, .negSucc 2022, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 26, .ofNat 193, .negSucc 947, .ofNat 3550, .negSucc 10689, .ofNat 26696, .negSucc 56297, .ofNat 101235, .negSucc 155653, .ofNat 203625, .negSucc 222702, .ofNat 194205, .negSucc 115046, .ofNat 2775, .ofNat 111091, .negSucc 195837, .ofNat 234694, .negSucc 228535, .ofNat 191275, .negSucc 144591, .ofNat 115860, .negSucc 133282, .ofNat 212225, .negSucc 342294, .ofNat 496345, .negSucc 664798, .ofNat 881324, .negSucc 1196638, .ofNat 1605792, .negSucc 1998507, .ofNat 2201089, .negSucc 2092869, .ofNat 1697250, .negSucc 1165289, .ofNat 672679, .negSucc 323665, .ofNat 128251, .negSucc 41134, .ofNat 10414, .negSucc 2002, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 41, .ofNat 307, .negSucc 1522, .ofNat 5682, .negSucc 16774, .ofNat 40237, .negSucc 79166, .ofNat 126732, .negSucc 158511, .ofNat 133563, .negSucc 12500, .negSucc 209817, .ofNat 476351, .negSucc 672599, .ofNat 678084, .negSucc 443648, .ofNat 41504, .ofNat 362192, .negSucc 612132, .ofNat 678175, .negSucc 683644, .ofNat 803329, .negSucc 1092705, .ofNat 1387971, .negSucc 1385630, .ofNat 871087, .ofNat 75461, .negSucc 1075212, .ofNat 1674233, .negSucc 1630547, .ofNat 1049150, .negSucc 279000, .negSucc 325473, .ofNat 593351, .negSucc 565708, .ofNat 393404, .negSucc 214163, .ofNat 92937, .negSucc 32042, .ofNat 8621, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 55, .ofNat 407, .negSucc 2002, .ofNat 7410, .negSucc 21722, .ofNat 51924, .negSucc 102509, .ofNat 166915, .negSucc 219206, .ofNat 215876, .negSucc 116320, .negSucc 82060, .ofNat 317091, .negSucc 474057, .ofNat 448867, .negSucc 232453, .negSucc 47201, .ofNat 178571, .negSucc 4138, .negSucc 446544, .ofNat 937142, .negSucc 1155111, .ofNat 911969, .negSucc 267636, .negSucc 515346, .ofNat 1149699, .negSucc 1492161, .ofNat 1579228, .negSucc 1528658, .ofNat 1418634, .negSucc 1252680, .ofNat 1013461, .negSucc 722486, .ofNat 440916, .negSucc 225593, .ofNat 95043, .negSucc 32322, .ofNat 8645, .negSucc 1749, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 89, .negSucc 414, .ofNat 1460, .negSucc 4077, .ofNat 9292, .negSucc 17460, .ofNat 26909, .negSucc 32838, .ofNat 27896, .negSucc 5214, .negSucc 36857, .ofNat 90846, .negSucc 139582, .ofNat 159849, .negSucc 128713, .ofNat 30160, .ofNat 139185, .negSucc 364084, .ofNat 603871, .negSucc 790016, .ofNat 840134, .negSucc 695757, .ofNat 369332, .ofNat 37373, .negSucc 375510, .ofNat 540562, .negSucc 551828, .ofNat 551371, .negSucc 705453, .ofNat 1070581, .negSucc 1529153, .ofNat 1857426, .negSucc 1879880, .ofNat 1585433, .negSucc 1115991, .ofNat 654740, .negSucc 318422, .ofNat 127070, .negSucc 40942, .ofNat 10394, .negSucc 2001, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 89, .negSucc 412, .ofNat 1433, .negSucc 3887, .ofNat 8376, .negSucc 14085, .ofNat 16844, .negSucc 7729, .negSucc 25439, .ofNat 91792, .negSucc 186889, .ofNat 283486, .negSucc 333366, .ofNat 289006, .negSucc 141587, .negSucc 48299, .ofNat 162221, .negSucc 93336, .negSucc 158940, .ofNat 442760, .negSucc 517289, .ofNat 211531, .ofNat 426135, .negSucc 1116704, .ofNat 1518266, .negSucc 1462823, .ofNat 1074205, .negSucc 665968, .ofNat 504421, .negSucc 632048, .ofNat 879964, .negSucc 1028963, .ofNat 969014, .negSucc 740824, .ofNat 463587, .negSucc 237790, .ofNat 99404, .negSucc 33417, .ofNat 8833, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 90, .negSucc 424, .ofNat 1504, .negSucc 4155, .ofNat 9082, .negSucc 15445, .ofNat 18977, .negSucc 11743, .negSucc 13314, .ofNat 52673, .negSucc 83393, .ofNat 66527, .ofNat 30298, .negSucc 199812, .ofNat 376807, .negSucc 459769, .ofNat 373410, .negSucc 136507, .negSucc 120725, .ofNat 223557, .negSucc 75355, .negSucc 249732, .ofNat 523385, .negSucc 491045, .ofNat 29327, .ofNat 770656, .negSucc 1648617, .ofNat 2322143, .negSucc 2638053, .ofNat 2621594, .negSucc 2398452, .ofNat 2076700, .negSucc 1698678, .ofNat 1280042, .negSucc 860261, .ofNat 501070, .negSucc 247197, .ofNat 101224, .negSucc 33672, .ofNat 8856, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 311, .ofNat 941, .negSucc 2089, .ofNat 3189, .negSucc 2004, .negSucc 5831, .ofNat 25199, .negSucc 56580, .ofNat 89313, .negSucc 97880, .ofNat 47436, .ofNat 89121, .negSucc 307932, .ofNat 557816, .negSucc 745817, .ofNat 772829, .negSucc 589803, .ofNat 243353, .ofNat 128669, .negSucc 367331, .ofNat 395697, .negSucc 285119, .ofNat 226287, .negSucc 406440, .ofNat 867051, .negSucc 1448701, .ofNat 1880586, .negSucc 1957983, .ofNat 1669415, .negSucc 1177406, .ofNat 688584, .negSucc 332782, .ofNat 131725, .negSucc 42062, .ofNat 10583, .negSucc 2021, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 77, .negSucc 341, .ofNat 1173, .negSucc 3302, .ofNat 7953, .negSucc 16834, .ofNat 31885, .negSucc 54483, .ofNat 84043, .negSucc 116356, .ofNat 142854, .negSucc 151825, .ofNat 131564, .negSucc 74119, .negSucc 21167, .ofNat 144125, .negSucc 270773, .ofNat 364704, .negSucc 387563, .ofNat 318668, .negSucc 174277, .ofNat 9437, .ofNat 110265, .negSucc 154973, .ofNat 152903, .negSucc 152045, .ofNat 143641, .negSucc 29143, .negSucc 309432, .ofNat 879998, .negSucc 1515641, .ofNat 1955168, .negSucc 2013898, .ofNat 1700974, .negSucc 1191092, .ofNat 693103, .negSucc 333885, .ofNat 131913, .negSucc 42082, .ofNat 10584, .negSucc 2021, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 63, .negSucc 240, .ofNat 675, .negSucc 1417, .ofNat 2120, .negSucc 1528, .negSucc 2853, .ofNat 14239, .negSucc 34240, .ofNat 58733, .negSucc 73872, .ofNat 56578, .ofNat 16564, .negSucc 152689, .ofNat 326753, .negSucc 479254, .ofNat 535878, .negSucc 443127, .ofNat 199277, .ofNat 143191, .negSucc 511312, .ofNat 859628, .negSucc 1189479, .ofNat 1511647, .negSucc 1776663, .ofNat 1843477, .negSucc 1541903, .ofNat 804858, .ofNat 230410, .negSucc 1249164, .ofNat 1917170, .negSucc 2063484, .ofNat 1756058, .negSucc 1224831, .ofNat 707803, .negSucc 338648, .ofNat 133049, .negSucc 42272, .ofNat 10604, .negSucc 2022, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 26, .ofNat 191, .negSucc 918, .ofNat 3335, .negSucc 9616, .ofNat 22677, .negSucc 44342, .ofNat 72059, .negSucc 96162, .ofNat 101576, .negSucc 76272, .ofNat 22937, .ofNat 36374, .negSucc 71504, .ofNat 67161, .negSucc 37006, .ofNat 8477, .ofNat 16255, .negSucc 85095, .ofNat 266462, .negSucc 569268, .ofNat 875564, .negSucc 965013, .ofNat 650265, .ofNat 62450, .negSucc 928605, .ofNat 1603867, .negSucc 1870246, .ofNat 1763255, .negSucc 1501854, .ofNat 1301724, .negSucc 1235491, .ofNat 1230469, .negSucc 1168160, .ofNat 987370, .negSucc 717961, .ofNat 441116, .negSucc 225968, .ofNat 95153, .negSucc 32338, .ofNat 8646, .negSucc 1749, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 26, .ofNat 193, .negSucc 947, .ofNat 3550, .negSucc 10689, .ofNat 26696, .negSucc 56297, .ofNat 101235, .negSucc 155653, .ofNat 203625, .negSucc 222702, .ofNat 194205, .negSucc 115046, .ofNat 2775, .ofNat 111091, .negSucc 195837, .ofNat 234694, .negSucc 228535, .ofNat 191275, .negSucc 144591, .ofNat 115860, .negSucc 133282, .ofNat 212225, .negSucc 342294, .ofNat 496345, .negSucc 664798, .ofNat 881324, .negSucc 1196638, .ofNat 1605792, .negSucc 1998507, .ofNat 2201089, .negSucc 2092869, .ofNat 1697250, .negSucc 1165289, .ofNat 672679, .negSucc 323665, .ofNat 128251, .negSucc 41134, .ofNat 10414, .negSucc 2002, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 25, .ofNat 178, .negSucc 830, .ofNat 2928, .negSucc 8187, .ofNat 18666, .negSucc 35103, .ofNat 54407, .negSucc 68218, .ofNat 65385, .negSucc 38930, .negSucc 6653, .ofNat 55455, .negSucc 91747, .ofNat 117191, .negSucc 158072, .ofNat 249223, .negSucc 398443, .ofNat 556962, .negSucc 626559, .ofNat 510328, .negSucc 175085, .negSucc 324489, .ofNat 881978, .negSucc 1401975, .ofNat 1827712, .negSucc 2107863, .ofNat 2148734, .negSucc 1828570, .ofNat 1094824, .negSucc 67907, .negSucc 960186, .ofNat 1664403, .negSucc 1867455, .ofNat 1623145, .negSucc 1147464, .ofNat 670030, .negSucc 323601, .ofNat 128318, .negSucc 41148, .ofNat 10415, .negSucc 2002, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 41, .ofNat 307, .negSucc 1522, .ofNat 5682, .negSucc 16774, .ofNat 40237, .negSucc 79166, .ofNat 126732, .negSucc 158511, .ofNat 133563, .negSucc 12500, .negSucc 209817, .ofNat 476351, .negSucc 672599, .ofNat 678084, .negSucc 443648, .ofNat 41504, .ofNat 362192, .negSucc 612132, .ofNat 678175, .negSucc 683644, .ofNat 803329, .negSucc 1092705, .ofNat 1387971, .negSucc 1385630, .ofNat 871087, .ofNat 75461, .negSucc 1075212, .ofNat 1674233, .negSucc 1630547, .ofNat 1049150, .negSucc 279000, .negSucc 325473, .ofNat 593351, .negSucc 565708, .ofNat 393404, .negSucc 214163, .ofNat 92937, .negSucc 32042, .ofNat 8621, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 39, .ofNat 276, .negSucc 1280, .ofNat 4430, .negSucc 12001, .ofNat 26116, .negSucc 45954, .ofNat 64535, .negSucc 68749, .ofNat 46623, .negSucc 705, .negSucc 41931, .ofNat 37021, .ofNat 46677, .negSucc 188576, .ofNat 300554, .negSucc 260918, .negSucc 8832, .ofNat 473289, .negSucc 978735, .ofNat 1333196, .negSucc 1417340, .ofNat 1236607, .negSucc 870394, .ofNat 371565, .ofNat 274800, .negSucc 1077842, .ofNat 1921013, .negSucc 2534874, .ofNat 2631811, .negSucc 2113712, .ofNat 1173898, .negSucc 193949, .negSucc 485488, .ofNat 738928, .negSucc 661108, .ofNat 441635, .negSucc 233180, .ofNat 98712, .negSucc 33351, .ofNat 8830, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 55, .ofNat 407, .negSucc 2002, .ofNat 7410, .negSucc 21722, .ofNat 51924, .negSucc 102509, .ofNat 166915, .negSucc 219206, .ofNat 215876, .negSucc 116320, .negSucc 82060, .ofNat 317091, .negSucc 474057, .ofNat 448867, .negSucc 232453, .negSucc 47201, .ofNat 178571, .negSucc 4138, .negSucc 446544, .ofNat 937142, .negSucc 1155111, .ofNat 911969, .negSucc 267636, .negSucc 515346, .ofNat 1149699, .negSucc 1492161, .ofNat 1579228, .negSucc 1528658, .ofNat 1418634, .negSucc 1252680, .ofNat 1013461, .negSucc 722486, .ofNat 440916, .negSucc 225593, .ofNat 95043, .negSucc 32322, .ofNat 8645, .negSucc 1749, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 89, .negSucc 414, .ofNat 1459, .negSucc 4064, .ofNat 9205, .negSucc 17073, .ofNat 25656, .negSucc 29807, .ofNat 22617, .negSucc 20, .negSucc 33030, .ofNat 59815, .negSucc 57802, .ofNat 13955, .ofNat 58480, .negSucc 115156, .ofNat 97500, .ofNat 32969, .negSucc 261877, .ofNat 513617, .negSucc 678512, .ofNat 666875, .negSucc 463824, .ofNat 152057, .ofNat 120490, .negSucc 222466, .ofNat 128988, .ofNat 39964, .negSucc 72725, .negSucc 202910, .ofNat 786599, .negSucc 1471861, .ofNat 1958689, .negSucc 2041965, .ofNat 1730830, .negSucc 1211250, .ofNat 702944, .negSucc 337437, .ofNat 132845, .negSucc 42251, .ofNat 10603, .negSucc 2022, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 89, .negSucc 413, .ofNat 1446, .negSucc 3974, .ofNat 8763, .negSucc 15338, .ofNat 19875, .negSucc 13008, .negSucc 20245, .ofNat 95619, .negSucc 217920, .ofNat 365266, .negSucc 479260, .ofNat 476200, .negSucc 286904, .negSucc 89984, .ofNat 559275, .negSucc 959085, .ofNat 1144693, .negSucc 1075886, .ofNat 845343, .negSucc 621625, .ofNat 540819, .negSucc 620703, .ofNat 755237, .negSucc 782006, .ofNat 562798, .negSucc 33240, .negSucc 769070, .ofNat 1683704, .negSucc 2449323, .ofNat 2809606, .negSucc 2658384, .ofNat 2105997, .negSucc 1402403, .ofNat 783576, .negSucc 365103, .ofNat 140370, .negSucc 43812, .ofNat 10835, .negSucc 2044, .ofNat 277, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 12, .ofNat 90, .negSucc 428, .ofNat 1564, .negSucc 4618, .ofNat 11492, .negSucc 24858, .ofNat 48110, .negSucc 85390, .ofNat 141119, .negSucc 216751, .ofNat 302728, .negSucc 368555, .ofNat 362495, .negSucc 234072, .negSucc 22344, .ofNat 331379, .negSucc 549514, .ofNat 544813, .negSucc 305977, .negSucc 2215, .ofNat 107354, .ofNat 192673, .negSucc 860301, .ofNat 1601208, .negSucc 2037753, .ofNat 1950262, .negSucc 1400907, .ofNat 657097, .ofNat 3807, .negSucc 449795, .ofNat 709434, .negSucc 870592, .ofNat 972636, .negSucc 986099, .ofNat 875686, .negSucc 662332, .ofNat 419312, .negSucc 219412, .ofNat 93693, .negSucc 32111, .ofNat 8624, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 74, .negSucc 298, .ofNat 854, .negSucc 1702, .ofNat 1936, .ofNat 1026, .negSucc 11110, .ofNat 30393, .negSucc 52753, .ofNat 58282, .negSucc 16100, .negSucc 98457, .ofNat 276315, .negSucc 453249, .ofNat 516131, .negSucc 348763, .negSucc 92919, .ofNat 713830, .negSucc 1275293, .ofNat 1491302, .negSucc 1200488, .ofNat 510381, .ofNat 210881, .negSucc 536741, .ofNat 274376, .ofNat 355644, .negSucc 815973, .ofNat 607094, .ofNat 357769, .negSucc 1659872, .ofNat 2661163, .negSucc 2938814, .ofNat 2514039, .negSucc 1734265, .ofNat 979304, .negSucc 453924, .ofNat 171766, .negSucc 52369, .ofNat 12581, .negSucc 2296, .ofNat 300, .negSucc 24, .ofNat 1]
noncomputable def poly12_49_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 11, .ofNat 75, .negSucc 312, .ofNat 953, .negSucc 2161, .ofNat 3455, .negSucc 2594, .negSucc 5500, .ofNat 28510, .negSucc 73489, .ofNat 140532, .negSucc 216424, .ofNat 274502, .negSucc 285343, .ofNat 235132, .negSucc 138989, .ofNat 35809, .ofNat 36155, .negSucc 65827, .ofNat 75666, .negSucc 101142, .ofNat 161589, .negSucc 251014, .ofNat 359408, .negSucc 500481, .ofNat 707423, .negSucc 990685, .ofNat 1304785, .negSucc 1575266, .ofNat 1768530, .negSucc 1922432, .ofNat 2088658, .negSucc 2244428, .ofNat 2280060, .negSucc 2089145, .ofNat 1671447, .negSucc 1144865, .ofNat 662459, .negSucc 320003, .ofNat 127303, .negSucc 40964, .ofNat 10395, .negSucc 2001, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 10, .ofNat 59, .negSucc 180, .ofNat 212, .ofNat 992, .negSucc 7292, .ofNat 27604, .negSucc 76500, .ofNat 168673, .negSucc 303665, .ofNat 444855, .negSucc 508955, .ofNat 388775, .negSucc 17695, .negSucc 551841, .ofNat 1117902, .negSucc 1402179, .ofNat 1217199, .negSucc 628379, .negSucc 26495, .ofNat 325901, .negSucc 68906, .negSucc 524058, .ofNat 902774, .negSucc 555433, .negSucc 597057, .ofNat 2091187, .negSucc 3206949, .ofNat 3446719, .negSucc 2840979, .ofNat 1858722, .negSucc 1030122, .ofNat 607830, .negSucc 510083, .ofNat 511116, .negSucc 455599, .ofNat 327861, .negSucc 187587, .ofNat 85093, .negSucc 30363, .ofNat 8372, .negSucc 1725, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 205, .negSucc 1020, .ofNat 3837, .negSucc 11462, .ofNat 27998, .negSucc 56606, .ofNat 94521, .negSucc 127092, .ofNat 126150, .negSucc 58562, .negSucc 94294, .ofNat 315056, .negSucc 541880, .ofNat 684014, .negSucc 659379, .ofNat 439071, .negSucc 77032, .negSucc 295616, .ofNat 522020, .negSucc 503664, .ofNat 273863, .negSucc 4963, .negSucc 78555, .negSucc 152153, .ofNat 614234, .negSucc 1031103, .ofNat 1110843, .negSucc 773773, .ofNat 238319, .ofNat 131334, .negSucc 99021, .negSucc 281543, .ofNat 740767, .negSucc 1010607, .ofNat 991877, .negSucc 763295, .ofNat 475409, .negSucc 242041, .ofNat 100483, .negSucc 33604, .ofNat 8853, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 27, .ofNat 206, .negSucc 1034, .ofNat 3937, .negSucc 11942, .ofNat 29727, .negSucc 61576, .ofNat 106429, .negSucc 151826, .ofNat 172594, .negSucc 140922, .ofNat 48311, .ofNat 72147, .negSucc 142541, .ofNat 69406, .ofNat 201216, .negSucc 631054, .ofNat 1075098, .negSucc 1327371, .ofNat 1218041, .negSucc 717296, .negSucc 18598, .ofNat 708226, .negSucc 1105323, .ofNat 1177162, .negSucc 1176205, .ofNat 1514052, .negSucc 2470130, .ofNat 3921545, .negSucc 5327795, .ofNat 6039659, .negSucc 5720268, .ofNat 4544072, .negSucc 3031280, .ofNat 1694046, .negSucc 788173, .ofNat 302039, .negSucc 93780, .ofNat 23019, .negSucc 4300, .ofNat 575, .negSucc 48, .ofNat 2]
noncomputable def poly12_49_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 26, .ofNat 190, .negSucc 904, .ofNat 3232, .negSucc 9103, .ofNat 20759, .negSucc 38641, .ofNat 58056, .negSucc 66893, .ofNat 48292, .ofNat 9549, .negSucc 99627, .ofNat 188061, .negSucc 222198, .ofNat 157205, .ofNat 11181, .negSucc 230219, .ofNat 407564, .negSucc 458170, .ofNat 352446, .negSucc 132076, .negSucc 118999, .ofNat 330014, .negSucc 488962, .ofNat 647132, .negSucc 873414, .ofNat 1180447, .negSucc 1471406, .ofNat 1556810, .negSucc 1251937, .ofNat 506540, .ofNat 519388, .negSucc 1501931, .ofNat 2113199, .negSucc 2196397, .ofNat 1833425, .negSucc 1262604, .ofNat 722850, .negSucc 343379, .ofNat 134173, .negSucc 42461, .ofNat 10624, .negSucc 2023, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 43, .ofNat 336, .negSucc 1742, .ofNat 6823, .negSucc 21272, .ofNat 54477, .negSucc 116552, .ofNat 209726, .negSucc 316044, .ofNat 390452, .negSucc 371779, .ofNat 216510, .ofNat 59443, .negSucc 363347, .ofNat 560262, .negSucc 551964, .ofNat 348433, .negSucc 68339, .negSucc 148902, .ofNat 258364, .negSucc 347777, .ofNat 542877, .negSucc 843562, .ofNat 1042463, .negSucc 831110, .ofNat 32447, .ofNat 1236605, .negSucc 2621335, .ofNat 3752196, .negSucc 4432978, .ofNat 4653450, .negSucc 4478597, .ofNat 3968485, .negSucc 3196768, .ofNat 2296831, .negSucc 1444564, .ofNat 782181, .negSucc 358979, .ofNat 137343, .negSucc 42927, .ofNat 10668, .negSucc 2025, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 42, .ofNat 321, .negSucc 1629, .ofNat 6260, .negSucc 19206, .ofNat 48573, .negSucc 102966, .ofNat 183939, .negSucc 274648, .ofNat 331867, .negSucc 292780, .ofNat 104132, .ofNat 234338, .negSucc 639491, .ofNat 960374, .negSucc 1050129, .ofNat 860814, .negSucc 493985, .ofNat 152601, .negSucc 4410, .ofNat 42888, .negSucc 55520, .negSucc 250366, .ofNat 1025640, .negSucc 2109111, .ofNat 3048402, .negSucc 3334560, .ofNat 2716639, .negSucc 1384200, .negSucc 117634, .ofNat 1191068, .negSucc 1505799, .ofNat 1134201, .negSucc 439015, .negSucc 179896, .ofNat 497951, .negSucc 517477, .ofNat 374387, .negSucc 208388, .ofNat 91628, .negSucc 31833, .ofNat 8600, .negSucc 1747, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 59, .ofNat 467, .negSucc 2465, .ofNat 9820, .negSucc 31135, .ofNat 81057, .negSucc 176156, .ofNat 321349, .negSucc 488631, .ofNat 601998, .negSucc 551403, .ofNat 250136, .ofNat 282831, .negSucc 873209, .ofNat 1240016, .negSucc 1155378, .ofNat 634119, .negSucc 6680, .negSucc 229911, .negSucc 263834, .ofNat 1379548, .negSucc 2538798, .ofNat 3004223, .negSucc 2334717, .ofNat 664259, .ofNat 1397409, .negSucc 3157207, .ofNat 4221089, .negSucc 4600048, .ofNat 4526521, .negSucc 4199973, .ofNat 3684776, .negSucc 2988628, .ofNat 2176864, .negSucc 1388996, .ofNat 761553, .negSucc 352959, .ofNat 136011, .negSucc 42717, .ofNat 10647, .negSucc 2024, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s36 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 103, .negSucc 516, .ofNat 1963, .negSucc 5939, .ofNat 14743, .negSucc 30443, .ofNat 52409, .negSucc 74177, .ofNat 82365, .negSucc 60755, .ofNat 80, .ofNat 91458, .negSucc 185506, .ofNat 244384, .negSucc 240951, .ofNat 173406, .negSucc 61373, .negSucc 76055, .ofNat 241392, .negSucc 454338, .ofNat 715375, .negSucc 963275, .ofNat 1072067, .negSucc 913032, .ofNat 452449, .ofNat 190417, .negSucc 787084, .ofNat 1132355, .negSucc 1175925, .ofNat 1053914, .negSucc 989435, .ofNat 1127873, .negSucc 1427890, .ofNat 1695341, .negSucc 1734483, .ofNat 1490174, .negSucc 1067787, .ofNat 635725, .negSucc 312647, .ofNat 125761, .negSucc 40733, .ofNat 10373, .negSucc 2000, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s37 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 103, .negSucc 515, .ofNat 1948, .negSucc 5820, .ofNat 14084, .negSucc 27602, .ofNat 42337, .negSucc 43938, .ofNat 4328, .ofNat 113329, .negSucc 335152, .ofNat 643948, .negSucc 949636, .ofNat 1093053, .negSucc 909277, .ofNat 340609, .ofNat 465987, .negSucc 1169606, .ofNat 1400251, .negSucc 1010282, .ofNat 243642, .ofNat 338424, .negSucc 188001, .negSucc 835307, .ofNat 2298077, .negSucc 3416977, .ofNat 3543888, .negSucc 2570269, .ofNat 971103, .ofNat 513314, .negSucc 1312853, .ofNat 1297593, .negSucc 749456, .ofNat 108019, .ofNat 307435, .negSucc 420835, .ofNat 336274, .negSucc 196824, .ofNat 89009, .negSucc 31415, .ofNat 8558, .negSucc 1745, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 13, .ofNat 104, .negSucc 531, .ofNat 2079, .negSucc 6547, .ofNat 17152, .negSucc 38096, .ofNat 72638, .negSucc 119813, .ofNat 171840, .negSucc 215180, .ofNat 236740, .negSucc 232488, .ofNat 212574, .negSucc 197843, .ofNat 207766, .negSucc 245240, .ofNat 287062, .negSucc 288366, .ofNat 203940, .negSucc 17997, .negSucc 236928, .ofNat 491586, .negSucc 685924, .ofNat 828090, .negSucc 1023322, .ofNat 1429889, .negSucc 2142236, .ofNat 3076371, .negSucc 3966953, .ofNat 4510401, .negSucc 4550213, .ofNat 4149454, .negSucc 3502516, .ofNat 2789279, .negSucc 2103034, .ofNat 1477971, .negSucc 942019, .ofNat 528855, .negSucc 254728, .ofNat 102785, .negSucc 33904, .ofNat 8878, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s39 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 12, .ofNat 87, .negSucc 385, .ofNat 1241, .negSucc 2955, .ofNat 4967, .negSucc 4252, .negSucc 5916, .ofNat 34220, .negSucc 83784, .ofNat 140062, .negSucc 161994, .ofNat 88736, .ofNat 130998, .negSucc 494934, .ofNat 913185, .negSucc 1214512, .ofNat 1210714, .negSucc 804816, .ofNat 87339, .ofNat 658145, .negSucc 1085804, .ofNat 1006382, .negSucc 552147, .ofNat 144075, .negSucc 237030, .ofNat 988372, .negSucc 2089465, .ofNat 2922847, .negSucc 2971518, .ofNat 2178697, .negSucc 966235, .negSucc 91992, .ofNat 648048, .negSucc 712898, .ofNat 514796, .negSucc 280136, .ofNat 119120, .negSucc 39764, .ofNat 10283, .negSucc 1996, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 12, .ofNat 88, .negSucc 401, .ofNat 1372, .negSucc 3676, .ofNat 7931, .negSucc 13850, .ofNat 19287, .negSucc 20209, .ofNat 12879, .ofNat 2005, .negSucc 16024, .ofNat 15291, .ofNat 9336, .negSucc 48257, .ofNat 66694, .negSucc 17142, .negSucc 129137, .ofNat 349071, .negSucc 559811, .ofNat 651125, .negSucc 544642, .ofNat 241931, .ofNat 175693, .negSucc 601309, .ofNat 972662, .negSucc 1298562, .ofNat 1609734, .negSucc 1870953, .ofNat 1941315, .negSucc 1642143, .ofNat 899227, .ofNat 151211, .negSucc 1190749, .ofNat 1879921, .negSucc 2043425, .ofNat 1747201, .negSucc 1221736, .ofNat 706985, .negSucc 338495, .ofNat 133031, .negSucc 42271, .ofNat 10604, .negSucc 2022, .ofNat 276, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s41 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 11, .ofNat 71, .negSucc 254, .ofNat 516, .ofNat 76, .negSucc 5199, .ofNat 24066, .negSucc 72851, .ofNat 169998, .negSucc 320758, .ofNat 493335, .negSucc 601929, .ofNat 521381, .negSucc 148146, .negSucc 511827, .ofNat 1287156, .negSucc 1881622, .ofNat 2023207, .negSucc 1643512, .ofNat 952510, .negSucc 316503, .negSucc 12820, .ofNat 130445, .negSucc 468166, .ofNat 1493674, .negSucc 3298184, .ofNat 5379498, .negSucc 6827090, .ofNat 6832100, .negSucc 5187741, .ofNat 2433170, .ofNat 449452, .negSucc 2558504, .ofNat 3470571, .negSucc 3308426, .ofNat 2525290, .negSucc 1604773, .ofNat 858864, .negSucc 386604, .ofNat 144958, .negSucc 44504, .ofNat 10901, .negSucc 2047, .ofNat 277, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s42 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 29, .ofNat 234, .negSucc 1238, .ofNat 4947, .negSucc 15716, .ofNat 40950, .negSucc 88900, .ofNat 161541, .negSucc 243494, .ofNat 294372, .negSucc 256301, .ofNat 83554, .ofNat 215846, .negSucc 555317, .ofNat 791893, .negSucc 798045, .ofNat 543239, .negSucc 122516, .negSucc 303394, .ofNat 623371, .negSucc 855222, .ofNat 1109594, .negSucc 1449796, .ofNat 1762022, .negSucc 1767432, .ofNat 1202049, .negSucc 40047, .negSucc 1421629, .ofNat 2700340, .negSucc 3395182, .ofNat 3396444, .negSucc 2902600, .ofNat 2255672, .negSucc 1725193, .ofNat 1388022, .negSucc 1163653, .ofNat 942036, .negSucc 683668, .ofNat 425043, .negSucc 220638, .ofNat 93887, .negSucc 32131, .ofNat 8625, .negSucc 1748, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s43 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 29, .ofNat 235, .negSucc 1254, .ofNat 5078, .negSucc 16440, .ofNat 43967, .negSucc 98962, .ofNat 189423, .negSucc 309359, .ofNat 429483, .negSucc 500201, .ofNat 474639, .negSucc 344760, .ofNat 166710, .negSucc 48415, .ofNat 92900, .negSucc 324125, .ofNat 644566, .negSucc 864141, .ofNat 798230, .negSucc 381429, .negSucc 279050, .ofNat 957369, .negSucc 1450831, .ofNat 1731682, .negSucc 2014845, .ofNat 2675196, .negSucc 4016253, .ofNat 5999508, .negSucc 8130226, .ofNat 9643959, .negSucc 9919865, .ofNat 8838031, .negSucc 6821400, .ofNat 4556586, .negSucc 2626142, .ofNat 1298384, .negSucc 545697, .ofNat 192405, .negSucc 55849, .ofNat 12992, .negSucc 2326, .ofNat 301, .negSucc 24, .ofNat 1]
noncomputable def poly12_49_s44 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 28, .ofNat 218, .negSucc 1108, .ofNat 4241, .negSucc 12862, .ofNat 31875, .negSucc 65495, .ofNat 111826, .negSucc 156404, .ofNat 170918, .negSucc 124054, .ofNat 4688, .ofNat 155784, .negSucc 284307, .ofNat 304408, .negSucc 197757, .ofNat 45044, .ofNat 268, .ofNat 189496, .negSucc 602959, .ofNat 1051445, .negSucc 1255887, .ofNat 1015428, .negSucc 339558, .negSucc 559335, .ofNat 1410539, .negSucc 2049240, .ofNat 2464169, .negSucc 2699787, .ofNat 2725367, .negSucc 2416854, .ofNat 1682120, .negSucc 609652, .negSucc 511390, .ofNat 1335461, .negSucc 1657175, .ofNat 1508005, .negSucc 1094644, .ofNat 650252, .negSucc 317746, .ofNat 127005, .negSucc 40939, .ofNat 10394, .negSucc 2001, .ofNat 275, .negSucc 23, .ofNat 1]
noncomputable def poly12_49_s45 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 46, .ofNat 381, .negSucc 2091, .ofNat 8653, .negSucc 28477, .ofNat 76934, .negSucc 173564, .ofNat 329130, .negSucc 521943, .ofNat 675696, .negSucc 663854, .ofNat 362574, .ofNat 256760, .negSucc 1049516, .ofNat 1709213, .negSucc 1902648, .ofNat 1470166, .negSucc 553492, .negSucc 469590, .ofNat 1232689, .negSucc 1638085, .ofNat 1904697, .negSucc 2330536, .ofNat 2938498, .negSucc 3311787, .ofNat 2806049, .negSucc 1020112, .negSucc 1825709, .ofNat 4902870, .negSucc 7182424, .ofNat 7958231, .negSucc 7158295, .ofNat 5296636, .negSucc 3150295, .ofNat 1378006, .negSucc 285504, .negSucc 176931, .ofNat 248588, .negSucc 169757, .ofNat 82052, .negSucc 29995, .ofNat 8344, .negSucc 1724, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s46 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 45, .ofNat 364, .negSucc 1945, .ofNat 7817, .negSucc 24917, .ofNat 65005, .negSucc 141084, .ofNat 256010, .negSucc 385138, .ofNat 465152, .negSucc 408153, .ofNat 151461, .ofNat 275564, .negSucc 718444, .ofNat 950718, .negSucc 814875, .ofNat 371683, .ofNat 67487, .negSucc 99484, .negSucc 486532, .ofNat 1494913, .negSucc 2367452, .ofNat 2500170, .negSucc 1628307, .negSucc 2109, .ofNat 1806442, .negSucc 3237795, .ofNat 4069282, .negSucc 4383056, .ofNat 4338253, .negSucc 3975617, .ofNat 3239724, .negSucc 2153409, .ofNat 928832, .ofNat 111642, .negSucc 726465, .ofNat 882559, .negSucc 728356, .ofNat 466427, .negSucc 240264, .ofNat 100230, .negSucc 33581, .ofNat 8852, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly12_49_s47 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 63, .ofNat 527, .negSucc 2928, .ofNat 12230, .negSucc 40548, .ofNat 110190, .negSucc 249803, .ofNat 475783, .negSucc 758056, .ofNat 988120, .negSucc 986486, .ofNat 582333, .ofNat 248571, .negSucc 1272361, .ofNat 2031165, .negSucc 2078303, .ofNat 1315440, .negSucc 191932, .negSucc 455684, .negSucc 81124, .ofNat 1821954, .negSucc 3922485, .ofNat 5096477, .negSucc 4401798, .ofNat 1843865, .ofNat 1645119, .negSucc 4822253, .ofNat 6862950, .negSucc 7671438, .ofNat 7634408, .negSucc 7147266, .ofNat 6356091, .negSucc 5254770, .ofNat 3912812, .negSucc 2552399, .ofNat 1428063, .negSucc 673596, .ofNat 263377, .negSucc 83685, .ofNat 21042, .negSucc 4026, .ofNat 551, .negSucc 47, .ofNat 2]

noncomputable def poly12_49 : ℕ → List ℤ
  | 0 => poly12_49_s0
  | 1 => poly12_49_s1
  | 2 => poly12_49_s2
  | 3 => poly12_49_s3
  | 4 => poly12_49_s4
  | 5 => poly12_49_s5
  | 6 => poly12_49_s6
  | 7 => poly12_49_s7
  | 8 => poly12_49_s8
  | 9 => poly12_49_s9
  | 10 => poly12_49_s10
  | 11 => poly12_49_s11
  | 12 => poly12_49_s12
  | 13 => poly12_49_s13
  | 14 => poly12_49_s14
  | 15 => poly12_49_s15
  | 16 => poly12_49_s16
  | 17 => poly12_49_s17
  | 18 => poly12_49_s18
  | 19 => poly12_49_s19
  | 20 => poly12_49_s20
  | 21 => poly12_49_s21
  | 22 => poly12_49_s22
  | 23 => poly12_49_s23
  | 24 => poly12_49_s24
  | 25 => poly12_49_s25
  | 26 => poly12_49_s26
  | 27 => poly12_49_s27
  | 28 => poly12_49_s28
  | 29 => poly12_49_s29
  | 30 => poly12_49_s30
  | 31 => poly12_49_s31
  | 32 => poly12_49_s32
  | 33 => poly12_49_s33
  | 34 => poly12_49_s34
  | 35 => poly12_49_s35
  | 36 => poly12_49_s36
  | 37 => poly12_49_s37
  | 38 => poly12_49_s38
  | 39 => poly12_49_s39
  | 40 => poly12_49_s40
  | 41 => poly12_49_s41
  | 42 => poly12_49_s42
  | 43 => poly12_49_s43
  | 44 => poly12_49_s44
  | 45 => poly12_49_s45
  | 46 => poly12_49_s46
  | 47 => poly12_49_s47
  | 48 => []
  | 49 => polyD12_49
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit12_49 : OrbitCert where
  a := 12
  b := 49
  k := 0
  n := 48
  node := node12_49
  win := winIdx12_49
  lose := loseIdx12_49
  dist := dist12_49
  poly := poly12_49
  polyD := polyD12_49

theorem orbit12_49_graph : orbit12_49.checkGraph = true := by
  decide +kernel

theorem orbit12_49_harmonic_part1 :
    (List.range' 0 20).all orbit12_49.harmonicAt = true := by
  decide +kernel

theorem orbit12_49_harmonic_part2 :
    (List.range' 20 20).all orbit12_49.harmonicAt = true := by
  decide +kernel

theorem orbit12_49_harmonic_part3 :
    (List.range' 40 8).all orbit12_49.harmonicAt = true := by
  decide +kernel

theorem orbit12_49_harmonic : ∀ i < orbit12_49.n, orbit12_49.harmonicAt i = true := by
  intro i hi
  have hn : orbit12_49.n = 48 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48)) with h | h | h
  · exact range'_all_apply orbit12_49_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit12_49_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit12_49_harmonic_part3 (by omega) (by omega)

theorem orbit12_49_excess :
    zpolyEq (orbit12_49.excessPoly 13 24 2)
      (zpolyShift 6 (zpolyMulOneSub2W polyR12_49)) = true := by
  decide +kernel

theorem polyR12_49_bern : bernCert polyR12_49 bernR12_49 = true := by
  decide +kernel

theorem polyD12_49_bern : bernCert polyD12_49 bernD12_49 = true := by
  decide +kernel

theorem polyR12_49_quarter : homogQuarter polyR12_49 = (63978971560002850656348, 40) := by
  decide +kernel

theorem polyD12_49_quarter : homogQuarter polyD12_49 = (12046046375996688268892831620, 49) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{12/49} ⊆ S_{12/49}`: the cap is obstructed. -/
theorem coarseGrid_subset_12_49 :
    CoarseGrid 49 ⊆ ReachableOneSubL ((12 : ℝ) / 49) := by
  have hmem : (12, 49) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (12, 49) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 12/49`. -/
theorem no_schweinsberg_12_49 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((12 : ℝ) / 49) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 12) (b := 49)
    (by omega) (by omega) coarseGrid_subset_12_49

theorem fortune_12_49_mem :
    ((2 : ℝ) / 7) ∈ Set.Ioo ((12 : ℝ) / 49) (1 - ((12 : ℝ) / 49)) := by
  constructor <;> norm_num

theorem stake_12_49_lt_boldStake :
    ((11 : ℝ) / 49) < boldStake ((12 : ℝ) / 49) ((2 : ℝ) / 7) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_12_49 :
    IsValidStake ((12 : ℝ) / 49) ((2 : ℝ) / 7) ((11 : ℝ) / 49) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR12_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR12_49 w :=
  zpolyEval_pos_of_bernCert polyR12_49_bern hw

lemma polyD12_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD12_49 w :=
  zpolyEval_pos_of_bernCert polyD12_49_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 12/49` at
`(2/7, 11/49)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_12_49_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((12 : ℝ) / 49) w Q) :
    bellmanExcess w Q ((2 : ℝ) / 7) ((11 : ℝ) / 49) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR12_49 w / zpolyEval polyD12_49 w :=
  orbit12_49.excess_eq orbit12_49_graph orbit12_49_harmonic
    (ix := 13) (ip := 24) (im := 2) (by decide) (by decide) (by decide)
    orbit12_49_excess
    (by rw [show orbit12_49.a = 12 from rfl, show orbit12_49.b = 49 from rfl]; norm_num)
    (by rw [show orbit12_49.node 13 = 14 from rfl, show orbit12_49.M = 49 from rfl]; norm_num)
    (by rw [show orbit12_49.node 24 = 25 from rfl, show orbit12_49.M = 49 from rfl]; norm_num)
    (by rw [show orbit12_49.node 2 = 3 from rfl, show orbit12_49.M = 49 from rfl]; norm_num)
    hw (polyD12_49_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_12_49_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((12 : ℝ) / 49) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((2 : ℝ) / 7) ((11 : ℝ) / 49) =
      511831772480022805250784 / 3011511593999172067223207905 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_12_49_eq_rat hw hQ, zpolyEval_quarter polyR12_49_quarter,
    zpolyEval_quarter polyD12_49_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `11/49` strictly beats bold play at `2/7`. -/
theorem bellmanExcess_12_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((12 : ℝ) / 49) w Q) :
    0 < bellmanExcess w Q ((2 : ℝ) / 7) ((11 : ℝ) / 49) := by
  rw [bellmanExcess_12_49_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR12_49_pos hw
  have hD_pos := polyD12_49_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (12/49) w` has strictly positive
one-step Bellman excess at `(2/7, 11/49)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_12_49_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((12 : ℝ) / 49) w) ((2 : ℝ) / 7) ((11 : ℝ) / 49) :=
  bellmanExcess_12_49_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 12/49` (used in `Sturm50`). -/
theorem witness_12_49 :
    ∃ x s : ℝ, x ∈ DyadicOver 49 ∧ s ∈ DyadicOver 49 ∧
      0 < s ∧ s < boldStake ((12 : ℝ) / 49) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((12 : ℝ) / 49) w) x s :=
  ⟨((2 : ℝ) / 7), ((11 : ℝ) / 49),
    ⟨0, 14, by push_cast; norm_num⟩,
    ⟨0, 11, by push_cast; norm_num⟩,
    by norm_num, stake_12_49_lt_boldStake, fun _ hw => boldValue_12_49_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 12/49` (used in `Sturm50`). -/
theorem valid_witness_12_49 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((12 : ℝ) / 49) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((12 : ℝ) / 49) w) x s :=
  ⟨((2 : ℝ) / 7), ⟨by norm_num, by norm_num⟩, ((11 : ℝ) / 49), isValidStake_12_49,
    fun _ hw => boldValue_12_49_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

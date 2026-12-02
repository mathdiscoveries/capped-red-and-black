module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 11/47`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 31/94` and stake `s = 10/47` (bold stake `11/47`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 51 states `node i / 94`
(`94 = 2^1 · 47`). Each state's bold value is `poly i / D` with `D` of degree
40; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 33. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node11_47 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 9
  | 6 => 10
  | 7 => 11
  | 8 => 12
  | 9 => 14
  | 10 => 16
  | 11 => 18
  | 12 => 20
  | 13 => 22
  | 14 => 24
  | 15 => 26
  | 16 => 28
  | 17 => 29
  | 18 => 30
  | 19 => 31
  | 20 => 32
  | 21 => 34
  | 22 => 36
  | 23 => 40
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 50
  | 28 => 51
  | 29 => 52
  | 30 => 53
  | 31 => 54
  | 32 => 56
  | 33 => 58
  | 34 => 62
  | 35 => 66
  | 36 => 68
  | 37 => 70
  | 38 => 72
  | 39 => 73
  | 40 => 74
  | 41 => 75
  | 42 => 76
  | 43 => 78
  | 44 => 80
  | 45 => 82
  | 46 => 84
  | 47 => 86
  | 48 => 88
  | 49 => 90
  | 50 => 92
  | 51 => 0
  | 52 => 94
  | _ => 0

noncomputable def winIdx11_47 : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 8
  | 3 => 9
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 14
  | 9 => 16
  | 10 => 20
  | 11 => 22
  | 12 => 23
  | 13 => 24
  | 14 => 25
  | 15 => 26
  | 16 => 27
  | 17 => 28
  | 18 => 29
  | 19 => 30
  | 20 => 31
  | 21 => 32
  | 22 => 33
  | 23 => 34
  | 24 => 35
  | 25 => 36
  | 26 => 37
  | 27 => 38
  | 28 => 39
  | 29 => 40
  | 30 => 41
  | 31 => 42
  | 32 => 43
  | 33 => 44
  | 34 => 46
  | 35 => 48
  | 36 => 49
  | 37 => 50
  | 38 => 52
  | 39 => 52
  | 40 => 52
  | 41 => 52
  | 42 => 52
  | 43 => 52
  | 44 => 52
  | 45 => 52
  | 46 => 52
  | 47 => 52
  | 48 => 52
  | 49 => 52
  | 50 => 52
  | _ => 51

noncomputable def loseIdx11_47 : ℕ → ℕ
  | 0 => 51
  | 1 => 51
  | 2 => 51
  | 3 => 51
  | 4 => 51
  | 5 => 51
  | 6 => 51
  | 7 => 51
  | 8 => 51
  | 9 => 51
  | 10 => 51
  | 11 => 51
  | 12 => 51
  | 13 => 51
  | 14 => 0
  | 15 => 1
  | 16 => 2
  | 17 => 3
  | 18 => 4
  | 19 => 5
  | 20 => 6
  | 21 => 8
  | 22 => 9
  | 23 => 11
  | 24 => 13
  | 25 => 14
  | 26 => 15
  | 27 => 16
  | 28 => 17
  | 29 => 18
  | 30 => 19
  | 31 => 20
  | 32 => 21
  | 33 => 22
  | 34 => 23
  | 35 => 24
  | 36 => 25
  | 37 => 26
  | 38 => 27
  | 39 => 29
  | 40 => 31
  | 41 => 32
  | 42 => 33
  | 43 => 34
  | 44 => 35
  | 45 => 37
  | 46 => 40
  | 47 => 43
  | 48 => 45
  | 49 => 47
  | 50 => 49
  | _ => 51

noncomputable def dist11_47 : ℕ → ℕ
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
  | 25 => 3
  | 26 => 3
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
  | _ => 0

/-- Common denominator `D` (degree 40) of every orbit value. -/
noncomputable def polyD11_47 : List ℤ := [.ofNat 1, .negSucc 11, .ofNat 74, .negSucc 303, .ofNat 922, .negSucc 2171, .ofNat 4091, .negSucc 6314, .ofNat 8451, .negSucc 11494, .ofNat 19745, .negSucc 40809, .ofNat 80702, .negSucc 134254, .ofNat 177711, .negSucc 173803, .ofNat 93022, .ofNat 60234, .negSucc 237864, .ofNat 368577, .negSucc 400640, .ofNat 339924, .negSucc 255929, .ofNat 247362, .negSucc 383930, .ofNat 658191, .negSucc 979520, .ofNat 1218892, .negSucc 1278855, .ofNat 1143452, .negSucc 876831, .ofNat 577752, .negSucc 326426, .ofNat 157199, .negSucc 63858, .ofNat 21534, .negSucc 5882, .ofNat 1254, .negSucc 195, .ofNat 20, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 33). -/
noncomputable def polyR11_47 : List ℤ := [.ofNat 2, .negSucc 27, .ofNat 193, .negSucc 867, .ofNat 2852, .negSucc 7257, .ofNat 14737, .negSucc 24002, .ofNat 30425, .negSucc 26298, .ofNat 4221, .ofNat 37316, .negSucc 90190, .ofNat 139115, .negSucc 169980, .ofNat 178354, .negSucc 171712, .ofNat 163885, .negSucc 166179, .ofNat 181774, .negSucc 205738, .ofNat 227793, .negSucc 235457, .ofNat 219096, .negSucc 178372, .ofNat 124272, .negSucc 72772, .ofNat 35229, .negSucc 13837, .ofNat 4303, .negSucc 1020, .ofNat 174, .negSucc 18, .ofNat 1]

noncomputable def bernR11_47 : List ℕ := [26728603, 997859474, 18165284704, 214822962136, 1854906023280, 12459974060352, 67741789523392, 306179466220928, 1172656768546304, 3859758429922816, 11034554772164608, 27622877881397248, 60923307517259776, 118938471171727360, 206239313719820288, 318390122591420416, 438240056935383040, 538125564388966400, 589351219780124672, 575081567531565056, 499029345714569216, 384007848564097024, 261032515924393984, 155948288418250752, 81346686810587136, 36735969591820288, 14205958867648512, 4636823204659200, 1252933765169152, 272812027674624, 46001247223808, 5637144576000, 446676598784, 17179869184]

noncomputable def bernD11_47 : List ℕ := [21557549079, 862301963160, 16930720273440, 217390200589680, 2051835975235664, 15171618724998336, 91461381448246208, 461929730350919552, 1993246919879472384, 7457089354163310592, 24462843344714031104, 70994083595478786048, 183557486751995707392, 425209030689116749824, 886487470693754093568, 1669337812403242893312, 2847381640129576763392, 4408779288857950814208, 6206551557226475552768, 7952436324047855288320, 9279241425828380147712, 9861135949548348243968, 9540727053577007136768, 8396709374119158743040, 6713194765125578391552, 4866669039308119212032, 3191198210007307911168, 1886885604328525004800, 1002131229593399459840, 475785503438429749248, 200742763814342098944, 74719575514135134208, 24312400396123373568, 6835905553592483840, 1636235531635392512, 326848110737227776, 53010891548917760, 6705921417805824, 620674313879552, 37383395344384, 1099511627776]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly11_47_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 55, .negSucc 208, .ofNat 592, .negSucc 1255, .ofNat 1874, .negSucc 1438, .negSucc 1253, .ofNat 5515, .negSucc 5726, .negSucc 9244, .ofNat 50287, .negSucc 116964, .ofNat 190211, .negSucc 239124, .ofNat 240854, .negSucc 197687, .ofNat 135261, .negSucc 83328, .ofNat 56938, .negSucc 52601, .ofNat 57529, .negSucc 60265, .ofNat 55521, .negSucc 43863, .ofNat 29289, .negSucc 16254, .ofNat 7340, .negSucc 2621, .ofNat 712, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly11_47_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 55, .negSucc 208, .ofNat 592, .negSucc 1255, .ofNat 1874, .negSucc 1438, .negSucc 1253, .ofNat 5515, .negSucc 5726, .negSucc 9244, .ofNat 50287, .negSucc 116964, .ofNat 190211, .negSucc 239124, .ofNat 240854, .negSucc 197687, .ofNat 135261, .negSucc 83328, .ofNat 56938, .negSucc 52601, .ofNat 57529, .negSucc 60265, .ofNat 55521, .negSucc 43863, .ofNat 29289, .negSucc 16254, .ofNat 7340, .negSucc 2621, .ofNat 712, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly11_47_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 30, .ofNat 163, .negSucc 559, .ofNat 1380, .negSucc 2518, .ofNat 3349, .negSucc 2832, .ofNat 238, .ofNat 3948, .negSucc 7803, .ofNat 9362, .negSucc 9641, .ofNat 15791, .negSucc 40897, .ofNat 97226, .negSucc 184339, .ofNat 281162, .negSucc 352733, .ofNat 371540, .negSucc 337121, .ofNat 275325, .negSucc 216918, .ofNat 175891, .negSucc 146476, .ofNat 117042, .negSucc 83545, .ofNat 50903, .negSucc 25768, .ofNat 10612, .negSucc 3467, .ofNat 867, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_47_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 52, .negSucc 176, .ofNat 427, .negSucc 732, .ofNat 820, .negSucc 351, .negSucc 454, .ofNat 6, .ofNat 4718, .negSucc 16264, .ofNat 33193, .negSucc 47729, .ofNat 48493, .negSucc 29279, .negSucc 920, .ofNat 15826, .ofNat 15875, .negSucc 107703, .ofNat 237393, .negSucc 350845, .ofNat 391264, .negSucc 335249, .ofNat 208424, .negSucc 67813, .negSucc 34495, .ofNat 78106, .negSucc 74954, .ofNat 50855, .negSucc 26655, .ofNat 11021, .negSucc 3570, .ofNat 882, .negSucc 156, .ofNat 18, .negSucc 0]
noncomputable def poly11_47_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 55, .negSucc 208, .ofNat 592, .negSucc 1255, .ofNat 1874, .negSucc 1438, .negSucc 1253, .ofNat 5515, .negSucc 5726, .negSucc 9244, .ofNat 50287, .negSucc 116964, .ofNat 190211, .negSucc 239124, .ofNat 240854, .negSucc 197687, .ofNat 135261, .negSucc 83328, .ofNat 56938, .negSucc 52601, .ofNat 57529, .negSucc 60265, .ofNat 55521, .negSucc 43863, .ofNat 29289, .negSucc 16254, .ofNat 7340, .negSucc 2621, .ofNat 712, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly11_47_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 33, .negSucc 96, .ofNat 273, .negSucc 862, .ofNat 2705, .negSucc 7215, .ofNat 15472, .negSucc 26058, .ofNat 32819, .negSucc 24925, .negSucc 8497, .ofNat 69878, .negSucc 145969, .ofNat 209646, .negSucc 234254, .ofNat 213873, .negSucc 174565, .ofNat 164825, .negSucc 227347, .ofNat 369003, .negSucc 549667, .ofNat 699845, .negSucc 757685, .ofNat 701786, .negSucc 558697, .ofNat 382754, .negSucc 225105, .ofNat 112965, .negSucc 47876, .ofNat 16868, .negSucc 4822, .ofNat 1078, .negSucc 176, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 20, .ofNat 116, .negSucc 429, .ofNat 1170, .negSucc 2415, .ofNat 3826, .negSucc 4761, .ofNat 5597, .negSucc 9909, .ofNat 25189, .negSucc 59175, .ofNat 112641, .negSucc 174388, .ofNat 224309, .negSucc 243686, .ofNat 225985, .negSucc 182042, .ofNat 138037, .negSucc 126210, .ofNat 169113, .negSucc 263310, .ofNat 374772, .negSucc 454162, .ofNat 464748, .negSucc 402979, .ofNat 296864, .negSucc 185660, .ofNat 98111, .negSucc 43399, .ofNat 15828, .negSucc 4647, .ofNat 1059, .negSucc 175, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 66, .negSucc 121, .negSucc 57, .ofNat 1104, .negSucc 3819, .ofNat 8208, .negSucc 11988, .ofNat 9930, .ofNat 4340, .negSucc 33640, .ofNat 72215, .negSucc 105081, .ofNat 114840, .negSucc 93060, .ofNat 48297, .negSucc 4019, .negSucc 13056, .negSucc 12295, .ofNat 73657, .negSucc 143000, .ofNat 183432, .negSucc 170230, .ofNat 107125, .negSucc 24266, .negSucc 41986, .ofNat 71381, .negSucc 67096, .ofNat 46131, .negSucc 24693, .ofNat 10435, .negSucc 3448, .ofNat 866, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_47_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 30, .ofNat 163, .negSucc 559, .ofNat 1380, .negSucc 2518, .ofNat 3349, .negSucc 2832, .ofNat 238, .ofNat 3948, .negSucc 7803, .ofNat 9362, .negSucc 9641, .ofNat 15791, .negSucc 40897, .ofNat 97226, .negSucc 184339, .ofNat 281162, .negSucc 352733, .ofNat 371540, .negSucc 337121, .ofNat 275325, .negSucc 216918, .ofNat 175891, .negSucc 146476, .ofNat 117042, .negSucc 83545, .ofNat 50903, .negSucc 25768, .ofNat 10612, .negSucc 3467, .ofNat 867, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_47_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 52, .negSucc 176, .ofNat 427, .negSucc 732, .ofNat 820, .negSucc 351, .negSucc 454, .ofNat 6, .ofNat 4718, .negSucc 16264, .ofNat 33193, .negSucc 47729, .ofNat 48493, .negSucc 29279, .negSucc 920, .ofNat 15826, .ofNat 15875, .negSucc 107703, .ofNat 237393, .negSucc 350845, .ofNat 391264, .negSucc 335249, .ofNat 208424, .negSucc 67813, .negSucc 34495, .ofNat 78106, .negSucc 74954, .ofNat 50855, .negSucc 26655, .ofNat 11021, .negSucc 3570, .ofNat 882, .negSucc 156, .ofNat 18, .negSucc 0]
noncomputable def poly11_47_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 55, .negSucc 208, .ofNat 592, .negSucc 1255, .ofNat 1874, .negSucc 1438, .negSucc 1253, .ofNat 5515, .negSucc 5726, .negSucc 9244, .ofNat 50287, .negSucc 116964, .ofNat 190211, .negSucc 239124, .ofNat 240854, .negSucc 197687, .ofNat 135261, .negSucc 83328, .ofNat 56938, .negSucc 52601, .ofNat 57529, .negSucc 60265, .ofNat 55521, .negSucc 43863, .ofNat 29289, .negSucc 16254, .ofNat 7340, .negSucc 2621, .ofNat 712, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly11_47_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 33, .negSucc 96, .ofNat 273, .negSucc 862, .ofNat 2705, .negSucc 7215, .ofNat 15472, .negSucc 26058, .ofNat 32819, .negSucc 24925, .negSucc 8497, .ofNat 69878, .negSucc 145969, .ofNat 209646, .negSucc 234254, .ofNat 213873, .negSucc 174565, .ofNat 164825, .negSucc 227347, .ofNat 369003, .negSucc 549667, .ofNat 699845, .negSucc 757685, .ofNat 701786, .negSucc 558697, .ofNat 382754, .negSucc 225105, .ofNat 112965, .negSucc 47876, .ofNat 16868, .negSucc 4822, .ofNat 1078, .negSucc 176, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 20, .ofNat 116, .negSucc 429, .ofNat 1170, .negSucc 2415, .ofNat 3826, .negSucc 4761, .ofNat 5597, .negSucc 9909, .ofNat 25189, .negSucc 59175, .ofNat 112641, .negSucc 174388, .ofNat 224309, .negSucc 243686, .ofNat 225985, .negSucc 182042, .ofNat 138037, .negSucc 126210, .ofNat 169113, .negSucc 263310, .ofNat 374772, .negSucc 454162, .ofNat 464748, .negSucc 402979, .ofNat 296864, .negSucc 185660, .ofNat 98111, .negSucc 43399, .ofNat 15828, .negSucc 4647, .ofNat 1059, .negSucc 175, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 66, .negSucc 121, .negSucc 57, .ofNat 1104, .negSucc 3819, .ofNat 8208, .negSucc 11988, .ofNat 9930, .ofNat 4340, .negSucc 33640, .ofNat 72215, .negSucc 105081, .ofNat 114840, .negSucc 93060, .ofNat 48297, .negSucc 4019, .negSucc 13056, .negSucc 12295, .ofNat 73657, .negSucc 143000, .ofNat 183432, .negSucc 170230, .ofNat 107125, .negSucc 24266, .negSucc 41986, .ofNat 71381, .negSucc 67096, .ofNat 46131, .negSucc 24693, .ofNat 10435, .negSucc 3448, .ofNat 866, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_47_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 30, .ofNat 163, .negSucc 559, .ofNat 1380, .negSucc 2518, .ofNat 3349, .negSucc 2832, .ofNat 238, .ofNat 3948, .negSucc 7803, .ofNat 9362, .negSucc 9641, .ofNat 15791, .negSucc 40897, .ofNat 97226, .negSucc 184339, .ofNat 281162, .negSucc 352733, .ofNat 371540, .negSucc 337121, .ofNat 275325, .negSucc 216918, .ofNat 175891, .negSucc 146476, .ofNat 117042, .negSucc 83545, .ofNat 50903, .negSucc 25768, .ofNat 10612, .negSucc 3467, .ofNat 867, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_47_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 43, .ofNat 247, .negSucc 913, .ofNat 2464, .negSucc 5069, .ofNat 8116, .negSucc 10041, .ofNat 9128, .negSucc 4933, .negSucc 710, .ofNat 4078, .negSucc 1028, .negSucc 11105, .ofNat 31483, .negSucc 53874, .ofNat 67184, .negSucc 60791, .ofNat 32366, .ofNat 9851, .negSucc 54854, .ofNat 99423, .negSucc 148478, .ofNat 203466, .negSucc 252375, .ofNat 274581, .negSucc 256851, .ofNat 204543, .negSucc 137806, .ofNat 78001, .negSucc 36702, .ofNat 14126, .negSucc 4337, .ofNat 1023, .negSucc 173, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 52, .negSucc 176, .ofNat 427, .negSucc 732, .ofNat 820, .negSucc 351, .negSucc 454, .ofNat 6, .ofNat 4718, .negSucc 16264, .ofNat 33193, .negSucc 47729, .ofNat 48493, .negSucc 29279, .negSucc 920, .ofNat 15826, .ofNat 15875, .negSucc 107703, .ofNat 237393, .negSucc 350845, .ofNat 391264, .negSucc 335249, .ofNat 208424, .negSucc 67813, .negSucc 34495, .ofNat 78106, .negSucc 74954, .ofNat 50855, .negSucc 26655, .ofNat 11021, .negSucc 3570, .ofNat 882, .negSucc 156, .ofNat 18, .negSucc 0]
noncomputable def poly11_47_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 53, .negSucc 189, .ofNat 511, .negSucc 1080, .ofNat 1826, .negSucc 2411, .ofNat 2336, .negSucc 1563, .ofNat 1692, .negSucc 6436, .ofNat 19589, .negSucc 40428, .ofNat 60656, .negSucc 67932, .ofNat 55453, .negSucc 29555, .ofNat 8449, .negSucc 13441, .ofNat 57180, .negSucc 129823, .ofNat 189335, .negSucc 174009, .ofNat 44829, .ofNat 172240, .negSucc 389779, .ofNat 514610, .negSucc 508232, .ofNat 401436, .negSucc 259967, .ofNat 139054, .negSucc 61225, .ofNat 21911, .negSucc 6226, .ofNat 1353, .negSucc 210, .ofNat 21, .negSucc 0]
noncomputable def poly11_47_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 53, .negSucc 188, .ofNat 506, .negSucc 1099, .ofNat 2121, .negSucc 3957, .ofNat 7375, .negSucc 13117, .ofNat 21036, .negSucc 30075, .ofNat 40696, .negSucc 58074, .ofNat 90684, .negSucc 141302, .ofNat 197722, .negSucc 235825, .ofNat 236718, .negSucc 202139, .ofNat 152560, .negSucc 111806, .ofNat 94758, .negSucc 105053, .ofNat 136341, .negSucc 172928, .ofNat 194629, .negSucc 187627, .ofNat 153135, .negSucc 105305, .ofNat 60729, .negSucc 29137, .ofNat 11473, .negSucc 3623, .ofNat 885, .negSucc 156, .ofNat 18, .negSucc 0]
noncomputable def poly11_47_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 54, .negSucc 199, .ofNat 564, .negSucc 1288, .ofNat 2540, .negSucc 4677, .ofNat 8821, .negSucc 17616, .ofNat 35075, .negSucc 63409, .ofNat 96436, .negSucc 114245, .ofNat 88180, .ofNat 516, .negSucc 140344, .ofNat 288527, .negSucc 396867, .ofNat 445915, .negSucc 459216, .ofNat 488466, .negSucc 583942, .ofNat 766858, .negSucc 1010118, .ofNat 1236135, .negSucc 1346109, .ofNat 1276021, .negSucc 1040288, .ofNat 723519, .negSucc 426159, .ofNat 210768, .negSucc 86518, .ofNat 28990, .negSucc 7734, .ofNat 1582, .negSucc 232, .ofNat 22, .negSucc 0]
noncomputable def poly11_47_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 55, .negSucc 208, .ofNat 592, .negSucc 1255, .ofNat 1874, .negSucc 1438, .negSucc 1253, .ofNat 5515, .negSucc 5726, .negSucc 9244, .ofNat 50287, .negSucc 116964, .ofNat 190211, .negSucc 239124, .ofNat 240854, .negSucc 197687, .ofNat 135261, .negSucc 83328, .ofNat 56938, .negSucc 52601, .ofNat 57529, .negSucc 60265, .ofNat 55521, .negSucc 43863, .ofNat 29289, .negSucc 16254, .ofNat 7340, .negSucc 2621, .ofNat 712, .negSucc 137, .ofNat 17, .negSucc 0]
noncomputable def poly11_47_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 43, .negSucc 138, .ofNat 338, .negSucc 646, .ofNat 960, .negSucc 858, .negSucc 791, .ofNat 6238, .negSucc 18269, .ofNat 37710, .negSucc 59843, .ofNat 73797, .negSucc 68854, .ofNat 45727, .negSucc 22856, .ofNat 27982, .negSucc 77102, .ofNat 157045, .negSucc 228069, .ofNat 246577, .negSucc 190804, .ofNat 71986, .ofNat 72703, .negSucc 197554, .ofNat 267169, .negSucc 270023, .ofNat 220794, .negSucc 149444, .ofNat 84058, .negSucc 39066, .ofNat 14805, .negSucc 4473, .ofNat 1040, .negSucc 174, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 7, .ofNat 33, .negSucc 96, .ofNat 273, .negSucc 862, .ofNat 2705, .negSucc 7215, .ofNat 15472, .negSucc 26058, .ofNat 32819, .negSucc 24925, .negSucc 8497, .ofNat 69878, .negSucc 145969, .ofNat 209646, .negSucc 234254, .ofNat 213873, .negSucc 174565, .ofNat 164825, .negSucc 227347, .ofNat 369003, .negSucc 549667, .ofNat 699845, .negSucc 757685, .ofNat 701786, .negSucc 558697, .ofNat 382754, .negSucc 225105, .ofNat 112965, .negSucc 47876, .ofNat 16868, .negSucc 4822, .ofNat 1078, .negSucc 176, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 20, .ofNat 116, .negSucc 429, .ofNat 1170, .negSucc 2415, .ofNat 3826, .negSucc 4761, .ofNat 5597, .negSucc 9909, .ofNat 25189, .negSucc 59175, .ofNat 112641, .negSucc 174388, .ofNat 224309, .negSucc 243686, .ofNat 225985, .negSucc 182042, .ofNat 138037, .negSucc 126210, .ofNat 169113, .negSucc 263310, .ofNat 374772, .negSucc 454162, .ofNat 464748, .negSucc 402979, .ofNat 296864, .negSucc 185660, .ofNat 98111, .negSucc 43399, .ofNat 15828, .negSucc 4647, .ofNat 1059, .negSucc 175, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 16, .ofNat 66, .negSucc 121, .negSucc 57, .ofNat 1104, .negSucc 3819, .ofNat 8208, .negSucc 11988, .ofNat 9930, .ofNat 4340, .negSucc 33640, .ofNat 72215, .negSucc 105081, .ofNat 114840, .negSucc 93060, .ofNat 48297, .negSucc 4019, .negSucc 13056, .negSucc 12295, .ofNat 73657, .negSucc 143000, .ofNat 183432, .negSucc 170230, .ofNat 107125, .negSucc 24266, .negSucc 41986, .ofNat 71381, .negSucc 67096, .ofNat 46131, .negSucc 24693, .ofNat 10435, .negSucc 3448, .ofNat 866, .negSucc 155, .ofNat 18, .negSucc 0]
noncomputable def poly11_47_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 30, .ofNat 163, .negSucc 560, .ofNat 1391, .negSucc 2583, .ofNat 3613, .negSucc 3633, .ofNat 2086, .ofNat 818, .negSucc 4490, .ofNat 9177, .negSucc 16410, .ofNat 27033, .negSucc 37379, .ofNat 37694, .negSucc 17087, .negSucc 26013, .ofNat 76602, .negSucc 108438, .ofNat 101420, .negSucc 57623, .ofNat 1671, .ofNat 35624, .negSucc 36936, .ofNat 6911, .ofNat 34249, .negSucc 64883, .ofNat 73616, .negSucc 62540, .ofNat 42076, .negSucc 22727, .ofNat 9806, .negSucc 3315, .ofNat 849, .negSucc 154, .ofNat 18, .negSucc 0]
noncomputable def poly11_47_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 43, .ofNat 246, .negSucc 902, .ofNat 2399, .negSucc 4805, .ofNat 7315, .negSucc 8193, .ofNat 5998, .negSucc 1620, .negSucc 895, .negSucc 2690, .ofNat 10213, .negSucc 7587, .negSucc 28048, .ofNat 113377, .negSucc 239991, .ofNat 368544, .negSucc 447612, .ofNat 448393, .negSucc 387803, .ofNat 318013, .negSucc 288745, .ofNat 313006, .negSucc 362506, .ofNat 392376, .negSucc 372638, .ofNat 303928, .negSucc 210959, .ofNat 123545, .negSucc 60297, .ofNat 24088, .negSucc 7671, .ofNat 1873, .negSucc 328, .ofNat 37, .negSucc 1]
noncomputable def poly11_47_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 52, .negSucc 179, .ofNat 461, .negSucc 926, .ofNat 1543, .negSucc 2291, .ofNat 3444, .negSucc 5861, .ofNat 10900, .negSucc 19335, .ofNat 29483, .negSucc 35977, .ofNat 31327, .negSucc 10275, .negSucc 26353, .ofNat 72515, .negSucc 122248, .ofNat 173862, .negSucc 228108, .ofNat 283050, .negSucc 333009, .ofNat 373412, .negSucc 404022, .ofNat 424430, .negSucc 427305, .ofNat 400474, .negSucc 338473, .ofNat 251443, .negSucc 161104, .ofNat 87693, .negSucc 39951, .ofNat 14962, .negSucc 4491, .ofNat 1041, .negSucc 174, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 52, .negSucc 178, .ofNat 449, .negSucc 851, .ofNat 1222, .negSucc 1251, .ofNat 783, .negSucc 391, .ofNat 1795, .negSucc 6897, .ofNat 14877, .negSucc 19445, .ofNat 11198, .ofNat 12990, .negSucc 40769, .ofNat 48217, .negSucc 19909, .negSucc 30188, .ofNat 57131, .negSucc 6244, .negSucc 155761, .ofNat 414229, .negSucc 697280, .ofNat 898754, .negSucc 933453, .ofNat 790848, .negSucc 541550, .ofNat 288834, .negSucc 106906, .ofNat 13244, .ofNat 16285, .negSucc 15765, .ofNat 8365, .negSucc 3099, .ofNat 828, .negSucc 153, .ofNat 18, .negSucc 0]
noncomputable def poly11_47_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 52, .negSucc 177, .ofNat 441, .negSucc 835, .ofNat 1320, .negSucc 2109, .ofNat 4245, .negSucc 9804, .ofNat 20851, .negSucc 36844, .ofNat 51938, .negSucc 54556, .ofNat 31152, .ofNat 25949, .negSucc 109453, .ofNat 193510, .negSucc 243260, .ofNat 236402, .negSucc 180388, .ofNat 106783, .negSucc 45508, .ofNat 4486, .ofNat 26210, .negSucc 55133, .ofNat 78842, .negSucc 88242, .ofNat 79982, .negSucc 59761, .ofNat 37134, .negSucc 19175, .ofNat 8139, .negSucc 2773, .ofNat 730, .negSucc 138, .ofNat 17, .negSucc 0]
noncomputable def poly11_47_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 53, .negSucc 190, .ofNat 523, .negSucc 1158, .ofNat 2170, .negSucc 3541, .ofNat 5253, .negSucc 7695, .ofNat 12387, .negSucc 21878, .ofNat 37558, .negSucc 56500, .ofNat 71752, .negSucc 77859, .ofNat 75503, .negSucc 67088, .ofNat 47033, .negSucc 2212, .negSucc 70777, .ofNat 149075, .negSucc 191769, .ofNat 170507, .negSucc 91447, .negSucc 13377, .ofNat 111421, .negSucc 183450, .ofNat 220195, .negSucc 217932, .ofNat 181700, .negSucc 127302, .ofNat 74323, .negSucc 35754, .ofNat 13956, .negSucc 4318, .ofNat 1022, .negSucc 173, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 9, .ofNat 53, .negSucc 185, .ofNat 455, .negSucc 709, .ofNat 274, .ofNat 2147, .negSucc 7495, .ofNat 14103, .negSucc 16085, .ofNat 6262, .ofNat 15188, .negSucc 32599, .ofNat 18394, .ofNat 47905, .negSucc 157843, .ofNat 270308, .negSucc 334410, .ofNat 324699, .negSucc 263141, .ofNat 211646, .negSucc 237794, .ofNat 372158, .negSucc 582561, .ofNat 785071, .negSucc 889621, .ofNat 851473, .negSucc 692503, .ofNat 479903, .negSucc 283059, .ofNat 141373, .negSucc 59210, .ofNat 20475, .negSucc 5706, .ofNat 1235, .negSucc 194, .ofNat 20, .negSucc 0]
noncomputable def poly11_47_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 40, .negSucc 104, .ofNat 144, .ofNat 76, .negSucc 979, .ofNat 3040, .negSucc 6659, .ofNat 12420, .negSucc 21340, .ofNat 34000, .negSucc 48091, .ofNat 56631, .negSucc 49850, .ofNat 20294, .ofNat 33832, .negSucc 110141, .ofNat 204463, .negSucc 308456, .ofNat 405826, .negSucc 477696, .ofNat 517857, .negSucc 540460, .ofNat 564947, .negSucc 590364, .ofNat 589537, .negSucc 533542, .ofNat 421382, .negSucc 283893, .ofNat 160730, .negSucc 75447, .ofNat 28885, .negSucc 8808, .ofNat 2063, .negSucc 348, .ofNat 38, .negSucc 1]
noncomputable def poly11_47_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 8, .ofNat 44, .negSucc 158, .ofNat 502, .negSucc 1466, .ofNat 3865, .negSucc 8768, .ofNat 16644, .negSucc 25955, .ofNat 32358, .negSucc 29637, .ofNat 12485, .ofNat 20420, .negSucc 65046, .ofNat 113423, .negSucc 156481, .ofNat 185514, .negSucc 191312, .ofNat 164776, .negSucc 103768, .ofNat 23906, .ofNat 38571, .negSucc 42264, .negSucc 31171, .ofNat 158112, .negSucc 282459, .ofNat 349436, .negSucc 337707, .ofNat 266026, .negSucc 173686, .ofNat 94379, .negSucc 42499, .ofNat 15670, .negSucc 4629, .ofNat 1058, .negSucc 175, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 21, .ofNat 125, .negSucc 470, .ofNat 1300, .negSucc 2785, .ofNat 4962, .negSucc 8329, .ofNat 15518, .negSucc 32597, .ofNat 66720, .negSucc 118053, .ofNat 170386, .negSucc 190816, .ofNat 145933, .negSucc 27838, .negSucc 129630, .ofNat 261858, .negSucc 310090, .ofNat 262228, .negSucc 170277, .ofNat 128862, .negSucc 221578, .ofNat 464508, .negSucc 784764, .ofNat 1054551, .negSucc 1162607, .ofNat 1074823, .negSucc 843340, .ofNat 564460, .negSucc 322242, .ofNat 156194, .negSucc 63685, .ofNat 21515, .negSucc 5881, .ofNat 1254, .negSucc 195, .ofNat 20, .negSucc 0]
noncomputable def poly11_47_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 18, .ofNat 85, .negSucc 204, .ofNat 130, .ofNat 1040, .negSucc 4981, .ofNat 13132, .negSucc 24016, .ofNat 30127, .negSucc 17578, .negSucc 28050, .ofNat 110196, .negSucc 210937, .ofNat 292137, .negSucc 312982, .ofNat 256198, .negSucc 145377, .ofNat 39260, .negSucc 3258, .ofNat 72896, .negSucc 228953, .ofNat 400090, .negSucc 496663, .ofNat 460788, .negSucc 301622, .ofNat 89405, .ofNat 89101, .negSucc 180464, .ofNat 184609, .negSucc 137921, .ofNat 81260, .negSucc 38577, .ofNat 14750, .negSucc 4470, .ofNat 1040, .negSucc 174, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 33, .ofNat 197, .negSucc 754, .ofNat 2114, .negSucc 4523, .ofNat 7512, .negSucc 9501, .ofNat 8268, .negSucc 2252, .negSucc 8200, .ofNat 20929, .negSucc 33576, .ofNat 46037, .negSucc 62812, .ofNat 94383, .negSucc 155211, .ofNat 255552, .negSucc 388899, .ofNat 525457, .negSucc 622853, .ofNat 651038, .negSucc 610775, .ofNat 527868, .negSucc 429746, .ofNat 329279, .negSucc 229269, .ofNat 135704, .negSucc 60832, .ofNat 14131, .ofNat 5695, .negSucc 8647, .ofNat 5471, .negSucc 2292, .ofNat 675, .negSucc 135, .ofNat 17, .negSucc 0]
noncomputable def poly11_47_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 47, .ofNat 294, .negSucc 1193, .ofNat 3560, .negSucc 8183, .ofNat 14849, .negSucc 21379, .ofNat 24156, .negSucc 20790, .ofNat 13166, .negSucc 6913, .ofNat 5424, .negSucc 2480, .negSucc 17971, .ofNat 70788, .negSucc 154633, .ofNat 247485, .negSucc 319636, .ofNat 355235, .negSucc 365288, .ofNat 382719, .negSucc 443023, .ofNat 560908, .negSucc 714451, .ofNat 848218, .negSucc 899595, .ofNat 835361, .negSucc 672354, .ofNat 465895, .negSucc 276105, .ofNat 138792, .negSucc 58500, .ofNat 20337, .negSucc 5689, .ofNat 1234, .negSucc 194, .ofNat 20, .negSucc 0]
noncomputable def poly11_47_s38 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 63, .negSucc 241, .ofNat 690, .negSucc 1530, .ofNat 2703, .negSucc 3844, .ofNat 4616, .negSucc 5758, .ofNat 10439, .negSucc 24047, .ofNat 50466, .negSucc 85435, .ofNat 112250, .negSucc 106498, .ofNat 51419, .ofNat 44156, .negSucc 138995, .ofNat 173813, .negSucc 104529, .negSucc 62046, .ofNat 255229, .negSucc 368697, .ofNat 322491, .negSucc 119243, .negSucc 151067, .ofNat 367156, .negSucc 451075, .ofNat 404504, .negSucc 286914, .ofNat 165204, .negSucc 77628, .ofNat 29554, .negSucc 8944, .ofNat 2080, .negSucc 349, .ofNat 38, .negSucc 1]
noncomputable def poly11_47_s39 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 63, .negSucc 241, .ofNat 692, .negSucc 1552, .ofNat 2814, .negSucc 4158, .ofNat 5021, .negSucc 5139, .ofNat 5695, .negSucc 10153, .ofNat 23006, .negSucc 45471, .ofNat 71216, .negSucc 88094, .ofNat 87819, .negSucc 75168, .ofNat 65099, .negSucc 68193, .ofNat 79022, .negSucc 76866, .ofNat 31242, .ofNat 95070, .negSucc 333935, .ofNat 679915, .negSucc 1060864, .ofNat 1352868, .negSucc 1445940, .ofNat 1311677, .negSucc 1016575, .ofNat 674648, .negSucc 382736, .ofNat 184514, .negSucc 74771, .ofNat 25038, .negSucc 6751, .ofNat 1410, .negSucc 213, .ofNat 21, .negSucc 0]
noncomputable def poly11_47_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 63, .negSucc 240, .ofNat 683, .negSucc 1530, .ofNat 2926, .negSucc 5330, .ofNat 10324, .negSucc 21137, .ofNat 41344, .negSucc 70998, .ofNat 103050, .negSucc 125328, .ofNat 129923, .negSucc 122809, .ofNat 122533, .negSucc 145514, .ofNat 190287, .negSucc 236141, .ofNat 258469, .negSucc 247916, .ofNat 218858, .negSucc 202078, .ofNat 226022, .negSucc 296528, .ofNat 388112, .negSucc 455800, .ofNat 462239, .negSucc 400524, .ofNat 295575, .negSucc 185210, .ofNat 98006, .negSucc 43384, .ofNat 15827, .negSucc 4647, .ofNat 1059, .negSucc 175, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s41 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 64, .negSucc 254, .ofNat 777, .negSucc 1922, .ofNat 4023, .negSucc 7370, .ofNat 12471, .negSucc 21194, .ofNat 38825, .negSucc 74570, .ofNat 136043, .negSucc 216346, .ofNat 282434, .negSucc 280285, .ofNat 163167, .ofNat 73772, .negSucc 381838, .ofNat 683182, .negSucc 913560, .ofNat 1054207, .negSucc 1139452, .ofNat 1242916, .negSucc 1442248, .ofNat 1763599, .negSucc 2134832, .ofNat 2398794, .negSucc 2401935, .ofNat 2098377, .negSucc 1582107, .ofNat 1022376, .negSucc 562604, .ofNat 261532, .negSucc 101552, .ofNat 32406, .negSucc 8294, .ofNat 1641, .negSucc 235, .ofNat 22, .negSucc 0]
noncomputable def poly11_47_s42 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 10, .ofNat 64, .negSucc 250, .ofNat 719, .negSucc 1510, .ofNat 2122, .negSucc 982, .negSucc 4182, .ofNat 13918, .negSucc 22854, .ofNat 17504, .ofNat 18706, .negSucc 92131, .ofNat 185646, .negSucc 259270, .ofNat 271492, .negSucc 209670, .ofNat 104131, .negSucc 8249, .negSucc 44551, .ofNat 71379, .negSucc 128254, .ofNat 262027, .negSucc 464766, .ofNat 669284, .negSucc 790236, .ofNat 778320, .negSucc 646959, .ofNat 456308, .negSucc 273097, .ofNat 138039, .negSucc 58360, .ofNat 20320, .negSucc 5688, .ofNat 1234, .negSucc 194, .ofNat 20, .negSucc 0]
noncomputable def poly11_47_s43 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 50, .negSucc 156, .ofNat 326, .negSucc 400, .ofNat 5, .ofNat 1433, .negSucc 4840, .ofNat 12353, .negSucc 28370, .ofNat 58508, .negSucc 104071, .ofNat 154185, .negSucc 183491, .ofNat 162946, .negSucc 80749, .negSucc 41557, .ofNat 153624, .negSucc 203371, .ofNat 171678, .negSucc 92581, .ofNat 43210, .negSucc 103078, .ofNat 302156, .negSucc 591081, .ofNat 859795, .negSucc 998266, .ofNat 958575, .negSucc 774711, .ofNat 530969, .negSucc 308950, .ofNat 152010, .negSucc 62680, .ofNat 21342, .negSucc 5862, .ofNat 1253, .negSucc 195, .ofNat 20, .negSucc 0]
noncomputable def poly11_47_s44 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 9, .ofNat 53, .negSucc 199, .ofNat 632, .negSucc 1836, .ofNat 5001, .negSucc 12336, .ofNat 26565, .negSucc 48643, .ofNat 73889, .negSucc 88515, .ofNat 70230, .ofNat 3992, .negSucc 143422, .ofNat 329271, .negSucc 512097, .ofNat 629415, .negSucc 639440, .ofNat 553215, .negSucc 443159, .ofNat 416079, .negSucc 557779, .ofNat 876406, .negSucc 1280684, .ofNat 1615643, .negSucc 1741931, .ofNat 1609920, .negSucc 1279159, .ofNat 873886, .negSucc 511757, .ofNat 255221, .negSucc 107244, .ofNat 37361, .negSucc 10530, .ofNat 2313, .negSucc 371, .ofNat 39, .negSucc 1]
noncomputable def poly11_47_s45 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 7, .ofNat 22, .ofNat 38, .negSucc 565, .ofNat 2582, .negSucc 7652, .ofNat 16718, .negSucc 27777, .ofNat 34041, .negSucc 25201, .negSucc 6852, .ofNat 60622, .negSucc 121916, .ofNat 169806, .negSucc 189294, .ofNat 181782, .negSucc 165187, .ofNat 164254, .negSucc 198544, .ofNat 274231, .negSucc 380599, .ofNat 492078, .negSucc 578380, .ofNat 620001, .negSucc 617168, .ofNat 583149, .negSucc 528921, .ofNat 456101, .negSucc 364263, .ofNat 261418, .negSucc 164248, .ofNat 88471, .negSucc 40093, .ofNat 14979, .negSucc 4492, .ofNat 1041, .negSucc 174, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 23, .ofNat 148, .negSucc 607, .ofNat 1846, .negSucc 4385, .ofNat 8548, .negSucc 14571, .ofNat 24106, .negSucc 42956, .ofNat 82227, .negSucc 153152, .ofNat 254751, .negSucc 362633, .ofNat 432963, .negSucc 426536, .ofNat 338365, .negSucc 207813, .ofNat 97937, .negSucc 57851, .ofNat 93970, .negSucc 166461, .ofNat 210845, .negSucc 173574, .ofNat 44170, .ofNat 135640, .negSucc 294879, .ofNat 374979, .negSucc 360815, .ofNat 280688, .negSucc 180731, .ofNat 96966, .negSucc 43209, .ofNat 15808, .negSucc 4646, .ofNat 1059, .negSucc 175, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s47 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 22, .ofNat 134, .negSucc 510, .ofNat 1405, .negSucc 2898, .ofNat 4497, .negSucc 4886, .ofNat 2177, .ofNat 5699, .negSucc 20978, .ofNat 46069, .negSucc 81877, .ofNat 124002, .negSucc 159965, .ofNat 172634, .negSucc 150673, .ofNat 99426, .negSucc 42682, .ofNat 11581, .negSucc 25590, .ofNat 75664, .negSucc 120137, .ofNat 101073, .ofNat 21304, .negSucc 235046, .ofNat 471356, .negSucc 639169, .ofNat 677986, .negSucc 589834, .ofNat 428849, .negSucc 262167, .ofNat 134534, .negSucc 57491, .ofNat 20164, .negSucc 5670, .ofNat 1233, .negSucc 194, .ofNat 20, .negSucc 0]
noncomputable def poly11_47_s48 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 20, .ofNat 104, .negSucc 287, .ofNat 318, .ofNat 976, .negSucc 6143, .ofNat 18056, .negSucc 36044, .ofNat 50324, .negSucc 39497, .negSucc 22460, .ofNat 148177, .negSucc 316793, .ofNat 469434, .negSucc 532904, .ofNat 464099, .negSucc 286735, .ofNat 91577, .ofNat 5778, .ofNat 72135, .negSucc 314906, .ofNat 616748, .negSucc 823096, .ofNat 814451, .negSucc 578978, .ofNat 220797, .ofNat 106821, .negSucc 293832, .ofNat 323087, .negSucc 251149, .ofNat 152085, .negSucc 73706, .ofNat 28634, .negSucc 8785, .ofNat 2062, .negSucc 348, .ofNat 38, .negSucc 1]
noncomputable def poly11_47_s49 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 36, .ofNat 231, .negSucc 948, .ofNat 2838, .negSucc 6475, .ofNat 11487, .negSucc 15698, .ofNat 15515, .negSucc 7972, .negSucc 6932, .ofNat 26238, .negSucc 47244, .ofNat 71625, .negSucc 106256, .ofNat 158796, .negSucc 230285, .ofNat 310334, .negSucc 379973, .ofNat 422841, .negSucc 437812, .ofNat 441179, .negSucc 451731, .ofNat 468573, .negSucc 463699, .ofNat 401840, .negSucc 273117, .ofNat 108366, .ofNat 38300, .negSucc 124368, .ofNat 141852, .negSucc 113264, .ofNat 70275, .negSucc 34826, .ofNat 13797, .negSucc 4300, .ofNat 1021, .negSucc 173, .ofNat 19, .negSucc 0]
noncomputable def poly11_47_s50 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 51, .ofNat 342, .negSucc 1483, .ofNat 4709, .negSucc 11485, .ofNat 22054, .negSucc 33500, .ofNat 39665, .negSucc 34982, .ofNat 20785, .negSucc 7638, .ofNat 7219, .negSucc 15384, .negSucc 170, .ofNat 91249, .negSucc 296059, .ofNat 600854, .negSucc 928172, .ofNat 1171392, .negSucc 1261294, .ofNat 1218916, .negSucc 1148840, .ofNat 1167667, .negSucc 1316203, .ofNat 1523731, .negSucc 1654478, .ofNat 1600376, .negSucc 1348921, .ofNat 980783, .negSucc 610610, .ofNat 322635, .negSucc 142886, .ofNat 52097, .negSucc 15234, .ofNat 3436, .negSucc 560, .ofNat 59, .negSucc 2]

noncomputable def poly11_47 : ℕ → List ℤ
  | 0 => poly11_47_s0
  | 1 => poly11_47_s1
  | 2 => poly11_47_s2
  | 3 => poly11_47_s3
  | 4 => poly11_47_s4
  | 5 => poly11_47_s5
  | 6 => poly11_47_s6
  | 7 => poly11_47_s7
  | 8 => poly11_47_s8
  | 9 => poly11_47_s9
  | 10 => poly11_47_s10
  | 11 => poly11_47_s11
  | 12 => poly11_47_s12
  | 13 => poly11_47_s13
  | 14 => poly11_47_s14
  | 15 => poly11_47_s15
  | 16 => poly11_47_s16
  | 17 => poly11_47_s17
  | 18 => poly11_47_s18
  | 19 => poly11_47_s19
  | 20 => poly11_47_s20
  | 21 => poly11_47_s21
  | 22 => poly11_47_s22
  | 23 => poly11_47_s23
  | 24 => poly11_47_s24
  | 25 => poly11_47_s25
  | 26 => poly11_47_s26
  | 27 => poly11_47_s27
  | 28 => poly11_47_s28
  | 29 => poly11_47_s29
  | 30 => poly11_47_s30
  | 31 => poly11_47_s31
  | 32 => poly11_47_s32
  | 33 => poly11_47_s33
  | 34 => poly11_47_s34
  | 35 => poly11_47_s35
  | 36 => poly11_47_s36
  | 37 => poly11_47_s37
  | 38 => poly11_47_s38
  | 39 => poly11_47_s39
  | 40 => poly11_47_s40
  | 41 => poly11_47_s41
  | 42 => poly11_47_s42
  | 43 => poly11_47_s43
  | 44 => poly11_47_s44
  | 45 => poly11_47_s45
  | 46 => poly11_47_s46
  | 47 => poly11_47_s47
  | 48 => poly11_47_s48
  | 49 => poly11_47_s49
  | 50 => poly11_47_s50
  | 51 => []
  | 52 => polyD11_47
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit11_47 : OrbitCert where
  a := 11
  b := 47
  k := 1
  n := 51
  node := node11_47
  win := winIdx11_47
  lose := loseIdx11_47
  dist := dist11_47
  poly := poly11_47
  polyD := polyD11_47

theorem orbit11_47_graph : orbit11_47.checkGraph = true := by
  decide +kernel

theorem orbit11_47_harmonic_part1 :
    (List.range' 0 20).all orbit11_47.harmonicAt = true := by
  decide +kernel

theorem orbit11_47_harmonic_part2 :
    (List.range' 20 20).all orbit11_47.harmonicAt = true := by
  decide +kernel

theorem orbit11_47_harmonic_part3 :
    (List.range' 40 11).all orbit11_47.harmonicAt = true := by
  decide +kernel

theorem orbit11_47_harmonic : ∀ i < orbit11_47.n, orbit11_47.harmonicAt i = true := by
  intro i hi
  have hn : orbit11_47.n = 51 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 51)) with h | h | h
  · exact range'_all_apply orbit11_47_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit11_47_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit11_47_harmonic_part3 (by omega) (by omega)

theorem orbit11_47_excess :
    zpolyEq (orbit11_47.excessPoly 19 28 7)
      (zpolyShift 6 (zpolyMulOneSub2W polyR11_47)) = true := by
  decide +kernel

theorem polyR11_47_bern : bernCert polyR11_47 bernR11_47 = true := by
  decide +kernel

theorem polyD11_47_bern : bernCert polyD11_47 bernD11_47 = true := by
  decide +kernel

theorem polyR11_47_quarter : homogQuarter polyR11_47 = (17311556907096394068, 34) := by
  decide +kernel

theorem polyD11_47_quarter : homogQuarter polyD11_47 = (320830123934201962097212, 41) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{11/47} ⊆ S_{11/47}`: the cap is obstructed. -/
theorem coarseGrid_subset_11_47 :
    CoarseGrid 47 ⊆ ReachableOneSubL ((11 : ℝ) / 47) := by
  have hmem : (11, 47) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (11, 47) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 11/47`. -/
theorem no_schweinsberg_11_47 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((11 : ℝ) / 47) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 11) (b := 47)
    (by omega) (by omega) coarseGrid_subset_11_47

theorem fortune_11_47_mem :
    ((31 : ℝ) / 94) ∈ Set.Ioo ((11 : ℝ) / 47) (1 - ((11 : ℝ) / 47)) := by
  constructor <;> norm_num

theorem stake_11_47_lt_boldStake :
    ((10 : ℝ) / 47) < boldStake ((11 : ℝ) / 47) ((31 : ℝ) / 94) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_11_47 :
    IsValidStake ((11 : ℝ) / 47) ((31 : ℝ) / 94) ((10 : ℝ) / 47) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR11_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR11_47 w :=
  zpolyEval_pos_of_bernCert polyR11_47_bern hw

lemma polyD11_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD11_47 w :=
  zpolyEval_pos_of_bernCert polyD11_47_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 11/47` at
`(31/94, 10/47)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_11_47_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 47) w Q) :
    bellmanExcess w Q ((31 : ℝ) / 94) ((10 : ℝ) / 47) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR11_47 w / zpolyEval polyD11_47 w :=
  orbit11_47.excess_eq orbit11_47_graph orbit11_47_harmonic
    (ix := 19) (ip := 28) (im := 7) (by decide) (by decide) (by decide)
    orbit11_47_excess
    (by rw [show orbit11_47.a = 11 from rfl, show orbit11_47.b = 47 from rfl]; norm_num)
    (by rw [show orbit11_47.node 19 = 31 from rfl, show orbit11_47.M = 94 from rfl]; norm_num)
    (by rw [show orbit11_47.node 28 = 51 from rfl, show orbit11_47.M = 94 from rfl]; norm_num)
    (by rw [show orbit11_47.node 7 = 11 from rfl, show orbit11_47.M = 94 from rfl]; norm_num)
    hw (polyD11_47_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_11_47_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((11 : ℝ) / 47) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((31 : ℝ) / 94) ((10 : ℝ) / 47) =
      8655778453548197034 / 80207530983550490524303 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_11_47_eq_rat hw hQ, zpolyEval_quarter polyR11_47_quarter,
    zpolyEval_quarter polyD11_47_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `10/47` strictly beats bold play at `31/94`. -/
theorem bellmanExcess_11_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 47) w Q) :
    0 < bellmanExcess w Q ((31 : ℝ) / 94) ((10 : ℝ) / 47) := by
  rw [bellmanExcess_11_47_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR11_47_pos hw
  have hD_pos := polyD11_47_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (11/47) w` has strictly positive
one-step Bellman excess at `(31/94, 10/47)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_11_47_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((11 : ℝ) / 47) w) ((31 : ℝ) / 94) ((10 : ℝ) / 47) :=
  bellmanExcess_11_47_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 11/47` (used in `Sturm50`). -/
theorem witness_11_47 :
    ∃ x s : ℝ, x ∈ DyadicOver 47 ∧ s ∈ DyadicOver 47 ∧
      0 < s ∧ s < boldStake ((11 : ℝ) / 47) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 47) w) x s :=
  ⟨((31 : ℝ) / 94), ((10 : ℝ) / 47),
    ⟨1, 31, by push_cast; norm_num⟩,
    ⟨1, 20, by push_cast; norm_num⟩,
    by norm_num, stake_11_47_lt_boldStake, fun _ hw => boldValue_11_47_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 11/47` (used in `Sturm50`). -/
theorem valid_witness_11_47 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((11 : ℝ) / 47) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 47) w) x s :=
  ⟨((31 : ℝ) / 94), ⟨by norm_num, by norm_num⟩, ((10 : ℝ) / 47), isValidStake_11_47,
    fun _ hw => boldValue_11_47_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

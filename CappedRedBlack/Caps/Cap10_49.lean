module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 10/49`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 29/98` and stake `s = 19/98` (bold stake `10/49`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 53 states `node i / 98`
(`98 = 2^1 · 49`). Each state's bold value is `poly i / D` with `D` of degree
48; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 43. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node10_49 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 24
  | 13 => 26
  | 14 => 28
  | 15 => 29
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 44
  | 24 => 46
  | 25 => 48
  | 26 => 49
  | 27 => 50
  | 28 => 52
  | 29 => 54
  | 30 => 56
  | 31 => 58
  | 32 => 60
  | 33 => 62
  | 34 => 64
  | 35 => 66
  | 36 => 68
  | 37 => 69
  | 38 => 70
  | 39 => 72
  | 40 => 74
  | 41 => 76
  | 42 => 78
  | 43 => 80
  | 44 => 82
  | 45 => 84
  | 46 => 86
  | 47 => 88
  | 48 => 89
  | 49 => 90
  | 50 => 92
  | 51 => 94
  | 52 => 96
  | 53 => 0
  | 54 => 98
  | _ => 0

noncomputable def winIdx10_49 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 9
  | 5 => 10
  | 6 => 12
  | 7 => 14
  | 8 => 17
  | 9 => 19
  | 10 => 21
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
  | 34 => 45
  | 35 => 46
  | 36 => 47
  | 37 => 48
  | 38 => 49
  | 39 => 50
  | 40 => 51
  | 41 => 52
  | 42 => 54
  | 43 => 54
  | 44 => 54
  | 45 => 54
  | 46 => 54
  | 47 => 54
  | 48 => 54
  | 49 => 54
  | 50 => 54
  | 51 => 54
  | 52 => 54
  | _ => 53

noncomputable def loseIdx10_49 : ℕ → ℕ
  | 0 => 53
  | 1 => 53
  | 2 => 53
  | 3 => 53
  | 4 => 53
  | 5 => 53
  | 6 => 53
  | 7 => 53
  | 8 => 53
  | 9 => 53
  | 10 => 53
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 3
  | 15 => 4
  | 16 => 5
  | 17 => 6
  | 18 => 7
  | 19 => 8
  | 20 => 9
  | 21 => 10
  | 22 => 11
  | 23 => 12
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
  | 39 => 28
  | 40 => 29
  | 41 => 30
  | 42 => 31
  | 43 => 33
  | 44 => 35
  | 45 => 38
  | 46 => 40
  | 47 => 42
  | 48 => 43
  | 49 => 44
  | 50 => 46
  | 51 => 49
  | 52 => 51
  | _ => 53

noncomputable def dist10_49 : ℕ → ℕ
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
  | 11 => 2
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
  | 22 => 3
  | 23 => 3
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
  | 48 => 1
  | 49 => 1
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | _ => 0

/-- Common denominator `D` (degree 48) of every orbit value. -/
noncomputable def polyD10_49 : List ℤ := [.ofNat 1, .negSucc 19, .ofNat 199, .negSucc 1297, .ofNat 6178, .negSucc 22621, .ofNat 65379, .negSucc 149795, .ofNat 265316, .negSucc 326275, .ofNat 128065, .ofNat 628436, .negSucc 2188496, .ofNat 4497160, .negSucc 6994441, .ofNat 8631334, .negSucc 8185831, .ofNat 4779810, .ofNat 1628352, .negSucc 10007580, .ofNat 18423776, .negSucc 24624794, .ofNat 26858351, .negSucc 24564860, .ofNat 18583057, .negSucc 10750796, .ofNat 3129267, .ofNat 2737471, .negSucc 6209244, .ofNat 7511123, .negSucc 7398968, .ofNat 6730478, .negSucc 6119346, .ofNat 5781632, .negSucc 5592523, .ofNat 5283099, .negSucc 4655971, .ofNat 3708363, .negSucc 2614892, .ofNat 1608209, .negSucc 851478, .ofNat 382875, .negSucc 143914, .ofNat 44319, .negSucc 10880, .ofNat 2047, .negSucc 276, .ofNat 24, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 43). -/
noncomputable def polyR10_49 : List ℤ := [.ofNat 1, .negSucc 19, .ofNat 195, .negSucc 1223, .ofNat 5501, .negSucc 18585, .ofNat 47933, .negSucc 92195, .ofNat 116530, .negSucc 25294, .negSucc 332248, .ofNat 1084701, .negSucc 2197413, .ofNat 3349197, .negSucc 3938427, .ofNat 3271389, .negSucc 881276, .negSucc 3149098, .ofNat 8017460, .negSucc 12331824, .ofNat 14587822, .negSucc 13827069, .ofNat 10123435, .negSucc 4596709, .negSucc 1057759, .ofNat 5257046, .negSucc 7100074, .ofNat 6593870, .negSucc 4489539, .ofNat 1855163, .ofNat 381550, .negSucc 1716400, .ofNat 2108126, .negSucc 1833620, .ofNat 1272539, .negSucc 727561, .ofNat 344655, .negSucc 134390, .ofNat 42484, .negSucc 10624, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]

noncomputable def bernR10_49 : List ℕ := [695731023, 34665090448, 846711760208, 13510960577408, 158363930085552, 1453505450843520, 10874779749920448, 68172259574017920, 365274152426133504, 1698081147042201088, 6928888740357807104, 25044795824667734016, 80782378546566262784, 233911564635662860288, 610989478317824983040, 1445387979607558193152, 3106718502419245826048, 6082878597896511029248, 10871516658356121501696, 17763002458121143582720, 26562334791120229236736, 36377966796304881287168, 45641546922789068341248, 52455659685490349572096, 55198531450150951321600, 53135844811125993504768, 46731993625575320190976, 37484863881716934115328, 27361999515956677705728, 18125322620336542318592, 10858998450001620762624, 5859434994274758819840, 2833279528289601323008, 1220158550110499766272, 464467399732684128256, 154823899510363652096, 44662327109566332928, 10981831016200536064, 2255853713056858112, 376550296920260608, 49053611761598464, 4677322464559104, 290271069732864, 8796093022208]

noncomputable def bernD10_49 : List ℕ := [255022352739, 12241072931472, 290265397277748, 4530475048828920, 52325352002362512, 476670741701931744, 3565122619079090112, 22500401614988406144, 122232937074155065088, 580184423783831446016, 2434257794022221403136, 9111517604746122139648, 30652492205944465301504, 93245296626579835281408, 257777031746773906161664, 650300291660659695812608, 1502193048861901515980800, 3186490769602016960053248, 6221413700171496102821888, 11201588515082918604308480, 18626926727581861074173952, 28640454944559126703767552, 40753365621688733699932160, 53694579455629778483150848, 65523374944264937759834112, 74055411167054945459372032, 77497808770519715230515200, 75050167017131587569451008, 67201265393301900601851904, 55573882272295385091276800, 42383433554403296605634560, 29755421568620564007878656, 19187743335428100783603712, 11334992186264919027482624, 6114896370816340438548480, 3001232966165750416932864, 1334184928210987228594176, 534348437063611879260160, 191577126374235608973312, 61009353015289473662976, 17093411655608996724736, 4163331388977541283840, 868109848755472171008, 151859708177258905600, 21675297240952864768, 2424132868176347136, 199213914766966784, 10696049115004928, 281474976710656]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly10_49_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 32, .ofNat 265, .negSucc 1338, .ofNat 4570, .negSucc 10056, .ofNat 8384, .ofNat 36808, .negSucc 205741, .ofNat 609748, .negSucc 1318771, .ofNat 2245475, .negSucc 3074871, .ofNat 3342554, .negSucc 2661921, .ofNat 959434, .ofNat 1445205, .negSucc 3945997, .ofNat 5848784, .negSucc 6571526, .ofNat 5824460, .negSucc 3736735, .ofNat 843844, .ofNat 2106456, .negSucc 4440288, .ofNat 5776771, .negSucc 6082834, .ofNat 5580677, .negSucc 4595511, .ofNat 3432274, .negSucc 2319660, .ofNat 1402272, .negSucc 745120, .ofNat 340933, .negSucc 131323, .ofNat 41516, .negSucc 10442, .ofNat 2004, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 32, .ofNat 265, .negSucc 1338, .ofNat 4570, .negSucc 10056, .ofNat 8384, .ofNat 36808, .negSucc 205741, .ofNat 609748, .negSucc 1318771, .ofNat 2245475, .negSucc 3074871, .ofNat 3342554, .negSucc 2661921, .ofNat 959434, .ofNat 1445205, .negSucc 3945997, .ofNat 5848784, .negSucc 6571526, .ofNat 5824460, .negSucc 3736735, .ofNat 843844, .ofNat 2106456, .negSucc 4440288, .ofNat 5776771, .negSucc 6082834, .ofNat 5580677, .negSucc 4595511, .ofNat 3432274, .negSucc 2319660, .ofNat 1402272, .negSucc 745120, .ofNat 340933, .negSucc 131323, .ofNat 41516, .negSucc 10442, .ofNat 2004, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 125, .negSucc 613, .ofNat 2021, .negSucc 4142, .ofNat 2060, .ofNat 21733, .negSucc 103590, .ofNat 287789, .negSucc 582260, .ofNat 890829, .negSucc 977207, .ofNat 533394, .ofNat 635770, .negSucc 2415389, .ofNat 4333737, .negSucc 5744041, .ofNat 6138706, .negSucc 5396629, .ofNat 3821897, .negSucc 1977073, .ofNat 419738, .ofNat 526899, .negSucc 869751, .ofNat 873577, .negSucc 872170, .ofNat 1075361, .negSucc 1475014, .ofNat 1886939, .negSucc 2089125, .ofNat 1965938, .negSucc 1567794, .ofNat 1057939, .negSucc 601852, .ofNat 286668, .negSucc 113069, .ofNat 36327, .negSucc 9275, .ofNat 1813, .negSucc 254, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 32, .ofNat 265, .negSucc 1338, .ofNat 4570, .negSucc 10056, .ofNat 8384, .ofNat 36808, .negSucc 205741, .ofNat 609748, .negSucc 1318771, .ofNat 2245475, .negSucc 3074871, .ofNat 3342554, .negSucc 2661921, .ofNat 959434, .ofNat 1445205, .negSucc 3945997, .ofNat 5848784, .negSucc 6571526, .ofNat 5824460, .negSucc 3736735, .ofNat 843844, .ofNat 2106456, .negSucc 4440288, .ofNat 5776771, .negSucc 6082834, .ofNat 5580677, .negSucc 4595511, .ofNat 3432274, .negSucc 2319660, .ofNat 1402272, .negSucc 745120, .ofNat 340933, .negSucc 131323, .ofNat 41516, .negSucc 10442, .ofNat 2004, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 74, .ofNat 705, .negSucc 4380, .ofNat 20084, .negSucc 71943, .ofNat 208330, .negSucc 497774, .ofNat 991915, .negSucc 1648995, .ofNat 2249394, .negSucc 2372457, .ofNat 1501658, .ofNat 731979, .negSucc 4243471, .ofNat 8276535, .negSucc 11459955, .ofNat 12249615, .negSucc 9641834, .ofNat 3770816, .ofNat 4042353, .negSucc 11884180, .ofNat 18104225, .negSucc 21880127, .ofNat 23230916, .negSucc 22652430, .ofNat 20734175, .negSucc 17978775, .ofNat 14803267, .negSucc 11578967, .ofNat 8614311, .negSucc 6101390, .ofNat 4099925, .negSucc 2582442, .ofNat 1493348, .negSucc 772492, .ofNat 347864, .negSucc 132732, .ofNat 41729, .negSucc 10463, .ofNat 2005, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 144, .negSucc 793, .ofNat 3140, .negSucc 9218, .ofNat 19747, .negSucc 26700, .ofNat 474, .ofNat 119640, .negSucc 412852, .ofNat 926493, .negSucc 1598162, .ofNat 2196481, .negSucc 2338716, .ofNat 1612734, .ofNat 226218, .negSucc 3062040, .ofNat 6328234, .negSucc 9108096, .ofNat 10437171, .negSucc 9696344, .ofNat 6896585, .negSucc 2703333, .negSucc 1796751, .ofNat 5462249, .negSucc 7458912, .ofNat 7512179, .negSucc 5963185, .ofNat 3587933, .negSucc 1252180, .negSucc 423933, .ofNat 1230549, .negSucc 1318228, .ofNat 1011815, .negSucc 615542, .ofNat 304697, .negSucc 122924, .ofNat 39951, .negSucc 10221, .ofNat 1983, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 125, .negSucc 613, .ofNat 2021, .negSucc 4142, .ofNat 2060, .ofNat 21733, .negSucc 103590, .ofNat 287789, .negSucc 582260, .ofNat 890829, .negSucc 977207, .ofNat 533394, .ofNat 635770, .negSucc 2415389, .ofNat 4333737, .negSucc 5744041, .ofNat 6138706, .negSucc 5396629, .ofNat 3821897, .negSucc 1977073, .ofNat 419738, .ofNat 526899, .negSucc 869751, .ofNat 873577, .negSucc 872170, .ofNat 1075361, .negSucc 1475014, .ofNat 1886939, .negSucc 2089125, .ofNat 1965938, .negSucc 1567794, .ofNat 1057939, .negSucc 601852, .ofNat 286668, .negSucc 113069, .ofNat 36327, .negSucc 9275, .ofNat 1813, .negSucc 254, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 35, .ofNat 324, .negSucc 1913, .ofNat 8237, .negSucc 27122, .ofNat 69644, .negSucc 137964, .ofNat 196031, .negSucc 133229, .negSucc 241621, .ofNat 1128418, .negSucc 2579216, .ofNat 4335454, .negSucc 5797013, .ofNat 6213794, .negSucc 5036903, .ofNat 2222653, .ofNat 1713765, .negSucc 5925842, .ofNat 9576506, .negSucc 12077621, .ofNat 13151768, .negSucc 12802654, .ofNat 11296567, .negSucc 9140896, .ofNat 6969420, .negSucc 5315425, .ofNat 4391039, .negSucc 4031754, .ofNat 3854346, .negSucc 3515387, .ofNat 2892442, .negSucc 2089181, .ofNat 1306481, .negSucc 700439, .ofNat 318608, .negSucc 121319, .ofNat 37966, .negSucc 9511, .ofNat 1835, .negSucc 255, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 32, .ofNat 265, .negSucc 1338, .ofNat 4570, .negSucc 10056, .ofNat 8384, .ofNat 36808, .negSucc 205741, .ofNat 609748, .negSucc 1318771, .ofNat 2245475, .negSucc 3074871, .ofNat 3342554, .negSucc 2661921, .ofNat 959434, .ofNat 1445205, .negSucc 3945997, .ofNat 5848784, .negSucc 6571526, .ofNat 5824460, .negSucc 3736735, .ofNat 843844, .ofNat 2106456, .negSucc 4440288, .ofNat 5776771, .negSucc 6082834, .ofNat 5580677, .negSucc 4595511, .ofNat 3432274, .negSucc 2319660, .ofNat 1402272, .negSucc 745120, .ofNat 340933, .negSucc 131323, .ofNat 41516, .negSucc 10442, .ofNat 2004, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 74, .ofNat 705, .negSucc 4380, .ofNat 20084, .negSucc 71943, .ofNat 208330, .negSucc 497774, .ofNat 991915, .negSucc 1648995, .ofNat 2249394, .negSucc 2372457, .ofNat 1501658, .ofNat 731979, .negSucc 4243471, .ofNat 8276535, .negSucc 11459955, .ofNat 12249615, .negSucc 9641834, .ofNat 3770816, .ofNat 4042353, .negSucc 11884180, .ofNat 18104225, .negSucc 21880127, .ofNat 23230916, .negSucc 22652430, .ofNat 20734175, .negSucc 17978775, .ofNat 14803267, .negSucc 11578967, .ofNat 8614311, .negSucc 6101390, .ofNat 4099925, .negSucc 2582442, .ofNat 1493348, .negSucc 772492, .ofNat 347864, .negSucc 132732, .ofNat 41729, .negSucc 10463, .ofNat 2005, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 144, .negSucc 793, .ofNat 3140, .negSucc 9218, .ofNat 19747, .negSucc 26700, .ofNat 474, .ofNat 119640, .negSucc 412852, .ofNat 926493, .negSucc 1598162, .ofNat 2196481, .negSucc 2338716, .ofNat 1612734, .ofNat 226218, .negSucc 3062040, .ofNat 6328234, .negSucc 9108096, .ofNat 10437171, .negSucc 9696344, .ofNat 6896585, .negSucc 2703333, .negSucc 1796751, .ofNat 5462249, .negSucc 7458912, .ofNat 7512179, .negSucc 5963185, .ofNat 3587933, .negSucc 1252180, .negSucc 423933, .ofNat 1230549, .negSucc 1318228, .ofNat 1011815, .negSucc 615542, .ofNat 304697, .negSucc 122924, .ofNat 39951, .negSucc 10221, .ofNat 1983, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 146, .negSucc 834, .ofNat 3558, .negSucc 12018, .ofNat 33507, .negSucc 79237, .ofNat 161570, .negSucc 284662, .ofNat 424407, .negSucc 498664, .ofNat 346852, .ofNat 239918, .negSucc 1404746, .ofNat 3059437, .negSucc 4785126, .ofNat 5920298, .negSucc 5832680, .ofNat 4220804, .negSucc 1270402, .negSucc 2386802, .ofNat 5849656, .negSucc 8192548, .ofNat 8744967, .negSucc 7338676, .ofNat 4398971, .negSucc 793829, .negSucc 2506095, .ofNat 4782794, .negSucc 5766899, .ofNat 5611036, .negSucc 4709861, .ofNat 3497174, .negSucc 2313342, .ofNat 1358357, .negSucc 700519, .ofNat 312438, .negSucc 118220, .ofNat 37067, .negSucc 9343, .ofNat 1816, .negSucc 254, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 125, .negSucc 613, .ofNat 2021, .negSucc 4142, .ofNat 2060, .ofNat 21733, .negSucc 103590, .ofNat 287789, .negSucc 582260, .ofNat 890829, .negSucc 977207, .ofNat 533394, .ofNat 635770, .negSucc 2415389, .ofNat 4333737, .negSucc 5744041, .ofNat 6138706, .negSucc 5396629, .ofNat 3821897, .negSucc 1977073, .ofNat 419738, .ofNat 526899, .negSucc 869751, .ofNat 873577, .negSucc 872170, .ofNat 1075361, .negSucc 1475014, .ofNat 1886939, .negSucc 2089125, .ofNat 1965938, .negSucc 1567794, .ofNat 1057939, .negSucc 601852, .ofNat 286668, .negSucc 113069, .ofNat 36327, .negSucc 9275, .ofNat 1813, .negSucc 254, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 106, .negSucc 434, .ofNat 915, .ofNat 873, .negSucc 15701, .ofNat 72899, .negSucc 227420, .ofNat 546959, .negSucc 1063934, .ofNat 1701521, .negSucc 2218298, .ofNat 2229688, .negSucc 1334455, .negSucc 682496, .ofNat 3652976, .negSucc 6946679, .ofNat 9609563, .negSucc 10722531, .ofNat 9825681, .negSucc 7159745, .ofNat 3566167, .negSucc 104750, .negSucc 2391216, .ofNat 3602813, .negSucc 3747935, .ofNat 3364793, .negSucc 2991019, .ofNat 2911418, .negSucc 3088470, .ofNat 3274452, .negSucc 3210903, .ofNat 2792965, .negSucc 2111968, .ofNat 1372008, .negSucc 758157, .ofNat 352472, .negSucc 135965, .ofNat 42716, .negSucc 10646, .ofNat 2025, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 35, .ofNat 324, .negSucc 1913, .ofNat 8237, .negSucc 27122, .ofNat 69644, .negSucc 137964, .ofNat 196031, .negSucc 133229, .negSucc 241621, .ofNat 1128418, .negSucc 2579216, .ofNat 4335454, .negSucc 5797013, .ofNat 6213794, .negSucc 5036903, .ofNat 2222653, .ofNat 1713765, .negSucc 5925842, .ofNat 9576506, .negSucc 12077621, .ofNat 13151768, .negSucc 12802654, .ofNat 11296567, .negSucc 9140896, .ofNat 6969420, .negSucc 5315425, .ofNat 4391039, .negSucc 4031754, .ofNat 3854346, .negSucc 3515387, .ofNat 2892442, .negSucc 2089181, .ofNat 1306481, .negSucc 700439, .ofNat 318608, .negSucc 121319, .ofNat 37966, .negSucc 9511, .ofNat 1835, .negSucc 255, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 35, .ofNat 326, .negSucc 1952, .ofNat 8615, .negSucc 29533, .ofNat 80964, .negSucc 179476, .ofNat 319204, .negSucc 435400, .ofNat 378449, .ofNat 62094, .negSucc 1060549, .ofNat 2613367, .negSucc 4426047, .ofNat 5897992, .negSucc 6229221, .ofNat 4638836, .negSucc 673719, .negSucc 5460022, .ofNat 12712138, .negSucc 19363514, .ofNat 23624979, .negSucc 24426103, .ofNat 21959648, .negSucc 17632586, .ofNat 13402600, .negSucc 10839480, .ofNat 10427717, .negSucc 11493351, .ofNat 12747411, .negSucc 13054511, .ofNat 11952125, .negSucc 9697559, .ofNat 6954969, .negSucc 4396230, .ofNat 2436147, .negSucc 1173698, .ofNat 486004, .negSucc 170348, .ofNat 49534, .negSucc 11623, .ofNat 2115, .negSucc 279, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 34, .ofNat 307, .negSucc 1776, .ofNat 7572, .negSucc 25176, .ofNat 67744, .negSucc 151373, .ofNat 286909, .negSucc 470508, .ofNat 680807, .negSucc 883472, .ofNat 1031638, .negSucc 1052221, .ofNat 829745, .negSucc 214400, .negSucc 933721, .ofNat 2675790, .negSucc 4911603, .ofNat 7294435, .negSucc 9199826, .ofNat 9847096, .negSucc 8603446, .ofNat 5335896, .negSucc 587153, .negSucc 4551977, .ofNat 8816830, .negSucc 11216951, .ofNat 11372691, .negSucc 9604583, .ofNat 6741879, .negSucc 3751678, .ofNat 1376344, .ofNat 61710, .negSucc 639793, .ofNat 662638, .negSucc 457683, .ofNat 242832, .negSucc 102325, .ofNat 34298, .negSucc 8999, .ofNat 1789, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 32, .ofNat 265, .negSucc 1338, .ofNat 4570, .negSucc 10056, .ofNat 8384, .ofNat 36808, .negSucc 205741, .ofNat 609748, .negSucc 1318771, .ofNat 2245475, .negSucc 3074871, .ofNat 3342554, .negSucc 2661921, .ofNat 959434, .ofNat 1445205, .negSucc 3945997, .ofNat 5848784, .negSucc 6571526, .ofNat 5824460, .negSucc 3736735, .ofNat 843844, .ofNat 2106456, .negSucc 4440288, .ofNat 5776771, .negSucc 6082834, .ofNat 5580677, .negSucc 4595511, .ofNat 3432274, .negSucc 2319660, .ofNat 1402272, .negSucc 745120, .ofNat 340933, .negSucc 131323, .ofNat 41516, .negSucc 10442, .ofNat 2004, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 53, .ofNat 485, .negSucc 2860, .ofNat 12348, .negSucc 41219, .ofNat 109875, .negSucc 238275, .ofNat 424671, .negSucc 624591, .ofNat 758437, .negSucc 762361, .ofNat 649890, .negSucc 519544, .ofNat 483802, .negSucc 579401, .ofNat 742821, .negSucc 855397, .ofNat 785044, .negSucc 388298, .negSucc 468317, .ofNat 1809022, .negSucc 3428977, .ofNat 4892452, .negSucc 5716766, .ofNat 5647966, .negSucc 4833088, .ofNat 3747399, .negSucc 2910908, .ofNat 2590884, .negSucc 2694383, .ofNat 2898442, .negSucc 2890336, .ofNat 2543301, .negSucc 1939489, .ofNat 1270487, .negSucc 708934, .ofNat 333353, .negSucc 130185, .ofNat 41407, .negSucc 10437, .ofNat 2004, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 74, .ofNat 705, .negSucc 4380, .ofNat 20084, .negSucc 71943, .ofNat 208330, .negSucc 497774, .ofNat 991915, .negSucc 1648995, .ofNat 2249394, .negSucc 2372457, .ofNat 1501658, .ofNat 731979, .negSucc 4243471, .ofNat 8276535, .negSucc 11459955, .ofNat 12249615, .negSucc 9641834, .ofNat 3770816, .ofNat 4042353, .negSucc 11884180, .ofNat 18104225, .negSucc 21880127, .ofNat 23230916, .negSucc 22652430, .ofNat 20734175, .negSucc 17978775, .ofNat 14803267, .negSucc 11578967, .ofNat 8614311, .negSucc 6101390, .ofNat 4099925, .negSucc 2582442, .ofNat 1493348, .negSucc 772492, .ofNat 347864, .negSucc 132732, .ofNat 41729, .negSucc 10463, .ofNat 2005, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 165, .negSucc 1014, .ofNat 4681, .negSucc 17174, .ofNat 51998, .negSucc 133028, .ofNat 292029, .negSucc 554566, .ofNat 910942, .negSucc 1277251, .ofNat 1464106, .negSucc 1181276, .ofNat 109150, .ofNat 1946541, .negSucc 4842705, .ofNat 7927095, .negSucc 10063994, .ofNat 9976308, .negSucc 6833129, .ofNat 770001, .ofNat 7032049, .negSucc 14826184, .ofNat 21053066, .negSucc 24891587, .ofNat 26323762, .negSucc 25810572, .ofNat 23903082, .negSucc 21044470, .ofNat 17587525, .negSucc 13882758, .ofNat 10297642, .negSucc 7148781, .ofNat 4624925, .negSucc 2768872, .ofNat 1515907, .negSucc 746076, .ofNat 323128, .negSucc 120175, .ofNat 37329, .negSucc 9366, .ofNat 1817, .negSucc 254, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 144, .negSucc 793, .ofNat 3140, .negSucc 9218, .ofNat 19747, .negSucc 26700, .ofNat 474, .ofNat 119640, .negSucc 412852, .ofNat 926493, .negSucc 1598162, .ofNat 2196481, .negSucc 2338716, .ofNat 1612734, .ofNat 226218, .negSucc 3062040, .ofNat 6328234, .negSucc 9108096, .ofNat 10437171, .negSucc 9696344, .ofNat 6896585, .negSucc 2703333, .negSucc 1796751, .ofNat 5462249, .negSucc 7458912, .ofNat 7512179, .negSucc 5963185, .ofNat 3587933, .negSucc 1252180, .negSucc 423933, .ofNat 1230549, .negSucc 1318228, .ofNat 1011815, .negSucc 615542, .ofNat 304697, .negSucc 122924, .ofNat 39951, .negSucc 10221, .ofNat 1983, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 146, .negSucc 834, .ofNat 3556, .negSucc 11983, .ofNat 33209, .negSucc 77633, .ofNat 155661, .negSucc 270035, .ofNat 405966, .negSucc 527088, .ofNat 589402, .negSucc 575571, .ofNat 523773, .negSucc 504809, .ofNat 535220, .negSucc 497127, .ofNat 171795, .ofNat 599448, .negSucc 1756173, .ofNat 3004400, .negSucc 3945125, .ofNat 4227762, .negSucc 3651019, .ofNat 2222519, .negSucc 181608, .negSucc 2056441, .ofNat 4040649, .negSucc 5434265, .ofNat 6092706, .negSucc 6052475, .ofNat 5466327, .negSucc 4530611, .ofNat 3438592, .negSucc 2363575, .ofNat 1446873, .negSucc 773615, .ofNat 354036, .negSucc 135772, .ofNat 42615, .negSucc 10630, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 125, .negSucc 615, .ofNat 2056, .negSucc 4440, .ofNat 3664, .ofNat 15824, .negSucc 88963, .ofNat 269348, .negSucc 610684, .ofNat 1133379, .negSucc 1792697, .ofNat 2461914, .negSucc 2928476, .ofNat 2904957, .negSucc 2083688, .ofNat 260434, .ofNat 2517350, .negSucc 5882400, .ofNat 9213100, .negSucc 11771855, .ofNat 12840049, .negSucc 11869087, .ofNat 8691444, .negSucc 3707002, .negSucc 2134782, .ofNat 7622106, .negSucc 11692074, .ofNat 13746545, .negSucc 13752637, .ofNat 12142127, .negSucc 9595580, .ofNat 6809874, .negSucc 4323785, .ofNat 2434061, .negSucc 1199123, .ofNat 508584, .negSucc 182115, .ofNat 53772, .negSucc 12701, .ofNat 2302, .negSucc 299, .ofNat 25, .negSucc 0]
noncomputable def poly10_49_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 14, .ofNat 105, .negSucc 417, .ofNat 774, .ofNat 1612, .negSucc 18336, .ofNat 79063, .negSucc 233623, .ofNat 527286, .negSucc 938610, .ofNat 1310141, .negSucc 1348248, .ofNat 756598, .ofNat 533581, .negSucc 2193098, .ofNat 3550600, .negSucc 3895519, .ofNat 2860436, .negSucc 644752, .negSucc 2057066, .ofNat 4375590, .negSucc 5652359, .ofNat 5694220, .negSucc 4788028, .ofNat 3495652, .negSucc 2351284, .ofNat 1621464, .negSucc 1245271, .ofNat 963886, .negSucc 538094, .negSucc 87501, .ofNat 765161, .negSucc 1262098, .ofNat 1421764, .negSucc 1253725, .ofNat 901634, .negSucc 536048, .ofNat 263772, .negSucc 106680, .ofNat 34956, .negSucc 9063, .ofNat 1792, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 35, .ofNat 322, .negSucc 1878, .ofNat 7939, .negSucc 25518, .ofNat 63735, .negSucc 123337, .ofNat 177590, .negSucc 161653, .ofNat 928, .ofNat 312928, .negSucc 650696, .ofNat 771207, .negSucc 476666, .negSucc 203631, .ofNat 967572, .negSucc 1398702, .ofNat 1227994, .negSucc 534639, .negSucc 218275, .ofNat 342689, .ofNat 755781, .negSucc 3241458, .ofNat 6715987, .negSucc 10403508, .ofNat 13516165, .negSucc 15532485, .ofNat 16250645, .negSucc 15695266, .ofNat 14030535, .negSucc 11543173, .ofNat 8644377, .negSucc 5811114, .ofNat 3453874, .negSucc 1786493, .ofNat 790865, .negSucc 294159, .ofNat 89925, .negSucc 21958, .ofNat 4114, .negSucc 554, .ofNat 48, .negSucc 1]
noncomputable def poly10_49_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 35, .ofNat 322, .negSucc 1873, .ofNat 7835, .negSucc 24447, .ofNat 56499, .negSucc 87448, .ofNat 38930, .ofNat 270704, .negSucc 1111240, .ofNat 2703005, .negSucc 4958939, .ofNat 7235219, .negSucc 8300163, .ofNat 6667671, .negSucc 1253770, .negSucc 7881170, .ofNat 19062771, .negSucc 29169593, .ofNat 34603588, .negSucc 32776165, .ofNat 23353442, .negSucc 8499569, .negSucc 8028757, .ofNat 22351766, .negSucc 31708443, .ofNat 35043866, .negSucc 32958888, .ofNat 27219599, .negSucc 20034631, .ofNat 13327723, .negSucc 8241153, .ofNat 5018142, .negSucc 3246346, .ofNat 2286137, .negSucc 1639643, .ofNat 1092142, .negSucc 634352, .ofNat 310248, .negSucc 124927, .ofNat 40569, .negSucc 10353, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 35, .ofNat 325, .negSucc 1937, .ofNat 8510, .negSucc 29110, .ofNat 80103, .negSucc 180339, .ofNat 333357, .negSucc 497683, .ofNat 561641, .negSucc 350979, .negSucc 307707, .ofNat 1472434, .negSucc 2964898, .ofNat 4320797, .negSucc 4885172, .ofNat 4062306, .negSucc 1623344, .negSucc 2095839, .ofNat 6236504, .negSucc 9698171, .ofNat 11530069, .negSucc 11257033, .ofNat 9012765, .negSucc 5458559, .ofNat 1557829, .ofNat 1704210, .negSucc 3598400, .ofNat 3870781, .negSucc 2809239, .ofNat 1088435, .ofNat 548097, .negSucc 1592772, .ofNat 1908984, .negSucc 1667405, .ofNat 1169674, .negSucc 677407, .ofNat 325296, .negSucc 128577, .ofNat 41173, .negSucc 10415, .ofNat 2003, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 33, .ofNat 282, .negSucc 1479, .ofNat 5309, .negSucc 12691, .ofNat 14548, .ofNat 30605, .negSucc 225414, .ofNat 735072, .negSucc 1710151, .ofNat 3115525, .negSucc 4547961, .ofNat 5210591, .negSucc 4172523, .ofNat 857058, .ofNat 4496365, .negSucc 10695124, .ofNat 15926563, .negSucc 18454274, .ofNat 17359796, .negSucc 12955262, .ofNat 6642815, .negSucc 290355, .negSucc 4547449, .ofNat 7173422, .negSucc 7826163, .ofNat 7326425, .negSucc 6543043, .ofNat 5982650, .negSucc 5681614, .ofNat 5378337, .negSucc 4800184, .ofNat 3874666, .negSucc 2757057, .ofNat 1701308, .negSucc 898963, .ofNat 401742, .negSucc 149671, .ofNat 45627, .negSucc 11089, .ofNat 2068, .negSucc 277, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 55, .ofNat 523, .negSucc 3220, .ofNat 14586, .negSucc 51370, .ofNat 145235, .negSucc 335042, .ofNat 632280, .negSucc 958587, .ofNat 1087698, .negSucc 653969, .negSucc 720149, .ofNat 3188090, .negSucc 6430868, .ofNat 9553066, .negSucc 11267986, .ofNat 10395300, .negSucc 6474512, .ofNat 120589, .ofNat 7171290, .negSucc 13693326, .ofNat 18225150, .negSucc 20336937, .ofNat 20237656, .negSucc 18451255, .ofNat 15604375, .negSucc 12362917, .ofNat 9373937, .negSucc 7115580, .ofNat 5728410, .negSucc 4987658, .ofNat 4479397, .negSucc 3864528, .ofNat 3042134, .negSucc 2125175, .ofNat 1297986, .negSucc 685694, .ofNat 309742, .negSucc 117878, .ofNat 37040, .negSucc 9342, .ofNat 1816, .negSucc 254, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 76, .ofNat 740, .negSucc 4678, .ofNat 21688, .negSucc 77852, .ofNat 222957, .negSucc 516215, .ofNat 963491, .negSucc 1406445, .ofNat 1433904, .negSucc 443937, .negSucc 2062588, .ofNat 6052326, .negSucc 10660897, .ofNat 14281011, .negSucc 15081311, .ofNat 11763844, .negSucc 4250631, .negSucc 6023965, .ofNat 16462664, .negSucc 24280167, .ofNat 27665421, .negSucc 26460707, .ofNat 21968304, .negSucc 16105685, .ofNat 10517115, .negSucc 6119169, .ofNat 3139755, .negSucc 1402778, .ofNat 586525, .negSucc 349455, .ofNat 377992, .negSucc 435049, .ofNat 407294, .negSucc 300235, .ofNat 175024, .negSucc 80773, .ofNat 29282, .negSucc 8184, .ofNat 1706, .negSucc 249, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 161, .negSucc 935, .ofNat 3901, .negSucc 12088, .ofNat 27533, .negSucc 41000, .ofNat 11755, .ofNat 151538, .negSucc 578747, .ofNat 1363659, .negSucc 2434283, .ofNat 3440575, .negSucc 3764965, .ofNat 2716220, .ofNat 132745, .negSucc 4592911, .ofNat 9672496, .negSucc 13733262, .ofNat 15058320, .negSucc 12642649, .ofNat 6760512, .ofNat 1100349, .negSucc 8935339, .ofNat 15092765, .negSucc 18787281, .ofNat 20072774, .negSucc 19483523, .ofNat 17668480, .negSucc 15194517, .ofNat 12499476, .negSucc 9895636, .ofNat 7566920, .negSucc 5576390, .ofNat 3913495, .negSucc 2559883, .ofNat 1519764, .negSucc 797228, .ofNat 360421, .negSucc 137132, .ofNat 42826, .negSucc 10651, .ofNat 2025, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 162, .negSucc 954, .ofNat 4078, .negSucc 13152, .ofNat 32106, .negSucc 55666, .ofNat 46922, .ofNat 92465, .negSucc 532018, .ofNat 1458986, .negSucc 2937508, .ofNat 4721137, .negSucc 6133360, .ofNat 6147932, .negSucc 3725232, .negSucc 1675524, .ofNat 9616493, .negSucc 18498371, .ofNat 25873502, .negSucc 29241612, .ofNat 27030101, .negSucc 19296263, .ofNat 7803167, .ofNat 4555667, .negSucc 14717913, .ofNat 20433341, .negSucc 20934277, .ofNat 17063298, .negSucc 10803299, .ofNat 4416180, .ofNat 402302, .negSucc 2972711, .ofNat 3560593, .negSucc 2945586, .ofNat 1932055, .negSucc 1043164, .ofNat 467573, .negSucc 173097, .ofNat 52156, .negSucc 12478, .ofNat 2281, .negSucc 298, .ofNat 25, .negSucc 0]
noncomputable def poly10_49_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 164, .negSucc 997, .ofNat 4537, .negSucc 16376, .ofNat 48786, .negSucc 123159, .ofNat 268406, .negSucc 510843, .ofNat 852199, .negSucc 1236158, .ofNat 1512474, .negSucc 1421088, .ofNat 630707, .ofNat 1139855, .negSucc 3928963, .ofNat 7347436, .negSucc 10533629, .ofNat 12352427, .negSucc 11809658, .ofNat 8495607, .negSucc 2828725, .negSucc 4008696, .ofNat 10391185, .negSucc 14714996, .ofNat 15902035, .negSucc 13794089, .ofNat 9233450, .negSucc 3721999, .negSucc 1196183, .ofNat 4497218, .negSucc 5911608, .ofNat 5790286, .negSucc 4768443, .ofNat 3446941, .negSucc 2224826, .ofNat 1285261, .negSucc 658921, .ofNat 294886, .negSucc 112672, .ofNat 35780, .negSucc 9135, .ofNat 1795, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 16, .ofNat 142, .negSucc 756, .ofNat 2795, .negSucc 7075, .ofNat 9828, .ofNat 9621, .negSucc 108636, .ofNat 394672, .negSucc 1002064, .ofNat 2003429, .negSucc 3265787, .ofNat 4329951, .negSucc 4439078, .ofNat 2802581, .ofNat 967471, .negSucc 6488692, .ofNat 12595129, .negSucc 17765148, .ofNat 20748436, .negSucc 20990382, .ofNat 18639020, .negSucc 14265899, .ofNat 8584283, .negSucc 2310351, .negSucc 3878111, .ofNat 9367854, .negSucc 13639606, .ofNat 16296921, .negSucc 17114591, .ofNat 16118192, .negSucc 13650644, .ofNat 10343607, .negSucc 6949519, .ofNat 4093853, .negSucc 2087644, .ofNat 908322, .negSucc 331512, .ofNat 99375, .negSucc 23790, .ofNat 4370, .negSucc 577, .ofNat 49, .negSucc 1]
noncomputable def poly10_49_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 15, .ofNat 121, .negSucc 538, .ofNat 1315, .ofNat 262, .negSucc 18294, .ofNat 95638, .negSucc 322224, .ofNat 827606, .negSucc 1712990, .ofNat 2921035, .negSucc 4113704, .ofNat 4676418, .negSucc 3914405, .ofNat 1371045, .ofNat 2898641, .negSucc 8230992, .ofNat 13460092, .negSucc 17200995, .ofNat 18275028, .negSucc 16172622, .ofNat 11333067, .negSucc 5031692, .negSucc 1117110, .ofNat 5782118, .negSucc 8345314, .ofNat 8972213, .negSucc 8358000, .ofNat 7319699, .negSucc 6440532, .ofNat 5912387, .negSucc 5597761, .ofNat 5223257, .negSucc 4582104, .ofNat 3651208, .negSucc 2582342, .ofNat 1594117, .negSucc 846857, .ofNat 381757, .negSucc 143725, .ofNat 44299, .negSucc 10879, .ofNat 2047, .negSucc 276, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 37, .ofNat 360, .negSucc 2238, .ofNat 10177, .negSucc 35669, .ofNat 99095, .negSucc 220104, .ofNat 385199, .negSucc 495649, .ofNat 330189, .ofNat 421320, .negSucc 2020736, .ofNat 4478842, .negSucc 7391337, .ofNat 9928836, .negSucc 11043235, .ofNat 9851995, .negSucc 6031562, .negSucc 25751, .ofNat 7421332, .negSucc 15159659, .ofNat 22409909, .negSucc 28470848, .ofNat 32670410, .negSucc 34502730, .ofNat 33953629, .negSucc 31642802, .ofNat 28535491, .negSucc 25401731, .ofNat 22453329, .negSucc 19429274, .ofNat 16014111, .negSucc 12218944, .ofNat 8435498, .negSucc 5182156, .ofNat 2797786, .negSucc 1313207, .ofNat 529853, .negSucc 181244, .ofNat 51592, .negSucc 11901, .ofNat 2139, .negSucc 280, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 37, .ofNat 360, .negSucc 2235, .ofNat 10114, .negSucc 35015, .ofNat 94648, .negSucc 197946, .ofNat 299371, .negSucc 227976, .negSucc 356635, .ofNat 1889155, .negSucc 4642584, .ofNat 8357863, .negSucc 11974080, .ofNat 13707086, .negSucc 11577810, .ofNat 4246043, .ofNat 8194713, .negSucc 23857037, .ofNat 39389891, .negSucc 50948326, .ofNat 55429095, .negSucc 51488063, .ofNat 40022325, .negSucc 24033985, .ofNat 7883791, .ofNat 4008679, .negSucc 8716807, .ofNat 5952401, .ofNat 1886437, .negSucc 10913039, .ofNat 17560769, .negSucc 19988494, .ofNat 18403338, .negSucc 14366391, .ofNat 9711556, .negSucc 5740235, .ofNat 2975493, .negSucc 1349454, .ofNat 531425, .negSucc 179313, .ofNat 50804, .negSucc 11738, .ofNat 2120, .negSucc 279, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 37, .ofNat 362, .negSucc 2279, .ofNat 10594, .negSucc 38459, .ofNat 112852, .negSucc 273260, .ofNat 552475, .negSucc 935966, .ofNat 1319059, .negSucc 1502295, .ofNat 1256572, .negSucc 442676, .negSucc 881038, .ofNat 2438830, .negSucc 3841026, .ofNat 4781627, .negSucc 5232856, .ofNat 5491554, .negSucc 5969534, .ofNat 6796090, .negSucc 7516853, .ofNat 7193509, .negSucc 4926577, .ofNat 464490, .ofNat 5522653, .negSucc 11664597, .ofNat 16435381, .negSucc 18718861, .ofNat 18168035, .negSucc 15258027, .ofNat 11041655, .negSucc 6720795, .ofNat 3223618, .negSucc 965901, .negSucc 132757, .ofNat 442914, .negSucc 375219, .ofNat 216580, .negSucc 95450, .ofNat 32882, .negSucc 8785, .ofNat 1768, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 35, .ofNat 317, .negSucc 1777, .ofNat 6913, .negSucc 18600, .ofNat 29175, .ofNat 12164, .negSucc 253838, .ofNat 977622, .negSucc 2525641, .ofNat 5044045, .negSucc 8112208, .ofNat 10530938, .negSucc 10589949, .ofNat 6861534, .ofNat 875009, .negSucc 11180895, .ofNat 21317766, .negSucc 28249056, .ofNat 29780107, .negSucc 25351249, .ofNat 16204011, .negSucc 4870935, .negSucc 5810061, .ofNat 13720167, .negSucc 18043223, .ofNat 19186031, .negSucc 18206555, .ofNat 16158839, .negSucc 13709400, .ofNat 11130272, .negSucc 8522117, .ofNat 6022059, .negSucc 3843111, .ofNat 2173565, .negSucc 1071803, .ofNat 453701, .negSucc 162118, .ofNat 47906, .negSucc 11388, .ofNat 2093, .negSucc 278, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 58, .ofNat 580, .negSucc 3759, .ofNat 17932, .negSucc 66579, .ofNat 198803, .negSucc 486137, .ofNat 980431, .negSucc 1621534, .ofNat 2136961, .negSucc 2036998, .ofNat 800649, .ofNat 1775838, .negSucc 5261433, .ofNat 8549719, .negSucc 10204782, .ofNat 9073077, .negSucc 4876293, .negSucc 1519852, .ofNat 8344633, .negSucc 13613307, .ofNat 15947810, .negSucc 15098937, .ofNat 11916226, .negSucc 7842036, .ofNat 4239642, .negSucc 1881862, .ofNat 793449, .negSucc 457272, .ofNat 226617, .ofNat 297609, .negSucc 1113428, .ofNat 1924250, .negSucc 2391503, .ofNat 2357615, .negSucc 1911990, .ofNat 1293727, .negSucc 732545, .ofNat 345660, .negSucc 134552, .ofNat 42502, .negSucc 10625, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 80, .ofNat 819, .negSucc 5458, .ofNat 26774, .negSucc 102317, .ofNat 314985, .negSucc 796489, .ofNat 1669596, .negSucc 2896135, .ofNat 4074815, .negSucc 4342327, .ofNat 2559263, .ofNat 2178210, .negSucc 9891218, .ofNat 19256462, .negSucc 27601318, .ofNat 31500335, .negSucc 27960202, .ofNat 15867484, .ofNat 3050013, .negSucc 24551704, .ofNat 43591955, .negSucc 56449113, .ofNat 61952657, .negSucc 61216729, .ofNat 56400462, .negSucc 49505775, .ofNat 41852706, .negSucc 34184821, .ofNat 26968760, .negSucc 20542734, .ofNat 15093694, .negSucc 10636365, .ofNat 7089662, .negSucc 4376026, .ofNat 2440865, .negSucc 1201130, .ofNat 509879, .negSucc 182646, .ofNat 53899, .negSucc 12718, .ofNat 2303, .negSucc 299, .ofNat 25, .negSucc 0]
noncomputable def poly10_49_s42 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 18, .ofNat 180, .negSucc 1118, .ofNat 5081, .negSucc 17784, .ofNat 49389, .negSucc 110173, .ofNat 196782, .negSucc 273519, .ofNat 267848, .negSucc 101849, .negSucc 246089, .ofNat 699217, .negSucc 1119582, .ofNat 1425793, .negSucc 1704645, .ofNat 2196335, .negSucc 3097304, .ofNat 4257827, .negSucc 4981982, .ofNat 4166788, .negSucc 842618, .negSucc 5161698, .ofNat 12922894, .negSucc 20786485, .ofNat 27157372, .negSucc 31142575, .ofNat 32650811, .negSucc 32045174, .ofNat 29753035, .negSucc 26132519, .ofNat 21574647, .negSucc 16613480, .ofNat 11870033, .negSucc 7860211, .ofNat 4833914, .negSucc 2765015, .ofNat 1464755, .negSucc 708783, .ofNat 306171, .negSucc 114678, .ofNat 36044, .negSucc 9158, .ofNat 1796, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s43 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 18, .ofNat 180, .negSucc 1115, .ofNat 5016, .negSucc 17086, .ofNat 44465, .negSucc 84632, .ofNat 93370, .ofNat 65290, .negSucc 651184, .ofNat 1991479, .negSucc 4276854, .ofNat 7245793, .negSucc 9928004, .ofNat 10683130, .negSucc 7676683, .negSucc 289008, .ofNat 12904752, .negSucc 27888646, .ofNat 41309833, .negSucc 48786880, .ofNat 47163617, .negSucc 35889193, .ofNat 17403086, .ofNat 3649085, .negSucc 21976914, .ofNat 33354503, .negSucc 35905369, .ofNat 30538663, .negSucc 20354418, .ofNat 9256294, .negSucc 425944, .negSucc 4627194, .ofNat 6109371, .negSucc 5275630, .ofNat 3559413, .negSucc 1963404, .ofNat 895195, .negSucc 335973, .ofNat 102329, .negSucc 24683, .ofNat 4538, .negSucc 596, .ofNat 50, .negSucc 1]
noncomputable def poly10_49_s44 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 18, .ofNat 182, .negSucc 1160, .ofNat 5518, .negSucc 20767, .ofNat 64326, .negSucc 168352, .ofNat 379249, .negSucc 744138, .ofNat 1277896, .negSucc 1912160, .ofNat 2445529, .negSucc 2537579, .ofNat 1795681, .ofNat 40510, .negSucc 2900380, .ofNat 6307406, .negSucc 9501281, .ofNat 11683504, .negSucc 12237311, .ofNat 10851229, .negSucc 7589299, .ofNat 2940829, .ofNat 2218297, .negSucc 6836214, .ofNat 10028496, .negSucc 11389961, .ofNat 11108283, .negSucc 9819090, .ofNat 8278731, .negSucc 7029753, .ofNat 6233573, .negSucc 5728516, .ofNat 5228495, .negSucc 4522262, .ofNat 3577341, .negSucc 2525187, .ofNat 1561567, .negSucc 832765, .ofNat 377136, .negSucc 142607, .ofNat 44110, .negSucc 10859, .ofNat 2046, .negSucc 276, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s45 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 17, .ofNat 159, .negSucc 897, .ofNat 3536, .negSucc 9747, .ofNat 16325, .ofNat 1516, .negSucc 120796, .ofNat 499460, .negSucc 1360376, .ofNat 2883462, .negSucc 5009851, .ofNat 7256028, .negSucc 8693690, .ofNat 8192972, .negSucc 4865962, .negSucc 1500046, .ofNat 10251006, .negSucc 20022064, .ofNat 29148187, .negSucc 36085883, .ofNat 39623976, .negSucc 38877804, .ofNat 33293420, .negSucc 22870883, .ofNat 8520335, .ofNat 7795634, .negSucc 23396495, .ofNat 35611102, .negSucc 42553211, .ofNat 43617375, .negSucc 39545409, .ofNat 32081315, .negSucc 23354974, .ofNat 15227513, .negSucc 8845491, .ofNat 4541507, .negSucc 2039220, .ofNat 790075, .negSucc 259678, .ofNat 70844, .negSucc 15581, .ofNat 2651, .negSucc 326, .ofNat 26, .negSucc 0]
noncomputable def poly10_49_s46 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 16, .ofNat 137, .negSucc 658, .ofNat 1838, .negSucc 929, .negSucc 19132, .ofNat 115587, .negSucc 419624, .ofNat 1140293, .negSucc 2473900, .ofNat 4386932, .negSucc 6362456, .ofNat 7334808, .negSucc 6019252, .ofNat 1594062, .ofNat 5625321, .negSucc 13974691, .ofNat 20906212, .negSucc 23956951, .ofNat 21780217, .negSucc 14760308, .ofNat 4900410, .ofNat 4996257, .negSucc 12463690, .ofNat 16264367, .negSucc 16628995, .ofNat 14819150, .negSucc 12330749, .ofNat 10186435, .negSucc 8649690, .ofNat 7414368, .negSucc 6048354, .ofNat 4370594, .negSucc 2554844, .ofNat 967345, .ofNat 93147, .negSucc 561242, .ofNat 590825, .negSucc 418063, .ofNat 226727, .negSucc 97337, .ofNat 33140, .negSucc 8808, .ofNat 1769, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s47 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 39, .ofNat 398, .negSucc 2596, .ofNat 12378, .negSucc 45487, .ofNat 132553, .negSucc 309358, .ofNat 572272, .negSucc 796577, .ofNat 669433, .ofNat 258738, .negSucc 2332736, .ofNat 5442467, .negSucc 8813241, .ofNat 11176710, .negSucc 11316270, .ofNat 8680791, .negSucc 3665287, .negSucc 2652448, .ofNat 9183966, .negSucc 15476023, .ofNat 21848944, .negSucc 28883940, .ofNat 36667650, .negSucc 44460176, .ofNat 51073125, .negSucc 55562476, .ofNat 57584142, .negSucc 57184862, .ofNat 54399241, .negSucc 49155076, .ofNat 41587820, .negSucc 32406495, .ofNat 22890990, .negSucc 14447145, .ofNat 8038154, .negSucc 3890566, .ofNat 1614878, .negSucc 565329, .ofNat 163476, .negSucc 37974, .ofNat 6808, .negSucc 883, .ofNat 74, .negSucc 2]
noncomputable def poly10_49_s48 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 39, .ofNat 398, .negSucc 2593, .ofNat 12310, .negSucc 44724, .ofNat 126931, .negSucc 278893, .ofNat 443319, .negSucc 354355, .negSucc 588409, .ofNat 3271100, .negSucc 8456830, .ofNat 16019808, .negSucc 24168239, .ofNat 29242469, .negSucc 26545645, .ofNat 12167485, .ofNat 14822113, .negSucc 50800979, .ofNat 87622256, .negSucc 114721508, .ofNat 122808849, .negSucc 107617671, .ofNat 71875337, .negSucc 24504797, .negSucc 22496732, .ofNat 58068889, .negSucc 75469117, .ofNat 73955156, .negSucc 58292050, .ofNat 36341191, .negSucc 15801585, .ofNat 1580382, .ofNat 5144042, .negSucc 6101902, .ofNat 4179072, .negSucc 1814454, .ofNat 243707, .ofNat 377040, .negSucc 413175, .ofNat 255862, .negSucc 114692, .ofNat 39184, .negSucc 10233, .ofNat 1995, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s49 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 39, .ofNat 400, .negSucc 2640, .ofNat 12857, .negSucc 48907, .ofNat 150473, .negSucc 382474, .ofNat 812918, .negSucc 1449663, .ofNat 2150100, .negSucc 2561620, .ofNat 2169193, .negSucc 485948, .negSucc 2661180, .ofNat 6876163, .negSucc 11126722, .ofNat 13987597, .negSucc 14180335, .ofNat 11177205, .negSucc 5497039, .negSucc 1536253, .ofNat 8417822, .negSucc 14034731, .ofNat 17860525, .negSucc 19805308, .ofNat 19993978, .negSucc 18680986, .ofNat 16289000, .negSucc 13416250, .ofNat 10698853, .negSucc 8578006, .ofNat 7143980, .negSucc 6180457, .ofNat 5364488, .negSucc 4467658, .ofNat 3443632, .negSucc 2394165, .ofNat 1471862, .negSucc 786123, .ofNat 358423, .negSucc 136868, .ofNat 42803, .negSucc 10650, .ofNat 2025, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly10_49_s50 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 37, .ofNat 353, .negSucc 2093, .ofNat 8675, .negSucc 25389, .ofNat 47176, .negSucc 15075, .negSucc 269895, .ofNat 1233642, .negSucc 3486128, .ofNat 7489269, .negSucc 12937885, .ofNat 18194425, .negSucc 20348502, .ofNat 16244649, .negSucc 4154572, .negSucc 14820202, .ofNat 36509256, .negSucc 54870744, .ofNat 64160945, .negSucc 61165320, .ofNat 46519070, .negSucc 24469013, .ofNat 1123109, .ofNat 17977261, .negSucc 29764095, .ofNat 34185617, .negSucc 33359144, .ofNat 30028308, .negSucc 26235094, .ofNat 22794537, .negSucc 19582069, .ofNat 16200581, .negSucc 12517962, .ofNat 8805289, .negSucc 5530169, .ofNat 3053973, .negSucc 1462824, .ofNat 599320, .negSucc 206687, .ofNat 58810, .negSucc 13436, .ofNat 2370, .negSucc 302, .ofNat 25, .negSucc 0]
noncomputable def poly10_49_s51 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 61, .ofNat 639, .negSucc 4338, .ofNat 21676, .negSucc 84386, .ofNat 264760, .negSucc 682743, .ofNat 1460709, .negSucc 2588857, .ofNat 3727829, .negSucc 4083284, .ofNat 2542317, .ofNat 1842018, .negSucc 9169673, .ofNat 18168678, .negSucc 26188717, .ofNat 29894130, .negSucc 26539580, .ofNat 15349960, .ofNat 1749531, .negSucc 20664008, .ofNat 36812427, .negSucc 47017414, .ofNat 50478314, .negSucc 48416630, .ofNat 42928554, .negSucc 35937493, .ofNat 28760742, .negSucc 22194127, .ofNat 16716135, .negSucc 12546381, .ofNat 9602640, .negSucc 7542805, .ofNat 5952422, .negSucc 4549047, .ofNat 3255319, .negSucc 2129434, .ofNat 1251135, .negSucc 649776, .ofNat 293068, .negSucc 112416, .ofNat 35757, .negSucc 9134, .ofNat 1795, .negSucc 253, .ofNat 23, .negSucc 0]
noncomputable def poly10_49_s52 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 84, .ofNat 900, .negSucc 6275, .ofNat 32193, .negSucc 128684, .ofNat 414526, .negSucc 1097299, .ofNat 2408769, .negSucc 4375842, .ofNat 6444752, .negSucc 7182677, .ofNat 4437105, .ofNat 3796861, .negSucc 18006133, .ofNat 35969686, .negSucc 52543227, .ofNat 60862658, .negSucc 54805358, .ofNat 31881960, .ofNat 4823347, .negSucc 47038334, .ofNat 84334787, .negSucc 108394702, .ofNat 116078786, .negSucc 109645741, .ofNat 94474452, .negSucc 76128576, .ofNat 58488991, .negSucc 43443746, .ofNat 31511294, .negSucc 22532038, .ofNat 16029675, .negSucc 11363813, .ofNat 7902704, .negSucc 5218370, .ofNat 3148395, .negSucc 1676390, .ofNat 765677, .negSucc 292702, .ofNat 91366, .negSucc 22609, .ofNat 4259, .negSucc 572, .ofNat 49, .negSucc 1]

noncomputable def poly10_49 : ℕ → List ℤ
  | 0 => poly10_49_s0
  | 1 => poly10_49_s1
  | 2 => poly10_49_s2
  | 3 => poly10_49_s3
  | 4 => poly10_49_s4
  | 5 => poly10_49_s5
  | 6 => poly10_49_s6
  | 7 => poly10_49_s7
  | 8 => poly10_49_s8
  | 9 => poly10_49_s9
  | 10 => poly10_49_s10
  | 11 => poly10_49_s11
  | 12 => poly10_49_s12
  | 13 => poly10_49_s13
  | 14 => poly10_49_s14
  | 15 => poly10_49_s15
  | 16 => poly10_49_s16
  | 17 => poly10_49_s17
  | 18 => poly10_49_s18
  | 19 => poly10_49_s19
  | 20 => poly10_49_s20
  | 21 => poly10_49_s21
  | 22 => poly10_49_s22
  | 23 => poly10_49_s23
  | 24 => poly10_49_s24
  | 25 => poly10_49_s25
  | 26 => poly10_49_s26
  | 27 => poly10_49_s27
  | 28 => poly10_49_s28
  | 29 => poly10_49_s29
  | 30 => poly10_49_s30
  | 31 => poly10_49_s31
  | 32 => poly10_49_s32
  | 33 => poly10_49_s33
  | 34 => poly10_49_s34
  | 35 => poly10_49_s35
  | 36 => poly10_49_s36
  | 37 => poly10_49_s37
  | 38 => poly10_49_s38
  | 39 => poly10_49_s39
  | 40 => poly10_49_s40
  | 41 => poly10_49_s41
  | 42 => poly10_49_s42
  | 43 => poly10_49_s43
  | 44 => poly10_49_s44
  | 45 => poly10_49_s45
  | 46 => poly10_49_s46
  | 47 => poly10_49_s47
  | 48 => poly10_49_s48
  | 49 => poly10_49_s49
  | 50 => poly10_49_s50
  | 51 => poly10_49_s51
  | 52 => poly10_49_s52
  | 53 => []
  | 54 => polyD10_49
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit10_49 : OrbitCert where
  a := 10
  b := 49
  k := 1
  n := 53
  node := node10_49
  win := winIdx10_49
  lose := loseIdx10_49
  dist := dist10_49
  poly := poly10_49
  polyD := polyD10_49

theorem orbit10_49_graph : orbit10_49.checkGraph = true := by
  decide +kernel

theorem orbit10_49_harmonic_part1 :
    (List.range' 0 20).all orbit10_49.harmonicAt = true := by
  decide +kernel

theorem orbit10_49_harmonic_part2 :
    (List.range' 20 20).all orbit10_49.harmonicAt = true := by
  decide +kernel

theorem orbit10_49_harmonic_part3 :
    (List.range' 40 13).all orbit10_49.harmonicAt = true := by
  decide +kernel

theorem orbit10_49_harmonic : ∀ i < orbit10_49.n, orbit10_49.harmonicAt i = true := by
  intro i hi
  have hn : orbit10_49.n = 53 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 53)) with h | h | h
  · exact range'_all_apply orbit10_49_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit10_49_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit10_49_harmonic_part3 (by omega) (by omega)

theorem orbit10_49_excess :
    zpolyEq (orbit10_49.excessPoly 15 25 5)
      (zpolyShift 5 (zpolyMulOneSub2W polyR10_49)) = true := by
  decide +kernel

theorem polyR10_49_bern : bernCert polyR10_49 bernR10_49 = true := by
  decide +kernel

theorem polyD10_49_bern : bernCert polyD10_49 bernD10_49 = true := by
  decide +kernel

theorem polyR10_49_quarter : homogQuarter polyR10_49 = (1843019451382761900351612, 44) := by
  decide +kernel

theorem polyD10_49_quarter : homogQuarter polyD10_49 = (2774777252402742464519333692, 49) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{10/49} ⊆ S_{10/49}`: the cap is obstructed. -/
theorem coarseGrid_subset_10_49 :
    CoarseGrid 49 ⊆ ReachableOneSubL ((10 : ℝ) / 49) := by
  have hmem : (10, 49) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (10, 49) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 10/49`. -/
theorem no_schweinsberg_10_49 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((10 : ℝ) / 49) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 10) (b := 49)
    (by omega) (by omega) coarseGrid_subset_10_49

theorem fortune_10_49_mem :
    ((29 : ℝ) / 98) ∈ Set.Ioo ((10 : ℝ) / 49) (1 - ((10 : ℝ) / 49)) := by
  constructor <;> norm_num

theorem stake_10_49_lt_boldStake :
    ((19 : ℝ) / 98) < boldStake ((10 : ℝ) / 49) ((29 : ℝ) / 98) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_10_49 :
    IsValidStake ((10 : ℝ) / 49) ((29 : ℝ) / 98) ((19 : ℝ) / 98) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR10_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR10_49 w :=
  zpolyEval_pos_of_bernCert polyR10_49_bern hw

lemma polyD10_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD10_49 w :=
  zpolyEval_pos_of_bernCert polyD10_49_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 10/49` at
`(29/98, 19/98)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_10_49_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 49) w Q) :
    bellmanExcess w Q ((29 : ℝ) / 98) ((19 : ℝ) / 98) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR10_49 w / zpolyEval polyD10_49 w :=
  orbit10_49.excess_eq orbit10_49_graph orbit10_49_harmonic
    (ix := 15) (ip := 25) (im := 5) (by decide) (by decide) (by decide)
    orbit10_49_excess
    (by rw [show orbit10_49.a = 10 from rfl, show orbit10_49.b = 49 from rfl]; norm_num)
    (by rw [show orbit10_49.node 15 = 29 from rfl, show orbit10_49.M = 98 from rfl]; norm_num)
    (by rw [show orbit10_49.node 25 = 48 from rfl, show orbit10_49.M = 98 from rfl]; norm_num)
    (by rw [show orbit10_49.node 5 = 10 from rfl, show orbit10_49.M = 98 from rfl]; norm_num)
    hw (polyD10_49_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_10_49_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((10 : ℝ) / 49) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((29 : ℝ) / 98) ((19 : ℝ) / 98) =
      460754862845690475087903 / 1387388626201371232259666846 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_10_49_eq_rat hw hQ, zpolyEval_quarter polyR10_49_quarter,
    zpolyEval_quarter polyD10_49_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `19/98` strictly beats bold play at `29/98`. -/
theorem bellmanExcess_10_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((10 : ℝ) / 49) w Q) :
    0 < bellmanExcess w Q ((29 : ℝ) / 98) ((19 : ℝ) / 98) := by
  rw [bellmanExcess_10_49_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR10_49_pos hw
  have hD_pos := polyD10_49_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (10/49) w` has strictly positive
one-step Bellman excess at `(29/98, 19/98)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_10_49_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((10 : ℝ) / 49) w) ((29 : ℝ) / 98) ((19 : ℝ) / 98) :=
  bellmanExcess_10_49_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 10/49` (used in `Sturm50`). -/
theorem witness_10_49 :
    ∃ x s : ℝ, x ∈ DyadicOver 49 ∧ s ∈ DyadicOver 49 ∧
      0 < s ∧ s < boldStake ((10 : ℝ) / 49) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 49) w) x s :=
  ⟨((29 : ℝ) / 98), ((19 : ℝ) / 98),
    ⟨1, 29, by push_cast; norm_num⟩,
    ⟨1, 19, by push_cast; norm_num⟩,
    by norm_num, stake_10_49_lt_boldStake, fun _ hw => boldValue_10_49_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 10/49` (used in `Sturm50`). -/
theorem valid_witness_10_49 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((10 : ℝ) / 49) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((10 : ℝ) / 49) w) x s :=
  ⟨((29 : ℝ) / 98), ⟨by norm_num, by norm_num⟩, ((19 : ℝ) / 98), isValidStake_10_49,
    fun _ hw => boldValue_10_49_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

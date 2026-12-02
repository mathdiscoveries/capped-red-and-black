module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 5/48`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 67/384` and stake `s = 37/384` (bold stake `5/48`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 96 states `node i / 384`
(`384 = 2^3 · 48`). Each state's bold value is `poly i / D` with `D` of degree
52; the excess numerator is `w^10 (1 - 2w) R(w)` with `R` of degree 48. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node5_48 : ℕ → ℕ
  | 0 => 8
  | 1 => 14
  | 2 => 16
  | 3 => 20
  | 4 => 24
  | 5 => 27
  | 6 => 28
  | 7 => 30
  | 8 => 32
  | 9 => 36
  | 10 => 40
  | 11 => 48
  | 12 => 54
  | 13 => 56
  | 14 => 60
  | 15 => 64
  | 16 => 67
  | 17 => 70
  | 18 => 72
  | 19 => 76
  | 20 => 80
  | 21 => 88
  | 22 => 94
  | 23 => 96
  | 24 => 100
  | 25 => 104
  | 26 => 107
  | 27 => 110
  | 28 => 112
  | 29 => 116
  | 30 => 120
  | 31 => 128
  | 32 => 134
  | 33 => 136
  | 34 => 140
  | 35 => 144
  | 36 => 147
  | 37 => 150
  | 38 => 152
  | 39 => 156
  | 40 => 160
  | 41 => 168
  | 42 => 174
  | 43 => 176
  | 44 => 180
  | 45 => 184
  | 46 => 187
  | 47 => 190
  | 48 => 192
  | 49 => 196
  | 50 => 200
  | 51 => 208
  | 52 => 214
  | 53 => 216
  | 54 => 220
  | 55 => 224
  | 56 => 227
  | 57 => 230
  | 58 => 232
  | 59 => 236
  | 60 => 240
  | 61 => 248
  | 62 => 254
  | 63 => 256
  | 64 => 260
  | 65 => 264
  | 66 => 267
  | 67 => 270
  | 68 => 272
  | 69 => 276
  | 70 => 280
  | 71 => 288
  | 72 => 294
  | 73 => 296
  | 74 => 300
  | 75 => 304
  | 76 => 307
  | 77 => 310
  | 78 => 312
  | 79 => 316
  | 80 => 320
  | 81 => 328
  | 82 => 334
  | 83 => 336
  | 84 => 340
  | 85 => 344
  | 86 => 347
  | 87 => 350
  | 88 => 352
  | 89 => 356
  | 90 => 360
  | 91 => 364
  | 92 => 368
  | 93 => 374
  | 94 => 376
  | 95 => 380
  | 96 => 0
  | 97 => 384
  | _ => 0

noncomputable def winIdx5_48 : ℕ → ℕ
  | 0 => 2
  | 1 => 6
  | 2 => 8
  | 3 => 10
  | 4 => 11
  | 5 => 12
  | 6 => 13
  | 7 => 14
  | 8 => 15
  | 9 => 18
  | 10 => 20
  | 11 => 21
  | 12 => 22
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 26
  | 17 => 27
  | 18 => 28
  | 19 => 29
  | 20 => 30
  | 21 => 31
  | 22 => 32
  | 23 => 33
  | 24 => 34
  | 25 => 35
  | 26 => 36
  | 27 => 37
  | 28 => 38
  | 29 => 39
  | 30 => 40
  | 31 => 41
  | 32 => 42
  | 33 => 43
  | 34 => 44
  | 35 => 45
  | 36 => 46
  | 37 => 47
  | 38 => 48
  | 39 => 49
  | 40 => 50
  | 41 => 51
  | 42 => 52
  | 43 => 53
  | 44 => 54
  | 45 => 55
  | 46 => 56
  | 47 => 57
  | 48 => 58
  | 49 => 59
  | 50 => 60
  | 51 => 61
  | 52 => 62
  | 53 => 63
  | 54 => 64
  | 55 => 65
  | 56 => 66
  | 57 => 67
  | 58 => 68
  | 59 => 69
  | 60 => 70
  | 61 => 71
  | 62 => 72
  | 63 => 73
  | 64 => 74
  | 65 => 75
  | 66 => 76
  | 67 => 77
  | 68 => 78
  | 69 => 79
  | 70 => 80
  | 71 => 81
  | 72 => 82
  | 73 => 83
  | 74 => 84
  | 75 => 85
  | 76 => 86
  | 77 => 87
  | 78 => 88
  | 79 => 89
  | 80 => 90
  | 81 => 92
  | 82 => 93
  | 83 => 94
  | 84 => 95
  | 85 => 97
  | 86 => 97
  | 87 => 97
  | 88 => 97
  | 89 => 97
  | 90 => 97
  | 91 => 97
  | 92 => 97
  | 93 => 97
  | 94 => 97
  | 95 => 97
  | _ => 96

noncomputable def loseIdx5_48 : ℕ → ℕ
  | 0 => 96
  | 1 => 96
  | 2 => 96
  | 3 => 96
  | 4 => 96
  | 5 => 96
  | 6 => 96
  | 7 => 96
  | 8 => 96
  | 9 => 96
  | 10 => 96
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 3
  | 15 => 4
  | 16 => 5
  | 17 => 7
  | 18 => 8
  | 19 => 9
  | 20 => 10
  | 21 => 11
  | 22 => 12
  | 23 => 13
  | 24 => 14
  | 25 => 15
  | 26 => 16
  | 27 => 17
  | 28 => 18
  | 29 => 19
  | 30 => 20
  | 31 => 21
  | 32 => 22
  | 33 => 23
  | 34 => 24
  | 35 => 25
  | 36 => 26
  | 37 => 27
  | 38 => 28
  | 39 => 29
  | 40 => 30
  | 41 => 31
  | 42 => 32
  | 43 => 33
  | 44 => 34
  | 45 => 35
  | 46 => 36
  | 47 => 37
  | 48 => 38
  | 49 => 39
  | 50 => 40
  | 51 => 41
  | 52 => 42
  | 53 => 43
  | 54 => 44
  | 55 => 45
  | 56 => 46
  | 57 => 47
  | 58 => 48
  | 59 => 49
  | 60 => 50
  | 61 => 51
  | 62 => 52
  | 63 => 53
  | 64 => 54
  | 65 => 55
  | 66 => 56
  | 67 => 57
  | 68 => 58
  | 69 => 59
  | 70 => 60
  | 71 => 61
  | 72 => 62
  | 73 => 63
  | 74 => 64
  | 75 => 65
  | 76 => 66
  | 77 => 67
  | 78 => 68
  | 79 => 69
  | 80 => 70
  | 81 => 71
  | 82 => 72
  | 83 => 73
  | 84 => 74
  | 85 => 75
  | 86 => 77
  | 87 => 79
  | 88 => 80
  | 89 => 81
  | 90 => 83
  | 91 => 85
  | 92 => 88
  | 93 => 91
  | 94 => 92
  | 95 => 94
  | _ => 96

noncomputable def dist5_48 : ℕ → ℕ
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
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 3
  | 28 => 3
  | 29 => 3
  | 30 => 3
  | 31 => 4
  | 32 => 4
  | 33 => 4
  | 34 => 4
  | 35 => 4
  | 36 => 4
  | 37 => 4
  | 38 => 4
  | 39 => 4
  | 40 => 4
  | 41 => 5
  | 42 => 5
  | 43 => 5
  | 44 => 5
  | 45 => 5
  | 46 => 5
  | 47 => 5
  | 48 => 5
  | 49 => 5
  | 50 => 5
  | 51 => 5
  | 52 => 5
  | 53 => 5
  | 54 => 5
  | 55 => 4
  | 56 => 4
  | 57 => 4
  | 58 => 4
  | 59 => 4
  | 60 => 4
  | 61 => 4
  | 62 => 4
  | 63 => 4
  | 64 => 4
  | 65 => 3
  | 66 => 3
  | 67 => 3
  | 68 => 3
  | 69 => 3
  | 70 => 3
  | 71 => 3
  | 72 => 3
  | 73 => 3
  | 74 => 3
  | 75 => 2
  | 76 => 2
  | 77 => 2
  | 78 => 2
  | 79 => 2
  | 80 => 2
  | 81 => 2
  | 82 => 2
  | 83 => 2
  | 84 => 2
  | 85 => 1
  | 86 => 1
  | 87 => 1
  | 88 => 1
  | 89 => 1
  | 90 => 1
  | 91 => 1
  | 92 => 1
  | 93 => 1
  | 94 => 1
  | 95 => 1
  | _ => 0

/-- Common denominator `D` (degree 52) of every orbit value. -/
noncomputable def polyD5_48 : List ℤ := [.ofNat 1, .negSucc 45, .ofNat 1041, .negSucc 15440, .ofNat 168745, .negSucc 1448014, .ofNat 10153815, .negSucc 59785044, .ofNat 301384882, .negSucc 1319724883, .ofNat 5074538994, .negSucc 17274319637, .ofNat 52367422266, .negSucc 141919730256, .ofNat 344396077828, .negSucc 747528502470, .ofNat 1443733403762, .negSucc 2449940071474, .ofNat 3548311855228, .negSucc 4058665885361, .ofNat 2620483023333, .ofNat 2862497150385, .negSucc 14935433025355, .ofNat 35867125796573, .negSucc 66598253795493, .ofNat 105730703994542, .negSucc 149073623855610, .ofNat 190156236709943, .negSucc 221738838705755, .ofNat 237863967007313, .negSucc 235661902148078, .ofNat 216171172768128, .negSucc 183857298423879, .ofNat 145087276213502, .negSucc 106233232796565, .ofNat 72136083620316, .negSucc 45379688870891, .ofNat 26407206093852, .negSucc 14185370952339, .ofNat 7015697239600, .negSucc 3184073016719, .ofNat 1320726706520, .negSucc 498184162407, .ofNat 169837078400, .negSucc 51927252719, .ofNat 14100555168, .negSucc 3357747295, .ofNat 689359360, .negSucc 119144639, .ofNat 16729600, .negSucc 1800703, .ofNat 133120, .negSucc 5119]

/-- Stripped excess numerator core `R` (degree 48). -/
noncomputable def polyR5_48 : List ℤ := [.ofNat 1, .negSucc 41, .ofNat 867, .negSucc 11722, .ofNat 116752, .negSucc 913142, .ofNat 5840017, .negSucc 31401837, .ofNat 144861248, .negSucc 582216089, .ofNat 2063415308, .negSucc 6511244271, .ofNat 18439803168, .negSucc 47175783922, .ofNat 109634896139, .negSucc 232525981138, .ofNat 451864177873, .negSucc 807274296313, .ofNat 1329694532833, .negSucc 2024162009021, .ofNat 2853453030466, .negSucc 3731103048290, .ofNat 4531112439534, .negSucc 5115560511867, .ofNat 5372644962859, .negSucc 5251044016318, .ofNat 4776332259767, .negSucc 4042373914807, .ofNat 3181589941731, .negSucc 2326787574975, .ofNat 1579326437938, .negSucc 993425954126, .ofNat 577998722591, .negSucc 310342137797, .ofNat 153343349395, .negSucc 69495059425, .ofNat 28773831986, .negSucc 10833919572, .ofNat 3689469927, .negSucc 1129237457, .ofNat 308349322, .negSucc 74469230, .ofNat 15743664, .negSucc 2876542, .ofNat 446451, .negSucc 57307, .ofNat 5795, .negSucc 415, .ofNat 16]

noncomputable def bernR5_48 : List ℕ := [79436, 4657688, 136453324, 2660364448, 38786464080, 450482995872, 4336000726912, 35526980212864, 252605602679296, 1581179881233408, 8809757104858112, 44070618246240256, 199311193668263936, 819454665624338432, 3076720011651301376, 10588073744081420288, 33497467676331147264, 97662318459745337344, 262910374803277348864, 654515592487742996480, 1508592834656208945152, 3222040206999881252864, 6380213406045871013888, 11716654162426147635200, 19954525187135875579904, 31509652902884254154752, 46110107706996232814592, 62484776847929799344128, 78331909089312907460608, 90725528305482034315264, 96929534001046295150592, 95342109195883165777920, 86143216066042334806016, 71299719224867145383936, 53888418466705002463232, 37051336729853278814208, 23071301786691266674688, 12941679396323399303168, 6498153742379411046400, 2898099137754049806336, 1137193316226953117696, 387962207269784911872, 113335015365196906496, 27785811122085429248, 5560925193011986432, 872607612175122432, 100697672918237184, 7599824371187712, 281474976710656]

noncomputable def bernD5_48 : List ℕ := [1400832, 72843264, 1941006336, 35133542400, 483768916992, 5384760999936, 50309032286208, 404670030925824, 2853720598163456, 17883170206646272, 100624279204503552, 512531632983162880, 2378594635030200320, 10110775029577678848, 39534405063145226240, 142699100904750972928, 476848080367695167488, 1478717208272167239680, 4263651447521360216064, 11448642335803641430016, 28664640213144825757696, 66985436500317400203264, 146206370765437380067328, 298204410418936489705472, 568512638546389973860352, 1013147746081721114689536, 1687546188199807491768320, 2626331513640825942704128, 3817091230800497438883840, 5177246159831659700027392, 6547200187761802224861184, 7711140616427090512707584, 8447054518930760313864192, 8592629676275972068868096, 8101640594955670292267008, 7064878637741521105846272, 5683661238218899457048576, 4206051624254212042391552, 2853441269956332232900608, 1767626933726633365864448, 995226530372892531621888, 506500418153081162694656, 231485094496530369347584, 94259287378898467160064, 33867775066698976067584, 10609028979708131278848, 2853011575484513779712, 645444780333159415808, 119465579940373594112, 17372072612628267008, 1861112546010857472, 130604389193744384, 4503599627370496]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_48_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 748, .negSucc 9398, .ofNat 86975, .negSucc 631688, .ofNat 3747681, .negSucc 18664548, .ofNat 79581705, .negSucc 294818147, .ofNat 959775578, .negSucc 2770272682, .ofNat 7139578844, .negSucc 16521631277, .ofNat 34481788969, .negSucc 65130594876, .ofNat 111627434811, .negSucc 173917393141, .ofNat 246588663724, .negSucc 318274202416, .ofNat 373768288368, .negSucc 398760847510, .ofNat 385384855297, .negSucc 335805046127, .ofNat 261766465776, .negSucc 180151759057, .ofNat 106805352338, .negSucc 51673115635, .ofNat 17229210500, .negSucc 119857811, .negSucc 5615805379, .ofNat 5644871312, .negSucc 3825059135, .ofNat 2064669976, .negSucc 929948919, .ofNat 354644864, .negSucc 114591279, .ofNat 31106464, .negSucc 6970335, .ofNat 1250816, .negSucc 170431, .ofNat 15872, .negSucc 767]
noncomputable def poly5_48_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 117, .ofNat 2279, .negSucc 28791, .ofNat 267457, .negSucc 1946987, .ofNat 11560460, .negSucc 57539981, .ofNat 244874451, .negSucc 904418792, .ofNat 2932683160, .negSucc 8425597535, .ofNat 21605483166, .negSucc 49743397801, .ofNat 103325442382, .negSucc 194385284467, .ofNat 332223818290, .negSucc 517019790778, .ofNat 733781183798, .negSucc 950473252122, .ofNat 1123474238183, .negSucc 1210250760213, .ofNat 1184759621368, .negSucc 1048426693497, .ofNat 830878522505, .negSucc 579601565133, .ofNat 343408952964, .negSucc 157434725987, .ofNat 35772616074, .ofNat 26750047988, .negSucc 46693955387, .ofNat 42974879080, .negSucc 30564772707, .ofNat 18231631592, .negSucc 9384623519, .ofNat 4212327584, .negSucc 1651619463, .ofNat 563569008, .negSucc 165940015, .ofNat 41587264, .negSucc 8687135, .ofNat 1463872, .negSucc 188351, .ofNat 16640, .negSucc 767]
noncomputable def poly5_48_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 748, .negSucc 9398, .ofNat 86975, .negSucc 631688, .ofNat 3747681, .negSucc 18664548, .ofNat 79581705, .negSucc 294818147, .ofNat 959775578, .negSucc 2770272682, .ofNat 7139578844, .negSucc 16521631277, .ofNat 34481788969, .negSucc 65130594876, .ofNat 111627434811, .negSucc 173917393141, .ofNat 246588663724, .negSucc 318274202416, .ofNat 373768288368, .negSucc 398760847510, .ofNat 385384855297, .negSucc 335805046127, .ofNat 261766465776, .negSucc 180151759057, .ofNat 106805352338, .negSucc 51673115635, .ofNat 17229210500, .negSucc 119857811, .negSucc 5615805379, .ofNat 5644871312, .negSucc 3825059135, .ofNat 2064669976, .negSucc 929948919, .ofNat 354644864, .negSucc 114591279, .ofNat 31106464, .negSucc 6970335, .ofNat 1250816, .negSucc 170431, .ofNat 15872, .negSucc 767]
noncomputable def poly5_48_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 627, .negSucc 7002, .ofNat 55940, .negSucc 336068, .ofNat 1540319, .negSucc 5214613, .ofNat 10837587, .ofNat 5863959, .negSucc 182874863, .ofNat 1047315206, .negSucc 4180316890, .ofNat 13499086922, .negSucc 37180882885, .ofNat 89669920711, .negSucc 192327433968, .ofNat 370651477933, .negSucc 646510328698, .ofNat 1026115553421, .negSucc 1487925721140, .ofNat 1977237696490, .negSucc 2413364732461, .ofNat 2710123234272, .negSucc 2803045502768, .ofNat 2671769056198, .negSucc 2347145420303, .ofNat 1899743538848, .negSucc 1415470200225, .ofNat 969575069172, .negSucc 609443782443, .ofNat 350673609072, .negSucc 184141154507, .ofNat 87903354232, .negSucc 37965951103, .ofNat 14748415792, .negSucc 5114959415, .ofNat 1568926832, .negSucc 420463119, .ofNat 96852864, .negSucc 18740703, .ofNat 2943296, .negSucc 354623, .ofNat 29440, .negSucc 1279]
noncomputable def poly5_48_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 77, .ofNat 1495, .negSucc 18763, .ofNat 173399, .negSucc 1257785, .ofNat 7456455, .negSucc 37143108, .ofNat 158650011, .negSucc 590087676, .ofNat 1934534283, .negSucc 5645053078, .ofNat 14780245257, .negSucc 34956146934, .ofNat 75098887210, .negSucc 147253150817, .ofNat 264568367762, .negSucc 436998417607, .ofNat 665346973528, .negSucc 935731044589, .ofNat 1217481015561, .negSucc 1467014805101, .ofNat 1637994845129, .negSucc 1694902763000, .ofNat 1624780243192, .negSucc 1441946275467, .ofNat 1183379721398, .negSucc 896737121865, .ofNat 626240497692, .negSucc 402097354523, .ofNat 236701814892, .negSucc 127312455371, .ofNat 62310327648, .negSucc 27613474975, .ofNat 11013763736, .negSucc 3924352263, .ofNat 1237489824, .negSucc 341186063, .ofNat 80924576, .negSucc 16142111, .ofNat 2617728, .negSucc 326463, .ofNat 28160, .negSucc 1279]
noncomputable def poly5_48_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 118, .ofNat 2319, .negSucc 29572, .ofNat 277361, .negSucc 2038526, .ofNat 12216153, .negSucc 61315840, .ofNat 262749735, .negSucc 974815563, .ofNat 3163600631, .negSucc 9047218267, .ofNat 22908132374, .negSucc 51465074523, .ofNat 102461479789, .negSucc 179662116334, .ofNat 273231746657, .negSucc 347345984700, .ofNat 331368017184, .negSucc 124295196395, .negSucc 379668673700, .ofNat 1245991238639, .negSucc 2450786353164, .ofNat 3853589212181, .negSucc 5214278089136, .ofNat 6257411785663, .negSucc 6761489544942, .ofNat 6634164962892, .negSucc 5939054294773, .ofNat 4863808512026, .negSucc 3647977184129, .ofNat 2505707970388, .negSucc 1574590517919, .ofNat 903469092212, .negSucc 471952939315, .ofNat 223559313328, .negSucc 95526392119, .ofNat 36572437944, .negSucc 12436452535, .ofNat 3713878848, .negSucc 959496943, .ofNat 210151200, .negSucc 37923167, .ofNat 5404928, .negSucc 568383, .ofNat 38912, .negSucc 1279]
noncomputable def poly5_48_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 117, .ofNat 2279, .negSucc 28791, .ofNat 267457, .negSucc 1946987, .ofNat 11560460, .negSucc 57539981, .ofNat 244874451, .negSucc 904418792, .ofNat 2932683160, .negSucc 8425597535, .ofNat 21605483166, .negSucc 49743397801, .ofNat 103325442382, .negSucc 194385284467, .ofNat 332223818290, .negSucc 517019790778, .ofNat 733781183798, .negSucc 950473252122, .ofNat 1123474238183, .negSucc 1210250760213, .ofNat 1184759621368, .negSucc 1048426693497, .ofNat 830878522505, .negSucc 579601565133, .ofNat 343408952964, .negSucc 157434725987, .ofNat 35772616074, .ofNat 26750047988, .negSucc 46693955387, .ofNat 42974879080, .negSucc 30564772707, .ofNat 18231631592, .negSucc 9384623519, .ofNat 4212327584, .negSucc 1651619463, .ofNat 563569008, .negSucc 165940015, .ofNat 41587264, .negSucc 8687135, .ofNat 1463872, .negSucc 188351, .ofNat 16640, .negSucc 767]
noncomputable def poly5_48_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 159, .ofNat 3147, .negSucc 40551, .ofNat 384873, .negSucc 2867803, .ofNat 17464325, .negSucc 89346255, .ofNat 391737299, .negSucc 1494376949, .ofNat 5018491330, .negSucc 14975934223, .ofNat 40013487601, .negSucc 96315615393, .ofNat 209930584731, .negSucc 416068886680, .ofNat 752417010979, .negSucc 1244981113046, .ofNat 1888974651465, .negSucc 2632416569617, .ofNat 3373004194138, .negSucc 3975928160115, .ofNat 4311052093855, .negSucc 4296518280225, .ofNat 3929557977523, .negSucc 3289298555112, .ofNat 2509488815924, .negSucc 1733784620267, .ofNat 1073711901922, .negSucc 585703262953, .ofNat 272070241452, .negSucc 99118525419, .ofNat 20170871700, .ofNat 6738018596, .negSucc 10649014847, .ofNat 7489395520, .negSucc 3920551255, .ofNat 1675153304, .negSucc 600568959, .ofNat 181671280, .negSucc 46065695, .ofNat 9625184, .negSucc 1606911, .ofNat 202944, .negSucc 17407, .ofNat 768]
noncomputable def poly5_48_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 748, .negSucc 9398, .ofNat 86975, .negSucc 631688, .ofNat 3747681, .negSucc 18664548, .ofNat 79581705, .negSucc 294818147, .ofNat 959775578, .negSucc 2770272682, .ofNat 7139578844, .negSucc 16521631277, .ofNat 34481788969, .negSucc 65130594876, .ofNat 111627434811, .negSucc 173917393141, .ofNat 246588663724, .negSucc 318274202416, .ofNat 373768288368, .negSucc 398760847510, .ofNat 385384855297, .negSucc 335805046127, .ofNat 261766465776, .negSucc 180151759057, .ofNat 106805352338, .negSucc 51673115635, .ofNat 17229210500, .negSucc 119857811, .negSucc 5615805379, .ofNat 5644871312, .negSucc 3825059135, .ofNat 2064669976, .negSucc 929948919, .ofNat 354644864, .negSucc 114591279, .ofNat 31106464, .negSucc 6970335, .ofNat 1250816, .negSucc 170431, .ofNat 15872, .negSucc 767]
noncomputable def poly5_48_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 709, .negSucc 8655, .ofNat 77772, .negSucc 548486, .ofNat 3163509, .negSucc 15356975, .ofNat 64112531, .negSucc 234166382, .ofNat 759008830, .negSucc 2210273817, .ofNat 5845146954, .negSucc 14169676012, .ofNat 31735894446, .negSucc 66074172492, .ofNat 128423204263, .negSucc 233562709793, .ofNat 397746057046, .negSucc 633869223678, .ofNat 944048779352, .negSucc 1311724103954, .ofNat 1697336212777, .negSucc 2041911654416, .ofNat 2280244782279, .negSucc 2360422887968, .ofNat 2261936905112, .negSucc 2003861073477, .ofNat 1638792172786, .negSucc 1235216753621, .ofNat 856451844460, .negSucc 545036128087, .ofNat 317493162964, .negSucc 168735823339, .ofNat 81491776800, .negSucc 35590857847, .ofNat 13972536904, .negSucc 4894152743, .ofNat 1515073824, .negSucc 409463247, .ofNat 95034912, .negSucc 18511007, .ofNat 2923392, .negSucc 353727, .ofNat 29440, .negSucc 1279]
noncomputable def poly5_48_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 627, .negSucc 7002, .ofNat 55940, .negSucc 336068, .ofNat 1540319, .negSucc 5214613, .ofNat 10837587, .ofNat 5863959, .negSucc 182874863, .ofNat 1047315206, .negSucc 4180316890, .ofNat 13499086922, .negSucc 37180882885, .ofNat 89669920711, .negSucc 192327433968, .ofNat 370651477933, .negSucc 646510328698, .ofNat 1026115553421, .negSucc 1487925721140, .ofNat 1977237696490, .negSucc 2413364732461, .ofNat 2710123234272, .negSucc 2803045502768, .ofNat 2671769056198, .negSucc 2347145420303, .ofNat 1899743538848, .negSucc 1415470200225, .ofNat 969575069172, .negSucc 609443782443, .ofNat 350673609072, .negSucc 184141154507, .ofNat 87903354232, .negSucc 37965951103, .ofNat 14748415792, .negSucc 5114959415, .ofNat 1568926832, .negSucc 420463119, .ofNat 96852864, .negSucc 18740703, .ofNat 2943296, .negSucc 354623, .ofNat 29440, .negSucc 1279]
noncomputable def poly5_48_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 77, .ofNat 1495, .negSucc 18763, .ofNat 173399, .negSucc 1257785, .ofNat 7456455, .negSucc 37143108, .ofNat 158650011, .negSucc 590087676, .ofNat 1934534283, .negSucc 5645053078, .ofNat 14780245257, .negSucc 34956146934, .ofNat 75098887210, .negSucc 147253150817, .ofNat 264568367762, .negSucc 436998417607, .ofNat 665346973528, .negSucc 935731044589, .ofNat 1217481015561, .negSucc 1467014805101, .ofNat 1637994845129, .negSucc 1694902763000, .ofNat 1624780243192, .negSucc 1441946275467, .ofNat 1183379721398, .negSucc 896737121865, .ofNat 626240497692, .negSucc 402097354523, .ofNat 236701814892, .negSucc 127312455371, .ofNat 62310327648, .negSucc 27613474975, .ofNat 11013763736, .negSucc 3924352263, .ofNat 1237489824, .negSucc 341186063, .ofNat 80924576, .negSucc 16142111, .ofNat 2617728, .negSucc 326463, .ofNat 28160, .negSucc 1279]
noncomputable def poly5_48_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 118, .ofNat 2319, .negSucc 29572, .ofNat 277361, .negSucc 2038526, .ofNat 12216153, .negSucc 61315840, .ofNat 262749735, .negSucc 974815563, .ofNat 3163600631, .negSucc 9047218267, .ofNat 22908132374, .negSucc 51465074523, .ofNat 102461479789, .negSucc 179662116334, .ofNat 273231746657, .negSucc 347345984700, .ofNat 331368017184, .negSucc 124295196395, .negSucc 379668673700, .ofNat 1245991238639, .negSucc 2450786353164, .ofNat 3853589212181, .negSucc 5214278089136, .ofNat 6257411785663, .negSucc 6761489544942, .ofNat 6634164962892, .negSucc 5939054294773, .ofNat 4863808512026, .negSucc 3647977184129, .ofNat 2505707970388, .negSucc 1574590517919, .ofNat 903469092212, .negSucc 471952939315, .ofNat 223559313328, .negSucc 95526392119, .ofNat 36572437944, .negSucc 12436452535, .ofNat 3713878848, .negSucc 959496943, .ofNat 210151200, .negSucc 37923167, .ofNat 5404928, .negSucc 568383, .ofNat 38912, .negSucc 1279]
noncomputable def poly5_48_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 117, .ofNat 2279, .negSucc 28791, .ofNat 267457, .negSucc 1946987, .ofNat 11560460, .negSucc 57539981, .ofNat 244874451, .negSucc 904418792, .ofNat 2932683160, .negSucc 8425597535, .ofNat 21605483166, .negSucc 49743397801, .ofNat 103325442382, .negSucc 194385284467, .ofNat 332223818290, .negSucc 517019790778, .ofNat 733781183798, .negSucc 950473252122, .ofNat 1123474238183, .negSucc 1210250760213, .ofNat 1184759621368, .negSucc 1048426693497, .ofNat 830878522505, .negSucc 579601565133, .ofNat 343408952964, .negSucc 157434725987, .ofNat 35772616074, .ofNat 26750047988, .negSucc 46693955387, .ofNat 42974879080, .negSucc 30564772707, .ofNat 18231631592, .negSucc 9384623519, .ofNat 4212327584, .negSucc 1651619463, .ofNat 563569008, .negSucc 165940015, .ofNat 41587264, .negSucc 8687135, .ofNat 1463872, .negSucc 188351, .ofNat 16640, .negSucc 767]
noncomputable def poly5_48_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 159, .ofNat 3147, .negSucc 40551, .ofNat 384873, .negSucc 2867803, .ofNat 17464325, .negSucc 89346255, .ofNat 391737299, .negSucc 1494376949, .ofNat 5018491330, .negSucc 14975934223, .ofNat 40013487601, .negSucc 96315615393, .ofNat 209930584731, .negSucc 416068886680, .ofNat 752417010979, .negSucc 1244981113046, .ofNat 1888974651465, .negSucc 2632416569617, .ofNat 3373004194138, .negSucc 3975928160115, .ofNat 4311052093855, .negSucc 4296518280225, .ofNat 3929557977523, .negSucc 3289298555112, .ofNat 2509488815924, .negSucc 1733784620267, .ofNat 1073711901922, .negSucc 585703262953, .ofNat 272070241452, .negSucc 99118525419, .ofNat 20170871700, .ofNat 6738018596, .negSucc 10649014847, .ofNat 7489395520, .negSucc 3920551255, .ofNat 1675153304, .negSucc 600568959, .ofNat 181671280, .negSucc 46065695, .ofNat 9625184, .negSucc 1606911, .ofNat 202944, .negSucc 17407, .ofNat 768]
noncomputable def poly5_48_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 748, .negSucc 9398, .ofNat 86975, .negSucc 631688, .ofNat 3747681, .negSucc 18664548, .ofNat 79581705, .negSucc 294818147, .ofNat 959775578, .negSucc 2770272682, .ofNat 7139578844, .negSucc 16521631277, .ofNat 34481788969, .negSucc 65130594876, .ofNat 111627434811, .negSucc 173917393141, .ofNat 246588663724, .negSucc 318274202416, .ofNat 373768288368, .negSucc 398760847510, .ofNat 385384855297, .negSucc 335805046127, .ofNat 261766465776, .negSucc 180151759057, .ofNat 106805352338, .negSucc 51673115635, .ofNat 17229210500, .negSucc 119857811, .negSucc 5615805379, .ofNat 5644871312, .negSucc 3825059135, .ofNat 2064669976, .negSucc 929948919, .ofNat 354644864, .negSucc 114591279, .ofNat 31106464, .negSucc 6970335, .ofNat 1250816, .negSucc 170431, .ofNat 15872, .negSucc 767]
noncomputable def poly5_48_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 749, .negSucc 9438, .ofNat 87758, .negSucc 641671, .ofNat 3840745, .negSucc 19339393, .ofNat 83533290, .negSucc 313947292, .ofNat 1037401089, .negSucc 3035710657, .ofNat 7899977676, .negSucc 18298394581, .ofNat 37583620746, .negSucc 67667915420, .ofNat 103832136806, .negSucc 125769053108, .ofNat 86336902653, .ofNat 96897110987, .negSucc 538864463716, .ofNat 1364477024212, .negSucc 2664183489607, .ofNat 4437767529504, .negSucc 6549581466599, .ofNat 8722960865927, .negSucc 10590567382700, .ofNat 11792530812425, .negSucc 12087729707733, .ofNat 11431761983602, .negSucc 9987434674094, .ofNat 8064535017090, .negSucc 6017752312035, .ofNat 4146969003371, .negSucc 2636113965664, .ofNat 1543185177364, .negSucc 830156488426, .ofNat 409289391048, .negSucc 184342710037, .ofNat 75557214809, .negSucc 28055312408, .ofNat 9387500112, .negSucc 2813321821, .ofNat 749802947, .negSucc 176268845, .ofNat 36203167, .negSucc 6421168, .ofNat 968386, .negSucc 121178, .ofNat 12006, .negSucc 847, .ofNat 32]
noncomputable def poly5_48_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 751, .negSucc 9521, .ofNat 89453, .negSucc 664374, .ofNat 4065051, .negSucc 21082679, .ofNat 94633161, .negSucc 373495469, .ofNat 1312152071, .negSucc 4143220888, .ofNat 11848861322, .negSucc 30878034983, .ofNat 73683613999, .negSucc 161633575024, .ofNat 326958010618, .negSucc 611442214529, .ofNat 1059317839945, .negSucc 1703156664626, .ofNat 2544889315177, .negSucc 3538341354025, .ofNat 4582430022597, .negSucc 5532675051362, .ofNat 6232068232259, .negSucc 6553045587705, .ofNat 6435315268426, .negSucc 5904210447458, .ofNat 5061951523290, .negSucc 4055876064661, .ofNat 3037037337495, .negSucc 2124867862781, .ofNat 1388529207483, .negSucc 846871496442, .ofNat 481551134948, .negSucc 254867910312, .ofNat 125259108510, .negSucc 56977636302, .ofNat 23883639215, .negSucc 9173401309, .ofNat 3205265863, .negSucc 1009686113, .ofNat 283538302, .negSucc 69979083, .ofNat 14901438, .negSucc 2669535, .ofNat 387764, .negSucc 43031, .ofNat 3264, .negSucc 127]
noncomputable def poly5_48_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 709, .negSucc 8655, .ofNat 77772, .negSucc 548486, .ofNat 3163509, .negSucc 15356975, .ofNat 64112531, .negSucc 234166382, .ofNat 759008830, .negSucc 2210273817, .ofNat 5845146954, .negSucc 14169676012, .ofNat 31735894446, .negSucc 66074172492, .ofNat 128423204263, .negSucc 233562709793, .ofNat 397746057046, .negSucc 633869223678, .ofNat 944048779352, .negSucc 1311724103954, .ofNat 1697336212777, .negSucc 2041911654416, .ofNat 2280244782279, .negSucc 2360422887968, .ofNat 2261936905112, .negSucc 2003861073477, .ofNat 1638792172786, .negSucc 1235216753621, .ofNat 856451844460, .negSucc 545036128087, .ofNat 317493162964, .negSucc 168735823339, .ofNat 81491776800, .negSucc 35590857847, .ofNat 13972536904, .negSucc 4894152743, .ofNat 1515073824, .negSucc 409463247, .ofNat 95034912, .negSucc 18511007, .ofNat 2923392, .negSucc 353727, .ofNat 29440, .negSucc 1279]
noncomputable def poly5_48_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 667, .negSucc 7785, .ofNat 65926, .negSucc 429256, .ofNat 2217682, .negSucc 9199668, .ofNat 30294137, .negSucc 74274008, .ofNat 98308799, .ofNat 204073400, .negSucc 2030225715, .ofNat 8934181565, .negSucc 29597611896, .ofNat 82003689667, .negSucc 198056382541, .ofNat 426029495750, .negSucc 826778002447, .ofNat 1459903897715, .negSucc 2359428048442, .ofNat 3504821413008, .negSucc 4799751238357, .ofNat 6072961726531, .negSucc 7109644296979, .ofNat 7708201997976, .negSucc 7742850625686, .ofNat 7205966613533, .negSucc 6210965238095, .ofNat 4954175650171, .negSucc 3652899810954, .ofNat 2485993308638, .negSucc 1558551897618, .ofNat 897982828574, .negSucc 474114276051, .ofNat 228585378556, .negSucc 100215394923, .ofNat 39749077540, .negSucc 14175056147, .ofNat 4510098072, .negSucc 1267930843, .ofNat 311023832, .negSucc 65456783, .ofNat 11542016, .negSucc 1645743, .ofNat 179040, .negSucc 13311, .ofNat 512]
noncomputable def poly5_48_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 627, .negSucc 7002, .ofNat 55940, .negSucc 336068, .ofNat 1540319, .negSucc 5214613, .ofNat 10837587, .ofNat 5863959, .negSucc 182874863, .ofNat 1047315206, .negSucc 4180316890, .ofNat 13499086922, .negSucc 37180882885, .ofNat 89669920711, .negSucc 192327433968, .ofNat 370651477933, .negSucc 646510328698, .ofNat 1026115553421, .negSucc 1487925721140, .ofNat 1977237696490, .negSucc 2413364732461, .ofNat 2710123234272, .negSucc 2803045502768, .ofNat 2671769056198, .negSucc 2347145420303, .ofNat 1899743538848, .negSucc 1415470200225, .ofNat 969575069172, .negSucc 609443782443, .ofNat 350673609072, .negSucc 184141154507, .ofNat 87903354232, .negSucc 37965951103, .ofNat 14748415792, .negSucc 5114959415, .ofNat 1568926832, .negSucc 420463119, .ofNat 96852864, .negSucc 18740703, .ofNat 2943296, .negSucc 354623, .ofNat 29440, .negSucc 1279]
noncomputable def poly5_48_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 77, .ofNat 1494, .negSucc 18723, .ofNat 172612, .negSucc 1247638, .ofNat 7360081, .negSucc 36424444, .ofNat 154270641, .negSucc 567675446, .ofNat 1836288029, .negSucc 5270653225, .ofNat 13525651531, .negSucc 31226098673, .ofNat 65189035683, .negSucc 123591940695, .ofNat 213564947515, .negSucc 337386033761, .ofNat 488588943840, .negSucc 650186216636, .ofNat 796974958695, .negSucc 902151938960, .ofNat 945952354344, .negSucc 922373627121, .ofNat 840634540384, .negSucc 720756374042, .ofNat 585808209494, .negSucc 454818897031, .ofNat 339283386296, .negSucc 243618886549, .ofNat 167799488756, .negSucc 109963387059, .ofNat 67806275216, .negSucc 38874151667, .ofNat 20483694184, .negSucc 9814081375, .ofNat 4232108720, .negSucc 1625779847, .ofNat 550160720, .negSucc 161839855, .ofNat 40694528, .negSucc 8547615, .ofNat 1449408, .negSucc 187583, .ofNat 16640, .negSucc 767]
noncomputable def poly5_48_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 118, .ofNat 2316, .negSucc 29451, .ofNat 274964, .negSucc 2007455, .ofNat 11919904, .negSucc 59101395, .ofNat 249242287, .negSucc 905715121, .ofNat 2861186198, .negSucc 7897925023, .ofNat 19071030421, .negSucc 40106793827, .ofNat 72430399087, .negSucc 108313235366, .ofNat 120162906473, .negSucc 49635257850, .negSucc 195241085573, .ofNat 724948412673, .negSucc 1630469648277, .ofNat 2930245674560, .negSucc 4524733843470, .ofNat 6187314210578, .negSucc 7609288470718, .ofNat 8490598100529, .negSucc 8640794760945, .ofNat 8044645050531, .negSucc 6862064812871, .ofNat 5364652190978, .negSucc 3841184526191, .ofNat 2514730538474, .negSucc 1501146514543, .ofNat 813800257744, .negSucc 398413287527, .ofNat 174762909028, .negSucc 67910137007, .ofNat 22975486840, .negSucc 6572505487, .ofNat 1498690376, .negSucc 229987919, .ofNat 2623920, .ofNat 12351232, .negSucc 4746079, .ofNat 1083840, .negSucc 166079, .ofNat 16128, .negSucc 767]
noncomputable def poly5_48_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 118, .ofNat 2319, .negSucc 29578, .ofNat 277604, .negSucc 2043361, .ofNat 12279124, .negSucc 61919351, .ofNat 267286681, .negSucc 1002665046, .ofNat 3307083013, .negSucc 9680191261, .ofNat 25335531427, .negSucc 59653249328, .ofNat 126986652504, .negSucc 245388704714, .ofNat 431836202136, .negSucc 693777820466, .ofNat 1019326011751, .negSucc 1370979308988, .ofNat 1688337104324, .negSucc 1902293250998, .ofNat 1957288757247, .negSucc 1832572396305, .ofNat 1552068423930, .negSucc 1177173077037, .ofNat 785327177798, .negSucc 444391837383, .ofNat 194251084048, .negSucc 42152278147, .negSucc 29344887075, .ofNat 48470826648, .negSucc 41825449399, .ofNat 27701562040, .negSucc 15274352631, .ofNat 7206946480, .negSucc 2936213247, .ofNat 1032805152, .negSucc 311637759, .ofNat 79664064, .negSucc 16908287, .ofNat 2885120, .negSucc 374655, .ofNat 33280, .negSucc 1535]
noncomputable def poly5_48_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 160, .ofNat 3184, .negSucc 41214, .ofNat 392503, .negSucc 2930746, .ofNat 17856334, .negSucc 91222643, .ofNat 398492232, .negSucc 1510429150, .ofNat 5023464958, .negSucc 14787195400, .ofNat 38783297531, .negSucc 91087983296, .ofNat 192251180918, .negSucc 365388916872, .ofNat 625566207382, .negSucc 962983758366, .ofNat 1325995739563, .negSucc 1615254762985, .ofNat 1700378312018, .negSucc 1461886885553, .ofNat 845888676224, .ofNat 94084148726, .negSucc 1193929989210, .ofNat 2223870181928, .negSucc 2965325743042, .ofNat 3285129856234, .negSucc 3173177057229, .ofNat 2729510476120, .negSucc 2112975027945, .ofNat 1479900326196, .negSucc 939946519815, .ofNat 541552782176, .negSucc 282693523587, .ofNat 133358700856, .negSucc 56634918151, .ofNat 21538528512, .negSucc 7284455207, .ofNat 2171061232, .negSucc 563381679, .ofNat 125218752, .negSucc 23290911, .ofNat 3500864, .negSucc 401471, .ofNat 31488, .negSucc 1279]
noncomputable def poly5_48_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 746, .negSucc 9318, .ofNat 85402, .negSucc 611429, .ofNat 3555518, .negSucc 17233363, .ofNat 70867464, .negSucc 250218583, .ofNat 763982458, .negSucc 2021534994, .ofNat 4614956884, .negSucc 8942043915, .ofNat 14056490633, .negSucc 15394202684, .ofNat 1572400666, .ofNat 48434644886, .negSucc 165232854855, .ofNat 383292582953, .negSucc 728577102767, .ofNat 1202317170607, .negSucc 1767827204853, .ofNat 2348690774535, .negSucc 2843243184454, .ofNat 3152745849072, .negSucc 3212877653854, .ofNat 3015053403024, .negSucc 2608096786365, .ofNat 2079996985452, .negSucc 1528593424937, .ofNat 1033982723528, .negSucc 642624228551, .ofNat 366078940240, .negSucc 190552731939, .ofNat 90278447488, .negSucc 38741829991, .ofNat 14969222464, .negSucc 5168812423, .ofNat 1579926704, .negSucc 422281071, .ofNat 97082560, .negSucc 18760607, .ofNat 2944192, .negSucc 354623, .ofNat 29440, .negSucc 1279]
noncomputable def poly5_48_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 746, .negSucc 9316, .ofNat 85320, .negSucc 609779, .ofNat 3533811, .negSucc 17023505, .ofNat 69278610, .negSucc 240415298, .ofNat 713335513, .negSucc 1798145358, .ofNat 3761561481, .negSucc 6087575682, .ofNat 5628270104, .ofNat 6705291477, .negSucc 50094417506, .ofNat 156354543015, .negSucc 366556960338, .ofNat 717474842345, .negSucc 1217578465601, .ofNat 1820140237792, .negSucc 2408810012302, .ofNat 2812107617164, .negSucc 2852803874795, .ofNat 2418585300581, .negSucc 1522700081382, .ofNat 320840937625, .ofNat 931171622872, .negSucc 1963892524232, .ofNat 2585784583571, .negSucc 2738327789709, .ofNat 2494033384120, .negSucc 2006716151146, .ofNat 1444184522643, .negSucc 934874432767, .ofNat 545265543101, .negSucc 286222861595, .ofNat 134742995410, .negSucc 56541615254, .ofNat 20953578071, .negSucc 6762831271, .ofNat 1860053970, .negSucc 419845196, .ofNat 71805522, .negSucc 7124928, .negSucc 447856, .ofNat 361090, .negSucc 80986, .ofNat 10726, .negSucc 847, .ofNat 32]
noncomputable def poly5_48_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 747, .negSucc 9357, .ofNat 86146, .negSucc 620675, .ofNat 3639626, .negSucc 17830002, .ofNat 74301032, .negSucc 266684888, .ofNat 831068516, .negSucc 2257106639, .ofNat 5335993042, .negSucc 10883609429, .ofNat 18694192174, .negSucc 25304472029, .ofNat 20711810493, .ofNat 14557256882, .negSucc 109168057714, .ofNat 294241459399, .negSucc 589066449334, .ofNat 983049867057, .negSucc 1422990741158, .ofNat 1816257302891, .negSucc 2054912021711, .ofNat 2054524786375, .negSucc 1790760989322, .ofNat 1314646085177, .negSucc 736835847746, .ofNat 187397371530, .ofNat 229540815305, .negSucc 465452697905, .ofNat 530755703077, .negSucc 475682729570, .ofNat 362261737828, .negSucc 241435057208, .ofNat 142646141954, .negSucc 75116046670, .ofNat 35293585991, .negSucc 14769105869, .ofNat 5480988127, .negSucc 1791926353, .ofNat 511275278, .negSucc 125669963, .ofNat 26133534, .negSucc 4479391, .ofNat 608116, .negSucc 61207, .ofNat 4032, .negSucc 127]
noncomputable def poly5_48_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 749, .negSucc 9442, .ofNat 87919, .negSucc 644860, .ofNat 3882173, .negSucc 19736345, .ofNat 86524761, .negSucc 332412636, .ofNat 1133408683, .negSucc 3464867543, .ofNat 9575195215, .negSucc 24079527539, .ofNat 55397104568, .negSucc 117077592739, .ofNat 228035588109, .negSucc 410320739481, .ofNat 683290884999, .negSucc 1054375280544, .ofNat 1508911645493, .negSucc 2003766594739, .ofNat 2469865348656, .negSucc 2826057357224, .ofNat 3001434683704, .negSucc 2957994399872, .ofNat 2703855129946, .negSucc 2290818184873, .ofNat 1797270640760, .negSucc 1304119079757, .ofNat 873800912772, .negSucc 539540180519, .ofNat 306232486272, .negSucc 159265892891, .ofNat 75602047688, .negSucc 32596238951, .ofNat 12687943120, .negSucc 4424916599, .ofNat 1369376080, .negSucc 371386447, .ofNat 86813760, .negSucc 17089759, .ofNat 2737088, .negSucc 337087, .ofNat 28672, .negSucc 1279]
noncomputable def poly5_48_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 706, .negSucc 8532, .ofNat 75291, .negSucc 515684, .ofNat 2843941, .negSucc 12911664, .ofNat 48814622, .negSucc 153743515, .ofNat 396587713, .negSucc 789101812, .ofNat 939056932, .ofNat 878760793, .negSucc 9582788929, .ofNat 36098119208, .negSucc 100246315602, .ofNat 231532118994, .negSucc 464792088390, .ofNat 828595130875, .negSucc 1327812767717, .ofNat 1926903409977, .negSucc 2543978355050, .ofNat 3063901409799, .negSucc 3370396429785, .ofNat 3386045561280, .negSucc 3102182955438, .ofNat 2583606820452, .negSucc 1945167259505, .ofNat 1311522403907, .negSucc 778890884546, .ofNat 394324710556, .negSucc 157063925070, .ofNat 35453537522, .ofNat 12114710252, .negSucc 21642221583, .ofNat 16867239724, .negSucc 9814317211, .ofNat 4691633500, .negSucc 1899128495, .ofNat 656606228, .negSucc 193474327, .ofNat 48089136, .negSucc 9892383, .ofNat 1631376, .negSucc 204127, .ofNat 17408, .negSucc 767]
noncomputable def poly5_48_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 664, .negSucc 7665, .ofNat 63570, .negSucc 399011, .ofNat 1932328, .negSucc 7091001, .ofNat 17592520, .negSucc 10188241, .negSucc 177901235, .ofNat 1236054029, .negSucc 5410506960, .ofNat 18726719019, .negSucc 54860286698, .ofNat 140349890519, .negSucc 319178237565, .ofNat 652648832613, .negSucc 1209489240600, .ofNat 2043277360053, .negSucc 3160551603260, .ofNat 4491278971052, .negSucc 5878528150092, .ofNat 7100725663224, .negSucc 7926533469502, .ofNat 8184937793239, .negSucc 7821959979270, .ofNat 6918658015350, .negSucc 5662359159377, .ofNat 4284788808246, .negSucc 2994489051841, .ofNat 1929692460688, .negSucc 1144258546023, .ofNat 622718117812, .negSucc 310010459843, .ofNat 140617721128, .negSucc 57829326311, .ofNat 21432302040, .negSucc 7104349367, .ofNat 2086242816, .negSucc 536056687, .ofNat 118536864, .negSucc 22038623, .ofNat 3327360, .negSucc 385343, .ofNat 30720, .negSucc 1279]
noncomputable def poly5_48_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 79, .ofNat 1574, .negSucc 20296, .ofNat 192871, .negSucc 1439801, .ofNat 8791266, .negSucc 45138685, .ofNat 198870205, .negSucc 763468566, .ofNat 2585025717, .negSucc 7795275185, .ofNat 21105238893, .negSucc 51651397009, .ofNat 114925427875, .negSucc 233646974840, .ofNat 435916985543, .negSucc 749207552341, .ofNat 1190155729210, .negSucc 1752531607772, .ofNat 2398052976813, .negSucc 3055363999111, .ofNat 3630448175007, .negSucc 4027383277352, .ofNat 4173532148514, .negSucc 4040439380235, .ofNat 3652534728154, .negSucc 3080144893897, .ofNat 2419400229560, .negSucc 1766596506107, .ofNat 1196137340972, .negSucc 748762556475, .ofNat 431820545480, .negSucc 228496934687, .ofNat 110407496808, .negSucc 48441320087, .ofNat 19170224720, .negSucc 6787621935, .ofNat 2128836608, .negSucc 583950495, .ofNat 137761216, .negSucc 27307455, .ofNat 4393600, .negSucc 542207, .ofNat 46080, .negSucc 2047]
noncomputable def poly5_48_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 121, .ofNat 2438, .negSucc 31889, .ofNat 306856, .negSucc 2314389, .ofNat 14235792, .negSucc 73356075, .ofNat 322774281, .negSucc 1229780697, .ofNat 4098751497, .negSucc 12036341218, .ofNat 31281849320, .negSucc 72062144469, .ofNat 146803605985, .negSucc 262239789679, .ofNat 402286502597, .negSucc 502529120842, .ofNat 425336645784, .ofNat 46234410788, .negSucc 1174806434697, .ofNat 3185619151865, .negSucc 6150393755810, .ofNat 9884091802382, .negSucc 13913664036064, .ofNat 17558465401847, .negSucc 20112484635745, .ofNat 21063546381137, .negSucc 20257719320706, .ofNat 17937871448644, .negSucc 14644047332991, .ofNat 11026516234630, .negSucc 7654831669061, .ofNat 4894098746052, .negSucc 2876472897659, .ofNat 1550184940556, .negSucc 763422389651, .ofNat 342061192288, .negSucc 138671335551, .ofNat 50507580856, .negSucc 16380319303, .ofNat 4675999712, .negSucc 1157296911, .ofNat 243328288, .negSucc 42244255, .ofNat 5807232, .negSucc 591167, .ofNat 39424, .negSucc 1279]
noncomputable def poly5_48_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 121, .ofNat 2440, .negSucc 31975, .ofNat 308675, .negSucc 2339610, .ofNat 14493569, .negSucc 75426799, .ofNat 336387123, .negSucc 1305079479, .ofNat 4456376257, .negSucc 13517293214, .ofNat 36693812123, .negSucc 89684330030, .ofNat 198335533472, .negSucc 398457544898, .ofNat 729546928986, .negSucc 1220386923224, .ofNat 1868569620820, .negSucc 2621780283565, .ofNat 3372591540245, .negSucc 3976240741304, .ofNat 4291013755644, .negSucc 4227582777887, .ofNat 3785254738796, .negSucc 3056478293040, .ofNat 2195807265437, .negSucc 1367402355481, .ofNat 695094763000, .negSucc 235359620209, .negSucc 20322318989, .ofNat 121914830024, .negSucc 131494283867, .ofNat 101241213828, .negSucc 64070756931, .ofNat 34823201592, .negSucc 16533164351, .ofNat 6896752200, .negSucc 2526826231, .ofNat 809173088, .negSucc 224435567, .ofNat 53159520, .negSucc 10525663, .ofNat 1685504, .negSucc 206527, .ofNat 17408, .negSucc 767]
noncomputable def poly5_48_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 164, .ofNat 3348, .negSucc 44521, .ofNat 436202, .negSucc 3356171, .ofNat 21109011, .negSucc 111554772, .ofNat 505302813, .negSucc 1991512705, .ofNat 6909579207, .negSucc 21300063680, .ofNat 58777723085, .negSucc 146077405121, .ofNat 328580283913, .negSucc 671635116997, .ofNat 1251565678794, .negSucc 2131469656026, .ofNat 3323393863589, .negSucc 4749210527497, .ofNat 6221769533101, .negSucc 7467307649309, .ofNat 8194821030478, .negSucc 8192896105244, .ofNat 7413640384870, .negSucc 6002206075820, .ofNat 4253530789593, .negSucc 2513657514802, .ofNat 1070096378962, .negSucc 77986046069, .negSucc 453559863069, .ofNat 622126821790, .negSucc 568757752943, .ofNat 422263385056, .negSucc 269260670483, .ofNat 150745734300, .negSucc 74773328519, .ofNat 32948475288, .negSucc 12880159767, .ofNat 4446783496, .negSucc 1345621919, .ofNat 352955728, .negSucc 78981791, .ofNat 14732960, .negSucc 2211327, .ofNat 251840, .negSucc 19455, .ofNat 768]
noncomputable def poly5_48_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 39, .ofNat 786, .negSucc 10105, .ofNat 95549, .negSucc 707803, .ofNat 4274182, .negSucc 21612733, .ofNat 93279694, .negSucc 348464837, .ofNat 1138382311, .negSucc 3276128720, .ofNat 8345005145, .negSucc 18851895442, .ofNat 37717700755, .negSucc 66397622931, .ofNat 101184784512, .negSucc 128323384801, .ofNat 120311973097, .negSucc 37213473912, .negSucc 163714236626, .ofNat 510274679822, .negSucc 995298068974, .ofNat 1564545071727, .negSucc 2122053283029, .ofNat 2555174337168, .negSucc 2770959429020, .ofNat 2728096291628, .negSucc 2449618318391, .ofNat 2011094659316, .negSucc 1511244356625, .ofNat 1039478671096, .negSucc 653884905243, .ofNat 375548870688, .negSucc 196442461051, .ofNat 93273066384, .negSucc 40026423775, .ofNat 15438458608, .negSucc 5314510167, .ofNat 1618003504, .negSucc 430502223, .ofNat 98503808, .negSucc 18946911, .ofNat 2960832, .negSucc 355391, .ofNat 29440, .negSucc 1279]
noncomputable def poly5_48_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 39, .ofNat 786, .negSucc 10104, .ofNat 95508, .negSucc 706976, .ofNat 4263241, .negSucc 21505922, .ofNat 92458749, .negSucc 343287982, .ofNat 1110816096, .negSucc 3149493740, .ofNat 7834673228, .negSucc 17023264016, .ofNat 31826642362, .negSucc 49176723850, .ofNat 55157118660, .negSucc 15145509211, .negSucc 136955770423, .ofNat 505368886583, .negSucc 1228138673935, .ofNat 2455901812496, .negSucc 4312151500231, .ofNat 6840768130984, .negSucc 9954754893907, .ofNat 13405934296685, .negSucc 16795242413909, .ofNat 19634369186253, .negSucc 21451926572253, .ofNat 21916367995926, .negSucc 20933707107764, .ofNat 18680868867987, .negSucc 15557936307064, .ofNat 12075571177979, .negSucc 8720536792763, .ofNat 5848208536268, .negSucc 3634033599927, .ofNat 2087118804195, .negSucc 1104702884064, .ofNat 537090485831, .negSucc 238946346775, .ofNat 96849695946, .negSucc 35582758550, .ofNat 11780976737, .negSucc 3491319246, .ofNat 918946864, .negSucc 212919869, .ofNat 42985426, .negSucc 7470541, .ofNat 1100291, .negSucc 134032, .ofNat 12886, .negSucc 879, .ofNat 32]
noncomputable def poly5_48_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 39, .ofNat 787, .negSucc 10147, .ofNat 96419, .negSucc 719650, .ofNat 4393454, .negSucc 22559428, .ofNat 99448763, .negSucc 382400729, .ofNat 1299197147, .negSucc 3942754180, .ofNat 10791366002, .negSucc 26875691640, .ofNat 61421088480, .negSucc 129866121012, .ofNat 256028999517, .negSucc 474034328760, .ofNat 829232167433, .negSucc 1376518595075, .ofNat 2173408055237, .negSucc 3264996112746, .ofNat 4660239928044, .negSucc 6304514073731, .ofNat 8060193052248, .negSucc 9710218497246, .ofNat 10994352830642, .negSucc 11673714770954, .ofNat 11602689868138, .negSucc 10778764599218, .ofNat 9347368403257, .negSucc 7558366100062, .ofNat 5692660903354, .negSucc 3989079799835, .ofNat 2597662441754, .negSucc 1569857688599, .ofNat 879065187215, .negSucc 455243065493, .ofNat 217530330804, .negSucc 95630381387, .ofNat 38538028652, .negSucc 14170593526, .ofNat 4726227255, .negSucc 1418894379, .ofNat 379650920, .negSucc 89359913, .ofNat 18179090, .negSucc 3118507, .ofNat 434828, .negSucc 46423, .ofNat 3392, .negSucc 127]
noncomputable def poly5_48_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 39, .ofNat 788, .negSucc 10189, .ofNat 97284, .negSucc 731288, .ofNat 4508432, .negSucc 23448341, .ofNat 105045246, .negSucc 411882143, .ofNat 1431687597, .negSucc 4458042756, .ofNat 12544477863, .negSucc 32134948311, .ofNat 75411927535, .negSucc 162983163198, .ofNat 325845655048, .negSucc 604818116237, .ofNat 1045276799056, .negSucc 1685684047384, .ofNat 2540526926218, .negSucc 3581684597770, .ofNat 4725638231963, .negSucc 5835117673956, .ofNat 6740682550898, .negSucc 7280150836568, .ofNat 7344522800194, .negSucc 6913177977954, .ofNat 6063068619350, .negSucc 4946772326021, .ofNat 3747809839180, .negSucc 2631208778601, .ofNat 1707720458820, .negSucc 1021795183943, .ofNat 561831033992, .negSucc 282823839091, .ofNat 129770577768, .negSucc 53988311351, .ofNat 20236065728, .negSucc 6780613015, .ofNat 2011350832, .negSucc 521587919, .ofNat 116283008, .negSucc 21771487, .ofNat 3305792, .negSucc 384447, .ofNat 30720, .negSucc 1279]
noncomputable def poly5_48_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 744, .negSucc 9236, .ofNat 83744, .negSucc 589396, .ofNat 3339124, .negSucc 15558603, .ofNat 60231973, .negSucc 193237321, .ofNat 501155859, .negSucc 961684620, .ofNat 833292331, .ofNat 3113059909, .negSucc 20547196210, .ofNat 74629912670, .negSucc 211847617166, .ofNat 511592191203, .negSucc 1088877966682, .ofNat 2081402629073, .negSucc 3614494667880, .ofNat 5746235356135, .negSucc 8408227816501, .ofNat 11368474061165, .negSucc 14243109394674, .ofNat 16568651584791, .negSucc 17920029250394, .ofNat 18034659444115, .negSucc 16893984498725, .ofNat 14728454255536, .negSucc 11944031772813, .ofNat 9001400171682, .negSucc 6295957044663, .ofNat 4079998743779, .negSucc 2444420015940, .ofNat 1350454883042, .negSucc 685832414883, .ofNat 318986456268, .negSucc 135272838963, .ofNat 52025005192, .negSucc 18028547991, .ofNat 5584554588, .negSucc 1530865539, .ofNat 366588232, .negSucc 75367423, .ofNat 12983632, .negSucc 1807375, .ofNat 191584, .negSucc 13823, .ofNat 512]
noncomputable def poly5_48_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 701, .negSucc 8328, .ofNat 71200, .negSucc 461954, .ofNat 2324337, .negSucc 8967389, .ofNat 24347453, .negSucc 26240442, .negSucc 172927607, .ofNat 1424792852, .negSucc 6640697030, .ofNat 23954351116, .negSucc 72539690511, .ofNat 191029860327, .negSucc 446029041162, .ofNat 934646187293, .negSucc 1772468152502, .ofNat 3060439166685, .negSucc 4833177485380, .ofNat 7005320245614, .negSucc 9343691567723, .ofNat 11491328092176, .negSucc 13050021436236, .ofNat 13698106530280, .negSucc 13296774538237, .ofNat 11937572491852, .negSucc 9909248118529, .ofNat 7600002547320, .negSucc 5379534321239, .ofNat 3508711312304, .negSucc 2104375937539, .ofNat 1157532881392, .negSucc 582054968583, .ofNat 266487026464, .negSucc 110543693207, .ofNat 41295677248, .negSucc 13788235615, .ofNat 4075632768, .negSucc 1053372671, .ofNat 234130432, .negSucc 43722623, .ofNat 6625280, .negSucc 769407, .ofNat 61440, .negSucc 2559]
noncomputable def poly5_48_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 81, .ofNat 1654, .negSucc 21868, .ofNat 213089, .negSucc 1631137, .ofNat 10211517, .negSucc 53746405, .ofNat 242654731, .negSucc 954163652, .ofNat 3306971805, .negSucc 10199238661, .ofNat 28212180148, .negSucc 70447701766, .ofNat 159677178080, .negSucc 330062109197, .ofNat 624697961922, .negSucc 1086364440552, .ofNat 1741106710487, .negSucc 2578506585374, .ofNat 3536828137290, .negSucc 4502525174443, .ofNat 5329575072663, .negSucc 5875487570657, .ofNat 6041858129980, .negSucc 5803447547741, .ofNat 5213925642581, .negSucc 4386709477434, .ofNat 3460027336086, .negSucc 2560698789435, .ofNat 1779039613818, .negSucc 1160180931781, .ofNat 709583421296, .negSucc 406266596963, .ofNat 217087923692, .negSucc 107799165939, .ofNat 49468000280, .negSucc 20833812031, .ofNat 7986725176, .negSucc 2759891063, .ofNat 849761792, .negSucc 229841839, .ofNat 53635744, .negSucc 10539231, .ofNat 1683072, .negSucc 206271, .ofNat 17408, .negSucc 767]
noncomputable def poly5_48_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 124, .ofNat 2560, .negSucc 34324, .ofNat 338624, .negSucc 2618805, .ofNat 16518212, .negSucc 87283435, .ofNat 393795581, .negSucc 1538124380, .ofNat 5253708906, .negSucc 15803242538, .ofNat 42040960542, .negSucc 99031099914, .ofNat 205981430234, .negSucc 374776982594, .ofNat 583030137051, .negSucc 731005262682, .ofNat 595134810108, .ofNat 191840238511, .negSucc 2094995932944, .ofNat 5541037212816, .negSucc 10711109078648, .ofNat 17339071320413, .negSucc 24625712090113, .ofNat 31355068083144, .negSucc 36212371206993, .ofNat 38194939242612, .negSucc 36943159132183, .ofNat 32844581312047, .negSucc 26870764336841, .ofNat 20232352951800, .negSucc 14010746733727, .ofNat 8909975799070, .negSucc 5191419669947, .ofNat 2762398485828, .negSucc 1336598586207, .ofNat 584734238324, .negSucc 229556959399, .ofNat 80055573184, .negSucc 24451515167, .ofNat 6404678008, .negSucc 1389908751, .ofNat 233600976, .negSucc 25146943, .negSucc 22687, .ofNat 658752, .negSucc 142783, .ofNat 15616, .negSucc 767]
noncomputable def poly5_48_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 124, .ofNat 2562, .negSucc 34413, .ofNat 340573, .negSucc 2646793, .ofNat 16814535, .negSucc 89749285, .ofNat 410585599, .negSucc 1634285512, .ofNat 5726327985, .negSucc 17827041274, .ofNat 49681086398, .negSucc 124700052719, .ofNat 283324314228, .negSucc 585097446731, .ofNat 1101922286205, .negSucc 1897611830075, .ofNat 2994183643423, .negSucc 4334884115783, .ofNat 5762896860985, .negSucc 7035557154617, .ofNat 7881644110967, .negSucc 8087164786133, .ofNat 7575115892349, .negSucc 6441119113276, .ofNat 4925048766405, .negSucc 3329902610317, .ofNat 1924813778182, .negSucc 874002541641, .ofNat 216081043206, .ofNat 109107438952, .negSucc 209309997591, .ofNat 191537489876, .negSucc 133597768371, .ofNat 77799116264, .negSucc 39014463463, .ofNat 17039911928, .negSucc 6495844631, .ofNat 2153616000, .negSucc 615737391, .ofNat 149731872, .negSucc 30319071, .ofNat 4945280, .negSucc 614463, .ofNat 52224, .negSucc 2303]
noncomputable def poly5_48_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 168, .ofNat 3513, .negSucc 47866, .ofNat 480601, .negSucc 3789889, .ofNat 24432261, .negSucc 132341853, .ofNat 614381791, .negSucc 2481227581, .ofNat 8818500590, .negSucc 27833957789, .ofNat 78588383444, .negSucc 199647898053, .ofNat 458451564741, .negSucc 954974281212, .ofNat 1809205776585, .negSucc 3122424780281, .ofNat 4911943829338, .negSucc 7038190025427, .ofNat 9163020035650, .negSucc 10782940724313, .ofNat 11357086228050, .negSucc 10500671667022, .ofNat 8165444912368, .negSucc 4714191937883, .ofNat 835730618454, .ofNat 2675538410168, .negSucc 5180359220314, .ofNat 6380320867394, .negSucc 6356247396419, .ofNat 5464612325856, .negSucc 4161633107085, .ofNat 2842110231068, .negSucc 1750759972475, .ofNat 974992040064, .negSucc 490825552963, .ofNat 222942094296, .negSucc 91053606431, .ofNat 33269767216, .negSucc 10801138359, .ofNat 3087398640, .negSucc 767582223, .ofNat 163242624, .negSucc 29003103, .ofNat 4154176, .negSucc 452415, .ofNat 33536, .negSucc 1279]
noncomputable def poly5_48_s45 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 40, .ofNat 826, .negSucc 10890, .ofNat 105614, .negSucc 802524, .ofNat 4971014, .negSucc 25779681, .ofNat 114068576, .negSucc 436565665, .ofNat 1459468359, .negSucc 4290329762, .ofNat 11130522598, .negSucc 25488387321, .ofNat 51274701555, .negSucc 89396157480, .ofNat 130635477830, .negSucc 145289988152, .ofNat 73449728877, .ofNat 176454025829, .negSucc 712239674435, .ofNat 1622144365543, .negSucc 2926192342349, .ofNat 4534689447188, .negSucc 6238571262418, .ofNat 7747108296158, .negSucc 8766948462547, .ofNat 9093719794555, .negSucc 8677549375270, .ofNat 7634244848706, .negSucc 6199338128443, .ofNat 4648069081486, .negSucc 3216461053709, .ofNat 2052155822768, .negSucc 1205145629843, .ofNat 649904738564, .negSucc 320857603203, .ofNat 144458736088, .negSucc 59025562623, .ofNat 21756038392, .negSucc 7179241351, .ofNat 2100711584, .negSucc 538310543, .ofNat 118804000, .negSucc 22060191, .ofNat 3328256, .negSucc 385343, .ofNat 30720, .negSucc 1279]
noncomputable def poly5_48_s46 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 40, .ofNat 826, .negSucc 10889, .ofNat 105571, .negSucc 801613, .ofNat 4958341, .negSucc 25649513, .ofNat 113016066, .negSucc 429590098, .ofNat 1420510005, .negSucc 4103244552, .ofNat 10346154100, .negSucc 22582970856, .ofNat 41675779526, .negSucc 60892569637, .ofNat 54080097287, .ofNat 41654199772, .negSucc 343404730945, .ofNat 1028280389937, .negSucc 2312170476619, .ofNat 4390955120443, .negSucc 7349870203625, .ofNat 11069718381079, .negSucc 15175672523374, .ofNat 19070845788645, .negSucc 22066631589286, .ofNat 23575654568217, .negSucc 23295467591261, .ofNat 21306037310679, .negSucc 18038642960659, .ofNat 14131191760183, .negSucc 10233823933783, .ofNat 6843210004149, .negSucc 4219787257496, .ofNat 2397307862478, .negSucc 1254974644516, .ofNat 606978828326, .negSucc 273214479367, .ofNat 116124628825, .negSucc 47661736110, .ofNat 19354502620, .negSucc 7866349207, .ofNat 3158091495, .negSucc 1211420079, .ofNat 427296145, .negSucc 133989418, .ofNat 36308354, .negSucc 8279488, .ofNat 1542368, .negSucc 225745, .ofNat 24460, .negSucc 1759, .ofNat 64]
noncomputable def poly5_48_s47 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 40, .ofNat 827, .negSucc 10933, .ofNat 106524, .negSucc 815154, .ofNat 5100276, .negSucc 26819730, .ofNat 120918392, .negSucc 474531764, .ofNat 1640183068, .negSucc 5040507585, .ofNat 13879541158, .negSucc 34468791322, .ofNat 77640690952, .negSucc 159443922616, .ofNat 300027663721, .negSucc 520050611283, .ofNat 835386721044, .negSucc 1252793280478, .ofNat 1769998538123, .negSucc 2381688204012, .ofNat 3088123611652, .negSucc 3898473465515, .ofNat 4820945008198, .negSucc 5839049172643, .ofNat 6884916022555, .negSucc 7828428995256, .ofNat 8497282793638, .negSucc 8727282666294, .ofNat 8423135183980, .negSucc 7600509543837, .ofNat 6387654416565, .negSucc 4985288200818, .ofNat 3604100874402, .negSucc 2407802155998, .ofNat 1482761982252, .negSucc 839324264656, .ofNat 435292519429, .negSucc 206040014049, .ofNat 88600720513, .negSucc 34420687523, .ofNat 11999141736, .negSucc 3722096011, .ofNat 1016596162, .negSucc 241163411, .ofNat 48792016, .negSucc 8206015, .ofNat 1104152, .negSucc 111663, .ofNat 7552, .negSucc 255]
noncomputable def poly5_48_s48 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 40, .ofNat 828, .negSucc 10977, .ofNat 107476, .negSucc 828650, .ofNat 5241212, .negSucc 27975375, .ofNat 128663765, .negSucc 518143250, .ofNat 1850624995, .negSucc 5923864076, .ofNat 17142754090, .negSucc 45175011070, .ofNat 109066650290, .negSucc 242459795306, .ofNat 498320352356, .negSucc 949931297086, .ofNat 1683633126647, .negSucc 2779295671865, .ofNat 4278193091762, .negSucc 6144971523808, .ofNat 8238316472196, .negSucc 10308749617352, .ofNat 12036605256779, .negSucc 13107642877497, .ofNat 13303951883771, .negSucc 12575027507773, .ofNat 11057741934170, .negSucc 9034861151655, .ofNat 6849199559698, .negSucc 4809128771131, .ofNat 3121061552112, .negSucc 1867567850735, .ofNat 1027329413156, .negSucc 517691779671, .ofNat 237968864408, .negSucc 99272493423, .ofNat 37348925448, .negSucc 12574905695, .ofNat 3752113360, .negSucc 979788127, .ofNat 220186528, .negSucc 41598335, .ofNat 6379968, .negSucc 750207, .ofNat 60672, .negSucc 2559]
noncomputable def poly5_48_s49 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 39, .ofNat 783, .negSucc 9980, .ofNat 92983, .negSucc 673220, .ofNat 3930100, .negSucc 18918229, .ofNat 75987579, .negSucc 254963608, .ofNat 703713997, .negSucc 1512015849, .ofNat 2018981857, .ofNat 1384901164, .negSucc 20486900071, .ofNat 85091462393, .negSucc 257528525304, .ofNat 647936626014, .negSucc 1420656401279, .ofNat 2777726836458, .negSucc 4907881887146, .ofNat 7902643254728, .negSucc 11662943994196, .ofNat 15839355826193, .negSucc 19850989159524, .ofNat 23002949424376, .negSucc 24676471241460, .ofNat 24522887960834, .negSucc 22579774274616, .ofNat 19257228335494, .negSucc 15200721436226, .ofNat 11091813460136, .negSucc 7469172639766, .ofNat 4631387379406, .negSucc 2636937478533, .ofNat 1373793710312, .negSucc 652075483047, .ofNat 280476994960, .negSucc 108591282027, .ofNat 37519054480, .negSucc 11437785995, .ofNat 3028819864, .negSucc 680784983, .ofNat 125024768, .negSucc 17385903, .ofNat 1459872, .ofNat 28128, .negSucc 29951, .ofNat 4352, .negSucc 255]
noncomputable def poly5_48_s50 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 739, .negSucc 9029, .ofNat 79530, .negSucc 533190, .ofNat 2786919, .negSucc 11298729, .ofNat 33370783, .negSucc 50923964, .negSucc 145146845, .ofNat 1592505846, .negSucc 8054652295, .ofNat 30600912106, .negSucc 96676916491, .ofNat 264616866045, .negSucc 641239218380, .ofNat 1394174315378, .negSucc 2744295222681, .ofNat 4922577239899, .negSucc 8085944086034, .ofNat 12209149208928, .negSucc 16995522142036, .ofNat 21861135213321, .negSucc 26029275249553, .ofNat 28725365663007, .negSucc 29408245800979, .ofNat 27944470264362, .negSucc 24649866113150, .ofNat 20181019722048, .negSucc 15326682288863, .ofNat 10787989172392, .negSucc 7028557450069, .ofNat 4231483888104, .negSucc 2349031632419, .ofNat 1199215604120, .negSucc 561171874179, .ofNat 239742724688, .negSucc 93049863967, .ofNat 32612284176, .negSucc 10243964855, .ofNat 2856429936, .negSucc 698316175, .ofNat 147200768, .negSucc 26135391, .ofNat 3774144, .negSucc 418623, .ofNat 32000, .negSucc 1279]
noncomputable def poly5_48_s51 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 83, .ofNat 1736, .negSucc 23522, .ofNat 234960, .negSucc 1844305, .ofNat 11844190, .negSucc 63977473, .ofNat 296584683, .negSucc 1198172543, .ofNat 4269310577, .negSucc 13547732945, .ofNat 38592481051, .negSucc 99348215845, .ofNat 232433813983, .negSucc 496638934082, .ofNat 973270364638, .negSucc 1755928400936, .ofNat 2926231248372, .negSucc 4517869866926, .ofNat 6479515474273, .negSucc 8653109759029, .ofNat 10782992048588, .negSucc 12561299744776, .ofNat 13699689582340, .negSucc 14004362973608, .ofNat 13427897171331, .negSucc 12079683585824, .ofNat 10192706958138, .negSucc 8060243912893, .ofNat 5965036349486, .negSucc 4122914778861, .ofNat 2654483318744, .negSucc 1586849698919, .ofNat 877405403860, .negSucc 446703597435, .ofNat 208316817176, .negSucc 88445356839, .ofNat 33944571832, .negSucc 11676349607, .ofNat 3562548896, .negSucc 951553551, .ofNat 218704416, .negSucc 42240287, .ofNat 6618880, .negSucc 794559, .ofNat 65536, .negSucc 2815]
noncomputable def poly5_48_s52 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 127, .ofNat 2685, .negSucc 36884, .ofNat 372952, .negSucc 2957551, .ofNat 19139458, .negSucc 103833617, .ofNat 481387449, .negSucc 1934254737, .ofNat 6806263885, .negSucc 21131774733, .ofNat 58176053258, .negSucc 142349290453, .ofNat 309325424024, .negSucc 593642733049, .ofNat 992073532716, .negSucc 1395531554959, .ofNat 1499950433548, .negSucc 736025528115, .negSucc 1715893697948, .ofNat 6762078058302, .negSucc 15071534665211, .ofNat 26675084228089, .negSucc 40660197648306, .ofNat 55152823921591, .negSucc 67684500644905, .ofNat 75865889280205, .negSucc 78119190149066, .ofNat 74165847013891, .negSucc 65066355106192, .ofNat 52814271733436, .negSucc 39681310301349, .ofNat 27591323702762, .negSucc 17740350085061, .ofNat 10532970129540, .negSucc 5763256424423, .ofNat 2898341568532, .negSucc 1335040541339, .ofNat 560788101024, .negSucc 213630431575, .ofNat 73292578168, .negSucc 22446227767, .ofNat 6066897600, .negSucc 1425772143, .ofNat 285549856, .negSucc 47392735, .ofNat 6255616, .negSucc 614975, .ofNat 39936, .negSucc 1279]
noncomputable def poly5_48_s53 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 127, .ofNat 2687, .negSucc 36975, .ofNat 374989, .negSucc 2987444, .ofNat 19462821, .negSucc 106582465, .ofNat 500505968, .negSucc 2046099435, .ofNat 7367794588, .negSucc 23588497011, .ofNat 67654755870, .negSucc 174911158057, .ofNat 409702456382, .negSucc 873117310234, .ofNat 1698715364576, .negSucc 3025616303960, .ofNat 4944117495634, .negSucc 7423840659828, .ofNat 10253246765371, .negSucc 13029928978428, .ofNat 15230476392517, .negSucc 16354419283082, .ofNat 16093712425881, .negSucc 14453956629960, .ofNat 11766781798242, .negSucc 8582188168795, .ofNat 5488023399101, .negSucc 2936499660123, .ofNat 1146535426416, .negSucc 105929862267, .negSucc 351547146605, .ofNat 444946603768, .negSucc 366333266067, .ofNat 243111087024, .negSucc 137908421987, .ofNat 68396277872, .negSucc 29925761183, .ofNat 11577194432, .negSucc 3951736711, .ofNat 1183340528, .negSucc 307914159, .ofNat 68630464, .negSucc 12825631, .ofNat 1944256, .negSucc 226239, .ofNat 18176, .negSucc 767]
noncomputable def poly5_48_s54 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 172, .ofNat 3682, .negSucc 51379, .ofNat 528471, .negSucc 4270613, .ofNat 28224635, .negSucc 156807036, .ofNat 747045575, .negSucc 3098085167, .ofNat 11315316109, .negSucc 36735049702, .ofNat 106798026332, .negSucc 279725684819, .ofNat 663306692948, .negSucc 1429631970247, .ofNat 2809421177496, .negSucc 5045625576073, .ofNat 8294979164159, .negSucc 12493053545043, .ofNat 17235624426737, .negSucc 21753920784912, .ofNat 25046163410461, .negSucc 26162800346810, .ofNat 24553162048091, .negSucc 20320728427998, .ofNat 14251577079145, .negSucc 7580198455245, .ofNat 1586829084081, .ofNat 2796566973629, .negSucc 5208164971387, .ofNat 5840186142856, .negSucc 5237319791945, .ofNat 4032994805802, .negSucc 2741781110475, .ofNat 1666516095604, .negSucc 910831957747, .ofNat 448461157116, .negSucc 198775410239, .ofNat 79098402272, .negSucc 28128081623, .ofNat 8879804056, .negSucc 2466159871, .ofNat 595180144, .negSucc 122717855, .ofNat 21098464, .negSucc 2915583, .ofNat 304832, .negSucc 21503, .ofNat 768]
noncomputable def poly5_48_s55 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 41, .ofNat 867, .negSucc 11716, .ofNat 116506, .negSucc 908179, .ofNat 5774367, .negSucc 30761667, .ofNat 139955492, .negSucc 551458093, .ofNat 1901212891, .negSucc 5777176911, .ofNat 15545033630, .negSucc 37109521187, .ofNat 78471602143, .negSucc 145965753678, .ofNat 234750801517, .negSucc 312872395596, .ofNat 302957898191, .negSucc 72181332069, .negSucc 554714227425, .ofNat 1748645128257, .negSucc 3600181258798, .ofNat 6040262195985, .negSucc 8798414403120, .ofNat 11433706650915, .negSucc 13444176082745, .ofNat 14419853560744, .negSucc 14176605095919, .ofNat 12811959458726, .negSucc 10660051106151, .ofNat 8170408097428, .negSucc 5767184081431, .ofNat 3745519399108, .negSucc 2234579405775, .ofNat 1221896070304, .negSucc 610573130639, .ofNat 277758226248, .negSucc 114490445007, .ofNat 42509007168, .negSucc 14111755023, .ofNat 4149217312, .negSucc 1067316575, .ofNat 236254720, .negSucc 43967935, .ofNat 6644480, .negSucc 770175, .ofNat 61440, .negSucc 2559]
noncomputable def poly5_48_s56 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 41, .ofNat 867, .negSucc 11715, .ofNat 116462, .negSucc 907226, .ofNat 5760826, .negSucc 30619731, .ofNat 138785230, .negSucc 543554770, .ofNat 1856256737, .negSucc 5557348631, .ofNat 14606463937, .negSucc 33567137825, .ofNat 66533716771, .negSucc 109742476016, .ofNat 135083463500, .negSucc 62679642738, .negSucc 273102103073, .ofNat 1150090651149, .negSucc 2954495133626, .ofNat 6124462680962, .negSucc 11033910690057, .ofNat 17837771693807, .negSucc 26328592154590, .ofNat 35866368813537, .negSucc 45427320779879, .ofNat 53776831278812, .negSucc 59725079191424, .ofNat 62392333069186, .negSucc 61406937528839, .ofNat 56981266863874, .negSucc 49848399909535, .ofNat 41082015179201, .negSucc 31853294742540, .ofNat 23193415833221, .negSucc 15823719973548, .ofNat 10089220964522, .negSucc 5994366883490, .ofNat 3307946317085, .negSucc 1689455106006, .ofNat 795391335227, .negSucc 343662391929, .ofNat 135590545992, .negSucc 48575155367, .ofNat 15699592129, .negSucc 4544255529, .ofNat 1168175088, .negSucc 264184784, .ofNat 51998336, .negSucc 8796578, .ofNat 1258784, .negSucc 148678, .ofNat 13830, .negSucc 911, .ofNat 32]
noncomputable def poly5_48_s57 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 41, .ofNat 868, .negSucc 11760, .ofNat 117459, .negSucc 921721, .ofNat 5916346, .negSucc 31932835, .ofNat 147871275, .negSucc 596539956, .ofNat 2122032561, .negSucc 6722105462, .ofNat 19121492486, .negSucc 49202911505, .ofNat 115307748595, .negSucc 247740702737, .ofNat 491314873214, .negSucc 905945731813, .ofNat 1565450049322, .negSucc 2556059776672, .ofNat 3975749300632, .negSucc 5931614854325, .ofNat 8526527779636, .negSucc 11823709506306, .ofNat 15785699009974, .negSucc 20203756298623, .ofNat 24655327572050, .negSucc 28533000323145, .ofNat 31165350395235, .negSucc 32003687305387, .ofNat 30804589651337, .negSucc 27726642546313, .ofNat 23293388919885, .negSucc 18236315204235, .ofNat 13285841577592, .negSucc 8994544397588, .ofNat 5650282112606, .negSucc 3288247140471, .ofNat 1769600772138, .negSucc 878813410347, .ofNat 401761432705, .negSucc 168589097563, .ofNat 64707763915, .negSucc 22618916793, .ofNat 7161717797, .negSucc 2039708711, .ofNat 517802850, .negSucc 115745019, .ofNat 22401750, .negSucc 3664999, .ofNat 488804, .negSucc 50071, .ofNat 3520, .negSucc 127]
noncomputable def poly5_48_s58 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 41, .ofNat 869, .negSucc 11805, .ofNat 118454, .negSucc 936124, .ofNat 6069785, .negSucc 33215096, .ofNat 156620539, .negSucc 646636838, .ofNat 2367552385, .negSucc 7767433817, .ofNat 23032484444, .negSucc 62177531690, .ofNat 153746076465, .negSucc 350006671153, .ofNat 736715443090, .negSucc 1438760115333, .ofNat 2614296897933, .negSucc 4429390587159, .ofNat 7009153938203, .negSucc 10371182497411, .ofNat 14360527996185, .negSucc 18616072447086, .ofNat 22597361162699, .negSucc 25683443102352, .ofNat 27324785271238, .negSucc 27199701144536, .ofNat 25315442712319, .negSucc 22011107748960, .ofNat 17859040505070, .negSucc 13503710936333, .ofNat 9500080169894, .negSucc 6206497088157, .ofNat 3756845055920, .negSucc 2101317997607, .ofNat 1082623737492, .negSucc 511866910283, .ofNat 221107814568, .negSucc 86799282775, .ofNat 30768792104, .negSucc 9771751975, .ofNat 2753125280, .negSucc 679469263, .ofNat 144434464, .negSucc 25827487, .ofNat 3750912, .negSucc 417727, .ofNat 32000, .negSucc 1279]
noncomputable def poly5_48_s59 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 40, .ofNat 823, .negSucc 10763, .ofNat 102964, .negSucc 766201, .ofNat 4603241, .negSucc 22846750, .ofNat 94885307, .negSucc 330754185, .ofNat 957183292, .negSucc 2206409030, .ofNat 3481822337, .negSucc 410075787, .negSucc 22766667649, .ofNat 108751718513, .negSucc 352705634185, .ofNat 934414155851, .negSucc 2144096209649, .ofNat 4378196994344, .negSucc 8078162482902, .ofNat 13598540551682, .negSucc 21023674018212, .ofNat 29993818998830, .negSucc 39627691037191, .ofNat 48614532880216, .negSucc 55488232220926, .ofNat 59011568796020, .negSucc 58534462969126, .ofNat 54185872278335, .negSucc 46823160190488, .ofNat 37764299488486, .negSucc 28414604584262, .ofNat 19928744595752, .negSucc 13012893266976, .ofNat 7898212470032, .negSucc 4446950382030, .ofNat 2316764292886, .negSucc 1113410153179, .ofNat 491778349712, .negSucc 198735630151, .ofNat 73082373048, .negSucc 24293887563, .ofNat 7240444896, .negSucc 1914839675, .ofNat 443415528, .negSucc 88322927, .ofNat 14761056, .negSucc 1994607, .ofNat 205152, .negSucc 14335, .ofNat 512]
noncomputable def poly5_48_s60 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 39, .ofNat 778, .negSucc 9768, .ofNat 88560, .negSucc 612719, .ofNat 3320074, .negSucc 14085021, .ofNat 44662510, .negSucc 84238807, .negSucc 94558949, .ofNat 1739193011, .negSucc 9652372755, .ofNat 38666401989, .negSucc 127271964638, .ofNat 361110907673, .negSucc 904808769219, .ofNat 2031233216868, .negSucc 4124970451137, .ofNat 7629691579695, .negSucc 12918851405222, .ofNat 20102765860994, .negSucc 28834019873031, .ofNat 38210147026659, .negSucc 46864294909453, .ofNat 53266715191420, .negSucc 56156373767496, .ofNat 54939351332880, .negSucc 49884213143240, .ofNat 42027840332430, .negSucc 32835932954713, .ofNat 23767526040952, .negSucc 15916803083613, .ofNat 9844571137948, .negSucc 5610940451351, .ofNat 2938803454096, .negSucc 1409713869227, .ofNat 616773444360, .negSucc 244889234423, .ofNat 87696197040, .negSucc 28107833239, .ofNat 7985435376, .negSucc 1985819279, .ofNat 425053824, .negSucc 76483295, .ofNat 11168832, .negSucc 1249471, .ofNat 96000, .negSucc 3839]
noncomputable def poly5_48_s61 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 85, .ofNat 1820, .negSucc 25258, .ofNat 258483, .negSucc 2079263, .ofNat 13688417, .negSucc 75820128, .ofNat 360542606, .negSucc 1494573680, .ofNat 5466128961, .negSucc 17808868403, .ofNat 52098691518, .negSucc 137759634655, .ofNat 331093695898, .negSucc 726763813929, .ofNat 1463009651916, .negSucc 2710688472056, .ofNat 4637293650847, .negSucc 7345341017966, .ofNat 10799128770135, .negSucc 14768444481694, .ofNat 18822345360322, .negSucc 22393399991883, .ofNat 24904752225661, .negSucc 25921708674246, .ofNat 25273202849053, .negSucc 23097056776147, .ofNat 19793342078154, .negSucc 15906980726414, .ofNat 11985762475008, .negSucc 8462653182115, .ofNat 5593703864344, .negSucc 3456614051997, .ofNat 1993255422120, .negSucc 1070058118091, .ofNat 533203906808, .negSucc 245712523059, .ofNat 104246384144, .negSucc 40496886815, .ofNat 14309165136, .negSucc 4561206407, .ofNat 1298308048, .negSucc 325717871, .ofNat 70793856, .negSucc 13016863, .ofNat 1954880, .negSucc 226495, .ofNat 18176, .negSucc 767]
noncomputable def poly5_48_s62 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 130, .ofNat 2813, .negSucc 39569, .ofNat 409837, .negSucc 3330500, .ofNat 22096888, .negSucc 122970635, .ofNat 585189097, .negSucc 2415333754, .ofNat 8738183847, .negSucc 27923608020, .ofNat 79233004703, .negSucc 200193493534, .ofNat 450397484481, .negSucc 898655263198, .ofNat 1572831945545, .negSucc 2353338674605, .ofNat 2813985833282, .negSucc 2062165600906, .negSucc 1312599126351, .ofNat 9048914229758, .negSucc 22707567810972, .ofNat 42927230519554, .negSucc 68710378047368, .ofNat 97117607332118, .negSucc 123665280818163, .ofNat 143433328570343, .negSucc 152526500598672, .ofNat 149303945388687, .negSucc 134854095550423, .ofNat 112529617382325, .negSucc 86784427589991, .ofNat 61834423388290, .negSucc 40661072617859, .ofNat 24634365598558, .negSucc 13717074580199, .ofNat 6997338640568, .negSucc 3256373365871, .ofNat 1375079298748, .negSucc 523242964159, .ofNat 177799666520, .negSucc 53302420943, .ofNat 13861484360, .negSucc 3049281871, .ofNat 544297776, .negSucc 72516991, .ofNat 5574176, .ofNat 186560, .negSucc 118463, .ofNat 15104, .negSucc 767]
noncomputable def poly5_48_s63 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 130, .ofNat 2815, .negSucc 39662, .ofNat 411965, .negSucc 3362431, .ofNat 22450188, .negSucc 126043794, .ofNat 607069789, .negSucc 2546434320, .ofNat 9412665700, .negSucc 30949110509, .ofNat 91208125130, .negSucc 242419285730, .ofNat 584083595500, .negSucc 1281141677182, .ofNat 2567137125536, .negSucc 4712636036897, .ofNat 7943651611915, .negSucc 12315636133327, .ofNat 17582314524578, .negSucc 23127709955197, .ofNat 28028930408120, .negSucc 31271620548667, .ofNat 32062521322982, .negSucc 30116237308443, .ofNat 25783016803868, .negSucc 19948356048477, .ofNat 13742974775824, .negSucc 8191216048623, .ofNat 3945351746240, .negSucc 1196013447115, .negSucc 244573542351, .ofNat 763364040312, .negSucc 767180753535, .ofNat 568246345272, .negSucc 349305306623, .ofNat 185209857600, .negSucc 85980136575, .ofNat 35112950992, .negSucc 12601197343, .ofNat 3952693920, .negSucc 1073383423, .ofNat 248681408, .negSucc 48089983, .ofNat 7504000, .negSucc 892927, .ofNat 72704, .negSucc 3071]
noncomputable def poly5_48_s64 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 176, .ofNat 3855, .negSucc 55061, .ofNat 579851, .negSucc 4799081, .ofNat 32495126, .negSucc 185029187, .ofNat 903819690, .negSucc 3844808812, .ofNat 14410925482, .negSucc 48034777874, .ofNat 143450484712, .negSucc 386148026053, .ofNat 941542974446, .negSucc 2087731433042, .ofNat 4222847023450, .negSucc 7809805633871, .ofNat 13226609721026, .negSucc 20527422154663, .ofNat 29185758281503, .negSucc 37955130845990, .ofNat 44992124170425, .negSucc 48302827299174, .ofNat 46410919943164, .negSucc 38986845007389, .ofNat 27131213929397, .negSucc 13130121011583, .negSucc 252978707632, .ofNat 10652464604112, .negSucc 16768845059096, .ofNat 18576754406670, .negSucc 17058179514221, .ofNat 13659240238744, .negSucc 9745524448629, .ofNat 6259386299148, .negSucc 3636583970287, .ofNat 1914278750144, .negSucc 912543057499, .ofNat 393094103000, .negSucc 152451455271, .ofNat 52950709632, .negSucc 16354696871, .ofNat 4450161008, .negSucc 1053542703, .ofNat 213344192, .negSucc 36072863, .ofNat 4911424, .negSucc 507455, .ofNat 35584, .negSucc 1279]
noncomputable def poly5_48_s65 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 42, .ofNat 909, .negSucc 12583, .ofNat 128223, .negSucc 1024684, .ofNat 6682506, .negSucc 36535206, .ofNat 170706188, .negSucc 691306351, .ofNat 2451847133, .negSucc 7673210936, .ofNat 21294831752, .negSucc 52530373548, .ofNat 115090512063, .negSucc 222728842555, .ofNat 375421660553, .negSucc 532904030907, .ofNat 578883364174, .negSucc 290921049099, .negSucc 657718524377, .ofNat 2637338828522, .negSucc 5934565298777, .ofNat 10588598903878, .negSucc 16259296192658, .ofNat 22206967360522, .negSucc 27429855641322, .ofNat 30933910319450, .negSucc 32037273353022, .ofNat 30583228628552, .negSucc 26971845330128, .ofNat 22003991074578, .negSucc 16614591291361, .ofNat 11610049534304, .negSucc 7503196282253, .ofNat 4479197522916, .negSucc 2465623499047, .ofNat 1248520568016, .negSucc 579806784299, .ofNat 245993305880, .negSucc 94893356039, .ofNat 33084497056, .negSucc 10347269511, .ofNat 2875276848, .negSucc 701082479, .ofNat 147508672, .negSucc 26158623, .ofNat 3775040, .negSucc 418623, .ofNat 32000, .negSucc 1279]
noncomputable def poly5_48_s66 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 42, .ofNat 909, .negSucc 12582, .ofNat 128178, .negSucc 1023687, .ofNat 6668011, .negSucc 36379686, .ofNat 169393085, .negSucc 682220350, .ofNat 2398862902, .negSucc 7407448735, .ofNat 20130218495, .negSucc 48016536478, .ofNat 99462841728, .negSucc 174001226399, .ofNat 237651812664, .negSucc 177652309663, .negSucc 260676205558, .ofNat 1535149581867, .negSucc 4326180254509, .ofNat 9464913547519, .negSucc 17737036287120, .ofNat 29578597017876, .negSucc 44748180739295, .ofNat 62111759717991, .negSucc 79673839091899, .ofNat 94914308656744, .negSucc 105367365348928, .ofNat 109263455228665, .negSucc 106008442430780, .ofNat 96325947135213, .negSucc 82018234630378, .ofNat 65447030873168, .negSucc 48930328680473, .ofNat 34256413094867, .negSucc 22440815093523, .ofNat 13741503471517, .negSucc 7856320356333, .ofNat 4188139624779, .negSucc 2078794214199, .ofNat 959177700163, .negSucc 410678630660, .ofNat 162811397820, .negSucc 59599596070, .ofNat 20069103704, .negSucc 6182971754, .ofNat 1729460652, .negSucc 434482557, .ofNat 96586179, .negSucc 18618435, .ofNat 3026898, .negSucc 398884, .ofNat 40050, .negSucc 2735, .ofNat 96]
noncomputable def poly5_48_s67 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 42, .ofNat 910, .negSucc 12628, .ofNat 129220, .negSucc 1039179, .ofNat 6838025, .negSucc 37848266, .ofNat 179791282, .negSucc 744278079, .ofNat 2717482718, .negSucc 8836820295, .ofNat 25802183140, .negSucc 68122960249, .ofNat 163656081076, .negSucc 359850185012, .ofNat 728399486783, .negSucc 1365417318151, .ofNat 2385528324327, .negSucc 3911497109000, .ofNat 6063929302155, .negSucc 8954406672927, .ofNat 12678214521772, .negSucc 17293521321971, .ofNat 22772296087142, .negSucc 28923174772337, .ofNat 35315321752892, .negSucc 41256965518344, .ofNat 45878695413047, .negSucc 48329399094282, .ofNat 48029155111270, .negSucc 44877060396588, .ofNat 39317033647703, .negSucc 32224479164638, .ofNat 24658784194976, .negSucc 17583933472809, .ofNat 11662185143007, .negSucc 7178811278722, .ofNat 4091687019047, .negSucc 2153430194433, .ofNat 1043093966184, .negSucc 463229832126, .ofNat 187729171952, .negSucc 69038746053, .ofNat 22882955545, .negSucc 6778400885, .ofNat 1775562424, .negSucc 405700447, .ofNat 79399782, .negSucc 12975167, .ofNat 1704620, .negSucc 169287, .ofNat 11328, .negSucc 383]
noncomputable def poly5_48_s68 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 42, .ofNat 911, .negSucc 12674, .ofNat 130260, .negSucc 1054578, .ofNat 7005912, .negSucc 39284959, .ofNat 189837127, .negSucc 803275979, .ofNat 3014359401, .negSucc 10136202063, .ofNat 30806973516, .negSucc 85244149857, .ofNat 216063841626, .negSucc 504248332514, .ofNat 1088241888687, .negSucc 2179540262996, .ofNat 4062548547376, .negSucc 7062955010893, .ofNat 11472082736716, .negSucc 17428671261039, .ofNat 24783692611756, .negSucc 32999360443091, .ofNat 41144427252248, .negSucc 48028797976484, .ofNat 52469033405515, .negSucc 53611295905805, .ofNat 51194422103864, .negSucc 45643877190904, .ofNat 37951643590896, .negSucc 29387771647687, .ofNat 21158408500724, .negSucc 14136687411401, .ofNat 8745474458768, .negSucc 4996215261499, .ofNat 2627644930320, .negSucc 1267527554363, .ofNat 558349172400, .negSucc 223420701647, .ofNat 80692623248, .negSucc 26098771031, .ofNat 7485026768, .negSucc 1879443919, .ofNat 406219328, .negSucc 73805791, .ofNat 10881088, .negSucc 1228607, .ofNat 95232, .negSucc 3839]
noncomputable def poly5_48_s69 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 41, .ofNat 864, .negSucc 11586, .ofNat 113728, .negSucc 869165, .ofNat 5369445, .negSucc 27450071, .ofNat 117733637, .negSucc 425659994, .ofNat 1288134480, .negSucc 3165086636, .ofNat 5697552184, .negSucc 3941073494, .negSucc 22132586956, .ofNat 130623519749, .negSucc 458283996650, .ofNat 1277034143549, .negSucc 3049561360968, .ofNat 6446790021638, .negSucc 12276545720640, .ofNat 21284149275287, .negSucc 33834199160087, .ofNat 49559406247755, .negSucc 67129990857581, .ofNat 84304877865934, .negSucc 98342170804827, .ofNat 106690989461857, .negSucc 107733822171421, .ofNat 101288534513786, .negSucc 88660162800599, .ofNat 72222249260207, .negSucc 54707139480625, .ofNat 38489730695655, .negSucc 25113453286149, .ofNat 15166537327972, .negSucc 8457681570876, .ofNat 4342633486246, .negSucc 2045962631187, .ofNat 880846626700, .negSucc 344845966659, .ofNat 122039213524, .negSucc 38760493423, .ofNat 10950049744, .negSucc 2720649427, .ofNat 585826200, .negSucc 107168703, .ofNat 16192800, .negSucc 1936527, .ofNat 170848, .negSucc 9727, .ofNat 256]
noncomputable def poly5_48_s70 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 40, .ofNat 818, .negSucc 10546, .ofNat 98329, .negSucc 701279, .ofNat 3932795, .negSucc 17405131, .ofNat 58748159, .negSucc 128908320, .negSucc 10264201, .ofNat 1833415892, .negSucc 11390025447, .ofNat 48313560131, .negSucc 165927529040, .ofNat 488388736271, .negSucc 1266102551756, .ofNat 2937089301294, .negSucc 6160383984896, .ofNat 11768161117755, .negSucc 20585723867803, .ofNat 33111287186928, .negSucc 49129113167994, .ofNat 67414818377624, .negSucc 85720952264811, .ofNat 101157125654295, .negSucc 110911014680057, .ofNat 113072962796867, .negSucc 107236929208582, .ofNat 94622176709943, .negSucc 77666818789912, .ofNat 59275228051864, .negSucc 42031474544869, .ofNat 27661117760410, .negSucc 16870981789525, .ofNat 9519318974620, .negSucc 4957961105767, .ofNat 2377160922660, .negSucc 1045803833291, .ofNat 420488785696, .negSucc 153769981383, .ofNat 50841684408, .negSucc 15086214071, .ofNat 3979799936, .negSucc 922000239, .ofNat 184504992, .negSucc 31159007, .ofNat 4288768, .negSucc 454463, .ofNat 33280, .negSucc 1279]
noncomputable def poly5_48_s71 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 87, .ofNat 1906, .negSucc 27078, .ofNat 283742, .negSucc 2337746, .ofNat 15767683, .negSucc 89508624, .ofNat 436364270, .negSucc 1855135837, .ofNat 6960886188, .negSucc 23276351524, .ofNat 69915735041, .negSucc 189899848652, .ofNat 469034392795, .negSucc 1058545843758, .ofNat 2192082399982, .negSucc 4180597770777, .ofNat 7366492416422, .negSucc 12027500667275, .ofNat 18243229885434, .negSucc 25765829822894, .ofNat 33954970593625, .negSucc 41829501799501, .ofNat 48249044019026, .negSucc 52182698001363, .ofNat 52977255405002, .negSucc 50529316921087, .ofNat 45300922835310, .negSucc 38179371270377, .ofNat 30238713346040, .negSucc 22487933444495, .ofNat 15681654992692, .negSucc 10234012149603, .ofNat 6234588439784, .negSucc 3534313220871, .ofNat 1857312908104, .negSucc 900732937671, .ofNat 401008558160, .negSucc 162886815487, .ofNat 59930086576, .negSucc 19800104911, .ofNat 5812410496, .negSucc 1495975839, .ofNat 331738560, .negSucc 61876031, .ofNat 9368320, .negSucc 1086591, .ofNat 86528, .negSucc 3583]
noncomputable def poly5_48_s72 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 133, .ofNat 2944, .negSucc 42382, .ofNat 449407, .negSucc 3740337, .ofNat 25427392, .negSucc 145067645, .ofNat 708162173, .negSucc 3000554821, .ofNat 11153826034, .negSucc 36664126643, .ofNat 107171043322, .negSucc 279501321526, .ofNat 650922828193, .negSucc 1350329977676, .ofNat 2475800102619, .negSucc 3939054940371, .ofNat 5201590920958, .negSucc 4957647589414, .ofNat 923376835312, .ofNat 10028782399591, .negSucc 31185539567223, .ofNat 64760843243068, .negSucc 110456996940669, .ofNat 164452889208514, .negSucc 219478302388061, .ofNat 266270653136840, .negSucc 296076890523783, .ofNat 303289024817959, .negSucc 287139132713381, .ofNat 251761819502409, .negSucc 204665054429620, .ofNat 154330005423076, .negSucc 107933706621971, .ofNat 69966039386382, .negSucc 41990394794801, .ofNat 23293565194532, .negSucc 11917971358827, .ofNat 5608461408620, .negSucc 2419071606523, .ofNat 952218199120, .negSucc 340225430687, .ofNat 109600290296, .negSucc 31562407239, .ofNat 8036967520, .negSucc 1783838991, .ofNat 338516768, .negSucc 53461791, .ofNat 6752128, .negSucc 639807, .ofNat 40448, .negSucc 1279]
noncomputable def poly5_48_s73 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 133, .ofNat 2946, .negSucc 42477, .ofNat 451628, .negSucc 3774396, .ofNat 25812622, .negSucc 148494060, .ofNat 733115076, .negSucc 3153522754, .ofNat 11959271104, .negSucc 40363004533, .ofNat 122164416730, .negSucc 333662538612, .ofNat 826649509428, .negSucc 1865755291622, .ofNat 3849956892153, .negSucc 7284468711708, .ofNat 12667983280452, .negSucc 20285369932922, .ofNat 29950272680041, .negSucc 40804797380397, .ofNat 51312106151920, .negSucc 59532025919613, .ofNat 63647416998582, .negSucc 62564369017407, .ofNat 56330685859710, .negSucc 46169094476680, .ofNat 34091944742862, .negSucc 22261427616520, .ofNat 12369874805465, .negSucc 5279048533655, .ofNat 1007891746332, .ofNat 1008981324650, .negSucc 1563674503909, .ofNat 1379526215108, .negSucc 958749659715, .ofNat 566229366612, .negSucc 292284836435, .ofNat 133434990048, .negSucc 54104152959, .ofNat 19481625064, .negSucc 6208460663, .ofNat 1739936096, .negSucc 424634607, .ofNat 88960096, .negSucc 15662815, .ofNat 2243200, .negSucc 247487, .ofNat 18944, .negSucc 767]
noncomputable def poly5_48_s74 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 180, .ofNat 4032, .negSucc 58916, .ofNat 634913, .negSucc 5378932, .ofNat 37294211, .negSucc 217524436, .ofNat 1088851362, .negSucc 4748661424, .ofNat 18256056225, .negSucc 62448179151, .ofNat 191500850524, .negSucc 529681102088, .ofNat 1328066685598, .negSucc 3030763810810, .ofNat 6315785686646, .negSucc 12048858781615, .ofNat 21081656474596, .negSucc 33868026894896, .ofNat 49973790990706, .negSucc 67683808817771, .ofNat 83981669382075, .negSucc 95102911494548, .ofNat 97619883700436, .negSucc 89702807402291, .ofNat 72005104405487, .negSucc 47702426518727, .ofNat 21578796826758, .ofNat 1485437064785, .negSucc 17978582948644, .ofNat 26581486351687, .negSucc 28106530628465, .ofNat 24736746173546, .negSucc 19015839046377, .ofNat 13034162215426, .negSucc 8044881176367, .ofNat 4491626803496, .negSucc 2271836172363, .ofNat 1040330670356, .negSucc 430325267783, .ofNat 160177193528, .negSucc 53362582551, .ofNat 15796124936, .negSucc 4114882719, .ofNat 931242192, .negSucc 179889183, .ofNat 28925472, .negSucc 3727871, .ofNat 361920, .negSucc 23551, .ofNat 768]
noncomputable def poly5_48_s75 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 43, .ofNat 952, .negSucc 13492, .ofNat 140807, .negSucc 1152907, .ofNat 7707192, .negSucc 43217753, .ofNat 207242223, .negSucc 862023511, .ofNat 3143260719, .negSucc 10125881921, .ofNat 28973221555, .negSucc 73852584090, .ofNat 167745066881, .negSucc 338309965886, .ofNat 599859016375, .negSucc 913620586103, .ofNat 1126506561288, .negSucc 906751342887, .negSucc 282579294116, .ofNat 3119871723878, .negSucc 8237924654460, .ofNat 15937425290934, .negSucc 25899739647442, .ofNat 37045643959628, .negSucc 47661976695358, .ofNat 55811793053111, .negSucc 59901302996512, .ofNat 59179687285216, .negSucc 53960409884774, .ofNat 45476001639456, .negSucc 35445050494941, .ofNat 25547641713164, .negSucc 17015899762793, .ofNat 10459296327800, .negSucc 5922098975127, .ofNat 3080989768960, .negSucc 1468138141187, .ofNat 638241977136, .negSucc 251892808215, .ofNat 89705259248, .negSucc 28608241847, .ofNat 8091810736, .negSucc 2004653775, .ofNat 427731328, .negSucc 76771039, .ofNat 11189696, .negSucc 1250239, .ofNat 96000, .negSucc 3839]
noncomputable def poly5_48_s76 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 43, .ofNat 952, .negSucc 13491, .ofNat 140761, .negSucc 1151865, .ofNat 7691700, .negSucc 43047739, .ofNat 205773643, .negSucc 851625312, .ofNat 3081202903, .negSucc 9807260243, .ofNat 27543823864, .negSucc 68180349047, .ofNat 147636443491, .negSucc 274102080996, .ofNat 413928005452, .negSucc 422478249180, .negSucc 62913099319, .ofNat 1745572042202, .negSucc 5749373008732, .ofNat 13569499332295, .negSucc 26815994101709, .ofNat 46736970388896, .negSucc 73619863123160, .ofNat 106278123566389, .negSucc 141868800060027, .ofNat 176207998250161, .negSucc 204571517407620, .ofNat 222765365698902, .negSucc 228125854691391, .ofNat 220125217733239, .negSucc 200406439023092, .ofNat 172276697646578, .negSucc 139860743769210, .ofNat 107191723016609, .negSucc 77487525669285, .ofNat 52758639278287, .negSucc 33769261294404, .ofNat 20271727472792, .negSucc 11381107414775, .ofNat 5956579123255, .negSucc 2895525071894, .ofNat 1301865124977, .negSucc 538852533992, .ofNat 204234805064, .negSucc 70457719251, .ofNat 21973308311, .negSucc 6146913175, .ofNat 1528946052, .negSucc 334801556, .ofNat 63821813, .negSucc 10454247, .ofNat 1447513, .negSucc 165244, .ofNat 14838, .negSucc 943, .ofNat 32]
noncomputable def poly5_48_s77 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 43, .ofNat 953, .negSucc 13538, .ofNat 141849, .negSucc 1168399, .ofNat 7877206, .negSucc 44686334, .ofNat 217640464, .negSucc 924082190, .ofNat 3461893950, .negSucc 11555392813, .ofNat 34646321164, .negSucc 93966558198, .ofNat 231980485068, .negSucc 524360845113, .ofNat 1091447938116, .negSucc 2104472894103, .ofNat 3782788929355, .negSucc 6382892890136, .ofNat 10185439128150, .negSucc 15486215750232, .ofNat 22585578676730, .negSucc 31751663955933, .ofNat 43122533373085, .negSucc 56532583288618, .ofNat 71304777061490, .negSucc 86116049389018, .ofNat 99067023308243, .negSucc 108027749812663, .ofNat 111198192811893, .negSucc 107685337353313, .ofNat 97848265845354, .negSucc 83244510630837, .ofNat 66188488319097, .negSucc 49106090254637, .ofNat 33942571118188, .negSucc 21823637788917, .ofNat 13030216272125, .negSucc 7211278107043, .ofNat 3691508148670, .negSucc 1743804675179, .ofNat 758079702221, .negSucc 302335607532, .ofNat 110209636254, .negSucc 36559035476, .ofNat 10976988933, .negSucc 2963212009, .ofNat 712947652, .negSucc 151121937, .ofNat 27771370, .negSucc 4323091, .ofNat 550204, .negSucc 53975, .ofNat 3648, .negSucc 127]
noncomputable def poly5_48_s78 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 43, .ofNat 954, .negSucc 13585, .ofNat 142935, .negSucc 1184838, .ofNat 8060491, .negSucc 46290869, .ofNat 229122009, .negSucc 993111615, .ofNat 3817616779, .negSucc 13150391287, .ofNat 40941959719, .negSucc 116044068119, .ofNat 301273857761, .negSucc 720171940670, .ofNat 1591994636306, .negSucc 3266262377240, .ofNat 6238024105800, .negSucc 11116012024160, .ofNat 18515770221809, .negSucc 28867215786402, .ofNat 42164029047371, .negSucc 57731070936688, .ofNat 74121027695520, .negSucc 89242231586270, .ofNat 100749837670567, .negSucc 106619524279396, .ofNat 105718908519639, .negSucc 98159021047760, .ofNat 85278194052176, .negSucc 69257919901718, .ofNat 52521159942128, .negSucc 37140478517629, .ofNat 24452051716820, .negSucc 14959557405577, .ofNat 8485807983848, .negSucc 4451469289463, .ofNat 2152839820176, .negSucc 956395426499, .ofNat 388599720592, .negSucc 143666845911, .ofNat 48025570848, .negSucc 14404321175, .ofNat 3838813872, .negSucc 897709519, .ofNat 181143040, .negSucc 30807007, .ofNat 4263872, .negSucc 453567, .ofNat 33280, .negSucc 1279]
noncomputable def poly5_48_s79 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 42, .ofNat 906, .negSucc 12450, .ofNat 125315, .negSucc 982893, .ofNat 6238611, .negSucc 32819514, .ofNat 145183629, .negSucc 543392052, .ofNat 1713773973, .negSucc 4453024114, .ofNat 8861144507, .negSucc 9629304862, .negSucc 18240688831, .ofNat 152980111611, .negSucc 589802382813, .ofNat 1738491496248, .negSucc 4336681151005, .ofNat 9525300387139, .negSucc 18798838924634, .ofNat 33740508752534, .negSucc 55510902194672, .ofNat 84181620817650, .negSucc 118147483874624, .ofNat 153926387901956, .negSucc 186584394722235, .ofNat 210793754563000, .negSucc 222233623188368, .ofNat 218834566278933, .negSucc 201380498048061, .ofNat 173231281729031, .negSucc 139294599159600, .ofNat 104668634768404, .negSucc 73456802466164, .ofNat 48108175190701, .negSucc 29368787307885, .ofNat 16687796338309, .negSucc 8809677306104, .ofNat 4311021072766, .negSucc 1950034469551, .ofNat 812553193388, .negSucc 310578496623, .ofNat 108326310356, .negSucc 34254981887, .ofNat 9741110772, .negSucc 2465423907, .ofNat 547931256, .negSucc 105020511, .ofNat 16926512, .negSucc 2209487, .ofNat 219744, .negSucc 14847, .ofNat 512]
noncomputable def poly5_48_s80 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 41, .ofNat 859, .negSucc 11364, .ofNat 108876, .negSucc 799608, .ofNat 4634075, .negSucc 21337925, .ofNat 76153255, .negSucc 187655852, .ofNat 118637116, .ofNat 1843736034, .negSucc 13223777408, .ofNat 59705125898, .negSucc 214246303785, .ofNat 654327102899, .negSucc 1754485424068, .ofNat 4203008978187, .negSucc 9096425970984, .ofNat 17924364785761, .negSucc 32340385898636, .ofNat 53659830171846, .negSucc 82150730434211, .ofNat 116351604111650, .negSucc 152765119164502, .ofNat 186231567590408, .negSucc 211042024780931, .ofNat 222496051755784, .negSucc 218332654308959, .ofNat 199445741186064, .negSucc 169578872265583, .ofNat 134139001339008, .negSucc 98634933540535, .ofNat 67345446884976, .negSucc 42632356011087, .ofNat 24974830563920, .negSucc 13507705011215, .ofNat 6725678245984, .negSucc 3072291146879, .ofNat 1282151464480, .negSucc 486355412847, .ofNat 166645714688, .negSucc 51179482687, .ofNat 13951054592, .negSucc 3332873343, .ofNat 686042112, .negSucc 118811135, .ofNat 16707072, .negSucc 1799935, .ofNat 133120, .negSucc 5119]
noncomputable def poly5_48_s81 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 89, .ofNat 1994, .negSucc 28984, .ofNat 310821, .negSucc 2621488, .ofNat 18105430, .negSucc 105276305, .ofNat 525872816, .negSucc 2291498572, .ofNat 8816002475, .negSucc 30237054166, .ofNat 93190732406, .negSucc 259807408574, .ofNat 658892718969, .negSucc 1527399174312, .ofNat 3249939909810, .negSucc 6370371236623, .ofNat 11540190540395, .negSucc 19375482790179, .ofNat 30225864554248, .negSucc 43910299610996, .ofNat 59522543845455, .negSucc 75420291641518, .ofNat 89464789371232, .negSucc 99480850218908, .ofNat 103803716304910, .negSucc 101724228444387, .ofNat 93671182460511, .negSucc 81069770124679, .ofNat 65939036150609, .negSucc 50380676645918, .ofNat 36130070649816, .negSucc 24290369196063, .ofNat 15284906356126, .negSucc 8984182694989, .ofNat 4920626448316, .negSucc 2503994962571, .ofNat 1179924988028, .negSucc 512845722691, .ofNat 204673357536, .negSucc 74606156863, .ofNat 24682782040, .negSucc 7355490295, .ofNat 1955764480, .negSucc 458387759, .ofNat 93179040, .negSucc 16058335, .ofNat 2267904, .negSucc 248255, .ofNat 18944, .negSucc 767]
noncomputable def poly5_48_s82 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 136, .ofNat 3078, .negSucc 45326, .ofNat 491790, .negSucc 4189744, .ofNat 29167730, .negSucc 170495034, .ofNat 853229697, .negSucc 3708714554, .ofNat 14154348886, .negSucc 47817644245, .ofNat 143832835190, .negSucc 386657934250, .ofNat 930349326431, .negSucc 2000920955692, .ofNat 3824852850299, .negSucc 6410542149115, .ofNat 9127761541109, .negSucc 10124972097302, .ofNat 5799528269501, .ofNat 9279215925036, .negSucc 41547052923333, .ofNat 96517325283799, .negSucc 176091795271196, .ofNat 276090497775437, .negSucc 385306287767548, .ofNat 487053541287122, .negSucc 563175499912290, .ofNat 599248853986975, .negSucc 588969578700741, .ofNat 535919860441520, .negSucc 452048767362369, .ofNat 353644050395393, .negSucc 256552557600253, .ofNat 172461535392532, .negSucc 107285833011219, .ofNat 61645005373290, .negSucc 32632384579595, .ofNat 15862173415060, .negSucc 7050524271143, .ofNat 2850540462028, .negSucc 1041268061367, .ofNat 340702377760, .negSucc 98726312543, .ofNat 24947733752, .negSucc 5377418639, .ofNat 955331536, .negSucc 131552959, .ofNat 12139744, .negSucc 334783, .negSucc 93119, .ofNat 14592, .negSucc 767]
noncomputable def poly5_48_s83 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 136, .ofNat 3080, .negSucc 45423, .ofNat 494106, .negSucc 4226024, .ofNat 29587019, .negSucc 174306680, .ofNat 881609059, .negSucc 3886636338, .ofNat 15112775214, .negSucc 52322104554, .ofNat 162526192940, .negSucc 455819774252, .ofNat 1160276920289, .negSucc 2692258172853, .ofNat 5715182164836, .negSucc 11132747514427, .ofNat 19947756442886, .negSucc 32941657581735, .ofNat 50209560425284, .negSucc 70702748038303, .ofNat 92022130631696, .negSucc 110688666282931, .ofNat 122947967955370, .negSucc 125898510889057, .ofNat 118509444491136, .negSucc 102068348588992, .ofNat 79823317595208, .negSucc 55952758440822, .ofNat 34304065629913, .negSucc 17415616328519, .ofNat 6149256939688, .ofNat 57541419886, .negSucc 2571612086573, .ofNat 2910071008956, .negSucc 2294176758523, .ofNat 1483781018508, .negSucc 826800000659, .ofNat 404624984224, .negSucc 175197240527, .ofNat 67195773400, .negSucc 22762351927, .ofNat 6766013440, .negSucc 1746699439, .ofNat 385731488, .negSucc 71256799, .ofNat 10640128, .negSucc 1213119, .ofNat 94720, .negSucc 3839]
noncomputable def poly5_48_s84 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 184, .ofNat 4213, .negSucc 62948, .ofNat 693830, .negSucc 6013845, .ofNat 42673144, .negSucc 254818644, .ofNat 1306375676, .negSucc 5837510302, .ofNat 23004684728, .negSucc 80703913446, .ofNat 253946553881, .negSucc 721166364675, .ofNat 1857665196364, .negSucc 4358454811310, .ofNat 9345060094135, .negSucc 18359437238108, .ofNat 33114309131918, .negSucc 54904442249794, .ofNat 83727822866396, .negSucc 117396989253938, .ofNat 151122558509569, .negSucc 178050166510964, .ofNat 190914835170036, .negSucc 184416554644630, .ofNat 157402869356041, .negSucc 113820485455514, .ofNat 61840131767739, .negSucc 11391705239165, .negSucc 28884026260389, .ofNat 54002796014896, .negSucc 63452130094232, .ofNat 60371680094438, .negSucc 49733258799343, .ofNat 36438926902800, .negSucc 24049791924145, .ofNat 14387597072932, .negSucc 7822698892795, .ofNat 3867152478000, .negSucc 1735962428283, .ofNat 705722751800, .negSucc 258764747455, .ofNat 85101531440, .negSucc 24919740599, .ofNat 6434945904, .negSucc 1446776079, .ofNat 278342528, .negSucc 44712159, .ofNat 5780800, .negSucc 566591, .ofNat 37632, .negSucc 1279]
noncomputable def poly5_48_s85 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 44, .ofNat 996, .negSucc 14444, .ofNat 154300, .negSucc 1293714, .ofNat 8860100, .negSucc 50924944, .ofNat 250459936, .negSucc 1069264906, .ofNat 4005273259, .negSucc 13269035406, .ofNat 39098279625, .negSucc 102820626779, .ofNat 241570272182, .negSucc 505930851498, .ofNat 937678370994, .negSucc 1511771089212, .ofNat 2034832252749, .negSucc 2018538737969, .ofNat 587225119157, .ofNat 3486669199156, .negSucc 11532982007360, .ofNat 24509329418234, .negSucc 42422903850098, .ofNat 63893539056165, .negSucc 86128240248539, .ofNat 105448616054956, .negSucc 118265068957285, .ofNat 122150870957689, .negSucc 116580911866349, .ofNat 103031075598137, .negSucc 84420886899648, .ofNat 64166224079104, .negSucc 45240540588459, .ofNat 29572542144358, .negSucc 17904492780297, .ofNat 10025810790924, .negSucc 5182282208251, .ofNat 2466569329452, .negSucc 1077692898395, .ofNat 430591921168, .negSucc 156586094943, .ofNat 51523577304, .negSucc 15227200135, .ofNat 4004090656, .negSucc 925362191, .ofNat 184856992, .negSucc 31183903, .ofNat 4289664, .negSucc 454463, .ofNat 33280, .negSucc 1279]
noncomputable def poly5_48_s86 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 44, .ofNat 996, .negSucc 14443, .ofNat 154253, .negSucc 1292626, .ofNat 8843566, .negSucc 50739438, .ofNat 248821341, .negSucc 1057398084, .ofNat 3932816339, .negSucc 12888343496, .ofNat 37350135502, .negSucc 95718016278, .ofNat 215783198465, .negSucc 421581459203, .ofNat 687392073580, .negSucc 834131288244, .ofNat 352391023008, .ofNat 1828595938097, .negSucc 7545198796158, .ofNat 19430829168672, .negSucc 40607087903738, .ofNat 73938920223536, .negSucc 120935496428157, .ofNat 180604901323561, .negSucc 248728740517314, .ofNat 317993597060052, .negSucc 379159665156264, .ofNat 423047039704575, .negSucc 442756675268985, .ofNat 435397115392685, .negSucc 402740828589086, .ofNat 350620879412170, .negSucc 287326009272757, .ofNat 221569082570251, .negSucc 160674267444626, .ofNat 109455867466678, .negSucc 69951579859445, .ofNat 41869551300643, .negSucc 23425567395888, .ofNat 12223512962234, .negSucc 5933496986257, .ofNat 2671721455801, .negSucc 1112342562473, .ofNat 426645798955, .negSucc 150126419026, .ofNat 48225383770, .negSucc 14059345582, .ofNat 3692889262, .negSucc 865870293, .ofNat 179026428, .negSucc 32099581, .ofNat 4873296, .negSucc 604179, .ofNat 57624, .negSucc 3775, .ofNat 128]
noncomputable def poly5_48_s87 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 44, .ofNat 997, .negSucc 14491, .ofNat 155388, .negSucc 1310248, .ofNat 9045606, .negSucc 52563539, .ofNat 262326756, .negSucc 1141721739, .ofNat 4385963312, .negSucc 15017153611, .ofNat 46200624178, .negSucc 128605561634, .ofNat 325905628458, .negSucc 756139886439, .ofNat 1614954204205, .negSucc 3192722565899, .ofNat 5876605734290, .negSucc 10133838532615, .ofNat 16482464561478, .negSucc 25461642161388, .ofNat 37603914651813, .negSucc 53384285150633, .ofNat 73094269216829, .negSucc 96598400697732, .ofNat 123000247920970, .negSucc 150354545914248, .ofNat 175639310579480, .negSucc 195163410744055, .ofNat 205406287319223, .negSucc 204043891558866, .ofNat 190754481353213, .negSucc 167438604675129, .ofNat 137730001131439, .negSucc 105989353614252, .ofNat 76185288785974, .negSucc 51069756404734, .ofNat 31871212693855, .negSucc 18481776404813, .ofNat 9936625362151, .negSucc 4940328835797, .ofNat 2264403500532, .negSucc 953294611611, .ofNat 366977554260, .negSucc 128480737075, .ofNat 40638345364, .negSucc 11517175319, .ofNat 2894210524, .negSucc 636222167, .ofNat 120146320, .negSucc 19002879, .ofNat 2424112, .negSucc 234591, .ofNat 15360, .negSucc 511]
noncomputable def poly5_48_s88 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 44, .ofNat 998, .negSucc 14539, .ofNat 156521, .negSucc 1327773, .ofNat 9245330, .negSucc 54351360, .ofNat 275412881, .negSucc 1222233702, .ofNat 4810729886, .negSucc 16968026668, .ofNat 54092521184, .negSucc 156987243699, .ofNat 417324981135, .negSucc 1021479932154, .ofNat 2312306810447, .negSucc 4858752598442, .ofNat 9505806257484, .negSucc 17358100834533, .ofNat 29641273780079, .negSucc 47402253534012, .ofNat 71064783045127, .negSucc 99943434809484, .ofNat 131904080750368, .negSucc 163386019281610, .ofNat 189923062899300, .negSucc 207117355661396, .ofNat 211799237830960, .negSucc 202964739057430, .ofNat 182116493346945, .negSucc 152853440683519, .ofNat 119860575180712, .negSucc 87686658666041, .ofNat 59747147628946, .negSucc 37841719275747, .ofNat 22227497704116, .negSucc 12075329481283, .ofNat 6048012304860, .negSucc 2782272153263, .ofNat 1170369594640, .negSucc 447780170807, .ofNat 154816965128, .negSucc 47988118975, .ofNat 13203284560, .negSucc 3183372767, .ofNat 661168160, .negSucc 115493887, .ofNat 16373568, .negSucc 1777407, .ofNat 132352, .negSucc 5119]
noncomputable def poly5_48_s89 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 43, .ofNat 949, .negSucc 13356, .ofNat 137766, .negSucc 1108208, .ofNat 7221505, .negSucc 39058125, .ofNat 178003146, .negSucc 688575761, .ofNat 2257167605, .negSucc 6166818589, .ofNat 13314365624, .negSucc 18491943683, .negSucc 8602063152, .ofNat 171171625073, .negSucc 742558489519, .ofNat 2327399012648, .negSucc 6071999291205, .ofNat 13851895891657, .negSucc 28295190307241, .ofNat 52463844494813, .negSucc 89071597190600, .ofNat 139299969253025, .negSucc 201541089282467, .ofNat 270615785007293, .negSucc 338019263445751, .ofNat 393440803233762, .negSucc 427266783455053, .ofNat 433259377912212, .negSucc 410402854733269, .ofNat 363179979043417, .negSucc 300177011220407, .ofNat 231598023509237, .negSucc 166653672642445, .ofNat 111711359172506, .negSucc 69648777922007, .ofNat 40312015237158, .negSucc 21609992363227, .ofNat 10699617190200, .negSucc 4876843727439, .ofNat 2038245786748, .negSucc 777463676807, .ofNat 269126017304, .negSucc 83965525055, .ofNat 23411809944, .negSucc 5771899535, .ofNat 1240926160, .negSucc 228382015, .ofNat 35055840, .negSucc 4316863, .ofNat 400320, .negSucc 24831, .ofNat 768]
noncomputable def poly5_48_s90 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 42, .ofNat 901, .negSucc 12223, .ofNat 120241, .negSucc 908484, .ofNat 5433684, .negSucc 25972000, .ofNat 97491182, .negSucc 263809143, .ofNat 306293596, .ofNat 1725091915, .negSucc 15067457502, .ofNat 72928567238, .negSucc 273949889364, .ofNat 868568192071, .negSucc 2408801689380, .ofNat 5957500266215, .negSucc 13299617824035, .ofNat 27021838071952, .negSucc 50268931001288, .ofNat 86013715157405, .negSucc 135847741488943, .ofNat 198592004466573, .negSucc 269309050710121, .ofNat 339367338232844, .negSucc 397920102700038, .ofNat 434564192090137, .negSucc 442316631785884, .ofNat 419755633191514, .negSucc 371437978184109, .ofNat 306427996838864, .negSucc 235576980382312, .ofNat 168652149481710, .negSucc 112324948316367, .ofNat 69506930113856, .negSucc 39898005775361, .ofNat 21202958326372, .negSucc 10407413175307, .ofNat 4705116220432, .negSucc 1952648031835, .ofNat 740904481768, .negSucc 255791148479, .ofNat 79878953072, .negSucc 22398887351, .ofNat 5587842288, .negSucc 1225316367, .ofNat 232371072, .negSucc 37247711, .ofNat 4876352, .negSucc 492863, .ofNat 34560, .negSucc 1279]
noncomputable def poly5_48_s91 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 91, .ofNat 2082, .negSucc 30881, .ofNat 337490, .negSucc 2896029, .ofNat 20307630, .negSucc 119570089, .ofNat 602769763, .negSucc 2639449726, .ofNat 10149077160, .negSucc 34548628303, .ofNat 104734737298, .negSucc 283838636661, .ofNat 688786976790, .negSucc 1495029626151, .ofNat 2887342626255, .negSucc 4899389531681, .ofNat 7094915197190, .negSucc 8112036876080, .ofNat 5226246880460, .ofNat 5761941230384, .negSucc 29955084231872, .ofNat 71909437222168, .negSucc 133530487063826, .ofNat 212047146900806, .negSucc 299095403160315, .ofNat 381733093013439, .negSucc 445452523717997, .ofNat 478279906922288, .negSucc 474393684972117, .ofNat 435783160232615, .negSucc 371309260921665, .ofNat 293674387192255, .negSucc 215639997464129, .ofNat 146949166353134, .negSucc 92856723795547, .ofNat 54337509665074, .negSucc 29393463951515, .ofNat 14664548777304, .negSucc 6728335244567, .ofNat 2829011526084, .negSucc 1085362178519, .ofNat 377946750648, .negSucc 118678030159, .ofNat 33331845960, .negSucc 8287200143, .ofNat 1799578544, .negSucc 335185535, .ofNat 52203168, .negSucc 6544831, .ofNat 620864, .negSucc 39679, .ofNat 1280]
noncomputable def poly5_48_s92 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 91, .ofNat 2084, .negSucc 30978, .ofNat 339806, .negSucc 2932309, .ofNat 20726919, .negSucc 123381735, .ofNat 631149124, .negSucc 2817371467, .ofNat 11107502583, .negSucc 39053076192, .ofNat 123427970119, .negSucc 352999495140, .ofNat 918708302663, .negSucc 2186333415760, .ofNat 4777520146364, .negSucc 9620999480364, .ofNat 17912870711155, .negSucc 30922572977379, .ofNat 49619857637946, .negSucc 74181030163706, .ofNat 103531603553784, .negSucc 135141092058038, .ofNat 165249261764359, .negSucc 189559396037436, .ofNat 204235458325300, .negSucc 206884181850753, .ofNat 197177754786601, .negSucc 176900009881077, .ofNat 149419330256297, .negSucc 118798761262336, .ofNat 88856717440352, .negSucc 62459957633251, .ofNat 41200573498422, .negSucc 25452783284377, .ofNat 14689528108972, .negSucc 7895621091547, .ofNat 3937970833804, .negSucc 1814587218523, .ofNat 768568731184, .negSucc 297423058927, .ofNat 104412973528, .negSucc 32968005703, .ofNat 9264150816, .negSucc 2286102159, .ofNat 486793632, .negSucc 87302687, .ofNat 12722816, .negSucc 1421375, .ofNat 109056, .negSucc 4351]
noncomputable def poly5_48_s93 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 139, .ofNat 3215, .negSucc 48404, .ofNat 537117, .negSucc 4681534, .ofNat 33357475, .negSucc 199662764, .ofNat 1023724735, .negSucc 4561944373, .ofNat 17863065881, .negSucc 61972025101, .ofNat 191650787868, .negSucc 530493104216, .ofNat 1317021691280, .negSucc 2931345105412, .ofNat 5826105656169, .negSucc 10236672229411, .ofNat 15542616584100, .negSucc 19265617958632, .ofNat 15958766779874, .ofNat 3398191500309, .negSucc 50652458487612, .ofNat 137731647250614, .negSucc 272038178081488, .ofNat 451308337959175, .negSucc 660216173916732, .ofNat 870984732883698, .negSucc 1048924455437192, .ofNat 1161596397647599, .negSucc 1188335494042484, .ofNat 1126348017972861, .negSucc 990949719578160, .ofNat 810070924327423, .negSucc 615547617452950, .ofNat 434725247437580, .negSucc 285185579019573, .ofNat 173601439554474, .negSucc 97916344568929, .ofNat 51073709968420, .negSucc 24576957038591, .ofNat 10878073477172, .negSucc 4412557867011, .ofNat 1633146007568, .negSucc 548552033527, .ofNat 166110431288, .negSucc 44976793399, .ofNat 10776138048, .negSucc 2253908719, .ofNat 404118304, .negSucc 60548703, .ofNat 7298816, .negSucc 665663, .ofNat 40960, .negSucc 1279]
noncomputable def poly5_48_s94 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 139, .ofNat 3217, .negSucc 48503, .ofNat 539530, .negSucc 4720130, .ofNat 33813044, .negSucc 203893699, .ofNat 1055915742, .negSucc 4768245475, .ofNat 18999413045, .negSucc 67434898413, .ofNat 214848468578, .negSucc 618347195516, .ofNat 1616103875632, .negSucc 3852570220894, .ofNat 8407586965887, .negSucc 16848459698203, .ofNat 31082182046748, .negSucc 52894109573896, .ofNat 83162913638659, .negSucc 120938390651267, .ofNat 162777200692135, .negSucc 202805569815249, .ofNat 233792100026904, .negSucc 249077953807253, .ofNat 244721230507126, .negSucc 220963403466110, .ofNat 182323097931599, .negSucc 136213797660365, .ofNat 90657437989296, .negSucc 52046918750505, .ofNat 23798180278809, .negSucc 6229398860101, .negSucc 2572701664891, .ofNat 5482726837516, .negSucc 5237377477541, .ofNat 3822056893332, .negSucc 2351779026987, .ofNat 1263139187272, .negSucc 600917067011, .ofNat 254734916408, .negSucc 96348129951, .ofNat 32456099168, .negSucc 9695096199, .ofNat 2550302192, .negSucc 584851503, .ofNat 115263040, .negSucc 19119135, .ofNat 2585408, .negSucc 270271, .ofNat 19712, .negSucc 767]
noncomputable def poly5_48_s95 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 188, .ofNat 4398, .negSucc 67161, .ofNat 756779, .negSucc 6707675, .ofNat 48686990, .negSucc 297491788, .ofNat 1561194324, .negSucc 7143886101, .ofNat 28842197515, .negSucc 103708631096, .ofNat 334650789258, .negSucc 975115394351, .ofNat 2578847148977, .negSucc 6216202598997, .ofNat 13703890590544, .negSucc 27705986735565, .ofNat 51478953600180, .negSucc 88034957506006, .ofNat 138677506235889, .negSucc 201238807139541, .ofNat 268780158318047, .negSucc 329715644710811, .ofNat 369999416046660, .negSucc 377139349839615, .ofNat 344725560458769, .negSucc 275528397263293, .ofNat 181547662691954, .negSucc 80672928584651, .negSucc 8790666498416, .ofNat 73466816028326, .negSucc 108012199394564, .ofNat 115059697074591, .negSucc 102576535601355, .ofNat 80191512122724, .negSucc 56099793185949, .ofNat 35466640464726, .negSucc 20359206872659, .ofNat 10630615453860, .negSucc 5048129271003, .ofNat 2176378689940, .negSucc 849267208767, .ofNat 298641307520, .negSucc 94078448087, .ofNat 26345953560, .negSucc 6492900991, .ofNat 1389473904, .negSucc 253526815, .ofNat 38434144, .negSucc 4656383, .ofNat 423104, .negSucc 25599, .ofNat 768]

noncomputable def poly5_48 : ℕ → List ℤ
  | 0 => poly5_48_s0
  | 1 => poly5_48_s1
  | 2 => poly5_48_s2
  | 3 => poly5_48_s3
  | 4 => poly5_48_s4
  | 5 => poly5_48_s5
  | 6 => poly5_48_s6
  | 7 => poly5_48_s7
  | 8 => poly5_48_s8
  | 9 => poly5_48_s9
  | 10 => poly5_48_s10
  | 11 => poly5_48_s11
  | 12 => poly5_48_s12
  | 13 => poly5_48_s13
  | 14 => poly5_48_s14
  | 15 => poly5_48_s15
  | 16 => poly5_48_s16
  | 17 => poly5_48_s17
  | 18 => poly5_48_s18
  | 19 => poly5_48_s19
  | 20 => poly5_48_s20
  | 21 => poly5_48_s21
  | 22 => poly5_48_s22
  | 23 => poly5_48_s23
  | 24 => poly5_48_s24
  | 25 => poly5_48_s25
  | 26 => poly5_48_s26
  | 27 => poly5_48_s27
  | 28 => poly5_48_s28
  | 29 => poly5_48_s29
  | 30 => poly5_48_s30
  | 31 => poly5_48_s31
  | 32 => poly5_48_s32
  | 33 => poly5_48_s33
  | 34 => poly5_48_s34
  | 35 => poly5_48_s35
  | 36 => poly5_48_s36
  | 37 => poly5_48_s37
  | 38 => poly5_48_s38
  | 39 => poly5_48_s39
  | 40 => poly5_48_s40
  | 41 => poly5_48_s41
  | 42 => poly5_48_s42
  | 43 => poly5_48_s43
  | 44 => poly5_48_s44
  | 45 => poly5_48_s45
  | 46 => poly5_48_s46
  | 47 => poly5_48_s47
  | 48 => poly5_48_s48
  | 49 => poly5_48_s49
  | 50 => poly5_48_s50
  | 51 => poly5_48_s51
  | 52 => poly5_48_s52
  | 53 => poly5_48_s53
  | 54 => poly5_48_s54
  | 55 => poly5_48_s55
  | 56 => poly5_48_s56
  | 57 => poly5_48_s57
  | 58 => poly5_48_s58
  | 59 => poly5_48_s59
  | 60 => poly5_48_s60
  | 61 => poly5_48_s61
  | 62 => poly5_48_s62
  | 63 => poly5_48_s63
  | 64 => poly5_48_s64
  | 65 => poly5_48_s65
  | 66 => poly5_48_s66
  | 67 => poly5_48_s67
  | 68 => poly5_48_s68
  | 69 => poly5_48_s69
  | 70 => poly5_48_s70
  | 71 => poly5_48_s71
  | 72 => poly5_48_s72
  | 73 => poly5_48_s73
  | 74 => poly5_48_s74
  | 75 => poly5_48_s75
  | 76 => poly5_48_s76
  | 77 => poly5_48_s77
  | 78 => poly5_48_s78
  | 79 => poly5_48_s79
  | 80 => poly5_48_s80
  | 81 => poly5_48_s81
  | 82 => poly5_48_s82
  | 83 => poly5_48_s83
  | 84 => poly5_48_s84
  | 85 => poly5_48_s85
  | 86 => poly5_48_s86
  | 87 => poly5_48_s87
  | 88 => poly5_48_s88
  | 89 => poly5_48_s89
  | 90 => poly5_48_s90
  | 91 => poly5_48_s91
  | 92 => poly5_48_s92
  | 93 => poly5_48_s93
  | 94 => poly5_48_s94
  | 95 => poly5_48_s95
  | 96 => []
  | 97 => polyD5_48
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_48 : OrbitCert where
  a := 5
  b := 48
  k := 3
  n := 96
  node := node5_48
  win := winIdx5_48
  lose := loseIdx5_48
  dist := dist5_48
  poly := poly5_48
  polyD := polyD5_48

theorem orbit5_48_graph : orbit5_48.checkGraph = true := by
  decide +kernel

theorem orbit5_48_harmonic_part1 :
    (List.range' 0 20).all orbit5_48.harmonicAt = true := by
  decide +kernel

theorem orbit5_48_harmonic_part2 :
    (List.range' 20 20).all orbit5_48.harmonicAt = true := by
  decide +kernel

theorem orbit5_48_harmonic_part3 :
    (List.range' 40 20).all orbit5_48.harmonicAt = true := by
  decide +kernel

theorem orbit5_48_harmonic_part4 :
    (List.range' 60 20).all orbit5_48.harmonicAt = true := by
  decide +kernel

theorem orbit5_48_harmonic_part5 :
    (List.range' 80 16).all orbit5_48.harmonicAt = true := by
  decide +kernel

theorem orbit5_48_harmonic : ∀ i < orbit5_48.n, orbit5_48.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_48.n = 96 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 80) ∨ (80 ≤ i ∧ i < 96)) with h | h | h | h | h
  · exact range'_all_apply orbit5_48_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_48_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit5_48_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit5_48_harmonic_part4 (by omega) (by omega)
  · exact range'_all_apply orbit5_48_harmonic_part5 (by omega) (by omega)

theorem orbit5_48_excess :
    zpolyEq (orbit5_48.excessPoly 16 25 7)
      (zpolyShift 10 (zpolyMulOneSub2W polyR5_48)) = true := by
  decide +kernel

theorem polyR5_48_bern : bernCert polyR5_48 bernR5_48 = true := by
  decide +kernel

theorem polyD5_48_bern : bernCert polyD5_48 bernD5_48 = true := by
  decide +kernel

theorem polyR5_48_quarter : homogQuarter polyR5_48 = (3362974843706936177889024, 49) := by
  decide +kernel

theorem polyD5_48_quarter : homogQuarter polyD5_48 = (313194841096902526488064000, 53) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{5/48} ⊆ S_{5/48}`: the cap is obstructed. -/
theorem coarseGrid_subset_5_48 :
    CoarseGrid 48 ⊆ ReachableOneSubL ((5 : ℝ) / 48) := by
  have hmem : (5, 48) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (5, 48) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 5/48`. -/
theorem no_schweinsberg_5_48 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((5 : ℝ) / 48) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 5) (b := 48)
    (by omega) (by omega) coarseGrid_subset_5_48

theorem fortune_5_48_mem :
    ((67 : ℝ) / 384) ∈ Set.Ioo ((5 : ℝ) / 48) (1 - ((5 : ℝ) / 48)) := by
  constructor <;> norm_num

theorem stake_5_48_lt_boldStake :
    ((37 : ℝ) / 384) < boldStake ((5 : ℝ) / 48) ((67 : ℝ) / 384) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_48 :
    IsValidStake ((5 : ℝ) / 48) ((67 : ℝ) / 384) ((37 : ℝ) / 384) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_48_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_48 w :=
  zpolyEval_pos_of_bernCert polyR5_48_bern hw

lemma polyD5_48_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_48 w :=
  zpolyEval_pos_of_bernCert polyD5_48_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/48` at
`(67/384, 37/384)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_48_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 48) w Q) :
    bellmanExcess w Q ((67 : ℝ) / 384) ((37 : ℝ) / 384) =
      w ^ 10 * (1 - 2 * w) * zpolyEval polyR5_48 w / zpolyEval polyD5_48 w :=
  orbit5_48.excess_eq orbit5_48_graph orbit5_48_harmonic
    (ix := 16) (ip := 25) (im := 7) (by decide) (by decide) (by decide)
    orbit5_48_excess
    (by rw [show orbit5_48.a = 5 from rfl, show orbit5_48.b = 48 from rfl]; norm_num)
    (by rw [show orbit5_48.node 16 = 67 from rfl, show orbit5_48.M = 384 from rfl]; norm_num)
    (by rw [show orbit5_48.node 25 = 104 from rfl, show orbit5_48.M = 384 from rfl]; norm_num)
    (by rw [show orbit5_48.node 7 = 30 from rfl, show orbit5_48.M = 384 from rfl]; norm_num)
    hw (polyD5_48_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_48_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 48) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((67 : ℝ) / 384) ((37 : ℝ) / 384) =
      13136620483230219444879 / 10022234915100880847618048000 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_48_eq_rat hw hQ, zpolyEval_quarter polyR5_48_quarter,
    zpolyEval_quarter polyD5_48_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `37/384` strictly beats bold play at `67/384`. -/
theorem bellmanExcess_5_48_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 48) w Q) :
    0 < bellmanExcess w Q ((67 : ℝ) / 384) ((37 : ℝ) / 384) := by
  rw [bellmanExcess_5_48_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_48_pos hw
  have hD_pos := polyD5_48_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/48) w` has strictly positive
one-step Bellman excess at `(67/384, 37/384)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_48_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 48) w) ((67 : ℝ) / 384) ((37 : ℝ) / 384) :=
  bellmanExcess_5_48_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 5/48` (used in `Sturm50`). -/
theorem witness_5_48 :
    ∃ x s : ℝ, x ∈ DyadicOver 48 ∧ s ∈ DyadicOver 48 ∧
      0 < s ∧ s < boldStake ((5 : ℝ) / 48) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 48) w) x s :=
  ⟨((67 : ℝ) / 384), ((37 : ℝ) / 384),
    ⟨3, 67, by push_cast; norm_num⟩,
    ⟨3, 37, by push_cast; norm_num⟩,
    by norm_num, stake_5_48_lt_boldStake, fun _ hw => boldValue_5_48_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 5/48` (used in `Sturm50`). -/
theorem valid_witness_5_48 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((5 : ℝ) / 48) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((5 : ℝ) / 48) w) x s :=
  ⟨((67 : ℝ) / 384), ⟨by norm_num, by norm_num⟩, ((37 : ℝ) / 384), isValidStake_5_48,
    fun _ hw => boldValue_5_48_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

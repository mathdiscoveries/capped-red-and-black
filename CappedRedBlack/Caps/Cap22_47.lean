module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 22/47`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 46139/96256` and stake `s = 45055/96256` (bold stake `22/47`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 90 states `node i / 96256`
(`96256 = 2^11 · 47`). Each state's bold value is `poly i / D` with `D` of degree
46; the excess numerator is `w^8 (1 - 2w) R(w)` with `R` of degree 48. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node22_47 : ℕ → ℕ
  | 0 => 1083
  | 1 => 1084
  | 2 => 2048
  | 3 => 2166
  | 4 => 2168
  | 5 => 4096
  | 6 => 4332
  | 7 => 4336
  | 8 => 5120
  | 9 => 6144
  | 10 => 7168
  | 11 => 7680
  | 12 => 8192
  | 13 => 8664
  | 14 => 8672
  | 15 => 10240
  | 16 => 12288
  | 17 => 14336
  | 18 => 15264
  | 19 => 15280
  | 20 => 15360
  | 21 => 16384
  | 22 => 17328
  | 23 => 17344
  | 24 => 18432
  | 25 => 20480
  | 26 => 22528
  | 27 => 24576
  | 28 => 25856
  | 29 => 25984
  | 30 => 26624
  | 31 => 28672
  | 32 => 30528
  | 33 => 30560
  | 34 => 30720
  | 35 => 32768
  | 36 => 34656
  | 37 => 34688
  | 38 => 34816
  | 39 => 36864
  | 40 => 38912
  | 41 => 40960
  | 42 => 42368
  | 43 => 42496
  | 44 => 43008
  | 45 => 45056
  | 46 => 46139
  | 47 => 47104
  | 48 => 49152
  | 49 => 50176
  | 50 => 51200
  | 51 => 51712
  | 52 => 51968
  | 53 => 53248
  | 54 => 55296
  | 55 => 55760
  | 56 => 55768
  | 57 => 57344
  | 58 => 59392
  | 59 => 61056
  | 60 => 61120
  | 61 => 61440
  | 62 => 63488
  | 63 => 65536
  | 64 => 67584
  | 65 => 69312
  | 66 => 69376
  | 67 => 69632
  | 68 => 71680
  | 69 => 73216
  | 70 => 73728
  | 71 => 75776
  | 72 => 76008
  | 73 => 76012
  | 74 => 77824
  | 75 => 79872
  | 76 => 81920
  | 77 => 83968
  | 78 => 84736
  | 79 => 84992
  | 80 => 86016
  | 81 => 86132
  | 82 => 86134
  | 83 => 88064
  | 84 => 90112
  | 85 => 91194
  | 86 => 91195
  | 87 => 92160
  | 88 => 94208
  | 89 => 95232
  | 90 => 0
  | 91 => 96256
  | _ => 0

noncomputable def winIdx22_47 : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 12
  | 6 => 13
  | 7 => 14
  | 8 => 15
  | 9 => 16
  | 10 => 17
  | 11 => 20
  | 12 => 21
  | 13 => 22
  | 14 => 23
  | 15 => 25
  | 16 => 27
  | 17 => 31
  | 18 => 32
  | 19 => 33
  | 20 => 34
  | 21 => 35
  | 22 => 36
  | 23 => 37
  | 24 => 39
  | 25 => 41
  | 26 => 45
  | 27 => 48
  | 28 => 51
  | 29 => 52
  | 30 => 53
  | 31 => 57
  | 32 => 59
  | 33 => 60
  | 34 => 61
  | 35 => 63
  | 36 => 65
  | 37 => 66
  | 38 => 67
  | 39 => 70
  | 40 => 74
  | 41 => 76
  | 42 => 78
  | 43 => 79
  | 44 => 80
  | 45 => 84
  | 46 => 86
  | 47 => 87
  | 48 => 88
  | 49 => 89
  | 50 => 91
  | 51 => 91
  | 52 => 91
  | 53 => 91
  | 54 => 91
  | 55 => 91
  | 56 => 91
  | 57 => 91
  | 58 => 91
  | 59 => 91
  | 60 => 91
  | 61 => 91
  | 62 => 91
  | 63 => 91
  | 64 => 91
  | 65 => 91
  | 66 => 91
  | 67 => 91
  | 68 => 91
  | 69 => 91
  | 70 => 91
  | 71 => 91
  | 72 => 91
  | 73 => 91
  | 74 => 91
  | 75 => 91
  | 76 => 91
  | 77 => 91
  | 78 => 91
  | 79 => 91
  | 80 => 91
  | 81 => 91
  | 82 => 91
  | 83 => 91
  | 84 => 91
  | 85 => 91
  | 86 => 91
  | 87 => 91
  | 88 => 91
  | 89 => 91
  | _ => 90

noncomputable def loseIdx22_47 : ℕ → ℕ
  | 0 => 90
  | 1 => 90
  | 2 => 90
  | 3 => 90
  | 4 => 90
  | 5 => 90
  | 6 => 90
  | 7 => 90
  | 8 => 90
  | 9 => 90
  | 10 => 90
  | 11 => 90
  | 12 => 90
  | 13 => 90
  | 14 => 90
  | 15 => 90
  | 16 => 90
  | 17 => 90
  | 18 => 90
  | 19 => 90
  | 20 => 90
  | 21 => 90
  | 22 => 90
  | 23 => 90
  | 24 => 90
  | 25 => 90
  | 26 => 90
  | 27 => 90
  | 28 => 90
  | 29 => 90
  | 30 => 90
  | 31 => 90
  | 32 => 90
  | 33 => 90
  | 34 => 90
  | 35 => 90
  | 36 => 90
  | 37 => 90
  | 38 => 90
  | 39 => 90
  | 40 => 90
  | 41 => 90
  | 42 => 90
  | 43 => 90
  | 44 => 90
  | 45 => 90
  | 46 => 0
  | 47 => 2
  | 48 => 5
  | 49 => 8
  | 50 => 9
  | 51 => 10
  | 52 => 11
  | 53 => 15
  | 54 => 17
  | 55 => 18
  | 56 => 19
  | 57 => 24
  | 58 => 26
  | 59 => 28
  | 60 => 29
  | 61 => 30
  | 62 => 34
  | 63 => 38
  | 64 => 40
  | 65 => 42
  | 66 => 43
  | 67 => 44
  | 68 => 47
  | 69 => 49
  | 70 => 50
  | 71 => 54
  | 72 => 55
  | 73 => 56
  | 74 => 58
  | 75 => 62
  | 76 => 64
  | 77 => 68
  | 78 => 69
  | 79 => 70
  | 80 => 71
  | 81 => 72
  | 82 => 73
  | 83 => 75
  | 84 => 77
  | 85 => 81
  | 86 => 82
  | 87 => 83
  | 88 => 87
  | 89 => 88
  | _ => 90

noncomputable def dist22_47 : ℕ → ℕ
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
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 1
  | 27 => 1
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
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 1
  | 51 => 1
  | 52 => 1
  | 53 => 1
  | 54 => 1
  | 55 => 1
  | 56 => 1
  | 57 => 1
  | 58 => 1
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 1
  | 63 => 1
  | 64 => 1
  | 65 => 1
  | 66 => 1
  | 67 => 1
  | 68 => 1
  | 69 => 1
  | 70 => 1
  | 71 => 1
  | 72 => 1
  | 73 => 1
  | 74 => 1
  | 75 => 1
  | 76 => 1
  | 77 => 1
  | 78 => 1
  | 79 => 1
  | 80 => 1
  | 81 => 1
  | 82 => 1
  | 83 => 1
  | 84 => 1
  | 85 => 1
  | 86 => 1
  | 87 => 1
  | 88 => 1
  | 89 => 1
  | _ => 0

/-- Common denominator `D` (degree 46) of every orbit value. -/
noncomputable def polyD22_47 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 13, .negSucc 77, .ofNat 286, .negSucc 715, .ofNat 1296, .negSucc 1751, .ofNat 1800, .negSucc 1412, .ofNat 841, .negSucc 369, .ofNat 114, .negSucc 21, .ofNat 3, .negSucc 22, .ofNat 254, .negSucc 1792, .ofNat 9086, .negSucc 35188, .ofNat 108262, .negSucc 271490, .ofNat 564927, .negSucc 987733, .ofNat 1463836, .negSucc 1849497, .ofNat 1998724, .negSucc 1849497, .ofNat 1463836, .negSucc 987733, .ofNat 564927, .negSucc 271490, .ofNat 108262, .negSucc 35188, .ofNat 9086, .negSucc 1792, .ofNat 254, .negSucc 22, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 48). -/
noncomputable def polyR22_47 : List ℤ := [.ofNat 1, .negSucc 8, .ofNat 35, .negSucc 76, .ofNat 107, .negSucc 108, .ofNat 124, .negSucc 219, .ofNat 447, .negSucc 819, .ofNat 1180, .negSucc 1067, .ofNat 336, .negSucc 760, .ofNat 7244, .negSucc 26664, .ofNat 64762, .negSucc 123283, .ofNat 197954, .negSucc 276479, .ofNat 337557, .negSucc 349076, .ofNat 257041, .ofNat 36241, .negSucc 687416, .ofNat 1914964, .negSucc 4035386, .ofNat 7579523, .negSucc 13386919, .ofNat 22379530, .negSucc 34798667, .ofNat 49227461, .negSucc 62297617, .ofNat 69807690, .negSucc 68871254, .ofNat 59627016, .negSucc 45189891, .ofNat 29900369, .negSucc 17211567, .ofNat 8577021, .negSucc 3674850, .ofNat 1340901, .negSucc 411239, .ofNat 104080, .negSucc 21174, .ofNat 3330, .negSucc 379, .ofNat 28, .negSucc 0]

noncomputable def bernR22_47 : List ℕ := [2060206183, 2705109362760, 141119944477728, 3648095295903184, 61641036242442768, 763899855870324352, 7397329798748629888, 58258334593366315648, 383545820488622788352, 2153379885866609619456, 10466984875079335270400, 44567890770333471967232, 167796360428302161444864, 562844480872877414252544, 1692508457524716346097664, 4585991280438338888466432, 11244552759237101978386432, 25037704671381410746597376, 50777003078494513239425024, 94018762961134192730046464, 159256859248377941456846848, 247176698710873918733811712, 351946928125649472498696192, 460149195162804077807534080, 552750584916802944167313408, 610235083921314784051462144, 619162630140389845375123456, 577202128508545219805839360, 494098965484845710828371968, 388039321410490310368165888, 279243711141321981065953280, 183845094556417894899515392, 110516038505344568903335936, 60513672256944776713076736, 30092960740721396056850432, 13543408394995295265488896, 5492894216144407148625920, 1997405923220050250039296, 647197225582035566854144, 185451441945959555137536, 46557335342863664283648, 10120598066219523768320, 1876384912054247489536, 290833623862099312640, 36659951877679480832, 3609740654453719040, 260434722201534464, 12244161486913536, 281474976710656]

noncomputable def bernD22_47 : List ℕ := [70368710623235, 3236960688668810, 72831615595711456, 1068197031689889464, 11483118138850446016, 96458192918783593184, 659130989823363310336, 3766462833825730782848, 18361506522068138939136, 77526361917037165757440, 286847543638257127424000, 938773796339434410323968, 2738090296028636329410560, 7161159400731826950750208, 16879876154716443505197056, 36010403432633005648445440, 69770158621168096237912064, 123123812905720606014701568, 198366148809445598751096832, 292329069809463710174412800, 394644255160712402267275264, 488607185753159880943861760, 555235451570942989127647232, 579376135674825646631026688, 555235473566648469739798528, 488607224288998358568140800, 394644301495616028083748864, 292329115092267955612811264, 198366186706024513914535936, 123123840676494748856352768, 69770176634613608378007552, 36010413829787791602483200, 16879881505785980859187200, 7161161856254280732770304, 2738091298965614497890304, 938774159786949042241536, 286847659949670057115648, 77526394581987411099648, 18361514506292727644160, 3766464514111328747520, 659131289969482530816, 96458237556509638656, 11483123518632099840, 1068197536616939520, 72831650223882240, 3236962232172544, 70368744177664]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly22_47_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 3, .negSucc 30, .ofNat 75, .negSucc 97, .ofNat 80, .negSucc 72, .ofNat 124, .negSucc 155, .ofNat 82, .negSucc 45, .ofNat 458, .negSucc 1988, .ofNat 5904, .negSucc 14163, .ofNat 27955, .negSucc 44994, .ofNat 58755, .negSucc 61509, .ofNat 47654, .negSucc 10993, .negSucc 66399, .ofNat 228943, .negSucc 553195, .ofNat 1129523, .negSucc 2023237, .ofNat 3252576, .negSucc 4814879, .ofNat 6706214, .negSucc 8806404, .ofNat 10617357, .negSucc 11127916, .ofNat 9182416, .negSucc 4337585, .negSucc 2432928, .ofNat 8948394, .negSucc 12989908, .ofNat 13567432, .negSucc 11307458, .ofNat 7786263, .negSucc 4488216, .ofNat 2171982, .negSucc 879150, .ofNat 294836, .negSucc 80630, .ofNat 17546, .negSucc 2924, .ofNat 351, .negSucc 26, .ofNat 1]
noncomputable def poly22_47_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 4, .negSucc 0, .ofNat 5, .negSucc 28, .ofNat 72, .negSucc 97, .ofNat 82, .negSucc 58, .ofNat 47, .negSucc 41, .ofNat 454, .negSucc 2605, .ofNat 8193, .negSucc 17675, .ofNat 29559, .negSucc 41865, .ofNat 53645, .negSucc 63539, .ofNat 66954, .negSucc 55756, .ofNat 18758, .ofNat 65230, .negSucc 244504, .ofNat 607348, .negSucc 1263564, .ofNat 2279655, .negSucc 3590769, .ofNat 4947961, .negSucc 5956746, .ofNat 6218889, .negSucc 5527328, .ofNat 4011678, .negSucc 2124694, .ofNat 439622, .ofNat 631028, .negSucc 1006180, .ofNat 890560, .negSucc 582658, .ofNat 300012, .negSucc 123461, .ofNat 40434, .negSucc 10347, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly22_47_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 13, .negSucc 22, .ofNat 41, .negSucc 56, .ofNat 67, .negSucc 142, .ofNat 469, .negSucc 1294, .ofNat 3035, .negSucc 6768, .ofNat 14520, .negSucc 28046, .ofNat 46991, .negSucc 69986, .ofNat 99815, .negSucc 146878, .ofNat 224572, .negSucc 339542, .ofNat 487424, .negSucc 656897, .ofNat 831059, .negSucc 979118, .ofNat 1053336, .negSucc 1010327, .ofNat 846125, .negSucc 608837, .ofNat 371639, .negSucc 190151, .ofNat 80449, .negSucc 27645, .ofNat 7524, .negSucc 1560, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 3, .negSucc 30, .ofNat 75, .negSucc 97, .ofNat 80, .negSucc 72, .ofNat 124, .negSucc 155, .ofNat 82, .negSucc 45, .ofNat 458, .negSucc 1988, .ofNat 5904, .negSucc 14163, .ofNat 27955, .negSucc 44994, .ofNat 58755, .negSucc 61509, .ofNat 47654, .negSucc 10993, .negSucc 66399, .ofNat 228943, .negSucc 553195, .ofNat 1129523, .negSucc 2023237, .ofNat 3252576, .negSucc 4814879, .ofNat 6706214, .negSucc 8806404, .ofNat 10617357, .negSucc 11127916, .ofNat 9182416, .negSucc 4337585, .negSucc 2432928, .ofNat 8948394, .negSucc 12989908, .ofNat 13567432, .negSucc 11307458, .ofNat 7786263, .negSucc 4488216, .ofNat 2171982, .negSucc 879150, .ofNat 294836, .negSucc 80630, .ofNat 17546, .negSucc 2924, .ofNat 351, .negSucc 26, .ofNat 1]
noncomputable def poly22_47_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 4, .negSucc 0, .ofNat 5, .negSucc 28, .ofNat 72, .negSucc 97, .ofNat 82, .negSucc 58, .ofNat 47, .negSucc 41, .ofNat 454, .negSucc 2605, .ofNat 8193, .negSucc 17675, .ofNat 29559, .negSucc 41865, .ofNat 53645, .negSucc 63539, .ofNat 66954, .negSucc 55756, .ofNat 18758, .ofNat 65230, .negSucc 244504, .ofNat 607348, .negSucc 1263564, .ofNat 2279655, .negSucc 3590769, .ofNat 4947961, .negSucc 5956746, .ofNat 6218889, .negSucc 5527328, .ofNat 4011678, .negSucc 2124694, .ofNat 439622, .ofNat 631028, .negSucc 1006180, .ofNat 890560, .negSucc 582658, .ofNat 300012, .negSucc 123461, .ofNat 40434, .negSucc 10347, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly22_47_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 13, .negSucc 22, .ofNat 41, .negSucc 56, .ofNat 67, .negSucc 142, .ofNat 469, .negSucc 1294, .ofNat 3035, .negSucc 6768, .ofNat 14520, .negSucc 28046, .ofNat 46991, .negSucc 69986, .ofNat 99815, .negSucc 146878, .ofNat 224572, .negSucc 339542, .ofNat 487424, .negSucc 656897, .ofNat 831059, .negSucc 979118, .ofNat 1053336, .negSucc 1010327, .ofNat 846125, .negSucc 608837, .ofNat 371639, .negSucc 190151, .ofNat 80449, .negSucc 27645, .ofNat 7524, .negSucc 1560, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 3, .negSucc 30, .ofNat 75, .negSucc 97, .ofNat 80, .negSucc 72, .ofNat 124, .negSucc 155, .ofNat 82, .negSucc 45, .ofNat 458, .negSucc 1988, .ofNat 5904, .negSucc 14163, .ofNat 27955, .negSucc 44994, .ofNat 58755, .negSucc 61509, .ofNat 47654, .negSucc 10993, .negSucc 66399, .ofNat 228943, .negSucc 553195, .ofNat 1129523, .negSucc 2023237, .ofNat 3252576, .negSucc 4814879, .ofNat 6706214, .negSucc 8806404, .ofNat 10617357, .negSucc 11127916, .ofNat 9182416, .negSucc 4337585, .negSucc 2432928, .ofNat 8948394, .negSucc 12989908, .ofNat 13567432, .negSucc 11307458, .ofNat 7786263, .negSucc 4488216, .ofNat 2171982, .negSucc 879150, .ofNat 294836, .negSucc 80630, .ofNat 17546, .negSucc 2924, .ofNat 351, .negSucc 26, .ofNat 1]
noncomputable def poly22_47_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 4, .negSucc 0, .ofNat 5, .negSucc 28, .ofNat 72, .negSucc 97, .ofNat 82, .negSucc 58, .ofNat 47, .negSucc 41, .ofNat 454, .negSucc 2605, .ofNat 8193, .negSucc 17675, .ofNat 29559, .negSucc 41865, .ofNat 53645, .negSucc 63539, .ofNat 66954, .negSucc 55756, .ofNat 18758, .ofNat 65230, .negSucc 244504, .ofNat 607348, .negSucc 1263564, .ofNat 2279655, .negSucc 3590769, .ofNat 4947961, .negSucc 5956746, .ofNat 6218889, .negSucc 5527328, .ofNat 4011678, .negSucc 2124694, .ofNat 439622, .ofNat 631028, .negSucc 1006180, .ofNat 890560, .negSucc 582658, .ofNat 300012, .negSucc 123461, .ofNat 40434, .negSucc 10347, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly22_47_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 7, .negSucc 11, .negSucc 1, .ofNat 86, .negSucc 230, .ofNat 336, .negSucc 350, .ofNat 384, .negSucc 547, .ofNat 802, .negSucc 1087, .ofNat 1475, .negSucc 2011, .ofNat 2617, .negSucc 3263, .ofNat 4140, .negSucc 5590, .ofNat 8668, .negSucc 17417, .ofNat 41471, .negSucc 93599, .ofNat 179710, .negSucc 289948, .ofNat 404136, .negSucc 509195, .ofNat 606969, .negSucc 698410, .ofNat 762230, .negSucc 759558, .ofNat 666978, .negSucc 503403, .ofNat 321100, .negSucc 170753, .ofNat 74634, .negSucc 26334, .ofNat 7315, .negSucc 1539, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 6, .ofNat 0, .ofNat 6, .negSucc 11, .negSucc 9, .ofNat 44, .negSucc 26, .negSucc 112, .ofNat 435, .negSucc 1027, .ofNat 2013, .negSucc 3290, .ofNat 4273, .negSucc 4127, .ofNat 2310, .ofNat 1702, .negSucc 10022, .ofNat 28329, .negSucc 65693, .ofNat 130716, .negSucc 227063, .ofNat 355245, .negSucc 521413, .ofNat 740823, .negSucc 1021156, .ofNat 1331576, .negSucc 1588989, .ofNat 1689460, .negSucc 1572193, .ofNat 1265380, .negSucc 872613, .ofNat 510854, .negSucc 251161, .ofNat 102278, .negSucc 33858, .ofNat 8876, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 23, .ofNat 48, .negSucc 50, .ofNat 46, .negSucc 115, .ofNat 359, .negSucc 879, .ofNat 1938, .negSucc 4009, .ofNat 7475, .negSucc 12165, .ofNat 17508, .negSucc 23196, .ofNat 29048, .negSucc 33530, .ofNat 32986, .negSucc 22663, .negSucc 3630, .ofNat 59324, .negSucc 172785, .ofNat 383248, .negSucc 712555, .ofNat 1123359, .negSucc 1502952, .ofNat 1707173, .negSucc 1646687, .ofNat 1347692, .negSucc 933486, .ofNat 544579, .negSucc 265505, .ofNat 106932, .negSucc 34978, .ofNat 9065, .negSucc 1791, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 4, .ofNat 18, .negSucc 30, .ofNat 28, .ofNat 90, .negSucc 468, .ofNat 1079, .negSucc 1605, .ofNat 1716, .negSucc 1406, .ofNat 1034, .negSucc 1100, .ofNat 2081, .negSucc 4165, .ofNat 7019, .negSucc 10047, .ofNat 13152, .negSucc 17132, .ofNat 24218, .negSucc 41860, .ofNat 92014, .negSucc 218269, .ofNat 472368, .negSucc 871008, .ofNat 1348918, .negSucc 1758732, .ofNat 1940672, .negSucc 1819472, .ofNat 1451411, .negSucc 983705, .ofNat 563940, .negSucc 271318, .ofNat 108243, .negSucc 35187, .ofNat 9086, .negSucc 1792, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 13, .negSucc 22, .ofNat 41, .negSucc 56, .ofNat 67, .negSucc 142, .ofNat 469, .negSucc 1294, .ofNat 3035, .negSucc 6768, .ofNat 14520, .negSucc 28046, .ofNat 46991, .negSucc 69986, .ofNat 99815, .negSucc 146878, .ofNat 224572, .negSucc 339542, .ofNat 487424, .negSucc 656897, .ofNat 831059, .negSucc 979118, .ofNat 1053336, .negSucc 1010327, .ofNat 846125, .negSucc 608837, .ofNat 371639, .negSucc 190151, .ofNat 80449, .negSucc 27645, .ofNat 7524, .negSucc 1560, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 3, .negSucc 30, .ofNat 75, .negSucc 97, .ofNat 80, .negSucc 72, .ofNat 124, .negSucc 155, .ofNat 82, .negSucc 45, .ofNat 458, .negSucc 1988, .ofNat 5904, .negSucc 14163, .ofNat 27955, .negSucc 44994, .ofNat 58755, .negSucc 61509, .ofNat 47654, .negSucc 10993, .negSucc 66399, .ofNat 228943, .negSucc 553195, .ofNat 1129523, .negSucc 2023237, .ofNat 3252576, .negSucc 4814879, .ofNat 6706214, .negSucc 8806404, .ofNat 10617357, .negSucc 11127916, .ofNat 9182416, .negSucc 4337585, .negSucc 2432928, .ofNat 8948394, .negSucc 12989908, .ofNat 13567432, .negSucc 11307458, .ofNat 7786263, .negSucc 4488216, .ofNat 2171982, .negSucc 879150, .ofNat 294836, .negSucc 80630, .ofNat 17546, .negSucc 2924, .ofNat 351, .negSucc 26, .ofNat 1]
noncomputable def poly22_47_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 4, .negSucc 0, .ofNat 5, .negSucc 28, .ofNat 72, .negSucc 97, .ofNat 82, .negSucc 58, .ofNat 47, .negSucc 41, .ofNat 454, .negSucc 2605, .ofNat 8193, .negSucc 17675, .ofNat 29559, .negSucc 41865, .ofNat 53645, .negSucc 63539, .ofNat 66954, .negSucc 55756, .ofNat 18758, .ofNat 65230, .negSucc 244504, .ofNat 607348, .negSucc 1263564, .ofNat 2279655, .negSucc 3590769, .ofNat 4947961, .negSucc 5956746, .ofNat 6218889, .negSucc 5527328, .ofNat 4011678, .negSucc 2124694, .ofNat 439622, .ofNat 631028, .negSucc 1006180, .ofNat 890560, .negSucc 582658, .ofNat 300012, .negSucc 123461, .ofNat 40434, .negSucc 10347, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly22_47_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 7, .negSucc 11, .negSucc 1, .ofNat 86, .negSucc 230, .ofNat 336, .negSucc 350, .ofNat 384, .negSucc 547, .ofNat 802, .negSucc 1087, .ofNat 1475, .negSucc 2011, .ofNat 2617, .negSucc 3263, .ofNat 4140, .negSucc 5590, .ofNat 8668, .negSucc 17417, .ofNat 41471, .negSucc 93599, .ofNat 179710, .negSucc 289948, .ofNat 404136, .negSucc 509195, .ofNat 606969, .negSucc 698410, .ofNat 762230, .negSucc 759558, .ofNat 666978, .negSucc 503403, .ofNat 321100, .negSucc 170753, .ofNat 74634, .negSucc 26334, .ofNat 7315, .negSucc 1539, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 6, .ofNat 0, .ofNat 6, .negSucc 11, .negSucc 9, .ofNat 44, .negSucc 26, .negSucc 112, .ofNat 435, .negSucc 1027, .ofNat 2013, .negSucc 3290, .ofNat 4273, .negSucc 4127, .ofNat 2310, .ofNat 1702, .negSucc 10022, .ofNat 28329, .negSucc 65693, .ofNat 130716, .negSucc 227063, .ofNat 355245, .negSucc 521413, .ofNat 740823, .negSucc 1021156, .ofNat 1331576, .negSucc 1588989, .ofNat 1689460, .negSucc 1572193, .ofNat 1265380, .negSucc 872613, .ofNat 510854, .negSucc 251161, .ofNat 102278, .negSucc 33858, .ofNat 8876, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 23, .ofNat 48, .negSucc 50, .ofNat 46, .negSucc 115, .ofNat 359, .negSucc 879, .ofNat 1938, .negSucc 4009, .ofNat 7475, .negSucc 12165, .ofNat 17508, .negSucc 23196, .ofNat 29048, .negSucc 33530, .ofNat 32986, .negSucc 22663, .negSucc 3630, .ofNat 59324, .negSucc 172785, .ofNat 383248, .negSucc 712555, .ofNat 1123359, .negSucc 1502952, .ofNat 1707173, .negSucc 1646687, .ofNat 1347692, .negSucc 933486, .ofNat 544579, .negSucc 265505, .ofNat 106932, .negSucc 34978, .ofNat 9065, .negSucc 1791, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 6, .ofNat 9, .negSucc 5, .ofNat 18, .negSucc 97, .ofNat 296, .negSucc 522, .ofNat 490, .ofNat 1, .negSucc 610, .ofNat 425, .ofNat 1685, .negSucc 6881, .ofNat 16336, .negSucc 30663, .ofNat 49182, .negSucc 70376, .ofNat 93178, .negSucc 116339, .ofNat 136135, .negSucc 146476, .ofNat 138670, .negSucc 84117, .negSucc 109890, .ofNat 636828, .negSucc 1740662, .ofNat 3533791, .negSucc 5776836, .ofNat 7835162, .negSucc 8948372, .ofNat 8673841, .negSucc 7162201, .ofNat 5040415, .negSucc 3016306, .ofNat 1527087, .negSucc 648713, .ofNat 228437, .negSucc 65525, .ofNat 14927, .negSucc 2598, .ofNat 325, .negSucc 25, .ofNat 1]
noncomputable def poly22_47_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 3, .ofNat 1, .negSucc 7, .ofNat 15, .negSucc 38, .ofNat 123, .negSucc 243, .ofNat 297, .negSucc 360, .ofNat 859, .negSucc 2093, .ofNat 3635, .negSucc 4560, .ofNat 4467, .negSucc 4113, .ofNat 5184, .negSucc 9426, .ofNat 17660, .negSucc 29767, .ofNat 47306, .negSucc 77794, .ofNat 135623, .negSucc 235469, .ofNat 385128, .negSucc 595474, .ofNat 912097, .negSucc 1431942, .ofNat 2248694, .negSucc 3328853, .ofNat 4422670, .negSucc 5133949, .ofNat 5144386, .negSucc 4424830, .ofNat 3254607, .negSucc 2038340, .ofNat 1080456, .negSucc 480510, .ofNat 177080, .negSucc 53128, .ofNat 12650, .negSucc 2299, .ofNat 300, .negSucc 24, .ofNat 1]
noncomputable def poly22_47_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 4, .ofNat 18, .negSucc 30, .ofNat 28, .ofNat 90, .negSucc 468, .ofNat 1079, .negSucc 1605, .ofNat 1716, .negSucc 1406, .ofNat 1034, .negSucc 1100, .ofNat 2081, .negSucc 4165, .ofNat 7019, .negSucc 10047, .ofNat 13152, .negSucc 17132, .ofNat 24218, .negSucc 41860, .ofNat 92014, .negSucc 218269, .ofNat 472368, .negSucc 871008, .ofNat 1348918, .negSucc 1758732, .ofNat 1940672, .negSucc 1819472, .ofNat 1451411, .negSucc 983705, .ofNat 563940, .negSucc 271318, .ofNat 108243, .negSucc 35187, .ofNat 9086, .negSucc 1792, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 13, .negSucc 22, .ofNat 41, .negSucc 56, .ofNat 67, .negSucc 142, .ofNat 469, .negSucc 1294, .ofNat 3035, .negSucc 6768, .ofNat 14520, .negSucc 28046, .ofNat 46991, .negSucc 69986, .ofNat 99815, .negSucc 146878, .ofNat 224572, .negSucc 339542, .ofNat 487424, .negSucc 656897, .ofNat 831059, .negSucc 979118, .ofNat 1053336, .negSucc 1010327, .ofNat 846125, .negSucc 608837, .ofNat 371639, .negSucc 190151, .ofNat 80449, .negSucc 27645, .ofNat 7524, .negSucc 1560, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 3, .negSucc 30, .ofNat 75, .negSucc 97, .ofNat 80, .negSucc 72, .ofNat 124, .negSucc 155, .ofNat 82, .negSucc 45, .ofNat 458, .negSucc 1988, .ofNat 5904, .negSucc 14163, .ofNat 27955, .negSucc 44994, .ofNat 58755, .negSucc 61509, .ofNat 47654, .negSucc 10993, .negSucc 66399, .ofNat 228943, .negSucc 553195, .ofNat 1129523, .negSucc 2023237, .ofNat 3252576, .negSucc 4814879, .ofNat 6706214, .negSucc 8806404, .ofNat 10617357, .negSucc 11127916, .ofNat 9182416, .negSucc 4337585, .negSucc 2432928, .ofNat 8948394, .negSucc 12989908, .ofNat 13567432, .negSucc 11307458, .ofNat 7786263, .negSucc 4488216, .ofNat 2171982, .negSucc 879150, .ofNat 294836, .negSucc 80630, .ofNat 17546, .negSucc 2924, .ofNat 351, .negSucc 26, .ofNat 1]
noncomputable def poly22_47_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 4, .negSucc 0, .ofNat 5, .negSucc 28, .ofNat 72, .negSucc 97, .ofNat 82, .negSucc 58, .ofNat 47, .negSucc 41, .ofNat 454, .negSucc 2605, .ofNat 8193, .negSucc 17675, .ofNat 29559, .negSucc 41865, .ofNat 53645, .negSucc 63539, .ofNat 66954, .negSucc 55756, .ofNat 18758, .ofNat 65230, .negSucc 244504, .ofNat 607348, .negSucc 1263564, .ofNat 2279655, .negSucc 3590769, .ofNat 4947961, .negSucc 5956746, .ofNat 6218889, .negSucc 5527328, .ofNat 4011678, .negSucc 2124694, .ofNat 439622, .ofNat 631028, .negSucc 1006180, .ofNat 890560, .negSucc 582658, .ofNat 300012, .negSucc 123461, .ofNat 40434, .negSucc 10347, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly22_47_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 18, .ofNat 29, .negSucc 20, .ofNat 12, .negSucc 25, .ofNat 47, .negSucc 116, .ofNat 525, .negSucc 1732, .ofNat 3942, .negSucc 6810, .ofNat 9856, .negSucc 12970, .ofNat 15963, .negSucc 17545, .ofNat 15437, .negSucc 7203, .negSucc 11088, .ofNat 50028, .negSucc 131843, .ofNat 286593, .negSucc 534224, .ofNat 860625, .negSucc 1207254, .ofNat 1487652, .negSucc 1622871, .ofNat 1574318, .negSucc 1357892, .ofNat 1036184, .negSucc 693157, .ofNat 401508, .negSucc 198397, .ofNat 82158, .negSucc 27895, .ofNat 7547, .negSucc 1561, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 7, .negSucc 11, .negSucc 1, .ofNat 86, .negSucc 230, .ofNat 336, .negSucc 350, .ofNat 384, .negSucc 547, .ofNat 802, .negSucc 1087, .ofNat 1475, .negSucc 2011, .ofNat 2617, .negSucc 3263, .ofNat 4140, .negSucc 5590, .ofNat 8668, .negSucc 17417, .ofNat 41471, .negSucc 93599, .ofNat 179710, .negSucc 289948, .ofNat 404136, .negSucc 509195, .ofNat 606969, .negSucc 698410, .ofNat 762230, .negSucc 759558, .ofNat 666978, .negSucc 503403, .ofNat 321100, .negSucc 170753, .ofNat 74634, .negSucc 26334, .ofNat 7315, .negSucc 1539, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 15, .ofNat 28, .negSucc 21, .ofNat 15, .negSucc 28, .ofNat 37, .negSucc 5, .ofNat 0, .negSucc 171, .ofNat 605, .negSucc 1147, .ofNat 1489, .negSucc 1461, .ofNat 1196, .negSucc 1048, .ofNat 1758, .negSucc 4542, .ofNat 10266, .negSucc 18089, .ofNat 25556, .negSucc 30394, .ofNat 31580, .negSucc 28903, .ofNat 26258, .negSucc 42601, .ofNat 119867, .negSucc 305693, .ofNat 607257, .negSucc 952850, .ofNat 1210604, .negSucc 1266805, .ofNat 1102399, .negSucc 800887, .ofNat 485317, .negSucc 243998, .ofNat 100756, .negSucc 33628, .ofNat 8854, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 6, .ofNat 0, .ofNat 6, .negSucc 11, .negSucc 9, .ofNat 44, .negSucc 26, .negSucc 112, .ofNat 435, .negSucc 1027, .ofNat 2013, .negSucc 3290, .ofNat 4273, .negSucc 4127, .ofNat 2310, .ofNat 1702, .negSucc 10022, .ofNat 28329, .negSucc 65693, .ofNat 130716, .negSucc 227063, .ofNat 355245, .negSucc 521413, .ofNat 740823, .negSucc 1021156, .ofNat 1331576, .negSucc 1588989, .ofNat 1689460, .negSucc 1572193, .ofNat 1265380, .negSucc 872613, .ofNat 510854, .negSucc 251161, .ofNat 102278, .negSucc 33858, .ofNat 8876, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 4, .ofNat 4, .negSucc 0, .ofNat 4, .negSucc 15, .negSucc 5, .ofNat 187, .negSucc 618, .ofNat 1134, .negSucc 1276, .ofNat 561, .ofNat 1405, .negSucc 5106, .ofNat 11115, .negSucc 19526, .ofNat 29652, .negSucc 40701, .ofNat 52222, .negSucc 62324, .ofNat 64724, .negSucc 46563, .negSucc 16155, .ofNat 171217, .negSucc 503600, .ofNat 1120961, .negSucc 2083537, .ofNat 3299751, .negSucc 4475809, .ofNat 5208850, .negSucc 5203358, .ofNat 4458216, .negSucc 3268912, .ofNat 2042993, .negSucc 1081575, .ofNat 480700, .negSucc 177099, .ofNat 53130, .negSucc 12649, .ofNat 2300, .negSucc 299, .ofNat 25, .negSucc 0]
noncomputable def poly22_47_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 1, .ofNat 2, .negSucc 4, .negSucc 2, .ofNat 36, .negSucc 126, .ofNat 345, .negSucc 653, .ofNat 737, .negSucc 203, .negSucc 884, .ofNat 1909, .negSucc 2281, .ofNat 2071, .negSucc 2020, .ofNat 3160, .negSucc 6243, .ofNat 11162, .negSucc 16812, .ofNat 21407, .negSucc 21198, .ofNat 6162, .ofNat 42183, .negSucc 137615, .ofNat 254643, .negSucc 297095, .ofNat 120459, .ofNat 370429, .negSucc 1108926, .ofNat 1849907, .negSucc 2296308, .ofNat 2283150, .negSucc 1870189, .ofNat 1276155, .negSucc 726996, .ofNat 344373, .negSucc 134344, .ofNat 42481, .negSucc 10624, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly22_47_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 5, .ofNat 12, .negSucc 18, .ofNat 10, .ofNat 87, .negSucc 303, .ofNat 489, .negSucc 400, .ofNat 19, .ofNat 364, .negSucc 401, .negSucc 89, .ofNat 1150, .negSucc 2645, .ofNat 4259, .negSucc 5766, .ofNat 7382, .negSucc 9727, .ofNat 14236, .negSucc 25831, .ofNat 57096, .negSucc 125984, .ofNat 238121, .negSucc 361396, .ofNat 422594, .negSucc 348404, .ofNat 128431, .ofNat 158456, .negSucc 388856, .ofNat 476935, .negSucc 422960, .ofNat 293454, .negSucc 163229, .ofNat 73073, .negSucc 26102, .ofNat 7293, .negSucc 1538, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 23, .ofNat 48, .negSucc 50, .ofNat 46, .negSucc 115, .ofNat 359, .negSucc 879, .ofNat 1938, .negSucc 4009, .ofNat 7475, .negSucc 12165, .ofNat 17508, .negSucc 23196, .ofNat 29048, .negSucc 33530, .ofNat 32986, .negSucc 22663, .negSucc 3630, .ofNat 59324, .negSucc 172785, .ofNat 383248, .negSucc 712555, .ofNat 1123359, .negSucc 1502952, .ofNat 1707173, .negSucc 1646687, .ofNat 1347692, .negSucc 933486, .ofNat 544579, .negSucc 265505, .ofNat 106932, .negSucc 34978, .ofNat 9065, .negSucc 1791, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 6, .ofNat 9, .negSucc 5, .ofNat 18, .negSucc 97, .ofNat 296, .negSucc 522, .ofNat 490, .ofNat 1, .negSucc 610, .ofNat 425, .ofNat 1685, .negSucc 6881, .ofNat 16336, .negSucc 30663, .ofNat 49182, .negSucc 70376, .ofNat 93178, .negSucc 116339, .ofNat 136135, .negSucc 146476, .ofNat 138670, .negSucc 84117, .negSucc 109890, .ofNat 636828, .negSucc 1740662, .ofNat 3533791, .negSucc 5776836, .ofNat 7835162, .negSucc 8948372, .ofNat 8673841, .negSucc 7162201, .ofNat 5040415, .negSucc 3016306, .ofNat 1527087, .negSucc 648713, .ofNat 228437, .negSucc 65525, .ofNat 14927, .negSucc 2598, .ofNat 325, .negSucc 25, .ofNat 1]
noncomputable def poly22_47_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 3, .ofNat 1, .negSucc 7, .ofNat 15, .negSucc 38, .ofNat 123, .negSucc 243, .ofNat 297, .negSucc 360, .ofNat 859, .negSucc 2093, .ofNat 3635, .negSucc 4560, .ofNat 4467, .negSucc 4113, .ofNat 5184, .negSucc 9426, .ofNat 17660, .negSucc 29767, .ofNat 47306, .negSucc 77794, .ofNat 135623, .negSucc 235469, .ofNat 385128, .negSucc 595474, .ofNat 912097, .negSucc 1431942, .ofNat 2248694, .negSucc 3328853, .ofNat 4422670, .negSucc 5133949, .ofNat 5144386, .negSucc 4424830, .ofNat 3254607, .negSucc 2038340, .ofNat 1080456, .negSucc 480510, .ofNat 177080, .negSucc 53128, .ofNat 12650, .negSucc 2299, .ofNat 300, .negSucc 24, .ofNat 1]
noncomputable def poly22_47_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 4, .ofNat 18, .negSucc 30, .ofNat 28, .ofNat 90, .negSucc 468, .ofNat 1079, .negSucc 1605, .ofNat 1716, .negSucc 1406, .ofNat 1034, .negSucc 1100, .ofNat 2081, .negSucc 4165, .ofNat 7019, .negSucc 10047, .ofNat 13152, .negSucc 17132, .ofNat 24218, .negSucc 41860, .ofNat 92014, .negSucc 218269, .ofNat 472368, .negSucc 871008, .ofNat 1348918, .negSucc 1758732, .ofNat 1940672, .negSucc 1819472, .ofNat 1451411, .negSucc 983705, .ofNat 563940, .negSucc 271318, .ofNat 108243, .negSucc 35187, .ofNat 9086, .negSucc 1792, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 13, .negSucc 22, .ofNat 41, .negSucc 56, .ofNat 67, .negSucc 142, .ofNat 469, .negSucc 1294, .ofNat 3035, .negSucc 6768, .ofNat 14520, .negSucc 28046, .ofNat 46991, .negSucc 69986, .ofNat 99815, .negSucc 146878, .ofNat 224572, .negSucc 339542, .ofNat 487424, .negSucc 656897, .ofNat 831059, .negSucc 979118, .ofNat 1053336, .negSucc 1010327, .ofNat 846125, .negSucc 608837, .ofNat 371639, .negSucc 190151, .ofNat 80449, .negSucc 27645, .ofNat 7524, .negSucc 1560, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .ofNat 3, .negSucc 30, .ofNat 75, .negSucc 97, .ofNat 80, .negSucc 72, .ofNat 124, .negSucc 155, .ofNat 82, .negSucc 45, .ofNat 458, .negSucc 1988, .ofNat 5904, .negSucc 14163, .ofNat 27955, .negSucc 44994, .ofNat 58755, .negSucc 61509, .ofNat 47654, .negSucc 10993, .negSucc 66399, .ofNat 228943, .negSucc 553195, .ofNat 1129523, .negSucc 2023237, .ofNat 3252576, .negSucc 4814879, .ofNat 6706214, .negSucc 8806404, .ofNat 10617357, .negSucc 11127916, .ofNat 9182416, .negSucc 4337585, .negSucc 2432928, .ofNat 8948394, .negSucc 12989908, .ofNat 13567432, .negSucc 11307458, .ofNat 7786263, .negSucc 4488216, .ofNat 2171982, .negSucc 879150, .ofNat 294836, .negSucc 80630, .ofNat 17546, .negSucc 2924, .ofNat 351, .negSucc 26, .ofNat 1]
noncomputable def poly22_47_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 4, .negSucc 0, .ofNat 5, .negSucc 28, .ofNat 72, .negSucc 97, .ofNat 82, .negSucc 58, .ofNat 47, .negSucc 41, .ofNat 454, .negSucc 2605, .ofNat 8193, .negSucc 17675, .ofNat 29559, .negSucc 41865, .ofNat 53645, .negSucc 63539, .ofNat 66954, .negSucc 55756, .ofNat 18758, .ofNat 65230, .negSucc 244504, .ofNat 607348, .negSucc 1263564, .ofNat 2279655, .negSucc 3590769, .ofNat 4947961, .negSucc 5956746, .ofNat 6218889, .negSucc 5527328, .ofNat 4011678, .negSucc 2124694, .ofNat 439622, .ofNat 631028, .negSucc 1006180, .ofNat 890560, .negSucc 582658, .ofNat 300012, .negSucc 123461, .ofNat 40434, .negSucc 10347, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly22_47_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 5, .negSucc 4, .ofNat 8, .negSucc 14, .ofNat 26, .negSucc 29, .ofNat 24, .negSucc 40, .ofNat 142, .negSucc 436, .ofNat 1302, .negSucc 3714, .ofNat 9005, .negSucc 17628, .ofNat 28521, .negSucc 41095, .ofNat 58605, .negSucc 88251, .ofNat 136317, .negSucc 203202, .ofNat 283967, .negSucc 371137, .ofNat 450835, .negSucc 493094, .ofNat 451979, .negSucc 286857, .negSucc 5659, .ofNat 373236, .negSucc 718960, .ofNat 940385, .negSucc 977889, .ofNat 843962, .negSucc 612349, .ofNat 373823, .negSucc 190871, .ofNat 80597, .negSucc 27663, .ofNat 7525, .negSucc 1560, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 18, .ofNat 29, .negSucc 20, .ofNat 12, .negSucc 25, .ofNat 47, .negSucc 116, .ofNat 525, .negSucc 1732, .ofNat 3942, .negSucc 6810, .ofNat 9856, .negSucc 12970, .ofNat 15963, .negSucc 17545, .ofNat 15437, .negSucc 7203, .negSucc 11088, .ofNat 50028, .negSucc 131843, .ofNat 286593, .negSucc 534224, .ofNat 860625, .negSucc 1207254, .ofNat 1487652, .negSucc 1622871, .ofNat 1574318, .negSucc 1357892, .ofNat 1036184, .negSucc 693157, .ofNat 401508, .negSucc 198397, .ofNat 82158, .negSucc 27895, .ofNat 7547, .negSucc 1561, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 4, .negSucc 14, .ofNat 61, .negSucc 93, .ofNat 87, .negSucc 80, .ofNat 108, .negSucc 81, .negSucc 119, .ofNat 472, .negSucc 768, .ofNat 778, .negSucc 409, .negSucc 235, .ofNat 983, .negSucc 1807, .ofNat 3471, .negSucc 8509, .ofNat 20952, .negSucc 43136, .ofNat 71953, .negSucc 99065, .ofNat 114086, .negSucc 102493, .ofNat 36182, .ofNat 127691, .negSucc 419914, .ofNat 813315, .negSucc 1201882, .ofNat 1442347, .negSucc 1439268, .ofNat 1206081, .negSucc 851104, .ofNat 504678, .negSucc 249811, .ofNat 102067, .negSucc 33837, .ofNat 8875, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 7, .negSucc 11, .negSucc 1, .ofNat 86, .negSucc 230, .ofNat 336, .negSucc 350, .ofNat 384, .negSucc 547, .ofNat 802, .negSucc 1087, .ofNat 1475, .negSucc 2011, .ofNat 2617, .negSucc 3263, .ofNat 4140, .negSucc 5590, .ofNat 8668, .negSucc 17417, .ofNat 41471, .negSucc 93599, .ofNat 179710, .negSucc 289948, .ofNat 404136, .negSucc 509195, .ofNat 606969, .negSucc 698410, .ofNat 762230, .negSucc 759558, .ofNat 666978, .negSucc 503403, .ofNat 321100, .negSucc 170753, .ofNat 74634, .negSucc 26334, .ofNat 7315, .negSucc 1539, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 5, .negSucc 25, .ofNat 49, .negSucc 48, .ofNat 31, .negSucc 41, .ofNat 82, .negSucc 72, .negSucc 3, .ofNat 28, .ofNat 200, .negSucc 1072, .ofNat 3535, .negSucc 8876, .ofNat 17278, .negSucc 26303, .ofNat 31610, .negSucc 29529, .ofNat 18010, .ofNat 7038, .negSucc 59364, .ofNat 169601, .negSucc 383848, .ofNat 747467, .negSucc 1284856, .ofNat 2002908, .negSucc 2920233, .ofNat 4057471, .negSucc 5313860, .ofNat 6291230, .negSucc 6300522, .ofNat 4731391, .negSucc 1604918, .negSucc 2188349, .ofNat 5296208, .negSucc 6705966, .ofNat 6296538, .negSucc 4739429, .ofNat 2938571, .negSucc 1514456, .ofNat 648439, .negSucc 228918, .ofNat 65663, .negSucc 14944, .ofNat 2600, .negSucc 324, .ofNat 26, .negSucc 0]
noncomputable def poly22_47_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 23, .ofNat 48, .negSucc 49, .ofNat 33, .negSucc 38, .ofNat 86, .negSucc 241, .ofNat 928, .negSucc 2973, .ofNat 6971, .negSucc 12504, .ofNat 18467, .negSucc 24239, .ofNat 29775, .negSucc 33878, .ofNat 33097, .negSucc 22662, .negSucc 3881, .ofNat 61094, .negSucc 181617, .ofNat 416644, .negSucc 811731, .ofNat 1359661, .negSucc 1959617, .ofNat 2423416, .negSucc 2545596, .ofNat 2209456, .negSucc 1468374, .ofNat 544579, .ofNat 269382, .negSucc 754831, .ofNat 863930, .negSucc 707177, .ofNat 454873, .negSucc 236047, .ofNat 99153, .negSucc 33394, .ofNat 8832, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 9, .ofNat 16, .negSucc 13, .ofNat 11, .negSucc 42, .ofNat 177, .negSucc 545, .ofNat 1472, .negSucc 3538, .ofNat 7218, .negSucc 12210, .ofNat 17723, .negSucc 24213, .ofNat 34761, .negSucc 53604, .ofNat 82734, .negSucc 120471, .ofNat 163518, .negSucc 207873, .ofNat 244754, .negSucc 257426, .ofNat 229741, .negSucc 165378, .ofNat 100452, .negSucc 91238, .ofNat 177534, .negSucc 345916, .ofNat 525691, .negSucc 629070, .ofNat 608077, .negSucc 481935, .ofNat 314926, .negSucc 169403, .ofNat 74423, .negSucc 26313, .ofNat 7314, .negSucc 1539, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s45 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 1, .negSucc 15, .ofNat 28, .negSucc 21, .ofNat 15, .negSucc 28, .ofNat 37, .negSucc 5, .ofNat 0, .negSucc 171, .ofNat 605, .negSucc 1147, .ofNat 1489, .negSucc 1461, .ofNat 1196, .negSucc 1048, .ofNat 1758, .negSucc 4542, .ofNat 10266, .negSucc 18089, .ofNat 25556, .negSucc 30394, .ofNat 31580, .negSucc 28903, .ofNat 26258, .negSucc 42601, .ofNat 119867, .negSucc 305693, .ofNat 607257, .negSucc 952850, .ofNat 1210604, .negSucc 1266805, .ofNat 1102399, .negSucc 800887, .ofNat 485317, .negSucc 243998, .ofNat 100756, .negSucc 33628, .ofNat 8854, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s46 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 3, .ofNat 1, .ofNat 7, .negSucc 6, .ofNat 1, .negSucc 26, .ofNat 103, .negSucc 132, .negSucc 202, .ofNat 1551, .negSucc 4855, .ofNat 10824, .negSucc 18733, .ofNat 25666, .negSucc 27795, .ofNat 23531, .negSucc 15212, .ofNat 6291, .ofNat 3564, .negSucc 18223, .ofNat 37456, .negSucc 48755, .ofNat 23097, .ofNat 96888, .negSucc 439923, .ofNat 1292892, .negSucc 3193210, .ofNat 6906981, .negSucc 13151208, .ofNat 22087993, .negSucc 32933420, .ofNat 44138324, .negSucc 54193945, .ofNat 62436564, .negSucc 69035092, .ofNat 74071406, .negSucc 76634772, .ofNat 74994409, .negSucc 67885504, .ofNat 55792431, .negSucc 41070613, .ofNat 26813588, .negSucc 15399791, .ofNat 7718302, .negSucc 3344832, .ofNat 1239040, .negSucc 386518, .ofNat 99529, .negSucc 20576, .ofNat 3280, .negSucc 377, .ofNat 28, .negSucc 0]
noncomputable def poly22_47_s47 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 4, .ofNat 1, .ofNat 0, .ofNat 7, .negSucc 6, .negSucc 4, .ofNat 7, .ofNat 32, .negSucc 143, .ofNat 358, .negSucc 714, .ofNat 1210, .negSucc 1650, .ofNat 1758, .negSucc 1563, .ofNat 1532, .negSucc 2058, .ofNat 2975, .negSucc 3748, .ofNat 4103, .negSucc 4052, .ofNat 3463, .negSucc 3086, .ofNat 8719, .negSucc 36611, .ofNat 115405, .negSucc 280362, .ofNat 557789, .negSucc 940505, .ofNat 1364830, .negSucc 1712645, .ofNat 1857201, .negSucc 1735018, .ofNat 1390175, .negSucc 949941, .ofNat 549594, .negSucc 266664, .ofNat 107123, .negSucc 34998, .ofNat 9066, .negSucc 1791, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s48 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 6, .ofNat 0, .ofNat 6, .negSucc 11, .negSucc 9, .ofNat 44, .negSucc 26, .negSucc 112, .ofNat 435, .negSucc 1027, .ofNat 2013, .negSucc 3290, .ofNat 4273, .negSucc 4127, .ofNat 2310, .ofNat 1702, .negSucc 10022, .ofNat 28329, .negSucc 65693, .ofNat 130716, .negSucc 227063, .ofNat 355245, .negSucc 521413, .ofNat 740823, .negSucc 1021156, .ofNat 1331576, .negSucc 1588989, .ofNat 1689460, .negSucc 1572193, .ofNat 1265380, .negSucc 872613, .ofNat 510854, .negSucc 251161, .ofNat 102278, .negSucc 33858, .ofNat 8876, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s49 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 6, .negSucc 13, .ofNat 15, .negSucc 4, .ofNat 6, .negSucc 24, .ofNat 26, .ofNat 4, .negSucc 19, .negSucc 42, .ofNat 303, .negSucc 1073, .ofNat 2802, .negSucc 5506, .ofNat 8262, .negSucc 9624, .ofNat 8724, .negSucc 5551, .negSucc 236, .ofNat 11518, .negSucc 35933, .ofNat 86187, .negSucc 175491, .ofNat 309765, .negSucc 485994, .ofNat 701188, .negSucc 952398, .ofNat 1199772, .negSucc 1310673, .ofNat 1068765, .negSucc 311923, .negSucc 876627, .ofNat 2116581, .negSucc 2925505, .ofNat 3026335, .negSucc 2504960, .ofNat 1699585, .negSucc 952886, .ofNat 441121, .negSucc 167342, .ofNat 51272, .negSucc 12392, .ofNat 2277, .negSucc 298, .ofNat 25, .negSucc 0]
noncomputable def poly22_47_s50 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 13, .ofNat 15, .negSucc 5, .ofNat 6, .negSucc 18, .ofNat 15, .negSucc 23, .ofNat 215, .negSucc 801, .ofNat 1844, .negSucc 3214, .ofNat 4841, .negSucc 6716, .ofNat 8405, .negSucc 8770, .ofNat 6552, .negSucc 629, .negSucc 11721, .ofNat 38329, .negSucc 93768, .ofNat 194617, .negSucc 348693, .ofNat 547120, .negSucc 768396, .ofNat 990746, .negSucc 1197052, .ofNat 1364999, .negSucc 1456729, .ofNat 1428952, .negSucc 1262929, .ofNat 988076, .negSucc 674157, .ofNat 395734, .negSucc 197088, .ofNat 81949, .negSucc 27874, .ofNat 7546, .negSucc 1561, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s51 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 4, .ofNat 4, .negSucc 0, .ofNat 4, .negSucc 15, .negSucc 5, .ofNat 187, .negSucc 618, .ofNat 1134, .negSucc 1276, .ofNat 561, .ofNat 1405, .negSucc 5106, .ofNat 11115, .negSucc 19526, .ofNat 29652, .negSucc 40701, .ofNat 52222, .negSucc 62324, .ofNat 64724, .negSucc 46563, .negSucc 16155, .ofNat 171217, .negSucc 503600, .ofNat 1120961, .negSucc 2083537, .ofNat 3299751, .negSucc 4475809, .ofNat 5208850, .negSucc 5203358, .ofNat 4458216, .negSucc 3268912, .ofNat 2042993, .negSucc 1081575, .ofNat 480700, .negSucc 177099, .ofNat 53130, .negSucc 12649, .ofNat 2300, .negSucc 299, .ofNat 25, .negSucc 0]
noncomputable def poly22_47_s52 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 1, .ofNat 2, .negSucc 4, .negSucc 2, .ofNat 36, .negSucc 126, .ofNat 345, .negSucc 653, .ofNat 737, .negSucc 203, .negSucc 884, .ofNat 1909, .negSucc 2281, .ofNat 2071, .negSucc 2020, .ofNat 3160, .negSucc 6243, .ofNat 11162, .negSucc 16812, .ofNat 21407, .negSucc 21198, .ofNat 6162, .ofNat 42183, .negSucc 137615, .ofNat 254643, .negSucc 297095, .ofNat 120459, .ofNat 370429, .negSucc 1108926, .ofNat 1849907, .negSucc 2296308, .ofNat 2283150, .negSucc 1870189, .ofNat 1276155, .negSucc 726996, .ofNat 344373, .negSucc 134344, .ofNat 42481, .negSucc 10624, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly22_47_s53 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 5, .ofNat 12, .negSucc 18, .ofNat 10, .ofNat 87, .negSucc 303, .ofNat 489, .negSucc 400, .ofNat 19, .ofNat 364, .negSucc 401, .negSucc 89, .ofNat 1150, .negSucc 2645, .ofNat 4259, .negSucc 5766, .ofNat 7382, .negSucc 9727, .ofNat 14236, .negSucc 25831, .ofNat 57096, .negSucc 125984, .ofNat 238121, .negSucc 361396, .ofNat 422594, .negSucc 348404, .ofNat 128431, .ofNat 158456, .negSucc 388856, .ofNat 476935, .negSucc 422960, .ofNat 293454, .negSucc 163229, .ofNat 73073, .negSucc 26102, .ofNat 7293, .negSucc 1538, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s54 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .negSucc 4, .ofNat 4, .negSucc 0, .ofNat 5, .negSucc 29, .ofNat 85, .negSucc 176, .ofNat 383, .negSucc 877, .ofNat 1771, .negSucc 2990, .ofNat 4618, .negSucc 7360, .ofNat 12326, .negSucc 20010, .ofNat 29788, .negSucc 40726, .ofNat 52248, .negSucc 62601, .ofNat 66771, .negSucc 57442, .ofNat 28119, .ofNat 27766, .negSucc 123847, .ofNat 284543, .negSucc 530876, .ofNat 848181, .negSucc 1162475, .ofNat 1360628, .negSucc 1355136, .ofNat 1144882, .negSucc 817342, .ofNat 490332, .negSucc 245157, .ofNat 100947, .negSucc 33648, .ofNat 8855, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s55 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 1, .ofNat 1, .negSucc 2, .ofNat 5, .negSucc 10, .ofNat 29, .negSucc 92, .ofNat 310, .negSucc 831, .ofNat 1690, .negSucc 2570, .ofNat 2813, .negSucc 1901, .ofNat 229, .ofNat 666, .ofNat 1374, .negSucc 8588, .ofNat 23221, .negSucc 47022, .ofNat 80100, .negSucc 121351, .ofNat 172641, .negSucc 244706, .ofNat 360737, .negSucc 554102, .ofNat 850074, .negSucc 1210521, .ofNat 1438063, .negSucc 1102778, .negSucc 378766, .ofNat 3424956, .negSucc 7846791, .ofNat 12624265, .negSucc 16218607, .ofNat 17350723, .negSucc 15727780, .ofNat 12167428, .negSucc 8047635, .ofNat 4541601, .negSucc 2175546, .ofNat 877128, .negSucc 293961, .ofNat 80453, .negSucc 17525, .ofNat 2924, .negSucc 350, .ofNat 27, .negSucc 0]
noncomputable def poly22_47_s56 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 1, .ofNat 1, .negSucc 1, .negSucc 0, .ofNat 4, .ofNat 11, .negSucc 86, .ofNat 309, .negSucc 769, .ofNat 1458, .negSucc 2118, .ofNat 2341, .negSucc 2070, .ofNat 2061, .negSucc 3322, .ofNat 5843, .negSucc 8217, .ofNat 9031, .negSucc 8603, .ofNat 9552, .negSucc 16403, .ofNat 36173, .negSucc 82616, .ofNat 185336, .negSucc 396591, .ofNat 778345, .negSucc 1358826, .ofNat 2084434, .negSucc 2830100, .ofNat 3506296, .negSucc 4193537, .ofNat 5144473, .negSucc 6565281, .ofNat 8316451, .negSucc 9828110, .ofNat 10386598, .negSucc 9604405, .ofNat 7688524, .negSucc 5294740, .ofNat 3119051, .negSucc 1560989, .ofNat 657592, .negSucc 230208, .ofNat 65779, .negSucc 14949, .ofNat 2600, .negSucc 324, .ofNat 26, .negSucc 0]
noncomputable def poly22_47_s57 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 23, .ofNat 48, .negSucc 50, .ofNat 46, .negSucc 115, .ofNat 359, .negSucc 879, .ofNat 1938, .negSucc 4009, .ofNat 7475, .negSucc 12165, .ofNat 17508, .negSucc 23196, .ofNat 29048, .negSucc 33530, .ofNat 32986, .negSucc 22663, .negSucc 3630, .ofNat 59324, .negSucc 172785, .ofNat 383248, .negSucc 712555, .ofNat 1123359, .negSucc 1502952, .ofNat 1707173, .negSucc 1646687, .ofNat 1347692, .negSucc 933486, .ofNat 544579, .negSucc 265505, .ofNat 106932, .negSucc 34978, .ofNat 9065, .negSucc 1791, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s58 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 16, .ofNat 44, .negSucc 49, .ofNat 37, .negSucc 43, .ofNat 65, .negSucc 29, .negSucc 71, .ofNat 114, .ofNat 61, .negSucc 456, .ofNat 885, .negSucc 1150, .ofNat 1245, .negSucc 1403, .ofNat 2437, .negSucc 6186, .ofNat 14787, .negSucc 28352, .ofNat 43623, .negSucc 55696, .ofNat 60182, .negSucc 51397, .ofNat 19973, .ofNat 39402, .negSucc 109021, .ofNat 139366, .negSucc 74782, .negSucc 96271, .ofNat 313957, .negSucc 478685, .ofNat 519707, .negSucc 439450, .ofNat 298471, .negSucc 164388, .ofNat 73264, .negSucc 26122, .ofNat 7294, .negSucc 1538, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s59 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 6, .ofNat 9, .negSucc 5, .ofNat 18, .negSucc 97, .ofNat 296, .negSucc 522, .ofNat 490, .ofNat 1, .negSucc 610, .ofNat 425, .ofNat 1685, .negSucc 6881, .ofNat 16336, .negSucc 30663, .ofNat 49182, .negSucc 70376, .ofNat 93178, .negSucc 116339, .ofNat 136135, .negSucc 146476, .ofNat 138670, .negSucc 84117, .negSucc 109890, .ofNat 636828, .negSucc 1740662, .ofNat 3533791, .negSucc 5776836, .ofNat 7835162, .negSucc 8948372, .ofNat 8673841, .negSucc 7162201, .ofNat 5040415, .negSucc 3016306, .ofNat 1527087, .negSucc 648713, .ofNat 228437, .negSucc 65525, .ofNat 14927, .negSucc 2598, .ofNat 325, .negSucc 25, .ofNat 1]
noncomputable def poly22_47_s60 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 3, .ofNat 1, .negSucc 7, .ofNat 15, .negSucc 38, .ofNat 123, .negSucc 243, .ofNat 297, .negSucc 360, .ofNat 859, .negSucc 2093, .ofNat 3635, .negSucc 4560, .ofNat 4467, .negSucc 4113, .ofNat 5184, .negSucc 9426, .ofNat 17660, .negSucc 29767, .ofNat 47306, .negSucc 77794, .ofNat 135623, .negSucc 235469, .ofNat 385128, .negSucc 595474, .ofNat 912097, .negSucc 1431942, .ofNat 2248694, .negSucc 3328853, .ofNat 4422670, .negSucc 5133949, .ofNat 5144386, .negSucc 4424830, .ofNat 3254607, .negSucc 2038340, .ofNat 1080456, .negSucc 480510, .ofNat 177080, .negSucc 53128, .ofNat 12650, .negSucc 2299, .ofNat 300, .negSucc 24, .ofNat 1]
noncomputable def poly22_47_s61 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 4, .ofNat 18, .negSucc 30, .ofNat 28, .ofNat 90, .negSucc 468, .ofNat 1079, .negSucc 1605, .ofNat 1716, .negSucc 1406, .ofNat 1034, .negSucc 1100, .ofNat 2081, .negSucc 4165, .ofNat 7019, .negSucc 10047, .ofNat 13152, .negSucc 17132, .ofNat 24218, .negSucc 41860, .ofNat 92014, .negSucc 218269, .ofNat 472368, .negSucc 871008, .ofNat 1348918, .negSucc 1758732, .ofNat 1940672, .negSucc 1819472, .ofNat 1451411, .negSucc 983705, .ofNat 563940, .negSucc 271318, .ofNat 108243, .negSucc 35187, .ofNat 9086, .negSucc 1792, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s62 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 1, .ofNat 2, .negSucc 4, .negSucc 1, .ofNat 23, .negSucc 49, .ofNat 72, .negSucc 15, .negSucc 272, .ofNat 832, .negSucc 1388, .ofNat 1570, .negSucc 1322, .ofNat 1028, .negSucc 1293, .ofNat 2812, .negSucc 6132, .ofNat 11163, .negSucc 17063, .ofNat 23177, .negSucc 30030, .ofNat 39558, .negSucc 56992, .ofNat 98686, .negSucc 202021, .ofNat 419147, .negSucc 778449, .ofNat 1232193, .negSucc 1643814, .ofNat 1849907, .negSucc 1761420, .ofNat 1421386, .negSucc 971280, .ofNat 559912, .negSucc 270331, .ofNat 108071, .negSucc 35168, .ofNat 9085, .negSucc 1792, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s63 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 13, .negSucc 22, .ofNat 41, .negSucc 56, .ofNat 67, .negSucc 142, .ofNat 469, .negSucc 1294, .ofNat 3035, .negSucc 6768, .ofNat 14520, .negSucc 28046, .ofNat 46991, .negSucc 69986, .ofNat 99815, .negSucc 146878, .ofNat 224572, .negSucc 339542, .ofNat 487424, .negSucc 656897, .ofNat 831059, .negSucc 979118, .ofNat 1053336, .negSucc 1010327, .ofNat 846125, .negSucc 608837, .ofNat 371639, .negSucc 190151, .ofNat 80449, .negSucc 27645, .ofNat 7524, .negSucc 1560, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s64 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 7, .negSucc 9, .ofNat 76, .negSucc 154, .ofNat 181, .negSucc 168, .ofNat 202, .negSucc 267, .ofNat 248, .negSucc 123, .ofNat 55, .negSucc 204, .ofNat 612, .negSucc 1238, .ofNat 2060, .negSucc 3160, .ofNat 5393, .negSucc 12002, .ofNat 29465, .negSucc 64111, .ofNat 115344, .negSucc 172811, .ofNat 222238, .negSucc 251768, .ofNat 246938, .negSucc 179981, .ofNat 17321, .ofNat 245496, .negSucc 551361, .ofNat 794732, .negSucc 882891, .ofNat 795852, .negSucc 593349, .ofNat 368049, .negSucc 189562, .ofNat 80388, .negSucc 27642, .ofNat 7524, .negSucc 1560, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s65 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .ofNat 3, .negSucc 30, .ofNat 75, .negSucc 97, .ofNat 80, .negSucc 72, .ofNat 124, .negSucc 155, .ofNat 82, .negSucc 45, .ofNat 458, .negSucc 1988, .ofNat 5904, .negSucc 14163, .ofNat 27955, .negSucc 44994, .ofNat 58755, .negSucc 61509, .ofNat 47654, .negSucc 10993, .negSucc 66399, .ofNat 228943, .negSucc 553195, .ofNat 1129523, .negSucc 2023237, .ofNat 3252576, .negSucc 4814879, .ofNat 6706214, .negSucc 8806404, .ofNat 10617357, .negSucc 11127916, .ofNat 9182416, .negSucc 4337585, .negSucc 2432928, .ofNat 8948394, .negSucc 12989908, .ofNat 13567432, .negSucc 11307458, .ofNat 7786263, .negSucc 4488216, .ofNat 2171982, .negSucc 879150, .ofNat 294836, .negSucc 80630, .ofNat 17546, .negSucc 2924, .ofNat 351, .negSucc 26, .ofNat 1]
noncomputable def poly22_47_s66 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 4, .negSucc 0, .ofNat 5, .negSucc 28, .ofNat 72, .negSucc 97, .ofNat 82, .negSucc 58, .ofNat 47, .negSucc 41, .ofNat 454, .negSucc 2605, .ofNat 8193, .negSucc 17675, .ofNat 29559, .negSucc 41865, .ofNat 53645, .negSucc 63539, .ofNat 66954, .negSucc 55756, .ofNat 18758, .ofNat 65230, .negSucc 244504, .ofNat 607348, .negSucc 1263564, .ofNat 2279655, .negSucc 3590769, .ofNat 4947961, .negSucc 5956746, .ofNat 6218889, .negSucc 5527328, .ofNat 4011678, .negSucc 2124694, .ofNat 439622, .ofNat 631028, .negSucc 1006180, .ofNat 890560, .negSucc 582658, .ofNat 300012, .negSucc 123461, .ofNat 40434, .negSucc 10347, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly22_47_s67 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 5, .negSucc 4, .ofNat 8, .negSucc 14, .ofNat 26, .negSucc 29, .ofNat 24, .negSucc 40, .ofNat 142, .negSucc 436, .ofNat 1302, .negSucc 3714, .ofNat 9005, .negSucc 17628, .ofNat 28521, .negSucc 41095, .ofNat 58605, .negSucc 88251, .ofNat 136317, .negSucc 203202, .ofNat 283967, .negSucc 371137, .ofNat 450835, .negSucc 493094, .ofNat 451979, .negSucc 286857, .negSucc 5659, .ofNat 373236, .negSucc 718960, .ofNat 940385, .negSucc 977889, .ofNat 843962, .negSucc 612349, .ofNat 373823, .negSucc 190871, .ofNat 80597, .negSucc 27663, .ofNat 7525, .negSucc 1560, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s68 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 8, .ofNat 6, .negSucc 0, .ofNat 7, .negSucc 13, .ofNat 2, .ofNat 12, .ofNat 24, .negSucc 162, .ofNat 424, .negSucc 786, .ofNat 1209, .negSucc 1564, .ofNat 1657, .negSucc 1521, .ofNat 1683, .negSucc 2749, .ofNat 4664, .negSucc 6609, .ofNat 7830, .negSucc 8152, .ofNat 7493, .negSucc 6295, .ofNat 10013, .negSucc 36244, .ofNat 116828, .negSucc 287505, .ofNat 566661, .negSucc 933367, .ofNat 1317602, .negSucc 1613639, .ofNat 1720349, .negSucc 1593495, .ofNat 1275696, .negSucc 876280, .ofNat 511802, .negSucc 251331, .ofNat 102297, .negSucc 33859, .ofNat 8876, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s69 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 6, .negSucc 19, .ofNat 29, .negSucc 19, .ofNat 11, .negSucc 30, .ofNat 51, .negSucc 21, .negSucc 24, .negSucc 9, .ofNat 268, .negSucc 1090, .ofNat 3160, .negSucc 7012, .ofNat 12017, .negSucc 16086, .ofNat 16936, .negSucc 13434, .ofNat 4945, .ofNat 11869, .negSucc 47473, .ofNat 122124, .negSucc 261701, .ofNat 485511, .negSucc 797552, .ofNat 1196269, .negSucc 1688775, .ofNat 2260433, .negSucc 2781936, .ofNat 2944366, .negSucc 2368422, .ofNat 899132, .ofNat 1143711, .negSucc 3043362, .ofNat 4102343, .negSucc 4067459, .ofNat 3216812, .negSucc 2087544, .ofNat 1122517, .negSucc 500201, .ofNat 183426, .negSucc 54578, .ofNat 12877, .negSucc 2321, .ofNat 301, .negSucc 24, .ofNat 1]
noncomputable def poly22_47_s70 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 18, .ofNat 29, .negSucc 20, .ofNat 12, .negSucc 25, .ofNat 47, .negSucc 116, .ofNat 525, .negSucc 1732, .ofNat 3942, .negSucc 6810, .ofNat 9856, .negSucc 12970, .ofNat 15963, .negSucc 17545, .ofNat 15437, .negSucc 7203, .negSucc 11088, .ofNat 50028, .negSucc 131843, .ofNat 286593, .negSucc 534224, .ofNat 860625, .negSucc 1207254, .ofNat 1487652, .negSucc 1622871, .ofNat 1574318, .negSucc 1357892, .ofNat 1036184, .negSucc 693157, .ofNat 401508, .negSucc 198397, .ofNat 82158, .negSucc 27895, .ofNat 7547, .negSucc 1561, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s71 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 3, .negSucc 6, .ofNat 9, .negSucc 4, .ofNat 6, .negSucc 35, .ofNat 128, .negSucc 339, .ofNat 846, .negSucc 1976, .ofNat 3945, .negSucc 6513, .ofNat 9409, .negSucc 13391, .ofNat 20528, .negSucc 32706, .ofNat 49913, .negSucc 70536, .ofNat 92978, .negSucc 114872, .ofNat 129627, .negSucc 126006, .ofNat 94648, .negSucc 35541, .negSucc 43351, .ofNat 136900, .negSucc 250492, .ofNat 391324, .negSucc 546820, .ofNat 673606, .negSucc 717040, .ofNat 650521, .negSucc 498388, .ofNat 319941, .negSucc 170562, .ofNat 74614, .negSucc 26333, .ofNat 7315, .negSucc 1539, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s72 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 3, .ofNat 0, .negSucc 3, .ofNat 8, .negSucc 16, .ofNat 53, .negSucc 199, .ofNat 689, .negSucc 1857, .ofNat 3818, .negSucc 6012, .ofNat 7184, .negSucc 6127, .ofNat 2972, .ofNat 67, .ofNat 822, .negSucc 9984, .ofNat 31813, .negSucc 70266, .ofNat 127377, .negSucc 203244, .ofNat 303079, .negSucc 452536, .ofNat 713706, .negSucc 1186330, .ofNat 1969104, .negSucc 3048329, .ofNat 4112421, .negSucc 4390339, .ofNat 2722736, .ofNat 1954225, .negSucc 9807911, .ofNat 19483323, .negSucc 28277945, .ofNat 33297840, .negSucc 32970241, .ofNat 27860020, .negSucc 20205977, .ofNat 12587444, .negSucc 6716893, .ofNat 3052652, .negSucc 1171088, .ofNat 374415, .negSucc 97978, .ofNat 20450, .negSucc 3274, .ofNat 378, .negSucc 27, .ofNat 1]
noncomputable def poly22_47_s73 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 0, .negSucc 1, .ofNat 3, .ofNat 0, .negSucc 2, .ofNat 1, .ofNat 4, .ofNat 20, .negSucc 175, .ofNat 682, .negSucc 1794, .ofNat 3524, .negSucc 5328, .ofNat 6260, .negSucc 5824, .ofNat 4973, .negSucc 5753, .ofNat 9280, .negSucc 14082, .ofNat 17252, .negSucc 17657, .ofNat 18410, .negSucc 27748, .ofNat 61663, .negSucc 153978, .ofNat 376215, .negSucc 853418, .ofNat 1739864, .negSucc 3124905, .ofNat 4907097, .negSucc 6764032, .ofNat 8335121, .negSucc 9549331, .ofNat 10801847, .negSucc 12697488, .ofNat 15446660, .negSucc 18416052, .ofNat 20322971, .negSucc 20026192, .ofNat 17302016, .negSucc 12985057, .ofNat 8414046, .negSucc 4680063, .ofNat 2218583, .negSucc 887800, .ofNat 295988, .negSucc 80728, .ofNat 17550, .negSucc 2924, .ofNat 351, .negSucc 26, .ofNat 1]
noncomputable def poly22_47_s74 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 4, .negSucc 14, .ofNat 61, .negSucc 93, .ofNat 87, .negSucc 80, .ofNat 108, .negSucc 81, .negSucc 119, .ofNat 472, .negSucc 768, .ofNat 778, .negSucc 409, .negSucc 235, .ofNat 983, .negSucc 1807, .ofNat 3471, .negSucc 8509, .ofNat 20952, .negSucc 43136, .ofNat 71953, .negSucc 99065, .ofNat 114086, .negSucc 102493, .ofNat 36182, .ofNat 127691, .negSucc 419914, .ofNat 813315, .negSucc 1201882, .ofNat 1442347, .negSucc 1439268, .ofNat 1206081, .negSucc 851104, .ofNat 504678, .negSucc 249811, .ofNat 102067, .negSucc 33837, .ofNat 8875, .negSucc 1771, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s75 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .negSucc 1, .ofNat 3, .ofNat 1, .negSucc 6, .ofNat 3, .ofNat 25, .negSucc 73, .ofNat 135, .negSucc 165, .ofNat 29, .ofNat 389, .negSucc 924, .ofNat 1207, .negSucc 1092, .ofNat 938, .negSucc 1480, .ofNat 3736, .negSucc 8830, .ofNat 17274, .negSucc 28223, .ofNat 40218, .negSucc 52953, .ofNat 67796, .negSucc 87464, .ofNat 120490, .negSucc 192445, .ofNat 349678, .negSucc 632669, .ofNat 1022909, .negSucc 1412171, .ofNat 1644224, .negSucc 1612603, .ofNat 1333309, .negSucc 928830, .ofNat 543459, .negSucc 265316, .ofNat 106912, .negSucc 34977, .ofNat 9065, .negSucc 1791, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s76 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 7, .negSucc 11, .negSucc 1, .ofNat 86, .negSucc 230, .ofNat 336, .negSucc 350, .ofNat 384, .negSucc 547, .ofNat 802, .negSucc 1087, .ofNat 1475, .negSucc 2011, .ofNat 2617, .negSucc 3263, .ofNat 4140, .negSucc 5590, .ofNat 8668, .negSucc 17417, .ofNat 41471, .negSucc 93599, .ofNat 179710, .negSucc 289948, .ofNat 404136, .negSucc 509195, .ofNat 606969, .negSucc 698410, .ofNat 762230, .negSucc 759558, .ofNat 666978, .negSucc 503403, .ofNat 321100, .negSucc 170753, .ofNat 74634, .negSucc 26334, .ofNat 7315, .negSucc 1539, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s77 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 3, .negSucc 12, .ofNat 15, .negSucc 6, .ofNat 8, .negSucc 20, .ofNat 16, .ofNat 10, .ofNat 11, .negSucc 173, .ofNat 509, .negSucc 924, .ofNat 1280, .negSucc 1477, .ofNat 1470, .negSucc 1378, .ofNat 1792, .negSucc 3591, .ofNat 7044, .negSucc 11159, .ofNat 14418, .negSucc 15979, .ofNat 15623, .negSucc 13534, .ofNat 14516, .negSucc 37171, .ofNat 117884, .negSucc 296071, .ofNat 582676, .negSucc 935101, .ofNat 1263236, .negSucc 1467405, .ofNat 1484491, .negSucc 1315120, .ofNat 1019694, .negSucc 688140, .ofNat 400349, .negSucc 198206, .ofNat 82138, .negSucc 27894, .ofNat 7547, .negSucc 1561, .ofNat 232, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s78 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 5, .negSucc 25, .ofNat 49, .negSucc 48, .ofNat 31, .negSucc 41, .ofNat 82, .negSucc 72, .negSucc 3, .ofNat 28, .ofNat 200, .negSucc 1072, .ofNat 3535, .negSucc 8876, .ofNat 17278, .negSucc 26303, .ofNat 31610, .negSucc 29529, .ofNat 18010, .ofNat 7038, .negSucc 59364, .ofNat 169601, .negSucc 383848, .ofNat 747467, .negSucc 1284856, .ofNat 2002908, .negSucc 2920233, .ofNat 4057471, .negSucc 5313860, .ofNat 6291230, .negSucc 6300522, .ofNat 4731391, .negSucc 1604918, .negSucc 2188349, .ofNat 5296208, .negSucc 6705966, .ofNat 6296538, .negSucc 4739429, .ofNat 2938571, .negSucc 1514456, .ofNat 648439, .negSucc 228918, .ofNat 65663, .negSucc 14944, .ofNat 2600, .negSucc 324, .ofNat 26, .negSucc 0]
noncomputable def poly22_47_s79 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 1, .ofNat 0, .ofNat 5, .negSucc 23, .ofNat 48, .negSucc 49, .ofNat 33, .negSucc 38, .ofNat 86, .negSucc 241, .ofNat 928, .negSucc 2973, .ofNat 6971, .negSucc 12504, .ofNat 18467, .negSucc 24239, .ofNat 29775, .negSucc 33878, .ofNat 33097, .negSucc 22662, .negSucc 3881, .ofNat 61094, .negSucc 181617, .ofNat 416644, .negSucc 811731, .ofNat 1359661, .negSucc 1959617, .ofNat 2423416, .negSucc 2545596, .ofNat 2209456, .negSucc 1468374, .ofNat 544579, .ofNat 269382, .negSucc 754831, .ofNat 863930, .negSucc 707177, .ofNat 454873, .negSucc 236047, .ofNat 99153, .negSucc 33394, .ofNat 8832, .negSucc 1769, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s80 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 2, .ofNat 5, .negSucc 9, .ofNat 16, .negSucc 13, .ofNat 11, .negSucc 42, .ofNat 177, .negSucc 545, .ofNat 1472, .negSucc 3538, .ofNat 7218, .negSucc 12210, .ofNat 17723, .negSucc 24213, .ofNat 34761, .negSucc 53604, .ofNat 82734, .negSucc 120471, .ofNat 163518, .negSucc 207873, .ofNat 244754, .negSucc 257426, .ofNat 229741, .negSucc 165378, .ofNat 100452, .negSucc 91238, .ofNat 177534, .negSucc 345916, .ofNat 525691, .negSucc 629070, .ofNat 608077, .negSucc 481935, .ofNat 314926, .negSucc 169403, .ofNat 74423, .negSucc 26313, .ofNat 7314, .negSucc 1539, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s81 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 1, .negSucc 0, .ofNat 5, .negSucc 2, .negSucc 3, .ofNat 12, .negSucc 25, .ofNat 83, .negSucc 330, .ofNat 1175, .negSucc 3262, .ofNat 6972, .negSucc 11582, .ofNat 14997, .negSucc 14724, .ofNat 9941, .negSucc 3274, .ofNat 869, .negSucc 10828, .ofNat 41801, .negSucc 102102, .ofNat 197898, .negSucc 332414, .ofNat 515410, .negSucc 790804, .ofNat 1274505, .negSucc 2171527, .ofNat 3720362, .negSucc 6005167, .ofNat 8624587, .negSucc 10352258, .ofNat 9111800, .negSucc 2618008, .negSucc 10298300, .ofNat 28303501, .negSucc 47196341, .ofNat 61304295, .negSucc 66159819, .ofNat 60795073, .negSucc 48056911, .ofNat 32791629, .negSucc 19304083, .ofNat 9769523, .negSucc 4223739, .ofNat 1545504, .negSucc 472393, .ofNat 118429, .negSucc 23724, .ofNat 3653, .negSucc 405, .ofNat 29, .negSucc 0]
noncomputable def poly22_47_s82 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 1, .negSucc 0, .ofNat 5, .negSucc 2, .negSucc 2, .ofNat 4, .ofNat 2, .ofNat 29, .negSucc 273, .ofNat 1144, .negSucc 3192, .ofNat 6615, .negSucc 10604, .ofNat 13389, .negSucc 13497, .ofNat 11639, .negSucc 11096, .ofNat 15148, .negSucc 23384, .ofNat 31338, .negSucc 34932, .ofNat 36322, .negSucc 47951, .ofNat 98498, .negSucc 250830, .ofNat 638456, .negSucc 1501124, .ofNat 3158210, .negSucc 5852503, .ofNat 9495839, .negSucc 13520627, .ofNat 17097878, .negSucc 19733950, .ofNat 21815015, .negSucc 24487069, .ofNat 28709076, .negSucc 34134203, .ofNat 38847286, .negSucc 40384352, .ofNat 37337295, .negSucc 30288866, .ofNat 21399358, .negSucc 13094132, .ofNat 6898648, .negSucc 3106383, .ofNat 1183789, .negSucc 376716, .ofNat 98279, .negSucc 20474, .ofNat 3276, .negSucc 377, .ofNat 28, .negSucc 0]
noncomputable def poly22_47_s83 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 0, .negSucc 0, .ofNat 5, .negSucc 1, .negSucc 7, .ofNat 10, .ofNat 22, .negSucc 99, .ofNat 222, .negSucc 378, .ofNat 481, .negSucc 355, .negSucc 17, .ofNat 380, .negSucc 499, .ofNat 618, .negSucc 1577, .ofNat 4847, .negSucc 12452, .ofNat 26083, .negSucc 45494, .ofNat 68419, .negSucc 92917, .ofNat 118957, .negSucc 146174, .ofNat 172766, .negSucc 204673, .ofNat 270633, .negSucc 417420, .ofNat 667845, .negSucc 971244, .ofNat 1206898, .negSucc 1258103, .ofNat 1096415, .negSucc 798303, .ofNat 484556, .negSucc 243848, .ofNat 100738, .negSucc 33627, .ofNat 8854, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s84 : List ℤ := [.ofNat 0, .ofNat 3, .ofNat 1, .negSucc 15, .ofNat 28, .negSucc 21, .ofNat 15, .negSucc 28, .ofNat 37, .negSucc 5, .ofNat 0, .negSucc 171, .ofNat 605, .negSucc 1147, .ofNat 1489, .negSucc 1461, .ofNat 1196, .negSucc 1048, .ofNat 1758, .negSucc 4542, .ofNat 10266, .negSucc 18089, .ofNat 25556, .negSucc 30394, .ofNat 31580, .negSucc 28903, .ofNat 26258, .negSucc 42601, .ofNat 119867, .negSucc 305693, .ofNat 607257, .negSucc 952850, .ofNat 1210604, .negSucc 1266805, .ofNat 1102399, .negSucc 800887, .ofNat 485317, .negSucc 243998, .ofNat 100756, .negSucc 33628, .ofNat 8854, .negSucc 1770, .ofNat 253, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s85 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 3, .ofNat 1, .ofNat 6, .negSucc 7, .negSucc 0, .ofNat 16, .negSucc 38, .ofNat 122, .negSucc 491, .ofNat 1792, .negSucc 5153, .ofNat 11531, .negSucc 20306, .ofNat 28380, .negSucc 31134, .ofNat 25507, .negSucc 13585, .ofNat 4258, .negSucc 11719, .ofNat 52633, .negSucc 143926, .ofNat 300255, .negSucc 532105, .ofNat 856911, .negSucc 1341403, .ofNat 2173572, .negSucc 3717523, .ofNat 6456817, .negSucc 10713263, .ofNat 16093591, .negSucc 20826343, .ofNat 21462783, .negSucc 13579306, .negSucc 6216455, .ofNat 37614068, .negSucc 74934915, .ofNat 108229146, .negSucc 127355852, .ofNat 126919704, .negSucc 108842898, .ofNat 80846748, .negSucc 52095458, .ofNat 29073584, .negSucc 13993261, .ofNat 5769244, .negSucc 2017897, .ofNat 590823, .negSucc 142153, .ofNat 27378, .negSucc 4058, .ofNat 435, .negSucc 29, .ofNat 1]
noncomputable def poly22_47_s86 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 5, .ofNat 5, .negSucc 3, .ofNat 1, .ofNat 6, .negSucc 7, .ofNat 0, .ofNat 7, .negSucc 2, .ofNat 40, .negSucc 380, .ofNat 1704, .negSucc 5052, .ofNat 11104, .negSucc 18971, .ofNat 25794, .negSucc 28299, .ofNat 25978, .negSucc 23105, .ofNat 26359, .negSucc 38554, .ofNat 54726, .negSucc 66293, .ofNat 71509, .negSucc 86066, .ofNat 155536, .negSucc 384517, .ofNat 997549, .negSucc 2411071, .ofNat 5224262, .negSucc 9998447, .ofNat 16812179, .negSucc 24865964, .ofNat 32617230, .negSucc 38681326, .ofNat 43012802, .negSucc 47289818, .ofNat 53761073, .negSucc 63114770, .ofNat 73089752, .negSucc 79266827, .ofNat 77730734, .negSucc 67627954, .ofNat 51688479, .negSucc 34493513, .ofNat 19992782, .negSucc 10005031, .ofNat 4290173, .negSucc 1560505, .ofNat 474996, .negSucc 118753, .ofNat 23751, .negSucc 3653, .ofNat 406, .negSucc 28, .ofNat 1]
noncomputable def poly22_47_s87 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 4, .ofNat 1, .ofNat 0, .ofNat 6, .negSucc 6, .negSucc 5, .ofNat 18, .ofNat 12, .negSucc 122, .ofNat 335, .negSucc 678, .ofNat 1146, .negSucc 1552, .ofNat 1634, .negSucc 1353, .ofNat 920, .negSucc 294, .negSucc 1354, .ofNat 6055, .negSucc 17185, .ofNat 38514, .negSucc 71574, .ofNat 113891, .negSucc 161082, .ofNat 210082, .negSucc 256045, .ofNat 283752, .negSucc 269177, .ofNat 203816, .negSucc 123126, .ofNat 97532, .negSucc 175253, .ofNat 328645, .negSucc 466277, .ofNat 505021, .negSucc 430882, .ofNat 295126, .negSucc 163477, .ofNat 73096, .negSucc 26103, .ofNat 7293, .negSucc 1538, .ofNat 231, .negSucc 21, .ofNat 1]
noncomputable def poly22_47_s88 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 8, .ofNat 6, .negSucc 0, .ofNat 6, .negSucc 12, .ofNat 1, .ofNat 24, .negSucc 5, .negSucc 135, .ofNat 471, .negSucc 1091, .ofNat 2111, .negSucc 3414, .ofNat 4483, .negSucc 4739, .ofNat 4074, .negSucc 2627, .negSucc 218, .ofNat 7040, .negSucc 23126, .ofNat 55678, .negSucc 110085, .ofNat 185443, .negSucc 274719, .ofNat 369372, .negSucc 457041, .ofNat 504609, .negSucc 444667, .ofNat 201503, .ofNat 237984, .negSucc 767074, .ofNat 1191050, .negSucc 1345598, .ofNat 1203801, .negSucc 878198, .ofNat 527932, .negSucc 261724, .ofNat 106323, .negSucc 34916, .ofNat 9062, .negSucc 1791, .ofNat 254, .negSucc 22, .ofNat 1]
noncomputable def poly22_47_s89 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 13, .ofNat 15, .negSucc 6, .ofNat 7, .negSucc 18, .ofNat 14, .ofNat 23, .negSucc 29, .negSucc 130, .ofNat 620, .negSucc 1640, .ofNat 3489, .negSucc 6241, .ofNat 9194, .negSucc 10974, .ofNat 10614, .negSucc 8114, .ofNat 3250, .ofNat 6889, .negSucc 30052, .ofNat 78783, .negSucc 165760, .ofNat 295506, .negSucc 459908, .ofNat 642299, .negSucc 817327, .ofNat 926462, .negSucc 841014, .ofNat 374680, .ofNat 601408, .negSucc 1992792, .ofNat 3421961, .negSucc 4386146, .ofNat 4548124, .negSucc 3931497, .ofNat 2869967, .negSucc 1777390, .ofNat 932975, .negSucc 412730, .ofNat 152241, .negSucc 46042, .ofNat 11132, .negSucc 2069, .ofNat 278, .negSucc 23, .ofNat 1]

noncomputable def poly22_47 : ℕ → List ℤ
  | 0 => poly22_47_s0
  | 1 => poly22_47_s1
  | 2 => poly22_47_s2
  | 3 => poly22_47_s3
  | 4 => poly22_47_s4
  | 5 => poly22_47_s5
  | 6 => poly22_47_s6
  | 7 => poly22_47_s7
  | 8 => poly22_47_s8
  | 9 => poly22_47_s9
  | 10 => poly22_47_s10
  | 11 => poly22_47_s11
  | 12 => poly22_47_s12
  | 13 => poly22_47_s13
  | 14 => poly22_47_s14
  | 15 => poly22_47_s15
  | 16 => poly22_47_s16
  | 17 => poly22_47_s17
  | 18 => poly22_47_s18
  | 19 => poly22_47_s19
  | 20 => poly22_47_s20
  | 21 => poly22_47_s21
  | 22 => poly22_47_s22
  | 23 => poly22_47_s23
  | 24 => poly22_47_s24
  | 25 => poly22_47_s25
  | 26 => poly22_47_s26
  | 27 => poly22_47_s27
  | 28 => poly22_47_s28
  | 29 => poly22_47_s29
  | 30 => poly22_47_s30
  | 31 => poly22_47_s31
  | 32 => poly22_47_s32
  | 33 => poly22_47_s33
  | 34 => poly22_47_s34
  | 35 => poly22_47_s35
  | 36 => poly22_47_s36
  | 37 => poly22_47_s37
  | 38 => poly22_47_s38
  | 39 => poly22_47_s39
  | 40 => poly22_47_s40
  | 41 => poly22_47_s41
  | 42 => poly22_47_s42
  | 43 => poly22_47_s43
  | 44 => poly22_47_s44
  | 45 => poly22_47_s45
  | 46 => poly22_47_s46
  | 47 => poly22_47_s47
  | 48 => poly22_47_s48
  | 49 => poly22_47_s49
  | 50 => poly22_47_s50
  | 51 => poly22_47_s51
  | 52 => poly22_47_s52
  | 53 => poly22_47_s53
  | 54 => poly22_47_s54
  | 55 => poly22_47_s55
  | 56 => poly22_47_s56
  | 57 => poly22_47_s57
  | 58 => poly22_47_s58
  | 59 => poly22_47_s59
  | 60 => poly22_47_s60
  | 61 => poly22_47_s61
  | 62 => poly22_47_s62
  | 63 => poly22_47_s63
  | 64 => poly22_47_s64
  | 65 => poly22_47_s65
  | 66 => poly22_47_s66
  | 67 => poly22_47_s67
  | 68 => poly22_47_s68
  | 69 => poly22_47_s69
  | 70 => poly22_47_s70
  | 71 => poly22_47_s71
  | 72 => poly22_47_s72
  | 73 => poly22_47_s73
  | 74 => poly22_47_s74
  | 75 => poly22_47_s75
  | 76 => poly22_47_s76
  | 77 => poly22_47_s77
  | 78 => poly22_47_s78
  | 79 => poly22_47_s79
  | 80 => poly22_47_s80
  | 81 => poly22_47_s81
  | 82 => poly22_47_s82
  | 83 => poly22_47_s83
  | 84 => poly22_47_s84
  | 85 => poly22_47_s85
  | 86 => poly22_47_s86
  | 87 => poly22_47_s87
  | 88 => poly22_47_s88
  | 89 => poly22_47_s89
  | 90 => []
  | 91 => polyD22_47
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit22_47 : OrbitCert where
  a := 22
  b := 47
  k := 11
  n := 90
  node := node22_47
  win := winIdx22_47
  lose := loseIdx22_47
  dist := dist22_47
  poly := poly22_47
  polyD := polyD22_47

theorem orbit22_47_graph : orbit22_47.checkGraph = true := by
  decide +kernel

theorem orbit22_47_harmonic_part1 :
    (List.range' 0 20).all orbit22_47.harmonicAt = true := by
  decide +kernel

theorem orbit22_47_harmonic_part2 :
    (List.range' 20 20).all orbit22_47.harmonicAt = true := by
  decide +kernel

theorem orbit22_47_harmonic_part3 :
    (List.range' 40 20).all orbit22_47.harmonicAt = true := by
  decide +kernel

theorem orbit22_47_harmonic_part4 :
    (List.range' 60 20).all orbit22_47.harmonicAt = true := by
  decide +kernel

theorem orbit22_47_harmonic_part5 :
    (List.range' 80 10).all orbit22_47.harmonicAt = true := by
  decide +kernel

theorem orbit22_47_harmonic : ∀ i < orbit22_47.n, orbit22_47.harmonicAt i = true := by
  intro i hi
  have hn : orbit22_47.n = 90 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 80) ∨ (80 ≤ i ∧ i < 90)) with h | h | h | h | h
  · exact range'_all_apply orbit22_47_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit22_47_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit22_47_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit22_47_harmonic_part4 (by omega) (by omega)
  · exact range'_all_apply orbit22_47_harmonic_part5 (by omega) (by omega)

theorem orbit22_47_excess :
    zpolyEq (orbit22_47.excessPoly 46 85 1)
      (zpolyShift 8 (zpolyMulOneSub2W polyR22_47)) = true := by
  decide +kernel

theorem polyR22_47_bern : bernCert polyR22_47 bernR22_47 = true := by
  decide +kernel

theorem polyD22_47_bern : bernCert polyD22_47 bernD22_47 = true := by
  decide +kernel

theorem polyR22_47_quarter : homogQuarter polyR22_47 = (21337199672252763636133120188, 49) := by
  decide +kernel

theorem polyD22_47_quarter : homogQuarter polyD22_47 = (19807038811356880986764895508, 47) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{22/47} ⊆ S_{22/47}`: the cap is obstructed. -/
theorem coarseGrid_subset_22_47 :
    CoarseGrid 47 ⊆ ReachableOneSubL ((22 : ℝ) / 47) := by
  have hmem : (22, 47) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (22, 47) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 22/47`. -/
theorem no_schweinsberg_22_47 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((22 : ℝ) / 47) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 22) (b := 47)
    (by omega) (by omega) coarseGrid_subset_22_47

theorem fortune_22_47_mem :
    ((46139 : ℝ) / 96256) ∈ Set.Ioo ((22 : ℝ) / 47) (1 - ((22 : ℝ) / 47)) := by
  constructor <;> norm_num

theorem stake_22_47_lt_boldStake :
    ((45055 : ℝ) / 96256) < boldStake ((22 : ℝ) / 47) ((46139 : ℝ) / 96256) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_22_47 :
    IsValidStake ((22 : ℝ) / 47) ((46139 : ℝ) / 96256) ((45055 : ℝ) / 96256) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR22_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR22_47 w :=
  zpolyEval_pos_of_bernCert polyR22_47_bern hw

lemma polyD22_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD22_47 w :=
  zpolyEval_pos_of_bernCert polyD22_47_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 22/47` at
`(46139/96256, 45055/96256)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_22_47_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((22 : ℝ) / 47) w Q) :
    bellmanExcess w Q ((46139 : ℝ) / 96256) ((45055 : ℝ) / 96256) =
      w ^ 8 * (1 - 2 * w) * zpolyEval polyR22_47 w / zpolyEval polyD22_47 w :=
  orbit22_47.excess_eq orbit22_47_graph orbit22_47_harmonic
    (ix := 46) (ip := 85) (im := 1) (by decide) (by decide) (by decide)
    orbit22_47_excess
    (by rw [show orbit22_47.a = 22 from rfl, show orbit22_47.b = 47 from rfl]; norm_num)
    (by rw [show orbit22_47.node 46 = 46139 from rfl, show orbit22_47.M = 96256 from rfl]; norm_num)
    (by rw [show orbit22_47.node 85 = 91194 from rfl, show orbit22_47.M = 96256 from rfl]; norm_num)
    (by rw [show orbit22_47.node 1 = 1084 from rfl, show orbit22_47.M = 96256 from rfl]; norm_num)
    hw (polyD22_47_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_22_47_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((22 : ℝ) / 47) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((46139 : ℝ) / 96256) ((45055 : ℝ) / 96256) =
      5334299918063190909033280047 / 10384592764328676418788993536098304 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_22_47_eq_rat hw hQ, zpolyEval_quarter polyR22_47_quarter,
    zpolyEval_quarter polyD22_47_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `45055/96256` strictly beats bold play at `46139/96256`. -/
theorem bellmanExcess_22_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((22 : ℝ) / 47) w Q) :
    0 < bellmanExcess w Q ((46139 : ℝ) / 96256) ((45055 : ℝ) / 96256) := by
  rw [bellmanExcess_22_47_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR22_47_pos hw
  have hD_pos := polyD22_47_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (22/47) w` has strictly positive
one-step Bellman excess at `(46139/96256, 45055/96256)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_22_47_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((22 : ℝ) / 47) w) ((46139 : ℝ) / 96256) ((45055 : ℝ) / 96256) :=
  bellmanExcess_22_47_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 22/47` (used in `Sturm50`). -/
theorem witness_22_47 :
    ∃ x s : ℝ, x ∈ DyadicOver 47 ∧ s ∈ DyadicOver 47 ∧
      0 < s ∧ s < boldStake ((22 : ℝ) / 47) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((22 : ℝ) / 47) w) x s :=
  ⟨((46139 : ℝ) / 96256), ((45055 : ℝ) / 96256),
    ⟨11, 46139, by push_cast; norm_num⟩,
    ⟨11, 45055, by push_cast; norm_num⟩,
    by norm_num, stake_22_47_lt_boldStake, fun _ hw => boldValue_22_47_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 22/47` (used in `Sturm50`). -/
theorem valid_witness_22_47 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((22 : ℝ) / 47) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((22 : ℝ) / 47) w) x s :=
  ⟨((46139 : ℝ) / 96256), ⟨by norm_num, by norm_num⟩, ((45055 : ℝ) / 96256), isValidStake_22_47,
    fun _ hw => boldValue_22_47_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

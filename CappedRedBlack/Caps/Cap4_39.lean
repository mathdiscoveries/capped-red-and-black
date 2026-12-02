module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 4/39`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 29/156` and stake `s = 5/52` (bold stake `4/39`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 66 states `node i / 156`
(`156 = 2^2 · 39`). Each state's bold value is `poly i / D` with `D` of degree
52; the excess numerator is `w^9 (1 - 2w) R(w)` with `R` of degree 45. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node4_39 : ℕ → ℕ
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
  | 45 => 108
  | 46 => 109
  | 47 => 110
  | 48 => 112
  | 49 => 116
  | 50 => 120
  | 51 => 122
  | 52 => 124
  | 53 => 125
  | 54 => 126
  | 55 => 128
  | 56 => 132
  | 57 => 136
  | 58 => 138
  | 59 => 140
  | 60 => 141
  | 61 => 142
  | 62 => 144
  | 63 => 148
  | 64 => 152
  | 65 => 154
  | 66 => 0
  | 67 => 156
  | _ => 0

noncomputable def winIdx4_39 : ℕ → ℕ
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
  | 38 => 45
  | 39 => 46
  | 40 => 47
  | 41 => 48
  | 42 => 49
  | 43 => 50
  | 44 => 51
  | 45 => 52
  | 46 => 53
  | 47 => 54
  | 48 => 55
  | 49 => 56
  | 50 => 57
  | 51 => 58
  | 52 => 59
  | 53 => 60
  | 54 => 61
  | 55 => 62
  | 56 => 63
  | 57 => 64
  | 58 => 65
  | 59 => 67
  | 60 => 67
  | 61 => 67
  | 62 => 67
  | 63 => 67
  | 64 => 67
  | 65 => 67
  | _ => 66

noncomputable def loseIdx4_39 : ℕ → ℕ
  | 0 => 66
  | 1 => 66
  | 2 => 66
  | 3 => 66
  | 4 => 66
  | 5 => 66
  | 6 => 66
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
  | 39 => 32
  | 40 => 33
  | 41 => 34
  | 42 => 35
  | 43 => 36
  | 44 => 37
  | 45 => 38
  | 46 => 39
  | 47 => 40
  | 48 => 41
  | 49 => 42
  | 50 => 43
  | 51 => 44
  | 52 => 45
  | 53 => 46
  | 54 => 47
  | 55 => 48
  | 56 => 49
  | 57 => 50
  | 58 => 51
  | 59 => 52
  | 60 => 54
  | 61 => 55
  | 62 => 56
  | 63 => 59
  | 64 => 63
  | 65 => 64
  | _ => 66

noncomputable def dist4_39 : ℕ → ℕ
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
  | 24 => 4
  | 25 => 4
  | 26 => 4
  | 27 => 4
  | 28 => 5
  | 29 => 5
  | 30 => 5
  | 31 => 5
  | 32 => 5
  | 33 => 5
  | 34 => 5
  | 35 => 5
  | 36 => 5
  | 37 => 5
  | 38 => 4
  | 39 => 4
  | 40 => 4
  | 41 => 4
  | 42 => 4
  | 43 => 4
  | 44 => 4
  | 45 => 3
  | 46 => 3
  | 47 => 3
  | 48 => 3
  | 49 => 3
  | 50 => 3
  | 51 => 3
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 2
  | 56 => 2
  | 57 => 2
  | 58 => 2
  | 59 => 1
  | 60 => 1
  | 61 => 1
  | 62 => 1
  | 63 => 1
  | 64 => 1
  | 65 => 1
  | _ => 0

/-- Common denominator `D` (degree 52) of every orbit value. -/
noncomputable def polyD4_39 : List ℤ := [.ofNat 1, .negSucc 40, .ofNat 826, .negSucc 10893, .ofNat 105737, .negSucc 805008, .ofNat 5003936, .negSucc 26101611, .ofNat 116544373, .negSucc 452153674, .ofNat 1542060962, .negSucc 4666029834, .ofNat 12620055519, .negSucc 30696502070, .ofNat 67485782428, .negSucc 134660708418, .ofNat 244725808360, .negSucc 406239096655, .ofNat 617431486133, .negSucc 860928898653, .ofNat 1103164788986, .negSucc 1300834802815, .ofNat 1413380042943, .negSucc 1416727900793, .ofNat 1311940731774, .negSucc 1124492030313, .ofNat 894604486107, .negSucc 663510879915, .ofNat 461921889357, .negSucc 304867970681, .ofNat 193227093106, .negSucc 119202564821, .ofNat 72226192455, .negSucc 42937128608, .ofNat 24702782065, .negSucc 13418322493, .ofNat 6649160206, .negSucc 2855318707, .ofNat 953009762, .negSucc 150265162, .negSucc 97283526, .ofNat 118141577, .negSucc 77415132, .ofNat 38703687, .negSucc 15879682, .ofNat 5462707, .negSucc 1579452, .ofNat 380472, .negSucc 74897, .ofNat 11650, .negSucc 1349, .ofNat 104, .negSucc 3]

/-- Stripped excess numerator core `R` (degree 45). -/
noncomputable def polyR4_39 : List ℤ := [.ofNat 1, .negSucc 36, .ofNat 670, .negSucc 7910, .ofNat 68471, .negSucc 463040, .ofNat 2546800, .negSucc 11710339, .ofNat 45920473, .negSucc 155904693, .ofNat 463707854, .negSucc 1219708950, .ofNat 2859147355, .negSucc 6011169809, .ofNat 11396121036, .negSucc 19571118535, .ofNat 30565857010, .negSucc 43559595936, .ofNat 56808338197, .negSucc 67964023320, .ofNat 74737992719, .negSucc 75653822913, .ofNat 70551576928, .negSucc 60614558437, .ofNat 47926455820, .negSucc 34783222612, .ofNat 23059411550, .negSucc 13846788309, .ofNat 7421296002, .negSucc 3452877077, .ofNat 1310156476, .negSucc 329254950, .negSucc 22688202, .ofNat 94576390, .negSucc 74032255, .ofNat 40869782, .negSucc 18225684, .ofNat 6826464, .negSucc 2171341, .ofNat 585275, .negSucc 132142, .ofNat 24453, .negSucc 3576, .ofNat 389, .negSucc 27, .ofNat 1]

noncomputable def bernR4_39 : List ℕ := [65093, 3677688, 103548956, 1935179960, 26972301104, 298661098400, 2732838741440, 21223638495488, 142593378524672, 840682005669376, 4396887245068288, 20574638549385216, 86719611720515584, 331009187710246912, 1149161327489990656, 3641269136092168192, 10560056827212857344, 28091811972994301952, 68665068072134508544, 154414834602650632192, 319761498655903711232, 610072860505965330432, 1072625088709112365056, 1737727555704390156288, 2593027744390631653376, 3561359106552998395904, 4497408875989248770048, 5215046029368419680256, 5543185717726453694464, 5389544090019932667904, 4781123020348180135936, 3858041435737236176896, 2821493152149699297280, 1861978662029072793600, 1103031293087831818240, 582889660768862601216, 272674933418047307776, 111857409313858387968, 39765125546635165696, 12065891069632446464, 3062747913286320128, 632621607226966016, 102127038034345984, 12085831812513792, 932385860354048, 35184372088832]

noncomputable def bernD4_39 : List ℕ := [15060708, 783156816, 20780362008, 373334806800, 5088651303840, 55939914489600, 515116268900160, 4076186881468800, 28229393532276480, 173441302693486080, 955291156559430656, 4755580537956452352, 21537233242078392320, 89204036214075924480, 339354580541963927552, 1189946691502523940864, 3857119382797805289472, 11584905181266279923712, 32304180360703399165952, 83761327094487695491072, 202203613975118760378368, 454897655211648643760128, 954391692989927599898624, 1868255696088876483346432, 3413174389305164645269504, 5819980072934222738751488, 9261253475495713041285120, 13748822623977622827171840, 19032196180695278245904384, 24549164560435046038634496, 29479439077879460478844928, 32919664399768956765732864, 34140216109290457793560576, 32829621031944424423161856, 29217950095505503601819648, 24014863521639675671347200, 18183068742667603202277376, 12645766500004990113808384, 8050852276879586718908416, 4673467955046661287313408, 2462193182332682290331648, 1170872482179530142777344, 499301496616499554549760, 189433603929905049894912, 63328406579745082310656, 18431314178436226875392, 4598832885828360863744, 963979596902470516736, 165092110715217510400, 22183605864520220672, 2193253018529431552, 141863388262170624, 4503599627370496]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly4_39_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 31, .ofNat 498, .negSucc 5011, .ofNat 36583, .negSucc 205763, .ofNat 924252, .negSucc 3385847, .ofNat 10214786, .negSucc 25311511, .ofNat 50296480, .negSucc 73772543, .ofNat 51979276, .ofNat 111852528, .negSucc 569684411, .ofNat 1488175328, .negSucc 2959121401, .ofNat 4894331337, .negSucc 6973887491, .ofNat 8709289397, .negSucc 9619776635, .ofNat 9438807762, .negSucc 8233417327, .ofNat 6366626646, .negSucc 4330060115, .ofNat 2547455026, .negSucc 1250059109, .ofNat 463796191, .negSucc 79164406, .negSucc 56588863, .ofNat 72945020, .negSucc 50629251, .ofNat 26689533, .negSucc 11501510, .ofNat 4142344, .negSucc 1250584, .ofNat 313880, .negSucc 64273, .ofNat 10388, .negSucc 1249, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 31, .ofNat 498, .negSucc 5011, .ofNat 36583, .negSucc 205763, .ofNat 924252, .negSucc 3385847, .ofNat 10214786, .negSucc 25311511, .ofNat 50296480, .negSucc 73772543, .ofNat 51979276, .ofNat 111852528, .negSucc 569684411, .ofNat 1488175328, .negSucc 2959121401, .ofNat 4894331337, .negSucc 6973887491, .ofNat 8709289397, .negSucc 9619776635, .ofNat 9438807762, .negSucc 8233417327, .ofNat 6366626646, .negSucc 4330060115, .ofNat 2547455026, .negSucc 1250059109, .ofNat 463796191, .negSucc 79164406, .negSucc 56588863, .ofNat 72945020, .negSucc 50629251, .ofNat 26689533, .negSucc 11501510, .ofNat 4142344, .negSucc 1250584, .ofNat 313880, .negSucc 64273, .ofNat 10388, .negSucc 1249, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 67, .ofNat 1133, .negSucc 12319, .ofNat 98240, .negSucc 612023, .ofNat 3099111, .negSucc 13102515, .ofNat 47147327, .negSucc 146454987, .ofNat 396945472, .negSucc 946312191, .ofNat 1996212907, .negSucc 3741648611, .ofNat 6247194708, .negSucc 9297763279, .ofNat 12316960781, .negSucc 14457143408, .ofNat 14890817320, .negSucc 13195847791, .ofNat 9622636769, .negSucc 5060184480, .ofNat 687263732, .ofNat 2507978596, .negSucc 4078965520, .ofNat 4177935568, .negSucc 3344690176, .ofNat 2192847871, .negSucc 1169892208, .ofNat 474198311, .negSucc 104227654, .negSucc 38817931, .ofNat 63858413, .negSucc 46839240, .ofNat 25346216, .negSucc 11090503, .ofNat 4033604, .negSucc 1225990, .ofNat 309254, .negSucc 63587, .ofNat 10316, .negSucc 1245, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 102, .ofNat 1734, .negSucc 19065, .ofNat 153889, .negSucc 971676, .ofNat 4995040, .negSucc 21483403, .ofNat 78845517, .negSucc 250612014, .ofNat 697853905, .negSucc 1717937706, .ofNat 3766120784, .negSucc 7395852307, .ofNat 13073008004, .negSucc 20881026275, .ofNat 30233113735, .negSucc 39778140569, .ofNat 47648004184, .negSucc 52026810565, .ofNat 51814499607, .negSucc 47058709995, .ofNat 38929427828, .negSucc 29256774083, .ofNat 19878543823, .negSucc 12106994656, .ofNat 6507936489, .negSucc 2993962043, .ofNat 1094782690, .negSucc 240071758, .negSucc 51031055, .ofNat 97594956, .negSucc 69429393, .ofNat 35992027, .negSucc 15082327, .ofNat 5262567, .negSucc 1537462, .ofNat 373340, .negSucc 73967, .ofNat 11566, .negSucc 1345, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 138, .ofNat 2368, .negSucc 26340, .ofNat 215016, .negSucc 1372426, .ofNat 7128304, .negSucc 30957724, .ofNat 114648043, .negSucc 367445424, .ofNat 1030902823, .negSucc 2554957010, .ofNat 5634792362, .negSucc 11125558563, .ofNat 19765452044, .negSucc 31732068615, .ofNat 46208253357, .negSucc 61237686030, .ofNat 74084481203, .negSucc 82054615194, .ofNat 83436477771, .negSucc 78098217769, .ofNat 67452970163, .negSucc 53855873665, .ofNat 39779113839, .negSucc 27148447312, .ofNat 17045467038, .negSucc 9753059226, .ofNat 4993280072, .negSucc 2204426160, .ofNat 765959299, .negSucc 140418550, .negSucc 63778192, .ofNat 89344710, .negSucc 61882107, .ofNat 32410646, .negSucc 13920384, .ofNat 5013734, .negSucc 1515792, .ofNat 380214, .negSucc 77313, .ofNat 12268, .negSucc 1425, .ofNat 108, .negSucc 3]
noncomputable def poly4_39_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 569, .negSucc 6246, .ofNat 50605, .negSucc 322571, .ofNat 1685153, .negSucc 7420052, .ofNat 28106578, .negSucc 93017988, .ofNat 272211079, .negSucc 711114426, .ofNat 1670826391, .negSucc 3551951985, .ofNat 6864057080, .negSucc 12101833451, .ofNat 19519868410, .negSucc 28862822894, .ofNat 39178513238, .negSucc 48863101321, .ofNat 56014612265, .negSucc 59014946398, .ofNat 57106573521, .negSucc 50688983151, .ofNat 41181103854, .negSucc 30515390212, .ofNat 20508814307, .negSucc 12386600080, .ofNat 6615269349, .negSucc 3027524648, .ofNat 1101524470, .negSucc 239161130, .negSucc 53079654, .ofNat 99119541, .negSucc 70293148, .ofNat 36403251, .negSucc 15248886, .ofNat 5319263, .negSucc 1553324, .ofNat 376872, .negSucc 74561, .ofNat 11634, .negSucc 1349, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 31, .ofNat 498, .negSucc 5011, .ofNat 36583, .negSucc 205763, .ofNat 924252, .negSucc 3385847, .ofNat 10214786, .negSucc 25311511, .ofNat 50296480, .negSucc 73772543, .ofNat 51979276, .ofNat 111852528, .negSucc 569684411, .ofNat 1488175328, .negSucc 2959121401, .ofNat 4894331337, .negSucc 6973887491, .ofNat 8709289397, .negSucc 9619776635, .ofNat 9438807762, .negSucc 8233417327, .ofNat 6366626646, .negSucc 4330060115, .ofNat 2547455026, .negSucc 1250059109, .ofNat 463796191, .negSucc 79164406, .negSucc 56588863, .ofNat 72945020, .negSucc 50629251, .ofNat 26689533, .negSucc 11501510, .ofNat 4142344, .negSucc 1250584, .ofNat 313880, .negSucc 64273, .ofNat 10388, .negSucc 1249, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 67, .ofNat 1133, .negSucc 12319, .ofNat 98240, .negSucc 612023, .ofNat 3099111, .negSucc 13102515, .ofNat 47147327, .negSucc 146454987, .ofNat 396945472, .negSucc 946312191, .ofNat 1996212907, .negSucc 3741648611, .ofNat 6247194708, .negSucc 9297763279, .ofNat 12316960781, .negSucc 14457143408, .ofNat 14890817320, .negSucc 13195847791, .ofNat 9622636769, .negSucc 5060184480, .ofNat 687263732, .ofNat 2507978596, .negSucc 4078965520, .ofNat 4177935568, .negSucc 3344690176, .ofNat 2192847871, .negSucc 1169892208, .ofNat 474198311, .negSucc 104227654, .negSucc 38817931, .ofNat 63858413, .negSucc 46839240, .ofNat 25346216, .negSucc 11090503, .ofNat 4033604, .negSucc 1225990, .ofNat 309254, .negSucc 63587, .ofNat 10316, .negSucc 1245, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 102, .ofNat 1734, .negSucc 19065, .ofNat 153889, .negSucc 971676, .ofNat 4995040, .negSucc 21483403, .ofNat 78845517, .negSucc 250612014, .ofNat 697853905, .negSucc 1717937706, .ofNat 3766120784, .negSucc 7395852307, .ofNat 13073008004, .negSucc 20881026275, .ofNat 30233113735, .negSucc 39778140569, .ofNat 47648004184, .negSucc 52026810565, .ofNat 51814499607, .negSucc 47058709995, .ofNat 38929427828, .negSucc 29256774083, .ofNat 19878543823, .negSucc 12106994656, .ofNat 6507936489, .negSucc 2993962043, .ofNat 1094782690, .negSucc 240071758, .negSucc 51031055, .ofNat 97594956, .negSucc 69429393, .ofNat 35992027, .negSucc 15082327, .ofNat 5262567, .negSucc 1537462, .ofNat 373340, .negSucc 73967, .ofNat 11566, .negSucc 1345, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 138, .ofNat 2368, .negSucc 26340, .ofNat 215016, .negSucc 1372426, .ofNat 7128304, .negSucc 30957724, .ofNat 114648043, .negSucc 367445424, .ofNat 1030902823, .negSucc 2554957010, .ofNat 5634792362, .negSucc 11125558563, .ofNat 19765452044, .negSucc 31732068615, .ofNat 46208253357, .negSucc 61237686030, .ofNat 74084481203, .negSucc 82054615194, .ofNat 83436477771, .negSucc 78098217769, .ofNat 67452970163, .negSucc 53855873665, .ofNat 39779113839, .negSucc 27148447312, .ofNat 17045467038, .negSucc 9753059226, .ofNat 4993280072, .negSucc 2204426160, .ofNat 765959299, .negSucc 140418550, .negSucc 63778192, .ofNat 89344710, .negSucc 61882107, .ofNat 32410646, .negSucc 13920384, .ofNat 5013734, .negSucc 1515792, .ofNat 380214, .negSucc 77313, .ofNat 12268, .negSucc 1425, .ofNat 108, .negSucc 3]
noncomputable def poly4_39_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 569, .negSucc 6246, .ofNat 50605, .negSucc 322571, .ofNat 1685153, .negSucc 7420052, .ofNat 28106578, .negSucc 93017988, .ofNat 272211079, .negSucc 711114426, .ofNat 1670826391, .negSucc 3551951985, .ofNat 6864057080, .negSucc 12101833451, .ofNat 19519868410, .negSucc 28862822894, .ofNat 39178513238, .negSucc 48863101321, .ofNat 56014612265, .negSucc 59014946398, .ofNat 57106573521, .negSucc 50688983151, .ofNat 41181103854, .negSucc 30515390212, .ofNat 20508814307, .negSucc 12386600080, .ofNat 6615269349, .negSucc 3027524648, .ofNat 1101524470, .negSucc 239161130, .negSucc 53079654, .ofNat 99119541, .negSucc 70293148, .ofNat 36403251, .negSucc 15248886, .ofNat 5319263, .negSucc 1553324, .ofNat 376872, .negSucc 74561, .ofNat 11634, .negSucc 1349, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 570, .negSucc 6281, .ofNat 51203, .negSucc 329212, .ofNat 1739004, .negSucc 7759643, .ofNat 29838595, .negSucc 100354066, .ofNat 298503231, .negSucc 791945068, .ofNat 1886159624, .negSucc 4052784812, .ofNat 7886684732, .negSucc 13942311949, .ofNat 22448478174, .negSucc 32995180834, .ofNat 44372991879, .negSucc 54738040954, .ofNat 62127552666, .negSucc 65128457422, .ofNat 63365513036, .negSucc 57553476384, .ofNat 49115121651, .negSucc 39614673990, .ofNat 30313136586, .negSucc 22002713856, .ofNat 15070535225, .negSucc 9638629307, .ofNat 5665454820, .negSucc 2991168194, .ofNat 1366761944, .negSucc 499246693, .ofNat 108977601, .ofNat 24754176, .negSucc 46412425, .ofNat 33287479, .negSucc 17462978, .ofNat 7417751, .negSucc 2625015, .ofNat 777359, .negSucc 190980, .ofNat 38153, .negSucc 5984, .ofNat 694, .negSucc 52, .ofNat 2]
noncomputable def poly4_39_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 32, .ofNat 533, .negSucc 5610, .ofNat 43258, .negSucc 260176, .ofNat 1269851, .negSucc 5164470, .ofNat 17829761, .negSucc 52938910, .ofNat 136355860, .negSucc 306048902, .ofNat 598291447, .negSucc 1010408553, .ofNat 1439871841, .negSucc 1621397299, .ofNat 1108867838, .ofNat 643914655, .negSucc 4082174033, .ofNat 9279934154, .negSucc 15728355599, .ofNat 22330802318, .negSucc 27676152253, .ofNat 30512001361, .negSucc 30206989995, .ofNat 26974124937, .negSucc 21748988457, .ofNat 15801424263, .negSucc 10285806495, .ofNat 5931413286, .negSucc 2964644720, .ofNat 1225227202, .negSucc 365694629, .ofNat 27812314, .ofNat 58540157, .negSucc 53374314, .ofNat 30432539, .negSucc 13461166, .ofNat 4868551, .negSucc 1459268, .ofNat 361108, .negSucc 72549, .ofNat 11458, .negSucc 1341, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 31, .ofNat 498, .negSucc 5011, .ofNat 36583, .negSucc 205763, .ofNat 924252, .negSucc 3385847, .ofNat 10214786, .negSucc 25311511, .ofNat 50296480, .negSucc 73772543, .ofNat 51979276, .ofNat 111852528, .negSucc 569684411, .ofNat 1488175328, .negSucc 2959121401, .ofNat 4894331337, .negSucc 6973887491, .ofNat 8709289397, .negSucc 9619776635, .ofNat 9438807762, .negSucc 8233417327, .ofNat 6366626646, .negSucc 4330060115, .ofNat 2547455026, .negSucc 1250059109, .ofNat 463796191, .negSucc 79164406, .negSucc 56588863, .ofNat 72945020, .negSucc 50629251, .ofNat 26689533, .negSucc 11501510, .ofNat 4142344, .negSucc 1250584, .ofNat 313880, .negSucc 64273, .ofNat 10388, .negSucc 1249, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 67, .ofNat 1132, .negSucc 12286, .ofNat 97710, .negSucc 606513, .ofNat 3057516, .negSucc 12860168, .ofNat 46017311, .negSucc 142144887, .ofNat 383344838, .negSucc 910785893, .ofNat 1920604915, .negSucc 3617579587, .ofNat 6121442888, .negSucc 9357636531, .ofNat 12998497721, .negSucc 16515003148, .ofNat 19338114050, .negSucc 21049300530, .ofNat 21490855598, .negSucc 20743361369, .ofNat 19016329765, .negSucc 16550605801, .ofNat 13593259569, .negSucc 10422108405, .ofNat 7351996585, .negSucc 4684667270, .ofNat 2627621927, .negSucc 1239656989, .ofNat 438732943, .negSucc 61393474, .negSucc 65675470, .ofNat 76735031, .negSucc 51972568, .ofNat 27100540, .negSucc 11610250, .ofNat 4166938, .negSucc 1255210, .ofNat 314566, .negSucc 64345, .ofNat 10392, .negSucc 1249, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 103, .ofNat 1767, .negSucc 19595, .ofNat 159399, .negSucc 1013271, .ofNat 5237387, .negSucc 22613419, .ofNat 83155617, .negSucc 264212648, .ofNat 733380203, .negSucc 1793545698, .ofNat 3890189808, .negSucc 7521604127, .ofNat 13013134752, .negSucc 20199489335, .ofNat 28175253995, .negSucc 35330843839, .ofNat 39794551445, .negSucc 40158591736, .ofNat 36131322718, .negSucc 28729643962, .ofNat 19870843430, .negSucc 11584548993, .ofNat 5278499849, .negSucc 1410307894, .negSucc 369578652, .ofNat 803552092, .negSucc 619072610, .ofNat 302888839, .negSucc 73606598, .negSucc 31938927, .ofNat 54144878, .negSucc 41326757, .ofNat 23108716, .negSucc 10381287, .ofNat 3855466, .negSucc 1191124, .ofNat 304186, .negSucc 63095, .ofNat 10292, .negSucc 1245, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 140, .ofNat 2438, .negSucc 27541, .ofNat 228469, .negSucc 1482986, .ofNat 7838568, .negSucc 34668859, .ofNat 130849670, .negSucc 427695267, .ofNat 1224505138, .negSucc 3098357470, .ofNat 6978050026, .negSucc 14068083662, .ofNat 25503313563, .negSucc 41720911935, .ofNat 61753211345, .negSucc 82852410091, .ofNat 100858585393, .negSucc 111402575923, .ofNat 111523142883, .negSucc 100916702330, .ofNat 82135791413, .negSucc 59603321878, .ofNat 37958398975, .negSucc 20561503195, .ofNat 8788565949, .negSucc 2230433481, .negSucc 544257975, .ofNat 1158313919, .negSucc 878131220, .ofNat 438007415, .negSucc 129187915, .negSucc 13331634, .ofNat 48815546, .negSucc 39774810, .ofNat 22516335, .negSucc 10110373, .ofNat 3743802, .negSucc 1155030, .ofNat 295528, .negSucc 61635, .ofNat 10136, .negSucc 1237, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 566, .negSucc 6140, .ofNat 48768, .negSucc 301771, .ofNat 1512198, .negSucc 6294486, .ofNat 22139861, .negSucc 66539544, .ofNat 171882158, .negSucc 381656894, .ofNat 722360471, .negSucc 1136160373, .ofNat 1379998589, .negSucc 939860359, .negSucc 948991901, .ofNat 5091211385, .negSucc 11935626772, .ofNat 21148152983, .negSucc 31411532488, .ofNat 40659868351, .negSucc 46734736651, .ofNat 48184226451, .negSucc 44807033969, .ofNat 37670811699, .negSucc 28626503599, .ofNat 19598938399, .negSucc 11999661796, .ofNat 6474373884, .negSucc 2987220263, .ofNat 1095693318, .negSucc 242120357, .negSucc 49506470, .ofNat 96731201, .negSucc 69018169, .ofNat 35825468, .negSucc 15025631, .ofNat 5246705, .negSucc 1533930, .ofNat 372746, .negSucc 73899, .ofNat 11562, .negSucc 1345, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 566, .negSucc 6138, .ofNat 48696, .negSucc 300503, .ofNat 1497647, .negSucc 6172200, .ofNat 21337864, .negSucc 62268037, .ofNat 152897463, .negSucc 309851600, .ofNat 487811376, .negSucc 466924978, .negSucc 303064640, .ofNat 2818038976, .negSucc 8442532433, .ofNat 18502339825, .negSucc 33567330093, .ofNat 52707898433, .negSucc 73194614567, .ofNat 91010638975, .negSucc 102125579929, .ofNat 103981219156, .negSucc 96436066281, .ofNat 81694169838, .negSucc 63321850918, .ofNat 44924847295, .negSucc 29123379125, .ofNat 17159896957, .negSucc 9080884478, .ofNat 4206538038, .negSucc 1603623515, .ofNat 407131156, .ofNat 32337243, .negSucc 128368726, .ofNat 104814392, .negSucc 61005274, .ofNat 28868052, .negSucc 11516367, .ofNat 3904511, .negSucc 1118647, .ofNat 266547, .negSucc 51428, .ofNat 7709, .negSucc 839, .ofNat 59, .negSucc 1]
noncomputable def poly4_39_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 568, .negSucc 6213, .ofNat 50074, .negSucc 317028, .ofNat 1643028, .negSucc 7172195, .ofNat 26934967, .negSucc 88465541, .ofNat 257480427, .negSucc 671277970, .ofNat 1581616953, .negSucc 3392349371, .ofNat 6662650218, .negSucc 12037406365, .ofNat 20074758370, .negSucc 30977787206, .ofNat 44300517271, .negSucc 58761401978, .ofNat 72313258960, .negSucc 82546911268, .ofNat 87353406410, .negSucc 85609518558, .ofNat 77588566677, .negSucc 64895962068, .ofNat 49947505609, .negSucc 35222780256, .ofNat 22609607892, .negSucc 13070456143, .ofNat 6678149277, .negSucc 2903821916, .ofNat 974990971, .negSucc 158269161, .negSucc 93659038, .ofNat 116038375, .negSucc 76263860, .ofNat 38190971, .negSucc 15699598, .ofNat 5413319, .negSucc 1569088, .ofNat 378884, .negSucc 74737, .ofNat 11642, .negSucc 1349, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 32, .ofNat 531, .negSucc 5541, .ofNat 42093, .negSucc 247358, .ofNat 1166599, .negSucc 4515863, .ofNat 14524886, .negSucc 38912145, .ofNat 85822778, .negSucc 149380535, .ofNat 176048300, .negSucc 13899291, .negSucc 629557663, .ofNat 2169712268, .negSucc 5016981141, .ofNat 9341628067, .negSucc 14827340230, .ofNat 20577508226, .negSucc 25302953524, .ofNat 27767873795, .negSucc 27292001725, .ofNat 24038851736, .negSucc 18930104089, .ofNat 13244141788, .negSucc 8127574251, .ofNat 4261310327, .negSucc 1793019707, .ofNat 486371734, .ofNat 50369477, .negSucc 180163135, .ofNat 150263805, .negSucc 88820295, .ofNat 42333388, .negSucc 16894439, .ofNat 5706809, .negSucc 1628738, .ofNat 388542, .negSucc 75911, .ofNat 11738, .negSucc 1353, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 69, .ofNat 1202, .negSucc 13487, .ofNat 111163, .negSucc 717073, .ofNat 3767780, .negSucc 16571303, .ofNat 62218938, .negSucc 202394730, .ofNat 576947153, .negSucc 1454186353, .ofNat 3263862579, .negSucc 6560104686, .ofNat 11859304407, .negSucc 19346479851, .ofNat 28543455709, .negSucc 38129727209, .ofNat 46112218240, .negSucc 50397261259, .ofNat 49577520710, .negSucc 43561845930, .ofNat 33699151015, .negSucc 22298054014, .ofNat 11772544705, .negSucc 3835164288, .negSucc 904904503, .ofNat 2837958474, .negSucc 2909916120, .ofNat 2123083090, .negSucc 1205357576, .ofNat 517032491, .negSucc 131085193, .negSucc 25941313, .ofNat 58725085, .negSucc 45084916, .ofNat 24826469, .negSucc 10957169, .ofNat 4004384, .negSucc 1220678, .ofNat 308496, .negSucc 63511, .ofNat 10312, .negSucc 1245, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 106, .ofNat 1873, .negSucc 21432, .ofNat 180199, .negSucc 1186226, .ofNat 6362953, .negSucc 28580136, .ofNat 109634061, .negSucc 364541569, .ofNat 1062837735, .negSucc 2742011618, .ofNat 6305981420, .negSucc 13005662618, .ofNat 24175107844, .negSucc 40668349647, .ofNat 62129288275, .negSucc 86444983850, .ofNat 109805805750, .negSucc 127584736490, .ofNat 135806137468, .negSucc 132570954135, .ofNat 118744053033, .negSucc 97572686817, .ofNat 73464701761, .negSucc 50545625801, .ofNat 31615959827, .negSucc 17811379053, .ofNat 8882825922, .negSucc 3785855894, .ofNat 1261247850, .negSucc 220979630, .negSucc 94481133, .ofNat 125697592, .negSucc 82312704, .ofNat 40693067, .negSucc 16489428, .ofNat 5608905, .negSucc 1606616, .ofNat 384212, .negSucc 75241, .ofNat 11666, .negSucc 1349, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 144, .ofNat 2581, .negSucc 30048, .ofNat 257178, .negSucc 1724343, .ofNat 9426011, .negSucc 43169590, .ofNat 168935699, .negSucc 573301035, .ofNat 1706598606, .negSucc 4496705718, .ofNat 10563909860, .negSucc 22257833035, .ofNat 42263664489, .negSucc 72611922543, .ofNat 113250732005, .negSucc 160792732064, .ofNat 208304524781, .negSucc 246724743157, .ofNat 267662239281, .negSucc 266407795296, .ofNat 243670486954, .negSucc 205154509811, .ofNat 159267242804, .negSucc 114196490700, .ofNat 75716127101, .negSucc 46424347832, .ofNat 26254268289, .negSucc 13588025379, .ofNat 6319575012, .negSucc 2532378044, .ofNat 777189934, .negSucc 89971992, .negSucc 104307356, .ofNat 111452007, .negSucc 71776418, .ofNat 36220657, .negSucc 15190316, .ofNat 5374496, .negSucc 1600478, .ofNat 395892, .negSucc 79445, .ofNat 12456, .negSucc 1433, .ofNat 108, .negSucc 3]
noncomputable def poly4_39_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 34, .ofNat 601, .negSucc 6743, .ofNat 55584, .negSucc 358623, .ofNat 1885375, .negSucc 8302211, .ofNat 31245067, .negSucc 102066175, .ofNat 293006725, .negSucc 746885962, .ofNat 1705685977, .negSucc 3518101191, .ofNat 6602776966, .negSucc 11355869425, .ofNat 18016898630, .negSucc 26530490476, .ofNat 36447064532, .negSucc 46893183149, .ofNat 56630082071, .negSucc 64217845235, .ofNat 68294822012, .negSucc 67937293468, .ofNat 62988522703, .negSucc 54199275306, .ofNat 43069990467, .negSucc 31425266120, .ofNat 20895752591, .negSucc 12527495545, .ofNat 6655573734, .negSucc 3033355800, .ofNat 1098565243, .negSucc 235587946, .negSucc 55467994, .ofNat 100394520, .negSucc 70870931, .ofNat 36626506, .negSucc 15321444, .ofNat 5338657, .negSucc 1557450, .ofNat 377534, .negSucc 74633, .ofNat 11638, .negSucc 1349, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 34, .ofNat 601, .negSucc 6742, .ofNat 55548, .negSucc 357988, .ofNat 1878063, .negSucc 8240417, .ofNat 30836512, .negSucc 99866276, .ofNat 283090125, .negSucc 708708898, .ofNat 1578259676, .negSucc 3145029671, .ofNat 5635879796, .negSucc 9121430568, .ofNat 13386464248, .negSucc 17888450298, .ofNat 21876328915, .negSucc 24660274280, .ofNat 25916418266, .negSucc 25854954645, .ofNat 25130430159, .negSucc 24512751302, .ofNat 24482923139, .negSucc 24974428197, .ofNat 25407944723, .negSucc 25002963281, .ofNat 23192471317, .negSucc 19913352124, .ofNat 15628280054, .negSucc 11097546089, .ofNat 7052999499, .negSucc 3950798982, .ofNat 1898345881, .negSucc 736593021, .ofNat 189037817, .ofNat 10161327, .negSucc 50831852, .ofNat 39234090, .negSucc 20976218, .ofNat 8924119, .negSucc 3135827, .ofNat 916911, .negSucc 221424, .ofNat 43298, .negSucc 6619, .ofNat 745, .negSucc 54, .ofNat 2]
noncomputable def poly4_39_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 34, .ofNat 602, .negSucc 6779, .ofNat 56218, .negSucc 365897, .ofNat 1946463, .negSucc 8702223, .ofNat 33369289, .negSucc 111459773, .ofNat 328249099, .negSucc 860572741, .ofNat 2024021716, .negSucc 4296689721, .ofNat 8271350219, .negSucc 14487686760, .ofNat 23136027511, .negSucc 33708052344, .ofNat 44765470454, .negSucc 54035313289, .ofNat 58951150772, .negSucc 57538621514, .ofNat 49294248492, .negSucc 35602563986, .ofNat 19400413062, .negSucc 4176970711, .negSucc 7233609323, .ofNat 13500333138, .negSucc 14940804828, .ofNat 13016774615, .negSucc 9539070504, .ofNat 5992236090, .negSucc 3214880951, .ofNat 1432652670, .negSucc 487165982, .ofNat 85310532, .ofNat 35650611, .negSucc 45615882, .ofNat 28194107, .negSucc 12916398, .ofNat 4758731, .negSucc 1441492, .ofNat 358920, .negSucc 72365, .ofNat 11450, .negSucc 1341, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 33, .ofNat 564, .negSucc 6071, .ofNat 47603, .negSucc 288953, .ofNat 1408946, .negSucc 5645879, .ofNat 18834986, .negSucc 52512779, .ofNat 121349076, .negSucc 224988527, .ofNat 300117324, .negSucc 139651111, .negSucc 689430915, .ofNat 2851249208, .negSucc 7074840881, .ofNat 13788924797, .negSucc 22680792969, .ofNat 32445727055, .negSucc 40986130413, .ofNat 46096939828, .negSucc 46350586123, .ofNat 41711076826, .negSucc 33530148063, .ofNat 23940828550, .negSucc 15005089393, .ofNat 8058824463, .negSucc 3506875008, .ofNat 1029332332, .ofNat 27793934, .negSucc 309697019, .ofNat 273838077, .negSucc 166139080, .ofNat 80524432, .negSucc 32538294, .ofNat 11099738, .negSucc 3193203, .ofNat 766696, .negSucc 150573, .ofNat 23376, .negSucc 2703, .ofNat 208, .negSucc 7]
noncomputable def poly4_39_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 71, .ofNat 1272, .negSucc 14687, .ofNat 124582, .negSucc 827070, .ofNat 4472004, .negSucc 20235333, .ofNat 78136623, .negSucc 261272210, .ofNat 765109352, .negSucc 1979676079, .ofNat 4557993311, .negSucc 9391495495, .ofNat 17397488910, .negSucc 29085502327, .ofNat 44022535129, .negSucc 60485861462, .ofNat 75625719110, .negSucc 86250378458, .ofNat 89964935291, .negSucc 86102002059, .ofNat 75933367983, .negSucc 62057745149, .ofNat 47339480272, .negSucc 33979029659, .ofNat 23110463471, .negSucc 14936146516, .ofNat 9126747735, .negSucc 5189206107, .ofNat 2661921340, .negSucc 1161357441, .ofNat 369041224, .negSucc 21659317, .negSucc 83685416, .ofNat 83622683, .negSucc 54246639, .ofNat 27753621, .negSucc 11772804, .ofNat 4201470, .negSucc 1261280, .ofNat 315400, .negSucc 64425, .ofNat 10396, .negSucc 1249, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 109, .ofNat 1980, .negSucc 23303, .ofNat 201562, .negSucc 1365221, .ofNat 7535624, .negSucc 34830795, .ofNat 137484868, .negSucc 470310606, .ofNat 1410206001, .negSucc 3739604470, .ofNat 8832907322, .negSucc 18689398125, .ofNat 35586901780, .negSucc 61203088527, .ofNat 95341912363, .negSucc 134819727181, .ofNat 173311903585, .negSucc 202710131775, .ofNat 215759280650, .negSucc 208860868590, .ofNat 183605019714, .negSucc 146173174210, .ofNat 104920094185, .negSucc 67408674644, .ofNat 38304767571, .negSucc 18852108295, .ofNat 7709695177, .negSucc 2363231191, .ofNat 339286400, .ofNat 155515807, .negSucc 136148804, .ofNat 39613786, .ofNat 13158931, .negSucc 23742406, .ofNat 17000575, .negSucc 8627848, .ofNat 3439974, .negSucc 1111098, .ofNat 292040, .negSucc 61721, .ofNat 10188, .negSucc 1241, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 148, .ofNat 2726, .negSucc 32627, .ofNat 287158, .negSucc 1980354, .ofNat 11137467, .negSucc 52491145, .ofNat 211443127, .negSucc 738819565, .ofNat 2265143544, .negSucc 6148906124, .ofNat 14886772469, .negSucc 32334240532, .ofNat 63309798178, .negSucc 112183319769, .ofNat 180474957504, .negSucc 264266855345, .ofNat 352910146218, .negSucc 430435738642, .ofNat 479923400598, .negSucc 489333514103, .ofNat 456110332168, .negSucc 388207003555, .ofNat 301006356096, .negSucc 211758211554, .ofNat 134236029272, .negSucc 75774416977, .ofNat 37273267720, .negSucc 15274200885, .ofNat 4617003117, .negSucc 495932904, .negSucc 538948701, .ofNat 477223338, .negSucc 220163637, .ofNat 49304826, .ofNat 16813938, .negSucc 26070488, .ofNat 17436392, .negSucc 8479679, .ofNat 3298354, .negSucc 1054666, .ofNat 277718, .negSucc 59315, .ofNat 9940, .negSucc 1229, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 636, .negSucc 7343, .ofNat 62291, .negSucc 413532, .ofNat 2235915, .negSucc 10116181, .ofNat 39051752, .negSucc 130500523, .ofNat 381686131, .negSucc 985307665, .ofNat 2259225030, .negSucc 4622118557, .ofNat 8461297811, .negSucc 13872028388, .ofNat 20336757579, .negSucc 26521358934, .ofNat 30406861245, .negSucc 29866344991, .ofNat 23546302315, .negSucc 11658159763, .negSucc 3776578827, .ofNat 19457311534, .negSucc 31930440399, .ofNat 38791985114, .negSucc 39407855201, .ofNat 34872049178, .negSucc 27329689407, .ofNat 19071104650, .negSucc 11818461946, .ofNat 6428238347, .negSucc 2984348338, .ofNat 1102225729, .negSucc 248081881, .negSucc 45843151, .ofNat 94878439, .negSucc 68217131, .ofNat 35529655, .negSucc 14933679, .ofNat 5223185, .negSucc 1529142, .ofNat 372012, .negSucc 73823, .ofNat 11558, .negSucc 1345, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 636, .negSucc 7342, .ofNat 62253, .negSucc 412823, .ofNat 2227263, .negSucc 10038568, .ofNat 38506360, .negSucc 127376341, .ofNat 366696027, .negSucc 923874399, .ofNat 2041008740, .negSucc 3942692648, .ofNat 6590616151, .negSucc 9285290906, .ofNat 10265360631, .negSucc 6627878888, .negSucc 5068543343, .ofNat 27409395638, .negSucc 60358810260, .ofNat 100047558355, .negSucc 139074823383, .ofNat 168623467602, .negSucc 181623875946, .ofNat 175442857240, .negSucc 152722291396, .ofNat 120013057475, .negSucc 85054226896, .ofNat 54134874296, .negSucc 30654996028, .ofNat 15143235346, .negSucc 6234423017, .ofNat 1859362571, .negSucc 112408790, .negSucc 361799108, .ofNat 349743787, .negSucc 223021791, .ofNat 114987814, .negSucc 50639236, .ofNat 19408201, .negSucc 6496759, .ofNat 1887331, .negSucc 468283, .ofNat 96551, .negSucc 15839, .ofNat 1929, .negSucc 153, .ofNat 6]
noncomputable def poly4_39_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 637, .negSucc 7381, .ofNat 63000, .negSucc 422185, .ofNat 2313566, .negSucc 10662280, .ofNat 42184513, .negSucc 145566936, .ofNat 443649608, .negSucc 1206518710, .ofNat 2952780114, .negSucc 6549584645, .ofNat 13245316544, .negSucc 24542686350, .ofNat 41836084095, .negSucc 65820217080, .ofNat 95818016031, .negSucc 129313617767, .ofNat 162013070022, .negSucc 188613282453, .ofNat 204154418721, .negSucc 205502881665, .ofNat 192363338031, .negSucc 167375055947, .ofNat 135250919422, .negSucc 101343134539, .ofNat 70229481037, .negSucc 44815613533, .ofNat 26140993531, .negSucc 13756369330, .ofNat 6367090242, .negSucc 2446160217, .ofNat 646094150, .ofNat 20700409, .negSucc 174046802, .ofNat 146686353, .negSucc 86260724, .ofNat 40974171, .negSucc 16354186, .ofNat 5540915, .negSucc 1589052, .ofNat 381256, .negSucc 74929, .ofNat 11650, .negSucc 1349, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 34, .ofNat 598, .negSucc 6635, .ofNat 53676, .negSucc 336588, .ofNat 1698398, .negSucc 7059837, .ofNat 24517449, .negSucc 71553529, .ofNat 174786108, .negSucc 349723451, .ofNat 535320638, .negSucc 465079947, .negSucc 499483323, .ofNat 3466907580, .negSucc 9874110813, .ofNat 20975618207, .negSucc 37039402178, .ofNat 56614695353, .negSucc 76390978870, .ofNat 91977401579, .negSucc 99421413443, .ofNat 96770952347, .negSucc 84861001525, .ofNat 66909784376, .negSucc 47179335271, .ofNat 29430540503, .negSucc 15895759587, .ofNat 7083662367, .negSucc 2251597507, .ofNat 126305237, .ofNat 504370690, .negSucc 496566021, .ofNat 319608533, .negSucc 163691978, .ofNat 70327566, .negSucc 25794452, .ofNat 8102244, .negSucc 2167854, .ofNat 487830, .negSucc 90353, .ofNat 13300, .negSucc 1465, .ofNat 108, .negSucc 3]
noncomputable def poly4_39_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 73, .ofNat 1344, .negSucc 15959, .ofNat 139272, .negSucc 951721, .ofNat 5300241, .negSucc 24720187, .ofNat 98475707, .negSucc 340062452, .ofNat 1029723021, .negSucc 2759017963, .ofNat 6589126818, .negSucc 14109544428, .ofNat 27221456176, .negSucc 47504911421, .ofNat 75228319388, .negSucc 108375797023, .ofNat 142298902029, .negSucc 170492323908, .ofNat 186474414791, .negSucc 186076784029, .ofNat 169072734624, .negSucc 139318742095, .ofNat 103336685302, .negSucc 68049628379, .ofNat 38718172465, .negSucc 17866406301, .ofNat 5383884757, .ofNat 558668487, .negSucc 2371077870, .ofNat 2167083225, .negSucc 1353348843, .ofNat 626458367, .negSucc 188829296, .negSucc 1043715, .ofNat 49563362, .negSucc 42157764, .ofNat 24010834, .negSucc 10760083, .ofNat 3963782, .negSucc 1213774, .ofNat 307582, .negSucc 63427, .ofNat 10308, .negSucc 1245, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 112, .ofNat 2090, .negSucc 25283, .ofNat 224868, .negSucc 1566853, .ofNat 8902050, .negSucc 42379975, .ofNat 172427958, .negSucc 608524804, .ofNat 1884381632, .negSucc 5166983775, .ofNat 12637756676, .negSucc 27737391164, .ofNat 54898545819, .negSucc 98383858990, .ofNat 160185369855, .negSucc 237617365104, .ofNat 321886175711, .negSucc 398960921376, .ofNat 453149822891, .negSucc 472251742549, .ofNat 451982111318, .negSucc 397488181379, .ofNat 321236834036, .negSucc 238446063223, .ofNat 162315095134, .negSucc 101013693924, .ofNat 57137034058, .negSucc 29057436167, .ofNat 13007968217, .negSucc 4891587937, .ofNat 1346078676, .negSucc 86884710, .negSucc 207019794, .ofNat 184267890, .negSucc 106005196, .ofNat 48554647, .negSucc 18658359, .ofNat 6104423, .negSucc 1698788, .ofNat 397732, .negSucc 76719, .ofNat 11774, .negSucc 1353, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 152, .ofNat 2875, .negSucc 35353, .ofNat 319788, .negSucc 2267581, .ofNat 13118989, .negSucc 63641500, .ofNat 264038729, .negSucc 950924855, .ofNat 3007380279, .negSucc 8428805766, .ofNat 21090076794, .negSucc 47394856111, .ofNat 96131541074, .negSucc 176704817294, .ofNat 295350544537, .negSucc 450129509894, .ofNat 626953610288, .negSucc 799532995488, .ofNat 934952668537, .negSucc 1003720496542, .ofNat 990180366746, .negSucc 898285285806, .ofNat 749831352862, .negSucc 576179964170, .ofNat 407699762777, .negSucc 265687034779, .ofNat 159413742654, .negSucc 87952817007, .ofNat 44459296786, .negSucc 20403533296, .ofNat 8313004355, .negSucc 2832344640, .ofNat 646998289, .ofNat 63640190, .negSucc 198945425, .ofNat 157157937, .negSucc 90560683, .ofNat 42931294, .negSucc 17266458, .ofNat 5920308, .negSucc 1718652, .ofNat 416022, .negSucc 81961, .ofNat 12660, .negSucc 1441, .ofNat 108, .negSucc 3]
noncomputable def poly4_39_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 672, .negSucc 7979, .ofNat 69636, .negSucc 475860, .ofNat 2650123, .negSucc 12360180, .ofNat 49239339, .negSucc 170047802, .ofNat 514997374, .negSucc 1380380566, .ofNat 3299117718, .negSucc 7074690497, .ofNat 13685084980, .negSucc 23992906546, .ofNat 38295403971, .negSucc 55894126990, .ofNat 74954250352, .negSucc 92843900000, .ofNat 106886549997, .negSucc 115181424984, .ofNat 117071348479, .negSucc 113055355713, .ofNat 104301675081, .negSucc 92133831057, .ofNat 77779942808, .negSucc 62397216595, .ofNat 47165567180, .negSucc 33249914061, .ofNat 21604786190, .negSucc 12754830932, .ofNat 6704581196, .negSucc 3029695314, .ofNat 1086071308, .negSucc 225963103, .negSucc 60984075, .ofNat 103048320, .negSucc 71967782, .ofNat 37014271, .negSucc 15436916, .ofNat 5366965, .negSucc 1562972, .ofNat 378344, .negSucc 74713, .ofNat 11642, .negSucc 1349, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 672, .negSucc 7978, .ofNat 69597, .negSucc 475114, .ofNat 2640800, .negSucc 12274620, .ofNat 48624841, .negSucc 166453271, .ofNat 497398816, .negSucc 1306830801, .ofNat 3032807764, .negSucc 6229661223, .ofNat 11313905499, .negSucc 18066200374, .ofNat 25022670996, .negSucc 29135773705, .ofNat 26206371203, .negSucc 12355383575, .negSucc 13822207064, .ofNat 49470865808, .negSucc 87303450471, .ofNat 117638082797, .negSucc 131980694484, .ofNat 126447182798, .negSucc 103264940059, .ofNat 69630684554, .negSucc 34643318891, .ofNat 5939439697, .ofNat 12450827413, .negSucc 20398396832, .ofNat 20491403126, .negSucc 16291183017, .ofNat 10891389691, .negSucc 6210943972, .ofNat 2984682690, .negSucc 1148652630, .ofNat 293864304, .ofNat 10353943, .negSucc 70657741, .ofNat 53713549, .negSucc 28013006, .ofNat 11591663, .negSucc 3956187, .ofNat 1122496, .negSucc 262793, .ofNat 49764, .negSucc 7358, .ofNat 800, .negSucc 56, .ofNat 2]
noncomputable def poly4_39_s40 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 673, .negSucc 8018, .ofNat 70382, .negSucc 485183, .ofNat 2735682, .negSucc 12974641, .ofNat 52833200, .negSucc 187638449, .ofNat 588478671, .negSucc 1646227583, .ofNat 4141601955, .negSucc 9434179103, .ofNat 19566027982, .negSucc 37110726291, .ofNat 64595121075, .negSucc 103443931352, .ofNat 152662095887, .negSucc 207787140566, .ofNat 260813853766, .negSucc 301599746515, .ofNat 320644191008, .negSucc 312335751672, .ofNat 277260150510, .negSucc 222378032996, .ofNat 158828303196, .negSucc 98286495927, .ofNat 49495538575, .negSucc 16374475566, .negSucc 1816585912, .ofNat 8799475789, .negSucc 9164216352, .ofNat 6760956824, .negSucc 4001439471, .ofNat 1940519062, .negSucc 746523317, .ofNat 196346274, .negSucc 4994230, .negSucc 32835818, .ofNat 24756319, .negSucc 12134214, .ofNat 4611171, .negSucc 1419156, .ofNat 356356, .negSucc 72165, .ofNat 11442, .negSucc 1341, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s41 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 35, .ofNat 633, .negSucc 7233, .ofNat 60312, .negSucc 390263, .ofNat 2034955, .negSucc 8757737, .ofNat 31572275, .negSucc 96034395, .ofNat 246133874, .negSucc 523585307, .ofNat 881658242, .negSucc 990185799, .negSucc 59714887, .ofNat 4016687384, .negSucc 13414790937, .ofNat 30901708297, .negSucc 57903167857, .ofNat 93084413120, .negSucc 131517498895, .ofNat 165409259048, .negSucc 186504483685, .ofNat 189218478299, .negSucc 172922664475, .ofNat 142151009266, .negSucc 104650311885, .ofNat 68376458447, .negSucc 38959673444, .ofNat 18649361839, .negSucc 6787804848, .ofNat 1127843635, .ofNat 841861644, .negSucc 1080101118, .ofNat 759585691, .negSucc 410355491, .ofNat 183390293, .negSucc 69432485, .ofNat 22395186, .negSucc 6127754, .ofNat 1405100, .negSucc 264303, .ofNat 39380, .negSucc 4377, .ofNat 324, .negSucc 11]
noncomputable def poly4_39_s42 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 75, .ofNat 1418, .negSucc 17303, .ofNat 155232, .negSucc 1090991, .ofNat 6251894, .negSucc 30019262, .ofNat 123183045, .negSucc 438434409, .ofNat 1369131855, .negSucc 3785399526, .ofNat 9333912250, .negSucc 20647213819, .ofNat 41170944983, .negSucc 74293895827, .ofNat 121711310626, .negSucc 181483834480, .ofNat 246807298621, .negSucc 306603904481, .ofNat 348350512360, .negSucc 362292097779, .ofNat 345139671975, .negSucc 301354112138, .ofNat 241327798435, .negSucc 177446853801, .ofNat 120036682397, .negSucc 74955899432, .ofNat 43430494745, .negSucc 23504225764, .ofNat 11944875972, .negSucc 5684044222, .ofNat 2469929938, .negSucc 903940298, .ofNat 201871245, .ofNat 60982383, .negSucc 117744737, .ofNat 95711558, .negSucc 57989426, .ofNat 28766342, .negSucc 12010492, .ofNat 4248976, .negSucc 1269098, .ofNat 316398, .negSucc 64513, .ofNat 10400, .negSucc 1249, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s43 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 115, .ofNat 2203, .negSucc 27373, .ofNat 250152, .negSucc 1791719, .ofNat 10468834, .negSucc 51280821, .ofNat 214794378, .negSucc 780840468, .ofNat 2492177107, .negSucc 7047500383, .ofNat 17787567148, .negSucc 40309902957, .ofNat 82420851267, .negSucc 152660158896, .ofNat 256975360163, .negSucc 394162365995, .ofNat 552047815256, .negSucc 707092552143, .ofNat 829171858252, .negSucc 890721154975, .ofNat 876602260559, .negSucc 789954069684, .ofNat 651015027961, .negSucc 489539331619, .ofNat 334643863964, .negSucc 206727136140, .ofNat 114293909925, .negSucc 55619239640, .ofNat 23080894586, .negSucc 7594105529, .ofNat 1529849269, .ofNat 204779901, .negSucc 382782385, .ofNat 210722745, .negSucc 69103858, .ofNat 7811665, .ofNat 6970064, .negSucc 5963399, .ofNat 2852284, .negSucc 1005406, .ofNat 277042, .negSucc 60135, .ofNat 10076, .negSucc 1237, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s44 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 156, .ofNat 3028, .negSucc 38228, .ofNat 355142, .negSucc 2587367, .ofNat 15386502, .negSucc 76759322, .ofNat 327667342, .negSucc 1214859128, .ofNat 3957642972, .negSucc 11432768876, .ofNat 29504126463, .negSucc 68430534705, .ofNat 143352554076, .negSucc 272348856005, .ofNat 470843662485, .negSucc 742787787168, .ofNat 1071695423138, .negSucc 1416709997052, .ofNat 1718298553398, .negSucc 1914079635783, .ofNat 1959437281448, .negSucc 1843729132078, .ofNat 1594148688586, .negSucc 1265393323822, .ofNat 920464330428, .negSucc 611681275606, .ofNat 369424188904, .negSucc 201000501705, .ofNat 97006765392, .negSucc 40294737299, .ofNat 13425940377, .negSucc 2789328843, .negSucc 369173750, .ofNat 761027166, .negSucc 468413889, .ofNat 189648825, .negSucc 47676256, .negSucc 575586, .ofNat 8649613, .negSucc 5857725, .ofNat 2634368, .negSucc 916362, .ofNat 255072, .negSucc 56595, .ofNat 9728, .negSucc 1221, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s45 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 709, .negSucc 8651, .ofNat 77616, .negSucc 545495, .ofNat 3125947, .negSucc 15009628, .ofNat 61591436, .negSucc 219215736, .ofNat 684549650, .negSucc 1892567221, .ofNat 4666111515, .negSucc 10319223193, .ofNat 20566428568, .negSucc 37076322915, .ofNat 60628730171, .negSucc 90102912958, .ofNat 121812366866, .negSucc 149772120180, .ofNat 167159756234, .negSucc 168594072291, .ofNat 152275810558, .negSucc 120936936649, .ofNat 81067784719, .negSucc 40746079123, .ofNat 7057517294, .ofNat 15802623720, .negSucc 27114337199, .ofNat 28951824524, .negSucc 24796007867, .ofNat 18134735664, .negSucc 11542119097, .ofNat 6382891371, .negSucc 3000502759, .ofNat 1124344507, .negSucc 263222805, .negSucc 37673270, .ofNat 91127788, .negSucc 66732515, .ofNat 35026418, .negSucc 14789899, .ofNat 5189355, .negSucc 1522810, .ofNat 371122, .negSucc 73739, .ofNat 11554, .negSucc 1345, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s46 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 709, .negSucc 8650, .ofNat 77576, .negSucc 544710, .ofNat 3115877, .negSucc 14914707, .ofNat 60890673, .negSucc 214998200, .ofNat 663281518, .negSucc 1800903170, .ofNat 4323378191, .negSucc 9194544363, .ofNat 17297606888, .negSucc 28599509174, .ofNat 40898578054, .negSucc 48686425243, .ofNat 43099610723, .negSucc 13914719120, .negSucc 46300146046, .ofNat 137239071707, .negSucc 247709819087, .ofNat 356760464536, .negSucc 439678985470, .ofNat 476694526347, .negSucc 460331673246, .ofNat 397795833191, .negSucc 307378667763, .ofNat 211006724069, .negSucc 126738273779, .ofNat 64391473492, .negSucc 25306828248, .ofNat 5086475346, .ofNat 2797604102, .negSucc 4239172610, .ofNat 3234073008, .negSucc 1860195526, .ofNat 866629883, .negSucc 327655662, .ofNat 94969309, .negSucc 16333888, .negSucc 2108045, .ofNat 3207572, .negSucc 1600572, .ofNat 557661, .negSucc 150402, .ofNat 31995, .negSucc 5275, .ofNat 640, .negSucc 50, .ofNat 2]
noncomputable def poly4_39_s47 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 710, .negSucc 8691, .ofNat 78401, .negSucc 555565, .ofNat 3220868, .negSucc 15710393, .ofNat 65809047, .negSucc 240485243, .ofNat 776230121, .negSucc 2235444128, .ofNat 5791770274, .negSucc 13593477928, .ofNat 29068392742, .negSucc 56905627481, .ofNat 102383123970, .negSucc 169822701798, .ofNat 260318397063, .negSucc 369425373678, .ofNat 485945487565, .negSucc 592926434305, .ofNat 671270543484, .negSucc 705103452847, .ofNat 686917450897, .negSucc 620244252693, .ofNat 518566697175, .negSucc 400912471297, .ofNat 286089592537, .negSucc 187947091143, .ofNat 113228508658, .negSucc 62157131275, .ofNat 30733146509, .negSucc 13362502748, .ofNat 4811810988, .negSucc 1151735305, .negSucc 121129576, .ofNat 391093486, .negSucc 325727386, .ofNat 200111259, .negSucc 102478576, .ofNat 45194143, .negSucc 17283930, .ofNat 5710811, .negSucc 1613952, .ofNat 384020, .negSucc 75137, .ofNat 11658, .negSucc 1349, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s48 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 36, .ofNat 669, .negSucc 7866, .ofNat 67546, .negSucc 450575, .ofNat 2425220, .negSucc 10792724, .ofNat 40330511, .negSucc 127611682, .ofNat 342204853, .negSucc 769924945, .ofNat 1406167802, .negSucc 1875229889, .ofNat 940685698, .ofNat 4051090760, .negSucc 17381181841, .ofNat 44242726691, .negSucc 88752896878, .ofNat 151099433506, .negSucc 225171596427, .ofNat 298414933272, .negSucc 354872864135, .ofNat 380617293322, .negSucc 369115030266, .ofNat 323782963139, .negSucc 256421097787, .ofNat 182465578095, .negSucc 115569549219, .ofNat 63975661930, .negSucc 29767226803, .ofNat 10463103510, .negSucc 1536041100, .negSucc 1458166571, .ofNat 1760522403, .negSucc 1226530046, .ofNat 666690805, .negSucc 303452030, .ofNat 118517205, .negSucc 40024451, .ofNat 11675199, .negSucc 2919988, .ofNat 617564, .negSucc 108031, .ofNat 15090, .negSucc 1585, .ofNat 112, .negSucc 3]
noncomputable def poly4_39_s49 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 77, .ofNat 1494, .negSucc 18721, .ofNat 172536, .negSucc 1246223, .ofNat 7342888, .negSucc 36271225, .ofNat 153203474, .negSucc 561630304, .ofNat 1807670015, .negSucc 5155185000, .ofNat 13122653235, .negSucc 29995358601, .ofNat 61869616230, .negSucc 115624896432, .ofNat 196437678224, .negSucc 304217065290, .ofNat 430411415033, .negSucc 557278603534, .ofNat 661141738298, .negSucc 719258836479, .ofNat 717690870796, .negSucc 656503630792, .ofNat 549719275155, .negSucc 420102281199, .ofNat 291422996079, .negSucc 181723700277, .ofNat 100015073512, .negSucc 46754516823, .ofNat 16770092242, .negSucc 2754297864, .negSucc 2068231157, .ofNat 2616491770, .negSucc 1777935965, .ofNat 876270047, .negSucc 305530318, .ofNat 45104480, .ofNat 33731700, .negSucc 37402256, .ofNat 22760425, .negSucc 10474889, .ofNat 3908458, .negSucc 1204958, .ofNat 306496, .negSucc 63335, .ofNat 10304, .negSucc 1245, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s50 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 118, .ofNat 2319, .negSucc 29576, .ofNat 277526, .negSucc 2041871, .ofNat 12260556, .negSucc 61749725, .ofNat 266076404, .negSucc 995648402, .ofNat 3273129870, .negSucc 9540406820, .ofNat 24838932556, .negSucc 58114643409, .ofNat 122795999108, .negSucc 235296095880, .ofNat 410257764973, .negSucc 652731594841, .ofNat 949850550216, .negSucc 1266596092959, .ofNat 1550018955340, .negSucc 1742831899243, .ofNat 1802003826000, .negSucc 1714187923552, .ofNat 1500485320659, .negSucc 1208264347035, .ofNat 894326761224, .negSucc 607488294498, .ofNat 377622698984, .negSucc 213769967623, .ofNat 109275364812, .negSucc 49659509914, .ofNat 19429405424, .negSucc 6032886712, .ofNat 1050181001, .ofNat 330857829, .negSucc 460391543, .ofNat 298084752, .negSucc 147589779, .ofNat 61249607, .negSucc 21910498, .ofNat 6797805, .negSucc 1819478, .ofNat 414316, .negSucc 78417, .ofNat 11890, .negSucc 1357, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s51 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 160, .ofNat 3185, .negSucc 41256, .ofNat 393371, .negSucc 2942509, .ofNat 17973872, .negSucc 92145893, .ofNat 404427832, .negSucc 1542539358, .ofNat 5172606557, .negSucc 15391074011, .ofNat 40940312509, .negSucc 97949417266, .ofNat 211837486982, .negSucc 415875253191, .ofNat 743680020854, .negSucc 1214843149000, .ofNat 1817175477570, .negSucc 2493793117235, .ofNat 3144785159175, .negSucc 3648565299809, .ofNat 3898110446528, .negSucc 3837629995367, .ofNat 3482614341139, .negSucc 2913509962491, .ofNat 2246475647461, .negSucc 1595561002554, .ofNat 1042810986461, .negSucc 626101279139, .ofNat 344373325054, .negSucc 172706851093, .ofNat 78288770460, .negSucc 31505866495, .ofNat 10776175245, .negSucc 2718315763, .ofNat 114944209, .ofNat 452234441, .negSucc 403779619, .ofNat 247143034, .negSucc 124842364, .ofNat 54340027, .negSucc 20552398, .ofNat 6722598, .negSucc 1879602, .ofNat 441388, .negSucc 84893, .ofNat 12880, .negSucc 1449, .ofNat 108, .negSucc 3]
noncomputable def poly4_39_s52 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 747, .negSucc 9360, .ofNat 86268, .negSucc 623111, .ofNat 3671444, .negSucc 18135612, .ofNat 76601740, .negSucc 280815256, .ofNat 903836792, .negSucc 2577612398, .ofNat 6561489456, .negSucc 14998721478, .ofNat 30940236784, .negSucc 57836098393, .ofNat 98306721698, .negSucc 152391223476, .ofNat 216001897828, .negSucc 280620497523, .ofNat 334957906587, .negSucc 368324522289, .ofNat 374343785540, .negSucc 353189710113, .ofNat 311194488912, .negSucc 258103109918, .ofNat 203493023433, .negSucc 154111150145, .ofNat 113062822204, .negSucc 80610959251, .ofNat 55619473374, .negSucc 36719964587, .ofNat 22817498025, .negSucc 13076520757, .ofNat 6733773751, .negSucc 2991422115, .ofNat 1048811606, .negSucc 202652298, .negSucc 72904607, .ofNat 108283587, .negSucc 73955635, .ofNat 37661288, .negSucc 15614526, .ofNat 5407127, .negSucc 1570194, .ofNat 379318, .negSucc 74801, .ofNat 11646, .negSucc 1349, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s53 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 747, .negSucc 9359, .ofNat 86227, .negSucc 622286, .ofNat 3660589, .negSucc 18030622, .ofNat 75806094, .negSucc 275897662, .ofNat 878359631, .negSucc 2464755258, .ofNat 6127607809, .negSucc 13534182929, .ofNat 26560075876, .negSucc 46143075897, .ofNat 70278683928, .negSucc 91775296614, .ofNat 97258055425, .negSucc 69256864029, .negSucc 7738391267, .ofNat 138705895196, .negSucc 311002891960, .ofNat 493534780816, .negSucc 644620518739, .ofNat 726313303629, .negSucc 718759550529, .ofNat 627507956049, .negSucc 480274292377, .ofNat 315280727515, .negSucc 167321032368, .ofNat 57880085776, .ofNat 7542395997, .negSucc 35803324612, .ofNat 39580190246, .negSucc 31421745319, .ofNat 20336406672, .negSucc 11055822189, .ofNat 4999965204, .negSucc 1770172597, .ofNat 378479670, .ofNat 64677796, .negSucc 126479336, .ofNat 84934128, .negSucc 41205242, .ofNat 16105512, .negSucc 5229086, .ofNat 1417285, .negSucc 317833, .ofNat 57763, .negSucc 8209, .ofNat 859, .negSucc 58, .ofNat 2]
noncomputable def poly4_39_s54 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 38, .ofNat 748, .negSucc 9401, .ofNat 87093, .negSucc 633966, .ofNat 3776434, .negSucc 18931259, .ofNat 81519371, .negSucc 306293085, .ofNat 1016701771, .negSucc 3011561249, .ofNat 8026476529, .negSucc 19381307467, .ofNat 42644173801, .negSucc 85905834567, .ofNat 159059878244, .negSucc 271528549165, .ofNat 428357449491, .negSucc 625531400918, .ofNat 846394724019, .negSucc 1061527428638, .ofNat 1233684143766, .negSucc 1327347390371, .ofNat 1319897393578, .negSucc 1209840154876, .ofNat 1018204880682, .negSucc 782118807490, .ofNat 543204391661, .negSucc 335729125646, .ofNat 179098522800, .negSucc 76715020929, .ofNat 20117084807, .ofNat 4601189393, .negSucc 11113362188, .ofNat 9610660990, .negSucc 6063088110, .ofNat 3078135866, .negSucc 1268596978, .ofNat 401451764, .negSucc 74636988, .negSucc 12397994, .ofNat 19606603, .negSucc 11034574, .ofNat 4416375, .negSucc 1391492, .ofNat 353384, .negSucc 71949, .ofNat 11434, .negSucc 1341, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s55 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 37, .ofNat 706, .negSucc 8535, .ofNat 75413, .negSucc 518121, .ofNat 2875796, .negSucc 13217943, .ofNat 51123204, .negSucc 167941695, .ofNat 469811524, .negSucc 1112093215, .ofNat 2175886984, .negSucc 3280473439, .ofNat 2812529740, .ofNat 3120619848, .negSucc 21457584113, .ofNat 61674205013, .negSucc 133069396113, .ofNat 239904309661, .negSucc 376159177405, .ofNat 523016845288, .negSucc 651799622079, .ofNat 732531036056, .negSucc 744837992251, .ofNat 685924105914, .negSucc 571494771529, .ofNat 429266899247, .negSucc 288596319552, .ofNat 171311793822, .negSucc 87376262087, .ofNat 35900270198, .negSucc 9451689584, .negSucc 1172184580, .ofNat 3682485166, .negSucc 3066216856, .ofNat 1836631988, .negSucc 897197815, .ofNat 371339984, .negSucc 131852123, .ofNat 40198140, .negSucc 10452843, .ofNat 2286968, .negSucc 411715, .ofNat 58848, .negSucc 6287, .ofNat 448, .negSucc 15]
noncomputable def poly4_39_s56 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 79, .ofNat 1572, .negSucc 20215, .ofNat 191258, .negSucc 1418759, .ofNat 8589112, .negSucc 43614111, .ofNat 189474631, .negSucc 714832612, .ofNat 2369287470, .negSucc 6962751265, .ofNat 18277184617, .negSucc 43114670378, .ofNat 91850742300, .negSucc 177443055235, .ofNat 311902519035, .negSucc 500222271744, .ofNat 733606560140, .negSucc 985569736636, .ofNat 1214552941401, .negSucc 1374213253321, .ofNat 1428333480936, .negSucc 1363935400547, .ofNat 1196213059269, .negSucc 962784191773, .ofNat 710197648316, .negSucc 479207236476, .ofNat 295007655342, .negSucc 165140911001, .ofNat 83704812752, .negSucc 38203399601, .ofNat 15560689037, .negSucc 5537482390, .ofNat 1595934271, .negSucc 229541496, .negSucc 164641456, .ofNat 223831601, .negSucc 179724595, .ofNat 116298728, .negSucc 63995343, .ofNat 30301945, .negSucc 12351010, .ofNat 4313116, .negSucc 1279000, .ofNat 317576, .negSucc 64609, .ofNat 10404, .negSucc 1249, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s57 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 121, .ofNat 2438, .negSucc 31895, .ofNat 307103, .negSucc 2319397, .ofNat 14302428, .negSucc 74010279, .ofNat 327826060, .negSucc 1261723602, .ofNat 4268764717, .negSucc 12813424396, .ofNat 34378610047, .negSucc 82949710941, .ofNat 180893469214, .negSucc 358026850105, .ofNat 645338775137, .negSucc 1062367113901, .ofNat 1600988276375, .negSucc 2212806274211, .ofNat 2809159322740, .negSucc 3279096309639, .ofNat 3521896839228, .negSucc 3481511339087, .ofNat 3167041650903, .negSucc 2649233444681, .ofNat 2034881120805, .negSucc 1431671490082, .ofNat 918993699089, .negSucc 534791013689, .ofNat 279188514378, .negSucc 128359644141, .ofNat 50104405540, .negSucc 15156841511, .ofNat 2375250369, .ofNat 918420116, .negSucc 1053896674, .ofNat 577911356, .negSucc 224505303, .ofNat 62091208, .negSucc 8977034, .negSucc 2017878, .ofNat 2038212, .negSucc 868132, .ofNat 258760, .negSucc 58321, .ofNat 9956, .negSucc 1233, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s58 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 164, .ofNat 3346, .negSucc 44441, .ofNat 434628, .negSucc 3335880, .ofNat 20916382, .negSucc 110119763, .ofNat 496573657, .negSucc 1946966023, .ofNat 6715133028, .negSucc 20563576112, .ofNat 56330724358, .negSucc 138886312606, .ofNat 309772148151, .negSucc 627658341973, .ofNat 1159381430936, .negSucc 1958035667491, .ofNat 3030806927224, .negSucc 4308276327542, .ofNat 5633190579366, .negSucc 6783573850260, .ofNat 7530488635710, .negSucc 7711146912599, .ofNat 7285780754666, .negSucc 6351387783156, .ofNat 5106017659870, .negSucc 3781418656805, .ofNat 2574956592496, .negSucc 1607206743650, .ofNat 914798015664, .negSucc 470714118191, .ofNat 215590273152, .negSucc 85226544172, .ofNat 26991444466, .negSucc 5138470856, .negSucc 1015256707, .ofNat 1681675497, .negSucc 1061842334, .ofNat 484468116, .negSucc 171943034, .ofNat 45114827, .negSucc 6045059, .negSucc 1769495, .ofNat 1671128, .negSucc 730046, .ofNat 226774, .negSucc 53443, .ofNat 9500, .negSucc 1213, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s59 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 39, .ofNat 786, .negSucc 10107, .ofNat 95629, .negSucc 709379, .ofNat 4294556, .negSucc 21807055, .ofNat 94737316, .negSucc 357416321, .ofNat 1184643965, .negSucc 3481377785, .ofNat 9138606328, .negSucc 21557400215, .ofNat 45925571493, .negSucc 88721750155, .ofNat 155949473182, .negSucc 250096276563, .ofNat 366733540958, .negSucc 492535777348, .ofNat 606542393634, .negSucc 685256398704, .ofNat 710097614066, .negSucc 674059592963, .ofNat 584407236120, .negSucc 460107831287, .ofNat 325306887276, .negSucc 201914746563, .ofNat 104317715778, .negSucc 37693998331, .negSucc 446688349, .ofNat 17027867804, .negSucc 20113245506, .ofNat 16600334004, .negSucc 11191236717, .ofNat 6391972015, .negSucc 3076035660, .ofNat 1184915014, .negSucc 298454142, .negSucc 20517471, .ofNat 83904668, .negSucc 64097645, .ofNat 34201791, .negSucc 14572127, .ofNat 5141971, .negSucc 1514614, .ofNat 370060, .negSucc 73647, .ofNat 11550, .negSucc 1345, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s60 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 39, .ofNat 786, .negSucc 10106, .ofNat 95587, .negSucc 708513, .ofNat 4282876, .negSucc 21691210, .ofNat 93836679, .negSucc 351703043, .ofNat 1154248505, .negSucc 3343034977, .ofNat 8591792498, .negSucc 19658464291, .ofNat 40077998431, .negSucc 72635227149, .ofNat 116175799991, .negSucc 161273383843, .ofNat 186843058723, .negSucc 161042899996, .ofNat 49275938576, .ofNat 171091322122, .negSucc 494542109714, .ofNat 878483671611, .negSucc 1249090802363, .ofNat 1522752753636, .negSucc 1635133062347, .ofNat 1564534155643, .negSucc 1338401798815, .ofNat 1020455228470, .negSucc 685706424201, .ofNat 395625083625, .negSucc 183587351274, .ofNat 53894977128, .ofNat 9186886651, .negSucc 29132874075, .ofNat 27373183385, .negSucc 18529067808, .ofNat 10094233739, .negSucc 4496998007, .ofNat 1572765216, .negSucc 357947175, .negSucc 15176138, .ofNat 70708285, .negSucc 46520860, .ofNat 20913657, .negSucc 7387320, .ofNat 2125349, .negSucc 500231, .ofNat 95034, .negSucc 14125, .ofNat 1550, .negSucc 111, .ofNat 4]
noncomputable def poly4_39_s61 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 39, .ofNat 787, .negSucc 10149, .ofNat 96495, .negSucc 721059, .ofNat 4410401, .negSucc 22707693, .ofNat 100450633, .negSucc 387812526, .ofNat 1322996062, .negSucc 4028276614, .ofNat 11038150779, .negSucc 27408521870, .ofNat 62029422004, .negSucc 128567705238, .ofNat 245033898468, .negSucc 430817300617, .ofNat 700563275260, .negSucc 1055672499780, .ofNat 1476138494761, .negSucc 1916898289882, .ofNat 2312556065637, .negSucc 2591544368161, .ofNat 2696271389910, .negSucc 2601861058621, .ofNat 2325366584273, .negSucc 1920929757359, .ofNat 1462683560134, .negSucc 1022731189481, .ofNat 653135206481, .negSucc 377890620731, .ofNat 195502724741, .negSucc 88289088391, .ofNat 32982287069, .negSucc 8563652746, .negSucc 99541816, .ofNat 2047530137, .negSucc 1780820041, .ofNat 1118272637, .negSucc 600475634, .ofNat 290191841, .negSucc 128066116, .ofNat 51443499, .negSucc 18578366, .ofNat 5933271, .negSucc 1644588, .ofNat 387208, .negSucc 75361, .ofNat 11666, .negSucc 1349, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s62 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 38, .ofNat 744, .negSucc 9241, .ofNat 83949, .negSucc 593534, .ofNat 3393918, .negSucc 16093739, .ofNat 64341149, .negSucc 219064931, .ofNat 637753718, .negSucc 1581909751, .ofNat 3288016783, .negSucc 5456566187, .ofNat 6093927432, .ofNat 304704260, .negSucc 24567989175, .ofNat 83106477615, .negSucc 194693304646, .ofNat 372899933231, .negSucc 616011507790, .ofNat 899287875222, .negSucc 1175386151779, .ofNat 1385818833464, .negSucc 1480328149709, .ofNat 1435656429503, .negSucc 1264392764935, .ofNat 1009470960174, .negSucc 727482995435, .ofNat 469346921137, .negSucc 266921473237, .ofNat 129643158932, .negSucc 49682019898, .ofNat 10826960030, .ofNat 3604610637, .negSucc 6284905831, .ofNat 4823684438, .negSucc 2790418667, .ofNat 1341482820, .negSucc 553821359, .ofNat 198739797, .negSucc 62152494, .ofNat 16882156, .negSucc 3949268, .ofNat 784444, .negSucc 129409, .ofNat 17124, .negSucc 1713, .ofNat 116, .negSucc 3]
noncomputable def poly4_39_s63 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 81, .ofNat 1652, .negSucc 21787, .ofNat 211474, .negSucc 1610017, .ofNat 10007872, .negSucc 52203223, .ofNat 233088745, .negSucc 904307312, .ofNat 3084121249, .negSucc 9332051585, .ofNat 25240039633, .negSucc 61392508614, .ofNat 134968754137, .negSucc 269308030067, .ofNat 489397031698, .negSucc 812284846401, .ofNat 1234261303655, .negSucc 1720198216960, .ofNat 2202242959969, .negSucc 2592633595154, .ofNat 2808734055714, .negSucc 2800885107823, .ofNat 2570407560858, .negSucc 2169007097721, .ofNat 1680019204671, .negSucc 1190732513755, .ofNat 768154351699, .negSucc 446879684791, .ofNat 230474403088, .negSucc 101728008667, .ofNat 35085079144, .negSucc 6223549097, .negSucc 3088788656, .ofNat 4164886239, .negSucc 2818847469, .ofNat 1405631967, .negSucc 530359394, .ofNat 127671508, .ofNat 7138613, .negSucc 29860736, .ofNat 20884304, .negSucc 10070231, .ofNat 3834416, .negSucc 1193878, .ofNat 305222, .negSucc 63235, .ofNat 10300, .negSucc 1245, .ofNat 100, .negSucc 3]
noncomputable def poly4_39_s64 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 124, .ofNat 2560, .negSucc 34333, .ofNat 338999, .negSucc 2626500, .ofNat 16621826, .negSucc 88312707, .ofNat 401836342, .negSucc 1589549732, .ofNat 5530489524, .negSucc 17082202669, .ofNat 47192146738, .negSucc 117329050318, .ofNat 263847045180, .negSucc 538937492623, .ofNat 1003430870126, .negSucc 1707920974755, .ofNat 2663977636190, .negSucc 3815388419269, .ofNat 5025605965916, .negSucc 6095711357939, .ofNat 6814747693812, .negSucc 7026347064331, .ofNat 6683233400456, .negSucc 5863906688893, .ofNat 4743630788500, .negSucc 3534262598342, .ofNat 2420808754812, .negSucc 1519902007172, .ofNat 870581180986, .negSucc 451404976577, .ofNat 209039280267, .negSucc 84245756850, .ofNat 27837542506, .negSucc 6164647597, .negSucc 334573502, .ofNat 1369160729, .negSucc 982981599, .ofNat 507765740, .negSucc 217816421, .ofNat 81142227, .negSucc 26670091, .ofNat 7749151, .negSucc 1975034, .ofNat 434412, .negSucc 80351, .ofNat 12014, .negSucc 1361, .ofNat 104, .negSucc 3]
noncomputable def poly4_39_s65 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 168, .ofNat 3511, .negSucc 47787, .ofNat 479070, .negSucc 3770508, .ofNat 24252263, .negSucc 131036145, .ofNat 606693423, .negSucc 2443539749, .ofNat 8662100219, .negSucc 27278722028, .ofNat 76894404927, .negSucc 195217699127, .ofNat 448661877927, .negSucc 937445246222, .ofNat 1787094171110, .negSucc 3117590941537, .ofNat 4989330097079, .negSucc 7340294954113, .ofNat 9944159174172, .negSucc 12422152126671, .ofNat 14323839094695, .negSucc 15257822658937, .ofNat 15021521196562, .negSucc 13671632119663, .ofNat 11502141963501, .negSucc 8941404266758, .ofNat 6416993242512, .negSucc 4245578732666, .ofNat 2583710281265, .negSucc 1441188722385, .ofNat 732670449300, .negSucc 336222165726, .ofNat 136786081422, .negSucc 47420512597, .ofNat 12479234301, .negSucc 1151584475, .negSucc 1399132566, .ofNat 1340482177, .negSucc 822865688, .ofNat 417100226, .negSucc 185227451, .ofNat 73122930, .negSucc 25603868, .ofNat 7872154, .negSucc 2094216, .ofNat 472838, .negSucc 88273, .ofNat 13116, .negSucc 1457, .ofNat 108, .negSucc 3]

noncomputable def poly4_39 : ℕ → List ℤ
  | 0 => poly4_39_s0
  | 1 => poly4_39_s1
  | 2 => poly4_39_s2
  | 3 => poly4_39_s3
  | 4 => poly4_39_s4
  | 5 => poly4_39_s5
  | 6 => poly4_39_s6
  | 7 => poly4_39_s7
  | 8 => poly4_39_s8
  | 9 => poly4_39_s9
  | 10 => poly4_39_s10
  | 11 => poly4_39_s11
  | 12 => poly4_39_s12
  | 13 => poly4_39_s13
  | 14 => poly4_39_s14
  | 15 => poly4_39_s15
  | 16 => poly4_39_s16
  | 17 => poly4_39_s17
  | 18 => poly4_39_s18
  | 19 => poly4_39_s19
  | 20 => poly4_39_s20
  | 21 => poly4_39_s21
  | 22 => poly4_39_s22
  | 23 => poly4_39_s23
  | 24 => poly4_39_s24
  | 25 => poly4_39_s25
  | 26 => poly4_39_s26
  | 27 => poly4_39_s27
  | 28 => poly4_39_s28
  | 29 => poly4_39_s29
  | 30 => poly4_39_s30
  | 31 => poly4_39_s31
  | 32 => poly4_39_s32
  | 33 => poly4_39_s33
  | 34 => poly4_39_s34
  | 35 => poly4_39_s35
  | 36 => poly4_39_s36
  | 37 => poly4_39_s37
  | 38 => poly4_39_s38
  | 39 => poly4_39_s39
  | 40 => poly4_39_s40
  | 41 => poly4_39_s41
  | 42 => poly4_39_s42
  | 43 => poly4_39_s43
  | 44 => poly4_39_s44
  | 45 => poly4_39_s45
  | 46 => poly4_39_s46
  | 47 => poly4_39_s47
  | 48 => poly4_39_s48
  | 49 => poly4_39_s49
  | 50 => poly4_39_s50
  | 51 => poly4_39_s51
  | 52 => poly4_39_s52
  | 53 => poly4_39_s53
  | 54 => poly4_39_s54
  | 55 => poly4_39_s55
  | 56 => poly4_39_s56
  | 57 => poly4_39_s57
  | 58 => poly4_39_s58
  | 59 => poly4_39_s59
  | 60 => poly4_39_s60
  | 61 => poly4_39_s61
  | 62 => poly4_39_s62
  | 63 => poly4_39_s63
  | 64 => poly4_39_s64
  | 65 => poly4_39_s65
  | 66 => []
  | 67 => polyD4_39
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit4_39 : OrbitCert where
  a := 4
  b := 39
  k := 2
  n := 66
  node := node4_39
  win := winIdx4_39
  lose := loseIdx4_39
  dist := dist4_39
  poly := poly4_39
  polyD := polyD4_39

theorem orbit4_39_graph : orbit4_39.checkGraph = true := by
  decide +kernel

theorem orbit4_39_harmonic_part1 :
    (List.range' 0 20).all orbit4_39.harmonicAt = true := by
  decide +kernel

theorem orbit4_39_harmonic_part2 :
    (List.range' 20 20).all orbit4_39.harmonicAt = true := by
  decide +kernel

theorem orbit4_39_harmonic_part3 :
    (List.range' 40 20).all orbit4_39.harmonicAt = true := by
  decide +kernel

theorem orbit4_39_harmonic_part4 :
    (List.range' 60 6).all orbit4_39.harmonicAt = true := by
  decide +kernel

theorem orbit4_39_harmonic : ∀ i < orbit4_39.n, orbit4_39.harmonicAt i = true := by
  intro i hi
  have hn : orbit4_39.n = 66 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 66)) with h | h | h | h
  · exact range'_all_apply orbit4_39_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit4_39_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit4_39_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit4_39_harmonic_part4 (by omega) (by omega)

theorem orbit4_39_excess :
    zpolyEq (orbit4_39.excessPoly 11 17 5)
      (zpolyShift 9 (zpolyMulOneSub2W polyR4_39)) = true := by
  decide +kernel

theorem polyR4_39_bern : bernCert polyR4_39 bernR4_39 = true := by
  decide +kernel

theorem polyD4_39_bern : bernCert polyD4_39 bernD4_39 = true := by
  decide +kernel

theorem polyR4_39_quarter : homogQuarter polyR4_39 = (185021822443504168487556, 46) := by
  decide +kernel

theorem polyD4_39_quarter : homogQuarter polyD4_39 = (1240006864308511710436994800, 53) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{4/39} ⊆ S_{4/39}`: the cap is obstructed. -/
theorem coarseGrid_subset_4_39 :
    CoarseGrid 39 ⊆ ReachableOneSubL ((4 : ℝ) / 39) := by
  have hmem : (4, 39) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (4, 39) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 4/39`. -/
theorem no_schweinsberg_4_39 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((4 : ℝ) / 39) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 4) (b := 39)
    (by omega) (by omega) coarseGrid_subset_4_39

theorem fortune_4_39_mem :
    ((29 : ℝ) / 156) ∈ Set.Ioo ((4 : ℝ) / 39) (1 - ((4 : ℝ) / 39)) := by
  constructor <;> norm_num

theorem stake_4_39_lt_boldStake :
    ((5 : ℝ) / 52) < boldStake ((4 : ℝ) / 39) ((29 : ℝ) / 156) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_4_39 :
    IsValidStake ((4 : ℝ) / 39) ((29 : ℝ) / 156) ((5 : ℝ) / 52) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR4_39_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR4_39 w :=
  zpolyEval_pos_of_bernCert polyR4_39_bern hw

lemma polyD4_39_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD4_39 w :=
  zpolyEval_pos_of_bernCert polyD4_39_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 4/39` at
`(29/156, 5/52)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_4_39_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 39) w Q) :
    bellmanExcess w Q ((29 : ℝ) / 156) ((5 : ℝ) / 52) =
      w ^ 9 * (1 - 2 * w) * zpolyEval polyR4_39 w / zpolyEval polyD4_39 w :=
  orbit4_39.excess_eq orbit4_39_graph orbit4_39_harmonic
    (ix := 11) (ip := 17) (im := 5) (by decide) (by decide) (by decide)
    orbit4_39_excess
    (by rw [show orbit4_39.a = 4 from rfl, show orbit4_39.b = 39 from rfl]; norm_num)
    (by rw [show orbit4_39.node 11 = 29 from rfl, show orbit4_39.M = 156 from rfl]; norm_num)
    (by rw [show orbit4_39.node 17 = 44 from rfl, show orbit4_39.M = 156 from rfl]; norm_num)
    (by rw [show orbit4_39.node 5 = 14 from rfl, show orbit4_39.M = 156 from rfl]; norm_num)
    hw (polyD4_39_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_4_39_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((4 : ℝ) / 39) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((29 : ℝ) / 156) ((5 : ℝ) / 52) =
      46255455610876042121889 / 9920054914468093683495958400 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_4_39_eq_rat hw hQ, zpolyEval_quarter polyR4_39_quarter,
    zpolyEval_quarter polyD4_39_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `5/52` strictly beats bold play at `29/156`. -/
theorem bellmanExcess_4_39_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((4 : ℝ) / 39) w Q) :
    0 < bellmanExcess w Q ((29 : ℝ) / 156) ((5 : ℝ) / 52) := by
  rw [bellmanExcess_4_39_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR4_39_pos hw
  have hD_pos := polyD4_39_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (4/39) w` has strictly positive
one-step Bellman excess at `(29/156, 5/52)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_4_39_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((4 : ℝ) / 39) w) ((29 : ℝ) / 156) ((5 : ℝ) / 52) :=
  bellmanExcess_4_39_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 4/39` (used in `Sturm50`). -/
theorem witness_4_39 :
    ∃ x s : ℝ, x ∈ DyadicOver 39 ∧ s ∈ DyadicOver 39 ∧
      0 < s ∧ s < boldStake ((4 : ℝ) / 39) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 39) w) x s :=
  ⟨((29 : ℝ) / 156), ((5 : ℝ) / 52),
    ⟨2, 29, by push_cast; norm_num⟩,
    ⟨2, 15, by push_cast; norm_num⟩,
    by norm_num, stake_4_39_lt_boldStake, fun _ hw => boldValue_4_39_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 4/39` (used in `Sturm50`). -/
theorem valid_witness_4_39 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((4 : ℝ) / 39) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((4 : ℝ) / 39) w) x s :=
  ⟨((29 : ℝ) / 156), ⟨by norm_num, by norm_num⟩, ((5 : ℝ) / 52), isValidStake_4_39,
    fun _ hw => boldValue_4_39_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

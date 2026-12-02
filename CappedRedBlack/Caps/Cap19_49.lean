module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 19/49`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 181/392` and stake `s = 151/392` (bold stake `19/49`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 60 states `node i / 392`
(`392 = 2^3 · 49`). Each state's bold value is `poly i / D` with `D` of degree
48; the excess numerator is `w^5 (1 - 2w) R(w)` with `R` of degree 46. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node19_49 : ℕ → ℕ
  | 0 => 4
  | 1 => 8
  | 2 => 16
  | 3 => 24
  | 4 => 29
  | 5 => 30
  | 6 => 32
  | 7 => 40
  | 8 => 48
  | 9 => 56
  | 10 => 58
  | 11 => 60
  | 12 => 64
  | 13 => 72
  | 14 => 80
  | 15 => 88
  | 16 => 96
  | 17 => 104
  | 18 => 112
  | 19 => 116
  | 20 => 120
  | 21 => 128
  | 22 => 136
  | 23 => 144
  | 24 => 152
  | 25 => 156
  | 26 => 160
  | 27 => 168
  | 28 => 176
  | 29 => 181
  | 30 => 184
  | 31 => 192
  | 32 => 200
  | 33 => 208
  | 34 => 216
  | 35 => 224
  | 36 => 232
  | 37 => 240
  | 38 => 248
  | 39 => 256
  | 40 => 264
  | 41 => 272
  | 42 => 274
  | 43 => 280
  | 44 => 288
  | 45 => 296
  | 46 => 304
  | 47 => 308
  | 48 => 312
  | 49 => 320
  | 50 => 328
  | 51 => 332
  | 52 => 333
  | 53 => 336
  | 54 => 344
  | 55 => 352
  | 56 => 360
  | 57 => 368
  | 58 => 376
  | 59 => 384
  | 60 => 0
  | 61 => 392
  | _ => 0

noncomputable def winIdx19_49 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 19
  | 11 => 20
  | 12 => 21
  | 13 => 23
  | 14 => 26
  | 15 => 28
  | 16 => 31
  | 17 => 33
  | 18 => 35
  | 19 => 36
  | 20 => 37
  | 21 => 39
  | 22 => 41
  | 23 => 44
  | 24 => 46
  | 25 => 47
  | 26 => 48
  | 27 => 49
  | 28 => 50
  | 29 => 52
  | 30 => 53
  | 31 => 54
  | 32 => 55
  | 33 => 56
  | 34 => 57
  | 35 => 58
  | 36 => 59
  | 37 => 61
  | 38 => 61
  | 39 => 61
  | 40 => 61
  | 41 => 61
  | 42 => 61
  | 43 => 61
  | 44 => 61
  | 45 => 61
  | 46 => 61
  | 47 => 61
  | 48 => 61
  | 49 => 61
  | 50 => 61
  | 51 => 61
  | 52 => 61
  | 53 => 61
  | 54 => 61
  | 55 => 61
  | 56 => 61
  | 57 => 61
  | 58 => 61
  | 59 => 61
  | _ => 60

noncomputable def loseIdx19_49 : ℕ → ℕ
  | 0 => 60
  | 1 => 60
  | 2 => 60
  | 3 => 60
  | 4 => 60
  | 5 => 60
  | 6 => 60
  | 7 => 60
  | 8 => 60
  | 9 => 60
  | 10 => 60
  | 11 => 60
  | 12 => 60
  | 13 => 60
  | 14 => 60
  | 15 => 60
  | 16 => 60
  | 17 => 60
  | 18 => 60
  | 19 => 60
  | 20 => 60
  | 21 => 60
  | 22 => 60
  | 23 => 60
  | 24 => 60
  | 25 => 0
  | 26 => 1
  | 27 => 2
  | 28 => 3
  | 29 => 4
  | 30 => 6
  | 31 => 7
  | 32 => 8
  | 33 => 9
  | 34 => 12
  | 35 => 13
  | 36 => 14
  | 37 => 15
  | 38 => 17
  | 39 => 20
  | 40 => 22
  | 41 => 24
  | 42 => 25
  | 43 => 27
  | 44 => 30
  | 45 => 32
  | 46 => 34
  | 47 => 35
  | 48 => 36
  | 49 => 38
  | 50 => 40
  | 51 => 41
  | 52 => 42
  | 53 => 43
  | 54 => 45
  | 55 => 48
  | 56 => 50
  | 57 => 54
  | 58 => 56
  | 59 => 58
  | _ => 60

noncomputable def dist19_49 : ℕ → ℕ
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
  | 48 => 1
  | 49 => 1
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
  | _ => 0

/-- Common denominator `D` (degree 48) of every orbit value. -/
noncomputable def polyD19_49 : List ℤ := [.ofNat 1, .ofNat 0, .negSucc 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 8, .negSucc 57, .ofNat 224, .negSucc 530, .ofNat 858, .negSucc 1019, .ofNat 1039, .negSucc 1189, .ofNat 1637, .negSucc 2388, .ofNat 4351, .negSucc 10539, .ofNat 25073, .negSucc 49264, .ofNat 78475, .negSucc 104608, .ofNat 122994, .negSucc 134514, .ofNat 137334, .negSucc 117654, .ofNat 55870, .ofNat 52281, .negSucc 183581, .ofNat 306715, .negSucc 423860, .ofNat 594984, .negSucc 909040, .ofNat 1406580, .negSucc 2007457, .ofNat 2513550, .negSucc 2709340, .ofNat 2497322, .negSucc 1961447, .ofNat 1307524, .negSucc 735471, .ofNat 346104, .negSucc 134595, .ofNat 42504, .negSucc 10625, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]

/-- Stripped excess numerator core `R` (degree 46). -/
noncomputable def polyR19_49 : List ℤ := [.ofNat 1, .negSucc 0, .negSucc 26, .ofNat 142, .negSucc 350, .ofNat 532, .negSucc 618, .ofNat 880, .negSucc 1649, .ofNat 2569, .negSucc 2771, .ofNat 3193, .negSucc 8865, .ofNat 26215, .negSucc 54545, .ofNat 81767, .negSucc 95323, .ofNat 98175, .negSucc 102006, .ofNat 95435, .negSucc 31724, .negSucc 128336, .ofNat 357892, .negSucc 569306, .ofNat 698031, .negSucc 786592, .ofNat 981919, .negSucc 1433907, .ofNat 2164846, .negSucc 3016659, .ofNat 3739999, .negSucc 4160503, .ofNat 4261949, .negSucc 4111606, .ofNat 3742942, .negSucc 3149305, .ofNat 2375137, .negSucc 1560847, .ofNat 874303, .negSucc 410109, .ofNat 158401, .negSucc 49404, .ofNat 12124, .negSucc 2252, .ofNat 298, .negSucc 24, .ofNat 1]

noncomputable def bernR19_49 : List ℕ := [3992671377519, 196668092729158, 4740828546287728, 74537180968424536, 859480539991715936, 7749055430362205920, 56872032122892436288, 349269683882807376128, 1831097079274684482304, 8319382321922350692352, 33141787223190758773760, 116839616021594204368896, 367261029091451538522112, 1035547851981926779494400, 2632342875734857066168320, 6057256410192519126843392, 12660186130889702884966400, 24101252973357810135334912, 41884420318224324033511424, 66566938081997190816858112, 96886037205085691088732160, 129271675070068973073596416, 158226598269172123328053248, 177722776494385027646226432, 183194080253830073335939072, 173247485713071118070317056, 150229625413691545460146176, 119338960746342125020381184, 86736664656618062537031680, 57585327056610056873181184, 34851961257674860803391488, 19180828943620389333893120, 9570238249889486698708992, 4313378926718209174274048, 1748474880462901005516800, 634119162288448169050112, 204455015846041685590016, 58154090968338759942144, 14453387805201262444544, 3101399203867204255744, 565796845211833335808, 85989409116454387712, 10586682892413304832, 1013714536437383168, 70773364456685568, 3201777860083712, 70368744177664]

noncomputable def bernD19_49 : List ℕ := [259723472611071, 12466726685331408, 293015229270724528, 4494346181891160256, 50585767391289983456, 445440061290799683328, 3194867372441412219648, 19187456250257599446016, 98444203617967873284096, 438076950046026582489088, 1710880787575605949706240, 5919365983624970988163072, 18281741870184539534749696, 50716974156896964133044224, 127034529036314627305472000, 288527089126569418181705728, 596352581899267499194777600, 1125041626829784774911983616, 1942049879743468823683268608, 3073724314510842286430486528, 4467864709070725407569870848, 5972165764114002033174904832, 7348313597896190915564797952, 8328467306902830686364762112, 8698377909837318992611508224, 8372626681452651806438981632, 7426281677104275634161451008, 6067134368082025864123908096, 4562377949289962512280715264, 3154697478268483852222595072, 2003122644731434040173789184, 1166040822534037815976525824, 620984751117298165218279424, 301802593330598671653273600, 133454736809179832771411968, 53499577484095455269748736, 19359775020425018074988544, 6291247856549432364367872, 1824508719966457165774848, 468618929565694299209728, 105602630797930008674304, 20633968887798305914880, 3443171882030212317184, 480938885237406957568, 54698187799251648512, 4865189419327422464, 317433404985442304, 13510798882111488, 281474976710656]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly19_49_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 14, .negSucc 64, .ofNat 179, .negSucc 289, .ofNat 274, .negSucc 243, .ofNat 663, .negSucc 1742, .ofNat 2962, .negSucc 4003, .ofNat 6161, .negSucc 11491, .ofNat 19825, .negSucc 28343, .ofNat 37485, .negSucc 57799, .ofNat 105310, .negSucc 182981, .ofNat 268757, .negSucc 331633, .ofNat 360535, .negSucc 364922, .ofNat 343111, .negSucc 268481, .ofNat 124968, .ofNat 51853, .negSucc 188954, .ofNat 235069, .negSucc 197939, .ofNat 125377, .negSucc 61542, .ofNat 23486, .negSucc 6874, .ofNat 1497, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 14, .negSucc 64, .ofNat 179, .negSucc 289, .ofNat 274, .negSucc 243, .ofNat 663, .negSucc 1742, .ofNat 2962, .negSucc 4003, .ofNat 6161, .negSucc 11491, .ofNat 19825, .negSucc 28343, .ofNat 37485, .negSucc 57799, .ofNat 105310, .negSucc 182981, .ofNat 268757, .negSucc 331633, .ofNat 360535, .negSucc 364922, .ofNat 343111, .negSucc 268481, .ofNat 124968, .ofNat 51853, .negSucc 188954, .ofNat 235069, .negSucc 197939, .ofNat 125377, .negSucc 61542, .ofNat 23486, .negSucc 6874, .ofNat 1497, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 14, .negSucc 64, .ofNat 179, .negSucc 289, .ofNat 274, .negSucc 243, .ofNat 663, .negSucc 1742, .ofNat 2962, .negSucc 4003, .ofNat 6161, .negSucc 11491, .ofNat 19825, .negSucc 28343, .ofNat 37485, .negSucc 57799, .ofNat 105310, .negSucc 182981, .ofNat 268757, .negSucc 331633, .ofNat 360535, .negSucc 364922, .ofNat 343111, .negSucc 268481, .ofNat 124968, .ofNat 51853, .negSucc 188954, .ofNat 235069, .negSucc 197939, .ofNat 125377, .negSucc 61542, .ofNat 23486, .negSucc 6874, .ofNat 1497, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 16, .ofNat 52, .negSucc 73, .ofNat 63, .negSucc 52, .ofNat 114, .negSucc 260, .ofNat 340, .negSucc 237, .ofNat 429, .negSucc 1905, .ofNat 4980, .negSucc 8390, .ofNat 10531, .negSucc 11865, .ofNat 14981, .negSucc 20337, .ofNat 22424, .negSucc 14924, .ofNat 4166, .negSucc 13505, .ofNat 63721, .negSucc 144099, .ofNat 211586, .negSucc 232612, .ofNat 229377, .negSucc 271934, .ofNat 408359, .negSucc 600829, .ofNat 742183, .negSucc 743237, .ofNat 603079, .negSucc 397804, .ofNat 213237, .negSucc 92342, .ofNat 31901, .negSucc 8602, .ofNat 1748, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 7, .ofNat 5, .negSucc 2, .ofNat 8, .negSucc 0, .ofNat 1, .negSucc 112, .ofNat 401, .negSucc 785, .ofNat 1123, .negSucc 1342, .ofNat 1522, .negSucc 1764, .ofNat 2054, .negSucc 2803, .ofNat 6191, .negSucc 16003, .ofNat 34261, .negSucc 57716, .ofNat 79436, .negSucc 95061, .ofNat 106726, .negSucc 118388, .ofNat 125888, .negSucc 114269, .ofNat 71336, .negSucc 7935, .negSucc 40423, .ofNat 47756, .negSucc 47138, .ofNat 137819, .negSucc 410259, .ofNat 837693, .negSucc 1249935, .ofNat 1442722, .negSucc 1330115, .ofNat 995962, .negSucc 609897, .ofNat 305390, .negSucc 124223, .ofNat 40503, .negSucc 10350, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 0, .ofNat 5, .negSucc 1, .negSucc 46, .ofNat 194, .negSucc 389, .ofNat 386, .ofNat 10, .negSucc 542, .ofNat 782, .negSucc 832, .ofNat 977, .ofNat 25, .negSucc 5222, .ofNat 15698, .negSucc 25291, .ofNat 21517, .ofNat 3833, .negSucc 44633, .ofNat 86789, .negSucc 127189, .ofNat 177475, .negSucc 239728, .ofNat 286964, .negSucc 288232, .ofNat 260596, .negSucc 282534, .ofNat 437551, .negSucc 733959, .ofNat 1075558, .negSucc 1312614, .ofNat 1335183, .negSucc 1138652, .ofNat 815920, .negSucc 490106, .ofNat 245136, .negSucc 100945, .ofNat 33649, .negSucc 8854, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 14, .negSucc 64, .ofNat 179, .negSucc 289, .ofNat 274, .negSucc 243, .ofNat 663, .negSucc 1742, .ofNat 2962, .negSucc 4003, .ofNat 6161, .negSucc 11491, .ofNat 19825, .negSucc 28343, .ofNat 37485, .negSucc 57799, .ofNat 105310, .negSucc 182981, .ofNat 268757, .negSucc 331633, .ofNat 360535, .negSucc 364922, .ofNat 343111, .negSucc 268481, .ofNat 124968, .ofNat 51853, .negSucc 188954, .ofNat 235069, .negSucc 197939, .ofNat 125377, .negSucc 61542, .ofNat 23486, .negSucc 6874, .ofNat 1497, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 14, .negSucc 4, .ofNat 8, .negSucc 3, .negSucc 51, .ofNat 108, .negSucc 19, .negSucc 311, .ofNat 810, .negSucc 1182, .ofNat 1206, .negSucc 1085, .ofNat 912, .ofNat 400, .negSucc 3950, .ofNat 7583, .negSucc 5965, .negSucc 3337, .ofNat 14891, .negSucc 20186, .ofNat 19104, .negSucc 21951, .ofNat 31337, .negSucc 21177, .negSucc 50404, .ofNat 188885, .negSucc 326163, .ofNat 356488, .negSucc 225368, .negSucc 16048, .ofNat 246908, .negSucc 366054, .ofNat 352806, .negSucc 257490, .ofNat 148508, .negSucc 68378, .ofNat 24981, .negSucc 7103, .ofNat 1519, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 16, .ofNat 52, .negSucc 73, .ofNat 63, .negSucc 52, .ofNat 114, .negSucc 260, .ofNat 340, .negSucc 237, .ofNat 429, .negSucc 1905, .ofNat 4980, .negSucc 8390, .ofNat 10531, .negSucc 11865, .ofNat 14981, .negSucc 20337, .ofNat 22424, .negSucc 14924, .ofNat 4166, .negSucc 13505, .ofNat 63721, .negSucc 144099, .ofNat 211586, .negSucc 232612, .ofNat 229377, .negSucc 271934, .ofNat 408359, .negSucc 600829, .ofNat 742183, .negSucc 743237, .ofNat 603079, .negSucc 397804, .ofNat 213237, .negSucc 92342, .ofNat 31901, .negSucc 8602, .ofNat 1748, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 3, .negSucc 1, .ofNat 8, .negSucc 13, .ofNat 33, .negSucc 42, .negSucc 3, .ofNat 49, .ofNat 30, .negSucc 127, .ofNat 9, .negSucc 239, .ofNat 2765, .negSucc 8866, .ofNat 15365, .negSucc 14971, .ofNat 3906, .ofNat 12232, .negSucc 26042, .ofNat 42477, .negSucc 77156, .ofNat 133923, .negSucc 187625, .ofNat 197464, .negSucc 143442, .ofNat 54989, .negSucc 3984, .ofNat 53701, .negSucc 191043, .ofNat 308363, .negSucc 279920, .ofNat 78242, .ofNat 190432, .negSucc 375631, .ofNat 403255, .negSucc 309946, .ofNat 182437, .negSucc 83927, .ofNat 30173, .negSucc 8351, .ofNat 1725, .negSucc 250, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 7, .ofNat 5, .negSucc 2, .ofNat 8, .negSucc 0, .ofNat 1, .negSucc 112, .ofNat 401, .negSucc 785, .ofNat 1123, .negSucc 1342, .ofNat 1522, .negSucc 1764, .ofNat 2054, .negSucc 2803, .ofNat 6191, .negSucc 16003, .ofNat 34261, .negSucc 57716, .ofNat 79436, .negSucc 95061, .ofNat 106726, .negSucc 118388, .ofNat 125888, .negSucc 114269, .ofNat 71336, .negSucc 7935, .negSucc 40423, .ofNat 47756, .negSucc 47138, .ofNat 137819, .negSucc 410259, .ofNat 837693, .negSucc 1249935, .ofNat 1442722, .negSucc 1330115, .ofNat 995962, .negSucc 609897, .ofNat 305390, .negSucc 124223, .ofNat 40503, .negSucc 10350, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 0, .ofNat 5, .negSucc 1, .negSucc 46, .ofNat 194, .negSucc 389, .ofNat 386, .ofNat 10, .negSucc 542, .ofNat 782, .negSucc 832, .ofNat 977, .ofNat 25, .negSucc 5222, .ofNat 15698, .negSucc 25291, .ofNat 21517, .ofNat 3833, .negSucc 44633, .ofNat 86789, .negSucc 127189, .ofNat 177475, .negSucc 239728, .ofNat 286964, .negSucc 288232, .ofNat 260596, .negSucc 282534, .ofNat 437551, .negSucc 733959, .ofNat 1075558, .negSucc 1312614, .ofNat 1335183, .negSucc 1138652, .ofNat 815920, .negSucc 490106, .ofNat 245136, .negSucc 100945, .ofNat 33649, .negSucc 8854, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 14, .negSucc 64, .ofNat 179, .negSucc 289, .ofNat 274, .negSucc 243, .ofNat 663, .negSucc 1742, .ofNat 2962, .negSucc 4003, .ofNat 6161, .negSucc 11491, .ofNat 19825, .negSucc 28343, .ofNat 37485, .negSucc 57799, .ofNat 105310, .negSucc 182981, .ofNat 268757, .negSucc 331633, .ofNat 360535, .negSucc 364922, .ofNat 343111, .negSucc 268481, .ofNat 124968, .ofNat 51853, .negSucc 188954, .ofNat 235069, .negSucc 197939, .ofNat 125377, .negSucc 61542, .ofNat 23486, .negSucc 6874, .ofNat 1497, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 5, .ofNat 16, .negSucc 17, .ofNat 30, .negSucc 93, .ofNat 178, .negSucc 100, .negSucc 211, .ofNat 67, .ofNat 1933, .negSucc 5860, .ofNat 8700, .negSucc 6917, .ofNat 1294, .ofNat 4293, .negSucc 10996, .ofNat 27723, .negSucc 60109, .ofNat 97634, .negSucc 117374, .ofNat 103443, .negSucc 61086, .ofNat 10638, .ofNat 31091, .negSucc 63154, .ofNat 96103, .negSucc 137002, .ofNat 181424, .negSucc 222623, .ofNat 263725, .negSucc 310554, .ofNat 351917, .negSucc 359176, .ofNat 313176, .negSucc 226386, .ofNat 133398, .negSucc 63229, .ofNat 23735, .negSucc 6897, .ofNat 1498, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 14, .negSucc 4, .ofNat 8, .negSucc 3, .negSucc 51, .ofNat 108, .negSucc 19, .negSucc 311, .ofNat 810, .negSucc 1182, .ofNat 1206, .negSucc 1085, .ofNat 912, .ofNat 400, .negSucc 3950, .ofNat 7583, .negSucc 5965, .negSucc 3337, .ofNat 14891, .negSucc 20186, .ofNat 19104, .negSucc 21951, .ofNat 31337, .negSucc 21177, .negSucc 50404, .ofNat 188885, .negSucc 326163, .ofNat 356488, .negSucc 225368, .negSucc 16048, .ofNat 246908, .negSucc 366054, .ofNat 352806, .negSucc 257490, .ofNat 148508, .negSucc 68378, .ofNat 24981, .negSucc 7103, .ofNat 1519, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 5, .negSucc 4, .ofNat 6, .negSucc 23, .ofNat 117, .negSucc 354, .ofNat 675, .negSucc 906, .ofNat 1065, .negSucc 1404, .ofNat 1961, .negSucc 2364, .ofNat 2952, .negSucc 6422, .ofNat 17550, .negSucc 39407, .ofNat 69034, .negSucc 98593, .ofNat 122710, .negSucc 141813, .ofNat 153316, .negSucc 142282, .ofNat 92400, .negSucc 12250, .negSucc 58369, .ofNat 82956, .negSucc 74476, .ofNat 100604, .negSucc 230417, .ofNat 464425, .negSucc 713941, .ofNat 856746, .negSucc 824655, .ofNat 646685, .negSucc 415702, .ofNat 218823, .negSucc 93631, .ofNat 32109, .negSucc 8623, .ofNat 1749, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 16, .ofNat 52, .negSucc 73, .ofNat 63, .negSucc 52, .ofNat 114, .negSucc 260, .ofNat 340, .negSucc 237, .ofNat 429, .negSucc 1905, .ofNat 4980, .negSucc 8390, .ofNat 10531, .negSucc 11865, .ofNat 14981, .negSucc 20337, .ofNat 22424, .negSucc 14924, .ofNat 4166, .negSucc 13505, .ofNat 63721, .negSucc 144099, .ofNat 211586, .negSucc 232612, .ofNat 229377, .negSucc 271934, .ofNat 408359, .negSucc 600829, .ofNat 742183, .negSucc 743237, .ofNat 603079, .negSucc 397804, .ofNat 213237, .negSucc 92342, .ofNat 31901, .negSucc 8602, .ofNat 1748, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 0, .negSucc 0, .negSucc 2, .ofNat 19, .negSucc 29, .ofNat 45, .negSucc 128, .ofNat 275, .negSucc 417, .ofNat 650, .negSucc 1046, .ofNat 1337, .negSucc 1758, .ofNat 4688, .negSucc 13653, .ofNat 28444, .negSucc 41964, .ofNat 45762, .negSucc 39507, .ofNat 29176, .negSucc 10843, .negSucc 37099, .ofNat 132926, .negSucc 260960, .ofNat 373072, .negSucc 429643, .ofNat 441224, .negSucc 473198, .ofNat 608791, .negSucc 886971, .ofNat 1248511, .negSucc 1541676, .ofNat 1610876, .negSucc 1407863, .ofNat 1024370, .negSucc 617916, .ofNat 307077, .negSucc 124472, .ofNat 40526, .negSucc 10351, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 3, .negSucc 1, .ofNat 8, .negSucc 13, .ofNat 33, .negSucc 42, .negSucc 3, .ofNat 49, .ofNat 30, .negSucc 127, .ofNat 9, .negSucc 239, .ofNat 2765, .negSucc 8866, .ofNat 15365, .negSucc 14971, .ofNat 3906, .ofNat 12232, .negSucc 26042, .ofNat 42477, .negSucc 77156, .ofNat 133923, .negSucc 187625, .ofNat 197464, .negSucc 143442, .ofNat 54989, .negSucc 3984, .ofNat 53701, .negSucc 191043, .ofNat 308363, .negSucc 279920, .ofNat 78242, .ofNat 190432, .negSucc 375631, .ofNat 403255, .negSucc 309946, .ofNat 182437, .negSucc 83927, .ofNat 30173, .negSucc 8351, .ofNat 1725, .negSucc 250, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 5, .negSucc 7, .ofNat 5, .negSucc 2, .ofNat 8, .negSucc 0, .ofNat 1, .negSucc 112, .ofNat 401, .negSucc 785, .ofNat 1123, .negSucc 1342, .ofNat 1522, .negSucc 1764, .ofNat 2054, .negSucc 2803, .ofNat 6191, .negSucc 16003, .ofNat 34261, .negSucc 57716, .ofNat 79436, .negSucc 95061, .ofNat 106726, .negSucc 118388, .ofNat 125888, .negSucc 114269, .ofNat 71336, .negSucc 7935, .negSucc 40423, .ofNat 47756, .negSucc 47138, .ofNat 137819, .negSucc 410259, .ofNat 837693, .negSucc 1249935, .ofNat 1442722, .negSucc 1330115, .ofNat 995962, .negSucc 609897, .ofNat 305390, .negSucc 124223, .ofNat 40503, .negSucc 10350, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 0, .ofNat 5, .negSucc 1, .negSucc 46, .ofNat 194, .negSucc 389, .ofNat 386, .ofNat 10, .negSucc 542, .ofNat 782, .negSucc 832, .ofNat 977, .ofNat 25, .negSucc 5222, .ofNat 15698, .negSucc 25291, .ofNat 21517, .ofNat 3833, .negSucc 44633, .ofNat 86789, .negSucc 127189, .ofNat 177475, .negSucc 239728, .ofNat 286964, .negSucc 288232, .ofNat 260596, .negSucc 282534, .ofNat 437551, .negSucc 733959, .ofNat 1075558, .negSucc 1312614, .ofNat 1335183, .negSucc 1138652, .ofNat 815920, .negSucc 490106, .ofNat 245136, .negSucc 100945, .ofNat 33649, .negSucc 8854, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 14, .negSucc 64, .ofNat 179, .negSucc 289, .ofNat 274, .negSucc 243, .ofNat 663, .negSucc 1742, .ofNat 2962, .negSucc 4003, .ofNat 6161, .negSucc 11491, .ofNat 19825, .negSucc 28343, .ofNat 37485, .negSucc 57799, .ofNat 105310, .negSucc 182981, .ofNat 268757, .negSucc 331633, .ofNat 360535, .negSucc 364922, .ofNat 343111, .negSucc 268481, .ofNat 124968, .ofNat 51853, .negSucc 188954, .ofNat 235069, .negSucc 197939, .ofNat 125377, .negSucc 61542, .ofNat 23486, .negSucc 6874, .ofNat 1497, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 5, .ofNat 3, .negSucc 14, .ofNat 139, .negSucc 441, .ofNat 801, .negSucc 993, .ofNat 1007, .negSucc 1119, .ofNat 1532, .negSucc 2066, .ofNat 3034, .negSucc 7043, .ofNat 18973, .negSucc 41732, .ofNat 71276, .negSucc 98126, .ofNat 116026, .negSucc 126912, .ofNat 132726, .negSucc 121751, .ofNat 69723, .ofNat 37224, .negSucc 179563, .ofNat 313870, .negSucc 419870, .ofNat 545628, .negSucc 795109, .ofNat 1242955, .negSucc 1835416, .ofNat 2373642, .negSucc 2619525, .ofNat 2451644, .negSucc 1943190, .ofNat 1301899, .negSucc 734180, .ofNat 345896, .negSucc 134574, .ofNat 42503, .negSucc 10625, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 5, .ofNat 16, .negSucc 17, .ofNat 30, .negSucc 93, .ofNat 178, .negSucc 100, .negSucc 211, .ofNat 67, .ofNat 1933, .negSucc 5860, .ofNat 8700, .negSucc 6917, .ofNat 1294, .ofNat 4293, .negSucc 10996, .ofNat 27723, .negSucc 60109, .ofNat 97634, .negSucc 117374, .ofNat 103443, .negSucc 61086, .ofNat 10638, .ofNat 31091, .negSucc 63154, .ofNat 96103, .negSucc 137002, .ofNat 181424, .negSucc 222623, .ofNat 263725, .negSucc 310554, .ofNat 351917, .negSucc 359176, .ofNat 313176, .negSucc 226386, .ofNat 133398, .negSucc 63229, .ofNat 23735, .negSucc 6897, .ofNat 1498, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .negSucc 2, .negSucc 14, .ofNat 116, .negSucc 267, .ofNat 309, .negSucc 153, .negSucc 4, .negSucc 104, .ofNat 388, .negSucc 488, .ofNat 908, .negSucc 3746, .ofNat 10875, .negSucc 20317, .ofNat 25885, .negSucc 22976, .ofNat 14574, .negSucc 7729, .ofNat 2002, .ofNat 14765, .negSucc 52845, .ofNat 102033, .negSucc 133400, .ofNat 128188, .negSucc 108100, .ofNat 130812, .negSucc 240436, .ofNat 407534, .negSucc 518841, .ofNat 448220, .negSucc 163847, .negSucc 225753, .ofNat 540396, .negSucc 655026, .ofNat 572240, .negSucc 389387, .ofNat 211509, .negSucc 92091, .ofNat 31878, .negSucc 8601, .ofNat 1748, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 8, .ofNat 3, .ofNat 12, .negSucc 23, .ofNat 55, .negSucc 136, .ofNat 267, .negSucc 479, .ofNat 836, .negSucc 1160, .ofNat 1097, .negSucc 1194, .ofNat 4173, .negSucc 13456, .ofNat 28065, .negSucc 39969, .ofNat 41545, .negSucc 36233, .ofNat 33234, .negSucc 25923, .negSucc 14292, .ofNat 107882, .negSucc 232383, .ofNat 333264, .negSucc 380321, .ofNat 413823, .negSucc 530847, .ofNat 816140, .negSucc 1268996, .ofNat 1786560, .negSucc 2222782, .ofNat 2472777, .negSucc 2506860, .ofNat 2340936, .negSucc 2003568, .ofNat 1543312, .negSucc 1045039, .ofNat 608150, .negSucc 298053, .ofNat 120659, .negSucc 39489, .ofNat 10167, .negSucc 1979, .ofNat 274, .negSucc 23, .ofNat 1]
noncomputable def poly19_49_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 14, .negSucc 4, .ofNat 8, .negSucc 3, .negSucc 51, .ofNat 108, .negSucc 19, .negSucc 311, .ofNat 810, .negSucc 1182, .ofNat 1206, .negSucc 1085, .ofNat 912, .ofNat 400, .negSucc 3950, .ofNat 7583, .negSucc 5965, .negSucc 3337, .ofNat 14891, .negSucc 20186, .ofNat 19104, .negSucc 21951, .ofNat 31337, .negSucc 21177, .negSucc 50404, .ofNat 188885, .negSucc 326163, .ofNat 356488, .negSucc 225368, .negSucc 16048, .ofNat 246908, .negSucc 366054, .ofNat 352806, .negSucc 257490, .ofNat 148508, .negSucc 68378, .ofNat 24981, .negSucc 7103, .ofNat 1519, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 3, .ofNat 10, .negSucc 13, .ofNat 22, .negSucc 101, .ofNat 432, .negSucc 1144, .ofNat 1919, .negSucc 2075, .ofNat 1532, .negSucc 1093, .ofNat 1181, .negSucc 1426, .ofNat 3205, .negSucc 11182, .ofNat 28931, .negSucc 52997, .ofNat 76055, .negSucc 98239, .ofNat 129431, .negSucc 172240, .ofNat 205194, .negSucc 195769, .ofNat 137385, .negSucc 63481, .ofNat 8084, .ofNat 52432, .negSucc 206310, .ofNat 536572, .negSucc 1028245, .ofNat 1537898, .negSucc 1863364, .ofNat 1868079, .negSucc 1565466, .ofNat 1099683, .negSucc 645926, .ofNat 315055, .negSucc 126157, .ofNat 40775, .negSucc 10374, .ofNat 2001, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 5, .negSucc 4, .ofNat 6, .negSucc 23, .ofNat 117, .negSucc 354, .ofNat 675, .negSucc 906, .ofNat 1065, .negSucc 1404, .ofNat 1961, .negSucc 2364, .ofNat 2952, .negSucc 6422, .ofNat 17550, .negSucc 39407, .ofNat 69034, .negSucc 98593, .ofNat 122710, .negSucc 141813, .ofNat 153316, .negSucc 142282, .ofNat 92400, .negSucc 12250, .negSucc 58369, .ofNat 82956, .negSucc 74476, .ofNat 100604, .negSucc 230417, .ofNat 464425, .negSucc 713941, .ofNat 856746, .negSucc 824655, .ofNat 646685, .negSucc 415702, .ofNat 218823, .negSucc 93631, .ofNat 32109, .negSucc 8623, .ofNat 1749, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .negSucc 7, .ofNat 15, .ofNat 2, .negSucc 33, .ofNat 2, .ofNat 226, .negSucc 687, .ofNat 982, .negSucc 320, .negSucc 1401, .ofNat 2745, .negSucc 2551, .ofNat 4110, .negSucc 15193, .ofNat 37540, .negSucc 53728, .ofNat 34942, .ofNat 24726, .negSucc 90180, .ofNat 129993, .negSucc 184081, .ofNat 345229, .negSucc 633296, .ofNat 910194, .negSucc 986264, .ofNat 848128, .negSucc 756197, .ofNat 1057950, .negSucc 1850783, .ofNat 2815808, .negSucc 3437593, .ofNat 3468365, .negSucc 3188718, .ofNat 3143156, .negSucc 3575945, .ofNat 4163826, .negSucc 4331574, .ofNat 3789152, .negSucc 2737573, .ofNat 1624909, .negSucc 788871, .ofNat 310777, .negSucc 97983, .ofNat 24176, .negSucc 4502, .ofNat 596, .negSucc 49, .ofNat 2]
noncomputable def poly19_49_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 5, .ofNat 8, .negSucc 6, .ofNat 15, .negSucc 20, .negSucc 66, .ofNat 363, .negSucc 706, .ofNat 380, .ofNat 1274, .negSucc 3396, .ofNat 3666, .negSucc 862, .negSucc 3919, .ofNat 10913, .negSucc 25156, .ofNat 51831, .negSucc 86753, .ofNat 115489, .negSucc 124879, .ofNat 113078, .negSucc 85342, .ofNat 42950, .ofNat 18171, .negSucc 97264, .ofNat 182420, .negSucc 261297, .ofNat 343987, .negSucc 473620, .ofNat 699145, .negSucc 1017989, .ofNat 1341385, .negSucc 1531341, .ofNat 1491175, .negSucc 1232533, .ofNat 862312, .negSucc 508441, .ofNat 250765, .negSucc 102236, .ofNat 33857, .negSucc 8875, .ofNat 1772, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 0, .negSucc 16, .ofNat 52, .negSucc 73, .ofNat 63, .negSucc 52, .ofNat 114, .negSucc 260, .ofNat 340, .negSucc 237, .ofNat 429, .negSucc 1905, .ofNat 4980, .negSucc 8390, .ofNat 10531, .negSucc 11865, .ofNat 14981, .negSucc 20337, .ofNat 22424, .negSucc 14924, .ofNat 4166, .negSucc 13505, .ofNat 63721, .negSucc 144099, .ofNat 211586, .negSucc 232612, .ofNat 229377, .negSucc 271934, .ofNat 408359, .negSucc 600829, .ofNat 742183, .negSucc 743237, .ofNat 603079, .negSucc 397804, .ofNat 213237, .negSucc 92342, .ofNat 31901, .negSucc 8602, .ofNat 1748, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 4, .negSucc 17, .ofNat 28, .negSucc 19, .negSucc 4, .ofNat 68, .negSucc 238, .ofNat 527, .negSucc 773, .ofNat 713, .negSucc 176, .negSucc 675, .ofNat 1334, .negSucc 1020, .negSucc 1643, .ofNat 9300, .negSucc 24948, .ofNat 48418, .negSucc 73539, .ofNat 90819, .negSucc 93880, .ofNat 81708, .negSucc 53086, .ofNat 1371, .ofNat 79076, .negSucc 177812, .ofNat 266635, .negSucc 328636, .ofNat 399597, .negSucc 571778, .ofNat 929442, .negSucc 1452918, .ofNat 1979975, .negSucc 2282450, .ofNat 2213555, .negSucc 1805627, .ofNat 1237605, .negSucc 710259, .ofNat 338978, .negSucc 133075, .ofNat 42274, .negSucc 10603, .ofNat 2023, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .ofNat 0, .negSucc 0, .negSucc 2, .ofNat 19, .negSucc 29, .ofNat 45, .negSucc 128, .ofNat 275, .negSucc 417, .ofNat 650, .negSucc 1046, .ofNat 1337, .negSucc 1758, .ofNat 4688, .negSucc 13653, .ofNat 28444, .negSucc 41964, .ofNat 45762, .negSucc 39507, .ofNat 29176, .negSucc 10843, .negSucc 37099, .ofNat 132926, .negSucc 260960, .ofNat 373072, .negSucc 429643, .ofNat 441224, .negSucc 473198, .ofNat 608791, .negSucc 886971, .ofNat 1248511, .negSucc 1541676, .ofNat 1610876, .negSucc 1407863, .ofNat 1024370, .negSucc 617916, .ofNat 307077, .negSucc 124472, .ofNat 40526, .negSucc 10351, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .ofNat 0, .negSucc 3, .negSucc 20, .ofNat 98, .negSucc 177, .ofNat 189, .negSucc 188, .ofNat 337, .negSucc 625, .ofNat 782, .negSucc 745, .ofNat 1352, .negSucc 4031, .ofNat 9232, .negSucc 15436, .ofNat 20988, .negSucc 27061, .ofNat 36777, .negSucc 49427, .ofNat 57183, .negSucc 51045, .ofNat 30623, .negSucc 4677, .negSucc 20423, .ofNat 51894, .negSucc 108487, .ofNat 205906, .negSucc 341245, .ofNat 490149, .negSucc 623676, .ofNat 733584, .negSucc 836843, .ofNat 944860, .negSucc 1028293, .ofNat 1026020, .negSucc 899061, .ofNat 672998, .negSucc 423016, .ofNat 220363, .negSucc 93862, .ofNat 32131, .negSucc 8624, .ofNat 1749, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 3, .negSucc 1, .ofNat 8, .negSucc 13, .ofNat 33, .negSucc 42, .negSucc 3, .ofNat 49, .ofNat 30, .negSucc 127, .ofNat 9, .negSucc 239, .ofNat 2765, .negSucc 8866, .ofNat 15365, .negSucc 14971, .ofNat 3906, .ofNat 12232, .negSucc 26042, .ofNat 42477, .negSucc 77156, .ofNat 133923, .negSucc 187625, .ofNat 197464, .negSucc 143442, .ofNat 54989, .negSucc 3984, .ofNat 53701, .negSucc 191043, .ofNat 308363, .negSucc 279920, .ofNat 78242, .ofNat 190432, .negSucc 375631, .ofNat 403255, .negSucc 309946, .ofNat 182437, .negSucc 83927, .ofNat 30173, .negSucc 8351, .ofNat 1725, .negSucc 250, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 7, .ofNat 5, .negSucc 2, .ofNat 8, .negSucc 0, .ofNat 1, .negSucc 112, .ofNat 401, .negSucc 785, .ofNat 1123, .negSucc 1342, .ofNat 1522, .negSucc 1764, .ofNat 2054, .negSucc 2803, .ofNat 6191, .negSucc 16003, .ofNat 34261, .negSucc 57716, .ofNat 79436, .negSucc 95061, .ofNat 106726, .negSucc 118388, .ofNat 125888, .negSucc 114269, .ofNat 71336, .negSucc 7935, .negSucc 40423, .ofNat 47756, .negSucc 47138, .ofNat 137819, .negSucc 410259, .ofNat 837693, .negSucc 1249935, .ofNat 1442722, .negSucc 1330115, .ofNat 995962, .negSucc 609897, .ofNat 305390, .negSucc 124223, .ofNat 40503, .negSucc 10350, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .negSucc 0, .ofNat 5, .negSucc 1, .negSucc 46, .ofNat 194, .negSucc 389, .ofNat 386, .ofNat 10, .negSucc 542, .ofNat 782, .negSucc 832, .ofNat 977, .ofNat 25, .negSucc 5222, .ofNat 15698, .negSucc 25291, .ofNat 21517, .ofNat 3833, .negSucc 44633, .ofNat 86789, .negSucc 127189, .ofNat 177475, .negSucc 239728, .ofNat 286964, .negSucc 288232, .ofNat 260596, .negSucc 282534, .ofNat 437551, .negSucc 733959, .ofNat 1075558, .negSucc 1312614, .ofNat 1335183, .negSucc 1138652, .ofNat 815920, .negSucc 490106, .ofNat 245136, .negSucc 100945, .ofNat 33649, .negSucc 8854, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 3, .ofNat 4, .negSucc 3, .ofNat 6, .negSucc 35, .ofNat 175, .negSucc 455, .ofNat 684, .negSucc 615, .ofNat 346, .negSucc 121, .negSucc 59, .negSucc 4, .ofNat 1255, .negSucc 4092, .ofNat 6731, .negSucc 7166, .ofNat 8066, .negSucc 16881, .ofNat 37724, .negSucc 65830, .ofNat 97314, .negSucc 143910, .ofNat 225896, .negSucc 341605, .ofNat 450451, .negSucc 496000, .ofNat 447007, .negSucc 319438, .ofNat 172949, .negSucc 89182, .ofNat 128025, .negSucc 276637, .ofNat 443212, .negSucc 521417, .ofNat 470786, .negSucc 334762, .ofNat 189522, .negSucc 85445, .ofNat 30403, .negSucc 8373, .ofNat 1726, .negSucc 250, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 14, .negSucc 64, .ofNat 179, .negSucc 289, .ofNat 274, .negSucc 243, .ofNat 663, .negSucc 1742, .ofNat 2962, .negSucc 4003, .ofNat 6161, .negSucc 11491, .ofNat 19825, .negSucc 28343, .ofNat 37485, .negSucc 57799, .ofNat 105310, .negSucc 182981, .ofNat 268757, .negSucc 331633, .ofNat 360535, .negSucc 364922, .ofNat 343111, .negSucc 268481, .ofNat 124968, .ofNat 51853, .negSucc 188954, .ofNat 235069, .negSucc 197939, .ofNat 125377, .negSucc 61542, .ofNat 23486, .negSucc 6874, .ofNat 1497, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 4, .ofNat 6, .negSucc 9, .ofNat 96, .negSucc 356, .ofNat 712, .negSucc 936, .ofNat 981, .negSucc 1087, .ofNat 1462, .negSucc 1961, .ofNat 2712, .negSucc 5726, .ofNat 15477, .negSucc 35632, .ofNat 63744, .negSucc 90927, .ofNat 109544, .negSucc 119944, .ofNat 125124, .negSucc 117143, .ofNat 73820, .ofNat 23371, .negSucc 164506, .ofNat 309852, .negSucc 427025, .ofNat 541638, .negSucc 745753, .ofNat 1129024, .negSucc 1671791, .ofNat 2201601, .negSucc 2479617, .ofNat 2361829, .negSucc 1897512, .ofNat 1283642, .negSucc 728555, .ofNat 344605, .negSucc 134366, .ofNat 42482, .negSucc 10624, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 1, .negSucc 5, .ofNat 3, .negSucc 14, .ofNat 139, .negSucc 441, .ofNat 801, .negSucc 993, .ofNat 1007, .negSucc 1119, .ofNat 1532, .negSucc 2066, .ofNat 3034, .negSucc 7043, .ofNat 18973, .negSucc 41732, .ofNat 71276, .negSucc 98126, .ofNat 116026, .negSucc 126912, .ofNat 132726, .negSucc 121751, .ofNat 69723, .ofNat 37224, .negSucc 179563, .ofNat 313870, .negSucc 419870, .ofNat 545628, .negSucc 795109, .ofNat 1242955, .negSucc 1835416, .ofNat 2373642, .negSucc 2619525, .ofNat 2451644, .negSucc 1943190, .ofNat 1301899, .negSucc 734180, .ofNat 345896, .negSucc 134574, .ofNat 42503, .negSucc 10625, .ofNat 2024, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s42 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 11, .ofNat 14, .ofNat 6, .negSucc 27, .ofNat 21, .ofNat 32, .negSucc 126, .ofNat 111, .ofNat 296, .negSucc 957, .ofNat 1068, .negSucc 654, .ofNat 2979, .negSucc 13278, .ofNat 30982, .negSucc 42961, .ofNat 32250, .ofNat 696, .negSucc 35140, .ofNat 63836, .negSucc 122883, .ofNat 259509, .negSucc 457920, .ofNat 621518, .negSucc 661304, .ofNat 610563, .negSucc 637955, .ofNat 923127, .negSucc 1490152, .ofNat 2146516, .negSucc 2602762, .ofNat 2688102, .negSucc 2466087, .ofNat 2138456, .negSucc 1847182, .ofNat 1585433, .negSucc 1280827, .ofNat 917718, .negSucc 560099, .ofNat 284117, .negSucc 117644, .ofNat 39031, .negSucc 10122, .ofNat 1978, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s43 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 3, .ofNat 3, .negSucc 2, .ofNat 11, .negSucc 15, .negSucc 21, .ofNat 100, .ofNat 3, .negSucc 718, .ofNat 2044, .negSucc 2955, .ofNat 2418, .negSucc 988, .negSucc 113, .ofNat 1743, .negSucc 5907, .ofNat 10685, .negSucc 9150, .negSucc 3453, .ofNat 24444, .negSucc 51300, .ofNat 93156, .negSucc 164337, .ofNat 259780, .negSucc 345093, .ofNat 385436, .negSucc 384448, .ofNat 378281, .negSucc 379512, .ofNat 336241, .negSucc 166157, .negSucc 158237, .ofNat 558686, .negSucc 887712, .ofNat 1022103, .negSucc 936223, .ofNat 703702, .negSucc 438085, .ofNat 225510, .negSucc 95108, .ofNat 32337, .negSucc 8645, .ofNat 1750, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s44 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 1, .negSucc 5, .ofNat 16, .negSucc 17, .ofNat 30, .negSucc 93, .ofNat 178, .negSucc 100, .negSucc 211, .ofNat 67, .ofNat 1933, .negSucc 5860, .ofNat 8700, .negSucc 6917, .ofNat 1294, .ofNat 4293, .negSucc 10996, .ofNat 27723, .negSucc 60109, .ofNat 97634, .negSucc 117374, .ofNat 103443, .negSucc 61086, .ofNat 10638, .ofNat 31091, .negSucc 63154, .ofNat 96103, .negSucc 137002, .ofNat 181424, .negSucc 222623, .ofNat 263725, .negSucc 310554, .ofNat 351917, .negSucc 359176, .ofNat 313176, .negSucc 226386, .ofNat 133398, .negSucc 63229, .ofNat 23735, .negSucc 6897, .ofNat 1498, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s45 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .ofNat 1, .negSucc 20, .ofNat 48, .negSucc 50, .ofNat 23, .ofNat 15, .negSucc 82, .ofNat 235, .negSucc 442, .ofNat 467, .ofNat 149, .negSucc 1688, .ofNat 3647, .negSucc 4743, .ofNat 3728, .ofNat 404, .negSucc 9175, .ofNat 24102, .negSucc 43482, .ofNat 59750, .negSucc 61705, .ofNat 41074, .ofNat 2539, .negSucc 63196, .ofNat 133575, .negSucc 204607, .ofNat 260866, .negSucc 288556, .ofNat 304373, .negSucc 376391, .ofNat 592180, .negSucc 975780, .ofNat 1425436, .negSucc 1748875, .ofNat 1786665, .negSucc 1521860, .ofNat 1081785, .negSucc 640340, .ofNat 313766, .negSucc 125949, .ofNat 40754, .negSucc 10373, .ofNat 2001, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s46 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 3, .negSucc 2, .negSucc 14, .ofNat 116, .negSucc 267, .ofNat 309, .negSucc 153, .negSucc 4, .negSucc 104, .ofNat 388, .negSucc 488, .ofNat 908, .negSucc 3746, .ofNat 10875, .negSucc 20317, .ofNat 25885, .negSucc 22976, .ofNat 14574, .negSucc 7729, .ofNat 2002, .ofNat 14765, .negSucc 52845, .ofNat 102033, .negSucc 133400, .ofNat 128188, .negSucc 108100, .ofNat 130812, .negSucc 240436, .ofNat 407534, .negSucc 518841, .ofNat 448220, .negSucc 163847, .negSucc 225753, .ofNat 540396, .negSucc 655026, .ofNat 572240, .negSucc 389387, .ofNat 211509, .negSucc 92091, .ofNat 31878, .negSucc 8601, .ofNat 1748, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s47 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 4, .negSucc 8, .ofNat 3, .ofNat 12, .negSucc 24, .ofNat 55, .negSucc 133, .ofNat 263, .negSucc 477, .ofNat 839, .negSucc 1177, .ofNat 1176, .negSucc 1438, .ofNat 4642, .negSucc 14020, .ofNat 28583, .negSucc 40876, .ofNat 43951, .negSucc 40938, .ofNat 40200, .negSucc 36088, .ofNat 3360, .ofNat 76565, .negSucc 184214, .ofNat 267435, .negSucc 285036, .ofNat 250713, .negSucc 242555, .ofNat 364401, .negSucc 668605, .ofNat 1094391, .negSucc 1497324, .ofNat 1764743, .negSucc 1895267, .ofNat 1947486, .negSucc 1930453, .ofNat 1784120, .negSucc 1469063, .ofNat 1041159, .negSucc 621370, .ofNat 307579, .negSucc 124518, .ofNat 40528, .negSucc 10351, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s48 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 14, .negSucc 5, .ofNat 8, .negSucc 0, .negSucc 55, .ofNat 110, .negSucc 16, .negSucc 328, .ofNat 889, .negSucc 1426, .ofNat 1675, .negSucc 1649, .ofNat 1430, .negSucc 506, .negSucc 1544, .ofNat 2878, .ofNat 1000, .negSucc 13502, .ofNat 32544, .negSucc 51503, .ofNat 67273, .negSucc 87780, .ofNat 126622, .negSucc 184287, .ofNat 237887, .negSucc 262853, .ofNat 274227, .negSucc 335680, .ofNat 500089, .negSucc 724082, .ofNat 858501, .negSucc 759504, .ofNat 425921, .negSucc 16682, .negSucc 275515, .ofNat 364630, .negSucc 298335, .ofNat 179816, .negSucc 83509, .ofNat 30131, .negSucc 8349, .ofNat 1725, .negSucc 250, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s49 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 4, .ofNat 10, .negSucc 10, .ofNat 18, .negSucc 99, .ofNat 435, .negSucc 1161, .ofNat 1998, .negSucc 2319, .ofNat 2001, .negSucc 1657, .ofNat 1699, .negSucc 2333, .ofNat 5611, .negSucc 15887, .ofNat 35897, .negSucc 63162, .ofNat 93708, .negSucc 129556, .ofNat 177600, .negSucc 238069, .ofNat 300479, .negSucc 358879, .ofNat 425677, .negSucc 515220, .ofNat 608475, .negSucc 639736, .ofNat 519147, .negSucc 171461, .negSucc 416652, .ofNat 1144448, .negSucc 1790249, .ofNat 2108887, .negSucc 1989490, .ofNat 1532692, .negSucc 969243, .ofNat 501975, .negSucc 211186, .ofNat 71136, .negSucc 18746, .ofNat 3727, .negSucc 525, .ofNat 47, .negSucc 1]
noncomputable def poly19_49_s50 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 2, .ofNat 3, .negSucc 3, .ofNat 8, .negSucc 7, .ofNat 48, .negSucc 228, .ofNat 538, .negSucc 790, .ofNat 898, .negSucc 1029, .ofNat 1360, .negSucc 1786, .ofNat 2285, .negSucc 4087, .ofNat 10664, .negSucc 26036, .ofNat 50112, .negSucc 76196, .ofNat 95863, .negSucc 106494, .ofNat 110554, .negSucc 104933, .ofNat 73309, .ofNat 5421, .negSucc 135596, .ofNat 290777, .negSucc 430162, .ofNat 544803, .negSucc 692407, .ofNat 965737, .negSucc 1394235, .ofNat 1865935, .negSucc 2167668, .ofNat 2132106, .negSucc 1762019, .ofNat 1219707, .negSucc 704673, .ofNat 337689, .negSucc 132867, .ofNat 42253, .negSucc 10602, .ofNat 2023, .negSucc 275, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s51 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .negSucc 5, .ofNat 11, .negSucc 20, .ofNat 162, .negSucc 638, .ofNat 1467, .negSucc 2325, .ofNat 2859, .negSucc 3146, .ofNat 3691, .negSucc 4788, .ofNat 6738, .negSucc 12466, .ofNat 30368, .negSucc 71245, .ofNat 138082, .negSucc 218667, .ofNat 292628, .negSucc 347547, .ofNat 382633, .negSucc 388992, .ofNat 328809, .negSucc 150153, .negSucc 160917, .ofNat 545715, .negSucc 917322, .ofNat 1272214, .negSucc 1764598, .ofNat 2633049, .negSucc 3987412, .ofNat 5615639, .negSucc 7000625, .ofNat 7584720, .negSucc 7104175, .ofNat 5742412, .negSucc 3997527, .ofNat 2387601, .negSucc 1215942, .ofNat 523182, .negSucc 187724, .ofNat 55154, .negSucc 12925, .ofNat 2324, .negSucc 300, .ofNat 25, .negSucc 0]
noncomputable def poly19_49_s52 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0, .negSucc 12, .ofNat 28, .negSucc 10, .negSucc 25, .negSucc 8, .ofNat 235, .negSucc 689, .ofNat 1096, .negSucc 834, .negSucc 214, .ofNat 836, .negSucc 85, .ofNat 1245, .negSucc 11906, .ofNat 33721, .negSucc 48870, .ofNat 25947, .ofNat 46921, .negSucc 140445, .ofNat 221971, .negSucc 321234, .ofNat 519727, .negSucc 835084, .ofNat 1135309, .negSucc 1230541, .ofNat 1088286, .negSucc 941803, .ofNat 1137222, .negSucc 1818295, .ofNat 2727628, .negSucc 3342698, .ofNat 3283407, .negSucc 2640639, .ofNat 1895203, .negSucc 1488316, .ofNat 1471168, .negSucc 1558736, .ofNat 1463074, .negSucc 1131713, .ofNat 709621, .negSucc 359257, .ofNat 146050, .negSucc 47129, .ofNat 11825, .negSucc 2227, .ofNat 297, .negSucc 24, .ofNat 1]
noncomputable def poly19_49_s53 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 6, .ofNat 8, .negSucc 3, .ofNat 11, .negSucc 18, .negSucc 63, .ofNat 346, .negSucc 627, .ofNat 136, .ofNat 1743, .negSucc 3960, .ofNat 4184, .negSucc 1769, .negSucc 1513, .ofNat 6208, .negSucc 18190, .ofNat 41666, .negSucc 69100, .ofNat 84172, .negSucc 76710, .ofNat 47249, .ofNat 9942, .negSucc 120159, .ofNat 306463, .negSucc 549003, .ofNat 782811, .negSucc 953466, .ofNat 1069445, .negSucc 1181654, .ofNat 1310738, .negSucc 1411439, .ofNat 1414500, .negSucc 1290533, .ofNat 1067151, .negSucc 799524, .ofNat 538995, .negSucc 321521, .ofNat 165736, .negSucc 71875, .ofNat 25485, .negSucc 7149, .ofNat 1521, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly19_49_s54 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 1, .negSucc 20, .ofNat 71, .negSucc 101, .ofNat 82, .negSucc 65, .ofNat 126, .negSucc 212, .ofNat 180, .negSucc 109, .ofNat 721, .negSucc 3027, .ofNat 6973, .negSucc 10779, .ofNat 12823, .negSucc 13863, .ofNat 15493, .negSucc 15986, .ofNat 10890, .negSucc 1375, .ofNat 1538, .negSucc 31734, .ofNat 98799, .negSucc 183390, .ofNat 252642, .negSucc 285901, .ofNat 281892, .negSucc 242707, .ofNat 169069, .negSucc 85780, .ofNat 59531, .negSucc 161380, .ofNat 393759, .negSucc 660761, .ofNat 826200, .negSucc 811203, .ofNat 642198, .negSucc 414601, .ofNat 218635, .negSucc 93611, .ofNat 32108, .negSucc 8623, .ofNat 1749, .negSucc 251, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s55 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 4, .negSucc 19, .ofNat 29, .negSucc 17, .ofNat 11, .negSucc 0, .negSucc 112, .ofNat 390, .negSucc 657, .ofNat 546, .ofNat 198, .negSucc 1276, .ofNat 1912, .negSucc 1687, .ofNat 691, .ofNat 2414, .negSucc 11577, .ofNat 29496, .negSucc 51142, .ofNat 63972, .negSucc 58561, .ofNat 38946, .negSucc 15737, .negSucc 17719, .ofNat 96748, .negSucc 255039, .ofNat 474456, .negSucc 684322, .ofNat 843796, .negSucc 1033768, .ofNat 1430754, .negSucc 2133212, .ofNat 2989164, .negSucc 3625463, .ofNat 3698976, .negSucc 3151944, .ofNat 2238489, .negSucc 1321301, .ofNat 644558, .negSucc 257319, .ofNat 82778, .negSucc 20954, .ofNat 4023, .negSucc 550, .ofNat 48, .negSucc 1]
noncomputable def poly19_49_s56 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 3, .ofNat 7, .negSucc 4, .ofNat 9, .negSucc 7, .negSucc 1, .negSucc 52, .ofNat 236, .negSucc 470, .ofNat 669, .negSucc 888, .ofNat 1200, .negSucc 1509, .ofNat 1683, .negSucc 2021, .ofNat 4212, .negSucc 11627, .ofNat 26884, .negSucc 47833, .ofNat 67451, .negSucc 79363, .ofNat 82534, .negSucc 78153, .ofNat 60588, .negSucc 12017, .negSucc 88736, .ofNat 242792, .negSucc 414224, .ofNat 551105, .negSucc 642226, .ofNat 749104, .negSucc 953392, .ofNat 1252713, .negSucc 1520053, .ofNat 1590434, .negSucc 1396803, .ofNat 1020279, .negSucc 616856, .ofNat 306891, .negSucc 124452, .ofNat 40525, .negSucc 10351, .ofNat 2000, .negSucc 274, .ofNat 24, .negSucc 0]
noncomputable def poly19_49_s57 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 0, .negSucc 3, .negSucc 17, .ofNat 94, .negSucc 175, .ofNat 192, .negSucc 205, .ofNat 416, .negSucc 869, .ofNat 1251, .negSucc 1309, .ofNat 1870, .negSucc 4938, .ofNat 11638, .negSucc 20141, .ofNat 27954, .negSucc 37226, .ofNat 54430, .negSucc 80744, .ofNat 105352, .negSucc 116874, .ofNat 125908, .negSucc 167787, .ofNat 267868, .negSucc 399844, .ofNat 491903, .negSucc 486262, .ofNat 384212, .negSucc 217884, .negSucc 12083, .ofNat 340134, .negSucc 763728, .ofNat 1185668, .negSucc 1452317, .ofNat 1459029, .negSucc 1222378, .ofNat 859918, .negSucc 508045, .ofNat 250724, .negSucc 102234, .ofNat 33857, .negSucc 8875, .ofNat 1772, .negSucc 252, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s58 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 4, .negSucc 2, .ofNat 12, .negSucc 9, .ofNat 11, .negSucc 8, .negSucc 51, .ofNat 173, .negSucc 241, .ofNat 151, .ofNat 120, .negSucc 518, .ofNat 899, .negSucc 1072, .ofNat 804, .ofNat 646, .negSucc 4305, .ofNat 9233, .negSucc 10752, .ofNat 3757, .ofNat 10676, .negSucc 23820, .ofNat 27383, .negSucc 23353, .ofNat 21087, .negSucc 16735, .negSucc 24437, .ofNat 147947, .negSucc 350301, .ofNat 541469, .negSucc 598347, .ofNat 482290, .negSucc 295916, .ofNat 198648, .negSucc 259216, .ofNat 401147, .negSucc 489915, .ofNat 455635, .negSucc 329611, .ofNat 188276, .negSucc 85239, .ofNat 30382, .negSucc 8372, .ofNat 1726, .negSucc 250, .ofNat 23, .negSucc 0]
noncomputable def poly19_49_s59 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 8, .ofNat 1, .ofNat 16, .negSucc 19, .ofNat 18, .negSucc 11, .negSucc 100, .ofNat 449, .negSucc 945, .ofNat 1251, .negSucc 1050, .ofNat 400, .ofNat 228, .negSucc 334, .negSucc 511, .ofNat 4193, .negSucc 15491, .ofNat 38612, .negSucc 69250, .ofNat 92985, .negSucc 97689, .ofNat 88497, .negSucc 83310, .ofNat 86597, .negSucc 73213, .ofNat 18047, .ofNat 44579, .negSucc 11196, .negSucc 191533, .ofNat 467910, .negSucc 544832, .ofNat 171597, .ofNat 628373, .negSucc 1512892, .ofNat 2055685, .negSucc 2048976, .ofNat 1606259, .negSucc 1015896, .ofNat 522277, .negSucc 217583, .ofNat 72588, .negSucc 18973, .ofNat 3749, .negSucc 526, .ofNat 47, .negSucc 1]

noncomputable def poly19_49 : ℕ → List ℤ
  | 0 => poly19_49_s0
  | 1 => poly19_49_s1
  | 2 => poly19_49_s2
  | 3 => poly19_49_s3
  | 4 => poly19_49_s4
  | 5 => poly19_49_s5
  | 6 => poly19_49_s6
  | 7 => poly19_49_s7
  | 8 => poly19_49_s8
  | 9 => poly19_49_s9
  | 10 => poly19_49_s10
  | 11 => poly19_49_s11
  | 12 => poly19_49_s12
  | 13 => poly19_49_s13
  | 14 => poly19_49_s14
  | 15 => poly19_49_s15
  | 16 => poly19_49_s16
  | 17 => poly19_49_s17
  | 18 => poly19_49_s18
  | 19 => poly19_49_s19
  | 20 => poly19_49_s20
  | 21 => poly19_49_s21
  | 22 => poly19_49_s22
  | 23 => poly19_49_s23
  | 24 => poly19_49_s24
  | 25 => poly19_49_s25
  | 26 => poly19_49_s26
  | 27 => poly19_49_s27
  | 28 => poly19_49_s28
  | 29 => poly19_49_s29
  | 30 => poly19_49_s30
  | 31 => poly19_49_s31
  | 32 => poly19_49_s32
  | 33 => poly19_49_s33
  | 34 => poly19_49_s34
  | 35 => poly19_49_s35
  | 36 => poly19_49_s36
  | 37 => poly19_49_s37
  | 38 => poly19_49_s38
  | 39 => poly19_49_s39
  | 40 => poly19_49_s40
  | 41 => poly19_49_s41
  | 42 => poly19_49_s42
  | 43 => poly19_49_s43
  | 44 => poly19_49_s44
  | 45 => poly19_49_s45
  | 46 => poly19_49_s46
  | 47 => poly19_49_s47
  | 48 => poly19_49_s48
  | 49 => poly19_49_s49
  | 50 => poly19_49_s50
  | 51 => poly19_49_s51
  | 52 => poly19_49_s52
  | 53 => poly19_49_s53
  | 54 => poly19_49_s54
  | 55 => poly19_49_s55
  | 56 => poly19_49_s56
  | 57 => poly19_49_s57
  | 58 => poly19_49_s58
  | 59 => poly19_49_s59
  | 60 => []
  | 61 => polyD19_49
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit19_49 : OrbitCert where
  a := 19
  b := 49
  k := 3
  n := 60
  node := node19_49
  win := winIdx19_49
  lose := loseIdx19_49
  dist := dist19_49
  poly := poly19_49
  polyD := polyD19_49

theorem orbit19_49_graph : orbit19_49.checkGraph = true := by
  decide +kernel

theorem orbit19_49_harmonic_part1 :
    (List.range' 0 20).all orbit19_49.harmonicAt = true := by
  decide +kernel

theorem orbit19_49_harmonic_part2 :
    (List.range' 20 20).all orbit19_49.harmonicAt = true := by
  decide +kernel

theorem orbit19_49_harmonic_part3 :
    (List.range' 40 20).all orbit19_49.harmonicAt = true := by
  decide +kernel

theorem orbit19_49_harmonic : ∀ i < orbit19_49.n, orbit19_49.harmonicAt i = true := by
  intro i hi
  have hn : orbit19_49.n = 60 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60)) with h | h | h
  · exact range'_all_apply orbit19_49_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit19_49_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit19_49_harmonic_part3 (by omega) (by omega)

theorem orbit19_49_excess :
    zpolyEq (orbit19_49.excessPoly 29 51 5)
      (zpolyShift 5 (zpolyMulOneSub2W polyR19_49)) = true := by
  decide +kernel

theorem polyR19_49_bern : bernCert polyR19_49 bernR19_49 = true := by
  decide +kernel

theorem polyD19_49_bern : bernCert polyD19_49 bernD19_49 = true := by
  decide +kernel

theorem polyR19_49_quarter : homogQuarter polyR19_49 = (6233939248151584877770398708, 47) := by
  decide +kernel

theorem polyD19_49_quarter : homogQuarter polyD19_49 = (303740821309617627712113417340, 49) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{19/49} ⊆ S_{19/49}`: the cap is obstructed. -/
theorem coarseGrid_subset_19_49 :
    CoarseGrid 49 ⊆ ReachableOneSubL ((19 : ℝ) / 49) := by
  have hmem : (19, 49) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (19, 49) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 19/49`. -/
theorem no_schweinsberg_19_49 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((19 : ℝ) / 49) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 19) (b := 49)
    (by omega) (by omega) coarseGrid_subset_19_49

theorem fortune_19_49_mem :
    ((181 : ℝ) / 392) ∈ Set.Ioo ((19 : ℝ) / 49) (1 - ((19 : ℝ) / 49)) := by
  constructor <;> norm_num

theorem stake_19_49_lt_boldStake :
    ((151 : ℝ) / 392) < boldStake ((19 : ℝ) / 49) ((181 : ℝ) / 392) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_19_49 :
    IsValidStake ((19 : ℝ) / 49) ((181 : ℝ) / 392) ((151 : ℝ) / 392) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR19_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR19_49 w :=
  zpolyEval_pos_of_bernCert polyR19_49_bern hw

lemma polyD19_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD19_49 w :=
  zpolyEval_pos_of_bernCert polyD19_49_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 19/49` at
`(181/392, 151/392)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_19_49_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((19 : ℝ) / 49) w Q) :
    bellmanExcess w Q ((181 : ℝ) / 392) ((151 : ℝ) / 392) =
      w ^ 5 * (1 - 2 * w) * zpolyEval polyR19_49 w / zpolyEval polyD19_49 w :=
  orbit19_49.excess_eq orbit19_49_graph orbit19_49_harmonic
    (ix := 29) (ip := 51) (im := 5) (by decide) (by decide) (by decide)
    orbit19_49_excess
    (by rw [show orbit19_49.a = 19 from rfl, show orbit19_49.b = 49 from rfl]; norm_num)
    (by rw [show orbit19_49.node 29 = 181 from rfl, show orbit19_49.M = 392 from rfl]; norm_num)
    (by rw [show orbit19_49.node 51 = 332 from rfl, show orbit19_49.M = 392 from rfl]; norm_num)
    (by rw [show orbit19_49.node 5 = 30 from rfl, show orbit19_49.M = 392 from rfl]; norm_num)
    hw (polyD19_49_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_19_49_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((19 : ℝ) / 49) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((181 : ℝ) / 392) ((151 : ℝ) / 392) =
      1558484812037896219442599677 / 9719706281907764086787629354880 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_19_49_eq_rat hw hQ, zpolyEval_quarter polyR19_49_quarter,
    zpolyEval_quarter polyD19_49_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `151/392` strictly beats bold play at `181/392`. -/
theorem bellmanExcess_19_49_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((19 : ℝ) / 49) w Q) :
    0 < bellmanExcess w Q ((181 : ℝ) / 392) ((151 : ℝ) / 392) := by
  rw [bellmanExcess_19_49_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR19_49_pos hw
  have hD_pos := polyD19_49_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (19/49) w` has strictly positive
one-step Bellman excess at `(181/392, 151/392)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_19_49_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((19 : ℝ) / 49) w) ((181 : ℝ) / 392) ((151 : ℝ) / 392) :=
  bellmanExcess_19_49_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 19/49` (used in `Sturm50`). -/
theorem witness_19_49 :
    ∃ x s : ℝ, x ∈ DyadicOver 49 ∧ s ∈ DyadicOver 49 ∧
      0 < s ∧ s < boldStake ((19 : ℝ) / 49) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((19 : ℝ) / 49) w) x s :=
  ⟨((181 : ℝ) / 392), ((151 : ℝ) / 392),
    ⟨3, 181, by push_cast; norm_num⟩,
    ⟨3, 151, by push_cast; norm_num⟩,
    by norm_num, stake_19_49_lt_boldStake, fun _ hw => boldValue_19_49_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 19/49` (used in `Sturm50`). -/
theorem valid_witness_19_49 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((19 : ℝ) / 49) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((19 : ℝ) / 49) w) x s :=
  ⟨((181 : ℝ) / 392), ⟨by norm_num, by norm_num⟩, ((151 : ℝ) / 392), isValidStake_19_49,
    fun _ hw => boldValue_19_49_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

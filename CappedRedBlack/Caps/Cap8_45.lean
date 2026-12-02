module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 8/45`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 3/10` and stake `s = 1/6` (bold stake `8/45`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 49 states `node i / 90`
(`90 = 2^1 · 45`). Each state's bold value is `poly i / D` with `D` of degree
46; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 40. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node8_45 : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 14
  | 8 => 16
  | 9 => 18
  | 10 => 20
  | 11 => 22
  | 12 => 24
  | 13 => 26
  | 14 => 27
  | 15 => 28
  | 16 => 30
  | 17 => 32
  | 18 => 34
  | 19 => 36
  | 20 => 38
  | 21 => 40
  | 22 => 42
  | 23 => 43
  | 24 => 44
  | 25 => 46
  | 26 => 48
  | 27 => 50
  | 28 => 52
  | 29 => 54
  | 30 => 56
  | 31 => 58
  | 32 => 59
  | 33 => 60
  | 34 => 62
  | 35 => 64
  | 36 => 66
  | 37 => 68
  | 38 => 70
  | 39 => 72
  | 40 => 74
  | 41 => 75
  | 42 => 76
  | 43 => 78
  | 44 => 80
  | 45 => 82
  | 46 => 84
  | 47 => 86
  | 48 => 88
  | 49 => 0
  | 50 => 90
  | _ => 0

noncomputable def winIdx8_45 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 6
  | 3 => 8
  | 4 => 10
  | 5 => 11
  | 6 => 12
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
  | 29 => 38
  | 30 => 39
  | 31 => 40
  | 32 => 41
  | 33 => 42
  | 34 => 43
  | 35 => 44
  | 36 => 45
  | 37 => 46
  | 38 => 47
  | 39 => 48
  | 40 => 50
  | 41 => 50
  | 42 => 50
  | 43 => 50
  | 44 => 50
  | 45 => 50
  | 46 => 50
  | 47 => 50
  | 48 => 50
  | _ => 49

noncomputable def loseIdx8_45 : ℕ → ℕ
  | 0 => 49
  | 1 => 49
  | 2 => 49
  | 3 => 49
  | 4 => 49
  | 5 => 49
  | 6 => 49
  | 7 => 49
  | 8 => 49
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
  | 30 => 21
  | 31 => 22
  | 32 => 23
  | 33 => 24
  | 34 => 25
  | 35 => 26
  | 36 => 27
  | 37 => 28
  | 38 => 29
  | 39 => 30
  | 40 => 31
  | 41 => 33
  | 42 => 34
  | 43 => 36
  | 44 => 38
  | 45 => 40
  | 46 => 43
  | 47 => 45
  | 48 => 47
  | _ => 49

noncomputable def dist8_45 : ℕ → ℕ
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
  | 20 => 3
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
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 2
  | 37 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 1
  | 41 => 1
  | 42 => 1
  | 43 => 1
  | 44 => 1
  | 45 => 1
  | 46 => 1
  | 47 => 1
  | 48 => 1
  | _ => 0

/-- Common denominator `D` (degree 46) of every orbit value. -/
noncomputable def polyD8_45 : List ℤ := [.ofNat 1, .negSucc 23, .ofNat 285, .negSucc 2221, .ofNat 12746, .negSucc 57185, .ofNat 208379, .negSucc 632352, .ofNat 1626156, .negSucc 3587063, .ofNat 6842295, .negSucc 11335454, .ofNat 16310656, .negSucc 20255278, .ofNat 21306277, .negSucc 18050550, .ofNat 10329151, .ofNat 436819, .negSucc 11626753, .ofNat 20317875, .negSucc 24251811, .ofNat 22486965, .negSucc 15607953, .ofNat 5553751, .ofNat 4859322, .negSucc 12689416, .ofNat 15797192, .negSucc 13655244, .ofNat 7612876, .negSucc 343774, .negSucc 5353576, .ofNat 7789440, .negSucc 6962224, .ofNat 4205001, .negSucc 1225523, .negSucc 797873, .ofNat 1567493, .negSucc 1438527, .ofNat 952653, .negSucc 494647, .ofNat 205813, .negSucc 68501, .ofNat 17925, .negSucc 3563, .ofNat 507, .negSucc 45, .ofNat 2]

/-- Stripped excess numerator core `R` (degree 40). -/
noncomputable def polyR8_45 : List ℤ := [.ofNat 1, .negSucc 23, .ofNat 283, .negSucc 2179, .ofNat 12312, .negSucc 54258, .ofNat 193945, .negSucc 577043, .ofNat 1455234, .negSucc 3150653, .ofNat 5907176, .negSucc 9639590, .ofNat 13707378, .negSucc 16920267, .ofNat 17914428, .negSucc 15802934, .ofNat 10751789, .negSucc 4087592, .negSucc 2203077, .ofNat 6331752, .negSucc 7443612, .ofNat 5854029, .negSucc 2739954, .negSucc 466774, .ofNat 2656927, .negSucc 3369463, .ofNat 2800972, .negSucc 1561045, .ofNat 317528, .ofNat 495106, .negSucc 780301, .ofNat 691370, .negSucc 455708, .ofNat 237872, .negSucc 99843, .ofNat 33542, .negSucc 8849, .ofNat 1771, .negSucc 252, .ofNat 23, .negSucc 0]

noncomputable def bernR8_45 : List ℕ := [13717809, 647285646, 14993659860, 227214546520, 2532657286560, 22134280508096, 157872398138112, 944439387414528, 4833159013371648, 21472847909377024, 83768895697057792, 289518854515953664, 892769191435878400, 2470124451251568640, 6159878227534217216, 13894798169971359744, 28429802825867657216, 52876191472177774592, 89531751164631842816, 138152031019074060288, 194364272329735798784, 249323203370170712064, 291474135974181601280, 310259977371676311552, 300277025772136300544, 263718685423454650368, 209643017533277601792, 150366871514221903872, 96924814451394215936, 55874186575993634816, 28633761331309182976, 12948654737569349632, 5119755111668645888, 1749427281597562880, 508911001320554496, 123545971220021248, 24350059386634240, 3742737580949504, 420838075531264, 30786325577728, 1099511627776]

noncomputable def bernD8_45 : List ℕ := [8028510210, 369311469660, 8431100463852, 127222850433888, 1425976308030288, 12649815601133760, 92414941635800384, 571286829989006336, 3047243424236495104, 14232097322898110464, 58865010827710948352, 217546282003328937984, 723537172618443792384, 2178227160098937348096, 5963935904954019725312, 14908399060666879574016, 34132705004138107305984, 71757509166650045890560, 138808196838833912283136, 247465647433399498440704, 407094750186316020842496, 618484696239033123078144, 868244341138288162111488, 1126479441461160330657792, 1350603887190546155831296, 1495818434130558475829248, 1529201353741678225129472, 1441569216407590796263424, 1251396671864644648828928, 998593515215853283442688, 730951047451673102385152, 489519256712694493872128, 299009910495765373911040, 165968968725409275314176, 83343939401137715675136, 37664278004594406064128, 15220459698063899885568, 5457665482628926537728, 1720001165977725173760, 470771322433606516736, 110207127985034625024, 21625155112679768064, 3459389036425117696, 433277950087921664, 39846301390602240, 2392537302040576, 70368744177664]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly8_45_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 153, .negSucc 785, .ofNat 2503, .negSucc 3530, .negSucc 10907, .ofNat 93270, .negSucc 365523, .ofNat 1021313, .negSucc 2238595, .ofNat 3978273, .negSucc 5761152, .ofNat 6638050, .negSucc 5542300, .ofNat 1963208, .ofNat 3453134, .negSucc 8879565, .ofNat 12064284, .negSucc 11517097, .ofNat 7390502, .negSucc 1452243, .negSucc 3862037, .ofNat 6713039, .negSucc 6659273, .ofNat 4585112, .negSucc 1947955, .negSucc 76913, .ofNat 1041762, .negSucc 1137902, .ofNat 815400, .negSucc 444793, .ofNat 191671, .negSucc 65476, .ofNat 17466, .negSucc 3519, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 153, .negSucc 785, .ofNat 2503, .negSucc 3530, .negSucc 10907, .ofNat 93270, .negSucc 365523, .ofNat 1021313, .negSucc 2238595, .ofNat 3978273, .negSucc 5761152, .ofNat 6638050, .negSucc 5542300, .ofNat 1963208, .ofNat 3453134, .negSucc 8879565, .ofNat 12064284, .negSucc 11517097, .ofNat 7390502, .negSucc 1452243, .negSucc 3862037, .ofNat 6713039, .negSucc 6659273, .ofNat 4585112, .negSucc 1947955, .negSucc 76913, .ofNat 1041762, .negSucc 1137902, .ofNat 815400, .negSucc 444793, .ofNat 191671, .negSucc 65476, .ofNat 17466, .negSucc 3519, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 87, .ofNat 961, .negSucc 6906, .ofNat 36599, .negSucc 151948, .ofNat 513120, .negSucc 1444621, .ofNat 3448014, .negSucc 7053983, .ofNat 12444637, .negSucc 18947711, .ofNat 24736794, .negSucc 27152267, .ofNat 23789808, .negSucc 13946562, .negSucc 444227, .ofNat 15171837, .negSucc 25456315, .ofNat 28150842, .negSucc 23172319, .ofNat 13340411, .negSucc 2802706, .negSucc 4951035, .ofNat 8381891, .negSucc 7990623, .ofNat 5465949, .negSucc 2584411, .ofNat 469515, .ofNat 572195, .negSucc 789749, .ofNat 604582, .negSucc 342381, .ofNat 152270, .negSucc 53705, .ofNat 14826, .negSucc 3100, .ofNat 463, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 153, .negSucc 785, .ofNat 2503, .negSucc 3530, .negSucc 10907, .ofNat 93270, .negSucc 365523, .ofNat 1021313, .negSucc 2238595, .ofNat 3978273, .negSucc 5761152, .ofNat 6638050, .negSucc 5542300, .ofNat 1963208, .ofNat 3453134, .negSucc 8879565, .ofNat 12064284, .negSucc 11517097, .ofNat 7390502, .negSucc 1452243, .negSucc 3862037, .ofNat 6713039, .negSucc 6659273, .ofNat 4585112, .negSucc 1947955, .negSucc 76913, .ofNat 1041762, .negSucc 1137902, .ofNat 815400, .negSucc 444793, .ofNat 191671, .negSucc 65476, .ofNat 17466, .negSucc 3519, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 40, .ofNat 414, .negSucc 2721, .ofNat 13005, .negSucc 47731, .ofNat 138583, .negSucc 321798, .ofNat 591892, .negSucc 819068, .ofNat 685144, .ofNat 253687, .negSucc 2299568, .ofNat 5223121, .negSucc 8029216, .ofNat 9187572, .negSucc 7379533, .ofNat 2398798, .ofNat 4394887, .negSucc 10486470, .ofNat 13368734, .negSucc 11830083, .ofNat 6606573, .ofNat 4094, .negSucc 5342782, .ofNat 7690861, .negSucc 6931562, .ofNat 4274390, .negSucc 1350841, .negSucc 675000, .ofNat 1480615, .negSucc 1391109, .ofNat 932333, .negSucc 487861, .ofNat 204096, .negSucc 68190, .ofNat 17889, .negSucc 3561, .ofNat 507, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 700, .negSucc 4969, .ofNat 26079, .negSucc 107593, .ofNat 362825, .negSucc 1026892, .ofNat 2486192, .negSucc 5221057, .ofNat 9604164, .negSucc 15567876, .ofNat 22271613, .negSucc 27994029, .ofNat 30457589, .negSucc 27621377, .ofNat 18698708, .negSucc 4912783, .negSucc 10516797, .ofNat 23357745, .negSucc 29991623, .ofNat 28916947, .negSucc 21338697, .ofNat 10523519, .negSucc 286479, .negSucc 6570076, .ofNat 9107579, .negSucc 8123517, .ofNat 5328716, .negSucc 2390479, .ofNat 314486, .ofNat 667787, .negSucc 838002, .ofNat 624563, .negSucc 349010, .ofNat 153959, .negSucc 54014, .ofNat 14862, .negSucc 3102, .ofNat 463, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 87, .ofNat 961, .negSucc 6906, .ofNat 36599, .negSucc 151948, .ofNat 513120, .negSucc 1444621, .ofNat 3448014, .negSucc 7053983, .ofNat 12444637, .negSucc 18947711, .ofNat 24736794, .negSucc 27152267, .ofNat 23789808, .negSucc 13946562, .negSucc 444227, .ofNat 15171837, .negSucc 25456315, .ofNat 28150842, .negSucc 23172319, .ofNat 13340411, .negSucc 2802706, .negSucc 4951035, .ofNat 8381891, .negSucc 7990623, .ofNat 5465949, .negSucc 2584411, .ofNat 469515, .ofNat 572195, .negSucc 789749, .ofNat 604582, .negSucc 342381, .ofNat 152270, .negSucc 53705, .ofNat 14826, .negSucc 3100, .ofNat 463, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 223, .negSucc 1592, .ofNat 8607, .negSucc 37495, .ofNat 136969, .negSucc 430089, .ofNat 1179194, .negSucc 2849894, .ofNat 6104939, .negSucc 11625282, .ofNat 19699158, .negSucc 29683195, .ofNat 39655729, .negSucc 46658889, .ofNat 47690151, .negSucc 41112194, .ofNat 27734074, .negSucc 10846208, .negSucc 4962049, .ofNat 15650252, .negSucc 19288554, .ofNat 16571753, .negSucc 10142367, .ofNat 3203178, .ofNat 1826443, .negSucc 4014322, .ofNat 3808767, .negSucc 2376384, .ofNat 847776, .ofNat 143578, .negSucc 507948, .ofNat 468754, .negSucc 292063, .ofNat 137941, .negSucc 50650, .ofNat 14365, .negSucc 3056, .ofNat 461, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 153, .negSucc 785, .ofNat 2503, .negSucc 3530, .negSucc 10907, .ofNat 93270, .negSucc 365523, .ofNat 1021313, .negSucc 2238595, .ofNat 3978273, .negSucc 5761152, .ofNat 6638050, .negSucc 5542300, .ofNat 1963208, .ofNat 3453134, .negSucc 8879565, .ofNat 12064284, .negSucc 11517097, .ofNat 7390502, .negSucc 1452243, .negSucc 3862037, .ofNat 6713039, .negSucc 6659273, .ofNat 4585112, .negSucc 1947955, .negSucc 76913, .ofNat 1041762, .negSucc 1137902, .ofNat 815400, .negSucc 444793, .ofNat 191671, .negSucc 65476, .ofNat 17466, .negSucc 3519, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 436, .negSucc 2962, .ofNat 14751, .negSucc 57118, .ofNat 178453, .negSucc 460918, .ofNat 1001329, .negSucc 1854075, .ofNat 2960160, .negSucc 4126080, .ofNat 5101542, .negSucc 5711596, .ofNat 5906634, .negSucc 5636017, .ofNat 4648484, .negSucc 2489002, .negSucc 1136524, .ofNat 5817783, .negSucc 10208770, .ofNat 12488466, .negSucc 11367637, .ofNat 6981504, .negSucc 986164, .negSucc 4279746, .ofNat 7028459, .negSucc 6848114, .ofNat 4653992, .negSucc 1932651, .negSucc 128762, .ofNat 1092689, .negSucc 1171362, .ofNat 831698, .negSucc 450768, .ofNat 193286, .negSucc 65781, .ofNat 17502, .negSucc 3521, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 40, .ofNat 414, .negSucc 2721, .ofNat 13005, .negSucc 47731, .ofNat 138583, .negSucc 321798, .ofNat 591892, .negSucc 819068, .ofNat 685144, .ofNat 253687, .negSucc 2299568, .ofNat 5223121, .negSucc 8029216, .ofNat 9187572, .negSucc 7379533, .ofNat 2398798, .ofNat 4394887, .negSucc 10486470, .ofNat 13368734, .negSucc 11830083, .ofNat 6606573, .ofNat 4094, .negSucc 5342782, .ofNat 7690861, .negSucc 6931562, .ofNat 4274390, .negSucc 1350841, .negSucc 675000, .ofNat 1480615, .negSucc 1391109, .ofNat 932333, .negSucc 487861, .ofNat 204096, .negSucc 68190, .ofNat 17889, .negSucc 3561, .ofNat 507, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 700, .negSucc 4969, .ofNat 26079, .negSucc 107593, .ofNat 362825, .negSucc 1026892, .ofNat 2486192, .negSucc 5221057, .ofNat 9604164, .negSucc 15567876, .ofNat 22271613, .negSucc 27994029, .ofNat 30457589, .negSucc 27621377, .ofNat 18698708, .negSucc 4912783, .negSucc 10516797, .ofNat 23357745, .negSucc 29991623, .ofNat 28916947, .negSucc 21338697, .ofNat 10523519, .negSucc 286479, .negSucc 6570076, .ofNat 9107579, .negSucc 8123517, .ofNat 5328716, .negSucc 2390479, .ofNat 314486, .ofNat 667787, .negSucc 838002, .ofNat 624563, .negSucc 349010, .ofNat 153959, .negSucc 54014, .ofNat 14862, .negSucc 3102, .ofNat 463, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 87, .ofNat 961, .negSucc 6906, .ofNat 36599, .negSucc 151948, .ofNat 513120, .negSucc 1444621, .ofNat 3448014, .negSucc 7053983, .ofNat 12444637, .negSucc 18947711, .ofNat 24736794, .negSucc 27152267, .ofNat 23789808, .negSucc 13946562, .negSucc 444227, .ofNat 15171837, .negSucc 25456315, .ofNat 28150842, .negSucc 23172319, .ofNat 13340411, .negSucc 2802706, .negSucc 4951035, .ofNat 8381891, .negSucc 7990623, .ofNat 5465949, .negSucc 2584411, .ofNat 469515, .ofNat 572195, .negSucc 789749, .ofNat 604582, .negSucc 342381, .ofNat 152270, .negSucc 53705, .ofNat 14826, .negSucc 3100, .ofNat 463, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 220, .negSucc 1522, .ofNat 7799, .negSucc 31367, .ofNat 102722, .negSucc 280056, .ofNat 643805, .negSucc 1253094, .ofNat 2052039, .negSucc 2758397, .ofNat 2830828, .negSucc 1633834, .negSucc 1169290, .ofNat 5163258, .negSucc 9006638, .ofNat 10825968, .negSucc 9131846, .ofNat 3788048, .ofNat 3603508, .negSucc 10261236, .ofNat 13512345, .negSucc 12117241, .ofNat 6876937, .negSucc 177139, .negSucc 5257409, .ofNat 7674641, .negSucc 6948243, .ofNat 4293338, .negSucc 1355880, .negSucc 684472, .ofNat 1496270, .negSucc 1404671, .ofNat 940440, .negSucc 491383, .ofNat 205201, .negSucc 68429, .ofNat 17921, .negSucc 3563, .ofNat 507, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 221, .negSucc 1545, .ofNat 8062, .negSucc 33353, .ofNat 113829, .negSucc 328984, .ofNat 820096, .negSucc 1785520, .ofNat 3421662, .negSucc 5788312, .ofNat 8616752, .negSucc 11140783, .ofNat 12081911, .negSucc 9913469, .ofNat 3432811, .ofNat 7504599, .negSucc 21420064, .ofNat 35216952, .negSucc 44992841, .ofNat 47489371, .negSucc 41558904, .ofNat 28853052, .negSucc 13254824, .negSucc 736124, .ofNat 9831917, .negSucc 13048199, .ofNat 11590853, .negSucc 7799985, .ofNat 3883658, .negSucc 1117683, .negSucc 250776, .ofNat 609411, .negSucc 491517, .ofNat 274173, .negSucc 117144, .ofNat 39159, .negSucc 10151, .ofNat 1980, .negSucc 273, .ofNat 24, .negSucc 0]
noncomputable def poly8_45_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 223, .negSucc 1592, .ofNat 8607, .negSucc 37495, .ofNat 136969, .negSucc 430089, .ofNat 1179194, .negSucc 2849894, .ofNat 6104939, .negSucc 11625282, .ofNat 19699158, .negSucc 29683195, .ofNat 39655729, .negSucc 46658889, .ofNat 47690151, .negSucc 41112194, .ofNat 27734074, .negSucc 10846208, .negSucc 4962049, .ofNat 15650252, .negSucc 19288554, .ofNat 16571753, .negSucc 10142367, .ofNat 3203178, .ofNat 1826443, .negSucc 4014322, .ofNat 3808767, .negSucc 2376384, .ofNat 847776, .ofNat 143578, .negSucc 507948, .ofNat 468754, .negSucc 292063, .ofNat 137941, .negSucc 50650, .ofNat 14365, .negSucc 3056, .ofNat 461, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 174, .negSucc 998, .ofNat 3874, .negSucc 9690, .ofNat 8823, .ofNat 51503, .negSucc 335894, .ofNat 1215745, .negSucc 3330709, .ofNat 7510809, .negSucc 14470103, .ofNat 24300811, .negSucc 35974427, .ofNat 47175291, .negSucc 54732881, .ofNat 55657624, .negSucc 48429064, .ofNat 33934566, .negSucc 15498072, .negSucc 2176632, .ofNat 14758154, .negSucc 19922902, .ofNat 18073685, .negSucc 11823077, .ofNat 4591401, .ofNat 895770, .negSucc 3477711, .ofNat 3519089, .negSucc 2211445, .ofNat 743901, .ofNat 209274, .negSucc 544733, .ofNat 485618, .negSucc 298104, .ofNat 139560, .negSucc 50955, .ofNat 14401, .negSucc 3058, .ofNat 461, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 17, .ofNat 153, .negSucc 785, .ofNat 2503, .negSucc 3530, .negSucc 10907, .ofNat 93270, .negSucc 365523, .ofNat 1021313, .negSucc 2238595, .ofNat 3978273, .negSucc 5761152, .ofNat 6638050, .negSucc 5542300, .ofNat 1963208, .ofNat 3453134, .negSucc 8879565, .ofNat 12064284, .negSucc 11517097, .ofNat 7390502, .negSucc 1452243, .negSucc 3862037, .ofNat 6713039, .negSucc 6659273, .ofNat 4585112, .negSucc 1947955, .negSucc 76913, .ofNat 1041762, .negSucc 1137902, .ofNat 815400, .negSucc 444793, .ofNat 191671, .negSucc 65476, .ofNat 17466, .negSucc 3519, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 41, .ofNat 436, .negSucc 2963, .ofNat 14770, .negSucc 57289, .ofNat 179392, .negSucc 464207, .ofNat 1007363, .negSucc 1846698, .ofNat 2855982, .negSucc 3667286, .ofNat 3714705, .negSucc 2451687, .negSucc 310234, .ofNat 4103408, .negSucc 7750718, .ofNat 9691348, .negSucc 8642033, .ofNat 4327857, .ofNat 2123929, .negSucc 8455383, .ofNat 12213744, .negSucc 11926095, .ofNat 7856581, .negSucc 1869952, .negSucc 3546617, .ofNat 6524198, .negSucc 6590393, .ofNat 4600416, .negSucc 1999804, .negSucc 25986, .ofNat 1008302, .negSucc 1121604, .ofNat 809425, .negSucc 443178, .ofNat 191366, .negSucc 65440, .ofNat 17464, .negSucc 3519, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 40, .ofNat 413, .negSucc 2702, .ofNat 12834, .negSucc 46792, .ofNat 135294, .negSucc 315764, .ofNat 599269, .negSucc 923246, .ofNat 1143938, .negSucc 1133149, .ofNat 960340, .negSucc 993747, .ofNat 1710209, .negSucc 3211630, .ofNat 4800817, .negSucc 5106710, .ofNat 2904961, .ofNat 1846229, .negSucc 7575115, .ofNat 11751298, .negSucc 12301026, .ofNat 8846840, .negSucc 2932988, .negSucc 2884215, .ofNat 6440750, .negSucc 6969995, .ofNat 5182226, .negSucc 2546042, .ofNat 361939, .ofNat 788555, .negSucc 1020969, .ofNat 772332, .negSucc 432368, .ofNat 188957, .negSucc 65053, .ofNat 17424, .negSucc 3517, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 64, .ofNat 696, .negSucc 4877, .ofNat 25030, .negSucc 99725, .ofNat 319319, .negSucc 838344, .ofNat 1821123, .negSucc 3263315, .ofNat 4711528, .negSucc 5065878, .ofNat 2772992, .ofNat 3398319, .negSucc 13226916, .ofNat 24267684, .negSucc 32243367, .ofNat 32823587, .negSucc 24019132, .ofNat 7741680, .ofNat 10636529, .negSucc 24690210, .ofNat 29984464, .negSucc 25989211, .ofNat 15856638, .negSucc 4421747, .negSucc 4225347, .ofNat 8248997, .negSucc 8127856, .ofNat 5659881, .negSucc 2739440, .ofNat 565107, .ofNat 523942, .negSucc 769768, .ofNat 597953, .negSucc 340692, .ofNat 151961, .negSucc 53669, .ofNat 14824, .negSucc 3100, .ofNat 463, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 88, .ofNat 980, .negSucc 7077, .ofNat 37538, .negSucc 155237, .ofNat 519154, .negSucc 1437244, .ofNat 3343836, .negSucc 6595189, .ofNat 11057800, .negSucc 15687802, .ofNat 18519925, .negSucc 17412841, .ofNat 11390605, .negSucc 1766211, .negSucc 7949736, .ofNat 13681911, .negSucc 13123615, .ofNat 7206992, .ofNat 409062, .negSucc 5567188, .ofNat 6040039, .negSucc 2541241, .negSucc 2193185, .ofNat 5381689, .negSucc 5778436, .ofNat 3948656, .negSucc 1401526, .negSucc 546480, .ofNat 1389915, .negSucc 1348720, .ofNat 917812, .negSucc 484194, .ofNat 203442, .negSucc 68116, .ofNat 17885, .negSucc 3561, .ofNat 507, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 218, .negSucc 1479, .ofNat 7344, .negSucc 28231, .ofNat 86995, .negSucc 219319, .ofNat 457490, .negSucc 792712, .ofNat 1138348, .negSucc 1347436, .ofNat 1326615, .negSucc 1202377, .ofNat 1383965, .negSucc 2359431, .ofNat 4245699, .negSucc 6390820, .ofNat 7435259, .negSucc 5990283, .ofNat 1607419, .ofNat 4620121, .negSucc 10342859, .ofNat 13081576, .negSucc 11559719, .ofNat 6425339, .ofNat 89467, .negSucc 5359002, .ofNat 7674180, .negSucc 6912614, .ofNat 4269351, .negSucc 1360313, .negSucc 659345, .ofNat 1467053, .negSucc 1383002, .ofNat 928811, .negSucc 486756, .ofNat 203857, .negSucc 68158, .ofNat 17887, .negSucc 3561, .ofNat 507, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 218, .negSucc 1477, .ofNat 7297, .negSucc 27683, .ofNat 82780, .negSucc 195311, .ofNat 349677, .negSucc 395802, .negSucc 91422, .ofNat 1918937, .negSucc 6208469, .ofNat 14031257, .negSucc 25757578, .ofNat 40352173, .negSucc 55018807, .ofNat 65583566, .negSucc 67740150, .ofNat 58828444, .negSucc 39388827, .ofNat 13614828, .ofNat 11790464, .negSucc 30055518, .ofNat 37000820, .negSucc 32598341, .ofNat 20641916, .negSucc 6764602, .negSucc 4086802, .ofNat 9431111, .negSucc 9568575, .ofNat 6601512, .negSucc 2955742, .ofNat 256110, .ofNat 1014272, .negSucc 1188392, .ofNat 856429, .negSucc 463810, .ofNat 197822, .negSucc 66896, .ofNat 17691, .negSucc 3541, .ofNat 506, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 219, .negSucc 1500, .ofNat 7558, .negSucc 29627, .ofNat 93463, .negSucc 241541, .ofNat 514125, .negSucc 892152, .ofNat 1212303, .negSucc 1123284, .ofNat 200537, .ofNat 1709153, .negSucc 4028776, .ofNat 5230172, .negSucc 3251924, .negSucc 3375823, .ofNat 14231739, .negSucc 26462273, .ofNat 35666103, .negSucc 37956905, .ofNat 32034607, .negSucc 19940977, .ofNat 6000750, .ofNat 5351507, .negSucc 11506483, .ofNat 12358192, .negSucc 9647805, .ofNat 5673976, .negSucc 2206150, .ofNat 40898, .ofNat 853996, .negSucc 925577, .ofNat 654900, .negSucc 356710, .ofNat 155325, .negSucc 54166, .ofNat 14870, .negSucc 3102, .ofNat 463, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 196, .negSucc 1242, .ofNat 5690, .negSucc 19890, .ofNat 54926, .negSucc 122961, .ofNat 231164, .negSucc 393538, .ofNat 698379, .negSucc 1444024, .ofNat 3260118, .negSucc 7023629, .ofNat 13407926, .negSucc 22163633, .ofNat 31581737, .negSucc 38691416, .ofNat 40373281, .negSucc 34911702, .ofNat 23082210, .negSucc 8060791, .negSucc 5854147, .ofNat 15015904, .negSucc 17786622, .ofNat 14891043, .negSucc 8754144, .ofNat 2272505, .ofNat 2363054, .negSucc 4304000, .ofNat 3973706, .negSucc 2480259, .ofNat 913472, .ofNat 106793, .negSucc 491084, .ofNat 462713, .negSucc 290444, .ofNat 137636, .negSucc 50614, .ofNat 14363, .negSucc 3056, .ofNat 461, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 18, .ofNat 172, .negSucc 956, .ofNat 3442, .negSucc 6819, .negSucc 4873, .ofNat 100647, .negSucc 469701, .ofNat 1480107, .negSucc 3625432, .ofNat 7238182, .negSucc 11978021, .ofNat 16377476, .negSucc 17941503, .ofNat 14143559, .negSucc 4052374, .negSucc 10369491, .ofNat 24396984, .negSucc 32460947, .ofNat 30971884, .negSucc 20359843, .ofNat 4980708, .ofNat 9122833, .negSucc 17234350, .ofNat 17957425, .negSucc 13192341, .ofNat 6456154, .negSucc 829279, .negSucc 2256578, .ofNat 2995065, .negSucc 2398096, .ofNat 1451865, .negSucc 701941, .ofNat 274614, .negSucc 86462, .ofNat 21491, .negSucc 4070, .ofNat 553, .negSucc 47, .ofNat 2]
noncomputable def poly8_45_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 43, .ofNat 480, .negSucc 3441, .ofNat 18169, .negSucc 75003, .ofNat 251262, .negSucc 699779, .ofNat 1646735, .negSucc 3308946, .ofNat 5711387, .negSucc 8481522, .ofNat 10800946, .negSucc 11679310, .ofNat 10502904, .negSucc 7514822, .ofNat 3791933, .negSucc 593153, .negSucc 1504546, .ofNat 2975379, .negSucc 4830378, .ofNat 7571170, .negSucc 10483492, .ofNat 11930008, .negSucc 10492560, .ofNat 6097716, .negSucc 253035, .negSucc 4784007, .ofNat 7286180, .negSucc 6901690, .ofNat 4586839, .negSucc 1829875, .negSucc 213149, .ofNat 1142447, .negSucc 1193635, .ofNat 839288, .negSucc 452688, .ofNat 193627, .negSucc 65819, .ofNat 17504, .negSucc 3521, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 42, .ofNat 456, .negSucc 3157, .ofNat 15970, .negSucc 62519, .ofNat 196031, .negSucc 502079, .ofNat 1059651, .negSucc 1836937, .ofNat 2554899, .negSucc 2637362, .ofNat 1391797, .ofNat 1559508, .negSucc 5812480, .ofNat 10040707, .negSucc 12415971, .ofNat 11460395, .negSucc 6873370, .negSucc 149859, .ofNat 7306242, .negSucc 12103906, .ofNat 12897791, .negSucc 9589816, .ofNat 3669490, .ofNat 2462661, .negSucc 6592893, .ofNat 7652428, .negSucc 6023726, .ofNat 3079189, .negSucc 313901, .negSucc 1367060, .ofNat 1850755, .negSucc 1551110, .ofNat 987826, .negSucc 503000, .ofNat 207233, .negSucc 68655, .ofNat 17933, .negSucc 3563, .ofNat 507, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 67, .ofNat 764, .negSucc 5642, .ofNat 30700, .negSucc 130774, .ofNat 452992, .negSucc 1308763, .ofNat 3210841, .negSucc 6776400, .ofNat 12418778, .negSucc 19891100, .ofNat 27945033, .negSucc 34441170, .ofNat 37038726, .negSucc 34183934, .ofNat 25835599, .negSucc 13496498, .negSucc 407640, .ofNat 13345694, .negSucc 23238013, .ofNat 28659158, .negSucc 28924106, .ofNat 24266433, .negSucc 16005578, .ofNat 6388251, .ofNat 2058249, .negSucc 7428658, .ofNat 9103240, .negSucc 7792352, .ofNat 4979755, .negSucc 2139858, .ofNat 170641, .ofNat 736021, .negSucc 864612, .ofNat 632881, .negSucc 351008, .ofNat 154304, .negSucc 54052, .ofNat 14864, .negSucc 3102, .ofNat 463, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 92, .ofNat 1072, .negSucc 8126, .ofNat 45406, .negSucc 198743, .ofNat 707702, .negSucc 2102313, .ofNat 5301578, .negSucc 11487825, .ofNat 21559798, .negSucc 35186423, .ofNat 49912274, .negSucc 61097347, .ofNat 63279667, .negSucc 52708287, .ofNat 29786634, .ofNat 179576, .negSucc 28739680, .ofNat 47835145, .negSucc 53198095, .ofNat 45755973, .negSucc 30472691, .ofNat 13601876, .negSucc 44856, .negSucc 7951237, .ofNat 10594078, .negSucc 9507916, .ofNat 6648834, .negSucc 3600407, .ofNat 1287235, .ofNat 13224, .negSucc 476519, .ofNat 462769, .negSucc 291209, .ofNat 137859, .negSucc 50646, .ofNat 14365, .negSucc 3056, .ofNat 461, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 240, .negSucc 1720, .ofNat 9087, .negSucc 37553, .ofNat 126162, .negSucc 353409, .ofNat 840269, .negSucc 1716574, .ofNat 3035248, .negSucc 4652570, .ofNat 6137052, .negSucc 6791603, .ofNat 5848628, .negSucc 2823975, .negSucc 2086849, .ofNat 7779076, .negSucc 12397347, .ofNat 13967531, .negSucc 11312475, .ofNat 4804661, .ofNat 3521885, .negSucc 10692005, .ofNat 14069867, .negSucc 12568839, .ofNat 7143544, .negSucc 278732, .negSucc 5257870, .ofNat 7710270, .negSucc 6972230, .ofNat 4288905, .negSucc 1330753, .negSucc 713689, .ofNat 1517939, .negSucc 1416300, .ofNat 945067, .negSucc 492727, .ofNat 205472, .negSucc 68463, .ofNat 17923, .negSucc 3563, .ofNat 507, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 240, .negSucc 1719, .ofNat 9064, .negSucc 37291, .ofNat 124196, .negSucc 342494, .ofNat 792491, .negSucc 1544883, .ofNat 2514194, .negSucc 3288245, .ofNat 3001505, .negSucc 373807, .negSucc 6000042, .ofNat 17129478, .negSucc 33023426, .ofNat 52237285, .negSucc 71811938, .ofNat 87753108, .negSucc 96025844, .ofNat 93824622, .negSucc 80691748, .ofNat 58992757, .negSucc 33411136, .ofNat 9509535, .ofNat 8123216, .negSucc 17332644, .ofNat 18793314, .negSucc 15207941, .ofNat 9822263, .negSucc 5082131, .ofNat 2045599, .negSucc 610796, .ofNat 154084, .negSucc 87463, .ofNat 90738, .negSucc 72492, .ofNat 41518, .negSucc 17585, .ofNat 5559, .negSucc 1287, .ofNat 208, .negSucc 20, .ofNat 1]
noncomputable def poly8_45_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 21, .ofNat 241, .negSucc 1744, .ofNat 9374, .negSucc 39827, .ofNat 139566, .negSucc 416006, .ofNat 1081184, .negSucc 2501436, .ofNat 5241392, .negSucc 10078118, .ofNat 17930759, .negSucc 29615287, .ofNat 45353577, .negSucc 64108752, .ofNat 83062694, .negSucc 97724864, .ofNat 103034085, .negSucc 95308542, .ofNat 74246386, .negSucc 43841064, .ofNat 11422305, .ofNat 14997829, .negSucc 29859557, .ofNat 32065628, .negSucc 24852029, .ofNat 13734927, .negSucc 3807039, .negSucc 2149113, .ofNat 3979001, .negSucc 3183262, .ofNat 1558194, .negSucc 274050, .negSucc 321802, .ofNat 404107, .negSucc 274679, .ofNat 134425, .negSucc 50145, .ofNat 14319, .negSucc 3054, .ofNat 461, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 20, .ofNat 216, .negSucc 1435, .ofNat 6863, .negSucc 24763, .ofNat 68491, .negSucc 141475, .ofNat 188484, .negSucc 6140, .negSucc 853260, .ofNat 3102430, .negSucc 7581400, .ofNat 14957283, .negSucc 25362988, .ofNat 38111605, .negSucc 51567981, .ofNat 63216756, .negSucc 70017224, .ofNat 69174986, .negSucc 59281420, .ofNat 41371847, .negSucc 19175587, .negSucc 1918882, .ofNat 16894434, .negSucc 23105544, .ofNat 21142618, .negSucc 14141973, .ofNat 6058685, .ofNat 69481, .negSucc 3023094, .ofNat 3250275, .negSucc 2041874, .ofNat 641420, .ofNat 262923, .negSucc 567638, .ofNat 493278, .negSucc 300028, .ofNat 139901, .negSucc 50993, .ofNat 14403, .negSucc 3058, .ofNat 461, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 19, .ofNat 191, .negSucc 1127, .ofNat 4381, .negSucc 10108, .ofNat 1160, .ofNat 108024, .negSucc 573879, .ofNat 1938901, .negSucc 5012269, .ofNat 10498091, .negSucc 18194890, .ofNat 26116902, .negSucc 30340706, .ofNat 26323910, .negSucc 11557883, .negSucc 11859417, .ofNat 36729684, .negSucc 53404797, .ofNat 54553266, .negSucc 39267443, .ofNat 13823454, .ofNat 11532627, .negSucc 27809427, .ofNat 31329738, .negSucc 24436727, .ofNat 12989222, .negSucc 2700321, .negSucc 3375254, .ofNat 5174730, .negSucc 4351399, .ofNat 2712059, .negSucc 1338406, .ofNat 531762, .negSucc 169405, .ofNat 42477, .negSucc 8095, .ofNat 1104, .negSucc 95, .ofNat 4]
noncomputable def poly8_45_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 45, .ofNat 524, .negSucc 3919, .ofNat 21569, .negSucc 92737, .ofNat 323322, .negSucc 936461, .ofNat 2290335, .negSucc 4780517, .ofNat 8565449, .negSucc 13184203, .ofNat 17324215, .negSucc 19061302, .ofNat 16669297, .negSucc 9656275, .negSucc 621709, .ofNat 11260973, .negSucc 18946613, .ofNat 21308761, .negSucc 17800269, .ofNat 9775098, .ofNat 95820, .negSucc 8739119, .ofNat 13647279, .negSucc 13684960, .ofNat 9473498, .negSucc 3107342, .negSucc 2784635, .ofNat 6212901, .negSucc 6603970, .ofNat 4770345, .negSucc 2186967, .ofNat 108158, .ofNat 936271, .negSucc 1091741, .ofNat 799915, .negSucc 440917, .ofNat 190987, .negSucc 65400, .ofNat 17462, .negSucc 3519, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s37 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 44, .ofNat 499, .negSucc 3611, .ofNat 19086, .negSucc 78056, .ofNat 255658, .negSucc 684166, .ofNat 1510710, .negSucc 2751971, .ofNat 4077415, .negSucc 4704547, .ofNat 3668885, .negSucc 533981, .negSucc 3858392, .ofNat 7336750, .negSucc 7494131, .ofNat 3447947, .ofNat 3034157, .negSucc 8161531, .ofNat 8364974, .negSucc 2682561, .negSucc 6428622, .ofNat 14462508, .negSucc 17478376, .ofNat 14242490, .negSucc 6641666, .negSucc 1672537, .ofNat 7387019, .negSucc 9073032, .ofNat 7414367, .negSucc 4275042, .ofNat 1424139, .ofNat 258414, .negSucc 805475, .ofNat 701700, .negSucc 414092, .ofNat 185355, .negSucc 64544, .ofNat 17378, .negSucc 3515, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s38 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 70, .ofNat 832, .negSucc 6403, .ofNat 36274, .negSucc 160682, .ofNat 577748, .negSucc 1727808, .ofNat 4368505, .negSucc 9435868, .ofNat 17503217, .negSucc 27865944, .ofNat 37722440, .negSucc 42280041, .ofNat 36413399, .negSucc 17558698, .negSucc 11659001, .ofNat 43014553, .negSucc 65474595, .ofNat 70188414, .negSucc 54998826, .ofNat 25764309, .ofNat 6402633, .negSucc 30408241, .ofNat 39968097, .negSucc 35457598, .ofNat 22336635, .negSucc 7625058, .negSucc 3371104, .ofNat 8584501, .negSucc 8807982, .ofNat 6259463, .negSucc 3133906, .ofNat 777186, .ofNat 429098, .negSucc 734840, .ofNat 587637, .negSucc 338349, .ofNat 151578, .negSucc 53629, .ofNat 14822, .negSucc 3100, .ofNat 463, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s39 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 96, .ofNat 1165, .negSucc 9195, .ofNat 53464, .negSucc 243359, .ofNat 900478, .negSucc 2776705, .ofNat 7257977, .negSucc 16268906, .ofNat 31498824, .negSucc 52839413, .ofNat 76657877, .negSucc 95305075, .ofNat 99212434, .negSucc 81511734, .ofNat 42943451, .ofNat 6363101, .negSucc 50371328, .ofNat 74640672, .negSucc 73528703, .ofNat 52553903, .negSucc 24496440, .ofNat 1994648, .ofNat 8536424, .negSucc 8299293, .ofNat 3019203, .ofNat 1652209, .negSucc 3078258, .ofNat 1749775, .ofNat 432189, .negSucc 1923171, .ofNat 2262116, .negSucc 1803763, .ofNat 1110797, .negSucc 549777, .ofNat 220912, .negSucc 71636, .ofNat 18390, .negSucc 3607, .ofNat 509, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s40 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 22, .ofNat 262, .negSucc 1959, .ofNat 10785, .negSucc 46377, .ofNat 161738, .negSucc 468636, .ofNat 1146584, .negSucc 2393384, .ofNat 4285451, .negSucc 6583631, .ofNat 8622837, .negSucc 9465655, .ofNat 8377621, .negSucc 5410318, .ofNat 1656547, .ofNat 1173945, .negSucc 1760827, .ofNat 141451, .ofNat 2113067, .negSucc 2793041, .ofNat 509183, .ofNat 4270975, .negSucc 9354568, .ofNat 12072456, .negSucc 10841514, .ofNat 6057139, .ofNat 190599, .negSucc 5322912, .ofNat 7614564, .negSucc 6893060, .ofNat 4298911, .negSucc 1414657, .negSucc 608459, .ofNat 1433755, .negSucc 1366746, .ofNat 922840, .negSucc 485141, .ofNat 203552, .negSucc 68122, .ofNat 17885, .negSucc 3561, .ofNat 507, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s41 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 22, .ofNat 262, .negSucc 1958, .ofNat 10760, .negSucc 46066, .ofNat 159177, .negSucc 452958, .ofNat 1070583, .negSucc 2089872, .ofNat 3259674, .negSucc 3592625, .ofNat 991145, .ofNat 7753599, .negSucc 26239769, .ofNat 56918314, .negSucc 99133178, .ofNat 147608266, .negSucc 192414312, .ofNat 221076825, .negSucc 222594439, .ofNat 192041894, .negSucc 133695404, .ofNat 60817121, .ofNat 8434846, .negSucc 57546803, .ofNat 77722378, .negSucc 70572902, .ofNat 46199833, .negSucc 17885741, .negSucc 3695650, .ofNat 13917555, .negSucc 14124488, .ofNat 8946458, .negSucc 3057768, .negSucc 845625, .ofNat 2293403, .negSucc 2117314, .ofNat 1361758, .negSucc 679218, .ofNat 270278, .negSucc 85875, .ofNat 21441, .negSucc 4068, .ofNat 553, .negSucc 47, .ofNat 2]
noncomputable def poly8_45_s42 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 22, .ofNat 263, .negSucc 1984, .ofNat 11094, .negSucc 48886, .ofNat 176752, .negSucc 539097, .ofNat 1416189, .negSucc 3257103, .ofNat 6647670, .negSucc 12182574, .ofNat 20266347, .negSucc 30939109, .ofNat 43844961, .negSucc 58370822, .ofNat 73803745, .negSucc 89242767, .ofNat 103157984, .negSucc 112916105, .ofNat 114940399, .negSucc 105969441, .ofNat 85045314, .negSucc 54993683, .ofNat 22116027, .ofNat 6123900, .negSucc 24202786, .ofNat 30592918, .negSucc 27671715, .ofNat 19856884, .negSucc 11342780, .ofNat 4696864, .negSucc 688854, .negSucc 1087148, .ofNat 1457771, .negSucc 1176370, .ofNat 736931, .negSucc 377610, .ofNat 159346, .negSucc 54717, .ofNat 14918, .negSucc 3104, .ofNat 463, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s43 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 21, .ofNat 237, .negSucc 1651, .ofNat 8302, .negSucc 31696, .ofNat 94072, .negSucc 216292, .ofNat 366372, .negSucc 360266, .negSucc 228557, .ofNat 2010512, .negSucc 5438996, .ofNat 10253140, .negSucc 15079240, .ofNat 17680049, .negSucc 15996421, .ofNat 9471385, .ofNat 255929, .negSucc 9889711, .ofNat 16003563, .negSucc 16622065, .ofNat 11967414, .negSucc 4125526, .negSucc 3975617, .ofNat 9696982, .negSucc 11535047, .ofNat 9503214, .negSucc 4967964, .negSucc 21067, .ofNat 3643960, .negSucc 5027431, .ofNat 4412091, .negSucc 2752311, .ofNat 1069602, .ofNat 30239, .negSucc 460519, .ofNat 453129, .negSucc 288179, .ofNat 137257, .negSucc 50574, .ofNat 14361, .negSucc 3056, .ofNat 461, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s44 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 20, .ofNat 211, .negSucc 1318, .ofNat 5510, .negSucc 14507, .ofNat 11422, .ofNat 106078, .negSucc 679400, .ofNat 2509250, .negSucc 6962078, .ofNat 15603631, .negSucc 29058505, .ofNat 45333106, .negSucc 58696204, .ofNat 60642890, .negSucc 43642946, .ofNat 6336516, .ofNat 43046801, .negSucc 88171273, .ofNat 111411198, .negSucc 102700275, .ofNat 65155182, .negSucc 13807924, .negSucc 31951552, .ofNat 57686922, .negSucc 59628503, .ofNat 44138989, .negSucc 22348817, .ofNat 3910179, .ofNat 6602029, .negSucc 9603043, .ofNat 8105221, .negSucc 5188368, .ofNat 2685569, .negSucc 1145961, .ofNat 403554, .negSucc 116049, .ofNat 26666, .negSucc 4719, .ofNat 605, .negSucc 49, .ofNat 2]
noncomputable def poly8_45_s45 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 47, .ofNat 570, .negSucc 4443, .ofNat 25491, .negSucc 114348, .ofNat 416495, .negSucc 1262727, .ofNat 3241377, .negSucc 7127032, .ofNat 13521131, .negSucc 22204537, .ofNat 31517125, .negSucc 38343771, .ofNat 39149554, .negSucc 31838490, .ofNat 17396017, .negSucc 45782, .negSucc 14561526, .ofNat 22220154, .negSucc 22280195, .ofNat 17580856, .negSucc 12305728, .ofNat 9315543, .negSucc 8766221, .ofNat 8737608, .negSucc 7116778, .ofNat 3243409, .ofNat 1746336, .negSucc 5857286, .ofNat 7583900, .negSucc 6718184, .ofNat 4229747, .negSucc 1508567, .negSucc 419325, .ofNat 1244341, .negSucc 1233008, .ofNat 851059, .negSucc 455328, .ofNat 194046, .negSucc 65861, .ofNat 17506, .negSucc 3521, .ofNat 505, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s46 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 46, .ofNat 544, .negSucc 4110, .ofNat 22700, .negSucc 97184, .ofNat 334148, .negSucc 942717, .ofNat 2208821, .negSucc 4313702, .ofNat 6974004, .negSucc 9096384, .ofNat 8861147, .negSucc 4563141, .negSucc 4026103, .ofNat 14708739, .negSucc 23347319, .ofNat 25904626, .negSucc 20842209, .ofNat 10172234, .ofNat 1641463, .negSucc 10138663, .ofNat 12981526, .negSucc 10539189, .ofNat 5009231, .ofNat 983183, .negSucc 5434837, .ofNat 7383017, .negSucc 6858302, .ofNat 4603122, .negSucc 1688548, .negSucc 881951, .ofNat 2477298, .negSucc 2959401, .ofNat 2596390, .negSucc 1837236, .ofNat 1076734, .negSucc 524878, .ofNat 211344, .negSucc 69210, .ofNat 17981, .negSucc 3565, .ofNat 507, .negSucc 45, .ofNat 2]
noncomputable def poly8_45_s47 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 73, .ofNat 903, .negSucc 7235, .ofNat 42681, .negSucc 197025, .ofNat 739223, .negSucc 2311575, .ofNat 6130261, .negSucc 13955473, .ofNat 27490459, .negSucc 47061123, .ofNat 70032319, .negSucc 90116175, .ofNat 98799603, .negSucc 89038595, .ofNat 59563659, .negSucc 17004980, .negSucc 26142497, .ofNat 57099556, .negSucc 68752161, .ofNat 62348017, .negSucc 45494538, .ofNat 27175023, .negSucc 13222442, .ofNat 4814413, .negSucc 57194, .negSucc 3295056, .ofNat 6115803, .negSucc 7947397, .ofNat 8087610, .negSucc 6512644, .ofNat 3985707, .negSucc 1533313, .negSucc 136281, .ofNat 865793, .negSucc 909856, .ofNat 645540, .negSucc 353734, .ofNat 154727, .negSucc 54094, .ofNat 14866, .negSucc 3102, .ofNat 463, .negSucc 43, .ofNat 2]
noncomputable def poly8_45_s48 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 100, .ofNat 1262, .negSucc 10360, .ofNat 62663, .negSucc 296892, .ofNat 1144628, .negSucc 3683151, .ofNat 10067993, .negSucc 23672798, .ofNat 48288228, .negSucc 85887037, .ofNat 133404099, .negSucc 180403773, .ofNat 210222056, .negSucc 205888749, .ofNat 158931406, .negSucc 76131820, .negSucc 20764270, .ofNat 103559929, .negSucc 150103529, .ofNat 153587144, .negSucc 123450509, .ofNat 78223313, .negSucc 35538143, .ofNat 5347439, .ofNat 10925584, .negSucc 16893106, .ofNat 17023736, .negSucc 14406975, .ofNat 10681431, .negSucc 6810814, .ofNat 3536127, .negSucc 1314019, .ofNat 171508, .ofNat 204201, .negSucc 208156, .ofNat 116869, .negSucc 46621, .ofNat 13814, .negSucc 3008, .ofNat 459, .negSucc 43, .ofNat 2]

noncomputable def poly8_45 : ℕ → List ℤ
  | 0 => poly8_45_s0
  | 1 => poly8_45_s1
  | 2 => poly8_45_s2
  | 3 => poly8_45_s3
  | 4 => poly8_45_s4
  | 5 => poly8_45_s5
  | 6 => poly8_45_s6
  | 7 => poly8_45_s7
  | 8 => poly8_45_s8
  | 9 => poly8_45_s9
  | 10 => poly8_45_s10
  | 11 => poly8_45_s11
  | 12 => poly8_45_s12
  | 13 => poly8_45_s13
  | 14 => poly8_45_s14
  | 15 => poly8_45_s15
  | 16 => poly8_45_s16
  | 17 => poly8_45_s17
  | 18 => poly8_45_s18
  | 19 => poly8_45_s19
  | 20 => poly8_45_s20
  | 21 => poly8_45_s21
  | 22 => poly8_45_s22
  | 23 => poly8_45_s23
  | 24 => poly8_45_s24
  | 25 => poly8_45_s25
  | 26 => poly8_45_s26
  | 27 => poly8_45_s27
  | 28 => poly8_45_s28
  | 29 => poly8_45_s29
  | 30 => poly8_45_s30
  | 31 => poly8_45_s31
  | 32 => poly8_45_s32
  | 33 => poly8_45_s33
  | 34 => poly8_45_s34
  | 35 => poly8_45_s35
  | 36 => poly8_45_s36
  | 37 => poly8_45_s37
  | 38 => poly8_45_s38
  | 39 => poly8_45_s39
  | 40 => poly8_45_s40
  | 41 => poly8_45_s41
  | 42 => poly8_45_s42
  | 43 => poly8_45_s43
  | 44 => poly8_45_s44
  | 45 => poly8_45_s45
  | 46 => poly8_45_s46
  | 47 => poly8_45_s47
  | 48 => poly8_45_s48
  | 49 => []
  | 50 => polyD8_45
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit8_45 : OrbitCert where
  a := 8
  b := 45
  k := 1
  n := 49
  node := node8_45
  win := winIdx8_45
  lose := loseIdx8_45
  dist := dist8_45
  poly := poly8_45
  polyD := polyD8_45

theorem orbit8_45_graph : orbit8_45.checkGraph = true := by
  decide +kernel

theorem orbit8_45_harmonic_part1 :
    (List.range' 0 20).all orbit8_45.harmonicAt = true := by
  decide +kernel

theorem orbit8_45_harmonic_part2 :
    (List.range' 20 20).all orbit8_45.harmonicAt = true := by
  decide +kernel

theorem orbit8_45_harmonic_part3 :
    (List.range' 40 9).all orbit8_45.harmonicAt = true := by
  decide +kernel

theorem orbit8_45_harmonic : ∀ i < orbit8_45.n, orbit8_45.harmonicAt i = true := by
  intro i hi
  have hn : orbit8_45.n = 49 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 49)) with h | h | h
  · exact range'_all_apply orbit8_45_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit8_45_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit8_45_harmonic_part3 (by omega) (by omega)

theorem orbit8_45_excess :
    zpolyEq (orbit8_45.excessPoly 14 22 6)
      (zpolyShift 6 (zpolyMulOneSub2W polyR8_45)) = true := by
  decide +kernel

theorem polyR8_45_bern : bernCert polyR8_45 bernR8_45 = true := by
  decide +kernel

theorem polyD8_45_bern : bernCert polyD8_45 bernD8_45 = true := by
  decide +kernel

theorem polyR8_45_quarter : homogQuarter polyR8_45 = (10016587435089924179244, 41) := by
  decide +kernel

theorem polyD8_45_quarter : homogQuarter polyD8_45 = (53732723598335489021215720, 47) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{8/45} ⊆ S_{8/45}`: the cap is obstructed. -/
theorem coarseGrid_subset_8_45 :
    CoarseGrid 45 ⊆ ReachableOneSubL ((8 : ℝ) / 45) := by
  have hmem : (8, 45) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (8, 45) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 8/45`. -/
theorem no_schweinsberg_8_45 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((8 : ℝ) / 45) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 8) (b := 45)
    (by omega) (by omega) coarseGrid_subset_8_45

theorem fortune_8_45_mem :
    ((3 : ℝ) / 10) ∈ Set.Ioo ((8 : ℝ) / 45) (1 - ((8 : ℝ) / 45)) := by
  constructor <;> norm_num

theorem stake_8_45_lt_boldStake :
    ((1 : ℝ) / 6) < boldStake ((8 : ℝ) / 45) ((3 : ℝ) / 10) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_8_45 :
    IsValidStake ((8 : ℝ) / 45) ((3 : ℝ) / 10) ((1 : ℝ) / 6) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR8_45_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR8_45 w :=
  zpolyEval_pos_of_bernCert polyR8_45_bern hw

lemma polyD8_45_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD8_45 w :=
  zpolyEval_pos_of_bernCert polyD8_45_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 8/45` at
`(3/10, 1/6)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_8_45_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 45) w Q) :
    bellmanExcess w Q ((3 : ℝ) / 10) ((1 : ℝ) / 6) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR8_45 w / zpolyEval polyD8_45 w :=
  orbit8_45.excess_eq orbit8_45_graph orbit8_45_harmonic
    (ix := 14) (ip := 22) (im := 6) (by decide) (by decide) (by decide)
    orbit8_45_excess
    (by rw [show orbit8_45.a = 8 from rfl, show orbit8_45.b = 45 from rfl]; norm_num)
    (by rw [show orbit8_45.node 14 = 27 from rfl, show orbit8_45.M = 90 from rfl]; norm_num)
    (by rw [show orbit8_45.node 22 = 42 from rfl, show orbit8_45.M = 90 from rfl]; norm_num)
    (by rw [show orbit8_45.node 6 = 12 from rfl, show orbit8_45.M = 90 from rfl]; norm_num)
    hw (polyD8_45_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_8_45_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((8 : ℝ) / 45) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((3 : ℝ) / 10) ((1 : ℝ) / 6) =
      192626681444037003447 / 2066643215320595731585220 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_8_45_eq_rat hw hQ, zpolyEval_quarter polyR8_45_quarter,
    zpolyEval_quarter polyD8_45_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `1/6` strictly beats bold play at `3/10`. -/
theorem bellmanExcess_8_45_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((8 : ℝ) / 45) w Q) :
    0 < bellmanExcess w Q ((3 : ℝ) / 10) ((1 : ℝ) / 6) := by
  rw [bellmanExcess_8_45_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR8_45_pos hw
  have hD_pos := polyD8_45_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (8/45) w` has strictly positive
one-step Bellman excess at `(3/10, 1/6)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_8_45_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((8 : ℝ) / 45) w) ((3 : ℝ) / 10) ((1 : ℝ) / 6) :=
  bellmanExcess_8_45_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 8/45` (used in `Sturm50`). -/
theorem witness_8_45 :
    ∃ x s : ℝ, x ∈ DyadicOver 45 ∧ s ∈ DyadicOver 45 ∧
      0 < s ∧ s < boldStake ((8 : ℝ) / 45) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 45) w) x s :=
  ⟨((3 : ℝ) / 10), ((1 : ℝ) / 6),
    ⟨1, 27, by push_cast; norm_num⟩,
    ⟨1, 15, by push_cast; norm_num⟩,
    by norm_num, stake_8_45_lt_boldStake, fun _ hw => boldValue_8_45_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 8/45` (used in `Sturm50`). -/
theorem valid_witness_8_45 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((8 : ℝ) / 45) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((8 : ℝ) / 45) w) x s :=
  ⟨((3 : ℝ) / 10), ⟨by norm_num, by norm_num⟩, ((1 : ℝ) / 6), isValidStake_8_45,
    fun _ hw => boldValue_8_45_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

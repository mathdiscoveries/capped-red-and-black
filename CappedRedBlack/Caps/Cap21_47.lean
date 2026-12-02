module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 21/47`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 2791/6016` and stake `s = 2687/6016` (bold stake `21/47`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 65 states `node i / 6016`
(`6016 = 2^7 · 47`). Each state's bold value is `poly i / D` with `D` of degree
38; the excess numerator is `w^6 (1 - 2w) R(w)` with `R` of degree 40. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node21_47 : ℕ → ℕ
  | 0 => 103
  | 1 => 104
  | 2 => 128
  | 3 => 206
  | 4 => 208
  | 5 => 256
  | 6 => 412
  | 7 => 416
  | 8 => 512
  | 9 => 608
  | 10 => 640
  | 11 => 824
  | 12 => 832
  | 13 => 864
  | 14 => 896
  | 15 => 1024
  | 16 => 1152
  | 17 => 1216
  | 18 => 1280
  | 19 => 1408
  | 20 => 1648
  | 21 => 1664
  | 22 => 1712
  | 23 => 1720
  | 24 => 1728
  | 25 => 1792
  | 26 => 1920
  | 27 => 2048
  | 28 => 2176
  | 29 => 2304
  | 30 => 2432
  | 31 => 2560
  | 32 => 2688
  | 33 => 2791
  | 34 => 2816
  | 35 => 3200
  | 36 => 3296
  | 37 => 3328
  | 38 => 3424
  | 39 => 3440
  | 40 => 3456
  | 41 => 3584
  | 42 => 3712
  | 43 => 3840
  | 44 => 3864
  | 45 => 3868
  | 46 => 3968
  | 47 => 4096
  | 48 => 4224
  | 49 => 4352
  | 50 => 4608
  | 51 => 4736
  | 52 => 4864
  | 53 => 4940
  | 54 => 4942
  | 55 => 4992
  | 56 => 5120
  | 57 => 5376
  | 58 => 5478
  | 59 => 5479
  | 60 => 5504
  | 61 => 5760
  | 62 => 5888
  | 63 => 5952
  | 64 => 5984
  | 65 => 0
  | 66 => 6016
  | _ => 0

noncomputable def winIdx21_47 : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 5
  | 3 => 6
  | 4 => 7
  | 5 => 8
  | 6 => 11
  | 7 => 12
  | 8 => 15
  | 9 => 17
  | 10 => 18
  | 11 => 20
  | 12 => 21
  | 13 => 24
  | 14 => 25
  | 15 => 27
  | 16 => 29
  | 17 => 30
  | 18 => 31
  | 19 => 34
  | 20 => 36
  | 21 => 37
  | 22 => 38
  | 23 => 39
  | 24 => 40
  | 25 => 41
  | 26 => 43
  | 27 => 47
  | 28 => 49
  | 29 => 50
  | 30 => 52
  | 31 => 56
  | 32 => 57
  | 33 => 59
  | 34 => 60
  | 35 => 62
  | 36 => 64
  | 37 => 66
  | 38 => 66
  | 39 => 66
  | 40 => 66
  | 41 => 66
  | 42 => 66
  | 43 => 66
  | 44 => 66
  | 45 => 66
  | 46 => 66
  | 47 => 66
  | 48 => 66
  | 49 => 66
  | 50 => 66
  | 51 => 66
  | 52 => 66
  | 53 => 66
  | 54 => 66
  | 55 => 66
  | 56 => 66
  | 57 => 66
  | 58 => 66
  | 59 => 66
  | 60 => 66
  | 61 => 66
  | 62 => 66
  | 63 => 66
  | 64 => 66
  | _ => 65

noncomputable def loseIdx21_47 : ℕ → ℕ
  | 0 => 65
  | 1 => 65
  | 2 => 65
  | 3 => 65
  | 4 => 65
  | 5 => 65
  | 6 => 65
  | 7 => 65
  | 8 => 65
  | 9 => 65
  | 10 => 65
  | 11 => 65
  | 12 => 65
  | 13 => 65
  | 14 => 65
  | 15 => 65
  | 16 => 65
  | 17 => 65
  | 18 => 65
  | 19 => 65
  | 20 => 65
  | 21 => 65
  | 22 => 65
  | 23 => 65
  | 24 => 65
  | 25 => 65
  | 26 => 65
  | 27 => 65
  | 28 => 65
  | 29 => 65
  | 30 => 65
  | 31 => 65
  | 32 => 65
  | 33 => 0
  | 34 => 2
  | 35 => 8
  | 36 => 9
  | 37 => 10
  | 38 => 12
  | 39 => 13
  | 40 => 14
  | 41 => 16
  | 42 => 19
  | 43 => 21
  | 44 => 22
  | 45 => 23
  | 46 => 26
  | 47 => 28
  | 48 => 30
  | 49 => 32
  | 50 => 35
  | 51 => 40
  | 52 => 42
  | 53 => 44
  | 54 => 45
  | 55 => 46
  | 56 => 48
  | 57 => 51
  | 58 => 53
  | 59 => 54
  | 60 => 55
  | 61 => 60
  | 62 => 61
  | 63 => 62
  | 64 => 63
  | _ => 65

noncomputable def dist21_47 : ℕ → ℕ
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
  | 60 => 1
  | 61 => 1
  | 62 => 1
  | 63 => 1
  | 64 => 1
  | _ => 0

/-- Common denominator `D` (degree 38) of every orbit value. -/
noncomputable def polyD21_47 : List ℤ := [.ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .negSucc 0, .ofNat 8, .negSucc 27, .ofNat 56, .negSucc 69, .ofNat 56, .negSucc 27, .ofNat 8, .negSucc 0, .ofNat 1, .negSucc 16, .ofNat 135, .negSucc 660, .ofNat 2209, .negSucc 5218, .ofNat 8500, .negSucc 7819, .negSucc 2821, .ofNat 26078, .negSucc 56133, .ofNat 80002, .negSucc 86189, .ofNat 73202, .negSucc 49707, .ofNat 26996, .negSucc 11610, .ofNat 3875, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 40). -/
noncomputable def polyR21_47 : List ℤ := [.ofNat 1, .negSucc 6, .ofNat 20, .negSucc 28, .ofNat 16, .ofNat 30, .negSucc 120, .ofNat 262, .negSucc 406, .ofNat 482, .negSucc 499, .ofNat 556, .negSucc 635, .ofNat 662, .negSucc 967, .ofNat 2338, .negSucc 4866, .ofNat 7050, .negSucc 6923, .ofNat 3029, .ofNat 9038, .negSucc 40719, .ofNat 102625, .negSucc 182522, .ofNat 233664, .negSucc 202445, .ofNat 82757, .ofNat 61098, .negSucc 140470, .ofNat 117418, .negSucc 30855, .negSucc 48448, .ofNat 78965, .negSucc 66459, .ofNat 38820, .negSucc 16760, .ofNat 5396, .negSucc 1268, .ofNat 207, .negSucc 20, .ofNat 1]

noncomputable def bernR21_47 : List ℕ := [1493977995, 97226228406, 2797386649988, 49353848655896, 611884216431776, 5743191250017504, 42759213795183360, 260659236383306240, 1331021798362497792, 5791204412907154944, 21753013863162392576, 71270514148743155712, 205355005005655019520, 523809856746076225536, 1189138280832773406720, 2412969709086184112128, 4391680476355725492224, 7188694027164309389312, 10605050643624927428608, 14121222616655836741632, 16988359164342187327488, 18473709583683653992448, 18158107504898874540032, 16124127108559863283712, 12921826948933870419968, 9331030808971096096768, 6058282576849691213824, 3526527929469309550592, 1833784739926581968896, 847961280723877363712, 346707685204899659776, 124459764961519861760, 38877334920126005248, 10447902483215810560, 2380222960788045824, 450725206755901440, 69033249866776576, 8216512955416576, 713033290612736, 40132174413824, 1099511627776]

noncomputable def bernD21_47 : List ℕ := [274873712655, 10445201080890, 193236253550644, 2318835847908024, 20289824121323088, 137970896661404832, 758840546786900736, 3468988575797438976, 13442344434269818368, 44807863270513763328, 129942948344908363776, 330764238061563793408, 744220347527433363456, 1488442240908472565760, 2657935135611343798272, 4252699927031121051648, 6113260845230082686976, 7911283955061735161856, 9229836344416131088384, 9715621502574369701888, 9229843607486114824192, 7911296563408539746304, 6113275749871218851840, 4252714103171849388032, 2657946531188160069632, 1488450130460266201088, 744225085410171158528, 330766709085932879872, 129944065041015767040, 44808298382791540736, 13442489522138906624, 3469029554377457664, 758850215020068864, 137972766367285248, 20290112701071360, 2318870022979584, 193239168581632, 10445360463872, 274877906944]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly21_47_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 7, .negSucc 19, .ofNat 31, .negSucc 24, .ofNat 18, .negSucc 36, .ofNat 47, .ofNat 2, .negSucc 51, .negSucc 43, .ofNat 338, .negSucc 728, .ofNat 1218, .negSucc 2064, .ofNat 3431, .negSucc 5098, .ofNat 6938, .negSucc 9317, .ofNat 13014, .negSucc 20365, .ofNat 37507, .negSucc 71931, .ofNat 122606, .negSucc 173563, .ofNat 205984, .negSucc 222073, .ofNat 249931, .negSucc 312920, .ofNat 393823, .negSucc 440144, .ofNat 410789, .negSucc 313241, .ofNat 193377, .negSucc 95818, .ofNat 37604, .negSucc 11436, .ofNat 2602, .negSucc 416, .ofNat 42, .negSucc 1]
noncomputable def poly21_47_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 5, .ofNat 12, .negSucc 21, .ofNat 39, .negSucc 37, .ofNat 8, .ofNat 9, .ofNat 17, .negSucc 51, .ofNat 80, .negSucc 188, .ofNat 540, .negSucc 1304, .ofNat 2588, .negSucc 4084, .ofNat 4360, .negSucc 672, .negSucc 8848, .ofNat 21331, .negSucc 28535, .ofNat 23009, .negSucc 5848, .negSucc 13076, .ofNat 23508, .negSucc 22712, .ofNat 15385, .negSucc 7735, .ofNat 2906, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 12, .negSucc 10, .negSucc 24, .ofNat 161, .negSucc 420, .ofNat 698, .negSucc 910, .ofNat 1288, .negSucc 2158, .ofNat 3325, .negSucc 4224, .ofNat 5269, .negSucc 8262, .ofNat 14015, .negSucc 19341, .ofNat 18330, .negSucc 8308, .negSucc 6082, .ofNat 16458, .negSucc 18187, .ofNat 13364, .negSucc 7103, .ofNat 2773, .negSucc 780, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 7, .negSucc 19, .ofNat 31, .negSucc 24, .ofNat 18, .negSucc 36, .ofNat 47, .ofNat 2, .negSucc 51, .negSucc 43, .ofNat 338, .negSucc 728, .ofNat 1218, .negSucc 2064, .ofNat 3431, .negSucc 5098, .ofNat 6938, .negSucc 9317, .ofNat 13014, .negSucc 20365, .ofNat 37507, .negSucc 71931, .ofNat 122606, .negSucc 173563, .ofNat 205984, .negSucc 222073, .ofNat 249931, .negSucc 312920, .ofNat 393823, .negSucc 440144, .ofNat 410789, .negSucc 313241, .ofNat 193377, .negSucc 95818, .ofNat 37604, .negSucc 11436, .ofNat 2602, .negSucc 416, .ofNat 42, .negSucc 1]
noncomputable def poly21_47_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 5, .ofNat 12, .negSucc 21, .ofNat 39, .negSucc 37, .ofNat 8, .ofNat 9, .ofNat 17, .negSucc 51, .ofNat 80, .negSucc 188, .ofNat 540, .negSucc 1304, .ofNat 2588, .negSucc 4084, .ofNat 4360, .negSucc 672, .negSucc 8848, .ofNat 21331, .negSucc 28535, .ofNat 23009, .negSucc 5848, .negSucc 13076, .ofNat 23508, .negSucc 22712, .ofNat 15385, .negSucc 7735, .ofNat 2906, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 12, .negSucc 10, .negSucc 24, .ofNat 161, .negSucc 420, .ofNat 698, .negSucc 910, .ofNat 1288, .negSucc 2158, .ofNat 3325, .negSucc 4224, .ofNat 5269, .negSucc 8262, .ofNat 14015, .negSucc 19341, .ofNat 18330, .negSucc 8308, .negSucc 6082, .ofNat 16458, .negSucc 18187, .ofNat 13364, .negSucc 7103, .ofNat 2773, .negSucc 780, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 7, .negSucc 19, .ofNat 31, .negSucc 24, .ofNat 18, .negSucc 36, .ofNat 47, .ofNat 2, .negSucc 51, .negSucc 43, .ofNat 338, .negSucc 728, .ofNat 1218, .negSucc 2064, .ofNat 3431, .negSucc 5098, .ofNat 6938, .negSucc 9317, .ofNat 13014, .negSucc 20365, .ofNat 37507, .negSucc 71931, .ofNat 122606, .negSucc 173563, .ofNat 205984, .negSucc 222073, .ofNat 249931, .negSucc 312920, .ofNat 393823, .negSucc 440144, .ofNat 410789, .negSucc 313241, .ofNat 193377, .negSucc 95818, .ofNat 37604, .negSucc 11436, .ofNat 2602, .negSucc 416, .ofNat 42, .negSucc 1]
noncomputable def poly21_47_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 5, .ofNat 12, .negSucc 21, .ofNat 39, .negSucc 37, .ofNat 8, .ofNat 9, .ofNat 17, .negSucc 51, .ofNat 80, .negSucc 188, .ofNat 540, .negSucc 1304, .ofNat 2588, .negSucc 4084, .ofNat 4360, .negSucc 672, .negSucc 8848, .ofNat 21331, .negSucc 28535, .ofNat 23009, .negSucc 5848, .negSucc 13076, .ofNat 23508, .negSucc 22712, .ofNat 15385, .negSucc 7735, .ofNat 2906, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 12, .negSucc 10, .negSucc 24, .ofNat 161, .negSucc 420, .ofNat 698, .negSucc 910, .ofNat 1288, .negSucc 2158, .ofNat 3325, .negSucc 4224, .ofNat 5269, .negSucc 8262, .ofNat 14015, .negSucc 19341, .ofNat 18330, .negSucc 8308, .negSucc 6082, .ofNat 16458, .negSucc 18187, .ofNat 13364, .negSucc 7103, .ofNat 2773, .negSucc 780, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 7, .ofNat 6, .negSucc 0, .ofNat 7, .negSucc 14, .ofNat 1, .ofNat 28, .negSucc 29, .negSucc 33, .ofNat 179, .negSucc 402, .ofNat 669, .negSucc 770, .ofNat 285, .ofNat 993, .negSucc 2598, .ofNat 4084, .negSucc 6209, .ofNat 10076, .negSucc 13850, .ofNat 11425, .ofNat 3094, .negSucc 28168, .ofNat 53143, .negSucc 65481, .ofNat 60386, .negSucc 43415, .ofNat 24601, .negSucc 10929, .ofNat 3739, .negSucc 951, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 7, .negSucc 14, .ofNat 25, .negSucc 20, .ofNat 15, .negSucc 31, .ofNat 55, .negSucc 52, .ofNat 55, .negSucc 141, .ofNat 399, .negSucc 906, .ofNat 1698, .negSucc 2521, .ofNat 2499, .negSucc 382, .negSucc 4012, .ofNat 8818, .negSucc 11897, .ofNat 13933, .negSucc 17993, .ofNat 25063, .negSucc 31430, .ofNat 32046, .negSucc 25770, .ofNat 16201, .negSucc 7888, .ofNat 2924, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 7, .negSucc 19, .ofNat 31, .negSucc 24, .ofNat 18, .negSucc 36, .ofNat 47, .ofNat 2, .negSucc 51, .negSucc 43, .ofNat 338, .negSucc 728, .ofNat 1218, .negSucc 2064, .ofNat 3431, .negSucc 5098, .ofNat 6938, .negSucc 9317, .ofNat 13014, .negSucc 20365, .ofNat 37507, .negSucc 71931, .ofNat 122606, .negSucc 173563, .ofNat 205984, .negSucc 222073, .ofNat 249931, .negSucc 312920, .ofNat 393823, .negSucc 440144, .ofNat 410789, .negSucc 313241, .ofNat 193377, .negSucc 95818, .ofNat 37604, .negSucc 11436, .ofNat 2602, .negSucc 416, .ofNat 42, .negSucc 1]
noncomputable def poly21_47_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 5, .ofNat 12, .negSucc 21, .ofNat 39, .negSucc 37, .ofNat 8, .ofNat 9, .ofNat 17, .negSucc 51, .ofNat 80, .negSucc 188, .ofNat 540, .negSucc 1304, .ofNat 2588, .negSucc 4084, .ofNat 4360, .negSucc 672, .negSucc 8848, .ofNat 21331, .negSucc 28535, .ofNat 23009, .negSucc 5848, .negSucc 13076, .ofNat 23508, .negSucc 22712, .ofNat 15385, .negSucc 7735, .ofNat 2906, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 22, .ofNat 49, .negSucc 54, .ofNat 48, .negSucc 83, .ofNat 180, .negSucc 245, .ofNat 239, .negSucc 351, .ofNat 821, .negSucc 1439, .ofNat 1498, .negSucc 513, .negSucc 1067, .ofNat 2350, .negSucc 3180, .ofNat 4239, .negSucc 5127, .ofNat 2493, .ofNat 8332, .negSucc 27883, .ofNat 48971, .negSucc 60643, .ofNat 57032, .negSucc 41820, .ofNat 24072, .negSucc 10811, .ofNat 3723, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 18, .ofNat 30, .negSucc 23, .ofNat 16, .negSucc 39, .ofNat 84, .negSucc 91, .ofNat 91, .negSucc 232, .ofNat 580, .negSucc 858, .ofNat 638, .ofNat 141, .negSucc 1061, .ofNat 1949, .negSucc 3440, .ofNat 6017, .negSucc 7610, .ofNat 2702, .ofNat 13856, .negSucc 40105, .ofNat 64999, .negSucc 75646, .ofNat 67575, .negSucc 47447, .ofNat 26332, .negSucc 11475, .ofNat 3858, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 12, .negSucc 10, .negSucc 24, .ofNat 161, .negSucc 420, .ofNat 698, .negSucc 910, .ofNat 1288, .negSucc 2158, .ofNat 3325, .negSucc 4224, .ofNat 5269, .negSucc 8262, .ofNat 14015, .negSucc 19341, .ofNat 18330, .negSucc 8308, .negSucc 6082, .ofNat 16458, .negSucc 18187, .ofNat 13364, .negSucc 7103, .ofNat 2773, .negSucc 780, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 16, .negSucc 7, .ofNat 8, .negSucc 30, .ofNat 45, .negSucc 18, .ofNat 16, .negSucc 146, .ofNat 377, .negSucc 453, .ofNat 176, .ofNat 318, .negSucc 744, .ofNat 1221, .negSucc 2354, .ofNat 4323, .negSucc 5496, .ofNat 2424, .ofNat 7780, .negSucc 24505, .ofNat 43315, .negSucc 58409, .ofNat 65299, .negSucc 62150, .ofNat 50371, .negSucc 34306, .ofNat 19259, .negSucc 8704, .ofNat 3077, .negSucc 816, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 7, .ofNat 6, .negSucc 0, .ofNat 7, .negSucc 14, .ofNat 1, .ofNat 28, .negSucc 29, .negSucc 33, .ofNat 179, .negSucc 402, .ofNat 669, .negSucc 770, .ofNat 285, .ofNat 993, .negSucc 2598, .ofNat 4084, .negSucc 6209, .ofNat 10076, .negSucc 13850, .ofNat 11425, .ofNat 3094, .negSucc 28168, .ofNat 53143, .negSucc 65481, .ofNat 60386, .negSucc 43415, .ofNat 24601, .negSucc 10929, .ofNat 3739, .negSucc 951, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s18 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 7, .negSucc 14, .ofNat 25, .negSucc 20, .ofNat 15, .negSucc 31, .ofNat 55, .negSucc 52, .ofNat 55, .negSucc 141, .ofNat 399, .negSucc 906, .ofNat 1698, .negSucc 2521, .ofNat 2499, .negSucc 382, .negSucc 4012, .ofNat 8818, .negSucc 11897, .ofNat 13933, .negSucc 17993, .ofNat 25063, .negSucc 31430, .ofNat 32046, .negSucc 25770, .ofNat 16201, .negSucc 7888, .ofNat 2924, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s19 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 0, .negSucc 0, .ofNat 6, .negSucc 1, .negSucc 6, .negSucc 0, .ofNat 39, .negSucc 94, .ofNat 146, .negSucc 197, .ofNat 239, .negSucc 138, .negSucc 221, .ofNat 685, .negSucc 971, .ofNat 1168, .negSucc 1444, .ofNat 939, .ofNat 2119, .negSucc 7494, .ofNat 10125, .negSucc 2599, .negSucc 17159, .ofNat 41144, .negSucc 56303, .ofNat 55214, .negSucc 41260, .ofNat 23952, .negSucc 10795, .ofNat 3722, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s20 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 7, .negSucc 19, .ofNat 31, .negSucc 24, .ofNat 18, .negSucc 36, .ofNat 47, .ofNat 2, .negSucc 51, .negSucc 43, .ofNat 338, .negSucc 728, .ofNat 1218, .negSucc 2064, .ofNat 3431, .negSucc 5098, .ofNat 6938, .negSucc 9317, .ofNat 13014, .negSucc 20365, .ofNat 37507, .negSucc 71931, .ofNat 122606, .negSucc 173563, .ofNat 205984, .negSucc 222073, .ofNat 249931, .negSucc 312920, .ofNat 393823, .negSucc 440144, .ofNat 410789, .negSucc 313241, .ofNat 193377, .negSucc 95818, .ofNat 37604, .negSucc 11436, .ofNat 2602, .negSucc 416, .ofNat 42, .negSucc 1]
noncomputable def poly21_47_s21 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 5, .ofNat 12, .negSucc 21, .ofNat 39, .negSucc 37, .ofNat 8, .ofNat 9, .ofNat 17, .negSucc 51, .ofNat 80, .negSucc 188, .ofNat 540, .negSucc 1304, .ofNat 2588, .negSucc 4084, .ofNat 4360, .negSucc 672, .negSucc 8848, .ofNat 21331, .negSucc 28535, .ofNat 23009, .negSucc 5848, .negSucc 13076, .ofNat 23508, .negSucc 22712, .ofNat 15385, .negSucc 7735, .ofNat 2906, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s22 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 4, .ofNat 17, .negSucc 25, .ofNat 33, .negSucc 20, .negSucc 23, .ofNat 57, .negSucc 19, .negSucc 60, .ofNat 131, .negSucc 267, .ofNat 712, .negSucc 1709, .ofNat 3232, .negSucc 4463, .ofNat 3226, .ofNat 3467, .negSucc 15995, .ofNat 27358, .negSucc 23788, .negSucc 4588, .ofNat 51144, .negSucc 93417, .ofNat 109787, .negSucc 95928, .ofNat 65094, .negSucc 34731, .ofNat 14517, .negSucc 4672, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly21_47_s23 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 2, .negSucc 26, .ofNat 80, .negSucc 131, .ofNat 159, .negSucc 201, .ofNat 320, .negSucc 453, .ofNat 493, .negSucc 591, .ofNat 1174, .negSucc 2277, .ofNat 3073, .negSucc 2672, .ofNat 1655, .negSucc 1800, .ofNat 2969, .negSucc 399, .negSucc 12188, .ofNat 33699, .negSucc 50294, .ofNat 43786, .negSucc 9334, .negSucc 36412, .ofNat 67968, .negSucc 71856, .ofNat 54282, .negSucc 31008, .ofNat 13566, .negSucc 4502, .ofNat 1102, .negSucc 187, .ofNat 20, .negSucc 0]
noncomputable def poly21_47_s24 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 22, .ofNat 49, .negSucc 54, .ofNat 48, .negSucc 83, .ofNat 180, .negSucc 245, .ofNat 239, .negSucc 351, .ofNat 821, .negSucc 1439, .ofNat 1498, .negSucc 513, .negSucc 1067, .ofNat 2350, .negSucc 3180, .ofNat 4239, .negSucc 5127, .ofNat 2493, .ofNat 8332, .negSucc 27883, .ofNat 48971, .negSucc 60643, .ofNat 57032, .negSucc 41820, .ofNat 24072, .negSucc 10811, .ofNat 3723, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s25 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 18, .ofNat 30, .negSucc 23, .ofNat 16, .negSucc 39, .ofNat 84, .negSucc 91, .ofNat 91, .negSucc 232, .ofNat 580, .negSucc 858, .ofNat 638, .ofNat 141, .negSucc 1061, .ofNat 1949, .negSucc 3440, .ofNat 6017, .negSucc 7610, .ofNat 2702, .ofNat 13856, .negSucc 40105, .ofNat 64999, .negSucc 75646, .ofNat 67575, .negSucc 47447, .ofNat 26332, .negSucc 11475, .ofNat 3858, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s26 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 4, .ofNat 18, .negSucc 34, .ofNat 69, .negSucc 104, .ofNat 102, .negSucc 68, .ofNat 64, .negSucc 96, .ofNat 140, .negSucc 269, .ofNat 730, .negSucc 1861, .ofNat 4028, .negSucc 7333, .ofNat 10654, .negSucc 10251, .ofNat 324, .ofNat 22360, .negSucc 52688, .ofNat 77623, .negSucc 84991, .ofNat 72774, .negSucc 49604, .ofNat 26981, .negSucc 11609, .ofNat 3875, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s27 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 12, .negSucc 10, .negSucc 24, .ofNat 161, .negSucc 420, .ofNat 698, .negSucc 910, .ofNat 1288, .negSucc 2158, .ofNat 3325, .negSucc 4224, .ofNat 5269, .negSucc 8262, .ofNat 14015, .negSucc 19341, .ofNat 18330, .negSucc 8308, .negSucc 6082, .ofNat 16458, .negSucc 18187, .ofNat 13364, .negSucc 7103, .ofNat 2773, .negSucc 780, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s28 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 5, .negSucc 4, .ofNat 7, .negSucc 3, .negSucc 27, .ofNat 125, .negSucc 267, .ofNat 374, .negSucc 466, .ofNat 765, .negSucc 1365, .ofNat 1951, .negSucc 2272, .ofNat 2995, .negSucc 5250, .ofNat 8629, .negSucc 10051, .ofNat 6069, .ofNat 2979, .negSucc 11603, .ofNat 12674, .negSucc 2691, .negSucc 15405, .ofNat 33624, .negSucc 43604, .ofNat 41804, .negSucc 31246, .ofNat 18443, .negSucc 8551, .ofNat 3059, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s29 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 16, .negSucc 7, .ofNat 8, .negSucc 30, .ofNat 45, .negSucc 18, .ofNat 16, .negSucc 146, .ofNat 377, .negSucc 453, .ofNat 176, .ofNat 318, .negSucc 744, .ofNat 1221, .negSucc 2354, .ofNat 4323, .negSucc 5496, .ofNat 2424, .ofNat 7780, .negSucc 24505, .ofNat 43315, .negSucc 58409, .ofNat 65299, .negSucc 62150, .ofNat 50371, .negSucc 34306, .ofNat 19259, .negSucc 8704, .ofNat 3077, .negSucc 816, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s30 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 7, .ofNat 6, .negSucc 0, .ofNat 7, .negSucc 14, .ofNat 1, .ofNat 28, .negSucc 29, .negSucc 33, .ofNat 179, .negSucc 402, .ofNat 669, .negSucc 770, .ofNat 285, .ofNat 993, .negSucc 2598, .ofNat 4084, .negSucc 6209, .ofNat 10076, .negSucc 13850, .ofNat 11425, .ofNat 3094, .negSucc 28168, .ofNat 53143, .negSucc 65481, .ofNat 60386, .negSucc 43415, .ofNat 24601, .negSucc 10929, .ofNat 3739, .negSucc 951, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s31 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 7, .negSucc 14, .ofNat 25, .negSucc 20, .ofNat 15, .negSucc 31, .ofNat 55, .negSucc 52, .ofNat 55, .negSucc 141, .ofNat 399, .negSucc 906, .ofNat 1698, .negSucc 2521, .ofNat 2499, .negSucc 382, .negSucc 4012, .ofNat 8818, .negSucc 11897, .ofNat 13933, .negSucc 17993, .ofNat 25063, .negSucc 31430, .ofNat 32046, .negSucc 25770, .ofNat 16201, .negSucc 7888, .ofNat 2924, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s32 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 2, .ofNat 4, .ofNat 0, .negSucc 27, .ofNat 98, .negSucc 177, .ofNat 224, .negSucc 298, .ofNat 536, .negSucc 885, .ofNat 1093, .negSucc 1187, .ofNat 1808, .negSucc 3443, .ofNat 5202, .negSucc 4984, .ofNat 1745, .ofNat 2515, .negSucc 3869, .ofNat 304, .ofNat 5432, .negSucc 7151, .ofNat 394, .ofNat 12923, .negSucc 25274, .ofNat 29668, .negSucc 25090, .ofNat 16065, .negSucc 7871, .ofNat 2923, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s33 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 4, .negSucc 4, .ofNat 14, .negSucc 35, .ofNat 63, .negSucc 69, .ofNat 45, .ofNat 1, .negSucc 110, .ofNat 371, .negSucc 774, .ofNat 1221, .negSucc 1632, .ofNat 1895, .negSucc 1791, .ofNat 1545, .negSucc 2115, .ofNat 3086, .ofNat 882, .negSucc 18029, .ofNat 47840, .negSucc 71548, .ofNat 65002, .negSucc 30839, .ofNat 11177, .negSucc 49242, .ofNat 132795, .negSucc 195156, .ofNat 190330, .negSucc 154121, .ofNat 165550, .negSucc 250343, .ofNat 347397, .negSucc 375439, .ofNat 312570, .negSucc 202646, .ofNat 102832, .negSucc 40646, .ofNat 12312, .negSucc 2767, .ofNat 436, .negSucc 42, .ofNat 2]
noncomputable def poly21_47_s34 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 3, .negSucc 1, .negSucc 0, .negSucc 0, .ofNat 6, .negSucc 1, .negSucc 6, .negSucc 0, .ofNat 39, .negSucc 94, .ofNat 146, .negSucc 197, .ofNat 239, .negSucc 138, .negSucc 221, .ofNat 685, .negSucc 971, .ofNat 1168, .negSucc 1444, .ofNat 939, .ofNat 2119, .negSucc 7494, .ofNat 10125, .negSucc 2599, .negSucc 17159, .ofNat 41144, .negSucc 56303, .ofNat 55214, .negSucc 41260, .ofNat 23952, .negSucc 10795, .ofNat 3722, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s35 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 5, .negSucc 8, .ofNat 7, .negSucc 0, .ofNat 7, .negSucc 23, .ofNat 21, .ofNat 3, .ofNat 11, .negSucc 107, .ofNat 213, .negSucc 170, .negSucc 50, .ofNat 295, .negSucc 457, .ofNat 764, .negSucc 1591, .ofNat 2748, .negSucc 2883, .ofNat 201, .ofNat 5772, .negSucc 13514, .ofNat 21300, .negSucc 29289, .ofNat 38831, .negSucc 49397, .ofNat 57107, .negSucc 57201, .ofNat 48247, .negSucc 33659, .ofNat 19125, .negSucc 8687, .ofNat 3076, .negSucc 816, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s36 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 7, .negSucc 19, .ofNat 31, .negSucc 24, .ofNat 18, .negSucc 36, .ofNat 47, .ofNat 2, .negSucc 51, .negSucc 43, .ofNat 338, .negSucc 728, .ofNat 1218, .negSucc 2064, .ofNat 3431, .negSucc 5098, .ofNat 6938, .negSucc 9317, .ofNat 13014, .negSucc 20365, .ofNat 37507, .negSucc 71931, .ofNat 122606, .negSucc 173563, .ofNat 205984, .negSucc 222073, .ofNat 249931, .negSucc 312920, .ofNat 393823, .negSucc 440144, .ofNat 410789, .negSucc 313241, .ofNat 193377, .negSucc 95818, .ofNat 37604, .negSucc 11436, .ofNat 2602, .negSucc 416, .ofNat 42, .negSucc 1]
noncomputable def poly21_47_s37 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 0, .negSucc 5, .ofNat 12, .negSucc 21, .ofNat 39, .negSucc 37, .ofNat 8, .ofNat 9, .ofNat 17, .negSucc 51, .ofNat 80, .negSucc 188, .ofNat 540, .negSucc 1304, .ofNat 2588, .negSucc 4084, .ofNat 4360, .negSucc 672, .negSucc 8848, .ofNat 21331, .negSucc 28535, .ofNat 23009, .negSucc 5848, .negSucc 13076, .ofNat 23508, .negSucc 22712, .ofNat 15385, .negSucc 7735, .ofNat 2906, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s38 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 4, .ofNat 17, .negSucc 25, .ofNat 33, .negSucc 20, .negSucc 23, .ofNat 57, .negSucc 19, .negSucc 60, .ofNat 131, .negSucc 267, .ofNat 712, .negSucc 1709, .ofNat 3232, .negSucc 4463, .ofNat 3226, .ofNat 3467, .negSucc 15995, .ofNat 27358, .negSucc 23788, .negSucc 4588, .ofNat 51144, .negSucc 93417, .ofNat 109787, .negSucc 95928, .ofNat 65094, .negSucc 34731, .ofNat 14517, .negSucc 4672, .ofNat 1121, .negSucc 188, .ofNat 20, .negSucc 0]
noncomputable def poly21_47_s39 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 2, .negSucc 26, .ofNat 80, .negSucc 131, .ofNat 159, .negSucc 201, .ofNat 320, .negSucc 453, .ofNat 493, .negSucc 591, .ofNat 1174, .negSucc 2277, .ofNat 3073, .negSucc 2672, .ofNat 1655, .negSucc 1800, .ofNat 2969, .negSucc 399, .negSucc 12188, .ofNat 33699, .negSucc 50294, .ofNat 43786, .negSucc 9334, .negSucc 36412, .ofNat 67968, .negSucc 71856, .ofNat 54282, .negSucc 31008, .ofNat 13566, .negSucc 4502, .ofNat 1102, .negSucc 187, .ofNat 20, .negSucc 0]
noncomputable def poly21_47_s40 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 22, .ofNat 49, .negSucc 54, .ofNat 48, .negSucc 83, .ofNat 180, .negSucc 245, .ofNat 239, .negSucc 351, .ofNat 821, .negSucc 1439, .ofNat 1498, .negSucc 513, .negSucc 1067, .ofNat 2350, .negSucc 3180, .ofNat 4239, .negSucc 5127, .ofNat 2493, .ofNat 8332, .negSucc 27883, .ofNat 48971, .negSucc 60643, .ofNat 57032, .negSucc 41820, .ofNat 24072, .negSucc 10811, .ofNat 3723, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s41 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 1, .ofNat 4, .negSucc 18, .ofNat 30, .negSucc 23, .ofNat 16, .negSucc 39, .ofNat 84, .negSucc 91, .ofNat 91, .negSucc 232, .ofNat 580, .negSucc 858, .ofNat 638, .ofNat 141, .negSucc 1061, .ofNat 1949, .negSucc 3440, .ofNat 6017, .negSucc 7610, .ofNat 2702, .ofNat 13856, .negSucc 40105, .ofNat 64999, .negSucc 75646, .ofNat 67575, .negSucc 47447, .ofNat 26332, .negSucc 11475, .ofNat 3858, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s42 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 3, .negSucc 4, .ofNat 1, .ofNat 0, .ofNat 7, .negSucc 7, .negSucc 5, .ofNat 14, .ofNat 12, .negSucc 77, .ofNat 171, .negSucc 287, .ofNat 409, .negSucc 369, .negSucc 83, .ofNat 908, .negSucc 1673, .ofNat 2275, .negSucc 3273, .ofNat 4593, .negSucc 4038, .negSucc 1113, .ofNat 9800, .negSucc 15546, .ofNat 11518, .ofNat 2170, .negSucc 17445, .ofNat 25328, .negSucc 23272, .ofNat 15505, .negSucc 7751, .ofNat 2907, .negSucc 797, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s43 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 2, .negSucc 2, .negSucc 4, .ofNat 18, .negSucc 34, .ofNat 69, .negSucc 104, .ofNat 102, .negSucc 68, .ofNat 64, .negSucc 96, .ofNat 140, .negSucc 269, .ofNat 730, .negSucc 1861, .ofNat 4028, .negSucc 7333, .ofNat 10654, .negSucc 10251, .ofNat 324, .ofNat 22360, .negSucc 52688, .ofNat 77623, .negSucc 84991, .ofNat 72774, .negSucc 49604, .ofNat 26981, .negSucc 11609, .ofNat 3875, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s44 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 1, .ofNat 2, .negSucc 4, .negSucc 2, .ofNat 30, .negSucc 70, .ofNat 115, .negSucc 123, .ofNat 53, .ofNat 53, .negSucc 68, .negSucc 41, .ofNat 193, .negSucc 415, .ofNat 1115, .negSucc 3082, .ofNat 7151, .negSucc 12914, .ofNat 16190, .negSucc 7578, .negSucc 22284, .ofNat 69432, .negSucc 107280, .ofNat 99202, .negSucc 30456, .negSucc 71359, .ofNat 153497, .negSucc 178719, .ofNat 149412, .negSucc 95950, .ofNat 48280, .negSucc 19018, .ofNat 5775, .negSucc 1308, .ofNat 209, .negSucc 20, .ofNat 1]
noncomputable def poly21_47_s45 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 0, .negSucc 20, .ofNat 79, .negSucc 155, .ofNat 221, .negSucc 304, .ofNat 494, .negSucc 765, .ofNat 946, .negSucc 1083, .ofNat 1749, .negSucc 3316, .ofNat 4690, .negSucc 3536, .negSucc 890, .ofNat 5044, .negSucc 3049, .negSucc 6190, .ofNat 14289, .negSucc 10245, .negSucc 3991, .ofNat 7891, .ofNat 20081, .negSucc 76785, .ofNat 131377, .negSucc 151435, .ofNat 130014, .negSucc 86259, .ofNat 44746, .negSucc 18087, .ofNat 5606, .negSucc 1289, .ofNat 208, .negSucc 20, .ofNat 1]
noncomputable def poly21_47_s46 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 1, .ofNat 2, .negSucc 4, .negSucc 1, .ofNat 22, .negSucc 44, .ofNat 76, .negSucc 117, .ofNat 137, .negSucc 114, .ofNat 105, .negSucc 152, .ofNat 236, .negSucc 408, .ofNat 983, .negSucc 2456, .ofNat 5229, .negSucc 9152, .ofNat 12769, .negSucc 12405, .ofNat 2756, .ofNat 19214, .negSucc 48970, .ofNat 74178, .negSucc 82612, .ofNat 71576, .negSucc 49176, .ofNat 26878, .negSucc 11594, .ofNat 3874, .negSucc 968, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s47 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 9, .ofNat 12, .negSucc 10, .negSucc 24, .ofNat 161, .negSucc 420, .ofNat 698, .negSucc 910, .ofNat 1288, .negSucc 2158, .ofNat 3325, .negSucc 4224, .ofNat 5269, .negSucc 8262, .ofNat 14015, .negSucc 19341, .ofNat 18330, .negSucc 8308, .negSucc 6082, .ofNat 16458, .negSucc 18187, .ofNat 13364, .negSucc 7103, .ofNat 2773, .negSucc 780, .ofNat 151, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s48 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 10, .ofNat 14, .negSucc 6, .ofNat 8, .negSucc 22, .ofNat 24, .negSucc 0, .negSucc 1, .negSucc 73, .ofNat 269, .negSucc 609, .ofNat 1080, .negSucc 1440, .ofNat 1057, .ofNat 691, .negSucc 3456, .ofNat 6022, .negSucc 8084, .ofNat 11067, .negSucc 15426, .ofNat 17456, .negSucc 11152, .negSucc 5184, .ofNat 25178, .negSucc 38622, .ofNat 39678, .negSucc 30599, .ofNat 18309, .negSucc 8534, .ofNat 3058, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s49 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 3, .negSucc 5, .ofNat 5, .negSucc 4, .ofNat 7, .negSucc 3, .negSucc 27, .ofNat 125, .negSucc 267, .ofNat 374, .negSucc 466, .ofNat 765, .negSucc 1365, .ofNat 1951, .negSucc 2272, .ofNat 2995, .negSucc 5250, .ofNat 8629, .negSucc 10051, .ofNat 6069, .ofNat 2979, .negSucc 11603, .ofNat 12674, .negSucc 2691, .negSucc 15405, .ofNat 33624, .negSucc 43604, .ofNat 41804, .negSucc 31246, .ofNat 18443, .negSucc 8551, .ofNat 3059, .negSucc 815, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s50 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 5, .negSucc 13, .ofNat 16, .negSucc 7, .ofNat 8, .negSucc 30, .ofNat 45, .negSucc 18, .ofNat 16, .negSucc 146, .ofNat 377, .negSucc 453, .ofNat 176, .ofNat 318, .negSucc 744, .ofNat 1221, .negSucc 2354, .ofNat 4323, .negSucc 5496, .ofNat 2424, .ofNat 7780, .negSucc 24505, .ofNat 43315, .negSucc 58409, .ofNat 65299, .negSucc 62150, .ofNat 50371, .negSucc 34306, .ofNat 19259, .negSucc 8704, .ofNat 3077, .negSucc 816, .ofNat 153, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s51 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 1, .negSucc 1, .ofNat 2, .ofNat 2, .negSucc 25, .ofNat 72, .negSucc 104, .ofNat 111, .negSucc 159, .ofNat 320, .negSucc 495, .ofNat 541, .negSucc 618, .ofNat 1181, .negSucc 2261, .ofNat 2939, .negSucc 2028, .negSucc 418, .ofNat 2757, .negSucc 3321, .ofNat 2201, .negSucc 866, .negSucc 198, .ofNat 3017, .negSucc 10137, .ofNat 20721, .negSucc 29612, .ofNat 31486, .negSucc 25650, .ofNat 16185, .negSucc 7887, .ofNat 2924, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s52 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .ofNat 3, .negSucc 7, .ofNat 6, .negSucc 0, .ofNat 7, .negSucc 14, .ofNat 1, .ofNat 28, .negSucc 29, .negSucc 33, .ofNat 179, .negSucc 402, .ofNat 669, .negSucc 770, .ofNat 285, .ofNat 993, .negSucc 2598, .ofNat 4084, .negSucc 6209, .ofNat 10076, .negSucc 13850, .ofNat 11425, .ofNat 3094, .negSucc 28168, .ofNat 53143, .negSucc 65481, .ofNat 60386, .negSucc 43415, .ofNat 24601, .negSucc 10929, .ofNat 3739, .negSucc 951, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s53 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 2, .negSucc 2, .ofNat 3, .ofNat 1, .negSucc 6, .ofNat 1, .ofNat 41, .negSucc 128, .ofNat 242, .negSucc 308, .ofNat 233, .negSucc 27, .negSucc 113, .ofNat 26, .ofNat 236, .negSucc 625, .ofNat 1666, .negSucc 4858, .ofNat 12443, .negSucc 25284, .ofNat 37605, .negSucc 31588, .negSucc 17527, .ofNat 117795, .negSucc 232846, .ofNat 286485, .negSucc 215848, .ofNat 32299, .ofNat 175149, .negSucc 305220, .ofNat 316521, .negSucc 241487, .ofNat 143262, .negSucc 67127, .ofNat 24775, .negSucc 7082, .ofNat 1518, .negSucc 229, .ofNat 22, .negSucc 0]
noncomputable def poly21_47_s54 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 1, .ofNat 2, .negSucc 2, .ofNat 4, .negSucc 4, .ofNat 7, .negSucc 5, .negSucc 11, .ofNat 72, .negSucc 178, .ofNat 307, .negSucc 469, .ofNat 771, .negSucc 1251, .ofNat 1711, .negSucc 2028, .ofNat 2816, .negSucc 4930, .ofNat 7346, .negSucc 6017, .negSucc 2572, .ofNat 14435, .negSucc 15913, .negSucc 5962, .ofNat 46558, .negSucc 80668, .ofNat 86256, .negSucc 74306, .ofNat 85392, .negSucc 146574, .ofNat 235159, .negSucc 294423, .ofNat 285325, .negSucc 217242, .ofNat 131177, .negSucc 62852, .ofNat 23695, .negSucc 6895, .ofNat 1498, .negSucc 228, .ofNat 22, .negSucc 0]
noncomputable def poly21_47_s55 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 0, .negSucc 0, .negSucc 1, .ofNat 3, .ofNat 1, .negSucc 6, .ofNat 3, .ofNat 23, .negSucc 58, .ofNat 93, .negSucc 137, .ofNat 185, .negSucc 195, .ofNat 192, .negSucc 249, .ofNat 388, .negSucc 643, .ofNat 1375, .negSucc 3304, .ofNat 7025, .negSucc 12172, .ofNat 16703, .negSucc 16674, .ofNat 7342, .ofNat 13636, .negSucc 42106, .ofNat 67015, .negSucc 76788, .ofNat 67999, .negSucc 47550, .ofNat 26347, .negSucc 11476, .ofNat 3858, .negSucc 967, .ofNat 171, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s56 : List ℤ := [.ofNat 0, .ofNat 2, .ofNat 1, .negSucc 4, .ofNat 7, .negSucc 14, .ofNat 25, .negSucc 20, .ofNat 15, .negSucc 31, .ofNat 55, .negSucc 52, .ofNat 55, .negSucc 141, .ofNat 399, .negSucc 906, .ofNat 1698, .negSucc 2521, .ofNat 2499, .negSucc 382, .negSucc 4012, .ofNat 8818, .negSucc 11897, .ofNat 13933, .negSucc 17993, .ofNat 25063, .negSucc 31430, .ofNat 32046, .negSucc 25770, .ofNat 16201, .negSucc 7888, .ofNat 2924, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s57 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 2, .ofNat 2, .negSucc 2, .ofNat 4, .ofNat 0, .negSucc 27, .ofNat 98, .negSucc 177, .ofNat 224, .negSucc 298, .ofNat 536, .negSucc 885, .ofNat 1093, .negSucc 1187, .ofNat 1808, .negSucc 3443, .ofNat 5202, .negSucc 4984, .ofNat 1745, .ofNat 2515, .negSucc 3869, .ofNat 304, .ofNat 5432, .negSucc 7151, .ofNat 394, .ofNat 12923, .negSucc 25274, .ofNat 29668, .negSucc 25090, .ofNat 16065, .negSucc 7871, .ofNat 2923, .negSucc 798, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s58 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 4, .negSucc 4, .ofNat 6, .negSucc 1, .negSucc 7, .ofNat 7, .ofNat 48, .negSucc 197, .ofNat 427, .negSucc 620, .ofNat 598, .negSucc 288, .negSucc 77, .ofNat 139, .ofNat 211, .negSucc 878, .ofNat 2427, .negSucc 7185, .ofNat 19511, .negSucc 42946, .ofNat 71390, .negSucc 77013, .ofNat 11239, .ofNat 161401, .negSucc 406775, .ofNat 599334, .negSucc 588523, .ofNat 321350, .ofNat 93142, .negSucc 453373, .ofNat 610131, .negSucc 554133, .ofNat 383781, .negSucc 210218, .ofNat 91884, .negSucc 31856, .ofNat 8601, .negSucc 1747, .ofNat 252, .negSucc 22, .ofNat 1]
noncomputable def poly21_47_s59 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 1, .ofNat 4, .negSucc 4, .ofNat 7, .negSucc 8, .ofNat 12, .negSucc 13, .ofNat 2, .ofNat 56, .negSucc 194, .ofNat 416, .negSucc 720, .ofNat 1213, .negSucc 2014, .ofNat 2962, .negSucc 3738, .ofNat 4828, .negSucc 7611, .ofNat 11616, .negSucc 11154, .negSucc 1773, .ofNat 25508, .negSucc 38168, .ofNat 7129, .ofNat 78599, .negSucc 183360, .ofNat 246927, .negSucc 246752, .ofNat 232901, .negSucc 281674, .ofNat 408730, .negSucc 541193, .ofNat 583624, .negSucc 503536, .ofNat 348591, .negSucc 194048, .ofNat 86549, .negSucc 30590, .ofNat 8394, .negSucc 1726, .ofNat 251, .negSucc 22, .ofNat 1]
noncomputable def poly21_47_s60 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 1, .negSucc 0, .negSucc 0, .ofNat 5, .negSucc 1, .negSucc 7, .ofNat 10, .ofNat 19, .negSucc 73, .ofNat 124, .negSucc 174, .ofNat 253, .negSucc 324, .ofNat 360, .negSucc 433, .ofNat 637, .negSucc 1030, .ofNat 2002, .negSucc 4544, .ofNat 9669, .negSucc 16988, .ofNat 23657, .negSucc 24877, .ofNat 16197, .ofNat 3472, .negSucc 29664, .ofNat 52988, .negSucc 63801, .ofNat 58598, .negSucc 42347, .ofNat 24190, .negSucc 10827, .ofNat 3724, .negSucc 950, .ofNat 170, .negSucc 18, .ofNat 1]
noncomputable def poly21_47_s61 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 4, .ofNat 1, .ofNat 0, .ofNat 6, .negSucc 6, .negSucc 5, .ofNat 18, .ofNat 8, .negSucc 84, .ofNat 170, .negSucc 242, .ofNat 358, .negSucc 521, .ofNat 657, .negSucc 785, .ofNat 1070, .negSucc 1666, .ofNat 3016, .negSucc 6411, .ofNat 13553, .negSucc 24448, .ofNat 35427, .negSucc 40034, .ofNat 33255, .negSucc 15546, .negSucc 7058, .ofNat 26519, .negSucc 36787, .ofNat 36210, .negSucc 27743, .ofNat 16830, .negSucc 8021, .ofNat 2941, .negSucc 799, .ofNat 152, .negSucc 17, .ofNat 1]
noncomputable def poly21_47_s62 : List ℤ := [.ofNat 0, .ofNat 5, .negSucc 8, .ofNat 6, .negSucc 0, .ofNat 6, .negSucc 12, .ofNat 1, .ofNat 24, .negSucc 10, .negSucc 84, .ofNat 227, .negSucc 356, .ofNat 531, .negSucc 823, .ofNat 1151, .negSucc 1434, .ofNat 1855, .negSucc 2735, .ofNat 4666, .negSucc 9292, .ofNat 19304, .negSucc 35792, .ofNat 54657, .negSucc 66961, .ofNat 65470, .negSucc 51623, .ofNat 34566, .negSucc 22555, .ofNat 16695, .negSucc 13191, .ofNat 9248, .negSucc 5133, .ofNat 2144, .negSucc 647, .ofNat 134, .negSucc 16, .ofNat 1]
noncomputable def poly21_47_s63 : List ℤ := [.ofNat 0, .ofNat 6, .negSucc 13, .ofNat 15, .negSucc 6, .ofNat 7, .negSucc 18, .ofNat 14, .ofNat 23, .negSucc 35, .negSucc 65, .ofNat 284, .negSucc 527, .ofNat 818, .negSucc 1298, .ofNat 1947, .negSucc 2577, .ofNat 3289, .negSucc 4589, .ofNat 7385, .negSucc 13823, .ofNat 27936, .negSucc 52887, .ofNat 85231, .negSucc 113118, .ofNat 124612, .negSucc 119915, .ofNat 112268, .negSucc 113255, .ofNat 119253, .negSucc 116076, .ofNat 95642, .negSucc 64089, .ofNat 34274, .negSucc 14402, .ofNat 4657, .negSucc 1119, .ofNat 189, .negSucc 19, .ofNat 1]
noncomputable def poly21_47_s64 : List ℤ := [.ofNat 0, .ofNat 7, .negSucc 19, .ofNat 29, .negSucc 21, .ofNat 14, .negSucc 25, .ofNat 33, .ofNat 9, .negSucc 59, .negSucc 21, .ofNat 322, .negSucc 755, .ofNat 1276, .negSucc 2060, .ofNat 3218, .negSucc 4516, .ofNat 5866, .negSucc 7877, .ofNat 11958, .negSucc 21073, .ofNat 41099, .negSucc 78614, .ofNat 132900, .negSucc 189849, .ofNat 229911, .negSucc 247349, .ofNat 258262, .negSucc 281657, .ofNat 312511, .negSucc 321519, .ofNat 284921, .negSucc 209439, .ofNat 125360, .negSucc 60287, .ofNat 22935, .negSucc 6745, .ofNat 1480, .negSucc 227, .ofNat 22, .negSucc 0]

noncomputable def poly21_47 : ℕ → List ℤ
  | 0 => poly21_47_s0
  | 1 => poly21_47_s1
  | 2 => poly21_47_s2
  | 3 => poly21_47_s3
  | 4 => poly21_47_s4
  | 5 => poly21_47_s5
  | 6 => poly21_47_s6
  | 7 => poly21_47_s7
  | 8 => poly21_47_s8
  | 9 => poly21_47_s9
  | 10 => poly21_47_s10
  | 11 => poly21_47_s11
  | 12 => poly21_47_s12
  | 13 => poly21_47_s13
  | 14 => poly21_47_s14
  | 15 => poly21_47_s15
  | 16 => poly21_47_s16
  | 17 => poly21_47_s17
  | 18 => poly21_47_s18
  | 19 => poly21_47_s19
  | 20 => poly21_47_s20
  | 21 => poly21_47_s21
  | 22 => poly21_47_s22
  | 23 => poly21_47_s23
  | 24 => poly21_47_s24
  | 25 => poly21_47_s25
  | 26 => poly21_47_s26
  | 27 => poly21_47_s27
  | 28 => poly21_47_s28
  | 29 => poly21_47_s29
  | 30 => poly21_47_s30
  | 31 => poly21_47_s31
  | 32 => poly21_47_s32
  | 33 => poly21_47_s33
  | 34 => poly21_47_s34
  | 35 => poly21_47_s35
  | 36 => poly21_47_s36
  | 37 => poly21_47_s37
  | 38 => poly21_47_s38
  | 39 => poly21_47_s39
  | 40 => poly21_47_s40
  | 41 => poly21_47_s41
  | 42 => poly21_47_s42
  | 43 => poly21_47_s43
  | 44 => poly21_47_s44
  | 45 => poly21_47_s45
  | 46 => poly21_47_s46
  | 47 => poly21_47_s47
  | 48 => poly21_47_s48
  | 49 => poly21_47_s49
  | 50 => poly21_47_s50
  | 51 => poly21_47_s51
  | 52 => poly21_47_s52
  | 53 => poly21_47_s53
  | 54 => poly21_47_s54
  | 55 => poly21_47_s55
  | 56 => poly21_47_s56
  | 57 => poly21_47_s57
  | 58 => poly21_47_s58
  | 59 => poly21_47_s59
  | 60 => poly21_47_s60
  | 61 => poly21_47_s61
  | 62 => poly21_47_s62
  | 63 => poly21_47_s63
  | 64 => poly21_47_s64
  | 65 => []
  | 66 => polyD21_47
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit21_47 : OrbitCert where
  a := 21
  b := 47
  k := 7
  n := 65
  node := node21_47
  win := winIdx21_47
  lose := loseIdx21_47
  dist := dist21_47
  poly := poly21_47
  polyD := polyD21_47

theorem orbit21_47_graph : orbit21_47.checkGraph = true := by
  decide +kernel

theorem orbit21_47_harmonic_part1 :
    (List.range' 0 20).all orbit21_47.harmonicAt = true := by
  decide +kernel

theorem orbit21_47_harmonic_part2 :
    (List.range' 20 20).all orbit21_47.harmonicAt = true := by
  decide +kernel

theorem orbit21_47_harmonic_part3 :
    (List.range' 40 20).all orbit21_47.harmonicAt = true := by
  decide +kernel

theorem orbit21_47_harmonic_part4 :
    (List.range' 60 5).all orbit21_47.harmonicAt = true := by
  decide +kernel

theorem orbit21_47_harmonic : ∀ i < orbit21_47.n, orbit21_47.harmonicAt i = true := by
  intro i hi
  have hn : orbit21_47.n = 65 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 65)) with h | h | h | h
  · exact range'_all_apply orbit21_47_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit21_47_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit21_47_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit21_47_harmonic_part4 (by omega) (by omega)

theorem orbit21_47_excess :
    zpolyEq (orbit21_47.excessPoly 33 58 1)
      (zpolyShift 6 (zpolyMulOneSub2W polyR21_47)) = true := by
  decide +kernel

theorem polyR21_47_bern : bernCert polyR21_47 bernR21_47 = true := by
  decide +kernel

theorem polyD21_47_bern : bernCert polyD21_47 bernD21_47 = true := by
  decide +kernel

theorem polyR21_47_quarter : homogQuarter polyR21_47 = (582101981926377493429620, 41) := by
  decide +kernel

theorem polyD21_47_quarter : homogQuarter polyD21_47 = (302230993214454334504084, 39) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{21/47} ⊆ S_{21/47}`: the cap is obstructed. -/
theorem coarseGrid_subset_21_47 :
    CoarseGrid 47 ⊆ ReachableOneSubL ((21 : ℝ) / 47) := by
  have hmem : (21, 47) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (21, 47) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 21/47`. -/
theorem no_schweinsberg_21_47 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((21 : ℝ) / 47) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 21) (b := 47)
    (by omega) (by omega) coarseGrid_subset_21_47

theorem fortune_21_47_mem :
    ((2791 : ℝ) / 6016) ∈ Set.Ioo ((21 : ℝ) / 47) (1 - ((21 : ℝ) / 47)) := by
  constructor <;> norm_num

theorem stake_21_47_lt_boldStake :
    ((2687 : ℝ) / 6016) < boldStake ((21 : ℝ) / 47) ((2791 : ℝ) / 6016) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_21_47 :
    IsValidStake ((21 : ℝ) / 47) ((2791 : ℝ) / 6016) ((2687 : ℝ) / 6016) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR21_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR21_47 w :=
  zpolyEval_pos_of_bernCert polyR21_47_bern hw

lemma polyD21_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD21_47 w :=
  zpolyEval_pos_of_bernCert polyD21_47_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 21/47` at
`(2791/6016, 2687/6016)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_21_47_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((21 : ℝ) / 47) w Q) :
    bellmanExcess w Q ((2791 : ℝ) / 6016) ((2687 : ℝ) / 6016) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR21_47 w / zpolyEval polyD21_47 w :=
  orbit21_47.excess_eq orbit21_47_graph orbit21_47_harmonic
    (ix := 33) (ip := 58) (im := 1) (by decide) (by decide) (by decide)
    orbit21_47_excess
    (by rw [show orbit21_47.a = 21 from rfl, show orbit21_47.b = 47 from rfl]; norm_num)
    (by rw [show orbit21_47.node 33 = 2791 from rfl, show orbit21_47.M = 6016 from rfl]; norm_num)
    (by rw [show orbit21_47.node 58 = 5478 from rfl, show orbit21_47.M = 6016 from rfl]; norm_num)
    (by rw [show orbit21_47.node 1 = 104 from rfl, show orbit21_47.M = 6016 from rfl]; norm_num)
    hw (polyD21_47_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_21_47_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((21 : ℝ) / 47) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((2791 : ℝ) / 6016) ((2687 : ℝ) / 6016) =
      145525495481594373357405 / 9903505185651239633029824512 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_21_47_eq_rat hw hQ, zpolyEval_quarter polyR21_47_quarter,
    zpolyEval_quarter polyD21_47_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `2687/6016` strictly beats bold play at `2791/6016`. -/
theorem bellmanExcess_21_47_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((21 : ℝ) / 47) w Q) :
    0 < bellmanExcess w Q ((2791 : ℝ) / 6016) ((2687 : ℝ) / 6016) := by
  rw [bellmanExcess_21_47_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR21_47_pos hw
  have hD_pos := polyD21_47_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (21/47) w` has strictly positive
one-step Bellman excess at `(2791/6016, 2687/6016)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_21_47_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((21 : ℝ) / 47) w) ((2791 : ℝ) / 6016) ((2687 : ℝ) / 6016) :=
  bellmanExcess_21_47_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 21/47` (used in `Sturm50`). -/
theorem witness_21_47 :
    ∃ x s : ℝ, x ∈ DyadicOver 47 ∧ s ∈ DyadicOver 47 ∧
      0 < s ∧ s < boldStake ((21 : ℝ) / 47) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((21 : ℝ) / 47) w) x s :=
  ⟨((2791 : ℝ) / 6016), ((2687 : ℝ) / 6016),
    ⟨7, 2791, by push_cast; norm_num⟩,
    ⟨7, 2687, by push_cast; norm_num⟩,
    by norm_num, stake_21_47_lt_boldStake, fun _ hw => boldValue_21_47_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 21/47` (used in `Sturm50`). -/
theorem valid_witness_21_47 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((21 : ℝ) / 47) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((21 : ℝ) / 47) w) x s :=
  ⟨((2791 : ℝ) / 6016), ⟨by norm_num, by norm_num⟩, ((2687 : ℝ) / 6016), isValidStake_21_47,
    fun _ hw => boldValue_21_47_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

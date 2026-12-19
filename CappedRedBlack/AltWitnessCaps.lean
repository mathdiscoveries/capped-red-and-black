module

public import CappedRedBlack.CapCert

import Mathlib.Tactic

/-!
# Extra Pure-Kernel Orbit Certificates for the Reported Witness Table (`5/11` and `9/19`)

`CappedRedBlack/Caps/Cap5_11.lean` and `CappedRedBlack/Caps/Cap9_19.lean` certify the
CCHY (2008) Table 1 witnesses `(22431/45056, 20479/45056)` and `(19503/38912, 18431/38912)`.
The reported-computation witness table (`crb_exact.NON_SCHW_B50_WITNESSES`, encoded as
`CappedRedBlack.sturmWitness50`) has the entries `(22199/45056, 20479/45056)` and
`(19359/38912, 18431/38912)` instead. This module certifies those two alternative dyadic-over-`b`
(denominator `2^k b`) witnesses purely in Lean's kernel, so every row of that table is certified unconditionally.
-/

set_option autoImplicit false

@[expose] public section

namespace CappedRedBlack.AltWitnessCaps

/-! ## Orbit data -/

noncomputable def node5_11_alt : ℕ → ℕ
  | 0 => 1536
  | 1 => 1719
  | 2 => 1720
  | 3 => 1792
  | 4 => 3072
  | 5 => 3438
  | 6 => 3440
  | 7 => 3584
  | 8 => 4096
  | 9 => 6144
  | 10 => 6876
  | 11 => 6880
  | 12 => 7008
  | 13 => 7024
  | 14 => 7168
  | 15 => 8192
  | 16 => 9952
  | 17 => 9984
  | 18 => 11008
  | 19 => 11136
  | 20 => 12288
  | 21 => 13752
  | 22 => 13760
  | 23 => 14016
  | 24 => 14048
  | 25 => 14336
  | 26 => 16384
  | 27 => 19904
  | 28 => 19968
  | 29 => 20480
  | 30 => 22016
  | 31 => 22199
  | 32 => 22272
  | 33 => 24064
  | 34 => 24576
  | 35 => 26032
  | 36 => 26040
  | 37 => 26624
  | 38 => 27504
  | 39 => 27520
  | 40 => 28032
  | 41 => 28096
  | 42 => 28672
  | 43 => 32768
  | 44 => 34560
  | 45 => 34816
  | 46 => 35544
  | 47 => 35548
  | 48 => 35840
  | 49 => 36864
  | 50 => 39808
  | 51 => 39936
  | 52 => 40300
  | 53 => 40302
  | 54 => 40448
  | 55 => 40960
  | 56 => 42496
  | 57 => 42678
  | 58 => 42679
  | 59 => 42752
  | 60 => 43008
  | 61 => 44032
  | 62 => 44544
  | 63 => 0
  | 64 => 45056
  | _ => 0

noncomputable def winIdx5_11_alt : ℕ → ℕ
  | 0 => 4
  | 1 => 5
  | 2 => 6
  | 3 => 7
  | 4 => 9
  | 5 => 10
  | 6 => 11
  | 7 => 14
  | 8 => 15
  | 9 => 20
  | 10 => 21
  | 11 => 22
  | 12 => 23
  | 13 => 24
  | 14 => 25
  | 15 => 26
  | 16 => 27
  | 17 => 28
  | 18 => 30
  | 19 => 32
  | 20 => 34
  | 21 => 38
  | 22 => 39
  | 23 => 40
  | 24 => 41
  | 25 => 42
  | 26 => 43
  | 27 => 50
  | 28 => 51
  | 29 => 55
  | 30 => 56
  | 31 => 58
  | 32 => 59
  | 33 => 62
  | 34 => 64
  | 35 => 64
  | 36 => 64
  | 37 => 64
  | 38 => 64
  | 39 => 64
  | 40 => 64
  | 41 => 64
  | 42 => 64
  | 43 => 64
  | 44 => 64
  | 45 => 64
  | 46 => 64
  | 47 => 64
  | 48 => 64
  | 49 => 64
  | 50 => 64
  | 51 => 64
  | 52 => 64
  | 53 => 64
  | 54 => 64
  | 55 => 64
  | 56 => 64
  | 57 => 64
  | 58 => 64
  | 59 => 64
  | 60 => 64
  | 61 => 64
  | 62 => 64
  | _ => 63

noncomputable def loseIdx5_11_alt : ℕ → ℕ
  | 0 => 63
  | 1 => 63
  | 2 => 63
  | 3 => 63
  | 4 => 63
  | 5 => 63
  | 6 => 63
  | 7 => 63
  | 8 => 63
  | 9 => 63
  | 10 => 63
  | 11 => 63
  | 12 => 63
  | 13 => 63
  | 14 => 63
  | 15 => 63
  | 16 => 63
  | 17 => 63
  | 18 => 63
  | 19 => 63
  | 20 => 63
  | 21 => 63
  | 22 => 63
  | 23 => 63
  | 24 => 63
  | 25 => 63
  | 26 => 63
  | 27 => 63
  | 28 => 63
  | 29 => 63
  | 30 => 0
  | 31 => 1
  | 32 => 3
  | 33 => 7
  | 34 => 8
  | 35 => 12
  | 36 => 13
  | 37 => 15
  | 38 => 16
  | 39 => 17
  | 40 => 18
  | 41 => 19
  | 42 => 20
  | 43 => 29
  | 44 => 33
  | 45 => 34
  | 46 => 35
  | 47 => 36
  | 48 => 37
  | 49 => 42
  | 50 => 44
  | 51 => 45
  | 52 => 46
  | 53 => 47
  | 54 => 48
  | 55 => 49
  | 56 => 51
  | 57 => 52
  | 58 => 53
  | 59 => 54
  | 60 => 55
  | 61 => 60
  | 62 => 61
  | _ => 63

noncomputable def dist5_11_alt : ℕ → ℕ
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
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 10) of every orbit value. -/
noncomputable def polyD5_11_alt : List ℤ := [1, 0, 0, 0, 0, -1, 5, -10, 10, -5, 1]

/-- Stripped excess numerator core `R` (degree 16). -/
noncomputable def polyR5_11_alt : List ℤ := [1, -9, 33, -55, -1, 200, -431, 388, 128, -881, 1343, -1231, 759, -318, 87, -14, 1]

noncomputable def bernR5_11_alt : List ℕ := [33, 1068, 15148, 127632, 723152, 2941472, 8924224, 20662144, 36973568, 51384320, 55337984, 45727744, 28430336, 12853248, 3981312, 753664, 65536]

noncomputable def bernD5_11_alt : List ℕ := [1023, 10230, 46040, 122800, 214960, 258016, 215040, 122880, 46080, 10240, 1024]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly5_11_alt_s0 : List ℤ := [0, 0, 0, 0, 0, 1, 0, 0, 1, 2, -9, 10, -5, 1]
noncomputable def poly5_11_alt_s1 : List ℤ := [0, 0, 0, 0, 0, 1, 0, 2, 3, -31, 74, -88, 32, 58, -67, -97, 384, -593, 559, -342, 133, -30, 3]
noncomputable def poly5_11_alt_s2 : List ℤ := [0, 0, 0, 0, 0, 1, 0, 3, -6, 4, -1, 4, -24, 65, -105, 111, -78, 35, -9, 1]
noncomputable def poly5_11_alt_s3 : List ℤ := [0, 0, 0, 0, 0, 1, 1, -1, 0, 1, 0, -6, 9, -5, 1]
noncomputable def poly5_11_alt_s4 : List ℤ := [0, 0, 0, 0, 1, 0, 0, 1, 2, -9, 10, -5, 1]
noncomputable def poly5_11_alt_s5 : List ℤ := [0, 0, 0, 0, 1, 0, 2, 3, -31, 74, -88, 32, 58, -67, -97, 384, -593, 559, -342, 133, -30, 3]
noncomputable def poly5_11_alt_s6 : List ℤ := [0, 0, 0, 0, 1, 0, 3, -6, 4, -1, 4, -24, 65, -105, 111, -78, 35, -9, 1]
noncomputable def poly5_11_alt_s7 : List ℤ := [0, 0, 0, 0, 1, 1, -1, 0, 1, 0, -6, 9, -5, 1]
noncomputable def poly5_11_alt_s8 : List ℤ := [0, 0, 0, 0, 1, 3, -5, 0, 5, -4, 1]
noncomputable def poly5_11_alt_s9 : List ℤ := [0, 0, 0, 1, 0, 0, 1, 2, -9, 10, -5, 1]
noncomputable def poly5_11_alt_s10 : List ℤ := [0, 0, 0, 1, 0, 2, 3, -31, 74, -88, 32, 58, -67, -97, 384, -593, 559, -342, 133, -30, 3]
noncomputable def poly5_11_alt_s11 : List ℤ := [0, 0, 0, 1, 0, 3, -6, 4, -1, 4, -24, 65, -105, 111, -78, 35, -9, 1]
noncomputable def poly5_11_alt_s12 : List ℤ := [0, 0, 0, 1, 0, 4, -10, 10, -4, 2, -23, 86, -175, 219, -173, 85, -24, 3]
noncomputable def poly5_11_alt_s13 : List ℤ := [0, 0, 0, 1, 0, 4, -10, 11, -7, -5, 29, -27, -70, 237, -341, 305, -184, 74, -18, 2]
noncomputable def poly5_11_alt_s14 : List ℤ := [0, 0, 0, 1, 1, -1, 0, 1, 0, -6, 9, -5, 1]
noncomputable def poly5_11_alt_s15 : List ℤ := [0, 0, 0, 1, 3, -5, 0, 5, -4, 1]
noncomputable def poly5_11_alt_s16 : List ℤ := [0, 0, 0, 2, 5, -26, 49, -44, -2, 46, -16, -114, 270, -323, 236, -106, 27, -3]
noncomputable def poly5_11_alt_s17 : List ℤ := [0, 0, 0, 3, -3, 1, 1, 0, -14, 41, -59, 51, -27, 8, -1]
noncomputable def poly5_11_alt_s18 : List ℤ := [0, 0, 0, 4, -6, 4, 1, -2, -15, 61, -109, 109, -64, 21, -3]
noncomputable def poly5_11_alt_s19 : List ℤ := [0, 0, 0, 4, -6, 5, -1, -11, 28, -9, -74, 162, -179, 126, -58, 16, -2]
noncomputable def poly5_11_alt_s20 : List ℤ := [0, 0, 1, 0, 0, 1, 2, -9, 10, -5, 1]
noncomputable def poly5_11_alt_s21 : List ℤ := [0, 0, 1, 0, 2, 3, -31, 74, -88, 32, 58, -67, -97, 384, -593, 559, -342, 133, -30, 3]
noncomputable def poly5_11_alt_s22 : List ℤ := [0, 0, 1, 0, 3, -6, 4, -1, 4, -24, 65, -105, 111, -78, 35, -9, 1]
noncomputable def poly5_11_alt_s23 : List ℤ := [0, 0, 1, 0, 4, -10, 10, -4, 2, -23, 86, -175, 219, -173, 85, -24, 3]
noncomputable def poly5_11_alt_s24 : List ℤ := [0, 0, 1, 0, 4, -10, 11, -7, -5, 29, -27, -70, 237, -341, 305, -184, 74, -18, 2]
noncomputable def poly5_11_alt_s25 : List ℤ := [0, 0, 1, 1, -1, 0, 1, 0, -6, 9, -5, 1]
noncomputable def poly5_11_alt_s26 : List ℤ := [0, 0, 1, 3, -5, 0, 5, -4, 1]
noncomputable def poly5_11_alt_s27 : List ℤ := [0, 0, 2, 5, -26, 49, -44, -2, 46, -16, -114, 270, -323, 236, -106, 27, -3]
noncomputable def poly5_11_alt_s28 : List ℤ := [0, 0, 3, -3, 1, 1, 0, -14, 41, -59, 51, -27, 8, -1]
noncomputable def poly5_11_alt_s29 : List ℤ := [0, 0, 3, -2, -2, 3, 0, -4, 6, -4, 1]
noncomputable def poly5_11_alt_s30 : List ℤ := [0, 0, 4, -6, 4, 1, -2, -15, 61, -109, 109, -64, 21, -3]
noncomputable def poly5_11_alt_s31 : List ℤ := [0, 0, 4, -6, 5, -4, 9, -32, 103, -235, 359, -334, 70, 215, 118, -1603, 3825, -5445, 5393, -3880, 2034, -759, 191, -29, 2]
noncomputable def poly5_11_alt_s32 : List ℤ := [0, 0, 4, -6, 5, -1, -11, 28, -9, -74, 162, -179, 126, -58, 16, -2]
noncomputable def poly5_11_alt_s33 : List ℤ := [0, 0, 6, -14, 15, 0, -15, 5, 34, -81, 94, -61, 21, -3]
noncomputable def poly5_11_alt_s34 : List ℤ := [0, 1, 0, 0, 1, 2, -9, 10, -5, 1]
noncomputable def poly5_11_alt_s35 : List ℤ := [0, 1, 0, 1, -1, 4, -15, 25, -24, 16, -30, 110, -261, 394, -392, 258, -109, 27, -3]
noncomputable def poly5_11_alt_s36 : List ℤ := [0, 1, 0, 1, -1, 4, -15, 26, -28, 12, 29, -55, -43, 307, -578, 646, -489, 258, -92, 20, -2]
noncomputable def poly5_11_alt_s37 : List ℤ := [0, 1, 0, 1, 2, -8, 4, 10, -19, 15, -6, 1]
noncomputable def poly5_11_alt_s38 : List ℤ := [0, 1, 0, 2, 3, -31, 74, -88, 32, 58, -67, -97, 384, -593, 559, -342, 133, -30, 3]
noncomputable def poly5_11_alt_s39 : List ℤ := [0, 1, 0, 3, -6, 4, -1, 4, -24, 65, -105, 111, -78, 35, -9, 1]
noncomputable def poly5_11_alt_s40 : List ℤ := [0, 1, 0, 4, -10, 10, -4, 2, -23, 86, -175, 219, -173, 85, -24, 3]
noncomputable def poly5_11_alt_s41 : List ℤ := [0, 1, 0, 4, -10, 11, -7, -5, 29, -27, -70, 237, -341, 305, -184, 74, -18, 2]
noncomputable def poly5_11_alt_s42 : List ℤ := [0, 1, 1, -1, 0, 1, 0, -6, 9, -5, 1]
noncomputable def poly5_11_alt_s43 : List ℤ := [0, 1, 3, -5, 0, 5, -4, 1]
noncomputable def poly5_11_alt_s44 : List ℤ := [0, 1, 6, -20, 29, -15, -16, 25, 19, -105, 170, -154, 82, -24, 3]
noncomputable def poly5_11_alt_s45 : List ℤ := [0, 2, -1, 0, 1, 1, -12, 24, -25, 16, -6, 1]
noncomputable def poly5_11_alt_s46 : List ℤ := [0, 2, -1, 1, -2, 5, -20, 45, -59, 50, -51, 141, -371, 655, -786, 650, -367, 136, -30, 3]
noncomputable def poly5_11_alt_s47 : List ℤ := [0, 2, -1, 1, -2, 5, -20, 46, -64, 50, 12, -83, 12, 350, -885, 1224, -1135, 747, -350, 112, -22, 2]
noncomputable def poly5_11_alt_s48 : List ℤ := [0, 2, -1, 1, 1, -10, 11, 11, -39, 44, -26, 8, -1]
noncomputable def poly5_11_alt_s49 : List ℤ := [0, 2, 0, -2, 1, 1, -2, -1, 5, -4, 1]
noncomputable def poly5_11_alt_s50 : List ℤ := [0, 2, 5, -26, 49, -44, -2, 46, -16, -114, 270, -323, 236, -106, 27, -3]
noncomputable def poly5_11_alt_s51 : List ℤ := [0, 3, -3, 1, 1, 0, -14, 41, -59, 51, -27, 8, -1]
noncomputable def poly5_11_alt_s52 : List ℤ := [0, 3, -3, 2, -3, 7, -26, 70, -114, 119, -106, 193, -512, 1026, -1441, 1436, -1017, 503, -166, 33, -3]
noncomputable def poly5_11_alt_s53 : List ℤ := [0, 3, -3, 2, -3, 7, -26, 71, -120, 124, -43, -94, 95, 338, -1235, 2109, -2359, 1882, -1097, 462, -134, 24, -2]
noncomputable def poly5_11_alt_s54 : List ℤ := [0, 3, -3, 2, 0, -11, 20, 5, -60, 93, -75, 35, -9, 1]
noncomputable def poly5_11_alt_s55 : List ℤ := [0, 3, -2, -2, 3, 0, -4, 6, -4, 1]
noncomputable def poly5_11_alt_s56 : List ℤ := [0, 4, -6, 4, 0, -1, -15, 60, -110, 120, -83, 36, -9, 1]
noncomputable def poly5_11_alt_s57 : List ℤ := [0, 4, -6, 5, -5, 10, -34, 101, -194, 243, -230, 300, -705, 1538, -2467, 2877, -2453, 1520, -669, 199, -36, 3]
noncomputable def poly5_11_alt_s58 : List ℤ := [0, 4, -6, 5, -5, 10, -34, 102, -201, 254, -172, -50, 189, 243, -1573, 3344, -4468, 4241, -2979, 1559, -596, 158, -26, 2]
noncomputable def poly5_11_alt_s59 : List ℤ := [0, 4, -6, 5, -2, -11, 30, -10, -75, 163, -173, 111, -44, 10, -1]
noncomputable def poly5_11_alt_s60 : List ℤ := [0, 4, -5, 0, 5, -3, -5, 15, -20, 15, -6, 1]
noncomputable def poly5_11_alt_s61 : List ℤ := [0, 5, -9, 5, 5, -8, -3, 25, -45, 45, -26, 8, -1]
noncomputable def poly5_11_alt_s62 : List ℤ := [0, 6, -14, 14, 0, -13, 4, 33, -80, 100, -76, 35, -9, 1]

noncomputable def poly5_11_alt : ℕ → List ℤ
  | 0 => poly5_11_alt_s0
  | 1 => poly5_11_alt_s1
  | 2 => poly5_11_alt_s2
  | 3 => poly5_11_alt_s3
  | 4 => poly5_11_alt_s4
  | 5 => poly5_11_alt_s5
  | 6 => poly5_11_alt_s6
  | 7 => poly5_11_alt_s7
  | 8 => poly5_11_alt_s8
  | 9 => poly5_11_alt_s9
  | 10 => poly5_11_alt_s10
  | 11 => poly5_11_alt_s11
  | 12 => poly5_11_alt_s12
  | 13 => poly5_11_alt_s13
  | 14 => poly5_11_alt_s14
  | 15 => poly5_11_alt_s15
  | 16 => poly5_11_alt_s16
  | 17 => poly5_11_alt_s17
  | 18 => poly5_11_alt_s18
  | 19 => poly5_11_alt_s19
  | 20 => poly5_11_alt_s20
  | 21 => poly5_11_alt_s21
  | 22 => poly5_11_alt_s22
  | 23 => poly5_11_alt_s23
  | 24 => poly5_11_alt_s24
  | 25 => poly5_11_alt_s25
  | 26 => poly5_11_alt_s26
  | 27 => poly5_11_alt_s27
  | 28 => poly5_11_alt_s28
  | 29 => poly5_11_alt_s29
  | 30 => poly5_11_alt_s30
  | 31 => poly5_11_alt_s31
  | 32 => poly5_11_alt_s32
  | 33 => poly5_11_alt_s33
  | 34 => poly5_11_alt_s34
  | 35 => poly5_11_alt_s35
  | 36 => poly5_11_alt_s36
  | 37 => poly5_11_alt_s37
  | 38 => poly5_11_alt_s38
  | 39 => poly5_11_alt_s39
  | 40 => poly5_11_alt_s40
  | 41 => poly5_11_alt_s41
  | 42 => poly5_11_alt_s42
  | 43 => poly5_11_alt_s43
  | 44 => poly5_11_alt_s44
  | 45 => poly5_11_alt_s45
  | 46 => poly5_11_alt_s46
  | 47 => poly5_11_alt_s47
  | 48 => poly5_11_alt_s48
  | 49 => poly5_11_alt_s49
  | 50 => poly5_11_alt_s50
  | 51 => poly5_11_alt_s51
  | 52 => poly5_11_alt_s52
  | 53 => poly5_11_alt_s53
  | 54 => poly5_11_alt_s54
  | 55 => poly5_11_alt_s55
  | 56 => poly5_11_alt_s56
  | 57 => poly5_11_alt_s57
  | 58 => poly5_11_alt_s58
  | 59 => poly5_11_alt_s59
  | 60 => poly5_11_alt_s60
  | 61 => poly5_11_alt_s61
  | 62 => poly5_11_alt_s62
  | 63 => []
  | 64 => polyD5_11_alt
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit5_11_alt : OrbitCert where
  a := 5
  b := 11
  k := 12
  n := 63
  node := node5_11_alt
  win := winIdx5_11_alt
  lose := loseIdx5_11_alt
  dist := dist5_11_alt
  poly := poly5_11_alt
  polyD := polyD5_11_alt

theorem orbit5_11_alt_graph : orbit5_11_alt.checkGraph = true := by
  decide +kernel

theorem orbit5_11_alt_harmonic_part1 :
    (List.range' 0 20).all orbit5_11_alt.harmonicAt = true := by
  decide +kernel

theorem orbit5_11_alt_harmonic_part2 :
    (List.range' 20 20).all orbit5_11_alt.harmonicAt = true := by
  decide +kernel

theorem orbit5_11_alt_harmonic_part3 :
    (List.range' 40 20).all orbit5_11_alt.harmonicAt = true := by
  decide +kernel

theorem orbit5_11_alt_harmonic_part4 :
    (List.range' 60 3).all orbit5_11_alt.harmonicAt = true := by
  decide +kernel

theorem orbit5_11_alt_harmonic : ∀ i < orbit5_11_alt.n, orbit5_11_alt.harmonicAt i = true := by
  intro i hi
  have hn : orbit5_11_alt.n = 63 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 63)) with h | h | h | h
  · exact range'_all_apply orbit5_11_alt_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit5_11_alt_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit5_11_alt_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit5_11_alt_harmonic_part4 (by omega) (by omega)

theorem orbit5_11_alt_excess :
    zpolyEq (orbit5_11_alt.excessPoly 31 57 2)
      (zpolyShift 7 (zpolyMulOneSub2W polyR5_11_alt)) = true := by
  decide +kernel

theorem polyR5_11_alt_bern : bernCert polyR5_11_alt bernR5_11_alt = true := by
  decide +kernel

theorem polyD5_11_alt_bern : bernCert polyD5_11_alt bernD5_11_alt = true := by
  decide +kernel

theorem polyR5_11_alt_quarter : homogQuarter polyR5_11_alt = (1075610340, 17) := by
  decide +kernel

theorem polyD5_11_alt_quarter : homogQuarter polyD5_11_alt = (4193332, 11) := by
  decide +kernel

/-! ## The headline -/

theorem fortune_5_11_alt_mem :
    ((22199 : ℝ) / 45056) ∈ Set.Ioo ((5 : ℝ) / 11) (1 - ((5 : ℝ) / 11)) := by
  constructor <;> norm_num

theorem stake_5_11_alt_lt_boldStake :
    ((20479 : ℝ) / 45056) < boldStake ((5 : ℝ) / 11) ((22199 : ℝ) / 45056) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_5_11_alt :
    IsValidStake ((5 : ℝ) / 11) ((22199 : ℝ) / 45056) ((20479 : ℝ) / 45056) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR5_11_alt_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR5_11_alt w :=
  zpolyEval_pos_of_bernCert polyR5_11_alt_bern hw

lemma polyD5_11_alt_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD5_11_alt w :=
  zpolyEval_pos_of_bernCert polyD5_11_alt_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 5/11` at
`(22199/45056, 20479/45056)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_5_11_alt_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 11) w Q) :
    bellmanExcess w Q ((22199 : ℝ) / 45056) ((20479 : ℝ) / 45056) =
      w ^ 7 * (1 - 2 * w) * zpolyEval polyR5_11_alt w / zpolyEval polyD5_11_alt w :=
  orbit5_11_alt.excess_eq orbit5_11_alt_graph orbit5_11_alt_harmonic
    (ix := 31) (ip := 57) (im := 2) (by decide) (by decide) (by decide)
    orbit5_11_alt_excess
    (by rw [show orbit5_11_alt.a = 5 from rfl, show orbit5_11_alt.b = 11 from rfl]; norm_num)
    (by rw [show orbit5_11_alt.node 31 = 22199 from rfl, show orbit5_11_alt.M = 45056 from rfl]; norm_num)
    (by rw [show orbit5_11_alt.node 57 = 42678 from rfl, show orbit5_11_alt.M = 45056 from rfl]; norm_num)
    (by rw [show orbit5_11_alt.node 2 = 1720 from rfl, show orbit5_11_alt.M = 45056 from rfl]; norm_num)
    hw (polyD5_11_alt_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_5_11_alt_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((5 : ℝ) / 11) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((22199 : ℝ) / 45056) ((20479 : ℝ) / 45056) =
      268902585 / 140704873447424 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_5_11_alt_eq_rat hw hQ, zpolyEval_quarter polyR5_11_alt_quarter,
    zpolyEval_quarter polyD5_11_alt_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `20479/45056` strictly beats bold play at `22199/45056`. -/
theorem bellmanExcess_5_11_alt_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((5 : ℝ) / 11) w Q) :
    0 < bellmanExcess w Q ((22199 : ℝ) / 45056) ((20479 : ℝ) / 45056) := by
  rw [bellmanExcess_5_11_alt_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR5_11_alt_pos hw
  have hD_pos := polyD5_11_alt_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (5/11) w` has strictly positive
one-step Bellman excess at `(22199/45056, 20479/45056)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_5_11_alt_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((5 : ℝ) / 11) w) ((22199 : ℝ) / 45056) ((20479 : ℝ) / 45056) :=
  bellmanExcess_5_11_alt_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))

/-! ## Orbit data -/

noncomputable def node9_19_alt : ℕ → ℕ
  | 0 => 927
  | 1 => 928
  | 2 => 1024
  | 3 => 1854
  | 4 => 1856
  | 5 => 1984
  | 6 => 2048
  | 7 => 3008
  | 8 => 3040
  | 9 => 3708
  | 10 => 3712
  | 11 => 3968
  | 12 => 4096
  | 13 => 6016
  | 14 => 6080
  | 15 => 6144
  | 16 => 7416
  | 17 => 7424
  | 18 => 7936
  | 19 => 8192
  | 20 => 9216
  | 21 => 9728
  | 22 => 10240
  | 23 => 12032
  | 24 => 12160
  | 25 => 12288
  | 26 => 14336
  | 27 => 14832
  | 28 => 14848
  | 29 => 15872
  | 30 => 16384
  | 31 => 18432
  | 32 => 19359
  | 33 => 19456
  | 34 => 20416
  | 35 => 20480
  | 36 => 20960
  | 37 => 20976
  | 38 => 22528
  | 39 => 24064
  | 40 => 24320
  | 41 => 24576
  | 42 => 26624
  | 43 => 28672
  | 44 => 29664
  | 45 => 29696
  | 46 => 29936
  | 47 => 29944
  | 48 => 30720
  | 49 => 31744
  | 50 => 32768
  | 51 => 34424
  | 52 => 34428
  | 53 => 34816
  | 54 => 36668
  | 55 => 36670
  | 56 => 36864
  | 57 => 37790
  | 58 => 37791
  | 59 => 37888
  | 60 => 38400
  | 61 => 38656
  | 62 => 38784
  | 63 => 38848
  | 64 => 0
  | 65 => 38912
  | _ => 0

noncomputable def winIdx9_19_alt : ℕ → ℕ
  | 0 => 3
  | 1 => 4
  | 2 => 6
  | 3 => 9
  | 4 => 10
  | 5 => 11
  | 6 => 12
  | 7 => 13
  | 8 => 14
  | 9 => 16
  | 10 => 17
  | 11 => 18
  | 12 => 19
  | 13 => 23
  | 14 => 24
  | 15 => 25
  | 16 => 27
  | 17 => 28
  | 18 => 29
  | 19 => 30
  | 20 => 31
  | 21 => 33
  | 22 => 35
  | 23 => 39
  | 24 => 40
  | 25 => 41
  | 26 => 43
  | 27 => 44
  | 28 => 45
  | 29 => 49
  | 30 => 50
  | 31 => 56
  | 32 => 58
  | 33 => 59
  | 34 => 63
  | 35 => 65
  | 36 => 65
  | 37 => 65
  | 38 => 65
  | 39 => 65
  | 40 => 65
  | 41 => 65
  | 42 => 65
  | 43 => 65
  | 44 => 65
  | 45 => 65
  | 46 => 65
  | 47 => 65
  | 48 => 65
  | 49 => 65
  | 50 => 65
  | 51 => 65
  | 52 => 65
  | 53 => 65
  | 54 => 65
  | 55 => 65
  | 56 => 65
  | 57 => 65
  | 58 => 65
  | 59 => 65
  | 60 => 65
  | 61 => 65
  | 62 => 65
  | 63 => 65
  | _ => 64

noncomputable def loseIdx9_19_alt : ℕ → ℕ
  | 0 => 64
  | 1 => 64
  | 2 => 64
  | 3 => 64
  | 4 => 64
  | 5 => 64
  | 6 => 64
  | 7 => 64
  | 8 => 64
  | 9 => 64
  | 10 => 64
  | 11 => 64
  | 12 => 64
  | 13 => 64
  | 14 => 64
  | 15 => 64
  | 16 => 64
  | 17 => 64
  | 18 => 64
  | 19 => 64
  | 20 => 64
  | 21 => 64
  | 22 => 64
  | 23 => 64
  | 24 => 64
  | 25 => 64
  | 26 => 64
  | 27 => 64
  | 28 => 64
  | 29 => 64
  | 30 => 64
  | 31 => 64
  | 32 => 0
  | 33 => 2
  | 34 => 5
  | 35 => 6
  | 36 => 7
  | 37 => 8
  | 38 => 15
  | 39 => 20
  | 40 => 21
  | 41 => 22
  | 42 => 26
  | 43 => 31
  | 44 => 34
  | 45 => 35
  | 46 => 36
  | 47 => 37
  | 48 => 38
  | 49 => 41
  | 50 => 42
  | 51 => 46
  | 52 => 47
  | 53 => 48
  | 54 => 51
  | 55 => 52
  | 56 => 53
  | 57 => 54
  | 58 => 55
  | 59 => 56
  | 60 => 59
  | 61 => 60
  | 62 => 61
  | 63 => 62
  | _ => 64

noncomputable def dist9_19_alt : ℕ → ℕ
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
  | 32 => 2
  | 33 => 2
  | 34 => 2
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
  | _ => 0

/-- Common denominator `D` (degree 18) of every orbit value. -/
noncomputable def polyD9_19_alt : List ℤ := [1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 9, -36, 84, -126, 126, -84, 36, -9, 1]

/-- Stripped excess numerator core `R` (degree 23). -/
noncomputable def polyR9_19_alt : List ℤ := [1, -10, 45, -121, 219, -288, 289, -211, 75, 13, 87, -360, 755, -1616, 3466, -5972, 7666, -7295, 5160, -2693, 1012, -260, 41, -3]

noncomputable def bernR9_19_alt : List ℕ := [2511, 121682, 2405296, 27863136, 219041648, 1263278976, 5603827520, 19720771840, 56232376320, 131832732672, 256668682240, 417664358400, 570031677440, 653061644288, 626968608768, 502165504000, 333018759168, 180764672000, 78968782848, 27084193792, 7022313472, 1293942784, 150994944, 8388608]

noncomputable def bernD9_19_alt : List ℕ := [262143, 4718574, 40107888, 213908832, 802158624, 2246045760, 4866435840, 8342466048, 11470894848, 12745440768, 11470897152, 8342470656, 4866441216, 2246049792, 802160640, 213909504, 40108032, 4718592, 262144]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly9_19_alt_s0 : List ℤ := [0, 0, 0, 0, 0, 0, 1, 9, -45, 121, -217, 282, -275, 170, 31, -264, 465, -654, 703, 45, -2362, 5866, -8653, 8902, -6676, 3671, -1451, 392, -65, 5]
noncomputable def poly9_19_alt_s1 : List ℤ := [0, 0, 0, 0, 0, 0, 2, -1, 0, 0, 2, -4, 4, -21, 71, -130, 170, -204, 246, -261, 211, -120, 45, -10, 1]
noncomputable def poly9_19_alt_s2 : List ℤ := [0, 0, 0, 0, 0, 0, 2, 0, 2, -17, 35, -41, 34, -14, -20, 49, -49, 27, -8, 1]
noncomputable def poly9_19_alt_s3 : List ℤ := [0, 0, 0, 0, 0, 1, 9, -45, 121, -217, 282, -275, 170, 31, -264, 465, -654, 703, 45, -2362, 5866, -8653, 8902, -6676, 3671, -1451, 392, -65, 5]
noncomputable def poly9_19_alt_s4 : List ℤ := [0, 0, 0, 0, 0, 2, -1, 0, 0, 2, -4, 4, -21, 71, -130, 170, -204, 246, -261, 211, -120, 45, -10, 1]
noncomputable def poly9_19_alt_s5 : List ℤ := [0, 0, 0, 0, 0, 2, 0, -2, 1, 0, 2, -6, 8, -25, 90, -181, 209, -125, -6, 81, -74, 35, -9, 1]
noncomputable def poly9_19_alt_s6 : List ℤ := [0, 0, 0, 0, 0, 2, 0, 2, -17, 35, -41, 34, -14, -20, 49, -49, 27, -8, 1]
noncomputable def poly9_19_alt_s7 : List ℤ := [0, 0, 0, 0, 1, 0, 4, -10, 11, -9, 5, 5, -15, 15, -11, 5, 29, -105, 175, -175, 111, -44, 10, -1]
noncomputable def poly9_19_alt_s8 : List ℤ := [0, 0, 0, 0, 1, 0, 5, -15, 21, -20, 16, -4, -16, 9, 44, -104, 149, -218, 316, -359, 287, -155, 54, -11, 1]
noncomputable def poly9_19_alt_s9 : List ℤ := [0, 0, 0, 0, 1, 9, -45, 121, -217, 282, -275, 170, 31, -264, 465, -654, 703, 45, -2362, 5866, -8653, 8902, -6676, 3671, -1451, 392, -65, 5]
noncomputable def poly9_19_alt_s10 : List ℤ := [0, 0, 0, 0, 2, -1, 0, 0, 2, -4, 4, -21, 71, -130, 170, -204, 246, -261, 211, -120, 45, -10, 1]
noncomputable def poly9_19_alt_s11 : List ℤ := [0, 0, 0, 0, 2, 0, -2, 1, 0, 2, -6, 8, -25, 90, -181, 209, -125, -6, 81, -74, 35, -9, 1]
noncomputable def poly9_19_alt_s12 : List ℤ := [0, 0, 0, 0, 2, 0, 2, -17, 35, -41, 34, -14, -20, 49, -49, 27, -8, 1]
noncomputable def poly9_19_alt_s13 : List ℤ := [0, 0, 0, 1, 0, 4, -10, 11, -9, 5, 5, -15, 15, -11, 5, 29, -105, 175, -175, 111, -44, 10, -1]
noncomputable def poly9_19_alt_s14 : List ℤ := [0, 0, 0, 1, 0, 5, -15, 21, -20, 16, -4, -16, 9, 44, -104, 149, -218, 316, -359, 287, -155, 54, -11, 1]
noncomputable def poly9_19_alt_s15 : List ℤ := [0, 0, 0, 1, 1, -1, 0, 0, 2, -4, 4, -21, 70, -120, 125, -84, 36, -9, 1]
noncomputable def poly9_19_alt_s16 : List ℤ := [0, 0, 0, 1, 9, -45, 121, -217, 282, -275, 170, 31, -264, 465, -654, 703, 45, -2362, 5866, -8653, 8902, -6676, 3671, -1451, 392, -65, 5]
noncomputable def poly9_19_alt_s17 : List ℤ := [0, 0, 0, 2, -1, 0, 0, 2, -4, 4, -21, 71, -130, 170, -204, 246, -261, 211, -120, 45, -10, 1]
noncomputable def poly9_19_alt_s18 : List ℤ := [0, 0, 0, 2, 0, -2, 1, 0, 2, -6, 8, -25, 90, -181, 209, -125, -6, 81, -74, 35, -9, 1]
noncomputable def poly9_19_alt_s19 : List ℤ := [0, 0, 0, 2, 0, 2, -17, 35, -41, 34, -14, -20, 49, -49, 27, -8, 1]
noncomputable def poly9_19_alt_s20 : List ℤ := [0, 0, 0, 4, -6, 5, -4, 1, 6, -9, 7, -13, 28, -27, -6, 43, -48, 27, -8, 1]
noncomputable def poly9_19_alt_s21 : List ℤ := [0, 0, 0, 5, -10, 11, -9, 7, 3, -13, -3, 32, -36, 29, -63, 127, -148, 103, -43, 10, -1]
noncomputable def poly9_19_alt_s22 : List ℤ := [0, 0, 1, 0, 0, 0, 2, -2, 2, -19, 52, -77, 84, -84, 78, -57, 28, -8, 1]
noncomputable def poly9_19_alt_s23 : List ℤ := [0, 0, 1, 0, 4, -10, 11, -9, 5, 5, -15, 15, -11, 5, 29, -105, 175, -175, 111, -44, 10, -1]
noncomputable def poly9_19_alt_s24 : List ℤ := [0, 0, 1, 0, 5, -15, 21, -20, 16, -4, -16, 9, 44, -104, 149, -218, 316, -359, 287, -155, 54, -11, 1]
noncomputable def poly9_19_alt_s25 : List ℤ := [0, 0, 1, 1, -1, 0, 0, 2, -4, 4, -21, 70, -120, 125, -84, 36, -9, 1]
noncomputable def poly9_19_alt_s26 : List ℤ := [0, 0, 1, 4, -10, 11, -9, 5, 5, -15, 16, -21, 50, -91, 105, -77, 35, -9, 1]
noncomputable def poly9_19_alt_s27 : List ℤ := [0, 0, 1, 9, -45, 121, -217, 282, -275, 170, 31, -264, 465, -654, 703, 45, -2362, 5866, -8653, 8902, -6676, 3671, -1451, 392, -65, 5]
noncomputable def poly9_19_alt_s28 : List ℤ := [0, 0, 2, -1, 0, 0, 2, -4, 4, -21, 71, -130, 170, -204, 246, -261, 211, -120, 45, -10, 1]
noncomputable def poly9_19_alt_s29 : List ℤ := [0, 0, 2, 0, -2, 1, 0, 2, -6, 8, -25, 90, -181, 209, -125, -6, 81, -74, 35, -9, 1]
noncomputable def poly9_19_alt_s30 : List ℤ := [0, 0, 2, 0, 2, -17, 35, -41, 34, -14, -20, 49, -49, 27, -8, 1]
noncomputable def poly9_19_alt_s31 : List ℤ := [0, 0, 4, -6, 5, -4, 1, 6, -9, 7, -13, 28, -27, -6, 43, -48, 27, -8, 1]
noncomputable def poly9_19_alt_s32 : List ℤ := [0, 0, 5, -10, 10, -4, -3, 23, -104, 317, -664, 995, -1076, 649, 504, -2192, 3538, -3572, 1969, 1488, -7579, 16135, -24007, 26628, -22389, 14287, -6839, 2388, -576, 86, -6]
noncomputable def poly9_19_alt_s33 : List ℤ := [0, 0, 5, -10, 11, -9, 7, 3, -13, -3, 32, -36, 29, -63, 127, -148, 103, -43, 10, -1]
noncomputable def poly9_19_alt_s34 : List ℤ := [0, 0, 9, -36, 85, -132, 150, -125, 45, 76, -187, 269, -349, 270, 441, -2047, 3903, -4786, 4125, -2552, 1119, -332, 60, -5]
noncomputable def poly9_19_alt_s35 : List ℤ := [0, 1, 0, 0, 0, 2, -2, 2, -19, 52, -77, 84, -84, 78, -57, 28, -8, 1]
noncomputable def poly9_19_alt_s36 : List ℤ := [0, 1, 0, 0, 1, -1, 4, -14, 21, -20, 13, 9, -56, 114, -152, 142, -60, -98, 271, -349, 286, -155, 54, -11, 1]
noncomputable def poly9_19_alt_s37 : List ℤ := [0, 1, 0, 0, 1, -1, 5, -20, 36, -41, 35, -11, -48, 109, -91, -22, 169, -331, 525, -674, 646, -442, 209, -65, 12, -1]
noncomputable def poly9_19_alt_s38 : List ℤ := [0, 1, 0, 1, 0, -2, 1, 0, 2, -6, 7, -16, 55, -106, 119, -83, 36, -9, 1]
noncomputable def poly9_19_alt_s39 : List ℤ := [0, 1, 0, 4, -10, 11, -9, 5, 5, -15, 15, -11, 5, 29, -105, 175, -175, 111, -44, 10, -1]
noncomputable def poly9_19_alt_s40 : List ℤ := [0, 1, 0, 5, -15, 21, -20, 16, -4, -16, 9, 44, -104, 149, -218, 316, -359, 287, -155, 54, -11, 1]
noncomputable def poly9_19_alt_s41 : List ℤ := [0, 1, 1, -1, 0, 0, 2, -4, 4, -21, 70, -120, 125, -84, 36, -9, 1]
noncomputable def poly9_19_alt_s42 : List ℤ := [0, 1, 1, 3, -14, 21, -20, 14, 0, -20, 30, -28, 35, -57, 70, -56, 28, -8, 1]
noncomputable def poly9_19_alt_s43 : List ℤ := [0, 1, 4, -10, 11, -9, 5, 5, -15, 16, -21, 50, -91, 105, -77, 35, -9, 1]
noncomputable def poly9_19_alt_s44 : List ℤ := [0, 1, 9, -45, 121, -217, 282, -275, 170, 31, -264, 465, -654, 703, 45, -2362, 5866, -8653, 8902, -6676, 3671, -1451, 392, -65, 5]
noncomputable def poly9_19_alt_s45 : List ℤ := [0, 2, -1, 0, 0, 2, -4, 4, -21, 71, -130, 170, -204, 246, -261, 211, -120, 45, -10, 1]
noncomputable def poly9_19_alt_s46 : List ℤ := [0, 2, -1, 0, 1, -2, 5, -18, 35, -41, 32, 5, -101, 254, -392, 420, -286, -2, 360, -619, 635, -441, 209, -65, 12, -1]
noncomputable def poly9_19_alt_s47 : List ℤ := [0, 2, -1, 0, 1, -2, 6, -25, 56, -77, 75, -37, -73, 241, -326, 195, 107, -464, 847, -1198, 1320, -1088, 651, -274, 77, -13, 1]
noncomputable def poly9_19_alt_s48 : List ℤ := [0, 2, -1, 1, -1, -2, 3, -1, 2, -8, 12, -14, 35, -77, 99, -76, 35, -9, 1]
noncomputable def poly9_19_alt_s49 : List ℤ := [0, 2, 0, -2, 1, 0, 2, -6, 8, -25, 90, -181, 209, -125, -6, 81, -74, 35, -9, 1]
noncomputable def poly9_19_alt_s50 : List ℤ := [0, 2, 0, 2, -17, 35, -41, 34, -14, -20, 49, -49, 27, -8, 1]
noncomputable def poly9_19_alt_s51 : List ℤ := [0, 3, -3, 1, 1, -3, 7, -23, 53, -76, 72, -18, -142, 439, -772, 938, -790, 320, 353, -978, 1254, -1076, 650, -274, 77, -13, 1]
noncomputable def poly9_19_alt_s52 : List ℤ := [0, 3, -3, 1, 1, -3, 8, -31, 81, -133, 151, -103, -72, 398, -693, 647, -172, -535, 1302, -2044, 2518, -2408, 1739, -925, 351, -90, 14, -1]
noncomputable def poly9_19_alt_s53 : List ℤ := [0, 3, -3, 2, -2, -1, 5, -4, 3, -10, 19, -17, 13, -28, 50, -49, 27, -8, 1]
noncomputable def poly9_19_alt_s54 : List ℤ := [0, 4, -6, 4, 0, -4, 10, -30, 76, -129, 147, -81, -160, 665, -1337, 1836, -1812, 1146, 24, -1330, 2232, -2330, 1726, -924, 351, -90, 14, -1]
noncomputable def poly9_19_alt_s55 : List ℤ := [0, 4, -6, 4, 0, -4, 11, -39, 112, -214, 283, -245, -5, 554, -1217, 1466, -903, -327, 1828, -3345, 4562, -4926, 4147, -2664, 1276, -441, 104, -15, 1]
noncomputable def poly9_19_alt_s56 : List ℤ := [0, 4, -6, 5, -4, 1, 6, -9, 7, -13, 28, -27, -6, 43, -48, 27, -8, 1]
noncomputable def poly9_19_alt_s57 : List ℤ := [0, 5, -10, 10, -4, -4, 14, -40, 106, -205, 275, -219, -115, 909, -2128, 3299, -3732, 2994, -1131, -1353, 3562, -4562, 4056, -2650, 1275, -441, 104, -15, 1]
noncomputable def poly9_19_alt_s58 : List ℤ := [0, 5, -10, 10, -4, -4, 15, -50, 151, -326, 496, -519, 204, 643, -1897, 2809, -2453, 612, 2146, -5172, 7907, -9488, 9073, -6811, 3940, -1717, 545, -119, 16, -1]
noncomputable def poly9_19_alt_s59 : List ℤ := [0, 5, -10, 11, -9, 5, 5, -15, 16, -20, 40, -46, -15, 133, -217, 201, -119, 45, -10, 1]
noncomputable def poly9_19_alt_s60 : List ℤ := [0, 6, -15, 21, -20, 14, 0, -20, 31, -36, 59, -77, -5, 232, -476, 544, -404, 200, -64, 12, -1]
noncomputable def poly9_19_alt_s61 : List ℤ := [0, 7, -21, 36, -41, 34, -14, -20, 51, -67, 94, -127, 36, 321, -834, 1146, -1032, 640, -273, 77, -13, 1]
noncomputable def poly9_19_alt_s62 : List ℤ := [0, 8, -28, 57, -77, 75, -48, -6, 71, -118, 160, -212, 127, 369, -1281, 2106, -2262, 1708, -922, 351, -90, 14, -1]
noncomputable def poly9_19_alt_s63 : List ℤ := [0, 9, -36, 85, -134, 152, -123, 42, 77, -189, 277, -363, 303, 326, -1776, 3513, -4452, 4006, -2639, 1274, -441, 104, -15, 1]

noncomputable def poly9_19_alt : ℕ → List ℤ
  | 0 => poly9_19_alt_s0
  | 1 => poly9_19_alt_s1
  | 2 => poly9_19_alt_s2
  | 3 => poly9_19_alt_s3
  | 4 => poly9_19_alt_s4
  | 5 => poly9_19_alt_s5
  | 6 => poly9_19_alt_s6
  | 7 => poly9_19_alt_s7
  | 8 => poly9_19_alt_s8
  | 9 => poly9_19_alt_s9
  | 10 => poly9_19_alt_s10
  | 11 => poly9_19_alt_s11
  | 12 => poly9_19_alt_s12
  | 13 => poly9_19_alt_s13
  | 14 => poly9_19_alt_s14
  | 15 => poly9_19_alt_s15
  | 16 => poly9_19_alt_s16
  | 17 => poly9_19_alt_s17
  | 18 => poly9_19_alt_s18
  | 19 => poly9_19_alt_s19
  | 20 => poly9_19_alt_s20
  | 21 => poly9_19_alt_s21
  | 22 => poly9_19_alt_s22
  | 23 => poly9_19_alt_s23
  | 24 => poly9_19_alt_s24
  | 25 => poly9_19_alt_s25
  | 26 => poly9_19_alt_s26
  | 27 => poly9_19_alt_s27
  | 28 => poly9_19_alt_s28
  | 29 => poly9_19_alt_s29
  | 30 => poly9_19_alt_s30
  | 31 => poly9_19_alt_s31
  | 32 => poly9_19_alt_s32
  | 33 => poly9_19_alt_s33
  | 34 => poly9_19_alt_s34
  | 35 => poly9_19_alt_s35
  | 36 => poly9_19_alt_s36
  | 37 => poly9_19_alt_s37
  | 38 => poly9_19_alt_s38
  | 39 => poly9_19_alt_s39
  | 40 => poly9_19_alt_s40
  | 41 => poly9_19_alt_s41
  | 42 => poly9_19_alt_s42
  | 43 => poly9_19_alt_s43
  | 44 => poly9_19_alt_s44
  | 45 => poly9_19_alt_s45
  | 46 => poly9_19_alt_s46
  | 47 => poly9_19_alt_s47
  | 48 => poly9_19_alt_s48
  | 49 => poly9_19_alt_s49
  | 50 => poly9_19_alt_s50
  | 51 => poly9_19_alt_s51
  | 52 => poly9_19_alt_s52
  | 53 => poly9_19_alt_s53
  | 54 => poly9_19_alt_s54
  | 55 => poly9_19_alt_s55
  | 56 => poly9_19_alt_s56
  | 57 => poly9_19_alt_s57
  | 58 => poly9_19_alt_s58
  | 59 => poly9_19_alt_s59
  | 60 => poly9_19_alt_s60
  | 61 => poly9_19_alt_s61
  | 62 => poly9_19_alt_s62
  | 63 => poly9_19_alt_s63
  | 64 => []
  | 65 => polyD9_19_alt
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit9_19_alt : OrbitCert where
  a := 9
  b := 19
  k := 11
  n := 64
  node := node9_19_alt
  win := winIdx9_19_alt
  lose := loseIdx9_19_alt
  dist := dist9_19_alt
  poly := poly9_19_alt
  polyD := polyD9_19_alt

theorem orbit9_19_alt_graph : orbit9_19_alt.checkGraph = true := by
  decide +kernel

theorem orbit9_19_alt_harmonic_part1 :
    (List.range' 0 20).all orbit9_19_alt.harmonicAt = true := by
  decide +kernel

theorem orbit9_19_alt_harmonic_part2 :
    (List.range' 20 20).all orbit9_19_alt.harmonicAt = true := by
  decide +kernel

theorem orbit9_19_alt_harmonic_part3 :
    (List.range' 40 20).all orbit9_19_alt.harmonicAt = true := by
  decide +kernel

theorem orbit9_19_alt_harmonic_part4 :
    (List.range' 60 4).all orbit9_19_alt.harmonicAt = true := by
  decide +kernel

theorem orbit9_19_alt_harmonic : ∀ i < orbit9_19_alt.n, orbit9_19_alt.harmonicAt i = true := by
  intro i hi
  have hn : orbit9_19_alt.n = 64 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 60) ∨ (60 ≤ i ∧ i < 64)) with h | h | h | h
  · exact range'_all_apply orbit9_19_alt_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit9_19_alt_harmonic_part2 (by omega) (by omega)
  · exact range'_all_apply orbit9_19_alt_harmonic_part3 (by omega) (by omega)
  · exact range'_all_apply orbit9_19_alt_harmonic_part4 (by omega) (by omega)

theorem orbit9_19_alt_excess :
    zpolyEq (orbit9_19_alt.excessPoly 32 57 1)
      (zpolyShift 6 (zpolyMulOneSub2W polyR9_19_alt)) = true := by
  decide +kernel

theorem polyR9_19_alt_bern : bernCert polyR9_19_alt bernR9_19_alt = true := by
  decide +kernel

theorem polyD9_19_alt_bern : bernCert polyD9_19_alt bernD9_19_alt = true := by
  decide +kernel

theorem polyR9_19_alt_quarter : homogQuarter polyR9_19_alt = (15479099777412, 24) := by
  decide +kernel

theorem polyD9_19_alt_quarter : homogQuarter polyD9_19_alt = (274877828212, 19) := by
  decide +kernel

/-! ## The headline -/

theorem fortune_9_19_alt_mem :
    ((19359 : ℝ) / 38912) ∈ Set.Ioo ((9 : ℝ) / 19) (1 - ((9 : ℝ) / 19)) := by
  constructor <;> norm_num

theorem stake_9_19_alt_lt_boldStake :
    ((18431 : ℝ) / 38912) < boldStake ((9 : ℝ) / 19) ((19359 : ℝ) / 38912) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_9_19_alt :
    IsValidStake ((9 : ℝ) / 19) ((19359 : ℝ) / 38912) ((18431 : ℝ) / 38912) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR9_19_alt_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR9_19_alt w :=
  zpolyEval_pos_of_bernCert polyR9_19_alt_bern hw

lemma polyD9_19_alt_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD9_19_alt w :=
  zpolyEval_pos_of_bernCert polyD9_19_alt_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 9/19` at
`(19359/38912, 18431/38912)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_9_19_alt_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 19) w Q) :
    bellmanExcess w Q ((19359 : ℝ) / 38912) ((18431 : ℝ) / 38912) =
      w ^ 6 * (1 - 2 * w) * zpolyEval polyR9_19_alt w / zpolyEval polyD9_19_alt w :=
  orbit9_19_alt.excess_eq orbit9_19_alt_graph orbit9_19_alt_harmonic
    (ix := 32) (ip := 57) (im := 1) (by decide) (by decide) (by decide)
    orbit9_19_alt_excess
    (by rw [show orbit9_19_alt.a = 9 from rfl, show orbit9_19_alt.b = 19 from rfl]; norm_num)
    (by rw [show orbit9_19_alt.node 32 = 19359 from rfl, show orbit9_19_alt.M = 38912 from rfl]; norm_num)
    (by rw [show orbit9_19_alt.node 57 = 37790 from rfl, show orbit9_19_alt.M = 38912 from rfl]; norm_num)
    (by rw [show orbit9_19_alt.node 1 = 928 from rfl, show orbit9_19_alt.M = 38912 from rfl]; norm_num)
    hw (polyD9_19_alt_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_9_19_alt_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((9 : ℝ) / 19) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((19359 : ℝ) / 38912) ((18431 : ℝ) / 38912) =
      3869774944353 / 576460587190452224 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_9_19_alt_eq_rat hw hQ, zpolyEval_quarter polyR9_19_alt_quarter,
    zpolyEval_quarter polyD9_19_alt_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `18431/38912` strictly beats bold play at `19359/38912`. -/
theorem bellmanExcess_9_19_alt_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((9 : ℝ) / 19) w Q) :
    0 < bellmanExcess w Q ((19359 : ℝ) / 38912) ((18431 : ℝ) / 38912) := by
  rw [bellmanExcess_9_19_alt_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR9_19_alt_pos hw
  have hD_pos := polyD9_19_alt_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (9/19) w` has strictly positive
one-step Bellman excess at `(19359/38912, 18431/38912)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_9_19_alt_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((9 : ℝ) / 19) w) ((19359 : ℝ) / 38912) ((18431 : ℝ) / 38912) :=
  bellmanExcess_9_19_alt_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))

end CappedRedBlack.AltWitnessCaps

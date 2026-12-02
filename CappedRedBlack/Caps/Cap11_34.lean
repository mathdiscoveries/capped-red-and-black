module

public import CappedRedBlack.CapCert

import Mathlib.Tactic


/-!
# Obstructed cap `L = 11/34`: sub-bold witness for every `w ∈ (0, 1/2)`

The fortune `x = 13/34` and stake `s = 5/17` (bold stake `11/34`) give a
strictly positive one-step Bellman excess of the bold value for every `w ∈ (0, 1/2)`.

The closed bold-play orbit of `{x, x + s, x - s}` has 29 states `node i / 34`
(`34 = 2^0 · 34`). Each state's bold value is `poly i / D` with `D` of degree
22; the excess numerator is `w^4 (1 - 2w) R(w)` with `R` of degree 16. Both `R` and
`D` have strictly positive homogeneous Bernstein coefficients on `[0, 1/2]`. Every
identity is checked by kernel evaluation (`decide +kernel`); the bridge to the bold
value is the cap-independent `OrbitCert.excess_eq`.
-/

@[expose] public section

namespace CappedRedBlack.Caps

/-! ## Orbit data -/

noncomputable def node11_34 : ℕ → ℕ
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
  | 14 => 16
  | 15 => 18
  | 16 => 20
  | 17 => 22
  | 18 => 23
  | 19 => 24
  | 20 => 25
  | 21 => 26
  | 22 => 27
  | 23 => 28
  | 24 => 29
  | 25 => 30
  | 26 => 31
  | 27 => 32
  | 28 => 33
  | 29 => 0
  | 30 => 34
  | _ => 0

noncomputable def winIdx11_34 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 13
  | 7 => 14
  | 8 => 15
  | 9 => 16
  | 10 => 17
  | 11 => 18
  | 12 => 19
  | 13 => 20
  | 14 => 22
  | 15 => 24
  | 16 => 26
  | 17 => 28
  | 18 => 30
  | 19 => 30
  | 20 => 30
  | 21 => 30
  | 22 => 30
  | 23 => 30
  | 24 => 30
  | 25 => 30
  | 26 => 30
  | 27 => 30
  | 28 => 30
  | _ => 29

noncomputable def loseIdx11_34 : ℕ → ℕ
  | 0 => 29
  | 1 => 29
  | 2 => 29
  | 3 => 29
  | 4 => 29
  | 5 => 29
  | 6 => 29
  | 7 => 29
  | 8 => 29
  | 9 => 29
  | 10 => 29
  | 11 => 0
  | 12 => 1
  | 13 => 2
  | 14 => 4
  | 15 => 6
  | 16 => 8
  | 17 => 10
  | 18 => 11
  | 19 => 13
  | 20 => 14
  | 21 => 15
  | 22 => 16
  | 23 => 17
  | 24 => 19
  | 25 => 21
  | 26 => 23
  | 27 => 25
  | 28 => 27
  | _ => 29

noncomputable def dist11_34 : ℕ → ℕ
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
  | _ => 0

/-- Common denominator `D` (degree 22) of every orbit value. -/
noncomputable def polyD11_34 : List ℤ := [.ofNat 1, .negSucc 1, .ofNat 3, .negSucc 1, .negSucc 0, .ofNat 9, .negSucc 7, .negSucc 43, .ofNat 177, .negSucc 324, .ofNat 338, .negSucc 130, .negSucc 209, .ofNat 493, .negSucc 554, .ofNat 358, .negSucc 31, .negSucc 203, .ofNat 238, .negSucc 144, .ofNat 53, .negSucc 10, .ofNat 1]

/-- Stripped excess numerator core `R` (degree 16). -/
noncomputable def polyR11_34 : List ℤ := [.ofNat 1, .negSucc 2, .negSucc 0, .ofNat 12, .negSucc 14, .ofNat 5, .ofNat 15, .negSucc 73, .ofNat 185, .negSucc 241, .ofNat 121, .ofNat 101, .negSucc 219, .ofNat 176, .negSucc 77, .ofNat 19, .negSucc 1]

noncomputable def bernR11_34 : List ℕ := [396, 24790, 361416, 2698944, 12755488, 41989408, 101409600, 185151232, 259852544, 282369024, 237392896, 153053184, 74272768, 26247168, 6373376, 950272, 65536]

noncomputable def bernD11_34 : List ℕ := [2337687, 51429114, 541649020, 3632904440, 17412610656, 63437617536, 182414151936, 424318587648, 811823963904, 1291897864704, 1722330869760, 1931364116480, 1823883509760, 1448393105408, 963152855040, 532357447680, 241804115968, 88753176576, 25680412672, 5640290304, 883949568, 88080384, 4194304]

/-- Value numerator of each orbit state over `D`. -/

noncomputable def poly11_34_s0 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 22, .ofNat 9, .negSucc 43, .negSucc 9, .ofNat 170, .negSucc 293, .ofNat 222, .ofNat 15, .negSucc 213, .ofNat 239, .negSucc 144, .ofNat 53, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s1 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 22, .ofNat 9, .negSucc 43, .negSucc 9, .ofNat 170, .negSucc 293, .ofNat 222, .ofNat 15, .negSucc 213, .ofNat 239, .negSucc 144, .ofNat 53, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s2 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 7, .ofNat 4, .negSucc 67, .ofNat 144, .negSucc 125, .ofNat 15, .ofNat 44, .negSucc 0, .negSucc 15, .negSucc 53, .ofNat 113, .negSucc 93, .ofNat 42, .negSucc 9, .ofNat 1]
noncomputable def poly11_34_s3 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 22, .ofNat 9, .negSucc 43, .negSucc 9, .ofNat 170, .negSucc 293, .ofNat 222, .ofNat 15, .negSucc 213, .ofNat 239, .negSucc 144, .ofNat 53, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s4 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 12, .ofNat 24, .negSucc 12, .negSucc 11, .ofNat 21, .negSucc 18, .ofNat 52, .negSucc 134, .ofNat 198, .negSucc 138, .negSucc 55, .ofNat 271, .negSucc 360, .ofNat 292, .negSucc 155, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s5 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 7, .ofNat 4, .negSucc 67, .ofNat 144, .negSucc 125, .ofNat 15, .ofNat 44, .negSucc 0, .negSucc 15, .negSucc 53, .ofNat 113, .negSucc 93, .ofNat 42, .negSucc 9, .ofNat 1]
noncomputable def poly11_34_s6 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .ofNat 0, .negSucc 19, .ofNat 47, .negSucc 21, .negSucc 88, .ofNat 208, .negSucc 216, .ofNat 86, .ofNat 115, .negSucc 275, .ofNat 293, .negSucc 146, .negSucc 40, .ofNat 128, .negSucc 100, .ofNat 43, .negSucc 9, .ofNat 1]
noncomputable def poly11_34_s7 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 22, .ofNat 9, .negSucc 43, .negSucc 9, .ofNat 170, .negSucc 293, .ofNat 222, .ofNat 15, .negSucc 213, .ofNat 239, .negSucc 144, .ofNat 53, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s8 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 3, .ofNat 3, .negSucc 9, .negSucc 17, .ofNat 129, .negSucc 284, .ofNat 333, .negSucc 165, .negSucc 145, .ofNat 431, .negSucc 533, .ofNat 385, .negSucc 73, .negSucc 177, .ofNat 230, .negSucc 143, .ofNat 53, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s9 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 12, .ofNat 24, .negSucc 12, .negSucc 11, .ofNat 21, .negSucc 18, .ofNat 52, .negSucc 134, .ofNat 198, .negSucc 138, .negSucc 55, .ofNat 271, .negSucc 360, .ofNat 292, .negSucc 155, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s10 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 5, .ofNat 5, .negSucc 12, .ofNat 23, .negSucc 26, .negSucc 8, .ofNat 83, .negSucc 128, .ofNat 100, .negSucc 14, .negSucc 89, .ofNat 158, .negSucc 113, .negSucc 15, .ofNat 104, .negSucc 92, .ofNat 42, .negSucc 9, .ofNat 1]
noncomputable def poly11_34_s11 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .negSucc 0, .ofNat 7, .ofNat 4, .negSucc 67, .ofNat 144, .negSucc 125, .ofNat 15, .ofNat 44, .negSucc 0, .negSucc 15, .negSucc 53, .ofNat 113, .negSucc 93, .ofNat 42, .negSucc 9, .ofNat 1]
noncomputable def poly11_34_s12 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 3, .negSucc 4, .negSucc 6, .ofNat 38, .negSucc 73, .ofNat 97, .negSucc 80, .negSucc 52, .ofNat 352, .negSucc 644, .ofNat 618, .negSucc 192, .negSucc 310, .ofNat 527, .negSucc 418, .ofNat 207, .negSucc 64, .ofNat 12, .negSucc 0]
noncomputable def poly11_34_s13 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .negSucc 0, .ofNat 3, .ofNat 0, .negSucc 19, .ofNat 47, .negSucc 21, .negSucc 88, .ofNat 208, .negSucc 216, .ofNat 86, .ofNat 115, .negSucc 275, .ofNat 293, .negSucc 146, .negSucc 40, .ofNat 128, .negSucc 100, .ofNat 43, .negSucc 9, .ofNat 1]
noncomputable def poly11_34_s14 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 4, .negSucc 16, .ofNat 22, .ofNat 9, .negSucc 43, .negSucc 9, .ofNat 170, .negSucc 293, .ofNat 222, .ofNat 15, .negSucc 213, .ofNat 239, .negSucc 144, .ofNat 53, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s15 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .negSucc 2, .ofNat 3, .ofNat 3, .negSucc 9, .negSucc 17, .ofNat 129, .negSucc 284, .ofNat 333, .negSucc 165, .negSucc 145, .ofNat 431, .negSucc 533, .ofNat 385, .negSucc 73, .negSucc 177, .ofNat 230, .negSucc 143, .ofNat 53, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s16 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 2, .ofNat 1, .negSucc 12, .ofNat 24, .negSucc 12, .negSucc 11, .ofNat 21, .negSucc 18, .ofNat 52, .negSucc 134, .ofNat 198, .negSucc 138, .negSucc 55, .ofNat 271, .negSucc 360, .ofNat 292, .negSucc 155, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s17 : List ℤ := [.ofNat 0, .ofNat 0, .ofNat 4, .negSucc 7, .ofNat 5, .ofNat 5, .negSucc 12, .ofNat 23, .negSucc 26, .negSucc 8, .ofNat 83, .negSucc 128, .ofNat 100, .negSucc 14, .negSucc 89, .ofNat 158, .negSucc 113, .negSucc 15, .ofNat 104, .negSucc 92, .ofNat 42, .negSucc 9, .ofNat 1]
noncomputable def poly11_34_s18 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 8, .ofNat 0, .negSucc 46, .ofNat 105, .negSucc 112, .ofNat 68, .ofNat 10, .negSucc 180, .ofNat 448, .negSucc 569, .ofNat 320, .ofNat 135, .negSucc 410, .ofNat 374, .negSucc 196, .ofNat 64, .negSucc 11, .ofNat 1]
noncomputable def poly11_34_s19 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 1, .ofNat 2, .negSucc 3, .negSucc 10, .ofNat 59, .negSucc 112, .ofNat 110, .negSucc 27, .negSucc 86, .ofNat 172, .negSucc 180, .ofNat 102, .ofNat 14, .negSucc 81, .ofNat 74, .negSucc 34, .ofNat 9, .negSucc 0]
noncomputable def poly11_34_s20 : List ℤ := [.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 2, .ofNat 2, .negSucc 21, .ofNat 48, .negSucc 20, .negSucc 96, .ofNat 211, .negSucc 144, .negSucc 125, .ofNat 385, .negSucc 416, .ofNat 264, .negSucc 101, .negSucc 25, .ofNat 166, .negSucc 267, .ofNat 250, .negSucc 145, .ofNat 53, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s21 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .negSucc 1, .ofNat 4, .negSucc 0, .negSucc 3, .negSucc 15, .ofNat 103, .negSucc 236, .ofNat 293, .negSucc 160, .negSucc 110, .ofNat 367, .negSucc 471, .ofNat 364, .negSucc 100, .negSucc 135, .ofNat 204, .negSucc 135, .ofNat 52, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s22 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 0, .ofNat 2, .negSucc 15, .ofNat 36, .negSucc 27, .negSucc 6, .negSucc 10, .ofNat 137, .negSucc 253, .ofNat 151, .ofNat 202, .negSucc 546, .ofNat 576, .negSucc 227, .negSucc 273, .ofNat 621, .negSucc 651, .ofNat 448, .negSucc 209, .ofNat 65, .negSucc 11, .ofNat 1]
noncomputable def poly11_34_s23 : List ℤ := [.ofNat 0, .ofNat 1, .ofNat 2, .negSucc 8, .ofNat 11, .negSucc 0, .negSucc 8, .ofNat 28, .negSucc 93, .ofNat 195, .negSucc 232, .ofNat 126, .ofNat 98, .negSucc 324, .ofNat 418, .negSucc 306, .ofNat 86, .ofNat 66, .negSucc 83, .ofNat 41, .negSucc 9, .ofNat 1]
noncomputable def poly11_34_s24 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 3, .ofNat 5, .negSucc 0, .negSucc 6, .ofNat 2, .ofNat 62, .negSucc 215, .ofNat 400, .negSucc 462, .ofNat 279, .ofNat 128, .negSucc 562, .ofNat 776, .negSucc 642, .ofNat 262, .ofNat 124, .negSucc 312, .ofNat 282, .negSucc 154, .ofNat 54, .negSucc 10, .ofNat 1]
noncomputable def poly11_34_s25 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 2, .ofNat 1, .ofNat 4, .negSucc 5, .ofNat 6, .negSucc 19, .ofNat 75, .negSucc 162, .ofNat 205, .negSucc 115, .negSucc 80, .ofNat 268, .negSucc 345, .ofNat 281, .negSucc 106, .negSucc 66, .ofNat 136, .negSucc 101, .ofNat 43, .negSucc 9, .ofNat 1]
noncomputable def poly11_34_s26 : List ℤ := [.ofNat 0, .ofNat 2, .negSucc 0, .negSucc 7, .ofNat 18, .negSucc 12, .ofNat 1, .ofNat 29, .negSucc 165, .ofNat 466, .negSucc 752, .ofNat 697, .negSucc 158, .negSucc 632, .ofNat 1236, .negSucc 1279, .ofNat 751, .negSucc 51, .negSucc 353, .ofNat 363, .negSucc 195, .ofNat 64, .negSucc 11, .ofNat 1]
noncomputable def poly11_34_s27 : List ℤ := [.ofNat 0, .ofNat 3, .negSucc 6, .ofNat 7, .ofNat 1, .negSucc 10, .ofNat 21, .negSucc 33, .ofNat 51, .negSucc 60, .ofNat 43, .ofNat 17, .negSucc 95, .ofNat 139, .negSucc 120, .ofNat 72, .negSucc 29, .ofNat 8, .negSucc 0]
noncomputable def poly11_34_s28 : List ℤ := [.ofNat 0, .ofNat 4, .negSucc 11, .ofNat 17, .negSucc 7, .negSucc 12, .ofNat 41, .negSucc 62, .ofNat 41, .ofNat 65, .negSucc 220, .ofNat 312, .negSucc 243, .ofNat 25, .ofNat 233, .negSucc 361, .ofNat 256, .ofNat 6, .negSucc 212, .ofNat 239, .negSucc 144, .ofNat 53, .negSucc 10, .ofNat 1]

noncomputable def poly11_34 : ℕ → List ℤ
  | 0 => poly11_34_s0
  | 1 => poly11_34_s1
  | 2 => poly11_34_s2
  | 3 => poly11_34_s3
  | 4 => poly11_34_s4
  | 5 => poly11_34_s5
  | 6 => poly11_34_s6
  | 7 => poly11_34_s7
  | 8 => poly11_34_s8
  | 9 => poly11_34_s9
  | 10 => poly11_34_s10
  | 11 => poly11_34_s11
  | 12 => poly11_34_s12
  | 13 => poly11_34_s13
  | 14 => poly11_34_s14
  | 15 => poly11_34_s15
  | 16 => poly11_34_s16
  | 17 => poly11_34_s17
  | 18 => poly11_34_s18
  | 19 => poly11_34_s19
  | 20 => poly11_34_s20
  | 21 => poly11_34_s21
  | 22 => poly11_34_s22
  | 23 => poly11_34_s23
  | 24 => poly11_34_s24
  | 25 => poly11_34_s25
  | 26 => poly11_34_s26
  | 27 => poly11_34_s27
  | 28 => poly11_34_s28
  | 29 => []
  | 30 => polyD11_34
  | _ => []

/-! ## Kernel checks -/

noncomputable def orbit11_34 : OrbitCert where
  a := 11
  b := 34
  k := 0
  n := 29
  node := node11_34
  win := winIdx11_34
  lose := loseIdx11_34
  dist := dist11_34
  poly := poly11_34
  polyD := polyD11_34

theorem orbit11_34_graph : orbit11_34.checkGraph = true := by
  decide +kernel

theorem orbit11_34_harmonic_part1 :
    (List.range' 0 20).all orbit11_34.harmonicAt = true := by
  decide +kernel

theorem orbit11_34_harmonic_part2 :
    (List.range' 20 9).all orbit11_34.harmonicAt = true := by
  decide +kernel

theorem orbit11_34_harmonic : ∀ i < orbit11_34.n, orbit11_34.harmonicAt i = true := by
  intro i hi
  have hn : orbit11_34.n = 29 := rfl
  rw [hn] at hi
  rcases (by omega : (0 ≤ i ∧ i < 20) ∨ (20 ≤ i ∧ i < 29)) with h | h
  · exact range'_all_apply orbit11_34_harmonic_part1 (by omega) (by omega)
  · exact range'_all_apply orbit11_34_harmonic_part2 (by omega) (by omega)

theorem orbit11_34_excess :
    zpolyEq (orbit11_34.excessPoly 12 18 2)
      (zpolyShift 4 (zpolyMulOneSub2W polyR11_34)) = true := by
  decide +kernel

theorem polyR11_34_bern : bernCert polyR11_34 bernR11_34 = true := by
  decide +kernel

theorem polyD11_34_bern : bernCert polyD11_34 bernD11_34 = true := by
  decide +kernel

theorem polyR11_34_quarter : homogQuarter polyR11_34 = (5539872168, 17) := by
  decide +kernel

theorem polyD11_34_quarter : homogQuarter polyD11_34 = (46319476962196, 23) := by
  decide +kernel

/-! ## The headline -/

/-- `A_{11/34} ⊆ S_{11/34}`: the cap is obstructed. -/
theorem coarseGrid_subset_11_34 :
    CoarseGrid 34 ⊆ ReachableOneSubL ((11 : ℝ) / 34) := by
  have hmem : (11, 34) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    decide
  exact (nonSchweinsberg50_obstruction (11, 34) hmem).1

/-- Schweinsberg's reachability criterion fails identically for `L = 11/34`. -/
theorem no_schweinsberg_11_34 :
    ∀ f : ℝ, ¬ IsSchweinsbergWitness ((11 : ℝ) / 34) f :=
  no_schweinsberg_witness_of_coarseGrid_subset (a := 11) (b := 34)
    (by omega) (by omega) coarseGrid_subset_11_34

theorem fortune_11_34_mem :
    ((13 : ℝ) / 34) ∈ Set.Ioo ((11 : ℝ) / 34) (1 - ((11 : ℝ) / 34)) := by
  constructor <;> norm_num

theorem stake_11_34_lt_boldStake :
    ((5 : ℝ) / 17) < boldStake ((11 : ℝ) / 34) ((13 : ℝ) / 34) := by
  unfold boldStake
  simp only [lt_min_iff]
  norm_num

theorem isValidStake_11_34 :
    IsValidStake ((11 : ℝ) / 34) ((13 : ℝ) / 34) ((5 : ℝ) / 17) := by
  unfold IsValidStake
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma polyR11_34_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyR11_34 w :=
  zpolyEval_pos_of_bernCert polyR11_34_bern hw

lemma polyD11_34_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < zpolyEval polyD11_34 w :=
  zpolyEval_pos_of_bernCert polyD11_34_bern hw

/-- Exact rational formula for the one-step Bellman excess of `L = 11/34` at
`(13/34, 5/17)`, for every `w ∈ (0, 1/2)` and every bold-harmonic `Q`. -/
theorem bellmanExcess_11_34_eq_rat {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 34) w Q) :
    bellmanExcess w Q ((13 : ℝ) / 34) ((5 : ℝ) / 17) =
      w ^ 4 * (1 - 2 * w) * zpolyEval polyR11_34 w / zpolyEval polyD11_34 w :=
  orbit11_34.excess_eq orbit11_34_graph orbit11_34_harmonic
    (ix := 12) (ip := 18) (im := 2) (by decide) (by decide) (by decide)
    orbit11_34_excess
    (by rw [show orbit11_34.a = 11 from rfl, show orbit11_34.b = 34 from rfl]; norm_num)
    (by rw [show orbit11_34.node 12 = 13 from rfl, show orbit11_34.M = 34 from rfl]; norm_num)
    (by rw [show orbit11_34.node 18 = 23 from rfl, show orbit11_34.M = 34 from rfl]; norm_num)
    (by rw [show orbit11_34.node 2 = 3 from rfl, show orbit11_34.M = 34 from rfl]; norm_num)
    hw (polyD11_34_pos hw) hQ

/-- Exact Bellman excess at `w = 1/4`. -/
theorem bellmanExcess_11_34_at_quarter {Q : ℝ → ℝ}
    (hQ : IsBoldHarmonic ((11 : ℝ) / 34) (1 / 4) Q) :
    bellmanExcess (1 / 4) Q ((13 : ℝ) / 34) ((5 : ℝ) / 17) =
      11079744336 / 11579869240549 := by
  have hw : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [bellmanExcess_11_34_eq_rat hw hQ, zpolyEval_quarter polyR11_34_quarter,
    zpolyEval_quarter polyD11_34_quarter]
  norm_num

/-- Strict positivity of the one-step Bellman excess for every `w ∈ (0, 1/2)` and every
bold-harmonic `Q`: the sub-bold stake `5/17` strictly beats bold play at `13/34`. -/
theorem bellmanExcess_11_34_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {Q : ℝ → ℝ} (hQ : IsBoldHarmonic ((11 : ℝ) / 34) w Q) :
    0 < bellmanExcess w Q ((13 : ℝ) / 34) ((5 : ℝ) / 17) := by
  rw [bellmanExcess_11_34_eq_rat hw hQ]
  have hw_pos : 0 < w := hw.1
  have hlin_pos : 0 < 1 - 2 * w := by linarith [hw.2]
  have hR_pos := polyR11_34_pos hw
  have hD_pos := polyD11_34_pos hw
  positivity

/-- Concrete witness instantiation: `boldValue (11/34) w` has strictly positive
one-step Bellman excess at `(13/34, 5/17)` for every `w ∈ (0, 1/2)`. -/
theorem boldValue_11_34_bellmanExcess_pos {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < bellmanExcess w (boldValue ((11 : ℝ) / 34) w) ((13 : ℝ) / 34) ((5 : ℝ) / 17) :=
  bellmanExcess_11_34_pos hw
    (isBoldHarmonic_boldValue _ (le_of_lt hw.1) (by linarith [hw.2]))


/-- Bundled dyadic sub-bold witness for `L = 11/34` (used in `Sturm50`). -/
theorem witness_11_34 :
    ∃ x s : ℝ, x ∈ DyadicOver 34 ∧ s ∈ DyadicOver 34 ∧
      0 < s ∧ s < boldStake ((11 : ℝ) / 34) x ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 34) w) x s :=
  ⟨((13 : ℝ) / 34), ((5 : ℝ) / 17),
    ⟨0, 13, by push_cast; norm_num⟩,
    ⟨0, 10, by push_cast; norm_num⟩,
    by norm_num, stake_11_34_lt_boldStake, fun _ hw => boldValue_11_34_bellmanExcess_pos hw⟩

/-- Bundled valid-stake witness for `L = 11/34` (used in `Sturm50`). -/
theorem valid_witness_11_34 :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ s : ℝ,
      IsValidStake ((11 : ℝ) / 34) x s ∧
      ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
        0 < bellmanExcess w (boldValue ((11 : ℝ) / 34) w) x s :=
  ⟨((13 : ℝ) / 34), ⟨by norm_num, by norm_num⟩, ((5 : ℝ) / 17), isValidStake_11_34,
    fun _ hw => boldValue_11_34_bellmanExcess_pos hw⟩

end CappedRedBlack.Caps

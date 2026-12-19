module

public import CappedRedBlack.Sturm50
public import CappedRedBlack.AltWitnessCaps

import Mathlib.Tactic

/-!
# The `prop:sturm50` Witness Table

`sturmWitness50` lists the explicit dyadic-over-`b` witness `(x, s)` of each of the `123` obstructed caps
`a/b` (`b ≤ 50`) outside `thm:cassini-two`, `thm:cassini-four` and `prop:18-37`. This module
proves that the table has `123` rows, covers every such cap, and that every row is certified:
`x, s ∈ 𝒟_b`, `0 < s < s_bold(x)` and `Δ_{L, w}(x, s) > 0` for every `w ∈ (0, 1/2)`.

The positivity certificates are the `Caps/Cap*.lean` theorems, except `5/11` and `9/19`, whose
table witnesses are certified in `AltWitnessCaps.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace CappedRedBlack

/-- The explicit dyadic-over-`b` witnesses `(a, b, x, s)` of `prop:sturm50` for the `123` obstructed caps
`a/b` (`b ≤ 50`) outside `thm:cassini-two`, `thm:cassini-four` and `prop:18-37`, listed by `b`
then `a` as in the reported computation (`NON_SCHW_B50_WITNESSES` of `crb_exact.py`). For `5/11`
and `9/19` this table uses `x = 22199/45056` and `x = 19359/38912`, not the CCHY (2008) Table 1
fortunes `22431/45056` and `19503/38912`. -/
def sturmWitness50 : List (ℕ × ℕ × ℚ × ℚ) :=
  [((2, 5, 303/640, 51/128) : ℕ × ℕ × ℚ × ℚ), ((4, 11, 1/2, 15/44) : ℕ × ℕ × ℚ × ℚ), ((5, 11, 22199/45056, 20479/45056) : ℕ × ℕ × ℚ × ℚ),
   ((5, 13, 223/416, 159/416) : ℕ × ℕ × ℚ × ℚ), ((6, 13, 26295/53248, 24575/53248) : ℕ × ℕ × ℚ × ℚ), ((4, 15, 29/60, 1/4) : ℕ × ℕ × ℚ × ℚ),
   ((5, 16, 35/64, 19/64) : ℕ × ℕ × ℚ × ℚ), ((6, 17, 1/2, 23/68) : ℕ × ℕ × ℚ × ℚ), ((5, 18, 17/36, 1/4) : ℕ × ℕ × ℚ × ℚ),
   ((4, 19, 29/76, 15/76) : ℕ × ℕ × ℚ × ℚ), ((6, 19, 8/19, 5/19) : ℕ × ℕ × ℚ × ℚ), ((8, 19, 597/1216, 511/1216) : ℕ × ℕ × ℚ × ℚ),
   ((9, 19, 19359/38912, 18431/38912) : ℕ × ℕ × ℚ × ℚ), ((5, 21, 9/28, 17/84) : ℕ × ℕ × ℚ × ℚ), ((4, 23, 29/92, 15/92) : ℕ × ℕ × ℚ × ℚ),
   ((5, 23, 33/92, 19/92) : ℕ × ℕ × ℚ × ℚ), ((6, 23, 17/46, 11/46) : ℕ × ℕ × ℚ × ℚ), ((8, 23, 1/2, 15/46) : ℕ × ℕ × ℚ × ℚ),
   ((9, 23, 99/184, 71/184) : ℕ × ℕ × ℚ × ℚ), ((10, 23, 1383/2944, 1279/2944) : ℕ × ℕ × ℚ × ℚ), ((6, 25, 8/25, 1/5) : ℕ × ℕ × ℚ × ℚ),
   ((8, 25, 19/50, 3/10) : ℕ × ℕ × ℚ × ℚ), ((9, 25, 1/2, 17/50) : ℕ × ℕ × ℚ × ℚ), ((5, 26, 27/104, 17/104) : ℕ × ℕ × ℚ × ℚ),
   ((4, 27, 29/108, 5/36) : ℕ × ℕ × ℚ × ℚ), ((8, 27, 23/54, 5/18) : ℕ × ℕ × ℚ × ℚ), ((5, 28, 67/224, 37/224) : ℕ × ℕ × ℚ × ℚ),
   ((9, 28, 3/8, 17/56) : ℕ × ℕ × ℚ × ℚ), ((6, 29, 17/58, 11/58) : ℕ × ℕ × ℚ × ℚ), ((8, 29, 27/58, 15/58) : ℕ × ℕ × ℚ × ℚ),
   ((10, 29, 1/2, 19/58) : ℕ × ℕ × ℚ × ℚ), ((11, 29, 247/464, 175/464) : ℕ × ℕ × ℚ × ℚ), ((13, 29, 1843/3712, 1663/3712) : ℕ × ℕ × ℚ × ℚ),
   ((14, 29, 29105/59392, 28671/59392) : ℕ × ℕ × ℚ × ℚ), ((4, 31, 29/124, 15/124) : ℕ × ℕ × ℚ × ℚ), ((5, 31, 27/124, 17/124) : ℕ × ℕ × ℚ × ℚ),
   ((6, 31, 8/31, 5/31) : ℕ × ℕ × ℚ × ℚ), ((8, 31, 23/62, 15/62) : ℕ × ℕ × ℚ × ℚ), ((10, 31, 17/31, 9/31) : ℕ × ℕ × ℚ × ℚ),
   ((11, 31, 1/2, 21/62) : ℕ × ℕ × ℚ × ℚ), ((9, 32, 15/32, 1/4) : ℕ × ℕ × ℚ × ℚ), ((5, 33, 67/264, 37/264) : ℕ × ℕ × ℚ × ℚ),
   ((8, 33, 19/66, 5/22) : ℕ × ℕ × ℚ × ℚ), ((10, 33, 14/33, 3/11) : ℕ × ℕ × ℚ × ℚ), ((9, 34, 33/68, 1/4) : ℕ × ℕ × ℚ × ℚ),
   ((11, 34, 13/34, 5/17) : ℕ × ℕ × ℚ × ℚ), ((4, 35, 29/140, 3/28) : ℕ × ℕ × ℚ × ℚ), ((6, 35, 17/70, 11/70) : ℕ × ℕ × ℚ × ℚ),
   ((8, 35, 23/70, 3/14) : ℕ × ℕ × ℚ × ℚ), ((12, 35, 1/2, 23/70) : ℕ × ℕ × ℚ × ℚ), ((13, 35, 1/2, 12/35) : ℕ × ℕ × ℚ × ℚ),
   ((5, 36, 3/16, 17/144) : ℕ × ℕ × ℚ × ℚ), ((11, 36, 5/12, 5/18) : ℕ × ℕ × ℚ × ℚ), ((6, 37, 8/37, 5/37) : ℕ × ℕ × ℚ × ℚ),
   ((8, 37, 27/74, 15/74) : ℕ × ℕ × ℚ × ℚ), ((9, 37, 21/74, 17/74) : ℕ × ℕ × ℚ × ℚ), ((10, 37, 18/37, 9/37) : ℕ × ℕ × ℚ × ℚ),
   ((12, 37, 14/37, 11/37) : ℕ × ℕ × ℚ × ℚ), ((13, 37, 1/2, 25/74) : ℕ × ℕ × ℚ × ℚ), ((14, 37, 315/592, 223/592) : ℕ × ℕ × ℚ × ℚ),
   ((15, 37, 327/592, 239/592) : ℕ × ℕ × ℚ × ℚ), ((16, 37, 1139/2368, 1023/2368) : ℕ × ℕ × ℚ × ℚ), ((17, 37, 4613/9472, 4351/9472) : ℕ × ℕ × ℚ × ℚ),
   ((5, 38, 67/304, 37/304) : ℕ × ℕ × ℚ × ℚ), ((11, 38, 35/76, 1/4) : ℕ × ℕ × ℚ × ℚ), ((4, 39, 29/156, 5/52) : ℕ × ℕ × ℚ × ℚ),
   ((8, 39, 23/78, 5/26) : ℕ × ℕ × ℚ × ℚ), ((10, 39, 29/78, 19/78) : ℕ × ℕ × ℚ × ℚ), ((11, 40, 19/40, 1/4) : ℕ × ℕ × ℚ × ℚ),
   ((13, 40, 3/8, 3/10) : ℕ × ℕ × ℚ × ℚ), ((5, 41, 27/164, 17/164) : ℕ × ℕ × ℚ × ℚ), ((6, 41, 17/82, 11/82) : ℕ × ℕ × ℚ × ℚ),
   ((8, 41, 19/82, 15/82) : ℕ × ℕ × ℚ × ℚ), ((9, 41, 15/41, 8/41) : ℕ × ℕ × ℚ × ℚ), ((10, 41, 13/41, 8/41) : ℕ × ℕ × ℚ × ℚ),
   ((14, 41, 1/2, 27/82) : ℕ × ℕ × ℚ × ℚ), ((16, 41, 177/328, 127/328) : ℕ × ℕ × ℚ × ℚ), ((17, 41, 639/1312, 543/1312) : ℕ × ℕ × ℚ × ℚ),
   ((18, 41, 1335/2624, 1151/2624) : ℕ × ℕ × ℚ × ℚ), ((11, 42, 31/84, 1/4) : ℕ × ℕ × ℚ × ℚ), ((13, 42, 5/12, 23/84) : ℕ × ℕ × ℚ × ℚ),
   ((4, 43, 29/172, 15/172) : ℕ × ℕ × ℚ × ℚ), ((5, 43, 67/344, 37/344) : ℕ × ℕ × ℚ × ℚ), ((6, 43, 8/43, 5/43) : ℕ × ℕ × ℚ × ℚ),
   ((8, 43, 23/86, 15/86) : ℕ × ℕ × ℚ × ℚ), ((9, 43, 33/86, 17/86) : ℕ × ℕ × ℚ × ℚ), ((10, 43, 14/43, 9/43) : ℕ × ℕ × ℚ × ℚ),
   ((12, 43, 20/43, 11/43) : ℕ × ℕ × ℚ × ℚ), ((14, 43, 18/43, 11/43) : ℕ × ℕ × ℚ × ℚ), ((16, 43, 1/2, 63/172) : ℕ × ℕ × ℚ × ℚ),
   ((17, 43, 161/344, 135/344) : ℕ × ℕ × ℚ × ℚ), ((13, 44, 37/88, 25/88) : ℕ × ℕ × ℚ × ℚ), ((8, 45, 3/10, 1/6) : ℕ × ℕ × ℚ × ℚ),
   ((11, 45, 37/90, 2/9) : ℕ × ℕ × ℚ × ℚ), ((5, 46, 27/184, 17/184) : ℕ × ℕ × ℚ × ℚ), ((9, 46, 13/46, 17/92) : ℕ × ℕ × ℚ × ℚ),
   ((13, 46, 21/46, 6/23) : ℕ × ℕ × ℚ × ℚ), ((4, 47, 29/188, 15/188) : ℕ × ℕ × ℚ × ℚ), ((6, 47, 17/94, 11/94) : ℕ × ℕ × ℚ × ℚ),
   ((8, 47, 23/94, 15/94) : ℕ × ℕ × ℚ × ℚ), ((10, 47, 18/47, 19/94) : ℕ × ℕ × ℚ × ℚ), ((11, 47, 31/94, 10/47) : ℕ × ℕ × ℚ × ℚ),
   ((12, 47, 35/94, 23/94) : ℕ × ℕ × ℚ × ℚ), ((14, 47, 20/47, 13/47) : ℕ × ℕ × ℚ × ℚ), ((16, 47, 1/2, 31/94) : ℕ × ℕ × ℚ × ℚ),
   ((17, 47, 23/47, 16/47) : ℕ × ℕ × ℚ × ℚ), ((18, 47, 201/376, 143/376) : ℕ × ℕ × ℚ × ℚ), ((19, 47, 1/2, 151/376) : ℕ × ℕ × ℚ × ℚ),
   ((21, 47, 2791/6016, 2687/6016) : ℕ × ℕ × ℚ × ℚ), ((22, 47, 46139/96256, 45055/96256) : ℕ × ℕ × ℚ × ℚ), ((5, 48, 67/384, 37/384) : ℕ × ℕ × ℚ × ℚ),
   ((13, 48, 23/48, 1/4) : ℕ × ℕ × ℚ × ℚ), ((6, 49, 8/49, 5/49) : ℕ × ℕ × ℚ × ℚ), ((8, 49, 19/98, 15/98) : ℕ × ℕ × ℚ × ℚ),
   ((10, 49, 29/98, 19/98) : ℕ × ℕ × ℚ × ℚ), ((11, 49, 65/196, 43/196) : ℕ × ℕ × ℚ × ℚ), ((12, 49, 2/7, 11/49) : ℕ × ℕ × ℚ × ℚ),
   ((16, 49, 5/14, 31/98) : ℕ × ℕ × ℚ × ℚ), ((17, 49, 1/2, 33/98) : ℕ × ℕ × ℚ × ℚ), ((18, 49, 1/2, 33/98) : ℕ × ℕ × ℚ × ℚ),
   ((19, 49, 181/392, 151/392) : ℕ × ℕ × ℚ × ℚ), ((9, 50, 3/10, 4/25) : ℕ × ℕ × ℚ × ℚ), ((13, 50, 37/100, 1/4) : ℕ × ℕ × ℚ × ℚ)]

theorem sturmWitness50_length : sturmWitness50.length = 123 := rfl

private def sturmWitness50Part1 : List (ℕ × ℕ × ℚ × ℚ) :=
  [((2, 5, 303/640, 51/128) : ℕ × ℕ × ℚ × ℚ), ((4, 11, 1/2, 15/44) : ℕ × ℕ × ℚ × ℚ), ((5, 11, 22199/45056, 20479/45056) : ℕ × ℕ × ℚ × ℚ), ((5, 13, 223/416, 159/416) : ℕ × ℕ × ℚ × ℚ),
    ((6, 13, 26295/53248, 24575/53248) : ℕ × ℕ × ℚ × ℚ), ((4, 15, 29/60, 1/4) : ℕ × ℕ × ℚ × ℚ), ((5, 16, 35/64, 19/64) : ℕ × ℕ × ℚ × ℚ), ((6, 17, 1/2, 23/68) : ℕ × ℕ × ℚ × ℚ),
    ((5, 18, 17/36, 1/4) : ℕ × ℕ × ℚ × ℚ), ((4, 19, 29/76, 15/76) : ℕ × ℕ × ℚ × ℚ), ((6, 19, 8/19, 5/19) : ℕ × ℕ × ℚ × ℚ), ((8, 19, 597/1216, 511/1216) : ℕ × ℕ × ℚ × ℚ),
    ((9, 19, 19359/38912, 18431/38912) : ℕ × ℕ × ℚ × ℚ), ((5, 21, 9/28, 17/84) : ℕ × ℕ × ℚ × ℚ), ((4, 23, 29/92, 15/92) : ℕ × ℕ × ℚ × ℚ), ((5, 23, 33/92, 19/92) : ℕ × ℕ × ℚ × ℚ),
    ((6, 23, 17/46, 11/46) : ℕ × ℕ × ℚ × ℚ), ((8, 23, 1/2, 15/46) : ℕ × ℕ × ℚ × ℚ), ((9, 23, 99/184, 71/184) : ℕ × ℕ × ℚ × ℚ), ((10, 23, 1383/2944, 1279/2944) : ℕ × ℕ × ℚ × ℚ),
    ((6, 25, 8/25, 1/5) : ℕ × ℕ × ℚ × ℚ), ((8, 25, 19/50, 3/10) : ℕ × ℕ × ℚ × ℚ), ((9, 25, 1/2, 17/50) : ℕ × ℕ × ℚ × ℚ), ((5, 26, 27/104, 17/104) : ℕ × ℕ × ℚ × ℚ),
    ((4, 27, 29/108, 5/36) : ℕ × ℕ × ℚ × ℚ), ((8, 27, 23/54, 5/18) : ℕ × ℕ × ℚ × ℚ), ((5, 28, 67/224, 37/224) : ℕ × ℕ × ℚ × ℚ), ((9, 28, 3/8, 17/56) : ℕ × ℕ × ℚ × ℚ),
    ((6, 29, 17/58, 11/58) : ℕ × ℕ × ℚ × ℚ), ((8, 29, 27/58, 15/58) : ℕ × ℕ × ℚ × ℚ), ((10, 29, 1/2, 19/58) : ℕ × ℕ × ℚ × ℚ)]

private def sturmWitness50Part2 : List (ℕ × ℕ × ℚ × ℚ) :=
  [((11, 29, 247/464, 175/464) : ℕ × ℕ × ℚ × ℚ), ((13, 29, 1843/3712, 1663/3712) : ℕ × ℕ × ℚ × ℚ), ((14, 29, 29105/59392, 28671/59392) : ℕ × ℕ × ℚ × ℚ), ((4, 31, 29/124, 15/124) : ℕ × ℕ × ℚ × ℚ),
    ((5, 31, 27/124, 17/124) : ℕ × ℕ × ℚ × ℚ), ((6, 31, 8/31, 5/31) : ℕ × ℕ × ℚ × ℚ), ((8, 31, 23/62, 15/62) : ℕ × ℕ × ℚ × ℚ), ((10, 31, 17/31, 9/31) : ℕ × ℕ × ℚ × ℚ),
    ((11, 31, 1/2, 21/62) : ℕ × ℕ × ℚ × ℚ), ((9, 32, 15/32, 1/4) : ℕ × ℕ × ℚ × ℚ), ((5, 33, 67/264, 37/264) : ℕ × ℕ × ℚ × ℚ), ((8, 33, 19/66, 5/22) : ℕ × ℕ × ℚ × ℚ),
    ((10, 33, 14/33, 3/11) : ℕ × ℕ × ℚ × ℚ), ((9, 34, 33/68, 1/4) : ℕ × ℕ × ℚ × ℚ), ((11, 34, 13/34, 5/17) : ℕ × ℕ × ℚ × ℚ), ((4, 35, 29/140, 3/28) : ℕ × ℕ × ℚ × ℚ),
    ((6, 35, 17/70, 11/70) : ℕ × ℕ × ℚ × ℚ), ((8, 35, 23/70, 3/14) : ℕ × ℕ × ℚ × ℚ), ((12, 35, 1/2, 23/70) : ℕ × ℕ × ℚ × ℚ), ((13, 35, 1/2, 12/35) : ℕ × ℕ × ℚ × ℚ),
    ((5, 36, 3/16, 17/144) : ℕ × ℕ × ℚ × ℚ), ((11, 36, 5/12, 5/18) : ℕ × ℕ × ℚ × ℚ), ((6, 37, 8/37, 5/37) : ℕ × ℕ × ℚ × ℚ), ((8, 37, 27/74, 15/74) : ℕ × ℕ × ℚ × ℚ),
    ((9, 37, 21/74, 17/74) : ℕ × ℕ × ℚ × ℚ), ((10, 37, 18/37, 9/37) : ℕ × ℕ × ℚ × ℚ), ((12, 37, 14/37, 11/37) : ℕ × ℕ × ℚ × ℚ), ((13, 37, 1/2, 25/74) : ℕ × ℕ × ℚ × ℚ),
    ((14, 37, 315/592, 223/592) : ℕ × ℕ × ℚ × ℚ), ((15, 37, 327/592, 239/592) : ℕ × ℕ × ℚ × ℚ), ((16, 37, 1139/2368, 1023/2368) : ℕ × ℕ × ℚ × ℚ)]

private def sturmWitness50Part3 : List (ℕ × ℕ × ℚ × ℚ) :=
  [((17, 37, 4613/9472, 4351/9472) : ℕ × ℕ × ℚ × ℚ), ((5, 38, 67/304, 37/304) : ℕ × ℕ × ℚ × ℚ), ((11, 38, 35/76, 1/4) : ℕ × ℕ × ℚ × ℚ), ((4, 39, 29/156, 5/52) : ℕ × ℕ × ℚ × ℚ),
    ((8, 39, 23/78, 5/26) : ℕ × ℕ × ℚ × ℚ), ((10, 39, 29/78, 19/78) : ℕ × ℕ × ℚ × ℚ), ((11, 40, 19/40, 1/4) : ℕ × ℕ × ℚ × ℚ), ((13, 40, 3/8, 3/10) : ℕ × ℕ × ℚ × ℚ),
    ((5, 41, 27/164, 17/164) : ℕ × ℕ × ℚ × ℚ), ((6, 41, 17/82, 11/82) : ℕ × ℕ × ℚ × ℚ), ((8, 41, 19/82, 15/82) : ℕ × ℕ × ℚ × ℚ), ((9, 41, 15/41, 8/41) : ℕ × ℕ × ℚ × ℚ),
    ((10, 41, 13/41, 8/41) : ℕ × ℕ × ℚ × ℚ), ((14, 41, 1/2, 27/82) : ℕ × ℕ × ℚ × ℚ), ((16, 41, 177/328, 127/328) : ℕ × ℕ × ℚ × ℚ), ((17, 41, 639/1312, 543/1312) : ℕ × ℕ × ℚ × ℚ),
    ((18, 41, 1335/2624, 1151/2624) : ℕ × ℕ × ℚ × ℚ), ((11, 42, 31/84, 1/4) : ℕ × ℕ × ℚ × ℚ), ((13, 42, 5/12, 23/84) : ℕ × ℕ × ℚ × ℚ), ((4, 43, 29/172, 15/172) : ℕ × ℕ × ℚ × ℚ),
    ((5, 43, 67/344, 37/344) : ℕ × ℕ × ℚ × ℚ), ((6, 43, 8/43, 5/43) : ℕ × ℕ × ℚ × ℚ), ((8, 43, 23/86, 15/86) : ℕ × ℕ × ℚ × ℚ), ((9, 43, 33/86, 17/86) : ℕ × ℕ × ℚ × ℚ),
    ((10, 43, 14/43, 9/43) : ℕ × ℕ × ℚ × ℚ), ((12, 43, 20/43, 11/43) : ℕ × ℕ × ℚ × ℚ), ((14, 43, 18/43, 11/43) : ℕ × ℕ × ℚ × ℚ), ((16, 43, 1/2, 63/172) : ℕ × ℕ × ℚ × ℚ),
    ((17, 43, 161/344, 135/344) : ℕ × ℕ × ℚ × ℚ), ((13, 44, 37/88, 25/88) : ℕ × ℕ × ℚ × ℚ), ((8, 45, 3/10, 1/6) : ℕ × ℕ × ℚ × ℚ)]

private def sturmWitness50Part4 : List (ℕ × ℕ × ℚ × ℚ) :=
  [((11, 45, 37/90, 2/9) : ℕ × ℕ × ℚ × ℚ), ((5, 46, 27/184, 17/184) : ℕ × ℕ × ℚ × ℚ), ((9, 46, 13/46, 17/92) : ℕ × ℕ × ℚ × ℚ), ((13, 46, 21/46, 6/23) : ℕ × ℕ × ℚ × ℚ),
    ((4, 47, 29/188, 15/188) : ℕ × ℕ × ℚ × ℚ), ((6, 47, 17/94, 11/94) : ℕ × ℕ × ℚ × ℚ), ((8, 47, 23/94, 15/94) : ℕ × ℕ × ℚ × ℚ), ((10, 47, 18/47, 19/94) : ℕ × ℕ × ℚ × ℚ),
    ((11, 47, 31/94, 10/47) : ℕ × ℕ × ℚ × ℚ), ((12, 47, 35/94, 23/94) : ℕ × ℕ × ℚ × ℚ), ((14, 47, 20/47, 13/47) : ℕ × ℕ × ℚ × ℚ), ((16, 47, 1/2, 31/94) : ℕ × ℕ × ℚ × ℚ),
    ((17, 47, 23/47, 16/47) : ℕ × ℕ × ℚ × ℚ), ((18, 47, 201/376, 143/376) : ℕ × ℕ × ℚ × ℚ), ((19, 47, 1/2, 151/376) : ℕ × ℕ × ℚ × ℚ), ((21, 47, 2791/6016, 2687/6016) : ℕ × ℕ × ℚ × ℚ),
    ((22, 47, 46139/96256, 45055/96256) : ℕ × ℕ × ℚ × ℚ), ((5, 48, 67/384, 37/384) : ℕ × ℕ × ℚ × ℚ), ((13, 48, 23/48, 1/4) : ℕ × ℕ × ℚ × ℚ), ((6, 49, 8/49, 5/49) : ℕ × ℕ × ℚ × ℚ),
    ((8, 49, 19/98, 15/98) : ℕ × ℕ × ℚ × ℚ), ((10, 49, 29/98, 19/98) : ℕ × ℕ × ℚ × ℚ), ((11, 49, 65/196, 43/196) : ℕ × ℕ × ℚ × ℚ), ((12, 49, 2/7, 11/49) : ℕ × ℕ × ℚ × ℚ),
    ((16, 49, 5/14, 31/98) : ℕ × ℕ × ℚ × ℚ), ((17, 49, 1/2, 33/98) : ℕ × ℕ × ℚ × ℚ), ((18, 49, 1/2, 33/98) : ℕ × ℕ × ℚ × ℚ), ((19, 49, 181/392, 151/392) : ℕ × ℕ × ℚ × ℚ),
    ((9, 50, 3/10, 4/25) : ℕ × ℕ × ℚ × ℚ), ((13, 50, 37/100, 1/4) : ℕ × ℕ × ℚ × ℚ)]

private lemma sturmWitness50_eq_parts :
    sturmWitness50 = sturmWitness50Part1 ++ sturmWitness50Part2 ++ sturmWitness50Part3 ++
      sturmWitness50Part4 := rfl

/-- The certified-row predicate of `sturmWitness50_valid`, on a packed row. -/
private abbrev SturmRow50 (t : ℕ × ℕ × ℚ × ℚ) : Prop :=
  (t.1, t.2.1) ∈ nonSchweinsberg50 ∧ ¬ (t.1 = 2 ∧ 3 ≤ t.2.1 / t.1) ∧
    ¬ (t.1 = 4 ∧ t.2.1 % t.1 = 1 ∧ 3 ≤ t.2.1 / t.1) ∧ (t.1, t.2.1) ≠ (18, 37) ∧
    ((t.2.2.1 : ℚ) : ℝ) ∈ DyadicOver t.2.1 ∧ ((t.2.2.2 : ℚ) : ℝ) ∈ DyadicOver t.2.1 ∧
    0 < ((t.2.2.2 : ℚ) : ℝ) ∧
    ((t.2.2.2 : ℚ) : ℝ) < boldStake ((t.1 : ℝ) / (t.2.1 : ℝ)) ((t.2.2.1 : ℚ) : ℝ) ∧
    ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
      0 < bellmanExcess w (boldValue ((t.1 : ℝ) / (t.2.1 : ℝ)) w) ((t.2.2.1 : ℚ) : ℝ)
        ((t.2.2.2 : ℚ) : ℝ)

/-- One certified row from a `Caps` stake bound and positivity theorem stated over reals. -/
private lemma rowOk_of_cap {a b : ℕ} {x s : ℚ} {L xr sr : ℝ}
    (hdec : (((2 ≤ a ∧ a < b ∧ b ≤ 50 ∧ Nat.Coprime a b) ∧ 2 * a < b) ∧
        isNonSchw50 a b = true) ∧ ¬ (a = 2 ∧ 3 ≤ b / a) ∧
      ¬ (a = 4 ∧ b % a = 1 ∧ 3 ≤ b / a) ∧ (a, b) ≠ (18, 37))
    (hL : ((a : ℝ) / (b : ℝ)) = L) (hx : (x : ℝ) = xr) (hs : (s : ℝ) = sr)
    (kx : ℕ) (ix : ℤ) (hdx : (x : ℝ) = (ix : ℝ) / ((2 ^ kx * b : ℕ) : ℝ))
    (ks : ℕ) (is_ : ℤ) (hds : (s : ℝ) = (is_ : ℝ) / ((2 ^ ks * b : ℕ) : ℝ))
    (hs_pos : (0 : ℝ) < sr) (hs_lt : sr < boldStake L xr)
    (hpos : ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < bellmanExcess w (boldValue L w) xr sr) :
    SturmRow50 (a, b, x, s) := by
  subst hL hx hs
  have hmem : (a, b) ∈ nonSchweinsberg50 := by
    rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff]
    exact hdec.1
  exact ⟨hmem, hdec.2.1, hdec.2.2.1, hdec.2.2.2, ⟨kx, ix, hdx⟩, ⟨ks, is_, hds⟩, hs_pos, hs_lt,
    hpos⟩

private lemma row_cons {α : Type*} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx
  cases hx with
  | head => exact ha
  | tail _ h => exact hl x h

private lemma row_nil {α : Type*} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ hx => nomatch hx

private lemma sturmWitness50Part1_valid : ∀ t ∈ sturmWitness50Part1, SturmRow50 t := by
  unfold sturmWitness50Part1
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 7 303 (by norm_num) 7 255
    (by norm_num) (by norm_num) Caps.stake_2_5_lt_boldStake
    fun _ hw => Caps.boldValue_2_5_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 11 (by norm_num) 2 15
    (by norm_num) (by norm_num) Caps.stake_4_11_lt_boldStake
    fun _ hw => Caps.boldValue_4_11_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 12 22199 (by norm_num) 12 20479
    (by norm_num) (by norm_num) AltWitnessCaps.stake_5_11_alt_lt_boldStake
    fun _ hw => AltWitnessCaps.boldValue_5_11_alt_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 5 223 (by norm_num) 5 159
    (by norm_num) (by norm_num) Caps.stake_5_13_lt_boldStake
    fun _ hw => Caps.boldValue_5_13_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 12 26295 (by norm_num) 12 24575
    (by norm_num) (by norm_num) Caps.stake_6_13_lt_boldStake
    fun _ hw => Caps.boldValue_6_13_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 29 (by norm_num) 2 15
    (by norm_num) (by norm_num) Caps.stake_4_15_lt_boldStake
    fun _ hw => Caps.boldValue_4_15_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 35 (by norm_num) 2 19
    (by norm_num) (by norm_num) Caps.stake_5_16_lt_boldStake
    fun _ hw => Caps.boldValue_5_16_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 17 (by norm_num) 2 23
    (by norm_num) (by norm_num) Caps.stake_6_17_lt_boldStake
    fun _ hw => Caps.boldValue_6_17_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 17 (by norm_num) 1 9
    (by norm_num) (by norm_num) Caps.stake_5_18_lt_boldStake
    fun _ hw => Caps.boldValue_5_18_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 29 (by norm_num) 2 15
    (by norm_num) (by norm_num) Caps.stake_4_19_lt_boldStake
    fun _ hw => Caps.boldValue_4_19_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 8 (by norm_num) 0 5
    (by norm_num) (by norm_num) Caps.stake_6_19_lt_boldStake
    fun _ hw => Caps.boldValue_6_19_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 6 597 (by norm_num) 6 511
    (by norm_num) (by norm_num) Caps.stake_8_19_lt_boldStake
    fun _ hw => Caps.boldValue_8_19_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 11 19359 (by norm_num) 11 18431
    (by norm_num) (by norm_num) AltWitnessCaps.stake_9_19_alt_lt_boldStake
    fun _ hw => AltWitnessCaps.boldValue_9_19_alt_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 27 (by norm_num) 2 17
    (by norm_num) (by norm_num) Caps.stake_5_21_lt_boldStake
    fun _ hw => Caps.boldValue_5_21_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 29 (by norm_num) 2 15
    (by norm_num) (by norm_num) Caps.stake_4_23_lt_boldStake
    fun _ hw => Caps.boldValue_4_23_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 33 (by norm_num) 2 19
    (by norm_num) (by norm_num) Caps.stake_5_23_lt_boldStake
    fun _ hw => Caps.boldValue_5_23_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 17 (by norm_num) 1 11
    (by norm_num) (by norm_num) Caps.stake_6_23_lt_boldStake
    fun _ hw => Caps.boldValue_6_23_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 23 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_23_lt_boldStake
    fun _ hw => Caps.boldValue_8_23_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 3 99 (by norm_num) 3 71
    (by norm_num) (by norm_num) Caps.stake_9_23_lt_boldStake
    fun _ hw => Caps.boldValue_9_23_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 7 1383 (by norm_num) 7 1279
    (by norm_num) (by norm_num) Caps.stake_10_23_lt_boldStake
    fun _ hw => Caps.boldValue_10_23_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 8 (by norm_num) 0 5
    (by norm_num) (by norm_num) Caps.stake_6_25_lt_boldStake
    fun _ hw => Caps.boldValue_6_25_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 19 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_25_lt_boldStake
    fun _ hw => Caps.boldValue_8_25_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 25 (by norm_num) 1 17
    (by norm_num) (by norm_num) Caps.stake_9_25_lt_boldStake
    fun _ hw => Caps.boldValue_9_25_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 27 (by norm_num) 2 17
    (by norm_num) (by norm_num) Caps.stake_5_26_lt_boldStake
    fun _ hw => Caps.boldValue_5_26_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 29 (by norm_num) 2 15
    (by norm_num) (by norm_num) Caps.stake_4_27_lt_boldStake
    fun _ hw => Caps.boldValue_4_27_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 23 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_27_lt_boldStake
    fun _ hw => Caps.boldValue_8_27_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 3 67 (by norm_num) 3 37
    (by norm_num) (by norm_num) Caps.stake_5_28_lt_boldStake
    fun _ hw => Caps.boldValue_5_28_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 21 (by norm_num) 1 17
    (by norm_num) (by norm_num) Caps.stake_9_28_lt_boldStake
    fun _ hw => Caps.boldValue_9_28_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 17 (by norm_num) 1 11
    (by norm_num) (by norm_num) Caps.stake_6_29_lt_boldStake
    fun _ hw => Caps.boldValue_6_29_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 27 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_29_lt_boldStake
    fun _ hw => Caps.boldValue_8_29_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 29 (by norm_num) 1 19
    (by norm_num) (by norm_num) Caps.stake_10_29_lt_boldStake
    fun _ hw => Caps.boldValue_10_29_bellmanExcess_pos hw) ?_
  exact row_nil

private lemma sturmWitness50Part2_valid : ∀ t ∈ sturmWitness50Part2, SturmRow50 t := by
  unfold sturmWitness50Part2
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 4 247 (by norm_num) 4 175
    (by norm_num) (by norm_num) Caps.stake_11_29_lt_boldStake
    fun _ hw => Caps.boldValue_11_29_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 7 1843 (by norm_num) 7 1663
    (by norm_num) (by norm_num) Caps.stake_13_29_lt_boldStake
    fun _ hw => Caps.boldValue_13_29_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 11 29105 (by norm_num) 11 28671
    (by norm_num) (by norm_num) Caps.stake_14_29_lt_boldStake
    fun _ hw => Caps.boldValue_14_29_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 29 (by norm_num) 2 15
    (by norm_num) (by norm_num) Caps.stake_4_31_lt_boldStake
    fun _ hw => Caps.boldValue_4_31_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 27 (by norm_num) 2 17
    (by norm_num) (by norm_num) Caps.stake_5_31_lt_boldStake
    fun _ hw => Caps.boldValue_5_31_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 8 (by norm_num) 0 5
    (by norm_num) (by norm_num) Caps.stake_6_31_lt_boldStake
    fun _ hw => Caps.boldValue_6_31_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 23 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_31_lt_boldStake
    fun _ hw => Caps.boldValue_8_31_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 17 (by norm_num) 0 9
    (by norm_num) (by norm_num) Caps.stake_10_31_lt_boldStake
    fun _ hw => Caps.boldValue_10_31_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 31 (by norm_num) 1 21
    (by norm_num) (by norm_num) Caps.stake_11_31_lt_boldStake
    fun _ hw => Caps.boldValue_11_31_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 15 (by norm_num) 0 8
    (by norm_num) (by norm_num) Caps.stake_9_32_lt_boldStake
    fun _ hw => Caps.boldValue_9_32_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 3 67 (by norm_num) 3 37
    (by norm_num) (by norm_num) Caps.stake_5_33_lt_boldStake
    fun _ hw => Caps.boldValue_5_33_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 19 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_33_lt_boldStake
    fun _ hw => Caps.boldValue_8_33_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 14 (by norm_num) 0 9
    (by norm_num) (by norm_num) Caps.stake_10_33_lt_boldStake
    fun _ hw => Caps.boldValue_10_33_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 33 (by norm_num) 1 17
    (by norm_num) (by norm_num) Caps.stake_9_34_lt_boldStake
    fun _ hw => Caps.boldValue_9_34_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 13 (by norm_num) 0 10
    (by norm_num) (by norm_num) Caps.stake_11_34_lt_boldStake
    fun _ hw => Caps.boldValue_11_34_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 29 (by norm_num) 2 15
    (by norm_num) (by norm_num) Caps.stake_4_35_lt_boldStake
    fun _ hw => Caps.boldValue_4_35_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 17 (by norm_num) 1 11
    (by norm_num) (by norm_num) Caps.stake_6_35_lt_boldStake
    fun _ hw => Caps.boldValue_6_35_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 23 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_35_lt_boldStake
    fun _ hw => Caps.boldValue_8_35_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 35 (by norm_num) 1 23
    (by norm_num) (by norm_num) Caps.stake_12_35_lt_boldStake
    fun _ hw => Caps.boldValue_12_35_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 35 (by norm_num) 0 12
    (by norm_num) (by norm_num) Caps.stake_13_35_lt_boldStake
    fun _ hw => Caps.boldValue_13_35_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 27 (by norm_num) 2 17
    (by norm_num) (by norm_num) Caps.stake_5_36_lt_boldStake
    fun _ hw => Caps.boldValue_5_36_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 15 (by norm_num) 0 10
    (by norm_num) (by norm_num) Caps.stake_11_36_lt_boldStake
    fun _ hw => Caps.boldValue_11_36_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 8 (by norm_num) 0 5
    (by norm_num) (by norm_num) Caps.stake_6_37_lt_boldStake
    fun _ hw => Caps.boldValue_6_37_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 27 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_37_lt_boldStake
    fun _ hw => Caps.boldValue_8_37_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 21 (by norm_num) 1 17
    (by norm_num) (by norm_num) Caps.stake_9_37_lt_boldStake
    fun _ hw => Caps.boldValue_9_37_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 18 (by norm_num) 0 9
    (by norm_num) (by norm_num) Caps.stake_10_37_lt_boldStake
    fun _ hw => Caps.boldValue_10_37_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 14 (by norm_num) 0 11
    (by norm_num) (by norm_num) Caps.stake_12_37_lt_boldStake
    fun _ hw => Caps.boldValue_12_37_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 37 (by norm_num) 1 25
    (by norm_num) (by norm_num) Caps.stake_13_37_lt_boldStake
    fun _ hw => Caps.boldValue_13_37_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 4 315 (by norm_num) 4 223
    (by norm_num) (by norm_num) Caps.stake_14_37_lt_boldStake
    fun _ hw => Caps.boldValue_14_37_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 4 327 (by norm_num) 4 239
    (by norm_num) (by norm_num) Caps.stake_15_37_lt_boldStake
    fun _ hw => Caps.boldValue_15_37_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 6 1139 (by norm_num) 6 1023
    (by norm_num) (by norm_num) Caps.stake_16_37_lt_boldStake
    fun _ hw => Caps.boldValue_16_37_bellmanExcess_pos hw) ?_
  exact row_nil

private lemma sturmWitness50Part3_valid : ∀ t ∈ sturmWitness50Part3, SturmRow50 t := by
  unfold sturmWitness50Part3
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 8 4613 (by norm_num) 8 4351
    (by norm_num) (by norm_num) Caps.stake_17_37_lt_boldStake
    fun _ hw => Caps.boldValue_17_37_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 3 67 (by norm_num) 3 37
    (by norm_num) (by norm_num) Caps.stake_5_38_lt_boldStake
    fun _ hw => Caps.boldValue_5_38_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 35 (by norm_num) 1 19
    (by norm_num) (by norm_num) Caps.stake_11_38_lt_boldStake
    fun _ hw => Caps.boldValue_11_38_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 29 (by norm_num) 2 15
    (by norm_num) (by norm_num) Caps.stake_4_39_lt_boldStake
    fun _ hw => Caps.boldValue_4_39_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 23 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_39_lt_boldStake
    fun _ hw => Caps.boldValue_8_39_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 29 (by norm_num) 1 19
    (by norm_num) (by norm_num) Caps.stake_10_39_lt_boldStake
    fun _ hw => Caps.boldValue_10_39_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 19 (by norm_num) 0 10
    (by norm_num) (by norm_num) Caps.stake_11_40_lt_boldStake
    fun _ hw => Caps.boldValue_11_40_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 15 (by norm_num) 0 12
    (by norm_num) (by norm_num) Caps.stake_13_40_lt_boldStake
    fun _ hw => Caps.boldValue_13_40_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 27 (by norm_num) 2 17
    (by norm_num) (by norm_num) Caps.stake_5_41_lt_boldStake
    fun _ hw => Caps.boldValue_5_41_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 17 (by norm_num) 1 11
    (by norm_num) (by norm_num) Caps.stake_6_41_lt_boldStake
    fun _ hw => Caps.boldValue_6_41_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 19 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_41_lt_boldStake
    fun _ hw => Caps.boldValue_8_41_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 15 (by norm_num) 0 8
    (by norm_num) (by norm_num) Caps.stake_9_41_lt_boldStake
    fun _ hw => Caps.boldValue_9_41_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 13 (by norm_num) 0 8
    (by norm_num) (by norm_num) Caps.stake_10_41_lt_boldStake
    fun _ hw => Caps.boldValue_10_41_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 41 (by norm_num) 1 27
    (by norm_num) (by norm_num) Caps.stake_14_41_lt_boldStake
    fun _ hw => Caps.boldValue_14_41_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 3 177 (by norm_num) 3 127
    (by norm_num) (by norm_num) Caps.stake_16_41_lt_boldStake
    fun _ hw => Caps.boldValue_16_41_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 5 639 (by norm_num) 5 543
    (by norm_num) (by norm_num) Caps.stake_17_41_lt_boldStake
    fun _ hw => Caps.boldValue_17_41_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 6 1335 (by norm_num) 6 1151
    (by norm_num) (by norm_num) Caps.stake_18_41_lt_boldStake
    fun _ hw => Caps.boldValue_18_41_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 31 (by norm_num) 1 21
    (by norm_num) (by norm_num) Caps.stake_11_42_lt_boldStake
    fun _ hw => Caps.boldValue_11_42_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 35 (by norm_num) 1 23
    (by norm_num) (by norm_num) Caps.stake_13_42_lt_boldStake
    fun _ hw => Caps.boldValue_13_42_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 29 (by norm_num) 2 15
    (by norm_num) (by norm_num) Caps.stake_4_43_lt_boldStake
    fun _ hw => Caps.boldValue_4_43_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 3 67 (by norm_num) 3 37
    (by norm_num) (by norm_num) Caps.stake_5_43_lt_boldStake
    fun _ hw => Caps.boldValue_5_43_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 8 (by norm_num) 0 5
    (by norm_num) (by norm_num) Caps.stake_6_43_lt_boldStake
    fun _ hw => Caps.boldValue_6_43_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 23 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_43_lt_boldStake
    fun _ hw => Caps.boldValue_8_43_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 33 (by norm_num) 1 17
    (by norm_num) (by norm_num) Caps.stake_9_43_lt_boldStake
    fun _ hw => Caps.boldValue_9_43_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 14 (by norm_num) 0 9
    (by norm_num) (by norm_num) Caps.stake_10_43_lt_boldStake
    fun _ hw => Caps.boldValue_10_43_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 20 (by norm_num) 0 11
    (by norm_num) (by norm_num) Caps.stake_12_43_lt_boldStake
    fun _ hw => Caps.boldValue_12_43_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 18 (by norm_num) 0 11
    (by norm_num) (by norm_num) Caps.stake_14_43_lt_boldStake
    fun _ hw => Caps.boldValue_14_43_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 43 (by norm_num) 2 63
    (by norm_num) (by norm_num) Caps.stake_16_43_lt_boldStake
    fun _ hw => Caps.boldValue_16_43_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 3 161 (by norm_num) 3 135
    (by norm_num) (by norm_num) Caps.stake_17_43_lt_boldStake
    fun _ hw => Caps.boldValue_17_43_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 37 (by norm_num) 1 25
    (by norm_num) (by norm_num) Caps.stake_13_44_lt_boldStake
    fun _ hw => Caps.boldValue_13_44_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 27 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_45_lt_boldStake
    fun _ hw => Caps.boldValue_8_45_bellmanExcess_pos hw) ?_
  exact row_nil

private lemma sturmWitness50Part4_valid : ∀ t ∈ sturmWitness50Part4, SturmRow50 t := by
  unfold sturmWitness50Part4
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 37 (by norm_num) 0 10
    (by norm_num) (by norm_num) Caps.stake_11_45_lt_boldStake
    fun _ hw => Caps.boldValue_11_45_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 27 (by norm_num) 2 17
    (by norm_num) (by norm_num) Caps.stake_5_46_lt_boldStake
    fun _ hw => Caps.boldValue_5_46_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 13 (by norm_num) 1 17
    (by norm_num) (by norm_num) Caps.stake_9_46_lt_boldStake
    fun _ hw => Caps.boldValue_9_46_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 21 (by norm_num) 0 12
    (by norm_num) (by norm_num) Caps.stake_13_46_lt_boldStake
    fun _ hw => Caps.boldValue_13_46_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 29 (by norm_num) 2 15
    (by norm_num) (by norm_num) Caps.stake_4_47_lt_boldStake
    fun _ hw => Caps.boldValue_4_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 17 (by norm_num) 1 11
    (by norm_num) (by norm_num) Caps.stake_6_47_lt_boldStake
    fun _ hw => Caps.boldValue_6_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 23 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_47_lt_boldStake
    fun _ hw => Caps.boldValue_8_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 18 (by norm_num) 1 19
    (by norm_num) (by norm_num) Caps.stake_10_47_lt_boldStake
    fun _ hw => Caps.boldValue_10_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 31 (by norm_num) 0 10
    (by norm_num) (by norm_num) Caps.stake_11_47_lt_boldStake
    fun _ hw => Caps.boldValue_11_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 35 (by norm_num) 1 23
    (by norm_num) (by norm_num) Caps.stake_12_47_lt_boldStake
    fun _ hw => Caps.boldValue_12_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 20 (by norm_num) 0 13
    (by norm_num) (by norm_num) Caps.stake_14_47_lt_boldStake
    fun _ hw => Caps.boldValue_14_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 47 (by norm_num) 1 31
    (by norm_num) (by norm_num) Caps.stake_16_47_lt_boldStake
    fun _ hw => Caps.boldValue_16_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 23 (by norm_num) 0 16
    (by norm_num) (by norm_num) Caps.stake_17_47_lt_boldStake
    fun _ hw => Caps.boldValue_17_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 3 201 (by norm_num) 3 143
    (by norm_num) (by norm_num) Caps.stake_18_47_lt_boldStake
    fun _ hw => Caps.boldValue_18_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 47 (by norm_num) 3 151
    (by norm_num) (by norm_num) Caps.stake_19_47_lt_boldStake
    fun _ hw => Caps.boldValue_19_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 7 2791 (by norm_num) 7 2687
    (by norm_num) (by norm_num) Caps.stake_21_47_lt_boldStake
    fun _ hw => Caps.boldValue_21_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 11 46139 (by norm_num) 11 45055
    (by norm_num) (by norm_num) Caps.stake_22_47_lt_boldStake
    fun _ hw => Caps.boldValue_22_47_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 3 67 (by norm_num) 3 37
    (by norm_num) (by norm_num) Caps.stake_5_48_lt_boldStake
    fun _ hw => Caps.boldValue_5_48_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 23 (by norm_num) 0 12
    (by norm_num) (by norm_num) Caps.stake_13_48_lt_boldStake
    fun _ hw => Caps.boldValue_13_48_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 8 (by norm_num) 0 5
    (by norm_num) (by norm_num) Caps.stake_6_49_lt_boldStake
    fun _ hw => Caps.boldValue_6_49_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 19 (by norm_num) 1 15
    (by norm_num) (by norm_num) Caps.stake_8_49_lt_boldStake
    fun _ hw => Caps.boldValue_8_49_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 29 (by norm_num) 1 19
    (by norm_num) (by norm_num) Caps.stake_10_49_lt_boldStake
    fun _ hw => Caps.boldValue_10_49_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 2 65 (by norm_num) 2 43
    (by norm_num) (by norm_num) Caps.stake_11_49_lt_boldStake
    fun _ hw => Caps.boldValue_11_49_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 14 (by norm_num) 0 11
    (by norm_num) (by norm_num) Caps.stake_12_49_lt_boldStake
    fun _ hw => Caps.boldValue_12_49_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 35 (by norm_num) 1 31
    (by norm_num) (by norm_num) Caps.stake_16_49_lt_boldStake
    fun _ hw => Caps.boldValue_16_49_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 49 (by norm_num) 1 33
    (by norm_num) (by norm_num) Caps.stake_17_49_lt_boldStake
    fun _ hw => Caps.boldValue_17_49_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 49 (by norm_num) 1 33
    (by norm_num) (by norm_num) Caps.stake_18_49_lt_boldStake
    fun _ hw => Caps.boldValue_18_49_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 3 181 (by norm_num) 3 151
    (by norm_num) (by norm_num) Caps.stake_19_49_lt_boldStake
    fun _ hw => Caps.boldValue_19_49_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 0 15 (by norm_num) 0 8
    (by norm_num) (by norm_num) Caps.stake_9_50_lt_boldStake
    fun _ hw => Caps.boldValue_9_50_bellmanExcess_pos hw) ?_
  refine row_cons (rowOk_of_cap (by decide) (by norm_num) (by norm_num) (by norm_num) 1 37 (by norm_num) 1 25
    (by norm_num) (by norm_num) Caps.stake_13_50_lt_boldStake
    fun _ hw => Caps.boldValue_13_50_bellmanExcess_pos hw) ?_
  exact row_nil

/-- Every row of `sturmWitness50` is a certified dyadic-over-`b` witness of a residual obstructed cap. -/
theorem sturmWitness50_valid :
    ∀ a b : ℕ, ∀ x s : ℚ, (a, b, x, s) ∈ sturmWitness50 →
      (a, b) ∈ nonSchweinsberg50 ∧ ¬ (a = 2 ∧ 3 ≤ b / a) ∧
        ¬ (a = 4 ∧ b % a = 1 ∧ 3 ≤ b / a) ∧ (a, b) ≠ (18, 37) ∧
        (x : ℝ) ∈ DyadicOver b ∧ (s : ℝ) ∈ DyadicOver b ∧
        0 < (s : ℝ) ∧ (s : ℝ) < boldStake ((a : ℝ) / (b : ℝ)) (x : ℝ) ∧
        ∀ w ∈ Set.Ioo (0 : ℝ) (1 / 2),
          0 < bellmanExcess w (boldValue ((a : ℝ) / (b : ℝ)) w) (x : ℝ) (s : ℝ) := by
  intro a b x s h
  rw [sturmWitness50_eq_parts, List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact sturmWitness50Part1_valid _ h
  · exact sturmWitness50Part2_valid _ h
  · exact sturmWitness50Part3_valid _ h
  · exact sturmWitness50Part4_valid _ h

private def hasPair (a b : ℕ) : List (ℕ × ℕ × ℚ × ℚ) → Bool
  | [] => false
  | (a', b', _, _) :: rest => if Nat.beq a' a && Nat.beq b' b then true else hasPair a b rest

private lemma hasPair_spec {a b : ℕ} {l : List (ℕ × ℕ × ℚ × ℚ)}
    (h : hasPair a b l = true) : ∃ x s : ℚ, (a, b, x, s) ∈ l := by
  induction l with
  | nil => simp [hasPair] at h
  | cons hd tl ih =>
      rcases hd with ⟨a', b', x', s'⟩
      unfold hasPair at h
      by_cases heq : (Nat.beq a' a && Nat.beq b' b) = true
      · simp only [Bool.and_eq_true, Nat.beq_eq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨x', s', List.Mem.head _⟩
      · have hf : (Nat.beq a' a && Nat.beq b' b) = false := Bool.eq_false_iff.mpr heq
        rw [hf] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨x, s, hmem⟩ := ih h
        exact ⟨x, s, List.Mem.tail _ hmem⟩

private lemma sturmWitness50_covers_bool :
    (List.range' 3 48).all (fun b =>
      (List.range' 2 (b - 2)).all (fun a =>
        if Nat.Coprime a b ∧ 2 * a + 1 ≤ b ∧ isNonSchw50 a b = true ∧ ¬ (a = 2 ∧ 3 ≤ b / a) ∧
            ¬ (a = 4 ∧ b % a = 1 ∧ 3 ≤ b / a) ∧ (a, b) ≠ (18, 37) then
          hasPair a b sturmWitness50
        else true)) = true := by
  decide +kernel

/-- Every residual obstructed cap has a row in `sturmWitness50`. -/
theorem sturmWitness50_covers :
    ∀ p ∈ nonSchweinsberg50, ¬ (p.1 = 2 ∧ 3 ≤ p.2 / p.1) →
      ¬ (p.1 = 4 ∧ p.2 % p.1 = 1 ∧ 3 ≤ p.2 / p.1) → p ≠ (18, 37) →
      ∃ x s : ℚ, (p.1, p.2, x, s) ∈ sturmWitness50 := by
  rintro ⟨a, b⟩ hp h2 h4 h18
  rw [mem_nonSchweinsberg50_iff, mem_nontrivialZone50_iff, mem_coprimePairsFinset50_iff] at hp
  rcases hp with ⟨⟨⟨ha2, hab, hb50, hcop⟩, h2a⟩, hns⟩
  have hrow := range'_all_apply sturmWitness50_covers_bool (i := b) (by omega) (by omega)
  have hcell := range'_all_apply hrow (i := a) (by omega) (by omega)
  rw [if_pos ⟨hcop, by omega, hns, h2, h4, h18⟩] at hcell
  exact hasPair_spec hcell

end CappedRedBlack

module

public import CappedRedBlack.CorRatio

/-! Axiom audit of the ten `CappedRedBlack.CorRatio` library declarations below (checking neither
`Challenge.lean` placeholders nor the two `Solution.lean` Comparator wrappers `cor_ratio` and
`paper_lem_homogS`): each depends on the three standard axioms only, and any further axiom
dependency anywhere below them makes its guard fail. -/

/--
info: 'CappedRedBlack.CorRatio.deltaTwo_isEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CappedRedBlack.CorRatio.deltaTwo_isEquivalent

/--
info: 'CappedRedBlack.CorRatio.deltaFour_isEquivalent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CappedRedBlack.CorRatio.deltaFour_isEquivalent

/--
info: 'CappedRedBlack.CorRatio.ratio_eq_and_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CappedRedBlack.CorRatio.ratio_eq_and_mem

/--
info: 'CappedRedBlack.CorRatio.ratio_strictMonoOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CappedRedBlack.CorRatio.ratio_strictMonoOn

/--
info: 'CappedRedBlack.CorRatio.ratio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CappedRedBlack.CorRatio.ratio_tendsto

/--
info: 'CappedRedBlack.CorRatio.rho_sub_ratio_isBigO' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CappedRedBlack.CorRatio.rho_sub_ratio_isBigO

/--
info: 'CappedRedBlack.CorRatio.lem_homogS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CappedRedBlack.CorRatio.lem_homogS

/--
info: 'CappedRedBlack.CorRatio.rho_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CappedRedBlack.CorRatio.rho_mem_Ioo

/--
info: 'CappedRedBlack.CorRatio.lem_homogS_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CappedRedBlack.CorRatio.lem_homogS_difference

/--
info: 'CappedRedBlack.CorRatio.paper_lem_homogS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CappedRedBlack.CorRatio.paper_lem_homogS

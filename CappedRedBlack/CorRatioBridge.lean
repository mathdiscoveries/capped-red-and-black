module

public import CappedRedBlack.Basic
public import CappedRedBlack.CassiniExcess
public import CappedRedBlack.CorRatio

set_option autoImplicit false

/-! The four definitions that `CorRatioStatements/Spec.lean` restates are the library's, by `rfl`. -/

@[expose] public section

namespace CappedRedBlack.CorRatio

theorem homogS_eq_lib : homogS = CappedRedBlack.homogS := rfl

theorem boldStake_eq_lib : boldStake = CappedRedBlack.boldStake := rfl

theorem isBoldHarmonic_iff_lib (L w : ℝ) (Q : ℝ → ℝ) :
    IsBoldHarmonic L w Q ↔ CappedRedBlack.IsBoldHarmonic L w Q := Iff.rfl

theorem bellmanExcess_eq_lib : bellmanExcess = CappedRedBlack.bellmanExcess := rfl

end CappedRedBlack.CorRatio

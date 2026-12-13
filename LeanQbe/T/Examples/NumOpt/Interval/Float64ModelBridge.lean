/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge1
public import LeanQbe.T.Examples.NumOpt.Interval.Float64ModelBridge2
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Spec.Float64ModelBridge`: Umbrella Re-Export

Re-exports `Float64ModelBridge1` (bit-level ↔ `UnpackedFloat`, `fcmpLeaf`, `ivNextUp`/`ivNextDn`,
master `roundWithAccuracy` theorems) and `Float64ModelBridge2` (IEEE-754 op corollaries,
`sqrt_bracket_rat`, and Rump / Jeannerod-Rump dot & residual enclosures).
-/

namespace LeanQbe.T.Examples.NumOpt.Spec

#assert_std3 f64IsFinite_iff_isFinite
#assert_std3 f64ToRat?_eq_some_iff
#assert_std3 fcmpLeaf_eq_rat_le
#assert_std3 roundWithAccuracy_isNearestF64
#assert_std3 roundWithAccuracy_mixedRnErr
#assert_std3 fadd_exact_subnormal_relErr
#assert_std3 sqrt_bracket_rat
#assert_std3 iv_dot_rump_enclosure
#assert_std3 bwen_primal_res_rump_enclosure
#assert_std3 bwen_primal_res_rump_lower
#assert_std3 ffma_props
#assert_std3 fmaSeq_err
#assert_std3 fmaAdd_combine_err
#assert_std3 fsub_eq_zero_iff_valRat_eq

end LeanQbe.T.Examples.NumOpt.Spec

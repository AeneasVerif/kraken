/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.rt_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.rt_scratch_cap
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_alloc
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_dec_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_require_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_copy
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_zero
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_nat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_int
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp_fixed
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add_one
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub_one
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_mul
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_bitwise
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_shl
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_shr
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_pow
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_nat_gcd
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_arith
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_bits
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_nat_slow
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_conv
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_addsub_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_muldiv
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.lcnf_int_op
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Lib.AllocCompat
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt.lcnf_dec_ref_cold
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `BigNum` (`Runtime.Spec.BigNum`)

Re-exports all `34` per-function R1 `BigNum` contracts and defines `specs` (`noExit = false`),
`specs_nodup`, `specs_xfree`, `mem_*`, name-keyed `has_*` over `Γ.Sat specs` (via
`Env.Sat.has_of_noExit_false`), plus the `2` R0 extern rows (`externSpecs`, `allSpecs`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt

/-- Canonical `34`-row `SpecEntry` table aligned 1-to-1 with `rtR1_fns` (`noExit = false`). -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"rt_scratch", [i64], [i64], rtScratchSpec, false⟩
  , ⟨"rt_scratch_cap", [i64], [i64], rtScratchCapSpec, false⟩
  , ⟨"lcnf_nat_alloc", [i64, i64], [i64], lcnfNatAllocFullSpec, false⟩
  , ⟨"bn_dec_nat", [i64, i64], [], bnDecNatSpec, false⟩
  , ⟨"bn_require_scratch", [i64, i64], [i64], bnRequireScratchSpec, false⟩
  , ⟨"bn_trim", [i64, i64], [i64], bnTrimSpec, false⟩
  , ⟨"bn_copy", [i64, i64, i64], [], bnCopySpec, false⟩
  , ⟨"bn_zero", [i64, i64], [], bnZeroSpec, false⟩
  , ⟨"bn_nat_from_limbs", [i64, i64, i64], [i64], bnNatFromLimbsSpec, false⟩
  , ⟨"bn_int_from_limbs", [i64, i64, i64, i64], [i64], bnIntFromLimbsSpec, false⟩
  , ⟨"bn_nat_len", [i64], [i64], bnNatLenSpec, false⟩
  , ⟨"bn_int_len", [i64], [i64], bnIntLenSpec, false⟩
  , ⟨"bn_load_nat", [i64, i64], [i64], bnLoadNatSpec, false⟩
  , ⟨"bn_load_int", [i64, i64], [i64], bnLoadIntSpec, false⟩
  , ⟨"bn_cmp_fixed", [i64, i64, i64], [i64], bnCmpFixedSpec, false⟩
  , ⟨"bn_cmp", [i64, i64, i64, i64], [i64], bnCmpSpec, false⟩
  , ⟨"bn_add", [i64, i64, i64, i64, i64], [i64], bnAddSpec, false⟩
  , ⟨"bn_add_one", [i64, i64, i64], [i64], bnAddOneSpec, false⟩
  , ⟨"bn_sub", [i64, i64, i64, i64, i64], [i64], bnSubSpec, false⟩
  , ⟨"bn_sub_one", [i64, i64, i64], [i64], bnSubOneSpec, false⟩
  , ⟨"bn_mul", [i64, i64, i64, i64, i64], [i64], bnMulSpec, false⟩
  , ⟨"bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64], bnBitwiseSpec, false⟩
  , ⟨"bn_shl", [i64, i64, i64, i64, i64], [i64], bnShlSpec, false⟩
  , ⟨"bn_shr", [i64, i64, i64, i64, i64], [i64], bnShrSpec, false⟩
  , ⟨"bn_divmod", [i64, i64, i64, i64, i64, i64], [], bnDivModSpec, false⟩
  , ⟨"bn_nat_pow", [i64, i64, i64], [i64], bnNatPowSpec, false⟩
  , ⟨"bn_nat_gcd", [i64, i64, i64], [i64], bnNatGcdSpec, false⟩
  , ⟨"lcnf_nat_arith", [i64, i64, i64, i64], [i64], lcnfNatArithSpec, false⟩
  , ⟨"lcnf_nat_bits", [i64, i64, i64, i64], [i64], lcnfNatBitsSpec, false⟩
  , ⟨"lcnf_nat_slow", [i64, i64, i64, i64], [i64], lcnfNatSlowSpec, false⟩
  , ⟨"lcnf_int_conv", [i64, i64, i64], [i64], lcnfIntConvSpec, false⟩
  , ⟨"lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64], lcnfIntAddSubCmpSpec, false⟩
  , ⟨"lcnf_int_muldiv", [i64, i64, i64, i64], [i64], lcnfIntMulDivSpec, false⟩
  , ⟨"lcnf_int_op", [i64, i64, i64, i64], [i64], lcnfIntOpSpec, false⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

theorem specs_noExit_false : specs.all (fun e => !e.noExit) = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  simp only [specs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact rtScratchSpec_xfree
  · exact rtScratchCapSpec_xfree
  · exact lcnfNatAllocFullSpec_xfree
  · exact bnDecNatSpec_xfree
  · exact bnRequireScratchSpec_xfree
  · exact bnTrimSpec_xfree
  · exact bnCopySpec_xfree
  · exact bnZeroSpec_xfree
  · exact bnNatFromLimbsSpec_xfree
  · exact bnIntFromLimbsSpec_xfree
  · exact bnNatLenSpec_xfree
  · exact bnIntLenSpec_xfree
  · exact bnLoadNatSpec_xfree
  · exact bnLoadIntSpec_xfree
  · exact bnCmpFixedSpec_xfree
  · exact bnCmpSpec_xfree
  · exact bnAddSpec_xfree
  · exact bnAddOneSpec_xfree
  · exact bnSubSpec_xfree
  · exact bnSubOneSpec_xfree
  · exact bnMulSpec_xfree
  · exact bnBitwiseSpec_xfree
  · exact bnShlSpec_xfree
  · exact bnShrSpec_xfree
  · exact bnDivModSpec_xfree
  · exact bnNatPowSpec_xfree
  · exact bnNatGcdSpec_xfree
  · exact lcnfNatArithSpec_xfree
  · exact lcnfNatBitsSpec_xfree
  · exact lcnfNatSlowSpec_xfree
  · exact lcnfIntConvSpec_xfree
  · exact lcnfIntAddSubCmpSpec_xfree
  · exact lcnfIntMulDivSpec_xfree
  · exact lcnfIntOpSpec_xfree

theorem mem_rt_scratch :
    ⟨"rt_scratch", [i64], [i64], rtScratchSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 0) rfl

theorem has_rt_scratch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "rt_scratch" rtScratchSpec :=
  Env.Sat.has_of_noExit_false h mem_rt_scratch rfl

theorem mem_rt_scratch_cap :
    ⟨"rt_scratch_cap", [i64], [i64], rtScratchCapSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 1) rfl

theorem has_rt_scratch_cap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "rt_scratch_cap" rtScratchCapSpec :=
  Env.Sat.has_of_noExit_false h mem_rt_scratch_cap rfl

theorem mem_lcnf_nat_alloc_full :
    ⟨"lcnf_nat_alloc", [i64, i64], [i64], lcnfNatAllocFullSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 2) rfl

theorem has_lcnf_nat_alloc_full {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_alloc" lcnfNatAllocFullSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_nat_alloc_full rfl

theorem has_lcnf_nat_alloc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec :=
  (has_lcnf_nat_alloc_full h).of_le lcnfNatAllocSpec_le_full

theorem mem_bn_dec_nat :
    ⟨"bn_dec_nat", [i64, i64], [], bnDecNatSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 3) rfl

theorem has_bn_dec_nat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_dec_nat" bnDecNatSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_dec_nat rfl

theorem mem_bn_require_scratch :
    ⟨"bn_require_scratch", [i64, i64], [i64], bnRequireScratchSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 4) rfl

theorem has_bn_require_scratch {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_require_scratch" bnRequireScratchSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_require_scratch rfl

theorem mem_bn_trim :
    ⟨"bn_trim", [i64, i64], [i64], bnTrimSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 5) rfl

theorem has_bn_trim {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_trim" bnTrimSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_trim rfl

theorem mem_bn_copy :
    ⟨"bn_copy", [i64, i64, i64], [], bnCopySpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 6) rfl

theorem has_bn_copy {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_copy" bnCopySpec :=
  Env.Sat.has_of_noExit_false h mem_bn_copy rfl

theorem mem_bn_zero :
    ⟨"bn_zero", [i64, i64], [], bnZeroSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 7) rfl

theorem has_bn_zero {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_zero" bnZeroSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_zero rfl

theorem mem_bn_nat_from_limbs :
    ⟨"bn_nat_from_limbs", [i64, i64, i64], [i64], bnNatFromLimbsSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 8) rfl

theorem has_bn_nat_from_limbs {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_nat_from_limbs rfl

theorem mem_bn_int_from_limbs :
    ⟨"bn_int_from_limbs", [i64, i64, i64, i64], [i64], bnIntFromLimbsSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 9) rfl

theorem has_bn_int_from_limbs {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_int_from_limbs rfl

theorem mem_bn_nat_len :
    ⟨"bn_nat_len", [i64], [i64], bnNatLenSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 10) rfl

theorem has_bn_nat_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_nat_len" bnNatLenSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_nat_len rfl

theorem mem_bn_int_len :
    ⟨"bn_int_len", [i64], [i64], bnIntLenSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 11) rfl

theorem has_bn_int_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_int_len" bnIntLenSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_int_len rfl

theorem mem_bn_load_nat :
    ⟨"bn_load_nat", [i64, i64], [i64], bnLoadNatSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 12) rfl

theorem has_bn_load_nat {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_load_nat" bnLoadNatSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_load_nat rfl

theorem mem_bn_load_int :
    ⟨"bn_load_int", [i64, i64], [i64], bnLoadIntSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 13) rfl

theorem has_bn_load_int {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_load_int" bnLoadIntSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_load_int rfl

theorem mem_bn_cmp_fixed :
    ⟨"bn_cmp_fixed", [i64, i64, i64], [i64], bnCmpFixedSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 14) rfl

theorem has_bn_cmp_fixed {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_cmp_fixed" bnCmpFixedSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_cmp_fixed rfl

theorem mem_bn_cmp :
    ⟨"bn_cmp", [i64, i64, i64, i64], [i64], bnCmpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 15) rfl

theorem has_bn_cmp {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_cmp" bnCmpSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_cmp rfl

theorem mem_bn_add :
    ⟨"bn_add", [i64, i64, i64, i64, i64], [i64], bnAddSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 16) rfl

theorem has_bn_add {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_add" bnAddSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_add rfl

theorem mem_bn_add_one :
    ⟨"bn_add_one", [i64, i64, i64], [i64], bnAddOneSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 17) rfl

theorem has_bn_add_one {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_add_one" bnAddOneSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_add_one rfl

theorem mem_bn_sub :
    ⟨"bn_sub", [i64, i64, i64, i64, i64], [i64], bnSubSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 18) rfl

theorem has_bn_sub {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_sub" bnSubSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_sub rfl

theorem mem_bn_sub_one :
    ⟨"bn_sub_one", [i64, i64, i64], [i64], bnSubOneSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 19) rfl

theorem has_bn_sub_one {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_sub_one" bnSubOneSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_sub_one rfl

theorem mem_bn_mul :
    ⟨"bn_mul", [i64, i64, i64, i64, i64], [i64], bnMulSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 20) rfl

theorem has_bn_mul {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_mul" bnMulSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_mul rfl

theorem mem_bn_bitwise :
    ⟨"bn_bitwise", [i64, i64, i64, i64, i64, i64], [i64], bnBitwiseSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 21) rfl

theorem has_bn_bitwise {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_bitwise" bnBitwiseSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_bitwise rfl

theorem mem_bn_shl :
    ⟨"bn_shl", [i64, i64, i64, i64, i64], [i64], bnShlSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 22) rfl

theorem has_bn_shl {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_shl" bnShlSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_shl rfl

theorem mem_bn_shr :
    ⟨"bn_shr", [i64, i64, i64, i64, i64], [i64], bnShrSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 23) rfl

theorem has_bn_shr {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_shr" bnShrSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_shr rfl

theorem mem_bn_divmod :
    ⟨"bn_divmod", [i64, i64, i64, i64, i64, i64], [], bnDivModSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 24) rfl

theorem has_bn_divmod {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_divmod" bnDivModSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_divmod rfl

theorem mem_bn_nat_pow :
    ⟨"bn_nat_pow", [i64, i64, i64], [i64], bnNatPowSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 25) rfl

theorem has_bn_nat_pow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_nat_pow" bnNatPowSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_nat_pow rfl

theorem mem_bn_nat_gcd :
    ⟨"bn_nat_gcd", [i64, i64, i64], [i64], bnNatGcdSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 26) rfl

theorem has_bn_nat_gcd {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "bn_nat_gcd" bnNatGcdSpec :=
  Env.Sat.has_of_noExit_false h mem_bn_nat_gcd rfl

theorem mem_lcnf_nat_arith :
    ⟨"lcnf_nat_arith", [i64, i64, i64, i64], [i64], lcnfNatArithSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 27) rfl

theorem has_lcnf_nat_arith {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_arith" lcnfNatArithSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_nat_arith rfl

theorem mem_lcnf_nat_bits :
    ⟨"lcnf_nat_bits", [i64, i64, i64, i64], [i64], lcnfNatBitsSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 28) rfl

theorem has_lcnf_nat_bits {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_bits" lcnfNatBitsSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_nat_bits rfl

theorem mem_lcnf_nat_slow :
    ⟨"lcnf_nat_slow", [i64, i64, i64, i64], [i64], lcnfNatSlowSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 29) rfl

theorem has_lcnf_nat_slow {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_slow" lcnfNatSlowSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_nat_slow rfl

theorem mem_lcnf_int_conv :
    ⟨"lcnf_int_conv", [i64, i64, i64], [i64], lcnfIntConvSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 30) rfl

theorem has_lcnf_int_conv {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_int_conv" lcnfIntConvSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_int_conv rfl

theorem mem_lcnf_int_addsub_cmp :
    ⟨"lcnf_int_addsub_cmp", [i64, i64, i64, i64], [i64], lcnfIntAddSubCmpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 31) rfl

theorem has_lcnf_int_addsub_cmp {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_int_addsub_cmp" lcnfIntAddSubCmpSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_int_addsub_cmp rfl

theorem mem_lcnf_int_muldiv :
    ⟨"lcnf_int_muldiv", [i64, i64, i64, i64], [i64], lcnfIntMulDivSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 32) rfl

theorem has_lcnf_int_muldiv {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_int_muldiv" lcnfIntMulDivSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_int_muldiv rfl

theorem mem_lcnf_int_op :
    ⟨"lcnf_int_op", [i64, i64, i64, i64], [i64], lcnfIntOpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 33) rfl

theorem has_lcnf_int_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_int_op" lcnfIntOpSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_int_op rfl

/-- The `2` R0 extern rows required by `rtR1Mod` (`lcnf_alloc`, `lcnf_dec_ref_cold`). -/
@[expose] def externSpecs : List SpecEntry :=
  [ ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩ ]

theorem externSpecs_nodup : (externSpecs.map SpecEntry.name).Nodup := by decide

theorem mem_lcnf_alloc :
    ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩ ∈ externSpecs :=
  List.mem_cons_self

theorem mem_lcnf_dec_ref_cold :
    ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩ ∈ externSpecs :=
  .tail _ List.mem_cons_self

theorem has_lcnf_alloc {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_alloc" lcnfAllocRemSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_alloc rfl

theorem has_lcnf_alloc_basic {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_alloc" lcnfAllocSpec :=
  (has_lcnf_alloc h).of_le lcnfAllocSpec_le_rem

theorem has_lcnf_dec_ref_cold {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_dec_ref_cold" lcnfDecRefColdSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_dec_ref_cold rfl

/-- Complete `36`-row R1 specification table (`specs ++ externSpecs`, matching
`rtR1SpecEntries`). -/
@[expose] def allSpecs : List SpecEntry := specs ++ externSpecs

theorem allSpecs_nodup : (allSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

end LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

end

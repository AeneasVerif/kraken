/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.LcnfC0BigNum
public import LeanQbe.T.LeanLCNF.LcnfC0BigNumMath
public import LeanQbe.T.LeanLCNF.LcnfC0RtSpec
public import LeanQbe.T.LeanLCNF.Lower
public import LeanQbe.T.Logic.C0Step
public import LeanQbe.T.Logic.SlabChain
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum

/-!
# Legacy Compatibility Shell for `LcnfC0BigNumSpec`

Re-exports `Runtime.Spec.BigNum` (all `34` per-function R1 contracts + `Base` predicates) and
`Runtime.Proofs.Lib.BigNum`, and derives legacy closed `rtR1SpecEntries` / `rtR1Env`,
`rtR1Env_sat : rtR1Env.Sat Runtime.Spec.BigNum.specs`, and all `36` `rtR1Env_*` lookup lemmas
from the canonical name-keyed `Runtime.Spec.BigNum.has_*` theorems. Retired in Wave 3 (`L7`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T

export LeanQbe.T.LeanLCNF.Runtime.Ref (
  mpzMaxLimbs limbLenNat cmpResult64 natArithRes intMulDivRes)

export LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum (
  mpzNatCanon natRep mpzIntCanon intRep DecNatRel BigNumRtWf bigNumRtInv
  canAllocBytes natPowOk natGcdOk natArithOk natBitsOk natArithPost natBitsPost
  rtScratchSpec rtScratchCapSpec lcnfNatAllocSpec bnDecNatSpec bnRequireScratchSpec
  bnTrimSpec bnCopySpec bnZeroSpec bnNatFromLimbsSpec bnIntFromLimbsSpec
  bnNatLenSpec bnIntLenSpec bnLoadNatSpec bnLoadIntSpec bnCmpFixedSpec bnCmpSpec
  bnAddSpec bnAddOneSpec bnSubSpec bnSubOneSpec bnMulSpec bnBitwiseSpec
  bnShlSpec bnShrSpec bnDivModSpec bnNatPowSpec bnNatGcdSpec
  lcnfNatArithSpec lcnfNatBitsSpec lcnfNatSlowSpec
  lcnfIntConvSpec lcnfIntAddSubCmpSpec lcnfIntMulDivSpec lcnfIntOpSpec)

namespace DecNatRel
export LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.DecNatRel (preservesMeta rem_eq)
end DecNatRel

namespace bigNumRtInv
theorem eq_1 (rt : BitVec 64) (st : RtC0State) (scr : BitVec 64) (scrLimbs : List (BitVec 64)) :
    bigNumRtInv rt st scr scrLimbs =
      rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆
        array64 scr scrLimbs :=
  LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bigNumRtInv.eq_1 rt st scr scrLimbs
end bigNumRtInv

export LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib (
  limbLenNat_zero limbLenNat_pos_iff limbLenNat_eq_one_of_pos_lt limbLenNat_lt_pow
  pow_le_of_limbLenNat limbLenNat_mono limbLenNat_eq_length_of_trimmed limbLenNat_trimLenLoop
  limbLenNat_le_max_of_natRep limbLenNat_le_max_of_intRep mpzNatCanon_to_int
  natRep_preserving intRep_preserving)

/-- Legacy specification table aligned row-by-row with `rtR1_fns` (`noExit := false`),
followed by the two R0 extern contracts (`lcnf_alloc`, `lcnf_dec_ref_cold`). -/
@[expose] def rtR1SpecEntries : List SpecEntry :=
  [ SpecEntry.ofFn rt_scratch rtScratchSpec false
  , SpecEntry.ofFn rt_scratch_cap rtScratchCapSpec false
  , SpecEntry.ofFn lcnf_nat_alloc lcnfNatAllocSpec false
  , SpecEntry.ofFn bn_dec_nat bnDecNatSpec false
  , SpecEntry.ofFn bn_require_scratch bnRequireScratchSpec false
  , SpecEntry.ofFn bn_trim bnTrimSpec false
  , SpecEntry.ofFn bn_copy bnCopySpec false
  , SpecEntry.ofFn bn_zero bnZeroSpec false
  , SpecEntry.ofFn bn_nat_from_limbs bnNatFromLimbsSpec false
  , SpecEntry.ofFn bn_int_from_limbs bnIntFromLimbsSpec false
  , SpecEntry.ofFn bn_nat_len bnNatLenSpec false
  , SpecEntry.ofFn bn_int_len bnIntLenSpec false
  , SpecEntry.ofFn bn_load_nat bnLoadNatSpec false
  , SpecEntry.ofFn bn_load_int bnLoadIntSpec false
  , SpecEntry.ofFn bn_cmp_fixed bnCmpFixedSpec false
  , SpecEntry.ofFn bn_cmp bnCmpSpec false
  , SpecEntry.ofFn bn_add bnAddSpec false
  , SpecEntry.ofFn bn_add_one bnAddOneSpec false
  , SpecEntry.ofFn bn_sub bnSubSpec false
  , SpecEntry.ofFn bn_sub_one bnSubOneSpec false
  , SpecEntry.ofFn bn_mul bnMulSpec false
  , SpecEntry.ofFn bn_bitwise bnBitwiseSpec false
  , SpecEntry.ofFn bn_shl bnShlSpec false
  , SpecEntry.ofFn bn_shr bnShrSpec false
  , SpecEntry.ofFn bn_divmod bnDivModSpec false
  , SpecEntry.ofFn bn_nat_pow bnNatPowSpec false
  , SpecEntry.ofFn bn_nat_gcd bnNatGcdSpec false
  , SpecEntry.ofFn lcnf_nat_arith lcnfNatArithSpec false
  , SpecEntry.ofFn lcnf_nat_bits lcnfNatBitsSpec false
  , SpecEntry.ofFn lcnf_nat_slow lcnfNatSlowSpec false
  , SpecEntry.ofFn lcnf_int_conv lcnfIntConvSpec false
  , SpecEntry.ofFn lcnf_int_addsub_cmp lcnfIntAddSubCmpSpec false
  , SpecEntry.ofFn lcnf_int_muldiv lcnfIntMulDivSpec false
  , SpecEntry.ofFn lcnf_int_op lcnfIntOpSpec false
  , ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocSpec, false⟩
  , ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩ ]

@[expose] def rtR1Env : Env :=
  Env.ofTable rtR1SpecEntries

theorem rtR1SpecEntries_names_nodup : (rtR1SpecEntries.map SpecEntry.name).Nodup :=
  Runtime.Spec.BigNum.allSpecs_nodup

/-- Closed `rtR1Env` satisfies the full `36`-row canonical `Runtime.Spec.BigNum.allSpecs`. -/
theorem rtR1Env_sat_all : rtR1Env.Sat Runtime.Spec.BigNum.allSpecs :=
  Env.Sat.ofTable_self rtR1SpecEntries_names_nodup

/-- Closed `rtR1Env` satisfies all `34` canonical `Runtime.Spec.BigNum.specs` rows. -/
theorem rtR1Env_sat : rtR1Env.Sat Runtime.Spec.BigNum.specs :=
  rtR1Env_sat_all.left

/-- Closed `rtR1Env` satisfies the `2` R0 extern rows `Runtime.Spec.BigNum.externSpecs`. -/
theorem rtR1Env_sat_extern : rtR1Env.Sat Runtime.Spec.BigNum.externSpecs :=
  rtR1Env_sat_all.right

theorem rtR1Env_rt_scratch {xs : Tup Val [i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : rtScratchSpec xs m Q X) : rtR1Env "rt_scratch" [i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_rt_scratch rtR1Env_sat xs m Q X h

theorem rtR1Env_rt_scratch_cap {xs : Tup Val [i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : rtScratchCapSpec xs m Q X) : rtR1Env "rt_scratch_cap" [i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_rt_scratch_cap rtR1Env_sat xs m Q X h

theorem rtR1Env_lcnf_nat_alloc {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lcnfNatAllocSpec xs m Q X) : rtR1Env "lcnf_nat_alloc" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_nat_alloc rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_dec_nat {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : bnDecNatSpec xs m Q X) : rtR1Env "bn_dec_nat" [i64, i64] [] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_dec_nat rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_require_scratch {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnRequireScratchSpec xs m Q X) :
    rtR1Env "bn_require_scratch" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_require_scratch rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_trim {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : bnTrimSpec xs m Q X) : rtR1Env "bn_trim" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_trim rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_copy {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : bnCopySpec xs m Q X) : rtR1Env "bn_copy" [i64, i64, i64] [] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_copy rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_zero {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : bnZeroSpec xs m Q X) : rtR1Env "bn_zero" [i64, i64] [] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_zero rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_nat_from_limbs {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnNatFromLimbsSpec xs m Q X) :
    rtR1Env "bn_nat_from_limbs" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_nat_from_limbs rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_int_from_limbs {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : bnIntFromLimbsSpec xs m Q X) :
    rtR1Env "bn_int_from_limbs" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_int_from_limbs rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_nat_len {xs : Tup Val [i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : bnNatLenSpec xs m Q X) : rtR1Env "bn_nat_len" [i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_nat_len rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_int_len {xs : Tup Val [i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : bnIntLenSpec xs m Q X) : rtR1Env "bn_int_len" [i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_int_len rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_load_nat {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : bnLoadNatSpec xs m Q X) : rtR1Env "bn_load_nat" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_load_nat rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_load_int {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : bnLoadIntSpec xs m Q X) : rtR1Env "bn_load_int" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_load_int rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_cmp_fixed {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnCmpFixedSpec xs m Q X) :
    rtR1Env "bn_cmp_fixed" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_cmp_fixed rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_cmp {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnCmpSpec xs m Q X) :
    rtR1Env "bn_cmp" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_cmp rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_add {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnAddSpec xs m Q X) :
    rtR1Env "bn_add" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_add rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_add_one {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnAddOneSpec xs m Q X) :
    rtR1Env "bn_add_one" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_add_one rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_sub {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnSubSpec xs m Q X) :
    rtR1Env "bn_sub" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_sub rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_sub_one {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnSubOneSpec xs m Q X) :
    rtR1Env "bn_sub_one" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_sub_one rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_mul {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnMulSpec xs m Q X) :
    rtR1Env "bn_mul" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_mul rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_bitwise {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : bnBitwiseSpec xs m Q X) :
    rtR1Env "bn_bitwise" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_bitwise rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_shl {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnShlSpec xs m Q X) :
    rtR1Env "bn_shl" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_shl rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_shr {xs : Tup Val [i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnShrSpec xs m Q X) :
    rtR1Env "bn_shr" [i64, i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_shr rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_divmod {xs : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post []} {X : XPost} (h : bnDivModSpec xs m Q X) :
    rtR1Env "bn_divmod" [i64, i64, i64, i64, i64, i64] [] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_divmod rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_nat_pow {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnNatPowSpec xs m Q X) :
    rtR1Env "bn_nat_pow" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_nat_pow rtR1Env_sat xs m Q X h

theorem rtR1Env_bn_nat_gcd {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : bnNatGcdSpec xs m Q X) :
    rtR1Env "bn_nat_gcd" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_nat_gcd rtR1Env_sat xs m Q X h

theorem rtR1Env_lcnf_nat_arith {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfNatArithSpec xs m Q X) :
    rtR1Env "lcnf_nat_arith" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_nat_arith rtR1Env_sat xs m Q X h

theorem rtR1Env_lcnf_nat_bits {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfNatBitsSpec xs m Q X) :
    rtR1Env "lcnf_nat_bits" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_nat_bits rtR1Env_sat xs m Q X h

theorem rtR1Env_lcnf_nat_slow {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfNatSlowSpec xs m Q X) :
    rtR1Env "lcnf_nat_slow" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_nat_slow rtR1Env_sat xs m Q X h

theorem rtR1Env_lcnf_int_conv {xs : Tup Val [i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfIntConvSpec xs m Q X) :
    rtR1Env "lcnf_int_conv" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_int_conv rtR1Env_sat xs m Q X h

theorem rtR1Env_lcnf_int_addsub_cmp {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfIntAddSubCmpSpec xs m Q X) :
    rtR1Env "lcnf_int_addsub_cmp" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_int_addsub_cmp rtR1Env_sat xs m Q X h

theorem rtR1Env_lcnf_int_muldiv {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (h : lcnfIntMulDivSpec xs m Q X) :
    rtR1Env "lcnf_int_muldiv" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_int_muldiv rtR1Env_sat xs m Q X h

theorem rtR1Env_lcnf_int_op {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]}
    {X : XPost} (h : lcnfIntOpSpec xs m Q X) :
    rtR1Env "lcnf_int_op" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_int_op rtR1Env_sat xs m Q X h

theorem rtR1Env_lcnf_alloc {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lcnfAllocSpec xs m Q X) : rtR1Env "lcnf_alloc" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_alloc rtR1Env_sat_extern xs m Q X h

theorem rtR1Env_lcnf_dec_ref_cold {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : lcnfDecRefColdSpec xs m Q X) :
    rtR1Env "lcnf_dec_ref_cold" [i64, i64] [] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_dec_ref_cold rtR1Env_sat_extern xs m Q X h

end LeanQbe.T.LeanLCNF

end

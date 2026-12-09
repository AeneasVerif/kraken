/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64Dec
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Pack64Lemmas
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.AttestBridge
import LeanQbe.T.FastInterp.FuseLemmas

/-!
# FastInterp Pack64 Axiom Audit (`Pack64.Axioms`)

Sharded from `FastInterpPack64Test` (Section 4): single-line `#print axioms` audit (`<= std3`)
across all `Pack64*` & `Entry` exports, with zero `meta import`s.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Pack64.Axioms

/-! ## Single-Line Axiom Audit (`<= std3`) Across `Pack64*` & `Entry` Exports -/

/-- info:
'LeanQbe.T.FastInterp.checkMeta_code_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMeta_code_lt

/-- info:
'LeanQbe.T.FastInterp.checkMeta_words_size'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMeta_words_size

/-- info:
'LeanQbe.T.FastInterp.checkMeta_words_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMeta_words_lt

/-- info:
'LeanQbe.T.FastInterp.checkMeta_fns_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMeta_fns_eq

/-- info:
'LeanQbe.T.FastInterp.checkMeta_fnNames_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMeta_fnNames_eq

/-- info:
'LeanQbe.T.FastInterp.checkPacked_verifySuperWords'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkPacked_verifySuperWords

/-- info:
'LeanQbe.T.FastInterp.checkPacked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkPacked_sound

/-- info:
'LeanQbe.T.FastInterp.decodeWord_of_checkPacked_base'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.decodeWord_of_checkPacked_base

/-- info:
'LeanQbe.T.FastInterp.decodeBaseWord_of_checkPacked'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.decodeBaseWord_of_checkPacked

/-- info:
'LeanQbe.T.FastInterp.dec_op0'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op0

/-- info:
'LeanQbe.T.FastInterp.dec_op1'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op1

/-- info:
'LeanQbe.T.FastInterp.dec_op9'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op9

/-- info:
'LeanQbe.T.FastInterp.dec_op11'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op11

/-- info:
'LeanQbe.T.FastInterp.dec_op28'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op28

/-- info:
'LeanQbe.T.FastInterp.dec_op45'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op45

/-- info:
'LeanQbe.T.FastInterp.dec_op68'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op68

/-- info:
'LeanQbe.T.FastInterp.dec_op70'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op70

/-- info:
'LeanQbe.T.FastInterp.dec_op89'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op89

/-- info:
'LeanQbe.T.FastInterp.dec_op107'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op107

/-- info:
'LeanQbe.T.FastInterp.stepPacked'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPacked

/-- info:
'LeanQbe.T.FastInterp.stepPacked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPacked_sound

/-- info:
'LeanQbe.T.FastInterp.runPackedLoop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedLoop

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe

/-- info:
'LeanQbe.T.FastInterp.pack_checkPacked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.pack_checkPacked_sound

/-- info:
'LeanQbe.T.FastInterp.FrameLiveRel.initDirty_call'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.FrameLiveRel.initDirty_call

/-- info:
'LeanQbe.T.FastInterp.FrameLiveAgree.initDirty_call'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.FrameLiveAgree.initDirty_call

/-- info:
'LeanQbe.T.FastInterp.CallBank.execCall_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.CallBank.execCall_spec

/-- info:
'LeanQbe.T.FastInterp.CallBank.execRet_cons'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.CallBank.execRet_cons

/-- info:
'LeanQbe.T.FastInterp.stepBank_preserves_live'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepBank_preserves_live

/-- info:
'LeanQbe.T.FastInterp.stepBank_preserves_packStateRel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepBank_preserves_packStateRel

/-- info:
'LeanQbe.T.FastInterp.checkLimbSideTable_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkLimbSideTable_sound

/-- info:
'LeanQbe.T.FastInterp.checkMeta_dirtyOk_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkMeta_dirtyOk_sound

/-- info:
'LeanQbe.T.FastInterp.PackedStepRel.of_iter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.PackedStepRel.of_iter

/-- info:
'LeanQbe.T.FastInterp.runPackedLoop_refines_runSafeSlow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedLoop_refines_runSafeSlow

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_refines_runSafeSlow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_refines_runSafeSlow

/-- info:
'LeanQbe.T.FastInterp.AVMStateLiveRel.of_liveStateRel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.AVMStateLiveRel.of_liveStateRel

/-- info:
'LeanQbe.T.FastInterp.execLimbKernelHi_refines_frame'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execLimbKernelHi_refines_frame

/-- info:
'LeanQbe.T.FastInterp.limbKernel_hi_avm_equiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.limbKernel_hi_avm_equiv

/-- info:
'LeanQbe.T.FastInterp.limbKernel_packedStepRel_iter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.limbKernel_packedStepRel_iter

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_eq_runSafe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_eq_runSafe

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_eq_runSafe_u64'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_eq_runSafe_u64

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_refines_runSafe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_refines_runSafe

/-- info:
'LeanQbe.T.FastInterp.runPackedSafe_mem_size'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runPackedSafe_mem_size

/-- info:
'LeanQbe.T.FastInterp.Verified6.pack64'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.Verified6.pack64

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedCheckedWith'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedCheckedWith

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedCheckedWith_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedCheckedWith_eq

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedWith'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedWith

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedRc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedRc

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPacked'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPacked

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedWith_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedWith_eq

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedWith_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedWith_sound

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPackedRc_post'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPackedRc_post

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPacked_post'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPacked_post

/-- info:
'LeanQbe.T.FastInterp.runFastInterpPacked_eq_expected'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.runFastInterpPacked_eq_expected

/-- info:
'LeanQbe.T.FastInterp.compileAutoPar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.compileAutoPar

/-- info:
'LeanQbe.T.FastInterp.Verified6.slotAllocFusePar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.Verified6.slotAllocFusePar

/-- info:
'LeanQbe.T.FastInterp.Verified6.slotAllocFusePar_pre'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.Verified6.slotAllocFusePar_pre

/-- info:
'LeanQbe.T.FastInterp.Verified6.slotAllocFusePar_post'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.Verified6.slotAllocFusePar_post

/-- info:
'LeanQbe.T.FastInterp.dec_op136'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op136

/-- info:
'LeanQbe.T.FastInterp.Frame.copyArgsFast_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.Frame.copyArgsFast_eq

/-- info:
'LeanQbe.T.FastInterp.Frame.copyRetFast_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.Frame.copyRetFast_eq

/-- info:
'LeanQbe.T.FastInterp.Frame.copySliceU_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.Frame.copySliceU_eq

/-- info:
'LeanQbe.T.FastInterp.CallBank.execCallCPS_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.CallBank.execCallCPS_eq

/-- info:
'LeanQbe.T.FastInterp.CallBank.execRetCPS_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.CallBank.execRetCPS_eq

/-- info:
'LeanQbe.T.FastInterp.CallBank.execCallK_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.CallBank.execCallK_spec

/-- info:
'LeanQbe.T.FastInterp.CallBank.execRetK_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.CallBank.execRetK_spec

/-- info:
'LeanQbe.T.FastInterp.stepPackColdInv_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackColdInv_eq

/-- info:
'LeanQbe.T.FastInterp.stepPackLimbInv_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackLimbInv_eq

/-- info:
'LeanQbe.T.FastInterp.stepPackNatDivInv_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackNatDivInv_eq

/-- info:
'LeanQbe.T.FastInterp.stepPackLimbStdInv_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackLimbStdInv_eq

/-- info:
'LeanQbe.T.FastInterp.checkPacked_verifySuperDead'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.checkPacked_verifySuperDead

/-- info:
'LeanQbe.T.FastInterp.execSup2_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSup2_sound

/-- info:
'LeanQbe.T.FastInterp.execSup7_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSup7_sound

/-- info:
'LeanQbe.T.FastInterp.execSup14_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSup14_sound

/-- info:
'LeanQbe.T.FastInterp.execSup15_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSup15_sound

/-- info:
'LeanQbe.T.FastInterp.execSup23_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSup23_sound

/-- info:
'LeanQbe.T.FastInterp.execSup33_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSup33_sound

/-- info:
'LeanQbe.T.FastInterp.execSup38_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSup38_sound

/-- info:
'LeanQbe.T.FastInterp.execSup40_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSup40_sound

/-- info:
'LeanQbe.T.FastInterp.execSup52_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSup52_sound

/-- info:
'LeanQbe.T.FastInterp.execSup56_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSup56_sound

/-- info:
'LeanQbe.T.FastInterp.execSup71_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSup71_sound

/-- info:
'LeanQbe.T.FastInterp.execSup79_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSup79_sound

/-- info:
'LeanQbe.T.FastInterp.stepPackLimbK_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackLimbK_spec

/-- info:
'LeanQbe.T.FastInterp.stepPackNatDivK_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackNatDivK_spec

/-- info:
'LeanQbe.T.FastInterp.stepPackLimbStdK_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackLimbStdK_spec

/-- info:
'LeanQbe.T.FastInterp.float64_hstk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.float64_hstk

/-- info:
'LeanQbe.T.FastInterp.float64_packStepSpec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.float64_packStepSpec

/-- info:
'LeanQbe.T.FastInterp.float64BankStepCPS_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.float64BankStepCPS_eq

/-- info:
'LeanQbe.T.FastInterp.execScanKernelHiCPS_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execScanKernelHiCPS_eq

/-- info:
'LeanQbe.T.FastInterp.execIndirectScanHiCPS_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execIndirectScanHiCPS_eq

/-- info:
'LeanQbe.T.FastInterp.execLeb128KernelHiCPS_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execLeb128KernelHiCPS_eq

/-- info:
'LeanQbe.T.FastInterp.execMemKernelHiCPS_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execMemKernelHiCPS_eq

/-- info:
'LeanQbe.T.FastInterp.execAddMulHiCPS_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execAddMulHiCPS_eq

/-- info:
'LeanQbe.T.FastInterp.stepPackLimbDispatchK_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.stepPackLimbDispatchK_spec

/-- info:
'LeanQbe.T.FastInterp.execSortShiftHiCPS_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.execSortShiftHiCPS_eq

/-- info:
'LeanQbe.T.FastInterp.dec_op137'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op137

/-- info:
'LeanQbe.T.FastInterp.dec_op138'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op138

/-- info:
'LeanQbe.T.FastInterp.dec_op139'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op139

/-- info:
'LeanQbe.T.FastInterp.dec_op140'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op140

/-- info:
'LeanQbe.T.FastInterp.dec_op141'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op141

/-- info:
'LeanQbe.T.FastInterp.dec_op142'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.dec_op142

/-- info:
'LeanQbe.T.FastInterp.foldAmodeProg_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.foldAmodeProg_sound

/-- info:
'LeanQbe.T.FastInterp.elimDeadProg1_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.elimDeadProg1_sound

/-- info:
'LeanQbe.T.FastInterp.fuseAmode_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.fuseAmode_sound

/-- info:
'LeanQbe.T.FastInterp.fuse_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.fuse_sound

end LeanQbeTest.T.FastInterp.Pack64.Axioms

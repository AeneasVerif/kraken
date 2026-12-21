/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormSub
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ Level Norm Sub-Loops Part 1 (`SingleFile/UnivMpzBoundLeLvlNormSub1`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) inclusive-MPZ mirrors of
`lkNormTzSt{RawInvLe,InvLe}`, `lkNormExit_le_wp`, `lkNormFinishMaxDec_le_wp`,
`lkNormPendPushMax_le_wp`, `lkNormPendDrainDesc_le_wp`, plus `lkLevelNatsBound_normalizeLex`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNormSub1

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (liveCtor_objTag liveCtor_ctorGet)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormSub
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlDec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLvlNormSub1 leaked arch imports: {arch.toList}"


local fc_simp_set! wpNS := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_select_eq,
  wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge, vals_nil, vals_cons,
  Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there, evalBits_eq_beq, evalBits_ne_bne,
  evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq, evalBits_uge_eq, lift1, lift2, liftCmp,
  shl_three, cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true,
  beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true, BitVec.reduceToNat, Nat.reduceMod,
  Nat.reduceLeDiff]

public section

theorem lkHeapLeOn_protectedLe_trans_sub {H0 H1 H2 H3 : LkHeapMap} {R0 T0 T2 : BitVec 64 → Nat}
    (hs1 : LkTempStateLe H0 R0 H1 T0) (hT : ∀ q, T0 q ≤ T2 q)
    (h12 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H2)
    (h23 : LkHeapLeOn (LkProtected H0 H2 T2) H2 H3) :
    LkHeapLeOn (LkProtected H0 H1 T0) H1 H3 :=
  lkHeapLeOn_protectedLe_trans hs1 h12 (LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T hT hp) h23)

theorem lkProtectedLe_step {H0 H1 H2 : LkHeapMap} {R0 T0 T1 : BitVec 64 → Nat}
    (hs1 : LkTempStateLe H0 R0 H1 T1) (hT : ∀ q, T0 q ≤ T1 q)
    (hle : LkHeapLeOn (LkProtected H0 H1 T1) H1 H2) :
    LkHeapLeOn (LkProtected H0 H1 T0) H1 H2 ∧
    (∀ p, LkProtected H0 H1 T0 p → LkProtected H0 H2 T0 p) ∧
    (∀ p u, LkProtected H0 H1 T0 p → LiveLevelIn H1 p u → LiveLevelIn H2 p u) := by
  have hle0 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H2 :=
    LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T hT hp) hle
  refine ⟨hle0, fun p hp => hp.elim Or.inl fun hR => ?_, fun p u hp hu => ?_⟩
  · exact Or.inr (heapReach_of_heapLeOn
      (liveFootprint_reach hs1.2.2.1 fun q hq => hs1.2.2.2.1 q (Nat.lt_of_lt_of_le hq (hT q)))
      (LkHeapLeOn.anti (fun _ h => Or.inr h) hle0) (fun _ hr => TwoZoneReach.root hr) p hR)
  · exact liveLevelIn_mono_on hle0 (fun a b ha he => ha.elim
      (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs1).2 a b h0 he))
      (fun hR => Or.inr (TwoZoneReach.step hR he))) hp hu

theorem liveLevelIn_mono_TsubLe {H0 H1 H2 : LkHeapMap} {R0 T1 : BitVec 64 → Nat}
    {p : BitVec 64} {u : LkLevel}
    (hs1 : LkTempStateLe H0 R0 H1 T1) (hle : LkHeapLeOn (LkProtected H0 H1 T1) H1 H2)
    (hpT : 0 < T1 p) (hu : LiveLevelIn H1 p u) : LiveLevelIn H2 p u :=
  liveLevelIn_mono_protectedLe hs1 hle (lkProtected_of_T hpT) hu


private theorem twoZoneCtor_child_edge {H : LkHeapMap} {p c : BitVec 64} {tag : Nat}
    {ptrs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag ptrs sc) (hmem : c ∈ ptrs) :
    TwoZoneEdge H LkPersistMap.empty p c :=
  Or.inl ⟨tag, ptrs, sc, hc, hmem⟩

theorem lkTwoZoneExt_level_max_lhsLe {rt p : BitVec 64} {H0 H : LkHeapMap}
    {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap} {l1 l2 : LkLevel} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempStateLe H0 R0 H T)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.max l1 l2)) (hprot : LkProtected H0 H T0 p)
    (hQ : ∀ c, LiveLevelIn H c l1 → LkProtected H0 H T0 c → Q (c, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases hp with ⟨c0, c1, hc, hc0, _⟩
  have hLH := lkTwoZoneExt_to_liveHeapInv hm (lkTempStateLe_objWf_csSz hs)
  have hedge := twoZoneCtor_child_edge (c := c0) hc (by simp)
  have hc0P : LkProtected H0 H T0 c0 := hprot.elim
    (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs).2 p c0 h0 hedge))
    (fun hR => Or.inr (TwoZoneReach.step hR hedge))
  exact lkCtorGetSpec_xfree _ _ _ _ _
    (liveCtor_ctorGet hLH hc (i := 0) (v := c0) (by simp) (by decide) rfl (hQ c0 hc0 hc0P))

theorem lkTwoZoneExt_level_max_rhsLe {rt p : BitVec 64} {H0 H : LkHeapMap}
    {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap} {l1 l2 : LkLevel} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempStateLe H0 R0 H T)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.max l1 l2)) (hprot : LkProtected H0 H T0 p)
    (hQ : ∀ c, LiveLevelIn H c l2 → LkProtected H0 H T0 c → Q (c, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases hp with ⟨c0, c1, hc, _, hc1⟩
  have hLH := lkTwoZoneExt_to_liveHeapInv hm (lkTempStateLe_objWf_csSz hs)
  have hedge := twoZoneCtor_child_edge (c := c1) hc (by simp)
  have hc1P : LkProtected H0 H T0 c1 := hprot.elim
    (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs).2 p c1 h0 hedge))
    (fun hR => Or.inr (TwoZoneReach.step hR hedge))
  exact lkCtorGetSpec_xfree _ _ _ _ _
    (liveCtor_ctorGet hLH hc (i := 1) (v := c1) (by simp) (by decide) rfl (hQ c1 hc1 hc1P))

theorem lkTwoZoneExt_level_imax_lhsLe {rt p : BitVec 64} {H0 H : LkHeapMap}
    {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap} {l1 l2 : LkLevel} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempStateLe H0 R0 H T)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.imax l1 l2)) (hprot : LkProtected H0 H T0 p)
    (hQ : ∀ c, LiveLevelIn H c l1 → LkProtected H0 H T0 c → Q (c, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases hp with ⟨c0, c1, hc, hc0, _⟩
  have hLH := lkTwoZoneExt_to_liveHeapInv hm (lkTempStateLe_objWf_csSz hs)
  have hedge := twoZoneCtor_child_edge (c := c0) hc (by simp)
  have hc0P : LkProtected H0 H T0 c0 := hprot.elim
    (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs).2 p c0 h0 hedge))
    (fun hR => Or.inr (TwoZoneReach.step hR hedge))
  exact lkCtorGetSpec_xfree _ _ _ _ _
    (liveCtor_ctorGet hLH hc (i := 0) (v := c0) (by simp) (by decide) rfl (hQ c0 hc0 hc0P))

theorem lkTwoZoneExt_level_imax_rhsLe {rt p : BitVec 64} {H0 H : LkHeapMap}
    {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap} {l1 l2 : LkLevel} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempStateLe H0 R0 H T)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.imax l1 l2)) (hprot : LkProtected H0 H T0 p)
    (hQ : ∀ c, LiveLevelIn H c l2 → LkProtected H0 H T0 c → Q (c, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases hp with ⟨c0, c1, hc, _, hc1⟩
  have hLH := lkTwoZoneExt_to_liveHeapInv hm (lkTempStateLe_objWf_csSz hs)
  have hedge := twoZoneCtor_child_edge (c := c1) hc (by simp)
  have hc1P : LkProtected H0 H T0 c1 := hprot.elim
    (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs).2 p c1 h0 hedge))
    (fun hR => Or.inr (TwoZoneReach.step hR hedge))
  exact lkCtorGetSpec_xfree _ _ _ _ _
    (liveCtor_ctorGet hLH hc (i := 1) (v := c1) (by simp) (by decide) rfl (hQ c1 hc1 hc1P))

theorem lkTwoZoneExt_level_max_lhs_plainLe {rt p : BitVec 64} {H0 H : LkHeapMap}
    {R0 T : BitVec 64 → Nat} {ext : AllocMap} {l1 l2 : LkLevel} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempStateLe H0 R0 H T)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.max l1 l2))
    (hQ : ∀ c, LiveLevelIn H c l1 → Q (c, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases hp with ⟨c0, _, hc, hc0, _⟩
  exact lkCtorGetSpec_xfree _ _ _ _ _ (liveCtor_ctorGet
    (lkTwoZoneExt_to_liveHeapInv hm (lkTempStateLe_objWf_csSz hs)) hc (i := 0) (v := c0)
    (by simp) (by decide) rfl (hQ c0 hc0))

theorem lkTwoZoneExt_level_max_rhs_plainLe {rt p : BitVec 64} {H0 H : LkHeapMap}
    {R0 T : BitVec 64 → Nat} {ext : AllocMap} {l1 l2 : LkLevel} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempStateLe H0 R0 H T)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hp : LiveLevelIn H p (.max l1 l2))
    (hQ : ∀ c, LiveLevelIn H c l2 → Q (c, ()) m) :
    lkCtorGetSpec (p, 1#32, ()) m Q X := by
  rcases hp with ⟨_, c1, hc, _, hc1⟩
  exact lkCtorGetSpec_xfree _ _ _ _ _ (liveCtor_ctorGet
    (lkTwoZoneExt_to_liveHeapInv hm (lkTempStateLe_objWf_csSz hs)) hc (i := 1) (v := c1)
    (by simp) (by decide) rfl (hQ c1 hc1))


theorem lkNormFramesWfTz_mono_stepLe {H0 H1 H2 : LkHeapMap} {R0 T0 T1 : BitVec 64 → Nat}
    {lu0 : LkLevel} (hs1 : LkTempStateLe H0 R0 H1 T1)
    (hle : LkHeapLeOn (LkProtected H0 H1 T1) H1 H2) (hT0 : ∀ q, T0 q ≤ T1 q) :
    ∀ {fs : List LkNormFrame} {aOff pOff : Nat},
      (∀ q, rcList ((lkNormAllArgs fs).map Prod.snd) q ≤ T1 q) →
      (∀ q, lkNormQuadsRc (lkNormQuadWords fs) q ≤ T1 q) →
      LkNormFramesWfTz H0 T0 H1 lu0 fs aOff pOff →
      LkNormFramesWfTz H0 T0 H2 lu0 fs aOff pOff
  | [], _, _, _, _, _ => trivial
  | f :: rest, aOff, pOff, hTa, hTf, ⟨hf, hrest⟩ => by
    have hstep0 := lkProtectedLe_step hs1 hT0 hle
    have hTaRest : ∀ q, rcList ((lkNormAllArgs rest).map Prod.snd) q ≤ T1 q := fun q => by
      have h := hTa q
      simp only [lkNormAllArgs, List.map_append, rcList_append, rcAdd] at h; omega
    have hTfRest : ∀ q, lkNormQuadsRc (lkNormQuadWords rest) q ≤ T1 q := fun q => by
      have h := hTf q
      simp only [lkNormQuadWords, lkNormQuadsRc] at h
      split at h
      · simp only [rcAdd1] at h; split at h <;> omega
      · exact h
    refine ⟨?_, lkNormFramesWfTz_mono_stepLe hs1 hle hT0 hTaRest hTfRest hrest⟩
    cases f with
    | maxFrame k ab pb orig args pend =>
      rcases hf with ⟨h1, h2, h3, h4, ha, hp⟩
      refine ⟨h1, h2, h3, h4, fun e he => ?_, fun e he => ?_⟩
      · have hpos : 0 < T1 e.2 := by
          have hmem : e.2 ∈ (lkNormAllArgs (LkNormFrame.maxFrame k ab pb orig args pend ::
              rest)).map Prod.snd := by
            simp only [lkNormAllArgs, LkNormFrame.argSlice, List.map_append, List.mem_append]
            exact Or.inl (List.mem_map_of_mem (f := Prod.snd) he)
          exact Nat.lt_of_lt_of_le (rcList_pos_of_mem hmem) (hTa e.2)
        exact liveLevelIn_mono_TsubLe hs1 hle hpos (ha e he)
      · exact ⟨hstep0.2.2 e.2 e.1 (hp e he).2.1 (hp e he).1,
          hstep0.2.1 e.2 (hp e he).2.1, (hp e he).2.2⟩
    | imaxLhs _ _ _ rp =>
      rcases hf with ⟨h1, h2, hr, hrP, hs⟩
      exact ⟨h1, h2, hstep0.2.2 rp _ hrP hr, hstep0.2.1 rp hrP, hs⟩
    | imaxRhs k orig lhsNorm lp rp =>
      rcases hf with ⟨h1, h2, hl⟩
      have hpos : 0 < T1 lp :=
        Nat.lt_of_lt_of_le (lkNormQuadsRc_pos_of_frame (List.mem_cons_self)) (hTf lp)
      exact ⟨h1, h2, liveLevelIn_mono_TsubLe hs1 hle hpos hl⟩
    | addOff _ _ => exact hf

/-- Exact two-zone loop state for `lk_level_normalize`. -/

@[expose] def lkNormTzStRawInvLe (H0 H1 : LkHeapMap) (R0 T0 : BitVec 64 → Nat) (ext : AllocMap)
    (st : LkNormTzSt) : Prop :=
  LkHeapLeOn (LkProtected H0 H1 T0) H1 st.H ∧
  LkTempStateLe H0 R0 st.H (st.rcT T0) ∧
  Alloc3Fresh ext st.fPtr st.aPtr st.pPtr ∧
  st.fWords.length = 4 * st.ftop.toNat ∧ st.ftop.toNat ≤ st.fcap.toNat ∧
  0 < st.fcap.toNat ∧ st.fcap.toNat ≤ 0x01000000 ∧
  32 * st.fcap.toNat ≤ st.fRawCap ∧ st.fRawCap < 2 ^ 64 ∧
  8 * st.fWords.length + st.fTail.length = st.fRawCap ∧
  st.aWords.length = st.atop.toNat ∧ st.atop.toNat ≤ st.acap.toNat ∧
  0 < st.acap.toNat ∧ st.acap.toNat ≤ 0x01000000 ∧
  8 * st.acap.toNat ≤ st.aRawCap ∧ st.aRawCap < 2 ^ 64 ∧
  8 * st.aWords.length + st.aTail.length = st.aRawCap ∧
  st.pWords.length = st.ptop.toNat ∧ st.ptop.toNat ≤ st.pcap.toNat ∧
  0 < st.pcap.toNat ∧ st.pcap.toNat ≤ 0x01000000 ∧
  8 * st.pcap.toNat ≤ st.pRawCap ∧ st.pRawCap < 2 ^ 64 ∧
  8 * st.pWords.length + st.pTail.length = st.pRawCap


@[expose] def lkNormFrameNb : LkNormFrame → Prop
  | .maxFrame _ _ _ orig args pend =>
    LkLevelNatsBound orig ∧ (∀ e ∈ args, LkLevelNatsBound e.1) ∧
    (∀ e ∈ pend, LkLevelNatsBound e.1)
  | .imaxLhs _ orig rhs _ => LkLevelNatsBound orig ∧ LkLevelNatsBound rhs
  | .imaxRhs _ orig lhsNorm _ _ => LkLevelNatsBound orig ∧ LkLevelNatsBound lhsNorm
  | .addOff _ orig => LkLevelNatsBound orig

@[expose] def lkNormTzStNb (st : LkNormTzSt) : Prop :=
  (∀ f ∈ st.frames, lkNormFrameNb f) ∧
  (st.hasRes = 0#32 → LkLevelNatsBound st.curLvl) ∧
  (st.hasRes = 1#32 → LkLevelNatsBound st.resOrig)

@[expose] def lkNormTzStInvLe (H0 H1 : LkHeapMap) (R0 T0 : BitVec 64 → Nat) (ext : AllocMap)
    (lu0 : LkLevel) (st : LkNormTzSt) : Prop :=
  lkNormTzStRawInvLe H0 H1 R0 T0 ext st ∧ (st.oom = 0#32 → st.SemInv H0 T0 lu0 ∧ lkNormTzStNb st)

theorem lkNormTzSt_extFramedLe {H0 H1 : LkHeapMap} {R0 T0 : BitVec 64 → Nat} {ext : AllocMap}
    {F : Mem 64 → Prop} {st : LkNormTzSt}
    (hRaw : lkNormTzStRawInvLe H0 H1 R0 T0 ext st) (hExtFr : LkExtFramed ext F) :
    LkExtFramed (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap)
      (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
        bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
        bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F) := by
  rcases hRaw with ⟨_, _, _, _, _, hfPos, _, hfGe, _, hfTot, _, _, haPos, _, haGe, _, haTot,
    _, _, hpPos, _, hpGe, _, hpTot⟩
  exact lkExtFramed_allocMap3 (by rw [List.length_append, bytes64_length]; omega)
    (by rw [List.length_append, bytes64_length]; omega)
    (by rw [List.length_append, bytes64_length]; omega) hExtFr


theorem lkNormExit_le_wp {Γ : Env} {rt : BitVec 64} {H0 H1 : LkHeapMap}
    {R0 T0 : BitVec 64 → Nat} {ext : AllocMap} {lu0 : LkLevel}
    {st : LkNormTzSt} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hs1 : LkTempStateLe H0 R0 H1 T0) (hExtFr : LkExtFramed ext F)
    (hRaw : lkNormTzStRawInvLe H0 H1 R0 T0 ext st) (hm : st.Mem rt ext F m)
    (hDone : st.oom = 0#32 →
      st.aWords = [] ∧ st.fWords = [] ∧ st.hasRes = 1#32 ∧ st.res ≠ 0#64 ∧
      LiveLevelIn st.H st.res (lkLevelNormalizeLex lu0))
    (hQ : ∀ r H' m',
      LkHeapLeOn (LkProtected H0 H1 T0) H1 H' →
      LkTempStateLe H0 R0 H' (if r = 0#64 then T0 else rcAdd1 T0 r) →
      (r ≠ 0#64 → LiveLevelIn H' r (lkLevelNormalizeLex lu0)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    wp Γ Q X (eNormExit rt st.fPtr st.ftop st.aPtr st.atop st.pPtr st.res st.oom) m := by
  have hExtFr3 := lkNormTzSt_extFramedLe hRaw hExtFr
  rcases hRaw with ⟨hle1, hsSt, hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot,
    halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap, hpRawGe,
    hpRawLt, hpTot⟩
  rcases hfresh with ⟨hf0, ha0, hp0, hfN, haN, hpN, hfa, hfp, hap⟩
  have hfBsLen : (bytes64 st.fWords ++ st.fTail).length = st.fRawCap := by
    rw [List.length_append, bytes64_length]; omega
  have haBsLen : (bytes64 st.aWords ++ st.aTail).length = st.aRawCap := by
    rw [List.length_append, bytes64_length]; omega
  have hpBsLen : (bytes64 st.pWords ++ st.pTail).length = st.pRawCap := by
    rw [List.length_append, bytes64_length]; omega
  have hpNone : AllocMap.insert (AllocMap.insert ext st.fPtr st.fRawCap) st.aPtr st.aRawCap
      st.pPtr = none := by simp [AllocMap.insert, Ne.symm hfp, Ne.symm hap, hpN]
  have haNone : AllocMap.insert ext st.fPtr st.fRawCap st.aPtr = none := by
    simp [AllocMap.insert, Ne.symm hfa, haN]
  let M3 := fun (H' : LkHeapMap) =>
    LkTwoZoneExtInv rt H' LkPersistMap.empty
        (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
      bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
      bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
      bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F
  refine wp_join_state (ts := [i64, i64, i64]) (α := BitVec 64 × BitVec 64 × BitVec 64 × LkHeapMap)
    (fun x => (x.1, x.2.1, x.2.2.1, ()))
    (fun x m1 => LkHeapLeOn (LkProtected H0 H1 T0) H1 x.2.2.2 ∧
      LkTempStateLe H0 R0 x.2.2.2 (if x.2.2.1 = 0#64 then T0 else rcAdd1 T0 x.2.2.1) ∧
      (x.2.2.1 ≠ 0#64 → LiveLevelIn x.2.2.2 x.2.2.1 (lkLevelNormalizeLex lu0)) ∧
      M3 x.2.2.2 m1) ?_ ?_
  · rintro _ ⟨_, _, rOut, HEnd⟩ m1 ⟨hleEnd, hsEnd, hrOut, hm1⟩
    dsimp only [M3] at hleEnd hsEnd hrOut hm1
    refine wpCall hFree <| lkTwoZoneExt_free_bytes (H := HEnd)
        (F := bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
          bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆ F) hp0 (by omega) hpNone hpBsLen
        (by unfold allocMap3 at hm1; dsimp only [vals, Arg.val]; fperm hm1) fun m2 hm2 =>
      wpCall hFree <| lkTwoZoneExt_free_bytes (H := HEnd)
        (F := bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆ F) ha0 (by omega) haNone haBsLen
        (by dsimp only [vals, Arg.val] at hm2 ⊢; fperm hm2) fun m3 hm3 =>
      wpCall hFree <| lkTwoZoneExt_free_bytes (H := HEnd) (F := F) hf0 (by omega) hfN hfBsLen
        (by dsimp only [vals, Arg.val] at hm3 ⊢; fperm hm3) fun m4 hm4 =>
      hQ rOut HEnd m4 hleEnd hsEnd hrOut hm4
  · intro Jret hJret
    by_cases hoom0 : st.oom = 0#32
    · obtain ⟨haNil, hfNil, hhr1, hres0, hresL⟩ := hDone hoom0
      have hrcEq : st.rcT T0 = rcAdd1 T0 st.res := by
        simp [LkNormTzSt.rcT, lkNormStateRc, haNil, hfNil, hoom0, hhr1, rcList_nil,
          lkNormQuadsRc_nil, rcList_cons, rcAdd_rcAdd1_right, rcAdd_zero_right]
      rw [hrcEq] at hsSt
      fsimp [wpNS]; exact jnz_ne_f hoom0 (hJret (st.ftop, st.atop, st.res, st.H) m
        ⟨hle1, by rw [ite_eq_right hres0]; exact hsSt, fun _ => hresL, hm⟩)
    · have hrcOom : st.rcT T0 = rcAdd (rcAdd T0 (lkNormQuadsRc st.fWords)) (rcList st.aWords) := by
        simp only [LkNormTzSt.rcT, lkNormStateRc, hoom0, false_and, ↓reduceIte, rcAdd_zero_right]
        rw [rcAdd_comm (rcList st.aWords), rcAdd_assoc]
      rw [hrcOom] at hsSt
      have hTleA : ∀ k q, T0 q ≤
          rcAdd (rcAdd T0 (lkNormQuadsRc st.fWords)) (rcList (st.aWords.take k)) q :=
        fun _ q => Nat.le_trans (rcAdd_le_left _ _ q) (rcAdd_le_left _ _ q)
      fsimp [wpNS]
      refine jnz_ne_t hoom0 <| wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap)
        (fun x => (x.1, ())) (fun x => x.1.toNat)
        (fun x => x.1.toNat ≤ st.atop.toNat ∧
          LkHeapLeOn (LkProtected H0 H1 T0) H1 x.2 ∧
          LkTempStateLe H0 R0 x.2
            (rcAdd (rcAdd T0 (lkNormQuadsRc st.fWords)) (rcList (st.aWords.take x.1.toNat))))
        (fun x => M3 x.2) emp
        (fun _ hLa => hLa (st.atop, st.H) m
          ⟨Nat.le_refl _, hle1, by rw [← halen, List.take_length]; exact hsSt⟩
          (by rw [sep_emp]; exact hm))
        fun _ ⟨ai, Ha⟩ m1 ⟨haiLe, hle1a, hsa⟩ hm1 iha => ?_
      rw [sep_emp] at hm1; dsimp only [M3] at haiLe hle1a hsa hm1; dsimp only [Blocks.get] at ⊢
      by_cases haPos : 0 < ai.toNat
      · have ham1 := bv64_sub1 haPos
        have hstepRc : rcAdd (rcAdd T0 (lkNormQuadsRc st.fWords))
              (rcList (st.aWords.take ai.toNat)) =
            rcAdd1 (rcAdd (rcAdd T0 (lkNormQuadsRc st.fWords))
              (rcList (st.aWords.take (ai - (1 : BitVec 64)).toNat)))
              (st.aWords[(ai - (1 : BitVec 64)).toNat]'(by omega)) := by
          rw [show ai.toNat = (ai - (1 : BitVec 64)).toNat + 1 by omega,
            rcList_take_step (by omega), rcAdd_rcAdd1_right]
        rw [hstepRc] at hsa
        fsimp [wpNS]; refine jnz_t (bv64_ult_t (by change 0 < ai.toNat; exact haPos)) (lkU64LoadAt
          (idx := ai - (1 : BitVec 64)) (ws := st.aWords) (tail := st.aTail) (by omega) (by omega)
          (sep_3of5 hm1) <| wpCall hDec <| lkTempStateLe_dec hsa hExtFr3 (sep_h5 hm1)
            fun _ Ha' m2 hsa' hlea' hm2 => ?_)
        have hle1' : LkHeapLeOn (LkProtected H0 H1 T0) H1 Ha' :=
          lkHeapLeOn_protectedLe_trans_sub hs1 (hTleA _) hle1a hlea'
        exact iha (ai - (1 : BitVec 64), Ha') m2 (by dsimp only; omega)
          ⟨by dsimp only; omega, hle1', hsa'⟩ (by rw [sep_emp]; exact sep_uh5 hm2)
      · clear iha
        have hai0 : ai.toNat = 0 := by omega
        rw [hai0, List.take_zero, rcList_nil, rcAdd_zero_right] at hsa
        fsimp [wpNS]
        refine jnz_f (bv64_ult_f (by change ¬ 0 < ai.toNat; exact haPos)) <|
          wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap) (fun x => (x.1, ()))
          (fun x => x.1.toNat)
          (fun x => x.1.toNat ≤ st.ftop.toNat ∧
            LkHeapLeOn (LkProtected H0 H1 T0) H1 x.2 ∧
            LkTempStateLe H0 R0 x.2 (rcAdd T0 (lkNormQuadsRc (st.fWords.take (4 * x.1.toNat)))))
          (fun x => M3 x.2) emp
          (fun _ hLf => hLf (st.ftop, Ha) m1
            ⟨Nat.le_refl _, hle1a, by rw [← hflen, List.take_length]; exact hsa⟩
            (by rw [sep_emp]; exact hm1))
          fun _ ⟨fi, Hf⟩ m2 ⟨hfiLe, hle1f, hsf⟩ hm2 ihf => ?_
        rw [sep_emp] at hm2; dsimp only [M3] at hfiLe hle1f hsf hm2; dsimp only [Blocks.get] at ⊢
        by_cases hfPos : 0 < fi.toNat
        · have hfm1 := bv64_sub1 hfPos
          have hsh := bv64_shl2 (k := fi - (1 : BitVec 64)) (by omega)
          have hsh3 := bv64_add3 (a := (fi - (1 : BitVec 64)) <<< (2 : Nat)) (by omega)
          have hqStep := lkNormQuadsRc_take_step (ws := st.fWords)
            (k := (fi - (1 : BitVec 64)).toNat) (by omega)
          rw [show fi.toNat = (fi - (1 : BitVec 64)).toNat + 1 by omega, hqStep] at hsf
          fsimp [wpNS]; refine jnz_t (bv64_ult_t (by change 0 < fi.toNat; exact hfPos)) <|
            wp_join_state0 (α := LkHeapMap)
              (fun Hf' m3 => LkHeapLeOn (LkProtected H0 H1 T0) H1 Hf' ∧
                LkTempStateLe H0 R0 Hf'
                  (rcAdd T0 (lkNormQuadsRc (st.fWords.take (4 * (fi - (1 : BitVec 64)).toNat)))) ∧
                M3 Hf' m3)
            (fun _ Hf' m3 ⟨hle', hsf', hm3⟩ => ihf (fi - (1 : BitVec 64), Hf') m3
              (by dsimp only; omega) ⟨by dsimp only; omega, hle',
                hsf'⟩ (by rw [sep_emp]; exact hm3))
            fun _ hJn => ?_
          fsimp [wpNS]; refine lkU64LoadAt (idx := (fi - (1 : BitVec 64)) <<< (2 : Nat))
            (ws := st.fWords) (tail := st.fTail) (by omega) (by omega) (sep_2of5 hm2) ?_
          by_cases hk2 : st.fWords[((fi - (1 : BitVec 64)) <<< (2 : Nat)).toNat]'(by omega) = 2#64
          · have hk2' : st.fWords[4 * (fi - (1 : BitVec 64)).toNat]'(by omega) = 2#64 := by
              simpa only [hsh] using hk2
            rw [ite_eq_left hk2', rcAdd_rcAdd1_right] at hsf
            have hw3Eq : st.fWords[(((fi - (1 : BitVec 64)) <<< (2 : Nat)) +
                (3 : BitVec 64)).toNat]'(by omega) =
                st.fWords[4 * (fi - (1 : BitVec 64)).toNat + 3]'(by omega) := by
              congr 1; omega
            refine jnz_p hk2 (lkU64LoadAt (idx := ((fi - (1 : BitVec 64)) <<< (2 : Nat)) +
                (3 : BitVec 64)) (ws := st.fWords) (tail := st.fTail) (by omega) (by omega)
                (sep_2of5 hm2) <| wpCall hDec <| lkTempStateLe_dec (hw3Eq ▸ hsf) hExtFr3
                  (sep_h5 hm2) fun _ Hf' m3 hsf' hlef' hm3 => ?_)
            exact hJn Hf' m3
              ⟨lkHeapLeOn_protectedLe_trans_sub hs1 (rcAdd_le_left _ _) hle1f hlef',
                hsf', sep_uh5 hm3⟩
          · have hk2' : st.fWords[4 * (fi - (1 : BitVec 64)).toNat]'(by omega) ≠ 2#64 := by
              simpa only [hsh] using hk2
            rw [ite_eq_right hk2'] at hsf
            exact jnz_np hk2 (hJn Hf m2 ⟨hle1f, hsf, hm2⟩)
        · clear ihf
          have hfi0 : fi.toNat = 0 := by omega
          rw [hfi0, Nat.mul_zero, List.take_zero, lkNormQuadsRc_nil, rcAdd_zero_right] at hsf
          fsimp [wpNS]; exact jnz_f (bv64_ult_f (by change ¬ 0 < fi.toNat; exact hfPos))
            (hJret (fi, ai, 0#64, Hf) m2 ⟨hle1f, by simp [hsf], fun h => absurd rfl h, hm2⟩)

theorem lkNormFinishMaxDec_le_wp {Γ : Env} {rt pool fcap fPtr ftop acap aPtr atop pcap pPtr
    ptop cur abase k : BitVec 64} {hasRes : BitVec 32} {H0 H1 H : LkHeapMap}
    {R0 T0 Tbase : BitVec 64 → Nat} {ext : AllocMap}
    {fRawCap aRawCap pRawCap : Nat} {aBelow : List (BitVec 64)}
    {topArgs : List (LkLevel × BitVec 64)} {aTail : List UInt8}
    {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jloop : J13} {Jret : Cont [i64, i64, i64, i32]}
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hFinish : Γ.Has "lk_level_finish_max" lkLevelFinishMaxLeSpec)
    (hs1 : LkTempStateLe H0 R0 H1 T0) (hle1 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H)
    (hT0Le : ∀ q, T0 q ≤ Tbase q)
    (hsCur : LkTempStateLe H0 R0 H (rcAdd Tbase (rcList (topArgs.map Prod.snd))))
    (hExtFr : LkExtFramed (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap)
      (region aPtr aRawCap ⋆ F))
    (habase : aBelow.length = abase.toNat) (hatop : aBelow.length + topArgs.length = atop.toNat)
    (haRawLt : aRawCap < 2 ^ 64)
    (haTot : 8 * (aBelow.length + topArgs.length) + aTail.length = aRawCap)
    (hkLt : k.toNat < 2 ^ 60)
    (hargsOk : ∀ e ∈ topArgs, LiveLevelIn H e.2 e.1)
    (hargsNb : ∀ e ∈ topArgs, LkLevelNatsBound e.1)
    (hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆
      bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆ F) m0)
    (hOom : ∀ H' aTail' m',
      LkHeapLeOn (LkProtected H0 H Tbase) H H' →
      LkHeapLeOn (LkProtected H0 H1 T0) H1 H' →
      LkTempStateLe H0 R0 H' Tbase →
      8 * aBelow.length + aTail'.length = aRawCap →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆
        bytes aPtr (bytes64 aBelow ++ aTail') ⋆ F) m' →
      Jloop (fcap, fPtr, ftop - (1 : BitVec 64), acap, aPtr, abase, pcap, pPtr, ptop, cur, hasRes,
        0#64, 1#32, ()) m')
    (hOk : ∀ out H' aTail' m',
      LkHeapLeOn (LkProtected H0 H Tbase) H H' →
      LkHeapLeOn (LkProtected H0 H1 T0) H1 H' →
      out ≠ 0#64 →
      LkTempStateLe H0 R0 H' (rcAdd1 Tbase out) →
      LiveLevelIn H' out (lkFinishMaxLex (topArgs.map Prod.fst) k.toNat) →
      8 * aBelow.length + aTail'.length = aRawCap →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆
        bytes aPtr (bytes64 aBelow ++ aTail') ⋆ F) m' →
      Jret (ftop - (1 : BitVec 64), abase, out, 0#32, ()) m') :
    wp Γ Q X (eNormFinishMaxDec rt pool fcap fPtr ftop acap aPtr atop pcap pPtr ptop
      cur abase k hasRes 0#32 Jloop Jret) m0 := by
  have hcnt := bv64_sub_nat (a := atop) (b := abase) (by omega)
  have hfitA : 8 * (aBelow.length + (topArgs.map Prod.snd).length) + aTail.length ≤ 2 ^ 64 := by
    rw [List.length_map]; omega
  have hsp := lkU64SliceSplit (base := aPtr) (pref := aBelow) (mid := topArgs.map Prod.snd)
    (tail := aTail)
    (F := LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap) ⋆ F) hfitA (by fperm hm0)
  have haddrA : aPtr + abase * (8 : BitVec 64) = aPtr + BitVec.ofNat 64 (8 * aBelow.length) := by
    rw [Core.ProofsCoreAlgLevel.bv64_mul8_eq abase (by omega), habase]
  let ext3 := allocMap3 ext fPtr fRawCap aPtr aRawCap pPtr pRawCap
  let Frest := bytes aPtr (bytes64 aBelow) ⋆
    bytes (aPtr + BitVec.ofNat 64 (8 * (aBelow.length + (topArgs.map Prod.snd).length))) aTail ⋆ F
  have hExtFrSlice : LkExtFramed ext3 (region (aPtr + abase * (8 : BitVec 64))
      (8 * (topArgs.map Prod.snd).length) ⋆ Frest) := by
    intro q c hqc mF hmF
    rw [haddrA] at hmF
    have hreg : (region aPtr aRawCap ⋆ F) mF := by
      have hm1 : (region aPtr (8 * aBelow.length) ⋆
          region (aPtr + BitVec.ofNat 64 (8 * aBelow.length))
            (8 * (topArgs.map Prod.snd).length) ⋆
          region (aPtr + BitVec.ofNat 64 (8 * (aBelow.length + (topArgs.map Prod.snd).length)))
            aTail.length ⋆ F) mF := by
        dsimp only [Frest] at hmF
        have hperm1 : (bytes aPtr (bytes64 aBelow) ⋆
            (region (aPtr + BitVec.ofNat 64 (8 * aBelow.length))
              (8 * (topArgs.map Prod.snd).length) ⋆
            bytes (aPtr + BitVec.ofNat 64 (8 * (aBelow.length + (topArgs.map Prod.snd).length)))
              aTail ⋆ F)) mF := by fperm hmF
        have hreg1 : (region aPtr (8 * aBelow.length) ⋆
            (region (aPtr + BitVec.ofNat 64 (8 * aBelow.length))
              (8 * (topArgs.map Prod.snd).length) ⋆
            bytes (aPtr + BitVec.ofNat 64 (8 * (aBelow.length + (topArgs.map Prod.snd).length)))
              aTail ⋆ F)) mF := sep_mono
          (fun _ hb => by rw [← bytes64_length aBelow]; exact bytes_to_region hb) hperm1
        have hperm2 : (bytes (aPtr + BitVec.ofNat 64
              (8 * (aBelow.length + (topArgs.map Prod.snd).length))) aTail ⋆
            (region aPtr (8 * aBelow.length) ⋆
            region (aPtr + BitVec.ofNat 64 (8 * aBelow.length))
              (8 * (topArgs.map Prod.snd).length) ⋆ F)) mF := by fperm hreg1
        have hreg2 := sep_mono (fun _ hb => bytes_to_region hb) hperm2
        fperm hreg2
      have hsp1 := region_split (a := aPtr) (n1 := 8 * aBelow.length)
        (n2 := 8 * (topArgs.map Prod.snd).length) (by rw [List.length_map]; omega)
      have hsp2 := region_split (a := aPtr)
        (n1 := 8 * aBelow.length + 8 * (topArgs.map Prod.snd).length)
        (n2 := aTail.length) (by rw [List.length_map]; omega)
      have hm2 : (region aPtr (8 * aBelow.length + 8 * (topArgs.map Prod.snd).length) ⋆
          region (aPtr + BitVec.ofNat 64 (8 * (aBelow.length + (topArgs.map Prod.snd).length)))
            aTail.length ⋆ F) mF := by
        rw [hsp1]; fperm hm1
      have hsum : 8 * aBelow.length + 8 * (topArgs.map Prod.snd).length =
          8 * (aBelow.length + (topArgs.map Prod.snd).length) := by omega
      have htotEq : 8 * aBelow.length + 8 * (topArgs.map Prod.snd).length + aTail.length =
          aRawCap := by rw [List.length_map]; omega
      rw [hsum] at hm2; rw [← htotEq, hsp2, hsum]; fperm hm2
    exact hExtFr q c hqc mF hreg
  fsimp [wpNS]
  refine wpCall hFinish ⟨H0, H, R0, rcAdd Tbase (rcList (topArgs.map Prod.snd)), ext3,
    topArgs.map Prod.fst, topArgs.map Prod.snd, Frest, hsCur, hExtFrSlice,
    by dsimp only [vals, Arg.val]; rw [List.length_map, hcnt]; omega,
    by dsimp only [vals, Arg.val]; rw [List.length_map, hcnt]; omega,
    by rw [List.length_map]; omega, hkLt,
    (fun l hl => let ⟨e, he, hEq⟩ := List.mem_map.mp hl; hEq ▸ hargsNb e he),
    fun idx hkp hkl => by
      rw [List.getElem_map, List.getElem_map]
      refine ⟨hargsOk _ (List.getElem_mem _), lkProtected_of_T ?_⟩
      exact Nat.lt_of_lt_of_le
        (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) (List.getElem_mem _)))
        (rcAdd_le_right _ _ _),
    by dsimp only [vals, Arg.val, ext3, Frest]; rw [haddrA]; fperm hsp,
    fun out H2 ptrs' m1 hleH2 hs2 hplen' hperm hm1 hout => ?_⟩
  dsimp only [vals, Arg.val, ext3, Frest] at hm1 hout; rw [haddrA] at hm1
  have hplen_eq : ptrs'.length = topArgs.length := by rw [List.length_map] at hplen'; exact hplen'
  have hmerge1 : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext3 ⋆
      bytes aPtr (bytes64 (aBelow ++ ptrs') ++ aTail) ⋆ F) m1 := by
    have h := lkU64SliceMerge (base := aPtr) (pref := aBelow) (mid' := ptrs') (tail := aTail)
      (F := LkTwoZoneExtInv rt H2 LkPersistMap.empty ext3 ⋆ F) (m := m1)
      (by omega) (by rw [hplen_eq]; rw [List.length_map] at hm1; fperm hm1)
    fperm h
  have htot' : 8 * (aBelow ++ ptrs').length + aTail.length = aRawCap := by
    simp [List.length_append, hplen_eq]; omega
  let Tout : BitVec 64 → Nat := if out = 0#64 then Tbase else rcAdd1 Tbase out
  have hhs2Eq : (if out = 0#64 then rcAdd Tbase (rcList (topArgs.map Prod.snd))
      else rcAdd1 (rcAdd Tbase (rcList (topArgs.map Prod.snd))) out) =
      rcAdd Tout (rcList ptrs') := by
    rw [rcList_perm hperm]; dsimp only [Tout]; split
    · rfl
    · rw [rcAdd_rcAdd1_left]
  rw [hhs2Eq] at hs2
  have hExtFrM : LkExtFramed ext3 (bytes aPtr (bytes64 (aBelow ++ ptrs') ++ aTail) ⋆ F) :=
    lkExtFramed_perm (fun _ hm => sep_mono (fun _ hb => by
      rw [show aRawCap = (bytes64 (aBelow ++ ptrs') ++ aTail).length by
        rw [List.length_append, bytes64_length]; omega]
      exact bytes_to_region hb) hm) hExtFr
  have hTbaseLeTout : ∀ q, Tbase q ≤ Tout q := fun q => by
    dsimp only [Tout]; split
    · exact Nat.le_refl _
    · exact rc_le_add1 Tbase out q
  have hstep12 := lkProtectedLe_step hsCur (rcAdd_le_left _ _) hleH2
  have hle12 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H2 :=
    lkHeapLeOn_protectedLe_trans_sub hs1 (fun q => Nat.le_trans (hT0Le q) (rcAdd_le_left _ _ q))
      hle1 hleH2
  refine wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap)
    (fun x => (x.1, ())) (fun x => atop.toNat - x.1.toNat)
    (fun x => abase.toNat ≤ x.1.toNat ∧ x.1.toNat ≤ atop.toNat ∧
      LkHeapLeOn (LkProtected H0 H2 Tout) H2 x.2 ∧
      LkTempStateLe H0 R0 x.2 (rcAdd Tout (rcList (ptrs'.drop (x.1.toNat - abase.toNat)))))
    (fun x => LkTwoZoneExtInv rt x.2 LkPersistMap.empty ext3 ⋆
      bytes aPtr (bytes64 (aBelow ++ ptrs') ++ aTail) ⋆ F) emp
    (fun _ hLd => hLd (abase, H2) m1
      ⟨Nat.le_refl _, by dsimp only; omega, LkHeapLeOn.refl _ H2,
        by simp only [Nat.sub_self, List.drop_zero]; exact hs2⟩
      (by rw [sep_emp]; exact hmerge1))
    fun _ ⟨di, Hd⟩ m2 ⟨hdiGe, hdiLe, hle2d, hsd⟩ hm2 ihd => ?_
  rw [sep_emp] at hm2; dsimp only at hdiGe hdiLe hle2d hsd hm2; dsimp only [Blocks.get] at ⊢
  by_cases hlt : di.toNat < atop.toNat
  · have hd1 := bv64_add1 (a := di) (by omega)
    have hidxLt : di.toNat - abase.toNat < ptrs'.length := by omega
    have hgetEq : (aBelow ++ ptrs')[di.toNat]'(by simp [List.length_append, hplen_eq]; omega) =
        ptrs'[di.toNat - abase.toNat]'hidxLt := by
      rw [List.getElem_append_right (by omega)]; congr 1; omega
    have hdropStep : ptrs'.drop (di.toNat - abase.toNat) =
        (ptrs'[di.toNat - abase.toNat]'hidxLt) :: ptrs'.drop (di.toNat - abase.toNat + 1) :=
      List.drop_eq_getElem_cons hidxLt
    rw [hdropStep, rcList_cons, rcAdd_rcAdd1_right, ← hgetEq] at hsd
    fsimp [wpNS]; refine jnz_t (bv64_ult_t hlt) <|
      lkU64LoadAt (idx := di) (ws := aBelow ++ ptrs') (tail := aTail)
        (by simp [List.length_append, hplen_eq]; omega) (by omega) (sep_2of3 hm2) <|
      wpCall hDec <| lkTempStateLe_dec hsd hExtFrM (sep_h3 hm2) fun _ Hd' m3 hsd' hled' hm3 => ?_
    have hle2' : LkHeapLeOn (LkProtected H0 H2 Tout) H2 Hd' := by
      have hsub := (lkProtectedLe_step hs2 (rcAdd_le_left _ _) (LkHeapLeOn.refl _ H2)).2.1
      have hhs2Out : LkTempStateLe H0 R0 H2 (rcAdd Tout (rcList ptrs')) := hs2
      have hle2d' : LkHeapLeOn (LkProtected H0 H2 Tout) H2 Hd := hle2d
      have hsub2d : ∀ p, LkProtected H0 H2 Tout p → LkProtected H0 Hd Tout p := fun p hp =>
        hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
          (liveFootprint_reach hhs2Out.2.2.1 fun q hq => hhs2Out.2.2.2.1 q
            (Nat.lt_of_lt_of_le hq (rcAdd_le_left _ _ q)))
          (LkHeapLeOn.anti (fun _ h => Or.inr h) hle2d')
          (fun _ hr => TwoZoneReach.root hr) p hR)
      exact LkHeapLeOn.trans hle2d'
        (LkHeapLeOn.anti (fun p hp => lkProtected_mono_T (rcAdd_le_left _ _) (hsub2d p hp)) hled')
    exact ihd (di + (1 : BitVec 64), Hd') m3 (by dsimp only; omega)
      ⟨by dsimp only; omega, by dsimp only; omega, hle2',
        by dsimp only; rw [show (di + (1 : BitVec 64)).toNat - abase.toNat =
          di.toNat - abase.toNat + 1 by omega]; exact hsd'⟩
      (by rw [sep_emp]; exact sep_uh3 hm3)
  · clear ihd; let aTail' := bytes64 ptrs' ++ aTail
    have haTail'Len : 8 * aBelow.length + aTail'.length = aRawCap := by
      simp [aTail', List.length_append, bytes64_length, hplen_eq]; omega
    have hm2' : (LkTwoZoneExtInv rt Hd LkPersistMap.empty ext3 ⋆
        bytes aPtr (bytes64 aBelow ++ aTail') ⋆ F) m2 := by
      simpa only [aTail', bytes64_append, List.append_assoc] using hm2
    have hdropNil : ptrs'.drop (di.toNat - abase.toNat) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdropNil, rcList_nil, rcAdd_zero_right] at hsd
    have hleHd : LkHeapLeOn (LkProtected H0 H Tbase) H Hd :=
      LkHeapLeOn.trans hstep12.1
        (LkHeapLeOn.anti (fun p hp => lkProtected_mono_T hTbaseLeTout (hstep12.2.1 p hp)) hle2d)
    have hle1d : LkHeapLeOn (LkProtected H0 H1 T0) H1 Hd :=
      lkHeapLeOn_protectedLe_trans_sub hs1 (fun q => Nat.le_trans (hT0Le q) (hTbaseLeTout q))
        hle12 hle2d
    fsimp [wpNS]; refine jnz_f (bv64_ult_f hlt) ?_
    by_cases hout0 : out = 0#64
    · subst hout0; dsimp only [Tout] at hsd; rw [ite_eq_left rfl] at hsd
      exact jnz_p rfl (hOom Hd aTail' m2 hleHd hle1d hsd haTail'Len hm2')
    · dsimp only [Tout] at hsd hle2d; rw [ite_eq_right hout0] at hsd hle2d
      have houtReal : LiveLevelIn Hd out (lkFinishMaxLex (topArgs.map Prod.fst) k.toNat) := by
        have hpos : 0 < rcAdd1 Tbase out out := rcAdd1_self_pos Tbase out
        exact liveLevelIn_mono_on hle2d
          (fun a b ha he => ha.elim (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs2).2 a b h0 he))
            (fun hR => Or.inr (TwoZoneReach.step hR he)))
          (lkProtected_of_T hpos) (hout hout0)
      exact jnz_np hout0 (hOk out Hd aTail' m2 hleHd hle1d hout0 hsd houtReal haTail'Len hm2')

theorem lkNormPendPushMax_le_wp {Γ : Env} {rt fPtr aPtr pPtr' pm1 item : BitVec 64}
    {H0 H : LkHeapMap} {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap}
    {fCap aCap pRawCap' : Nat} {l1 l2 orig : LkLevel}
    {pBelow : List (BitVec 64)} {pInit pend0 : List (LkLevel × BitVec 64)} {pTail' : List UInt8}
    {F : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : BitVec 64 → Expr Val Cont [i64]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hs : LkTempStateLe H0 R0 H T)
    (hitem : LiveLevelIn H item (.max l1 l2) ∧ LkProtected H0 H T0 item ∧
      lkLevelSize (.max l1 l2) ≤ lkLevelSize orig)
    (hpm1Len : (pBelow ++ pInit.map Prod.snd).length = pm1.toNat) (hpm1Cap : pm1.toNat + 2 < 2 ^ 64)
    (h16 : 16 ≤ pTail'.length) (hrawLt' : pRawCap' < 2 ^ 64)
    (htot' : 8 * (pBelow ++ pInit.map Prod.snd).length + pTail'.length = pRawCap')
    (hreal : ∀ e ∈ pInit ++ [(.max l1 l2, item)],
      LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig)
    (hred : lkReduceMax (lkNormPendFlat (pInit ++ [(.max l1 l2, item)])) =
      lkReduceMax (lkNormPendFlat pend0))
    (hm2 : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
      bytes pPtr' (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail') ⋆ F) m2)
    (hK : ∀ s1 s0 m4, ((pm1 + (1 : BitVec 64)) + (1 : BitVec 64)).toNat = pm1.toNat + 2 →
      8 * (pBelow.length + (pInit ++ [(l2, s1), (l1, s0)]).length) + (pTail'.drop 16).length =
        pRawCap' →
      (∀ e ∈ pInit ++ [(l2, s1), (l1, s0)],
        LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧ lkLevelSize e.1 ≤ lkLevelSize orig) →
      lkReduceMax (lkNormPendFlat (pInit ++ [(l2, s1), (l1, s0)])) =
        lkReduceMax (lkNormPendFlat pend0) →
      lkNormPendWork (pInit ++ [(l2, s1), (l1, s0)]) <
        lkNormPendWork (pInit ++ [(.max l1 l2, item)]) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 (pBelow ++ (pInit ++ [(l2, s1), (l1, s0)]).map Prod.snd) ++
          pTail'.drop 16) ⋆ F) m4 →
      wp Γ Q X (k ((pm1 + (1 : BitVec 64)) + (1 : BitVec 64))) m4) :
    wp Γ Q X (eNormPendPushMax pPtr' pm1 item k) m2 := by
  fsimp [wpNS]
  refine wpCall hGet <| lkTwoZoneExt_level_max_rhsLe hs (sep_h3 hm2) hitem.1 hitem.2.1
    fun s1 hs1 hs1P => lkU64Push1 (ws := pBelow ++ pInit.map Prod.snd) (top := pm1) (w := s1)
      hpm1Len (by omega) (by omega) (sep_2of3 hm2) fun m3 hm3 => ?_
  have hpt1 := bv64_add1 (a := pm1) (by omega)
  have hpt2 := bv64_add1 (a := pm1 + (1 : BitVec 64)) (by omega)
  fsimp [wpNS]
  refine wpCall hGet <| lkTwoZoneExt_level_max_lhsLe hs
    (by fperm hm3 : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
      (bytes pPtr' (bytes64 ((pBelow ++ pInit.map Prod.snd) ++ [s1]) ++ pTail'.drop 8) ⋆ F)) m3)
    hitem.1 hitem.2.1 fun s0 hs0 hs0P =>
    lkU64Push1 (ws := (pBelow ++ pInit.map Prod.snd) ++ [s1])
      (top := pm1 + (1 : BitVec 64)) (w := s0)
      (by rw [List.length_append, List.length_singleton, hpm1Len, hpt1])
      (by simp [List.length_drop]; omega)
      (by rw [List.length_append, List.length_singleton, List.length_drop]; omega) hm3
      fun m4 hm4 => ?_
  have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
      bytes pPtr' (bytes64 (pBelow ++ (pInit ++ [(l2, s1), (l1, s0)]).map Prod.snd) ++
        pTail'.drop 16) ⋆ F) m4 := by
    rw [List.drop_drop] at hm4; simp only [List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append] at hm4 ⊢; fperm hm4
  have hszOrig : lkLevelSize (.max l1 l2) ≤ lkLevelSize orig := hitem.2.2
  simp only [lkLevelSize] at hszOrig
  refine hK s1 s0 m4 (by omega) (by simp [List.length_drop] at htot' ⊢; omega) (fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact hreal e (List.mem_append_left _ h1)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact ⟨hs1, hs1P, by dsimp; omega⟩
        · exact ⟨hs0, hs0P, by dsimp; omega⟩)
    (by rw [← hred, show pInit ++ [(l2, s1), (l1, s0)] = (pInit ++ [(l2, s1)]) ++ [(l1, s0)]
          by simp, lkNormPendFlat_snoc, lkNormPendFlat_snoc, lkNormPendFlat_snoc,
          ← List.append_assoc]
        exact lkReduceMax_append_congr (lkReduceMax_flatten_norm_max l1 l2).symm rfl)
    (by simp only [lkNormPendWork_append, lkNormPendWork, lkNormWork]; omega) hm4'

abbrev eNormPendDrainDescTz (rt pbase pcap0 pPtr0 ptop0 cur0 : BitVec 64) (oom0 : BitVec 32)
    (Jout : Cont [i64, i64, i64, i64, i32]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64]]) (fun Jp => Blocks.cons (fun p =>
    nCmp64 CmpOp.ugt (Arg.var p.2.2.1) (Arg.var pbase) fun cgt =>
    Expr.jnz (Arg.var cgt)
      (nBin64 (OpCode.sub i64) (Arg.var p.2.2.1) (Arg.imm 1) fun pm1 =>
        nLdIdx8 (Arg.var p.2.1) (Arg.var pm1) fun item =>
        let jOom := Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var pm1, Arg.var cur0,
          Arg.imm 1, ())
        let jItem := Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var pm1, Arg.var item,
          Arg.var oom0, ())
        nBin64 (OpCode.and i64) (Arg.var item) (Arg.imm 1) fun b1 =>
        nCmp64 CmpOp.eq (Arg.var b1) (Arg.imm 0) fun cns =>
        Expr.jnz (Arg.var cns)
          (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var item, ()) fun tg =>
            nCmp32 CmpOp.eq (Arg.var tg.1) (Arg.imm 2) fun cmx =>
            Expr.jnz (Arg.var cmx)
              (Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun pg =>
                eNormPendPushMax pg.2.1 pm1 item fun pt2 =>
                  Expr.jump Jp.1 (Arg.var pg.1, Arg.var pg.2.1, Arg.var pt2, ())) Blocks.nil)
                fun Jg => eGrowU64Plus2 rt p.1 p.2.1 pm1 jOom jOom
                  (fun nc np => Expr.jump Jg.1 (Arg.var nc, Arg.var np, Arg.var oom0, ()))) jItem)
          jItem)
      (Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var cur0,
        Arg.var oom0, ())))
    Blocks.nil) fun Jp => Expr.jump Jp.1 (Arg.var pcap0, Arg.var pPtr0, Arg.var ptop0, ())

theorem lkNormPendDrainDesc_le_wp {Γ : Env} {rt pbase pcap0 pPtr0 ptop0 cur0 fPtr aPtr : BitVec 64}
    {H0 H : LkHeapMap} {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap}
    {fCap aCap pRawCap0 : Nat} {orig : LkLevel} {pBelow : List (BitVec 64)}
    {pend0 : List (LkLevel × BitVec 64)} {pTail0 : List UInt8}
    {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jout : Cont [i64, i64, i64, i64, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hs : LkTempStateLe H0 R0 H T)
    (hfresh0 : Alloc3Fresh ext fPtr aPtr pPtr0) (hpbase : pBelow.length = pbase.toNat)
    (hptop0 : pBelow.length + pend0.length = ptop0.toNat) (hne0 : pend0 ≠ [])
    (htopLe0 : ptop0.toNat ≤ pcap0.toNat) (hcapPos0 : 0 < pcap0.toNat)
    (hcapLe0 : pcap0.toNat ≤ 0x01000000) (hrawGe0 : 8 * pcap0.toNat ≤ pRawCap0)
    (hrawLt0 : pRawCap0 < 2 ^ 64)
    (htot0 : 8 * (pBelow.length + pend0.length) + pTail0.length = pRawCap0)
    (hreal0 : ∀ e ∈ pend0, LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
      lkLevelSize e.1 ≤ lkLevelSize orig)
    (hnb0 : ∀ e ∈ pend0, LkLevelNatsBound e.1)
    (hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fCap aPtr aCap pPtr0 pRawCap0) ⋆
      bytes pPtr0 (bytes64 (pBelow ++ pend0.map Prod.snd) ++ pTail0) ⋆ F) m0)
    (hOom : ∀ pcap' pPtr' ptop' pRawCap' pWords' pTail' m', Alloc3Fresh ext fPtr aPtr pPtr' →
      pWords'.length = ptop'.toNat → ptop'.toNat ≤ pcap'.toNat → 0 < pcap'.toNat →
      pcap'.toNat ≤ 0x01000000 → 8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * pWords'.length + pTail'.length = pRawCap' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 pWords' ++ pTail') ⋆ F) m' →
      Jout (pcap', pPtr', ptop', cur0, 1#32, ()) m')
    (hOk : ∀ pcap' pPtr' ptop' item itemLvl pRawCap' pend' pTail' m',
      Alloc3Fresh ext fPtr aPtr pPtr' → pBelow.length + pend'.length = ptop'.toNat →
      ptop'.toNat ≤ pcap'.toNat → 0 < pcap'.toNat → pcap'.toNat ≤ 0x01000000 →
      8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * (pBelow.length + pend'.length) + pTail'.length = pRawCap' →
      LiveLevelIn H item itemLvl → LkProtected H0 H T0 item →
      lkLevelSize itemLvl ≤ lkLevelSize orig → LkLevelNatsBound itemLvl →
      (∀ e ∈ pend', LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
        lkLevelSize e.1 ≤ lkLevelSize orig) →
      (∀ e ∈ pend', LkLevelNatsBound e.1) →
      lkReduceMax (lkFlattenMax (lkLevelNormalizeLex itemLvl) ++ lkNormPendFlat pend') =
        lkReduceMax (lkNormPendFlat pend0) →
      (1 + lkNormWork itemLvl) + lkNormPendWork pend' + 1 ≤ lkNormPendWork pend0 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 (pBelow ++ pend'.map Prod.snd) ++ pTail') ⋆ F) m' →
      Jout (pcap', pPtr', ptop', item, 0#32, ()) m') :
    wp Γ Q X (eNormPendDrainDescTz rt pbase pcap0 pPtr0 ptop0 cur0 0#32 Jout) m0 := by
  have hcs := lkTempStateLe_objWf_csSz hs
  refine wp_while_record (ts := [i64, i64, i64])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Nat × List (LkLevel × BitVec 64) × List UInt8)
    (fun st => (st.1, st.2.1, st.2.2.1, ())) (fun st => lkNormPendWork st.2.2.2.2.1)
    (fun st => let (pcap, pPtr, ptop, pRawCap, pend, pTail) := st
      Alloc3Fresh ext fPtr aPtr pPtr ∧ pend ≠ [] ∧ pBelow.length + pend.length = ptop.toNat ∧
      ptop.toNat ≤ pcap.toNat ∧ 0 < pcap.toNat ∧ pcap.toNat ≤ 0x01000000 ∧
      8 * pcap.toNat ≤ pRawCap ∧ pRawCap < 2 ^ 64 ∧
      8 * (pBelow.length + pend.length) + pTail.length = pRawCap ∧
      (∀ e ∈ pend, LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
        lkLevelSize e.1 ≤ lkLevelSize orig) ∧
      (∀ e ∈ pend, LkLevelNatsBound e.1) ∧
      lkReduceMax (lkNormPendFlat pend) = lkReduceMax (lkNormPendFlat pend0) ∧
      lkNormPendWork pend ≤ lkNormPendWork pend0)
    (fun st => LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMap3 ext fPtr fCap aPtr aCap st.2.1 st.2.2.2.1) ⋆
      bytes st.2.1 (bytes64 (pBelow ++ st.2.2.2.2.1.map Prod.snd) ++ st.2.2.2.2.2) ⋆ F) emp
    (fun _ hL => hL (pcap0, pPtr0, ptop0, pRawCap0, pend0, pTail0) m0
      ⟨hfresh0, hne0, hptop0, htopLe0, hcapPos0, hcapLe0, hrawGe0, hrawLt0, htot0, hreal0, hnb0,
        rfl, Nat.le_refl _⟩ (by rw [sep_emp]; exact hm0))
    fun _ ⟨pcap, pPtr, ptop, pRawCap, pend, pTail⟩ m1
      ⟨hfresh, hne, hptop, htopLe, hcapPos, hcapLe, hrawGe, hrawLt, htot, hreal, hnb, hred, hwk⟩
      hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get] at ⊢
  dsimp only at hfresh hne hptop htopLe hcapPos hcapLe hrawGe hrawLt htot hreal hnb hred hwk hm1
  obtain ⟨pInit, ⟨lvl, item⟩, rfl⟩ := list_exists_snoc hne
  have hgt : pbase.toNat < ptop.toNat := by simp at hptop; omega
  have hpm1 := bv64_sub1 (a := ptop) (by omega)
  have hpopLen : (pBelow ++ pInit.map Prod.snd).length + 1 = ptop.toNat := by simp at hptop ⊢; omega
  have hpopEq : pBelow ++ (pInit ++ [(lvl, item)]).map Prod.snd =
      (pBelow ++ pInit.map Prod.snd) ++ [item] := by simp [List.append_assoc]
  have hm1' : (bytes pPtr (bytes64 ((pBelow ++ pInit.map Prod.snd) ++ [item]) ++ pTail) ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆ F)) m1 := by
    rw [← hpopEq]; fperm hm1
  fsimp [wpNS]; refine jnz_t (bv64_ult_t hgt) <| lkU64PopLoad hpopLen
    (by simp [List.length_append, List.length_map] at htot ⊢; omega) hm1' fun hm1p => ?_
  let pTail1 := Int.toBytes 8 item.toInt ++ pTail
  have htail1Len : 8 * (pBelow.length + pInit.length) + pTail1.length = pRawCap := by
    simp only [pTail1, List.length_append, Int.toBytes_length]
    simp only [List.length_append, List.length_singleton] at htot; omega
  have hm1p' : (LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
      bytes pPtr (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail1) ⋆ F) m1 := by fperm hm1p
  have hitem := hreal (lvl, item) (by simp)
  have hitemNb : LkLevelNatsBound lvl := hnb (lvl, item) (by simp)
  have hdone : ∀ (hl : lkLevelSize lvl ≤ lkLevelSize orig),
      Jout (pcap, pPtr, ptop - (1 : BitVec 64), item, 0#32, ()) m1 := fun hl =>
    hOk pcap pPtr (ptop - (1 : BitVec 64)) item lvl pRawCap pInit pTail1 m1 hfresh
      (by simp at hptop; omega) (by omega) hcapPos hcapLe hrawGe hrawLt htail1Len hitem.1 hitem.2.1
      hl hitemNb (fun e he => hreal e (List.mem_append_left _ he))
      (fun e he => hnb e (List.mem_append_left _ he))
      (by rw [← lkNormPendFlat_snoc]; exact hred)
      (by rw [lkNormPendWork_append] at hwk; simp [lkNormPendWork] at hwk; omega) hm1p'
  cases hlv : lvl with
  | zero =>
    clear ih; exact jnz_np ((isTaggedScalar_iff_and1_ne item).mp
      ((liveLevelIn_zero_iff_tz (hlv ▸ hitem.1)).2.mpr rfl)) (hdone (hlv ▸ hitem.2.2))
  | succ _ | imax _ _ | param _ | mvar _ =>
    have hns : isTaggedScalar item = false := Bool.eq_false_iff.mpr fun h => by
      have := (liveLevelIn_zero_iff_tz (hlv ▸ hitem.1)).2.mp h; cases this
    clear ih; refine jnz_p ((isTaggedScalar_false_iff_and1_eq item).mp hns) <|
      wpCall hTag <| lkTwoZoneExt_level_tag hcs (sep_h3 hm1p') (hlv ▸ hitem.1) ?_
    fsimp [wpNS]; dsimp only [lkLevelTag]; exact jnz_np (by decide) (hdone (hlv ▸ hitem.2.2))
  | max l1 l2 =>
    subst hlv; have hns : isTaggedScalar item = false := Bool.eq_false_iff.mpr fun h => by
      have := (liveLevelIn_zero_iff_tz hitem.1).2.mp h; cases this
    have hOom1 : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty
          (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
        bytes pPtr (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail1) ⋆ F) m' →
        Jout (pcap, pPtr, ptop - (1 : BitVec 64), cur0, 1#32, ()) m' := fun m' hm' =>
      hOom pcap pPtr (ptop - (1 : BitVec 64)) pRawCap (pBelow ++ pInit.map Prod.snd) pTail1 m'
        hfresh (by simp at hptop ⊢; omega) (by omega) hcapPos hcapLe hrawGe hrawLt
        (by simp [List.length_append, List.length_map]; exact htail1Len) hm'
    refine jnz_p ((isTaggedScalar_false_iff_and1_eq item).mp hns) <|
      wpCall hTag <| lkTwoZoneExt_level_tag hcs (sep_h3 hm1p') hitem.1 ?_
    fsimp [wpNS]; refine jnz_p rfl <| wp_fwd_join fun Jg hJg =>
      lkTwoZoneExt_growU64Plus2_wp hRealloc hfresh (by simp at hptop ⊢; omega) hcapPos hcapLe
        (by omega) hrawGe hrawLt (by simp [List.length_append, List.length_map]; exact htail1Len)
        hm1p' (hOom1 m1 hm1p') hOom1
        fun pcap' pPtr' pRawCap' pTail' m2 hfresh' hle2 hcapPos' hcapLe' hrawGe' hrawLt' htot'
          h16 hm2 => hJg _ m2 <| lkNormPendPushMax_le_wp hGet hs hitem
            (by simp at hptop ⊢; omega) (by omega) h16 hrawLt' htot' hreal hred hm2
            fun s1 s0 m4 hpt2 htot4 hreal4 hred4 hmeas hm4' =>
            ih (pcap', pPtr', ((ptop - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64),
              pRawCap', pInit ++ [(l2, s1), (l1, s0)], pTail'.drop 16) m4
              (by dsimp only; exact hmeas)
              ⟨hfresh', by simp, by simp at hptop ⊢; omega, by omega, hcapPos', hcapLe', hrawGe',
                hrawLt', htot4, hreal4, fun e he => by
                  rcases List.mem_append.mp he with h1 | h2
                  · exact hnb e (List.mem_append_left _ h1)
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                    rcases h2 with rfl | rfl
                    · exact hitemNb.2
                    · exact hitemNb.1,
                hred4, by omega⟩ (by rw [sep_emp]; exact hm4')

abbrev eNormPendDrainAscTz (rt pbase pcap0 pPtr0 ptop0 cur0 : BitVec 64)
    (hasRes0 oom0 : BitVec 32) (Jout : Cont [i64, i64, i64, i64, i32, i32, i32]) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i32, i32]]) (fun Jp => Blocks.cons (fun p =>
    let jExit := Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var p.2.2.2.1,
      Arg.var p.2.2.2.2.1, Arg.var oom0, Arg.var p.2.2.2.2.2.1, ())
    nCmp64 CmpOp.ugt (Arg.var p.2.2.1) (Arg.var pbase) fun cgt =>
    Expr.jnz (Arg.var cgt) (nCmp32 CmpOp.eq (Arg.var p.2.2.2.2.2.1) (Arg.imm 0) fun cfn =>
      Expr.jnz (Arg.var cfn) (nCmp32 CmpOp.eq (Arg.var oom0) (Arg.imm 0) fun coom =>
        Expr.jnz (Arg.var coom)
          (nBin64 (OpCode.sub i64) (Arg.var p.2.2.1) (Arg.imm 1) fun pm1 =>
            nLdIdx8 (Arg.var p.2.1) (Arg.var pm1) fun item =>
            let jOom := Expr.jump Jout (Arg.var p.1, Arg.var p.2.1, Arg.var pm1,
              Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.imm 1, Arg.var p.2.2.2.2.2.1, ())
            Expr.group (sig := [[i64, i64, i64, i64, i32, i32, i32]]) (fun _ => Blocks.cons
              (fun q => Expr.jump Jp.1 (Arg.var q.1, Arg.var q.2.1, Arg.var q.2.2.1,
                Arg.var q.2.2.2.1, Arg.var q.2.2.2.2.1, Arg.var q.2.2.2.2.2.2.1, ())) Blocks.nil)
              fun Jnext =>
            let jFound := Expr.jump Jnext.1 (Arg.var p.1, Arg.var p.2.1, Arg.var pm1,
              Arg.var item, Arg.imm 0, Arg.var oom0, Arg.imm 1, ())
            nBin64 (OpCode.and i64) (Arg.var item) (Arg.imm 1) fun b1 =>
            nCmp64 CmpOp.eq (Arg.var b1) (Arg.imm 0) fun cns =>
            Expr.jnz (Arg.var cns)
              (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var item, ()) fun tg =>
                nCmp32 CmpOp.eq (Arg.var tg.1) (Arg.imm 2) fun cmx =>
                Expr.jnz (Arg.var cmx)
                  (Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun pg =>
                    eNormPendPushMax pg.2.1 pm1 item fun pt2 =>
                      Expr.jump Jnext.1 (Arg.var pg.1, Arg.var pg.2.1, Arg.var pt2,
                        Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var pg.2.2.1,
                        Arg.var p.2.2.2.2.2.1, ())) Blocks.nil) fun Jg =>
                    eGrowU64Plus2 rt p.1 p.2.1 pm1 jOom jOom
                      (fun nc np => Expr.jump Jg.1 (Arg.var nc, Arg.var np, Arg.var oom0, ())))
                  jFound) jFound) jExit) jExit) jExit)
    Blocks.nil) fun Jp => Expr.jump Jp.1 (Arg.var pcap0, Arg.var pPtr0, Arg.var ptop0,
      Arg.var cur0, Arg.var hasRes0, Arg.imm 0, ())



theorem lkLevelNatsBound_addOffset {u : LkLevel} (hu : LkLevelNatsBound u) :
    ∀ k : Nat, LkLevelNatsBound (u.addOffset k)
  | 0 => hu
  | k + 1 => lkLevelNatsBound_addOffset hu k

theorem lkLevelNatsBound_mkNaryMax :
    ∀ {xs : List LkLevel}, (∀ x ∈ xs, LkLevelNatsBound x) →
      LkLevelNatsBound (lkMkNaryMax xs) := by
  have hfold : ∀ (acc : LkLevel) (xs : List LkLevel), LkLevelNatsBound acc →
      (∀ x ∈ xs, LkLevelNatsBound x) → LkLevelNatsBound (xs.foldl LkLevel.max acc) := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro ha _; exact ha
    | cons y ys ih =>
      intro ha hy
      exact ih (.max acc y) ⟨ha, hy y List.mem_cons_self⟩
        (fun z hz => hy z (List.mem_cons_of_mem _ hz))
  intro xs h
  cases xs with
  | nil => exact trivial
  | cons x rest =>
    exact hfold x rest (h x List.mem_cons_self) (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem lkLevelNatsBound_dedupMaxArgs :
    ∀ {xs : List LkLevel}, (∀ x ∈ xs, LkLevelNatsBound x) →
      ∀ y ∈ lkDedupMaxArgs xs, LkLevelNatsBound y
  | [], _, _, hy => by cases hy
  | [x], h, y, hy => h y hy
  | x :: y :: rest, h, z, hz => by
    unfold lkDedupMaxArgs at hz
    by_cases heq : (x.getLevelOffset == y.getLevelOffset) = true
    · rw [ite_eq_left heq] at hz
      exact lkLevelNatsBound_dedupMaxArgs (fun a ha => h a (List.mem_cons_of_mem _ ha)) z hz
    · rw [ite_eq_right heq] at hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact h z List.mem_cons_self
      · exact lkLevelNatsBound_dedupMaxArgs (fun a ha => h a (List.mem_cons_of_mem _ ha)) z hz'

theorem lkLevelNatsBound_dropSubsumed :
    ∀ {xs : List LkLevel}, (∀ x ∈ xs, LkLevelNatsBound x) →
      ∀ y ∈ lkDropSubsumedExplicit xs, LkLevelNatsBound y := by
  intro xs h y hy
  cases xs with
  | nil => simp [lkDropSubsumedExplicit] at hy
  | cons x rest =>
    dsimp only [lkDropSubsumedExplicit] at hy
    by_cases hc : (x.getLevelOffset == LkLevel.zero &&
        rest.any fun z => decide (z.getOffset ≥ x.getOffset)) = true
    · rw [ite_eq_left hc] at hy; exact h y (List.mem_cons_of_mem _ hy)
    · rw [ite_eq_right hc] at hy; exact h y hy

theorem lkLevelNatsBound_sortLevelsLex :
    ∀ {xs : List LkLevel}, (∀ x ∈ xs, LkLevelNatsBound x) →
      ∀ y ∈ lkSortLevelsLex xs, LkLevelNatsBound y := by
  have hins : ∀ (x : LkLevel) (xs : List LkLevel), LkLevelNatsBound x →
      (∀ a ∈ xs, LkLevelNatsBound a) → ∀ y ∈ lkInsertSortedLex x xs, LkLevelNatsBound y := by
    intro x xs hx hxs
    induction xs with
    | nil => intro y hy; simp [lkInsertSortedLex] at hy; subst hy; exact hx
    | cons a tl ih =>
      intro y hy; unfold lkInsertSortedLex at hy
      by_cases hc : lkLevelNormLtLex x a = true
      · rw [ite_eq_left hc] at hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx
        · exact hxs y hy'
      · rw [ite_eq_right hc] at hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hxs y List.mem_cons_self
        · exact ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb)) y hy'
  intro xs h
  induction xs with
  | nil => intro y hy; cases hy
  | cons a tl ih =>
    exact hins a (lkSortLevelsLex tl) (h a List.mem_cons_self)
      (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem lkLevelNatsBound_finishMaxLex {args : List LkLevel} {k : Nat}
    (h : ∀ x ∈ args, LkLevelNatsBound x) : LkLevelNatsBound (lkFinishMaxLex args k) := by
  unfold lkFinishMaxLex
  have h1 := lkLevelNatsBound_dropSubsumed
    (lkLevelNatsBound_dedupMaxArgs (lkLevelNatsBound_sortLevelsLex h))
  cases hd : lkDropSubsumedExplicit (lkDedupMaxArgs (lkSortLevelsLex args)) with
  | nil => exact lkLevelNatsBound_addOffset (u := .zero) trivial k
  | cons d ds =>
    refine lkLevelNatsBound_mkNaryMax fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact lkLevelNatsBound_addOffset (h1 x (hd ▸ hx)) k

theorem lkLevelNatsBound_flattenMax :
    ∀ {u : LkLevel}, LkLevelNatsBound u → ∀ x ∈ lkFlattenMax u, LkLevelNatsBound x
  | .zero, h, x, hx | .succ _, h, x, hx | .imax _ _, h, x, hx
  | .param _, h, x, hx | .mvar _, h, x, hx => by
    simp [lkFlattenMax] at hx; subst hx; exact h
  | .max a b, ⟨ha, hb⟩, x, hx => by
    simp only [lkFlattenMax, List.mem_append] at hx
    exact hx.elim (lkLevelNatsBound_flattenMax ha x) (lkLevelNatsBound_flattenMax hb x)

theorem lkLevelNatsBound_mkIMaxAux {u1 u2 : LkLevel}
    (h1 : LkLevelNatsBound u1) (h2 : LkLevelNatsBound u2) :
    LkLevelNatsBound (lkMkIMaxAux u1 u2) := by
  unfold lkMkIMaxAux
  repeat (first | exact trivial | exact h1 | exact h2 | exact ⟨h1, h2⟩ | split)

theorem lkLevelNatsBound_normalizeLex :
    ∀ (u : LkLevel), LkLevelNatsBound u → LkLevelNatsBound (lkLevelNormalizeLex u) := by
  have hdepLe : ∀ v : LkLevel, v.getLevelOffset.structDepth ≤ v.structDepth := by
    intro v; induction v with
    | succ a ih => exact Nat.le_trans ih (Nat.le_succ _)
    | zero | max _ _ | imax _ _ | param _ | mvar _ => exact Nat.le_refl _
  have haux : ∀ n (u : LkLevel), u.structDepth ≤ n → LkLevelNatsBound u →
      LkLevelNatsBound (lkLevelNormalizeLex u) := by
    intro n
    induction n with
    | zero =>
      intro u hle hu
      have hbo := lkLevelNatsBound_getLevelOffset hu
      have hdep := hdepLe u
      unfold lkLevelNormalizeLex
      cases hgl : u.getLevelOffset with
      | zero | succ _ | param _ | mvar _ => dsimp only; exact hu
      | max l1 l2 => rw [hgl] at hdep; simp [LkLevel.structDepth] at hdep; omega
      | imax l1 l2 => rw [hgl] at hdep; simp [LkLevel.structDepth] at hdep; omega
    | succ k ih =>
      intro u hle hu
      have hbo := lkLevelNatsBound_getLevelOffset hu
      have hdep := hdepLe u
      unfold lkLevelNormalizeLex
      cases hgl : u.getLevelOffset with
      | zero | succ _ | param _ | mvar _ => dsimp only; exact hu
      | max l1 l2 =>
        dsimp only; rw [hgl] at hbo hdep
        have h1 := ih l1
          (by simp [LkLevel.structDepth, Nat.max_def] at hdep; split at hdep <;> omega) hbo.1
        have h2 := ih l2
          (by simp [LkLevel.structDepth, Nat.max_def] at hdep; split at hdep <;> omega) hbo.2
        refine lkLevelNatsBound_finishMaxLex fun x hx => ?_
        rcases List.mem_append.mp hx with h1' | h2'
        · exact lkLevelNatsBound_flattenMax h1 x h1'
        · exact lkLevelNatsBound_flattenMax h2 x h2'
      | imax l1 l2 =>
        dsimp only; rw [hgl] at hbo hdep
        have h1 := ih l1
          (by simp [LkLevel.structDepth, Nat.max_def] at hdep; split at hdep <;> omega) hbo.1
        have h2 := ih l2
          (by simp [LkLevel.structDepth, Nat.max_def] at hdep; split at hdep <;> omega) hbo.2
        split
        · refine lkLevelNatsBound_addOffset (lkLevelNatsBound_finishMaxLex fun x hx => ?_) _
          rcases List.mem_append.mp hx with h1' | h2'
          · exact lkLevelNatsBound_flattenMax h1 x h1'
          · exact lkLevelNatsBound_flattenMax h2 x h2'
        · exact lkLevelNatsBound_addOffset (lkLevelNatsBound_mkIMaxAux h1 h2) _
  exact fun u hu => haux u.structDepth u (Nat.le_refl _) hu


end

#assert_std3 lkHeapLeOn_protectedLe_trans_sub
#assert_std3 lkProtectedLe_step
#assert_std3 liveLevelIn_mono_TsubLe
#assert_std3 lkTwoZoneExt_level_max_lhsLe
#assert_std3 lkTwoZoneExt_level_max_rhsLe
#assert_std3 lkTwoZoneExt_level_imax_lhsLe
#assert_std3 lkTwoZoneExt_level_imax_rhsLe
#assert_std3 lkTwoZoneExt_level_max_lhs_plainLe
#assert_std3 lkTwoZoneExt_level_max_rhs_plainLe
#assert_std3 lkNormFramesWfTz_mono_stepLe
#assert_std3 lkNormTzStRawInvLe
#assert_std3 lkNormFrameNb
#assert_std3 lkNormTzStNb
#assert_std3 lkNormTzStInvLe
#assert_std3 lkNormTzSt_extFramedLe
#assert_std3 lkNormExit_le_wp
#assert_std3 lkNormFinishMaxDec_le_wp
#assert_std3 lkNormPendPushMax_le_wp
#assert_std3 eNormPendDrainDescTz
#assert_std3 eNormPendDrainAscTz
#assert_std3 lkNormPendDrainDesc_le_wp
#assert_std3 lkLevelNatsBound_addOffset
#assert_std3 lkLevelNatsBound_mkNaryMax
#assert_std3 lkLevelNatsBound_dedupMaxArgs
#assert_std3 lkLevelNatsBound_dropSubsumed
#assert_std3 lkLevelNatsBound_sortLevelsLex
#assert_std3 lkLevelNatsBound_finishMaxLex
#assert_std3 lkLevelNatsBound_flattenMax
#assert_std3 lkLevelNatsBound_mkIMaxAux
#assert_std3 lkLevelNatsBound_normalizeLex

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNormSub1

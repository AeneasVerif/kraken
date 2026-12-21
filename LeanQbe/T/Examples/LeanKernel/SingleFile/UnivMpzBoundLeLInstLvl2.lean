/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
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
# Wave-E6 Inclusive-MPZ `lk_level_instantiate` WP (`SingleFile/UnivMpzBoundLeLInstLvl2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) real compiled C0 WP for
`lk_level_instantiate` over `LkAlgHeapInvLe` + `LkLvlOk`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl2


open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  (bytes64_append region_sep_unpack bytes_to_region_sep bytes8_to_cell64 bytes_u64_realloc_eq
   bytes_u64_push_split bytes_u64_push_merge bytes_u64_pop_split)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf lkTwoZoneExt_to_liveHeapInv
   lkTwoZoneExt_unpack_mh)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk (lkTwoZoneExt_realloc_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
  (lkTwoZoneExt_liveName_to_hashAt lkTwoZoneExt_liveLevelList_to_memAt lkExprConstData_eq_data)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotBuild
  (lkLevelSuccData_eq lkExprSortData_eq)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp rc_le_add1 heapReach_mono_root heapReach_of_heapLeOn LiveFootprint
   liveFootprint_reach)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (liveNameIn_upNameAt LkLiveObjAtH LiveLevelsIn liveLevelsIn_mono_on)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore hiding LkRcDfsLoopMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
  (liveLevelIn_msStep liveLpsIn_msStep liveLevelsIn_msStep)
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLInstLvl2 leaked arch imports: {arch.toList}"

local fc_simp_set! wpU2 := [
  op1_eq_mk, op2_eq_mk, op3_eq_mk,
  wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq, wp_let_and_eq, wp_let_or_eq,
  wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_zext_eq, wp_let_trunc_eq,
  wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq,
  evalBits_uge_eq, evalBool_eq_beq, evalBool_ne_bne, evalBool_ult_eq, evalBool_ule_eq,
  evalBool_ugt_eq, evalBool_uge_eq, lift1, lift2, liftCmp, shl_three, cast_eq,
  Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
  Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff
]

private theorem jnz_t2 {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f2 {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p2 {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np2 {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩


private theorem wp_fwd_join2 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

private theorem liveLevelIn_liveObjAt2 {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (hu : LiveLevelIn H p u) : LkLiveObjAtH H p := liveLevelIn_liveObjAt hu

private theorem msLvl_descent_wp {Γ : Env}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hHasP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
    (hLkP : Γ.Has "lk_level_lookup_param" lkLevelLookupParamLeSpec)
    {M : Nat} {rt pool psp vsp : BitVec 64} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {ext0 : AllocMap} {F : Mem 64 → Prop} {p0 : LkName} {pRest : List LkName}
    {v0 : LkLevel} {vRest : List LkLevel} {B L Jc Jd : Cont MsLvlLoopTs}
    {st : MsLvlLoopSt} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr0 : LkExtFramed ext0 F) (hSt0 : LkAlgHeapInvLe M H0 R0)
    (hps0 : LiveLpsIn H0 psp (p0 :: pRest)) (hRps0 : HeapReach H0 (rcSupp R0) psp)
    (hvs0 : LiveLevelsIn H0 vsp (v0 :: vRest))
    (hvDb : ∀ v ∈ v0 :: vRest, LkLvlOk v) (hRvs0 : HeapReach H0 (rcSupp R0) vsp)
    (hinv : MsLvlLoopInv M H0 R0 ext0 st) (hm2 : MsLvlLoopMem rt ext0 F st m2)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hL : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
      MsLvlLoopMem rt ext0 F st' m' → L st'.proj m')
    (hJc' : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
      MsLvlLoopMem rt ext0 F st' m' → Jc st'.proj m')
    (hJd : ∀ x m', Jc x m' → Jd x m') :
    wp Γ Q X (msLvlDescentExpr rt pool psp vsp B L Jc Jd st.proj) m2 := by
  dsimp only [msLvlDescentExpr, msLvlLoopRoot, kFD, kLetD, kCallD, kJnzTD, kJnzED,
    kGrpB0D, kGrpED, lk_level_instantiate_body, Blocks.get, MsLvlLoopSt.proj]
  rcases hinv with ⟨h01, hStC, hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
    hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, hhr0Ok, _⟩ := hok hoom0
  have hFrCur : LkExtFramed (ext0.insert st.stk st.stkCap)
      (bytes st.stk (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F) :=
    msLvl_extFramed_insert_bytes hFr0 (by
      rw [List.length_append, bytes64_length, msLvlFramesWords_len, List.length_reverse]
      omega)
  have hJd' : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
      MsLvlLoopMem rt ext0 F st' m' → Jd st'.proj m' := fun st' m' hmt hi' hm' =>
    hJd _ m' (hJc' st' m' hmt hi' hm')
  obtain ⟨hcurR, hcurDb, hRcur⟩ := hhr0Ok hhr0
  have hStDes : LkAlgHeapInvLe M st.H (rcAddList R0 (msLvlFramesOwned st.frames)) := by
    simpa [msLvlCurRc, hoom0, hhr0] using hStC
  have hm2_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
      (ext0.insert st.stk st.stkCap) ⋆
      (bytes st.stk (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail) ⋆
        F)) m2 :=
    by unfold MsLvlLoopMem at hm2; fperm hm2
  have mkSetRes : ∀ {r' : BitVec 64} {rL' : LkLevel} {H1 : LkHeapMap} {m' : Mem 64},
      st.H ⊆_heap H1 →
      LkAlgHeapInvLe M H1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned st.frames)) r') →
      LiveLevelIn H1 r' rL' → LkLvlOk rL' →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆
        (bytes st.stk (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F))
        m' →
      Jd (st.cap, st.stk, st.top, st.cur, 1#32, r', 0#32, ()) m' :=
    fun {r' rL' H1 m'} hle1 hSt1 hr1 hrDb1 hm' => by
    let st' : MsLvlLoopSt := { st with hasRes := 1#32, res := r', H := H1, resL := rL' }
    have hmeas : st'.meas < st.meas := by
      simp only [st', MsLvlLoopSt.meas, hoom0, hhr0, ↓reduceIte,
        show ¬(1#32 : BitVec 32) = 0#32 by decide]
      cases st.topL <;> simp [msLvlDfsWork] <;> omega
    have hinv' : MsLvlLoopInv M H0 R0 ext0 st' :=
      ⟨msLvl_step_mono_heap h01 hle1,
       by simpa [st', msLvlCurRc, hoom0] using hSt1,
       hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit,
       htotLen, hfrStLe, Or.inl hoom0,
       fun _ => ⟨Or.inr rfl,
         msLvlFramesOk_step hSt0 h01 (fun _ => Nat.le_refl _) hle1.to_on hfrsOk,
         (fun h => by cases h), fun _ => ⟨hr1, hrDb1⟩⟩⟩
    have hproj : st'.proj = (st.cap, st.stk, st.top, st.cur, 1#32, r', 0#32, ()) := by
      simp [st', MsLvlLoopSt.proj, hoom0]
    rw [← hproj]; exact hJd' st' m' hmeas hinv' (by unfold MsLvlLoopMem; fperm hm')
  apply wp_call_of_spec; apply hHasP; dsimp only [vals, Arg.val]
  refine tz_level_has_param_ok hStDes hcurR hcurDb hm2_w ?_
  cases hhpC : st.topL.structHasParam with
  | false =>
    fsimp [wpU2]; refine jnz_p2 rfl ?_
    apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
    exact lkAlgLe_inc hStDes (liveLevelIn_liveObjAt2 hcurR) hm2_w
      fun m3 hle1 hSt1 hm3 => by
        fsimp [wpU2]; rw [hoom0]
        exact mkSetRes hle1 hSt1 (liveLevelIn_mono hle1 hcurR) hcurDb hm3
  | true =>
    fsimp [wpU2]; refine jnz_np2 (by decide) ?_
    have hneZero : st.topL ≠ .zero := fun h => by
      rw [h] at hhpC; cases hhpC
    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
    refine tz_level_tag_ok hStDes hcurR hneZero hm2_w (wp_fwd_join2 fun Jd2 hJd2 => ?_)
    have hJd2' : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
        MsLvlLoopMem rt ext0 F st' m' → Jd2 st'.proj m' := fun st' m' hmt hi' hm' =>
      hJd2 _ m' (hJd' st' m' hmt hi' hm')
    fsimp [wpU2]
    cases htopEq : st.topL with
    | zero | mvar _ => rw [htopEq] at hhpC; cases hhpC
    | param nm =>
      rw [htopEq] at hcurR
      dsimp only [msLvlTag]; refine jnz_p2 rfl ?_
      rcases hcurR with ⟨nmp, hcP, hnmR⟩
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok_le hStDes hcP (idx := 0#32) (by simp) hm2_w ?_
      dsimp only [List.getElem_cons_zero]
      have hpsC : LiveLpsIn st.H psp (p0 :: pRest) :=
        liveLpsIn_mono_on h01 (heapClosed_reach H0 _) hRps0 hps0
      have hvsC : LiveLevelsIn st.H vsp (v0 :: vRest) :=
        liveLevelsIn_mono_on h01 (heapClosed_reach H0 _) hRvs0 hvs0
      apply wp_call_of_spec; apply hLkP
      dsimp only [vals, Arg.val, lkLevelLookupParamLeSpec]
      refine ⟨M, rt, st.H, rcAddList R0 (msLvlFramesOwned st.frames),
        ext0.insert st.stk st.stkCap,
        bytes st.stk (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F,
        p0 :: pRest, v0 :: vRest, nm, hStDes, hpsC, hvsC, hnmR, hm2_w,
        fun fnd hfnd => ?_⟩
      refine wp_fwd_join2 fun Jp hJp => ?_
      fsimp [wpU2]
      rcases hfnd with rfl | ⟨uF, huFmem, huFR, _⟩
      · refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        exact lkAlgLe_inc hStDes
          (liveLevelIn_liveObjAt2 (u := .param nm) ⟨nmp, hcP, hnmR⟩) hm2_w
          fun m3 hle1 hSt1 hm3 => by
            fsimp [wpU2]; exact hJp _ m3 (by
              fsimp [wpU2]; exact hJd2 _ m3 (by
                fsimp [wpU2]; rw [hoom0]
                exact mkSetRes hle1 hSt1
                  (liveLevelIn_mono hle1 (htopEq ▸ (⟨nmp, hcP, hnmR⟩ :
                    LiveLevelIn st.H st.cur (.param nm)))) hcurDb hm3))
      · have hfndNe0 : fnd ≠ 0#64 := by
          cases uF with
          | zero => rw [huFR]; decide
          | succ _ | param _ | mvar _ => rcases huFR with ⟨_, hc, _⟩; exact hc.1
          | max _ _ | imax _ _ => rcases huFR with ⟨_, _, hc, _, _⟩; exact hc.1
        refine ⟨fun _ => ?_, fun h => absurd h hfndNe0⟩
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        exact lkAlgLe_inc hStDes (liveLevelIn_liveObjAt2 huFR) hm2_w
          fun m3 hle1 hSt1 hm3 => by
            fsimp [wpU2]; exact hJp _ m3 (by
              fsimp [wpU2]; exact hJd2 _ m3 (by
                fsimp [wpU2]; rw [hoom0]
                exact mkSetRes hle1 hSt1 (liveLevelIn_mono hle1 huFR)
                  (hvDb uF huFmem) hm3))
    | succ _ | max _ _ | imax _ _ =>
      dsimp only [msLvlTag]; refine jnz_np2 (by decide) ?_
      refine wp_join_state (ts := [i64, i64, i32])
        (α := BitVec 64 × BitVec 64 × Nat × List UInt8)
        (fun a => (a.1, a.2.1, 0#32, ()))
        (fun ⟨cap', stk', stkCap', tl'⟩ m3 =>
          stk' ≠ 0#64 ∧ ext0 stk' = none ∧ st.top.toNat < cap'.toNat ∧
          0 < cap'.toNat ∧ cap'.toNat ≤ 0x01000000 ∧ 24 * cap'.toNat ≤ stkCap' ∧
          stkCap' < 2 ^ 64 ∧ stk'.toNat + stkCap' < 2 ^ 64 ∧
          24 * st.frames.length + tl'.length = stkCap' ∧
          (LkTwoZoneExtInv rt st.H LkPersistMap.empty (ext0.insert stk' stkCap') ⋆
            bytes stk' (bytes64 (msLvlFramesWords st.frames.reverse) ++ tl') ⋆ F) m3)
        ?_ ?_
      · rintro _Jr ⟨cap', stk', stkCap', tl'⟩ m3
          ⟨hstk0', hstkNone', htopLt', hcapPos', hcapLe', hstkCapLe', hstkCapLt',
           hstkFit', htotLen', hm3⟩
        dsimp only [Blocks.get]; fsimp [wpU2]
        have hwsLen : (msLvlFramesWords st.frames.reverse).length =
            3 * st.frames.length := by
          rw [msLvlFramesWords_len, List.length_reverse]
        obtain ⟨o0, m3a⟩ := msLvl_push1 (p := stk' + (st.top * (3 : BitVec 64)) *
            (8 : BitVec 64)) (ws := msLvlFramesWords st.frames.reverse) (tl := tl')
          (v := st.cur) (by omega) (by rw [hwsLen]; omega)
          (by fperm hm3 : (bytes stk' _ ⋆ _) m3)
          (by rw [hwsLen, hflen]; exact bv64_w3_off0 stk' st.top)
        refine ⟨o0, ?_⟩
        let stVal : Nat := match st.topL with | .succ _ => 0 | _ => 1
        let frNew : MsLvlFrame := ⟨st.topL, st.cur, stVal, 0#64, .zero⟩
        refine wp_fwd_join2 fun Js4 hJs4 => ?_
        have hpush2 : Js4 (BitVec.ofNat 64 stVal, ())
            (storeMem m3 i64 (stk' + (st.top * (3 : BitVec 64)) * (8 : BitVec 64))
              st.cur) := by
          refine hJs4 _ _ ?_; fsimp [wpU2]
          obtain ⟨o1, m3b⟩ := msLvl_push1
            (p := stk' + (st.top * (3 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64))
            (ws := msLvlFramesWords st.frames.reverse ++ [st.cur]) (tl := tl'.drop 8)
            (v := BitVec.ofNat 64 stVal) (by simp [List.length_drop]; omega)
            (by simp [List.length_drop, hwsLen]; omega) m3a
            (by simp only [List.length_append, List.length_singleton, hwsLen, hflen]
                exact bv64_w3_off stk' st.top 1)
          obtain ⟨o2, m3c⟩ := msLvl_push1
            (p := stk' + (st.top * (3 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64))
            (ws := (msLvlFramesWords st.frames.reverse ++ [st.cur]) ++
              [BitVec.ofNat 64 stVal]) (tl := (tl'.drop 8).drop 8) (v := 0#64)
            (by simp [List.length_drop]; omega)
            (by simp [List.length_drop, hwsLen]; omega) m3b
            (by simp only [List.length_append, List.length_singleton, hwsLen, hflen]
                exact bv64_w3_off stk' st.top 2)
          rw [show ((msLvlFramesWords st.frames.reverse ++ [st.cur]) ++
                [BitVec.ofNat 64 stVal]) ++ [0#64] =
                msLvlFramesWords (frNew :: st.frames).reverse from by
              rw [msLvlFramesWords_rev_cons]; simp [frNew, MsLvlFrame.words,
                List.append_assoc],
            List.drop_drop, List.drop_drop] at m3c
          refine ⟨o1, o2, ?_⟩
          have htop1 : (st.top + 1#64).toNat = st.top.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hfrNe2 : frNew.st ≠ 2 := by
            dsimp only [frNew, stVal]; cases st.topL <;> simp
          have hStPush : LkAlgHeapInvLe M st.H (msLvlCurRc R0 (frNew :: st.frames)
              0#32 0#32 st.res) := by
            simpa [msLvlCurRc, rcAddList_cons_owned_ne2 R0 frNew st.frames hfrNe2]
              using hStDes
          let m3c_val : Mem 64 :=
            storeMem
              (storeMem
                (storeMem m3 i64 (stk' + (st.top * (3 : BitVec 64)) * (8 : BitVec 64))
                  st.cur)
                i64
                (stk' + (st.top * (3 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64))
                (BitVec.ofNat 64 stVal))
              i64
              (stk' + (st.top * (3 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64))
              0#64
          have hfin : ∀ (ch : LkLevel) (chp : BitVec 64) {tag : Nat}
              {objs : List (BitVec 64)} {sc : List UInt8},
              LkTwoZoneCtor st.H LkPersistMap.empty st.cur tag objs sc → chp ∈ objs →
              LiveLevelIn st.H chp ch → LkLvlOk ch →
              frNew.Wf H0 st.H R0 → frNew.expectChild = ch →
              msLvlFrameWork st.topL stVal + msLvlDfsWork ch < msLvlDfsWork st.topL →
              Jd2 (cap', stk', st.top + 1#64, chp, st.hasRes, st.res, 0#32, ())
                m3c_val := by
            intro ch chp tag objs sc hcCur hmemObj hchR hchDb hfrWf hexp hwk
            have hRch : HeapReach H0 (rcSupp R0) chp :=
              msLvl_reach_child_back hSt0 h01 hRcur hcCur hmemObj
            let stN : MsLvlLoopSt := ⟨cap', stk', st.top + 1#64, chp, 0#32, st.res,
              0#32, st.H, stkCap', frNew :: st.frames, tl'.drop 24, ch, st.resL⟩
            rw [hhr0]; refine hJd2' stN _ ?_ ?_
              (by unfold MsLvlLoopMem; dsimp only [stN]; fperm m3c)
            · simp only [stN, MsLvlLoopSt.meas, msLvlStackWork, frNew, hoom0, hhr0,
                ne_eq, not_true_eq_false, ↓reduceIte]; omega
            · exact ⟨h01, hStPush, hstk0', hstkNone', by simp [stN, htop1, hflen],
                by dsimp only [stN]; rw [htop1]; omega, hcapPos', hcapLe', hstkCapLe',
                hstkCapLt', hstkFit',
                by simp only [stN, List.length_cons, List.length_drop]; omega,
                fun f hf => by
                  rcases List.mem_cons.mp hf with rfl | h
                  · dsimp only [frNew, stVal]; cases st.topL <;> simp
                  · exact hfrStLe f h,
                Or.inl rfl,
                fun _ => ⟨Or.inl rfl, ⟨hfrWf, hexp, hfrsOk⟩,
                  fun _ => ⟨hchR, hchDb, hRch⟩, (fun h => by cases h)⟩⟩
          have hm3c_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
              (ext0.insert stk' stkCap') ⋆
              (bytes stk' (bytes64 (msLvlFramesWords (frNew :: st.frames).reverse) ++
                tl'.drop 24) ⋆ F)) m3c_val := by fperm m3c
          have hcurR' := htopEq ▸ hcurR
          have hcurDb' := htopEq ▸ hcurDb
          first
          | (rcases hcurR' with ⟨ap, hcA, haR⟩
             apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
             refine tz_ctor_get_ok_le hStDes hcA (idx := 0#32) (by simp) hm3c_w ?_
             dsimp only [List.getElem_cons_zero]
             exact hfin _ ap hcA List.mem_cons_self haR
               (msLvl_depthBounded_succ hcurDb')
               ⟨hcurR, hcurDb, hRcur, by dsimp [frNew, stVal]; rw [htopEq]⟩
               (by simp [frNew, MsLvlFrame.expectChild, htopEq])
               (by dsimp [stVal]; rw [htopEq]; simp [msLvlFrameWork, msLvlDfsWork]))
          | (rcases hcurR' with ⟨ap, bp, hcB, haR, hbR⟩
             apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
             refine tz_ctor_get_ok_le hStDes hcB (idx := 0#32) (by simp) hm3c_w ?_
             dsimp only [List.getElem_cons_zero]
             have hdbA := by
               first | exact (msLvl_depthBounded_max hcurDb').1
                     | exact (msLvl_depthBounded_imax hcurDb').1
             exact hfin _ ap hcB List.mem_cons_self haR hdbA
               ⟨hcurR, hcurDb, hRcur,
                 by dsimp [frNew, stVal]; rw [htopEq]; exact Or.inl rfl⟩
               (by simp [frNew, MsLvlFrame.expectChild, stVal, htopEq])
               (by dsimp [stVal]; rw [htopEq]
                   simp [msLvlFrameWork, msLvlDfsWork]; omega))
        first
        | (have hsv : stVal = 0 := by dsimp [stVal]; rw [htopEq]
           dsimp only [msLvlTag]; fsimp [wpU2]
           exact jnz_p2 rfl (by simpa [hsv] using hpush2))
        | (have hsv : stVal = 1 := by dsimp [stVal]; rw [htopEq]
           dsimp only [msLvlTag]; fsimp [wpU2]
           exact jnz_np2 (by decide) (by simpa [hsv] using hpush2))
      · intro Jr hJr; fsimp [wpU2]; by_cases hfull : st.top = st.cap
        · refine jnz_p2 hfull ?_
          obtain ⟨hncap, huleF, hnsz, hnszNe⟩ := bv64_stk3_realloc2 hcapPos hcapLe
          have hoomStep : ∀ m3, MsLvlLoopMem rt ext0 F st m3 →
              L { st with oom := 1#32 }.proj m3 := fun m3 hm3 =>
            hL { st with oom := 1#32 } m3
              (by dsimp only [MsLvlLoopSt.meas]; rw [hoom0, hhr0]; simp; omega)
              ⟨h01, by simpa [msLvlCurRc] using hStDes, hstk0, hstkNone, hflen, htopLe,
                hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe,
                Or.inr rfl, fun h => by cases h⟩ hm3
          refine jnz_f2 huleF ?_
          by_cases hbig : 0x01000000 < (st.cap <<< (1 : Nat)).toNat
          · have hbt : (0x01000000#64 : BitVec 64).ult (st.cap <<< (1 : Nat)) =
                true := by
              unfold BitVec.ult; exact decide_eq_true hbig
            exact jnz_t2 hbt (hoomStep m2 hm2)
          · have hbf : (0x01000000#64 : BitVec 64).ult (st.cap <<< (1 : Nat)) =
                false := by
              unfold BitVec.ult; exact decide_eq_false hbig
            refine jnz_f2 hbf ?_
            have hbsLen :
                (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail).length =
                st.stkCap := by
              rw [List.length_append, bytes64_length, msLvlFramesWords_len,
                List.length_reverse]; omega
            apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
            refine lkTwoZoneExt_realloc_buf hstk0 hnszNe (by omega) hbsLen hstkNone
              hm2 fun np m3 hresR => ?_
            rcases hresR with ⟨rfl, hm3⟩ |
                ⟨newCap, bs', hnp0, hnewLe, _, _, hnpFit, hnpNone, hbs'Len, hpre', hm3⟩
            · fsimp [wpU2]; exact jnz_p2 rfl (hoomStep m3 hm3)
            · fsimp [wpU2]; refine jnz_np2 hnp0 ?_
              have hwsLen : (msLvlFramesWords st.frames.reverse).length =
                  3 * st.frames.length := by
                rw [msLvlFramesWords_len, List.length_reverse]
              rw [bytes_u64_realloc_eq hpre' (by rw [hwsLen]; omega) (by
                rw [hwsLen]
                change _ ≤ ((st.cap <<< (1 : Nat)) * (24 : BitVec 64)).toNat
                rw [hnsz]; omega)] at hm3
              have hnewLe' : 24 * (2 * st.cap.toNat) ≤ newCap := by
                change ((st.cap <<< (1 : Nat)) * (24 : BitVec 64)).toNat ≤ newCap
                  at hnewLe
                rwa [hnsz] at hnewLe
              rw [hoom0]
              exact hJr (st.cap <<< (1 : Nat), np, newCap,
                  bs'.drop (8 * (msLvlFramesWords st.frames.reverse).length)) m3
                ⟨hnp0, hnpNone, by rw [hncap]; omega, by rw [hncap]; omega, by omega,
                  by rw [hncap]; exact hnewLe', by omega, hnpFit,
                  by rw [List.length_drop, hbs'Len, hwsLen]; omega, hm3⟩
        · refine jnz_np2 hfull ?_; rw [hoom0]
          exact hJr (st.cap, st.stk, st.stkCap, st.tail) m2
            ⟨hstk0, hstkNone,
              by have : st.top.toNat ≠ st.cap.toNat :=
                   fun h => hfull (BitVec.eq_of_toNat_eq h)
                 omega,
              hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hm2⟩

private theorem msLvl_ascent_wp {Γ : Env}
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec)
    (hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxLeSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxLeSpec)
    {M : Nat} {rt pool psp vsp : BitVec 64} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {ext0 : AllocMap} {F : Mem 64 → Prop} {B L Jc : Cont MsLvlLoopTs}
    {st : MsLvlLoopSt} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hFr0 : LkExtFramed ext0 F) (hSt0 : LkAlgHeapInvLe M H0 R0)
    (hinv : MsLvlLoopInv M H0 R0 ext0 st) (hm2 : MsLvlLoopMem rt ext0 F st m2)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hB : ∀ bst m', MsLvlLoopInv M H0 R0 ext0 bst ∧
      (bst.oom = 0#32 → bst.frames = [] ∧ bst.hasRes = 1#32) ∧
      MsLvlLoopMem rt ext0 F bst m' → B bst.proj m')
    (hJc' : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
      MsLvlLoopMem rt ext0 F st' m' → Jc st'.proj m') :
    wp Γ Q X (msLvlAscentExpr rt pool psp vsp B L Jc st.proj) m2 := by
  dsimp only [msLvlAscentExpr, msLvlLoopRoot, kFD, kLetD, kCallD, kJnzTD, kJnzED,
    kGrpB0D, kGrpED, lk_level_instantiate_body, Blocks.get, MsLvlLoopSt.proj]
  apply FC.Head.head_wp_cmp_eq rfl rfl; fsimp [wpU2]
  have hinvF := hinv
  rcases hinv with ⟨h01, hStC, hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
    hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, _, hhr1Ok⟩ := hok hoom0
  have hFrCur : LkExtFramed (ext0.insert st.stk st.stkCap)
      (bytes st.stk (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F) :=
    msLvl_extFramed_insert_bytes hFr0 (by
      rw [List.length_append, bytes64_length, msLvlFramesWords_len, List.length_reverse]
      omega)
  obtain ⟨hresR, hresDb⟩ := hhr1Ok hhr1
  have hStAsc : LkAlgHeapInvLe M st.H
      (rcAdd1 (rcAddList R0 (msLvlFramesOwned st.frames)) st.res) := by
    simpa [msLvlCurRc, hoom0, hhr1] using hStC
  cases hfrEq : st.frames with
  | nil =>
    have htop0 : st.top = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [hfrEq, List.length_nil] at hflen; change st.top.toNat = 0; omega)
    exact jnz_p2 htop0 (hB st m2 ⟨hinvF, fun _ => ⟨hfrEq, hhr1⟩, hm2⟩)
  | cons fr rest =>
    unfold MsLvlLoopMem at hm2
    rw [hfrEq] at hfrsOk hflen htotLen hfrStLe hm2 hStAsc hFrCur
    rcases hfrsOk with ⟨⟨horigR, horigDb, hRorig, hstWf⟩, hexp, hrestOk⟩
    simp only [List.length_cons] at hflen htotLen
    have htopNe0 : st.top ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; simp at this; omega
    obtain ⟨htpSub, htlPop⟩ := msLvl_pop_arith (fr := fr) hflen htotLen
    have hfitL : 24 * (rest.length + 1) + st.tail.length < 2 ^ 64 := by omega
    have haddr0 := bv64_w3_off0 st.stk (st.top - 1#64); rw [htpSub] at haddr0
    have haddr1 := bv64_w3_off st.stk (st.top - 1#64) 1; rw [htpSub] at haddr1
    have haddr2 := bv64_w3_off st.stk (st.top - 1#64) 2; rw [htpSub] at haddr2
    have hm2B :
        (bytes st.stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++ st.tail) ⋆
        (LkTwoZoneExtInv rt st.H LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆ F))
        m2 := by fperm hm2
    have hm2_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
        (ext0.insert st.stk st.stkCap) ⋆
        (bytes st.stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F))
        m2 := by fperm hm2
    have hrestStLe : ∀ f ∈ rest, f.st ≤ 2 := fun f hf =>
      hfrStLe f (List.mem_cons_of_mem fr hf)
    refine jnz_np2 htopNe0 ?_
    refine msLvl_stk3_load 0 fr.origp (by decide) rfl hfitL hm2B haddr0 ?_
    refine msLvl_stk3_load 1 (BitVec.ofNat 64 fr.st)
      (by decide) rfl hfitL hm2B haddr1 ?_
    refine wp_fwd_join2 fun Ja hJa => ?_
    have hJa' : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
        MsLvlLoopMem rt ext0 F st' m' → st'.cap = st.cap → st'.stk = st.stk →
        Ja (st'.top, st'.cur, st'.hasRes, st'.res, st'.oom, ()) m' :=
      fun st' m' hmt hi' hm' hc hs => hJa _ m' (by
        fsimp [wpU2]
        have hp : (st.cap, st.stk, st'.top, st'.cur, st'.hasRes, st'.res, st'.oom, ()) =
            st'.proj := by simp [MsLvlLoopSt.proj, hc, hs]
        rw [hp]; exact hJc' st' m' hmt hi' hm')
    have hstCases : fr.st = 0 ∨ fr.st = 1 ∨ fr.st = 2 := by
      cases ho : fr.orig with
      | succ _ => rw [ho] at hstWf; exact Or.inl hstWf
      | max _ _ | imax _ _ =>
        rw [ho] at hstWf
        rcases hstWf with h1 | ⟨h2, _⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
      | _ => rw [ho] at hstWf; exact False.elim hstWf
    rcases hstCases with hst0 | hst1 | hst2
    · -- `st == 0`: SUCC ascent
      rw [hst0]; fsimp [wpU2]; refine jnz_p2 rfl (wp_fwd_join2 fun Js0 hJs0 => ?_)
      have hsucc : ∃ a, fr.orig = .succ a := by
        cases ho : fr.orig with
        | succ a => exact ⟨a, rfl⟩
        | max _ _ | imax _ _ =>
          rw [ho] at hstWf; rcases hstWf with h1 | ⟨h2, _⟩ <;> omega
        | _ => rw [ho] at hstWf; exact False.elim hstWf
      obtain ⟨a, hfrOrig⟩ := hsucc
      rcases hfrOrig ▸ horigR with ⟨ap, hcA, _⟩
      have hStPop : LkAlgHeapInvLe M st.H
          (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) st.res) := by
        rwa [rcAddList_cons_owned_ne2 R0 fr rest (by omega)] at hStAsc
      apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok_le hStAsc hcA (idx := 0#32) (by simp) hm2_w ?_
      dsimp only [List.getElem_cons_zero]; fsimp [wpU2]
      by_cases hreq : st.res = ap
      · refine jnz_p2 hreq ?_
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkAlgLe_dec hFrCur hStPop hm2_w fun _ H1 m3 hle1 _ hSt1 hm3 => ?_
        have h01_1 := msLvl_step_trans hSt0 (rcAddList_ge_base R0 _) h01 hle1
        have horig1 := liveLevelIn_mono_on hle1 (heapClosed_reach st.H _)
          (msLvl_reach_step hSt0 (rcAddList_ge_base R0 _) h01 hRorig) horigR
        have hrest1 := msLvlFramesOk_step hSt0 h01 (fun _ => Nat.le_refl _) hle1 hrestOk
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkAlgLe_inc hSt1 (liveLevelIn_liveObjAt2 horig1) hm3
          fun m4 hle2 hSt2 hm4 => hJs0 _ m4 ?_
        let st' : MsLvlLoopSt :=
          { st with
            top := st.top - 1#64, hasRes := 1#32, res := fr.origp,
            H := H1.incAtN fr.origp 1, frames := rest,
            tail := bytes64 fr.words ++ st.tail, topL := fr.orig, resL := fr.orig }
        have hm4p : MsLvlLoopMem rt ext0 F st' m4 := by
          unfold MsLvlLoopMem; dsimp only [st']; rw [← bytes64_msLvl_pop]; fperm hm4
        rw [hhr1]
        exact hJa' st' m4
          (by simp only [st', MsLvlLoopSt.meas, hfrEq, msLvlStackWork, hoom0, hhr1,
                hst0, msLvlFrameWork]; rw [hfrOrig]; simp)
          ⟨msLvl_step_mono_heap h01_1 hle2,
           by simpa [st', msLvlCurRc, hoom0] using hSt2,
           hstk0, hstkNone, htpSub.symm, by dsimp only [st']; rw [htpSub]; omega,
           hcapPos, hcapLe, hstkCapLe,
           hstkCapLt, hstkFit, htlPop, hrestStLe, Or.inl hoom0,
           fun _ => ⟨Or.inr rfl,
             msLvlFramesOk_step hSt0 h01_1 (fun _ => Nat.le_refl _) hle2.to_on hrest1,
             (fun h => by cases h), fun _ => ⟨liveLevelIn_mono hle2 horig1, horigDb⟩⟩⟩
          hm4p rfl rfl
      · refine jnz_np2 hreq ?_
        apply wp_call_of_spec; apply hMkSucc; dsimp only [vals, Arg.val]
        refine lkAlgLe_level_mk_succ hFrCur hStPop hresR hresDb.1 hm2_w
          fun r H1 m3 hle1 hSt1 hm3 hr => wp_fwd_join2 fun Js0b hJs0b => ?_
        have h01_1 := msLvl_step_trans hSt0 (rcAddList_ge_base R0 _) h01 hle1
        have hrest1 := msLvlFramesOk_step hSt0 h01 (fun _ => Nat.le_refl _) hle1 hrestOk
        have hm3p :
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆
            bytes st.stk (bytes64 (msLvlFramesWords rest.reverse) ++
              (bytes64 fr.words ++ st.tail)) ⋆ F) m3 := by
          rw [← bytes64_msLvl_pop]; fperm hm3
        fsimp [wpU2]; by_cases hr0 : r = 0#64
        · refine jnz_p2 hr0 (hJs0b _ m3 (hJs0 _ m3 ?_))
          rw [hr0, ite_eq_left rfl] at hSt1; rw [hr0, hhr1]
          exact hJa' { st with
              top := st.top - 1#64, hasRes := 1#32, res := 0#64,
              oom := 1#32, H := H1, frames := rest,
              tail := bytes64 fr.words ++ st.tail } m3
            (by simp [MsLvlLoopSt.meas, hoom0]; omega)
            ⟨h01_1, by simpa [msLvlCurRc] using hSt1, hstk0, hstkNone, htpSub.symm,
              by dsimp only; rw [htpSub]; omega, hcapPos, hcapLe, hstkCapLe, hstkCapLt,
              hstkFit, htlPop, hrestStLe, Or.inr rfl, fun h => by cases h⟩ hm3p rfl rfl
        · refine jnz_np2 hr0 (hJs0b _ m3 (hJs0 _ m3 ?_))
          obtain ⟨_, hrR, hrDb⟩ := hr hr0
          rw [ite_eq_right hr0] at hSt1; rw [hhr1]
          exact hJa' { st with
              top := st.top - 1#64, hasRes := 1#32, res := r,
              H := H1, frames := rest, tail := bytes64 fr.words ++ st.tail,
              topL := fr.orig, resL := .succ st.resL } m3
            (by simp only [MsLvlLoopSt.meas, hfrEq, msLvlStackWork, hoom0, hhr1, hst0,
                  msLvlFrameWork]; rw [hfrOrig]; simp)
            ⟨h01_1, by simpa [msLvlCurRc, hoom0] using hSt1, hstk0, hstkNone,
              htpSub.symm, by dsimp only; rw [htpSub]; omega,
              hcapPos, hcapLe, hstkCapLe,
              hstkCapLt, hstkFit, htlPop, hrestStLe, Or.inl hoom0,
              fun _ => ⟨Or.inr rfl, hrest1, (fun h => by cases h),
                fun _ => ⟨hrR, ⟨hrDb, hresDb.2⟩⟩⟩⟩
            hm3p rfl rfl
    · -- `st == 1`: MAX/IMAX transition from LHS to RHS
      rw [hst1]; fsimp [wpU2]
      refine jnz_np2 (by decide) (wp_fwd_join2 fun Ja2 hJa2 => ?_)
      fsimp [wpU2]; refine jnz_p2 rfl ?_
      let fr1 : MsLvlFrame := { fr with st := 2 }
      let fr2 : MsLvlFrame := { fr1 with lhs := st.res, lhsL := st.resL }
      obtain ⟨o1, m2a⟩ := msLvl_stk3_store_top (fr := fr) (fr' := fr1) 1 2#64
        (by decide) (by simp [fr1, MsLvlFrame.words]) hfitL hm2B haddr1
      obtain ⟨o2, m2b⟩ := msLvl_stk3_store_top (fr := fr1) (fr' := fr2) 2 st.res
        (by decide) (by simp [fr1, fr2, MsLvlFrame.words]) hfitL m2a haddr2
      refine ⟨o1, o2, ?_⟩
      have hSt2 : LkAlgHeapInvLe M st.H (msLvlCurRc R0 (fr2 :: rest) 0#32 0#32 0#64) := by
        have hEq1 := rcAddList_cons_owned_ne2 R0 fr rest (by omega)
        have hEq2 := rcAddList_cons_owned_eq2 R0 fr2 rest rfl
        simpa [msLvlCurRc, hEq1, hEq2, fr2] using hStAsc
      let m2b_val : Mem 64 :=
        storeMem
          (storeMem m2 i64 (st.stk + ((st.top - 1#64) * 3 + 1#64) * 8) 2#64)
          i64 (st.stk + ((st.top - 1#64) * 3 + 2#64) * 8) st.res
      have hm2b_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
          (ext0.insert st.stk st.stkCap) ⋆
          (bytes st.stk (bytes64 (msLvlFramesWords (fr2 :: rest).reverse) ++ st.tail) ⋆
            F)) m2b_val := by fperm m2b
      have hgo : ∀ (b : LkLevel) (bp : BitVec 64) {tag : Nat} {objs : List (BitVec 64)}
          {sc : List UInt8},
          LkTwoZoneCtor st.H LkPersistMap.empty fr.origp tag objs sc → bp ∈ objs →
          LiveLevelIn st.H bp b → LkLvlOk b →
          fr2.Wf H0 st.H R0 → fr2.expectChild = b →
          msLvlFrameWork fr.orig 2 + msLvlDfsWork b < msLvlFrameWork fr.orig 1 →
          Ja2 (st.top, bp, 0#32, 0#64, st.oom, ()) m2b_val := by
        intro b bp tag objs sc hcO hmemO hbR hbDb hwf2 hexp2 hwk
        have hRb : HeapReach H0 (rcSupp R0) bp :=
          msLvl_reach_child_back hSt0 h01 hRorig hcO hmemO
        exact hJa2 _ _ (hJa' { st with
            cur := bp, hasRes := 0#32, res := 0#64,
            frames := fr2 :: rest, topL := b } _
          (by simp only [MsLvlLoopSt.meas, hfrEq, msLvlStackWork, hoom0, hhr1, hst1,
                fr2, fr1, ne_eq, not_true_eq_false, ↓reduceIte]; omega)
          ⟨h01, by rwa [hoom0], hstk0, hstkNone, by simpa using hflen, htopLe, hcapPos,
            hcapLe, hstkCapLe, hstkCapLt, hstkFit, by simpa using htotLen,
            fun f hf => by
              rcases List.mem_cons.mp hf with rfl | h
              · exact Nat.le_refl 2
              · exact hrestStLe f h,
            Or.inl hoom0,
            fun _ => ⟨Or.inl rfl, ⟨hwf2, hexp2, hrestOk⟩,
              fun _ => ⟨hbR, hbDb, hRb⟩, (fun h => by cases h)⟩⟩
          (by unfold MsLvlLoopMem; dsimp only; fperm m2b) rfl rfl)
      cases ho : fr.orig with
      | max a b =>
        rw [ho] at horigR horigDb
        rcases horigR with ⟨ap, bp, hcB, haR, hbR⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok_le hStAsc hcB (idx := 1#32) (by simp) hm2b_w ?_
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact hgo b bp hcB (List.mem_cons_of_mem ap List.mem_cons_self) hbR
          (msLvl_depthBounded_max horigDb).2
          ⟨by dsimp [fr2, fr1]; rw [ho]; exact ⟨ap, bp, hcB, haR, hbR⟩,
           by dsimp [fr2, fr1]; rw [ho]; exact horigDb, hRorig,
           by dsimp [fr2, fr1]; rw [ho]; exact Or.inr ⟨rfl, hresR, hresDb⟩⟩
          (by simp [fr2, fr1, MsLvlFrame.expectChild, ho])
          (by rw [ho]; simp [msLvlFrameWork])
      | imax a b =>
        rw [ho] at horigR horigDb
        rcases horigR with ⟨ap, bp, hcB, haR, hbR⟩
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok_le hStAsc hcB (idx := 1#32) (by simp) hm2b_w ?_
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact hgo b bp hcB (List.mem_cons_of_mem ap List.mem_cons_self) hbR
          (msLvl_depthBounded_imax horigDb).2
          ⟨by dsimp [fr2, fr1]; rw [ho]; exact ⟨ap, bp, hcB, haR, hbR⟩,
           by dsimp [fr2, fr1]; rw [ho]; exact horigDb, hRorig,
           by dsimp [fr2, fr1]; rw [ho]; exact Or.inr ⟨rfl, hresR, hresDb⟩⟩
          (by simp [fr2, fr1, MsLvlFrame.expectChild, ho])
          (by rw [ho]; simp [msLvlFrameWork])
      | succ _ => rw [ho] at hstWf; omega
      | _ => rw [ho] at hstWf; exact False.elim hstWf
    · -- `st == 2`: MAX/IMAX combine LHS & RHS
      rw [hst2]; fsimp [wpU2]
      refine jnz_np2 (by decide) (wp_fwd_join2 fun Ja2 hJa2 => ?_)
      fsimp [wpU2]; refine jnz_np2 (by decide) ?_
      refine msLvl_stk3_load 2 fr.lhs (by decide) rfl hfitL hm2B haddr2 ?_
      have hbin : ∃ (isMax : Bool) (u1 u2 : LkLevel),
          fr.orig = (if isMax then .max u1 u2 else .imax u1 u2) ∧
          LiveLevelIn st.H fr.lhs fr.lhsL ∧ LkLvlOk fr.lhsL := by
        cases ho : fr.orig with
        | max a b =>
          rw [ho] at hstWf; rcases hstWf with h1 | ⟨_, hl, hdb⟩
          · omega
          · exact ⟨true, a, b, rfl, hl, hdb⟩
        | imax a b =>
          rw [ho] at hstWf; rcases hstWf with h1 | ⟨_, hl, hdb⟩
          · omega
          · exact ⟨false, a, b, rfl, hl, hdb⟩
        | succ _ => rw [ho] at hstWf; omega
        | _ => rw [ho] at hstWf; exact False.elim hstWf
      rcases hbin with ⟨isMax, u1, u2, hfrOrig, hlhsR, hlhsDb⟩
      have hStBin : LkAlgHeapInvLe M st.H
          (rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) fr.lhs) st.res) := by
        rwa [rcAddList_cons_owned_eq2 R0 fr rest hst2] at hStAsc
      refine wp_join_state1 (t := i32) (α := BitVec 32) id
        (fun unc m' => m' = m2 ∧ (unc = 0#32 ∨ unc = 1#32))
        (fun _Junc unc m' ⟨hmEq, hunc⟩ => ?_) (fun Junc hJunc => ?_)
      · subst hmEq
        refine wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap × LkLevel) Prod.fst
          (fun ⟨out', H1, outL⟩ m3 =>
            st.H ⊆_heap H1 ∧
            LkAlgHeapInvLe M H1 (if out' = 0#64 then
                rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) fr.lhs) st.res
              else rcAdd1 (rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest))
                fr.lhs) st.res) out') ∧
            (LkTwoZoneExtInv rt H1 LkPersistMap.empty (ext0.insert st.stk st.stkCap) ⋆
              (bytes st.stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++
                st.tail) ⋆ F)) m3 ∧
            (out' ≠ 0#64 → LiveLevelIn H1 out' outL ∧ LkLvlOk outL)) ?_ ?_
        · rintro _Jout ⟨out', H1, outL⟩ m3 ⟨hle1, hSt1, hm3, houtR⟩
          have h01_1 := msLvl_step_mono_heap h01 hle1
          have hrest1 := msLvlFramesOk_step hSt0 h01 (fun _ => Nat.le_refl _)
            hle1.to_on hrestOk
          by_cases ho0 : out' = 0#64
          · rw [ite_eq_left ho0] at hSt1
            have hSw : rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) fr.lhs)
                st.res = rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) st.res)
                fr.lhs := by funext q; simp only [rcAdd1]; omega
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkAlgLe_dec hFrCur (hSw ▸ hSt1) hm3 fun _ H2 m4 hle2 _ hSt2 hm4 => ?_
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkAlgLe_dec hFrCur hSt2 hm4 fun _ H3 m5 hle3 _ hSt3 hm5 =>
              wp_fwd_join2 fun J5 hJ5 => ?_
            have h01_2 := msLvl_step_trans hSt0
              (fun q => Nat.le_trans (rcAddList_ge_base R0 _ q) (rc_le_add1 _ _ q))
              h01_1 hle2
            have h01_3 := msLvl_step_trans hSt0 (rcAddList_ge_base R0 _) h01_2 hle3
            have hm5p : (LkTwoZoneExtInv rt H3 LkPersistMap.empty
                (ext0.insert st.stk st.stkCap) ⋆
                bytes st.stk (bytes64 (msLvlFramesWords rest.reverse) ++
                  (bytes64 fr.words ++ st.tail)) ⋆ F) m5 := by
              rw [← bytes64_msLvl_pop]; fperm hm5
            fsimp [wpU2]
            refine jnz_p2 ho0 (hJ5 _ m5 (hJa2 _ m5 (hJa' { st with
                top := st.top - 1#64, oom := 1#32, H := H3, frames := rest,
                tail := bytes64 fr.words ++ st.tail } m5
              (by simp [MsLvlLoopSt.meas, hoom0]; omega)
              ⟨h01_3, by simpa [msLvlCurRc] using hSt3, hstk0, hstkNone, htpSub.symm,
                by dsimp only; rw [htpSub]; omega, hcapPos, hcapLe, hstkCapLe,
                hstkCapLt, hstkFit, htlPop, hrestStLe, Or.inr rfl,
                fun h => by cases h⟩ hm5p rfl rfl)))
          · rw [ite_eq_right ho0] at hSt1
            obtain ⟨hout1, houtDb⟩ := houtR ho0
            have hSw1 : rcAdd1 (rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest))
                fr.lhs) st.res) out' =
                rcAdd1 (rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) out')
                  st.res) fr.lhs := by funext q; simp only [rcAdd1]; omega
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkAlgLe_dec hFrCur (hSw1 ▸ hSt1) hm3 fun _ H2 m4 hle2 _ hSt2 hm4 => ?_
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            refine lkAlgLe_dec hFrCur hSt2 hm4 fun _ H3 m5 hle3 _ hSt3 hm5 =>
              wp_fwd_join2 fun J5 hJ5 => ?_
            have hR1 : ∀ q, rcAddList R0 (msLvlFramesOwned rest) q ≤
                rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) out') st.res q :=
              fun q => Nat.le_trans (rc_le_add1 _ _ q) (rc_le_add1 _ _ q)
            have h01_2 := msLvl_step_trans hSt0
              (fun q => Nat.le_trans (rcAddList_ge_base R0 _ q) (hR1 q)) h01_1 hle2
            have h01_3 := msLvl_step_trans hSt0
              (fun q => Nat.le_trans (rcAddList_ge_base R0 _ q) (rc_le_add1 _ _ q))
              h01_2 hle3
            have hrest2 := msLvlFramesOk_step hSt0 h01_1 hR1 hle2 hrest1
            have hrest3 := msLvlFramesOk_step hSt0 h01_2 (rc_le_add1 _ _) hle3 hrest2
            have hout2 := liveLevelIn_mono_on hle2 (heapClosed_reach H1 _)
              (TwoZoneReach.root (by unfold rcSupp rcAdd1; rw [ite_eq_left rfl]; omega))
              hout1
            have hout3 := liveLevelIn_mono_on hle3 (heapClosed_reach H2 _)
              (TwoZoneReach.root (by unfold rcSupp rcAdd1; rw [ite_eq_left rfl]; omega))
              hout2
            have hm5p : (LkTwoZoneExtInv rt H3 LkPersistMap.empty
                (ext0.insert st.stk st.stkCap) ⋆
                bytes st.stk (bytes64 (msLvlFramesWords rest.reverse) ++
                  (bytes64 fr.words ++ st.tail)) ⋆ F) m5 := by
              rw [← bytes64_msLvl_pop]; fperm hm5
            fsimp [wpU2]
            refine jnz_np2 ho0 (hJ5 _ m5 (hJa2 _ m5 (by
              rw [hhr1]
              exact hJa' { st with
                  top := st.top - 1#64, hasRes := 1#32, res := out',
                  H := H3, frames := rest, tail := bytes64 fr.words ++ st.tail,
                  topL := fr.orig, resL := outL } m5
                (by simp only [MsLvlLoopSt.meas, hfrEq, msLvlStackWork, hoom0, hhr1,
                      hst2, msLvlFrameWork]; cases isMax <;> simp [hfrOrig])
                ⟨h01_3, by simpa [msLvlCurRc, hoom0] using hSt3, hstk0, hstkNone,
                  htpSub.symm, by dsimp only; rw [htpSub]; omega, hcapPos, hcapLe,
                  hstkCapLe, hstkCapLt, hstkFit, htlPop, hrestStLe, Or.inl hoom0,
                  fun _ => ⟨Or.inr rfl, hrest3, (fun h => by cases h),
                    fun _ => ⟨hout3, houtDb⟩⟩⟩ hm5p rfl rfl)))
        · intro Jout hJout; fsimp [wpU2]
          rcases hunc with rfl | rfl
          · refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
            have hneZ : fr.orig ≠ .zero := by cases isMax <;> simp [hfrOrig]
            apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
            refine tz_level_tag_ok hStBin horigR hneZ hm2_w ?_
            refine wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap × LkLevel)
              Prod.fst
              (fun ⟨out', H1, outL⟩ m3 =>
                st.H ⊆_heap H1 ∧
                LkAlgHeapInvLe M H1 (if out' = 0#64 then
                    rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest)) fr.lhs) st.res
                  else rcAdd1 (rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest))
                    fr.lhs) st.res) out') ∧
                (LkTwoZoneExtInv rt H1 LkPersistMap.empty
                  (ext0.insert st.stk st.stkCap) ⋆
                  (bytes st.stk (bytes64 (msLvlFramesWords (fr :: rest).reverse) ++
                    st.tail) ⋆ F)) m3 ∧
                (out' ≠ 0#64 → LiveLevelIn H1 out' outL ∧ LkLvlOk outL))
              (fun _ p m3 hp => hJout p m3 hp) fun Jmk hJmk => ?_
            cases isMax
            · rw [hfrOrig]; dsimp only [msLvlTag]; fsimp [wpU2]
              refine jnz_np2 (by decide) ?_
              apply wp_call_of_spec; apply hMkIMax
              dsimp only [vals, Arg.val, lkLevelMkIMaxLeSpec]
              exact ⟨M, st.H, rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest))
                  fr.lhs) st.res, ext0.insert st.stk st.stkCap, _, fr.lhsL, st.resL,
                hFrCur, hStBin, hlhsR, hresR, hlhsDb.1, hresDb.1, hlhsDb.2, hresDb.2, hm2_w,
                fun r H1 m3 hPin1 hSt1 hm3 hr =>
                  hJmk (r, H1, LkLevel.mkIMax fr.lhsL st.resL) m3
                    ⟨hPin1.1, hSt1, hm3, fun hr0 =>
                      let ⟨h1, h2⟩ := hr hr0
                      ⟨h1, h2, lkLevelNatsBound_mkIMax hlhsDb.2 hresDb.2⟩⟩⟩
            · rw [hfrOrig]; dsimp only [msLvlTag]; fsimp [wpU2]
              refine jnz_p2 rfl ?_
              apply wp_call_of_spec; apply hMkMax
              dsimp only [vals, Arg.val, lkLevelMkMaxLeSpec]
              exact ⟨M, st.H, rcAdd1 (rcAdd1 (rcAddList R0 (msLvlFramesOwned rest))
                  fr.lhs) st.res, ext0.insert st.stk st.stkCap, _, fr.lhsL, st.resL,
                hFrCur, hStBin, hlhsR, hresR, hlhsDb.1, hresDb.1, hlhsDb.2, hresDb.2, hm2_w,
                fun r H1 m3 hPin1 hSt1 hm3 hr =>
                  hJmk (r, H1, LkLevel.mkMax fr.lhsL st.resL) m3
                    ⟨hPin1.1, hSt1, hm3, fun hr0 =>
                      let ⟨h1, h2⟩ := hr hr0
                      ⟨h1, h2, lkLevelNatsBound_mkMax hlhsDb.2 hresDb.2⟩⟩⟩
          · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
            have horigNe0 : fr.origp ≠ 0#64 := by
              cases isMax <;> (
                rw [hfrOrig] at horigR; rcases horigR with ⟨_, _, hc, _, _⟩; exact hc.1)
            apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
            exact lkAlgLe_inc hStBin (liveLevelIn_liveObjAt2 horigR) hm2_w
              fun m3 hle1 hSt1 hm3 =>
                hJout (fr.origp, st.H.incAtN fr.origp 1, fr.orig) m3
                  ⟨hle1, by rw [ite_eq_right horigNe0]; exact hSt1, hm3,
                    fun _ => ⟨liveLevelIn_mono hle1 horigR, horigDb⟩⟩
      · have hcBin : ∃ u1p u2p, LkTwoZoneCtor st.H LkPersistMap.empty fr.origp
            (if isMax then 2 else 3) [u1p, u2p] (scalarToBytes i64 fr.orig.data) := by
          cases isMax <;> (rw [hfrOrig] at horigR ⊢; rcases horigR with ⟨a, b, hc, _, _⟩
                           exact ⟨a, b, hc⟩)
        obtain ⟨u1p, u2p, hcB⟩ := hcBin
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok_le hStBin hcB (idx := 0#32) (by simp) hm2_w ?_
        dsimp only [List.getElem_cons_zero]; fsimp [wpU2]
        by_cases hlEq : fr.lhs = u1p
        · refine jnz_p2 hlEq ?_
          refine wp_join_state1 (t := i32) (α := BitVec 32) id
            (fun unc m' => m' = m2 ∧ (unc = 0#32 ∨ unc = 1#32))
            (fun _ unc m' h => hJunc unc m' h) fun Junc2 hJunc2 => ?_
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine tz_ctor_get_ok_le hStBin hcB (idx := 1#32) (by simp) hm2_w ?_
          dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]; fsimp [wpU2]
          by_cases hrEq : st.res = u2p
          · exact jnz_p2 hrEq (hJunc2 1#32 m2 ⟨rfl, Or.inr rfl⟩)
          · exact jnz_np2 hrEq (hJunc2 0#32 m2 ⟨rfl, Or.inl rfl⟩)
        · exact jnz_np2 hlEq (hJunc 0#32 m2 ⟨rfl, Or.inl rfl⟩)

public section

theorem lk_level_instantiate_le_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hHasP : Γ.Has "lk_level_has_param" lkLevelHasParamSpec)
    (hLkP : Γ.Has "lk_level_lookup_param" lkLevelLookupParamLeSpec)
    (hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec)
    (hMkMax : Γ.Has "lk_level_mk_max" lkLevelMkMaxLeSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax" lkLevelMkIMaxLeSpec) :
    ∀ xs m Q X, lkLevelInstantiateLeSpec xs m Q X →
      Func.wp Γ lk_level_instantiate.body xs m Q X := by
  dsimp [lk_level_instantiate]
  rintro ⟨rt, pool, u0p, psp, vsp, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0, ext0, F, u0, lps, lvs, hFr0, hSt0, hu0, hdb0, hRu0, hps0, hRps0,
      hvs0, hvDb, hRvs0, hm0, hQ0⟩
  unfold Func.wp lk_level_instantiate_body
  have hu0Ne0 : u0p ≠ 0#64 := by
    cases u0 with
    | zero => rw [hu0]; decide
    | succ _ | param _ | mvar _ => rcases hu0 with ⟨_, hc, _⟩; exact hc.1
    | max _ _ | imax _ _ => rcases hu0 with ⟨_, _, hc, _, _⟩; exact hc.1
  refine wp_join_state0 (α := Unit) (fun _ m' => m' = m0)
    (fun _ _ _ hm' => by
      subst hm'; dsimp only [Blocks.get]
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine lkAlgLe_inc hSt0 (liveLevelIn_liveObjAt2 hu0) hm0 fun m1 hle1 hSt1 hm1 => ?_
      exact hQ0 u0p (H0.incAtN u0p 1) m1 hle1.to_on (by rw [ite_eq_right hu0Ne0]; exact hSt1) hm1
        fun _ => ⟨u0, liveLevelIn_mono hle1 hu0, hdb0⟩)
    fun Jsc hJsc => ?_
  apply wp_call_of_spec; apply hHasP; dsimp only [vals, Arg.val]
  refine tz_level_has_param_ok hSt0 hu0 hdb0 hm0 ?_
  cases hhp0 : u0.structHasParam with
  | false => fsimp [wpU2]; exact jnz_p2 rfl (hJsc () m0 rfl)
  | true =>
    fsimp [wpU2]; refine jnz_np2 (by decide) ?_
    cases lps with
    | nil =>
      have h1 : psp = 1#64 := hps0; subst h1
      exact ⟨fun _ => hJsc () m0 rfl, fun h => absurd h (by decide)⟩
    | cons p0 pRest =>
      have handP : (psp &&& 1#64) = 0#64 := by
        rcases hps0 with ⟨_, _, hc, _, _⟩; exact (isTaggedScalar_false_iff_and1_eq psp).mp hc.2.1
      refine ⟨fun h => absurd handP h, fun _ => ?_⟩
      cases lvs with
      | nil =>
        have h1 : vsp = 1#64 := hvs0; subst h1
        exact ⟨fun _ => hJsc () m0 rfl, fun h => absurd h (by decide)⟩
      | cons v0 vRest =>
        have handV : (vsp &&& 1#64) = 0#64 := by
          rcases hvs0 with ⟨_, _, hc, _, _⟩; exact (isTaggedScalar_false_iff_and1_eq vsp).mp hc.2.1
        refine ⟨fun h => absurd handV h, fun _ => ?_⟩
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_malloc_buf hm0 fun sraw m1 hresM => ?_
        rcases hresM with ⟨rfl, hm1⟩ |
            ⟨stkCap0, hsraw0, _, hszLe, _, _, _, hsrawFit, hsrawNone, _, hm1⟩
        · fsimp [wpU2]
          exact jnz_p2 rfl (hQ0 0#64 H0 m1 (LkHeapLeOn.refl _ H0)
            (by rw [ite_eq_left rfl]; exact hSt0) hm1 fun h => absurd rfl h)
        · have hcapGe : 384 ≤ stkCap0 := by simpa using hszLe
          obtain ⟨bs1, hbs1Len, hm1r⟩ := region_sep_unpack (by fperm hm1 :
            (region sraw stkCap0 ⋆ _) m1)
          fsimp [wpU2]; refine jnz_np2 hsraw0 ?_
          refine wp_join_state (ts := MsLvlLoopTs) (α := MsLvlLoopSt) MsLvlLoopSt.proj
            (fun st m' => MsLvlLoopInv M H0 R0 ext0 st ∧
              (st.oom = 0#32 → st.frames = [] ∧ st.hasRes = 1#32) ∧
              MsLvlLoopMem rt ext0 F st m')
            (fun _ st m' ⟨hinvB, hdoneB, hmB⟩ =>
              msLvl_after_loop_wp hFree hDec hSt0 hFr0 hinvB hdoneB hmB hQ0)
            fun B hB => ?_
          refine wp_while_record (ts := MsLvlLoopTs) (α := MsLvlLoopSt) MsLvlLoopSt.proj
            MsLvlLoopSt.meas (MsLvlLoopInv M H0 R0 ext0) (MsLvlLoopMem rt ext0 F) emp
            (fun _L hL => hL ⟨16#64, sraw, 0#64, u0p, 0#32, 0#64, 0#32, H0, stkCap0, [], bs1,
                u0, .zero⟩ m1
              ⟨LkHeapLeOn.refl _ H0, by simpa [msLvlCurRc, msLvlFramesOwned, rcAddList] using hSt0,
               hsraw0, hsrawNone, rfl, by dsimp; decide, by dsimp; decide, by dsimp; decide,
               hcapGe, by dsimp; omega, hsrawFit,
               by simp [hbs1Len], (fun _ h => by cases h), Or.inl rfl,
               fun _ => ⟨Or.inl rfl, trivial, fun _ => ⟨hu0, hdb0, hRu0⟩, (fun h => by cases h)⟩⟩
              (by rw [sep_emp]; unfold MsLvlLoopMem; dsimp only [List.reverse_nil, msLvlFramesWords,
                    List.flatMap_nil, bytes64, List.nil_append]; fperm hm1r))
            fun L st m2 hinv hm2 ih => ?_
          rw [sep_emp] at hm2; dsimp only [Blocks.get, MsLvlLoopSt.proj]
          have hinvF := hinv
          rcases hinv with ⟨h01, hStC, hstk0, hstkNone, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
            hstkCapLt, hstkFit, htotLen, hfrStLe, hoomOr, hok⟩
          have hL : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
              MsLvlLoopMem rt ext0 F st' m' → L st'.proj m' := fun st' m' hmt hi' hm' =>
            ih st' m' hmt hi' (by rw [sep_emp]; exact hm')
          have hFrCur : LkExtFramed (ext0.insert st.stk st.stkCap)
              (bytes st.stk (bytes64 (msLvlFramesWords st.frames.reverse) ++ st.tail) ⋆ F) :=
            msLvl_extFramed_insert_bytes hFr0 (by
              rw [List.length_append, bytes64_length, msLvlFramesWords_len, List.length_reverse]
              omega)
          fsimp [wpU2]
          rcases hoomOr with hoom0 | hoom1
          · refine jnz_p2 hoom0 (wp_fwd_join2 fun Jc hJc => ?_)
            have hJc' : ∀ st' m', st'.meas < st.meas → MsLvlLoopInv M H0 R0 ext0 st' →
                MsLvlLoopMem rt ext0 F st' m' → Jc st'.proj m' := fun st' m' hmt hi' hm' =>
              hJc _ m' (hL st' m' hmt hi' hm')
            obtain ⟨hhrOr, hfrsOk, hhr0Ok, hhr1Ok⟩ := hok hoom0
            apply FC.Head.head_wp_cmp_eq rfl rfl
            rcases hhrOr with hhr0 | hhr1
            · -- DESCENT (`hasRes = 0#32`)
              refine jnz_t2 (beq_iff_eq.mpr hhr0) (wp_fwd_join2 fun Jd hJd => ?_)
              exact msLvl_descent_wp (pool := pool) (B := B) (Q := Q) (X := X)
                hRealloc hTag hGet hInc hHasP hLkP hFr0 hSt0
                hps0 hRps0 hvs0 hvDb hRvs0 hinvF hm2 hoom0 hhr0 hL hJc' hJd
            · -- ASCENT (`hasRes = 1#32`)
              refine jnz_f2 (by rw [hhr1]; decide) ?_
              exact msLvl_ascent_wp (pool := pool) (psp := psp) (vsp := vsp) (L := L)
                (Q := Q) (X := X) hTag hGet hInc hDec hMkSucc hMkMax hMkIMax hFr0 hSt0
                hinvF hm2 hoom0 hhr1 hB hJc'
          · exact jnz_np2 (by rw [hoom1]; decide)
              (hB st m2 ⟨hinvF, (fun h => by rw [hoom1] at h; cases h), hm2⟩)

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lk_level_instantiate_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl2

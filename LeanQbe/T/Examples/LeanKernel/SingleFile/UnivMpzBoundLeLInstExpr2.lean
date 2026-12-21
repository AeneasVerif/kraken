/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstExpr1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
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
# Wave-E6 Inclusive-MPZ `lk_expr_instantiate_lparams` WP (`SingleFile/UnivMpzBoundLeLInstExpr2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) ascent and top-level
`lk_expr_instantiate_lparams_le_wp`, plus `sfMsUnfoldCoreLeSpec` & `sfMsUnfoldDefLeSpec`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstExpr2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  (bytes64_append region_sep_unpack bytes_to_region_sep bytes_u64_realloc_eq)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk (lkTwoZoneExt_realloc_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rc_le_add1 heapReach_mono_root heapReach_of_heapLeOn liveFootprint_reach)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
  (LkLiveObjAtH LiveLevelsIn liveLevelsIn_mono_on liveExprIn_liveObjAtH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
  (cacheBaseExtD allocMap_er_ins_d)
open scoped LeanQbe.T.FC

open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
  (lkTcUnfoldCoreLiveSpec lkTcUnfoldDefinitionLiveSpec lkApplyRevArgsLiveSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
  (lkExprMapFindRcLiveSpec lkExprMapInsertRcLiveSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2 (lkTcIsDeltaSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (lkSfEnvFindRtLocalSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlMk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstLvl2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstList
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstUpd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstExpr1
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLInstExpr2 leaked arch imports: {arch.toList}"

local fc_simp_set! wpU3b := [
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

private theorem jnz_t3b {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f3b {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p3b {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np3b {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩

private theorem wp_fwd_join3b {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

private abbrev MsLpContOk {craw : BitVec 64} (M : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat)
    (ext0 : AllocMap) (crawCap : Nat) (rt : BitVec 64) (F1 : Mem 64 → Prop)
    (st : MsLpLoopSt craw) (K : Cont MsLpLoopTs) : Prop :=
  ∀ (st' : MsLpLoopSt craw) m', st'.meas < st.meas →
    MsLpLoopInv M H0 R0 ext0 crawCap st' → MsLpLoopMem rt F1 st' m' → K st'.proj m'

private abbrev MsLpAscContOk {craw : BitVec 64} (M : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat)
    (ext0 : AllocMap) (crawCap : Nat) (rt : BitVec 64) (F1 : Mem 64 → Prop)
    (st : MsLpLoopSt craw) (Ka : Cont MsLpAscTs) : Prop :=
  ∀ (st' : MsLpLoopSt craw) m', st'.meas < st.meas →
    MsLpLoopInv M H0 R0 ext0 crawCap st' → MsLpLoopMem rt F1 st' m' →
    st'.cap = st.cap → st'.stk = st.stk →
    Ka (st'.top, st'.cur, st'.hasRes, st'.res, st'.oom, ()) m'


private theorem region_craw_rejoin3b {craw : BitVec 64} {crawCap : Nat}
    {A F : Mem 64 → Prop} {m : Mem 64} (hle : 408 ≤ crawCap) (hlt : crawCap < 2 ^ 64)
    (hm : (A ⋆ region craw 408 ⋆ (region (craw + 408#64) (crawCap - 408) ⋆ F)) m) :
    (A ⋆ region craw crawCap ⋆ F) m := by
  rw [region_split_at (p := craw) (a := 408) (b := crawCap) hle (by omega)]; fperm hm

private theorem fperm_mem {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m)
    (himp : ∀ m', P m' → Q m') : Q m := himp m h

/-! ## 3. Ascent Helpers (`msLp_post_upd_wp`, `msLp_ascent_tail_wp`, `msLp_ascent_wp`) -/

private theorem msLp_was_shared_join {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt orig : BitVec 64} {origE : LkExpr} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {b : Tup Val [i32] → Expr Val Cont [i64]}
    (hSt : LkAlgHeapInvLe M H R) (horig : LiveExprIn H orig origE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hk : ∀ ws : BitVec 32, (ws = 0#32 ∨ ws = 1#32) → wp Γ Q X (b (ws, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons b .nil) fun Js =>
      .call "lk_is_likely_unshared" (as := [i64]) (bs := [i32]) (.var orig, ()) fun u =>
        .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (.var u.1, .imm 0, ())) fun c =>
          .jnz (.var c.1) (.jump Js.1 (.imm 1, ())) (.jump Js.1 (.imm 0, ()))) m := by
  refine wp_fwd_join3b fun J hJ => ?_
  apply wp_call_of_spec; apply env.hUnsh; dsimp only [vals, Arg.val]
  refine tz_expr_unsh_ok_le hSt horig hm fun u hu => ?_; fsimp [wpU3b]
  rcases hu with rfl | rfl
  · exact jnz_p3b rfl (hJ (1#32, ()) m (hk 1#32 (Or.inr rfl)))
  · exact jnz_np3b (by decide) (hJ (0#32, ()) m (hk 0#32 (Or.inl rfl)))

private theorem msLp_post_upd_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt craw out : BitVec 64} {wasShared : BitVec 32}
    {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {F : Mem 64 → Prop} {st : MsLpLoopSt craw} {fr : MsLpFrame} {rest : List MsLpFrame}
    {outE : LkExpr} {m1 : Mem 64} {Q : Post [i64]} {X : XPost} {JaOut : Cont MsLpAscTs}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hfrEq : st.frames = fr :: rest) (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hfrWk : msLpFrameWork fr.orig fr.st = 2)
    (hle1 : LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
      rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q))) st.H H1)
    (hSt1 : LkAlgHeapInvLe M H1 (if out = 0#64 then
        fun q => rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q
      else rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
        lkRepSlotRc st.cb.slots q) out))
    (hout : out ≠ 0#64 → LiveExprIn H1 out outE ∧ LkExprOk outE fr.orig)
    (hm1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (msLpFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
      region (craw + 408#64) (crawCap - 408) ⋆ F) m1)
    (hJa : MsLpAscContOk M H0 R0 ext0 crawCap rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st JaOut) :
    wp Γ Q X
      (.group (sig := [[i64, i32]])
        (fun _ => .cons (fun p3 =>
          .jump JaOut (.var (st.top - (1 : BitVec 64)), .var st.cur,
            .var st.hasRes, .var p3.1, .var p3.2.1, ())) .nil)
        fun Ju =>
          .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (.var out, .imm 0, ())) fun pc =>
            .jnz (.var pc.1) (.jump Ju.1 (.var st.res, .imm 1, ()))
              (.group (sig := [[]])
                (fun _ => .cons (fun _ => .jump Ju.1 (.var out, .var st.oom, ())) .nil)
                fun J2 =>
                  .let_ (Op.mk (.cmp .ne i32 .bool (by decide))
                    (.var wasShared, .imm 0, ())) fun pw =>
                    .jnz (.var pw.1)
                      (.call "lk_rep_cache_insert" (as := [i64, i64, i64, i32, i64]) (bs := [i64])
                        (.var rt, .var craw, .var fr.origp, .imm 0, .var out, ())
                        fun _ => .jump J2.1 ())
                      (.jump J2.1 ()))) m1 := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  rcases hinv with ⟨h01, _, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe, hcapPos,
    hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, _, _⟩ := hok hoom0
  rw [hfrEq] at hfrsOk hflen htotLen hfrStLe
  rcases hfrsOk with ⟨⟨horig0, hRorig, _⟩, _, hrestOk⟩
  simp only [List.length_cons] at hflen htotLen
  obtain ⟨htpSub, htlPop⟩ := msLp_pop_arith (fr := fr) hflen htotLen
  have hrestStLe : ∀ f ∈ rest, f.st ≤ 2 := fun f hf => hfrStLe f (List.mem_cons_of_mem fr hf)
  have h01_1 := step_trans3 hSt0 (fun q => Nat.le_trans (rcAddList_ge_base R0 _ q)
    (Nat.le_add_right _ _)) h01 hle1
  have hcb1 := msRepCacheWf_step (fun _ => Nat.le_add_left _ _) hle1 hcbWf
  have hrest1 := msLpFramesOk_step (fun _ => Nat.le_add_right _ _) hle1 hrestOk
  refine wp_fwd_join3b fun Ju hJu => ?_; fsimp [wpU3b]
  by_cases ho0 : out = 0#64
  · rw [ite_eq_left ho0] at hSt1
    exact jnz_p3b ho0 (hJu _ m1 (by
      fsimp [wpU3b]
      exact hJa { st with
          top := st.top - 1#64, oom := 1#32, H := H1, frames := rest,
          tail := bytes64 fr.words ++ st.tail } m1
        (by simp [MsLpLoopSt.meas, hoom0]; omega)
        ⟨h01_1, by simpa [msLpCurRc] using hSt1, hstk0, hstkCraw, hstkNone, hbase, hcb1,
          htpSub.symm, by dsimp only; rw [htpSub]; omega, hcapPos, hcapLe, hstkCapLe, hstkCapLt,
          hstkFit, htlPop, hrestStLe, Or.inr rfl, fun h => by cases h⟩
        (by unfold MsLpLoopMem; dsimp only; fperm hm1) rfl rfl))
  · rw [ite_eq_right ho0] at hSt1; obtain ⟨houtR, houtMd⟩ := hout ho0
    refine jnz_np3b ho0 ?_
    refine wp_join_state0 (α := LkHeapMap × AllocMap × LkRepCacheBuf craw)
      (fun ⟨H2, ext2, cb2⟩ m2 =>
        H1 ⊆_heap H2 ∧
        cacheBaseExtD craw cb2 ext2 = (ext0.insert craw crawCap).insert st.stk st.stkCap ∧
        MsRepCacheWf cb2 ext2 H0 H2 R0 ∧
        LkAlgHeapInvLe M H2 (rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
          lkRepSlotRc cb2.slots q) out) ∧
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ cb2.mem ⋆
          bytes st.stk (bytes64 (msLpFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
          region (craw + 408#64) (crawCap - 408) ⋆ F) m2)
      (fun _ ⟨H2, ext2, cb2⟩ m2 ⟨hle12, hbase2, hcb2, hSt2, hm2⟩ => by
        exact hJu _ m2 (by
          fsimp [wpU3b]; rw [hhr1]
          exact hJa { st with
              top := st.top - 1#64, hasRes := 1#32, res := out, H := H2, ext := ext2, cb := cb2,
              frames := rest, tail := bytes64 fr.words ++ st.tail,
              topE := fr.orig, resE := outE } m2
            (by simp only [MsLpLoopSt.meas, hfrEq, msLpStackWork, hoom0, hhr1, hfrWk, ne_eq,
                  not_true_eq_false, ↓reduceIte, show ¬(1#32 : BitVec 32) = 0#32 by decide]; omega)
            ⟨h01_1.trans hle12.to_on, by simpa [msLpCurRc, hoom0] using hSt2,
             hstk0, hstkCraw, hstkNone, hbase2, hcb2, htpSub.symm,
             by dsimp only; rw [htpSub]; omega, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit,
             htlPop, hrestStLe, Or.inl hoom0,
             fun _ => ⟨Or.inr rfl,
               msLpFramesOk_step (Rcur := rcAddList R0 (msLpFramesOwned rest))
                 (fun _ => Nat.le_refl _) hle12.to_on hrest1,
               (fun h => by cases h), fun _ => ⟨liveExprIn_mono hle12 houtR, houtMd⟩⟩⟩
            (by unfold MsLpLoopMem; dsimp only; fperm hm2) rfl rfl))
      fun J2 hJ2 => ?_
    fsimp [wpU3b]; by_cases hws : wasShared = 0#32
    · exact ⟨fun h => absurd hws h, fun _ =>
        hJ2 (H1, st.ext, st.cb) m1 ⟨LkHeapLe.refl H1, hbase, hcb1, hSt1, hm1⟩⟩
    · refine ⟨fun _ => ?_, fun h => absurd h hws⟩
      have hStIns : LkAlgHeapInvLe M H1 (fun q =>
          rcAdd1 (rcAddList R0 (msLpFramesOwned rest)) out q + lkRepSlotRc st.cb.slots q) := by
        have hEq : rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
              lkRepSlotRc st.cb.slots q) out =
            fun q => rcAdd1 (rcAddList R0 (msLpFramesOwned rest)) out q +
              lkRepSlotRc st.cb.slots q := by funext q; simp only [rcAdd1]; omega
        rwa [hEq] at hSt1
      have hstkPos : 0 < (bytes64 (msLpFramesWords rest.reverse) ++
          (bytes64 fr.words ++ st.tail)).length := by
        rw [List.length_append, bytes64_length, msLpFramesWords_len, List.length_reverse]; omega
      apply wp_call_of_spec; apply env.hRepIns; dsimp only [vals, Arg.val]
      refine msRepCache_insert (cacheBaseExtD_craw_ne_none3 hstkCraw hbase)
        (msLp_extFramed_spill hFr0 hstkPos hbase) hStIns hcb1 horig0 hRorig houtR houtMd
        (by fperm hm1) fun _ H2 ext2 cb2 m2 hle12 hExt2 hcb2 hSt2 hm2 =>
        hJ2 (H2, ext2, cb2) m2 ⟨hle12, by rw [cacheBaseExtD_ins_pres3 hExt2, hbase], hcb2,
          by have hEq : (fun q => rcAdd1 (rcAddList R0 (msLpFramesOwned rest)) out q +
                lkRepSlotRc cb2.slots q) =
              rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
                lkRepSlotRc cb2.slots q) out := by funext q; simp only [rcAdd1]; omega
             rwa [hEq] at hSt2, by fperm hm2⟩

private theorem msLp_ascent_adv_wp {M : Nat} {rt craw : BitVec 64} {H0 : LkHeapMap}
    {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat} {F : Mem 64 → Prop}
    {st : MsLpLoopSt craw} {fr fr2 : MsLpFrame} {rest : List MsLpFrame}
    {ch : LkExpr} {chp : BitVec 64} {m1 : Mem 64} {Ja : Cont MsLpAscTs}
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hfrEq : st.frames = fr :: rest) (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hRcEq : rcAdd1 (rcAddList R0 (msLpFramesOwned (fr :: rest))) st.res =
      rcAddList R0 (msLpFramesOwned (fr2 :: rest)))
    (horigEq : fr2.orig = fr.orig)
    (hfr2St : fr2.st ≤ 2) (hfr2Wf : fr2.Wf H0 st.H R0) (hexp2 : fr2.expectChild = ch)
    (hch0 : LiveExprIn H0 chp ch) (hRch : HeapReach H0 (rcSupp R0) chp)
    (hwk : msLpFrameWork fr2.orig fr2.st + msLpDfsWork ch < msLpFrameWork fr.orig fr.st)
    (hm1 : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (msLpFramesWords (fr2 :: rest).reverse) ++ st.tail) ⋆
      region (craw + 408#64) (crawCap - 408) ⋆ F) m1)
    (hJa : MsLpAscContOk M H0 R0 ext0 crawCap rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Ja) :
    Ja (st.top, chp, 0#32, 0#64, st.oom, ()) m1 := by
  rcases hinv with ⟨h01, hStC, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe, hcapPos,
    hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, _, _⟩ := hok hoom0
  rw [hfrEq] at hfrsOk hflen htotLen hfrStLe hStC
  have hStN : LkAlgHeapInvLe M st.H (msLpCurRc R0 st.cb (fr2 :: rest) st.oom 0#32 0#64) := by
    have h1 : msLpCurRc R0 st.cb (fr :: rest) st.oom st.hasRes st.res =
        msLpCurRc R0 st.cb (fr2 :: rest) st.oom 0#32 0#64 := by
      funext q; simp only [msLpCurRc, hoom0, hhr1, ↓reduceIte,
        show ¬(0#32 : BitVec 32) = 1#32 by decide, and_true, and_false]
      have h := congrFun hRcEq q; simp only [rcAdd1] at h ⊢; omega
    rwa [h1] at hStC
  exact hJa { st with cur := chp, hasRes := 0#32, res := 0#64, frames := fr2 :: rest, topE := ch }
    m1 (by simp only [MsLpLoopSt.meas, hfrEq, msLpStackWork, hoom0, hhr1, ne_eq,
          not_true_eq_false, ↓reduceIte, show ¬(1#32 : BitVec 32) = 0#32 by decide]; omega)
    ⟨h01, hStN, hstk0, hstkCraw, hstkNone, hbase, hcbWf, by simpa using hflen, htopLe, hcapPos,
     hcapLe, hstkCapLe, hstkCapLt, hstkFit, by simpa using htotLen,
     fun f hf => by
       rcases List.mem_cons.mp hf with rfl | h
       · exact hfr2St
       · exact hfrStLe f (List.mem_cons_of_mem fr h),
     Or.inl hoom0,
     fun _ => ⟨Or.inl rfl, ⟨hfr2Wf, hexp2, horigEq ▸ hfrsOk.2.2⟩, fun _ => ⟨hch0, hRch⟩,
       (fun h => by cases h)⟩⟩
    (by unfold MsLpLoopMem; dsimp only; fperm hm1) rfl rfl

private theorem msLp_ascent_tail_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt pool e0p psp vsp craw sraw : BitVec 64}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {F : Mem 64 → Prop} {B L Jc : Cont MsLpLoopTs} {Ja1 : Cont MsLpAscTs}
    {st : MsLpLoopSt craw} {fr : MsLpFrame} {rest : List MsLpFrame} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hBnd0 : LkHeapMpzBoundWfOnReach H0 (rcSupp R0))
    (hFr0 : LkExtFramed ext0 F)
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hfrEq : st.frames = fr :: rest) (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (htailC : match fr.orig with | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True | _ => False)
    (hm : MsLpLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hJa1 : MsLpAscContOk M H0 R0 ext0 crawCap rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Ja1) :
    wp Γ Q X (msLpAscentTailExpr rt pool e0p psp vsp craw sraw B L Jc Ja1
      fr.origp (BitVec.ofNat 64 fr.st) (lkExprTag fr.orig) st.proj) m := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  have hinvF := hinv
  rcases hinv with ⟨h01, hStC, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe, hcapPos,
    hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, _, hhr1Ok⟩ := hok hoom0
  obtain ⟨hresR, hresMd⟩ := hhr1Ok hhr1
  rw [hfrEq] at hfrsOk hflen htotLen hfrStLe hStC
  unfold MsLpLoopMem at hm; rw [hfrEq] at hm
  rcases hfrsOk with ⟨⟨horig0, hRorig, hstWf⟩, hexp, hrestOk⟩
  simp only [List.length_cons] at hflen htotLen
  obtain ⟨htpSub, htlPop⟩ := msLp_pop_arith (fr := fr) hflen htotLen
  have hfitL : 32 * (rest.length + 1) + st.tail.length < 2 ^ 64 := by omega
  have haddr1 := bv64_w4_off (stk := st.stk) (top := st.top - 1#64) 1 (by omega) (by decide)
  rw [htpSub] at haddr1
  have haddr2 := bv64_w4_off (stk := st.stk) (top := st.top - 1#64) 2 (by omega) (by decide)
  rw [htpSub] at haddr2
  have haddr3 := bv64_w4_off (stk := st.stk) (top := st.top - 1#64) 3 (by omega) (by decide)
  rw [htpSub] at haddr3
  have hStAsc : LkAlgHeapInvLe M st.H (rcAdd1 (fun q =>
      rcAddList R0 (msLpFramesOwned (fr :: rest)) q + lkRepSlotRc st.cb.slots q) st.res) := by
    simpa [msLpCurRc, hoom0, hhr1] using hStC
  have horigH := liveExprIn_mono_on h01 (heapClosed_reach H0 _) hRorig horig0
  have hstkPos : 0 < (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ st.tail).length := by
    rw [List.length_append, bytes64_length, msLpFramesWords_len, List.length_reverse,
      List.length_cons]; omega
  have hFrCur := msLp_extFramed_full hFr0 hstkPos hbase hcbWf
  have hmB : (bytes st.stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ st.tail) ⋆
      (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆ F1)) m := by fperm hm
  have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ st.tail) ⋆
        region (craw + 408#64) (crawCap - 408) ⋆ F)) m := by fperm hm
  have hCtorEq : ∀ {t : Nat} {os1 os2 : List (BitVec 64)} {sc1 sc2 : List UInt8},
      LkTwoZoneCtor st.H LkPersistMap.empty fr.origp t os1 sc1 →
      LkTwoZoneCtor H0 LkPersistMap.empty fr.origp t os2 sc2 → os1 = os2 := by
    intro t os1 os2 sc1 sc2 hc1 hc2
    rcases hc1 with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, h, _⟩⟩
    · rcases hc2 with ⟨_, _, ⟨o0, ho0, _, _, hp0⟩ | ⟨_, h, _⟩⟩
      · obtain ⟨o', ho', hpe', _⟩ := h01 fr.origp o0 hRorig ho0
        have := Option.some.inj (ho'.symm.trans ho); subst this
        have := (hpe'.trans hp0).symm.trans hp; cases this; rfl
      · cases h
    · cases h
  dsimp only [msLpAscentTailExpr, msLpAscentExpr, msLpIterExpr, msLpLoopRoot, kF3, kL03, kLet3,
    kLoad3, kCall3, kJnzT3, kJnzE3, kGrpB03, kGrpE3, lk_expr_instantiate_lparams_body, Blocks.get,
    MsLpLoopSt.proj]
  refine wp_fwd_join3b fun Ja2 hJa2 => ?_
  have hJa2' : MsLpAscContOk M H0 R0 ext0 crawCap rt F1 st Ja2 := fun st' m' hmt hi' hm' hc hs =>
    hJa2 _ m' (by fsimp [wpU3b]; exact hJa1 st' m' hmt hi' hm' hc hs)
  rcases fr with ⟨orig, origp, fst, s2, s2E, s3, s3E⟩
  dsimp only [MsLpFrame.expectChild] at hexp
  cases he : orig with
  | letE nm ty val b nd =>
    rw [he] at hexp hstWf; have horigH' := he ▸ horigH; have horig0' := he ▸ horig0
    rcases horigH' with ⟨np, tp, vp, bp, hcL, _, _, _, _⟩
    rcases horig0' with ⟨np0, tp0, vp0, bp0, hcL0, _, _, hv0, hb0⟩
    have hEqL := hCtorEq hcL hcL0
    injection hEqL with _ hEq2; injection hEq2 with _ hEq3; injection hEq3 with hvpEq hEq4
    injection hEq4 with hbpEq _; subst hvpEq; subst hbpEq
    dsimp only [lkExprTag]; fsimp [wpU3b]; refine jnz_p3b rfl (wp_fwd_join3b fun Ja3 hJa3 => ?_)
    have hJa3' : MsLpAscContOk M H0 R0 ext0 crawCap rt F1 st Ja3 := fun st' m' hmt hi' hm' hc hs =>
      hJa3 _ m' (by fsimp [wpU3b]; exact hJa2' st' m' hmt hi' hm' hc hs)
    fsimp [wpU3b]
    rcases hstWf with rfl | ⟨rfl, hs2R, hs2Md⟩ | ⟨rfl, hs2R, hs2Md, hs3R, hs3Md⟩
    · simp only [↓reduceIte] at hexp; rw [← hexp] at hresMd
      refine jnz_p3b rfl ?_
      let fr1 : MsLpFrame := ⟨orig, origp, 1, s2, s2E, s3, s3E⟩
      let fr2 : MsLpFrame := ⟨orig, origp, 1, st.res, st.resE, s3, s3E⟩
      obtain ⟨o1, m1a⟩ := msLp_stk4_store_top
        (fr := ⟨orig, origp, 0, s2, s2E, s3, s3E⟩) (fr' := fr1)
        1 1#64 (by decide) (by simp [fr1, MsLpFrame.words]) hfitL hmB haddr1
      obtain ⟨o2, m1b⟩ := msLp_stk4_store_top (fr := fr1) (fr' := fr2) 2 st.res (by decide)
        (by simp [fr1, fr2, MsLpFrame.words]) hfitL m1a haddr2
      refine ⟨o1, o2, ?_⟩
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok_le hStAsc hcL (idx := 2#32) (by simp)
        (fperm_mem m1b fun _ hm => by fperm hm) ?_
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      exact msLp_ascent_adv_wp (fr2 := fr2) hinvF hfrEq hoom0 hhr1
        (by rw [msLp_owned_st0 _ _ _ rfl, msLp_owned_st1 _ fr2 _ rfl]) rfl
        (by dsimp only [fr2]; decide)
        ⟨horig0, hRorig, by dsimp [fr2]; rw [he]; exact Or.inr (Or.inl ⟨rfl, hresR, hresMd⟩)⟩
        (by simp [fr2, MsLpFrame.expectChild, he]) hv0
        (reach_child_back3 hSt0 h01 hRorig hcL
          (List.mem_cons_of_mem np (List.mem_cons_of_mem tp List.mem_cons_self)))
        (by dsimp [fr2]; rw [he]; simp [msLpFrameWork]; omega)
        (fperm_mem m1b fun _ hm => by dsimp only [F1] at hm; fperm hm)
        hJa3'
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hexp; rw [← hexp] at hresMd
      refine jnz_np3b (by decide) (wp_fwd_join3b fun Ja4 hJa4 => ?_); fsimp [wpU3b]
      refine jnz_p3b rfl ?_
      let fr1 : MsLpFrame := ⟨orig, origp, 2, s2, s2E, s3, s3E⟩
      let fr2 : MsLpFrame := ⟨orig, origp, 2, s2, s2E, st.res, st.resE⟩
      obtain ⟨o1, m1a⟩ := msLp_stk4_store_top
        (fr := ⟨orig, origp, 1, s2, s2E, s3, s3E⟩) (fr' := fr1)
        1 2#64 (by decide) (by simp [fr1, MsLpFrame.words]) hfitL hmB haddr1
      obtain ⟨o2, m1b⟩ := msLp_stk4_store_top (fr := fr1) (fr' := fr2) 3 st.res (by decide)
        (by simp [fr1, fr2, MsLpFrame.words]) hfitL m1a haddr3
      refine ⟨o1, o2, ?_⟩
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok_le hStAsc hcL (idx := 3#32) (by simp)
        (fperm_mem m1b fun _ hm => by fperm hm) ?_
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      exact msLp_ascent_adv_wp (fr2 := fr2) hinvF hfrEq hoom0 hhr1
        (by rw [msLp_owned_st1 _ _ _ rfl, msLp_owned_st2 _ fr2 _ rfl]) rfl
        (by dsimp only [fr2]; decide)
        ⟨horig0, hRorig,
          by dsimp [fr2]; rw [he]; exact Or.inr (Or.inr ⟨rfl, hs2R, hs2Md, hresR, hresMd⟩)⟩
        (by simp [fr2, MsLpFrame.expectChild, he]) hb0
        (reach_child_back3 hSt0 h01 hRorig hcL
          (List.mem_cons_of_mem np
            (List.mem_cons_of_mem tp (List.mem_cons_of_mem vp List.mem_cons_self))))
        (by dsimp [fr2]; rw [he]; simp [msLpFrameWork])
        (fperm_mem m1b fun _ hm => by dsimp only [F1] at hm; fperm hm)
        fun st' m' hmt hi' hm' hc hs =>
          hJa4 _ m' (by fsimp [wpU3b]; exact hJa3' st' m' hmt hi' hm' hc hs)
    · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hexp
      rw [← hexp] at hresMd
      refine jnz_np3b (by decide) (wp_fwd_join3b fun Ja4 hJa4 => ?_); fsimp [wpU3b]
      refine jnz_np3b (by decide) ?_
      refine msLp_stk4_load 2 s2 (by decide) rfl hfitL hmB haddr2 ?_
      refine msLp_stk4_load 3 s3 (by decide) rfl hfitL hmB haddr3 ?_
      refine msLp_was_shared_join env hStAsc horigH hm_w fun ws _ => ?_
      have hStLet : LkAlgHeapInvLe M st.H (rcAdd1 (rcAdd1 (rcAdd1 (fun q =>
          rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q) s2) s3) st.res) := by
        have hEq : rcAdd1 (fun q =>
              rcAddList R0 (msLpFramesOwned (⟨orig, origp, 2, s2, s2E, s3, s3E⟩ :: rest)) q +
              lkRepSlotRc st.cb.slots q) st.res =
            rcAdd1 (rcAdd1 (rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
              lkRepSlotRc st.cb.slots q) s2) s3) st.res := by
          rw [msLp_owned_st2 _ _ _ rfl]; funext q; simp only [rcAdd1]; omega
        rwa [hEq] at hStAsc
      have hRorigC : HeapReach st.H (rcSupp (fun q =>
          rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q)) origp :=
        reach_step3 hSt0 (fun q => Nat.le_trans (rcAddList_ge_base R0 (msLpFramesOwned rest) q)
          (Nat.le_add_right _ _)) h01 hRorig
      apply wp_call_of_spec; apply env.hUpdLet; dsimp only [vals, Arg.val]
      refine msUpd_expr_let hFrCur hStLet (he ▸ horigH) hRorigC hs2R hs3R hresR hm_w
        fun out H1 m1 hle1 hSt1 hm1 hout => ?_
      rw [bytes64_msLp_pop] at hm1
      exact msLp_post_upd_wp env (outE := .letE nm s2E s3E st.resE nd) hSt0 hFr0 hinvF hfrEq hoom0
        hhr1 (by rw [he]; rfl) hle1 hSt1 (fun ho0 => ⟨hout ho0, by simp [lkMDataDepth],
          (reach_to_exprNb (e := .letE nm ty val b nd) hBnd0 (he ▸ horig0) hRorig).1,
          hs2Md.2, hs3Md.2, hresMd.2⟩)
        (by fperm hm1) fun st' m' hmt hi' hm' hc hs =>
          hJa4 _ m' (by fsimp [wpU3b]; exact hJa3' st' m' hmt hi' hm' hc hs)
  | mdata md e' =>
    rw [he] at hexp hstWf; subst hstWf; rw [← hexp] at hresMd
    have hStPop : LkAlgHeapInvLe M st.H (rcAdd1 (fun q =>
        rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q) st.res) := by
      rwa [msLp_owned_st0 _ _ _ rfl] at hStAsc
    have hRorigC : HeapReach st.H (rcSupp (fun q =>
        rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q)) origp :=
      reach_step3 hSt0 (fun q => Nat.le_trans (rcAddList_ge_base R0 (msLpFramesOwned rest) q)
        (Nat.le_add_right _ _)) h01 hRorig
    dsimp only [lkExprTag]; fsimp [wpU3b]
    refine jnz_np3b (by decide) (msLp_was_shared_join env hStAsc horigH hm_w fun ws _ => ?_)
    refine wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap × LkExpr) Prod.fst
      (fun ⟨out, H1, outE⟩ m1 =>
        LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
          rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q))) st.H H1 ∧
        LkAlgHeapInvLe M H1 (if out = 0#64 then
            fun q => rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q
          else rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
            lkRepSlotRc st.cb.slots q) out) ∧
        (out ≠ 0#64 → LiveExprIn H1 out outE ∧ LkExprOk outE orig) ∧
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
          bytes st.stk (bytes64 (msLpFramesWords rest.reverse) ++
            (bytes64 (⟨orig, origp, 0, s2, s2E, s3, s3E⟩ : MsLpFrame).words ++ st.tail)) ⋆
          region (craw + 408#64) (crawCap - 408) ⋆ F) m1)
      (fun _ ⟨out, H1, outE⟩ m1 ⟨hle1, hSt1, hout, hm1⟩ =>
        msLp_post_upd_wp env (outE := outE) hSt0 hFr0 hinvF hfrEq hoom0 hhr1 (by rw [he]; rfl)
          hle1 hSt1 hout hm1 hJa2')
      fun Jo hJo => by
        fsimp [wpU3b]
        refine jnz_p3b rfl ?_
        have hDepth : lkMDataDepth st.resE + 1 ≤ M := by
          have hM := (hStAsc.2.2.1 origp (.mdata md e') (he ▸ horigH)).1
          have hresM := hresMd.1
          dsimp only [lkMDataDepth, MsLpFrame.expectChild] at hM hresM; omega
        apply wp_call_of_spec; apply env.hUpdMData; dsimp only [vals, Arg.val]
        refine msUpd_expr_mdata hFrCur hStPop (he ▸ horigH) hRorigC hresR hDepth hm_w
          fun out H1 m1 hle1 hSt1 hm1 hout => by
            rw [bytes64_msLp_pop] at hm1
            exact hJo (out, H1, .mdata md st.resE) m1
              ⟨hle1, hSt1,
                fun ho0 => ⟨hout ho0, by rw [he]; simp [lkMDataDepth]; exact hresMd.1, hresMd.2⟩,
               by fperm hm1⟩
  | proj sn idx e' =>
    rw [he] at hexp hstWf; subst hstWf; rw [← hexp] at hresMd
    have hStPop : LkAlgHeapInvLe M st.H (rcAdd1 (fun q =>
        rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q) st.res) := by
      rwa [msLp_owned_st0 _ _ _ rfl] at hStAsc
    have hRorigC : HeapReach st.H (rcSupp (fun q =>
        rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q)) origp :=
      reach_step3 hSt0 (fun q => Nat.le_trans (rcAddList_ge_base R0 (msLpFramesOwned rest) q)
        (Nat.le_add_right _ _)) h01 hRorig
    dsimp only [lkExprTag]; fsimp [wpU3b]
    refine jnz_np3b (by decide) (msLp_was_shared_join env hStAsc horigH hm_w fun ws _ => ?_)
    refine wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap × LkExpr) Prod.fst
      (fun ⟨out, H1, outE⟩ m1 =>
        LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
          rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q))) st.H H1 ∧
        LkAlgHeapInvLe M H1 (if out = 0#64 then
            fun q => rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q
          else rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
            lkRepSlotRc st.cb.slots q) out) ∧
        (out ≠ 0#64 → LiveExprIn H1 out outE ∧ LkExprOk outE orig) ∧
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
          bytes st.stk (bytes64 (msLpFramesWords rest.reverse) ++
            (bytes64 (⟨orig, origp, 0, s2, s2E, s3, s3E⟩ : MsLpFrame).words ++ st.tail)) ⋆
          region (craw + 408#64) (crawCap - 408) ⋆ F) m1)
      (fun _ ⟨out, H1, outE⟩ m1 ⟨hle1, hSt1, hout, hm1⟩ =>
        msLp_post_upd_wp env (outE := outE) hSt0 hFr0 hinvF hfrEq hoom0 hhr1 (by rw [he]; rfl)
          hle1 hSt1 hout hm1 hJa2')
      fun Jo hJo => by
        fsimp [wpU3b]
        refine jnz_np3b (by decide) ?_
        apply wp_call_of_spec; apply env.hUpdProj; dsimp only [vals, Arg.val]
        refine msUpd_expr_proj hFrCur hStPop (he ▸ horigH) hRorigC hresR hm_w
          fun out H1 m1 hle1 hSt1 hm1 hout => by
            rw [bytes64_msLp_pop] at hm1
            exact hJo (out, H1, .proj sn idx st.resE) m1
              ⟨hle1, hSt1, fun ho0 => ⟨hout ho0, by simp [lkMDataDepth],
                (reach_to_exprNb (e := .proj sn idx e') hBnd0 (he ▸ horig0) hRorig).1,
                (reach_to_exprNb (e := .proj sn idx e') hBnd0 (he ▸ horig0) hRorig).2.1,
                hresMd.2⟩, by fperm hm1⟩
  | _ => rw [he] at htailC; exact False.elim htailC

private theorem msLp_ascent_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt pool e0p psp vsp craw sraw : BitVec 64}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {F : Mem 64 → Prop} {B L Jc : Cont MsLpLoopTs} {st : MsLpLoopSt craw} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hBnd0 : LkHeapMpzBoundWfOnReach H0 (rcSupp R0))
    (hFr0 : LkExtFramed ext0 F)
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hm : MsLpLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hB : ∀ (bst : MsLpLoopSt craw) m',
      MsLpLoopInv M H0 R0 ext0 crawCap bst →
      (bst.oom = 0#32 → bst.frames = [] ∧ bst.hasRes = 1#32) →
      MsLpLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) bst m' → B bst.proj m')
    (hJc : MsLpContOk M H0 R0 ext0 crawCap rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st Jc) :
    wp Γ Q X (msLpAscentExpr rt pool e0p psp vsp craw sraw B L Jc st.proj) m := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  have hinvF := hinv
  dsimp only [msLpAscentExpr, msLpIterExpr, msLpLoopRoot, kF3, kL03, kLet3, kCall3, kJnzT3, kJnzE3,
    kGrpB03, kGrpE3, lk_expr_instantiate_lparams_body, Blocks.get, MsLpLoopSt.proj]
  apply FC.Head.head_wp_cmp_eq rfl rfl
  cases hfrEq : st.frames with
  | nil =>
    have hflen := hinv.2.2.2.2.2.2.2.1; rw [hfrEq] at hflen
    have htop0 : st.top = 0#64 := BitVec.eq_of_toNat_eq (by
      simp only [List.length_nil] at hflen; change st.top.toNat = 0; omega)
    exact jnz_t3b (beq_iff_eq.mpr htop0) (hB st m hinvF (fun _ => ⟨hfrEq, hhr1⟩) hm)
  | cons fr rest =>
    rcases hinv with ⟨h01, hStC, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe, hcapPos,
      hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
    obtain ⟨_, hfrsOk, _, hhr1Ok⟩ := hok hoom0
    obtain ⟨hresR, hresMd⟩ := hhr1Ok hhr1
    rw [hfrEq] at hfrsOk hflen htotLen hfrStLe hStC
    unfold MsLpLoopMem at hm; rw [hfrEq] at hm
    rcases hfrsOk with ⟨⟨horig0, hRorig, hstWf⟩, hexp, hrestOk⟩
    simp only [List.length_cons] at hflen htotLen
    have htopNe0 : st.top ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h; simp at this; omega
    obtain ⟨htpSub, _⟩ := msLp_pop_arith (fr := fr) hflen htotLen
    have hfitL : 32 * (rest.length + 1) + st.tail.length < 2 ^ 64 := by omega
    have haddr0 := bv64_w4_off0 (stk := st.stk) (top := st.top - 1#64) (by omega)
    rw [htpSub] at haddr0
    have haddr1 := bv64_w4_off (stk := st.stk) (top := st.top - 1#64) 1 (by omega) (by decide)
    rw [htpSub] at haddr1
    have haddr2 := bv64_w4_off (stk := st.stk) (top := st.top - 1#64) 2 (by omega) (by decide)
    rw [htpSub] at haddr2
    have hStAsc : LkAlgHeapInvLe M st.H (rcAdd1 (fun q =>
        rcAddList R0 (msLpFramesOwned (fr :: rest)) q + lkRepSlotRc st.cb.slots q) st.res) := by
      simpa [msLpCurRc, hoom0, hhr1] using hStC
    have horigH := liveExprIn_mono_on h01 (heapClosed_reach H0 _) hRorig horig0
    have hstkPos : 0 < (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ st.tail).length := by
      rw [List.length_append, bytes64_length, msLpFramesWords_len, List.length_reverse,
        List.length_cons]; omega
    have hFrCur := msLp_extFramed_full hFr0 hstkPos hbase hcbWf
    have hmB : (bytes st.stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ st.tail) ⋆
        (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆ F1)) m := by fperm hm
    have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆
        (st.cb.mem ⋆ bytes st.stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ st.tail) ⋆
          region (craw + 408#64) (crawCap - 408) ⋆ F)) m := by fperm hm
    have hCtorEq : ∀ {t : Nat} {os1 os2 : List (BitVec 64)} {sc1 sc2 : List UInt8},
        LkTwoZoneCtor st.H LkPersistMap.empty fr.origp t os1 sc1 →
        LkTwoZoneCtor H0 LkPersistMap.empty fr.origp t os2 sc2 → os1 = os2 := by
      intro t os1 os2 sc1 sc2 hc1 hc2
      rcases hc1 with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, h, _⟩⟩
      · rcases hc2 with ⟨_, _, ⟨o0, ho0, _, _, hp0⟩ | ⟨_, h, _⟩⟩
        · obtain ⟨o', ho', hpe', _⟩ := h01 fr.origp o0 hRorig ho0
          have := Option.some.inj (ho'.symm.trans ho); subst this
          have := (hpe'.trans hp0).symm.trans hp; cases this; rfl
        · cases h
      · cases h
    refine jnz_f3b (beq_false_of_ne htopNe0) ?_; fsimp [wpU3b]
    refine msLp_stk4_load 0 fr.origp (by decide) rfl hfitL hmB haddr0 ?_
    refine msLp_stk4_load 1 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL hmB haddr1 ?_
    apply wp_call_of_spec; apply env.hTag; dsimp only [vals, Arg.val]
    refine tz_expr_tag_ok_le hStAsc horigH hm_w (wp_fwd_join3b fun Ja hJa => ?_)
    have hJa' : MsLpAscContOk M H0 R0 ext0 crawCap rt F1 st Ja := fun st' m' hmt hi' hm' hc hs =>
      hJa _ m' (by
        fsimp [wpU3b]
        have hp : (st.cap, st.stk, st'.top, st'.cur, st'.hasRes, st'.res, st'.oom, ()) =
            st'.proj := by
          simp [MsLpLoopSt.proj, hc, hs]
        rw [hp]; exact hJc st' m' hmt hi' hm')
    have hbranch : (∃ fn arg, fr.orig = .app fn arg) ∨
        (∃ nm ty b bi, fr.orig = .lam nm ty b bi ∨ fr.orig = .forallE nm ty b bi) ∨
        (lkExprTag fr.orig ≠ 5#32 ∧ lkExprTag fr.orig ≠ 6#32 ∧ lkExprTag fr.orig ≠ 7#32 ∧
          match fr.orig with
          | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True | _ => False) := by
      cases he : fr.orig with
      | app _ _ => exact Or.inl ⟨_, _, rfl⟩
      | lam _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, Or.inl rfl⟩)
      | forallE _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, Or.inr rfl⟩)
      | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
        exact Or.inr (Or.inr ⟨by dsimp [lkExprTag]; decide, by dsimp [lkExprTag]; decide,
          by dsimp [lkExprTag]; decide, trivial⟩)
      | _ => rw [he] at hstWf; exact False.elim hstWf
    rcases hbranch with ⟨fn, arg, he⟩ | ⟨nm, ty, b, bi, hlf⟩ | ⟨hne5, hne6, hne7, htailC⟩
    · rcases fr with ⟨orig, origp, fst, s2, s2E, s3, s3E⟩
      dsimp only [MsLpFrame.expectChild] at hexp; dsimp only at he; rw [he] at hexp hstWf
      have horigH' := he ▸ horigH; have horig0' := he ▸ horig0
      rcases horigH' with ⟨fp, ap, hcA, _, _⟩; rcases horig0' with ⟨fp0, ap0, hcA0, _, ha0⟩
      have hEqA := hCtorEq hcA hcA0
      injection hEqA with _ hEq2; injection hEq2 with hapEq _; subst hapEq
      rw [show lkExprTag orig = 5#32 from by rw [he]; rfl]
      fsimp [wpU3b]; refine jnz_p3b rfl (wp_fwd_join3b fun Ja1 hJa1 => ?_); fsimp [wpU3b]
      have hJa1' : MsLpAscContOk M H0 R0 ext0 crawCap rt F1 st Ja1 :=
        fun st' m' hmt hi' hm' hc hs =>
        hJa1 _ m' (by fsimp [wpU3b]; exact hJa' st' m' hmt hi' hm' hc hs)
      rcases hstWf with rfl | ⟨rfl, hs2R, hs2Md⟩
      · simp only [↓reduceIte] at hexp; rw [← hexp] at hresMd
        refine jnz_p3b rfl ?_
        let fr1 : MsLpFrame := ⟨orig, origp, 1, s2, s2E, s3, s3E⟩
        let fr2 : MsLpFrame := ⟨orig, origp, 1, st.res, st.resE, s3, s3E⟩
        obtain ⟨o1, m1a⟩ := msLp_stk4_store_top
          (fr := ⟨orig, origp, 0, s2, s2E, s3, s3E⟩) (fr' := fr1)
          1 1#64 (by decide) (by simp [fr1, MsLpFrame.words]) hfitL hmB haddr1
        obtain ⟨o2, m1b⟩ := msLp_stk4_store_top (fr := fr1) (fr' := fr2) 2 st.res (by decide)
          (by simp [fr1, fr2, MsLpFrame.words]) hfitL m1a haddr2
        refine ⟨o1, o2, ?_⟩
        apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok_le hStAsc hcA (idx := 1#32) (by simp)
          (fperm_mem m1b fun _ hm => by fperm hm) ?_
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact msLp_ascent_adv_wp (fr2 := fr2) hinvF hfrEq hoom0 hhr1
          (by rw [msLp_owned_st0 _ _ _ rfl, msLp_owned_st1 _ fr2 _ rfl]) rfl
          (by dsimp only [fr2]; decide)
          ⟨horig0, hRorig, by dsimp [fr2]; rw [he]; exact Or.inr ⟨rfl, hresR, hresMd⟩⟩
          (by simp [fr2, MsLpFrame.expectChild, he]) ha0
          (reach_child_back3 hSt0 h01 hRorig hcA (List.mem_cons_of_mem fp List.mem_cons_self))
          (by dsimp [fr2]; rw [he]; simp [msLpFrameWork])
          (fperm_mem m1b fun _ hm => by dsimp only [F1] at hm; fperm hm)
          hJa1'
      · simp only [Nat.one_ne_zero, ↓reduceIte] at hexp; rw [← hexp] at hresMd
        refine jnz_np3b (by decide) ?_
        refine msLp_stk4_load 2 s2 (by decide) rfl hfitL hmB haddr2 ?_
        refine msLp_was_shared_join env hStAsc horigH hm_w fun ws _ => ?_
        have hStApp : LkAlgHeapInvLe M st.H (rcAdd1 (rcAdd1 (fun q =>
            rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q) s2) st.res) := by
          have hEq : rcAdd1 (fun q =>
                rcAddList R0 (msLpFramesOwned (⟨orig, origp, 1, s2, s2E, s3, s3E⟩ :: rest)) q +
                lkRepSlotRc st.cb.slots q) st.res =
              rcAdd1 (rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
                lkRepSlotRc st.cb.slots q) s2) st.res := by
            rw [msLp_owned_st1 _ _ _ rfl]; funext q; simp only [rcAdd1]; omega
          rwa [hEq] at hStAsc
        have hRorigC : HeapReach st.H (rcSupp (fun q =>
            rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q)) origp :=
          reach_step3 hSt0 (fun q => Nat.le_trans (rcAddList_ge_base R0 (msLpFramesOwned rest) q)
            (Nat.le_add_right _ _)) h01 hRorig
        apply wp_call_of_spec; apply env.hUpdApp; dsimp only [vals, Arg.val]
        refine msUpd_expr_app hFrCur hStApp (he ▸ horigH) hRorigC hs2R hresR hm_w
          fun out H1 m1 hle1 hSt1 hm1 hout => ?_
        rw [bytes64_msLp_pop] at hm1
        exact msLp_post_upd_wp env (outE := .app s2E st.resE) hSt0 hFr0 hinvF hfrEq hoom0 hhr1
          (by rw [he]; rfl) hle1 hSt1 (fun ho0 => ⟨hout ho0, by simp [lkMDataDepth],
            hs2Md.2, hresMd.2⟩)
          (by fperm hm1) hJa1'
    · rcases fr with ⟨orig, origp, fst, s2, s2E, s3, s3E⟩
      dsimp only [MsLpFrame.expectChild] at hexp; dsimp only at hlf
      rcases hlf with he | he <;>
        (rw [he] at hexp hstWf
         have horigH' := he ▸ horigH; have horig0' := he ▸ horig0
         rcases horigH' with ⟨np, tp, bp, hcB, _, _, _⟩
         rcases horig0' with ⟨np0, tp0, bp0, hcB0, _, _, hb0⟩
         have hEqB := hCtorEq hcB hcB0
         injection hEqB with _ hEq2; injection hEq2 with _ hEq3
         injection hEq3 with hbpEq _; subst hbpEq
         rw [show lkExprTag orig = _ from by rw [he]]; dsimp only [lkExprTag]
         fsimp [wpU3b]; refine jnz_np3b (by decide) (wp_fwd_join3b fun Ja1 hJa1 => ?_)
         have hJa1' : MsLpAscContOk M H0 R0 ext0 crawCap rt F1 st Ja1 :=
           fun st' m' hmt hi' hm' hc hs =>
           hJa1 _ m' (by fsimp [wpU3b]; exact hJa' st' m' hmt hi' hm' hc hs)
         refine wp_join_state0 (α := Unit) (fun _ ml => m = ml)
           (fun _ _ _ hmEq => by
             subst hmEq; refine wp_fwd_join3b fun Ja2 hJa2 => ?_; fsimp [wpU3b]
             have hJa2' : MsLpAscContOk M H0 R0 ext0 crawCap rt F1 st Ja2 :=
               fun st' m' hmt hi' hm' hc hs =>
                 hJa2 _ m' (by fsimp [wpU3b]; exact hJa1' st' m' hmt hi' hm' hc hs)
             rcases hstWf with rfl | ⟨rfl, hs2R, hs2Md⟩
             · simp only [↓reduceIte] at hexp; rw [← hexp] at hresMd
               refine jnz_p3b rfl ?_
               let fr1 : MsLpFrame := ⟨orig, origp, 1, s2, s2E, s3, s3E⟩
               let fr2 : MsLpFrame := ⟨orig, origp, 1, st.res, st.resE, s3, s3E⟩
               obtain ⟨o1, m1a⟩ := msLp_stk4_store_top
                 (fr := ⟨orig, origp, 0, s2, s2E, s3, s3E⟩) (fr' := fr1)
                 1 1#64 (by decide) (by simp [fr1, MsLpFrame.words]) hfitL hmB haddr1
               obtain ⟨o2, m1b⟩ := msLp_stk4_store_top (fr := fr1) (fr' := fr2) 2 st.res (by decide)
                 (by simp [fr1, fr2, MsLpFrame.words]) hfitL m1a haddr2
               refine ⟨o1, o2, ?_⟩
               apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
               refine tz_ctor_get_ok_le hStAsc hcB (idx := 2#32) (by simp)
                 (fperm_mem m1b fun _ hm => by fperm hm) ?_
               dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
               exact msLp_ascent_adv_wp (fr2 := fr2) hinvF hfrEq hoom0 hhr1
                 (by rw [msLp_owned_st0 _ _ _ rfl, msLp_owned_st1 _ fr2 _ rfl]) rfl
                 (by dsimp only [fr2]; decide)
                 ⟨horig0, hRorig, by dsimp [fr2]; rw [he]; exact Or.inr ⟨rfl, hresR, hresMd⟩⟩
                 (by simp [fr2, MsLpFrame.expectChild, he]) hb0
                 (reach_child_back3 hSt0 h01 hRorig hcB
                   (List.mem_cons_of_mem np (List.mem_cons_of_mem tp List.mem_cons_self)))
                 (by dsimp [fr2]; rw [he]; simp [msLpFrameWork])
                 (fperm_mem m1b fun _ hm => by dsimp only [F1] at hm; fperm hm) hJa2'
             · simp only [Nat.one_ne_zero, ↓reduceIte] at hexp; rw [← hexp] at hresMd
               refine jnz_np3b (by decide) ?_
               refine msLp_stk4_load 2 s2 (by decide) rfl hfitL hmB haddr2 ?_
               refine msLp_was_shared_join env hStAsc horigH hm_w fun ws _ => ?_
               have hStBin : LkAlgHeapInvLe M st.H (rcAdd1 (rcAdd1 (fun q =>
                   rcAddList R0 (msLpFramesOwned rest) q +
                     lkRepSlotRc st.cb.slots q) s2) st.res) := by
                 have hEq : rcAdd1 (fun q =>
                       rcAddList R0
                         (msLpFramesOwned (⟨orig, origp, 1, s2, s2E, s3, s3E⟩ :: rest)) q +
                       lkRepSlotRc st.cb.slots q) st.res =
                     rcAdd1 (rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
                       lkRepSlotRc st.cb.slots q) s2) st.res := by
                   rw [msLp_owned_st1 _ _ _ rfl]; funext q; simp only [rcAdd1]; omega
                 rwa [hEq] at hStAsc
               have hRorigC : HeapReach st.H (rcSupp (fun q =>
                   rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q)) origp :=
                 reach_step3 hSt0 (fun q => Nat.le_trans
                   (rcAddList_ge_base R0 (msLpFramesOwned rest) q)
                   (Nat.le_add_right _ _)) h01 hRorig
               refine wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap × LkExpr) Prod.fst
                 (fun ⟨out, H1, outE⟩ m1 =>
                   LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
                     rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q))) st.H H1 ∧
                   LkAlgHeapInvLe M H1 (if out = 0#64 then
                       fun q => rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q
                     else rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
                       lkRepSlotRc st.cb.slots q) out) ∧
                   (out ≠ 0#64 → LiveExprIn H1 out outE ∧ LkExprOk outE orig) ∧
                   (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
                     bytes st.stk (bytes64 (msLpFramesWords rest.reverse) ++
                       (bytes64 (⟨orig, origp, 1, s2, s2E, s3, s3E⟩ : MsLpFrame).words ++
                         st.tail)) ⋆
                     region (craw + 408#64) (crawCap - 408) ⋆ F) m1)
                 (fun _ ⟨out, H1, outE⟩ m1 ⟨hle1, hSt1, hout, hm1⟩ =>
                   msLp_post_upd_wp env (outE := outE) hSt0 hFr0 hinvF hfrEq hoom0 hhr1
                     (by rw [he]; rfl) hle1 hSt1 hout hm1 hJa2')
                 fun Jo hJo => by
                   fsimp [wpU3b]
                   first
                   | (refine jnz_p3b rfl ?_
                      apply wp_call_of_spec; apply env.hUpdLam; dsimp only [vals, Arg.val]
                      refine msUpd_expr_binder false hFrCur hStBin (he ▸ horigH)
                        hRorigC hs2R hresR hm_w
                        fun out H1 m1 hle1 hSt1 hm1 hout => by
                          rw [bytes64_msLp_pop] at hm1
                          exact hJo (out, H1, .lam nm s2E st.resE bi) m1
                            ⟨hle1, hSt1, fun ho0 => ⟨hout ho0, by simp [lkMDataDepth],
                              (reach_to_exprNb (e := .lam nm ty b bi) hBnd0
                                (he ▸ horig0) hRorig).1,
                              hs2Md.2, hresMd.2⟩,
                              by fperm hm1⟩)
                   | (refine jnz_np3b (by decide) ?_
                      apply wp_call_of_spec; apply env.hUpdFor; dsimp only [vals, Arg.val]
                      refine msUpd_expr_binder true hFrCur hStBin (he ▸ horigH)
                        hRorigC hs2R hresR hm_w
                        fun out H1 m1 hle1 hSt1 hm1 hout => by
                          rw [bytes64_msLp_pop] at hm1
                          exact hJo (out, H1, .forallE nm s2E st.resE bi) m1
                            ⟨hle1, hSt1, fun ho0 => ⟨hout ho0, by simp [lkMDataDepth],
                              (reach_to_exprNb (e := .forallE nm ty b bi) hBnd0
                                (he ▸ horig0) hRorig).1,
                              hs2Md.2, hresMd.2⟩,
                              by fperm hm1⟩))
           fun Jb hJb => by
             fsimp [wpU3b]
             first | exact jnz_p3b rfl (hJb () m rfl)
                   | exact jnz_np3b (by decide) (jnz_p3b rfl (hJb () m rfl)))
    · apply FC.Head.head_wp_cmp_eq rfl rfl
      refine jnz_f3b (beq_false_of_ne hne5) (wp_fwd_join3b fun Ja1 hJa1 => ?_)
      have hJa1' : MsLpAscContOk M H0 R0 ext0 crawCap rt F1 st Ja1 :=
        fun st' m' hmt hi' hm' hc hs =>
        hJa1 _ m' (by fsimp [wpU3b]; exact hJa' st' m' hmt hi' hm' hc hs)
      refine wp_join_state0 (α := Unit) (fun _ _ => False)
        (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
      apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f3b (beq_false_of_ne hne6) ?_
      apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f3b (beq_false_of_ne hne7) ?_
      exact msLp_ascent_tail_wp env (pool := pool) (e0p := e0p) (psp := psp) (vsp := vsp)
        (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Ja1 := Ja1) hSt0 hBnd0 hFr0 hinvF hfrEq
        hoom0 hhr1
        htailC (by unfold MsLpLoopMem; rw [hfrEq]; exact hm) hJa1'

/-! ## 4. Top-Level `lk_expr_instantiate_lparams_le_wp` -/

public section

/-- Pure memory-safety exact-RC spec of `lk_expr_instantiate_lparams` over `LkTwoZoneExtInv` +
`LkAlgHeapInvLe`: preserves `LkHeapLeOn (HeapReach H (rcSupp R)) H H'` and exact `LkRcInv`
unconditionally (including OOM!), returning `0#64` or a fresh live `LkExpr` in `rcAdd1 R r`! -/
@[expose] def lkExprInstantiateLParamsLeSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, e0p, psp, vsp, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (e0 : LkExpr) (lps : List LkName) (lvs : List LkLevel),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧ LkHeapMpzBoundWfOnReach H (rcSupp R) ∧
      LiveExprIn H e0p e0 ∧ HeapReach H (rcSupp R) e0p ∧
      LiveLpsIn H psp lps ∧ HeapReach H (rcSupp R) psp ∧
      LiveLevelsIn H vsp lvs ∧ (∀ v ∈ lvs, LkLvlOk v) ∧ HeapReach H (rcSupp R) vsp ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ LkExprNatsBound rE) → Q (r, ()) m'

theorem lkExprInstantiateLParamsLeSpec_mono : SpecMono lkExprInstantiateLParamsLeSpec := by
  rintro ⟨rt, pool, e0p, psp, vsp, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, R, ext, F, e0, lps, lvs, hFr, hSt, hBnd, he0, hRe0, hps, hRps, hvs, hvDb, hRvs,
      hm, hQ⟩ himp
  exact ⟨M, H, R, ext, F, e0, lps, lvs, hFr, hSt, hBnd, he0, hRe0, hps, hRps, hvs, hvDb, hRvs,
    hm, fun r H' m' hle hSt' hm' hr => himp _ _ (hQ r H' m' hle hSt' hm' hr)⟩

theorem lkExprInstantiateLParamsLeSpec_xfree : lkExprInstantiateLParamsLeSpec.XFree := by xfree

theorem lk_expr_instantiate_lparams_le_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hHasLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec)
    (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
    (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec)
    (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec)
    (hLvlInst : Γ.Has "lk_level_instantiate" lkLevelInstantiateLeSpec)
    (hLLInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiateLeSpec)
    (hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortExtSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec)
    (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32))
    (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32))
    (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec)
    (hUpdMData : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec)
    (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec) :
    ∀ xs m Q X, lkExprInstantiateLParamsLeSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate_lparams.body xs m Q X := by
  dsimp [lk_expr_instantiate_lparams]
  rintro ⟨rt, pool, e0p, psp, vsp, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0, ext0, F, e0, lps, lvs, hFr0, hSt0, hBnd0, he0, hRe0, hps0, hRps0,
      hvs0, hvDb, hRvs0, hm0, hQ0⟩
  let env : MsLpEnv Γ :=
    ⟨hRealloc, hFree, hTag, hGet, hInc, hDec, hHasLP, hUnsh, hRepLk, hRepIns, hRepDes,
     hLvlInst, hLLInst, hMkSort, hMkConst, hUpdApp, hUpdLam, hUpdFor, hUpdLet, hUpdMData, hUpdProj⟩
  unfold Func.wp lk_expr_instantiate_lparams_body
  have he0Ne0 : e0p ≠ 0#64 := (liveExprIn_heap_some he0).1
  refine wp_join_state0 (α := Unit) (fun _ m' => m' = m0)
    (fun _ _ _ hm' => by
      subst hm'; dsimp only [Blocks.get]
      apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine lkAlgLe_inc hSt0 (liveExprIn_liveObjAtH he0) hm0 fun m1 hle1 hSt1 hm1 =>
        hQ0 e0p (H0.incAtN e0p 1) m1 hle1.to_on (by rw [ite_eq_right he0Ne0]; exact hSt1) hm1
          fun _ => ⟨e0, liveExprIn_mono hle1 he0, reach_to_exprNb hBnd0 he0 hRe0⟩)
    fun Jsc hJsc => ?_
  fsimp [wpU3b]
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
      apply wp_call_of_spec; apply hHasLP; dsimp only [vals, Arg.val]
      refine tz_expr_has_lp_ok hSt0 he0 hm0 ?_; fsimp [wpU3b]
      cases hlp : e0.structHasLevelParam
      · exact jnz_p3b rfl (hJsc () m0 rfl)
      · refine jnz_np3b (by decide) ?_
        apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_malloc_buf hm0 fun craw m1 hresC => ?_
        rcases hresC with ⟨rfl, hm1⟩ |
            ⟨crawCap, hcraw0, _, hcrawLe, _, _, _, hcrawFit, hcrawNone, _, hm1⟩
        · fsimp [wpU3b]
          exact jnz_p3b rfl (hQ0 0#64 H0 m1 (LkHeapLeOn.refl _ H0)
            (by rw [ite_eq_left rfl]; exact hSt0) hm1 fun h => absurd rfl h)
        · fsimp [wpU3b]; refine jnz_np3b hcraw0 ?_
          have hcraw408 : 408 ≤ crawCap := by simpa using hcrawLe
          have hcrawLt : crawCap < 2 ^ 64 := by omega
          rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcraw408 (by omega)] at hm1
          let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
          apply wp_call_of_spec; apply hRepInit; dsimp only [vals, Arg.val]
          refine msRepCache_init (H0 := H0) (H := H0) (R0 := R0) (ext := ext0.insert craw crawCap)
            hcraw0 (by fperm hm1) fun cb0 hcb0Es hcb0Rc hcb0Wf m2 hm2 => ?_
          fsimp [wpU3b]
          apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
          refine lkTwoZoneExt_malloc_buf (F := cb0.mem ⋆ F1) (by fperm hm2) fun sraw m3 hresS => ?_
          rcases hresS with ⟨rfl, hm3⟩ |
              ⟨stkCap0, hsraw0, _, hstkLe, _, _, _, hsrawFit, hstkNone1, _, hm3⟩
          · fsimp [wpU3b]; refine jnz_p3b rfl ?_
            have hFrC : LkExtFramed (if cb0.es = craw then ext0.insert craw crawCap
                else (ext0.insert craw crawCap).erase cb0.es) (region craw 408 ⋆ F1) := by
              rw [ite_eq_left hcb0Es]; intro q c hq mA hmA
              by_cases hqc : q = craw
              · rw [hqc]; exact sep_mem_of_left hmA (fun _ => region_mem_base (by decide : 0 < 408))
              · rw [AllocMap.insert_ne _ hqc] at hq
                exact sep_mem_of_left
                  (by dsimp only [F1] at hmA; fperm hmA : (F ⋆ _) mA) (hFr0 q c hq)
            have hStC0 : LkAlgHeapInvLe M H0 (fun q => R0 q + lkRepSlotRc cb0.slots q) := by
              have hEq : (fun q => R0 q + lkRepSlotRc cb0.slots q) = R0 := by
                funext q; rw [hcb0Rc q, Nat.add_zero]
              rwa [hEq]
            apply wp_call_of_spec; apply hRepDes; dsimp only [vals, Arg.val]
            refine msRepCache_destroy hFrC hStC0 hcb0Wf (by fperm hm3) fun H4 m4 hle4 hSt4 hm4 => ?_
            rw [ite_eq_left hcb0Es] at hm4
            have hregC : (LkTwoZoneExtInv rt H4 LkPersistMap.empty (ext0.insert craw crawCap) ⋆
                region craw crawCap ⋆ F) m4 :=
              region_craw_rejoin3b hcraw408 hcrawLt (by dsimp only [F1] at hm4; fperm hm4)
            apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
            refine lkTwoZoneExt_free_buf hcraw0 (by omega) (AllocMap.insert_self ext0 craw crawCap)
              (by rwa [allocMap_er_ins_d hcrawNone]) hregC fun m5 hm5 => ?_
            rw [allocMap_er_ins_d hcrawNone] at hm5
            exact hQ0 0#64 H4 m5 hle4 (by rw [ite_eq_left rfl]; exact hSt4) hm5
              fun h => absurd rfl h
          · fsimp [wpU3b]; refine jnz_np3b hsraw0 ?_
            have hsrawCraw : sraw ≠ craw := fun h => by
              subst h; simp [AllocMap.insert] at hstkNone1
            have hsrawNone0 : ext0 sraw = none := by
              rwa [AllocMap.insert_ne _ hsrawCraw] at hstkNone1
            have hstkCapGe : 1024 ≤ stkCap0 := by simpa using hstkLe
            obtain ⟨bs0, hbs0Len, hm3u⟩ := region_sep_unpack (by fperm hm3 :
              (region sraw stkCap0 ⋆ _) m3)
            let extInit := (ext0.insert craw crawCap).insert sraw stkCap0
            let st0 : MsLpLoopSt craw :=
              ⟨32#64, sraw, 0#64, e0p, 0#32, 0#64, 0#32, H0, extInit, cb0, stkCap0, [], bs0,
                e0, .bvar 0⟩
            have hcb0Wf' : MsRepCacheWf cb0 extInit H0 H0 R0 := by
              rcases hcb0Wf with ⟨a1, a2, a3, a4, a5, a6, _, a8⟩
              exact ⟨a1, a2, a3, a4, a5, a6, fun h => absurd hcb0Es h, a8⟩
            have hStInit : LkAlgHeapInvLe M H0 (msLpCurRc R0 cb0 [] 0#32 0#32 0#64) := by
              have hEq : msLpCurRc R0 cb0 [] 0#32 0#32 0#64 = R0 := by
                funext q; simp [msLpCurRc, msLpFramesOwned, rcAddList, hcb0Rc q]
              rwa [hEq]
            refine wp_join_state (ts := MsLpLoopTs) (α := MsLpLoopSt craw) MsLpLoopSt.proj
              (fun st m' => MsLpLoopInv M H0 R0 ext0 crawCap st ∧
                (st.oom = 0#32 → st.frames = [] ∧ st.hasRes = 1#32) ∧ MsLpLoopMem rt F1 st m')
              (fun B st m' ⟨hiB, hdB, hmB⟩ =>
                msLp_after_loop_wp env (pool := pool) (e0p := e0p) (psp := psp) (vsp := vsp)
                  (sraw := sraw) (B := B) hSt0 hFr0 hcraw0 hcrawNone hcraw408 hcrawLt
                  hiB hdB hmB hQ0)
              fun B hB => ?_
            refine wp_while_record (ts := MsLpLoopTs) (α := MsLpLoopSt craw) MsLpLoopSt.proj
              MsLpLoopSt.meas (MsLpLoopInv M H0 R0 ext0 crawCap) (MsLpLoopMem rt F1) emp
              (fun _L hL => hL st0 m3
                ⟨LkHeapLeOn.refl _ H0, hStInit, hsraw0, hsrawCraw, hsrawNone0,
                 by unfold cacheBaseExtD; rw [ite_eq_left hcb0Es], hcb0Wf', rfl,
                 by dsimp [st0]; decide, by dsimp [st0]; decide, by dsimp [st0]; decide,
                 by dsimp [st0]; omega, by dsimp [st0]; omega, hsrawFit, by simp [st0, hbs0Len],
                 (fun _ h => by cases h), Or.inl rfl,
                 fun _ => ⟨Or.inl rfl, trivial, fun _ => ⟨he0, hRe0⟩, (fun h => by cases h)⟩⟩
                (by rw [sep_emp]; unfold MsLpLoopMem; dsimp only [st0, List.reverse_nil,
                      msLpFramesWords, List.flatMap_nil, bytes64, List.nil_append]; fperm hm3u))
              fun L st mL hinvL hmL ih => ?_
            rw [sep_emp] at hmL; dsimp only [Blocks.get, MsLpLoopSt.proj]
            have hL' : MsLpContOk M H0 R0 ext0 crawCap rt F1 st L := fun st' m' hmt hi' hm' =>
              ih st' m' hmt hi' (by rw [sep_emp]; exact hm')
            have hB' : ∀ bst m', MsLpLoopInv M H0 R0 ext0 crawCap bst →
                (bst.oom = 0#32 → bst.frames = [] ∧ bst.hasRes = 1#32) →
                MsLpLoopMem rt F1 bst m' → B bst.proj m' := fun bst m' hi hd hm' =>
              hB bst m' ⟨hi, hd, hm'⟩
            apply FC.Head.head_wp_cmp_eq rfl rfl
            rcases hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with hoom0 | hoom1
            · refine jnz_t3b (beq_iff_eq.mpr hoom0) (wp_fwd_join3b fun Jc hJc => ?_)
              have hJc' : MsLpContOk M H0 R0 ext0 crawCap rt F1 st Jc := fun st' m' hmt hi' hm' =>
                hJc _ m' (by fsimp [wpU3b]; exact hL' st' m' hmt hi' hm')
              apply FC.Head.head_wp_cmp_eq rfl rfl
              rcases (hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0).1 with hhr0 | hhr1
              · exact jnz_t3b (beq_iff_eq.mpr hhr0) (msLp_descent_wp env (pool := pool)
                  (e0p := e0p) (psp := psp) (vsp := vsp) (sraw := sraw) (B := B) (L := L) (Jc := Jc)
                  hSt0 hBnd0 hFr0 hps0 hRps0 hvs0 hvDb hRvs0 hinvL hoom0 hhr0 hmL hL' hJc')
              · exact jnz_f3b (by dsimp only [Arg.val]; rw [hhr1]; decide)
                  (msLp_ascent_wp env (pool := pool) (e0p := e0p) (psp := psp) (vsp := vsp)
                    (sraw := sraw) (B := B) (L := L) (Jc := Jc)
                    hSt0 hBnd0 hFr0 hinvL hoom0 hhr1 hmL hB' hJc')
            · exact jnz_f3b (by dsimp only [Arg.val]; rw [hoom1]; decide)
                (hB' st mL hinvL (fun h => by rw [hoom1] at h; cases h) hmL)

/-- Inclusive-MPZ exact-RC spec of `lk_tc_unfold_definition_core`. -/
abbrev sfMsUnfoldCoreLeSpec : Spec [i64, i64] [i64] :=
  lkTcUnfoldCoreLiveSpec (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) lkExprMapFindRcLiveSpec
    lkExprInstantiateLParamsLeSpec (lkExprMapInsertRcLiveSpec lkDecExtCoreSpec) lkDecExtCoreSpec

/-- Inclusive-MPZ exact-RC spec of `lk_tc_unfold_definition`. -/
abbrev sfMsUnfoldDefLeSpec : Spec [i64, i64] [i64] :=
  lkTcUnfoldDefinitionLiveSpec sfMsUnfoldCoreLeSpec lkDecExtCoreSpec
    (lkApplyRevArgsLiveSpec lkExprMkAppExtSpec)

end

#assert_std3 lkExprInstantiateLParamsLeSpec
#assert_std3 lkExprInstantiateLParamsLeSpec_mono
#assert_std3 lkExprInstantiateLParamsLeSpec_xfree
#assert_std3 lk_expr_instantiate_lparams_le_wp
#assert_std3 sfMsUnfoldCoreLeSpec
#assert_std3 sfMsUnfoldDefLeSpec

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstExpr2

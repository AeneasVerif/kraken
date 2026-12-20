/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt3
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
# Total-Safety Exact-RC Real-C0 Upgrades — Part 3b (`lk_expr_instantiate_lparams_ms_wp`)

Pure memory-safety exact-RC real-C0 WP proof of `lk_expr_instantiate_lparams` over
`LkTwoZoneExtInv` + `LkAlgRcState` (modularly split into `msLp_after_loop_wp`,
`msLp_descent_{sort,const,push}_wp`, `msLp_descent_wp`, `msLp_ascent_tail_wp`,
`msLp_ascent_wp`, and `lk_expr_instantiate_lparams_ms_wp`).

Architecture-free (`0` ISA imports), `0` mocks, `0` `sorry`, `100%` `#assert_std3`.
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt3b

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
  (tz_expr_tag_ok tz_expr_unsh_ok tz_ctor_get_ok cacheBaseExtD allocMap_er_ins_d)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt2b
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt3
open scoped LeanQbe.T.FC

set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermAlgExt3b leaked arch imports: {arch.toList}"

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

private theorem extFramed_after_stk_free3b {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} {F : Mem 64 → Prop}
    (hFr0 : LkExtFramed ext0 F) (hne : stk ≠ craw) (hstkNone : ext0 stk = none)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap) :
    (if cb.es = craw then ext.erase stk else (ext.erase stk).erase cb.es) =
      ext0.insert craw crawCap ∧
    LkExtFramed (ext0.insert craw crawCap)
      (region craw 408 ⋆ (region (craw + 408#64) (crawCap - 408) ⋆ F)) := by
  have h1 : (if cb.es = craw then ext.erase stk else (ext.erase stk).erase cb.es) =
      (cacheBaseExtD craw cb ext).erase stk := by
    unfold cacheBaseExtD; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      funext q; unfold AllocMap.erase
      by_cases hqs : q = stk <;> by_cases hqe : q = cb.es <;> simp [hqs, hqe]
  rw [h1, hbase, allocMap_er_ins_d (by rw [AllocMap.insert_ne _ hne]; exact hstkNone)]
  refine ⟨rfl, fun q c hq mA hmA => ?_⟩
  by_cases hqc : q = craw
  · rw [hqc]; exact sep_mem_of_left hmA (fun _ => region_mem_base (by decide : 0 < 408))
  · rw [AllocMap.insert_ne _ hqc] at hq
    exact sep_mem_of_left (by fperm hmA : (F ⋆ _) mA) (hFr0 q c hq)

private theorem bv64_stk4_realloc3b {cap : BitVec 64} (hpos : 0 < cap.toNat)
    (hle : cap.toNat ≤ 0x01000000) :
    (cap <<< (1 : Nat)).toNat = 2 * cap.toNat ∧
    (cap <<< (1 : Nat)).ule cap = false ∧
    ((cap <<< (1 : Nat)) * (32 : BitVec 64)).toNat = 32 * (2 * cap.toNat) ∧
    (cap <<< (1 : Nat)) * (32 : BitVec 64) ≠ 0#64 := by
  have hsh : (cap <<< (1 : Nat)).toNat = 2 * cap.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hnsz : ((cap <<< (1 : Nat)) * (32 : BitVec 64)).toNat = 32 * (2 * cap.toNat) := by
    rw [BitVec.toNat_mul, hsh, show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hsh, by unfold BitVec.ule; rw [hsh]; simp; omega, hnsz, fun h => by
    have := congrArg BitVec.toNat h; rw [hnsz] at this; simp at this; omega⟩

/-! ## 1. After-Loop OOM Unwind, Stack Free, & Cache Teardown (`msLp_after_loop_wp`) -/

private theorem msLp_after_loop_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt pool e0p psp vsp craw sraw : BitVec 64}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {F : Mem 64 → Prop} {B : Cont MsLpLoopTs} {st : MsLpLoopSt craw} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgRcState M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hcraw0 : craw ≠ 0#64) (hcrawNone : ext0 craw = none)
    (hcraw408 : 408 ≤ crawCap) (hcrawLt : crawCap < 2 ^ 64)
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hdone : st.oom = 0#32 → st.frames = [] ∧ st.hasRes = 1#32)
    (hm : MsLpLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hQ0 : ∀ r H' m', LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      LkAlgRcState M H' (if r = 0#64 then R0 else rcAdd1 R0 r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ F) m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m') :
    wp Γ Q X (msLpAfterExpr rt pool e0p psp vsp craw sraw B st.proj) m := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  rcases hinv with ⟨h01, hStC, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, _, hcapPos, _,
    hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, hoomOr, hok⟩
  dsimp only [msLpAfterExpr, msLpLoopRoot, kF3, kL03, kLet3, kCall3, kJnzE3, kGrpB03, kGrpE3,
    lk_expr_instantiate_lparams_body, Blocks.get, MsLpLoopSt.proj]
  refine wp_join_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × LkHeapMap × List MsLpFrame × List UInt8)
    (fun a => (a.1, a.2.1, ()))
    (fun ⟨_, res', H', frs', tl'⟩ m1 =>
      LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' ∧
      LkAlgRcState M H' (fun q => (if res' = 0#64 then R0 else rcAdd1 R0 res') q +
        lkRepSlotRc st.cb.slots q) ∧
      MsRepCacheWf st.cb st.ext H0 H' R0 ∧
      32 * frs'.length + tl'.length = st.stkCap ∧
      (res' ≠ 0#64 → ∃ rE, LiveExprIn H' res' rE) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
        bytes st.stk (bytes64 (msLpFramesWords frs'.reverse) ++ tl') ⋆ F1) m1) ?_ ?_
  · rintro _Jd ⟨_, res', H', frs', tl'⟩ m1 ⟨h01', hSt', hcb', hlen', hres', hm1⟩
    dsimp only [Blocks.get]
    obtain ⟨hstkSome, hcbNeStk⟩ := cacheBaseExtD_stk_some3 hstkCraw hbase
    obtain ⟨hExtDes, hFrDes⟩ :=
      extFramed_after_stk_free3b hFr0 hstkCraw hstkNone hbase
    have hbsLen : (bytes64 (msLpFramesWords frs'.reverse) ++ tl').length = st.stkCap := by
      rw [List.length_append, bytes64_length, msLpFramesWords_len, List.length_reverse]; omega
    have hreg : (LkTwoZoneExtInv rt H' LkPersistMap.empty st.ext ⋆
        region st.stk st.stkCap ⋆ (st.cb.mem ⋆ F1)) m1 := by
      have h1 := bytes_to_region_sep (A := LkTwoZoneExtInv rt H' LkPersistMap.empty st.ext)
        (B := st.cb.mem ⋆ F1) hbsLen (by fperm hm1)
      fperm h1
    have hFrFreeStk : LkExtFramed (st.ext.erase st.stk) (st.cb.mem ⋆ F1) := by
      intro q c hq mC hmC
      have hneS : q ≠ st.stk := fun h => by subst h; simp [AllocMap.erase] at hq
      rw [AllocMap.erase_ne _ hneS] at hq
      by_cases hqe : q = st.cb.es
      · by_cases hc : st.cb.es = craw
        · rw [hqe, hc]; unfold LkRepCacheBuf.mem at hmC; rw [ite_eq_left hc] at hmC
          have h16 := hcb'.2.2.2.2.2.1 hc
          cases hsl : st.cb.slots with
          | nil => rw [hsl] at h16; simp at h16
          | cons e0 _ =>
            rw [hsl] at hmC; unfold lkRepEntriesMem LkRepEntryVal.atPtr at hmC
            exact sep_mem_of_left (by fperm hmC : (cell64 craw e0.key ⋆ _) mC)
              (fun _ hm => region_mem_base (by decide : 0 < 8) (bytes_to_region hm))
        · rw [hqe]; unfold LkRepCacheBuf.mem at hmC; rw [ite_eq_right hc] at hmC
          cases hsl : st.cb.slots with
          | nil => have := hcb'.2.2.1; rw [hsl] at this; simp at this
          | cons e0 _ =>
            rw [hsl] at hmC; unfold lkRepEntriesMem LkRepEntryVal.atPtr at hmC
            exact sep_mem_of_left (by fperm hmC : (cell64 st.cb.es e0.key ⋆ _) mC)
              (fun _ hm => region_mem_base (by decide : 0 < 8) (bytes_to_region hm))
      · have hqIns : (ext0.insert craw crawCap) q = some c := by
          rw [← hExtDes]; by_cases hc : st.cb.es = craw
          · rw [ite_eq_left hc, AllocMap.erase_ne _ hneS]; exact hq
          · rw [ite_eq_right hc, AllocMap.erase_ne _ hqe, AllocMap.erase_ne _ hneS]; exact hq
        by_cases hqc : q = craw
        · rw [hqc]; unfold LkRepCacheBuf.mem at hmC
          by_cases hc : st.cb.es = craw
          · rw [ite_eq_left hc] at hmC
            have h16 := hcb'.2.2.2.2.2.1 hc
            cases hsl : st.cb.slots with
            | nil => rw [hsl] at h16; simp at h16
            | cons e0 _ =>
              rw [hsl] at hmC; unfold lkRepEntriesMem LkRepEntryVal.atPtr at hmC
              exact sep_mem_of_left (by fperm hmC : (cell64 craw e0.key ⋆ _) mC)
                (fun _ hm => region_mem_base (by decide : 0 < 8) (bytes_to_region hm))
          · rw [ite_eq_right hc] at hmC
            exact sep_mem_of_left (by fperm hmC : (region craw 384 ⋆ _) mC)
              (fun _ hm => region_mem_base (by decide : 0 < 384) hm)
        · rw [AllocMap.insert_ne _ hqc] at hqIns
          exact sep_mem_of_left (by dsimp only [F1] at hmC; fperm hmC : (F ⋆ _) mC) (hFr0 q c hqIns)
    apply wp_call_of_spec; apply env.hFree; dsimp only [vals, Arg.val]
    refine lkTwoZoneExt_free_buf hstk0 (by omega) hstkSome hFrFreeStk hreg fun m2 hm2 => ?_
    have hcbEr : MsRepCacheWf st.cb (st.ext.erase st.stk) H0 H' R0 := by
      rcases hcb' with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
      exact ⟨a1, a2, a3, a4, a5, a6, fun hne => let ⟨x, y, z⟩ := a7 hne
        ⟨x, y, by rw [AllocMap.erase_ne _ hcbNeStk]; exact z⟩, a8⟩
    apply wp_call_of_spec; apply env.hRepDes; dsimp only [vals, Arg.val]
    refine msRepCache_destroy (R := if res' = 0#64 then R0 else rcAdd1 R0 res')
      (by rwa [hExtDes]) hSt' hcbEr (by fperm hm2) fun H2 m3 hle2 hSt2 hm3 => ?_
    rw [hExtDes] at hm3
    have hregC : (LkTwoZoneExtInv rt H2 LkPersistMap.empty (ext0.insert craw crawCap) ⋆
        region craw crawCap ⋆ F) m3 := region_craw_rejoin3b hcraw408 hcrawLt (by fperm hm3)
    apply wp_call_of_spec; apply env.hFree; dsimp only [vals, Arg.val]
    refine lkTwoZoneExt_free_buf hcraw0 (by omega) (AllocMap.insert_self ext0 craw crawCap)
      (by rwa [allocMap_er_ins_d hcrawNone]) hregC fun m4 hm4 => ?_
    rw [allocMap_er_ins_d hcrawNone] at hm4
    have hRge : ∀ q, R0 q ≤ (if res' = 0#64 then R0 else rcAdd1 R0 res') q := fun q => by
      by_cases h : res' = 0#64
      · rw [ite_eq_left h]; exact Nat.le_refl _
      · rw [ite_eq_right h]; exact rc_le_add1 R0 res' q
    refine hQ0 res' H2 m4 (step_trans3 hSt0 hRge h01' hle2) hSt2 hm4 fun hr0 => ?_
    obtain ⟨rE, hrE⟩ := hres' hr0
    have hRr : HeapReach H' (rcSupp (if res' = 0#64 then R0 else rcAdd1 R0 res')) res' :=
      TwoZoneReach.root (by
        rw [ite_eq_right hr0]; unfold rcSupp rcAdd1; rw [ite_eq_left rfl]; omega)
    exact ⟨rE, liveExprIn_mono_on hle2 (heapClosed_reach H' _) hRr hrE⟩
  · intro Jd hJd
    rcases hoomOr with hoom0 | hoom1
    · rw [hoom0]
      rw [wp_let_cmp_eq, wp_jnz]
      dsimp only [vals, Arg.val, liftCmp, OpCode.ne]
      simp only [cast_eq, evalBits_ne_bne, bne_iff_ne, ne_eq]
      obtain ⟨hfrNil, hhr1⟩ := hdone hoom0
      obtain ⟨_, _, _, hhr1Ok⟩ := hok hoom0
      obtain ⟨hresR, _⟩ := hhr1Ok hhr1
      have hres0 : st.res ≠ 0#64 := (liveExprIn_heap_some hresR).1
      have hStFin : LkAlgRcState M st.H
          (fun q => (if st.res = 0#64 then R0 else rcAdd1 R0 st.res) q +
            lkRepSlotRc st.cb.slots q) := by
        have hEq : msLpCurRc R0 st.cb st.frames st.oom st.hasRes st.res =
            fun q => (if st.res = 0#64 then R0 else rcAdd1 R0 st.res) q +
              lkRepSlotRc st.cb.slots q := by
          funext q
          by_cases hq : q = st.res
          · simp [msLpCurRc, hoom0, hhr1, hfrNil, msLpFramesOwned, rcAddList,
              ite_eq_right hres0, rcAdd1, hq]; omega
          · simp [msLpCurRc, hoom0, hhr1, hfrNil, msLpFramesOwned, rcAddList,
              ite_eq_right hres0, rcAdd1, hq]
        rwa [hEq] at hStC
      exact ⟨fun h => absurd rfl h, fun _ => by
        rw [wp_jump]; exact hJd (st.top, st.res, st.H, st.frames, st.tail) m
          ⟨h01, hStFin, hcbWf, htotLen, fun _ => ⟨st.resE, hresR⟩, hm⟩⟩
    · rw [hoom1]
      rw [wp_let_cmp_eq, wp_jnz]
      dsimp only [vals, Arg.val, liftCmp, OpCode.ne]
      simp only [cast_eq, evalBits_ne_bne, bne_iff_ne, ne_eq]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hStOom : LkAlgRcState M st.H
          (fun q => rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q) := by
        simpa [msLpCurRc, hoom1] using hStC
      refine wp_while_record (ts := [i64])
        (α := BitVec 64 × LkHeapMap × List MsLpFrame × List UInt8)
        (fun a => (a.1, ())) (fun a => a.2.2.1.length)
        (fun ⟨tp, Hw, frs, tl⟩ =>
          LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 Hw ∧
          LkAlgRcState M Hw (fun q => rcAddList R0 (msLpFramesOwned frs) q +
            lkRepSlotRc st.cb.slots q) ∧
          MsRepCacheWf st.cb st.ext H0 Hw R0 ∧
          frs.length = tp.toNat ∧ tp.toNat ≤ 0x01000000 ∧
          32 * frs.length + tl.length = st.stkCap ∧ (∀ f ∈ frs, f.st ≤ 2))
        (fun ⟨_, Hw, frs, tl⟩ =>
          LkTwoZoneExtInv rt Hw LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
            bytes st.stk (bytes64 (msLpFramesWords frs.reverse) ++ tl) ⋆ F1) emp
        (fun _L hL => hL (st.top, st.H, st.frames, st.tail) m
          ⟨h01, hStOom, hcbWf, hflen, by omega, htotLen, hfrStLe⟩ (by rw [sep_emp]; exact hm))
        fun _L ⟨tp, Hw, frs, tl⟩ m1 ⟨h01w, hStw, hcbw, hfl, htpLe, htlLen, hstLeW⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; dsimp only [Blocks.get] at hm1 ⊢
      cases frs with
      | nil =>
        have htp0 : tp = 0#64 := BitVec.eq_of_toNat_eq (by
          simp only [List.length_nil] at hfl; change tp.toNat = 0; omega)
        subst htp0
        simp only [Blocks.get_here, wp_let_cmp_eq, wp_jnz, wp_jump, vals_nil, vals_cons,
          Arg.val_var, Arg.val_imm, liftCmp, cast_eq]
        exact jnz_f3b (by decide) (hJd (0#64, 0#64, Hw, [], tl) m1
          ⟨h01w, by simpa [msLpFramesOwned, rcAddList] using hStw, hcbw, htlLen,
            fun h => absurd rfl h, hm1⟩)
      | cons fr rest =>
        simp only [List.length_cons] at hfl htlLen
        obtain ⟨htpSub, htlPop⟩ := msLp_pop_arith (fr := fr) hfl htlLen
        have hgt : (0#64 : BitVec 64).ult tp = true := by
          unfold BitVec.ult; change decide (0 < tp.toNat) = true; exact decide_eq_true (by omega)
        have hfitL : 32 * (rest.length + 1) + tl.length < 2 ^ 64 := by omega
        have haddr1 := bv64_w4_off (stk := st.stk) (top := tp - 1#64) 1 (by omega) (by decide)
        rw [htpSub] at haddr1
        have haddr2 := bv64_w4_off (stk := st.stk) (top := tp - 1#64) 2 (by omega) (by decide)
        rw [htpSub] at haddr2
        have haddr3 := bv64_w4_off (stk := st.stk) (top := tp - 1#64) 3 (by omega) (by decide)
        rw [htpSub] at haddr3
        have hfrSt2 : fr.st ≤ 2 := hstLeW fr List.mem_cons_self
        have hrestSt2 : ∀ f ∈ rest, f.st ≤ 2 := fun f hf => hstLeW f (List.mem_cons_of_mem fr hf)
        have hm1B : (bytes st.stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ tl) ⋆
            (LkTwoZoneExtInv rt Hw LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆ F1)) m1 := by fperm hm1
        have hFrW : LkExtFramed st.ext
            (st.cb.mem ⋆ bytes st.stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ tl) ⋆
              region (craw + 408#64) (crawCap - 408) ⋆ F) :=
          msLp_extFramed_full hFr0 (by
            rw [List.length_append, bytes64_length, msLpFramesWords_len, List.length_reverse]
            omega)
            hbase hcbw
        simp only [Blocks.get_here, wp_let_cmp_eq, wp_jnz, wp_let_sub_eq,
          wp_let_shl_eq, wp_let_add_eq, wp_let_mul_eq, wp_load, Arg.val_var,
          Arg.val_imm, lift2, liftCmp, cast_eq]
        refine jnz_t3b hgt ?_
        refine msLp_stk4_load 1 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL hm1B haddr1 ?_
        refine wp_join_state0 (α := LkHeapMap)
          (fun Hw1 m2 =>
            LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 Hw1 ∧
            LkAlgRcState M Hw1 (fun q =>
              (if 2 ≤ fr.st then rcAdd1 (rcAddList R0 (msLpFramesOwned rest)) fr.s3
               else rcAddList R0 (msLpFramesOwned rest)) q + lkRepSlotRc st.cb.slots q) ∧
            MsRepCacheWf st.cb st.ext H0 Hw1 R0 ∧
            (LkTwoZoneExtInv rt Hw1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
              bytes st.stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ tl) ⋆ F1) m2)
          (fun _ Hw1 m2 ⟨h01_1, hSt1, hcb1, hm2⟩ => by
            refine wp_join_state0 (α := LkHeapMap)
              (fun Hw2 m3 =>
                LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 Hw2 ∧
                LkAlgRcState M Hw2 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
                  lkRepSlotRc st.cb.slots q) ∧
                MsRepCacheWf st.cb st.ext H0 Hw2 R0 ∧
                (LkTwoZoneExtInv rt Hw2 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
                  bytes st.stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ tl) ⋆ F1) m3)
              (fun _ Hw2 m3 ⟨h01_2, hSt2, hcb2, hm3⟩ => by
                rw [bytes64_msLp_pop] at hm3
                exact ih (tp - 1#64, Hw2, rest, bytes64 fr.words ++ tl) m3 (by simp)
                  ⟨h01_2, hSt2, hcb2, htpSub.symm, by omega, htlPop, hrestSt2⟩
                  (by rw [sep_emp]; exact hm3))
              fun J2 hJ2 => by
                simp only [wp_let_cmp_eq, wp_jnz, wp_let_add_eq, wp_let_mul_eq, wp_load, wp_jump,
                  Arg.val_var, Arg.val_imm, lift2, liftCmp, cast_eq, evalBits_uge_eq]
                have hule2 : BitVec.ule 2 (BitVec.ofNat 64 fr.st) = decide (2 ≤ fr.st) := by
                  unfold BitVec.ule
                  rw [show (BitVec.ofNat 64 fr.st).toNat = fr.st from by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
                  rfl
                by_cases h2 : 2 ≤ fr.st
                · refine jnz_t3b (by rw [hule2]; exact decide_eq_true h2) ?_
                  refine msLp_stk4_load 3 fr.s3 (by decide) rfl hfitL (by fperm hm2) haddr3 ?_
                  have hEqDec : (fun q => (if 2 ≤ fr.st then
                        rcAdd1 (rcAddList R0 (msLpFramesOwned rest)) fr.s3
                      else rcAddList R0 (msLpFramesOwned rest)) q + lkRepSlotRc st.cb.slots q) =
                      rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
                        lkRepSlotRc st.cb.slots q) fr.s3 := by
                    funext q; rw [ite_eq_left h2]; simp only [rcAdd1]; omega
                  have hFrW1 : LkExtFramed st.ext
                      (st.cb.mem ⋆ bytes st.stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++
                        tl) ⋆ region (craw + 408#64) (crawCap - 408) ⋆ F) :=
                    msLp_extFramed_full hFr0 (by
                      rw [List.length_append, bytes64_length, msLpFramesWords_len,
                        List.length_reverse]; omega) hbase hcb1
                  apply wp_call_of_spec; apply env.hDec; dsimp only [vals, Arg.val]
                  refine lkAlgRc_dec hFrW1 (hEqDec ▸ hSt1) (by fperm hm2)
                    fun _ Hw2 m3 hle2 hSt2 hm3 =>
                    hJ2 Hw2 m3 ⟨step_trans3 hSt0 (fun q => Nat.le_trans (rcAddList_ge_base R0 _ q)
                      (Nat.le_add_right _ _)) h01_1 hle2, hSt2,
                      msRepCacheWf_step (fun _ => Nat.le_add_left _ _) hle2 hcb1, by fperm hm3⟩
                · refine jnz_f3b (by rw [hule2]; exact decide_eq_false h2)
                    (hJ2 Hw1 m2 ⟨h01_1, by simpa [h2] using hSt1, hcb1, hm2⟩))
          fun J1 hJ1 => by
            simp only [wp_let_cmp_eq, wp_jnz, wp_let_add_eq, wp_let_mul_eq, wp_load, wp_jump,
              Arg.val_var, Arg.val_imm, lift2, liftCmp, cast_eq, evalBits_uge_eq]
            have hule1 : BitVec.ule 1 (BitVec.ofNat 64 fr.st) = decide (1 ≤ fr.st) := by
              unfold BitVec.ule
              rw [show (BitVec.ofNat 64 fr.st).toNat = fr.st from by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]]
              rfl
            by_cases h1 : 1 ≤ fr.st
            · refine jnz_t3b (by rw [hule1]; exact decide_eq_true h1) ?_
              refine msLp_stk4_load 2 fr.s2 (by decide) rfl hfitL hm1B haddr2 ?_
              have hEqDec : (fun q => rcAddList R0 (msLpFramesOwned (fr :: rest)) q +
                    lkRepSlotRc st.cb.slots q) =
                  rcAdd1 (fun q =>
                    (if 2 ≤ fr.st then rcAdd1 (rcAddList R0 (msLpFramesOwned rest)) fr.s3
                     else rcAddList R0 (msLpFramesOwned rest)) q + lkRepSlotRc st.cb.slots q)
                    fr.s2 := by
                by_cases h2 : fr.st = 2
                · rw [msLp_owned_st2 R0 fr rest h2]; funext q
                  rw [ite_eq_left (by omega : 2 ≤ fr.st)]; simp only [rcAdd1]; omega
                · have h1eq : fr.st = 1 := by omega
                  rw [msLp_owned_st1 R0 fr rest h1eq]; funext q
                  rw [ite_eq_right (by omega : ¬(2 ≤ fr.st))]; simp only [rcAdd1]; omega
              apply wp_call_of_spec; apply env.hDec; dsimp only [vals, Arg.val]
              refine lkAlgRc_dec hFrW (hEqDec ▸ hStw) (by fperm hm1)
                fun _ Hw1 m2 hle1 hSt1 hm2 =>
                hJ1 Hw1 m2 ⟨step_trans3 hSt0 (fun q => by
                  have := rcAddList_ge_base R0 (msLpFramesOwned rest) q
                  by_cases h2 : 2 ≤ fr.st <;> simp only [h2, ↓reduceIte, rcAdd1] <;> omega)
                  h01w hle1, hSt1, msRepCacheWf_step (fun _ => Nat.le_add_left _ _) hle1 hcbw,
                  by fperm hm2⟩
            · have hst0 : fr.st = 0 := by omega
              refine jnz_f3b (by rw [hule1]; exact decide_eq_false h1)
                (hJ1 Hw m1 ⟨h01w, by
                  rw [msLp_owned_st0 R0 fr rest hst0] at hStw
                  simpa [hst0] using hStw, hcbw, hm1⟩)

/-! ## 2. Descent Helpers (`msLp_descent_{sort,const,push}_wp` & `msLp_descent_wp`) -/

private theorem msLp_set_oom_inv {M : Nat} {craw : BitVec 64} {H0 H1 : LkHeapMap}
    {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat} {st : MsLpLoopSt craw}
    (res' : BitVec 64)
    (hSt0 : LkAlgRcState M H0 R0) (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hle : LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
      rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q))) st.H H1)
    (hSt1 : LkAlgRcState M H1 (fun q =>
      rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q)) :
    MsLpLoopInv M H0 R0 ext0 crawCap { st with res := res', oom := 1#32, H := H1 } := by
  rcases hinv with ⟨h01, _, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe, hcapPos,
    hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, _, _⟩
  exact ⟨step_trans3 hSt0 (fun q => Nat.le_trans (rcAddList_ge_base R0 _ q) (Nat.le_add_right _ _))
      h01 hle,
    by simpa [msLpCurRc] using hSt1, hstk0, hstkCraw, hstkNone, hbase,
    msRepCacheWf_step (fun _ => Nat.le_add_left _ _) hle hcbWf,
    hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe,
    Or.inr rfl, fun h => by cases h⟩

private theorem msLp_leaf_post_mk_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt craw out : BitVec 64} {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {ext0 : AllocMap} {crawCap : Nat} {F : Mem 64 → Prop} {st : MsLpLoopSt craw} {m1 : Mem 64}
    {outE : LkExpr} {Q : Post [i64]} {X : XPost} {Jleaf : Cont [i32, i64, i32]}
    (hSt0 : LkAlgRcState M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hle1 : LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
      rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q))) st.H H1)
    (hSt1 : LkAlgRcState M H1 (if out = 0#64 then
        fun q => rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q
      else rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
        lkRepSlotRc st.cb.slots q) out))
    (hout : out ≠ 0#64 → LiveExprIn H1 out outE ∧ lkMDataDepth outE ≤ lkMDataDepth st.topE)
    (hm1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail) ⋆
      region (craw + 408#64) (crawCap - 408) ⋆ F) m1)
    (hJleaf : ∀ (st' : MsLpLoopSt craw) m', st'.meas < st.meas →
      MsLpLoopInv M H0 R0 ext0 crawCap st' →
      MsLpLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st' m' →
      st'.cap = st.cap → st'.stk = st.stk → st'.top = st.top → st'.cur = st.cur →
      Jleaf (st'.hasRes, st'.res, st'.oom, ()) m') :
    wp Γ Q X
      (.group (sig := [[i32, i32]])
        (fun _ => .cons (fun p => .jump Jleaf (.var p.1, .var out, .var p.2.1, ())) .nil)
        fun Jm =>
        .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (.var out, .imm 0, ())) fun c =>
          .jnz (.var c.1) (.jump Jm.1 (.var st.hasRes, .imm 1, ()))
            (.group (sig := [[]]) (fun _ => .cons (fun _ =>
              .jump Jm.1 (.imm 1, .var st.oom, ())) .nil) fun J1 =>
              .call "lk_is_likely_unshared" (as := [i64]) (bs := [i32]) (.var st.cur, ()) fun u =>
                .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (.var u.1, .imm 0, ())) fun c2 =>
                  .jnz (.var c2.1)
                    (.call "lk_rep_cache_insert" (as := [i64, i64, i64, i32, i64]) (bs := [i64])
                      (.var rt, .var craw, .var st.cur, .imm 0, .var out, ())
                      fun _ => .jump J1.1 ())
                    (.jump J1.1 ()))) m1 := by
  have hinvF := hinv
  rcases hinv with ⟨h01, _, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe, hcapPos,
    hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, hhr0Ok, _⟩ := hok hoom0
  obtain ⟨hcur0, hRcur⟩ := hhr0Ok hhr0
  have h01_1 := step_trans3 hSt0 (fun q => Nat.le_trans (rcAddList_ge_base R0 _ q)
    (Nat.le_add_right _ _)) h01 hle1
  have hcb1 := msRepCacheWf_step (fun _ => Nat.le_add_left _ _) hle1 hcbWf
  have hfrs1 := msLpFramesOk_step (fun _ => Nat.le_add_right _ _) hle1 hfrsOk
  refine wp_fwd_join3b fun Jm hJm => ?_; fsimp [wpU3b]; by_cases ho0 : out = 0#64
  · rw [ite_eq_left ho0] at hSt1
    exact jnz_p3b ho0 (hJm _ m1 (by
      fsimp [wpU3b]
      exact hJleaf { st with res := out, oom := 1#32, H := H1 } m1
        (by simp [MsLpLoopSt.meas, hoom0]; omega)
        (msLp_set_oom_inv out hSt0 hinvF hle1 hSt1)
        (by unfold MsLpLoopMem; dsimp only; fperm hm1) rfl rfl rfl rfl))
  · rw [ite_eq_right ho0] at hSt1; obtain ⟨houtR, houtMd⟩ := hout ho0
    refine jnz_np3b ho0 ?_
    refine wp_join_state0 (α := LkHeapMap × AllocMap × LkRepCacheBuf craw)
      (fun ⟨H2, ext2, cb2⟩ m2 =>
        H1 ⊆_heap H2 ∧
        cacheBaseExtD craw cb2 ext2 = (ext0.insert craw crawCap).insert st.stk st.stkCap ∧
        MsRepCacheWf cb2 ext2 H0 H2 R0 ∧
        LkAlgRcState M H2 (rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
          lkRepSlotRc cb2.slots q) out) ∧
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ cb2.mem ⋆
          bytes st.stk (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail) ⋆
          region (craw + 408#64) (crawCap - 408) ⋆ F) m2)
      (fun _ ⟨H2, ext2, cb2⟩ m2 ⟨hle12, hbase2, hcb2, hSt2, hm2⟩ => by
        let st' : MsLpLoopSt craw :=
          { st with hasRes := 1#32, res := out, H := H2, ext := ext2, cb := cb2, resE := outE }
        have hmeas : st'.meas < st.meas := by
          simp only [st', MsLpLoopSt.meas, hoom0, hhr0, ne_eq, not_true_eq_false, ↓reduceIte,
            show ¬(1#32 : BitVec 32) = 0#32 by decide]
          cases st.topE <;> simp [msLpDfsWork] <;> omega
        exact hJm _ m2 (by
          fsimp [wpU3b]
          exact hJleaf st' m2 hmeas
            ⟨h01_1.trans hle12.to_on, by simpa [st', msLpCurRc, hoom0] using hSt2,
             hstk0, hstkCraw, hstkNone, hbase2, hcb2, hflen, htopLe, hcapPos, hcapLe, hstkCapLe,
             hstkCapLt, hstkFit, htotLen, hfrStLe, Or.inl hoom0,
             fun _ => ⟨Or.inr rfl,
               msLpFramesOk_step (Rcur := rcAddList R0 (msLpFramesOwned st.frames))
                 (fun _ => Nat.le_refl _) hle12.to_on hfrs1,
               (fun h => by cases h), fun _ => ⟨liveExprIn_mono hle12 houtR, houtMd⟩⟩⟩
            (by unfold MsLpLoopMem; dsimp only [st']; fperm hm2) rfl rfl rfl rfl))
      fun J1 hJ1 => ?_
    have hcur1 : LiveExprIn H1 st.cur st.topE :=
      liveExprIn_mono_on h01_1 (heapClosed_reach H0 _) hRcur hcur0
    apply wp_call_of_spec; apply env.hUnsh; dsimp only [vals, Arg.val]
    refine tz_expr_unsh_ok hSt1 hcur1 (by fperm hm1) fun u hu => ?_; fsimp [wpU3b]
    rcases hu with rfl | rfl
    · refine jnz_p3b rfl ?_
      have hStIns : LkAlgRcState M H1 (fun q =>
          rcAdd1 (rcAddList R0 (msLpFramesOwned st.frames)) out q + lkRepSlotRc st.cb.slots q) := by
        have hEq : rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
              lkRepSlotRc st.cb.slots q) out =
            fun q => rcAdd1 (rcAddList R0 (msLpFramesOwned st.frames)) out q +
              lkRepSlotRc st.cb.slots q := by funext q; simp only [rcAdd1]; omega
        rwa [hEq] at hSt1
      have hstkPos : 0 < (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail).length := by
        rw [List.length_append, bytes64_length, msLpFramesWords_len, List.length_reverse]; omega
      apply wp_call_of_spec; apply env.hRepIns; dsimp only [vals, Arg.val]
      refine msRepCache_insert (cacheBaseExtD_craw_ne_none3 hstkCraw hbase)
        (msLp_extFramed_spill hFr0 hstkPos hbase) hStIns hcb1 hcur0 hRcur houtR houtMd
        (by fperm hm1) fun _ H2 ext2 cb2 m2 hle12 hExt2 hcb2 hSt2 hm2 =>
        hJ1 (H2, ext2, cb2) m2 ⟨hle12, by rw [cacheBaseExtD_ins_pres3 hExt2, hbase], hcb2,
          by have hEq : (fun q => rcAdd1 (rcAddList R0 (msLpFramesOwned st.frames)) out q +
                lkRepSlotRc cb2.slots q) =
              rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
                lkRepSlotRc cb2.slots q) out := by funext q; simp only [rcAdd1]; omega
             rwa [hEq] at hSt2, by fperm hm2⟩
    · exact jnz_np3b (by decide) (hJ1 (H1, st.ext, st.cb) m1
        ⟨LkHeapLe.refl H1, hbase, hcb1, hSt1, hm1⟩)

private theorem msLp_descent_sort_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt pool e0p psp vsp craw sraw : BitVec 64}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {lps : List LkName} {lvs : List LkLevel} {u : LkLevel}
    {F : Mem 64 → Prop} {B L Jc Jd3 : Cont MsLpLoopTs} {st : MsLpLoopSt craw} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgRcState M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hps0 : LiveLpsIn H0 psp lps) (hRps0 : HeapReach H0 (rcSupp R0) psp)
    (hvs0 : LiveLevelsIn H0 vsp lvs) (hvDb : ∀ v ∈ lvs, v.DepthBounded)
    (hRvs0 : HeapReach H0 (rcSupp R0) vsp)
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32) (he : st.topE = .sort u)
    (hm : MsLpLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hJd3 : MsLpContOk M H0 R0 ext0 crawCap rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Jd3) :
    wp Γ Q X (msLpDescentTagExpr rt pool e0p psp vsp craw sraw B L Jc Jd3
      (lkExprTag st.topE) st.proj |> kJnzT3) m := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  have hinvF := hinv
  rcases hinv with ⟨h01, hStC, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe, hcapPos,
    hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, hhr0Ok, _⟩ := hok hoom0
  obtain ⟨hcur0, hRcur⟩ := hhr0Ok hhr0
  have hStDes : LkAlgRcState M st.H (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
      lkRepSlotRc st.cb.slots q) := by simpa [msLpCurRc, hoom0, hhr0] using hStC
  have hcurR : LiveExprIn st.H st.cur (.sort u) :=
    he ▸ liveExprIn_mono_on h01 (heapClosed_reach H0 _) hRcur hcur0
  rcases hcurR with ⟨up, hcS, huR, huDb⟩
  have hRup : HeapReach H0 (rcSupp R0) up := reach_child_back3 hSt0 h01 hRcur hcS List.mem_cons_self
  have hRge : ∀ q, R0 q ≤ rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q :=
    fun q => Nat.le_trans (rcAddList_ge_base R0 _ q) (Nat.le_add_right _ _)
  have hstkPos : 0 < (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail).length := by
    rw [List.length_append, bytes64_length, msLpFramesWords_len, List.length_reverse]; omega
  have hFrCur := msLp_extFramed_full hFr0 hstkPos hbase hcbWf
  have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail) ⋆
        F1)) m := by
    unfold MsLpLoopMem at hm; fperm hm
  dsimp only [msLpDescentTagExpr, msLpDescentExpr, msLpIterExpr, msLpLoopRoot, kF3, kL03, kLet3,
    kCall3, kJnzT3, kJnzE3, kGrpB03, kGrpE3, lk_expr_instantiate_lparams_body, Blocks.get,
    MsLpLoopSt.proj]
  apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
  refine tz_ctor_get_ok hStDes hcS (idx := 0#32) (by simp) hm_w ?_
  dsimp only [List.getElem_cons_zero]
  apply wp_call_of_spec; apply env.hLvlInst; dsimp only [vals, Arg.val, lkLevelInstantiateMsSpec]
  refine ⟨M, st.H, fun q => rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q,
    st.ext, st.cb.mem ⋆ bytes st.stk (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail) ⋆
      region (craw + 408#64) (crawCap - 408) ⋆ F,
    u, lps, lvs, hFrCur, hStDes, huR, huDb, reach_step3 hSt0 hRge h01 hRup,
    liveLpsIn_mono_on h01 (heapClosed_reach H0 _) hRps0 hps0, reach_step3 hSt0 hRge h01 hRps0,
    liveLevelsIn_mono_on h01 (heapClosed_reach H0 _) hRvs0 hvs0, hvDb,
    reach_step3 hSt0 hRge h01 hRvs0, by dsimp only [F1] at hm_w; fperm hm_w,
    fun nu H1 m1 hle1 hSt1 hm1 hnu => ?_⟩
  refine wp_fwd_join3b fun Js1 hJs1 => ?_; fsimp [wpU3b]
  by_cases hnu0 : nu = 0#64
  · rw [ite_eq_left hnu0] at hSt1
    exact jnz_p3b hnu0 (hJs1 _ m1 (hJd3 { st with oom := 1#32, H := H1 } m1
      (by simp [MsLpLoopSt.meas, hoom0]; omega)
      (msLp_set_oom_inv st.res hSt0 hinvF hle1 hSt1)
      (by unfold MsLpLoopMem; dsimp only [F1]; fperm hm1)))
  · rw [ite_eq_right hnu0] at hSt1; obtain ⟨nuL, hnuR, hnuDb⟩ := hnu hnu0
    refine jnz_np3b hnu0 (wp_fwd_join3b fun Js2 hJs2 => ?_); fsimp [wpU3b]
    have hJleaf : ∀ (st' : MsLpLoopSt craw) m', st'.meas < st.meas →
        MsLpLoopInv M H0 R0 ext0 crawCap st' → MsLpLoopMem rt F1 st' m' →
        st'.cap = st.cap → st'.stk = st.stk → st'.top = st.top → st'.cur = st.cur →
        Js2 (st'.hasRes, st'.res, st'.oom, ()) m' := fun st' m' hmt hi' hm' hc hs ht hcu =>
      hJs2 _ m' (by fsimp [wpU3b]; exact hJs1 _ m' (by
        fsimp [wpU3b]
        have hp : (st.cap, st.stk, st.top, st.cur, st'.hasRes, st'.res, st'.oom, ()) =
            st'.proj := by
          simp [MsLpLoopSt.proj, hc, hs, ht, hcu]
        rw [hp]; exact hJd3 st' m' hmt hi' hm'))
    have hcb1 := msRepCacheWf_step (fun _ => Nat.le_add_left _ _) hle1 hcbWf
    have hFr1 := msLp_extFramed_full hFr0 hstkPos hbase hcb1
    by_cases hsame : nu = up
    · refine jnz_p3b hsame ?_
      apply wp_call_of_spec; apply env.hDec; dsimp only [vals, Arg.val]
      refine lkAlgRc_dec hFr1 hSt1 hm1 fun _ H2 m2 hle2 hSt2 hm2 => ?_
      have h01_2 := step_trans3 hSt0 hRge (step_trans3 hSt0 hRge h01 hle1) hle2
      have hcur2 := liveExprIn_mono_on h01_2 (heapClosed_reach H0 _) hRcur hcur0
      apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
      refine lkAlgRc_inc hSt2 (liveExprIn_liveObjAtH hcur2) hm2 fun m3 hle3 hSt3 hm3 => ?_
      have hfrs1 := msLpFramesOk_step (fun _ => Nat.le_add_right _ _) hle1 hfrsOk
      have hfrs2 := msLpFramesOk_step (fun _ => Nat.le_add_right _ _) hle2 hfrs1
      let st' : MsLpLoopSt craw :=
        { st with
          hasRes := 1#32, res := st.cur, H := H2.incAtN st.cur 1, resE := st.topE }
      have hmeas : st'.meas < st.meas := by
        simp only [st', MsLpLoopSt.meas, hoom0, hhr0, ne_eq, not_true_eq_false, ↓reduceIte,
          show ¬(1#32 : BitVec 32) = 0#32 by decide]; rw [he]; simp [msLpDfsWork]
      fsimp [wpU3b]
      exact hJleaf st' m3 hmeas
        ⟨h01_2.trans hle3.to_on, by simpa [st', msLpCurRc, hoom0] using hSt3,
         hstk0, hstkCraw, hstkNone, hbase,
         msRepCacheWf_step (Rcur := lkRepSlotRc st.cb.slots) (fun _ => Nat.le_refl _)
           hle3.to_on (msRepCacheWf_step (fun _ => Nat.le_add_left _ _) hle2 hcb1),
         hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe,
         Or.inl hoom0,
         fun _ => ⟨Or.inr rfl,
           msLpFramesOk_step (Rcur := rcAddList R0 (msLpFramesOwned st.frames))
             (fun _ => Nat.le_refl _) hle3.to_on hfrs2,
           (fun h => by cases h), fun _ => ⟨liveExprIn_mono hle3 hcur2, Nat.le_refl _⟩⟩⟩
        (by unfold MsLpLoopMem; dsimp only [st']; fperm hm3) rfl rfl rfl rfl
    · refine jnz_np3b hsame ?_
      apply wp_call_of_spec; apply env.hMkSort; dsimp only [vals, Arg.val]
      refine lkAlgRc_expr_mk_sort hFr1 hSt1 hnuR hnuDb hm1 fun out H2 m2 hle2 hSt2 hm2 hout => ?_
      have hle12 : LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
          rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q))) st.H H2 := by
        have hfp := liveFootprint_reach hStDes.2.1 hStDes.2.2.2.2.2.2.2
        exact hle1.trans (hle2.anti fun q hq =>
          heapReach_of_heapLeOn hfp hle1 (fun _ h => TwoZoneReach.root h) q hq)
      exact msLp_leaf_post_mk_wp env (outE := .sort nuL) hSt0 hFr0 hinvF hoom0 hhr0 hle12 hSt2
        (fun ho0 => ⟨(hout ho0).2, by simp [lkMDataDepth]⟩) (by fperm hm2) hJleaf

private theorem msLp_descent_const_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt pool e0p psp vsp craw sraw : BitVec 64}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {lps : List LkName} {lvs : List LkLevel} {nm : LkName} {us : List LkLevel}
    {F : Mem 64 → Prop} {B L Jc Jd3 Jd4 : Cont MsLpLoopTs} {st : MsLpLoopSt craw} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgRcState M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hps0 : LiveLpsIn H0 psp lps) (hRps0 : HeapReach H0 (rcSupp R0) psp)
    (hvs0 : LiveLevelsIn H0 vsp lvs) (hvDb : ∀ v ∈ lvs, v.DepthBounded)
    (hRvs0 : HeapReach H0 (rcSupp R0) vsp)
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32) (he : st.topE = .const nm us)
    (hm : MsLpLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hJd4 : MsLpContOk M H0 R0 ext0 crawCap rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Jd4) :
    wp Γ Q X (msLpDescentTagExpr rt pool e0p psp vsp craw sraw B L Jc Jd3
      (lkExprTag st.topE) st.proj |> kJnzE3 |> kGrpE3 Jd4 |> kLet3 (ts := [Ty.bool]) (true, ())
      |> kJnzT3) m := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  have hinvF := hinv
  rcases hinv with ⟨h01, hStC, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe, hcapPos,
    hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, hhr0Ok, _⟩ := hok hoom0
  obtain ⟨hcur0, hRcur⟩ := hhr0Ok hhr0
  have hStDes : LkAlgRcState M st.H (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
      lkRepSlotRc st.cb.slots q) := by simpa [msLpCurRc, hoom0, hhr0] using hStC
  have hcurR : LiveExprIn st.H st.cur (.const nm us) :=
    he ▸ liveExprIn_mono_on h01 (heapClosed_reach H0 _) hRcur hcur0
  rcases hcurR with ⟨nmp, usp, hcC, hnmR, husR, husDb⟩
  have hRnmp : HeapReach H0 (rcSupp R0) nmp :=
    reach_child_back3 hSt0 h01 hRcur hcC List.mem_cons_self
  have hRusp : HeapReach H0 (rcSupp R0) usp :=
    reach_child_back3 hSt0 h01 hRcur hcC (List.mem_cons_of_mem nmp List.mem_cons_self)
  have hRge : ∀ q, R0 q ≤ rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q :=
    fun q => Nat.le_trans (rcAddList_ge_base R0 _ q) (Nat.le_add_right _ _)
  have hstkPos : 0 < (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail).length := by
    rw [List.length_append, bytes64_length, msLpFramesWords_len, List.length_reverse]; omega
  have hFrCur := msLp_extFramed_full hFr0 hstkPos hbase hcbWf
  have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail) ⋆
        F1)) m := by
    unfold MsLpLoopMem at hm; fperm hm
  dsimp only [msLpDescentTagExpr, msLpDescentExpr, msLpIterExpr, msLpLoopRoot, kF3, kL03, kLet3,
    kCall3, kJnzT3, kJnzE3, kGrpB03, kGrpE3, lk_expr_instantiate_lparams_body, Blocks.get,
    MsLpLoopSt.proj]
  apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
  refine tz_ctor_get_ok hStDes hcC (idx := 1#32) (by simp) hm_w ?_
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
  apply wp_call_of_spec; apply env.hLLInst; dsimp only [vals, Arg.val, lkLevelListInstantiateMsSpec]
  refine ⟨M, st.H, fun q => rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q,
    st.ext, st.cb.mem ⋆ bytes st.stk (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail) ⋆
      region (craw + 408#64) (crawCap - 408) ⋆ F,
    us, lps, lvs, hFrCur, hStDes, husR, husDb, reach_step3 hSt0 hRge h01 hRusp,
    liveLpsIn_mono_on h01 (heapClosed_reach H0 _) hRps0 hps0, reach_step3 hSt0 hRge h01 hRps0,
    liveLevelsIn_mono_on h01 (heapClosed_reach H0 _) hRvs0 hvs0, hvDb,
    reach_step3 hSt0 hRge h01 hRvs0, by dsimp only [F1] at hm_w; fperm hm_w,
    fun nus H1 m1 hle1 hSt1 hm1 hnus => ?_⟩
  refine wp_fwd_join3b fun Jc1 hJc1 => ?_; fsimp [wpU3b]
  by_cases hnus0 : nus = 0#64
  · rw [ite_eq_left hnus0] at hSt1
    exact jnz_p3b hnus0 (hJc1 _ m1 (hJd4 { st with oom := 1#32, H := H1 } m1
      (by simp [MsLpLoopSt.meas, hoom0]; omega)
      (msLp_set_oom_inv st.res hSt0 hinvF hle1 hSt1)
      (by unfold MsLpLoopMem; dsimp only [F1]; fperm hm1)))
  · rw [ite_eq_right hnus0] at hSt1; obtain ⟨nusL, hnusR, hnusDb⟩ := hnus hnus0
    refine jnz_np3b hnus0 (wp_fwd_join3b fun Jc2 hJc2 => ?_); fsimp [wpU3b]
    have hJleaf : ∀ (st' : MsLpLoopSt craw) m', st'.meas < st.meas →
        MsLpLoopInv M H0 R0 ext0 crawCap st' → MsLpLoopMem rt F1 st' m' →
        st'.cap = st.cap → st'.stk = st.stk → st'.top = st.top → st'.cur = st.cur →
        Jc2 (st'.hasRes, st'.res, st'.oom, ()) m' := fun st' m' hmt hi' hm' hc hs ht hcu =>
      hJc2 _ m' (by fsimp [wpU3b]; exact hJc1 _ m' (by
        fsimp [wpU3b]
        have hp : (st.cap, st.stk, st.top, st.cur, st'.hasRes, st'.res, st'.oom, ()) =
            st'.proj := by
          simp [MsLpLoopSt.proj, hc, hs, ht, hcu]
        rw [hp]; exact hJd4 st' m' hmt hi' hm'))
    have hcb1 := msRepCacheWf_step (fun _ => Nat.le_add_left _ _) hle1 hcbWf
    have hFr1 := msLp_extFramed_full hFr0 hstkPos hbase hcb1
    by_cases hsame : nus = usp
    · refine jnz_p3b hsame ?_
      apply wp_call_of_spec; apply env.hDec; dsimp only [vals, Arg.val]
      refine lkAlgRc_dec hFr1 hSt1 hm1 fun _ H2 m2 hle2 hSt2 hm2 => ?_
      have h01_2 := step_trans3 hSt0 hRge (step_trans3 hSt0 hRge h01 hle1) hle2
      have hcur2 := liveExprIn_mono_on h01_2 (heapClosed_reach H0 _) hRcur hcur0
      apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
      refine lkAlgRc_inc hSt2 (liveExprIn_liveObjAtH hcur2) hm2 fun m3 hle3 hSt3 hm3 => ?_
      have hfrs1 := msLpFramesOk_step (fun _ => Nat.le_add_right _ _) hle1 hfrsOk
      have hfrs2 := msLpFramesOk_step (fun _ => Nat.le_add_right _ _) hle2 hfrs1
      let st' : MsLpLoopSt craw :=
        { st with
          hasRes := 1#32, res := st.cur, H := H2.incAtN st.cur 1, resE := st.topE }
      have hmeas : st'.meas < st.meas := by
        simp only [st', MsLpLoopSt.meas, hoom0, hhr0, ne_eq, not_true_eq_false, ↓reduceIte,
          show ¬(1#32 : BitVec 32) = 0#32 by decide]; rw [he]; simp [msLpDfsWork]
      fsimp [wpU3b]
      exact hJleaf st' m3 hmeas
        ⟨h01_2.trans hle3.to_on, by simpa [st', msLpCurRc, hoom0] using hSt3,
         hstk0, hstkCraw, hstkNone, hbase,
         msRepCacheWf_step (Rcur := lkRepSlotRc st.cb.slots) (fun _ => Nat.le_refl _)
           hle3.to_on (msRepCacheWf_step (fun _ => Nat.le_add_left _ _) hle2 hcb1),
         hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe,
         Or.inl hoom0,
         fun _ => ⟨Or.inr rfl,
           msLpFramesOk_step (Rcur := rcAddList R0 (msLpFramesOwned st.frames))
             (fun _ => Nat.le_refl _) hle3.to_on hfrs2,
           (fun h => by cases h), fun _ => ⟨liveExprIn_mono hle3 hcur2, Nat.le_refl _⟩⟩⟩
        (by unfold MsLpLoopMem; dsimp only [st']; fperm hm3) rfl rfl rfl rfl
    · refine jnz_np3b hsame ?_
      have hcur1 : LiveExprIn H1 st.cur (.const nm us) :=
        he ▸ liveExprIn_mono_on (step_trans3 hSt0 hRge h01 hle1) (heapClosed_reach H0 _) hRcur hcur0
      rcases hcur1 with ⟨nmp1, usp1, hcC1, hnmR1, _, _⟩
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok hSt1 hcC1 (idx := 0#32) (by simp) hm1 ?_
      dsimp only [List.getElem_cons_zero]
      apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
      refine lkAlgRc_inc hSt1 (liveNameIn_liveObjAt3 hnmR1) hm1 fun m2 hle2 hSt2 hm2 => ?_
      have hSw : rcAdd1 (rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
            lkRepSlotRc st.cb.slots q) nus) nmp1 =
          rcAdd1 (rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
            lkRepSlotRc st.cb.slots q) nmp1) nus := by funext q; simp only [rcAdd1]; omega
      apply wp_call_of_spec; apply env.hMkConst; dsimp only [vals, Arg.val]
      refine lkAlgRc_expr_mk_const hFr1 (hSw ▸ hSt2) (liveNameIn_mono hle2 hnmR1)
        (liveLevelsIn_mono_on hle2.to_on (fun _ _ _ _ => trivial) trivial hnusR) hnusDb hm2
        fun out H3 m3 hle3 hSt3 hm3 hout => ?_
      have hle13 : LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
          rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q))) st.H H3 := by
        have hfp := liveFootprint_reach hStDes.2.1 hStDes.2.2.2.2.2.2.2
        have h12 := hle1.trans hle2.to_on
        exact h12.trans (hle3.anti fun q hq =>
          heapReach_of_heapLeOn hfp h12 (fun _ h => TwoZoneReach.root h) q hq)
      exact msLp_leaf_post_mk_wp env (outE := .const nm nusL) hSt0 hFr0 hinvF hoom0 hhr0 hle13 hSt3
        (fun ho0 => ⟨(hout ho0).2, by simp [lkMDataDepth]⟩) (by fperm hm3) hJleaf

private theorem msLp_descent_push_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt pool e0p psp vsp craw sraw : BitVec 64}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {F : Mem 64 → Prop} {B L Jc Jd3 Jd4 : Cont MsLpLoopTs} {st : MsLpLoopSt craw} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgRcState M H0 R0) (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hcomp : match st.topE with
      | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ =>
        True | _ => False)
    (hm : MsLpLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hL : MsLpContOk M H0 R0 ext0 crawCap rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st L)
    (hJd4 : MsLpContOk M H0 R0 ext0 crawCap rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Jd4) :
    wp Γ Q X (msLpDescentTagExpr rt pool e0p psp vsp craw sraw B L Jc Jd3
      (lkExprTag st.topE) st.proj |> kJnzE3 |> kGrpE3 Jd4 |> kF3) m := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  have hinvF := hinv
  rcases hinv with ⟨h01, hStC, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe, hcapPos,
    hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, hhr0Ok, _⟩ := hok hoom0
  obtain ⟨hcur0, hRcur⟩ := hhr0Ok hhr0
  have hStDes : LkAlgRcState M st.H (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
      lkRepSlotRc st.cb.slots q) := by simpa [msLpCurRc, hoom0, hhr0] using hStC
  have hcurR := liveExprIn_mono_on h01 (heapClosed_reach H0 _) hRcur hcur0
  dsimp only [msLpDescentTagExpr, msLpDescentExpr, msLpIterExpr, msLpLoopRoot, kF3, kL03, kLet3,
    kCall3, kJnzT3, kJnzE3, kGrpB03, kGrpE3, lk_expr_instantiate_lparams_body, Blocks.get,
    MsLpLoopSt.proj]
  refine wp_join_state (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × AllocMap × Nat × List UInt8) (fun a => (a.1, a.2.1, 0#32, ()))
    (fun ⟨cap', stk', ext', stkCap', tl'⟩ m1 =>
      stk' ≠ 0#64 ∧ stk' ≠ craw ∧ ext0 stk' = none ∧
      cacheBaseExtD craw st.cb ext' = (ext0.insert craw crawCap).insert stk' stkCap' ∧
      MsRepCacheWf st.cb ext' H0 st.H R0 ∧ st.top.toNat < cap'.toNat ∧
      0 < cap'.toNat ∧ cap'.toNat ≤ 0x01000000 ∧ 32 * cap'.toNat ≤ stkCap' ∧ stkCap' < 2 ^ 64 ∧
      stk'.toNat + stkCap' < 2 ^ 64 ∧ 32 * st.frames.length + tl'.length = stkCap' ∧
      (LkTwoZoneExtInv rt st.H LkPersistMap.empty ext' ⋆ st.cb.mem ⋆
        bytes stk' (bytes64 (msLpFramesWords st.frames.reverse) ++ tl') ⋆ F1) m1) ?_ ?_
  · rintro _Jr ⟨cap', stk', ext', stkCap', tl'⟩ m1
      ⟨hstk0', hstkCraw', hstkNone', hbase', hcbWf', htopLt', hcapPos', hcapLe',
       hstkCapLe', hstkCapLt', hstkFit', htotLen', hm1⟩
    dsimp only [Blocks.get]; fsimp [wpU3b]
    let frNew : MsLpFrame := ⟨st.topE, st.cur, 0, 0#64, .bvar 0, 0#64, .bvar 0⟩
    have hwsLen : (msLpFramesWords st.frames.reverse).length = 4 * st.frames.length := by
      rw [msLpFramesWords_len, List.length_reverse]
    obtain ⟨o0, m1a⟩ := msLp_push1 (p := stk' + (st.top <<< (2 : Nat)) * (8 : BitVec 64))
      (ws := msLpFramesWords st.frames.reverse) (tl := tl') (v := st.cur)
      (by omega) (by rw [hwsLen]; omega) (by fperm hm1 : (bytes stk' _ ⋆ _) m1)
      (by rw [hwsLen, hflen]; exact bv64_w4_off0 (by omega))
    obtain ⟨o1, m1b⟩ := msLp_push1
      (p := stk' + ((st.top <<< (2 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64))
      (ws := msLpFramesWords st.frames.reverse ++ [st.cur]) (tl := tl'.drop 8) (v := 0#64)
      (by simp [List.length_drop]; omega) (by simp [List.length_drop, hwsLen]; omega) m1a
      (by simp only [List.length_append, List.length_singleton, hwsLen, hflen]
          exact bv64_w4_off 1 (by omega) (by decide))
    obtain ⟨o2, m1c⟩ := msLp_push1
      (p := stk' + ((st.top <<< (2 : Nat)) + (2 : BitVec 64)) * (8 : BitVec 64))
      (ws := (msLpFramesWords st.frames.reverse ++ [st.cur]) ++ [0#64]) (tl := (tl'.drop 8).drop 8)
      (v := 0#64) (by simp [List.length_drop]; omega)
      (by simp [List.length_drop, hwsLen]; omega) m1b
      (by simp only [List.length_append, List.length_singleton, hwsLen, hflen]
          exact bv64_w4_off 2 (by omega) (by decide))
    obtain ⟨o3, m1d⟩ := msLp_push1
      (p := stk' + ((st.top <<< (2 : Nat)) + (3 : BitVec 64)) * (8 : BitVec 64))
      (ws := ((msLpFramesWords st.frames.reverse ++ [st.cur]) ++ [0#64]) ++ [0#64])
      (tl := ((tl'.drop 8).drop 8).drop 8) (v := 0#64)
      (by simp [List.length_drop]; omega) (by simp [List.length_drop, hwsLen]; omega) m1c
      (by simp only [List.length_append, List.length_singleton, hwsLen, hflen]
          exact bv64_w4_off 3 (by omega) (by decide))
    rw [show (((msLpFramesWords st.frames.reverse ++ [st.cur]) ++ [0#64]) ++ [0#64]) ++ [0#64] =
          msLpFramesWords (frNew :: st.frames).reverse from by
        rw [msLpFramesWords_rev_cons]; simp [frNew, MsLpFrame.words, List.append_assoc],
      List.drop_drop, List.drop_drop, List.drop_drop] at m1d
    refine ⟨o0, o1, o2, o3, ?_⟩
    let m5 : Mem 64 :=
      storeMem (storeMem (storeMem (storeMem m1 i64
        (stk' + (st.top <<< (2 : Nat)) * (8 : BitVec 64))
        st.cur) i64 (stk' + ((st.top <<< (2 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) 0#64)
        i64 (stk' + ((st.top <<< (2 : Nat)) + (2 : BitVec 64)) * (8 : BitVec 64)) 0#64)
        i64 (stk' + ((st.top <<< (2 : Nat)) + (3 : BitVec 64)) * (8 : BitVec 64)) 0#64
    have hm5_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty ext' ⋆
        (st.cb.mem ⋆ bytes stk' (bytes64 (msLpFramesWords (frNew :: st.frames).reverse) ++
          tl'.drop 32) ⋆ F1)) m5 := by fperm m1d
    have htop1 : (st.top + 1#64).toNat = st.top.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hStPush : LkAlgRcState M st.H
        (msLpCurRc R0 st.cb (frNew :: st.frames) 0#32 0#32 st.res) := by
      simpa [msLpCurRc, msLp_owned_st0 R0 frNew st.frames rfl] using hStDes
    have hfin : ∀ (ch : LkExpr) (chp : BitVec 64) {tag : Nat} {objs : List (BitVec 64)}
        {sc : List UInt8},
        LkTwoZoneCtor st.H LkPersistMap.empty st.cur tag objs sc → chp ∈ objs →
        LiveExprIn H0 chp ch → frNew.Wf H0 st.H R0 → frNew.expectChild = ch →
        msLpFrameWork st.topE 0 + msLpDfsWork ch < msLpDfsWork st.topE →
        Jd4 (cap', stk', st.top + 1#64, chp, st.hasRes, st.res, 0#32, ()) m5 := by
      intro ch chp tag objs sc hcCur hmemO hch0 hfrWf hexp hwk
      have hRch := reach_child_back3 hSt0 h01 hRcur hcCur hmemO
      let stN : MsLpLoopSt craw := ⟨cap', stk', st.top + 1#64, chp, 0#32, st.res, 0#32,
        st.H, ext', st.cb, stkCap', frNew :: st.frames, tl'.drop 32, ch, st.resE⟩
      rw [hhr0]; refine hJd4 stN m5 ?_ ?_ (by unfold MsLpLoopMem; dsimp only [stN]; fperm m1d)
      · simp only [stN, MsLpLoopSt.meas, msLpStackWork, frNew, hoom0, hhr0, ne_eq,
          not_true_eq_false, ↓reduceIte]; omega
      · exact ⟨h01, hStPush, hstk0', hstkCraw', hstkNone', hbase', hcbWf',
          by simp [stN, htop1, hflen], by dsimp only [stN]; rw [htop1]; omega,
          hcapPos', hcapLe', hstkCapLe', hstkCapLt', hstkFit',
          by simp only [stN, List.length_cons, List.length_drop]; omega,
          fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact Nat.zero_le 2
            · exact hfrStLe f h,
          Or.inl rfl,
          fun _ => ⟨Or.inl rfl, ⟨hfrWf, hexp, hfrsOk⟩, fun _ => ⟨hch0, hRch⟩,
            (fun h => by cases h)⟩⟩
    have hCtorEq : ∀ {t : Nat} {os1 os2 : List (BitVec 64)} {sc1 sc2 : List UInt8},
        LkTwoZoneCtor st.H LkPersistMap.empty st.cur t os1 sc1 →
        LkTwoZoneCtor H0 LkPersistMap.empty st.cur t os2 sc2 → os1 = os2 := by
      intro t os1 os2 sc1 sc2 hc1 hc2
      rcases hc1 with ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, h, _⟩⟩
      · rcases hc2 with ⟨_, _, ⟨o0, ho0, _, _, hp0⟩ | ⟨_, h, _⟩⟩
        · obtain ⟨o', ho', hpe', _⟩ := h01 st.cur o0 hRcur ho0
          have := Option.some.inj (ho'.symm.trans ho); subst this
          have := (hpe'.trans hp0).symm.trans hp; cases this; rfl
        · cases h
      · cases h
    refine wp_fwd_join3b fun Jc1 hJc1 => ?_; fsimp [wpU3b]
    cases he : st.topE with
    | app fn arg =>
      have hcurH := he ▸ hcurR; have hcur0' := he ▸ hcur0
      rcases hcurH with ⟨fp, ap, hcA, _, _⟩
      rcases hcur0' with ⟨fp0, ap0, hcA0, hf0, _⟩
      have hEq := hCtorEq hcA hcA0; injection hEq with hfpEq _; subst hfpEq
      dsimp only [lkExprTag]; refine jnz_p3b rfl ?_
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok hStDes hcA (idx := 0#32) (by simp) hm5_w ?_
      dsimp only [List.getElem_cons_zero]
      exact hJc1 _ m5 (by
        fsimp [wpU3b]
        exact hfin fn fp hcA List.mem_cons_self hf0
          ⟨hcur0, hRcur, by dsimp [frNew]; rw [he]; exact Or.inl rfl⟩
          (by simp [frNew, MsLpFrame.expectChild, he])
          (by rw [he]; simp [msLpFrameWork, msLpDfsWork]; omega))
    | lam nm ty b bi | forallE nm ty b bi =>
      have hcurH := he ▸ hcurR; have hcur0' := he ▸ hcur0
      rcases hcurH with ⟨np, tp, bp, hcB, _, _, _⟩
      rcases hcur0' with ⟨np0, tp0, bp0, hcB0, _, ht0, _⟩
      have hEq := hCtorEq hcB hcB0
      injection hEq with _ hEq2; injection hEq2 with htpEq _; subst htpEq
      dsimp only [lkExprTag]; refine jnz_np3b (by decide) (wp_fwd_join3b fun Jb1 hJb1 => ?_)
      refine wp_join_state0 (α := Unit) (fun _ ml => m5 = ml)
        (fun _ _ _ hmEq => ?_) (fun Jb0 hJb0 => ?_)
      · subst hmEq; dsimp only [Blocks.get]
        apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok hStDes hcB (idx := 1#32) (by simp) hm5_w ?_
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact hJb1 _ m5 (by
          fsimp [wpU3b]
          exact hJc1 _ m5 (by
            fsimp [wpU3b]
            exact hfin ty tp hcB (List.mem_cons_of_mem np List.mem_cons_self) ht0
              ⟨hcur0, hRcur, by dsimp [frNew]; rw [he]; exact Or.inl rfl⟩
              (by simp [frNew, MsLpFrame.expectChild, he])
              (by rw [he]; simp [msLpFrameWork, msLpDfsWork]; omega)))
      · fsimp [wpU3b]
        first | exact jnz_p3b rfl (hJb0 () m5 rfl)
              | exact jnz_np3b (by decide) (jnz_p3b rfl (hJb0 () m5 rfl))
    | letE nm ty val b nd =>
      have hcurH := he ▸ hcurR; have hcur0' := he ▸ hcur0
      rcases hcurH with ⟨np, tp, vp, bp, hcL, _, _, _, _⟩
      rcases hcur0' with ⟨np0, tp0, vp0, bp0, hcL0, _, ht0, _, _⟩
      have hEq := hCtorEq hcL hcL0
      injection hEq with _ hEq2; injection hEq2 with htpEq _; subst htpEq
      dsimp only [lkExprTag]; refine jnz_np3b (by decide) (wp_fwd_join3b fun Jb1 hJb1 => ?_)
      refine wp_join_state0 (α := Unit) (fun _ ml => m5 = ml)
        (fun _ _ _ hmEq => ?_) (fun Jb0 hJb0 => ?_)
      · subst hmEq; dsimp only [Blocks.get]
        apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok hStDes hcL (idx := 1#32) (by simp) hm5_w ?_
        dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact hJb1 _ m5 (by
          fsimp [wpU3b]
          exact hJc1 _ m5 (by
            fsimp [wpU3b]
            exact hfin ty tp hcL (List.mem_cons_of_mem np List.mem_cons_self) ht0
              ⟨hcur0, hRcur, by dsimp [frNew]; rw [he]; exact Or.inl rfl⟩
              (by simp [frNew, MsLpFrame.expectChild, he])
              (by rw [he]; simp [msLpFrameWork, msLpDfsWork]; omega)))
      · fsimp [wpU3b]
        exact jnz_np3b (by decide) (jnz_np3b (by decide) (jnz_p3b rfl (hJb0 () m5 rfl)))
    | mdata md e' =>
      have hcurH := he ▸ hcurR; have hcur0' := he ▸ hcur0
      rcases hcurH with ⟨mp, ep, hcM, _, _⟩
      rcases hcur0' with ⟨mp0, ep0, hcM0, _, he0'⟩
      have hEq := hCtorEq hcM hcM0
      injection hEq with _ hEq2; injection hEq2 with hepEq _; subst hepEq
      dsimp only [lkExprTag]; refine jnz_np3b (by decide) (wp_fwd_join3b fun Jb1 hJb1 => ?_)
      refine wp_join_state0 (α := Unit) (fun _ _ => False)
        (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
      fsimp [wpU3b]
      refine jnz_np3b (by decide) (jnz_np3b (by decide) (jnz_np3b (by decide)
        (wp_fwd_join3b fun Jm1 hJm1 => ?_)))
      fsimp [wpU3b]; refine jnz_p3b rfl ?_
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok hStDes hcM (idx := 1#32) (by simp) hm5_w ?_
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      exact hJm1 _ m5 (by
        fsimp [wpU3b]
        exact hJb1 _ m5 (by
          fsimp [wpU3b]
          exact hJc1 _ m5 (by
            fsimp [wpU3b]
            exact hfin e' ep hcM (List.mem_cons_of_mem mp List.mem_cons_self) he0'
              ⟨hcur0, hRcur, by dsimp [frNew]; rw [he]⟩
              (by simp [frNew, MsLpFrame.expectChild, he])
              (by rw [he]; simp [msLpFrameWork, msLpDfsWork]))))
    | proj sn idx e' =>
      have hcurH := he ▸ hcurR; have hcur0' := he ▸ hcur0
      rcases hcurH with ⟨sp, ip, ep, hcP, _, _, _⟩
      rcases hcur0' with ⟨sp0, ip0, ep0, hcP0, _, _, he0'⟩
      have hEq := hCtorEq hcP hcP0; injection hEq with _ hEq2; injection hEq2 with _ hEq3
      injection hEq3 with hepEq _; subst hepEq
      dsimp only [lkExprTag]; refine jnz_np3b (by decide) (wp_fwd_join3b fun Jb1 hJb1 => ?_)
      refine wp_join_state0 (α := Unit) (fun _ _ => False)
        (fun _ _ _ h => False.elim h) (fun _ _ => ?_)
      fsimp [wpU3b]
      refine jnz_np3b (by decide) (jnz_np3b (by decide) (jnz_np3b (by decide)
        (wp_fwd_join3b fun Jm1 hJm1 => ?_)))
      fsimp [wpU3b]; refine jnz_np3b (by decide) ?_
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok hStDes hcP (idx := 2#32) (by simp) hm5_w ?_
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      exact hJm1 _ m5 (by
        fsimp [wpU3b]
        exact hJb1 _ m5 (by
          fsimp [wpU3b]
          exact hJc1 _ m5 (by
            fsimp [wpU3b]
            exact hfin e' ep hcP
              (List.mem_cons_of_mem sp (List.mem_cons_of_mem ip List.mem_cons_self)) he0'
              ⟨hcur0, hRcur, by dsimp [frNew]; rw [he]⟩
              (by simp [frNew, MsLpFrame.expectChild, he])
              (by rw [he]; simp [msLpFrameWork, msLpDfsWork]))))
    | _ => rw [he] at hcomp; exact False.elim hcomp
  · intro Jr hJr; fsimp [wpU3b]; by_cases hfull : st.top = st.cap
    · refine jnz_p3b hfull ?_
      obtain ⟨hncap, huleF, hnsz, hnszNe⟩ := bv64_stk4_realloc3b hcapPos hcapLe
      have hoomStep : ∀ m1, MsLpLoopMem rt F1 st m1 → L { st with oom := 1#32 }.proj m1 :=
        fun m1 hm1 => hL { st with oom := 1#32 } m1 (by simp [MsLpLoopSt.meas, hoom0]; omega)
          (msLp_set_oom_inv st.res hSt0 hinvF (LkHeapLeOn.refl _ _) hStDes) hm1
      refine jnz_f3b huleF ?_
      by_cases hbig : 0x01000000 < (st.cap <<< (1 : Nat)).toNat
      · exact jnz_t3b (by unfold BitVec.ult; exact decide_eq_true hbig) (hoomStep m hm)
      · refine jnz_f3b (by unfold BitVec.ult; exact decide_eq_false hbig) ?_
        obtain ⟨hstkSome, hcbNeStk⟩ := cacheBaseExtD_stk_some3 hstkCraw hbase
        have hExtEq : st.ext = (st.ext.erase st.stk).insert st.stk st.stkCap := by
          funext q; by_cases hq : q = st.stk
          · subst hq; simp [AllocMap.insert, hstkSome]
          · simp [AllocMap.insert, AllocMap.erase, hq]
        have hbsLen : (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail).length =
            st.stkCap := by
          rw [List.length_append, bytes64_length, msLpFramesWords_len, List.length_reverse]; omega
        apply wp_call_of_spec; apply env.hRealloc; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_realloc_buf hstk0 hnszNe (by omega) hbsLen (AllocMap.erase_self _ _)
          (by rw [← hExtEq]; unfold MsLpLoopMem at hm; fperm hm) fun np m1 hresR => ?_
        rcases hresR with ⟨rfl, hm1⟩ |
            ⟨newCap, bs', hnp0, hnewLe, _, _, hnpFit, hnpNone, hbs'Len, hpre', hm1⟩
        · fsimp [wpU3b]
          exact jnz_p3b rfl (hoomStep m1 (by unfold MsLpLoopMem; rw [hExtEq]; fperm hm1))
        · fsimp [wpU3b]; refine jnz_np3b hnp0 ?_
          have hwsLen : (msLpFramesWords st.frames.reverse).length = 4 * st.frames.length := by
            rw [msLpFramesWords_len, List.length_reverse]
          rw [bytes_u64_realloc_eq hpre' (by rw [hwsLen]; omega) (by
            rw [hwsLen]; change _ ≤ ((st.cap <<< (1 : Nat)) * (32 : BitVec 64)).toNat
            rw [hnsz]; omega)] at hm1
          have hnewLe' : 32 * (2 * st.cap.toNat) ≤ newCap := by
            change ((st.cap <<< (1 : Nat)) * (32 : BitVec 64)).toNat ≤ newCap at hnewLe
            rwa [hnsz] at hnewLe
          have hnpCraw : np ≠ craw := fun h => by
            subst h
            have hcNe := cacheBaseExtD_craw_ne_none3 hstkCraw hbase
            rw [AllocMap.erase_ne _ hstkCraw.symm] at hnpNone; exact hcNe hnpNone
          have hnpEs : st.cb.es ≠ np := fun h => by
            by_cases hc : st.cb.es = craw
            · exact hnpCraw (h.symm.trans hc)
            · have hsp := (hcbWf.2.2.2.2.2.2.1 hc).2.2
              rw [h] at hsp
              rw [AllocMap.erase_ne _ (h ▸ hcbNeStk)] at hnpNone
              rw [hnpNone] at hsp; cases hsp
          have hnpNone0 : ext0 np = none := by
            cases h0 : ext0 np with
            | none => rfl
            | some c =>
              exfalso
              have hB : (cacheBaseExtD craw st.cb st.ext) np = some c := by
                rw [hbase,
                  AllocMap.insert_ne _ (fun h => by subst h; rw [h0] at hstkNone; cases hstkNone),
                  AllocMap.insert_ne _ hnpCraw]; exact h0
              unfold cacheBaseExtD at hB; by_cases hc : st.cb.es = craw
              · rw [ite_eq_left hc] at hB
                have hneS : np ≠ st.stk := fun h => by subst h; rw [h0] at hstkNone; cases hstkNone
                rw [AllocMap.erase_ne _ hneS] at hnpNone; rw [hnpNone] at hB; cases hB
              · rw [ite_eq_right hc, AllocMap.erase_ne _ hnpEs.symm] at hB
                have hneS : np ≠ st.stk := fun h => by subst h; rw [h0] at hstkNone; cases hstkNone
                rw [AllocMap.erase_ne _ hneS] at hnpNone; rw [hnpNone] at hB; cases hB
          have hbase' : cacheBaseExtD craw st.cb ((st.ext.erase st.stk).insert np newCap) =
              (ext0.insert craw crawCap).insert np newCap := by
            funext q; unfold cacheBaseExtD
            by_cases hqp : q = np
            · subst hqp
              by_cases hc : st.cb.es = craw
              · rw [ite_eq_left hc, AllocMap.insert_self, AllocMap.insert_self]
              · rw [ite_eq_right hc, AllocMap.erase_ne _ hnpEs.symm, AllocMap.insert_self,
                  AllocMap.insert_self]
            · rw [AllocMap.insert_ne _ hqp]
              have hB := congrFun hbase q; unfold cacheBaseExtD at hB
              by_cases hqs : q = st.stk
              · subst hqs
                by_cases hc : st.cb.es = craw
                · rw [ite_eq_left hc, AllocMap.insert_ne _ hqp, AllocMap.erase_self,
                    AllocMap.insert_ne _ hstkCraw, hstkNone]
                · rw [ite_eq_right hc]
                  by_cases hqe : st.stk = st.cb.es
                  · exact absurd hqe.symm hcbNeStk
                  · rw [AllocMap.erase_ne _ hqe, AllocMap.insert_ne _ hqp, AllocMap.erase_self,
                      AllocMap.insert_ne _ hstkCraw, hstkNone]
              · by_cases hc : st.cb.es = craw
                · rw [ite_eq_left hc] at hB ⊢
                  rw [AllocMap.insert_ne _ hqp, AllocMap.erase_ne _ hqs, hB,
                    AllocMap.insert_ne _ hqs]
                · rw [ite_eq_right hc] at hB ⊢
                  by_cases hqe : q = st.cb.es
                  · rw [hqe, AllocMap.erase_self] at hB ⊢
                    rw [AllocMap.insert_ne _ (hqe ▸ hqs)] at hB; exact hB
                  · rw [AllocMap.erase_ne _ hqe] at hB ⊢
                    rw [AllocMap.insert_ne _ hqp, AllocMap.erase_ne _ hqs, hB,
                      AllocMap.insert_ne _ hqs]
          have hcbWf' : MsRepCacheWf st.cb ((st.ext.erase st.stk).insert np newCap) H0 st.H R0 := by
            rcases hcbWf with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
            exact ⟨a1, a2, a3, a4, a5, a6, fun hne => let ⟨x, y, z⟩ := a7 hne
              ⟨x, y, by rw [AllocMap.insert_ne _ hnpEs, AllocMap.erase_ne _ hcbNeStk]; exact z⟩, a8⟩
          rw [hoom0]
          exact hJr (st.cap <<< (1 : Nat), np, (st.ext.erase st.stk).insert np newCap, newCap,
              bs'.drop (8 * (msLpFramesWords st.frames.reverse).length)) m1
            ⟨hnp0, hnpCraw, hnpNone0, hbase', hcbWf', by rw [hncap]; omega, by rw [hncap]; omega,
              by omega, by rw [hncap]; exact hnewLe', by omega, hnpFit,
              by rw [List.length_drop, hbs'Len, hwsLen]; omega, by fperm hm1⟩
    · refine jnz_np3b hfull ?_; rw [hoom0]
      exact hJr (st.cap, st.stk, st.ext, st.stkCap, st.tail) m
        ⟨hstk0, hstkCraw, hstkNone, hbase, hcbWf,
          by have : st.top.toNat ≠ st.cap.toNat := fun h => hfull (BitVec.eq_of_toNat_eq h); omega,
          hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hm⟩

private theorem msLp_inc_res_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt craw p : BitVec 64} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {ext0 : AllocMap} {crawCap : Nat} {F : Mem 64 → Prop} {st : MsLpLoopSt craw} {m : Mem 64}
    {pE : LkExpr} {Q : Post [i64]} {X : XPost} {J : Cont MsLpLoopTs}
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hp : LiveExprIn st.H p pE) (hmd : lkMDataDepth pE ≤ lkMDataDepth st.topE)
    (hm : MsLpLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hJ : MsLpContOk M H0 R0 ext0 crawCap rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st J) :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var p, ()) fun _ =>
      .jump J (.var st.cap, .var st.stk, .var st.top, .var st.cur,
        .imm 1, .var p, .var st.oom, ())) m := by
  rcases hinv with ⟨h01, hStC, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe, hcapPos,
    hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, _, _⟩ := hok hoom0
  have hStDes : LkAlgRcState M st.H (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
      lkRepSlotRc st.cb.slots q) := by simpa [msLpCurRc, hoom0, hhr0] using hStC
  apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
  refine lkAlgRc_inc hStDes (liveExprIn_liveObjAtH hp) (by unfold MsLpLoopMem at hm; fperm hm)
    fun m1 hle1 hSt1 hm1 => ?_
  let st' : MsLpLoopSt craw :=
    { st with hasRes := 1#32, res := p, H := st.H.incAtN p 1, resE := pE }
  have hmeas : st'.meas < st.meas := by
    simp only [st', MsLpLoopSt.meas, hoom0, hhr0, ne_eq, not_true_eq_false, ↓reduceIte,
      show ¬(1#32 : BitVec 32) = 0#32 by decide]
    cases st.topE <;> simp [msLpDfsWork] <;> omega
  fsimp [wpU3b]
  exact hJ st' m1 hmeas
    ⟨h01.trans hle1.to_on, by simpa [st', msLpCurRc, hoom0] using hSt1,
     hstk0, hstkCraw, hstkNone, hbase,
     msRepCacheWf_step (Rcur := lkRepSlotRc st.cb.slots) (fun _ => Nat.le_refl _) hle1.to_on hcbWf,
     hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, Or.inl hoom0,
     fun _ => ⟨Or.inr rfl,
       msLpFramesOk_step (Rcur := rcAddList R0 (msLpFramesOwned st.frames))
         (fun _ => Nat.le_refl _) hle1.to_on hfrsOk,
       (fun h => by cases h), fun _ => ⟨liveExprIn_mono hle1 hp, hmd⟩⟩⟩
    (by unfold MsLpLoopMem; dsimp only [st']; fperm hm1)

private theorem msLp_descent_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt pool e0p psp vsp craw sraw : BitVec 64}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {lps : List LkName} {lvs : List LkLevel}
    {F : Mem 64 → Prop} {B L Jc : Cont MsLpLoopTs} {st : MsLpLoopSt craw} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgRcState M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hps0 : LiveLpsIn H0 psp lps) (hRps0 : HeapReach H0 (rcSupp R0) psp)
    (hvs0 : LiveLevelsIn H0 vsp lvs) (hvDb : ∀ v ∈ lvs, v.DepthBounded)
    (hRvs0 : HeapReach H0 (rcSupp R0) vsp)
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hm : MsLpLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hL : MsLpContOk M H0 R0 ext0 crawCap rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st L)
    (hJc : MsLpContOk M H0 R0 ext0 crawCap rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st Jc) :
    wp Γ Q X (msLpDescentExpr rt pool e0p psp vsp craw sraw B L Jc st.proj) m := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  have hinvF := hinv
  rcases hinv with ⟨h01, hStC, _, _, _, _, hcbWf, _, _, _, _, _, _, _, _, _, _, hok⟩
  obtain ⟨_, _, hhr0Ok, _⟩ := hok hoom0
  obtain ⟨hcur0, hRcur⟩ := hhr0Ok hhr0
  have hcurR := liveExprIn_mono_on h01 (heapClosed_reach H0 _) hRcur hcur0
  have hStDes : LkAlgRcState M st.H (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
      lkRepSlotRc st.cb.slots q) := by simpa [msLpCurRc, hoom0, hhr0] using hStC
  have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail) ⋆
        F1)) m := by
    unfold MsLpLoopMem at hm; fperm hm
  dsimp only [msLpDescentExpr, msLpIterExpr, msLpLoopRoot, kF3, kL03, kLet3, kCall3, kJnzT3,
    kJnzE3, kGrpB03, kGrpE3, lk_expr_instantiate_lparams_body, Blocks.get, MsLpLoopSt.proj]
  refine wp_fwd_join3b fun Jd hJd => ?_
  have hJd' : MsLpContOk M H0 R0 ext0 crawCap rt F1 st Jd := fun st' m' hmt hi' hm' =>
    hJd _ m' (by fsimp [wpU3b]; exact hJc st' m' hmt hi' hm')
  apply wp_call_of_spec; apply env.hHasLP; dsimp only [vals, Arg.val]
  refine tz_expr_has_lp_ok hStDes hcurR hm_w ?_; fsimp [wpU3b]
  cases hlp : st.topE.structHasLevelParam
  · exact jnz_p3b rfl (msLp_inc_res_wp env hinvF hoom0 hhr0 hcurR (Nat.le_refl _) hm hJd')
  · refine jnz_np3b (by decide) (wp_join_state1 (t := i64) (α := BitVec 64) id
      (fun hit m1 => m = m1 ∧
        (hit = 0#64 ∨ (hit ≠ 0#64 ∧ ∃ rE, LiveExprIn st.H hit rE ∧
          lkMDataDepth rE ≤ lkMDataDepth st.topE))) ?_ ?_)
    · rintro _Jh hit _ ⟨rfl, hhit⟩
      refine wp_fwd_join3b fun Jd2 hJd2 => ?_; fsimp [wpU3b]; by_cases hhit0 : hit = 0#64
      · refine ⟨fun h => absurd hhit0 h, fun _ => ?_⟩
        apply wp_call_of_spec; apply env.hTag; dsimp only [vals, Arg.val]
        refine tz_expr_tag_ok hStDes hcurR hm_w (wp_fwd_join3b fun Jd3 hJd3 => ?_)
        have hJd3' : MsLpContOk M H0 R0 ext0 crawCap rt F1 st Jd3 := fun st' m' hmt hi' hm' =>
          hJd3 _ m' (by
            fsimp [wpU3b]; exact hJd2 _ m' (by fsimp [wpU3b]; exact hJd' st' m' hmt hi' hm'))
        have htagCases :
            (∃ u, st.topE = .sort u ∧ lkExprTag st.topE = 3#32) ∨
            (∃ nm us, st.topE = .const nm us ∧ lkExprTag st.topE = 4#32) ∨
            (lkExprTag st.topE ≠ 3#32 ∧ lkExprTag st.topE ≠ 4#32 ∧
              match st.topE with
              | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _
              | .mdata _ _ | .proj _ _ _ => True | _ => False) := by
          cases he : st.topE <;> rw [he] at hlp
          all_goals first
            | (simp [LkExpr.structHasLevelParam] at hlp; done)
            | exact Or.inl ⟨_, rfl, rfl⟩
            | exact Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)
            | exact Or.inr (Or.inr ⟨by dsimp [lkExprTag]; decide,
                by dsimp [lkExprTag]; decide, trivial⟩)
        apply FC.Head.head_wp_cmp_eq rfl rfl
        rcases htagCases with ⟨u, he, htag3⟩ | ⟨nm, us, he, htag4⟩ | ⟨hne3, hne4, hcomp⟩
        · exact jnz_t3b (beq_iff_eq.mpr htag3) (msLp_descent_sort_wp env (pool := pool) (e0p := e0p)
            (psp := psp) (vsp := vsp) (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Jd3 := Jd3)
            hSt0 hFr0 hps0 hRps0 hvs0 hvDb hRvs0 hinvF hoom0 hhr0 he hm hJd3')
        · refine jnz_f3b (by rw [htag4]; decide) (wp_fwd_join3b fun Jd4 hJd4 => ?_)
          apply FC.Head.head_wp_cmp_eq rfl rfl
          exact jnz_t3b (beq_iff_eq.mpr htag4)
            (msLp_descent_const_wp env (pool := pool) (e0p := e0p)
            (psp := psp) (vsp := vsp) (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Jd3 := Jd3)
            (Jd4 := Jd4) hSt0 hFr0 hps0 hRps0 hvs0 hvDb hRvs0 hinvF hoom0 hhr0 he hm
            fun st' m' hmt hi' hm' => hJd4 _ m' (by fsimp [wpU3b]; exact hJd3' st' m' hmt hi' hm'))
        · refine jnz_f3b (beq_false_of_ne hne3) (wp_fwd_join3b fun Jd4 hJd4 => ?_)
          apply FC.Head.head_wp_cmp_eq rfl rfl
          exact jnz_f3b (beq_false_of_ne hne4) (msLp_descent_push_wp env (pool := pool) (e0p := e0p)
            (psp := psp) (vsp := vsp) (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Jd3 := Jd3)
            (Jd4 := Jd4) hSt0 hinvF hoom0 hhr0 hcomp hm hL
            fun st' m' hmt hi' hm' => hJd4 _ m' (by fsimp [wpU3b]; exact hJd3' st' m' hmt hi' hm'))
      · rcases hhit with h0 | ⟨_, rE, hrE, hmd⟩
        · exact absurd h0 hhit0
        · refine ⟨fun _ => msLp_inc_res_wp env hinvF hoom0 hhr0 hrE hmd hm
              (fun st' m' hmt hi' hm' =>
                hJd2 _ m' (by fsimp [wpU3b]; exact hJd' st' m' hmt hi' hm')),
            fun h => absurd h hhit0⟩
    · intro Jh hJh
      apply wp_call_of_spec; apply env.hUnsh; dsimp only [vals, Arg.val]
      refine tz_expr_unsh_ok hStDes hcurR hm_w fun b hb => ?_; fsimp [wpU3b]
      rcases hb with rfl | rfl
      · refine jnz_p3b rfl ?_
        apply wp_call_of_spec; apply env.hRepLk; dsimp only [vals, Arg.val]
        exact msRepCache_lookup hStDes.1 h01 hcbWf hcurR (by unfold MsLpLoopMem at hm; fperm hm)
          fun r hr => hJh r m ⟨rfl, hr⟩
      · exact jnz_np3b (by decide) (hJh 0#64 m ⟨rfl, Or.inl rfl⟩)

/-! ## 3. Ascent Helpers (`msLp_post_upd_wp`, `msLp_ascent_tail_wp`, `msLp_ascent_wp`) -/

private theorem msLp_was_shared_join {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt orig : BitVec 64} {origE : LkExpr} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {b : Tup Val [i32] → Expr Val Cont [i64]}
    (hSt : LkAlgRcState M H R) (horig : LiveExprIn H orig origE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hk : ∀ ws : BitVec 32, (ws = 0#32 ∨ ws = 1#32) → wp Γ Q X (b (ws, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons b .nil) fun Js =>
      .call "lk_is_likely_unshared" (as := [i64]) (bs := [i32]) (.var orig, ()) fun u =>
        .let_ (Op.mk (.cmp .eq i32 .bool (by decide)) (.var u.1, .imm 0, ())) fun c =>
          .jnz (.var c.1) (.jump Js.1 (.imm 1, ())) (.jump Js.1 (.imm 0, ()))) m := by
  refine wp_fwd_join3b fun J hJ => ?_
  apply wp_call_of_spec; apply env.hUnsh; dsimp only [vals, Arg.val]
  refine tz_expr_unsh_ok hSt horig hm fun u hu => ?_; fsimp [wpU3b]
  rcases hu with rfl | rfl
  · exact jnz_p3b rfl (hJ (1#32, ()) m (hk 1#32 (Or.inr rfl)))
  · exact jnz_np3b (by decide) (hJ (0#32, ()) m (hk 0#32 (Or.inl rfl)))

private theorem msLp_post_upd_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt craw out : BitVec 64} {wasShared : BitVec 32}
    {H0 H1 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {F : Mem 64 → Prop} {st : MsLpLoopSt craw} {fr : MsLpFrame} {rest : List MsLpFrame}
    {outE : LkExpr} {m1 : Mem 64} {Q : Post [i64]} {X : XPost} {JaOut : Cont MsLpAscTs}
    (hSt0 : LkAlgRcState M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hfrEq : st.frames = fr :: rest) (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hfrWk : msLpFrameWork fr.orig fr.st = 2)
    (hle1 : LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
      rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q))) st.H H1)
    (hSt1 : LkAlgRcState M H1 (if out = 0#64 then
        fun q => rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q
      else rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
        lkRepSlotRc st.cb.slots q) out))
    (hout : out ≠ 0#64 → LiveExprIn H1 out outE ∧ lkMDataDepth outE ≤ lkMDataDepth fr.orig)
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
        LkAlgRcState M H2 (rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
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
      have hStIns : LkAlgRcState M H1 (fun q =>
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
  have hStN : LkAlgRcState M st.H (msLpCurRc R0 st.cb (fr2 :: rest) st.oom 0#32 0#64) := by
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
    (hSt0 : LkAlgRcState M H0 R0) (hFr0 : LkExtFramed ext0 F)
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
  have hStAsc : LkAlgRcState M st.H (rcAdd1 (fun q =>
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
      refine tz_ctor_get_ok hStAsc hcL (idx := 2#32) (by simp)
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
      refine tz_ctor_get_ok hStAsc hcL (idx := 3#32) (by simp)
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
      have hStLet : LkAlgRcState M st.H (rcAdd1 (rcAdd1 (rcAdd1 (fun q =>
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
        hhr1 (by rw [he]; rfl) hle1 hSt1 (fun ho0 => ⟨hout ho0, by simp [lkMDataDepth]⟩)
        (by fperm hm1) fun st' m' hmt hi' hm' hc hs =>
          hJa4 _ m' (by fsimp [wpU3b]; exact hJa3' st' m' hmt hi' hm' hc hs)
  | mdata md e' =>
    rw [he] at hexp hstWf; subst hstWf; rw [← hexp] at hresMd
    have hStPop : LkAlgRcState M st.H (rcAdd1 (fun q =>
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
        LkAlgRcState M H1 (if out = 0#64 then
            fun q => rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q
          else rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
            lkRepSlotRc st.cb.slots q) out) ∧
        (out ≠ 0#64 → LiveExprIn H1 out outE ∧ lkMDataDepth outE ≤ lkMDataDepth orig) ∧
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
          have hM := (hStAsc.2.2.1.2.2 origp (.mdata md e') (he ▸ horigH)).1
          dsimp only [lkMDataDepth, MsLpFrame.expectChild] at hM hresMd; omega
        apply wp_call_of_spec; apply env.hUpdMData; dsimp only [vals, Arg.val]
        refine msUpd_expr_mdata hFrCur hStPop (he ▸ horigH) hRorigC hresR hDepth hm_w
          fun out H1 m1 hle1 hSt1 hm1 hout => by
            rw [bytes64_msLp_pop] at hm1
            exact hJo (out, H1, .mdata md st.resE) m1
              ⟨hle1, hSt1, fun ho0 => ⟨hout ho0, by rw [he]; simp [lkMDataDepth]; exact hresMd⟩,
               by fperm hm1⟩
  | proj sn idx e' =>
    rw [he] at hexp hstWf; subst hstWf; rw [← hexp] at hresMd
    have hStPop : LkAlgRcState M st.H (rcAdd1 (fun q =>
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
        LkAlgRcState M H1 (if out = 0#64 then
            fun q => rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q
          else rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
            lkRepSlotRc st.cb.slots q) out) ∧
        (out ≠ 0#64 → LiveExprIn H1 out outE ∧ lkMDataDepth outE ≤ lkMDataDepth orig) ∧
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
              ⟨hle1, hSt1, fun ho0 => ⟨hout ho0, by simp [lkMDataDepth]⟩, by fperm hm1⟩
  | _ => rw [he] at htailC; exact False.elim htailC

private theorem msLp_ascent_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt pool e0p psp vsp craw sraw : BitVec 64}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {F : Mem 64 → Prop} {B L Jc : Cont MsLpLoopTs} {st : MsLpLoopSt craw} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgRcState M H0 R0) (hFr0 : LkExtFramed ext0 F)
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
    have hStAsc : LkAlgRcState M st.H (rcAdd1 (fun q =>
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
    refine tz_expr_tag_ok hStAsc horigH hm_w (wp_fwd_join3b fun Ja hJa => ?_)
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
        refine tz_ctor_get_ok hStAsc hcA (idx := 1#32) (by simp)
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
        have hStApp : LkAlgRcState M st.H (rcAdd1 (rcAdd1 (fun q =>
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
          (by rw [he]; rfl) hle1 hSt1 (fun ho0 => ⟨hout ho0, by simp [lkMDataDepth]⟩)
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
               refine tz_ctor_get_ok hStAsc hcB (idx := 2#32) (by simp)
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
               have hStBin : LkAlgRcState M st.H (rcAdd1 (rcAdd1 (fun q =>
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
                   LkAlgRcState M H1 (if out = 0#64 then
                       fun q => rcAddList R0 (msLpFramesOwned rest) q + lkRepSlotRc st.cb.slots q
                     else rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
                       lkRepSlotRc st.cb.slots q) out) ∧
                   (out ≠ 0#64 → LiveExprIn H1 out outE ∧ lkMDataDepth outE ≤ lkMDataDepth orig) ∧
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
                            ⟨hle1, hSt1, fun ho0 => ⟨hout ho0, by simp [lkMDataDepth]⟩,
                              by fperm hm1⟩)
                   | (refine jnz_np3b (by decide) ?_
                      apply wp_call_of_spec; apply env.hUpdFor; dsimp only [vals, Arg.val]
                      refine msUpd_expr_binder true hFrCur hStBin (he ▸ horigH)
                        hRorigC hs2R hresR hm_w
                        fun out H1 m1 hle1 hSt1 hm1 hout => by
                          rw [bytes64_msLp_pop] at hm1
                          exact hJo (out, H1, .forallE nm s2E st.resE bi) m1
                            ⟨hle1, hSt1, fun ho0 => ⟨hout ho0, by simp [lkMDataDepth]⟩,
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
        (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Ja1 := Ja1) hSt0 hFr0 hinvF hfrEq hoom0 hhr1
        htailC (by unfold MsLpLoopMem; rw [hfrEq]; exact hm) hJa1'

/-! ## 4. Top-Level `lk_expr_instantiate_lparams_ms_wp` -/

public section

/-- Pure memory-safety exact-RC spec of `lk_expr_instantiate_lparams` over `LkTwoZoneExtInv` +
`LkAlgRcState`: preserves `LkHeapLeOn (HeapReach H (rcSupp R)) H H'` and exact `LkRcInv`
unconditionally (including OOM!), returning `0#64` or a fresh live `LkExpr` in `rcAdd1 R r`! -/
@[expose] def lkExprInstantiateLParamsMsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, e0p, psp, vsp, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (F : Mem 64 → Prop)
      (e0 : LkExpr) (lps : List LkName) (lvs : List LkLevel),
      LkExtFramed ext F ∧ LkAlgRcState M H R ∧
      LiveExprIn H e0p e0 ∧ HeapReach H (rcSupp R) e0p ∧
      LiveLpsIn H psp lps ∧ HeapReach H (rcSupp R) psp ∧
      LiveLevelsIn H vsp lvs ∧ (∀ v ∈ lvs, v.DepthBounded) ∧ HeapReach H (rcSupp R) vsp ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) → Q (r, ()) m'

theorem lkExprInstantiateLParamsMsSpec_mono : SpecMono lkExprInstantiateLParamsMsSpec := by
  rintro ⟨rt, pool, e0p, psp, vsp, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, R, ext, F, e0, lps, lvs, hFr, hSt, he0, hRe0, hps, hRps, hvs, hvDb, hRvs,
      hm, hQ⟩ himp
  exact ⟨M, H, R, ext, F, e0, lps, lvs, hFr, hSt, he0, hRe0, hps, hRps, hvs, hvDb, hRvs,
    hm, fun r H' m' hle hSt' hm' hr => himp _ _ (hQ r H' m' hle hSt' hm' hr)⟩

theorem lkExprInstantiateLParamsMsSpec_xfree : lkExprInstantiateLParamsMsSpec.XFree := by xfree

theorem lk_expr_instantiate_lparams_ms_wp (Γ : Env)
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
    (hLvlInst : Γ.Has "lk_level_instantiate" lkLevelInstantiateMsSpec)
    (hLLInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiateMsSpec)
    (hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortExtSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec)
    (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32))
    (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32))
    (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec)
    (hUpdMData : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec)
    (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec) :
    ∀ xs m Q X, lkExprInstantiateLParamsMsSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate_lparams.body xs m Q X := by
  dsimp [lk_expr_instantiate_lparams]
  rintro ⟨rt, pool, e0p, psp, vsp, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0, ext0, F, e0, lps, lvs, hFr0, hSt0, he0, hRe0, hps0, hRps0,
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
      refine lkAlgRc_inc hSt0 (liveExprIn_liveObjAtH he0) hm0 fun m1 hle1 hSt1 hm1 =>
        hQ0 e0p (H0.incAtN e0p 1) m1 hle1.to_on (by rw [ite_eq_right he0Ne0]; exact hSt1) hm1
          fun _ => ⟨e0, liveExprIn_mono hle1 he0⟩)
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
            have hStC0 : LkAlgRcState M H0 (fun q => R0 q + lkRepSlotRc cb0.slots q) := by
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
            have hStInit : LkAlgRcState M H0 (msLpCurRc R0 cb0 [] 0#32 0#32 0#64) := by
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
                  hSt0 hFr0 hps0 hRps0 hvs0 hvDb hRvs0 hinvL hoom0 hhr0 hmL hL' hJc')
              · exact jnz_f3b (by dsimp only [Arg.val]; rw [hhr1]; decide)
                  (msLp_ascent_wp env (pool := pool) (e0p := e0p) (psp := psp) (vsp := vsp)
                    (sraw := sraw) (B := B) (L := L) (Jc := Jc)
                    hSt0 hFr0 hinvL hoom0 hhr1 hmL hB' hJc')
            · exact jnz_f3b (by dsimp only [Arg.val]; rw [hoom1]; decide)
                (hB' st mL hinvL (fun h => by rw [hoom1] at h; cases h) hmL)

#assert_std3 lkExprInstantiateLParamsMsSpec
#assert_std3 lkExprInstantiateLParamsMsSpec_mono
#assert_std3 lkExprInstantiateLParamsMsSpec_xfree
#assert_std3 lk_expr_instantiate_lparams_ms_wp

end

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermAlgExt3b

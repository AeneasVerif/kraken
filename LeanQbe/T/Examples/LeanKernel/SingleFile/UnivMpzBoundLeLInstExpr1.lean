/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstCore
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
# Wave-E6 Inclusive-MPZ LParams Instantiation Descent (`SingleFile/UnivMpzBoundLeLInstExpr1`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) after-loop and descent WPs
for `lk_expr_instantiate_lparams` over `LkAlgHeapInvLe` + `LkExprOk`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstExpr1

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
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLInstExpr1 leaked arch imports: {arch.toList}"


public theorem reach_to_exprNb {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {p : BitVec 64} {e : LkExpr}
    (hBnd0 : LkHeapMpzBoundWfOnReach H0 (rcSupp R0))
    (hp : LiveExprIn H0 p e) (hRp : HeapReach H0 (rcSupp R0) p) : LkExprNatsBound e := by
  have hSub := lkHeapReachPart_strictSub hBnd0
  have hle : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 (lkHeapReachPart H0 (rcSupp R0)) :=
    fun q o hr hq => by
      classical exact ⟨o, by unfold lkHeapReachPart; rw [ite_eq_left hr]; exact hq,
        rfl, rfl, rfl, rfl⟩
  exact liveExprIn_to_natsBound hSub.2.1 (liveExprIn_mono_on hle (heapClosed_reach H0 _) hRp hp)

public theorem reach_to_lvlNb {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {p : BitVec 64} {u : LkLevel}
    (hBnd0 : LkHeapMpzBoundWfOnReach H0 (rcSupp R0))
    (hp : LiveLevelIn H0 p u) (hRp : HeapReach H0 (rcSupp R0) p) : LkLevelNatsBound u := by
  have hSub := lkHeapReachPart_strictSub hBnd0
  have hle : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 (lkHeapReachPart H0 (rcSupp R0)) :=
    fun q o hr hq => by
      classical exact ⟨o, by unfold lkHeapReachPart; rw [ite_eq_left hr]; exact hq,
        rfl, rfl, rfl, rfl⟩
  exact liveLevelIn_to_natsBound hSub.2.1 (liveLevelIn_mono_on hle (heapClosed_reach H0 _) hRp hp)

public theorem reach_to_lvlsNb {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
    {p : BitVec 64} {us : List LkLevel}
    (hBnd0 : LkHeapMpzBoundWfOnReach H0 (rcSupp R0))
    (hp : LiveLevelsIn H0 p us) (hRp : HeapReach H0 (rcSupp R0) p) :
    ∀ u ∈ us, LkLevelNatsBound u := by
  have hSub := lkHeapReachPart_strictSub hBnd0
  have hle : LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 (lkHeapReachPart H0 (rcSupp R0)) :=
    fun q o hr hq => by
      classical exact ⟨o, by unfold lkHeapReachPart; rw [ite_eq_left hr]; exact hq,
        rfl, rfl, rfl, rfl⟩
  exact liveLevelsIn_to_natsBound hSub.2.1 (liveLevelsIn_mono_on hle (heapClosed_reach H0 _) hRp hp)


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

public abbrev MsLpContOk {craw : BitVec 64} (M : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat)
    (ext0 : AllocMap) (crawCap : Nat) (rt : BitVec 64) (F1 : Mem 64 → Prop)
    (st : MsLpLoopSt craw) (K : Cont MsLpLoopTs) : Prop :=
  ∀ (st' : MsLpLoopSt craw) m', st'.meas < st.meas →
    MsLpLoopInv M H0 R0 ext0 crawCap st' → MsLpLoopMem rt F1 st' m' → K st'.proj m'

public abbrev MsLpAscContOk {craw : BitVec 64} (M : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat)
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

public theorem extFramed_after_stk_free3b {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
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

public theorem msLp_after_loop_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt pool e0p psp vsp craw sraw : BitVec 64}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {F : Mem 64 → Prop} {B : Cont MsLpLoopTs} {st : MsLpLoopSt craw} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hcraw0 : craw ≠ 0#64) (hcrawNone : ext0 craw = none)
    (hcraw408 : 408 ≤ crawCap) (hcrawLt : crawCap < 2 ^ 64)
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hdone : st.oom = 0#32 → st.frames = [] ∧ st.hasRes = 1#32)
    (hm : MsLpLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hQ0 : ∀ r H' m', LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R0 else rcAdd1 R0 r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ F) m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ LkExprNatsBound rE) → Q (r, ()) m') :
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
      LkAlgHeapInvLe M H' (fun q => (if res' = 0#64 then R0 else rcAdd1 R0 res') q +
        lkRepSlotRc st.cb.slots q) ∧
      MsRepCacheWf st.cb st.ext H0 H' R0 ∧
      32 * frs'.length + tl'.length = st.stkCap ∧
      (res' ≠ 0#64 → ∃ rE, LiveExprIn H' res' rE ∧ LkExprNatsBound rE) ∧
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
    obtain ⟨rE, hrE, hrNb⟩ := hres' hr0
    have hRr : HeapReach H' (rcSupp (if res' = 0#64 then R0 else rcAdd1 R0 res')) res' :=
      TwoZoneReach.root (by
        rw [ite_eq_right hr0]; unfold rcSupp rcAdd1; rw [ite_eq_left rfl]; omega)
    exact ⟨rE, liveExprIn_mono_on hle2 (heapClosed_reach H' _) hRr hrE, hrNb⟩
  · intro Jd hJd
    rcases hoomOr with hoom0 | hoom1
    · rw [hoom0]
      rw [wp_let_cmp_eq, wp_jnz]
      dsimp only [vals, Arg.val, liftCmp, OpCode.ne]
      simp only [cast_eq, evalBits_ne_bne, bne_iff_ne, ne_eq]
      obtain ⟨hfrNil, hhr1⟩ := hdone hoom0
      obtain ⟨_, _, _, hhr1Ok⟩ := hok hoom0
      obtain ⟨hresR, hresMd⟩ := hhr1Ok hhr1
      have hres0 : st.res ≠ 0#64 := (liveExprIn_heap_some hresR).1
      have hStFin : LkAlgHeapInvLe M st.H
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
          ⟨h01, hStFin, hcbWf, htotLen, fun _ => ⟨st.resE, hresR, hresMd.2⟩, hm⟩⟩
    · rw [hoom1]
      rw [wp_let_cmp_eq, wp_jnz]
      dsimp only [vals, Arg.val, liftCmp, OpCode.ne]
      simp only [cast_eq, evalBits_ne_bne, bne_iff_ne, ne_eq]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hStOom : LkAlgHeapInvLe M st.H
          (fun q => rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q) := by
        simpa [msLpCurRc, hoom1] using hStC
      refine wp_while_record (ts := [i64])
        (α := BitVec 64 × LkHeapMap × List MsLpFrame × List UInt8)
        (fun a => (a.1, ())) (fun a => a.2.2.1.length)
        (fun ⟨tp, Hw, frs, tl⟩ =>
          LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 Hw ∧
          LkAlgHeapInvLe M Hw (fun q => rcAddList R0 (msLpFramesOwned frs) q +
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
            LkAlgHeapInvLe M Hw1 (fun q =>
              (if 2 ≤ fr.st then rcAdd1 (rcAddList R0 (msLpFramesOwned rest)) fr.s3
               else rcAddList R0 (msLpFramesOwned rest)) q + lkRepSlotRc st.cb.slots q) ∧
            MsRepCacheWf st.cb st.ext H0 Hw1 R0 ∧
            (LkTwoZoneExtInv rt Hw1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
              bytes st.stk (bytes64 (msLpFramesWords (fr :: rest).reverse) ++ tl) ⋆ F1) m2)
          (fun _ Hw1 m2 ⟨h01_1, hSt1, hcb1, hm2⟩ => by
            refine wp_join_state0 (α := LkHeapMap)
              (fun Hw2 m3 =>
                LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 Hw2 ∧
                LkAlgHeapInvLe M Hw2 (fun q => rcAddList R0 (msLpFramesOwned rest) q +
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
                  refine lkAlgLe_dec hFrW1 (hEqDec ▸ hSt1) (by fperm hm2)
                    fun _ Hw2 m3 hle2 _ hSt2 hm3 =>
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
              refine lkAlgLe_dec hFrW (hEqDec ▸ hStw) (by fperm hm1)
                fun _ Hw1 m2 hle1 _ hSt1 hm2 =>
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

public theorem msLp_set_oom_inv {M : Nat} {craw : BitVec 64} {H0 H1 : LkHeapMap}
    {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat} {st : MsLpLoopSt craw}
    (res' : BitVec 64)
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hle : LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
      rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q))) st.H H1)
    (hSt1 : LkAlgHeapInvLe M H1 (fun q =>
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
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hle1 : LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
      rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q))) st.H H1)
    (hSt1 : LkAlgHeapInvLe M H1 (if out = 0#64 then
        fun q => rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q
      else rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
        lkRepSlotRc st.cb.slots q) out))
    (hout : out ≠ 0#64 → LiveExprIn H1 out outE ∧ LkExprOk outE st.topE)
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
        LkAlgHeapInvLe M H2 (rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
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
    refine tz_expr_unsh_ok_le hSt1 hcur1 (by fperm hm1) fun u hu => ?_; fsimp [wpU3b]
    rcases hu with rfl | rfl
    · refine jnz_p3b rfl ?_
      have hStIns : LkAlgHeapInvLe M H1 (fun q =>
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
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hBnd0 : LkHeapMpzBoundWfOnReach H0 (rcSupp R0))
    (hFr0 : LkExtFramed ext0 F)
    (hps0 : LiveLpsIn H0 psp lps) (hRps0 : HeapReach H0 (rcSupp R0) psp)
    (hvs0 : LiveLevelsIn H0 vsp lvs) (hvDb : ∀ v ∈ lvs, LkLvlOk v)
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
  have hStDes : LkAlgHeapInvLe M st.H (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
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
  refine tz_ctor_get_ok_le hStDes hcS (idx := 0#32) (by simp) hm_w ?_
  dsimp only [List.getElem_cons_zero]
  apply wp_call_of_spec; apply env.hLvlInst; dsimp only [vals, Arg.val, lkLevelInstantiateLeSpec]
  refine ⟨M, st.H, fun q => rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q,
    st.ext, st.cb.mem ⋆ bytes st.stk (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail) ⋆
      region (craw + 408#64) (crawCap - 408) ⋆ F,
    u, lps, lvs, hFrCur, hStDes, huR,
    ⟨huDb, reach_to_exprNb (e := .sort u) hBnd0 (he ▸ hcur0) hRcur⟩,
    reach_step3 hSt0 hRge h01 hRup,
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
      refine lkAlgLe_dec hFr1 hSt1 hm1 fun _ H2 m2 hle2 _ hSt2 hm2 => ?_
      have h01_2 := step_trans3 hSt0 hRge (step_trans3 hSt0 hRge h01 hle1) hle2
      have hcur2 := liveExprIn_mono_on h01_2 (heapClosed_reach H0 _) hRcur hcur0
      apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
      refine lkAlgLe_inc hSt2 (liveExprIn_liveObjAtH hcur2) hm2 fun m3 hle3 hSt3 hm3 => ?_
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
           (fun h => by cases h),
           fun _ => ⟨liveExprIn_mono hle3 hcur2, Nat.le_refl _,
             reach_to_exprNb hBnd0 hcur0 hRcur⟩⟩⟩
        (by unfold MsLpLoopMem; dsimp only [st']; fperm hm3) rfl rfl rfl rfl
    · refine jnz_np3b hsame ?_
      apply wp_call_of_spec; apply env.hMkSort; dsimp only [vals, Arg.val]
      refine lkAlgLe_expr_mk_sort hFr1 hSt1 hnuR hnuDb.1 hm1 fun out H2 m2 hle2 hSt2 hm2 hout => ?_
      have hle12 : LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
          rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q))) st.H H2 := by
        have hfp := liveFootprint_reach hStDes.2.1 hStDes.2.2.2.2.2.2.2
        exact hle1.trans (hle2.anti fun q hq =>
          heapReach_of_heapLeOn hfp hle1 (fun _ h => TwoZoneReach.root h) q hq)
      exact msLp_leaf_post_mk_wp env (outE := .sort nuL) hSt0 hFr0 hinvF hoom0 hhr0 hle12 hSt2
        (fun ho0 => ⟨(hout ho0).2, by simp [lkMDataDepth], hnuDb.2⟩) (by fperm hm2) hJleaf

private theorem msLp_descent_const_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt pool e0p psp vsp craw sraw : BitVec 64}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {lps : List LkName} {lvs : List LkLevel} {nm : LkName} {us : List LkLevel}
    {F : Mem 64 → Prop} {B L Jc Jd3 Jd4 : Cont MsLpLoopTs} {st : MsLpLoopSt craw} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hBnd0 : LkHeapMpzBoundWfOnReach H0 (rcSupp R0))
    (hFr0 : LkExtFramed ext0 F)
    (hps0 : LiveLpsIn H0 psp lps) (hRps0 : HeapReach H0 (rcSupp R0) psp)
    (hvs0 : LiveLevelsIn H0 vsp lvs) (hvDb : ∀ v ∈ lvs, LkLvlOk v)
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
  have hStDes : LkAlgHeapInvLe M st.H (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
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
  refine tz_ctor_get_ok_le hStDes hcC (idx := 1#32) (by simp) hm_w ?_
  dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
  apply wp_call_of_spec; apply env.hLLInst; dsimp only [vals, Arg.val, lkLevelListInstantiateLeSpec]
  refine ⟨M, st.H, fun q => rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q,
    st.ext, st.cb.mem ⋆ bytes st.stk (bytes64 (msLpFramesWords st.frames.reverse) ++ st.tail) ⋆
      region (craw + 408#64) (crawCap - 408) ⋆ F,
    us, lps, lvs, hFrCur, hStDes, husR,
    fun v hv => ⟨husDb v hv, (reach_to_exprNb (e := .const nm us) hBnd0 (he ▸ hcur0) hRcur).2 v hv⟩,
    reach_step3 hSt0 hRge h01 hRusp,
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
      refine lkAlgLe_dec hFr1 hSt1 hm1 fun _ H2 m2 hle2 _ hSt2 hm2 => ?_
      have h01_2 := step_trans3 hSt0 hRge (step_trans3 hSt0 hRge h01 hle1) hle2
      have hcur2 := liveExprIn_mono_on h01_2 (heapClosed_reach H0 _) hRcur hcur0
      apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
      refine lkAlgLe_inc hSt2 (liveExprIn_liveObjAtH hcur2) hm2 fun m3 hle3 hSt3 hm3 => ?_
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
           (fun h => by cases h),
           fun _ => ⟨liveExprIn_mono hle3 hcur2, Nat.le_refl _,
             reach_to_exprNb hBnd0 hcur0 hRcur⟩⟩⟩
        (by unfold MsLpLoopMem; dsimp only [st']; fperm hm3) rfl rfl rfl rfl
    · refine jnz_np3b hsame ?_
      have hcur1 : LiveExprIn H1 st.cur (.const nm us) :=
        he ▸ liveExprIn_mono_on (step_trans3 hSt0 hRge h01 hle1) (heapClosed_reach H0 _) hRcur hcur0
      rcases hcur1 with ⟨nmp1, usp1, hcC1, hnmR1, _, _⟩
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok_le hSt1 hcC1 (idx := 0#32) (by simp) hm1 ?_
      dsimp only [List.getElem_cons_zero]
      apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
      refine lkAlgLe_inc hSt1 (liveNameIn_liveObjAt3 hnmR1) hm1 fun m2 hle2 hSt2 hm2 => ?_
      have hSw : rcAdd1 (rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
            lkRepSlotRc st.cb.slots q) nus) nmp1 =
          rcAdd1 (rcAdd1 (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
            lkRepSlotRc st.cb.slots q) nmp1) nus := by funext q; simp only [rcAdd1]; omega
      apply wp_call_of_spec; apply env.hMkConst; dsimp only [vals, Arg.val]
      refine lkAlgLe_expr_mk_const hFr1 (hSw ▸ hSt2) (liveNameIn_mono hle2 hnmR1)
        (liveLevelsIn_mono_on hle2.to_on (fun _ _ _ _ => trivial) trivial hnusR)
        (fun v hv => (hnusDb v hv).1) hm2
        fun out H3 m3 hle3 hSt3 hm3 hout => ?_
      have hle13 : LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
          rcAddList R0 (msLpFramesOwned st.frames) q + lkRepSlotRc st.cb.slots q))) st.H H3 := by
        have hfp := liveFootprint_reach hStDes.2.1 hStDes.2.2.2.2.2.2.2
        have h12 := hle1.trans hle2.to_on
        exact h12.trans (hle3.anti fun q hq =>
          heapReach_of_heapLeOn hfp h12 (fun _ h => TwoZoneReach.root h) q hq)
      exact msLp_leaf_post_mk_wp env (outE := .const nm nusL) hSt0 hFr0 hinvF hoom0 hhr0 hle13 hSt3
        (fun ho0 => ⟨(hout ho0).2, by simp [lkMDataDepth],
          (reach_to_exprNb (e := .const nm us) hBnd0 (he ▸ hcur0) hRcur).1,
          fun v hv => (hnusDb v hv).2⟩)
        (by fperm hm3) hJleaf

private theorem msLp_descent_push_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt pool e0p psp vsp craw sraw : BitVec 64}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {F : Mem 64 → Prop} {B L Jc Jd3 Jd4 : Cont MsLpLoopTs} {st : MsLpLoopSt craw} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hinv : MsLpLoopInv M H0 R0 ext0 crawCap st)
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
  have hStDes : LkAlgHeapInvLe M st.H (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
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
    have hStPush : LkAlgHeapInvLe M st.H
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
      refine tz_ctor_get_ok_le hStDes hcA (idx := 0#32) (by simp) hm5_w ?_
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
        refine tz_ctor_get_ok_le hStDes hcB (idx := 1#32) (by simp) hm5_w ?_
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
        refine tz_ctor_get_ok_le hStDes hcL (idx := 1#32) (by simp) hm5_w ?_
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
      refine tz_ctor_get_ok_le hStDes hcM (idx := 1#32) (by simp) hm5_w ?_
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
      refine tz_ctor_get_ok_le hStDes hcP (idx := 2#32) (by simp) hm5_w ?_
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
    (hp : LiveExprIn st.H p pE) (hmd : LkExprOk pE st.topE)
    (hm : MsLpLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hJ : MsLpContOk M H0 R0 ext0 crawCap rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st J) :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var p, ()) fun _ =>
      .jump J (.var st.cap, .var st.stk, .var st.top, .var st.cur,
        .imm 1, .var p, .var st.oom, ())) m := by
  rcases hinv with ⟨h01, hStC, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hflen, htopLe, hcapPos,
    hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hfrStLe, _, hok⟩
  obtain ⟨_, hfrsOk, _, _⟩ := hok hoom0
  have hStDes : LkAlgHeapInvLe M st.H (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
      lkRepSlotRc st.cb.slots q) := by simpa [msLpCurRc, hoom0, hhr0] using hStC
  apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
  refine lkAlgLe_inc hStDes (liveExprIn_liveObjAtH hp) (by unfold MsLpLoopMem at hm; fperm hm)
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

public theorem msLp_descent_wp {Γ : Env} (env : MsLpEnv Γ)
    {M : Nat} {rt pool e0p psp vsp craw sraw : BitVec 64}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {lps : List LkName} {lvs : List LkLevel}
    {F : Mem 64 → Prop} {B L Jc : Cont MsLpLoopTs} {st : MsLpLoopSt craw} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hSt0 : LkAlgHeapInvLe M H0 R0) (hBnd0 : LkHeapMpzBoundWfOnReach H0 (rcSupp R0))
    (hFr0 : LkExtFramed ext0 F)
    (hps0 : LiveLpsIn H0 psp lps) (hRps0 : HeapReach H0 (rcSupp R0) psp)
    (hvs0 : LiveLevelsIn H0 vsp lvs) (hvDb : ∀ v ∈ lvs, LkLvlOk v)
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
  have hStDes : LkAlgHeapInvLe M st.H (fun q => rcAddList R0 (msLpFramesOwned st.frames) q +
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
  · exact jnz_p3b rfl (msLp_inc_res_wp env hinvF hoom0 hhr0 hcurR
      ⟨Nat.le_refl _, reach_to_exprNb hBnd0 hcur0 hRcur⟩ hm hJd')
  · refine jnz_np3b (by decide) (wp_join_state1 (t := i64) (α := BitVec 64) id
      (fun hit m1 => m = m1 ∧
        (hit = 0#64 ∨ (hit ≠ 0#64 ∧ ∃ rE, LiveExprIn st.H hit rE ∧
          LkExprOk rE st.topE))) ?_ ?_)
    · rintro _Jh hit _ ⟨rfl, hhit⟩
      refine wp_fwd_join3b fun Jd2 hJd2 => ?_; fsimp [wpU3b]; by_cases hhit0 : hit = 0#64
      · refine ⟨fun h => absurd hhit0 h, fun _ => ?_⟩
        apply wp_call_of_spec; apply env.hTag; dsimp only [vals, Arg.val]
        refine tz_expr_tag_ok_le hStDes hcurR hm_w (wp_fwd_join3b fun Jd3 hJd3 => ?_)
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
            hSt0 hBnd0 hFr0 hps0 hRps0 hvs0 hvDb hRvs0 hinvF hoom0 hhr0 he hm hJd3')
        · refine jnz_f3b (by rw [htag4]; decide) (wp_fwd_join3b fun Jd4 hJd4 => ?_)
          apply FC.Head.head_wp_cmp_eq rfl rfl
          exact jnz_t3b (beq_iff_eq.mpr htag4)
            (msLp_descent_const_wp env (pool := pool) (e0p := e0p)
            (psp := psp) (vsp := vsp) (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Jd3 := Jd3)
            (Jd4 := Jd4) hSt0 hBnd0 hFr0 hps0 hRps0 hvs0 hvDb hRvs0 hinvF hoom0 hhr0 he hm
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
      refine tz_expr_unsh_ok_le hStDes hcurR hm_w fun b hb => ?_; fsimp [wpU3b]
      rcases hb with rfl | rfl
      · refine jnz_p3b rfl ?_
        apply wp_call_of_spec; apply env.hRepLk; dsimp only [vals, Arg.val]
        exact msRepCache_lookup hStDes.1 h01 hcbWf hcurR (by unfold MsLpLoopMem at hm; fperm hm)
          fun r hr => hJh r m ⟨rfl, hr⟩
      · exact jnz_np3b (by decide) (hJh 0#64 m ⟨rfl, Or.inl rfl⟩)


#assert_std3 reach_to_exprNb
#assert_std3 reach_to_lvlNb
#assert_std3 reach_to_lvlsNb
#assert_std3 MsLpEnv
#assert_std3 MsLpContOk
#assert_std3 MsLpAscContOk
#assert_std3 msLpLoopRoot
#assert_std3 msLpAfterExpr
#assert_std3 msLpIterExpr
#assert_std3 msLpDescentExpr
#assert_std3 msLpDescentTagExpr
#assert_std3 msLpAscentExpr
#assert_std3 msLpAscentTailExpr
#assert_std3 extFramed_after_stk_free3b
#assert_std3 msLp_set_oom_inv
#assert_std3 msLp_after_loop_wp
#assert_std3 msLp_descent_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLInstExpr1

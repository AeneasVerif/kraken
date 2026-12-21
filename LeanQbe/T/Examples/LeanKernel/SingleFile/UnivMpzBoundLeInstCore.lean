/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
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
# Wave-E6 Inclusive-MPZ 5-Word DFS Engine Core (`SingleFile/UnivMpzBoundLeInstCore`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) inclusive-MPZ
(`LkAlgHeapInvLe`) port of `UnivAlgExprWpInstCore` (`after_loop`, `inc_res`, `push`) and public
shift/instantiation contracts.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkHeapMpzBoundLe LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeInstCore leaked arch imports: {arch.toList}"

local fc_simp_set! wpU := [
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

private theorem jnz_t {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩

private theorem wp_fwd_join_d {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

private theorem bv64_word_off_d (stk k : BitVec 64) (j : Nat) :
    stk + (((k * (5 : BitVec 64)) + BitVec.ofNat 64 j) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (5 * k.toNat + j)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (5 : BitVec 64).toNat = 5 from rfl, show (8 : BitVec 64).toNat = 8 from rfl]; omega

private theorem bv64_word_off0_d (stk k : BitVec 64) :
    stk + ((k * (5 : BitVec 64)) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (5 * k.toNat)) := by simpa using bv64_word_off_d stk k 0

private theorem bv64_stk_realloc_d {cap : BitVec 64}
    (hpos : 0 < cap.toNat) (hle : cap.toNat ≤ 0x01000000) :
    (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat ∧ (cap <<< (1 : BitVec 64)).ule cap = false ∧
    ((cap <<< (1 : BitVec 64)) * (40 : BitVec 64)).toNat = 40 * (2 * cap.toNat) ∧
    (cap <<< (1 : BitVec 64)) * (40 : BitVec 64) ≠ 0#64 := by
  have hncap : (cap <<< (1 : BitVec 64)).toNat = 2 * cap.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hsz : ((cap <<< (1 : BitVec 64)) * (40 : BitVec 64)).toNat = 40 * (2 * cap.toNat) := by
    rw [BitVec.toNat_mul, hncap, show (40 : BitVec 64).toNat = 40 from rfl,
      Nat.mul_comm _ 40, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hncap, Bool.eq_false_iff.mpr (by unfold BitVec.ule; rw [hncap]; simp; omega), hsz,
    fun h => by have ht := congrArg BitVec.toNat h; rw [hsz] at ht; simp at ht; omega⟩


private theorem cacheBaseExtD_ins_pres {craw : BitVec 64} {cb cb' : LkRepCacheBuf craw}
    {ext ext' : AllocMap}
    (h : (cb'.es = cb.es ∧ ext' = ext) ∨ (cb'.es ≠ craw ∧ ext cb'.es = none ∧
      ext' = (if cb.es = craw then ext else ext.erase cb.es).insert cb'.es cb'.spilledCap)) :
    cacheBaseExtD craw cb' ext' = cacheBaseExtD craw cb ext := by
  rcases h with ⟨h1, h2⟩ | ⟨hne, hnone, hext⟩
  · unfold cacheBaseExtD; rw [h1, h2]
  · unfold cacheBaseExtD; rw [ite_eq_right hne, hext]; refine allocMap_er_ins_d ?_
    by_cases hc : cb.es = craw
    · rw [ite_eq_left hc]; exact hnone
    · rw [ite_eq_right hc]; unfold AllocMap.erase; by_cases he : cb'.es = cb.es <;> simp [he, hnone]

private theorem cacheBaseExtD_stk_some {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} (hne : stk ≠ craw)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap) :
    ext stk = some stkCap ∧ cb.es ≠ stk := by
  have hB : (cacheBaseExtD craw cb ext) stk = some stkCap := by rw [hbase]; simp [AllocMap.insert]
  unfold cacheBaseExtD at hB; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at hB; exact ⟨hB, by rw [hc]; exact hne.symm⟩
  · rw [ite_eq_right hc] at hB; unfold AllocMap.erase at hB
    by_cases he : stk = cb.es <;> simp [he] at hB; exact ⟨hB, Ne.symm he⟩

private theorem cacheBaseExtD_craw_some {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} (hne : stk ≠ craw)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap) :
    ext craw = some crawCap := by
  have hB : (cacheBaseExtD craw cb ext) craw = some crawCap := by
    rw [hbase, AllocMap.insert_ne _ hne.symm, AllocMap.insert_self]
  unfold cacheBaseExtD at hB; by_cases hc : cb.es = craw
  · rwa [ite_eq_left hc] at hB
  · rw [ite_eq_right hc] at hB; unfold AllocMap.erase at hB; rwa [ite_eq_right (Ne.symm hc)] at hB

private theorem cacheBaseExtD_er_stk {craw stk : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {crawCap stkCap : Nat} (hne : stk ≠ craw) (hnone0 : ext0 stk = none)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap) :
    (cb.es ≠ craw → (ext.erase stk) cb.es = ext cb.es) ∧
    cacheBaseExtD craw cb (ext.erase stk) = ext0.insert craw crawCap := by
  obtain ⟨_, hcbNe⟩ := cacheBaseExtD_stk_some hne hbase
  have herB := allocMap_er_ins_d (m := ext0.insert craw crawCap) (p := stk) (v := stkCap)
    (by unfold AllocMap.insert; simp [hne, hnone0])
  refine ⟨fun _ => by unfold AllocMap.erase; simp [hcbNe], ?_⟩; unfold cacheBaseExtD at hbase ⊢
  by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at hbase ⊢; rw [hbase, herB]
  · rw [ite_eq_right hc] at hbase ⊢; rw [← herB, ← hbase]; funext q; unfold AllocMap.erase
    by_cases h1 : q = cb.es <;> by_cases h2 : q = stk <;> simp [h1, h2]

private theorem cacheBaseExtD_realloc_stk {craw stk np : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext ext0 : AllocMap} {H : LkHeapMap} {f : Nat → LkExpr → LkExpr} {crawCap stkCap newCap : Nat}
    (hne : stk ≠ craw) (hnone0 : ext0 stk = none) (hwf : lkRepCacheWfOn cb ext H f)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap)
    (hnpNone : (ext.erase stk) np = none) :
    np ≠ craw ∧ ext0 np = none ∧
    (cb.es ≠ craw → ((ext.erase stk).insert np newCap) cb.es = ext cb.es) ∧
    cacheBaseExtD craw cb ((ext.erase stk).insert np newCap) =
      (ext0.insert craw crawCap).insert np newCap := by
  obtain ⟨hpres, her⟩ := cacheBaseExtD_er_stk hne hnone0 hbase
  have hcrawSome : (ext.erase stk) craw = some crawCap := by
    have h1 : (cacheBaseExtD craw cb (ext.erase stk)) craw = some crawCap := by
      rw [her]; simp [AllocMap.insert]
    unfold cacheBaseExtD at h1; by_cases hc : cb.es = craw
    · rwa [ite_eq_left hc] at h1
    · rw [ite_eq_right hc] at h1; unfold AllocMap.erase at h1; rwa [ite_eq_right (Ne.symm hc)] at h1
  have hnpCraw : np ≠ craw := fun h => by subst h; rw [hcrawSome] at hnpNone; cases hnpNone
  have hnpCb : cb.es ≠ craw → np ≠ cb.es := fun hneC hEq => by
    subst hEq; have := (hwf.2.2.2.2.2.2.1 hneC).2.2; rw [hpres hneC, this] at hnpNone; cases hnpNone
  have hnpExt0 : ext0 np = none := by
    have h1 : (cacheBaseExtD craw cb (ext.erase stk)) np = none := by
      unfold cacheBaseExtD; by_cases hc : cb.es = craw
      · rw [ite_eq_left hc]; exact hnpNone
      · rw [ite_eq_right hc]; unfold AllocMap.erase; rw [ite_eq_right (hnpCb hc)]; exact hnpNone
    rw [her] at h1; unfold AllocMap.insert at h1; rwa [ite_eq_right hnpCraw] at h1
  refine ⟨hnpCraw, hnpExt0,
    fun hneC => by unfold AllocMap.insert; rw [ite_eq_right (Ne.symm (hnpCb hneC)), hpres hneC], ?_⟩
  unfold cacheBaseExtD at her ⊢; by_cases hc : cb.es = craw
  · rw [ite_eq_left hc] at her ⊢; rw [her]
  · rw [ite_eq_right hc] at her ⊢; rw [← her]; funext q; unfold AllocMap.erase AllocMap.insert
    by_cases h1 : q = cb.es <;> by_cases h2 : q = np <;> simp_all [Ne.symm (hnpCb hc)]

private theorem dfsFramesWords_len (frames : List LkRcDfsFrame) :
    (dfsFramesWords frames).length = 5 * frames.length := by
  induction frames with
  | nil => rfl
  | cons _ _ ih =>
    simp only [dfsFramesWords, List.flatMap_cons, List.length_append, List.length_cons,
      LkRcDfsFrame.words, List.length_nil] at ih ⊢; omega
private theorem dfsFramesWords_rev_cons (fr : LkRcDfsFrame) (rest : List LkRcDfsFrame) :
    dfsFramesWords (fr :: rest).reverse = dfsFramesWords rest.reverse ++ fr.words := by
  rw [List.reverse_cons]; simp [dfsFramesWords, List.flatMap_append]
private theorem bytes64_dfs_pop {stk : BitVec 64} {fr : LkRcDfsFrame}
    {rest : List LkRcDfsFrame} {tail : List UInt8} :
    bytes stk (bytes64 (dfsFramesWords (fr :: rest).reverse) ++ tail) =
      bytes stk (bytes64 (dfsFramesWords rest.reverse) ++ (bytes64 fr.words ++ tail)) := by
  rw [dfsFramesWords_rev_cons, bytes64_append, List.append_assoc]
private theorem list_set_app_r_d {α : Type} :
    ∀ (a b : List α) (j : Nat) (v : α), (a ++ b).set (a.length + j) v = a ++ b.set j v
  | [], _, _, _ => by simp
  | x :: xs, b, j, v => by
    simp only [List.cons_append, List.length_cons, Nat.succ_add, List.set_cons_succ]
    exact congrArg (x :: ·) (list_set_app_r_d xs b j v)
private theorem dfs5_split_top {stk : BitVec 64} {fr : LkRcDfsFrame} {rest : List LkRcDfsFrame}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} (j : Nat) (hj : j < 5)
    (hfit : 40 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (dfsFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m) :
    let ws := dfsFramesWords (fr :: rest).reverse; let k := 5 * rest.length + j
    (cell64 (stk + BitVec.ofNat 64 (8 * k)) (fr.words[j]'(by simp [LkRcDfsFrame.words]; omega)) ⋆
      (bytes stk (bytes64 (ws.take k)) ⋆
       bytes (stk + BitVec.ofNat 64 (8 * (k + 1))) (bytes64 (ws.drop (k + 1)) ++ tail) ⋆ F)) m := by
  have hl : (dfsFramesWords (fr :: rest).reverse).length = 5 * (rest.length + 1) := by
    rw [dfsFramesWords_len, List.length_reverse, List.length_cons]
  have hsp := bytes64_split_word (base := stk) (ws := dfsFramesWords (fr :: rest).reverse)
    (tail := tail) (F := F) (k := 5 * rest.length + j) (by omega) (by omega) hm
  have hval : (dfsFramesWords (fr :: rest).reverse)[5 * rest.length + j]'(by omega) =
      fr.words[j]'(by simp [LkRcDfsFrame.words]; omega) := by
    simp only [dfsFramesWords_rev_cons]
    rw [List.getElem_append_right (by rw [dfsFramesWords_len, List.length_reverse]; omega)]
    simp [dfsFramesWords_len, List.length_reverse]
  rw [hval] at hsp; dsimp only; fperm hsp
private theorem dfs5_load {stk p : BitVec 64} {fr : LkRcDfsFrame} {rest : List LkRcDfsFrame}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} {Q : BitVec 64 → Prop}
    (j : Nat) (v : BitVec 64) (hj : j < 5)
    (hv : fr.words[j]'(by simp [LkRcDfsFrame.words]; omega) = v)
    (hfit : 40 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (dfsFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * (5 * rest.length + j))) (hk : Q v) :
    ∃ x, loadVal m i64 p = some x ∧ Q x := by
  have hsp := dfs5_split_top j hj hfit hm; rw [hv] at hsp; exact load_cell64_step _ hsp haddr hk
private theorem dfs5_store {stk p v : BitVec 64} {fr fr' : LkRcDfsFrame}
    {rest : List LkRcDfsFrame} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Mem 64 → Prop} (j : Nat) (hj : j < 5) (hupd : fr.words.set j v = fr'.words)
    (hfit : 40 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (dfsFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * (5 * rest.length + j)))
    (hk : ∀ m', (bytes stk (bytes64 (dfsFramesWords (fr' :: rest).reverse) ++ tail) ⋆ F) m' →
      Q m') :
    storeOk m i64 p ∧ Q (storeMem m i64 p v) := by
  have hl : (dfsFramesWords (fr :: rest).reverse).length = 5 * (rest.length + 1) := by
    rw [dfsFramesWords_len, List.length_reverse, List.length_cons]
  refine store_cell64_step _ v (dfs5_split_top j hj hfit hm) haddr fun m' hm' => ?_
  have hmg := bytes64_merge_word (base := stk) (ws := dfsFramesWords (fr :: rest).reverse)
    (tail := tail) (F := F) (k := 5 * rest.length + j) (v := v) (by omega) (by omega)
    (by fperm hm')
  rw [show (dfsFramesWords (fr :: rest).reverse).set (5 * rest.length + j) v =
      dfsFramesWords (fr' :: rest).reverse from by
    rw [dfsFramesWords_rev_cons, dfsFramesWords_rev_cons,
      show 5 * rest.length = (dfsFramesWords rest.reverse).length by
        rw [dfsFramesWords_len, List.length_reverse], list_set_app_r_d, hupd]] at hmg
  exact hk m' hmg
private theorem dfs5_adv2 {stk tm1 v1 v2 : BitVec 64} {fr fr1 fr2 : LkRcDfsFrame}
    {rest : List LkRcDfsFrame} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Mem 64 → Prop} (j2 : Nat) (hj2 : j2 < 5) (hu1 : fr.words.set 2 v1 = fr1.words)
    (hu2 : fr1.words.set j2 v2 = fr2.words) (hfit : 40 * (rest.length + 1) + tail.length < 2 ^ 64)
    (hm : (bytes stk (bytes64 (dfsFramesWords (fr :: rest).reverse) ++ tail) ⋆ F) m)
    (haddr : ∀ j < 5, stk + ((tm1 * (5 : BitVec 64) + BitVec.ofNat 64 j) * (8 : BitVec 64)) =
      stk + BitVec.ofNat 64 (8 * (5 * rest.length + j)))
    (hk : ∀ m', (bytes stk (bytes64 (dfsFramesWords (fr2 :: rest).reverse) ++ tail) ⋆ F) m' →
      Q m') :
    let p1 := stk + (tm1 * (5 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64)
    let p2 := stk + (tm1 * (5 : BitVec 64) + BitVec.ofNat 64 j2) * (8 : BitVec 64)
    storeOk m i64 p1 ∧ storeOk (storeMem m i64 p1 v1) i64 p2 ∧
      Q (storeMem (storeMem m i64 p1 v1) i64 p2 v2) := by
  obtain ⟨o1, m1⟩ := dfs5_store 2 (by decide) hu1 hfit hm (haddr 2 (by decide)) (fun _ h => h)
  obtain ⟨o2, m2⟩ := dfs5_store j2 hj2 hu2 hfit m1 (haddr j2 hj2) (fun _ h => h)
  exact ⟨o1, o2, hk _ m2⟩
private theorem dfs5_push1 {stk p : BitVec 64} (x : BitVec 64) {ws : List (BitVec 64)}
    {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64} (htail : 8 ≤ tail.length)
    (hfit : 8 * ws.length + tail.length ≤ 2 ^ 64) (hm : (bytes stk (bytes64 ws ++ tail) ⋆ F) m)
    (haddr : p = stk + BitVec.ofNat 64 (8 * ws.length)) :
    storeOk m i64 p ∧
      (bytes stk (bytes64 (ws ++ [x]) ++ tail.drop 8) ⋆ F) (storeMem m i64 p x) := by
  obtain ⟨_, hsp⟩ := bytes_u64_push_split htail hfit hm
  exact store_cell64_step _ x hsp haddr fun _ hm' =>
    bytes_u64_push_merge (by rw [List.length_drop]; omega) hm'
private theorem dfs5_push_frame {stk top : BitVec 64} (fr : LkRcDfsFrame)
    {frames : List LkRcDfsFrame} {tail : List UInt8} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Mem 64 → Prop} (hflen : frames.length = top.toNat) (h40 : 40 ≤ tail.length)
    (hfit : 40 * frames.length + tail.length ≤ 2 ^ 64)
    (hm : (bytes stk (bytes64 (dfsFramesWords frames.reverse) ++ tail) ⋆ F) m)
    (hk : ∀ m', (bytes stk (bytes64 (dfsFramesWords (fr :: frames).reverse) ++ tail.drop 40) ⋆ F)
      m' → Q m') :
    let p0 := stk + (top * (5 : BitVec 64)) * (8 : BitVec 64)
    let p1 := stk + (top * (5 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64)
    let p2 := stk + (top * (5 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64)
    let p3 := stk + (top * (5 : BitVec 64) + (3 : BitVec 64)) * (8 : BitVec 64)
    let p4 := stk + (top * (5 : BitVec 64) + (4 : BitVec 64)) * (8 : BitVec 64)
    let m1 := storeMem m i64 p0 fr.origp; let m2 := storeMem m1 i64 p1 fr.foff
    let m3 := storeMem m2 i64 p2 (BitVec.ofNat 64 fr.st); let m4 := storeMem m3 i64 p3 fr.slot3
    storeOk m i64 p0 ∧ storeOk m1 i64 p1 ∧ storeOk m2 i64 p2 ∧
    storeOk m3 i64 p3 ∧ storeOk m4 i64 p4 ∧ Q (storeMem m4 i64 p4 fr.slot4) := by
  have hl : (dfsFramesWords frames.reverse).length = 5 * frames.length := by
    rw [dfsFramesWords_len, List.length_reverse]
  have hfa : ∀ (k : Nat) (x : List (BitVec 64)), x.length = 5 * frames.length + k →
      stk + (top * (5 : BitVec 64) + BitVec.ofNat 64 k) * (8 : BitVec 64) =
        stk + BitVec.ofNat 64 (8 * x.length) := fun k x hx => by
    rw [hx, hflen]; exact bv64_word_off_d stk top k
  obtain ⟨o0, m1⟩ := dfs5_push1 (p := stk + (top * (5 : BitVec 64)) * (8 : BitVec 64))
    fr.origp (by omega) (by omega) hm (by rw [hl, hflen]; exact bv64_word_off0_d stk top)
  obtain ⟨o1, m2⟩ := dfs5_push1
    (p := stk + (top * (5 : BitVec 64) + (1 : BitVec 64)) * (8 : BitVec 64)) fr.foff
    (by simp; omega) (by simp [hl]; omega) m1 (hfa 1 _ (by simp [hl]))
  obtain ⟨o2, m3⟩ := dfs5_push1
    (p := stk + (top * (5 : BitVec 64) + (2 : BitVec 64)) * (8 : BitVec 64)) (BitVec.ofNat 64 fr.st)
    (by simp; omega) (by simp [hl]; omega) m2 (hfa 2 _ (by simp [hl]))
  obtain ⟨o3, m4⟩ := dfs5_push1
    (p := stk + (top * (5 : BitVec 64) + (3 : BitVec 64)) * (8 : BitVec 64)) fr.slot3
    (by simp; omega) (by simp [hl]; omega) m3 (hfa 3 _ (by simp [hl]))
  obtain ⟨o4, m5⟩ := dfs5_push1
    (p := stk + (top * (5 : BitVec 64) + (4 : BitVec 64)) * (8 : BitVec 64)) fr.slot4
    (by simp; omega) (by simp [hl]; omega) m4 (hfa 4 _ (by simp [hl]))
  rw [show ((((dfsFramesWords frames.reverse ++ [fr.origp]) ++ [fr.foff]) ++
      [BitVec.ofNat 64 fr.st]) ++ [fr.slot3]) ++ [fr.slot4] = dfsFramesWords (fr :: frames).reverse
    from by rw [dfsFramesWords_rev_cons]; simp [LkRcDfsFrame.words, List.append_assoc],
    List.drop_drop, List.drop_drop, List.drop_drop, List.drop_drop] at m5
  exact ⟨o0, o1, o2, o3, o4, hk _ m5⟩


private theorem dfs_pop_arith {tp : BitVec 64} {fr : LkRcDfsFrame} {rest : List LkRcDfsFrame}
    {tl : List UInt8} {cap : Nat} (hfl : rest.length + 1 = tp.toNat)
    (htl : 40 * (rest.length + 1) + tl.length = cap) :
    (tp - 1#64).toNat = rest.length ∧
    40 * rest.length + (bytes64 fr.words ++ tl).length = cap := by
  refine ⟨by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
    show (1#64 : BitVec 64).toNat = 1 from rfl]; omega, ?_⟩
  rw [List.length_append, bytes64_length]
  simp only [LkRcDfsFrame.words, List.length_cons, List.length_nil]; omega

private theorem tzCtor_mono {H H' : LkHeapMap} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hle : H ⊆_heap H') (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor H' LkPersistMap.empty p tag objs sc := by
  rcases hc with ⟨h1, h2, ⟨o, ho, ht, hoth, hpay⟩ | ⟨_, hne, _⟩⟩
  · obtain ⟨o', ho', hpay', htag', hoth', _⟩ := hle p o trivial ho
    exact ⟨h1, h2, Or.inl ⟨o', ho', htag'.symm ▸ ht, hoth'.symm ▸ hoth, hpay'.symm ▸ hpay⟩⟩
  · cases hne

private theorem cb_mem_base_ok {craw p : BitVec 64} {cb : LkRepCacheBuf craw}
    {ext : AllocMap} {H : LkHeapMap} {f : Nat → LkExpr → LkExpr} {F : Mem 64 → Prop}
    {m1 : Mem 64} (hcb : lkRepCacheWfOn cb ext H f)
    (hp : p = craw ∨ (cb.es ≠ craw ∧ p = cb.es)) (hm1 : (cb.mem ⋆ F) m1) : p ∈ m1 := by
  unfold LkRepCacheBuf.mem at hm1
  rcases hp with hpC | ⟨hneC, hpE⟩
  · rw [hpC]; by_cases hc : cb.es = craw
    · rw [ite_eq_left hc] at hm1; have h16 := hcb.2.2.2.2.2.1 hc
      have hsp : ∃ k R, (cell64 craw k ⋆ R) m1 := by
        cases hsl : cb.slots with
        | nil => rw [hsl] at h16; cases h16
        | cons e0 _ =>
          rw [hsl, lkRepEntriesMem, LkRepEntryVal.atPtr] at hm1
          exact ⟨e0.key, _, by fperm hm1⟩
      obtain ⟨_, _, hsp⟩ := hsp
      exact sep_mem_of_left hsp fun _ hc0 =>
        region_mem_base (by decide) ⟨Int.toBytes 8 _, Int.toBytes_length 8 _, hc0.symm⟩
    · rw [ite_eq_right hc] at hm1
      exact sep_mem_of_left (by fperm hm1 : (region craw 384 ⋆ _) m1)
        (fun _ => region_mem_base (by decide))
  · rw [hpE]; rw [ite_eq_right hneC] at hm1
    have hpos : 0 < cb.slots.length := by have := hcb.2.2.1; omega
    have hsp : ∃ k R, (cell64 cb.es k ⋆ R) m1 := by
      cases hsl : cb.slots with
      | nil => rw [hsl] at hpos; cases hpos
      | cons e0 _ =>
        rw [hsl, lkRepEntriesMem, LkRepEntryVal.atPtr] at hm1
        exact ⟨e0.key, _, by fperm hm1⟩
    obtain ⟨_, _, hsp⟩ := hsp
    exact sep_mem_of_left hsp fun _ hc0 =>
      region_mem_base (by decide) ⟨Int.toBytes 8 _, Int.toBytes_length 8 _, hc0.symm⟩


private theorem lkExtFramed_dfs_erase_cb {craw stk : BitVec 64} {ext0 ext : AllocMap}
    {cb : LkRepCacheBuf craw} {crawCap stkCap : Nat} {bs : List UInt8} {F : Mem 64 → Prop}
    (hFr0 : LkExtFramed ext0 F) (hstkPos : 0 < stkCap) (hbsLen : bs.length = stkCap)
    (_hstkCraw : stk ≠ craw) (hneC : cb.es ≠ craw)
    (hbase : cacheBaseExtD craw cb ext = (ext0.insert craw crawCap).insert stk stkCap) :
    LkExtFramed (ext.erase cb.es) (region craw 384 ⋆ cell64 (craw + 384#64) cb.es ⋆
      cell64 (craw + 392#64) cb.mask ⋆ cell64 (craw + 400#64) cb.len ⋆
      bytes stk bs ⋆ region (craw + 408#64) (crawCap - 408) ⋆ F) := by
  have her : ext.erase cb.es = (ext0.insert craw crawCap).insert stk stkCap := by
    unfold cacheBaseExtD at hbase; rwa [ite_eq_right hneC] at hbase
  rw [her]; intro p c hp m1 hm1
  by_cases hps : p = stk
  · rw [hps]
    have hr : (region stk stkCap ⋆ _) m1 :=
      sep_mono (P := bytes stk bs) (fun _ hb => hbsLen ▸ bytes_to_region hb) (by fperm hm1)
    exact sep_mem_of_left hr (fun _ => region_mem_base hstkPos)
  · by_cases hpc : p = craw
    · rw [hpc]
      exact sep_mem_of_left (by fperm hm1 : (region craw 384 ⋆ _) m1)
        (fun _ => region_mem_base (by decide))
    · rw [AllocMap.insert_ne _ hps, AllocMap.insert_ne _ hpc] at hp
      exact sep_mem_of_left (by fperm hm1 : (F ⋆ _) m1) (fun _ hF => hFr0 p c hp _ hF)


private theorem lkExtFramed_dfs_after_stk_free {craw : BitVec 64} {ext0 ext : AllocMap}
    {cb : LkRepCacheBuf craw} {H : LkHeapMap} {f : Nat → LkExpr → LkExpr} {crawCap : Nat}
    {F : Mem 64 → Prop} (hFr0 : LkExtFramed ext0 F)
    (her : cacheBaseExtD craw cb ext = ext0.insert craw crawCap)
    (hcb : lkRepCacheWfOn cb ext H f) :
    LkExtFramed ext (cb.mem ⋆ region (craw + 408#64) (crawCap - 408) ⋆ F) := by
  intro p c hp m1 hm1
  by_cases hpc : p = craw
  · exact cb_mem_base_ok hcb (Or.inl hpc) (by fperm hm1)
  · by_cases hpe : cb.es ≠ craw ∧ p = cb.es
    · exact cb_mem_base_ok hcb (Or.inr hpe) (by fperm hm1)
    · have hpExt0 : ext0 p = some c := by
        have h1 : (cacheBaseExtD craw cb ext) p = some c := by
          unfold cacheBaseExtD; by_cases hc : cb.es = craw
          · rw [ite_eq_left hc]; exact hp
          · rw [ite_eq_right hc]; unfold AllocMap.erase
            rw [ite_eq_right (fun heq => hpe ⟨hc, heq⟩)]; exact hp
        rw [her, AllocMap.insert_ne _ hpc] at h1; exact h1
      exact sep_mem_of_left (by fperm hm1 : (F ⋆ _) m1) (fun _ hF => hFr0 p c hpExt0 _ hF)

abbrev E64d := Expr Val Cont [i64]

public section

@[expose] def lkExprShiftLooseBVarsCoreLeSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, ep, s, d, isLower, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (e : LkExpr) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧ LiveExprIn H ep e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapPin H H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveExprIn H' r (lkShiftBVarFn s d isLower 0 e)) → Q (r, ()) m'

/-- Exact-RC WP spec of `lk_expr_lift_loose_bvars` on `LkTwoZoneExtInv` + `LkAlgHeapInvLe`,
accepting purely borrowed `LiveExprIn H ep e` and preserving `LkHeapPin H H'` (hence `H ⊆_heap H'`
on all branches including OOM!). -/
@[expose] def lkExprLiftLooseBVarsLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, ep, s, d, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (e : LkExpr) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧ LiveExprIn H ep e ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapPin H H' →
        LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveExprIn H' r (e.liftLooseBVarsPure s.toNat d.toNat)) → Q (r, ()) m'

/-- Shared exact-RC array-substitution WP contract parameterized by pure result `g e substExprs`:
tight `lkExprMaxSubMDataDepth e + lkListMaxMDataDepth substExprs ≤ M'` bound, purely borrowed
`LiveExprIn H` inputs (no `HeapReach` / `BVarRangeBounded`), and `H ⊆_heap H'` on ALL branches
including OOM! -/
@[expose] def LkInstArrLeSpec (g : LkExpr → List LkExpr → LkExpr)
    (rt ep n subst : BitVec 64) (m : Mem 64) (Q : Post [i64]) : Prop :=
  ∃ (M M' : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap) (e : LkExpr)
    (substExprs : List LkExpr) (substPtrs : List (BitVec 64)) (F : Mem 64 → Prop),
    M ≤ M' ∧ lkExprMaxSubMDataDepth e + lkListMaxMDataDepth substExprs ≤ M' ∧
    LkExtFramed ext (array64 subst substPtrs ⋆ F) ∧ LkAlgHeapInvLe M H R ∧
    LiveExprIn H ep e ∧ LkExprListLiveBvr H substExprs substPtrs ∧
    substExprs.length = n.toNat ∧ 8 * substPtrs.length < 2 ^ 64 ∧
    (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 subst substPtrs ⋆ F) m ∧
    ∀ r H' m', H ⊆_heap H' →
      LkAlgHeapInvLe M' H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ array64 subst substPtrs ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (g e substExprs)) → Q (r, ()) m'

@[expose] def lkExprInstantiateFromLeSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (rt, ep, start, n, subst, rev, ()) m Q _ =>
    LkInstArrLeSpec (fun e ss => e.instantiateFromPure start.toNat 0 ss (rev != 0#32))
      rt ep n subst m Q

@[expose] def lkExprInstantiateCoreLeSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (rt, ep, n, subst, rev, ()) m Q _ =>
    LkInstArrLeSpec (fun e ss => e.instantiatePure 0 ss (rev != 0#32)) rt ep n subst m Q

/-- Target #9 (`lk_expr_instantiate`): exact-RC WP spec on `LkTwoZoneExtInv` + `LkAlgHeapInvLe`. -/
@[expose] def lkExprInstantiateLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, ep, n, subst, ()) m Q _ =>
    LkInstArrLeSpec (fun e ss => e.instantiatePure 0 ss false) rt ep n subst m Q

/-- Target #8 (`lk_expr_instantiate_rev`): exact-RC WP spec on `LkTwoZoneExtInv` +
`LkAlgHeapInvLe`. -/
@[expose] def lkExprInstantiateRevLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, ep, n, subst, ()) m Q _ =>
    LkInstArrLeSpec (fun e ss => e.instantiatePure 0 ss true) rt ep n subst m Q

/-- Target #10 (`lk_expr_instantiate1`): exact-RC WP spec on `LkTwoZoneExtInv` + `LkAlgHeapInvLe`,
with tight `lkExprMaxSubMDataDepth e + lkMDataDepth v ≤ M'`, purely borrowed `LiveExprIn H` inputs,
and `H ⊆_heap H'` on ALL branches including OOM! -/
@[expose] def lkExprInstantiate1LeSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, ep, vp, ()) m Q _ =>
    ∃ (M M' : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (e v : LkExpr) (F : Mem 64 → Prop),
      M ≤ M' ∧ lkExprMaxSubMDataDepth e + lkMDataDepth v ≤ M' ∧
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧
      LiveExprIn H ep e ∧ LiveExprIn H vp v ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', H ⊆_heap H' →
        LkAlgHeapInvLe M' H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveExprIn H' r (e.instantiatePure 0 [v] false)) → Q (r, ()) m'


theorem tz_expr_tag_ok_le {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgHeapInvLe M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) (hQ : Q (lkExprTag e, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  have hC : ∃ objs sc, LkTwoZoneCtor H LkPersistMap.empty p (lkExprTag e).toNat objs sc := by
    cases e with
    | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact ⟨_, _, hc⟩
    | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact ⟨_, _, hc⟩
    | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
      rcases he with ⟨_, _, _, hc, _⟩; exact ⟨_, _, hc⟩
    | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, hc⟩
  obtain ⟨objs, sc, _, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩ := hC
  · obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_hdr hinv ho
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by simp [hns])]
    refine ⟨o.hdr, R0, hR0, ?_⟩
    rw [show o.hdr.tag.setWidth 32 = lkExprTag e by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans o.hdr.tag.isLt (by decide)), ht]]
    exact hQ
  · cases hp

theorem tz_expr_bvr_ok_le {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hSt : LkAlgHeapInvLe M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (BitVec.ofNat 64 (lkDataLooseBVarRange e.data), ()) m) :
    lkExprLooseBVarRangeSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨hdr, R0, hmem⟩ := lkLiveHeapInv_extract_expr_data hinv he
  exact ⟨hdr, e.data, R0, hmem, hQ⟩

theorem tz_expr_unsh_ok_le {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgHeapInvLe M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ b : BitVec 32, (b = 0#32 ∨ b = 1#32) → Q (b, ()) m) :
    lkIsLikelyUnsharedSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨_, hns, o, ho⟩ := UnivTcCicRuntimeWpBase.liveExprIn_heap_some he
  obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_hdr hinv ho
  dsimp only [lkIsLikelyUnsharedSpec]; rw [ite_eq_right (by simp [hns])]
  refine ⟨o.hdr, R0, hR0, hQ _ ?_⟩
  by_cases h1 : o.hdr.rc = 1#32 ∨ o.hdr.rc = 0xFFFFFFFF#32
  · rw [ite_eq_left h1]; exact Or.inr rfl
  · rw [ite_eq_right h1]; exact Or.inl rfl

theorem tz_ctor_get_ok_le {M : Nat} {rt p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {idx : BitVec 32}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hSt : LkAlgHeapInvLe M H R)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) (hi : idx.toNat < objs.length)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (objs[idx.toNat]'hi, ()) m) : lkCtorGetSpec (p, idx, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_ctor_field hinv ho hpay hi
    exact ⟨objs[idx.toNat]'hi, R0, hR0, hQ⟩
  · cases hp


@[expose] def LkLeDfsLoopInv {craw : BitVec 64} (M' : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat)
    (ext0 : AllocMap) (crawCap : Nat) (e0 : LkExpr) (f : Nat → LkExpr → LkExpr)
    (st : LkRcDfsSt craw) : Prop :=
  LkHeapPin H0 st.H ∧
  LkAlgHeapInvLe M' st.H (dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res) ∧
  st.stk ≠ 0#64 ∧ st.stk ≠ craw ∧ ext0 st.stk = none ∧
  cacheBaseExtD craw st.cb st.ext = (ext0.insert craw crawCap).insert st.stk st.stkCap ∧
  lkRepCacheWfOn st.cb st.ext st.H f ∧
  (∀ ent ∈ st.cb.slots, ent.key ≠ 0#64 → ∃ e, LiveExprIn H0 ent.key e) ∧
  st.frames.length = st.top.toNat ∧ st.top.toNat ≤ st.cap.toNat ∧
  0 < st.cap.toNat ∧ st.cap.toNat ≤ 0x01000000 ∧
  40 * st.cap.toNat ≤ st.stkCap ∧ st.stkCap < 2 ^ 64 ∧ st.stk.toNat + st.stkCap < 2 ^ 64 ∧
  40 * st.frames.length + st.tail.length = st.stkCap ∧
  (st.oom = 0#32 ∨ st.oom = 1#32) ∧ (∀ fr ∈ st.frames, fr.st ≤ 2) ∧
  (st.oom = 0#32 → (st.hasRes = 0#32 ∨ st.hasRes = 1#32) ∧
    LkRcDfsFramesOk H0 st.H f e0 st.frames st.topE st.topOff ∧
    (st.hasRes = 0#32 → LiveExprIn H0 st.cur st.topE ∧ st.off.toNat = st.topOff) ∧
    (st.hasRes = 1#32 → LiveExprIn st.H st.res (f st.topOff st.topE)))

@[expose] def LkRcDfsLoopMem {craw : BitVec 64} (rt : BitVec 64) (F1 : Mem 64 → Prop)
    (st : LkRcDfsSt craw) : Mem 64 → Prop :=
  LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
    bytes st.stk (bytes64 (dfsFramesWords st.frames.reverse) ++ st.tail) ⋆ F1

@[expose] def LkLeDfsBrkInv {craw : BitVec 64} (M' : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat)
    (ext0 : AllocMap) (crawCap : Nat) (e0 : LkExpr) (f : Nat → LkExpr → LkExpr)
    (st : LkRcDfsSt craw) : Prop :=
  LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st ∧
  (st.oom = 0#32 → st.frames = [] ∧ st.hasRes = 1#32 ∧ LiveExprIn st.H st.res (f 0 e0))


section SharedDfs

variable {Γ : Env} {rt craw : BitVec 64} {M M' K : Nat} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
  {ext0 : AllocMap} {crawCap : Nat} {e0 : LkExpr} {f : Nat → LkExpr → LkExpr}
  {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}

abbrev DfsContOkLe (M' : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap)
    (crawCap : Nat) (e0 : LkExpr) (f : Nat → LkExpr → LkExpr) (rt : BitVec 64)
    (F1 : Mem 64 → Prop) (st : LkRcDfsSt craw) (K : Cont DfsLoopTs) : Prop :=
  ∀ (st' : LkRcDfsSt craw) m', st'.meas < st.meas →
    LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st' → LkRcDfsLoopMem rt F1 st' m' → K st'.proj m'

abbrev DfsDescContOkLe (M' : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap)
    (crawCap : Nat) (e0 : LkExpr) (f : Nat → LkExpr → LkExpr) (rt : BitVec 64)
    (F1 : Mem 64 → Prop) (st : LkRcDfsSt craw) (K : Cont DfsDescTs) : Prop :=
  ∀ (st' : LkRcDfsSt craw) m', st'.meas < st.meas →
    LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st' → LkRcDfsLoopMem rt F1 st' m' →
    st'.off = st.off →
    K (st'.cap, st'.stk, st'.top, st'.cur, st'.hasRes, st'.res, st'.oom, ()) m'

abbrev DfsAscContOkLe (M' : Nat) (H0 : LkHeapMap) (R0 : BitVec 64 → Nat) (ext0 : AllocMap)
    (crawCap : Nat) (e0 : LkExpr) (f : Nat → LkExpr → LkExpr) (rt : BitVec 64)
    (F1 : Mem 64 → Prop) (st : LkRcDfsSt craw) (K : Cont DfsAscTs) : Prop :=
  ∀ (st' : LkRcDfsSt craw) m', st'.meas < st.meas →
    LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st' → LkRcDfsLoopMem rt F1 st' m' →
    st'.cap = st.cap → st'.stk = st.stk →
    K (st'.top, st'.cur, st'.off, st'.hasRes, st'.res, st'.oom, ()) m'

theorem dfs_after_loop_le_wp (env : LkRcDfsEnv Γ) {B : Cont DfsLoopTs}
    {st : LkRcDfsSt craw} {m : Mem 64}
    (hPinBase : LkPinBase H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hcraw0 : craw ≠ 0#64) (hcrawNone : ext0 craw = none)
    (hcrawLe : 408 ≤ crawCap) (hcrawLt : crawCap < 2 ^ 64)
    (hQ0 : ∀ r H' m', LkHeapPin H0 H' →
      LkAlgHeapInvLe M' H' (if r = 0#64 then R0 else rcAdd1 R0 r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (f 0 e0)) → Q (r, ()) m')
    (hbrk : LkLeDfsBrkInv M' H0 R0 ext0 crawCap e0 f st)
    (hm : LkRcDfsLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m) :
    wp Γ Q X (dfsAfterExprD rt craw B st.proj) m := by
  rcases hbrk with ⟨⟨hPin0, hSt, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hcbKeys, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hoomOr, hfrStLe, _⟩, hokDone⟩
  let F2 := region (craw + 408#64) (crawCap - 408) ⋆ F
  dsimp only [dfsAfterExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzED, kGrpB0D,
    lk_expr_shift_loose_bvars_core_body, Blocks.get, LkRcDfsSt.proj]
  refine wp_join_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × LkHeapMap × List LkRcDfsFrame × List UInt8)
    (fun a => (a.1, a.2.1, ()))
    (fun a m1 => let (_, res', H1, frs', tl') := a
      LkHeapPin H0 H1 ∧
      LkAlgHeapInvLe M' H1 (fun q => (if res' = 0#64 then R0 q else rcAdd1 R0 res' q) +
        lkRepSlotRc st.cb.slots q) ∧
      lkRepCacheWfOn st.cb st.ext H1 f ∧
      40 * frs'.length + tl'.length = st.stkCap ∧
      (res' ≠ 0#64 → LiveExprIn H1 res' (f 0 e0)) ∧
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
        bytes st.stk (bytes64 (dfsFramesWords frs'.reverse) ++ tl') ⋆ F2) m1) ?_ ?_
  · rintro _Jd ⟨_, res', H1, frs', tl'⟩ m1 ⟨hPin01, hSt1, hcb1, hlen1, hres1, hm1⟩
    dsimp only [Blocks.get]
    obtain ⟨hstkSome, _⟩ := cacheBaseExtD_stk_some hstkCraw hbase
    obtain ⟨hcbPres, herBase⟩ := cacheBaseExtD_er_stk hstkCraw hstkNone hbase
    have hbsLen : (bytes64 (dfsFramesWords frs'.reverse) ++ tl').length = st.stkCap := by
      rw [List.length_append, bytes64_length, dfsFramesWords_len, List.length_reverse]; omega
    have hcb1Er : lkRepCacheWfOn st.cb (st.ext.erase st.stk) H1 f := by
      rcases hcb1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
      exact ⟨a1, a2, a3, a4, a5, a6, fun hne => let ⟨b1, b2, b3⟩ := a7 hne
        ⟨b1, b2, by rw [hcbPres hne]; exact b3⟩, a8⟩
    have hFrAfterStk := lkExtFramed_dfs_after_stk_free hFr0 herBase hcb1Er
    have hregStk : (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ region st.stk st.stkCap ⋆
        (st.cb.mem ⋆ F2)) m1 :=
      bytes_to_region_sep (A := LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext)
        (B := st.cb.mem ⋆ F2) hbsLen (by fperm hm1)
    apply wp_call_of_spec; apply env.hFree; dsimp only [vals, Arg.val]
    refine lkTwoZoneExt_free_buf hstk0 (by omega) hstkSome hFrAfterStk
      (by dsimp only [F2] at hregStk; fperm hregStk) fun m2 hm2 => ?_
    let Rfin : BitVec 64 → Nat := if res' = 0#64 then R0 else rcAdd1 R0 res'
    have hFrDes : LkExtFramed (if st.cb.es = craw then st.ext.erase st.stk
        else (st.ext.erase st.stk).erase st.cb.es) (region craw 408 ⋆ F2) := by
      change LkExtFramed (cacheBaseExtD craw st.cb (st.ext.erase st.stk)) _
      rw [herBase]
      exact fun p c hp m1 hm1 => lkExtFramed_dfs_craw_only hFr0 p c hp m1
        (by dsimp only [F2] at hm1; fperm hm1)
    have hRfinEq : (fun q => (if res' = 0#64 then R0 q else rcAdd1 R0 res' q) +
        lkRepSlotRc st.cb.slots q) = (fun q => Rfin q + lkRepSlotRc st.cb.slots q) := by
      funext q; dsimp only [Rfin]; split <;> rfl
    apply wp_call_of_spec; apply env.hRepDes; dsimp only [vals, Arg.val]
    refine lkRepCacheBuf_le_destroy hFrDes hPinBase hPin01
      (fun q => by dsimp only [Rfin]; split; exact Nat.le_refl _; simp [rcAdd1])
      (hRfinEq ▸ hSt1) hcb1Er (by fperm hm2) fun H2 m3 hPin02 hle12 hSt2 hm3 => ?_
    change (LkTwoZoneExtInv rt H2 LkPersistMap.empty
      (cacheBaseExtD craw st.cb (st.ext.erase st.stk))
      ⋆ region craw 408 ⋆ F2) m3 at hm3
    rw [herBase] at hm3
    have hregCraw : (LkTwoZoneExtInv rt H2 LkPersistMap.empty (ext0.insert craw crawCap) ⋆
        region craw crawCap ⋆ F) m3 := by
      rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe (by omega)]
      dsimp only [F2] at hm3; fperm hm3
    have hFrCraw : LkExtFramed ((ext0.insert craw crawCap).erase craw) F := by
      rw [allocMap_er_ins_d hcrawNone]; exact hFr0
    apply wp_call_of_spec; apply env.hFree; dsimp only [vals, Arg.val]
    refine lkTwoZoneExt_free_buf hcraw0 (by omega) (AllocMap.insert_self _ _ _) hFrCraw hregCraw
      fun m4 hm4 => ?_
    rw [allocMap_er_ins_d hcrawNone] at hm4
    refine hQ0 res' H2 m4 hPin02 hSt2 hm4 fun hne => ?_
    have hRres : HeapReach H1 (rcSupp Rfin) res' :=
      TwoZoneReach.root (by unfold rcSupp; dsimp only [Rfin]; rw [ite_eq_right hne]; simp [rcAdd1])
    exact liveExprIn_mono_on hle12 (heapClosed_reach H1 _) hRres (hres1 hne)
  · intro Jd hJd; rcases hoomOr with hoom0 | hoom1
    · rw [hoom0]; obtain ⟨hfrs0, hhr1, hresOk⟩ := hokDone hoom0
      have hresNe : st.res ≠ 0#64 := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hresOk).1
      have hRcEq : dfsTotalRc R0 st.cb st.frames 0#32 st.hasRes st.res =
          (fun q => (if st.res = 0#64 then R0 q else rcAdd1 R0 st.res q) +
            lkRepSlotRc st.cb.slots q) := by
        funext q; unfold dfsTotalRc; rw [hfrs0, dfsStackRc, ite_eq_left ⟨rfl, hhr1⟩,
          ite_eq_right hresNe]; simp only [rcAdd1, rcUnit]; omega
      have hJ := hJd (st.top, st.res, st.H, st.frames, st.tail) m
        ⟨hPin0, by rw [hoom0] at hSt; exact hRcEq ▸ hSt, hcbWf, htotLen, fun _ => hresOk, hm⟩
      sym => fsteps; tactic => exact hJ
    · rw [hoom1]; have hStO : LkAlgHeapInvLe M' st.H
          (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc st.frames q) := by
        have hEq : dfsTotalRc R0 st.cb st.frames 1#32 st.hasRes st.res =
            (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc st.frames q) := by
          funext q; unfold dfsTotalRc; rw [ite_eq_right (fun h => absurd h.1 (by decide))]; omega
        rw [hoom1] at hSt; exact hEq ▸ hSt
      sym => fsteps_nogrp; ftactic =>
        refine wp_while_record (ts := [i64])
          (α := BitVec 64 × LkHeapMap × List LkRcDfsFrame × List UInt8)
          (fun a => (a.1, ())) (fun a => a.2.2.1.length)
          (fun a => let (tp, Hk, frs, tl) := a
            LkHeapPin H0 Hk ∧
            LkAlgHeapInvLe M' Hk (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc frs q) ∧
            lkRepCacheWfOn st.cb st.ext Hk f ∧
            frs.length = tp.toNat ∧ tp.toNat ≤ 0x01000000 ∧
            40 * frs.length + tl.length = st.stkCap ∧ ∀ fr ∈ frs, fr.st ≤ 2)
          (fun a => let (_, Hk, frs, tl) := a
            LkTwoZoneExtInv rt Hk LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
              bytes st.stk (bytes64 (dfsFramesWords frs.reverse) ++ tl) ⋆ F2) emp
          (fun _L hL => hL (st.top, st.H, st.frames, st.tail) m
            ⟨hPin0, hStO, hcbWf, hflen, by omega, htotLen, hfrStLe⟩ (by rw [sep_emp]; exact hm))
          fun _L ⟨tp, Hk, frs, tl⟩ m1 ⟨hPink, hStk, hcbk, hfl, htpLe, htlLen, hfrsLe⟩ hm1 ih => ?_
        rw [sep_emp] at hm1; dsimp only [Blocks.get] at hm1 ⊢
        cases frs with
        | nil =>
          have htp0 : tp = 0#64 := BitVec.eq_of_toNat_eq (by
            simp only [List.length_nil] at hfl; change tp.toNat = 0; omega)
          subst htp0
          have hRc0 : (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc [] q) =
              (fun q => (if (0#64 : BitVec 64) = 0#64 then R0 q else rcAdd1 R0 0#64 q) +
                lkRepSlotRc st.cb.slots q) := by funext q; simp [dfsStackRc]
          have hJ := hJd (0#64, 0#64, Hk, [], tl) m1
            ⟨hPink, hRc0 ▸ hStk, hcbk, htlLen, fun h => absurd rfl h, hm1⟩
          sym => fsteps; tactic => exact hJ
        | cons fr rest =>
          simp only [List.length_cons] at hfl htlLen
          obtain ⟨htpSub, htlPop⟩ := dfs_pop_arith (fr := fr) hfl htlLen
          have hgt : (0#64 : BitVec 64).ult tp = true := by unfold BitVec.ult; simp; omega
          have hfitL : 40 * (rest.length + 1) + tl.length < 2 ^ 64 := by omega
          have haddr2 := bv64_word_off_d st.stk (tp - 1#64) 2; rw [htpSub] at haddr2
          have hbsLen : (bytes64 (dfsFramesWords (fr :: rest).reverse) ++ tl).length =
              st.stkCap := by
            rw [List.length_append, bytes64_length, dfsFramesWords_len, List.length_reverse]
            simp only [List.length_cons]; omega
          have hFr1 := lkExtFramed_dfs_full hFr0 (by omega) hbsLen hstkCraw hbase hcbk
          apply FC.Head.head_wp_cmp_ugt rfl rfl; refine jnz_t hgt ?_
          apply FC.Head.head_wp_sub rfl rfl; apply FC.Head.head_wp_mul rfl rfl
          apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_mul rfl rfl
          apply FC.Head.head_wp_add rfl rfl; rw [wp_load]; dsimp only [Arg.val]
          refine dfs5_load 2 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL (by fperm hm1) haddr2 ?_
          let R1 : BitVec 64 → Nat := fun q =>
            R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q +
              (if 2 ≤ fr.st then rcUnit fr.slot4 q else 0)
          let R2 : BitVec 64 → Nat := fun q =>
            R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q
          refine wp_join_state0 (α := LkHeapMap) (fun H2 m2 =>
            LkHeapPin H0 H2 ∧ LkAlgHeapInvLe M' H2 R1 ∧
            lkRepCacheWfOn st.cb st.ext H2 f ∧
            (LkTwoZoneExtInv rt H2 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
              bytes st.stk (bytes64 (dfsFramesWords (fr :: rest).reverse) ++ tl) ⋆ F2) m2) ?_ ?_
          · rintro _ H2 m2 ⟨hPin02, hSt2, hcb2, hm2⟩
            have hFr2 := lkExtFramed_dfs_full hFr0 (by omega) hbsLen hstkCraw hbase hcb2
            refine wp_join_state0 (α := LkHeapMap) (fun H3 m3 =>
              LkHeapPin H0 H3 ∧ LkAlgHeapInvLe M' H3 R2 ∧
              lkRepCacheWfOn st.cb st.ext H3 f ∧
              (LkTwoZoneExtInv rt H3 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
                bytes st.stk (bytes64 (dfsFramesWords (fr :: rest).reverse) ++ tl) ⋆ F2) m3) ?_ ?_
            · rintro _ H3 m3 ⟨hPin03, hSt3, hcb3, hm3⟩; rw [bytes64_dfs_pop] at hm3
              exact ih (tp - 1#64, H3, rest, bytes64 fr.words ++ tl) m3 (by simp)
                ⟨hPin03, hSt3, hcb3, htpSub.symm, by omega, htlPop,
                  fun x hx => hfrsLe x (List.mem_cons_of_mem _ hx)⟩ (by rw [sep_emp]; exact hm3)
            · intro _ hJ2
              simp only [wp_let_cmp_eq, wp_jnz, wp_let_add_eq, wp_let_mul_eq, wp_load, wp_jump,
                vals_nil, Arg.val_var, Arg.val_imm, lift2]
              have hfrLe2 : fr.st ≤ 2 := hfrsLe fr List.mem_cons_self
              by_cases hge2 : (BitVec.ofNat 64 2).ule (BitVec.ofNat 64 fr.st) = true
              · have h2le : 2 ≤ fr.st := by
                  unfold BitVec.ule at hge2; simp only [BitVec.toNat_ofNat,
                    decide_eq_true_eq] at hge2; omega
                refine jnz_t hge2 ?_
                have ha4 := bv64_word_off_d st.stk (tp - 1#64) 4; rw [htpSub] at ha4
                refine dfs5_load 4 fr.slot4 (by decide) rfl hfitL (by fperm hm2) ha4 ?_
                have hR1Eq : R1 = rcAdd1 R2 fr.slot4 := by
                  funext q; dsimp only [R1, R2]; rw [ite_eq_left h2le]; simp only [rcAdd1, rcUnit]
                apply wp_call_of_spec; apply env.hDec; dsimp only [vals, Arg.val]
                refine lkAlgLe_dec_pin hFr2 hPinBase hPin02 (fun q => by dsimp only [R2]; omega)
                  (hR1Eq ▸ hSt2) (by fperm hm2)
                  fun _ H3 m3 hPin03 hle23 _ hSt3 hm3 => ?_
                have hcb3 := lkRepCacheWfOn_mono_pin (R := R0) hSt2.1 hPin02 hPin03
                  (hle23.anti (heapReach_mono_root fun q hq => by
                    unfold rcSupp at hq ⊢; dsimp only [R2] at hq ⊢; omega)) hcbKeys hcb2
                exact hJ2 H3 m3 ⟨hPin03, hSt3, hcb3, by fperm hm3⟩
              · have hlt2 : ¬(2 ≤ fr.st) := fun h2 => hge2 (by
                  unfold BitVec.ule; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]; omega)
                exact jnz_f (Bool.eq_false_iff.mpr hge2)
                  (hJ2 H2 m2 ⟨hPin02, by
                    have hEq : R1 = R2 := by
                      funext q; dsimp only [R1, R2]; rw [ite_eq_right hlt2]; omega
                    exact hEq ▸ hSt2, hcb2, hm2⟩)
          · intro _ hJ1
            simp only [wp_let_cmp_eq, wp_jnz, wp_let_add_eq, wp_let_mul_eq, wp_load, wp_jump,
              vals_nil, Arg.val_var, Arg.val_imm, lift2]
            have hfrLe2 : fr.st ≤ 2 := hfrsLe fr List.mem_cons_self
            by_cases hge1 : (BitVec.ofNat 64 1).ule (BitVec.ofNat 64 fr.st) = true
            · have h1le : 1 ≤ fr.st := by
                unfold BitVec.ule at hge1; simp only [BitVec.toNat_ofNat,
                  decide_eq_true_eq] at hge1; omega
              refine jnz_t hge1 ?_
              have ha3 := bv64_word_off_d st.stk (tp - 1#64) 3; rw [htpSub] at ha3
              refine dfs5_load 3 fr.slot3 (by decide) rfl hfitL (by fperm hm1) ha3 ?_
              have hRkEq : (fun q => R0 q + lkRepSlotRc st.cb.slots q +
                  dfsStackRc (fr :: rest) q) = rcAdd1 R1 fr.slot3 := by
                funext q; dsimp only [dfsStackRc, LkRcDfsFrame.rc, R1]
                rw [ite_eq_left h1le]; simp only [rcAdd1, rcUnit]; omega
              apply wp_call_of_spec; apply env.hDec; dsimp only [vals, Arg.val]
              refine lkAlgLe_dec_pin hFr1 hPinBase hPink (fun q => by dsimp only [R1]; omega)
                (hRkEq ▸ hStk) (by fperm hm1)
                fun _ H2 m2 hPin02 hle12 _ hSt2 hm2 => ?_
              have hcb2 := lkRepCacheWfOn_mono_pin (R := R0) hStk.1 hPink hPin02
                (hle12.anti (heapReach_mono_root fun q hq => by
                  unfold rcSupp at hq ⊢; dsimp only [R1] at hq ⊢; omega)) hcbKeys hcbk
              exact hJ1 H2 m2 ⟨hPin02, hSt2, hcb2, by fperm hm2⟩
            · have hlt1 : ¬(1 ≤ fr.st) := fun h1 => hge1 (by
                unfold BitVec.ule; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]; omega)
              exact jnz_f (Bool.eq_false_iff.mpr hge1)
                (hJ1 Hk m1 ⟨hPink, by
                  have hEq : (fun q => R0 q + lkRepSlotRc st.cb.slots q +
                      dfsStackRc (fr :: rest) q) = R1 := by
                    funext q; dsimp only [dfsStackRc, LkRcDfsFrame.rc, R1]
                    rw [ite_eq_right hlt1]; omega
                  exact hEq ▸ hStk, hcbk, hm1⟩)

private theorem dfs_inv_set_oom {st : LkRcDfsSt craw} {res' : BitVec 64}
    (hinv : LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st) (_hoom0 : st.oom = 0#32)
    (hhr0 : st.hasRes = 0#32) :
    LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f { st with res := res', oom := 1#32 } := by
  rcases hinv with ⟨h0, hSt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    _, hle2, _⟩
  have hRc : dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res =
      dfsTotalRc R0 st.cb st.frames 1#32 st.hasRes res' := by
    funext q; unfold dfsTotalRc; rw [hhr0]
    simp only [show (0#32 : BitVec 32) ≠ 1#32 by decide, show (1#32 : BitVec 32) ≠ 0#32 by decide,
      and_false, ↓reduceIte]
  exact ⟨h0, hRc ▸ hSt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    Or.inr rfl, hle2, fun h => by cases h⟩

theorem dfs_inv_set_res_le {st : LkRcDfsSt craw} {H' : LkHeapMap} {res' : BitVec 64}
    (hinv : LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st) (hoom0 : st.oom = 0#32)
    (hhr0 : st.hasRes = 0#32) (hPin1 : LkHeapPin st.H H')
    (hSt' : LkAlgHeapInvLe M' H'
      (rcAdd1 (dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res) res'))
    (hres : LiveExprIn H' res' (f st.topOff st.topE)) :
    LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f { st with hasRes := 1#32, res := res', H := H' } := by
  rcases hinv with ⟨h0, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    _, hle2, hok⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0
  have hRc : rcAdd1 (dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res) res' =
      dfsTotalRc R0 st.cb st.frames st.oom 1#32 res' := by
    funext q; unfold dfsTotalRc
    simp only [hoom0, hhr0, show (0#32 : BitVec 32) ≠ 1#32 by decide, and_false, and_true,
      ↓reduceIte, rcAdd1, rcUnit]; omega
  have hcb' : lkRepCacheWfOn st.cb st.ext H' f := by
    rcases h5 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, fun ent hE hk =>
      let ⟨e, heK, heV⟩ := a8 ent hE hk
      ⟨e, liveExprIn_mono hPin1.1 heK, liveExprIn_mono hPin1.1 heV⟩⟩
  exact ⟨lkHeapPin_trans h0 hPin1, hRc ▸ hSt', h1, h2, h3, h4, hcb', h6, h7, h8, h9, h10, h11,
    h12, h13, h14, Or.inl hoom0, hle2, fun _ => ⟨Or.inr rfl,
      dfsFramesOk_mono (Rbase := fun _ => 0) (hPin1.1.to_on.anti fun _ _ => trivial) hfrs,
      (fun h => by cases h), fun _ => hres⟩⟩

theorem dfs_inc_res_le_wp (env : LkRcDfsEnv Γ) {st : LkRcDfsSt craw} {p : BitVec 64}
    {F1 : Mem 64 → Prop} {m : Mem 64} {J : Cont DfsDescTs}
    (hinv : LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st) (hoom0 : st.oom = 0#32)
    (hhr0 : st.hasRes = 0#32) (hp : LiveExprIn st.H p (f st.topOff st.topE))
    (hm : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆
      (st.cb.mem ⋆ bytes st.stk (bytes64 (dfsFramesWords st.frames.reverse) ++ st.tail) ⋆ F1)) m)
    (hJ : DfsDescContOkLe M' H0 R0 ext0 crawCap e0 f rt F1 st J) :
    wp Γ Q X (.call "lk_inc" (as := [i64]) (bs := []) (.var p, ()) fun _ =>
      .jump J (.var st.cap, .var st.stk, .var st.top, .var st.cur, .imm 1, .var p, .var st.oom,
        ())) m := by
  apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
  refine lkAlgLe_inc hinv.2.1 (liveExprIn_liveObjAt hp) hm fun m1 hle1 hSt1 hm1 =>
    hJ { st with hasRes := 1#32, res := p, H := st.H.incAtN p 1 } m1
      (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]
          have := lkExprDfsWork_ge2 st.topE; simp; omega)
      (dfs_inv_set_res_le hinv hoom0 hhr0 (lkHeapPin_incAtN p (lkHeapPin_refl st.H)) hSt1
        (liveExprIn_mono hle1 hp))
      (by unfold LkRcDfsLoopMem; fperm hm1) rfl

private abbrev wasSharedExprD (origp : BitVec 64) (Jws : Cont [i32]) : E64d :=
  .call "lk_is_likely_unshared" (as := [i64]) (bs := [i32]) (.var origp, ()) fun p =>
    .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
            args := (.var p.fst, .imm 0, ()) } fun p1 =>
      .jnz (.var p1.fst) (.jump Jws (.imm 1, ())) (.jump Jws (.imm 0, ()))

private theorem dfs_was_shared_wp (env : LkRcDfsEnv Γ) {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {e : LkExpr} {ep : BitVec 64} {F1 : Mem 64 → Prop} {m : Mem 64}
    {body : Tup Val [i32] → E64d} (hSt : LkAlgHeapInvLe M' H R) (he : LiveExprIn H ep e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F1) m)
    (hbody : ∀ ws : BitVec 32, wp Γ Q X (body (ws, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons body .nil)
      fun Jws => wasSharedExprD ep Jws.fst) m :=
  wp_join_state1 (t := i32) (α := BitVec 32) id (fun _ ml => m = ml)
    (fun _ ws _ h => h ▸ hbody ws) fun Jws hJws => by
      apply wp_call_of_spec; apply env.hUnsh; dsimp only [vals, Arg.val]
      refine tz_expr_unsh_ok_le hSt he hm fun b hb => ?_; fsimp [wpU]
      rcases hb with rfl | rfl
      · exact jnz_p rfl (hJws 1#32 m rfl)
      · exact jnz_np (by decide) (hJws 0#32 m rfl)

private theorem dfs_push_work_lt (e ch : LkExpr)
    (h : match e with
      | .app fn _ => ch = fn | .lam _ ty _ _ | .forallE _ ty _ _ | .letE _ ty _ _ _ => ch = ty
      | .mdata _ e' | .proj _ _ e' => ch = e' | _ => False) :
    lkExprFrameWork e 0 + lkExprDfsWork ch < lkExprDfsWork e := by
  cases e <;> simp only at h <;> (try exact False.elim h) <;>
    (subst h; simp only [lkExprFrameWork, lkExprDfsWork]; omega)

theorem dfs_push_le_wp (env : LkRcDfsEnv Γ) {B L Jc : Cont DfsLoopTs} {Jd3 : Cont DfsDescTs}
    {st : LkRcDfsSt craw} {m : Mem 64}
    (hinv : LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hcomp : match st.topE with
      | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ =>
        True | _ => False)
    (hm : LkRcDfsLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hL : DfsContOkLe M' H0 R0 ext0 crawCap e0 f rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st L)
    (hJd3 : DfsDescContOkLe M' H0 R0 ext0 crawCap e0 f rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Jd3) :
    wp Γ Q X (dfsPushExprD rt craw B L Jc Jd3 (lkExprTag st.topE) st.proj) m := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  have hinvFull := hinv
  rcases hinv with ⟨hPin0, hSt, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hcbKeys, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, _, hle2, hok⟩
  obtain ⟨_, hfrs, hhr0Ok, _⟩ := hok hoom0; obtain ⟨hcur0, hoffEq⟩ := hhr0Ok hhr0
  dsimp only [dfsPushExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED, kGrpB0D, kGrpED,
    lk_expr_shift_loose_bvars_core_body, Blocks.get, LkRcDfsSt.proj]
  refine wp_join_state (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × AllocMap × Nat × List UInt8) (fun a => (a.1, a.2.1, 0#32, ()))
    (fun a m1 => let (cap', stk', ext', stkCap', tl') := a
      stk' ≠ 0#64 ∧ stk' ≠ craw ∧ ext0 stk' = none ∧
      cacheBaseExtD craw st.cb ext' = (ext0.insert craw crawCap).insert stk' stkCap' ∧
      lkRepCacheWfOn st.cb ext' st.H f ∧ st.top.toNat < cap'.toNat ∧ 0 < cap'.toNat ∧
      cap'.toNat ≤ 0x01000000 ∧ 40 * cap'.toNat ≤ stkCap' ∧ stkCap' < 2 ^ 64 ∧
      stk'.toNat + stkCap' < 2 ^ 64 ∧ 40 * st.frames.length + tl'.length = stkCap' ∧
      (LkTwoZoneExtInv rt st.H LkPersistMap.empty ext' ⋆ st.cb.mem ⋆
        bytes stk' (bytes64 (dfsFramesWords st.frames.reverse) ++ tl') ⋆ F1) m1) ?_ ?_
  · rintro _Jr ⟨cap', stk', ext', stkCap', tl'⟩ m1
      ⟨hstk0', hstkCraw', hstkNone', hbase', hcbWf', htopLt', hcapPos', hcapLe',
       hstkCapLe', hstkCapLt', hstkFit', htotLen', hm1⟩
    dsimp only [Blocks.get]; let frNew : LkRcDfsFrame := ⟨st.topE, st.cur, st.off, 0, 0#64, 0#64⟩
    fsimp [wpU]
    refine dfs5_push_frame frNew (top := st.top) (tail := tl') hflen (by omega) (by omega)
      (by fperm hm1) fun m6 hm6 => ?_
    have hm6_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty ext' ⋆ (st.cb.mem ⋆
        bytes stk' (bytes64 (dfsFramesWords (frNew :: st.frames).reverse) ++ tl'.drop 40) ⋆ F1))
        m6 := by fperm hm6
    have htop1 : (st.top + 1#64).toNat = st.top.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hfrWf : frNew.Wf H0 st.H f := by
      refine ⟨hcur0, ?_⟩; dsimp only [frNew]; cases he : st.topE with
      | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ => exact Or.inl rfl
      | mdata _ _ | proj _ _ _ => rfl
      | _ => rw [he] at hcomp; exact False.elim hcomp
    have hRcPush : dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res =
        dfsTotalRc R0 st.cb (frNew :: st.frames) 0#32 0#32 st.res := by
      funext q; unfold dfsTotalRc; rw [hoom0, hhr0]
      simp only [dfsStackRc, LkRcDfsFrame.rc, frNew, show ¬(1 ≤ 0) by decide,
        show ¬(2 ≤ 0) by decide, show (0#32 : BitVec 32) ≠ 1#32 by decide, and_false, ↓reduceIte]
      omega
    have hfin : ∀ (ch : LkExpr) (chp : BitVec 64), LiveExprIn H0 chp ch →
        frNew.expectChild = (ch, st.off.toNat) →
        lkExprFrameWork st.topE 0 + lkExprDfsWork ch < lkExprDfsWork st.topE →
        Jd3 (cap', stk', st.top + 1#64, chp, st.hasRes, st.res, 0#32, ()) m6 := by
      intro ch chp hch0 hexp hwk
      let stN : LkRcDfsSt craw :=
        ⟨cap', stk', st.top + 1#64, chp, st.off, 0#32, st.res, 0#32, st.H, ext',
          st.cb, stkCap', frNew :: st.frames, tl'.drop 40, ch, st.off.toNat⟩
      rw [hhr0]; refine hJd3 stN m6 ?_ ?_
        (by unfold LkRcDfsLoopMem; dsimp only [stN, F1] at *; fperm hm6) rfl
      · simp only [stN, LkRcDfsSt.meas, List.map_cons, lkExprStackWork, frNew]
        rw [hoom0, hhr0]; simp only [↓reduceIte]; omega
      · exact ⟨hPin0, hRcPush ▸ hSt, hstk0', hstkCraw', hstkNone', hbase', hcbWf', hcbKeys,
          by simp [stN, htop1, hflen], by dsimp only [stN]; rw [htop1]; omega, hcapPos', hcapLe',
          hstkCapLe', hstkCapLt', hstkFit',
          by simp only [stN, List.length_cons, List.length_drop]; omega, Or.inl rfl,
          fun x hx => (List.mem_cons.mp hx).elim
            (fun h => by subst h; exact Nat.zero_le _) (hle2 x),
          fun _ => ⟨Or.inl rfl, ⟨hfrWf, hexp, hoffEq ▸ hfrs⟩,
            fun _ => ⟨hch0, rfl⟩, fun h => by cases h⟩⟩
    refine wp_fwd_join_d fun Jc1 hJc1 => ?_
    cases he : st.topE with
    | app fn arg =>
      rw [he] at hcur0; rcases hcur0 with ⟨fnp, argp, hc0, hfn0, _⟩
      have hcH := tzCtor_mono hPin0.1 hc0
      dsimp only [lkExprTag]; fsimp [wpU]; refine jnz_p rfl ?_
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok_le hSt hcH (idx := 0#32) (by simp) hm6_w ?_
      exact hJc1 _ m6 (hfin fn fnp hfn0
        (by simp [frNew, LkRcDfsFrame.expectChild, he]) (dfs_push_work_lt _ _ (by rw [he])))
    | lam nm ty b bi | forallE nm ty b bi =>
      rw [he] at hcur0; rcases hcur0 with ⟨nmp, typ, bp, hc0, _, hty0, _⟩
      have hcH := tzCtor_mono hPin0.1 hc0
      dsimp only [lkExprTag]; fsimp [wpU]; refine jnz_np (by decide) ?_
      refine wp_fwd_join_d fun Jc2 hJc2 => wp_join_state0 (α := Unit) (fun _ ml => m6 = ml)
        (fun _ _ _ hmEq => by
          subst hmEq; apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
          refine tz_ctor_get_ok_le hSt hcH (idx := 1#32) (by simp) hm6_w ?_
          exact hJc2 _ m6 (hJc1 _ m6 (hfin ty typ hty0
            (by simp [frNew, LkRcDfsFrame.expectChild, he]) (dfs_push_work_lt _ _ (by rw [he])))))
        fun Jb0 hJb0 => by sym => fsteps; tactic => exact hJb0 () m6 rfl
    | letE nm ty val b nd =>
      rw [he] at hcur0; rcases hcur0 with ⟨nmp, typ, vp, bp, hc0, _, hty0, _, _⟩
      have hcH := tzCtor_mono hPin0.1 hc0
      dsimp only [lkExprTag]; fsimp [wpU]; refine jnz_np (by decide) ?_
      refine wp_fwd_join_d fun Jc2 hJc2 => wp_join_state0 (α := Unit) (fun _ ml => m6 = ml)
        (fun _ _ _ hmEq => by
          subst hmEq; apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
          refine tz_ctor_get_ok_le hSt hcH (idx := 1#32) (by simp) hm6_w ?_
          exact hJc2 _ m6 (hJc1 _ m6 (hfin ty typ hty0
            (by simp [frNew, LkRcDfsFrame.expectChild, he]) (dfs_push_work_lt _ _ (by rw [he])))))
        fun Jb0 hJb0 => by sym => fsteps; tactic => exact hJb0 () m6 rfl
    | mdata md e' =>
      rw [he] at hcur0; rcases hcur0 with ⟨mdp, ep', hc0, _, he'0⟩
      have hcH := tzCtor_mono hPin0.1 hc0
      dsimp only [lkExprTag]; fsimp [wpU]; refine jnz_np (by decide) ?_
      refine wp_fwd_join_d fun Jc2 hJc2 =>
        wp_join_state0 (α := Unit) (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_fwd_join_d fun Jc3 hJc3 => ?_; fsimp [wpU]; refine jnz_p rfl ?_
        apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok_le hSt hcH (idx := 1#32) (by simp) hm6_w ?_
        exact hJc3 _ m6 (hJc2 _ m6 (hJc1 _ m6 (hfin e' ep' he'0
          (by simp [frNew, LkRcDfsFrame.expectChild, he]) (dfs_push_work_lt _ _ (by rw [he])))))
    | proj sn idx e' =>
      rw [he] at hcur0; rcases hcur0 with ⟨snp, ixp, ep', hc0, _, _, he'0⟩
      have hcH := tzCtor_mono hPin0.1 hc0
      dsimp only [lkExprTag]; fsimp [wpU]; refine jnz_np (by decide) ?_
      refine wp_fwd_join_d fun Jc2 hJc2 =>
        wp_join_state0 (α := Unit) (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
      sym => fsteps_nogrp; ftactic =>
        refine wp_fwd_join_d fun Jc3 hJc3 => ?_; fsimp [wpU]; refine jnz_np (by decide) ?_
        apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok_le hSt hcH (idx := 2#32) (by simp) hm6_w ?_
        exact hJc3 _ m6 (hJc2 _ m6 (hJc1 _ m6 (hfin e' ep' he'0
          (by simp [frNew, LkRcDfsFrame.expectChild, he]) (dfs_push_work_lt _ _ (by rw [he])))))
    | _ => rw [he] at hcomp; exact False.elim hcomp
  · intro Jr hJr; fsimp [wpU]; by_cases hfull : st.top = st.cap
    · refine jnz_p hfull ?_
      obtain ⟨hncap, huleF, hnsz, hnszNe⟩ := bv64_stk_realloc_d hcapPos hcapLe
      have hoomStep : ∀ m1, LkRcDfsLoopMem rt F1 st m1 → L { st with oom := 1#32 }.proj m1 :=
        fun m1 hm1 => hL { st with oom := 1#32 } m1
          (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]; simp)
          (dfs_inv_set_oom hinvFull hoom0 hhr0) hm1
      refine jnz_f huleF ?_
      by_cases hbig : (0x01000000#64 : BitVec 64).ult (st.cap <<< (1 : BitVec 64)) = true
      · exact jnz_t hbig (hoomStep m hm)
      · have hsm := Bool.eq_false_iff.mpr hbig
        have hncapLe : (st.cap <<< (1 : BitVec 64)).toNat ≤ 0x01000000 := by
          unfold BitVec.ult at hsm; simp at hsm; omega
        refine jnz_f hsm ?_
        obtain ⟨hstkSome, _⟩ := cacheBaseExtD_stk_some hstkCraw hbase
        have hbsLen : (bytes64 (dfsFramesWords st.frames.reverse) ++ st.tail).length =
            st.stkCap := by
          rw [List.length_append, bytes64_length, dfsFramesWords_len, List.length_reverse]; omega
        have hExtEq : st.ext = (st.ext.erase st.stk).insert st.stk st.stkCap := by
          funext q; by_cases hq : q = st.stk
          · subst hq; simp [AllocMap.insert, hstkSome]
          · simp [AllocMap.insert, AllocMap.erase, hq]
        apply wp_call_of_spec; apply env.hRealloc; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_realloc_buf hstk0 hnszNe (by omega) hbsLen (AllocMap.erase_self _ _)
          (by unfold LkRcDfsLoopMem at hm; rw [← hExtEq]; fperm hm) fun np m1 hresR => ?_
        rcases hresR with ⟨rfl, hm1⟩ |
          ⟨newCap, bs', hnp0, hnewLe, _, _, hnpFit, hnpNone, hbs'Len, hpre', hm1⟩
        · fsimp [wpU]
          exact jnz_p rfl (hoomStep m1
            (by unfold LkRcDfsLoopMem; dsimp only [F1]; rw [← hExtEq] at hm1; fperm hm1))
        · fsimp [wpU]; refine jnz_np hnp0 ?_
          obtain ⟨hnpCraw, hnpExt0, hcbPres', hbase'⟩ :=
            cacheBaseExtD_realloc_stk (newCap := newCap) hstkCraw hstkNone hcbWf hbase hnpNone
          have hwsLen : (dfsFramesWords st.frames.reverse).length = 5 * st.frames.length := by
            rw [dfsFramesWords_len, List.length_reverse]
          rw [bytes_u64_realloc_eq hpre' (by rw [hwsLen]; omega) (by
            rw [hwsLen]; change _ ≤ ((st.cap <<< (1 : BitVec 64)) * (40 : BitVec 64)).toNat
            rw [hnsz]; omega)] at hm1
          have hnewLe' : 40 * (2 * st.cap.toNat) ≤ newCap := by
            change ((st.cap <<< (1 : BitVec 64)) * (40 : BitVec 64)).toNat ≤ newCap at hnewLe
            rwa [hnsz] at hnewLe
          have hcbWf' : lkRepCacheWfOn st.cb ((st.ext.erase st.stk).insert np newCap) st.H f := by
            rcases hcbWf with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
            exact ⟨a1, a2, a3, a4, a5, a6, fun hne => let ⟨b1, b2, b3⟩ := a7 hne
              ⟨b1, b2, by rw [hcbPres' hne]; exact b3⟩, a8⟩
          rw [hoom0]
          exact hJr (st.cap <<< (1 : BitVec 64), np, (st.ext.erase st.stk).insert np newCap,
              newCap, bs'.drop (8 * (dfsFramesWords st.frames.reverse).length)) m1
            ⟨hnp0, hnpCraw, hnpExt0, hbase', hcbWf', by rw [hncap]; omega, by rw [hncap]; omega,
              hncapLe, by rw [hncap]; exact hnewLe', by omega, hnpFit,
              by rw [List.length_drop, hbs'Len, hwsLen]; omega, by fperm hm1⟩
    · refine jnz_np hfull ?_; rw [hoom0]
      exact hJr (st.cap, st.stk, st.ext, st.stkCap, st.tail) m
        ⟨hstk0, hstkCraw, hstkNone, hbase, hcbWf,
          by have : st.top.toNat ≠ st.cap.toNat := fun h => hfull (BitVec.eq_of_toNat_eq h); omega,
          hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, hm⟩

private abbrev postUpdGroupExprD (rt craw : BitVec 64) (fr : LkRcDfsFrame)
    (st : LkRcDfsSt craw) (wasShared : BitVec 32) (out : BitVec 64)
    (JaOut : Cont DfsAscTs) : E64d :=
  .group (sig := [[i64, i32]])
    (fun _ => .cons (fun p3 =>
      .jump JaOut (.var (st.top - (1 : BitVec 64)), .var st.cur, .var st.off,
        .var st.hasRes, .var p3.fst, .var p3.snd.fst, ())) .nil)
    fun Ju =>
      .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
              args := (.var out, .imm 0, ()) } fun pc =>
        .jnz (.var pc.fst) (.jump Ju.fst (.var st.res, .imm 1, ()))
          (.group (sig := [[]])
            (fun _ => .cons (fun _ => .jump Ju.fst (.var out, .var st.oom, ())) .nil)
            fun J2 =>
              .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                      args := (.var wasShared, .imm 0, ()) } fun pw =>
                .jnz (.var pw.fst)
                  (.let_ { sig := [i64], code := .trunc 64 32, args := (.var fr.foff, ()) }
                    fun pt =>
                      .call "lk_rep_cache_insert" (as := [i64, i64, i64, i32, i64])
                        (bs := [i64]) (.var rt, .var craw, .var fr.origp, .var pt.fst,
                          .var out, ()) fun _ => .jump J2.fst ())
                  (.jump J2.fst ()))

end SharedDfs

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 lkExprShiftLooseBVarsCoreLeSpec
#assert_std3 lkExprLiftLooseBVarsLeSpec
#assert_std3 LkInstArrLeSpec
#assert_std3 lkExprInstantiateFromLeSpec
#assert_std3 lkExprInstantiateCoreLeSpec
#assert_std3 lkExprInstantiateLeSpec
#assert_std3 lkExprInstantiateRevLeSpec
#assert_std3 lkExprInstantiate1LeSpec
#assert_std3 tz_expr_tag_ok_le
#assert_std3 tz_expr_bvr_ok_le
#assert_std3 tz_expr_unsh_ok_le
#assert_std3 tz_ctor_get_ok_le
#assert_std3 LkLeDfsLoopInv
#assert_std3 LkRcDfsLoopMem
#assert_std3 LkLeDfsBrkInv
#assert_std3 DfsContOkLe
#assert_std3 DfsDescContOkLe
#assert_std3 DfsAscContOkLe
#assert_std3 dfs_after_loop_le_wp
#assert_std3 dfs_inv_set_res_le
#assert_std3 dfs_inc_res_le_wp
#assert_std3 dfs_push_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore

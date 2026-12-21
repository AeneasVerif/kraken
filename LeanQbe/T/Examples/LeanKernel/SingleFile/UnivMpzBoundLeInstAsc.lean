/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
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
# Wave-E6 Inclusive-MPZ 5-Word DFS Engine Ascent (`SingleFile/UnivMpzBoundLeInstAsc`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) inclusive-MPZ
(`LkAlgHeapInvLe`) ascent module `dfs_ascent_le_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstAsc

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore hiding LkRcDfsLoopMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstCore
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeInstAsc leaked arch imports: {arch.toList}"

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


private def dfsAscentTailExprD (rt craw : BitVec 64) (B L Jc : Cont DfsLoopTs) (Ja1 : Cont DfsAscTs)
    (origp foff fst : BitVec 64) (tag : BitVec 32) (st : Tup Val DfsLoopTs) : E64d :=
  let tm1 := st.snd.snd.fst - (1 : BitVec 64)
  dfsAscentExprD rt craw B L Jc st |> kFD
  |> kLetD (ts := [i64]) (tm1, ()) |> kLetD (ts := [i64]) (tm1 * (5 : BitVec 64), ())
  |> kL0D |> kL0D |> kLoadD origp |> kL0D |> kL0D |> kL0D |> kLoadD foff
  |> kL0D |> kL0D |> kL0D |> kLoadD fst
  |> kCallD (bs := [i32]) (tag, ()) |> kGrpED (ts := DfsAscTs) (fun _ _ => True)
  |> kFD |> kGrpED Ja1 |> kGrpED (ts := []) (fun _ _ => True) |> kFD |> kFD

private abbrev wasSharedExprD (origp : BitVec 64) (Jws : Cont [i32]) : E64d :=
  .call "lk_is_likely_unshared" (as := [i64]) (bs := [i32]) (.var origp, ()) fun p =>
    .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
            args := (.var p.fst, .imm 0, ()) } fun p1 =>
      .jnz (.var p1.fst) (.jump Jws (.imm 1, ())) (.jump Jws (.imm 0, ()))


section SharedDfs

variable {Γ : Env} {rt craw : BitVec 64} {M M' K : Nat} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat}
  {ext0 : AllocMap} {crawCap : Nat} {e0 : LkExpr} {f : Nat → LkExpr → LkExpr}
  {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}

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


public section

private theorem dfs_post_upd_wp (env : LkRcDfsEnv Γ) {st : LkRcDfsSt craw} {fr : LkRcDfsFrame}
    {rest : List LkRcDfsFrame} {JaOut : Cont DfsAscTs} {H1 : LkHeapMap} {out : BitVec 64}
    {wasShared : BitVec 32} {m1 : Mem 64}
    (hFr0 : LkExtFramed ext0 F)
    (hinv : LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32) (hfrSt : lkExprFrameWork fr.orig fr.st = 1)
    (hfoff32 : (fr.foff.setWidth 32).toNat = fr.foff.toNat)
    (hPin01 : LkHeapPin H0 H1)
    (hlePop : LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
      R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q))) st.H H1)
    (hSt1 : LkAlgHeapInvLe M' H1 (if out = 0#64 then
        (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q)
      else rcAdd1 (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q) out))
    (houtOk : out ≠ 0#64 → LiveExprIn H1 out (f fr.foff.toNat fr.orig))
    (hm1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (dfsFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
      (region (craw + 408#64) (crawCap - 408) ⋆ F)) m1)
    (hJa : DfsAscContOkLe M' H0 R0 ext0 crawCap e0 f rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st JaOut) :
    wp Γ Q X (postUpdGroupExprD rt craw fr st wasShared out JaOut) m1 := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  rcases hinv with ⟨hPin0, hSt, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hcbKeys, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, _, hle2, hok⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0; rw [hfrEq] at hfrs hflen htotLen hle2
  rcases hfrs with ⟨hfrWf, _, hrestOk⟩
  simp only [List.length_cons] at hflen htotLen
  obtain ⟨htopSub, htlPop⟩ := dfs_pop_arith (fr := fr) hflen htotLen
  have hcb1 : lkRepCacheWfOn st.cb st.ext H1 f :=
    lkRepCacheWfOn_mono_pin (R := R0) hSt.1 hPin0 hPin01
      (hlePop.anti (heapReach_mono_root fun q hq => by
        unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hcbKeys hcbWf
  have hrest1 := dfsFramesOk_mono (Rbase := fun q => R0 q + lkRepSlotRc st.cb.slots q)
    (hlePop.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hrestOk
  have hmeasPop : ∀ (o' hr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
      (cb' : LkRepCacheBuf craw) (r' : BitVec 64) (e' : LkExpr) (off' : Nat), hr' = 1#32 →
      ({ st with
          top := st.top - 1#64, hasRes := hr', res := r', oom := o', H := H',
          ext := ext', cb := cb', frames := rest, tail := bytes64 fr.words ++ st.tail,
          topE := e', topOff := off' } : LkRcDfsSt craw).meas < st.meas := by
    intro o' hr' _ _ _ _ _ _ hhr'; dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr1, hfrEq, hhr']
    simp only [List.map_cons, lkExprStackWork, hfrSt,
      show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]; split <;> omega
  unfold postUpdGroupExprD; refine wp_fwd_join_d fun Ju hJu => ?_; fsimp [wpU]
  by_cases hout0 : out = 0#64
  · rw [ite_eq_left hout0] at hSt1
    have hRcO : (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q) =
        dfsTotalRc R0 st.cb rest 1#32 st.hasRes st.res := by
      funext q; unfold dfsTotalRc; rw [ite_eq_right (fun h => absurd h.1 (by decide))]; omega
    exact jnz_p hout0 (hJu _ m1 (hJa { st with
        top := st.top - 1#64, oom := 1#32, H := H1, frames := rest,
        tail := bytes64 fr.words ++ st.tail } m1
      (by simpa [hhr1] using hmeasPop 1#32 1#32 H1 st.ext st.cb st.res st.topE st.topOff rfl)
      ⟨hPin01, hRcO ▸ hSt1, hstk0, hstkCraw, hstkNone, hbase, hcb1, hcbKeys, htopSub.symm,
        by dsimp only; omega, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htlPop, Or.inr rfl,
        fun x hx => hle2 x (List.mem_cons_of_mem _ hx), fun h => by cases h⟩ hm1 rfl rfl))
  · refine jnz_np hout0 ?_; rw [ite_eq_right hout0] at hSt1
    have houtR := houtOk hout0
    let Rbase1 : BitVec 64 → Nat := fun q => R0 q + dfsStackRc rest q + rcUnit out q
    have hRc1Eq : rcAdd1 (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q) out =
        (fun q => Rbase1 q + lkRepSlotRc st.cb.slots q) := by
      funext q; dsimp only [Rbase1]; simp only [rcAdd1, rcUnit]; omega
    refine wp_join_state0 (α := LkHeapMap × AllocMap × LkRepCacheBuf craw)
      (fun a m2 => let (H2, ext2, cb2) := a
        LkHeapPin H1 H2 ∧ cacheBaseExtD craw cb2 ext2 = cacheBaseExtD craw st.cb st.ext ∧
        lkRepCacheWfOn cb2 ext2 H2 f ∧
        (∀ ent ∈ cb2.slots, ent.key ≠ 0#64 → ∃ e, LiveExprIn H0 ent.key e) ∧
        LkAlgHeapInvLe M' H2 (fun q => Rbase1 q + lkRepSlotRc cb2.slots q) ∧
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ cb2.mem ⋆
          bytes st.stk (bytes64 (dfsFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
          F1) m2) ?_ ?_
    · rintro _ ⟨H2, ext2, cb2⟩ m2 ⟨hPin12, hbase2, hcb2, hcbK2, hSt2, hm2⟩
      refine hJu _ m2 ?_; dsimp only [wp, vals, Arg.val]; rw [hhr1]
      have hRc2 : (fun q => Rbase1 q + lkRepSlotRc cb2.slots q) =
          dfsTotalRc R0 cb2 rest st.oom 1#32 out := by
        funext q; unfold dfsTotalRc; dsimp only [Rbase1]; rw [hoom0, ite_eq_left ⟨rfl, rfl⟩]; omega
      exact hJa { st with
          top := st.top - 1#64, hasRes := 1#32, res := out, H := H2, ext := ext2, cb := cb2,
          frames := rest, tail := bytes64 fr.words ++ st.tail,
          topE := fr.orig, topOff := fr.foff.toNat } m2
        (hmeasPop st.oom 1#32 H2 ext2 cb2 out fr.orig fr.foff.toNat rfl)
        ⟨lkHeapPin_trans hPin01 hPin12, hRc2 ▸ hSt2, hstk0, hstkCraw, hstkNone, hbase2.trans hbase,
          hcb2, hcbK2, htopSub.symm, by dsimp only; omega, hcapPos, hcapLe, hstkCapLe, hstkCapLt,
          hstkFit, htlPop, Or.inl hoom0, fun x hx => hle2 x (List.mem_cons_of_mem _ hx),
          fun _ => ⟨Or.inr rfl,
            dfsFramesOk_mono (Rbase := fun _ => 0) (hPin12.1.to_on.anti fun _ _ => trivial) hrest1,
            (fun h => by cases h), fun _ => liveExprIn_mono hPin12.1 houtR⟩⟩ hm2 rfl rfl
    · intro _ hJ2; fsimp [wpU]; by_cases hws0 : wasShared = 0#32
      · exact ⟨fun h => absurd hws0 h, fun _ =>
          hJ2 (H1, st.ext, st.cb) m1 ⟨lkHeapPin_refl H1, rfl, hcb1, hcbKeys, hRc1Eq ▸ hSt1, hm1⟩⟩
      · refine ⟨fun _ => ?_, fun h => absurd h hws0⟩
        have hcExt : st.ext craw ≠ none := by
          rw [cacheBaseExtD_craw_some hstkCraw hbase]; simp
        have hbsLen : (bytes64 (dfsFramesWords rest.reverse) ++
            (bytes64 fr.words ++ st.tail)).length = st.stkCap := by
          rw [List.length_append, bytes64_length, dfsFramesWords_len, List.length_reverse]; omega
        have hfrOrig1 := liveExprIn_mono hPin01.1 hfrWf.1
        apply wp_call_of_spec; apply env.hRepIns; dsimp only [vals, Arg.val]
        refine lkRepCacheBuf_le_insert
          (F := bytes st.stk (bytes64 (dfsFramesWords rest.reverse) ++
            (bytes64 fr.words ++ st.tail)) ⋆ F1) hcExt
          (fun hne p c hp m2 hm2 => lkExtFramed_dfs_erase_cb hFr0 (by omega) hbsLen hstkCraw hne
            hbase p c hp m2 (by dsimp only [F1] at hm2; fperm hm2))
          (hRc1Eq ▸ hSt1) hcb1 hfrOrig1 (hfoff32.symm ▸ houtR) (by fperm hm1)
          fun _ H2 ext2 cb2 m2 hPin12 hExt2 hcb2 hK2 hSt2 hm2 =>
            hJ2 (H2, ext2, cb2) m2 ⟨hPin12, cacheBaseExtD_ins_pres hExt2, hcb2,
              fun ent hE hk => (hK2 ent hE hk).elim
                (fun ⟨e', hm', hk'⟩ => hk' ▸ hcbKeys e' hm' (hk' ▸ hk))
                (fun he => he ▸ ⟨fr.orig, hfrWf.1⟩), hSt2, by fperm hm2⟩

private theorem dfs_adv_finish {st : LkRcDfsSt craw} {fr : LkRcDfsFrame} (fr2 : LkRcDfsFrame)
    {rest : List LkRcDfsFrame} {ch : LkExpr} {chp off' : BitVec 64} {m1 : Mem 64}
    {J : Cont DfsAscTs} {F1 : Mem 64 → Prop}
    (hinv : LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (horigEq : fr2.orig = fr.orig) (horigpEq : fr2.origp = fr.origp) (hfoffEq : fr2.foff = fr.foff)
    (hfrLe2 : fr2.st ≤ 2) (hRcEq : fr2.rc = fun q => fr.rc q + rcUnit st.res q)
    (hfrStWf : fr2.StWf st.H f) (hexp2 : fr2.expectChild = (ch, off'.toNat))
    (hch0 : LiveExprIn H0 chp ch)
    (hwk : lkExprFrameWork fr2.orig fr2.st + lkExprDfsWork ch < lkExprFrameWork fr.orig fr.st)
    (hm1 : (bytes st.stk (bytes64 (dfsFramesWords (fr2 :: rest).reverse) ++ st.tail) ⋆
      (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆ F1)) m1)
    (hJ : DfsAscContOkLe M' H0 R0 ext0 crawCap e0 f rt F1 st J) :
    J (st.top, chp, off', 0#32, 0#64, st.oom, ()) m1 := by
  rcases hinv with ⟨hPin0, hSt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    _, hle2, hok⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0; rw [hfrEq] at hfrs h7 h14 hle2
  have hRcAdv : dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res =
      dfsTotalRc R0 st.cb (fr2 :: rest) st.oom 0#32 0#64 := by
    funext q; unfold dfsTotalRc; rw [hfrEq, hoom0, hhr1, ite_eq_left ⟨rfl, rfl⟩,
      ite_eq_right (fun h => absurd h.2 (by decide))]
    simp only [dfsStackRc, hRcEq]; omega
  let stN : LkRcDfsSt craw :=
    { st with cur := chp, off := off', hasRes := 0#32, res := 0#64, frames := fr2 :: rest,
              topE := ch, topOff := off'.toNat }
  exact hJ stN m1 (by
    simp only [stN, LkRcDfsSt.meas, hoom0, hhr1, hfrEq, List.map_cons, lkExprStackWork,
      show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]; omega)
    ⟨hPin0, hRcAdv ▸ hSt, h1, h2, h3, h4, h5, h6, by simpa [stN] using h7, h8, h9, h10, h11, h12,
      h13, by simpa [stN] using h14, Or.inl hoom0,
      fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hfrLe2)
        (fun h => hle2 x (List.mem_cons_of_mem _ h)),
      fun _ => ⟨Or.inl rfl, ⟨⟨horigEq.symm ▸ horigpEq.symm ▸ hfrs.1.1, hfrStWf⟩, hexp2,
          horigEq ▸ hfoffEq ▸ hfrs.2.2⟩,
        fun _ => ⟨hch0, rfl⟩, fun h => by cases h⟩⟩
    (by unfold LkRcDfsLoopMem; fperm hm1) rfl rfl

private theorem dfs_ascent_bin_upd_wp (env : LkRcDfsEnv Γ) {st : LkRcDfsSt craw}
    {fr : LkRcDfsFrame} {rest : List LkRcDfsFrame} {JaOut : Cont DfsAscTs} {m : Mem 64}
    {selBody : Tup Cont [[i64]] → E64d}
    (hFr0 : LkExtFramed ext0 F)
    (hinv : LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32) (hfrSt : lkExprFrameWork fr.orig fr.st = 1)
    (hfoff32 : (fr.foff.setWidth 32).toNat = fr.foff.toNat)
    (horigR : LiveExprIn st.H fr.origp fr.orig)
    (hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (dfsFramesWords (fr :: rest).reverse) ++ st.tail) ⋆
      (region (craw + 408#64) (crawCap - 408) ⋆ F))) m)
    (hsel : ∀ (Jo : Cont [i64]),
      (∀ (out : BitVec 64) (H1 : LkHeapMap) (m1 : Mem 64),
        LkHeapPin H0 H1 →
        LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
          R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q))) st.H H1 →
        LkAlgHeapInvLe M' H1 (if out = 0#64 then
            (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q)
          else rcAdd1 (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q) out) →
        (out ≠ 0#64 → LiveExprIn H1 out (f fr.foff.toNat fr.orig)) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
          bytes st.stk (bytes64 (dfsFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
          (region (craw + 408#64) (crawCap - 408) ⋆ F)) m1 → Jo (out, ()) m1) →
      wp Γ Q X (selBody (Jo, ())) m)
    (hJa : DfsAscContOkLe M' H0 R0 ext0 crawCap e0 f rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st JaOut) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons (fun p1 =>
      .group (sig := [[i64]])
        (fun _ => .cons (fun p2 => postUpdGroupExprD rt craw fr st p1.fst p2.fst JaOut) .nil)
        selBody) .nil) fun Jws => wasSharedExprD fr.origp Jws.fst) m := by
  refine dfs_was_shared_wp env hinv.2.1 horigR hm_w fun _ => ?_
  exact wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap) Prod.fst
    (fun p m1 => LkHeapPin H0 p.2 ∧
      LkHeapLeOn (HeapReach st.H (rcSupp (fun q =>
        R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q))) st.H p.2 ∧
      LkAlgHeapInvLe M' p.2 (if p.1 = 0#64 then
          (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q)
        else rcAdd1 (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q) p.1) ∧
      (p.1 ≠ 0#64 → LiveExprIn p.2 p.1 (f fr.foff.toNat fr.orig)) ∧
      (LkTwoZoneExtInv rt p.2 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
        bytes st.stk (bytes64 (dfsFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
        (region (craw + 408#64) (crawCap - 408) ⋆ F)) m1)
    (fun _ ⟨out, H1⟩ m1 ⟨hPin01, hle1, hSt1, hout, hm1⟩ =>
      dfs_post_upd_wp env (fr := fr) (rest := rest)
        hFr0 hinv hfrEq hoom0 hhr1 hfrSt hfoff32 hPin01 hle1 hSt1 hout hm1 hJa)
    fun Jo hJo => hsel Jo fun out H1 m1 hPin01 hle1 hSt1 hout hm1 =>
      hJo (out, H1) m1 ⟨hPin01, hle1, hSt1, hout, hm1⟩

private theorem dfs_ascent_prep {st : LkRcDfsSt craw} {fr : LkRcDfsFrame}
    {rest : List LkRcDfsFrame} {m : Mem 64}
    (hFr0 : LkExtFramed ext0 F)
    (hinv : LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hm : LkRcDfsLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m) :
    let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
    st.top ≠ 0#64 ∧ 40 * (rest.length + 1) + st.tail.length < 2 ^ 64 ∧
    fr.Wf H0 st.H f ∧ fr.expectChild = (st.topE, st.topOff) ∧
    LkRcDfsFramesOk H0 st.H f e0 rest fr.orig fr.foff.toNat ∧
    LiveExprIn st.H st.res (f st.topOff st.topE) ∧
    (fr.foff.setWidth 32).toNat = fr.foff.toNat ∧
    (fr.foff + (1 : BitVec 64)).toNat = fr.foff.toNat + 1 ∧
    (∀ j < 5, st.stk + (((st.top - 1#64) * (5 : BitVec 64) + BitVec.ofNat 64 j) *
      (8 : BitVec 64)) = st.stk + BitVec.ofNat 64 (8 * (5 * rest.length + j))) ∧
    (bytes st.stk (bytes64 (dfsFramesWords (fr :: rest).reverse) ++ st.tail) ⋆
      (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆ F1)) m ∧
    (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (dfsFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F1)) m ∧
    (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (dfsFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
      F1)) m ∧
    LkExtFramed st.ext (st.cb.mem ⋆
      bytes st.stk (bytes64 (dfsFramesWords rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
      F1) ∧
    LiveExprIn st.H fr.origp fr.orig := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  rcases hinv with ⟨hPin0, _, _, hstkCraw, _, hbase, hcbWf, _, hflen, _, hcapPos, hcapLe,
    hstkCapLe, hstkCapLt, _, htotLen, _, _, hok⟩
  obtain ⟨_, hfrs, _, hhr1Ok⟩ := hok hoom0
  unfold LkRcDfsLoopMem at hm
  rw [hfrEq] at hflen htotLen hfrs hm; simp only [List.length_cons] at hflen htotLen
  rcases hfrs with ⟨hfrWf, hexp, hrestOk⟩
  obtain ⟨htopSub, htlPop⟩ := dfs_pop_arith (fr := fr) hflen htotLen
  have hfoffLe := dfsFramesOk_off_le hrestOk
  have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (dfsFramesWords (fr :: rest).reverse) ++ st.tail) ⋆ F1)) m := by
    fperm hm
  have hbsPopLen : (bytes64 (dfsFramesWords rest.reverse) ++
      (bytes64 fr.words ++ st.tail)).length = st.stkCap := by
    rw [List.length_append, bytes64_length, dfsFramesWords_len, List.length_reverse]; omega
  refine ⟨fun h => by have := congrArg BitVec.toNat h; change st.top.toNat = 0 at this; omega,
    by omega, hfrWf, hexp, hrestOk, hhr1Ok hhr1, bv64_sw32_d (by omega),
    by rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)],
    fun j _ => by have h := bv64_word_off_d st.stk (st.top - 1#64) j; rwa [htopSub] at h,
    by fperm hm, hm_w, by rw [← bytes64_dfs_pop]; exact hm_w,
    fun p c hp m1 hm1 => lkExtFramed_dfs_full hFr0 (by omega) hbsPopLen hstkCraw hbase hcbWf p c
      hp m1 (by fperm hm1),
    liveExprIn_mono hPin0.1 hfrWf.1⟩

private theorem dfs_ascent_tail_wp (env : LkRcDfsEnv Γ) {B L Jc : Cont DfsLoopTs}
    {Ja1 : Cont DfsAscTs} {st : LkRcDfsSt craw} {fr : LkRcDfsFrame} {rest : List LkRcDfsFrame}
    {m : Mem 64} (hPinBase : LkPinBase H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hMdBound : lkExprMaxSubMDataDepth e0 + K ≤ M')
    (hMd : ∀ off u, lkMDataDepth (f off u) ≤ lkMDataDepth u + K)
    (hCtors : ∀ off,
      (∀ fn a, f off (.app fn a) = .app (f off fn) (f off a)) ∧
      (∀ nm t b bi, f off (.lam nm t b bi) = .lam nm (f off t) (f (off + 1) b) bi) ∧
      (∀ nm t b bi, f off (.forallE nm t b bi) = .forallE nm (f off t) (f (off + 1) b) bi) ∧
      (∀ nm t v b nd, f off (.letE nm t v b nd) = .letE nm (f off t) (f off v) (f (off + 1) b) nd) ∧
      (∀ md e', f off (.mdata md e') = .mdata md (f off e')) ∧
      (∀ sn i e', f off (.proj sn i e') = .proj sn i (f off e')))
    (hinv : LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (htailC : match fr.orig with | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True | _ => False)
    (hm : LkRcDfsLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hJa1 : DfsAscContOkLe M' H0 R0 ext0 crawCap e0 f rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Ja1) :
    wp Γ Q X (dfsAscentTailExprD rt craw B L Jc Ja1 fr.origp fr.foff
      (BitVec.ofNat 64 fr.st) (lkExprTag fr.orig) st.proj) m := by
  obtain ⟨_, hfitL, hfrWf, hexp, hrestOk, hresReal, hfoff32, hfoff1, haddrJ,
    hm_stk, hm_w, hm_pop, hFrPop, horigH⟩ :=
    dfs_ascent_prep hFr0 hinv hfrEq hoom0 hhr1 hm
  dsimp only [dfsAscentTailExprD, dfsAscentExprD, shiftLoopRootD, kFD, kL0D, kLetD, kLoadD, kCallD,
    kJnzTD, kJnzED, kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body, Blocks.get,
    LkRcDfsSt.proj]
  refine wp_fwd_join_d fun Ja2 hJa2 => ?_
  rcases fr with ⟨orig, origp, foff, fst, s3, s4⟩; rcases hfrWf with ⟨horig0, hstWf⟩
  dsimp only [LkRcDfsFrame.expectChild] at hexp; cases he : orig with
  | letE nm ty val b nd =>
    rw [he] at hexp horig0 horigH hstWf; dsimp only [lkExprTag]
    fsimp [wpU]; refine jnz_p rfl (wp_fwd_join_d fun Ja3 hJa3 => ?_); fsimp [wpU]
    rcases hstWf with rfl | ⟨rfl, hs3R⟩ | ⟨rfl, hs3R, hs4R⟩
    · simp only [↓reduceIte, Prod.mk.injEq] at hexp; rw [← hexp.1, ← hexp.2] at hresReal
      refine jnz_p rfl ?_; let fr2 : LkRcDfsFrame := ⟨orig, origp, foff, 1, st.res, s4⟩
      refine dfs5_adv2 (fr := ⟨orig, origp, foff, 0, s3, s4⟩)
        (fr1 := ⟨orig, origp, foff, 1, s3, s4⟩) (fr2 := fr2) 3 (by decide)
        rfl rfl hfitL hm_stk haddrJ fun m1 hm1 => ?_
      rcases horig0 with ⟨nmp, typ, vp, bp, hc0, _, _, hval0, _⟩
      have hcH := tzCtor_mono hinv.1.1 hc0
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok_le hinv.2.1 hcH (idx := 2#32) (by simp) (by fperm hm1) ?_
      exact dfs_adv_finish fr2 hinv hfrEq hoom0 hhr1 rfl rfl rfl (by dsimp only [fr2]; decide)
        (by funext q; simp [LkRcDfsFrame.rc, fr2])
        (by simp only [fr2, he]; exact Or.inr (Or.inl ⟨rfl, hresReal⟩))
        (by simp [fr2, LkRcDfsFrame.expectChild, he]) hval0
        (by simp [fr2, he, lkExprFrameWork]; omega) hm1
        fun st' m' hmt hi' hm' hc hs => hJa3 _ m' (hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs))
    · simp only [Nat.one_ne_zero, ↓reduceIte, Prod.mk.injEq] at hexp
      rw [← hexp.1, ← hexp.2] at hresReal
      refine jnz_np (by decide) (wp_fwd_join_d fun Ja4 hJa4 => ?_); fsimp [wpU]
      refine jnz_p rfl ?_; let fr2 : LkRcDfsFrame := ⟨orig, origp, foff, 2, s3, st.res⟩
      refine dfs5_adv2 (fr := ⟨orig, origp, foff, 1, s3, s4⟩)
        (fr1 := ⟨orig, origp, foff, 2, s3, s4⟩) (fr2 := fr2) 4 (by decide)
        rfl rfl hfitL hm_stk haddrJ fun m1 hm1 => ?_
      rcases horig0 with ⟨nmp, typ, vp, bp, hc0, _, _, _, hb0⟩
      have hcH := tzCtor_mono hinv.1.1 hc0
      apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
      refine tz_ctor_get_ok_le hinv.2.1 hcH (idx := 3#32) (by simp) (by fperm hm1) ?_; fsimp [wpU]
      exact dfs_adv_finish fr2 hinv hfrEq hoom0 hhr1 rfl rfl rfl (by dsimp only [fr2]; decide)
        (by funext q; simp [LkRcDfsFrame.rc, fr2])
        (by simp only [fr2, he]; exact Or.inr (Or.inr ⟨rfl, hs3R, hresReal⟩))
        (by dsimp only [fr2, LkRcDfsFrame.expectChild, lift2] at hfoff1 ⊢; rw [he]
            simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
            exact congrArg (Prod.mk b) hfoff1.symm) hb0
        (by simp [fr2, he, lkExprFrameWork]) hm1
        fun st' m' hmt hi' hm' hc hs =>
          hJa4 _ m' (hJa3 _ m' (hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs)))
    · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
        ↓reduceIte, Prod.mk.injEq] at hexp; rw [← hexp.1, ← hexp.2] at hresReal
      refine jnz_np (by decide) (wp_fwd_join_d fun Ja4 hJa4 => ?_); fsimp [wpU]
      refine jnz_np (by decide) ?_
      refine dfs5_load 3 s3 (by decide) rfl hfitL hm_stk (haddrJ 3 (by decide)) ?_
      refine dfs5_load 4 s4 (by decide) rfl hfitL hm_stk (haddrJ 4 (by decide)) ?_
      refine dfs_was_shared_wp env hinv.2.1 horigH hm_w fun _ => ?_
      have hRcL : dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res =
          rcAdd1 (rcAdd1 (rcAdd1 (fun q => R0 q + lkRepSlotRc st.cb.slots q +
            dfsStackRc rest q) s3) s4) st.res := by
        funext q; unfold dfsTotalRc; rw [hfrEq, hoom0, hhr1, ite_eq_left ⟨rfl, rfl⟩]
        simp only [dfsStackRc, LkRcDfsFrame.rc, show 1 ≤ 2 by decide, show 2 ≤ 2 by decide,
          ↓reduceIte, rcAdd1, rcUnit]; omega
      apply wp_call_of_spec; apply env.hUpdLet; dsimp only [vals, Arg.val]
      refine lkAlgLe_expr_update_let hFrPop hPinBase hinv.1 (fun q => by omega)
        (hRcL ▸ hinv.2.1) horig0 hs3R hs4R hresReal
        hm_pop fun out H1 m1 hPin01 hle1 hSt1 hm1 hout => ?_
      exact dfs_post_upd_wp env (fr := ⟨orig, origp, foff, 2, s3, s4⟩)
        (rest := rest) hFr0 hinv hfrEq hoom0 hhr1 (by rw [he]; rfl) hfoff32 hPin01 hle1 hSt1
        (fun h => by dsimp only; rw [he, (hCtors foff.toNat).2.2.2.1 nm ty val b nd]; exact hout h)
        (by fperm hm1) fun st' m' hmt hi' hm' hc hs =>
          hJa4 _ m' (hJa3 _ m' (hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs)))
  | mdata md e' | proj sn idx e' =>
    rw [he] at hexp horig0 horigH hstWf; subst hstWf; simp only [Prod.mk.injEq] at hexp
    rw [← hexp.1, ← hexp.2] at hresReal; dsimp only [lkExprTag]; fsimp [wpU]
    have hRc1 : dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res =
        rcAdd1 (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q) st.res := by
      funext q; unfold dfsTotalRc; rw [hfrEq, hoom0, hhr1, ite_eq_left ⟨rfl, rfl⟩]
      simp only [dfsStackRc, LkRcDfsFrame.rc, show ¬(1 ≤ 0) by decide, show ¬(2 ≤ 0) by decide,
        ↓reduceIte, rcAdd1, rcUnit]; omega
    refine jnz_np (by decide) (dfs_ascent_bin_upd_wp env
      (fr := ⟨orig, origp, foff, 0, s3, s4⟩) (rest := rest) (JaOut := Ja2) hFr0 hinv
      hfrEq hoom0 hhr1 (by rw [he]; rfl) hfoff32 (by rw [he]; exact horigH) hm_w (fun Jo hJo => by
        fsimp [wpU]; first
        | (refine jnz_p rfl ?_; apply wp_call_of_spec; apply env.hUpdMd
           dsimp only [vals, Arg.val]
           have hMdOrig : lkMDataDepth (.mdata md e') ≤ lkExprMaxSubMDataDepth e0 :=
             Nat.le_trans (lkMDataDepth_le_maxSub (.mdata md e'))
               (by have := dfsFramesOk_maxSubMd_le hrestOk; rwa [he] at this)
           have hMdCh : lkMDataDepth (f foff.toNat e') + 1 ≤ M' := by
             have h1 := hMd foff.toNat e'; simp only [lkMDataDepth] at hMdOrig; omega
           refine lkAlgLe_expr_update_mdata hFrPop hPinBase hinv.1 (fun q => by omega)
             (hRc1 ▸ hinv.2.1) horig0 hresReal hMdCh
             hm_pop fun out H1 m1 hPin01 hle1 hSt1 hm1 hout =>
               hJo out H1 m1 hPin01 hle1 hSt1
                 (fun h => by
                   dsimp only; rw [he, (hCtors foff.toNat).2.2.2.2.1 md e']; exact hout h)
                 (by fperm hm1))
        | (refine jnz_np (by decide) ?_; apply wp_call_of_spec; apply env.hUpdProj
           dsimp only [vals, Arg.val]
           refine lkAlgLe_expr_update_proj hFrPop hPinBase hinv.1 (fun q => by omega)
             (hRc1 ▸ hinv.2.1) horig0 hresReal hm_pop
             fun out H1 m1 hPin01 hle1 hSt1 hm1 hout =>
               hJo out H1 m1 hPin01 hle1 hSt1
                 (fun h => by
                   dsimp only; rw [he, (hCtors foff.toNat).2.2.2.2.2 sn idx e']; exact hout h)
                 (by fperm hm1)))
      fun st' m' hmt hi' hm' hc hs => hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs))
  | _ => rw [he] at htailC; exact False.elim htailC

theorem dfs_ascent_le_wp (env : LkRcDfsEnv Γ) {B L Jc : Cont DfsLoopTs}
    {st : LkRcDfsSt craw} {m : Mem 64}
    (hPinBase : LkPinBase H0 R0) (hFr0 : LkExtFramed ext0 F)
    (hMdBound : lkExprMaxSubMDataDepth e0 + K ≤ M')
    (hMd : ∀ off u, lkMDataDepth (f off u) ≤ lkMDataDepth u + K)
    (hCtors : ∀ off,
      (∀ fn a, f off (.app fn a) = .app (f off fn) (f off a)) ∧
      (∀ nm t b bi, f off (.lam nm t b bi) = .lam nm (f off t) (f (off + 1) b) bi) ∧
      (∀ nm t b bi, f off (.forallE nm t b bi) = .forallE nm (f off t) (f (off + 1) b) bi) ∧
      (∀ nm t v b nd, f off (.letE nm t v b nd) = .letE nm (f off t) (f off v) (f (off + 1) b) nd) ∧
      (∀ md e', f off (.mdata md e') = .mdata md (f off e')) ∧
      (∀ sn i e', f off (.proj sn i e') = .proj sn i (f off e')))
    (hinv : LkLeDfsLoopInv M' H0 R0 ext0 crawCap e0 f st)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hm : LkRcDfsLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hB : ∀ (bst : LkRcDfsSt craw) m', LkLeDfsBrkInv M' H0 R0 ext0 crawCap e0 f bst →
      LkRcDfsLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) bst m' → B bst.proj m')
    (hJc : DfsContOkLe M' H0 R0 ext0 crawCap e0 f rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Jc) :
    wp Γ Q X (dfsAscentExprD rt craw B L Jc st.proj) m := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  dsimp only [dfsAscentExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED, kGrpB0D, kGrpED,
    lk_expr_shift_loose_bvars_core_body, Blocks.get, LkRcDfsSt.proj]
  apply FC.Head.head_wp_cmp_eq rfl rfl; cases hfrEq : st.frames with
  | nil =>
    have hflen := hinv.2.2.2.2.2.2.2.2.1; rw [hfrEq] at hflen
    obtain ⟨_, hfrs, _, hhr1Ok⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0
    rw [hfrEq] at hfrs; rcases hfrs with ⟨htopE0, htopOff0⟩
    have htop0 : st.top = 0#64 := BitVec.eq_of_toNat_eq (by
      simp only [List.length_nil] at hflen; rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
    exact jnz_t (beq_iff_eq.mpr htop0)
      (hB st m ⟨hinv, fun _ => ⟨hfrEq, hhr1, by simpa [htopE0, htopOff0] using hhr1Ok hhr1⟩⟩ hm)
  | cons fr rest =>
    obtain ⟨htopNe0, hfitL, hfrWf, hexp, _, hresReal, hfoff32, hfoff1, haddrJ,
      hm_stk, hm_w, hm_pop, hFrPop, horigH⟩ :=
      dfs_ascent_prep hFr0 hinv hfrEq hoom0 hhr1 hm
    refine jnz_f (beq_false_of_ne htopNe0) ?_; fsimp [wpU]
    refine dfs5_load 0 fr.origp (by decide) rfl hfitL hm_stk
      (by simpa using haddrJ 0 (by decide)) ?_
    refine dfs5_load 1 fr.foff (by decide) rfl hfitL hm_stk (haddrJ 1 (by decide)) ?_
    refine dfs5_load 2 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL hm_stk
      (haddrJ 2 (by decide)) ?_
    apply wp_call_of_spec; apply env.hTag; dsimp only [vals, Arg.val]
    refine tz_expr_tag_ok_le hinv.2.1 horigH hm_w (wp_fwd_join_d fun Ja hJa => ?_)
    have hJa' : DfsAscContOkLe M' H0 R0 ext0 crawCap e0 f rt F1 st Ja :=
      fun st' m' hmt hi' hm' hc hs => hJa _ m' (by
        dsimp only [wp, vals, Arg.val]; rw [← hc, ← hs]; exact hJc st' m' hmt hi' hm')
    have hbranch : (∃ fn arg, fr.orig = .app fn arg) ∨
        (∃ nm ty b bi, fr.orig = .lam nm ty b bi ∨ fr.orig = .forallE nm ty b bi) ∨
        (lkExprTag fr.orig ≠ 5#32 ∧ lkExprTag fr.orig ≠ 6#32 ∧ lkExprTag fr.orig ≠ 7#32 ∧
          match fr.orig with
          | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True | _ => False) := by
      have hwf := hfrWf.2; unfold LkRcDfsFrame.StWf at hwf; cases he : fr.orig with
      | app _ _ => exact Or.inl ⟨_, _, rfl⟩
      | lam _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, Or.inl rfl⟩)
      | forallE _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, Or.inr rfl⟩)
      | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
        exact Or.inr (Or.inr ⟨by dsimp [lkExprTag]; decide, by dsimp [lkExprTag]; decide,
          by dsimp [lkExprTag]; decide, trivial⟩)
      | _ => rw [he] at hwf; exact False.elim hwf
    rcases hbranch with ⟨fn, arg, he⟩ | ⟨nm, ty, b, bi, hlf⟩ | ⟨hne5, hne6, hne7, htailC⟩
    · rcases fr with ⟨orig, origp, foff, fst, s3, s4⟩; rcases hfrWf with ⟨horig0, hstWf⟩
      dsimp only [LkRcDfsFrame.expectChild] at hexp he; rw [he] at hexp horig0 horigH hstWf
      rw [show lkExprTag orig = 5#32 from by rw [he]; rfl]
      fsimp [wpU]; refine jnz_p rfl (wp_fwd_join_d fun Ja1 hJa1 => ?_); fsimp [wpU]
      rcases hstWf with rfl | ⟨rfl, hs3R⟩
      · simp only [↓reduceIte, Prod.mk.injEq] at hexp; rw [← hexp.1, ← hexp.2] at hresReal
        refine jnz_p rfl ?_; let fr2 : LkRcDfsFrame := ⟨orig, origp, foff, 1, st.res, s4⟩
        refine dfs5_adv2 (fr := ⟨orig, origp, foff, 0, s3, s4⟩)
          (fr1 := ⟨orig, origp, foff, 1, s3, s4⟩) (fr2 := fr2) 3 (by decide) rfl rfl
          hfitL hm_stk haddrJ fun m1 hm1 => ?_
        rcases horig0 with ⟨fnp, argp, hc0, _, harg0⟩
        have hcH := tzCtor_mono hinv.1.1 hc0
        apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
        refine tz_ctor_get_ok_le hinv.2.1 hcH (idx := 1#32) (by simp) (by fperm hm1) ?_
        exact dfs_adv_finish fr2 hinv hfrEq hoom0 hhr1 rfl rfl rfl (by dsimp only [fr2]; decide)
          (by funext q; simp [LkRcDfsFrame.rc, fr2])
          (by simp only [fr2, he]; exact Or.inr ⟨rfl, hresReal⟩)
          (by simp [fr2, LkRcDfsFrame.expectChild, he]) harg0
          (by simp [fr2, he, lkExprFrameWork]) hm1
          fun st' m' hmt hi' hm' hc hs => hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)
      · simp only [Nat.one_ne_zero, ↓reduceIte, Prod.mk.injEq] at hexp
        rw [← hexp.1, ← hexp.2] at hresReal; refine jnz_np (by decide) ?_
        refine dfs5_load 3 s3 (by decide) rfl hfitL hm_stk (haddrJ 3 (by decide)) ?_
        refine dfs_was_shared_wp env hinv.2.1 horigH hm_w fun _ => ?_
        have hRcApp : dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res =
            rcAdd1 (rcAdd1 (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q) s3)
              st.res := by
          funext q; unfold dfsTotalRc; rw [hfrEq, hoom0, hhr1, ite_eq_left ⟨rfl, rfl⟩]
          simp only [dfsStackRc, LkRcDfsFrame.rc, show 1 ≤ 1 by decide, show ¬(2 ≤ 1) by decide,
            ↓reduceIte, rcAdd1, rcUnit]; omega
        apply wp_call_of_spec; apply env.hUpdApp; dsimp only [vals, Arg.val]
        refine lkAlgLe_expr_update_app hFrPop hPinBase hinv.1 (fun q => by omega)
          (hRcApp ▸ hinv.2.1) horig0 hs3R hresReal
          hm_pop fun out H1 m1 hPin01 hle1 hSt1 hm1 hout => ?_
        exact dfs_post_upd_wp env (fr := ⟨orig, origp, foff, 1, s3, s4⟩) (rest := rest)
          hFr0 hinv hfrEq hoom0 hhr1 (by rw [he]; rfl) hfoff32 hPin01 hle1 hSt1
          (fun h => by dsimp only; rw [he, (hCtors foff.toNat).1 fn arg]; exact hout h)
          (by fperm hm1)
          fun st' m' hmt hi' hm' hc hs => hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)
    · rcases fr with ⟨orig, origp, foff, fst, s3, s4⟩; rcases hfrWf with ⟨horig0, hstWf⟩
      dsimp only [LkRcDfsFrame.expectChild] at hexp hlf
      rcases hlf with he | he <;>
        (rw [he] at hexp horig0 horigH hstWf
         rw [show lkExprTag orig = _ from by rw [he]]; dsimp only [lkExprTag]
         fsimp [wpU]; refine jnz_np (by decide) (wp_fwd_join_d fun Ja1 hJa1 => ?_)
         refine wp_join_state0 (α := Unit) (fun _ ml => m = ml) (fun _ _ _ hmEq => by
           subst hmEq; refine wp_fwd_join_d fun Ja2 hJa2 => ?_; fsimp [wpU]
           rcases hstWf with rfl | ⟨rfl, hs3R⟩
           · simp only [↓reduceIte, Prod.mk.injEq] at hexp; rw [← hexp.1, ← hexp.2] at hresReal
             refine jnz_p rfl ?_; let fr2 : LkRcDfsFrame := ⟨orig, origp, foff, 1, st.res, s4⟩
             refine dfs5_adv2 (fr := ⟨orig, origp, foff, 0, s3, s4⟩)
               (fr1 := ⟨orig, origp, foff, 1, s3, s4⟩) (fr2 := fr2) 3 (by decide) rfl rfl
               hfitL hm_stk haddrJ fun m1 hm1 => ?_
             rcases horig0 with ⟨nmp, typ, bp, hc0, _, _, hb0⟩
             have hcH := tzCtor_mono hinv.1.1 hc0
             apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
             refine tz_ctor_get_ok_le hinv.2.1 hcH (idx := 2#32) (by simp) (by fperm hm1) ?_
             exact dfs_adv_finish fr2 hinv hfrEq hoom0 hhr1 rfl rfl rfl
               (by dsimp only [fr2]; decide) (by funext q; simp [LkRcDfsFrame.rc, fr2])
               (by simp only [fr2, he]; exact Or.inr ⟨rfl, hresReal⟩)
               (by dsimp only [fr2, LkRcDfsFrame.expectChild, lift2] at hfoff1 ⊢; rw [he]
                   simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
                   exact congrArg (Prod.mk b) hfoff1.symm) hb0
               (by simp [fr2, he, lkExprFrameWork]) hm1
               fun st' m' hmt hi' hm' hc hs =>
                 hJa2 _ m' (hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs))
           · simp only [Nat.one_ne_zero, ↓reduceIte, Prod.mk.injEq] at hexp
             rw [← hexp.1, ← hexp.2] at hresReal; refine jnz_np (by decide) ?_
             refine dfs5_load 3 s3 (by decide) rfl hfitL hm_stk (haddrJ 3 (by decide)) ?_
             have hRcB : dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res =
                 rcAdd1 (rcAdd1 (fun q => R0 q + lkRepSlotRc st.cb.slots q + dfsStackRc rest q) s3)
                   st.res := by
               funext q; unfold dfsTotalRc; rw [hfrEq, hoom0, hhr1, ite_eq_left ⟨rfl, rfl⟩]
               simp only [dfsStackRc, LkRcDfsFrame.rc, show 1 ≤ 1 by decide,
                 show ¬(2 ≤ 1) by decide, ↓reduceIte, rcAdd1, rcUnit]; omega
             refine dfs_ascent_bin_upd_wp env (fr := ⟨orig, origp, foff, 1, s3, s4⟩) (rest := rest)
               (JaOut := Ja2) hFr0 hinv hfrEq hoom0 hhr1 (by rw [he]; rfl) hfoff32
               (by rw [he]; exact horigH) hm_w
               (fun Jo hJo => by
                 fsimp [wpU]; first
                 | (refine jnz_p rfl ?_; apply wp_call_of_spec; apply env.hUpdLam
                    dsimp only [vals, Arg.val]
                    refine lkAlgLe_expr_update_binder false hFrPop hPinBase hinv.1
                      (fun q => by omega) (hRcB ▸ hinv.2.1) horig0
                      hs3R hresReal hm_pop fun out H1 m1 hPin01 hle1 hSt1 hm1 hout =>
                        hJo out H1 m1 hPin01 hle1 hSt1 (fun h => by
                            dsimp only; rw [he, (hCtors foff.toNat).2.1 nm ty b bi]; exact hout h)
                          (by fperm hm1))
                 | (refine jnz_np (by decide) ?_; apply wp_call_of_spec; apply env.hUpdFor
                    dsimp only [vals, Arg.val]
                    refine lkAlgLe_expr_update_binder true hFrPop hPinBase hinv.1
                      (fun q => by omega) (hRcB ▸ hinv.2.1) horig0
                      hs3R hresReal hm_pop fun out H1 m1 hPin01 hle1 hSt1 hm1 hout =>
                        hJo out H1 m1 hPin01 hle1 hSt1 (fun h => by
                            dsimp only; rw [he, (hCtors foff.toNat).2.2.1 nm ty b bi]; exact hout h)
                          (by fperm hm1)))
               fun st' m' hmt hi' hm' hc hs =>
                 hJa2 _ m' (hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)))
           fun Jb0 hJb0 => by sym => fsteps; tactic => exact hJb0 () m rfl)
    · apply FC.Head.head_wp_cmp_eq rfl rfl
      refine jnz_f (beq_false_of_ne hne5) (wp_fwd_join_d fun Ja1 hJa1 =>
        wp_join_state0 (α := Unit) (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_)
      apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f (beq_false_of_ne hne6) ?_
      apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f (beq_false_of_ne hne7) ?_
      dsimp only [Prod.fst]
      exact dfs_ascent_tail_wp (B := B) (L := L) (Jc := Jc) (Ja1 := Ja1) (fr := fr) (rest := rest)
        env hPinBase hFr0 hMdBound hMd hCtors hinv hfrEq hoom0 hhr1 htailC hm
        fun st' m' hmt hi' hm' hc hs => hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)

end

end SharedDfs

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 dfs_ascent_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeInstAsc

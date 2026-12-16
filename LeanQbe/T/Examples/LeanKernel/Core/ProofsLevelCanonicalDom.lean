/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Modular Sub-Loop & Dominance-Check FrameCalc WP Lemmas for `Level.Canonical`
(`Core/ProofsLevelCanonicalDom.lean`)

Provides the modular FrameCalc WP lemmas for every inner loop and buffer-growth step of
`Core/Level.lean:lk_level_is_geq`'s Lean `4.38.0` `Level.Canonical` fallback
(`XPost := False`, `<= std3`, `0` `sorry`, `framecalc.check true`):
1. `LkCanBufSt` 4-buffer state (`stk`, `path`, `atoms`, `names`) & `lkCanFreeAll_wp`.
2. Four buffer-grow WP lemmas (`lkCanGrowStk_wp`, `lkCanGrowAtoms_wp`, `lkCanGrowNames_wp`,
   `lkCanGrowPath_wp`).
3. Inner leaf helpers (`lkCanInPath_wp`, `lkCanCopyPath_wp`).
4. Full read-only dominance-check WP (`lkCanDomCheck_wp`) proving exact equivalence to
   `LkLevel.canonLe`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalDom

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
open scoped LeanQbe.T.FC

local fc_simp_set! wpD := [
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

/-! ## 1. 4-Buffer State (`LkCanBufSt`) & Cleanup (`lkCanFreeAll_wp`) -/

/-- Full logical + memory state of the 4 growable scratch buffers (`stk`, `path`, `atoms`,
`names`) used by `lk_level_is_geq`'s `Level.Canonical` fallback. -/
structure LkCanBufSt where
  stkCap   : BitVec 64
  stkPtr   : BitVec 64
  stkRaw   : Nat
  stkWords : List (BitVec 64)
  stkTail  : List UInt8
  pathCap  : BitVec 64
  pathPtr  : BitVec 64
  pathRaw  : Nat
  pathRecs : List (LkName × BitVec 64)
  pathTail : List UInt8
  atomCap  : BitVec 64
  atomPtr  : BitVec 64
  atomRaw  : Nat
  atomRecs : List LkCanAtomRec
  atomTail : List UInt8
  nameCap  : BitVec 64
  namePtr  : BitVec 64
  nameRaw  : Nat
  nameRecs : List (LkName × BitVec 64)
  nameTail : List UInt8

@[expose] def LkCanBufSt.ext4 (ext : AllocMap) (b : LkCanBufSt) : AllocMap :=
  allocMap4Can ext b.stkPtr b.stkRaw b.pathPtr b.pathRaw b.atomPtr b.atomRaw b.namePtr b.nameRaw

@[expose] def LkCanBufSt.Mem {rt pool : BitVec 64} {σ : Type} (W : LkBaseWorld rt pool σ)
    (s : σ) (ext : AllocMap) (F : Mem 64 → Prop) (b : LkCanBufSt) : Mem 64 → Prop :=
  W.Inv s (b.ext4 ext) ⋆
    bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
    bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
    bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
    bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F

@[expose] def LkCanBufSt.RawInv (ext : AllocMap) (b : LkCanBufSt) : Prop :=
  Alloc4Fresh ext b.stkPtr b.pathPtr b.atomPtr b.namePtr ∧
  b.stkWords.length % 4 = 0 ∧ b.stkWords.length ≤ 4 * b.stkCap.toNat ∧
  0 < b.stkCap.toNat ∧ b.stkCap.toNat ≤ 0x01000000 ∧
  32 * b.stkCap.toNat ≤ b.stkRaw ∧ b.stkRaw < 2 ^ 64 ∧
  8 * b.stkWords.length + b.stkTail.length = b.stkRaw ∧
  b.pathRecs.length ≤ b.pathCap.toNat ∧
  0 < b.pathCap.toNat ∧ b.pathCap.toNat ≤ 0x01000000 ∧
  8 * b.pathCap.toNat ≤ b.pathRaw ∧ b.pathRaw < 2 ^ 64 ∧
  8 * b.pathRecs.length + b.pathTail.length = b.pathRaw ∧
  b.atomRecs.length ≤ b.atomCap.toNat ∧
  0 < b.atomCap.toNat ∧ b.atomCap.toNat ≤ 0x01000000 ∧
  32 * b.atomCap.toNat ≤ b.atomRaw ∧ b.atomRaw < 2 ^ 64 ∧
  8 * (4 * b.atomRecs.length) + b.atomTail.length = b.atomRaw ∧
  b.nameRecs.length ≤ b.nameCap.toNat ∧
  0 < b.nameCap.toNat ∧ b.nameCap.toNat ≤ 0x04000000 ∧
  8 * b.nameCap.toNat ≤ b.nameRaw ∧ b.nameRaw < 2 ^ 64 ∧
  8 * b.nameRecs.length + b.nameTail.length = b.nameRaw

@[expose] def LkCanBufSt.NamesWf {rt pool : BitVec 64} {σ : Type}
    (W : LkBaseWorld rt pool σ) (s : σ) (b : LkCanBufSt) : Prop :=
  (∀ nr ∈ b.pathRecs, W.RealN s nr.1 nr.2) ∧
  (∀ nr ∈ b.nameRecs, W.RealN s nr.1 nr.2) ∧
  (∀ ar ∈ b.atomRecs, ar.Wf W s b.nameRecs)

private theorem lkCanFreeBytes {Γ : Env} {rt pool p : BitVec 64} {σ : Type}
    {W : LkBaseWorld rt pool σ} {s : σ} {ext : AllocMap} {cap : Nat} {bs : List UInt8}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost} {k : Expr Val Cont [i32]}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hp0 : p ≠ 0#64) (hext : ext p = some cap)
    (hlen : bs.length = cap) (hm : (W.Inv s ext ⋆ bytes p bs ⋆ F) m)
    (hk : ∀ m', (W.Inv s (AllocMap.erase ext p) ⋆ F) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
      (Arg.var rt, Arg.var p, ()) fun _ => k) m := by
  refine wpCall hFree <| W.free_ok hp0 hext ?_ hk
  have hm1 : (bytes p bs ⋆ (W.Inv s ext ⋆ F)) m := by fperm hm
  have hm2 : (region p cap ⋆ (W.Inv s ext ⋆ F)) m :=
    sep_mono (fun _ hb => (⟨bs, hlen, hb.symm⟩ : region p cap _)) hm1
  fperm hm2

/-- Frees all 4 buffers (`names`, `atoms`, `path`, `stk`) and drops `nu`, `nv`, returning `res`. -/
theorem lkCanFreeAll_wp {Γ : Env} {rt pool nu nv : BitVec 64} {res : BitVec 32}
    {σ : Type} {W : LkBaseWorld rt pool σ} {s : σ} {ext : AllocMap}
    {F : Mem 64 → Prop} {b : LkCanBufSt} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hRaw : b.RawInv ext) (hnuV : W.ValidObj s nu) (hnvV : W.ValidObj s nv)
    (hm : b.Mem W s ext F m)
    (hQ : ∀ s' m', W.Step s s' → (W.Inv s' ext ⋆ F) m' → Q (res, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var b.namePtr, ())
        fun _ =>
      Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var b.atomPtr, ())
        fun _ =>
      Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var b.pathPtr, ())
        fun _ =>
      Expr.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var b.stkPtr, ())
        fun _ =>
      Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var nu, ()) fun _ =>
      Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var nv, ()) fun _ =>
      Expr.ret (Arg.var res, ())) m := by
  rcases hRaw with ⟨hf4, _, _, _, _, _, _, hstkL, _, _, _, _, _, hpathL,
    _, _, _, _, _, hatomL, _, _, _, _, _, hnameL⟩
  rcases hf4 with ⟨h10, h20, h30, h40, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  have hlk := allocMap4Can_lookup (c1 := b.stkRaw) (c2 := b.pathRaw)
    (c3 := b.atomRaw) (c4 := b.nameRaw)
    ⟨h10, h20, h30, h40, he1, he2, he3, he4, h12, h13, h14, h23, h24, h34⟩
  unfold LkCanBufSt.Mem LkCanBufSt.ext4 at hm
  refine lkCanFreeBytes (bs := bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) hFree h40 hlk.2.2.2
    (by rw [List.length_append, bytes64_length, List.length_map]; exact hnameL)
    (by fperm hm) fun m1 hm1 => ?_
  have h3lk : AllocMap.erase (allocMap4Can ext b.stkPtr b.stkRaw b.pathPtr b.pathRaw
      b.atomPtr b.atomRaw b.namePtr b.nameRaw) b.namePtr b.atomPtr = some b.atomRaw := by
    rw [AllocMap.erase_ne _ h34]; exact hlk.2.2.1
  refine lkCanFreeBytes (bs := bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) hFree h30 h3lk
    (by rw [List.length_append, bytes64_length, lkCanAtomWords_length]; exact hatomL)
    (by fperm hm1) fun m2 hm2 => ?_
  have h2lk : AllocMap.erase (AllocMap.erase (allocMap4Can ext b.stkPtr b.stkRaw
      b.pathPtr b.pathRaw b.atomPtr b.atomRaw b.namePtr b.nameRaw) b.namePtr) b.atomPtr
      b.pathPtr = some b.pathRaw := by
    rw [AllocMap.erase_ne _ h23, AllocMap.erase_ne _ h24]; exact hlk.2.1
  refine lkCanFreeBytes (bs := bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) hFree h20 h2lk
    (by rw [List.length_append, bytes64_length, List.length_map]; exact hpathL)
    (by fperm hm2) fun m3 hm3 => ?_
  have h1lk : AllocMap.erase (AllocMap.erase (AllocMap.erase (allocMap4Can ext b.stkPtr b.stkRaw
      b.pathPtr b.pathRaw b.atomPtr b.atomRaw b.namePtr b.nameRaw) b.namePtr) b.atomPtr)
      b.pathPtr b.stkPtr = some b.stkRaw := by
    rw [AllocMap.erase_ne _ h12, AllocMap.erase_ne _ h13, AllocMap.erase_ne _ h14]; exact hlk.1
  refine lkCanFreeBytes (bs := bytes64 b.stkWords ++ b.stkTail) hFree h10 h1lk
    (by rw [List.length_append, bytes64_length]; exact hstkL)
    (by fperm hm3) fun m4 hm4 => ?_
  rw [allocMap4Can_free_all ⟨h10, h20, h30, h40, he1, he2, he3, he4,
    h12, h13, h14, h23, h24, h34⟩] at hm4
  refine wpCall hDec <| W.dec_ok hnuV hm4 fun _ s1 m5 hst1 hm5 =>
    wpCall hDec <| W.dec_ok (W.valid_mono hst1 hnvV) hm5 fun _ s2 m6 hst2 hm6 => ?_
  fsimp [wpD]; exact hQ s2 m6 (W.step_trans hst1 hst2) hm6

/-! ## 2. Read-Only Dominance-Check WP Lemmas (`p1`, `p2`, `aj`, `ai`) -/

section DomLoops
variable {Γ : Env} {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
  {cops : LkLevelCanonOps W} {s : σ} {ext : AllocMap} {F : Mem 64 → Prop}
  {b : LkCanBufSt} {m : Mem 64} {Q : Post [i32]} {X : XPost}

/-- Innermost `p1` loop: checks if `target` occurs in `names[off1 .. off1 + len1 - 1]` (exact C0
lowering with `[i32, i64]` break tuple `(found, p1)`). -/
abbrev eCanLoopP1 (pool namePtr off1 len1 target : BitVec 64)
    (onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i64]]) (fun _Jb =>
    Blocks.cons (fun p => onDone p.1 p.2.1) Blocks.nil) fun Jb =>
  Expr.group (sig := [[i64]]) (fun L =>
    Blocks.cons (fun p =>
      nCmp64 CmpOp.ult (Arg.var p.1) (Arg.var len1) fun clt =>
      Expr.jnz (Arg.var clt)
        (nBin64 (OpCode.add i64) (Arg.var off1) (Arg.var p.1) fun idx =>
          nLdIdx8 (Arg.var namePtr) (Arg.var idx) fun nm1 =>
          Expr.call (as := [i64, i64, i64]) (bs := [i32]) "lk_name_eq"
            (Arg.var pool, Arg.var nm1, Arg.var target, ()) fun eqr =>
          nCmp32 CmpOp.ne (Arg.var eqr.1) (Arg.imm 0) fun cne =>
          Expr.jnz (Arg.var cne)
            (Expr.jump Jb.1 (Arg.imm 1, Arg.var p.1, ()))
            (nBin64 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1) fun p1n =>
              Expr.jump L.1 (Arg.var p1n, ())))
        (Expr.jump Jb.1 (Arg.imm 0, Arg.var p.1, ()))) Blocks.nil) fun L =>
  Expr.jump L.1 (Arg.imm 0, ())

theorem lkCanLoopP1_wp (cops : LkLevelCanonOps W)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    {off1 len1 target : BitVec 64} {tNm : LkName}
    {onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : LkCanBufSt.NamesWf W s b)
    (hoff : off1.toNat + len1.toNat ≤ b.nameRecs.length)
    (htR : W.RealN s tNm target) (hm : b.Mem W s ext F m)
    (hDone : ∀ p1Fin, wp Γ Q X (onDone (if (((b.nameRecs.drop off1.toNat).take len1.toNat).map
        Prod.fst).contains tNm then 1#32 else 0#32) p1Fin) m) :
    wp Γ Q X (eCanLoopP1 pool b.namePtr off1 len1 target onDone) m := by
  let p1List := ((b.nameRecs.drop off1.toNat).take len1.toNat).map Prod.fst
  have hp1Len : p1List.length = len1.toNat := by
    simp [p1List, List.length_map, List.length_take, List.length_drop]; omega
  have hnameB := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfitN : 8 * (b.nameRecs.map Prod.snd).length + b.nameTail.length < 2 ^ 64 := by
    rw [List.length_map]; omega
  refine wp_join_state (ts := [i32, i64]) (α := BitVec 64)
    (fun p1Fin => (if p1List.contains tNm then 1#32 else 0#32, p1Fin, ()))
    (fun _ m1 => m1 = m)
    (fun _ p1Fin m1 hm1 => by subst hm1; exact hDone p1Fin)
    fun Jb hJb => ?_
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
    (fun p1 => (p1, ())) (fun p1 => len1.toNat - p1.toNat)
    (fun p1 => p1.toNat ≤ len1.toNat ∧ (p1List.drop p1.toNat).contains tNm = p1List.contains tNm)
    (fun _ hL => hL 0#64 ⟨Nat.zero_le _, by simp⟩)
    fun _ p1 ⟨hle, hcont⟩ ih => ?_
  dsimp only [Blocks.get] at hle hcont ⊢
  fsimp [wpD]
  by_cases hlt : p1.toNat < len1.toNat
  · refine jnz_t (bv64_ult_t hlt) ?_
    have hidx : (off1 + p1).toNat = off1.toNat + p1.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hidxLt : (off1 + p1).toNat < (b.nameRecs.map Prod.snd).length := by
      rw [List.length_map]; omega
    have hnmMem : (bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆
        (W.Inv s (b.ext4 ext) ⋆ bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆ F)) m := by
      unfold LkCanBufSt.Mem at hm; fperm hm
    refine lkU64LoadAt hidxLt hfitN hnmMem ?_
    have hget : (b.nameRecs.map Prod.snd)[(off1 + p1).toNat]'hidxLt =
        (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).2 := by
      simp [List.getElem_map, hidx]
    rw [hget]
    have hnrR : W.RealN s (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).1
        (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).2 :=
      hNWf.2.1 _ (List.getElem_mem _)
    have hmW : (W.Inv s (b.ext4 ext) ⋆
        (bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
      unfold LkCanBufSt.Mem at hm; fperm hm
    refine wpCall hNEq <| cops.name_eq_ok hnrR htR hmW ?_
    have hp1El : p1List[p1.toNat]'(by omega) =
        (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).1 := by
      simp [p1List, List.getElem_map, List.getElem_take, List.getElem_drop]
    have hdrop := list_contains_drop_iff p1List p1.toNat tNm (by omega)
    rw [hp1El] at hdrop
    cases heq : ((b.nameRecs[off1.toNat + p1.toNat]'(by omega)).1 == tNm) with
    | true =>
      have hsym : (tNm == (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).1) = true := by
        rw [beq_iff_eq] at heq ⊢; exact heq.symm
      rw [hsym, Bool.true_or] at hdrop
      have hct : p1List.contains tNm = true := by rw [← hcont, hdrop]
      fsimp [wpD]
      exact jnz_ne_t (by decide) (by have h := hJb p1 m rfl; rw [hct] at h; simpa using h)
    | false =>
      have hsym : (tNm == (b.nameRecs[off1.toNat + p1.toNat]'(by omega)).1) = false := by
        rw [beq_eq_false_iff_ne] at heq ⊢; exact Ne.symm heq
      rw [hsym, Bool.false_or] at hdrop
      fsimp [wpD]
      have hp1n : (p1 + 1#64).toNat = p1.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact jnz_ne_f rfl (ih (p1 + 1#64) (by rw [hp1n]; omega)
        ⟨by rw [hp1n]; omega, by rw [hp1n, ← hdrop, hcont]⟩)
  · refine jnz_f (bv64_ult_f hlt) ?_
    have hdnil : p1List.drop p1.toNat = [] := by
      rw [List.drop_eq_nil_iff]; omega
    rw [hdnil] at hcont
    have hcf : p1List.contains tNm = false := by simpa using hcont.symm
    have h := hJb p1 m rfl; rw [hcf] at h; simpa using h

/-- `p2` loop: checks `lkCanonPathSubset a2.path a1.path` via `eCanLoopP1` (exact C0 lowering
with `[i32, i64]` break tuple `(sub, p2)`). -/
abbrev eCanLoopP2 (pool namePtr off1 len1 off2 len2 : BitVec 64)
    (onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i64]]) (fun _Jb =>
    Blocks.cons (fun p => onDone p.1 p.2.1) Blocks.nil) fun Jb =>
  Expr.group (sig := [[i64]]) (fun L =>
    Blocks.cons (fun p =>
      nCmp64 CmpOp.ult (Arg.var p.1) (Arg.var len2) fun clt =>
      Expr.jnz (Arg.var clt)
        (nBin64 (OpCode.add i64) (Arg.var off2) (Arg.var p.1) fun idx =>
          nLdIdx8 (Arg.var namePtr) (Arg.var idx) fun target =>
          eCanLoopP1 pool namePtr off1 len1 target fun found _ =>
          nCmp32 CmpOp.eq (Arg.var found) (Arg.imm 0) fun cz =>
          Expr.jnz (Arg.var cz)
            (Expr.jump Jb.1 (Arg.imm 0, Arg.var p.1, ()))
            (nBin64 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1) fun p2n =>
              Expr.jump L.1 (Arg.var p2n, ())))
        (Expr.jump Jb.1 (Arg.imm 1, Arg.var p.1, ()))) Blocks.nil) fun L =>
  Expr.jump L.1 (Arg.imm 0, ())

theorem lkCanLoopP2_wp (cops : LkLevelCanonOps W)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    {off1 len1 off2 len2 : BitVec 64}
    {onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : LkCanBufSt.NamesWf W s b)
    (hoff1 : off1.toNat + len1.toNat ≤ b.nameRecs.length)
    (hoff2 : off2.toNat + len2.toNat ≤ b.nameRecs.length)
    (hm : b.Mem W s ext F m)
    (hDone : ∀ p2Fin, wp Γ Q X (onDone (if lkCanonPathSubset
        (((b.nameRecs.drop off2.toNat).take len2.toNat).map Prod.fst)
        (((b.nameRecs.drop off1.toNat).take len1.toNat).map Prod.fst)
        then 1#32 else 0#32) p2Fin) m) :
    wp Γ Q X (eCanLoopP2 pool b.namePtr off1 len1 off2 len2 onDone) m := by
  let p1List := ((b.nameRecs.drop off1.toNat).take len1.toNat).map Prod.fst
  let p2List := ((b.nameRecs.drop off2.toNat).take len2.toNat).map Prod.fst
  have hp2Len : p2List.length = len2.toNat := by
    simp [p2List, List.length_map, List.length_take, List.length_drop]; omega
  have hnameB := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfitN : 8 * (b.nameRecs.map Prod.snd).length + b.nameTail.length < 2 ^ 64 := by
    rw [List.length_map]; omega
  refine wp_join_state (ts := [i32, i64]) (α := BitVec 64)
    (fun p2Fin => (if lkCanonPathSubset p2List p1List then 1#32 else 0#32, p2Fin, ()))
    (fun _ m1 => m1 = m)
    (fun _ p2Fin m1 hm1 => by subst hm1; exact hDone p2Fin)
    fun Jb hJb => ?_
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
    (fun p2 => (p2, ())) (fun p2 => len2.toNat - p2.toNat)
    (fun p2 => p2.toNat ≤ len2.toNat ∧
      lkCanonPathSubset (p2List.drop p2.toNat) p1List = lkCanonPathSubset p2List p1List)
    (fun _ hL => hL 0#64 ⟨Nat.zero_le _, by simp⟩)
    fun _ p2 ⟨hle, hsub⟩ ih => ?_
  dsimp only [Blocks.get] at hle hsub ⊢
  fsimp [wpD]
  by_cases hlt : p2.toNat < len2.toNat
  · refine jnz_t (bv64_ult_t hlt) ?_
    have hidx : (off2 + p2).toNat = off2.toNat + p2.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hidxLt : (off2 + p2).toNat < (b.nameRecs.map Prod.snd).length := by
      rw [List.length_map]; omega
    have hnmMem : (bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆
        (W.Inv s (b.ext4 ext) ⋆ bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆ F)) m := by
      unfold LkCanBufSt.Mem at hm; fperm hm
    refine lkU64LoadAt hidxLt hfitN hnmMem ?_
    have hget : (b.nameRecs.map Prod.snd)[(off2 + p2).toNat]'hidxLt =
        (b.nameRecs[off2.toNat + p2.toNat]'(by omega)).2 := by
      simp [List.getElem_map, hidx]
    rw [hget]
    have htR : W.RealN s (b.nameRecs[off2.toNat + p2.toNat]'(by omega)).1
        (b.nameRecs[off2.toNat + p2.toNat]'(by omega)).2 :=
      hNWf.2.1 _ (List.getElem_mem _)
    refine lkCanLoopP1_wp cops hNEq hRaw hNWf hoff1 htR hm fun _ => ?_
    have hp2El : p2List[p2.toNat]'(by omega) =
        (b.nameRecs[off2.toNat + p2.toNat]'(by omega)).1 := by
      simp [p2List, List.getElem_map, List.getElem_take, List.getElem_drop]
    have hdrop := list_all_drop_iff p2List p2.toNat (fun n => p1List.contains n) (by omega)
    rw [hp2El] at hdrop
    unfold lkCanonPathSubset at hsub
    cases hc : p1List.contains (b.nameRecs[off2.toNat + p2.toNat]'(by omega)).1 with
    | false =>
      rw [hc, Bool.false_and] at hdrop
      have hsf : lkCanonPathSubset p2List p1List = false := by
        unfold lkCanonPathSubset; rw [← hsub, hdrop]
      simp only [Bool.false_eq_true, ↓reduceIte]; fsimp [wpD]
      exact jnz_p rfl (by simpa [hsf] using hJb p2 m rfl)
    | true =>
      rw [hc, Bool.true_and] at hdrop
      simp only [↓reduceIte]; fsimp [wpD]
      have hp2n : (p2 + 1#64).toNat = p2.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact jnz_np (by decide) (ih (p2 + 1#64) (by rw [hp2n]; omega)
        ⟨by rw [hp2n]; omega, by unfold lkCanonPathSubset; rw [hp2n, ← hdrop, hsub]⟩)
  · refine jnz_f (bv64_ult_f hlt) ?_
    have hdnil : p2List.drop p2.toNat = [] := by
      rw [List.drop_eq_nil_iff]; omega
    unfold lkCanonPathSubset at hsub
    rw [hdnil] at hsub
    have hst : lkCanonPathSubset p2List p1List = true := by
      unfold lkCanonPathSubset; simpa using hsub.symm
    simpa [hst] using hJb p2 m rfl

/-- C0 pass-through 1-arg `i32` join block emitted for nested `if` chains updating `ok`. -/
abbrev ePassI32 (J : Cont [i32]) (entry : Tup Cont [[i32]] → Expr Val Cont [i32]) :
    Expr Val Cont [i32] :=
  Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p => Expr.jump J (Arg.var p.1, ()))
    Blocks.nil) entry

private theorem wp_ePassI32 {J : Cont [i32]} {entry : Tup Cont [[i32]] → Expr Val Cont [i32]}
    (h : ∀ J' : Cont [i32], (∀ x m', J (x, ()) m' → J' (x, ()) m') →
      wp Γ Q X (entry (J', ())) m) :
    wp Γ Q X (ePassI32 J entry) m :=
  wp_join_group J (fun _ ⟨x, ⟨⟩⟩ ml hx => by simpa [wp, Blocks.get, vals] using hx)
    fun J' hJ' => h J' (fun x m' hx => hJ' (x, ()) m' hx)

/-- `aj` loop: checks if any atom `j ∈ [midAtoms, atomLen)` dominates atom `r1 = atoms[ai]`
(exact C0 lowering of `Core/Level.lean:1781-1833`). -/
abbrev eCanLoopAj (pool atomPtr namePtr v1 k1 off1 len1 midAtoms atomLen : BitVec 64)
    (onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i64]]) (fun _Jb =>
    Blocks.cons (fun p => onDone p.1 p.2.1) Blocks.nil) fun Jb =>
  Expr.group (sig := [[i64]]) (fun L =>
    Blocks.cons (fun p =>
      nCmp64 CmpOp.ult (Arg.var p.1) (Arg.var atomLen) fun clt =>
      Expr.jnz (Arg.var clt)
        (nBin64 (OpCode.shl i64) (Arg.var p.1) (Arg.imm 2) fun ab2 =>
          nLdIdx8 (Arg.var atomPtr) (Arg.var ab2) fun v2 =>
          nBin64 (OpCode.add i64) (Arg.var ab2) (Arg.imm 1) fun ab21 =>
          nLdIdx8 (Arg.var atomPtr) (Arg.var ab21) fun k2 =>
          Expr.group (sig := [[i32]]) (fun _Jok =>
            Blocks.cons (fun pok =>
              Expr.group (sig := [[i32]]) (fun _Jpost =>
                Blocks.cons (fun _ =>
                  nBin64 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1) fun ajn =>
                  Expr.jump L.1 (Arg.var ajn, ())) Blocks.nil) fun Jpost =>
              nCmp32 CmpOp.ne (Arg.var pok.1) (Arg.imm 0) fun cok =>
              Expr.jnz (Arg.var cok)
                (nBin64 (OpCode.add i64) (Arg.var ab2) (Arg.imm 2) fun ab22 =>
                  nLdIdx8 (Arg.var atomPtr) (Arg.var ab22) fun off2 =>
                  nBin64 (OpCode.add i64) (Arg.var ab2) (Arg.imm 3) fun ab23 =>
                  nLdIdx8 (Arg.var atomPtr) (Arg.var ab23) fun len2 =>
                  eCanLoopP2 pool namePtr off1 len1 off2 len2 fun sub _ =>
                  nCmp32 CmpOp.ne (Arg.var sub) (Arg.imm 0) fun csub =>
                  Expr.jnz (Arg.var csub)
                    (Expr.jump Jb.1 (Arg.imm 1, Arg.var p.1, ()))
                    (Expr.jump Jpost.1 (Arg.imm 0, ())))
                (Expr.jump Jpost.1 (Arg.imm 0, ()))) Blocks.nil) fun Jok =>
          nCmp64 CmpOp.eq (Arg.var v1) (Arg.imm 0) fun cv1 =>
          Expr.jnz (Arg.var cv1)
            (ePassI32 Jok.1 fun J1 =>
              nCmp64 CmpOp.eq (Arg.var v2) (Arg.imm 0) fun cv2 =>
              Expr.jnz (Arg.var cv2)
                (ePassI32 J1.1 fun J2 =>
                  nCmp64 CmpOp.ule (Arg.var k1) (Arg.var k2) fun cle =>
                  Expr.jnz (Arg.var cle) (Expr.jump J2.1 (Arg.imm 1, ()))
                    (Expr.jump J2.1 (Arg.imm 0, ())))
                (ePassI32 J1.1 fun J2 =>
                  nBin64 (OpCode.add i64) (Arg.var k2) (Arg.imm 1) fun k2p1 =>
                  nCmp64 CmpOp.ule (Arg.var k1) (Arg.var k2p1) fun cle =>
                  Expr.jnz (Arg.var cle) (Expr.jump J2.1 (Arg.imm 1, ()))
                    (Expr.jump J2.1 (Arg.imm 0, ()))))
            (ePassI32 Jok.1 fun J1 =>
              nCmp64 CmpOp.ne (Arg.var v2) (Arg.imm 0) fun cv2n =>
              Expr.jnz (Arg.var cv2n)
                (ePassI32 J1.1 fun J2 =>
                  nCmp64 CmpOp.ule (Arg.var k1) (Arg.var k2) fun cle =>
                  Expr.jnz (Arg.var cle)
                    (ePassI32 J2.1 fun J3 =>
                      Expr.call (as := [i64, i64, i64]) (bs := [i32]) "lk_name_eq"
                        (Arg.var pool, Arg.var v1, Arg.var v2, ()) fun eqr =>
                      nCmp32 CmpOp.ne (Arg.var eqr.1) (Arg.imm 0) fun ceq =>
                      Expr.jnz (Arg.var ceq) (Expr.jump J3.1 (Arg.imm 1, ()))
                        (Expr.jump J3.1 (Arg.imm 0, ())))
                    (Expr.jump J2.1 (Arg.imm 0, ())))
                (Expr.jump J1.1 (Arg.imm 0, ()))))
        (Expr.jump Jb.1 (Arg.imm 0, Arg.var p.1, ()))) Blocks.nil) fun L =>
  Expr.jump L.1 (Arg.var midAtoms, ())

theorem lkCanLoopAj_wp (cops : LkLevelCanonOps W)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    {r1 : LkCanAtomRec} {midAtoms atomLen : BitVec 64}
    {onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : LkCanBufSt.NamesWf W s b)
    (hr1Wf : r1.Wf W s b.nameRecs)
    (hmidLe : midAtoms.toNat ≤ atomLen.toNat) (hatomEq : atomLen.toNat = b.atomRecs.length)
    (hm : b.Mem W s ext F m)
    (hDone : ∀ ajFin, wp Γ Q X (onDone (if ((b.atomRecs.drop midAtoms.toNat).map
        LkCanAtomRec.atom).any (fun a2 => r1.atom.le a2) then 1#32 else 0#32) ajFin) m) :
    wp Γ Q X (eCanLoopAj pool b.atomPtr b.namePtr r1.varPtr (BitVec.ofNat 64 r1.atom.k)
      r1.noff r1.nlen midAtoms atomLen onDone) m := by
  let a2List := (b.atomRecs.drop midAtoms.toNat).map LkCanAtomRec.atom
  have ha2Len : a2List.length = atomLen.toNat - midAtoms.toNat := by
    simp [a2List, List.length_map, List.length_drop, hatomEq]
  have hatomB := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfitA : 8 * (4 * b.atomRecs.length) + b.atomTail.length < 2 ^ 64 := by omega
  refine wp_join_state (ts := [i32, i64]) (α := BitVec 64)
    (fun ajFin => (if a2List.any (fun a2 => r1.atom.le a2) then 1#32 else 0#32, ajFin, ()))
    (fun _ m1 => m1 = m)
    (fun _ ajFin m1 hm1 => by subst hm1; exact hDone ajFin)
    fun Jb hJb => ?_
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
    (fun aj => (aj, ())) (fun aj => atomLen.toNat - aj.toNat)
    (fun aj => midAtoms.toNat ≤ aj.toNat ∧ aj.toNat ≤ atomLen.toNat ∧
      (a2List.drop (aj.toNat - midAtoms.toNat)).any (fun a2 => r1.atom.le a2) =
        a2List.any (fun a2 => r1.atom.le a2))
    (fun _ hL => hL midAtoms ⟨Nat.le_refl _, hmidLe, by simp⟩)
    fun _ aj ⟨hge, hle, hany⟩ ih => ?_
  dsimp only [Blocks.get] at hge hle hany ⊢
  fsimp [wpD]
  by_cases hlt : aj.toNat < atomLen.toNat
  · refine jnz_t (bv64_ult_t hlt) ?_
    have hajLt : aj.toNat < b.atomRecs.length := by omega
    have hAMem : (bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
        (W.Inv s (b.ext4 ext) ⋆ bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
      unfold LkCanBufSt.Mem at hm; fperm hm
    obtain ⟨hld0, hld1, hld2, hld3⟩ := lkCanQuadLoadAt hajLt hfitA hAMem
    let r2 := b.atomRecs[aj.toNat]'hajLt
    have hr2Wf : r2.Wf W s b.nameRecs := hNWf.2.2 _ (List.getElem_mem _)
    refine ⟨_, hld0, _, hld1, ?_⟩
    let headOk : Bool := match r1.atom.var, r2.atom.var with
      | none, none => decide (r1.atom.k ≤ r2.atom.k)
      | none, some _ => decide (r1.atom.k ≤ r2.atom.k + 1)
      | some v1, some v2 => v1 == v2 && decide (r1.atom.k ≤ r2.atom.k)
      | some _, none => false
    have hleEq : r1.atom.le r2.atom =
        (headOk && lkCanonPathSubset r2.atom.path r1.atom.path) := by
      dsimp only [LkCanonAtom.le, headOk]
      cases r1.atom.var <;> cases r2.atom.var <;> simp [Bool.and_assoc]
    have ha2El : a2List[aj.toNat - midAtoms.toNat]'(by omega) = r2.atom := by
      simp [a2List, r2, List.getElem_map, List.getElem_drop,
        show midAtoms.toNat + (aj.toNat - midAtoms.toNat) = aj.toNat by omega]
    have hdrop := list_any_drop_iff a2List (aj.toNat - midAtoms.toNat) (fun a2 => r1.atom.le a2)
      (by omega)
    rw [ha2El, hleEq] at hdrop
    have hajn : (aj + 1#64).toNat = aj.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hsub1 : (aj + 1#64).toNat - midAtoms.toNat = (aj.toNat - midAtoms.toNat) + 1 := by omega
    refine wp_join_state1 (t := i32) (α := Unit)
      (fun _ => if headOk then 1#32 else 0#32)
      (fun _ m1 => m1 = m)
      (fun _ _ m1 hm1 => ?_)
      fun Jok hJok => ?_
    · subst hm1
      refine wp_join_state1 (t := i32) (α := Unit) (fun _ => 0#32)
        (fun _ m2 => m2 = m1 ∧ (headOk && lkCanonPathSubset r2.atom.path r1.atom.path) = false)
        (fun _ _ m2 ⟨hm2, hnotDom⟩ => by
          subst hm2; rw [hnotDom, Bool.false_or] at hdrop
          fsimp [wpD]
          exact ih (aj + 1#64) (by rw [hajn]; omega)
            ⟨by rw [hajn]; omega, by rw [hajn]; omega, by rw [hsub1, ← hdrop, hany]⟩)
        fun Jpost hJpost => ?_
      fsimp [wpD]
      cases hok : headOk with
      | false =>
        fsimp [wpD]
        exact jnz_ne_f rfl (hJpost () m1 ⟨rfl, by simp [hok]⟩)
      | true =>
        fsimp [wpD]
        refine jnz_ne_t (by decide) ⟨_, hld2, _, hld3, ?_⟩
        refine lkCanLoopP2_wp cops hNEq hRaw hNWf hr1Wf.2.2.1 hr2Wf.2.2.1 hm fun _ => ?_
        rw [hr1Wf.2.2.2, hr2Wf.2.2.2]
        cases hps : lkCanonPathSubset r2.atom.path r1.atom.path with
        | true =>
          rw [hok, hps, Bool.true_and, Bool.true_or] at hdrop
          have hat : a2List.any (fun a2 => r1.atom.le a2) = true := by rw [← hany, hdrop]
          fsimp [wpD]
          exact jnz_ne_t (by decide) (by have h := hJb aj m1 rfl; rw [hat] at h; simpa using h)
        | false =>
          fsimp [wpD]
          exact jnz_ne_f rfl (hJpost () m1 ⟨rfl, by simp [hok, hps]⟩)
    · have hk1t : (BitVec.ofNat 64 r1.atom.k).toNat = r1.atom.k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hr1Wf.1; omega)]
      have hk2t : (BitVec.ofNat 64 r2.atom.k).toNat = r2.atom.k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hr2Wf.1; omega)]
      have hk2p1 : (BitVec.ofNat 64 r2.atom.k + 1#64).toNat = r2.atom.k + 1 := by
        rw [BitVec.toNat_add, hk2t, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := hr2Wf.1; omega)]
      have hmW : (W.Inv s (b.ext4 ext) ⋆
          (bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
           bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
           bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
           bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
        unfold LkCanBufSt.Mem at hm; fperm hm
      rcases hr1Wf with ⟨hk1Lt, hv1Wf, _, _⟩
      rcases hr2Wf with ⟨hk2Lt, hv2Wf, _, _⟩
      fsimp [wpD]
      cases hv1 : r1.atom.var with
      | none =>
        rw [hv1] at hv1Wf; dsimp only at hv1Wf
        refine jnz_p hv1Wf (wp_ePassI32 fun J1 hJ1 => ?_)
        fsimp [wpD]
        cases hv2 : r2.atom.var with
        | none =>
          rw [hv2] at hv2Wf; dsimp only at hv2Wf
          refine jnz_p hv2Wf (wp_ePassI32 fun J2 hJ2 => ?_)
          fsimp [wpD]
          have hule : (BitVec.ofNat 64 r1.atom.k).ule (BitVec.ofNat 64 r2.atom.k) =
              decide (r1.atom.k ≤ r2.atom.k) := by simp [BitVec.ule, hk1t, hk2t]
          have hh : headOk = decide (r1.atom.k ≤ r2.atom.k) := by simp [headOk, hv1, hv2]
          rw [hule]; cases hdk : decide (r1.atom.k ≤ r2.atom.k)
          · exact jnz_f rfl (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk] using hJok () m rfl)))
          · exact jnz_t rfl (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk] using hJok () m rfl)))
        | some nm2 =>
          rw [hv2] at hv2Wf; dsimp only at hv2Wf
          have hv2Ne : r2.varPtr ≠ 0#64 := cops.name_ne_zero hv2Wf
          refine jnz_np hv2Ne (wp_ePassI32 fun J2 hJ2 => ?_)
          fsimp [wpD]
          have hule :
              (BitVec.ofNat 64 r1.atom.k).ule (BitVec.ofNat 64 r2.atom.k + (1 : BitVec 64)) =
              decide (r1.atom.k ≤ r2.atom.k + 1) := by simp [BitVec.ule, hk1t, hk2p1]
          have hh : headOk = decide (r1.atom.k ≤ r2.atom.k + 1) := by simp [headOk, hv1, hv2]
          dsimp only [r2] at hule
          rw [hule]; cases hdk : decide (r1.atom.k ≤ r2.atom.k + 1)
          · exact jnz_f rfl (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk] using hJok () m rfl)))
          · exact jnz_t rfl (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk] using hJok () m rfl)))
      | some nm1 =>
        rw [hv1] at hv1Wf; dsimp only at hv1Wf
        have hv1Ne : r1.varPtr ≠ 0#64 := cops.name_ne_zero hv1Wf
        refine jnz_np hv1Ne (wp_ePassI32 fun J1 hJ1 => ?_)
        fsimp [wpD]
        cases hv2 : r2.atom.var with
        | none =>
          rw [hv2] at hv2Wf; dsimp only at hv2Wf
          have hh : headOk = false := by simp [headOk, hv1, hv2]
          exact jnz_ne_f hv2Wf (hJ1 _ _ (by simpa [hh] using hJok () m rfl))
        | some nm2 =>
          rw [hv2] at hv2Wf; dsimp only at hv2Wf
          have hv2Ne : r2.varPtr ≠ 0#64 := cops.name_ne_zero hv2Wf
          refine jnz_ne_t hv2Ne (wp_ePassI32 fun J2 hJ2 => ?_)
          fsimp [wpD]
          have hule : (BitVec.ofNat 64 r1.atom.k).ule (BitVec.ofNat 64 r2.atom.k) =
              decide (r1.atom.k ≤ r2.atom.k) := by simp [BitVec.ule, hk1t, hk2t]
          have hh : headOk = (nm1 == nm2 && decide (r1.atom.k ≤ r2.atom.k)) := by
            simp [headOk, hv1, hv2]
          rw [hule]; cases hdk : decide (r1.atom.k ≤ r2.atom.k)
          · exact jnz_f rfl
              (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk, Bool.and_false] using hJok () m rfl)))
          · refine jnz_t rfl (wp_ePassI32 fun J3 hJ3 =>
              wpCall hNEq <| cops.name_eq_ok hv1Wf hv2Wf hmW ?_)
            cases hnm : (nm1 == nm2)
            · simp only [Bool.false_eq_true, ↓reduceIte]; fsimp [wpD]
              exact jnz_ne_f rfl
                (hJ3 _ _ (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk, hnm] using hJok () m rfl))))
            · simp only [↓reduceIte]; fsimp [wpD]
              exact jnz_ne_t (by decide)
                (hJ3 _ _ (hJ2 _ _ (hJ1 _ _ (by simpa [hh, hdk, hnm] using hJok () m rfl))))
  · refine jnz_f (bv64_ult_f hlt) ?_
    have hdnil : a2List.drop (aj.toNat - midAtoms.toNat) = [] := by
      rw [List.drop_eq_nil_iff]; omega
    rw [hdnil] at hany
    have haf : a2List.any (fun a2 => r1.atom.le a2) = false := by simpa using hany.symm
    simpa [haf] using hJb aj m rfl

/-- Outer `ai` dominance loop: checks that every atom `i ∈ [0, midAtoms)` is dominated by
some atom `j ∈ [midAtoms, atomLen)` (exact C0 lowering of `Core/Level.lean:1773-1839`). -/
abbrev eCanLoopAi (pool atomPtr namePtr midAtoms atomLen : BitVec 64)
    (onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]) : Expr Val Cont [i32] :=
  Expr.group (sig := [[i32, i64]]) (fun _Jb =>
    Blocks.cons (fun p => onDone p.1 p.2.1) Blocks.nil) fun Jb =>
  Expr.group (sig := [[i64]]) (fun L =>
    Blocks.cons (fun p =>
      nCmp64 CmpOp.ult (Arg.var p.1) (Arg.var midAtoms) fun clt =>
      Expr.jnz (Arg.var clt)
        (nBin64 (OpCode.shl i64) (Arg.var p.1) (Arg.imm 2) fun ab1 =>
          nLdIdx8 (Arg.var atomPtr) (Arg.var ab1) fun v1 =>
          nBin64 (OpCode.add i64) (Arg.var ab1) (Arg.imm 1) fun ab11 =>
          nLdIdx8 (Arg.var atomPtr) (Arg.var ab11) fun k1 =>
          nBin64 (OpCode.add i64) (Arg.var ab1) (Arg.imm 2) fun ab12 =>
          nLdIdx8 (Arg.var atomPtr) (Arg.var ab12) fun off1 =>
          nBin64 (OpCode.add i64) (Arg.var ab1) (Arg.imm 3) fun ab13 =>
          nLdIdx8 (Arg.var atomPtr) (Arg.var ab13) fun len1 =>
          eCanLoopAj pool atomPtr namePtr v1 k1 off1 len1 midAtoms atomLen fun dom _ =>
          nCmp32 CmpOp.eq (Arg.var dom) (Arg.imm 0) fun cz =>
          Expr.jnz (Arg.var cz)
            (Expr.jump Jb.1 (Arg.imm 0, Arg.var p.1, ()))
            (nBin64 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1) fun ain =>
              Expr.jump L.1 (Arg.var ain, ())))
        (Expr.jump Jb.1 (Arg.imm 1, Arg.var p.1, ()))) Blocks.nil) fun L =>
  Expr.jump L.1 (Arg.imm 0, ())

theorem lkCanLoopAi_wp (cops : LkLevelCanonOps W)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    {midAtoms atomLen : BitVec 64}
    {onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : LkCanBufSt.NamesWf W s b)
    (hmidLe : midAtoms.toNat ≤ atomLen.toNat) (hatomEq : atomLen.toNat = b.atomRecs.length)
    (hm : b.Mem W s ext F m)
    (hDone : ∀ aiFin, wp Γ Q X (onDone (if ((b.atomRecs.take midAtoms.toNat).map
        LkCanAtomRec.atom).all (fun a1 => ((b.atomRecs.drop midAtoms.toNat).map
          LkCanAtomRec.atom).any (fun a2 => a1.le a2)) then 1#32 else 0#32) aiFin) m) :
    wp Γ Q X (eCanLoopAi pool b.atomPtr b.namePtr midAtoms atomLen onDone) m := by
  let a1List := (b.atomRecs.take midAtoms.toNat).map LkCanAtomRec.atom
  let a2List := (b.atomRecs.drop midAtoms.toNat).map LkCanAtomRec.atom
  have ha1Len : a1List.length = midAtoms.toNat := by
    simp [a1List, List.length_map, List.length_take]; omega
  have hatomB := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfitA : 8 * (4 * b.atomRecs.length) + b.atomTail.length < 2 ^ 64 := by omega
  refine wp_join_state (ts := [i32, i64]) (α := BitVec 64)
    (fun aiFin => (if a1List.all (fun a1 => a2List.any (fun a2 => a1.le a2))
      then 1#32 else 0#32, aiFin, ()))
    (fun _ m1 => m1 = m)
    (fun _ aiFin m1 hm1 => by subst hm1; exact hDone aiFin)
    fun Jb hJb => ?_
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
    (fun ai => (ai, ())) (fun ai => midAtoms.toNat - ai.toNat)
    (fun ai => ai.toNat ≤ midAtoms.toNat ∧
      (a1List.drop ai.toNat).all (fun a1 => a2List.any (fun a2 => a1.le a2)) =
        a1List.all (fun a1 => a2List.any (fun a2 => a1.le a2)))
    (fun _ hL => hL 0#64 ⟨Nat.zero_le _, by simp⟩)
    fun _ ai ⟨hle, hall⟩ ih => ?_
  dsimp only [Blocks.get] at hle hall ⊢
  fsimp [wpD]
  by_cases hlt : ai.toNat < midAtoms.toNat
  · refine jnz_t (bv64_ult_t hlt) ?_
    have haiLt : ai.toNat < b.atomRecs.length := by omega
    have hAMem : (bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
        (W.Inv s (b.ext4 ext) ⋆ bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
      unfold LkCanBufSt.Mem at hm; fperm hm
    obtain ⟨hld0, hld1, hld2, hld3⟩ := lkCanQuadLoadAt haiLt hfitA hAMem
    let r1 := b.atomRecs[ai.toNat]'haiLt
    have hr1Wf : r1.Wf W s b.nameRecs := hNWf.2.2 _ (List.getElem_mem _)
    refine ⟨_, hld0, _, hld1, _, hld2, _, hld3, ?_⟩
    refine lkCanLoopAj_wp cops hNEq hRaw hNWf hr1Wf hmidLe hatomEq hm fun _ => ?_
    have ha1El : a1List[ai.toNat]'(by omega) = r1.atom := by
      simp [a1List, r1, List.getElem_map, List.getElem_take]
    have hdrop := list_all_drop_iff a1List ai.toNat
      (fun a1 => a2List.any (fun a2 => a1.le a2)) (by omega)
    rw [ha1El] at hdrop
    cases hdom : a2List.any (fun a2 => r1.atom.le a2) with
    | false =>
      rw [hdom, Bool.false_and] at hdrop
      have haf : a1List.all (fun a1 => a2List.any (fun a2 => a1.le a2)) = false := by
        rw [← hall, hdrop]
      simp only [Bool.false_eq_true, ↓reduceIte]; fsimp [wpD]
      exact jnz_p rfl (by simpa [haf] using hJb ai m rfl)
    | true =>
      rw [hdom, Bool.true_and] at hdrop
      simp only [↓reduceIte]; fsimp [wpD]
      have hain : (ai + 1#64).toNat = ai.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact jnz_np (by decide) (ih (ai + 1#64) (by rw [hain]; omega)
        ⟨by rw [hain]; omega, by rw [hain, ← hdrop, hall]⟩)
  · refine jnz_f (bv64_ult_f hlt) ?_
    have hdnil : a1List.drop ai.toNat = [] := by
      rw [List.drop_eq_nil_iff]; omega
    rw [hdnil] at hall
    have hat : a1List.all (fun a1 => a2List.any (fun a2 => a1.le a2)) = true := by
      simpa using hall.symm
    simpa [hat] using hJb ai m rfl

end DomLoops

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalDom

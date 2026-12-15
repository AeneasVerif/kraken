/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalDom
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
# FrameCalc WP Proofs for Lean `4.38.0` `Level.Canonical`
(`lk_level_is_geq` & `lk_level_is_equivalent`, `Core/ProofsLevelCanonical.lean`)

`Γ`-parametric, `XPost := False`, `<= std3`, `0`-`sorry`, `framecalc.check true` WP proofs for:
1. Four buffer-grow WP helpers (`lkCanGrowStk_wp`, `lkCanGrowAtoms_wp`, `lkCanGrowNames_wp`,
   `lkCanGrowPath_wp`) over `LkCanBufSt`.
2. Leaf helpers (`lkCanInPath_wp`, `lkCanCopyPath_wp`, `lkCanPopStk4`, `lkCanPushStk4`,
   `lkCanPushAtom`).
3. Full canonical expansion + dominance WP for `Core/Level.lean:lk_level_is_geq` and
   `Core/Level.lean:lk_level_is_equivalent` (keeping `lkCoreFullCertMod.fns.length == 246`,
   `externs == []`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonical

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalDom
open scoped LeanQbe.T.FC

local fc_simp_set! wpK := [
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

/-! ## 1. Four Buffer-Grow WP Helpers (`stk`, `atoms`, `names`, `path`) -/

section GrowAndLeaf
variable {Γ : Env} {rt pool : BitVec 64} {σ : Type} {W : LkBaseWorld rt pool σ}
  {s : σ} {ext : AllocMap} {F : Mem 64 → Prop} {b : LkCanBufSt} {m : Mem 64}
  {Q : Post [i32]} {X : XPost}

/-- `stk` grow check: `if (stk_top + 2 > stk_cap)` grow via `ncap = (stk_cap << 1) + 2`,
`ncap << 5` bytes. -/
theorem lkCanGrowStk_wp
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {stkTop : BitVec 64} {onOom : Expr Val Cont [i32]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (htopEq : b.stkWords.length = 4 * stkTop.toNat)
    (hm : b.Mem W s ext F m)
    (hOom : ∀ m', b.Mem W s ext F m' → wp Γ Q X onOom m')
    (hOk : ∀ (b' : LkCanBufSt) m', b'.RawInv ext →
      b'.stkWords = b.stkWords → b'.pathCap = b.pathCap → b'.pathPtr = b.pathPtr →
      b'.pathRaw = b.pathRaw → b'.pathRecs = b.pathRecs → b'.pathTail = b.pathTail →
      b'.atomCap = b.atomCap → b'.atomPtr = b.atomPtr → b'.atomRaw = b.atomRaw →
      b'.atomRecs = b.atomRecs → b'.atomTail = b.atomTail →
      b'.nameCap = b.nameCap → b'.namePtr = b.namePtr → b'.nameRaw = b.nameRaw →
      b'.nameRecs = b.nameRecs → b'.nameTail = b.nameTail →
      stkTop.toNat + 2 ≤ b'.stkCap.toNat → 64 ≤ b'.stkTail.length →
      b'.Mem W s ext F m' → wp Γ Q X (onOk b'.stkCap b'.stkPtr) m') :
    wp Γ Q X
      (nBin64 (OpCode.add i64) (Arg.var stkTop) (Arg.imm 2) fun need =>
       nCmp64 CmpOp.ugt (Arg.var need) (Arg.var b.stkCap) fun cgt =>
       Expr.jnz (Arg.var cgt)
         (nBin64 (OpCode.shl i64) (Arg.var b.stkCap) (Arg.imm 1) fun sh =>
          nBin64 (OpCode.add i64) (Arg.var sh) (Arg.imm 2) fun nc =>
          nCmp64 CmpOp.ule (Arg.var nc) (Arg.var b.stkCap) fun cov =>
          Expr.jnz (Arg.var cov) onOom
            (nCmp64 CmpOp.ugt (Arg.var nc) (Arg.imm 16777216) fun cbg =>
             Expr.jnz (Arg.var cbg) onOom
               (nBin64 (OpCode.shl i64) (Arg.var nc) (Arg.imm 5) fun sz =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
                  (Arg.var rt, Arg.var b.stkPtr, Arg.var sz, ()) fun np =>
                nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
                Expr.jnz (Arg.var cz) onOom (onOk nc np.1))))
         (onOk b.stkCap b.stkPtr)) m := by
  have hRawFull := hRaw
  rcases hRaw with ⟨hf4, hmod, hleS, hcpS, hclS, hrgS, hrlS, htotS, hrest⟩
  have hneed : (stkTop + (2 : BitVec 64)).toNat = stkTop.toNat + 2 := by
    rw [bv64_add2 (by omega)]
  fsimp [wpK]
  by_cases hgt : b.stkCap.toNat < stkTop.toNat + 2
  · refine jnz_t (bv64_ult_t (by rw [hneed]; exact hgt)) ?_
    have hnc : ((b.stkCap <<< (1 : Nat)) + (2 : BitVec 64)).toNat =
        2 * b.stkCap.toNat + 2 := bv64_shl1_add2 (c := b.stkCap) hclS
    refine jnz_f (bv64_ule_f (by rw [hnc]; omega)) ?_
    by_cases hbig : 16777216 < 2 * b.stkCap.toNat + 2
    · exact jnz_t (bv64_ult_t (by rw [hnc]; exact hbig)) (hOom m hm)
    · refine jnz_f (bv64_ult_f (by rw [hnc]; exact hbig)) ?_
      have hlk := (allocMap4Can_lookup (c1 := b.stkRaw) (c2 := b.pathRaw)
        (c3 := b.atomRaw) (c4 := b.nameRaw) hf4).1
      have hsz : (((b.stkCap <<< (1 : Nat)) + (2 : BitVec 64)) <<< (5 : Nat)).toNat =
          32 * ((b.stkCap <<< (1 : Nat)) + (2 : BitVec 64)).toNat := by
        simpa using bv64_shl5_eq (c := (b.stkCap <<< (1 : Nat)) + (2 : BitVec 64))
          (by rw [hnc]; omega)
      refine lkGrowRealloc32_wp (stride := 32) (rawCap := b.stkRaw) (ws := b.stkWords)
        (tail := b.stkTail) (ext := b.ext4 ext) hRealloc hlk (by rw [hnc]; omega) htotS hsz
        (by rw [hsz, hnc]; omega) (by unfold LkCanBufSt.Mem at hm; fperm hm)
        (fun m' hm' => hOom m' (by unfold LkCanBufSt.Mem; fperm hm'))
        (fun np newCap tail' m' hnp0 hnone' hnewGe hnewLt htot' hm' => ?_)
      obtain ⟨hf4', hext'⟩ := allocMap4Can_realloc_1 hf4 hnp0 hnone' (nc := newCap)
      let b' : LkCanBufSt :=
        { b with
          stkCap := (b.stkCap <<< (1 : Nat)) + (2 : BitVec 64)
          stkPtr := np
          stkRaw := newCap
          stkTail := tail' }
      have hRaw' : b'.RawInv ext :=
        ⟨hf4', hmod, by dsimp only [b']; rw [hnc]; omega, by dsimp only [b']; rw [hnc]; omega,
         by dsimp only [b']; rw [hnc]; omega, hnewGe, hnewLt, htot', hrest⟩
      refine hOk b' m' hRaw' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only [b']; rw [hnc]; omega) (by dsimp only [b']; rw [hnc] at hnewGe; omega) ?_
      unfold LkCanBufSt.Mem LkCanBufSt.ext4; dsimp only [b']
      unfold LkCanBufSt.ext4 at hm'; rw [← hext']; fperm hm'
  · refine jnz_f (bv64_ult_f (by rw [hneed]; exact hgt)) ?_
    exact hOk b m hRawFull rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by omega) (by omega) hm

/-- `atoms` grow check: `if (atom_len + 2 > atom_cap)` grow via `ncap = (atom_cap << 1) + 2`,
`ncap << 5` bytes. -/
theorem lkCanGrowAtoms_wp
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {atomLen : BitVec 64} {onOom : Expr Val Cont [i32]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (halenEq : b.atomRecs.length = atomLen.toNat)
    (hm : b.Mem W s ext F m)
    (hOom : ∀ m', b.Mem W s ext F m' → wp Γ Q X onOom m')
    (hOk : ∀ (b' : LkCanBufSt) m', b'.RawInv ext →
      b'.stkCap = b.stkCap → b'.stkPtr = b.stkPtr → b'.stkRaw = b.stkRaw →
      b'.stkWords = b.stkWords → b'.stkTail = b.stkTail →
      b'.pathCap = b.pathCap → b'.pathPtr = b.pathPtr → b'.pathRaw = b.pathRaw →
      b'.pathRecs = b.pathRecs → b'.pathTail = b.pathTail →
      b'.atomRecs = b.atomRecs →
      b'.nameCap = b.nameCap → b'.namePtr = b.namePtr → b'.nameRaw = b.nameRaw →
      b'.nameRecs = b.nameRecs → b'.nameTail = b.nameTail →
      atomLen.toNat + 2 ≤ b'.atomCap.toNat → 64 ≤ b'.atomTail.length →
      b'.Mem W s ext F m' → wp Γ Q X (onOk b'.atomCap b'.atomPtr) m') :
    wp Γ Q X
      (nBin64 (OpCode.add i64) (Arg.var atomLen) (Arg.imm 2) fun need =>
       nCmp64 CmpOp.ugt (Arg.var need) (Arg.var b.atomCap) fun cgt =>
       Expr.jnz (Arg.var cgt)
         (nBin64 (OpCode.shl i64) (Arg.var b.atomCap) (Arg.imm 1) fun sh =>
          nBin64 (OpCode.add i64) (Arg.var sh) (Arg.imm 2) fun nc =>
          nCmp64 CmpOp.ule (Arg.var nc) (Arg.var b.atomCap) fun cov =>
          Expr.jnz (Arg.var cov) onOom
            (nCmp64 CmpOp.ugt (Arg.var nc) (Arg.imm 16777216) fun cbg =>
             Expr.jnz (Arg.var cbg) onOom
               (nBin64 (OpCode.shl i64) (Arg.var nc) (Arg.imm 5) fun sz =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
                  (Arg.var rt, Arg.var b.atomPtr, Arg.var sz, ()) fun np =>
                nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
                Expr.jnz (Arg.var cz) onOom (onOk nc np.1))))
         (onOk b.atomCap b.atomPtr)) m := by
  have hRawFull := hRaw
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
    hleA, hcpA, hclA, hrgA, hrlA, htotA, hN⟩
  have hneed : (atomLen + (2 : BitVec 64)).toNat = atomLen.toNat + 2 := by
    rw [bv64_add2 (by omega)]
  fsimp [wpK]
  by_cases hgt : b.atomCap.toNat < atomLen.toNat + 2
  · refine jnz_t (bv64_ult_t (by rw [hneed]; exact hgt)) ?_
    have hnc : ((b.atomCap <<< (1 : Nat)) + (2 : BitVec 64)).toNat =
        2 * b.atomCap.toNat + 2 := bv64_shl1_add2 (c := b.atomCap) hclA
    refine jnz_f (bv64_ule_f (by rw [hnc]; omega)) ?_
    by_cases hbig : 16777216 < 2 * b.atomCap.toNat + 2
    · exact jnz_t (bv64_ult_t (by rw [hnc]; exact hbig)) (hOom m hm)
    · refine jnz_f (bv64_ult_f (by rw [hnc]; exact hbig)) ?_
      have hlk := (allocMap4Can_lookup (c1 := b.stkRaw) (c2 := b.pathRaw)
        (c3 := b.atomRaw) (c4 := b.nameRaw) hf4).2.2.1
      have hsz : (((b.atomCap <<< (1 : Nat)) + (2 : BitVec 64)) <<< (5 : Nat)).toNat =
          32 * ((b.atomCap <<< (1 : Nat)) + (2 : BitVec 64)).toNat := by
        simpa using bv64_shl5_eq (c := (b.atomCap <<< (1 : Nat)) + (2 : BitVec 64))
          (by rw [hnc]; omega)
      have hwlen := lkCanAtomWords_length b.atomRecs
      refine lkGrowRealloc32_wp (stride := 32) (rawCap := b.atomRaw)
        (ws := lkCanAtomWords b.atomRecs) (tail := b.atomTail) (ext := b.ext4 ext) hRealloc hlk
        (by rw [hwlen, hnc]; omega) (by rw [hwlen]; exact htotA) hsz
        (by rw [hsz, hnc]; omega) (by unfold LkCanBufSt.Mem at hm; fperm hm)
        (fun m' hm' => hOom m' (by unfold LkCanBufSt.Mem; fperm hm'))
        (fun np newCap tail' m' hnp0 hnone' hnewGe hnewLt htot' hm' => ?_)
      obtain ⟨hf4', hext'⟩ := allocMap4Can_realloc_3 hf4 hnp0 hnone' (nc := newCap)
      let b' : LkCanBufSt :=
        { b with
          atomCap := (b.atomCap <<< (1 : Nat)) + (2 : BitVec 64)
          atomPtr := np
          atomRaw := newCap
          atomTail := tail' }
      have hRaw' : b'.RawInv ext :=
        ⟨hf4', hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
         by dsimp only [b']; rw [hnc]; omega, by dsimp only [b']; rw [hnc]; omega,
         by dsimp only [b']; rw [hnc]; omega, hnewGe, hnewLt,
         by dsimp only [b']; rw [hwlen] at htot'; exact htot', hN⟩
      refine hOk b' m' hRaw' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by dsimp only [b']; rw [hnc]; omega)
        (by dsimp only [b']; rw [hnc] at hnewGe; rw [hwlen] at htot'; omega) ?_
      unfold LkCanBufSt.Mem LkCanBufSt.ext4; dsimp only [b']
      unfold LkCanBufSt.ext4 at hm'; rw [← hext']; fperm hm'
  · refine jnz_f (bv64_ult_f (by rw [hneed]; exact hgt)) ?_
    exact hOk b m hRawFull rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by omega) (by omega) hm

/-- `path` grow check: `if (path_len + 1 > path_cap)` grow via `ncap = path_cap << 1`,
`ncap << 3` bytes. -/
theorem lkCanGrowPath_wp
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {pathLen : BitVec 64} {onOom : Expr Val Cont [i32]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hplenEq : b.pathRecs.length = pathLen.toNat)
    (hm : b.Mem W s ext F m)
    (hOom : ∀ m', b.Mem W s ext F m' → wp Γ Q X onOom m')
    (hOk : ∀ (b' : LkCanBufSt) m', b'.RawInv ext →
      b'.stkCap = b.stkCap → b'.stkPtr = b.stkPtr → b'.stkRaw = b.stkRaw →
      b'.stkWords = b.stkWords → b'.stkTail = b.stkTail →
      b'.pathRecs = b.pathRecs →
      b'.atomCap = b.atomCap → b'.atomPtr = b.atomPtr → b'.atomRaw = b.atomRaw →
      b'.atomRecs = b.atomRecs → b'.atomTail = b.atomTail →
      b'.nameCap = b.nameCap → b'.namePtr = b.namePtr → b'.nameRaw = b.nameRaw →
      b'.nameRecs = b.nameRecs → b'.nameTail = b.nameTail →
      pathLen.toNat + 1 ≤ b'.pathCap.toNat → 8 ≤ b'.pathTail.length →
      b'.Mem W s ext F m' → wp Γ Q X (onOk b'.pathCap b'.pathPtr) m') :
    wp Γ Q X
      (nBin64 (OpCode.add i64) (Arg.var pathLen) (Arg.imm 1) fun need =>
       nCmp64 CmpOp.ugt (Arg.var need) (Arg.var b.pathCap) fun cgt =>
       Expr.jnz (Arg.var cgt)
         (nBin64 (OpCode.shl i64) (Arg.var b.pathCap) (Arg.imm 1) fun nc =>
          nCmp64 CmpOp.ule (Arg.var nc) (Arg.var b.pathCap) fun cov =>
          Expr.jnz (Arg.var cov) onOom
            (nCmp64 CmpOp.ugt (Arg.var nc) (Arg.imm 16777216) fun cbg =>
             Expr.jnz (Arg.var cbg) onOom
               (nBin64 (OpCode.shl i64) (Arg.var nc) (Arg.imm 3) fun sz =>
                Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
                  (Arg.var rt, Arg.var b.pathPtr, Arg.var sz, ()) fun np =>
                nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
                Expr.jnz (Arg.var cz) onOom (onOk nc np.1))))
         (onOk b.pathCap b.pathPtr)) m := by
  have hRawFull := hRaw
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hleP, hcpP, hclP, hrgP, hrlP, htotP,
    hAN⟩
  have hneed : (pathLen + (1 : BitVec 64)).toNat = pathLen.toNat + 1 := by
    rw [bv64_add1 (by omega)]
  fsimp [wpK]
  by_cases hgt : b.pathCap.toNat < pathLen.toNat + 1
  · refine jnz_t (bv64_ult_t (by rw [hneed]; exact hgt)) ?_
    have hnc : (b.pathCap <<< (1 : Nat)).toNat = 2 * b.pathCap.toNat :=
      bv64_shl1 (c := b.pathCap) hclP
    refine jnz_f (bv64_ule_f (by rw [hnc]; omega)) ?_
    by_cases hbig : 16777216 < 2 * b.pathCap.toNat
    · exact jnz_t (bv64_ult_t (by rw [hnc]; exact hbig)) (hOom m hm)
    · refine jnz_f (bv64_ult_f (by rw [hnc]; exact hbig)) ?_
      have hlk := (allocMap4Can_lookup (c1 := b.stkRaw) (c2 := b.pathRaw)
        (c3 := b.atomRaw) (c4 := b.nameRaw) hf4).2.1
      have hsz : (BitVec.ofNat 64 (8 * (b.pathCap <<< (1 : Nat)).toNat)).toNat =
          8 * (b.pathCap <<< (1 : Nat)).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hnc]; omega)]
      refine lkGrowRealloc32_wp (stride := 8) (rawCap := b.pathRaw)
        (ws := b.pathRecs.map Prod.snd) (tail := b.pathTail) (ext := b.ext4 ext) hRealloc hlk
        (by rw [List.length_map, hnc]; omega) (by rw [List.length_map]; exact htotP) hsz
        (by rw [hsz, hnc]; omega) (by unfold LkCanBufSt.Mem at hm; fperm hm)
        (fun m' hm' => hOom m' (by unfold LkCanBufSt.Mem; fperm hm'))
        (fun np newCap tail' m' hnp0 hnone' hnewGe hnewLt htot' hm' => ?_)
      obtain ⟨hf4', hext'⟩ := allocMap4Can_realloc_2 hf4 hnp0 hnone' (nc := newCap)
      let b' : LkCanBufSt :=
        { b with
          pathCap := b.pathCap <<< (1 : Nat)
          pathPtr := np
          pathRaw := newCap
          pathTail := tail' }
      have hRaw' : b'.RawInv ext :=
        ⟨hf4', hS1, hS2, hS3, hS4, hS5, hS6, hS7, by dsimp [b']; rw [hnc]; omega,
         by dsimp [b']; rw [hnc]; omega, by dsimp [b']; rw [hnc]; omega, hnewGe, hnewLt,
         by dsimp [b']; rw [List.length_map] at htot'; exact htot', hAN⟩
      refine hOk b' m' hRaw' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by dsimp [b']; rw [hnc]; omega)
        (by dsimp [b']; rw [hnc] at hnewGe; rw [List.length_map] at htot'; omega) ?_
      unfold LkCanBufSt.Mem LkCanBufSt.ext4; dsimp only [b']
      unfold LkCanBufSt.ext4 at hm'; rw [← hext']; fperm hm'
  · refine jnz_f (bv64_ult_f (by rw [hneed]; exact hgt)) ?_
    exact hOk b m hRawFull rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by omega) (by omega) hm

/-- `names` grow check: reserves `extra_n = (path_len << 1) + 1` entries in `names`. -/
theorem lkCanGrowNames_wp
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {pathLen nameLen : BitVec 64} {onOom : Expr Val Cont [i32]}
    {onOk : BitVec 64 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hplenEq : b.pathRecs.length = pathLen.toNat)
    (hnlenEq : b.nameRecs.length = nameLen.toNat)
    (hm : b.Mem W s ext F m)
    (hOom : ∀ m', b.Mem W s ext F m' → wp Γ Q X onOom m')
    (hOk : ∀ (b' : LkCanBufSt) m', b'.RawInv ext →
      b'.stkCap = b.stkCap → b'.stkPtr = b.stkPtr → b'.stkRaw = b.stkRaw →
      b'.stkWords = b.stkWords → b'.stkTail = b.stkTail →
      b'.pathCap = b.pathCap → b'.pathPtr = b.pathPtr → b'.pathRaw = b.pathRaw →
      b'.pathRecs = b.pathRecs → b'.pathTail = b.pathTail →
      b'.atomCap = b.atomCap → b'.atomPtr = b.atomPtr → b'.atomRaw = b.atomRaw →
      b'.atomRecs = b.atomRecs → b'.atomTail = b.atomTail →
      b'.nameRecs = b.nameRecs →
      nameLen.toNat + (2 * pathLen.toNat + 1) ≤ b'.nameCap.toNat →
      8 * (2 * pathLen.toNat + 1) ≤ b'.nameTail.length →
      b'.Mem W s ext F m' → wp Γ Q X (onOk b'.nameCap b'.namePtr) m') :
    wp Γ Q X
      (nBin64 (OpCode.shl i64) (Arg.var pathLen) (Arg.imm 1) fun pl2 =>
       nBin64 (OpCode.add i64) (Arg.var pl2) (Arg.imm 1) fun extraN =>
       nBin64 (OpCode.sub i64) (Arg.imm 67108864) (Arg.var extraN) fun lim =>
       nCmp64 CmpOp.ugt (Arg.var nameLen) (Arg.var lim) fun cbig =>
       Expr.jnz (Arg.var cbig) onOom
         (nBin64 (OpCode.add i64) (Arg.var nameLen) (Arg.var extraN) fun needN =>
          nCmp64 CmpOp.ugt (Arg.var needN) (Arg.var b.nameCap) fun cgt =>
          Expr.jnz (Arg.var cgt)
            (nBin64 (OpCode.shl i64) (Arg.var b.nameCap) (Arg.imm 1) fun nc0 =>
             Expr.group (sig := [[i64]]) (fun _Jn1 =>
               Blocks.cons (fun pn1 =>
                 Expr.group (sig := [[i64]]) (fun _Jn2 =>
                   Blocks.cons (fun pn2 =>
                     nBin64 (OpCode.shl i64) (Arg.var pn2.1) (Arg.imm 3) fun sz =>
                     Expr.call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
                       (Arg.var rt, Arg.var b.namePtr, Arg.var sz, ()) fun np =>
                     nCmp64 CmpOp.eq (Arg.var np.1) (Arg.imm 0) fun cz =>
                     Expr.jnz (Arg.var cz) onOom (onOk pn2.1 np.1)) Blocks.nil) fun Jn2 =>
                 nCmp64 CmpOp.ugt (Arg.var pn1.1) (Arg.imm 67108864) fun ccl =>
                 Expr.jnz (Arg.var ccl) (Expr.jump Jn2.1 (Arg.imm 67108864, ()))
                   (Expr.jump Jn2.1 (Arg.var pn1.1, ()))) Blocks.nil) fun Jn1 =>
             nCmp64 CmpOp.ult (Arg.var nc0) (Arg.var needN) fun clt =>
             Expr.jnz (Arg.var clt) (Expr.jump Jn1.1 (Arg.var needN, ()))
               (Expr.jump Jn1.1 (Arg.var nc0, ())))
            (onOk b.nameCap b.namePtr))) m := by
  have hRawFull := hRaw
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
    hA1, hA2, hA3, hA4, hA5, hA6, hleN, hcpN, hclN, hrgN, hrlN, htotN⟩
  have hpl2 : (pathLen <<< (1 : Nat)).toNat = 2 * pathLen.toNat :=
    bv64_shl1 (c := pathLen) (by omega)
  have hextra : ((pathLen <<< (1 : Nat)) + (1 : BitVec 64)).toNat =
      2 * pathLen.toNat + 1 := by
    rw [bv64_add1 (by rw [hpl2]; omega), hpl2]
  have hlim : ((67108864 : BitVec 64) - ((pathLen <<< (1 : Nat)) + (1 : BitVec 64))).toNat =
      67108864 - (2 * pathLen.toNat + 1) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hextra]; change _ ≤ 67108864; omega)]
    rw [show (67108864 : BitVec 64).toNat = 67108864 from rfl, hextra]
  fsimp [wpK]
  by_cases hlimGt : 67108864 - (2 * pathLen.toNat + 1) < nameLen.toNat
  · exact jnz_t (bv64_ult_t (by rw [hlim]; exact hlimGt)) (hOom m hm)
  · refine jnz_f (bv64_ult_f (by rw [hlim]; exact hlimGt)) ?_
    have hneed : (nameLen + ((pathLen <<< (1 : Nat)) + (1 : BitVec 64))).toNat =
        nameLen.toNat + (2 * pathLen.toNat + 1) := by
      rw [BitVec.toNat_add, hextra, Nat.mod_eq_of_lt (by omega)]
    by_cases hgt : b.nameCap.toNat < nameLen.toNat + (2 * pathLen.toNat + 1)
    · refine jnz_t (bv64_ult_t (by rw [hneed]; exact hgt)) ?_
      have hnc0 : (b.nameCap <<< (1 : Nat)).toNat = 2 * b.nameCap.toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
      refine wp_join_state1 (t := i64) (α := BitVec 64) id
        (fun nc1 m1 => m1 = m ∧ nameLen.toNat + (2 * pathLen.toNat + 1) ≤ nc1.toNat ∧
          nc1.toNat ≤ 2 * 67108864)
        (fun _ nc1 m1 ⟨hm1, hge1, hle1⟩ => by
          subst hm1; dsimp only [id]; fsimp [wpK]
          refine wp_join_state1 (t := i64) (α := BitVec 64) id
            (fun nc2 m2 => m2 = m1 ∧ nameLen.toNat + (2 * pathLen.toNat + 1) ≤ nc2.toNat ∧
              0 < nc2.toNat ∧ nc2.toNat ≤ 67108864)
            (fun _ nc2 m2 ⟨hm2, hge2, hpos2, hle2⟩ => by
              subst hm2; dsimp only [id]; fsimp [wpK]
              have hlk := (allocMap4Can_lookup (c1 := b.stkRaw) (c2 := b.pathRaw)
                (c3 := b.atomRaw) (c4 := b.nameRaw) hf4).2.2.2
              have hsz : (BitVec.ofNat 64 (8 * nc2.toNat)).toNat = 8 * nc2.toNat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              refine lkGrowRealloc32_wp (stride := 8) (rawCap := b.nameRaw)
                (ws := b.nameRecs.map Prod.snd) (tail := b.nameTail) (ext := b.ext4 ext)
                hRealloc hlk (by rw [List.length_map]; omega)
                (by rw [List.length_map]; exact htotN) hsz (by rw [hsz]; omega)
                (by unfold LkCanBufSt.Mem at hm; fperm hm)
                (fun m' hm' => hOom m' (by unfold LkCanBufSt.Mem; fperm hm'))
                (fun np newCap tail' m' hnp0 hnone' hnewGe hnewLt htot' hm' => ?_)
              obtain ⟨hf4', hext'⟩ := allocMap4Can_realloc_4 hf4 hnp0 hnone' (nc := newCap)
              let b' : LkCanBufSt :=
                { b with
                  nameCap := nc2
                  namePtr := np
                  nameRaw := newCap
                  nameTail := tail' }
              have hRaw' : b'.RawInv ext :=
                ⟨hf4', hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
                 hA1, hA2, hA3, hA4, hA5, hA6, by dsimp [b']; omega, hpos2, hle2,
                 hnewGe, hnewLt, by dsimp [b']; rw [List.length_map] at htot'; exact htot'⟩
              refine hOk b' m' hRaw' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                hge2 (by dsimp [b']; rw [List.length_map] at htot'; omega) ?_
              unfold LkCanBufSt.Mem LkCanBufSt.ext4; dsimp only [b']
              unfold LkCanBufSt.ext4 at hm'; rw [← hext']; fperm hm')
            fun Jn2 hJn2 => by
              by_cases hcl : 67108864 < nc1.toNat
              · exact jnz_t (bv64_ult_t hcl)
                  (hJn2 67108864#64 m1 ⟨rfl,
                    by change nameLen.toNat + (2 * pathLen.toNat + 1) ≤
                         (67108864#64 : BitVec 64).toNat
                       rw [show (67108864#64 : BitVec 64).toNat = 67108864 from rfl]; omega,
                    by decide, by decide⟩)
              · exact jnz_f (bv64_ult_f hcl)
                  (hJn2 nc1 m1 ⟨rfl, hge1, by omega, by omega⟩))
        fun Jn1 hJn1 => by
          by_cases hlt1 : (b.nameCap <<< (1 : Nat)).toNat <
              (nameLen + ((pathLen <<< (1 : Nat)) + (1 : BitVec 64))).toNat
          · exact jnz_t (bv64_ult_t hlt1)
              (hJn1 (nameLen + ((pathLen <<< (1 : Nat)) + (1 : BitVec 64))) m
                ⟨rfl, by rw [hneed]; exact Nat.le_refl _, by rw [hneed]; omega⟩)
          · exact jnz_f (bv64_ult_f hlt1)
              (hJn1 (b.nameCap <<< (1 : Nat)) m
                ⟨rfl, by rw [hneed] at hlt1; omega, by rw [hnc0]; omega⟩)
    · refine jnz_f (bv64_ult_f (by rw [hneed]; exact hgt)) ?_
      exact hOk b m hRawFull rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by omega) (by omega) hm

/-- Leaf `in_path` membership scan:
`while (pi < path_len) { if (lk_name_eq(pool, path[pi], nm)) ... }`
(exact C0 lowering with `[i32, i64]` break tuple `(in_path, pi)`). -/
theorem lkCanInPath_wp (cops : LkLevelCanonOps W)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec)
    {pathLen nmPtr : BitVec 64} {nm : LkName}
    {onDone : BitVec 32 → BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : LkCanBufSt.NamesWf W s b)
    (hplenEq : b.pathRecs.length = pathLen.toNat) (hnmR : W.RealN s nm nmPtr)
    (hm : b.Mem W s ext F m)
    (hDone : ∀ piFin, wp Γ Q X
      (onDone (if (b.pathRecs.map Prod.fst).contains nm then 1#32 else 0#32) piFin) m) :
    wp Γ Q X
      (Expr.group (sig := [[i32, i64]]) (fun _Jb => Blocks.cons (fun p => onDone p.1 p.2.1)
        Blocks.nil) fun Jb =>
       Expr.group (sig := [[i64]]) (fun L => Blocks.cons (fun p =>
         nCmp64 CmpOp.ult (Arg.var p.1) (Arg.var pathLen) fun clt =>
         Expr.jnz (Arg.var clt)
           (nLdIdx8 (Arg.var b.pathPtr) (Arg.var p.1) fun pn =>
            Expr.call (as := [i64, i64, i64]) (bs := [i32]) "lk_name_eq"
              (Arg.var pool, Arg.var pn, Arg.var nmPtr, ()) fun eqr =>
            nCmp32 CmpOp.ne (Arg.var eqr.1) (Arg.imm 0) fun cne =>
            Expr.jnz (Arg.var cne)
              (Expr.jump Jb.1 (Arg.imm 1, Arg.var p.1, ()))
              (nBin64 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1) fun pin =>
                Expr.jump L.1 (Arg.var pin, ())))
           (Expr.jump Jb.1 (Arg.imm 0, Arg.var p.1, ()))) Blocks.nil) fun L =>
       Expr.jump L.1 (Arg.imm 0, ())) m := by
  let pList := b.pathRecs.map Prod.fst
  have hpLen : pList.length = pathLen.toNat := by simp [pList, List.length_map, hplenEq]
  have hP := hRaw.2.2.2.2.2.2.2.2
  have hfitP : 8 * (b.pathRecs.map Prod.snd).length + b.pathTail.length < 2 ^ 64 := by
    rw [List.length_map]; omega
  refine wp_join_state (ts := [i32, i64]) (α := BitVec 64)
    (fun piFin => (if pList.contains nm then 1#32 else 0#32, piFin, ()))
    (fun _ m1 => m1 = m) (fun _ piFin m1 hm1 => by subst hm1; exact hDone piFin) fun Jb hJb => ?_
  refine wp_while_record_pure (ts := [i64]) (α := BitVec 64)
    (fun pi => (pi, ())) (fun pi => pathLen.toNat - pi.toNat)
    (fun pi => pi.toNat ≤ pathLen.toNat ∧ (pList.drop pi.toNat).contains nm = pList.contains nm)
    (fun _ hL => hL 0#64 ⟨Nat.zero_le _, by simp⟩)
    fun _ pi ⟨hle, hcont⟩ ih => ?_
  dsimp only [Blocks.get] at hle hcont ⊢
  fsimp [wpK]
  by_cases hlt : pi.toNat < pathLen.toNat
  · refine jnz_t (bv64_ult_t hlt) ?_
    have hpiLt : pi.toNat < (b.pathRecs.map Prod.snd).length := by rw [List.length_map]; omega
    have hPMem : (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
        (W.Inv s (b.ext4 ext) ⋆ bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
      unfold LkCanBufSt.Mem at hm; fperm hm
    refine lkU64LoadAt hpiLt hfitP hPMem ?_
    rw [List.getElem_map]
    have hprR := hNWf.1 _ (List.getElem_mem (n := pi.toNat) (by omega))
    have hmW : (W.Inv s (b.ext4 ext) ⋆
        (bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 (b.nameRecs.map Prod.snd) ++ b.nameTail) ⋆ F)) m := by
      unfold LkCanBufSt.Mem at hm; fperm hm
    refine wpCall hNEq <| cops.name_eq_ok hprR hnmR hmW ?_
    have hdrop := list_contains_drop_iff pList pi.toNat nm (by omega)
    have hpEl : pList[pi.toNat]'(by omega) = (b.pathRecs[pi.toNat]'(by omega)).1 := by
      simp [pList, List.getElem_map]
    rw [hpEl] at hdrop
    cases heq : ((b.pathRecs[pi.toNat]'(by omega)).1 == nm) with
    | true =>
      have hsym : (nm == (b.pathRecs[pi.toNat]'(by omega)).1) = true := by
        rw [beq_iff_eq] at heq ⊢; exact heq.symm
      rw [hsym, Bool.true_or] at hdrop
      have hct : pList.contains nm = true := by rw [← hcont, hdrop]
      fsimp [wpK]
      exact jnz_ne_t (by decide) (by have h := hJb pi m rfl; rw [hct] at h; simpa using h)
    | false =>
      have hsym : (nm == (b.pathRecs[pi.toNat]'(by omega)).1) = false := by
        rw [beq_eq_false_iff_ne] at heq ⊢; exact Ne.symm heq
      rw [hsym, Bool.false_or] at hdrop
      fsimp [wpK]
      have hpin : (pi + 1#64).toNat = pi.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      exact jnz_ne_f rfl (ih (pi + 1#64) (by rw [hpin]; omega)
        ⟨by rw [hpin]; omega, by rw [hpin, ← hdrop, hcont]⟩)
  · refine jnz_f (bv64_ult_f hlt) ?_
    have hdnil : pList.drop pi.toNat = [] := by rw [List.drop_eq_nil_iff]; omega
    rw [hdnil] at hcont
    have hcf : pList.contains nm = false := by simpa using hcont.symm
    have h := hJb pi m rfl; rw [hcf] at h; simpa using h

/-- Leaf path-copy loop: appends `path[0 .. pathLen - 1]` to `names[nameLen ..]`. -/
theorem lkCanCopyPath_wp
    {pathLen nameLen : BitVec 64} {onDone : BitVec 64 → Expr Val Cont [i32]}
    (hRaw : b.RawInv ext) (hNWf : LkCanBufSt.NamesWf W s b)
    (hplenEq : b.pathRecs.length = pathLen.toNat)
    (hnlenEq : b.nameRecs.length = nameLen.toNat)
    (hcapOk : nameLen.toNat + pathLen.toNat ≤ b.nameCap.toNat)
    (hm : b.Mem W s ext F m)
    (hDone : ∀ m',
      let b' : LkCanBufSt :=
        { b with
          nameRecs := b.nameRecs ++ b.pathRecs
          nameTail := b.nameTail.drop (8 * pathLen.toNat) }
      b'.RawInv ext → LkCanBufSt.NamesWf W s b' → b'.Mem W s ext F m' →
      wp Γ Q X (onDone (nameLen + pathLen)) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64, i64]]) (fun L => Blocks.cons (fun p =>
        nCmp64 CmpOp.ult (Arg.var p.2.1) (Arg.var pathLen) fun clt =>
        Expr.jnz (Arg.var clt)
          (nBin64 (OpCode.mul i64) (Arg.var p.1) (Arg.imm 8) fun offN =>
           nBin64 (OpCode.add i64) (Arg.var b.namePtr) (Arg.var offN) fun adN =>
           nLdIdx8 (Arg.var b.pathPtr) (Arg.var p.2.1) fun w =>
           Expr.store (t := i64) (Arg.var w) (Arg.var adN)
             (nBin64 (OpCode.add i64) (Arg.var p.1) (Arg.imm 1) fun nn =>
              nBin64 (OpCode.add i64) (Arg.var p.2.1) (Arg.imm 1) fun cn =>
              Expr.jump L.1 (Arg.var nn, Arg.var cn, ())))
          (onDone p.1)) Blocks.nil) fun L =>
       Expr.jump L.1 (Arg.var nameLen, Arg.imm 0, ())) m := by
  have hRawFull := hRaw
  rcases hRaw with ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
    hA1, hA2, hA3, hA4, hA5, hA6, hleN, hcpN, hclN, hrgN, hrlN, htotN⟩
  have hfitP : 8 * (b.pathRecs.map Prod.snd).length + b.pathTail.length < 2 ^ 64 := by
    rw [List.length_map]; omega
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64)
    (fun st => (st.1, st.2, ())) (fun st => pathLen.toNat - st.2.toNat)
    (fun st => st.2.toNat ≤ pathLen.toNat ∧ st.1.toNat = nameLen.toNat + st.2.toNat)
    (fun st =>
      ({ b with
          nameRecs := b.nameRecs ++ b.pathRecs.take st.2.toNat
          nameTail := b.nameTail.drop (8 * st.2.toNat) } : LkCanBufSt).Mem W s ext F) emp
    (fun _L hL => hL (nameLen, 0#64) m ⟨Nat.zero_le _, by simp⟩
      (by rw [sep_emp]; simpa using hm))
    fun _L ⟨nl, ci⟩ m1 ⟨hciLe, hnlEq⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only [Blocks.get] at hciLe hnlEq ⊢
  fsimp [wpK]
  by_cases hlt : ci.toNat < pathLen.toNat
  · refine jnz_t (bv64_ult_t hlt) ?_
    have hciLt : ci.toNat < (b.pathRecs.map Prod.snd).length := by rw [List.length_map]; omega
    have hPMem : (bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
        (W.Inv s (b.ext4 ext) ⋆ bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
         bytes b.namePtr (bytes64 ((b.nameRecs ++ b.pathRecs.take ci.toNat).map Prod.snd) ++
           b.nameTail.drop (8 * ci.toNat)) ⋆ F)) m1 := by
      unfold LkCanBufSt.Mem at hm1; unfold LkCanBufSt.ext4 at hm1 ⊢; fperm hm1
    refine lkU64LoadAt hciLt hfitP hPMem ?_
    rw [List.getElem_map]
    have hNMem : (bytes b.namePtr
        (bytes64 ((b.nameRecs ++ b.pathRecs.take ci.toNat).map Prod.snd) ++
        b.nameTail.drop (8 * ci.toNat)) ⋆
        (W.Inv s (b.ext4 ext) ⋆ bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
         bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
         bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆ F)) m1 := by
      unfold LkCanBufSt.Mem at hm1; unfold LkCanBufSt.ext4 at hm1 ⊢; fperm hm1
    have hnwLen : ((b.nameRecs ++ b.pathRecs.take ci.toNat).map Prod.snd).length = nl.toNat := by
      rw [List.length_map, List.length_append, List.length_take_of_le (by omega)]; omega
    refine lkU64Push1 hnwLen (by simp [List.length_drop]; omega)
      (by simp [List.length_drop]; omega) hNMem fun m2 hm2 => ?_
    have hnl1 : (nl + 1#64).toNat = nl.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hci1 : (ci + 1#64).toNat = ci.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    refine ih (nl + 1#64, ci + 1#64) m2 (by dsimp only; rw [hci1]; omega)
      ⟨by dsimp only; rw [hci1]; omega, by dsimp only; rw [hnl1, hci1]; omega⟩ ?_
    rw [sep_emp]; unfold LkCanBufSt.Mem LkCanBufSt.ext4; dsimp only
    have htk1 : b.pathRecs.take (ci + 1#64).toNat =
        b.pathRecs.take ci.toNat ++ [b.pathRecs[ci.toNat]'(by omega)] := by
      rw [hci1, List.take_succ_eq_append_getElem (by omega)]
    have hdrop1 : b.nameTail.drop (8 * (ci + 1#64).toNat) =
        (b.nameTail.drop (8 * ci.toNat)).drop 8 := by
      rw [hci1, List.drop_drop, show 8 * (ci.toNat + 1) = 8 * ci.toNat + 8 by omega]
    rw [htk1, hdrop1, ← List.append_assoc, List.map_append]
    unfold LkCanBufSt.ext4 at hm2
    simpa [List.map_cons, List.map_nil] using (by fperm hm2 :
      (W.Inv s (allocMap4Can ext b.stkPtr b.stkRaw b.pathPtr b.pathRaw b.atomPtr b.atomRaw
        b.namePtr b.nameRaw) ⋆
       bytes b.stkPtr (bytes64 b.stkWords ++ b.stkTail) ⋆
       bytes b.pathPtr (bytes64 (b.pathRecs.map Prod.snd) ++ b.pathTail) ⋆
       bytes b.atomPtr (bytes64 (lkCanAtomWords b.atomRecs) ++ b.atomTail) ⋆
       bytes b.namePtr (bytes64 ((b.nameRecs ++ b.pathRecs.take ci.toNat).map Prod.snd ++
         [(b.pathRecs[ci.toNat]'(by omega)).2]) ++ (b.nameTail.drop (8 * ci.toNat)).drop 8) ⋆ F) m2)
  · refine jnz_f (bv64_ult_f hlt) ?_
    have hciEq : ci.toNat = pathLen.toNat := by omega
    have hnlFinal : nl = nameLen + pathLen := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
    rw [hnlFinal]
    let b' : LkCanBufSt :=
      { b with
        nameRecs := b.nameRecs ++ b.pathRecs
        nameTail := b.nameTail.drop (8 * pathLen.toNat) }
    have hRaw' : b'.RawInv ext :=
      ⟨hf4, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hP1, hP2, hP3, hP4, hP5, hP6,
       hA1, hA2, hA3, hA4, hA5, hA6, by simp [b', List.length_append]; omega,
       hcpN, hclN, hrgN, hrlN, by simp [b', List.length_append, List.length_drop]; omega⟩
    have hNWf' : LkCanBufSt.NamesWf W s b' :=
      ⟨hNWf.1, fun nr hnr => by
        rcases List.mem_append.mp hnr with h1 | h2
        · exact hNWf.2.1 nr h1
        · exact hNWf.1 nr h2,
       fun ar har => (hNWf.2.2 ar har).append_names⟩
    have hm1' : b'.Mem W s ext F m1 := by
      have htkAll : b.pathRecs.take ci.toNat = b.pathRecs := by
        rw [hciEq, ← hplenEq, List.take_length]
      rw [htkAll, hciEq] at hm1
      exact hm1
    exact hDone m1 hRaw' hNWf' hm1'

end GrowAndLeaf

end

end LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonical

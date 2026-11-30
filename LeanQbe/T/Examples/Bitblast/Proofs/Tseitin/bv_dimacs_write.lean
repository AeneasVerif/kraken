/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dimacs_write
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_dec_len
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_lit_bytes
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_lit
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_dimacs_hdr
public import LeanQbe.T.Examples.Bitblast.Spec.Tseitin.bv_write_clause_end
public import LeanQbe.T.Examples.Bitblast.Src.Tseitin
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# WP Soundness Proof for `bv_dimacs_write` (`Proofs.Tseitin.bv_dimacs_write`)

Proves `bv_dimacs_write_wp` (`Γ`-parametric `Func.wp` soundness for `bv_dimacs_write`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.C0Step
open LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Tseitin

@[local framecalc ←] private theorem bytes_append_fc (a : BitVec 64) (xs ys : List UInt8)
    (hfit : FC.Later (xs.length + ys.length ≤ 2 ^ 64)) (m : Mem 64)
    (h : (bytes a xs ⋆ bytes (a + BitVec.ofNat 64 xs.length) ys) m) :
    bytes a (xs ++ ys) m :=
  FC.bytes_append_imp a xs ys hfit m h

@[local c0_load] private theorem c0_load_bvHdr_work_base {h : BitVec 64} {hdr : BVHdrState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bvHdrMem h hdr ⋆ R) m) :
    loadVal m i64 h = some hdr.work_base := by
  have hm' : (array64 h hdr.u64s ⋆ (array (t := i32) (h + 80#64) hdr.u32s ⋆ R)) m := by
    unfold bvHdrMem at hm; framecalc
  rw [show h = h + BitVec.ofNat 64 (8 * 0) from by bv_omega]
  simpa [BVHdrState.u64s] using loadVal_array64 (i := 0) (by simp [BVHdrState.u64s]) hm'

@[local c0_load] private theorem c0_load_bvHdr_work_end {h : BitVec 64} {hdr : BVHdrState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bvHdrMem h hdr ⋆ R) m) :
    loadVal m i64 (h + 8#64) = some hdr.work_end := by
  have hm' : (array64 h hdr.u64s ⋆ (array (t := i32) (h + 80#64) hdr.u32s ⋆ R)) m := by
    unfold bvHdrMem at hm; framecalc
  rw [show h + 8#64 = h + BitVec.ofNat 64 (8 * 1) from by bv_omega]
  simpa [BVHdrState.u64s] using loadVal_array64 (i := 1) (by simp [BVHdrState.u64s]) hm'

@[local c0_load] private theorem c0_load_bvHdr_aig_ptr {h : BitVec 64} {hdr : BVHdrState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bvHdrMem h hdr ⋆ R) m) :
    loadVal m i64 (h + 24#64) = some hdr.aig_ptr := by
  have hm' : (array64 h hdr.u64s ⋆ (array (t := i32) (h + 80#64) hdr.u32s ⋆ R)) m := by
    unfold bvHdrMem at hm; framecalc
  rw [show h + 24#64 = h + BitVec.ofNat 64 (8 * 3) from by bv_omega]
  simpa [BVHdrState.u64s] using loadVal_array64 (i := 3) (by simp [BVHdrState.u64s]) hm'

@[local c0_load] private theorem c0_load_bvHdr_marks_ptr {h : BitVec 64} {hdr : BVHdrState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bvHdrMem h hdr ⋆ R) m) :
    loadVal m i64 (h + 64#64) = some hdr.marks_ptr := by
  have hm' : (array64 h hdr.u64s ⋆ (array (t := i32) (h + 80#64) hdr.u32s ⋆ R)) m := by
    unfold bvHdrMem at hm; framecalc
  rw [show h + 64#64 = h + BitVec.ofNat 64 (8 * 8) from by bv_omega]
  simpa [BVHdrState.u64s] using loadVal_array64 (i := 8) (by simp [BVHdrState.u64s]) hm'

@[local c0_load] private theorem c0_load_bvHdr_num_atoms {h : BitVec 64} {hdr : BVHdrState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bvHdrMem h hdr ⋆ R) m) :
    loadVal m i32 (h + 96#64) = some hdr.num_atoms := by
  have hm' : (array (t := i32) (h + 80#64) hdr.u32s ⋆ (array64 h hdr.u64s ⋆ R)) m := by
    unfold bvHdrMem at hm; framecalc
  rw [show h + 96#64 = (h + 80#64) + BitVec.ofNat 64 (i32.bytes * 4) from by
    change h + 96#64 = (h + 80#64) + 16#64; bv_omega]
  simpa [BVHdrState.u32s] using loadVal_array (i := 4) (by decide) (by simp [BVHdrState.u32s]) hm'

@[local c0_load] private theorem c0_load_bvHdr_aig_len {h : BitVec 64} {hdr : BVHdrState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bvHdrMem h hdr ⋆ R) m) :
    loadVal m i32 (h + 100#64) = some hdr.aig_len := by
  have hm' : (array (t := i32) (h + 80#64) hdr.u32s ⋆ (array64 h hdr.u64s ⋆ R)) m := by
    unfold bvHdrMem at hm; framecalc
  rw [show h + 100#64 = (h + 80#64) + BitVec.ofNat 64 (i32.bytes * 5) from by
    change h + 100#64 = (h + 80#64) + 20#64; bv_omega]
  simpa [BVHdrState.u32s] using loadVal_array (i := 5) (by decide) (by simp [BVHdrState.u32s]) hm'

@[local c0_load] private theorem c0_load_bytes_u32 {a : BitVec 64} {i : BitVec 32}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a bs ⋆ R) m) (hi : i.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    loadVal m i8 (a + i.setWidth 64) = some (BitVec.ofNat 8 bs[i.toNat].toNat) := by
  have heq : i.setWidth 64 = BitVec.ofNat 64 i.toNat := BitVec.eq_of_toNat_eq <| by
    have := i.isLt; simp
  rw [heq]; exact load_bytes_at hi hlen hm

@[local c0_load] private theorem c0_load_array64_u32_mul8_dw {a : BitVec 64} {i : BitVec 32}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 a xs ⋆ R) m) (hi : i.toNat < xs.length) :
    loadVal m i64 (a + i.setWidth 64 * 8#64) = some (xs[i.toNat]'hi) := by
  have heq : i.setWidth 64 * 8#64 = BitVec.ofNat 64 (8 * i.toNat) := BitVec.eq_of_toNat_eq <| by
    have := i.isLt
    simp [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : 8 * i.toNat < 2 ^ 64), Nat.mul_comm]
  rw [heq]; exact loadVal_array64 hi hm

private def oomRet {V L} (h : V i64) : Expr V L [Ty.bool] :=
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 120#64, ())⟩ fun p1 =>
  Expr.store (t := i32) (Arg.imm 1#32) (Arg.var p1.1) (
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 72#64, ())⟩ fun p2 =>
  Expr.store (t := i64) (Arg.imm 0#64) (Arg.var p2.1) (
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 124#64, ())⟩ fun p3 =>
  Expr.store (t := i32) (Arg.imm 0#32) (Arg.var p3.1)
    (Expr.ret (Arg.imm (t := Ty.bool) false, ()))))

private theorem wp_oomRet {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (h : BitVec 64) (hdr : BVHdrState) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bvHdrMem h hdr ⋆ R) m)
    (hQ : ∀ hdr' : BVHdrState, ∀ m', (bvHdrMem h hdr' ⋆ R) m' → Q (false, ()) m') :
    wp Γ Q X (oomRet h) m := by
  unfold oomRet
  unfold bvHdrMem BVHdrState.u64s BVHdrState.u32s at hm
  let hdr' : BVHdrState := { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 }
  sym =>
    fsteps
    ftactic =>
      refine hQ hdr' _ ?_
      unfold bvHdrMem BVHdrState.u64s BVHdrState.u32s
      framecalc

private theorem wp_maxUpdate {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Val i32) (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (max a.toNat b.toNat), ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons k Blocks.nil) fun Js =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 Ty.bool rfl, (Arg.var a, Arg.var b, ())⟩ fun c =>
        Expr.jnz (Arg.var c.1)
          (Expr.jump Js.1 (Arg.var a, ())) (Expr.jump Js.1 (Arg.var b, ()))) m := by
  refine wp_join_state (ts := [i32]) (α := Unit)
    (fun _ => (BitVec.ofNat 32 (max a.toNat b.toNat), ()))
    (fun _ m' => m' = m)
    (fun _ _ _ hm' => hm' ▸ hk)
    (fun J hJ => by
      c0_hstraight
      by_cases hab : b.toNat < a.toNat
      · refine wp_jnz_true (decide_eq_true hab) ?_
        have heq : a = BitVec.ofNat 32 (max a.toNat b.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [Nat.max_eq_left (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt]
        change J (a, ()) m
        rw [heq]; exact hJ () m rfl
      · refine wp_jnz_false (decide_eq_false hab) ?_
        have heq : b = BitVec.ofNat 32 (max a.toNat b.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [Nat.max_eq_right (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt]
        change J (b, ()) m
        rw [heq]; exact hJ () m rfl)

private theorem wp_writeLitGrow {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (base cur : BitVec 64) (pref : List UInt8) (lit : BitVec 32) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + (encodeDimacsLit (litToDimacs { toBitVec := lit })).length ≤ 2 ^ 64)
    (hfit : cur.toNat +
      ((encodeDimacsLit (litToDimacs { toBitVec := lit })).length + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆
        region cur ((encodeDimacsLit (litToDimacs { toBitVec := lit })).length + restLen) ⋆
        R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (bytes base (pref ++ encodeDimacsLit (litToDimacs { toBitVec := lit })) ⋆
        region (cur + BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := lit })).length)
          restLen ⋆ R) m' →
      wp Γ Q X (k (cur + BitVec.ofNat 64
        (encodeDimacsLit (litToDimacs { toBitVec := lit })).length, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var cur, Arg.var lit, ()) k) m := by
  have hfit_split :
      (encodeDimacsLit (litToDimacs { toBitVec := lit })).length + restLen ≤ 2 ^ 64 := by
    omega
  rw [region_split hfit_split] at hm
  c0_call hWriteLit
  refine ⟨_, (by change cur.toNat + (encodeDimacsLit _).length < 2 ^ 64; omega),
    (by framecalc using hm), fun m' hm' => ?_⟩
  dsimp only
  apply hk m'
  rw [hcur] at hm' ⊢
  rw [ptr_add_ofNat]
  change (bytes base (pref ++ encodeDimacsLit (litToDimacs { toBitVec := lit })) ⋆
    region (base + BitVec.ofNat 64 (pref.length +
      (encodeDimacsLit (litToDimacs { toBitVec := lit })).length)) restLen ⋆ R) m'
  rw [← ptr_add_ofNat]
  framecalc using hm'

private theorem wp_writeEndGrow {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + 2 ≤ 2 ^ 64)
    (hfit : cur.toNat + (2 + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur (2 + restLen) ⋆ R) m)
    (k : Tup Val [i64] → Expr Val Cont rs)
    (hk : ∀ m', (bytes base (pref ++ [asciiZero, asciiNewline]) ⋆
        region (cur + 2#64) restLen ⋆ R) m' →
      wp Γ Q X (k (cur + 2#64, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var cur, ()) k) m := by
  rw [region_split (n1 := 2) (n2 := restLen) (by omega)] at hm
  c0_call hWriteEnd
  refine ⟨_, (by omega), (by framecalc using hm), fun m' hm' => ?_⟩
  dsimp only
  apply hk m'
  rw [hcur] at hm' ⊢
  framecalc using hm'

private theorem bv64_shl_toNat {n k : Nat} (hk : k < 64) (hlt : n * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 n <<< BitVec.ofNat 64 k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hle : n ≤ n * 2 ^ k := Nat.le_mul_of_pos_right n hp
  change (BitVec.ofNat 64 n <<< (BitVec.ofNat 64 k).toNat).toNat = _
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]

private theorem bv32_lsr1_toNat (x : UInt32) :
    (x.toBitVec >>> (1 : Nat)).toNat = (x >>> 1).toNat := rfl

private theorem bv32_lsr1_bv_toNat (x : UInt32) :
    (x.toBitVec >>> 1#32).toNat = (x >>> 1).toNat := rfl

private theorem wp_storeHdrDimacsRet {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (h start : BitVec 64) (len32 : BitVec 32) (hdr : BVHdrState) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bvHdrMem h hdr ⋆ R) m)
    (hQ : ∀ hdr' : BVHdrState, hdr'.dimacs_start = start → hdr'.dimacs_len = len32 →
      ∀ m', (bvHdrMem h hdr' ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 72#64, ())⟩ fun p1 =>
       Expr.store (t := i64) (Arg.var start) (Arg.var p1.1) (
       Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 124#64, ())⟩ fun p2 =>
       Expr.store (t := i32) (Arg.var len32) (Arg.var p2.1)
         (Expr.ret (Arg.imm (t := Ty.bool) true, ())))) m := by
  unfold bvHdrMem BVHdrState.u64s BVHdrState.u32s at hm
  let hdr' : BVHdrState := { hdr with dimacs_start := start, dimacs_len := len32 }
  sym =>
    fsteps
    ftactic =>
      refine hQ hdr' rfl rfl _ ?_
      unfold bvHdrMem BVHdrState.u64s BVHdrState.u32s
      framecalc

private theorem wp_storeHdrDimacsTail {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (h start len64 : BitVec 64) (hdr : BVHdrState) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bvHdrMem h hdr ⋆ R) m)
    (hQ : ∀ hdr' : BVHdrState, hdr'.dimacs_start = start →
      hdr'.dimacs_len = len64.setWidth 32 → ∀ m', (bvHdrMem h hdr' ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 72#64, ())⟩ fun p1 =>
       Expr.store (t := i64) (Arg.var start) (Arg.var p1.1)
         (Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var len64, ())⟩ fun p2 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 124#64, ())⟩ fun p3 =>
          Expr.store (t := i32) (Arg.var p2.1) (Arg.var p3.1)
            (Expr.ret (Arg.imm (t := Ty.bool) true, ())))) m := by
  unfold bvHdrMem BVHdrState.u64s BVHdrState.u32s at hm
  let hdr' : BVHdrState := { hdr with dimacs_start := start, dimacs_len := len64.setWidth 32 }
  sym =>
    fsteps
    ftactic =>
      refine hQ hdr' rfl rfl _ ?_
      unfold bvHdrMem BVHdrState.u64s BVHdrState.u32s
      framecalc

private def root0Body {V L} (h : V i64) : Expr V L [Ty.bool] :=
  Expr.load i64 (Arg.var h) fun wb =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var wb, Arg.imm 128#64, ())⟩ fun floor0 =>
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => oomRet h) Blocks.nil) fun Js =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 8#64, ())⟩ fun p =>
  Expr.load i64 (Arg.var p.1) fun we1 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool rfl, (Arg.var we1, Arg.var floor0.1, ())⟩ fun c1 =>
  Expr.jnz (Arg.var c1.1) (Expr.jump Js.1 ()) (
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 8#64, ())⟩ fun p =>
  Expr.load i64 (Arg.var p.1) fun we2 =>
  Expr.let_ ⟨OpCode.sub i64, (Arg.var we2, Arg.var floor0.1, ())⟩ fun rem =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, (Arg.imm 12#64, Arg.var rem.1, ())⟩ fun c2 =>
  Expr.jnz (Arg.var c2.1) (Expr.jump Js.1 ()) (
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 8#64, ())⟩ fun p =>
  Expr.load i64 (Arg.var p.1) fun we3 =>
  Expr.let_ ⟨OpCode.sub i64, (Arg.var we3, Arg.imm 12#64, ())⟩ fun start0 =>
  Expr.call (as := [i64, i32, i32]) (bs := [i64]) "bv_write_dimacs_hdr"
    (Arg.var start0.1, Arg.imm 0#32, Arg.imm 1#32, ()) fun p10 =>
  Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p10.1, ()) fun _ =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 72#64, ())⟩ fun p1 =>
  Expr.store (t := i64) (Arg.var start0.1) (Arg.var p1.1) (
  Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 124#64, ())⟩ fun p2 =>
  Expr.store (t := i32) (Arg.imm 12#32) (Arg.var p2.1)
    (Expr.ret (Arg.imm (t := Ty.bool) true, ())))))

private theorem wp_root0Body {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (workBase : BitVec 64) (avail : Nat) (hdr : BVHdrState)
    (g : Aig) (marks : Array Bool) (R : Mem 64 → Prop) (m : Mem 64)
    (hfit : workBase.toNat + avail < 2 ^ 64) (hav : 128 ≤ avail)
    (hwb : hdr.work_base = workBase) (hwe : hdr.work_end = workBase + BitVec.ofNat 64 avail)
    (hm : (bvHdrMem workBase hdr ⋆ region (workBase + 128#64) (avail - 128) ⋆ R) m)
    (hpost : let cnf := tseitin g marks (UInt32.ofBitVec 0#32)
      let dbs := encodeDimacs cnf
      ∀ (ret : Bool) (hdr' : BVHdrState) (m' : Mem 64),
        (ret = true →
          ValidDimacsCnf cnf ∧ hdr'.dimacs_start.toNat + dbs.length = workBase.toNat + avail ∧
            hdr'.dimacs_len.toNat = dbs.length ∧ workBase.toNat + 128 ≤ hdr'.dimacs_start.toNat ∧
            (bvHdrMem workBase hdr' ⋆
              region (workBase + 128) (hdr'.dimacs_start.toNat - (workBase.toNat + 128)) ⋆
              bytes hdr'.dimacs_start dbs ⋆ R) m' →
          Q (true, ()) m') ∧
        (ret = false →
          (bvHdrMem workBase hdr' ⋆ region (workBase + 128) (avail - 128) ⋆ R) m' →
          Q (false, ()) m')) :
    wp Γ Q X (root0Body workBase) m := by
  unfold root0Body
  c0_hstraight
  rw [hwb]
  refine wp_join0
    (fun m' => (bvHdrMem workBase hdr ⋆ region (workBase + 128#64) (avail - 128) ⋆ R) m')
    (fun _ m' hm' => wp_oomRet workBase hdr (region (workBase + 128#64) (avail - 128) ⋆ R) m'
      (by framecalc) fun hdr' m'' hm'' =>
        (hpost false hdr' m'').2 rfl (by framecalc))
    (fun Joom hJoom => ?_)
  c0_hstraight
  simp only [hwe]
  have hnot_lt : decide ((workBase + BitVec.ofNat 64 avail).toNat <
      (workBase + 128#64).toNat) = false := by
    have h1 := bv64_add_ofNat_toNat hfit
    have h2 : (workBase + 128#64).toNat = workBase.toNat + 128 :=
      bv64_add_ofNat_toNat (by omega)
    rw [h1, h2]; exact decide_eq_false (by omega)
  refine wp_jnz_false hnot_lt ?_
  c0_hstraight
  simp only [hwe]
  have hrem_eq : (workBase + BitVec.ofNat 64 avail - (workBase + 128#64)).toNat = avail - 128 := by
    have h1 := bv64_add_ofNat_toNat hfit
    have h2 : (workBase + 128#64).toNat = workBase.toNat + 128 :=
      bv64_add_ofNat_toNat (by omega)
    rw [bv64_sub_toNat (by rw [h1, h2]; omega), h1, h2]; omega
  by_cases hrem : avail - 128 < 12
  · have hc2 : (workBase + BitVec.ofNat 64 avail - (workBase + 128#64)).ult 12#64 = true := by
      change decide ((workBase + BitVec.ofNat 64 avail - (workBase + 128#64)).toNat < 12) = true
      rw [hrem_eq]; exact decide_eq_true hrem
    exact wp_jnz_true hc2 (hJoom m hm)
  · have hc2 : (workBase + BitVec.ofNat 64 avail - (workBase + 128#64)).ult 12#64 = false := by
      change decide ((workBase + BitVec.ofNat 64 avail - (workBase + 128#64)).toNat < 12) = false
      rw [hrem_eq]; exact decide_eq_false hrem
    refine wp_jnz_false hc2 ?_
    c0_hstraight
    simp only [hwe]
    let start0 := workBase + BitVec.ofNat 64 avail - 12#64
    have hstart0_eq : start0.toNat = workBase.toNat + avail - 12 := by
      have h1 := bv64_add_ofNat_toNat hfit
      rw [bv64_sub_toNat (by rw [h1]; change 12 ≤ _; omega), h1]; rfl
    have hsplit_av : avail - 128 = (start0.toNat - (workBase.toNat + 128)) + (10 + 2) := by omega
    have hsp : region (workBase + 128#64) (avail - 128) =
        (region (workBase + 128#64) (start0.toNat - (workBase.toNat + 128)) ⋆
          region start0 10 ⋆ region (start0 + 10#64) 2) := by
      rw [hsplit_av, region_split (by omega), region_split (by omega)]
      have heq1 : (workBase + 128#64) + BitVec.ofNat 64 (start0.toNat - (workBase.toNat + 128)) =
          start0 := by
        apply BitVec.eq_of_toNat_eq
        have h1 : (workBase + 128#64).toNat = workBase.toNat + 128 :=
          bv64_add_ofNat_toNat (by omega)
        rw [bv64_add_ofNat_toNat (by rw [h1]; omega), h1, hstart0_eq]; omega
      rw [heq1, sep_assoc]
    rw [hsp] at hm
    let hdrBytes := dimacsHeaderPrefix ++ natToBytes 0 ++ [asciiSpace] ++
      natToBytes 1 ++ [asciiNewline]
    have hhdr_len : hdrBytes.length = 10 := by
      simp [hdrBytes, dimacsHeaderPrefix, natToBytes_lt_10]
    c0_call hWriteHdr
    refine ⟨_, (by change start0.toNat + hdrBytes.length < 2 ^ 64; rw [hhdr_len]; omega),
      (by change (region start0 hdrBytes.length ⋆ _) m; rw [hhdr_len]; framecalc),
      fun m1 hm1 => ?_⟩
    dsimp only
    c0_call hWriteEnd
    refine ⟨_, (by
        have hlen10 : (dimacsHeaderPrefix ++ natToBytes 0 ++ [asciiSpace] ++
            natToBytes 1 ++ [asciiNewline]).length = 10 := hhdr_len
        rw [hlen10]; bv_omega),
      (by framecalc using hm1), fun m2 hm2 => ?_⟩
    dsimp only
    have henc0 := encodeDimacs_root0 g marks
    have hvalid0 : ValidDimacsCnf (tseitin g marks (UInt32.ofBitVec 0#32)) := by
      apply validDimacs_tseitin_of_counts marks
      · rw [cnfMaxVar_root0]; decide
      · simp [tseitin, Std.Sat.CNF.add, Std.Sat.CNF.empty]; decide
    have hbytes_eq : hdrBytes ++ [asciiZero, asciiNewline] =
        encodeDimacs (tseitin g marks (UInt32.ofBitVec 0#32)) := by
      rw [henc0]; simp [hdrBytes, List.append_assoc]
    have hm2_bytes : (bvHdrMem workBase hdr ⋆
        (region (workBase + 128#64) (start0.toNat - (workBase.toNat + 128)) ⋆
        bytes start0 (encodeDimacs (tseitin g marks (UInt32.ofBitVec 0#32))) ⋆ R)) m2 := by
      rw [← hbytes_eq]
      framecalc using hm2
    exact wp_storeHdrDimacsRet workBase start0 12#32 hdr
      (region (workBase + 128#64) (start0.toNat - (workBase.toNat + 128)) ⋆
        bytes start0 (encodeDimacs (tseitin g marks (UInt32.ofBitVec 0#32))) ⋆ R)
      m2 hm2_bytes fun hdr' hs hl m3 hm3 =>
        (hpost true hdr' m3).1 rfl
          ⟨hvalid0,
            by rw [hs, hstart0_eq, henc0]; simp [dimacsHeaderPrefix, natToBytes_lt_10]; omega,
            by rw [hl, henc0]; simp [dimacsHeaderPrefix, natToBytes_lt_10],
            by rw [hs, hstart0_eq]; omega,
            by rw [hs]; framecalc using hm3⟩

private theorem wp_writeClause1 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (l1 : BitVec 32) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length + 2) ≤ 2 ^ 64)
    (hfit : cur.toNat +
      (((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length + 2) + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur
      (((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length + 2) + restLen) ⋆ R) m)
    (cont : Tup Val [i64] → Expr Val Cont rs)
    (hk : let cb := encodeDimacsLit (litToDimacs { toBitVec := l1 }) ++ [asciiZero, asciiNewline]
      ∀ m', (bytes base (pref ++ cb) ⋆
        region (base + BitVec.ofNat 64 (pref ++ cb).length) restLen ⋆ R) m' →
        wp Γ Q X (cont (base + BitVec.ofNat 64 (pref ++ cb).length, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var cur, Arg.var l1, ())
      fun (p1 : Tup Val [i64]) =>
        Expr.call (as := [i64]) "bv_write_clause_end" (Arg.var p1.fst, ()) cont) m := by
  let lb1 := encodeDimacsLit (litToDimacs { toBitVec := l1 })
  dsimp only [lb1] at hk ⊢; rw [Nat.add_assoc] at hm hfit
  refine wp_writeLitGrow hWriteLit base cur pref l1 (2 + restLen) R m hcur
    (by omega) (by omega) hm _ fun m1 hm1 => ?_
  have hcur1 : cur + BitVec.ofNat 64 lb1.length = base + BitVec.ofNat 64 (pref ++ lb1).length := by
    rw [hcur, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append]
  have hcur1_nat : (cur + BitVec.ofNat 64 lb1.length).toNat = cur.toNat + lb1.length := by
    dsimp only [lb1]; rw [bv64_add_ofNat_toNat (by omega)]
  refine wp_writeEndGrow hWriteEnd base (cur + BitVec.ofNat 64 lb1.length) (pref ++ lb1) restLen R
    m1 hcur1 (by dsimp only [lb1]; simp only [List.length_append]; omega)
    (by dsimp only [lb1] at hcur1_nat ⊢; rw [hcur1_nat]; omega) hm1 _ fun m2 hm2 => ?_
  have hcb_len : (pref ++ (lb1 ++ [asciiZero, asciiNewline])).length =
      (pref ++ lb1).length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hcur2 : (cur + BitVec.ofNat 64 lb1.length + 2#64) =
      base + BitVec.ofNat 64 (pref ++ (lb1 ++ [asciiZero, asciiNewline])).length := by
    rw [hcur1, BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      ← BitVec.ofNat_add, ← hcb_len]
  rw [hcur2]; rw [hcur2, List.append_assoc] at hm2; exact hk m2 hm2

private theorem wp_writeClause2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (l1 l2 : BitVec 32) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + ((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l2 })).length + 2)) ≤ 2 ^ 64)
    (hfit : cur.toNat + (((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l2 })).length + 2)) + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆
      region cur (((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l2 })).length + 2)) + restLen) ⋆ R) m)
    (cont : Tup Val [i64] → Expr Val Cont rs)
    (hk : let cb := encodeDimacsLit (litToDimacs { toBitVec := l1 }) ++
            encodeDimacsLit (litToDimacs { toBitVec := l2 }) ++ [asciiZero, asciiNewline]
      ∀ m', (bytes base (pref ++ cb) ⋆
        region (base + BitVec.ofNat 64 (pref ++ cb).length) restLen ⋆ R) m' →
        wp Γ Q X (cont (base + BitVec.ofNat 64 (pref ++ cb).length, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var cur, Arg.var l1, ())
      fun (p1 : Tup Val [i64]) =>
        Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var p1.fst, Arg.var l2, ())
          fun (p2 : Tup Val [i64]) =>
            Expr.call (as := [i64]) "bv_write_clause_end" (Arg.var p2.fst, ()) cont) m := by
  let lb1 := encodeDimacsLit (litToDimacs { toBitVec := l1 })
  let lb2 := encodeDimacsLit (litToDimacs { toBitVec := l2 })
  dsimp only [lb1, lb2] at hk ⊢; rw [Nat.add_assoc] at hm hfit
  refine wp_writeLitGrow hWriteLit base cur pref l1 ((lb2.length + 2) + restLen) R m hcur
    (by omega) (by omega) hm _ fun m1 hm1 => ?_
  have hcur1 : cur + BitVec.ofNat 64 lb1.length = base + BitVec.ofNat 64 (pref ++ lb1).length := by
    rw [hcur, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append]
  have hcur1_nat : (cur + BitVec.ofNat 64 lb1.length).toNat = cur.toNat + lb1.length := by
    dsimp only [lb1]; rw [bv64_add_ofNat_toNat (by omega)]
  refine wp_writeClause1 hWriteLit hWriteEnd base (cur + BitVec.ofNat 64 lb1.length) (pref ++ lb1)
    l2 restLen R m1 hcur1 (by dsimp only [lb1, lb2]; simp only [List.length_append]; omega)
    (by dsimp only [lb1, lb2] at hcur1_nat ⊢; rw [hcur1_nat]; omega) hm1 cont fun m2 hm2 => ?_
  simp only [List.append_assoc] at hk hm2 ⊢; exact hk m2 hm2

private theorem wp_writeClause3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (l1 l2 l3 : BitVec 32) (restLen : Nat)
    (R : Mem 64 → Prop) (m : Mem 64) (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + ((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l2 })).length +
       ((encodeDimacsLit (litToDimacs { toBitVec := l3 })).length + 2))) ≤ 2 ^ 64)
    (hfit : cur.toNat + (((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l2 })).length +
       ((encodeDimacsLit (litToDimacs { toBitVec := l3 })).length + 2))) + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆
      region cur (((encodeDimacsLit (litToDimacs { toBitVec := l1 })).length +
      ((encodeDimacsLit (litToDimacs { toBitVec := l2 })).length +
       ((encodeDimacsLit (litToDimacs { toBitVec := l3 })).length + 2))) + restLen) ⋆ R) m)
    (cont : Tup Val [i64] → Expr Val Cont rs)
    (hk : let cb := encodeDimacsLit (litToDimacs { toBitVec := l1 }) ++
            encodeDimacsLit (litToDimacs { toBitVec := l2 }) ++
            encodeDimacsLit (litToDimacs { toBitVec := l3 }) ++ [asciiZero, asciiNewline]
      ∀ m', (bytes base (pref ++ cb) ⋆
        region (base + BitVec.ofNat 64 (pref ++ cb).length) restLen ⋆ R) m' →
        wp Γ Q X (cont (base + BitVec.ofNat 64 (pref ++ cb).length, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var cur, Arg.var l1, ())
      fun (p1 : Tup Val [i64]) =>
        Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var p1.fst, Arg.var l2, ())
          fun (p2 : Tup Val [i64]) =>
            Expr.call (as := [i64, i32]) "bv_write_lit" (Arg.var p2.fst, Arg.var l3, ())
              fun (p3 : Tup Val [i64]) =>
                Expr.call (as := [i64]) "bv_write_clause_end" (Arg.var p3.fst, ()) cont) m := by
  let lb1 := encodeDimacsLit (litToDimacs { toBitVec := l1 })
  let lb2 := encodeDimacsLit (litToDimacs { toBitVec := l2 })
  let lb3 := encodeDimacsLit (litToDimacs { toBitVec := l3 })
  dsimp only [lb1, lb2, lb3] at hk ⊢; rw [Nat.add_assoc] at hm hfit
  refine wp_writeLitGrow hWriteLit base cur pref l1 ((lb2.length + (lb3.length + 2)) + restLen)
    R m hcur (by omega) (by omega) hm _ fun m1 hm1 => ?_
  have hcur1 : cur + BitVec.ofNat 64 lb1.length = base + BitVec.ofNat 64 (pref ++ lb1).length := by
    rw [hcur, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append]
  have hcur1_nat : (cur + BitVec.ofNat 64 lb1.length).toNat = cur.toNat + lb1.length := by
    dsimp only [lb1]; rw [bv64_add_ofNat_toNat (by omega)]
  refine wp_writeClause2 hWriteLit hWriteEnd base (cur + BitVec.ofNat 64 lb1.length) (pref ++ lb1)
    l2 l3 restLen R m1 hcur1 (by dsimp only [lb1, lb2, lb3]; simp only [List.length_append]; omega)
    (by dsimp only [lb1, lb2, lb3] at hcur1_nat ⊢; rw [hcur1_nat]; omega) hm1 cont fun m2 hm2 => ?_
  simp only [List.append_assoc] at hk hm2 ⊢; exact hk m2 hm2

private theorem wp_oomJoin {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (workBase : BitVec 64) (avail : Nat) (hdr : BVHdrState) (R : Mem 64 → Prop) (m : Mem 64)
    (hfail : ∀ hdr' : BVHdrState, ∀ m',
      (bvHdrMem workBase hdr' ⋆ region (workBase + 128) (avail - 128) ⋆ R) m' → Q (false, ()) m')
    {k : Tup Cont [[]] → Expr Val Cont [Ty.bool]}
    (hk : ∀ J : Cont [],
      (∀ m', (bvHdrMem workBase hdr ⋆ region (workBase + 128#64) (avail - 128) ⋆ R) m' → J () m') →
      wp Γ Q X (k (J, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => oomRet workBase) Blocks.nil) k)
      m :=
  wp_join0 (fun m' => (bvHdrMem workBase hdr ⋆ region (workBase + 128#64) (avail - 128) ⋆ R) m')
    (fun _ m' hm' => wp_oomRet workBase hdr (region (workBase + 128#64) (avail - 128) ⋆ R) m'
      (by framecalc using hm') fun hdr' m'' hm'' => hfail hdr' m'' (by framecalc using hm'')) hk

private theorem wp_writeAndClause3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (v63 l0 l1 : BitVec 32)
    (restLen : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length +
      ((encodeDimacsLit (litToDimacs { toBitVec := v63 })).length +
       (encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length +
       (encodeDimacsLit (litToDimacs { toBitVec := l1 ^^^ 1#32 })).length + 2) ≤ 2 ^ 64)
    (hfit : cur.toNat +
      (((encodeDimacsLit (litToDimacs { toBitVec := v63 })).length +
        (encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length +
        (encodeDimacsLit (litToDimacs { toBitVec := l1 ^^^ 1#32 })).length + 2) + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur
      (((encodeDimacsLit (litToDimacs { toBitVec := v63 })).length +
        (encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length +
        (encodeDimacsLit (litToDimacs { toBitVec := l1 ^^^ 1#32 })).length + 2) + restLen) ⋆ R) m)
    (cont : Tup Val [i64] → Expr Val Cont rs)
    (hk : let cb := encodeDimacsLit (litToDimacs { toBitVec := v63 }) ++
        encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 }) ++
        encodeDimacsLit (litToDimacs { toBitVec := l1 ^^^ 1#32 }) ++ [asciiZero, asciiNewline]
      ∀ m', (bytes base (pref ++ cb) ⋆
        region (base + BitVec.ofNat 64 (pref ++ cb).length) restLen ⋆ R) m' →
        wp Γ Q X (cont (base + BitVec.ofNat 64 (pref ++ cb).length, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit" (Arg.var cur, Arg.var v63, ())
        fun p1 =>
       Expr.let_ ⟨OpCode.xor i32, (Arg.var l0, Arg.imm 1#32, ())⟩ fun x0 =>
       Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
         (Arg.var p1.1, Arg.var x0.1, ()) fun p2 =>
       Expr.let_ ⟨OpCode.xor i32, (Arg.var l1, Arg.imm 1#32, ())⟩ fun x1 =>
       Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
         (Arg.var p2.1, Arg.var x1.1, ()) fun p3 =>
       Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p3.1, ()) cont) m := by
  dsimp only at hk ⊢
  rw [show ∀ a b c r : Nat, (a + b + c + 2) + r = a + ((b + (c + 2)) + r) by intros; omega]
    at hm hfit
  refine wp_writeLitGrow hWriteLit base cur pref v63 _ R m hcur (by omega) hfit hm _
    fun m1 hm1 => ?_
  have hcur1 : cur + BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := v63 })).length =
      base + BitVec.ofNat 64
        (pref ++ encodeDimacsLit (litToDimacs { toBitVec := v63 })).length := by
    rw [hcur, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append]
  have hcur1n : (cur + BitVec.ofNat 64
      (encodeDimacsLit (litToDimacs { toBitVec := v63 })).length).toNat =
      cur.toNat + (encodeDimacsLit (litToDimacs { toBitVec := v63 })).length :=
    bv64_add_ofNat_toNat (by omega)
  c0_hstraight
  rw [Nat.add_assoc] at hm1
  refine wp_writeLitGrow hWriteLit base _ _ (l0 ^^^ 1#32) _ R m1 hcur1 ?_ ?_ hm1 _
    fun m2 hm2 => ?_
  · simp only [List.length_append]; omega
  · rw [hcur1n]; omega
  · have hcur2 :
        (cur + BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := v63 })).length) +
        BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length =
        base + BitVec.ofNat 64 ((pref ++ encodeDimacsLit (litToDimacs { toBitVec := v63 })) ++
          encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length := by
      rw [hcur1, BitVec.add_assoc, ← BitVec.ofNat_add]; simp only [List.length_append]
    have hcur2n : ((cur + BitVec.ofNat 64
        (encodeDimacsLit (litToDimacs { toBitVec := v63 })).length) +
        BitVec.ofNat 64
          (encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length).toNat =
        cur.toNat + (encodeDimacsLit (litToDimacs { toBitVec := v63 })).length +
          (encodeDimacsLit (litToDimacs { toBitVec := l0 ^^^ 1#32 })).length := by
      rw [bv64_add_ofNat_toNat (by rw [hcur1n]; omega), hcur1n]
    c0_hstraight
    refine wp_writeClause1 hWriteLit hWriteEnd base _ _ (l1 ^^^ 1#32) restLen R m2 hcur2
      ?_ ?_ hm2 cont fun m3 hm3 => ?_
    · simp only [List.length_append]; omega
    · rw [hcur2n]; omega
    · simp only [List.append_assoc] at hk hm3 ⊢
      exact hk m3 hm3

private theorem wp_writeIteClauses {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (v63 v64 c t f : BitVec 32)
    (outNode restLen : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hv63 : litToDimacs { toBitVec := v63 } = (outNode + 1, true))
    (hv64 : litToDimacs { toBitVec := v64 } = (outNode + 1, false))
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + ((iteClauses outNode { toBitVec := c } { toBitVec := t }
      { toBitVec := f }).flatMap encodeDimacsClause).length ≤ 2 ^ 64)
    (hfit : cur.toNat + (((iteClauses outNode { toBitVec := c } { toBitVec := t }
      { toBitVec := f }).flatMap encodeDimacsClause).length + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur (((iteClauses outNode { toBitVec := c } { toBitVec := t }
      { toBitVec := f }).flatMap encodeDimacsClause).length + restLen) ⋆ R) m)
    (cont : Tup Val [i64] → Expr Val Cont rs)
    (hk : let bs := (iteClauses outNode { toBitVec := c } { toBitVec := t }
        { toBitVec := f }).flatMap encodeDimacsClause
      ∀ m', (bytes base (pref ++ bs) ⋆
        region (base + BitVec.ofNat 64 (pref ++ bs).length) restLen ⋆ R) m' →
        wp Γ Q X (cont (base + BitVec.ofNat 64 (pref ++ bs).length, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var cur, Arg.var (c ^^^ 1#32), ()) fun p1 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p1.1, Arg.var (t ^^^ 1#32), ()) fun p2 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p2.1, Arg.var v63, ()) fun p3 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p3.1, ()) fun p4 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p4.1, Arg.var (c ^^^ 1#32), ()) fun p5 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p5.1, Arg.var t, ()) fun p6 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p6.1, Arg.var v64, ()) fun p7 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p7.1, ()) fun p8 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p8.1, Arg.var c, ()) fun p9 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p9.1, Arg.var (f ^^^ 1#32), ()) fun p10 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p10.1, Arg.var v63, ()) fun p11 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p11.1, ()) fun p12 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p12.1, Arg.var c, ()) fun p13 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p13.1, Arg.var f, ()) fun p14 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p14.1, Arg.var v64, ()) fun p15 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p15.1, ()) cont) m := by
  have heq := iteClauses_flatMap_eq outNode { toBitVec := c } { toBitVec := t } { toBitVec := f }
  rw [← hv63, ← hv64] at heq; dsimp only [UInt32.ofBitVec] at heq hk hpref_fit hfit hm
  rw [heq] at hk hpref_fit hfit hm
  simp only [List.length_append, List.length_cons, List.length_nil] at hpref_fit hfit hm
  rw [add_c3_assoc] at hfit hm
  refine wp_writeClause3 hWriteLit hWriteEnd base cur pref (c ^^^ 1#32) (t ^^^ 1#32) v63
    _ R m hcur (by omega) hfit hm _ fun m1 hm1 => ?_
  rw [add_c3_assoc] at hm1
  refine wp_writeClause3 hWriteLit hWriteEnd base _ _ (c ^^^ 1#32) t v64 _ R m1 rfl ?_ ?_ hm1 _
    fun m2 hm2 => ?_
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · simp only [List.length_append, Nat.add_assoc]
    rw [cur_shift_add _ hcur] <;> (simp only [List.length_cons, List.length_nil]; omega)
  · rw [add_c3_assoc] at hm2
    refine wp_writeClause3 hWriteLit hWriteEnd base _ _ c (f ^^^ 1#32) v63 _ R m2 rfl ?_ ?_ hm2 _
      fun m3 hm3 => ?_
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [List.length_append, Nat.add_assoc]
      rw [cur_shift_add _ hcur] <;> (simp only [List.length_cons, List.length_nil]; omega)
    · rw [add_c3_last] at hm3
      refine wp_writeClause3 hWriteLit hWriteEnd base _ _ c f v64 restLen R m3 rfl ?_ ?_ hm3 cont
        fun m4 hm4 => ?_
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [List.length_append, Nat.add_assoc]
        rw [cur_shift_add _ hcur] <;> (simp only [List.length_cons, List.length_nil]; omega)
      · simp only [List.append_assoc] at hk hm4 ⊢; exact hk m4 hm4

private theorem wp_writeAndClauses {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (base cur : BitVec 64) (pref : List UInt8) (v63 v64 l0 l1 : BitVec 32)
    (outNode restLen : Nat) (R : Mem 64 → Prop) (m : Mem 64)
    (hv63 : litToDimacs { toBitVec := v63 } = (outNode + 1, true))
    (hv64 : litToDimacs { toBitVec := v64 } = (outNode + 1, false))
    (hcur : cur = base + BitVec.ofNat 64 pref.length)
    (hpref_fit : pref.length + ((andClauses outNode { toBitVec := l0 }
      { toBitVec := l1 }).flatMap encodeDimacsClause).length ≤ 2 ^ 64)
    (hfit : cur.toNat + (((andClauses outNode { toBitVec := l0 }
      { toBitVec := l1 }).flatMap encodeDimacsClause).length + restLen) < 2 ^ 64)
    (hm : (bytes base pref ⋆ region cur (((andClauses outNode { toBitVec := l0 }
      { toBitVec := l1 }).flatMap encodeDimacsClause).length + restLen) ⋆ R) m)
    (cont : Tup Val [i64] → Expr Val Cont rs)
    (hk : let bs := (andClauses outNode { toBitVec := l0 }
        { toBitVec := l1 }).flatMap encodeDimacsClause
      ∀ m', (bytes base (pref ++ bs) ⋆
        region (base + BitVec.ofNat 64 (pref ++ bs).length) restLen ⋆ R) m' →
        wp Γ Q X (cont (base + BitVec.ofNat 64 (pref ++ bs).length, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var cur, Arg.var v64, ()) fun p1 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p1.1, Arg.var l0, ()) fun p2 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p2.1, ()) fun p3 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p3.1, Arg.var v64, ()) fun p4 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p4.1, Arg.var l1, ()) fun p5 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var p5.1, ()) fun p6 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p6.1, Arg.var v63, ()) fun p7 =>
      Expr.let_ ⟨OpCode.xor i32, (Arg.var l0, Arg.imm 1#32, ())⟩ fun x0 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p7.1, Arg.var x0.1, ()) fun p8 =>
      Expr.let_ ⟨OpCode.xor i32, (Arg.var l1, Arg.imm 1#32, ())⟩ fun x1 =>
      Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
        (Arg.var p8.1, Arg.var x1.1, ()) fun p9 =>
      Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
        (Arg.var p9.1, ()) cont) m := by
  have heq := andClauses_flatMap_eq outNode { toBitVec := l0 } { toBitVec := l1 }
  rw [← hv63, ← hv64] at heq
  dsimp only [UInt32.ofBitVec] at heq hk hpref_fit hfit hm
  rw [heq] at hk hpref_fit hfit hm
  simp only [List.length_append, List.length_cons, List.length_nil] at hpref_fit hfit hm
  rw [add_c2_assoc] at hfit hm
  refine wp_writeClause2 hWriteLit hWriteEnd base cur pref v64 l0 _ R m
    hcur (by omega) hfit hm _ fun m1 hm1 => ?_
  rw [add_c2_assoc] at hm1
  refine wp_writeClause2 hWriteLit hWriteEnd base _ _ v64 l1 _ R m1 rfl
    ?_ ?_ hm1 _ fun m2 hm2 => ?_
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · simp only [List.length_append, Nat.add_assoc]
    rw [cur_shift_add _ hcur] <;> (simp only [List.length_cons, List.length_nil]; omega)
  · refine wp_writeAndClause3 hWriteLit hWriteEnd base _ _ v63 l0 l1 restLen R m2 rfl
      ?_ ?_ hm2 cont fun m3 hm3 => ?_
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [List.length_append, Nat.add_assoc]
      rw [cur_shift_add _ hcur] <;> (simp only [List.length_cons, List.length_nil]; omega)
    · simp only [List.append_assoc] at hk hm3 ⊢
      exact hk m3 hm3

private def pass2Body {V L} (workBase aigPtr marksPtr dimacsStart cur0 dbsLen64 : V i64)
    (A aigLen root initIdx : V i32) : Expr V L [Ty.bool] :=
  Expr.group (sig := [[i32, i64]])
    (fun Js => Blocks.cons (fun p =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool rfl, (Arg.var p.1, Arg.var aigLen, ())⟩ fun c =>
      Expr.jnz (Arg.var c.1)
        (Expr.group (sig := [[i64]])
          (fun _ => Blocks.cons (fun p2 =>
            Expr.let_ ⟨OpCode.add i32, (Arg.var p.1, Arg.imm 1#32, ())⟩ fun p3 =>
            Expr.jump Js.1 (Arg.var p3.1, Arg.var p2.1, ())) Blocks.nil)
          fun Js46 =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.1, ())⟩ fun p2 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var marksPtr, Arg.var p2.1, ())⟩ fun p3 =>
          Expr.load i8 (Arg.var p3.1) fun ld =>
          Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0#32, ())⟩ fun p4 =>
          Expr.let_ ⟨OpCode.zext 8 32, (Arg.var ld, ())⟩ fun p5 =>
          Expr.let_ ⟨OpCode.zext 8 32, (Arg.var p4.1, ())⟩ fun p6 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p5.1, Arg.var p6.1, ())⟩
            fun p7 =>
          Expr.jnz (Arg.var p7.1)
            (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.1, ())⟩ fun p8 =>
            Expr.let_ ⟨OpCode.mul i64, (Arg.var p8.1, Arg.imm 8#64, ())⟩ fun p9 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var aigPtr, Arg.var p9.1, ())⟩ fun p10 =>
            Expr.load i64 (Arg.var p10.1) fun ld =>
            Expr.let_ ⟨OpCode.and i64, (Arg.var ld, Arg.imm 4294967295#64, ())⟩ fun p11 =>
            Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p11.1, ())⟩ fun p12 =>
            Expr.let_ ⟨OpCode.sext 32 64, (Arg.imm 32#32, ())⟩ fun p13 =>
            Expr.let_ ⟨OpCode.lshr i64, (Arg.var ld, Arg.var p13.1, ())⟩ fun p14 =>
            Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p14.1, ())⟩ fun p15 =>
            detectIteExpr aigPtr A p12.1 p15.1 fun p63 =>
            Expr.let_ ⟨OpCode.shl i32, (Arg.var p.1, Arg.imm 1#32, ())⟩ fun v63 =>
            Expr.let_ ⟨OpCode.or i32, (Arg.var v63.1, Arg.imm 1#32, ())⟩ fun v64 =>
            Expr.group (sig := [[i64]])
              (fun _ => Blocks.cons (fun p65 => Expr.jump Js46.1 (Arg.var p65.1, ())) Blocks.nil)
              fun Js65 =>
            Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool rfl, (Arg.var p63.1, Arg.imm 0#32, ())⟩
              fun v66 =>
            Expr.jnz (Arg.var v66.1)
              (Expr.let_ ⟨OpCode.xor i32, (Arg.var p63.2.1, Arg.imm 1#32, ())⟩ fun v67 =>
              Expr.let_ ⟨OpCode.xor i32, (Arg.var p63.2.2.1, Arg.imm 1#32, ())⟩ fun v68 =>
              Expr.let_ ⟨OpCode.xor i32, (Arg.var p63.2.2.2.1, Arg.imm 1#32, ())⟩ fun v69 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var p.2.1, Arg.var v67.1, ()) fun v70 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v70.1, Arg.var v68.1, ()) fun v71 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v71.1, Arg.var v63.1, ()) fun v72 =>
              Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
                (Arg.var v72.1, ()) fun v73 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v73.1, Arg.var v67.1, ()) fun v74 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v74.1, Arg.var p63.2.2.1, ()) fun v75 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v75.1, Arg.var v64.1, ()) fun v76 =>
              Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
                (Arg.var v76.1, ()) fun v77 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v77.1, Arg.var p63.2.1, ()) fun v78 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v78.1, Arg.var v69.1, ()) fun v79 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v79.1, Arg.var v63.1, ()) fun v80 =>
              Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
                (Arg.var v80.1, ()) fun v81 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v81.1, Arg.var p63.2.1, ()) fun v82 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v82.1, Arg.var p63.2.2.2.1, ()) fun v83 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v83.1, Arg.var v64.1, ()) fun v84 =>
              Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
                (Arg.var v84.1, ()) fun v85 =>
              Expr.jump Js65.1 (Arg.var v85.1, ()))
              (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var p.2.1, Arg.var v64.1, ()) fun v67 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v67.1, Arg.var p12.1, ()) fun v68 =>
              Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
                (Arg.var v68.1, ()) fun v69 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v69.1, Arg.var v64.1, ()) fun v70 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v70.1, Arg.var p15.1, ()) fun v71 =>
              Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
                (Arg.var v71.1, ()) fun v72 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v72.1, Arg.var v63.1, ()) fun v73 =>
              Expr.let_ ⟨OpCode.xor i32, (Arg.var p12.1, Arg.imm 1#32, ())⟩ fun v74 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v73.1, Arg.var v74.1, ()) fun v75 =>
              Expr.let_ ⟨OpCode.xor i32, (Arg.var p15.1, Arg.imm 1#32, ())⟩ fun v76 =>
              Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
                (Arg.var v75.1, Arg.var v76.1, ()) fun v77 =>
              Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end"
                (Arg.var v77.1, ()) fun v78 =>
              Expr.jump Js65.1 (Arg.var v78.1, ())))
            (Expr.jump Js46.1 (Arg.var p.2.1, ())))
        (Expr.call (as := [i64, i32]) (bs := [i64]) "bv_write_lit"
          (Arg.var p.2.1, Arg.var root, ()) fun pc =>
        Expr.call (as := [i64]) (bs := [i64]) "bv_write_clause_end" (Arg.var pc.1, ()) fun _ =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var workBase, Arg.imm 72#64, ())⟩ fun p1 =>
        Expr.store (t := i64) (Arg.var dimacsStart) (Arg.var p1.1)
          (Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var dbsLen64, ())⟩ fun p2 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var workBase, Arg.imm 124#64, ())⟩ fun p3 =>
          Expr.store (t := i32) (Arg.var p2.1) (Arg.var p3.1)
            (Expr.ret (Arg.imm (t := Ty.bool) true, ())))))
      Blocks.nil) fun Js =>
    Expr.jump Js.1 (Arg.var initIdx, Arg.var cur0, ())

private abbrev pass2Frame (workBase aigPtr marksPtr dimacsStart : BitVec 64) (hdr : BVHdrState)
    (aigUsed : List (BitVec 64)) (marks : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  bvHdrMem workBase hdr ⋆
  region (workBase + 128#64) (aigPtr.toNat - (workBase.toNat + 128)) ⋆
  array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
  region (marksPtr + BitVec.ofNat 64 marks.length)
    (dimacsStart.toNat - (marksPtr.toNat + marks.length)) ⋆ R

private theorem wp_pass2 {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (workBase aigPtr marksPtr dimacsStart : BitVec 64) (avail : Nat) (hdr : BVHdrState)
    (g : Aig) (aigUsed : List (BitVec 64)) (marks : List UInt8) (root : BitVec 32)
    (hdrBytes : List UInt8) (R : Mem 64 → Prop) (m1 : Mem 64)
    (hfit : workBase.toNat + avail < 2 ^ 64)
    (haig_ge : workBase.toNat + 128 ≤ aigPtr.toNat)
    (hmptr : marksPtr = aigPtr + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_end' : aigPtr.toNat + 8 * aigUsed.length ≤ workBase.toNat + avail)
    (hwf : g.Wf) (hnum : hdr.num_atoms.toNat = g.A)
    (hlen : hdr.aig_len.toNat = g.A + 1 + g.nodes.size) (hbd_lt : hdr.aig_len.toNat < 2 ^ 28)
    (haig_w : AigWordsMatch g aigUsed) (haig_l : aigUsed.length = hdr.aig_len.toNat)
    (hms_l : marks.length = hdr.aig_len.toNat) (hrt0 : root ≠ 0#32)
    (hhdr_def : hdrBytes = dimacsHeaderPrefix ++
      natToBytes (cnfMaxVar (tseitin g (marksToBool marks) { toBitVec := root })) ++
      [asciiSpace] ++
      natToBytes (tseitin g (marksToBool marks) { toBitVec := root }).clauses.size ++
      [asciiNewline])
    (hvalid : ValidDimacsCnf (tseitin g (marksToBool marks) { toBitVec := root }))
    (htb : ¬ 4294967295 <
      (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })).length)
    (hds_ge_m : marksPtr.toNat + marks.length ≤ dimacsStart.toNat)
    (hds_end : dimacsStart.toNat +
      (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })).length =
      workBase.toNat + avail)
    (hds_nat : dimacsStart.toNat = workBase.toNat + avail -
      (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })).length)
    (hm1 : (bytes dimacsStart hdrBytes ⋆
      region (dimacsStart + BitVec.ofNat 64 hdrBytes.length)
        (pass1Bytes g (marksToBool marks) g.nodes.size ++
          encodeDimacsClause (CNF.Clause.ofLiterals [litToDimacs { toBitVec := root }])).length ⋆
      pass2Frame workBase aigPtr marksPtr dimacsStart hdr aigUsed marks R) m1)
    (hpost : ∀ (hdr' : BVHdrState) (m' : Mem 64),
      ValidDimacsCnf (tseitin g (marksToBool marks) { toBitVec := root }) ∧
        hdr'.dimacs_start.toNat +
          (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })).length =
          workBase.toNat + avail ∧
        hdr'.dimacs_len.toNat =
          (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })).length ∧
        workBase.toNat + 128 ≤ hdr'.dimacs_start.toNat ∧
        (bvHdrMem workBase hdr' ⋆
          region (workBase + 128) (hdr'.dimacs_start.toNat - (workBase.toNat + 128)) ⋆
          bytes hdr'.dimacs_start
            (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })) ⋆ R) m' →
      Q (true, ()) m') :
    wp Γ Q X (pass2Body workBase aigPtr marksPtr dimacsStart
      (dimacsStart + BitVec.ofNat 64 hdrBytes.length)
      (BitVec.ofNat 64 (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })).length)
      hdr.num_atoms hdr.aig_len root (hdr.num_atoms + 1)) m1 := by
  unfold pass2Body
  let msB := marksToBool marks
  let cnf := tseitin g msB { toBitVec := root }
  let dbs := encodeDimacs cnf
  let tailBytes := encodeDimacsClause (CNF.Clause.ofLiterals [litToDimacs { toBitVec := root }])
  let restLen := (pass1Bytes g msB g.nodes.size ++ tailBytes).length
  have ⟨_, _, _, hdbs_eq⟩ := pass1_end_eq g msB root hrt0
  have hdbs_end' : dimacsStart.toNat + dbs.length = workBase.toNat + avail := hds_end
  have hdbs_split : dbs.length = hdrBytes.length + restLen := by
    dsimp only [dbs, cnf, msB, tailBytes, restLen]
    rw [hhdr_def, hdbs_eq, List.append_assoc, List.length_append]
  have hdbs_lt64 : dbs.length < 2 ^ 64 := by omega
  refine wp_while_state (ts := [i32, i64]) (α := Nat)
    (fun k => (BitVec.ofNat 32 (g.A + 1 + k),
      dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB k).length, ()))
    (fun k => g.nodes.size - k)
    (fun k m_st => k ≤ g.nodes.size ∧
      (bytes dimacsStart (hdrBytes ++ pass1Bytes g msB k) ⋆
        region (dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB k).length)
          (restLen - (pass1Bytes g msB k).length) ⋆
        pass2Frame workBase aigPtr marksPtr dimacsStart hdr aigUsed marks R) m_st)
    (fun J2 hJ2 => by
      have hp0 := (pass1_zero g msB root).2.2.1
      have h0 := hJ2 0 m1 ⟨Nat.zero_le _, by
        rw [hp0, List.append_nil, List.length_nil, Nat.sub_zero]; exact hm1⟩
      have hidx0 : hdr.num_atoms + 1 = BitVec.ofNat 32 (g.A + 1 + 0) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, hnum, show (1 : BitVec 32).toNat = 1 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change J2 (hdr.num_atoms + 1, dimacsStart + BitVec.ofNat 64 hdrBytes.length, ()) m1
      rw [hidx0]; simpa only [hp0, List.append_nil] using h0)
    (fun J2 k m_st ⟨hk2_le, hm_st⟩ ih2 => by
      c0_hstraight
      have hidx_lt : decide ((BitVec.ofNat 32 (g.A + 1 + k)).toNat < hdr.aig_len.toNat) =
          decide (k < g.nodes.size) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen]
        congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
      refine wp_jnz_decide (k < g.nodes.size) hidx_lt (fun hk => ?_) fun hge => ?_
      · have hk_le_s := pass1Bytes_len_mono msB (root := root) (Nat.le_of_lt hk) (Nat.le_refl _)
        have hk1_le := pass1Bytes_len_mono msB (root := root)
          (by omega : k + 1 ≤ g.nodes.size) (Nat.le_refl _)
        have hrem : (hdrBytes ++ pass1Bytes g msB k).length +
            (restLen - (pass1Bytes g msB k).length) = dbs.length := by
          simp only [restLen, List.length_append] at hdbs_split ⊢; omega
        have hcur_nat : (dimacsStart + BitVec.ofNat 64
            (hdrBytes ++ pass1Bytes g msB k).length).toNat =
            dimacsStart.toNat + (hdrBytes ++ pass1Bytes g msB k).length :=
          bv64_add_ofNat_toNat (by omega)
        c0_hstraight
        refine wp_join_state (ts := [i64]) (α := Unit)
          (fun _ => (dimacsStart + BitVec.ofNat 64
            (hdrBytes ++ pass1Bytes g msB (k + 1)).length, ()))
          (fun _ m_n => (bytes dimacsStart (hdrBytes ++ pass1Bytes g msB (k + 1)) ⋆
            region (dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB (k + 1)).length)
              (restLen - (pass1Bytes g msB (k + 1)).length) ⋆
            pass2Frame workBase aigPtr marksPtr dimacsStart hdr aigUsed marks R) m_n)
          (fun _ _ m_j hm_j => by
            c0_hstraight
            have hidx1 : BitVec.ofNat 32 (g.A + 1 + k) + 1#32 =
                BitVec.ofNat 32 (g.A + 1 + (k + 1)) := by
              rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
                ← BitVec.ofNat_add, Nat.add_assoc]
            change J2 (BitVec.ofNat 32 (g.A + 1 + k) + 1#32,
              dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB (k + 1)).length, ()) m_j
            rw [hidx1]; exact ih2 (k + 1) m_j (by omega) ⟨by omega, hm_j⟩)
          (fun J46 hJ46 => by
            have hk_idx : (BitVec.ofNat 32 (g.A + 1 + k)).toNat = g.A + 1 + k :=
              Nat.mod_eq_of_lt (by omega)
            have hidx_lt_m : g.A + 1 + k < marks.length := by rw [hms_l, hlen]; omega
            dsimp only [pass2Frame] at hm_st
            c0_hstraight
            have hne_cond : decide (((BitVec.ofNat 8
                marks[(BitVec.ofNat 32 (g.A + 1 + k)).toNat].toNat).setWidth 32) ≠
                (BitVec.setWidth 8 0#32).setWidth 32) = (marks[g.A + 1 + k]'hidx_lt_m != 0) := by
              simp only [hk_idx]; exact marks_ne_zero_decide marks (g.A + 1 + k) hidx_lt_m
            refine wp_jnz_bool (marks[g.A + 1 + k]'hidx_lt_m != 0) hne_cond
              (fun hmk_t => ?_) fun hmk_f => ?_
            · c0_hstraight
              have hgate' : aigUsed[(BitVec.ofNat 32 (g.A + 1 + k)).toNat]'(by
                  rw [hk_idx, haig_l, hlen]; omega) =
                  packAigGate (g.nodes[k]'hk).1 (g.nodes[k]'hk).2 := by
                simpa [hk_idx] using haig_w.gate_eq k hk
              simp only [hgate', packAigGate_lo, packAigGate_hi]
              have hmk_g : msB.getD (g.A + 1 + k) false = true := by
                change (marksToBool marks).getD (g.A + 1 + k) false = true
                rw [marksToBool_getD marks hidx_lt_m]; exact hmk_t
              have hv63 : litToDimacs (UInt32.ofBitVec
                  (BitVec.ofNat 32 (g.A + 1 + k) <<< (1 : Nat))) = (g.A + 1 + k + 1, true) := by
                simpa using litToDimacs_pos_out (n := g.A + 1 + k) (by omega)
              have hv64 : litToDimacs (UInt32.ofBitVec
                  (BitVec.ofNat 32 (g.A + 1 + k) <<< (1 : Nat) ||| 1#32)) =
                  (g.A + 1 + k + 1, false) := by
                simpa using litToDimacs_neg_out (n := g.A + 1 + k) (by omega)
              refine wp_detectIteExpr Γ Q X aigPtr hdr.num_atoms g aigUsed
                (bytes dimacsStart (hdrBytes ++ pass1Bytes g msB k) ⋆
                  region (dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB k).length)
                    (restLen - (pass1Bytes g msB k).length) ⋆ bvHdrMem workBase hdr ⋆
                  region (workBase + 128#64) (aigPtr.toNat - (workBase.toNat + 128)) ⋆
                  bytes marksPtr marks ⋆
                  region (marksPtr + BitVec.ofNat 64 marks.length)
                    (dimacsStart.toNat - (marksPtr.toNat + marks.length)) ⋆ R)
                m_st k hk hnum hwf haig_w (haig_l.trans hlen) (by framecalc using hm_st) _
                (fun c t f hd => ?_) fun hd => ?_
              · c0_hstraight
                have ⟨_, _, hbytes, _⟩ := pass1_succ_true_ite g msB root hk hmk_g hd
                have hk1_len := hk1_le; rw [hbytes, List.length_append] at hk1_len
                have hsp : restLen - (pass1Bytes g msB k).length =
                    ((iteClauses (g.A + 1 + k) c t f).flatMap encodeDimacsClause).length +
                    (restLen - (pass1Bytes g msB (k + 1)).length) := by
                  rw [hbytes, List.length_append]
                  simp only [restLen, List.length_append] at hk1_len ⊢; omega
                refine wp_join_state (ts := [i64]) (α := Unit)
                  (fun _ => (dimacsStart + BitVec.ofNat 64
                    (hdrBytes ++ pass1Bytes g msB (k + 1)).length, ()))
                  (fun _ m_n => (bytes dimacsStart (hdrBytes ++ pass1Bytes g msB (k + 1)) ⋆
                    region (dimacsStart + BitVec.ofNat 64
                      (hdrBytes ++ pass1Bytes g msB (k + 1)).length)
                      (restLen - (pass1Bytes g msB (k + 1)).length) ⋆
                    pass2Frame workBase aigPtr marksPtr dimacsStart hdr aigUsed marks R) m_n)
                  (fun _ _ m65 hm65 => by c0_hstraight; exact hJ46 () m65 hm65)
                  fun J65 hJ65 => by
                    c0_hstraight; refine wp_jnz_true (by decide) ?_; c0_hstraight
                    rw [hsp] at hm_st
                    refine wp_writeIteClauses hWriteLit hWriteEnd dimacsStart _
                      (hdrBytes ++ pass1Bytes g msB k) (BitVec.ofNat 32 (g.A + 1 + k) <<< (1 : Nat))
                      (BitVec.ofNat 32 (g.A + 1 + k) <<< (1 : Nat) ||| 1#32)
                      c.toBitVec t.toBitVec f.toBitVec (g.A + 1 + k)
                      (restLen - (pass1Bytes g msB (k + 1)).length) _ m_st
                      hv63 hv64 rfl ?_ ?_ hm_st _ fun m_out hm_out => ?_
                    · rw [← List.length_append, List.append_assoc]
                      rw [show pass1Bytes g msB k ++ List.flatMap encodeDimacsClause
                          (iteClauses (g.A + 1 + k) { toBitVec := c.toBitVec }
                            { toBitVec := t.toBitVec } { toBitVec := f.toBitVec }) =
                        pass1Bytes g msB (k + 1) from hbytes.symm, List.length_append]
                      simp only [restLen, List.length_append] at hdbs_split hk1_le; omega
                    · rw [hcur_nat, ← hsp]; omega
                    · c0_hstraight
                      rw [List.append_assoc,
                        show pass1Bytes g msB k ++ List.flatMap encodeDimacsClause
                            (iteClauses (g.A + 1 + k) { toBitVec := c.toBitVec }
                              { toBitVec := t.toBitVec } { toBitVec := f.toBitVec }) =
                          pass1Bytes g msB (k + 1) from hbytes.symm] at hm_out ⊢
                      exact hJ65 () m_out hm_out
              · c0_hstraight
                have ⟨_, _, hbytes, _⟩ := pass1_succ_true_and g msB root hk hmk_g hd
                have hk1_len := hk1_le; rw [hbytes, List.length_append] at hk1_len
                have hsp : restLen - (pass1Bytes g msB k).length =
                    ((andClauses (g.A + 1 + k) (g.nodes[k]'hk).1 (g.nodes[k]'hk).2).flatMap
                      encodeDimacsClause).length +
                    (restLen - (pass1Bytes g msB (k + 1)).length) := by
                  rw [hbytes, List.length_append]
                  simp only [restLen, List.length_append] at hk1_len ⊢; omega
                refine wp_join_state (ts := [i64]) (α := Unit)
                  (fun _ => (dimacsStart + BitVec.ofNat 64
                    (hdrBytes ++ pass1Bytes g msB (k + 1)).length, ()))
                  (fun _ m_n => (bytes dimacsStart (hdrBytes ++ pass1Bytes g msB (k + 1)) ⋆
                    region (dimacsStart + BitVec.ofNat 64
                      (hdrBytes ++ pass1Bytes g msB (k + 1)).length)
                      (restLen - (pass1Bytes g msB (k + 1)).length) ⋆
                    pass2Frame workBase aigPtr marksPtr dimacsStart hdr aigUsed marks R) m_n)
                  (fun _ _ m65 hm65 => by c0_hstraight; exact hJ46 () m65 hm65)
                  fun J65 hJ65 => by
                    c0_hstraight; refine wp_jnz_false (by decide) ?_
                    rw [hsp] at hm_st
                    refine wp_writeAndClauses hWriteLit hWriteEnd dimacsStart _
                      (hdrBytes ++ pass1Bytes g msB k) (BitVec.ofNat 32 (g.A + 1 + k) <<< (1 : Nat))
                      (BitVec.ofNat 32 (g.A + 1 + k) <<< (1 : Nat) ||| 1#32)
                      (g.nodes[k]'hk).1.toBitVec (g.nodes[k]'hk).2.toBitVec (g.A + 1 + k)
                      (restLen - (pass1Bytes g msB (k + 1)).length) _ m_st
                      hv63 hv64 rfl ?_ ?_ hm_st _ fun m_out hm_out => ?_
                    · rw [← List.length_append, List.append_assoc]
                      rw [show pass1Bytes g msB k ++ List.flatMap encodeDimacsClause
                          (andClauses (g.A + 1 + k)
                            { toBitVec := (g.nodes[k]'hk).1.toBitVec }
                            { toBitVec := (g.nodes[k]'hk).2.toBitVec }) =
                        pass1Bytes g msB (k + 1) from hbytes.symm, List.length_append]
                      simp only [restLen, List.length_append] at hdbs_split hk1_le; omega
                    · rw [hcur_nat, ← hsp]; omega
                    · c0_hstraight
                      rw [List.append_assoc,
                        show pass1Bytes g msB k ++ List.flatMap encodeDimacsClause
                            (andClauses (g.A + 1 + k)
                              { toBitVec := (g.nodes[k]'hk).1.toBitVec }
                              { toBitVec := (g.nodes[k]'hk).2.toBitVec }) =
                          pass1Bytes g msB (k + 1) from hbytes.symm] at hm_out ⊢
                      exact hJ65 () m_out hm_out
            · c0_hstraight
              have hmk_g : msB.getD (g.A + 1 + k) false = false := by
                change (marksToBool marks).getD (g.A + 1 + k) false = false
                rw [marksToBool_getD marks (by rw [hms_l, hlen]; omega)]; exact hmk_f
              have ⟨_, _, hbytes, _⟩ := pass1_succ_false g msB root hk hmk_g
              rw [← hbytes] at hm_st ⊢; exact hJ46 () m_st hm_st)
      · have hk_eq : k = g.nodes.size := by omega
        subst hk_eq
        have htail_eq : restLen - (pass1Bytes g msB g.nodes.size).length =
            ((encodeDimacsLit (litToDimacs { toBitVec := root })).length + 2) + 0 := by
          dsimp only [restLen, tailBytes]
          rw [encodeDimacsClause_ofLiterals, List.length_append, List.length_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
            List.length_cons, List.length_nil]; omega
        have hcur_nat : (dimacsStart + BitVec.ofNat 64
            (hdrBytes ++ pass1Bytes g msB g.nodes.size).length).toNat =
            dimacsStart.toNat + (hdrBytes ++ pass1Bytes g msB g.nodes.size).length :=
          bv64_add_ofNat_toNat
            (by simp only [restLen, List.length_append] at hdbs_split ⊢; omega)
        have hrest_ge : (pass1Bytes g msB g.nodes.size).length ≤ restLen := by
          dsimp only [restLen]; rw [List.length_append]; omega
        rw [htail_eq] at hm_st
        refine wp_writeClause1 hWriteLit hWriteEnd dimacsStart _
          (hdrBytes ++ pass1Bytes g msB g.nodes.size) root 0 _ m_st rfl ?_ ?_ hm_st _
          fun m_end hm_end => ?_
        · rw [List.length_append]; omega
        · rw [hcur_nat, List.length_append]; omega
        · have hdbs_done : (hdrBytes ++ pass1Bytes g msB g.nodes.size) ++
              (encodeDimacsLit (litToDimacs { toBitVec := root }) ++
              [asciiZero, asciiNewline]) = dbs := by
            dsimp only [dbs, cnf, msB] at hdbs_eq ⊢
            rw [hhdr_def, hdbs_eq]
            simp only [encodeDimacsClause_ofLiterals, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, List.append_assoc]
          rw [hdbs_done] at hm_end
          have hm_sep := bvCoiMem_to_dimacsSep (hdr' := hdr) (R := R) (m := m_end)
            hfit haig_ge hmptr haig_end' hds_ge_m hds_end
            (by dsimp only [pass2Frame] at hm_end; framecalc using hm_end)
          exact wp_storeHdrDimacsTail workBase dimacsStart (BitVec.ofNat 64 dbs.length) hdr
            (region (workBase + 128#64) (dimacsStart.toNat - (workBase.toNat + 128)) ⋆
              bytes dimacsStart
                (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })) ⋆ R)
            m_end (by framecalc using hm_sep) fun hdr' hs hl m_fin hm_fin =>
              hpost hdr' m_fin ⟨hvalid, by rw [hs]; exact hds_end, by
                dsimp only [dbs, cnf, msB] at hl hdbs_lt64
                rw [hl, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hdbs_lt64, Nat.mod_eq_of_lt (by omega)],
                by
                  have : marksPtr.toNat = aigPtr.toNat + 8 * aigUsed.length := by
                    rw [hmptr]; exact bv64_add_ofNat_toNat (by omega)
                  rw [hs]; omega,
                by rw [hs]; framecalc using hm_fin⟩)

/-- Prove `bv_dimacs_write_wp`. -/
public theorem bv_dimacs_write_wp (Γ : Env)
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec)
    (hLitBytes : Γ.Has "bv_lit_bytes" bvLitBytesSpec)
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec) :
    ∀ xs m Q X, bvDimacsWriteSpec xs m Q X →
      Func.wp Γ Src.Tseitin.bv_dimacs_write_body xs m Q X := by
  rintro ⟨h, root, u⟩ m Q X ⟨workBase, aigPtr, marksPtr, avail, hdr, g, aigUsed, marks, R,
    heq_wb, hfit, hwb, hwe, hap, hmp, haig_ge, hmptr, haig_end, hwf, hnum, hlen, hbd,
    haig_w, haig_l, hms_l, hroot_lt, hmptr_ne, hm, hpost⟩
  subst h
  unfold Func.wp Src.Tseitin.bv_dimacs_write_body
  have hav : 128 ≤ avail := by omega
  have haig_end' : aigPtr.toNat + 8 * aigUsed.length ≤ workBase.toNat + avail := by omega
  have hm_ge' : marksPtr.toNat + marks.length ≤ workBase.toNat + avail := by
    have : marksPtr.toNat = aigPtr.toNat + 8 * aigUsed.length := by
      rw [hmptr]; exact bv64_add_ofNat_toNat (by omega)
    omega
  c0_hstraight
  by_cases hrt0 : root = 0#32
  · subst hrt0
    refine wp_jnz_true rfl ?_
    have hm_hdr : (bvHdrMem workBase hdr ⋆ region (workBase + 128#64) (avail - 128) ⋆ R) m :=
      sep_mono (fun _ => bvCoiMem_to_hdrRegion hfit haig_ge hmptr hm_ge' haig_end') hm
    exact wp_root0Body hWriteHdr hWriteEnd workBase avail hdr g (marksToBool marks) R m hfit hav
      hwb hwe hm_hdr hpost
  · refine wp_jnz_false (decide_eq_false hrt0) ?_
    have hbd_lt : hdr.aig_len.toNat < 2 ^ 28 := by
      have : Src.bvDimacsBound ≤ 2 ^ 28 := by decide
      omega
    unfold bvCoiMem at hm
    c0_hstraight
    refine wp_oomJoin workBase avail hdr R _
      (fun hdr' m'' hm'' => (hpost false hdr' m'').2 rfl (by framecalc using hm''))
      fun Joom hJoom => ?_
    have h_not_ule : decide (hdr.aig_len.toNat ≤ hdr.num_atoms.toNat) = false :=
      decide_eq_false (by omega)
    c0_hstraight; refine wp_jnz_false h_not_ule ?_; c0_hstraight
    have hmptr_eq : hdr.marks_ptr = marksPtr := hmp; simp only [hmptr_eq]
    refine wp_jnz_false (decide_eq_false hmptr_ne) ?_; c0_hstraight
    have hmv0_lt : ((root >>> 1#32 + 1#32).setWidth 64).toNat < 268435456 := by
      have hshr : (root >>> 1#32).toNat = (root >>> 1).toNat := rfl
      have hr : (root >>> 1#32 + 1#32).toNat = (root >>> 1).toNat + 1 := by
        rw [BitVec.toNat_add, hshr, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt (by omega)]; omega
    refine wp_jnz_false (decide_eq_false (by omega :
        ¬ 268435456 ≤ ((root >>> 1#32 + 1#32).setWidth 64).toNat)) ?_
    c0_call hLitBytes; unfold bvLitBytesSpec; dsimp only; c0_hstraight; simp only [hmp, hap]
    let msB := marksToBool marks
    refine wp_while_state (ts := [i32, i32, i64, i32]) (α := Nat)
      (fun k => (BitVec.ofNat 32 (pass1Mv g msB root k), BitVec.ofNat 32 (pass1Nc g msB k),
        BitVec.ofNat 64 (pass1BodyBytes g msB root k), BitVec.ofNat 32 (g.A + 1 + k), ()))
      (fun k => g.nodes.size - k)
      (fun k m' => k ≤ g.nodes.size ∧ m' = m ∧
        pass1Mv g msB root k < 2 ^ 28 ∧ pass1Nc g msB k < 2 ^ 28)
      (fun J hJ => by
        have ⟨hmv0, hnc0, _, _⟩ := pass1_zero g msB root
        have ⟨hmv_eq, hnc_eq, hbb_eq, hidx_eq⟩ :=
          pass1_init_eqs g msB root hdr.num_atoms hnum (by omega) (by omega)
        have h0 := hJ 0 m ⟨Nat.zero_le _, rfl, by rw [hmv0]; omega, by rw [hnc0]; decide⟩
        change J (root >>> (1 : Nat) + 1, 1,
          BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := root })).length + 2,
          hdr.num_atoms + 1, ()) m
        rw [hmv_eq, hbb_eq, hidx_eq, hnc_eq]; exact h0)
      (fun J k m' ⟨hk_le, hm'_eq, hmv_lt, hnc_lt⟩ ih => by
        subst hm'_eq; c0_hstraight
        have hidx_lt : decide ((BitVec.ofNat 32 (g.A + 1 + k)).toNat < hdr.aig_len.toNat) =
            decide (k < g.nodes.size) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen]
          congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
        refine wp_jnz_decide (k < g.nodes.size) hidx_lt (fun hk => ?_) (fun hge => ?_)
        · c0_hstraight
          refine wp_join_state (ts := [i32, i32, i64]) (α := Unit)
            (fun _ => (BitVec.ofNat 32 (pass1Mv g msB root (k + 1)),
              BitVec.ofNat 32 (pass1Nc g msB (k + 1)),
              BitVec.ofNat 64 (pass1BodyBytes g msB root (k + 1)), ()))
            (fun _ m'' => m'' = m' ∧
              pass1Mv g msB root (k + 1) < 2 ^ 28 ∧ pass1Nc g msB (k + 1) < 2 ^ 28)
            (fun _ _ _ ⟨hm'', hmv', hnc'⟩ => by
              cases hm''; c0_hstraight
              have hidx1 : BitVec.ofNat 32 (g.A + 1 + k) + 1 =
                  BitVec.ofNat 32 (g.A + 1 + (k + 1)) := by
                rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add,
                  Nat.add_assoc]
              change J (BitVec.ofNat 32 (pass1Mv g msB root (k + 1)),
                BitVec.ofNat 32 (pass1Nc g msB (k + 1)),
                BitVec.ofNat 64 (pass1BodyBytes g msB root (k + 1)),
                BitVec.ofNat 32 (g.A + 1 + k) + 1, ()) m'
              rw [hidx1]; exact ih (k + 1) m' (by omega) ⟨by omega, rfl, hmv', hnc'⟩)
            (fun J1 hJ1 => by
              have hlen_m64 : marks.length ≤ 2 ^ 64 := by omega
              have hk_idx : (BitVec.ofNat 32 (g.A + 1 + k)).toNat = g.A + 1 + k :=
                Nat.mod_eq_of_lt (by omega)
              have hk_idx64 : (BitVec.setWidth 64 (BitVec.ofNat 32 (g.A + 1 + k))).toNat =
                  g.A + 1 + k := by simp [hk_idx]
              have hidx_lt_m : g.A + 1 + k < marks.length := by rw [hms_l, hlen]; omega
              c0_hstraight
              have hne_cond : decide (((BitVec.ofNat 8
                  marks[(BitVec.ofNat 32 (g.A + 1 + k)).toNat].toNat).setWidth 32) ≠
                  (BitVec.setWidth 8 0#32).setWidth 32) =
                  (marks[g.A + 1 + k]'hidx_lt_m != 0) := by
                simp only [hk_idx]; exact marks_ne_zero_decide marks (g.A + 1 + k) hidx_lt_m
              refine wp_jnz_bool (marks[g.A + 1 + k]'hidx_lt_m != 0) hne_cond
                (fun hmk_t => ?_) (fun hmk_f => ?_)
              · c0_hstraight
                have hgate := haig_w.gate_eq k hk
                have hgate' : aigUsed[(BitVec.setWidth 64
                    (BitVec.ofNat 32 (g.A + 1 + k))).toNat]'(by
                    rw [hk_idx64, haig_l, hlen]; omega) =
                    packAigGate (g.nodes[k]'hk).1 (g.nodes[k]'hk).2 := by
                  simpa [hk_idx64] using hgate
                simp only [hgate', BitVec.ofNat_eq_ofNat, packAigGate_lo, packAigGate_hi]
                have hmk_g : msB.getD (g.A + 1 + k) false = true := by
                  change (marksToBool marks).getD (g.A + 1 + k) false = true
                  rw [marksToBool_getD marks hidx_lt_m]; exact hmk_t
                have hv39 : (BitVec.ofNat 32 (g.A + 1 + k) + 1#32).toNat = g.A + 1 + k + 1 := by
                  rw [BitVec.toNat_add, hk_idx, show (1#32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                refine wp_detectIteExpr Γ Q X aigPtr hdr.num_atoms g aigUsed
                  (bvHdrMem workBase hdr ⋆
                    region (workBase + 128) (aigPtr.toNat - (workBase.toNat + 128)) ⋆
                    bytes marksPtr marks ⋆
                    region (marksPtr + BitVec.ofNat 64 marks.length)
                      (workBase.toNat + avail - (marksPtr.toNat + marks.length)) ⋆ R) m'
                  k hk hnum hwf haig_w (haig_l.trans hlen) (by framecalc using hm) _
                  (fun c t f hd => ?_) (fun hd => ?_)
                · c0_hstraight; refine wp_maxUpdate _ _ _ ?_
                  refine wp_join_state (ts := [i32, i32, i64]) (α := Unit)
                    (fun _ => (BitVec.ofNat 32 (pass1Mv g msB root (k + 1)),
                      BitVec.ofNat 32 (pass1Nc g msB (k + 1)),
                      BitVec.ofNat 64 (pass1BodyBytes g msB root (k + 1)), ()))
                    (fun _ m'' => m'' = m' ∧
                      pass1Mv g msB root (k + 1) < 2 ^ 28 ∧ pass1Nc g msB (k + 1) < 2 ^ 28)
                    (fun _ m_j _ hst => by cases hst.1; exact hJ1 () m' ⟨rfl, hst.2.1, hst.2.2⟩)
                    (fun J2 hJ2 => by
                      have ⟨hc_lt, ht_lt, hf_lt⟩ := detectIte_children_lt hwf hk hd
                      have ⟨hmv1, hnc1, _, _⟩ := pass1_succ_true_ite g msB root hk hmk_g hd
                      have ⟨hmv_lt1, hmv_fin, hmv_not⟩ :=
                        pass1_ite_mv_fin hk hmk_g hd hmv_lt (by omega) hc_lt ht_lt hf_lt
                      c0_hstraight; refine wp_jnz_true (by decide) ?_; c0_hstraight
                      refine wp_maxUpdate _ _ _ ?_; refine wp_maxUpdate _ _ _ ?_
                      refine wp_maxUpdate _ _ _ ?_; c0_hstraight
                      refine wp_oomJoin workBase avail hdr R _
                        (fun hdr' m'' hm'' =>
                          (hpost false hdr' m'').2 rfl (by framecalc using hm''))
                        fun _ hJoom2 => by
                          c0_hstraight; refine wp_jnz_false hmv_not ?_; c0_hstraight
                          by_cases hnc_oom : 268435452 ≤ pass1Nc g msB k
                          · refine wp_jnz_true (decide_eq_true (by
                              rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega),
                                show (268435456#64 - 4#64).toNat = 268435452 from rfl]; omega)) ?_
                            exact hJoom2 m' (sep_mono (fun _ => bvCoiMem_to_hdrRegion
                              hfit haig_ge hmptr hm_ge' haig_end') hm)
                          · refine wp_jnz_false (decide_eq_false (by
                              rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega),
                                show (268435456#64 - 4#64).toNat = 268435452 from rfl]; omega)) ?_
                            c0_hstraight
                            c0_call hDecLen; unfold bvDecLenSpec; dsimp only; c0_hstraight
                            c0_call hDecLen; unfold bvDecLenSpec; dsimp only; c0_hstraight
                            c0_call hDecLen; unfold bvDecLenSpec; dsimp only; c0_hstraight
                            c0_call hDecLen; unfold bvDecLenSpec; dsimp only; c0_hstraight
                            have hnc_j : BitVec.ofNat 32 (pass1Nc g msB k) + 4#32 =
                                BitVec.ofNat 32 (pass1Nc g msB (k + 1)) := by
                              rw [show (4#32 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
                                bv32_add_ofNat_lt (by omega), hnc1]
                            rw [hmv_fin, hnc_j,
                              pass1_ite_bb_eq hk hmk_g hd (hlen ▸ hbd) (by omega) hc_lt ht_lt hf_lt]
                            exact hJ2 () m' ⟨rfl, by omega, by omega⟩)
                · c0_hstraight; refine wp_maxUpdate _ _ _ ?_
                  refine wp_join_state (ts := [i32, i32, i64]) (α := Unit)
                    (fun _ => (BitVec.ofNat 32 (pass1Mv g msB root (k + 1)),
                      BitVec.ofNat 32 (pass1Nc g msB (k + 1)),
                      BitVec.ofNat 64 (pass1BodyBytes g msB root (k + 1)), ()))
                    (fun _ m'' => m'' = m' ∧
                      pass1Mv g msB root (k + 1) < 2 ^ 28 ∧ pass1Nc g msB (k + 1) < 2 ^ 28)
                    (fun _ m_j _ hst => by cases hst.1; exact hJ1 () m' ⟨rfl, hst.2.1, hst.2.2⟩)
                    (fun J2 hJ2 => by
                      have ⟨hl0_lt, hl1_lt⟩ := hwf k hk
                      have ⟨hmv1, hnc1, _, _⟩ := pass1_succ_true_and g msB root hk hmk_g hd
                      have ⟨hmv_lt1, hmv_fin, hmv_not⟩ :=
                        pass1_and_mv_fin hk hmk_g hd hmv_lt (by omega) hl0_lt hl1_lt
                      c0_hstraight; refine wp_jnz_false (by decide) ?_; c0_hstraight
                      refine wp_maxUpdate _ _ _ ?_; refine wp_maxUpdate _ _ _ ?_; c0_hstraight
                      refine wp_oomJoin workBase avail hdr R _
                        (fun hdr' m'' hm'' =>
                          (hpost false hdr' m'').2 rfl (by framecalc using hm''))
                        fun _ hJoom2 => by
                          c0_hstraight; refine wp_jnz_false hmv_not ?_; c0_hstraight
                          by_cases hnc_oom : 268435453 ≤ pass1Nc g msB k
                          · refine wp_jnz_true (decide_eq_true (by
                              rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega),
                                show (268435456#64 - 3#64).toNat = 268435453 from rfl]; omega)) ?_
                            exact hJoom2 m' (sep_mono (fun _ => bvCoiMem_to_hdrRegion
                              hfit haig_ge hmptr hm_ge' haig_end') hm)
                          · refine wp_jnz_false (decide_eq_false (by
                              rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega),
                                show (268435456#64 - 3#64).toNat = 268435453 from rfl]; omega)) ?_
                            c0_hstraight
                            c0_call hDecLen; unfold bvDecLenSpec; dsimp only; c0_hstraight
                            c0_call hLitBytes; unfold bvLitBytesSpec; dsimp only; c0_hstraight
                            c0_call hLitBytes; unfold bvLitBytesSpec; dsimp only; c0_hstraight
                            c0_call hLitBytes; unfold bvLitBytesSpec; dsimp only; c0_hstraight
                            c0_call hLitBytes; unfold bvLitBytesSpec; dsimp only; c0_hstraight
                            have hnc_j : BitVec.ofNat 32 (pass1Nc g msB k) + 3#32 =
                                BitVec.ofNat 32 (pass1Nc g msB (k + 1)) := by
                              rw [show (3#32 : BitVec 32) = BitVec.ofNat 32 3 from rfl,
                                bv32_add_ofNat_lt (by omega), hnc1]
                            rw [hmv_fin, hnc_j, pass1_and_bb_eq hk hmk_g hd (hlen ▸ hbd) (by omega)]
                            exact hJ2 () m' ⟨rfl, by omega, by omega⟩)
              · have hmk_g : msB.getD (g.A + 1 + k) false = false := by
                  change (marksToBool marks).getD (g.A + 1 + k) false = false
                  rw [marksToBool_getD marks (by rw [hms_l, hlen]; omega)]; exact hmk_f
                have ⟨hmv, hnc, _, hbb⟩ := pass1_succ_false g msB root hk hmk_g
                change J1 (BitVec.ofNat 32 (pass1Mv g msB root k),
                  BitVec.ofNat 32 (pass1Nc g msB k),
                  BitVec.ofNat 64 (pass1BodyBytes g msB root k), ()) m'
                rw [← hmv, ← hnc, ← hbb]; exact hJ1 () m' ⟨rfl, hmv ▸ hmv_lt, hnc ▸ hnc_lt⟩)
        · have hk_eq : k = g.nodes.size := by omega
          subst hk_eq
          c0_call hDecLen; unfold bvDecLenSpec; dsimp only; c0_hstraight
          c0_call hDecLen; unfold bvDecLenSpec; dsimp only; c0_hstraight
          have ⟨_, _, hdbs_len, hdbs_eq⟩ := pass1_end_eq g msB root hrt0
          have ⟨hmv_to, hnc_to, hdbs_lt64, htotal_eq⟩ :=
            postPass1_hdr_eqs g msB root hnc_lt hmv_lt (hlen ▸ hbd) hrt0
          let cnf := tseitin g msB { toBitVec := root }
          let dbs := encodeDimacs cnf
          let hdrBytes := dimacsHeaderPrefix ++ natToBytes (cnfMaxVar cnf) ++
            [asciiSpace] ++ natToBytes cnf.clauses.size ++ [asciiNewline]
          let tailBytes := encodeDimacsClause
            (CNF.Clause.ofLiterals [litToDimacs { toBitVec := root }])
          rw [htotal_eq]
          refine wp_oomJoin workBase avail hdr R _
            (fun hdr' m'' hm'' => (hpost false hdr' m'').2 rfl (by framecalc using hm''))
            fun _ hJoom2 => by
              c0_hstraight
              by_cases htb : 4294967295 < dbs.length
              · refine wp_jnz_true (decide_eq_true (by
                  rw [show (4294967295 : BitVec 64).toNat = 4294967295 from rfl,
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdbs_lt64]; omega)) ?_
                exact hJoom2 m' (sep_mono (fun _ => bvCoiMem_to_hdrRegion
                  hfit haig_ge hmptr hm_ge' haig_end') hm)
              · refine wp_jnz_false (decide_eq_false (by
                  rw [show (4294967295 : BitVec 64).toNat = 4294967295 from rfl,
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdbs_lt64]; omega)) ?_
                have hwe_nat : hdr.work_end.toNat = workBase.toNat + avail := by
                  rw [hwe, bv64_add_ofNat_toNat (by omega)]
                have hfl_nat : (hdr.marks_ptr + hdr.aig_len.setWidth 64).toNat =
                    marksPtr.toNat + marks.length := by
                  rw [hmp, BitVec.toNat_add, BitVec.toNat_setWidth, hms_l,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                c0_hstraight
                refine wp_jnz_false (decide_eq_false (by rw [hwe_nat, hfl_nat]; omega)) ?_
                have hsub_nat : (hdr.work_end - (hdr.marks_ptr + hdr.aig_len.setWidth 64)).toNat =
                    workBase.toNat + avail - (marksPtr.toNat + marks.length) := by
                  rw [bv64_sub_toNat (by rw [hwe_nat, hfl_nat]; omega), hwe_nat, hfl_nat]
                c0_hstraight
                by_cases hroom :
                    workBase.toNat + avail - (marksPtr.toNat + marks.length) < dbs.length
                · refine wp_jnz_true (decide_eq_true (by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdbs_lt64, hsub_nat]; omega)) ?_
                  exact hJoom2 m' (sep_mono (fun _ => bvCoiMem_to_hdrRegion
                    hfit haig_ge hmptr hm_ge' haig_end') hm)
                · refine wp_jnz_false (decide_eq_false (by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdbs_lt64, hsub_nat]; omega)) ?_
                  let dimacsStart : BitVec 64 := hdr.work_end - BitVec.ofNat 64 dbs.length
                  have hds_nat : dimacsStart.toNat = workBase.toNat + avail - dbs.length := by
                    dsimp only [dimacsStart, dbs, cnf] at hroom ⊢
                    rw [bv64_sub_toNat (by rw [hwe_nat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt hdbs_lt64]; omega), hwe_nat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt hdbs_lt64]
                  have hds_ge_m : marksPtr.toNat + marks.length ≤ dimacsStart.toNat := by omega
                  have hds_end : dimacsStart.toNat + dbs.length = workBase.toNat + avail := by omega
                  have hm_reg := bvCoiTail_to_prefixRegion hfit hds_ge_m hds_end hm; clear hm
                  let restLen := (pass1Bytes g msB g.nodes.size ++ tailBytes).length
                  have hdbs_split : dbs.length = hdrBytes.length + restLen := by
                    dsimp only [dbs, hdrBytes, tailBytes, restLen]
                    rw [hdbs_eq, List.append_assoc, List.length_append]
                  have hds_hdr_lt : dimacsStart.toNat + hdrBytes.length < 2 ^ 64 := by omega
                  rw [hdbs_split, region_split (by omega)] at hm_reg; c0_hstraight
                  c0_call hWriteHdr; unfold bvWriteDimacsHdrSpec; dsimp only
                  have hhdr_bs : dimacsHeaderPrefix ++
                      natToBytes (BitVec.ofNat 32 (pass1Mv g msB root g.nodes.size)).toNat ++
                      [asciiSpace] ++
                      natToBytes (BitVec.ofNat 32 (pass1Nc g msB g.nodes.size)).toNat ++
                      [asciiNewline] = hdrBytes := by rw [hmv_to, hnc_to]
                  rw [hhdr_bs]
                  refine ⟨_, hds_hdr_lt, by framecalc using hm_reg, fun m1 hm1 => ?_⟩
                  c0_hstraight
                  have hvalid : ValidDimacsCnf cnf := by
                    apply validDimacs_tseitin_of_counts msB
                    · rw [← hmv_to]; unfold dimacsBound; omega
                    · rw [← hnc_to]; unfold dimacsBound; omega
                  exact wp_pass2 hWriteLit hWriteEnd workBase aigPtr marksPtr dimacsStart avail hdr
                    g aigUsed marks root hdrBytes R m1 hfit haig_ge hmptr haig_end' hwf hnum hlen
                    hbd_lt haig_w haig_l hms_l hrt0 rfl hvalid htb hds_ge_m hds_end hds_nat
                    (by dsimp only [pass2Frame]; framecalc using hm1)
                    fun hdr' m' => (hpost true hdr' m').1 rfl)

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

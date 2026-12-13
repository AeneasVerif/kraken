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
public import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Tseitin.bv_dimacs_write_clauses
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes

/-!
# WP Soundness Proof for `bv_dimacs_write` (`Proofs.Tseitin.bv_dimacs_write`)

Proves `bv_dimacs_write_bytes_at_wp`, `bv_dimacs_write_at_wp`, and `bv_dimacs_write_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Proofs.Lib LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Src.Tseitin
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib

open scoped LeanQbe.T.C0Grind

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
    (hQ : ∀ hdr' : BVHdrState,
      hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } →
      ∀ m', (bvHdrMem h hdr' ⋆ R) m' → Q (false, ()) m') :
    wp Γ Q X (oomRet h) m := by
  unfold oomRet
  sym =>
    fsteps
    ftactic =>
      refine hQ { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } rfl _
        (by framecalc)

private theorem wp_maxUpdate {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a b : Val i32) (k : Tup Val [i32] → Expr Val Cont rs)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (max a.toNat b.toNat), ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun _ => Blocks.cons k Blocks.nil) fun Js =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ugt i32 Ty.bool rfl, (Arg.var a, Arg.var b, ())⟩ fun c =>
        Expr.jnz (Arg.var c.1)
          (Expr.jump Js.1 (Arg.var a, ())) (Expr.jump Js.1 (Arg.var b, ()))) m := by
  refine wp_join_state_pure (ts := [i32]) (α := Val i32 × Unit)
    (fun s => (s.1, ())) (fun s => s.1 = BitVec.ofNat 32 (max a.toNat b.toNat))
    (fun _ s hs => by rw [Blocks.get_here]; exact hs ▸ hk) fun _ hJ => ?_
  sym =>
    fsteps
    · ftactic =>
        exact hJ (a, ()) (BitVec.eq_of_toNat_eq (by
          rw [Nat.max_eq_left (by c0_grind), BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt]))
    · ftactic =>
        exact hJ (b, ()) (BitVec.eq_of_toNat_eq (by
          rw [Nat.max_eq_right (by c0_grind), BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt]))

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
  sym =>
    fsteps
    ftactic =>
      refine hQ { hdr with dimacs_start := start, dimacs_len := len32 } rfl rfl _ (by framecalc)

private theorem wp_storeHdrDimacsTail {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (h start len64 : BitVec 64) (hdr : BVHdrState) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (bvHdrMem h hdr ⋆ R) m)
    (hQ : ∀ hdr' : BVHdrState, hdr'.dimacs_start = start →
      hdr'.dimacs_len = len64.setWidth 32 →
      hdr' = { hdr with dimacs_start := start, dimacs_len := len64.setWidth 32 } →
      ∀ m', (bvHdrMem h hdr' ⋆ R) m' → Q (true, ()) m') :
    wp Γ Q X
      (Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 72#64, ())⟩ fun p1 =>
       Expr.store (t := i64) (Arg.var start) (Arg.var p1.1)
       (Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var len64, ())⟩ fun p2 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var h, Arg.imm 124#64, ())⟩ fun p3 =>
        Expr.store (t := i32) (Arg.var p2.1) (Arg.var p3.1)
          (Expr.ret (Arg.imm (t := Ty.bool) true, ())))) m := by
  sym =>
    fsteps
    ftactic =>
      refine hQ { hdr with dimacs_start := start, dimacs_len := len64.setWidth 32 } rfl rfl rfl _
        (by framecalc)

private theorem wp_oomJoinP {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (φ : Prop) (hp : BitVec 64) (hdr : BVHdrState) (bodyFrame : Mem 64 → Prop) (m : Mem 64)
    (hfail : φ → ∀ hdr' : BVHdrState,
      hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } →
      ∀ m', (bvHdrMem hp hdr' ⋆ bodyFrame) m' → Q (false, ()) m')
    {k : Tup Cont [[]] → Expr Val Cont [Ty.bool]}
    (hk : ∀ J : Cont [],
      (∀ m', φ ∧ (bvHdrMem hp hdr ⋆ bodyFrame) m' → J () m') →
      wp Γ Q X (k (J, ())) m) :
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => oomRet hp) Blocks.nil) k) m :=
  wp_join0 (fun m' => φ ∧ (bvHdrMem hp hdr ⋆ bodyFrame) m')
    (fun _ m' ⟨hφ, hm'⟩ => by
      rw [Blocks.get_here]
      exact wp_oomRet hp hdr bodyFrame m' (by framecalc using hm') fun hdr' hhdr' m'' hm'' =>
        hfail hφ hdr' hhdr' m'' (by framecalc using hm''))
    hk

private theorem nat_sub_wrap64_eq {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    (2 ^ 64 - b + a) % 2 ^ 64 = a - b := by
  have h1 : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by
    generalize 2 ^ 64 = M at ha ⊢; c0_grind
  rw [h1, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by generalize 2 ^ 64 = M at ha ⊢; c0_grind)

private theorem wp_root0 {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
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
    Func.wp Γ Src.Tseitin.bv_dimacs_write_body ⟨workBase, 0#32, ()⟩ m Q X := by
  have hwe_nat : hdr.work_end.toNat = workBase.toNat + avail := by
    rw [hwe]; exact bv64_add_ofNat_toNat hfit
  have hfl_nat : (workBase + 128#64).toNat = workBase.toNat + 128 :=
    bv64_add_ofNat_toNat (by c0_grind)
  sym =>
    fsteps_nogrp
    ftactic =>
      rw [hwb]
      refine wp_oomJoinP True workBase hdr (region (workBase + 128#64) (avail - 128) ⋆ R) _
        (fun _ hdr' _ m'' hm'' => (hpost false hdr' m'').2 rfl (by framecalc))
        fun _ _ => ?_
      have hfl_mod0 : (workBase.toNat + 128) % 2 ^ 64 = workBase.toNat + 128 :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hav _) hfit)
      have h128_lit : (128 : BitVec 64).toNat = 128 := rfl
      have h128_lit' : (128#64 : BitVec 64).toNat = 128 := rfl
      have h12_lit : (12 : BitVec 64).toNat = 12 := rfl
      have h12_lit' : (12#64 : BitVec 64).toNat = 12 := rfl
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨trivial, by framecalc⟩
        · ftactic =>
            try rw [h128_lit] at hc; try rw [h128_lit'] at hc
            try rw [h12_lit] at hc; try rw [h12_lit'] at hc
            try rw [Nat.mod_eq_of_lt (by decide : 128 < 2 ^ 64)] at hc
            try rw [Nat.mod_eq_of_lt (by decide : 12 < 2 ^ 64)] at hc
            try rw [hfl_mod0] at hc; try rw [hwe_nat] at hc
            try rw [nat_sub_wrap64_eq (Nat.add_le_add_left hav _) hfit] at hc
            have hrem : 12 ≤ avail - 128 := by c0_grind
            clear hc
            simp only [hwe]
            let start0 := workBase + BitVec.ofNat 64 avail - 12#64
            have hstart0_eq : start0.toNat = workBase.toNat + avail - 12 := by
              have h1 := bv64_add_ofNat_toNat hfit
              rw [bv64_sub_toNat (by rw [h1]; change 12 ≤ _; omega), h1]; rfl
            have hsp : region (workBase + 128#64) (avail - 128) =
                (region (workBase + 128#64) (start0.toNat - (workBase.toNat + 128)) ⋆
                  region start0 10 ⋆ region (start0 + 10#64) 2) := by
              rw [show avail - 128 = (start0.toNat - (workBase.toNat + 128)) + (10 + 2) by omega,
                region_split (by omega), region_split (by omega)]
              have heq1 : (workBase + 128#64) +
                  BitVec.ofNat 64 (start0.toNat - (workBase.toNat + 128)) = start0 := by
                apply BitVec.eq_of_toNat_eq
                rw [bv64_add_ofNat_toNat (by rw [hfl_nat]; omega), hfl_nat, hstart0_eq]; omega
              rw [heq1, sep_assoc]
            rw [hsp] at hm
            let hdrBytes := dimacsHeaderPrefix ++ natToBytes 0 ++ [asciiSpace] ++
              natToBytes 1 ++ [asciiNewline]
            have hhdr_len : hdrBytes.length = 10 := by
              simp [hdrBytes, dimacsHeaderPrefix, natToBytes_lt_10]
            apply wp_call_of_spec; apply hWriteHdr
            try dsimp only [bvWriteDimacsHdrSpec, vals, Arg.val, Prod.fst, Prod.snd]
            refine ⟨_, by change start0.toNat + hdrBytes.length < 2 ^ 64; rw [hhdr_len]; c0_grind,
              by change (region start0 hdrBytes.length ⋆ _) m; rw [hhdr_len]; framecalc,
              fun m1 hm1 => ?_⟩
            try dsimp only [vals, Arg.val, Prod.fst, Prod.snd] at hm1 ⊢
            apply wp_call_of_spec; apply hWriteEnd
            try dsimp only [bvWriteClauseEndSpec, vals, Arg.val, Prod.fst, Prod.snd]
            refine ⟨_, by
              have hlen10 : (dimacsHeaderPrefix ++ natToBytes (0#32 : BitVec 32).toNat ++
                  [asciiSpace] ++ natToBytes (1#32 : BitVec 32).toNat ++
                  [asciiNewline]).length = 10 := hhdr_len
              change (start0 + BitVec.ofNat 64
                (dimacsHeaderPrefix ++ natToBytes (0#32 : BitVec 32).toNat ++ [asciiSpace] ++
                  natToBytes (1#32 : BitVec 32).toNat ++ [asciiNewline]).length).toNat + 2 < 2 ^ 64
              rw [hlen10]; c0_grind,
              by framecalc using hm1, fun m2 hm2 => ?_⟩
            try dsimp only [vals, Arg.val, Prod.fst, Prod.snd] at hm2 ⊢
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
              rw [← hbytes_eq]; framecalc using hm2
            exact wp_storeHdrDimacsRet workBase start0 12#32 hdr
              (region (workBase + 128#64) (start0.toNat - (workBase.toNat + 128)) ⋆
                bytes start0 (encodeDimacs (tseitin g marks (UInt32.ofBitVec 0#32))) ⋆ R)
              m2 hm2_bytes fun hdr' hs hl m3 hm3 =>
                (hpost true hdr' m3).1 rfl
                  ⟨hvalid0,
                    by
                      rw [hs, hstart0_eq, henc0]
                      simp [dimacsHeaderPrefix, natToBytes_lt_10]; c0_grind,
                    by rw [hl, henc0]; simp [dimacsHeaderPrefix, natToBytes_lt_10],
                    by rw [hs, hstart0_eq]; c0_grind,
                    by rw [hs]; framecalc using hm3⟩

private theorem bytes_tail_split_region {marksEnd dimacsStart : BitVec 64}
    {tailBs : List UInt8} {dbsLen : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hge : marksEnd.toNat ≤ dimacsStart.toNat)
    (hend : dimacsStart.toNat + dbsLen = marksEnd.toNat + tailBs.length)
    (hfit : tailBs.length ≤ 2 ^ 64)
    (hds_eq : marksEnd + BitVec.ofNat 64 (dimacsStart.toNat - marksEnd.toNat) = dimacsStart)
    (hm : (bytes marksEnd tailBs ⋆ F) m) :
    (region dimacsStart dbsLen ⋆
      bytes marksEnd (tailBs.take (dimacsStart.toNat - marksEnd.toNat)) ⋆ F) m := by
  let k := dimacsStart.toNat - marksEnd.toNat
  have hk_le : k ≤ tailBs.length := by c0_grind
  have hd_len : (tailBs.drop k).length = dbsLen := by rw [List.length_drop]; c0_grind
  have h1 : bytes marksEnd tailBs =
      (bytes marksEnd (tailBs.take k) ⋆ bytes dimacsStart (tailBs.drop k)) := by
    change Eq (tailBs.At marksEnd) =
      (Eq ((tailBs.take k).At marksEnd) ⋆ Eq ((tailBs.drop k).At dimacsStart))
    have he := eq_append_At marksEnd (tailBs.take k) (tailBs.drop k)
      (by simp only [List.length_take_of_le hk_le, List.length_drop]; c0_grind)
    rw [List.take_append_drop, List.length_take_of_le hk_le, hds_eq] at he
    exact he
  rw [h1] at hm
  have hm' : (bytes dimacsStart (tailBs.drop k) ⋆
      (bytes marksEnd (tailBs.take (dimacsStart.toNat - marksEnd.toNat)) ⋆ F)) m := by
    framecalc using hm
  have h' := sep_mono (P := bytes dimacsStart (tailBs.drop k)) (P' := region dimacsStart dbsLen)
    (fun _ h => hd_len ▸ bytes_to_region h) hm'
  framecalc using h'

private theorem postPass1_split_mem {h dataBase aigPtr marksPtr : BitVec 64} {dataAvail : Nat}
    {hdr : BVHdrState} {aigUsed : List (BitVec 64)} {marks preBs tailBs : List UInt8}
    {dbsLen hdrLen restLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : dataBase.toNat + dataAvail < 2 ^ 64)
    (hwe_nat : hdr.work_end.toNat = dataBase.toNat + dataAvail)
    (hm_ge' : marksPtr.toNat + marks.length ≤ dataBase.toNat + dataAvail)
    (htail_len : tailBs.length = dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length))
    (hroom : dbsLen ≤ dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length))
    (hdbs_lt64 : dbsLen < 2 ^ 64)
    (hdbs_split : dbsLen = hdrLen + restLen)
    (hm : (bvHdrMem h hdr ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
      bytes marksPtr marks ⋆ bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R) m) :
    let dimacsStart := hdr.work_end - BitVec.ofNat 64 dbsLen
    marksPtr.toNat + marks.length ≤ dimacsStart.toNat ∧
    dimacsStart.toNat + dbsLen = dataBase.toNat + dataAvail ∧
    dimacsStart.toNat + hdrLen < 2 ^ 64 ∧
    (region dimacsStart hdrLen ⋆
      region (dimacsStart + BitVec.ofNat 64 hdrLen) restLen ⋆
      bytes (marksPtr + BitVec.ofNat 64 marks.length)
        (tailBs.take (dimacsStart.toNat - (marksPtr.toNat + marks.length))) ⋆
      bvHdrMem h hdr ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
      bytes marksPtr marks ⋆ R) m := by
  dsimp only
  have hds_nat : (hdr.work_end - BitVec.ofNat 64 dbsLen).toNat =
      dataBase.toNat + dataAvail - dbsLen := by
    rw [bv64_sub_toNat (by rw [hwe_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdbs_lt64]; c0_grind),
      hwe_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdbs_lt64]
  have hme_nat : (marksPtr + BitVec.ofNat 64 marks.length).toNat =
      marksPtr.toNat + marks.length := bv64_add_ofNat_toNat (by c0_grind)
  have hds_eq_me : (marksPtr + BitVec.ofNat 64 marks.length) +
      BitVec.ofNat 64 ((hdr.work_end - BitVec.ofNat 64 dbsLen).toNat -
        (marksPtr + BitVec.ofNat 64 marks.length).toNat) =
      hdr.work_end - BitVec.ofNat 64 dbsLen := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_add_ofNat_toNat (by rw [hme_nat, hds_nat]; c0_grind), hme_nat, hds_nat]; c0_grind
  have hm_ts := bytes_tail_split_region
    (marksEnd := marksPtr + BitVec.ofNat 64 marks.length)
    (dimacsStart := hdr.work_end - BitVec.ofNat 64 dbsLen) (dbsLen := dbsLen) (m := m)
    (by rw [hme_nat, hds_nat]; c0_grind) (by rw [hme_nat, hds_nat, htail_len]; c0_grind)
    (by c0_grind) hds_eq_me (by framecalc using hm)
  rw [hme_nat, hdbs_split, region_split (by c0_grind)] at hm_ts
  exact ⟨by rw [hds_nat]; c0_grind, by rw [hds_nat]; c0_grind, by rw [hds_nat]; c0_grind,
    by framecalc using hm_ts⟩

private theorem bv32_idx_succ (A k : Nat) :
    BitVec.ofNat 32 (A + 1 + k) + 1 = BitVec.ofNat 32 (A + 1 + (k + 1)) := by
  rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]

private theorem pass1_inv_zero (g : Aig) (msB : Array Bool) (root : BitVec 32) {m : Mem 64}
    (hrt : (root >>> 1).toNat + 1 < 2 ^ 28) :
    0 ≤ g.nodes.size ∧ m = m ∧ pass1Mv g msB root 0 < 2 ^ 28 ∧ pass1Nc g msB 0 < 2 ^ 28 ∧
      ∀ j ≤ 0, pass1Nc g msB j < 2 ^ 28 := by
  have ⟨hmv0, hnc0, _, _⟩ := pass1_zero g msB root
  refine ⟨Nat.zero_le _, rfl, by rw [hmv0]; exact hrt, by rw [hnc0]; decide, fun j hj => ?_⟩
  obtain rfl : j = 0 := by c0_grind
  change pass1Nc g msB 0 < 2 ^ 28; rw [hnc0]; decide

private theorem gate_step_bounds {g : Aig} {aigUsed : List (BitVec 64)} {marks : List UInt8}
    {aigLen : BitVec 32} {k : Nat} (hk : k < g.nodes.size)
    (hlen : aigLen.toNat = g.A + 1 + g.nodes.size) (hbd_lt : aigLen.toNat < 2 ^ 28)
    (haig_l : aigUsed.length = aigLen.toNat) (hms_l : marks.length = aigLen.toNat) :
    let idx := BitVec.ofNat 32 (g.A + 1 + k)
    idx.toNat = g.A + 1 + k ∧
    (BitVec.setWidth 64 idx).toNat = g.A + 1 + k ∧
    g.A + 1 + k < marks.length ∧
    (BitVec.setWidth 64 idx).toNat < marks.length ∧
    marks.length ≤ 2 ^ 64 ∧
    g.A + 1 + k < aigUsed.length ∧
    (BitVec.setWidth 64 idx).toNat < aigUsed.length := by
  dsimp only
  have h1 : (BitVec.ofNat 32 (g.A + 1 + k)).toNat = g.A + 1 + k := Nat.mod_eq_of_lt (by c0_grind)
  have h2 : (BitVec.setWidth 64 (BitVec.ofNat 32 (g.A + 1 + k))).toNat = g.A + 1 + k := by
    rw [bv32_setWidth64_toNat, h1]
  exact ⟨h1, h2, by c0_grind, by c0_grind, by c0_grind, by c0_grind, by c0_grind⟩

private theorem pass2_ite_eqs (g : Aig) (msB : Array Bool) (root : BitVec 32)
    (hdrBytes tailBytes : List UInt8) (dimacsStart : BitVec 64) {dbsLen k2 : Nat}
    (hk2 : k2 < g.nodes.size) (hmk_g : msB.getD (g.A + 1 + k2) false = true) {c t f : UInt32}
    (hd : detectIte g k2 hk2 = some (c, t, f))
    (hdbs_split : dbsLen = hdrBytes.length + (pass1Bytes g msB g.nodes.size ++ tailBytes).length)
    (hds_lt : dimacsStart.toNat + dbsLen < 2 ^ 64) :
    let restLen := (pass1Bytes g msB g.nodes.size ++ tailBytes).length
    let cb := (iteClauses (g.A + 1 + k2) { toBitVec := c.toBitVec }
      { toBitVec := t.toBitVec } { toBitVec := f.toBitVec }).flatMap encodeDimacsClause
    restLen - (pass1Bytes g msB k2).length =
      cb.length + (restLen - (pass1Bytes g msB (k2 + 1)).length) ∧
    (hdrBytes ++ pass1Bytes g msB k2).length + cb.length ≤ 2 ^ 64 ∧
    (dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB k2).length).toNat +
      (cb.length + (restLen - (pass1Bytes g msB (k2 + 1)).length)) < 2 ^ 64 ∧
    (hdrBytes ++ pass1Bytes g msB k2) ++ cb = hdrBytes ++ pass1Bytes g msB (k2 + 1) := by
  dsimp only
  have ⟨_, _, hbytes, _⟩ := pass1_succ_true_ite g msB root hk2 hmk_g hd
  have hk1_le := pass1Bytes_len_mono msB (root := root)
    (by c0_grind : k2 + 1 ≤ g.nodes.size) (Nat.le_refl _)
  have hlen_step : (pass1Bytes g msB (k2 + 1)).length = (pass1Bytes g msB k2).length +
      ((iteClauses (g.A + 1 + k2) { toBitVec := c.toBitVec }
        { toBitVec := t.toBitVec } { toBitVec := f.toBitVec }).flatMap encodeDimacsClause).length :=
    by rw [hbytes, List.length_append]
  simp only [List.length_append] at hdbs_split ⊢
  have hcur := bv64_add_ofNat_toNat (a := dimacsStart)
    (n := hdrBytes.length + (pass1Bytes g msB k2).length) (by c0_grind)
  exact ⟨by c0_grind, by c0_grind, by rw [hcur]; c0_grind, by rw [List.append_assoc, ← hbytes]⟩

private theorem pass2_and_eqs (g : Aig) (msB : Array Bool) (root : BitVec 32)
    (hdrBytes tailBytes : List UInt8) (dimacsStart : BitVec 64) {dbsLen k2 : Nat}
    (hk2 : k2 < g.nodes.size) (hmk_g : msB.getD (g.A + 1 + k2) false = true)
    (hd : detectIte g k2 hk2 = none)
    (hdbs_split : dbsLen = hdrBytes.length + (pass1Bytes g msB g.nodes.size ++ tailBytes).length)
    (hds_lt : dimacsStart.toNat + dbsLen < 2 ^ 64) :
    let restLen := (pass1Bytes g msB g.nodes.size ++ tailBytes).length
    let cb := (andClauses (g.A + 1 + k2) { toBitVec := (g.nodes[k2]'hk2).1.toBitVec }
      { toBitVec := (g.nodes[k2]'hk2).2.toBitVec }).flatMap encodeDimacsClause
    restLen - (pass1Bytes g msB k2).length =
      cb.length + (restLen - (pass1Bytes g msB (k2 + 1)).length) ∧
    (hdrBytes ++ pass1Bytes g msB k2).length + cb.length ≤ 2 ^ 64 ∧
    (dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB k2).length).toNat +
      (cb.length + (restLen - (pass1Bytes g msB (k2 + 1)).length)) < 2 ^ 64 ∧
    (hdrBytes ++ pass1Bytes g msB k2) ++ cb = hdrBytes ++ pass1Bytes g msB (k2 + 1) := by
  dsimp only
  have ⟨_, _, hbytes, _⟩ := pass1_succ_true_and g msB root hk2 hmk_g hd
  have hk1_le := pass1Bytes_len_mono msB (root := root)
    (by c0_grind : k2 + 1 ≤ g.nodes.size) (Nat.le_refl _)
  have hlen_step : (pass1Bytes g msB (k2 + 1)).length = (pass1Bytes g msB k2).length +
      ((andClauses (g.A + 1 + k2) { toBitVec := (g.nodes[k2]'hk2).1.toBitVec }
        { toBitVec := (g.nodes[k2]'hk2).2.toBitVec }).flatMap encodeDimacsClause).length :=
    by rw [hbytes, List.length_append]
  simp only [List.length_append] at hdbs_split ⊢
  have hcur := bv64_add_ofNat_toNat (a := dimacsStart)
    (n := hdrBytes.length + (pass1Bytes g msB k2).length) (by c0_grind)
  exact ⟨by c0_grind, by c0_grind, by rw [hcur]; c0_grind, by rw [List.append_assoc, ← hbytes]⟩

private theorem pass2_root_eqs (g : Aig) (msB : Array Bool) (root : BitVec 32)
    (hdrBytes tailBytes dbs : List UInt8) (dimacsStart : BitVec 64)
    (hdbs_eq : dbs = hdrBytes ++ pass1Bytes g msB g.nodes.size ++ tailBytes)
    (htb_def : tailBytes =
      encodeDimacsClause (CNF.Clause.ofLiterals [litToDimacs { toBitVec := root }]))
    (hds_lt : dimacsStart.toNat + dbs.length < 2 ^ 64) :
    let restLen := (pass1Bytes g msB g.nodes.size ++ tailBytes).length
    let rcb := encodeDimacsLit (litToDimacs { toBitVec := root }) ++ [asciiZero, asciiNewline]
    let rcbLen := (encodeDimacsLit (litToDimacs { toBitVec := root })).length + 2
    restLen - (pass1Bytes g msB g.nodes.size).length = rcbLen + 0 ∧
    (hdrBytes ++ pass1Bytes g msB g.nodes.size).length + rcbLen ≤ 2 ^ 64 ∧
    (dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB g.nodes.size).length).toNat +
      (rcbLen + 0) < 2 ^ 64 ∧
    (hdrBytes ++ pass1Bytes g msB g.nodes.size) ++ rcb = dbs := by
  dsimp only; subst htb_def
  have htb_eq : encodeDimacsClause (CNF.Clause.ofLiterals [litToDimacs { toBitVec := root }]) =
      encodeDimacsLit (litToDimacs { toBitVec := root }) ++ [asciiZero, asciiNewline] := by
    simp [encodeDimacsClause_ofLiterals]
  rw [hdbs_eq, htb_eq] at hds_lt ⊢
  simp only [List.append_assoc, List.length_append, List.length_cons, List.length_nil] at hds_lt ⊢
  have hcur := bv64_add_ofNat_toNat (a := dimacsStart)
    (n := (hdrBytes ++ pass1Bytes g msB g.nodes.size).length)
    (by simp only [List.length_append]; c0_grind)
  simp only [List.length_append] at hcur ⊢
  exact ⟨by c0_grind, by c0_grind, by rw [hcur]; c0_grind, trivial⟩

/-- Exact pure feasibility condition deciding whether `bv_dimacs_write(h, root)` (`root ≠ 0#32`)
returns `true` without exhausting clause count or buffer capacity. -/
@[expose] public def bvDimacsFits (g : Aig) (marks : List UInt8) (root : BitVec 32)
    (tailLen : Nat) : Prop :=
  (∀ k ≤ g.nodes.size, pass1Nc g (marksToBool marks) k < 2 ^ 28) ∧
  (encodeDimacs (Ref.Tseitin.tseitin g (marksToBool marks) (UInt32.ofBitVec root))).length ≤
    min 4294967295 tailLen

private theorem bv8_zext32_ne_zero {b : UInt8}
    (h : ¬ BitVec.setWidth 32 (BitVec.ofNat 8 b.toNat) = 0) : b.toNat ≠ 0 := by
  intro h0; exact h (by rw [h0]; rfl)

private theorem bv8_zext32_eq_zero {b : UInt8}
    (h : BitVec.setWidth 32 (BitVec.ofNat 8 b.toNat) = 0) : b.toNat = 0 := by
  have h1 := congrArg BitVec.toNat h
  have hb := b.toNat_lt
  have hb32 : b.toNat < 2 ^ 32 := Nat.lt_trans hb (by decide : 2 ^ 8 < 2 ^ 32)
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hb32] at h1
  exact h1

private theorem marks_getD_true_of_load {marks : List UInt8} {i idx : Nat}
    (hc : ¬ BitVec.setWidth 32 (BitVec.ofInt 8
      (Int.ofBytes (List.take 1 (List.drop i marks)))) = 0)
    (hlt : idx < marks.length) (hi : i = idx) :
    (marksToBool marks).getD idx false = true := by
  subst hi; rw [bv8_ofInt_ofBytes_take1_drop hlt] at hc
  exact marksToBool_true_of_ne marks hlt (bv8_zext32_ne_zero hc)

private theorem marks_getD_false_of_load {marks : List UInt8} {i idx : Nat}
    (hc : BitVec.setWidth 32 (BitVec.ofInt 8
      (Int.ofBytes (List.take 1 (List.drop i marks)))) = 0)
    (hlt : idx < marks.length) (hi : i = idx) :
    (marksToBool marks).getD idx false = false := by
  subst hi; rw [bv8_ofInt_ofBytes_take1_drop hlt] at hc
  exact marksToBool_false_of_eq marks hlt (bv8_zext32_eq_zero hc)

private theorem wrap64_bound_sub (d : Nat) (hd : d ≤ 268435456) :
    (2 ^ 64 - d % 2 ^ 64 + 268435456) % 2 ^ 64 = 268435456 - d := by
  have h268 : 268435456 < 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hd h268)]
  exact nat_sub_wrap64_eq hd h268

private theorem pass1_nc_oom_not_fits {g : Aig} {marks : List UInt8} {root : BitVec 32}
    {tailLen k d : Nat} (hk : k < g.nodes.size) (hd : d ≤ 268435456)
    (hnc1 : pass1Nc g (marksToBool marks) (k + 1) = pass1Nc g (marksToBool marks) k + d)
    (hc : (2 ^ 64 - d % 2 ^ 64 + 268435456) % 2 ^ 64 ≤
      pass1Nc g (marksToBool marks) k % 2 ^ 32 % 2 ^ 64) :
    ¬ bvDimacsFits g marks root tailLen := by
  rw [wrap64_bound_sub d hd] at hc
  rintro ⟨hnc_all, _⟩
  have hk0 := hnc_all k (by c0_grind)
  have hk1 := hnc_all (k + 1) (by c0_grind)
  rw [Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind)] at hc
  c0_grind

private theorem pass1_nc_ok_of_not_le {n d : Nat} (hlt : n < 2 ^ 28) (hd : d ≤ 268435456)
    (hc : ¬ (2 ^ 64 - d % 2 ^ 64 + 268435456) % 2 ^ 64 ≤ n % 2 ^ 32 % 2 ^ 64) :
    n + d < 2 ^ 28 := by
  rw [wrap64_bound_sub d hd, Nat.mod_eq_of_lt (by c0_grind), Nat.mod_eq_of_lt (by c0_grind)] at hc
  c0_grind

private theorem pass1_nc_step_bv {a b d : Nat} (h : b = a + d) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 d = BitVec.ofNat 32 b := by
  rw [← BitVec.ofNat_add, h]

private theorem num_atoms_add1_eq {num_atoms : BitVec 32} {A : Nat}
    (hnum : num_atoms.toNat = A) (hbd : A < 2 ^ 28) :
    num_atoms + 1 = BitVec.ofNat 32 (A + 1 + 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hnum, show (1 : BitVec 32).toNat = 1 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by c0_grind)]

private theorem oomFrame_in {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F)) m := sep_ac hm

private theorem oomFrame_out {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m := sep_ac hm

private def p1RestPred (A B E F : Mem 64 → Prop) : Mem 64 → Prop :=
  A ⋆ B ⋆ E ⋆ F

private theorem p1_load_frame {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (hm : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F) m) :
    (C ⋆ (D ⋆ p1RestPred A B E F)) m := by unfold p1RestPred; exact sep_ac hm

private theorem p1_oom_from_load {A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (hm : (C ⋆ (D ⋆ p1RestPred A B E F)) m) :
    (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F)) m := by unfold p1RestPred at hm; exact sep_ac hm

private def p2FramePred (A B C D E F : Mem 64 → Prop) : Mem 64 → Prop :=
  A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F

private def p2WritePred (dimacsStart : BitVec 64) (curBs : List UInt8)
    (remLen : Nat) : Mem 64 → Prop :=
  bytes dimacsStart curBs ⋆ region (dimacsStart + BitVec.ofNat 64 curBs.length) remLen

private def p2DetectRestPred (W A B E F : Mem 64 → Prop) : Mem 64 → Prop :=
  W ⋆ A ⋆ B ⋆ E ⋆ F

private theorem p2_hdr_frame {H R1 E A B C D F : Mem 64 → Prop} {m : Mem 64}
    (hm : (H ⋆ R1 ⋆ E ⋆ A ⋆ B ⋆ C ⋆ D ⋆ F) m) :
    (H ⋆ (R1 ⋆ p2FramePred A B C D E F)) m := by unfold p2FramePred; exact sep_ac hm

private theorem p2_init_frame {dimacsStart : BitVec 64} {hdrBytes : List UInt8}
    {restLen : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes dimacsStart hdrBytes ⋆
      (region (dimacsStart + BitVec.ofNat 64 hdrBytes.length) restLen ⋆ P)) m) :
    (p2WritePred dimacsStart hdrBytes restLen ⋆ P) m := by
  unfold p2WritePred; exact sep_ac hm

private theorem p2_load_frame {W A B C D E F : Mem 64 → Prop} {m : Mem 64}
    (hm : (W ⋆ p2FramePred A B C D E F) m) :
    (C ⋆ (D ⋆ p2DetectRestPred W A B E F)) m := by
  unfold p2FramePred at hm; unfold p2DetectRestPred; exact sep_ac hm

private theorem p2_write_open {dimacsStart : BitVec 64} {curBs : List UInt8}
    {remLen remLen' : Nat} {P : Mem 64 → Prop} {m : Mem 64} (h : remLen = remLen')
    (hm : (p2WritePred dimacsStart curBs remLen ⋆ P) m) :
    (bytes dimacsStart curBs ⋆
      region (dimacsStart + BitVec.ofNat 64 curBs.length) remLen' ⋆ P) m := by
  subst h; unfold p2WritePred at hm; exact sep_ac hm

private theorem p2_write_close {dimacsStart : BitVec 64} {outBs outBs' : List UInt8}
    {remLen : Nat} {P : Mem 64 → Prop} {m : Mem 64} (h : outBs = outBs')
    (hm : (bytes dimacsStart outBs ⋆
      region (dimacsStart + BitVec.ofNat 64 outBs.length) remLen ⋆ P) m) :
    (p2WritePred dimacsStart outBs' remLen ⋆ P) m := by
  subst h; unfold p2WritePred; exact sep_ac hm

private theorem p2_tail_frame {X A B C D E F : Mem 64 → Prop} {endPtr : BitVec 64} {m : Mem 64}
    (hm : (X ⋆ region endPtr 0 ⋆ p2FramePred A B C D E F) m) :
    (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ X ⋆ F)) m := by
  rw [region_zero] at hm; unfold p2FramePred at hm; exact sep_ac hm

private theorem p2_fin_frame {h dataBase aigPtr marksPtr dimacsStart : BitVec 64}
    {hdr' : BVHdrState} {aigUsed : List (BitVec 64)} {marks preBs tailBs dbs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hs : hdr'.dimacs_start = dimacsStart)
    (hm : (bvHdrMem h hdr' ⋆ (bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
      bytes marksPtr marks ⋆ bytes (marksPtr + BitVec.ofNat 64 marks.length)
        (tailBs.take (dimacsStart.toNat - (marksPtr.toNat + marks.length))) ⋆
      bytes dimacsStart dbs ⋆ R)) m) :
    (bvHdrMem h hdr' ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
      bytes (marksPtr + BitVec.ofNat 64 marks.length)
        (tailBs.take (hdr'.dimacs_start.toNat - (marksPtr.toNat + marks.length))) ⋆
      bytes hdr'.dimacs_start dbs ⋆ R) m := by rw [hs]; exact sep_ac hm

c0_subexpr! dimacsPass1BodySub from Src.Tseitin.bv_dimacs_write_body at
  [letSkip 1, jnzF,
   letSkip 1, loadSkip 1,
   letSkip 1, loadSkip 1,
   entry, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1,
   letSkip 1, loadSkip 1,
   letSkip 2,
   letSkip 2, jnzF,
   callSkip 1, letSkip 2,
   body 0, letSkip 1, jnzT]

c0_subexpr! dimacsPostPass1Sub from Src.Tseitin.bv_dimacs_write_body at
  [letSkip 1, jnzF,
   letSkip 1, loadSkip 1,
   letSkip 1, loadSkip 1,
   entry, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1,
   letSkip 1, loadSkip 1,
   letSkip 2,
   letSkip 2, jnzF,
   callSkip 1, letSkip 2,
   body 0, letSkip 1, jnzF]

c0_subexpr! dimacsPass2Sub from Src.Tseitin.bv_dimacs_write_body at
  [letSkip 1, jnzF,
   letSkip 1, loadSkip 1,
   letSkip 1, loadSkip 1,
   entry, letSkip 1, jnzF, letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1,
   letSkip 1, loadSkip 1,
   letSkip 2,
   letSkip 2, jnzF,
   callSkip 1, letSkip 2,
   body 0, letSkip 1, jnzF,
   callSkip 1, letSkip 1, callSkip 1, letSkip 1,
   letSkip 1,
   letSkip 1, loadSkip 1, letSkip 2,
   entry, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 1, jnzF,
   letSkip 1, loadSkip 1, letSkip 2, jnzF,
   letSkip 1, loadSkip 1, letSkip 1,
   callSkip 1]

private abbrev DimacsBytesPost (h dataBase aigPtr marksPtr : BitVec 64) (dataAvail : Nat)
    (hdr : BVHdrState) (g : Aig) (aigUsed : List (BitVec 64))
    (marks preBs tailBs : List UInt8) (root : BitVec 32)
    (R : Mem 64 → Prop) (Q : Post [Ty.bool]) : Prop :=
  let cnf := Ref.Tseitin.tseitin g (marksToBool marks) (UInt32.ofBitVec root)
  let dbs := encodeDimacs cnf
  ∀ (ret : Bool) (hdr' : BVHdrState) (m' : Mem 64),
    (ret = true →
      bvDimacsFits g marks root tailBs.length →
      ValidDimacsCnf cnf ∧
      hdr'.dimacs_start.toNat + dbs.length = dataBase.toNat + dataAvail ∧
      hdr'.dimacs_len.toNat = dbs.length ∧
      marksPtr.toNat + marks.length ≤ hdr'.dimacs_start.toNat ∧
      dataBase.toNat ≤ hdr'.dimacs_start.toNat ∧
      hdr' = { hdr with dimacs_start := hdr'.dimacs_start, dimacs_len := hdr'.dimacs_len } ∧
      (bvHdrMem h hdr' ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
        bytes (marksPtr + BitVec.ofNat 64 marks.length)
          (tailBs.take (hdr'.dimacs_start.toNat - (marksPtr.toNat + marks.length))) ⋆
        bytes hdr'.dimacs_start dbs ⋆ R) m' →
      Q (true, ()) m') ∧
    (ret = false →
      ¬ bvDimacsFits g marks root tailBs.length →
      hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } →
      (bvHdrMem h hdr' ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
        bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R) m' →
      Q (false, ()) m')

private theorem dimacs_pass2_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    {h dataBase aigPtr marksPtr dimacsStart : BitVec 64}
    {hdr : BVHdrState} {g : Aig} {aigUsed : List (BitVec 64)}
    {marks preBs postBs hdrBytes tailBytes dbs : List UInt8}
    {root : BitVec 32} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hbd_lt : hdr.aig_len.toNat < 2 ^ 28)
    (hwf : g.Wf) (hnum : hdr.num_atoms.toNat = g.A)
    (hlen : hdr.aig_len.toNat = g.A + 1 + g.nodes.size)
    (haig_w : AigWordsMatch g aigUsed) (haig_l : aigUsed.length = hdr.aig_len.toNat)
    (hms_l : marks.length = hdr.aig_len.toNat)
    (hdbs_eq : dbs = hdrBytes ++ pass1Bytes g (marksToBool marks) g.nodes.size ++ tailBytes)
    (htb_def : tailBytes =
      encodeDimacsClause (CNF.Clause.ofLiterals [litToDimacs { toBitVec := root }]))
    (hdbs_split : dbs.length = hdrBytes.length +
      (pass1Bytes g (marksToBool marks) g.nodes.size ++ tailBytes).length)
    (hds_fit : dimacsStart.toNat + dbs.length < 2 ^ 64)
    (hm1 : (bytes dimacsStart hdrBytes ⋆
      (region (dimacsStart + BitVec.ofNat 64 hdrBytes.length)
        (pass1Bytes g (marksToBool marks) g.nodes.size ++ tailBytes).length ⋆
        p2FramePred (bvHdrMem h hdr) (bytes dataBase preBs)
          (array64 aigPtr aigUsed) (bytes marksPtr marks)
          (bytes (marksPtr + BitVec.ofNat 64 marks.length) postBs) R)) m1)
    (hfin : ∀ hdr' : BVHdrState, hdr'.dimacs_start = dimacsStart →
      hdr'.dimacs_len = (BitVec.ofNat 64 dbs.length).setWidth 32 →
      hdr' = { hdr with dimacs_start := dimacsStart,
                        dimacs_len := (BitVec.ofNat 64 dbs.length).setWidth 32 } →
      ∀ m_fin, (bvHdrMem h hdr' ⋆
        (bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
          bytes (marksPtr + BitVec.ofNat 64 marks.length) postBs ⋆
          bytes dimacsStart dbs ⋆ R)) m_fin → Q (true, ()) m_fin) :
    wp Γ Q X (dimacsPass2Sub h root hdr.aig_len hdr.num_atoms marksPtr aigPtr
      (BitVec.ofNat 64 dbs.length) dimacsStart (dimacsStart + BitVec.ofNat 64 hdrBytes.length))
      m1 := by
  dsimp only [dimacsPass2Sub]
  let msB := marksToBool marks
  let restLen := (pass1Bytes g msB g.nodes.size ++ tailBytes).length
  let p2Frame := p2FramePred (bvHdrMem h hdr) (bytes dataBase preBs)
    (array64 aigPtr aigUsed) (bytes marksPtr marks)
    (bytes (marksPtr + BitVec.ofNat 64 marks.length) postBs) R
  sym => fsteps_nogrp; ftactic =>
    refine wp_while_state (ts := [i32, i64]) (α := Nat)
      (fun k => (BitVec.ofNat 32 (g.A + 1 + k),
        dimacsStart + BitVec.ofNat 64 (hdrBytes ++ pass1Bytes g msB k).length, ()))
      (fun k => g.nodes.size - k)
      (fun k m_st => k ≤ g.nodes.size ∧
        (p2WritePred dimacsStart (hdrBytes ++ pass1Bytes g msB k)
          (restLen - (pass1Bytes g msB k).length) ⋆ p2Frame) m_st)
      (fun J2 hJ2 => by
        have hp0 := (pass1_zero g msB root).2.2.1
        have h0 := hJ2 0 m1 ⟨Nat.zero_le _, by
          rw [hp0, List.append_nil, List.length_nil, Nat.sub_zero]; exact p2_init_frame hm1⟩
        change J2 (hdr.num_atoms + 1, dimacsStart + BitVec.ofNat 64 hdrBytes.length, ()) m1
        rw [num_atoms_add1_eq hnum (by c0_grind)]; simpa only [hp0, List.append_nil] using h0)
      fun J2 k2 m_st ⟨hk2_le, hm_st⟩ ih2 => ?_
    have hk2_idx0 : (BitVec.ofNat 32 (g.A + 1 + k2)).toNat = g.A + 1 + k2 :=
      Nat.mod_eq_of_lt (by c0_grind)
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hk2 : k2 < g.nodes.size := by c0_grind
          refine wp_join_state (ts := [i64]) (α := Unit)
            (fun _ => (dimacsStart + BitVec.ofNat 64
              (hdrBytes ++ pass1Bytes g msB (k2 + 1)).length, ()))
            (fun _ m_n => (p2WritePred dimacsStart (hdrBytes ++ pass1Bytes g msB (k2 + 1))
              (restLen - (pass1Bytes g msB (k2 + 1)).length) ⋆ p2Frame) m_n)
            (fun _ _ m_j hm_j => by
              rw [Blocks.get_here]; sym => fstep; ftactic =>
                try dsimp only [wp, vals, Arg.val, Prod.fst, Prod.snd]
                rw [bv32_idx_succ]; exact ih2 (k2 + 1) m_j (by c0_grind) ⟨by c0_grind, hm_j⟩)
            fun J46 hJ46 => ?_
          obtain ⟨_hk2_idx, _, hidx_lt_m, _hk_lt_m64, _hms_len64, _haig_lt, _haig_lt64⟩ :=
            gate_step_bounds hk2 hlen hbd_lt haig_l hms_l
          have hm_load := p2_load_frame hm_st
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hmk_g : msB.getD (g.A + 1 + k2) false = true := by
                  try dsimp +zetaDelta only at hc
                  exact marks_getD_true_of_load hc hidx_lt_m rfl
                have hgate' : aigUsed[g.A + 1 + k2]'(by rw [haig_l, hlen]; c0_grind) =
                    packAigGate (g.nodes[k2]'hk2).1 (g.nodes[k2]'hk2).2 :=
                  haig_w.gate_eq k2 hk2
                simp only [hgate', BitVec.ofNat_eq_ofNat, packAigGate_lo, packAigGate_hi]
                have hv63 : litToDimacs (UInt32.ofBitVec
                    (BitVec.ofNat 32 (g.A + 1 + k2) <<< (1 : Nat))) =
                    (g.A + 1 + k2 + 1, true) := litToDimacs_pos_out (by c0_grind)
                have hv64 : litToDimacs (UInt32.ofBitVec
                    (BitVec.ofNat 32 (g.A + 1 + k2) <<< (1 : Nat) ||| 1#32)) =
                    (g.A + 1 + k2 + 1, false) := litToDimacs_neg_out (by c0_grind)
                refine wp_detectIteExpr (rs := [Ty.bool]) Γ Q X aigPtr hdr.num_atoms g aigUsed _
                  m_st k2 hk2 hnum hwf haig_w (haig_l.trans hlen) hm_load _
                  (fun c t f hd => ?_) fun hd => ?_
                · clear hm_load
                  sym => fsteps; ftactic =>
                    try dsimp only [Prod.fst]
                    have ⟨hsp, hpref_fit, hfit_ite, happ_ite⟩ :=
                      pass2_ite_eqs g msB root hdrBytes tailBytes dimacsStart
                        hk2 hmk_g hd hdbs_split hds_fit
                    refine wp_writeIteClauses hWriteLit hWriteEnd dimacsStart _
                      (hdrBytes ++ pass1Bytes g msB k2) _ _ c.toBitVec t.toBitVec f.toBitVec
                      (g.A + 1 + k2) (restLen - (pass1Bytes g msB (k2 + 1)).length) _
                      m_st hv63 hv64 rfl hpref_fit hfit_ite (p2_write_open hsp hm_st) _
                      fun m_out hm_out => ?_
                    have hm_next := p2_write_close happ_ite hm_out
                    clear hm_out
                    sym => fsteps; ftactic =>
                      rw [happ_ite]; exact hJ46 () m_out hm_next
                · clear hm_load
                  sym => fsteps; ftactic =>
                    try dsimp only [Prod.fst]
                    have ⟨hsp, hpref_fit, hfit_and, happ_and⟩ :=
                      pass2_and_eqs g msB root hdrBytes tailBytes dimacsStart
                        hk2 hmk_g hd hdbs_split hds_fit
                    refine wp_writeAndClauses hWriteLit hWriteEnd dimacsStart _
                      (hdrBytes ++ pass1Bytes g msB k2) _ _ (g.nodes[k2]'hk2).1.toBitVec
                      (g.nodes[k2]'hk2).2.toBitVec (g.A + 1 + k2)
                      (restLen - (pass1Bytes g msB (k2 + 1)).length) _
                      m_st hv63 hv64 rfl hpref_fit hfit_and (p2_write_open hsp hm_st) _
                      fun m_out hm_out => ?_
                    have hm_next := p2_write_close happ_and hm_out
                    clear hm_out
                    sym => fsteps; ftactic =>
                      rw [happ_and]; exact hJ46 () m_out hm_next
            · ftactic =>
                clear hm_load
                have hmk_g : msB.getD (g.A + 1 + k2) false = false := by
                  try dsimp +zetaDelta only at hc
                  exact marks_getD_false_of_load hc hidx_lt_m rfl
                have ⟨_, _, hbytes, _⟩ := pass1_succ_false g msB root hk2 hmk_g
                change J46 (dimacsStart + BitVec.ofNat 64
                  (hdrBytes ++ pass1Bytes g msB k2).length, ()) m_st
                rw [← hbytes] at hm_st ⊢; exact hJ46 () m_st hm_st
      · ftactic =>
          have hk2_eq : k2 = g.nodes.size := by c0_grind
          subst hk2_eq
          have ⟨htail_eq, hpref_fit, hfit_rt, hdbs_done⟩ :=
            pass2_root_eqs g msB root hdrBytes tailBytes dbs dimacsStart hdbs_eq htb_def hds_fit
          refine wp_writeClause1 hWriteLit hWriteEnd dimacsStart _
            (hdrBytes ++ pass1Bytes g msB g.nodes.size) root 0 _ m_st rfl
            hpref_fit hfit_rt (p2_write_open htail_eq hm_st) _ fun m_end hm_end => ?_
          rw [hdbs_done] at hm_end
          exact wp_storeHdrDimacsTail h dimacsStart (BitVec.ofNat 64 dbs.length) hdr
            _ m_end (p2_tail_frame hm_end) hfin

private theorem postPass1_oom1 {g : Aig} {marks : List UInt8} {root : BitVec 32} {tailLen : Nat}
    (hlt64 : (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })).length < 2 ^ 64)
    (hc : (4294967295 : BitVec 64).toNat <
      (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })).length % 2 ^ 64) :
    ¬ bvDimacsFits g marks root tailLen := by
  rw [show (4294967295 : BitVec 64).toNat = 4294967295 from rfl, Nat.mod_eq_of_lt hlt64] at hc
  rintro ⟨_, hle⟩
  change (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })).length ≤ _ at hle
  c0_grind

private theorem postPass1_tb {n : Nat} (hlt64 : n < 2 ^ 64)
    (hc : ¬ (4294967295 : BitVec 64).toNat < n % 2 ^ 64) : ¬ 4294967295 < n := by
  rwa [show (4294967295 : BitVec 64).toNat = 4294967295 from rfl, Nat.mod_eq_of_lt hlt64] at hc

private theorem postPass1_wrap_eq {dataBase marksPtr : BitVec 64} {dataAvail tailLen : Nat}
    {hdr : BVHdrState} {marks : List UInt8}
    (hfit : dataBase.toNat + dataAvail < 2 ^ 64)
    (hwe : hdr.work_end = dataBase + BitVec.ofNat 64 dataAvail)
    (hmp : hdr.marks_ptr = marksPtr)
    (hm_ge : marksPtr.toNat + marks.length ≤ dataBase.toNat + dataAvail)
    (hms_l : marks.length = hdr.aig_len.toNat)
    (htail : tailLen = dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length)) :
    (2 ^ 64 - (hdr.marks_ptr.toNat + hdr.aig_len.toNat) % 2 ^ 64 + hdr.work_end.toNat) %
      2 ^ 64 = tailLen := by
  have hwe_n : hdr.work_end.toNat = dataBase.toNat + dataAvail := by
    rw [hwe]; exact bv64_add_ofNat_toNat hfit
  have hfl_n : (hdr.marks_ptr.toNat + hdr.aig_len.toNat) % 2 ^ 64 =
      marksPtr.toNat + marks.length := by
    rw [hmp, ← hms_l]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hm_ge hfit)
  rw [hfl_n, hwe_n, nat_sub_wrap64_eq hm_ge hfit, htail]

private theorem postPass1_oom2 {g : Aig} {marks tailBs : List UInt8} {root : BitVec 32}
    {lhs : Nat} (hwrap : lhs = tailBs.length)
    (hlt64 : (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })).length < 2 ^ 64)
    (hc : lhs <
      (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })).length % 2 ^ 64) :
    ¬ bvDimacsFits g marks root tailBs.length := by
  rw [hwrap, Nat.mod_eq_of_lt hlt64] at hc
  rintro ⟨_, hle⟩
  change (encodeDimacs (tseitin g (marksToBool marks) { toBitVec := root })).length ≤ _ at hle
  c0_grind

private theorem postPass1_room {lhs tailLen n : Nat} (hwrap : lhs = tailLen) (hlt64 : n < 2 ^ 64)
    (hc : ¬ lhs < n % 2 ^ 64) : n ≤ tailLen := by
  rw [hwrap, Nat.mod_eq_of_lt hlt64] at hc; c0_grind

private theorem dimacs_post_pass1_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec)
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    {h dataBase aigPtr marksPtr : BitVec 64} {dataAvail : Nat}
    {hdr : BVHdrState} {g : Aig} {aigUsed : List (BitVec 64)}
    {marks preBs tailBs : List UInt8} {root : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hrt0 : root ≠ 0#32) (hfit : dataBase.toNat + dataAvail < 2 ^ 64)
    (hwe : hdr.work_end = dataBase + BitVec.ofNat 64 dataAvail)
    (hmp : hdr.marks_ptr = marksPtr) (haig_ge : dataBase.toNat ≤ aigPtr.toNat)
    (hmptr_nat : marksPtr.toNat = aigPtr.toNat + 8 * aigUsed.length)
    (hm_ge' : marksPtr.toNat + marks.length ≤ dataBase.toNat + dataAvail)
    (hbd_lt : hdr.aig_len.toNat < 2 ^ 28) (hwf : g.Wf) (hnum : hdr.num_atoms.toNat = g.A)
    (hlen : hdr.aig_len.toNat = g.A + 1 + g.nodes.size) (hbd : hdr.aig_len.toNat < bvDimacsBound)
    (haig_w : AigWordsMatch g aigUsed) (haig_l : aigUsed.length = hdr.aig_len.toNat)
    (hms_l : marks.length = hdr.aig_len.toNat)
    (htail_len : tailBs.length = dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length))
    (hmv_lt : pass1Mv g (marksToBool marks) root g.nodes.size < 2 ^ 28)
    (hnc_lt : pass1Nc g (marksToBool marks) g.nodes.size < 2 ^ 28)
    (hall_lt : ∀ j ≤ g.nodes.size, pass1Nc g (marksToBool marks) j < 2 ^ 28)
    (hm : (bvHdrMem h hdr ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
      bytes marksPtr marks ⋆ bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R) m)
    (hpost : DimacsBytesPost h dataBase aigPtr marksPtr dataAvail hdr g aigUsed marks preBs
      tailBs root R Q) :
    wp Γ Q X (dimacsPostPass1Sub h root hdr.aig_len hdr.num_atoms marksPtr aigPtr
      (BitVec.ofNat 32 (pass1Mv g (marksToBool marks) root g.nodes.size))
      (BitVec.ofNat 32 (pass1Nc g (marksToBool marks) g.nodes.size))
      (BitVec.ofNat 64 (pass1BodyBytes g (marksToBool marks) root g.nodes.size))) m := by
  dsimp only [dimacsPostPass1Sub]
  let msB := marksToBool marks
  let oomFrame : Mem 64 → Prop :=
    bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
      bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R
  have hoom_fail : ¬ bvDimacsFits g marks root tailBs.length → ∀ hdr' : BVHdrState,
      hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } →
      ∀ m'', (bvHdrMem h hdr' ⋆ oomFrame) m'' → Q (false, ()) m'' :=
    fun hnf hdr' hhdr' m'' hm'' => (hpost false hdr' m'').2 rfl hnf hhdr' (oomFrame_out hm'')
  sym =>
    fcall! hDecLen; fsteps_nogrp
    fcall! hDecLen; fsteps_nogrp
    ftactic =>
      have ⟨hmv_end, hnc_end, _, hdbs_eq⟩ := pass1_end_eq g msB root hrt0
      have ⟨hmv_to, hnc_to, hdbs_lt64, htotal_eq⟩ :=
        postPass1_hdr_eqs g msB root hnc_lt hmv_lt (hlen ▸ hbd) hrt0
      let cnf := tseitin g msB { toBitVec := root }
      let dbs := encodeDimacs cnf
      let hdrBytes := dimacsHeaderPrefix ++ natToBytes (cnfMaxVar cnf) ++
        [asciiSpace] ++ natToBytes cnf.clauses.size ++ [asciiNewline]
      let tailBytes := encodeDimacsClause (CNF.Clause.ofLiterals [litToDimacs { toBitVec := root }])
      rw [htotal_eq]
      refine wp_oomJoinP (¬ bvDimacsFits g marks root tailBs.length) h hdr oomFrame _
        hoom_fail fun _ _ => ?_
      have _hwe_nat0 : hdr.work_end.toNat = dataBase.toNat + dataAvail := by
        rw [hwe]; exact bv64_add_ofNat_toNat hfit
      have _hfl_mod0 : (hdr.marks_ptr.toNat + hdr.aig_len.toNat) % 2 ^ 64 =
          marksPtr.toNat + marks.length := by
        rw [hmp, ← hms_l]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hm_ge' hfit)
      sym =>
        fsteps_nogrp
        · ftactic => exact ⟨postPass1_oom1 hdbs_lt64 hc, oomFrame_in hm⟩
        · ftactic =>
            exact ⟨postPass1_oom2 (postPass1_wrap_eq hfit hwe hmp hm_ge' hms_l htail_len)
              hdbs_lt64 hc, oomFrame_in hm⟩
        · ftactic =>
            have hroom : dbs.length ≤ tailBs.length :=
              postPass1_room (postPass1_wrap_eq hfit hwe hmp hm_ge' hms_l htail_len) hdbs_lt64 hc
            clear hc
            have htb : ¬ 4294967295 < dbs.length := postPass1_tb hdbs_lt64 (by assumption)
            have hwe_nat : hdr.work_end.toNat = dataBase.toNat + dataAvail := by
              rw [hwe]; exact bv64_add_ofNat_toNat hfit
            let dimacsStart : BitVec 64 := hdr.work_end - BitVec.ofNat 64 dbs.length
            let restLen := (pass1Bytes g msB g.nodes.size ++ tailBytes).length
            have hdbs_split : dbs.length = hdrBytes.length + restLen := by
              rw [show dbs = encodeDimacs cnf from rfl, hdbs_eq, List.append_assoc,
                List.length_append]
            have ⟨hds_ge_m, hds_end, hds_hdr_lt, hm_split⟩ :=
              postPass1_split_mem hfit hwe_nat hm_ge' htail_len
                (by rw [← htail_len]; exact hroom) hdbs_lt64 hdbs_split hm
            clear hm
            have hds_ge_d : dataBase.toNat ≤ dimacsStart.toNat := by
              change marksPtr.toNat + marks.length ≤ dimacsStart.toNat at hds_ge_m
              exact Nat.le_trans haig_ge (by rw [hmptr_nat] at hds_ge_m; c0_grind)
            have hhdr_bs : dimacsHeaderPrefix ++
                natToBytes (BitVec.ofNat 32 (pass1Mv g msB root g.nodes.size)).toNat ++
                [asciiSpace] ++
                natToBytes (BitVec.ofNat 32 (pass1Nc g msB g.nodes.size)).toNat ++
                [asciiNewline] = hdrBytes := by rw [hmv_to, hnc_to]
            apply wp_call_of_spec; apply hWriteHdr
            try dsimp only [bvWriteDimacsHdrSpec, vals, Arg.val, Prod.fst, Prod.snd]
            refine ⟨_, by rw [hhdr_bs]; exact hds_hdr_lt,
              by rw [hhdr_bs]; exact p2_hdr_frame hm_split, fun m1 hm1 => ?_⟩
            try dsimp only [vals, Arg.val, Prod.fst, Prod.snd] at hm1 ⊢
            rw [hhdr_bs] at hm1 ⊢
            have hvalid : ValidDimacsCnf cnf :=
              validDimacs_tseitin_of_counts msB
                (by rw [← hmv_end]; unfold dimacsBound; exact hmv_lt)
                (by rw [← hnc_end]; unfold dimacsBound; exact hnc_lt)
            have hdbs_lt32 : dbs.length < 2 ^ 32 :=
              Nat.lt_of_le_of_lt (Nat.le_of_not_lt htb) (by decide)
            exact dimacs_pass2_wp (dbs := dbs) (hdrBytes := hdrBytes) (tailBytes := tailBytes)
              hWriteLit hWriteEnd hbd_lt hwf hnum hlen haig_w haig_l hms_l
              hdbs_eq rfl hdbs_split (by rw [hds_end]; exact hfit) hm1
              fun hdr' hs hl hhdr' m_fin hm_fin =>
                (hpost true hdr' m_fin).1 rfl
                  ⟨hall_lt, Nat.le_min.mpr ⟨Nat.le_of_not_lt htb, hroom⟩⟩
                  ⟨hvalid, by rw [hs]; exact hds_end,
                   by rw [hl, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt hdbs_lt64, Nat.mod_eq_of_lt hdbs_lt32],
                   by rw [hs]; exact hds_ge_m, by rw [hs]; exact hds_ge_d, by subst hhdr'; rfl,
                   p2_fin_frame hs hm_fin⟩

private theorem dimacs_pass1_body_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec)
    (hLitBytes : Γ.Has "bv_lit_bytes" bvLitBytesSpec)
    {h dataBase aigPtr marksPtr : BitVec 64}
    {hdr : BVHdrState} {g : Aig} {aigUsed : List (BitVec 64)}
    {marks preBs tailBs : List UInt8} {root : BitVec 32} {R : Mem 64 → Prop}
    {J : Cont [i32, i32, i64, i32]} {k : Nat} {m' : Mem 64}
    (hk : k < g.nodes.size) (hbd_lt : hdr.aig_len.toNat < 2 ^ 28)
    (hwf : g.Wf) (hnum : hdr.num_atoms.toNat = g.A)
    (hlen : hdr.aig_len.toNat = g.A + 1 + g.nodes.size)
    (hbd : hdr.aig_len.toNat < bvDimacsBound)
    (haig_w : AigWordsMatch g aigUsed) (haig_l : aigUsed.length = hdr.aig_len.toNat)
    (hms_l : marks.length = hdr.aig_len.toNat)
    (hmv_lt : pass1Mv g (marksToBool marks) root k < 2 ^ 28)
    (hnc_lt : pass1Nc g (marksToBool marks) k < 2 ^ 28)
    (hm_load : (array64 aigPtr aigUsed ⋆ (bytes marksPtr marks ⋆
      p1RestPred (bvHdrMem h hdr) (bytes dataBase preBs)
        (bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs) R)) m')
    (hoom_fail : ¬ bvDimacsFits g marks root tailBs.length → ∀ hdr' : BVHdrState,
      hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } →
      ∀ m'', (bvHdrMem h hdr' ⋆
        (bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
          bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R)) m'' →
      Q (false, ()) m'')
    (hnext : pass1Mv g (marksToBool marks) root (k + 1) < 2 ^ 28 →
      pass1Nc g (marksToBool marks) (k + 1) < 2 ^ 28 →
      J (BitVec.ofNat 32 (pass1Mv g (marksToBool marks) root (k + 1)),
         BitVec.ofNat 32 (pass1Nc g (marksToBool marks) (k + 1)),
         BitVec.ofNat 64 (pass1BodyBytes g (marksToBool marks) root (k + 1)),
         BitVec.ofNat 32 (g.A + 1 + (k + 1)), ()) m') :
    wp Γ Q X (dimacsPass1BodySub h hdr.num_atoms marksPtr aigPtr (J, ())
      (BitVec.ofNat 32 (pass1Mv g (marksToBool marks) root k))
      (BitVec.ofNat 32 (pass1Nc g (marksToBool marks) k))
      (BitVec.ofNat 64 (pass1BodyBytes g (marksToBool marks) root k))
      (BitVec.ofNat 32 (g.A + 1 + k))) m' := by
  dsimp only [dimacsPass1BodySub]
  let msB := marksToBool marks
  let oomFrame : Mem 64 → Prop :=
    bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
      bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R
  refine wp_join_state (ts := [i32, i32, i64]) (α := Unit)
    (fun _ => (BitVec.ofNat 32 (pass1Mv g msB root (k + 1)),
      BitVec.ofNat 32 (pass1Nc g msB (k + 1)),
      BitVec.ofNat 64 (pass1BodyBytes g msB root (k + 1)), ()))
    (fun _ m'' => m'' = m' ∧
      pass1Mv g msB root (k + 1) < 2 ^ 28 ∧ pass1Nc g msB (k + 1) < 2 ^ 28)
    (fun _ _ _ ⟨hm'', hmv', hnc'⟩ => by
      cases hm''; rw [Blocks.get_here]; sym => fstep; ftactic =>
        try dsimp only [wp, vals, Arg.val, Prod.fst, Prod.snd]
        rw [bv32_idx_succ]; exact hnext hmv' hnc')
    fun J1 hJ1 => ?_
  obtain ⟨_hk_idx, _hk_idx64, hidx_lt_m, _hk_lt_m64, _hlen_m64, _haig_lt, _haig_lt64⟩ :=
    gate_step_bounds hk hlen hbd_lt haig_l hms_l
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hmk_g : msB.getD (g.A + 1 + k) false = true := by
          try dsimp +zetaDelta only at hc
          exact marks_getD_true_of_load hc hidx_lt_m rfl
        have hgate' : aigUsed[g.A + 1 + k]'(by rw [haig_l, hlen]; c0_grind) =
            packAigGate (g.nodes[k]'hk).1 (g.nodes[k]'hk).2 :=
          haig_w.gate_eq k hk
        simp only [hgate', BitVec.ofNat_eq_ofNat, packAigGate_lo, packAigGate_hi]
        refine wp_detectIteExpr (rs := [Ty.bool]) Γ Q X aigPtr hdr.num_atoms g aigUsed _ m'
          k hk hnum hwf haig_w (haig_l.trans hlen) hm_load _
          (fun c t f hd => ?_) fun hd => ?_
        · sym => fsteps_nogrp; ftactic =>
            refine wp_maxUpdate _ _ _ ?_
            have ⟨hc_lt, ht_lt, hf_lt⟩ := detectIte_children_lt hwf hk hd
            have ⟨_, hnc1, _, _⟩ := pass1_succ_true_ite g msB root hk hmk_g hd
            have ⟨hmv_lt1, hmv_fin⟩ :=
              pass1_ite_mv_fin hk hmk_g hd hmv_lt (by c0_grind) hc_lt ht_lt hf_lt
            sym => fstep; fsteps_nogrp; ftactic =>
              refine wp_maxUpdate _ _ _ ?_; refine wp_maxUpdate _ _ _ ?_
              refine wp_maxUpdate _ _ _ ?_
              refine wp_oomJoinP (¬ bvDimacsFits g marks root tailBs.length) h hdr
                oomFrame _ hoom_fail fun _ _ => ?_
              have hmv_fin_lt :
                  (BitVec.ofNat 32 (pass1Mv g msB root (k + 1))).toNat < 268435456 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by c0_grind)]; exact hmv_lt1
              have _hmv_fin_lt64 : (BitVec.setWidth 64
                  (BitVec.ofNat 32 (pass1Mv g msB root (k + 1)))).toNat < 268435456 := by
                rw [bv32_setWidth64_toNat]; exact hmv_fin_lt
              dsimp only [Prod.fst]
              rw [hmv_fin]; clear hmv_fin
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact ⟨pass1_nc_oom_not_fits hk (by decide) hnc1 hc, p1_oom_from_load hm_load⟩
                · ftactic =>
                    have hnc1_lt : pass1Nc g msB (k + 1) < 2 ^ 28 := by
                      rw [hnc1]; exact pass1_nc_ok_of_not_le hnc_lt (by decide) hc
                    clear hc hm_load hoom_fail
                    sym =>
                      fcall! hDecLen; fsteps_nogrp; fcall! hDecLen; fsteps_nogrp
                      fcall! hDecLen; fsteps_nogrp; fcall! hDecLen; fsteps
                      ftactic =>
                        try dsimp only [Prod.fst]
                        rw [pass1_nc_step_bv hnc1, pass1_ite_bb_eq hk hmk_g hd
                          (hlen ▸ hbd) hnc1_lt hc_lt ht_lt hf_lt]
                        exact hJ1 () m' ⟨rfl, hmv_lt1, hnc1_lt⟩
        · sym => fsteps_nogrp; ftactic =>
            refine wp_maxUpdate _ _ _ ?_
            have ⟨hl0_lt, hl1_lt⟩ := hwf k hk
            have ⟨_, hnc1, _, _⟩ := pass1_succ_true_and g msB root hk hmk_g hd
            have ⟨hmv_lt1, hmv_fin⟩ :=
              pass1_and_mv_fin hk hmk_g hd hmv_lt (by c0_grind) hl0_lt hl1_lt
            sym => fstep; fsteps_nogrp; ftactic =>
              refine wp_maxUpdate _ _ _ ?_; refine wp_maxUpdate _ _ _ ?_
              refine wp_oomJoinP (¬ bvDimacsFits g marks root tailBs.length) h hdr
                oomFrame _ hoom_fail fun _ _ => ?_
              have hmv_fin_lt :
                  (BitVec.ofNat 32 (pass1Mv g msB root (k + 1))).toNat < 268435456 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by c0_grind)]; exact hmv_lt1
              have _hmv_fin_lt64 : (BitVec.setWidth 64
                  (BitVec.ofNat 32 (pass1Mv g msB root (k + 1)))).toNat < 268435456 := by
                rw [bv32_setWidth64_toNat]; exact hmv_fin_lt
              dsimp only [Prod.fst]
              rw [hmv_fin]; clear hmv_fin
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact ⟨pass1_nc_oom_not_fits hk (by decide) hnc1 hc, p1_oom_from_load hm_load⟩
                · ftactic =>
                    have hnc1_lt : pass1Nc g msB (k + 1) < 2 ^ 28 := by
                      rw [hnc1]; exact pass1_nc_ok_of_not_le hnc_lt (by decide) hc
                    clear hc hm_load hoom_fail
                    sym =>
                      fcall! hDecLen; fsteps_nogrp; fcall! hLitBytes; fsteps_nogrp
                      fcall! hLitBytes; fsteps_nogrp; fcall! hLitBytes; fsteps_nogrp
                      fcall! hLitBytes; fsteps
                      ftactic =>
                        try dsimp only [Prod.fst]
                        rw [pass1_nc_step_bv hnc1,
                          pass1_and_bb_eq hk hmk_g hd (hlen ▸ hbd) hnc1_lt]
                        exact hJ1 () m' ⟨rfl, hmv_lt1, hnc1_lt⟩
    · ftactic =>
        clear hm_load hoom_fail
        have hmk_g : msB.getD (g.A + 1 + k) false = false := by
          try dsimp +zetaDelta only at hc
          exact marks_getD_false_of_load hc hidx_lt_m rfl
        have ⟨hmv, hnc, _, hbb⟩ := pass1_succ_false g msB root hk hmk_g
        change J1 (BitVec.ofNat 32 (pass1Mv g msB root k),
          BitVec.ofNat 32 (pass1Nc g msB k),
          BitVec.ofNat 64 (pass1BodyBytes g msB root k), ()) m'
        rw [← hmv, ← hnc, ← hbb]
        exact hJ1 () m' ⟨rfl, hmv ▸ hmv_lt, hnc ▸ hnc_lt⟩

/-- Exact-bytes header-move-polymorphic `Func.wp` contract for `bv_dimacs_write(h, root)`
(`root ≠ 0#32`): preserves the concrete bytes `[dataBase, aigPtr)`, `aigUsed`, `marks`, and the
unused tail prefix `[marksPtr + marks.length, dimacs_start)`. -/
public theorem bv_dimacs_write_bytes_at_wp (Γ : Env)
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec)
    (hLitBytes : Γ.Has "bv_lit_bytes" bvLitBytesSpec)
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec)
    (h dataBase aigPtr marksPtr : BitVec 64) (dataAvail : Nat)
    (hdr : BVHdrState) (g : Aig) (aigUsed : List (BitVec 64))
    (marks preBs tailBs : List UInt8) (root : BitVec 32)
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [Ty.bool]) (X : XPost)
    (hrt0 : root ≠ 0#32)
    (hfit : dataBase.toNat + dataAvail < 2 ^ 64)
    (hwe : hdr.work_end = dataBase + BitVec.ofNat 64 dataAvail)
    (hap : hdr.aig_ptr = aigPtr) (hmp : hdr.marks_ptr = marksPtr)
    (haig_ge : dataBase.toNat ≤ aigPtr.toNat)
    (hmptr : marksPtr = aigPtr + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_end : aigPtr.toNat + 8 * aigUsed.length + marks.length ≤ dataBase.toNat + dataAvail)
    (hwf : g.Wf) (hnum : hdr.num_atoms.toNat = g.A)
    (hlen : hdr.aig_len.toNat = g.A + 1 + g.nodes.size)
    (hbd : hdr.aig_len.toNat < bvDimacsBound)
    (haig_w : AigWordsMatch g aigUsed) (haig_l : aigUsed.length = hdr.aig_len.toNat)
    (hms_l : marks.length = hdr.aig_len.toNat)
    (hroot_lt : (root >>> 1).toNat < hdr.aig_len.toNat)
    (hmptr_ne : marksPtr ≠ 0#64)
    (_hpre_len : preBs.length = aigPtr.toNat - dataBase.toNat)
    (htail_len : tailBs.length = dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length))
    (hm : (bvHdrMem h hdr ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
      bytes marksPtr marks ⋆ bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R) m)
    (hpost :
      let cnf := Ref.Tseitin.tseitin g (marksToBool marks) (UInt32.ofBitVec root)
      let dbs := encodeDimacs cnf
      ∀ (ret : Bool) (hdr' : BVHdrState) (m' : Mem 64),
        (ret = true →
          bvDimacsFits g marks root tailBs.length →
          ValidDimacsCnf cnf ∧
          hdr'.dimacs_start.toNat + dbs.length = dataBase.toNat + dataAvail ∧
          hdr'.dimacs_len.toNat = dbs.length ∧
          marksPtr.toNat + marks.length ≤ hdr'.dimacs_start.toNat ∧
          dataBase.toNat ≤ hdr'.dimacs_start.toNat ∧
          hdr' = { hdr with dimacs_start := hdr'.dimacs_start, dimacs_len := hdr'.dimacs_len } ∧
          (bvHdrMem h hdr' ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
            bytes marksPtr marks ⋆
            bytes (marksPtr + BitVec.ofNat 64 marks.length)
              (tailBs.take (hdr'.dimacs_start.toNat - (marksPtr.toNat + marks.length))) ⋆
            bytes hdr'.dimacs_start dbs ⋆ R) m' →
          Q (true, ()) m') ∧
        (ret = false →
          ¬ bvDimacsFits g marks root tailBs.length →
          hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } →
          (bvHdrMem h hdr' ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
            bytes marksPtr marks ⋆
            bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R) m' →
          Q (false, ()) m')) :
    Func.wp Γ Src.Tseitin.bv_dimacs_write_body ⟨h, root, ()⟩ m Q X := by
  have hmptr_nat : marksPtr.toNat = aigPtr.toNat + 8 * aigUsed.length := by
    rw [hmptr]; exact bv64_add_ofNat_toNat (by c0_grind)
  have hm_ge' : marksPtr.toNat + marks.length ≤ dataBase.toNat + dataAvail := by c0_grind
  have hbd_lt : hdr.aig_len.toNat < 2 ^ 28 := by
    have : Src.bvDimacsBound ≤ 2 ^ 28 := by decide
    c0_grind
  have hmp_ne : hdr.marks_ptr ≠ 0#64 := hmp ▸ hmptr_ne
  have hmv0_a : (root >>> (1 : Nat) + (1 : BitVec 32)).toNat < 268435456 := by
    rw [bv32_lsr1_add1_toNat]; have := bv32_ushr1_eq_div2 root; c0_grind
  have hmv0_b : (BitVec.setWidth 64 (root >>> (1 : Nat) + (1 : BitVec 32))).toNat <
      268435456 := by rw [bv32_setWidth64_toNat]; exact hmv0_a
  let oomFrame : Mem 64 → Prop :=
    bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
      bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R
  have hoom_fail : ¬ bvDimacsFits g marks root tailBs.length → ∀ hdr' : BVHdrState,
      hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } →
      ∀ m'', (bvHdrMem h hdr' ⋆ oomFrame) m'' → Q (false, ()) m'' :=
    fun hnf hdr' hhdr' m'' hm'' => (hpost false hdr' m'').2 rfl hnf hhdr' (oomFrame_out hm'')
  sym =>
    fsteps
    fcall! hLitBytes
    fsteps_nogrp
    ftactic =>
      simp only [hmp, hap]
      let msB := marksToBool marks
      refine wp_while_state (ts := [i32, i32, i64, i32]) (α := Nat)
        (fun k => (BitVec.ofNat 32 (pass1Mv g msB root k), BitVec.ofNat 32 (pass1Nc g msB k),
          BitVec.ofNat 64 (pass1BodyBytes g msB root k), BitVec.ofNat 32 (g.A + 1 + k), ()))
        (fun k => g.nodes.size - k)
        (fun k m' => k ≤ g.nodes.size ∧ m' = m ∧
          pass1Mv g msB root k < 2 ^ 28 ∧ pass1Nc g msB k < 2 ^ 28 ∧
          ∀ j ≤ k, pass1Nc g msB j < 2 ^ 28)
        (fun J hJ => by
          have ⟨hmv_eq, hnc_eq, hbb_eq, hidx_eq⟩ :=
            pass1_init_eqs g msB root hdr.num_atoms hnum (by c0_grind) (by c0_grind)
          have h0 := hJ 0 m (pass1_inv_zero g msB root (by c0_grind))
          change J (root >>> (1 : Nat) + 1, 1,
            BitVec.ofNat 64 (encodeDimacsLit (litToDimacs { toBitVec := root })).length + 2,
            hdr.num_atoms + 1, ()) m
          rw [hmv_eq, hbb_eq, hidx_eq, hnc_eq]; exact h0)
        fun J k m' ⟨hk_le, hm'_eq, hmv_lt, hnc_lt, hall_lt⟩ ih => ?_
      subst hm'_eq
      have hk_idx0 : (BitVec.ofNat 32 (g.A + 1 + k)).toNat = g.A + 1 + k :=
        Nat.mod_eq_of_lt (by c0_grind)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hk : k < g.nodes.size := by c0_grind
            exact dimacs_pass1_body_wp hDecLen hLitBytes hk hbd_lt hwf hnum hlen hbd
              haig_w haig_l hms_l hmv_lt hnc_lt (p1_load_frame hm) hoom_fail
              fun hmv' hnc' => ih (k + 1) m' (by c0_grind) ⟨by c0_grind, rfl, hmv', hnc',
                fun j hj => if h : j = k + 1 then h ▸ hnc' else hall_lt j (by c0_grind)⟩
        · ftactic =>
            have hk_eq : k = g.nodes.size := by c0_grind
            subst hk_eq
            exact dimacs_post_pass1_wp hDecLen hWriteLit hWriteHdr hWriteEnd hrt0 hfit hwe hmp
              haig_ge hmptr_nat hm_ge' hbd_lt hwf hnum hlen hbd haig_w haig_l hms_l htail_len
              hmv_lt hnc_lt hall_lt hm hpost

private theorem work_end_shift128 (wb : BitVec 64) (av : Nat) (hfit : wb.toNat + av < 2 ^ 64)
    (hav : 128 ≤ av) :
    wb + BitVec.ofNat 64 av = (wb + 128#64) + BitVec.ofNat 64 (av - 128) := by
  apply BitVec.eq_of_toNat_eq; wnf_omega

/-- Prove header-move-polymorphic `bv_dimacs_write_at_wp`. -/
public theorem bv_dimacs_write_at_wp (Γ : Env)
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec)
    (hLitBytes : Γ.Has "bv_lit_bytes" bvLitBytesSpec)
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec) :
    ∀ xs m Q X, bvDimacsWriteAtSpec xs m Q X →
      Func.wp Γ Src.Tseitin.bv_dimacs_write_body xs m Q X := by
  rintro ⟨h, root, _⟩ m Q X ⟨dataBase, aigPtr, marksPtr, dataAvail, hdr, g, aigUsed, marks, R,
    hfit, hrt0_req, hwe, hap, hmp, haig_ge, hmptr, haig_end, hwf, hnum, hlen, hbd,
    haig_w, haig_l, hms_l, hroot_lt, hmptr_ne, hm, hpost⟩
  have haig_end' : aigPtr.toNat + 8 * aigUsed.length ≤ dataBase.toNat + dataAvail := by c0_grind
  have hmptr_nat : marksPtr.toNat = aigPtr.toNat + 8 * aigUsed.length := by
    rw [hmptr]; exact bv64_add_ofNat_toNat (by c0_grind)
  have hm_ge' : marksPtr.toNat + marks.length ≤ dataBase.toNat + dataAvail := by c0_grind
  by_cases hrt0 : root = 0#32
  · obtain ⟨wb, rfl, rfl, hwb_fit, hwb_hdr⟩ := hrt0_req hrt0
    subst hrt0
    have h128_nat : (h + 128#64).toNat = h.toNat + 128 := bv64_add_ofNat_toNat (by c0_grind)
    have hwe_wb : hdr.work_end = h + BitVec.ofNat 64 (dataAvail + 128) := by
      have hs := (work_end_shift128 h (dataAvail + 128) hwb_fit (by c0_grind)).symm
      rw [Nat.add_sub_cancel] at hs
      exact hwe.trans hs
    have hm_hdr : (bvHdrMem h hdr ⋆ region (h + 128#64) ((dataAvail + 128) - 128) ⋆ R) m := by
      rw [Nat.add_sub_cancel]
      exact sep_mono (fun _ => bvCoiMemDataAt_to_hdrRegion hfit haig_ge hmptr hm_ge' haig_end') hm
    exact wp_root0 hWriteHdr hWriteEnd h (dataAvail + 128) hdr g (marksToBool marks) R m
      hwb_fit (by c0_grind) hwb_hdr hwe_wb hm_hdr fun ret hdr' m' =>
        ⟨fun hok hq => by
           cases hok; have hm'' := hq.2.2.2.2
           exact (hpost true hdr' m').1 rfl
             ⟨hq.1, by omega, hq.2.2.1, by omega, by framecalc using hm''⟩,
         fun hf hm' => by
           cases hf; exact (hpost false hdr' m').2 rfl (by framecalc using hm')⟩
  · unfold bvCoiMemDataAt at hm
    have hm_pre : (region dataBase (aigPtr.toNat - dataBase.toNat) ⋆
        (bvHdrMem h hdr ⋆ array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
          region (marksPtr + BitVec.ofNat 64 marks.length)
            (dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length)) ⋆ R)) m :=
      sep_ac hm
    obtain ⟨preBs, hpre_len, hm1⟩ := region_sep_elim hm_pre
    have hm1_tail : (region (marksPtr + BitVec.ofNat 64 marks.length)
          (dataBase.toNat + dataAvail - (marksPtr.toNat + marks.length)) ⋆
        (bvHdrMem h hdr ⋆ bytes dataBase preBs ⋆ array64 aigPtr aigUsed ⋆
          bytes marksPtr marks ⋆ R)) m := by
      framecalc using hm1
    obtain ⟨tailBs, htail_len, hm2⟩ := region_sep_elim hm1_tail
    let dbs := encodeDimacs (Ref.Tseitin.tseitin g (marksToBool marks) (UInt32.ofBitVec root))
    exact bv_dimacs_write_bytes_at_wp Γ hDecLen hLitBytes hWriteLit hWriteHdr hWriteEnd
      h dataBase aigPtr marksPtr dataAvail hdr g aigUsed marks preBs tailBs root R m Q X
      hrt0 hfit hwe hap hmp haig_ge hmptr haig_end hwf hnum hlen hbd haig_w haig_l hms_l
      hroot_lt hmptr_ne hpre_len htail_len (by framecalc using hm2) fun ret hdr' m' =>
        ⟨fun hok _ ⟨hv, hds, hdl, hds_ge_m, hds_ge_d, _, hm'⟩ => by
          cases hok
          have hm'_reg : (bvHdrMem h hdr' ⋆ region dataBase (aigPtr.toNat - dataBase.toNat) ⋆
              array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
              region (marksPtr + BitVec.ofNat 64 marks.length)
                (hdr'.dimacs_start.toNat - (marksPtr.toNat + marks.length)) ⋆
              bytes hdr'.dimacs_start dbs ⋆ R) m' := by
            have h1 : (bytes dataBase preBs ⋆ (bvHdrMem h hdr' ⋆ array64 aigPtr aigUsed ⋆
                bytes marksPtr marks ⋆
                bytes (marksPtr + BitVec.ofNat 64 marks.length)
                  (tailBs.take (hdr'.dimacs_start.toNat - (marksPtr.toNat + marks.length))) ⋆
                bytes hdr'.dimacs_start dbs ⋆ R)) m' := by framecalc using hm'
            have h2 := sep_mono (fun _ h => hpre_len ▸ bytes_to_region h) h1
            have h3 : (bytes (marksPtr + BitVec.ofNat 64 marks.length)
                  (tailBs.take (hdr'.dimacs_start.toNat - (marksPtr.toNat + marks.length))) ⋆
                (bvHdrMem h hdr' ⋆ region dataBase (aigPtr.toNat - dataBase.toNat) ⋆
                  array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆
                  bytes hdr'.dimacs_start dbs ⋆ R)) m' := by framecalc using h2
            have htlen : (tailBs.take (hdr'.dimacs_start.toNat -
                (marksPtr.toNat + marks.length))).length =
                hdr'.dimacs_start.toNat - (marksPtr.toNat + marks.length) :=
              List.length_take_of_le (by rw [htail_len]; c0_grind)
            have h4 := sep_mono (fun _ h => htlen ▸ bytes_to_region h) h3
            framecalc using h4
          exact (hpost true hdr' m').1 rfl ⟨hv, hds, hdl, hds_ge_d,
            bvCoiMemDataAt_to_dimacsSep hfit haig_ge hmptr haig_end' hds_ge_m hds
              (by framecalc using hm'_reg)⟩,
         fun hf _ _ hm' => by
          cases hf
          have hm'_reg : (bvCoiMemDataAt h dataBase aigPtr marksPtr dataAvail hdr' aigUsed marks ⋆
              R) m' := by
            have h1 : (bytes dataBase preBs ⋆ (bvHdrMem h hdr' ⋆ array64 aigPtr aigUsed ⋆
                bytes marksPtr marks ⋆
                bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆ R)) m' := by
              framecalc using hm'
            have h2 := sep_mono (fun _ h => hpre_len ▸ bytes_to_region h) h1
            have h3 : (bytes (marksPtr + BitVec.ofNat 64 marks.length) tailBs ⋆
                (bvHdrMem h hdr' ⋆ region dataBase (aigPtr.toNat - dataBase.toNat) ⋆
                  array64 aigPtr aigUsed ⋆ bytes marksPtr marks ⋆ R)) m' := by
              framecalc using h2
            have h4 := sep_mono (fun _ h => htail_len ▸ bytes_to_region h) h3
            framecalc using h4
          exact (hpost false hdr' m').2 rfl
            (sep_mono (fun _ => bvCoiMemDataAt_to_hdrRegion hfit haig_ge hmptr hm_ge' haig_end')
              hm'_reg)⟩

/-- Prove `bv_dimacs_write_wp`. -/
public theorem bv_dimacs_write_wp (Γ : Env)
    (hDecLen : Γ.Has "bv_dec_len" bvDecLenSpec) (hLitBytes : Γ.Has "bv_lit_bytes" bvLitBytesSpec)
    (hWriteLit : Γ.Has "bv_write_lit" bvWriteLitSpec)
    (hWriteHdr : Γ.Has "bv_write_dimacs_hdr" bvWriteDimacsHdrSpec)
    (hWriteEnd : Γ.Has "bv_write_clause_end" bvWriteClauseEndSpec) :
    ∀ xs m Q X, bvDimacsWriteSpec xs m Q X →
      Func.wp Γ Src.Tseitin.bv_dimacs_write_body xs m Q X := by
  rintro ⟨h, root, u⟩ m Q X ⟨wb, ap, mp, av, hdr, g, au, ms, R, heq, hfit, hwb, hwe, hap, hmp,
    haig_ge, hmptr, haig_end, hwf, hnum, hlen, hbd, haig_w, haig_l, hms_l, hrt_lt, hmp_ne, hm,
    hpost⟩
  have hav : 128 ≤ av := by c0_grind
  have h128 : (wb + 128#64).toNat = wb.toNat + 128 := bv64_add_ofNat_toNat (by c0_grind)
  have hwe' : hdr.work_end = (wb + 128#64) + BitVec.ofNat 64 (av - 128) :=
    hwe.trans (work_end_shift128 wb av hfit hav)
  have hm' : (bvCoiMemDataAt h (wb + 128#64) ap mp (av - 128) hdr au ms ⋆ R) m := by
    subst h; unfold bvCoiMem at hm; unfold bvCoiMemDataAt
    rw [h128, show (wb + 128#64 : BitVec 64) = wb + 128 from rfl, Nat.add_assoc,
      Nat.add_sub_cancel' hav]
    exact hm
  refine bv_dimacs_write_at_wp Γ hDecLen hLitBytes hWriteLit hWriteHdr hWriteEnd ⟨h, root, u⟩ m Q X
    ⟨wb + 128#64, ap, mp, av - 128, hdr, g, au, ms, R, by omega,
     fun _ => ⟨wb, rfl, heq, by omega, hwb⟩, hwe', hap, hmp, by omega, hmptr, by omega, hwf, hnum,
     hlen, hbd, haig_w, haig_l, hms_l, hrt_lt, hmp_ne, hm', fun ret hdr' m' =>
       ⟨fun hok ⟨hv, hds, hdl, h128_le, hm1⟩ => (hpost ret hdr' m').1 hok
         ⟨hv, by omega, hdl, by omega, by subst h; framecalc using hm1⟩,
        fun hf hm1 => (hpost ret hdr' m').2 hf (by subst h; framecalc using hm1)⟩⟩

end LeanQbe.T.Examples.Bitblast.Proofs.Tseitin

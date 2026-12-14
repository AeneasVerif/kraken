/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.Lib.DriverTemplates
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Tseitin` (`Spec.Tseitin`)

Defines all `8` per-function `Tseitin` contracts together with `specs` matching
`Src.Tseitin.fns` 1-to-1 (`0` theorems, `0` cross-Spec imports, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Bitblast.Spec.Tseitin

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Src

/-- Canonical spec for `bv_coi_mark(h, root)`. -/
@[expose] def bvCoiMarkSpec : Spec [i64, i32] [] :=
  fun ⟨h, root, ⟨⟩⟩ m Q _X =>
    ∃ (hdr : BVHdrState) (g : Aig) (aigUsed : List (BitVec 64))
      (marks0 : List UInt8) (R : Mem 64 → Prop),
      g.Wf ∧
      hdr.num_atoms.toNat = g.A ∧
      hdr.aig_len.toNat = g.A + 1 + g.nodes.size ∧
      hdr.aig_len.toNat < bvDimacsBound ∧
      AigWordsMatch g aigUsed ∧
      aigUsed.length = hdr.aig_len.toNat ∧
      marks0.length = hdr.aig_len.toNat ∧
      hdr.marks_ptr ≠ 0#64 ∧
      hdr.marks_ptr.toNat + marks0.length < 2 ^ 64 ∧
      (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
        bytes hdr.marks_ptr marks0 ⋆ R) m ∧
      ∀ (marks1 : List UInt8) (m' : Mem 64),
        marks1.length = hdr.aig_len.toNat →
        marksToBool marks1 = Ref.Tseitin.coiMark g (UInt32.ofBitVec root) →
        (bvHdrMem h hdr ⋆ array64 hdr.aig_ptr aigUsed ⋆
          bytes hdr.marks_ptr marks1 ⋆ R) m' →
        Q ⟨⟩ m'

/-- Canonical spec for `bv_dec_len(v)`. -/
@[expose] def bvDecLenSpec : Spec [i32] [i64] :=
  fun ⟨v, ⟨⟩⟩ m Q _X =>
    Q (BitVec.ofNat 64 (natToBytes v.toNat).length, ⟨⟩) m

/-- Canonical spec for `bv_lit_bytes(lit)`. -/
@[expose] def bvLitBytesSpec : Spec [i32] [i64] :=
  fun ⟨lit, ⟨⟩⟩ m Q _X =>
    Q (BitVec.ofNat 64 (encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))).length, ⟨⟩) m

/-- Canonical spec for `bv_write_dec(p, v)`. -/
@[expose] def bvWriteDecSpec : Spec [i64, i32] [i64] :=
  fun ⟨p, v, ⟨⟩⟩ m Q _X =>
    let bs := natToBytes v.toNat
    ∃ R : Mem 64 → Prop,
      p.toNat + bs.length < 2 ^ 64 ∧
      (region p bs.length ⋆ R) m ∧
      ∀ m' : Mem 64,
        (bytes p bs ⋆ R) m' →
        Q (p + BitVec.ofNat 64 bs.length, ⟨⟩) m'

/-- Canonical spec for `bv_write_lit(p, lit)`. -/
@[expose] def bvWriteLitSpec : Spec [i64, i32] [i64] :=
  fun ⟨p, lit, ⟨⟩⟩ m Q _X =>
    let bs := encodeDimacsLit (litToDimacs (UInt32.ofBitVec lit))
    ∃ R : Mem 64 → Prop,
      p.toNat + bs.length < 2 ^ 64 ∧
      (region p bs.length ⋆ R) m ∧
      ∀ m' : Mem 64,
        (bytes p bs ⋆ R) m' →
        Q (p + BitVec.ofNat 64 bs.length, ⟨⟩) m'

/-- Canonical spec for `bv_write_dimacs_hdr(p, mv, nc)`. -/
@[expose] def bvWriteDimacsHdrSpec : Spec [i64, i32, i32] [i64] :=
  fun ⟨p, mv, nc, ⟨⟩⟩ m Q _X =>
    let bs := dimacsHeaderPrefix ++ natToBytes mv.toNat ++ [asciiSpace] ++
      natToBytes nc.toNat ++ [asciiNewline]
    ∃ R : Mem 64 → Prop,
      p.toNat + bs.length < 2 ^ 64 ∧
      (region p bs.length ⋆ R) m ∧
      ∀ m' : Mem 64,
        (bytes p bs ⋆ R) m' →
        Q (p + BitVec.ofNat 64 bs.length, ⟨⟩) m'

/-- Canonical spec for `bv_write_clause_end(p)`. -/
@[expose] def bvWriteClauseEndSpec : Spec [i64] [i64] :=
  fun ⟨p, ⟨⟩⟩ m Q _X =>
    ∃ R : Mem 64 → Prop,
      p.toNat + 2 < 2 ^ 64 ∧
      (region p 2 ⋆ R) m ∧
      ∀ m' : Mem 64,
        (bytes p [asciiZero, asciiNewline] ⋆ R) m' →
        Q (p + 2#64, ⟨⟩) m'

/-- Canonical spec for `bv_dimacs_write(h, root)`. -/
@[expose] def bvDimacsWriteSpec : Spec [i64, i32] [.bool] :=
  fun ⟨h, root, ⟨⟩⟩ m Q _X =>
    ∃ (workBase aigPtr marksPtr : BitVec 64) (avail : Nat) (hdr : BVHdrState)
      (g : Aig) (aigUsed : List (BitVec 64)) (marks : List UInt8) (R : Mem 64 → Prop),
      h = workBase ∧
      workBase.toNat + avail < 2 ^ 64 ∧
      hdr.work_base = workBase ∧
      hdr.work_end = workBase + BitVec.ofNat 64 avail ∧
      hdr.aig_ptr = aigPtr ∧
      hdr.marks_ptr = marksPtr ∧
      workBase.toNat + 128 ≤ aigPtr.toNat ∧
      marksPtr = aigPtr + BitVec.ofNat 64 (8 * aigUsed.length) ∧
      aigPtr.toNat + 8 * aigUsed.length + marks.length ≤ workBase.toNat + avail ∧
      g.Wf ∧
      hdr.num_atoms.toNat = g.A ∧
      hdr.aig_len.toNat = g.A + 1 + g.nodes.size ∧
      hdr.aig_len.toNat < bvDimacsBound ∧
      AigWordsMatch g aigUsed ∧
      aigUsed.length = hdr.aig_len.toNat ∧
      marks.length = hdr.aig_len.toNat ∧
      (root >>> 1).toNat < hdr.aig_len.toNat ∧
      marksPtr ≠ 0#64 ∧
      (bvCoiMem workBase aigPtr marksPtr avail hdr aigUsed marks ⋆ R) m ∧
      let cnf := Ref.Tseitin.tseitin g (marksToBool marks) (UInt32.ofBitVec root)
      let dbs := encodeDimacs cnf
      ∀ (ret : Bool) (hdr' : BVHdrState) (m' : Mem 64),
        (ret = true →
          ValidDimacsCnf cnf ∧
          hdr'.dimacs_start.toNat + dbs.length = workBase.toNat + avail ∧
          hdr'.dimacs_len.toNat = dbs.length ∧
          workBase.toNat + 128 ≤ hdr'.dimacs_start.toNat ∧
          (bvHdrMem workBase hdr' ⋆
            region (workBase + 128) (hdr'.dimacs_start.toNat - (workBase.toNat + 128)) ⋆
            bytes hdr'.dimacs_start dbs ⋆ R) m' →
          Q (true, ⟨⟩) m') ∧
        (ret = false →
          (bvHdrMem workBase hdr' ⋆ region (workBase + 128) (avail - 128) ⋆ R) m' →
          Q (false, ⟨⟩) m')

/-- Canonical `8`-row `SpecEntry` table matching `Src.Tseitin.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"bv_coi_mark", [i64, i32], [], bvCoiMarkSpec, true⟩
  , ⟨"bv_dec_len", [i32], [i64], bvDecLenSpec, true⟩
  , ⟨"bv_lit_bytes", [i32], [i64], bvLitBytesSpec, true⟩
  , ⟨"bv_write_dec", [i64, i32], [i64], bvWriteDecSpec, true⟩
  , ⟨"bv_write_lit", [i64, i32], [i64], bvWriteLitSpec, true⟩
  , ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64], bvWriteDimacsHdrSpec, true⟩
  , ⟨"bv_write_clause_end", [i64], [i64], bvWriteClauseEndSpec, true⟩
  , ⟨"bv_dimacs_write", [i64, i32], [.bool], bvDimacsWriteSpec, true⟩ ]

end LeanQbe.T.Examples.Bitblast.Spec.Tseitin

end

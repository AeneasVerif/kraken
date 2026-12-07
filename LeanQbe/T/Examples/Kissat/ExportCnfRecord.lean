/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import Kraken.Mem
public import Kraken.Separation
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# `framecalc` Record View & Layout Bridge for `KissatExportOut` (`ExportCnfRecord`)

Provides `c0_record_bytes! [KissatExportOut]` and `kissatExportOut_cells_eq_At`, connecting
the 24-byte `cell64` descriptor layout `{ out_ptr, out_cap, out_len }` to `Eq (out.At outDesc)`.
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.ExportCnfRec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC

public section

c0_record_bytes! [KissatExportOut] "
typedef struct {
  u64 out_ptr;
  u64 out_cap;
  u64 out_len;
} KissatExportOut;
"

private theorem array64_eq_At_bytes64 (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = Eq ((bytes64 xs).At a) := by
  have hbo : bytesOf (t := i64) xs = bytes64 xs := rfl
  funext m
  apply propext
  constructor
  · intro hm
    rw [array64_eq_array] at hm
    have heq := (array_eq_bytesOf (t := i64) a xs hfit hm).symm
    rwa [hbo] at heq
  · intro hm
    subst hm
    exact array64_bytes a xs hfit

theorem kissatExportOut_cells_eq_At (outDesc outPtr outCap outLen : BitVec 64) :
    (cell64 outDesc outPtr ⋆ cell64 (outDesc + 8#64) outCap ⋆
      cell64 (outDesc + 16#64) outLen) =
    Eq (({ out_ptr := outPtr, out_cap := outCap, out_len := outLen :
        KissatExportOut }).At outDesc) := by
  have hb : ({ out_ptr := outPtr, out_cap := outCap, out_len := outLen :
      KissatExportOut }).toBytes =
      bytes64 [outPtr, outCap, outLen] := by
    delta KissatExportOut.toBytes
    simp [bytes64]
  have h3 : (cell64 outDesc outPtr ⋆ cell64 (outDesc + 8#64) outCap ⋆
      cell64 (outDesc + 16#64) outLen) = array64 outDesc [outPtr, outCap, outLen] := by
    rw [array64_cons, array64_cons, array64_cons, array64_nil]
    have h8 : (outDesc + 8#64 : BitVec 64) = outDesc + 8 := rfl
    have h16 : (outDesc + 16#64 : BitVec 64) = outDesc + 8 + 8 := by bv_omega
    rw [h8, h16]
    funext m; apply propext
    constructor <;> intro hm <;> framecalc using hm
  rw [h3, array64_eq_At_bytes64 outDesc [outPtr, outCap, outLen] (by simp), ← hb]

end

end LeanQbe.T.Examples.Kissat.ExportCnfRec

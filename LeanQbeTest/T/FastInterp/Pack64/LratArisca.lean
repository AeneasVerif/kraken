/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Pack64
import LeanQbe.T.FastInterp.Pack64VM
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Examples.FastInterp.LratFiLemmas
import LeanQbe.T.Examples.FastInterp.AriscaFiLemmas
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.LratBytes.Ref.Format
import LeanQbe.T.Notation
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.Pack64
meta import LeanQbe.T.FastInterp.Pack64VM
meta import LeanQbe.T.FastInterp.Entry
meta import LeanQbe.T.FastInterp.SlotAlloc
meta import LeanQbe.T.FastInterp.SlotAllocLemmas
meta import LeanQbe.T.Examples.FastInterp.LratFiLemmas
meta import LeanQbe.T.Examples.FastInterp.AriscaFiLemmas
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.KitLemmas
meta import LeanQbe.T.Examples.LratBytes.Ref.Format
meta import LeanQbe.T.Notation

/-!
# FastInterp Pack64 LRAT & Arisca Tests (`Pack64.LratArisca`)

Sharded from `FastInterpPack64Test` (Section 1a): live `#guard` `checkPacked` + differential
parity (`runFastInterpPackedRc == runFastInterpRc`) for `lratBytesModule` (`accept=1, reject=0`)
and `ariscaFiMod` (`2×2` mul `rc=20`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.Pack64.LratArisca

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proofs.Full

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

private def mul2AigBytes : List UInt8 :=
  [ 97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10
  , 49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10
  , 4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2 ]

private def mul2ArtBytes : List UInt8 :=
  ([ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
   , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
   , 0, 1, 2, 3, 8, 18, 22, 20
   , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
   , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
   , 22, 18, 14, 12, 10, 8 ] : List UInt32).flatMap u32BytesLE

private def lratCheckBytesFn : Fn :=
  ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩

private def LratFiBase0Post (cnf prf : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  r = (if runLratCheckBytes cnf prf n then 1#64 else 0#64) ∧
  (r = 1#64 → ∃ f : CNF Nat, parseDimacs cnf = some f ∧ f.Unsat) ∧
  (bytes 0#64 cnf ⋆ bytes (fiPtr2 cnf.length) prf ⋆
    region (fiPtrOut cnf.length prf.length) n) m'

private theorem lratBytes_spec6At :
    Spec6At lratBytesExactEnv lratBytesModule lratCheckBytesFn
      (fun _ _ _ => True) LratFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact lrat_check_bytes_base0_unsat_wp bs1 bs2 n hfit

private theorem ariscaFi_spec6At :
    Spec6At (ariscaFiEnvOf ariscaModule ariscaEnv) ariscaFiMod arisca_check_fi
      (fun _ _ _ => True) AriscaFiBase0Post := by
  refine ⟨⟨rfl, rfl⟩, fun bs1 bs2 n _ hfit => ?_⟩
  exact arisca_check_fi_base0_wp bs1 bs2 n hfit

#guard
  match hc : FastInterp.compile lratBytesModule with
  | .error _ => false
  | .ok _ =>
    let V0 := Verified6.ofSpec lratBytesExactEnv_moduleOk lratBytesModule_externs
      lratCheckBytes_mem_module lratBytes_spec6At hc
    let V := V0.slotAlloc.fuse
    let pp := V.pack64
    let cnf := toBA nvDimacsBytes
    let prfOk := toBA nvLratAcceptBytes
    let prfBad := toBA nvLratRejectBytes
    if hOk : cnf.size + prfOk.size + 512 < USize.size then
      if hBad : cnf.size + prfBad.size + 512 < USize.size then
        let r0 := runFastInterpRc V cnf prfOk 512 trivial hOk
        let r1 := runFastInterpPackedRc V pp cnf prfOk 512 trivial hOk
        let b0 := runFastInterpRc V cnf prfBad 512 trivial hBad
        let b1 := runFastInterpPackedRc V pp cnf prfBad 512 trivial hBad
        let wOk := runFastInterpPackedWith V pp cnf prfOk 512 trivial hOk
          fun rc mem' => rc == 1 && mem'.size == cnf.size + prfOk.size + 512
        let pBadOp := { pp with words := pp.words.set! 0 200 }
        let pTrunc := { pp with words := pp.words.extract 0 (pp.words.size - 1) }
        let pBadFn := { pp with fnNames := #[] }
        checkPacked V.P pp && pp.dirtyOk && !checkPacked V.P pBadOp && !checkPacked V.P pTrunc &&
          !checkPacked V.P pBadFn && r0 == 1 && r1 == 1 && b0 == 0 && b1 == 0 && wOk
      else false
    else false

#guard
  match hc : FastInterp.compile ariscaFiMod with
  | .error _ => false
  | .ok _ =>
    let V0 := Verified6.ofSpec ariscaFiMod_moduleOk ariscaFiMod_externs
      ariscaFiMod_entry_mem ariscaFi_spec6At hc
    let V := V0.slotAlloc.fuse
    let pp := V.pack64
    let bs1 := ariscaFiInput1 (toBA mul2AigBytes)
    let bs2 := toBA mul2ArtBytes
    if hFit : bs1.size + bs2.size + 16384 < USize.size then
      checkPacked V.P pp &&
      runFastInterpPackedRc V pp bs1 bs2 16384 trivial hFit ==
        runFastInterpRc V bs1 bs2 16384 trivial hFit &&
      runFastInterpPackedRc V pp bs1 bs2 16384 trivial hFit == 20
    else false


#assert_std3 lratBytes_spec6At
#assert_std3 ariscaFi_spec6At

end LeanQbeTest.T.FastInterp.Pack64.LratArisca

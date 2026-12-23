/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Native.BvSolveInKernelBridge
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# 4-Arg `.data.rel.ro` Kissat Trigger Adapter (`BvSolveInKernelTrig4`)

Pure, arch-free (`0` ISA imports `#eval` guard, `<= std3`, `100%` direct `#assert_std3`,
`0` new `structure`/`inductive`/`class`, `0` edits to `BvSolveInKernelBridge` or `KernelV2*`)
4-arg trigger adapter matching the exact `.data.rel.ro` `lk_sf_native_bin_table[0]` entry
`"LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"` recognized by `lk_sf_v2_native_bin_cb`
inside the compiled `8 MiB` x86-64 `KernelV4Deep` binary (`Lk4fSfV4DeepX64Img`):

1. `LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf`: 4-arg specialization of
   `NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"` on
   `(decodeByteArray b0Nat, decodeByteArray b1Nat, workCap, hwp)`.
2. Exact definitional (`rfl`) alignment with 6-arg `NativeBinCb.evalNativeBinRc` and drop-in
   4-arg consumers `bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20` and
   `unsat_of_evalNativeBinRc4_eq_20_packed`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.BvSolveInKernelTrig4

open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolveInKernelBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "BvSolveInKernelTrig4 leaked arch imports: {arch.toList}"

public section

/-- 4-arg `.data.rel.ro` Kissat trigger matching `lk_sf_v2_native_bin_cb`
(`"LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"`), definitionally equal (`rfl`) to 6-arg
`NativeBinCb.evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"` on `decodeByteArray` inputs.
-/
@[expose] def _root_.LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf
    (b0Nat b1Nat workCap : Nat)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray b0Nat) (decodeByteArray b1Nat) (zeroByteArray workCap)) : UInt64 :=
  evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
    (decodeByteArray b0Nat) (decodeByteArray b1Nat) workCap hwp

/-- Exact definitional alignment (`rfl`) between 4-arg `evalNativeBinRc.bv_solve_bytes_buf` and
6-arg `NativeBinCb.evalNativeBinRc`. -/
theorem evalNativeBinRc_bv_solve_bytes_buf_eq_6arg
    (b0Nat b1Nat workCap : Nat)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray b0Nat) (decodeByteArray b1Nat) (zeroByteArray workCap)) :
    _root_.LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf b0Nat b1Nat workCap hwp =
      evalNativeBinRc bvSolveBufUnit.mod "bv_solve_bytes_buf"
        (decodeByteArray b0Nat) (decodeByteArray b1Nat) workCap hwp :=
  rfl

/-- Definitional proof irrelevance (`rfl`) for 4-arg `evalNativeBinRc.bv_solve_bytes_buf`. -/
theorem evalNativeBinRc_bv_solve_bytes_buf_irrel
    (b0Nat b1Nat workCap : Nat)
    (h1 h2 : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray b0Nat) (decodeByteArray b1Nat) (zeroByteArray workCap)) :
    _root_.LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf b0Nat b1Nat workCap h1 =
      _root_.LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf b0Nat b1Nat workCap h2 :=
  rfl

/-- Drop-in 4-arg `bvSolveBufPost` bridge matching `bvSolveBufPost_packed_of_evalNativeBinRc_eq_20`
and firing `lk_sf_v2_native_bin_cb` directly inside `KernelV4Deep`. -/
theorem bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20
    (wordCount n cfgNat : Nat) (sbCfg : SizedBytes) (workCap : Nat)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray workCap))
    (hrc : _root_.LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf n cfgNat workCap hwp = 20)
    (hnv : Nat.shiftRight n (32 * wordCount) = 1) :
    bvSolveBufPost (sizedInputs #[SizedBytes.mk (4 * wordCount) n, sbCfg])
      ⟨20#64, sizedOutputs #[]⟩ :=
  bvSolveBufPost_packed_of_evalNativeBinRc_eq_20 wordCount n cfgNat sbCfg workCap hwp hrc hnv

/-- Direct `O(1)`-AST `BVLogicalExpr.Unsat` consumer firing 4-arg `lk_sf_v2_native_bin_cb`
(`LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf`) directly inside `KernelV4Deep`. -/
theorem unsat_of_evalNativeBinRc4_eq_20_packed
    (wordCount packed n cfgNat workCap : Nat) (e : BVLogicalExpr)
    (hwp : Qbe3WpSingleton bvSolveBufUnit.mod "bv_solve_bytes_buf"
      (decodeByteArray n) (decodeByteArray cfgNat) (zeroByteArray workCap))
    (hrc : _root_.LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf n cfgNat workCap hwp = 20)
    (hparse : BVProg.parseWords (unpackWordsLE wordCount packed) = some e)
    (hbound : Nat.shiftRight packed (32 * wordCount) = 0)
    (hn : packed + Nat.shiftLeft 1 (32 * wordCount) = n) :
    e.Unsat :=
  unsat_of_evalNativeBinRc_eq_20_packed wordCount packed n cfgNat workCap e hwp hrc hparse
    hbound hn

end

#assert_std3 _root_.LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf
#assert_std3 evalNativeBinRc_bv_solve_bytes_buf_eq_6arg
#assert_std3 evalNativeBinRc_bv_solve_bytes_buf_irrel
#assert_std3 bvSolveBufPost_packed_of_evalNativeBinRc4_eq_20
#assert_std3 unsat_of_evalNativeBinRc4_eq_20_packed

end LeanQbe.T.Examples.Native.BvSolveInKernelTrig4

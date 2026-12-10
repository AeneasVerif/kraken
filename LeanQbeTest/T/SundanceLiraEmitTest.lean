/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Flat
import LeanQbe.T.Module
import LeanQbe.T.Legal
import LeanQbe.T.PrintC
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
import LeanQbe.T.Examples.Sundance.Src.LiraSmt2
import LeanQbe.T.Examples.Sundance.Src.Driver
import LeanQbe.T.Examples.Sundance.Tactic.Encode
import LeanQbe.T.Examples.Sundance.Tactic.Extends
import LeanQbe.T.Examples.Sundance.Ref.Wire
meta import Lean.Elab.Command
meta import LeanQbe.T.Legal
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.Examples.Sundance.Src.FarkasEmit
meta import LeanQbe.T.Examples.Sundance.Src.LiraSmt2
meta import LeanQbe.T.Examples.Sundance.Src.Driver
meta import LeanQbe.T.Examples.Sundance.Tactic.Encode
meta import LeanQbe.T.Examples.Sundance.Tactic.Extends
meta import LeanQbe.T.Examples.Sundance.Ref.Wire
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# `SundanceLiraEmitTest`: `LiraSmt2` `cpcp_mode` Certified Emitter Parity (`CheckCoreExt` + ASan)

M6 leaf test (`rdeps == 0`, private imports only, `0` Hub imports, `0` X64/Arm64 imports)
verifying end-to-end `LiraSmt2` `cpcp_mode` certified UNSAT (`cpc_check_sundance_core_bytes == 1`)
and validated SAT (`sundance_validate_model_bytes == 1`) across `InterpVM` and `PrintC`
(`-fsanitize=address,undefined`) with bit-exact `"SUND"` output parity:
1. Arithmetic `ite`, `abs`, `distinct`, `is_int` / `to_int`, and chained comparisons / equalities.
2. Purified `>= 2^52` bignum Farkas conflicts (`sundance_lira_get_conf_big_sum` +
   `sundance_lira_subst_conf_taut`), duplicate bignum literal deduplication, and bignum linear
   scalar multiplication SAT models.
3. Uninterpreted functions of `arity > 2` (`3`-ary UF congruence UNSAT & SAT) and `usort` `ite`.
4. `by sundance` `Goal.addIntTri` invariant: binary UF goals preserve `probExtends p q == true`
   with zero added assertions, while ternary UF goals fail closed to `UNKNOWN (0)`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceLiraEmitTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Examples.Sundance.Src.FarkasEmit
open LeanQbe.T.Examples.Sundance.Src.LiraSmt2
open LeanQbe.T.Examples.Sundance.Src.Driver

-- 1. Architecture-isolation guard: leaf tests must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SundanceLiraEmitTest leaked arch imports: {arch.toList}"

-- 2. Structural, ABI, Multi-Target IL Legality & PrintC Guards
#guard sundanceLiraCoreMod.checkAcyclic == true
#guard sundanceLiraFullMod.checkAcyclic == true
#guard sundanceSolverMod.checkAcyclic == true
#guard sundanceSolverMod.externs.isEmpty
#guard sundanceSolverMod.exits.isEmpty
#guard [LegalTarget.aarch64, .scalar64, .x64, .x64SSE, .x64AVX2, .x64AVX512].all fun t =>
  (farkasEmitFns ++ liraSmt2Fns).all fun f => f.body.isLegal t
#guard (PrintC.ppTModule sundanceSolverMod).isOk
#guard (PrintC.ppTHeader sundanceSolverMod).isOk

-- 3. Strict `<= std3` Axiom Audit
meta section

open Lean LeanQbeTest.T.Common.AxiomAudit

#eval show MetaM Unit from do
  checkAllowedAxioms
    [ ``farkasEmitFns_wf
    , ``sundanceLiraCoreMod_wf
    , ``liraSmt2Fns_wf
    , ``sundanceLiraFullMod_wf
    , ``sundanceDriverFns_wf
    , ``sundanceSolverMod_wf
    ]

private def rdU32Le (ba : ByteArray) (off : Nat) : Nat :=
  (ba.get! off).toNat ||| ((ba.get! (off + 1)).toNat <<< 8) |||
  ((ba.get! (off + 2)).toNat <<< 16) ||| ((ba.get! (off + 3)).toNat <<< 24)

private def mkSrts : List LeanQbe.T.Examples.Sundance.Tactic.Srt → Nat →
    Lean.RArray LeanQbe.T.Examples.Sundance.Tactic.Srt
  | [], _ => .leaf .bool
  | [s], _ => .leaf s
  | s :: ss, i => .branch (i + 1) (.leaf s) (mkSrts ss (i + 1))

private def asanDriverMainC : String := "
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include \"sundance_solver_c0.h\"

int main(int argc, char **argv) {
  if (argc != 4) return 2;
  FILE *fi = fopen(argv[1], \"rb\");
  if (!fi) return 2;
  fseek(fi, 0, SEEK_END);
  long sz = ftell(fi);
  fseek(fi, 0, SEEK_SET);
  uint8_t *in_b = (uint8_t *)calloc(1, (size_t)(sz > 0 ? sz : 1));
  if (sz > 0 && fread(in_b, 1, (size_t)sz, fi) != (size_t)sz) { fclose(fi); return 2; }
  fclose(fi);
  size_t out_cap = 65536, work_cap = 4194304;
  uint8_t *out_b = (uint8_t *)calloc(1, out_cap);
  uint8_t *wk_b  = (uint8_t *)calloc(1, work_cap);
  uint64_t rc = sundance_solve_smt2_bytes(
    (uint64_t)(uintptr_t)in_b, (uint64_t)sz,
    (uint64_t)(uintptr_t)out_b, (uint64_t)out_cap,
    (uint64_t)(uintptr_t)wk_b, (uint64_t)work_cap);
  FILE *fo = fopen(argv[2], \"wb\");
  if (!fo || fwrite(out_b, 1, out_cap, fo) != out_cap) return 2;
  fclose(fo);
  printf(\"RC=%llu\\n\", (unsigned long long)rc);
  free(wk_b); free(out_b); free(in_b);
  return (rc == (uint64_t)strtoull(argv[3], NULL, 10)) ? 0 : 1;
}
"

#eval show IO Unit from do
  let cSrc ← match PrintC.ppTModule sundanceSolverMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let hSrc ← match PrintC.ppTHeader sundanceSolverMod with
    | .ok s => pure s | .error e => throw (IO.userError e)
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/sundance_lira_emit_test_{stamp}"
  IO.FS.createDirAll dir
  try
    let hFile := dir / "sundance_solver_c0.h"
    let cFile := dir / "sundance_solver_c0.c"
    let mFile := dir / "main.c"
    let binFile := dir / "solver_asan"
    IO.FS.writeFile hFile hSrc
    IO.FS.writeFile cFile cSrc
    IO.FS.writeFile mFile asanDriverMainC
    let cc ← IO.Process.output
      { cmd := "/usr/bin/gcc"
      , args := #["-std=c99", "-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                  "-Wno-unused-function", "-Wno-unused-label", "-Wno-unused-but-set-variable",
                  "-I", dir.toString, "-I", "LeanQbe/T/Runtime",
                  cFile.toString, mFile.toString, "-o", binFile.toString] }
    if cc.exitCode != 0 then
      throw (IO.userError s!"gcc ASan compile failed:\n{cc.stderr}")

    let fm := FlatModule.ofModule sundanceSolverMod
    let abi : NativeAbi :=
      { args := #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
        scratch := #[65536, 4194304]
        outs := #[(0, 65536)] }

    let runBoth (label : String) (inBA : ByteArray) (wantRc : UInt64) : IO ByteArray := do
      let vmOut ← match interpFlatCallBA fm "sundance_solve_smt2_bytes" abi #[inBA] 90000000 with
        | .ok rc #[outBA] =>
          unless rc == wantRc do
            throw (IO.userError s!"{label}: InterpVM rc={rc}, expected {wantRc}")
          pure outBA
        | _ => throw (IO.userError s!"{label}: InterpVM failed")
      let fIn := dir / s!"{label}.in"
      let fOut := dir / s!"{label}.out"
      IO.FS.writeBinFile fIn inBA
      let p ← IO.Process.output
        { cmd := binFile.toString
        , args := #[fIn.toString, fOut.toString, toString wantRc] }
      if p.exitCode != 0 then
        throw (IO.userError s!"{label}: ASan run failed (rc={p.exitCode}): {p.stdout} {p.stderr}")
      let cOut ← IO.FS.readBinFile fOut
      unless vmOut == cOut do
        throw (IO.userError s!"{label}: InterpVM vs PrintC-ASan output byte mismatch!")
      return vmOut

    let checkUnsat (label smt2 : String) : IO Unit := do
      let sund ← runBoth label smt2.toUTF8 20
      unless rdU32Le sund 0 == 0x444E5553 && rdU32Le sund 8 == 20 &&
             rdU32Le sund 12 == 4 && rdU32Le sund 28 == 1 && (rdU32Le sund 16 &&& 1) != 0 do
        throw (IO.userError s!"{label}: bad certified UNSAT SUND header")

    let checkSat (label smt2 : String) : IO Unit := do
      let sund ← runBoth label smt2.toUTF8 10
      unless rdU32Le sund 0 == 0x444E5553 && rdU32Le sund 8 == 10 &&
             rdU32Le sund 12 == 4 && rdU32Le sund 32 == 1 && (rdU32Le sund 16 &&& 2) != 0 do
        throw (IO.userError s!"{label}: bad model-validated SAT SUND header")

    -- 1. Arithmetic `ite` + `abs` + `distinct` + chained `<` UNSAT
    checkUnsat "lira_ite_abs_unsat"
      ("(set-logic QF_LIA)\n(declare-const c Bool)\n" ++
       "(declare-const x Int) (declare-const y Int)\n" ++
       "(assert (and (distinct x y (ite c x y)) (< (- 1) (abs x) 0)))\n(check-sat)\n")

    -- 2. `is_int` + `to_int` Real/Int mixed UNSAT
    checkUnsat "lira_is_int_unsat"
      ("(set-logic QF_LIRA)\n(declare-const r Real)\n" ++
       "(assert (and (is_int r) (> r 2.0) (< r 3.0)))\n(check-sat)\n")

    -- 3. `>= 2^52` purified bignum Farkas conflict (`bignum_idl1` + duplicate `2^63` `g081`) UNSAT
    checkUnsat "lira_bignum_sum_unsat"
      ("(set-logic QF_IDL)\n(declare-const x1 Int)\n" ++
       "(declare-const x2 Int) (declare-const x3 Int)\n" ++
       "(assert (and (<= (- x1 x2) 1000000000000000000000000000000000)\n" ++
       "  (<= (- x2 x3) (- 1000000000000000000000000000000000)) (<= (- x3 x1) (- 1))))\n" ++
       "(check-sat)\n")
    checkUnsat "lira_bignum_dup_unsat"
      ("(set-logic QF_LIA)\n(declare-const s Int)\n(assert (< s 0))\n" ++
       "(assert (not (<= (+ 63 (- s 9223372036854775808)) (- 62 9223372036854775808))))\n" ++
       "(check-sat)\n")

    -- 4. `>= 2^52` bignum linear scalar multiplication SAT
    checkSat "lira_bignum_mul_sat"
      ("(set-logic QF_LIA)\n(declare-const x Int) (declare-const y Int)\n" ++
       "(assert (and (= y (* 18446744073709551616 x)) (= x 3)))\n(check-sat)\n")

    -- 5. `3`-ary UF congruence UNSAT & SAT + `usort` `ite` UNSAT
    checkUnsat "uflia_ar3_unsat"
      ("(set-logic QF_UFLIA)\n(declare-fun f (Int Int Int) Int)\n" ++
       "(declare-const a Int) (declare-const b Int)\n" ++
       "(declare-const c Int) (declare-const d Int)\n" ++
       "(assert (and (= a d) (< (+ b 0) (+ b 1)) (distinct (f a b c) (f d b c))))\n(check-sat)\n")
    checkSat "uflia_ar3_sat"
      ("(set-logic QF_UFLIA)\n(declare-fun f (Int Int Int) Int)\n" ++
       "(declare-const a Int) (declare-const b Int)\n" ++
       "(assert (and (distinct a b) (distinct (f a 0 1) (f b 0 1))))\n(check-sat)\n")
    checkUnsat "ufidl_usort_ite_unsat"
      ("(set-logic QF_UFIDL)\n(declare-sort U 0)\n(declare-const p Bool)\n" ++
       "(declare-const u1 U) (declare-const u2 U) (declare-fun g (U) Int)\n" ++
       "(assert (and (= u1 u2) (> (g (ite p u1 u2)) (g u1))))\n(check-sat)\n")

    -- 6. `by sundance` `Goal.addIntTri` invariant:
    --    (a) Binary UF goal preserves `probExtends p q == true` (`p.asserts == q.asserts`).
    --    (b) Ternary UF goal returns `UNKNOWN (0)` under `disallow_add_assert`.
    let gPosRaw : LeanQbe.T.Examples.Sundance.Tactic.Goal :=
      { funs := [⟨[.int], .int⟩]
        nodes := [.tt, .ff, .atom .int, .atom .int, .eq .int 2 3,
                  .app 0 [2], .app 0 [3], .eq .int 5 6, .not 7]
        srts := mkSrts [.bool, .bool, .int, .int, .bool, .int, .int, .bool, .bool] 0
        roots := [4, 8] }
    let some pPos := LeanQbe.T.Examples.Sundance.Tactic.encode gPosRaw.lowerUflia
      | throw (IO.userError "encode gPos failed")
    let inPos := ByteArray.mk (LeanQbe.T.Examples.Sundance.Ref.encodeProbBytes pPos).toArray
    let sundPos ← runBoth "tactic_tri_pos" inPos 20
    unless rdU32Le sundPos 28 == 1 do
      throw (IO.userError "tactic_tri_pos: expected check_rc == 1")
    let pOff := rdU32Le sundPos 36; let pLen := rdU32Le sundPos 40
    let some qPos := LeanQbe.T.Examples.Sundance.Ref.decodeProbBytes?
        (sundPos.extract pOff (pOff + pLen)).toList
      | throw (IO.userError "decodeProbBytes? qPos failed")
    unless LeanQbe.T.Examples.Sundance.Tactic.probExtends pPos qPos do
      throw (IO.userError "tactic_tri_pos: probExtends was false!")

    let gAr3Raw : LeanQbe.T.Examples.Sundance.Tactic.Goal :=
      { funs := [⟨[.int, .int, .int], .int⟩]
        nodes := [.tt, .ff, .atom .int, .atom .int, .atom .int, .atom .int,
                  .eq .int 2 5, .app 0 [2, 3, 4], .app 0 [5, 3, 4], .eq .int 7 8, .not 9]
        srts := mkSrts [.bool, .bool, .int, .int, .int, .int, .bool, .int, .int, .bool, .bool] 0
        roots := [6, 10] }
    let some pAr3 := LeanQbe.T.Examples.Sundance.Tactic.encode gAr3Raw.lowerUflia
      | throw (IO.userError "encode gAr3 failed")
    let inAr3 := ByteArray.mk (LeanQbe.T.Examples.Sundance.Ref.encodeProbBytes pAr3).toArray
    let _ ← runBoth "tactic_tri_ar3_unk" inAr3 0
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

end

end LeanQbeTest.T.SundanceLiraEmitTest

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.GrindCheckers.AC.Proc

/-!
# Compiled `FastInterp` (`SlotAlloc` + `Fuse` + `Pack64`) Micro-Runner for `ac_check_bytes`

Compiled to native Lean C code by `bench/grind_checkers/run_4way_grind_bench.py --standalone ac`
so `Pack64VM` runs at full compiled speed (never inside Lean's `MetaM` bytecode interpreter).

Modes:
- `ac_fi_bench --setup`: prints one-time `compile + slotAlloc + fuse + pack64` wall-clock ms.
- `ac_fi_bench <prob.bin> <cert.bin> <work_len> <iters>`: runs `runFastInterpPackedRc` `iters`
  times per rep (best of 5), asserts `rc = 1`, and prints per-call milliseconds.
-/

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.AC

private def fmtMs6 (ms : Float) : String :=
  let scaled := (Float.round (ms * 1000000.0)).toUInt64.toNat
  let whole := scaled / 1000000
  let frac := toString (scaled % 1000000)
  let pad := String.ofList (List.replicate (6 - frac.length) '0')
  s!"{whole}.{pad}{frac}"

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--setup"] =>
    let mut bestMs := 1e18
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      match hC : FastInterp.compile ac_module with
      | .error e =>
        IO.eprintln s!"compile failed: {repr e}"
        return 1
      | .ok _ =>
        let V := acVerified6 hC
        let pp := V.pack64
        let ok := checkPacked V.P pp
        let t1 ← IO.monoNanosNow
        if !ok then
          IO.eprintln "checkPacked failed"
          return 1
        let ms := (t1 - t0).toFloat / 1e6
        if ms < bestMs then bestMs := ms
    IO.println (fmtMs6 bestMs)
    return 0
  | [probPath, certPath, workStr, iterStr] =>
    let probBA ← IO.FS.readBinFile probPath
    let certBA ← IO.FS.readBinFile certPath
    let workLen := workStr.toNat!
    let iters := max 1 iterStr.toNat!
    match hC : FastInterp.compile ac_module with
    | .error e =>
      IO.eprintln s!"compile failed: {repr e}"
      return 1
    | .ok _ =>
      let V := acVerified6 hC
      let pp := V.pack64
      if hPre : probBA.data.toList.length < 2 ^ 60 ∧ certBA.data.toList.length < 2 ^ 60 ∧
          workLen < 2 ^ 60 then
        if hFit : probBA.size + certBA.size + workLen < USize.size then
          let mut bestMs := 1e18
          for _ in [0:5] do
            let t0 ← IO.monoNanosNow
            let mut acc : UInt64 := 0
            for _ in [0:iters] do
              let rc := runFastInterpPackedRc V pp probBA certBA workLen hPre hFit
              if rc != 1 then
                IO.eprintln s!"ac_fi_bench: unexpected rc={rc}"
                return 1
              acc := acc + rc
            let t1 ← IO.monoNanosNow
            if acc == 0 then IO.eprintln "unreachable"
            let ms := ((t1 - t0).toFloat / 1e6) / iters.toFloat
            if ms < bestMs then bestMs := ms
          IO.println (fmtMs6 bestMs)
          return 0
        else
          IO.eprintln "exceeds USize.size"
          return 1
      else
        IO.eprintln "AcFiPre failed"
        return 1
  | _ =>
    IO.eprintln "Usage: ac_fi_bench --setup | <prob.bin> <cert.bin> <work_len> <iters>"
    return 2

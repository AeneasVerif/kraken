/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeNative
import LeanQbe.T.Examples.GrindCheckers.Linarith.Norm
import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.LimbKernel
import LeanQbe.T.FastInterp.SlotAllocLemmas

/-!
# Compiled Native Bench (`BenchExec`): `FastInterp` vs `LeanQbeNative` JIT vs `clang -O3`

Compiled native Lean executable measuring best-of-5 wall-clock ms for:
- `t_encode`: binary wire encoding (`LFK1` / `ORD1`) + `encodeByteArray` (`SizedBytes`)
- `t_fi_run`: verified `FastInterp` (`Verified6` + `slotAlloc` + `fuse` + `pack64` + `LimbKernel`)
- `t_jit_run`: verified `LeanQbeNative` W^X JIT (`lfkImg`/`orderImg`, `Code.load` + `Code.run`)
- `t_clang_O3`: `clang -O3` C reference binary (`lfk_order_ref`) on identical binary buffers.

Zero `unsafe`, zero `sorry`.
-/

set_option autoImplicit false

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Amd64.Examples.NativeGrindLinarith

private def mkWeightedCycle (n : Nat) : List LinHyp × List Int := Id.run do
  let mut hs : List LinHyp := []
  let mut ws : List Int := []
  for i in [0:n] do
    let kind : HypKind := if i + 1 == n then .lt else .le
    hs := hs ++ [⟨kind, [⟨i, 3⟩, ⟨(i + 1) % n, -2⟩, ⟨(i + 2) % n, -1⟩]⟩]
    ws := ws ++ [1]
  return (hs, ws)

private def mkPow3Chain (k : Nat) : Nat × List LinHyp × List Int := Id.run do
  let nVars := 2 * k + 2
  let mut hs : List LinHyp := []
  let mut ws : List Int := []
  for i in [0:k] do
    hs := hs ++ [⟨.le, [⟨i, 1⟩, ⟨i + 1, -3⟩]⟩]
    ws := ws ++ [(3 : Int) ^ i]
  for j in [0:k] do
    hs := hs ++ [⟨.le, [⟨k + 1 + j, 3⟩, ⟨k + 1 + j + 1, -1⟩]⟩]
    ws := ws ++ [(3 : Int) ^ (k - 1 - j)]
  hs := hs ++ [⟨.le, [⟨k, 1⟩, ⟨k + 1, -1⟩]⟩]
  ws := ws ++ [(3 : Int) ^ k]
  hs := hs ++ [⟨.lt, [⟨2 * k + 1, 1⟩, ⟨0, -1⟩]⟩]
  ws := ws ++ [1]
  return (nVars, hs, ws)

private def mkOrderNegCycle (n : Nat) : List OrdEdge := Id.run do
  let mut es : List OrdEdge := []
  for i in [0:n] do
    if i + 1 < n then es := es ++ [⟨i, i + 1, 1⟩]
    else es := es ++ [⟨i, 0, -(Int.ofNat n)⟩]
  return es

private def benchClangRef (refBin : String) (mode : String) (probBA certBA : ByteArray)
    (workLen : Nat) (iters : Nat) : IO Float := do
  let dir : System.FilePath := "/tmp/grind_bench_ref"
  IO.FS.createDirAll dir
  let pPath := dir / "prob.bin"
  let cPath := dir / "cert.bin"
  IO.FS.writeBinFile pPath probBA
  if mode == "lfk" then IO.FS.writeBinFile cPath certBA
  let args := if mode == "lfk" then
      #[mode, pPath.toString, cPath.toString, toString workLen, toString iters]
    else
      #[mode, pPath.toString, toString workLen, toString iters]
  let out ← IO.Process.output { cmd := refBin, args := args }
  if out.exitCode != 0 then
    throw (IO.userError s!"clang ref failed: {out.stderr}")
  let toks := out.stdout.trimAscii.toString.splitOn " "
  let mut rcStr := ""
  let mut msStr := ""
  for tok in toks do
    if tok.startsWith "rc=" then rcStr := (tok.drop 3).toString
    if tok.startsWith "best_ms=" then msStr := (tok.drop 8).toString
  unless rcStr == "1" do
    throw (IO.userError s!"clang ref returned rc={rcStr} (expected 1): {out.stdout}")
  match msStr.splitOn "." with
  | [intP, fracP] =>
    let a := intP.toNat!
    let b := fracP.toNat!
    let scale := Float.pow 10.0 (Float.ofNat fracP.length)
    return Float.ofNat a + Float.ofNat b / scale
  | _ => throw (IO.userError s!"could not parse clang ref output: {out.stdout}")

@[noinline] private def runLfkFiOnce (workLen : Nat) (V : Verified6) (pp : PackedProg)
    (hPreEq : V.Pre = fun bs1 bs2 n' => n' = workLen ∧ lfkCanon3Dom workLen #[bs1, bs2] = true)
    (probRef certRef : IO.Ref ByteArray) : IO UInt64 := do
  let probBA ← probRef.get
  let certBA ← certRef.get
  if hlen : probBA.size + certBA.size + workLen ≤ maxNativeArenaBytes then
    if hFit : probBA.size + certBA.size + workLen < USize.size then
      let hPre : V.Pre probBA.data.toList certBA.data.toList workLen := by
        rw [hPreEq]; exact ⟨rfl, lfkCanon3Dom_of_le (by simpa using hlen)⟩
      pure (runFastInterpPackedRc V pp probBA certBA workLen hPre hFit)
    else throw (IO.userError "hFit failed")
  else throw (IO.userError "hdom failed")

@[noinline] private def runOrderFiOnce (workLen : Nat) (V : Verified6) (pp : PackedProg)
    (hPreEq : V.Pre = fun bs1 bs2 n' => n' = workLen ∧ orderCanon3Dom workLen #[bs1, bs2] = true)
    (probRef : IO.Ref ByteArray) : IO UInt64 := do
  let probBA ← probRef.get
  if hlen : probBA.size + ByteArray.empty.size + workLen ≤ maxNativeArenaBytes then
    if hFit : probBA.size + ByteArray.empty.size + workLen < USize.size then
      let hPre : V.Pre probBA.data.toList [] workLen := by
        rw [hPreEq]; exact ⟨rfl, orderCanon3Dom_of_le (by simpa using hlen)⟩
      pure (runFastInterpPackedRc V pp probBA ByteArray.empty workLen hPre hFit)
    else throw (IO.userError "hFit failed")
  else throw (IO.userError "hdom failed")

@[noinline] private def benchEncodeLfkOnce (mkProbCert : Unit → ByteArray × ByteArray) :
    IO (ByteArray × ByteArray × Nat) := do
  let (p, c) := mkProbCert ()
  let np := encodeByteArray p
  let nc := encodeByteArray c
  pure (p, c, np ^^^ nc)

@[noinline] private def benchEncodeOrderOnce (n : Nat) : IO (ByteArray × Nat) := do
  let p := encodeOrderProb n (mkOrderNegCycle n)
  let np := encodeByteArray p
  pure (p, np)

public def main (args : List String) : IO Unit := do
  let refBin := args.head?.getD "./lfk_order_ref"

  -- One-time FastInterp compile setup
  let tFi0 ← IO.monoNanosNow
  let hcLfk := FastInterp.compile lfkUnit.mod
  let lfkP ← match hcLfk with
    | .ok P => pure P
    | .error e => throw (IO.userError s!"lfk compile failed: {reprStr e}")
  let lfkKernels := recognizeProgLimbKernels lfkP
  let tFiLfkEnd ← IO.monoNanosNow
  let hcOrd := FastInterp.compile orderUnit.mod
  let _ ← match hcOrd with
    | .ok P => pure P
    | .error e => throw (IO.userError s!"order compile failed: {reprStr e}")
  let tFiOrdEnd ← IO.monoNanosNow

  -- One-time LeanQbeNative W^X JIT Code.load setup
  let tJit0 ← IO.monoNanosNow
  let lfkCode ← LeanQbe.Native.Code.load .x86_64 lfkImg.text
  let lfkEntry ← match lfkImg.entry? "lfk_check_bytes" with
    | some off => pure off
    | none => throw (IO.userError "missing lfk_check_bytes export")
  let tJitLfkEnd ← IO.monoNanosNow
  let ordCode ← LeanQbe.Native.Code.load .x86_64 orderImg.text
  let ordEntry ← match orderImg.entry? "order_check_unsat_bytes" with
    | some off => pure off
    | none => throw (IO.userError "missing order_check_unsat_bytes export")
  let tJitOrdEnd ← IO.monoNanosNow

  let fiLfkMs := Float.ofNat (tFiLfkEnd - tFi0) / 1e6
  let fiOrdMs := Float.ofNat (tFiOrdEnd - tFiLfkEnd) / 1e6
  let jitLfkMs := Float.ofNat (tJitLfkEnd - tJit0) / 1e6
  let jitOrdMs := Float.ofNat (tJitOrdEnd - tJitLfkEnd) / 1e6
  IO.println <|
    s!"SETUP\tfi_lfk_ms={fiLfkMs}\tfi_lfk_kernels={lfkKernels.size}\tfi_ord_ms={fiOrdMs}" ++
    s!"\tjit_lfk_ms={jitLfkMs}\tjit_lfk_bytes={lfkImg.text.size}" ++
    s!"\tjit_ord_ms={jitOrdMs}\tjit_ord_bytes={orderImg.text.size}"

  let runLfkCase (label : String) (workLen : Nat)
      (mkProbCert : Unit → ByteArray × ByteArray)
      (fiIters jitIters cIters : Nat) : IO Unit := do
    -- 1. encode (best-of-5, unhoisted via IO)
    let mut bestEncNs : Nat := 1000000000000
    let mut probBA := ByteArray.empty
    let mut certBA := ByteArray.empty
    let mut encSink : Nat := 0
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      let (p, c, s) ← benchEncodeLfkOnce mkProbCert
      let t1 ← IO.monoNanosNow
      if t1 - t0 < bestEncNs then bestEncNs := t1 - t0
      probBA := p; certBA := c; encSink := encSink ^^^ s
    let encMs := Float.ofNat bestEncNs / 1e6
    -- 2. FastInterp (Verified6 + slotAlloc + fuse + pack64 + LimbKernel, unhoisted via IO.Ref)
    let probRef ← IO.mkRef probBA
    let certRef ← IO.mkRef certBA
    let fiMs ← match hc : FastInterp.compile lfkUnit.mod with
      | .error e => throw (IO.userError s!"compile err: {reprStr e}")
      | .ok _ =>
        let V := (Verified6.ofSpec lfkUnit.modOk rfl lfk_check_bytes_mem
          (lfkSpec6At workLen) hc).slotAlloc.fuse
        let pp := V.pack64
        let rc0 ← runLfkFiOnce workLen V pp rfl probRef certRef
        unless rc0 == 1 do throw (IO.userError s!"FI {label} returned rc={rc0}")
        let mut bestNs : Nat := 1000000000000
        for _ in [0:5] do
          let t0 ← IO.monoNanosNow
          for _ in [0:fiIters] do
            let rc ← runLfkFiOnce workLen V pp rfl probRef certRef
            if rc != 1 then throw (IO.userError "FI mismatch")
          let t1 ← IO.monoNanosNow
          if t1 - t0 < bestNs then bestNs := t1 - t0
        pure (Float.ofNat bestNs / 1e6 / Float.ofNat fiIters)
    -- 3. LeanQbeNative W^X JIT
    let bufs : Array LeanQbe.Native.Buf := #[⟨probBA, 0⟩, ⟨certBA, 0⟩, ⟨.empty, workLen⟩]
    let cargs : Array LeanQbe.Native.Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
    let r0 ← lfkCode.run lfkEntry bufs cargs #[]
    unless r0.rc == 1 do throw (IO.userError s!"JIT {label} returned rc={r0.rc}")
    let mut bestJitNs : Nat := 1000000000000
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      for _ in [0:jitIters] do
        let r ← lfkCode.run lfkEntry bufs cargs #[]
        if r.rc != 1 then throw (IO.userError "JIT mismatch")
      let t1 ← IO.monoNanosNow
      if t1 - t0 < bestJitNs then bestJitNs := t1 - t0
    let jitMs := Float.ofNat bestJitNs / 1e6 / Float.ofNat jitIters
    -- 4. clang -O3 reference
    let cMs ← benchClangRef refBin "lfk" probBA certBA workLen cIters
    IO.println s!"ROW\t{label}\t{encMs}\t{fiMs}\t{jitMs}\t{cMs}"

  -- Suite A: Linarith weighted cycles n ∈ {6, 12, 20, 30, 35, 50}
  for n in [6, 12, 20, 30, 35, 50] do
    let wl := lfkWorkBytes n 1
    runLfkCase s!"lin_cycle_{n}" wl
      (fun () =>
        let (hs, ws) := mkWeightedCycle n
        (encodeLfkProb n hs, encodeLfkCertI64 ws))
      50 100 2000

  -- Suite B: Linarith big-int base-3 chains (w_max = 3^k: k=40 > 2^63, k=85 > 2^134 3-limb!)
  for k in [10, 40, 85] do
    let nVars := 2 * k + 2
    let maxLimbs := (2 * k) / 64 + 1
    let wl := lfkWorkBytes nVars maxLimbs
    runLfkCase s!"lin_bigchain3_{k}" wl
      (fun () =>
        let (nv, hs, ws) := mkPow3Chain k
        (encodeLfkProb nv hs, encodeLfkCertBig ws maxLimbs))
      10 50 1000

  -- Suite C: Order negative cycles n ∈ {20, 50, 100} (direct Bellman-Ford, NO cert!)
  for n in [20, 50, 100] do
    let label := s!"ord_cycle_{n}"
    let wl := orderWorkBytes n
    let mut bestEncNs : Nat := 1000000000000
    let mut probBA := ByteArray.empty
    let mut encSink : Nat := 0
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      let (p, s) ← benchEncodeOrderOnce n
      let t1 ← IO.monoNanosNow
      if t1 - t0 < bestEncNs then bestEncNs := t1 - t0
      probBA := p; encSink := encSink ^^^ s
    let encMs := Float.ofNat bestEncNs / 1e6
    let fiIters := if n ≤ 50 then 20 else 5
    let probRef ← IO.mkRef probBA
    let fiMs ← match hc : FastInterp.compile orderUnit.mod with
      | .error e => throw (IO.userError s!"compile err: {reprStr e}")
      | .ok _ =>
        let V := (Verified6.ofSpec orderUnit.modOk rfl order_check_unsat_bytes_mem
          (orderSpec6At wl) hc).slotAlloc.fuse
        let pp := V.pack64
        let rc0 ← runOrderFiOnce wl V pp rfl probRef
        unless rc0 == 1 do throw (IO.userError s!"FI {label} returned rc={rc0}")
        let mut bestNs : Nat := 1000000000000
        for _ in [0:5] do
          let t0 ← IO.monoNanosNow
          for _ in [0:fiIters] do
            let rc ← runOrderFiOnce wl V pp rfl probRef
            if rc != 1 then throw (IO.userError "FI mismatch")
          let t1 ← IO.monoNanosNow
          if t1 - t0 < bestNs then bestNs := t1 - t0
        pure (Float.ofNat bestNs / 1e6 / Float.ofNat fiIters)
    let bufs : Array LeanQbe.Native.Buf := #[⟨probBA, 0⟩, ⟨.empty, 0⟩, ⟨.empty, wl⟩]
    let cargs : Array LeanQbe.Native.Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
    let r0 ← ordCode.run ordEntry bufs cargs #[]
    unless r0.rc == 1 do throw (IO.userError s!"JIT {label} returned rc={r0.rc}")
    let jitIters := 100
    let mut bestJitNs : Nat := 1000000000000
    for _ in [0:5] do
      let t0 ← IO.monoNanosNow
      for _ in [0:jitIters] do
        let r ← ordCode.run ordEntry bufs cargs #[]
        if r.rc != 1 then throw (IO.userError "JIT mismatch")
      let t1 ← IO.monoNanosNow
      if t1 - t0 < bestJitNs then bestJitNs := t1 - t0
    let jitMs := Float.ofNat bestJitNs / 1e6 / Float.ofNat jitIters
    let cMs ← benchClangRef refBin "ord" probBA ByteArray.empty wl 2000
    IO.println s!"ROW\t{label}\t{encMs}\t{fiMs}\t{jitMs}\t{cMs}"

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeNative
public import LeanQbe.T.Examples.GrindCheckers.Field.Proc
public import LeanQbe.T.FastInterp.BenchProfile
import LeanQbe.T.Amd64.Native.Realize
import LeanQbe.T.MainHints

/-!
# Compiled Native Execution Benchmark Driver (`FieldBench`)

Compiled `-O3` `lean_exe` driver measuring:
1. Verified pure-Lean `Pack64` `FastInterp` (`SlotAlloc` + `Fuse` + `LimbKernel`),
2. Verified `LeanQbeNative` W^X x86-64 JIT (`buildFieldX64Image` + `Code.load` + `Code.run`),
across all 16 `GrindCheckers.Field` benchmark instances (`Harmonic`, `FibCF`, `HighPow`, `PolyQ`
at `n = 10, 25, 50, 100`), dumping `<dump_dir>/<label>.frat` binary payloads for `clang -O3`.
-/

set_option autoImplicit false

open LeanQbe.Native
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.BenchProfile
open LeanQbe.T.Examples.GrindCheckers.Field
open LeanQbe.T.Amd64
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Native

private def buildFieldX64Image : Except String CodeImage :=
  let hints := fieldModule.fns.map (Fn.computeHints x64Target.toIsa x64LegalTarget)
  let code := extractCode (compileModule x64Target.toIsa x64LegalTarget x64Target.frame.raBytes
    [] [] 0 fieldModule.fns hints)
  assembleX64CodeImage .allRel32 ["field_rat_eq_bytes"] code

private def fibPair : Nat → Nat × Nat
  | 0 => (1, 1)
  | k + 1 =>
    let (a, b) := fibPair k
    (b, a + b)

private def harmonicRpn (n : Nat) : FratRpnExpr × FratRpnExpr := Id.run do
  let one := FratRpnExpr.natLit 1
  let mut sum1 : FratRpnExpr := .div one (.natLit 1)
  for k in [2 : n + 1] do
    sum1 := .add sum1 (.div one (.natLit k))
  let mut sum2 : FratRpnExpr := .div one (.natLit 2)
  for k in [2 : n + 1] do
    sum2 := .add sum2 (.div one (.natLit (k + 1)))
  return (.sub sum1 sum2, .sub one (.div one (.natLit (n + 1))))

private def fibCfRpn (n : Nat) : FratRpnExpr × FratRpnExpr := Id.run do
  let one := FratRpnExpr.natLit 1
  let mut cf : FratRpnExpr := one
  for _ in [0 : n] do
    cf := .add (.inv cf) one
  let (fn1, fn2) := fibPair n
  return (cf, .div (.natLit fn2) (.natLit fn1))

private def highPowRpn (n : Nat) : FratRpnExpr × FratRpnExpr := Id.run do
  let a := FratRpnExpr.div (.natLit 3) (.natLit 2)
  let b := FratRpnExpr.div (.natLit 2) (.natLit 3)
  let term (k : Nat) : FratRpnExpr := .mul (.npow a k) (.npow b k)
  let mut sum := term 1
  for k in [2 : n + 1] do
    sum := .add sum (term k)
  return (sum, .natLit n)

private def polyQBytes (n : Nat) : ByteArray := Id.run do
  let mut lhs : Array (UInt64 × Int) := #[]
  let mut base : Array (UInt64 × Int) := #[]
  for i in [0 : n] do
    let v0 := i % 4
    let p0 := 1 + (i % 5)
    let v1 := (i + 1) % 4
    let p1 := 1 + ((i / 4) % 5)
    let v2 := (i + 2) % 4
    let p2 := 1 + ((i / 20) % 5)
    let mon := encodePqMon #[(v0, p0), (v1, p1), (v2, p2)]
    let c1 : Int := Int.ofNat (2 + (i % 7))
    let c2 : Int := if i % 2 == 0 then Int.ofNat (1 + (i % 5)) else -Int.ofNat (1 + (i % 3))
    lhs := (lhs.push (mon, c1)).push (mon, c2)
    base := base.push (mon, 3 * (c1 + c2))
  let mut rhs : Array (UInt64 × Int) := #[]
  for j in [0 : n] do
    rhs := rhs.push base[n - 1 - j]!
  return encodeFratPolyQEq 12 lhs 36 rhs

private def allPayloads : Array (String × String × ByteArray) := Id.run do
  let sizes := #[10, 25, 50, 100]
  let mut out : Array (String × String × ByteArray) := #[]
  for n in sizes do
    let (l, r) := harmonicRpn n
    out := out.push (s!"Harmonic_{n}", "RPN", encodeFratRpnEq l r)
  for n in sizes do
    let (l, r) := fibCfRpn n
    out := out.push (s!"FibCF_{n}", "RPN", encodeFratRpnEq l r)
  for n in sizes do
    let (l, r) := highPowRpn n
    out := out.push (s!"HighPow_{n}", "RPN", encodeFratRpnEq l r)
  for n in sizes do
    out := out.push (s!"PolyQ_{n}", "PolyQ", polyQBytes n)
  return out

private def runFiBatch (V : FastInterp.Verified6)
    (hPre : ∀ a b c, V.Pre a b c) (pp : FastInterp.PackedProg)
    (hchk : FastInterp.checkPacked V.P pp = true)
    (probBA : ByteArray) (iters : Nat) : IO UInt64 := do
  let work := fieldDefaultWorkBytes
  if hFit : probBA.size + ByteArray.empty.size + work < USize.size then
    let mut acc : UInt64 := 0
    for _ in [0 : iters] do
      let ⟨ba, hba⟩ ← ioBarrierEq probBA
      have hFit' : ba.size + ByteArray.empty.size + work < USize.size := hba ▸ hFit
      let rc := FastInterp.runFastInterpPackedCheckedWith V pp hchk ba ByteArray.empty work
        (hPre _ _ _) hFit' (fun r _ => r)
      acc := acc + rc
    return acc
  else
    throw (IO.userError "FastInterp arena overflow")

private def timeFiBestOf (V : FastInterp.Verified6)
    (hPre : ∀ a b c, V.Pre a b c) (pp : FastInterp.PackedProg)
    (hchk : FastInterp.checkPacked V.P pp = true)
    (probBA : ByteArray) (reps iters : Nat) : IO Float := do
  let warm ← runFiBatch V hPre pp hchk probBA 1
  unless warm == 1 do
    throw (IO.userError s!"FastInterp warmup rc={warm} (expected 1)")
  let mut bestNs : Nat := 10 ^ 18
  for _ in [0 : max 1 reps] do
    let t0 ← IO.monoNanosNow
    let sum ← runFiBatch V hPre pp hchk probBA iters
    let t1 ← IO.monoNanosNow
    unless sum == iters.toUInt64 do
      throw (IO.userError s!"FastInterp batch rc sum={sum} != {iters}")
    let dt := t1 - t0
    if dt < bestNs then bestNs := dt
  return (Float.ofNat bestNs / 1e6) / Float.ofNat (max 1 iters)

private def timeJitBestOf (code : Code) (entry : Nat) (probBA : ByteArray)
    (reps iters : Nat) : IO Float := do
  let bufs : Array Buf := #[
    { init := probBA, zeros := 0 },
    { init := ByteArray.empty, zeros := 0 },
    { init := ByteArray.empty, zeros := fieldDefaultWorkBytes }
  ]
  let args : Array Arg := #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]
  let warm ← code.run entry bufs args
  unless warm.rc == 1 do
    throw (IO.userError s!"LeanQbeNative JIT warmup rc={warm.rc} (expected 1)")
  let mut bestNs : Nat := 10 ^ 18
  for _ in [0 : max 1 reps] do
    let t0 ← IO.monoNanosNow
    let mut sum : UInt64 := 0
    for _ in [0 : max 1 iters] do
      let r ← code.run entry bufs args
      sum := sum + r.rc
    let t1 ← IO.monoNanosNow
    unless sum == (max 1 iters).toUInt64 do
      throw (IO.userError s!"LeanQbeNative JIT batch rc sum={sum}")
    let dt := t1 - t0
    if dt < bestNs then bestNs := dt
  return (Float.ofNat bestNs / 1e6) / Float.ofNat (max 1 iters)

private def fmtF6 (x : Float) : String :=
  let scaled := (x * 1000000.0 + 0.5).toUInt64.toNat
  let whole := scaled / 1000000
  let frac := scaled % 1000000
  let pad :=
    if frac < 10 then s!"00000{frac}"
    else if frac < 100 then s!"0000{frac}"
    else if frac < 1000 then s!"000{frac}"
    else if frac < 10000 then s!"00{frac}"
    else if frac < 100000 then s!"0{frac}"
    else s!"{frac}"
  s!"{whole}.{pad}"

public def main (args : List String) : IO UInt32 := do
  let (dumpDir, reps) ← match args with
    | [d, repStr] => pure (d, repStr.toNat?.getD 5)
    | [d] => pure (d, 5)
    | _ =>
      IO.eprintln "Usage: field_bench <dump_dir> [reps]"
      return 2

  let tFi0 ← IO.monoNanosNow
  let ⟨compRes, hComp⟩ ← ioBarrierEq (FastInterp.compile fieldModule)
  match hOk : compRes with
  | .error e =>
    IO.eprintln s!"FastInterp.compile failed: {reprStr e}"
    return 1
  | .ok P =>
    have hc : FastInterp.compile fieldModule = .ok P := hComp.symm.trans hOk
    let V : FastInterp.Verified6 := fieldVerified6 hc
    let ⟨pp, _⟩ ← ioBarrierEq V.pack64
    let tFi1 ← IO.monoNanosNow
    if hchk : FastInterp.checkPacked V.P pp = true then
      have hPre : ∀ a b c, V.Pre a b c := fun _ _ _ => trivial

      let tJit0 ← IO.monoNanosNow
      let ⟨imgRes, _⟩ ← ioBarrierEq buildFieldX64Image
      let img ← match imgRes with
        | .ok i => pure i
        | .error msg =>
          IO.eprintln s!"buildFieldX64Image failed: {msg}"
          return 1
      let entry ← match img.entry? "field_rat_eq_bytes" with
        | some off => pure off
        | none =>
          IO.eprintln "missing field_rat_eq_bytes export in x86-64 CodeImage"
          return 1
      let code ← Code.load .x86_64 img.text
      let tJit1 ← IO.monoNanosNow
      IO.println ("STARTUP\tfi_compile_pack_ms=" ++ fmtMs (tFi1 - tFi0) ++
        "\tx64_compile_load_ms=" ++ fmtMs (tJit1 - tJit0) ++
        "\tx64_text_bytes=" ++ toString img.text.size ++
        "\tpack64_insns=" ++ toString V.P.code.size)

      for (lbl, mode, probBA) in allPayloads do
        IO.FS.writeBinFile ⟨s!"{dumpDir}/{lbl}.frat"⟩ probBA
        let fiIters := if lbl == "Harmonic_100" || lbl == "HighPow_100" then 5 else 50
        let jitIters := 50
        let fiMs ← timeFiBestOf V hPre pp hchk probBA reps fiIters
        let jitMs ← timeJitBestOf code entry probBA reps jitIters
        IO.println ("EXEC_ROW\t" ++ lbl ++ "\t" ++ mode ++ "\t" ++
          toString probBA.size ++ "\t" ++ fmtF6 fiMs ++ "\t" ++ fmtF6 jitMs)
        (← IO.getStdout).flush
      return 0
    else
      IO.eprintln "FastInterp.checkPacked failed"
      return 1

/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Exec.Core
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.FastInterp.AttestBridge

/-!
# Shared Execution Adapter for `FastInterp` `Pack64` (`LeanQbe.T.FastInterp.ExecAdapter`)

Bridges verified fuel-free `FastInterp` (`Verified6` / `Pack64Handle` / `Pack64PolyHandle`) into the
shared arch-free `LeanQbe.T.Exec` semantic and runtime interfaces (`<= std3`, `0` `unsafe`, `0`
`@[extern]`, `0` `Lean` meta imports, `0` ISA imports):
1. `Verified6.returns_of_pack64Rc` & `Verified6.returns_of_pack64`: prove that ANY `Pack64`
   execution of `V : Verified6` produces a true `NativeProc.Returns` observation (`<= std3`,
   without requiring `P.post` to be functional).
2. `ExecCert.ofVerified6`: lifts a `Verified6` bundle on an extern-free `QbeUnit` directly into
   `ExecCert U` (`<= std3`), discharging `ExecCert.post_of_run`, `consistent`, `exists_post`, and
   `agree_of_func`.
3. `Verified6.toCompiledProgram`, `Pack64Handle.toCompiledProgram`,
   `Pack64PolyHandle.toCompiledProgram`, `loadFastInterpProc`, and `loadFastInterpPolyProc`:
   wrap `Pack64VM` handles into `Exec.CompiledProgram` (`ExecEngine.fastInterp`) with
   `ioBarrierEq` timing (`initNs`, `execNs`) and dynamic scratch-probe support.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Exec

/-! ## 1. Pure Semantic `NativeProc.Returns` & `ExecCert` Bridges (`<= std3`) -/

public section

/-- Any `Pack64` zero-output run (`NativeAbi.buf2Work n`) of `V : Verified6` on an extern-free
`QbeUnit` produces a valid `P.Returns` observation (`<= std3`, works for arbitrary relational or
functional `P.post`). -/
theorem Verified6.returns_of_pack64Rc (V : Verified6) (pp : PackedProg := V.pack64)
    {P : NativeProc} {n : Nat}
    (hM : V.M = P.unit.mod) (hext : P.unit.mod.externs = [])
    (hfn : V.fn.name = P.fn) (habi : P.abi = NativeAbi.buf2Work n)
    (bs1 bs2 : ByteArray)
    (hdom : P.dom #[bs1.data.toList, bs2.data.toList] = true)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    P.Returns #[bs1.data.toList, bs2.data.toList]
      ⟨(runFastInterpPackedRc V pp bs1 bs2 n hPre hFit).toBitVec, #[]⟩ := by
  refine ⟨hdom, fun post' hspec' => ?_⟩
  have hmemU : V.fn ∈ P.unit.mod.fns := hM ▸ V.hfn
  have hspecBuf : QbeCallSpec P.unit P.fn (buf2WorkAbi n) P.dom post' := by
    have habi' : P.abi = buf2WorkAbi n := habi
    rwa [← habi']
  have hSpec6 := Spec6At.ofNativeAbiBuf2WorkAtFn hmemU hfn hspecBuf
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  have hl1 : bs1.data.toList.length = bs1.size := Array.length_toList
  have hl2 : bs2.data.toList.length = bs2.size := Array.length_toList
  have hwp0 := hSpec6.wp bs1.data.toList bs2.data.toList n ⟨rfl, hdom⟩ (by omega)
  rw [hl1, hl2] at hwp0
  have hModOk : ModuleOk P.unit.env V.M := hM ▸ P.unit.modOk
  have hextV : V.M.externs = [] := hM ▸ hext
  have hwpV : Func.wp (Env.ofModule V.M P.unit.env) V.fn.body
      (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
      ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)
      (fun r _ => post' #[bs1.data.toList, bs2.data.toList] ⟨(V.hSig.2 ▸ r).1, #[]⟩)
      (fun _ _ _ _ => False) := by
    rw [hM]
    have hs1 : V.hSig.1 = hSpec6.sig.1 := Subsingleton.elim _ _
    have hs2 : V.hSig.2 = hSpec6.sig.2 := Subsingleton.elim _ _
    rw [hs1, hs2]
    exact hwp0
  obtain ⟨rc, _, _, r, heq, _, _, hrcEq, hq⟩ :=
    runFastInterpPackedWith_wp_unique V pp hModOk hextV bs1 bs2 n hPre hFit (fun r _ => r) hwpV
  have hrcVal : runFastInterpPackedRc V pp bs1 bs2 n hPre hFit = rc := heq
  rw [hrcVal, ← hrcEq]
  exact hq

/-- Any `Pack64` slice-returning run (`NativeAbi.buf2Out n n` / `canon3BufAbi n`) of
`V : Verified6` on an extern-free `QbeUnit` produces a valid `P.Returns` observation (`<= std3`). -/
theorem Verified6.returns_of_pack64 (V : Verified6) (pp : PackedProg := V.pack64)
    {P : NativeProc} {n : Nat}
    (hM : V.M = P.unit.mod) (hext : P.unit.mod.externs = [])
    (hfn : V.fn.name = P.fn) (habi : P.abi = canon3BufAbi n)
    (bs1 bs2 : ByteArray)
    (hdom : P.dom #[bs1.data.toList, bs2.data.toList] = true)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let res := runFastInterpPacked V pp bs1 bs2 n hPre hFit
    P.Returns #[bs1.data.toList, bs2.data.toList] ⟨res.1.toBitVec, #[res.2.data.toList]⟩ := by
  intro res
  refine ⟨hdom, fun post' hspec' => ?_⟩
  have hmemU : V.fn ∈ P.unit.mod.fns := hM ▸ V.hfn
  have hspecBuf : QbeCallSpec P.unit P.fn (canon3BufAbi n) P.dom post' := habi ▸ hspec'
  have hSpec6 := Spec6At.ofQbeCallSpecAtFn hmemU hfn hspecBuf
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  have hl1 : bs1.data.toList.length = bs1.size := Array.length_toList
  have hl2 : bs2.data.toList.length = bs2.size := Array.length_toList
  have hwp0 := hSpec6.wp bs1.data.toList bs2.data.toList n ⟨rfl, hdom⟩ (by omega)
  rw [hl1, hl2] at hwp0
  have hModOk : ModuleOk P.unit.env V.M := hM ▸ P.unit.modOk
  have hextV : V.M.externs = [] := hM ▸ hext
  have hwpV : Func.wp (Env.ofModule V.M P.unit.env) V.fn.body
      (V.hSig.1 ▸ canonArgs bs1.size bs2.size n)
      ((bs1.data.toList ++ bs2.data.toList ++ List.replicate n 0).At 0#64)
      (fun r m' => ∃ out, m'.loadBytes (po bs1.size bs2.size) n = some out ∧
        post' #[bs1.data.toList, bs2.data.toList] ⟨(V.hSig.2 ▸ r).1, #[out]⟩)
      (fun _ _ _ _ => False) := by
    rw [hM]
    have hs1 : V.hSig.1 = hSpec6.sig.1 := Subsingleton.elim _ _
    have hs2 : V.hSig.2 = hSpec6.sig.2 := Subsingleton.elim _ _
    rw [hs1, hs2]
    exact hwp0
  obtain ⟨rc, mem', m', r, heq, hsz, href, hrcEq, out, hload, hq⟩ :=
    runFastInterpPackedWith_wp_unique V pp hModOk hextV bs1 bs2 n hPre hFit
      (fun r mem' => (r, extractOut bs1.size bs2.size n mem')) hwpV
  have hresEq : res = (rc, extractOut bs1.size bs2.size n mem') := heq
  have houtEq := extractOut_of_loadBytes href (by omega) (by omega) hload
  rw [hresEq, houtEq, ← hrcEq]
  exact hq

end

@[expose] public section

/-- Lift any `Verified6` bundle on an extern-free `QbeUnit` directly into `ExecCert U` (`<= std3`),
admitting concrete `Pack64` (`runFastInterpPackedRc` / `runFastInterpPacked`) runs while remaining
total across the entire `NativeProc.dom`. -/
def _root_.LeanQbe.T.Exec.ExecCert.ofVerified6 {U : QbeUnit} (V : Verified6)
    (hM : V.M = U.mod) (hext : U.mod.externs = []) : ExecCert U where
  exports := [V.fn.name]
  mayReturn := fun fn abi ins obs =>
    (fn = V.fn.name ∧
      ∃ (pp : PackedProg) (bs1 bs2 : ByteArray) (n : Nat)
        (hPre : V.Pre bs1.data.toList bs2.data.toList n)
        (hFit : bs1.size + bs2.size + n < USize.size),
        ins = #[bs1.data.toList, bs2.data.toList] ∧
        ((abi = NativeAbi.buf2Work n ∧
            obs = ⟨(runFastInterpPackedRc V pp bs1 bs2 n hPre hFit).toBitVec, #[]⟩) ∨
          (abi = canon3BufAbi n ∧
            let res := runFastInterpPacked V pp bs1 bs2 n hPre hFit
            obs = ⟨res.1.toBitVec, #[res.2.data.toList]⟩))) ∨
    (ExecCert.ofInterp (InterpRealization.ofUnit U hext)).mayReturn fn abi ins obs
  sound := by
    intro P hU hfn ins obs hdom hmay
    have hMP : V.M = P.unit.mod := hM.trans (congrArg QbeUnit.mod hU.symm)
    rcases hmay with ⟨hfnEq, pp, bs1, bs2, n, hPre, hFit, rfl, habiCase⟩ | hir
    · rcases habiCase with ⟨habi, rfl⟩ | ⟨habi, rfl⟩
      · exact V.returns_of_pack64Rc pp hMP (hU ▸ hext) hfnEq.symm habi
          bs1 bs2 hdom hPre hFit
      · exact V.returns_of_pack64 pp hMP (hU ▸ hext) hfnEq.symm habi
          bs1 bs2 hdom hPre hFit
    · exact (ExecCert.ofInterp (InterpRealization.ofUnit U hext)).sound hU
        (by
          have hmem : V.fn ∈ U.mod.fns := hM ▸ V.hfn
          have hEq : P.fn = V.fn.name := by simpa using hfn
          simpa [ExecCert.ofInterp, hEq] using List.mem_map_of_mem (f := Fn.name) hmem)
        hdom hir
  total := by
    intro P hU hfn ins hdom
    have hmem : P.fn ∈ (ExecCert.ofInterp (InterpRealization.ofUnit U hext)).exports := by
      have hV : V.fn ∈ U.mod.fns := hM ▸ V.hfn
      have hEq : P.fn = V.fn.name := by simpa using hfn
      simpa [ExecCert.ofInterp, hEq] using List.mem_map_of_mem (f := Fn.name) hV
    obtain ⟨obs, hrun⟩ :=
      (ExecCert.ofInterp (InterpRealization.ofUnit U hext)).total hU hmem hdom
    exact ⟨obs, Or.inr hrun⟩

end

public section

/-- Concrete `runFastInterpPackedRc` witnesses `(ExecCert.ofVerified6 V hM hext).mayReturn`. -/
theorem _root_.LeanQbe.T.Exec.ExecCert.ofVerified6_mayReturn_of_pack64Rc
    {U : QbeUnit} (V : Verified6) (hM : V.M = U.mod) (hext : U.mod.externs = [])
    (pp : PackedProg := V.pack64) (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    (ExecCert.ofVerified6 V hM hext).mayReturn V.fn.name (NativeAbi.buf2Work n)
      #[bs1.data.toList, bs2.data.toList]
      ⟨(runFastInterpPackedRc V pp bs1 bs2 n hPre hFit).toBitVec, #[]⟩ :=
  Or.inl ⟨rfl, pp, bs1, bs2, n, hPre, hFit, rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- Concrete `runFastInterpPacked` witnesses `(ExecCert.ofVerified6 V hM hext).mayReturn`. -/
theorem _root_.LeanQbe.T.Exec.ExecCert.ofVerified6_mayReturn_of_pack64
    {U : QbeUnit} (V : Verified6) (hM : V.M = U.mod) (hext : U.mod.externs = [])
    (pp : PackedProg := V.pack64) (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size) :
    let res := runFastInterpPacked V pp bs1 bs2 n hPre hFit
    (ExecCert.ofVerified6 V hM hext).mayReturn V.fn.name (canon3BufAbi n)
      #[bs1.data.toList, bs2.data.toList]
      ⟨res.1.toBitVec, #[res.2.data.toList]⟩ :=
  Or.inl ⟨rfl, pp, bs1, bs2, n, hPre, hFit, rfl, Or.inr ⟨rfl, rfl⟩⟩

/-! ## 2. Runtime `CompiledProgram` Adapters (`ExecEngine.fastInterp`) -/

private def validateFiProbes (n : Nat) (reads : ExecProbeSlices) : Except ExecError Unit := do
  for (idx, off, len) in reads do
    if idx != 0 then
      throw (.badProbe idx off len 0)
    if off + len > n then
      throw (.badProbe idx off len n)

private def extractFiSlices (bs1Size bs2Size : Nat) (mem' : ByteArray)
    (reads : ExecProbeSlices) : Array ByteArray :=
  let base := bs1Size + bs2Size
  reads.map fun (_, off, len) => mem'.extract (base + off) (base + off + len)

/-- Wrap a polymorphic-`n` `Pack64PolyHandle` into a reusable `Exec.CompiledProgram`
(`ExecEngine.fastInterp`) supporting arbitrary scratch sizes `n` and dynamic scratch probes. -/
def Pack64PolyHandle.toCompiledProgram (p : Pack64PolyHandle) (initNs : Nat := 0)
    (fallbackReason? : Option String := none) : CompiledProgram where
  engine := .fastInterp
  initNs
  fallbackReason?
  exports := #[p.fn]
  runRaw fn abi inputs probes? := do
    if fn != p.fn then
      return .error (.unknownEntry fn)
    let some n := p.matchAbi abi
      | return .error (.badAbi s!"FastInterp Pack64 ABI mismatch for {fn}")
    if let some reads := probes? then
      match validateFiProbes n reads with
      | .error e => return .error e
      | .ok () => pure ()
    if h2 : inputs.size = 2 then
      let bs1 := inputs[0]
      let bs2 := inputs[1]
      if hdom : p.domAt n #[bs1.data.toList, bs2.data.toList] = true then
        if hFit : bs1.size + bs2.size + n < USize.size then
          let ⟨bs1B, hEq1⟩ ← ioBarrierEq bs1
          let ⟨bs2B, hEq2⟩ ← ioBarrierEq bs2
          have hPreB : p.V.Pre bs1B.data.toList bs2B.data.toList n := by
            rw [hEq1, hEq2]; exact p.hPre _ _ n hdom
          have hFitB : bs1B.size + bs2B.size + n < USize.size := by
            rw [hEq1, hEq2]; exact hFit
          let t0 ← IO.monoNanosNow
          let ⟨(rc, outs), _⟩ ← ioBarrierEq <|
            runFastInterpPackedCheckedWith p.V p.pp p.hchk bs1B bs2B n hPreB hFitB fun rc mem' =>
              match probes? with
              | some reads => (rc, extractFiSlices bs1B.size bs2B.size mem' reads)
              | none =>
                if p.hasOut then (rc, #[extractOut bs1B.size bs2B.size n mem']) else (rc, #[])
          let t1 ← IO.monoNanosNow
          return .ok {
            rc
            outputs := outs
            telemetry := {
              engineUsed := .fastInterp
              initNs
              execNs := t1 - t0
              fallbackReason?
            }
          }
        else
          return .error (.arenaTooLarge (bs1.size + bs2.size + n))
      else
        return .error (.domainRejected fn)
    else
      return .error (.badAbi s!"expected 2 inputs for {fn}, got {inputs.size}")

/-- Wrap a fixed-scratch `Pack64Handle` into a reusable `Exec.CompiledProgram`. -/
def Pack64Handle.toCompiledProgram (h : Pack64Handle) (initNs : Nat := 0)
    (fallbackReason? : Option String := none) : CompiledProgram where
  engine := .fastInterp
  initNs
  fallbackReason?
  exports := #[h.fn]
  runRaw fn abi inputs probes? := do
    if fn != h.fn then
      return .error (.unknownEntry fn)
    if abi != h.abi then
      return .error (.badAbi s!"FastInterp Pack64 ABI mismatch for {fn}")
    if let some reads := probes? then
      match validateFiProbes h.n reads with
      | .error e => return .error e
      | .ok () => pure ()
    if h2 : inputs.size = 2 then
      let bs1 := inputs[0]
      let bs2 := inputs[1]
      if hdom : h.dom #[bs1.data.toList, bs2.data.toList] = true then
        if hFit : bs1.size + bs2.size + h.n < USize.size then
          let ⟨bs1B, hEq1⟩ ← ioBarrierEq bs1
          let ⟨bs2B, hEq2⟩ ← ioBarrierEq bs2
          have hPreB : h.V.Pre bs1B.data.toList bs2B.data.toList h.n := by
            rw [hEq1, hEq2]; exact h.hPre _ _ hdom
          have hFitB : bs1B.size + bs2B.size + h.n < USize.size := by
            rw [hEq1, hEq2]; exact hFit
          let t0 ← IO.monoNanosNow
          let ⟨(rc, outs), _⟩ ← ioBarrierEq <|
            runFastInterpPackedCheckedWith h.V h.pp h.hchk bs1B bs2B h.n hPreB hFitB fun rc mem' =>
              match probes? with
              | some reads => (rc, extractFiSlices bs1B.size bs2B.size mem' reads)
              | none =>
                if h.hasOut then (rc, #[extractOut bs1B.size bs2B.size h.n mem']) else (rc, #[])
          let t1 ← IO.monoNanosNow
          return .ok {
            rc
            outputs := outs
            telemetry := {
              engineUsed := .fastInterp
              initNs
              execNs := t1 - t0
              fallbackReason?
            }
          }
        else
          return .error (.arenaTooLarge (bs1.size + bs2.size + h.n))
      else
        return .error (.domainRejected fn)
    else
      return .error (.badAbi s!"expected 2 inputs for {fn}, got {inputs.size}")

/-- Optimize (`slotAllocPar` + `fusePar`), pack (`pack64`), and validate (`checkPacked`) a
`Verified6` bundle into a reusable polymorphic-`n` `Exec.CompiledProgram`. -/
def Verified6.toCompiledProgram (V0 : Verified6) (domAt : Nat → NativeDom)
    (hPre0 : ∀ bs1 bs2 n, domAt n #[bs1, bs2] = true → V0.Pre bs1 bs2 n)
    (hasOut : Bool := false) (initNs : Nat := 0) (fallbackReason? : Option String := none)
    (useSlotAlloc : Bool := true) (useFuse : Bool := true) :
    Except ExecError CompiledProgram :=
  match Pack64PolyHandle.ofVerified6 .anonymous none domAt hasOut V0 hPre0 useSlotAlloc useFuse with
  | .ok p => .ok (p.toCompiledProgram initNs fallbackReason?)
  | .error msg => .error (.compileFailed msg)

/-- Compile, optimize, pack, and validate a fixed-scratch `NativeProc` into an
`Exec.CompiledProgram`, recording total `Pack64` compile+pack time as `initNs`. -/
def loadFastInterpProc (np : NativeProc) (fallbackReason? : Option String := none)
    (useSlotAlloc : Bool := true) (useFuse : Bool := true) :
    IO (Except ExecError CompiledProgram) := do
  let t0 ← IO.monoNanosNow
  let mkProg : Except String CompiledProgram :=
    (Pack64Handle.ofNativeProc .anonymous np none false useSlotAlloc useFuse).map
      (·.toCompiledProgram 0 fallbackReason?)
  let ⟨res, _⟩ ← ioBarrierEq mkProg
  let t1 ← IO.monoNanosNow
  match res with
  | .ok prog => return .ok { prog with initNs := t1 - t0 }
  | .error msg => return .error (.compileFailed msg)

/-- Compile, optimize, pack, and validate a scratch-polymorphic `mkProc : Nat → NativeProc` ONCE
into a reusable `Exec.CompiledProgram`, recording total `Pack64` compile+pack time as `initNs`. -/
def loadFastInterpPolyProc (mkProc : Nat → NativeProc)
    (fallbackReason? : Option String := none)
    (useSlotAlloc : Bool := true) (useFuse : Bool := true)
    (hunit : ∀ n, (mkProc n).unit = (mkProc 0).unit := by intro _; rfl)
    (hfn : ∀ n, (mkProc n).fn = (mkProc 0).fn := by intro _; rfl)
    (habi : ∀ n, (mkProc n).abi =
      (if (mkProc 0).abi.outs.isEmpty then canon3BufNoOutAbi n else canon3BufAbi n) := by
      intro _; rfl) :
    IO (Except ExecError CompiledProgram) := do
  let t0 ← IO.monoNanosNow
  let mkProg : Except String CompiledProgram :=
    (Pack64PolyHandle.ofNativeProc .anonymous mkProc none false useSlotAlloc useFuse
      hunit hfn habi).map (·.toCompiledProgram 0 fallbackReason?)
  let ⟨res, _⟩ ← ioBarrierEq mkProg
  let t1 ← IO.monoNanosNow
  match res with
  | .ok prog => return .ok { prog with initNs := t1 - t0 }
  | .error msg => return .error (.compileFailed msg)

end

end LeanQbe.T.FastInterp

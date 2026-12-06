/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Entry
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.FastInterp.BenchProfile
import LeanQbe.T.Examples.FastInterp.BenchCollatz
import LeanQbe.T.Inline
import LeanQbe.T.InlinePlan
import LeanQbe.T.Examples.FastInterp.SolverInstances
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.KitLemmas
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.LratBytes.Ref.Format
import LeanQbe.T.Examples.Bitblast.Ref.BVProg
import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

/-!
# Verified Fuel-Free FastInterp Real-Solver Benchmark Executable (`FastInterp.BenchMain`)

Standalone compiled native Lean binary (`fastinterp_bench`) exercising our `100%` verified
(`<= std3`, `0` `sorry`/`unsafe`/`partial`), fuel-free, base-0 `FastInterp` runtime
(`Verified6.ofSpec` + `fiPrepass` for `lrat`, `arisca`, `bv`, `bignum`, and `kissat` by
default via `--inl-tuned`, `--inl-{def40,b5,none}` or `--no-prepass` to configure +
`Verified6.slotAlloc` by default, `--no-slot-alloc` to disable + `Verified6.fuse` by default,
`--no-fuse` to disable + `runFastInterpWith` / `runFastInterpRc` / `VM.runSafe`) on real solver
workloads with nanosecond wall-clock timing split into `compile_ms` (with `opt_ms`, `slot_ms`,
and `fuse_ms` breakouts), `initMem_ms`, and `runSafe_ms`:

- `collatz`: `collatzMod` wrapped via `FiHdr` (`[u64 n][u64 fuel]`), e.g. `collatz(27, 200)` × N.
- `lrat`: `lratBytesModule` on built-in accept/reject vectors or `--cnf` + `--lrat` files.
- `arisca`: `ariscaFiMod` on built-in `2×2` unsigned multiplier or `--aig` + `--art` files.
- `bv`: `519`-fn `bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)` on `BCONST false` or `--prog` file.
- `kissat`: `455`-fn `kissatFiMod` on one or more DIMACS `.cnf` files (`--work-mib`, `--fuel`,
  `--iters`, optional linear-time SAT model re-check via `kissatFiRecheckModelBA`).
- `bignum`: `81`-fn `bignumFiMod` (`rtC0CoreMod` + `bignum_fi`) exercising `bn_mul` (`n=16, 64`),
  `bn_add` (`n=64`), and `bn_divmod` (`64/32`) against pure Lean `Nat` oracles & checksums.
- `profile`: static + dynamic total `VM.stepSafe` instruction/call/jump profiler.
- `self-test`: end-to-end verified check across all solver suites + bignum asserting exact `rc`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.BenchMain

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.BenchProfile
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum


/-! ## 2. Timing Barrier, Split Verified Execution & Formatting Helpers -/

/-- Universe-polymorphic `IO` strictness barrier for `Type u` passes (e.g. `fiPrepass` over
`Module : Type 1`) so pure optimization cannot float outside `IO.monoNanosNow` brackets. -/
@[noinline] private def ioApplyBarrierCPS {α : Type _} {β : Type _} {γ : Type}
    (f : α → β) (x : α) (k : (y : β) → y = f x → IO γ) : IO γ :=
  k (f x) rfl

private def runSlotAllocMode (doParallel : Bool) (P : Prog) : Prog :=
  if doParallel then slotAllocPar P else FastInterp.slotAlloc P

private theorem runSlotAllocMode_eq (doParallel : Bool) (P : Prog) :
    runSlotAllocMode doParallel P = FastInterp.slotAlloc P := by
  cases doParallel <;> simp [runSlotAllocMode, slotAllocPar_eq]

private def runFuseMode (doParallel : Bool) (P : Prog) : Prog :=
  if doParallel then fusePar P else FastInterp.fuse P

private theorem runFuseMode_eq (doParallel : Bool) (P : Prog) :
    runFuseMode doParallel P = FastInterp.fuse P := by
  cases doParallel <;> simp [runFuseMode, fusePar_eq]

private def runCompileMode (doParallel : Bool) (M : Module) : Except CompileError Prog :=
  if doParallel then compilePar M else FastInterp.compile M

private theorem runCompileMode_eq (doParallel : Bool) (M : Module) :
    runCompileMode doParallel M = FastInterp.compile M := by
  cases doParallel <;> simp [runCompileMode, compilePar_eq]

/-- Optionally run `FastInterp.slotAlloc` on `P` inside `IO` with wall-clock timing, returning
the precomputed register-allocated `Prog` and equality witness for `Verified6.slotAllocWith`. -/
private def timedSlotAllocProg (doSlotAlloc doParallel : Bool) (P : Prog) :
    IO (Nat × Option { P' : Prog // P' = FastInterp.slotAlloc P }) := do
  if !doSlotAlloc then
    pure (0, none)
  else
    let t0 ← IO.monoNanosNow
    let ⟨Ps, hPs⟩ ← ioApplyBarrierEq (runSlotAllocMode doParallel) P
    let t1 ← IO.monoNanosNow
    pure (t1 - t0, some ⟨Ps, hPs.trans (runSlotAllocMode_eq doParallel P)⟩)

private def applySlotAllocOpt (V0 : Verified6)
    (opt : Option { P' : Prog // P' = FastInterp.slotAlloc V0.P }) : Verified6 :=
  match opt with
  | some ⟨Ps, hPs⟩ => V0.slotAllocWith Ps hPs
  | none => V0

private theorem applySlotAllocOpt_pre (V0 : Verified6)
    (opt : Option { P' : Prog // P' = FastInterp.slotAlloc V0.P }) :
    (applySlotAllocOpt V0 opt).Pre = V0.Pre := by
  cases opt <;> rfl

/-- Optionally run `FastInterp.fuse` on `P` inside `IO` with wall-clock timing, returning the
precomputed fused `Prog` and propositional witness `P' = FastInterp.fuse P` for `Verified6.fuseWith`
(avoiding double fusion and staying in `Type 0`). -/
private def timedFuseProg (doFuse doParallel : Bool) (P : Prog) :
    IO (Nat × Option { P' : Prog // P' = FastInterp.fuse P }) := do
  if !doFuse then
    pure (0, none)
  else
    let t0 ← IO.monoNanosNow
    let ⟨Pf, hPf⟩ ← ioApplyBarrierEq (runFuseMode doParallel) P
    let t1 ← IO.monoNanosNow
    pure (t1 - t0, some ⟨Pf, hPf.trans (runFuseMode_eq doParallel P)⟩)

private def applyFuseOpt (V0 : Verified6)
    (opt : Option { P' : Prog // P' = FastInterp.fuse V0.P }) : Verified6 :=
  match opt with
  | some ⟨Pf, hPf⟩ => V0.fuseWith Pf hPf
  | none => V0

private theorem applyFuseOpt_pre (V0 : Verified6)
    (opt : Option { P' : Prog // P' = FastInterp.fuse V0.P }) :
    (applyFuseOpt V0 opt).Pre = V0.Pre := by
  cases opt <;> rfl

/-- Optionally pack `P` into an 8-byte `ByteArray` `PackedProg` and validate via `checkPacked`
once outside timing loops. -/
private def timedPackProg (doPack64 : Bool) (P : Prog) :
    IO (Except String (Nat × Option { pp : PackedProg // checkPacked P pp = true })) := do
  if !doPack64 then
    pure (.ok (0, none))
  else
    let t0 ← IO.monoNanosNow
    let ⟨pp, _⟩ ← ioApplyBarrierEq packProg P
    let ok := checkPacked P pp
    let t1 ← IO.monoNanosNow
    match h : ok with
    | true => pure (.ok (t1 - t0, some ⟨pp, h⟩))
    | false => pure (.error "checkPacked validation failed")

/-- Run `slotAlloc` (right BEFORE `fuse`, matching `FastInterpSlotAllocTest`) and `fuse` inside
timed `IO` barriers, passing `(slotNs, saIns, fuseNs, packNs, V, packOpt, hPreEq)` CPS. -/
private def prepareVerified6 {α : Type} (doSlotAlloc doFuse doParallel doPack64 : Bool)
    (V0 : Verified6) (onErr : String → IO α)
    (k : Nat → Nat → Nat → Nat → (V : Verified6) →
      Option { pp : PackedProg // checkPacked V.P pp = true } → V.Pre = V0.Pre → IO α) :
    IO α := do
  let (slotNs, saOpt) ← timedSlotAllocProg doSlotAlloc doParallel V0.P
  let V1 := applySlotAllocOpt V0 saOpt
  let (fuseNs, fuseOpt) ← timedFuseProg doFuse doParallel V1.P
  let V := applyFuseOpt V1 fuseOpt
  match ← timedPackProg doPack64 V.P with
  | .error e => onErr e
  | .ok (packNs, packOpt) =>
    have hPre : V.Pre = V0.Pre :=
      (applyFuseOpt_pre V1 fuseOpt).trans (applySlotAllocOpt_pre V0 saOpt)
    k slotNs V1.P.code.size fuseNs packNs V packOpt hPre

/-- Measured nanosecond timings for one or more verified `FastInterp` runs. -/
private structure RunStats where
  rc : UInt64
  initMemNs : Nat
  runSafeNs : Nat
  deriving Inhabited

/-- Compile `M` at runtime with wall-clock timing, returning the erased proof `compile M = .ok P`.
-/
private def timedCompile (doParallel : Bool) (M : Module) :
    IO (Except String (Nat × { P : Prog // FastInterp.compile M = .ok P })) := do
  let t0 ← IO.monoNanosNow
  let ⟨res, hres⟩ ← ioBarrierEq (runCompileMode doParallel M)
  let t1 ← IO.monoNanosNow
  match h : res with
  | .error e => pure (.error (reprStr e))
  | .ok P =>
    pure (.ok (t1 - t0, ⟨P, (runCompileMode_eq doParallel M).symm.trans (hres.symm.trans h)⟩))

private def lratBytesOptNoInl_verified6 {M' : Module}
    (hEq : M' = fiPrepassNoInl lratBytesModule) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassNoInlEq (M' := M') hEq
    lratBytesExactEnv_moduleOk lratBytesModule_externs
    lratCheckBytes_mem_module lratBytes_spec6At hc

private def ariscaFiOptNoInl_verified6 {M' : Module}
    (hEq : M' = fiPrepassNoInl ariscaFiMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassNoInlEq (M' := M') hEq
    ariscaFiMod_moduleOk ariscaFiMod_externs
    ariscaFiMod_entry_mem ariscaFi_spec6At hc

private def bvFiConcreteMod : Module :=
  bvFiModOf (kbPlanLinkedMod kissatUnsatPkg)

private def bvFiOptNoInl_verified6 {M' : Module}
    (hEq : M' = fiPrepassNoInl bvFiConcreteMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassNoInlEq (M' := M') hEq
    kbFiMod_moduleOk rfl
    (bvFiModOf_entry_mem (kbPlanLinkedMod kissatUnsatPkg))
    bvFi_spec6At hc

private def fiPrepassPolicy (policy : InlinePolicy) (M : Module) : Module :=
  fiPrepass (policyToInlPlan policy M) M

private def fiPrepassPolicyPar (policy : InlinePolicy) (M : Module) : Module :=
  fiPrepassPar (policyToInlPlan policy M) M

private theorem fiPrepassPolicyPar_eq (policy : InlinePolicy) (M : Module) :
    fiPrepassPolicyPar policy M = fiPrepassPolicy policy M :=
  fiPrepassPar_eq (policyToInlPlan policy M) M

private def lratBytesOpt_verified6 (plan : InlPlan) {M' : Module}
    (hEq : M' = fiPrepass plan lratBytesModule) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassEq plan (M' := M') hEq
    lratBytesExactEnv_moduleOk lratBytesModule_externs
    lratCheckBytes_mem_module lratBytes_spec6At hc

private def ariscaFiOpt_verified6 (plan : InlPlan) {M' : Module}
    (hEq : M' = fiPrepass plan ariscaFiMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassEq plan (M' := M') hEq
    ariscaFiMod_moduleOk ariscaFiMod_externs
    ariscaFiMod_entry_mem ariscaFi_spec6At hc

private def bvFiOpt_verified6 (plan : InlPlan) {M' : Module}
    (hEq : M' = fiPrepass plan bvFiConcreteMod) {P : Prog}
    (hc : FastInterp.compile M' = .ok P) : Verified6 :=
  Verified6.ofPrepassEq plan (M' := M') hEq
    kbFiMod_moduleOk rfl
    (bvFiModOf_entry_mem (kbPlanLinkedMod kissatUnsatPkg))
    bvFi_spec6At hc

private def ariscaFiExtraPlan : InlPlan :=
  [ ("ar_parse_art_header_and_tables", ["ar_next_word"])
  , ("ar_sort_combine", ["ar_mcmp"])
  , ("ar_gallop", ["ar_mcmp"])
  , ("ar_merge_products", ["ar_gallop", "ar_mcmp"])
  , ("ar_apply", ["ar_cmul", "ar_munion", "ar_mvanish"])
  , ("ar_build_R", ["ar_mcmp"])
  , ("ar_dmul", ["ar_dzero"])
  , ("ar_dcanon", ["ar_mcmp"])
  , ("ar_install_rule", ["ar_mvanish"])
  , ("ar_do_gate", ["ar_next_word", "ar_dmul"])
  , ("ar_do_cone", ["ar_next_word"])
  , ("arisca_check_aig", ["ar_next_word"])
  ]

private def lratFiPlan : InlPlan :=
  policyToInlPlan InlinePolicy.b5 lratBytesModule

private def ariscaFiPlan : InlPlan :=
  mergeInlPlan (policyToInlPlan (InlinePolicy.const 40) ariscaFiMod) ariscaFiExtraPlan

private def bvFiPlan : InlPlan :=
  mergeInlPlan (policyToInlPlan (InlinePolicy.const 40) bvFiConcreteMod)
    [("bv_dimacs_write", ["bv_write_lit"])]

private def withPreparedMod {α : Type}
    (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (M : Module) (prepassFn parPrepassFn : Module → Module)
    (hParPre : parPrepassFn M = prepassFn M)
    (vRaw : ∀ {P : Prog}, FastInterp.compile M = .ok P → Verified6)
    (hPreRaw : ∀ {P : Prog} (hc : FastInterp.compile M = .ok P) a b c, (vRaw hc).Pre a b c)
    (vOpt : ∀ {M' : Module}, M' = prepassFn M →
      ∀ {P : Prog}, FastInterp.compile M' = .ok P → Verified6)
    (hPreOpt : ∀ {M' : Module} (hEq : M' = prepassFn M)
      {P : Prog} (hc : FastInterp.compile M' = .ok P) a b c, (vOpt hEq hc).Pre a b c)
    (lbl : String) (onErr : String → IO α)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → (V : Verified6) →
      Option { pp : PackedProg // checkPacked V.P pp = true } →
      (∀ a b c, V.Pre a b c) → IO α) : IO α := do
  if doPrepass then
    let t0 ← IO.monoNanosNow
    if doParallel then
      ioApplyBarrierCPS parPrepassFn M fun M' hM' => do
        let t1 ← IO.monoNanosNow
        let optNs := t1 - t0
        match ← timedCompile true M' with
        | .error e => onErr s!"compile {lbl} (prepass) failed: {e}"
        | .ok (rawCompNs, ⟨_, hc⟩) =>
          let hM'Seq : M' = prepassFn M := hM'.trans hParPre
          let V0 := vOpt hM'Seq hc
          prepareVerified6 doSlotAlloc doFuse true doPack64 V0 onErr
            fun slotNs saIns fuseNs packNs V packOpt hPreEq =>
              k optNs rawCompNs slotNs fuseNs packNs V0.P.code.size saIns V packOpt
                (fun a b c => hPreEq ▸ hPreOpt hM'Seq hc a b c)
    else
      ioApplyBarrierCPS prepassFn M fun M' hM' => do
        let t1 ← IO.monoNanosNow
        let optNs := t1 - t0
        match ← timedCompile false M' with
        | .error e => onErr s!"compile {lbl} (prepass) failed: {e}"
        | .ok (rawCompNs, ⟨_, hc⟩) =>
          let V0 := vOpt hM' hc
          prepareVerified6 doSlotAlloc doFuse false doPack64 V0 onErr
            fun slotNs saIns fuseNs packNs V packOpt hPreEq =>
              k optNs rawCompNs slotNs fuseNs packNs V0.P.code.size saIns V packOpt
                (fun a b c => hPreEq ▸ hPreOpt hM' hc a b c)
  else
    match ← timedCompile doParallel M with
    | .error e => onErr s!"compile {lbl} failed: {e}"
    | .ok (rawCompNs, ⟨_, hc⟩) =>
      let V0 := vRaw hc
      prepareVerified6 doSlotAlloc doFuse doParallel doPack64 V0 onErr
        fun slotNs saIns fuseNs packNs V packOpt hPreEq =>
          k 0 rawCompNs slotNs fuseNs packNs V0.P.code.size saIns V packOpt
            (fun a b c => hPreEq ▸ hPreRaw hc a b c)

/-- Execute `V : Verified6` via fuel-free `runPackedSafe` (when `packOpt` is `some`) or
`VM.runSafe` with exact nanosecond timing split between `initMemRawFast`/`initVMState` and VM
execution, passing `(rc, finalMem)` zero-copy to `k`. -/
private def runSplitWith {α : Type} (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) : IO (RunStats × α) := do
  let t0 ← IO.monoNanosNow
  let ⟨s0, hs0⟩ ← ioBarrierEq
    (initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) (initMemRawFast bs1 bs2 n))
  let t1 ← IO.monoNanosNow
  have hHaltsFast : VM.SafeHalts V.P
      (initVMState V.entryInfo (canonArgsList bs1.size bs2.size n) (initMemRawFast bs1 bs2 n)) := by
    rw [initMemRawFast_eq]
    exact V.hHalts bs1 bs2 n hPre hFit
  let hs : VM.SafeHalts V.P s0 := hs0.symm ▸ hHaltsFast
  let res ←
    match packOpt with
    | some ⟨pp, hchk⟩ =>
      if _hlt : s0.mem.size.toUInt64 < (0x10000000000 : UInt64) then do
        let ⟨r, _⟩ ← ioBarrierEq
          (runPackedSafe V.P pp hchk s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs)
        pure r
      else do
        let ⟨r, _⟩ ← ioBarrierEq (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs)
        pure r
    | none => do
      let ⟨r, _⟩ ← ioBarrierEq (VM.runSafe V.P s0.pc s0.lo s0.hi s0.mem s0.stk s0.retCount hs)
      pure r
  let t2 ← IO.monoNanosNow
  let rc := res.1.headD 0
  let out := k rc res.2
  pure (⟨rc, t1 - t0, t2 - t1⟩, out)

/-- Structural recursion helper running `iters` iterations of `runSplitWith`, accumulating total
`initMemNs` and `runSafeNs` and verifying deterministic `rc` across iterations. -/
private def runItersAux {α : Type} (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
    (bs1 bs2 : ByteArray) (n : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) :
    Nat → Option UInt64 → Nat → Nat → Option α → IO (Except String (RunStats × α))
  | 0, some rc, initSum, runSum, some out =>
    pure (.ok (⟨rc, initSum, runSum⟩, out))
  | 0, _, _, _, _ =>
    pure (.error "iters must be >= 1")
  | rem + 1, prevRc, initSum, runSum, _ => do
    let (st, out) ← runSplitWith V packOpt bs1 bs2 n hPre hFit k
    match prevRc with
    | some r0 =>
      if st.rc != r0 then
        pure (.error s!"non-deterministic rc: expected {r0}, got {st.rc}")
      else
        runItersAux V packOpt bs1 bs2 n hPre hFit k rem (some r0)
          (initSum + st.initMemNs) (runSum + st.runSafeNs) (some out)
    | none =>
      runItersAux V packOpt bs1 bs2 n hPre hFit k rem (some st.rc)
        (initSum + st.initMemNs) (runSum + st.runSafeNs) (some out)

private def runItersWith {α : Type} (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
    (bs1 bs2 : ByteArray) (n iters : Nat)
    (hPre : V.Pre bs1.data.toList bs2.data.toList n)
    (hFit : bs1.size + bs2.size + n < USize.size)
    (k : UInt64 → ByteArray → α) : IO (Except String (RunStats × α)) :=
  runItersAux V packOpt bs1 bs2 n hPre hFit k (max 1 iters) none 0 0 none

private def toBA (xs : List UInt8) : ByteArray :=
  ByteArray.mk xs.toArray

private def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

/-- Extract Kissat's `2 * mv` SAT model bytes zero-copy directly from full linear memory `mem'`
(base `0`, inner 64-byte-aligned workspace at `fiInnerWorkPtrNat len1 len2`). -/
private def extractKissatModelFromMem (len1 len2 : Nat) (mem' : ByteArray) : ByteArray :=
  let workOff := fiInnerWorkPtrNat len1 len2
  if workOff + 2376 > mem'.size then
    ByteArray.empty
  else
    let workPtr := UInt64.ofNat workOff
    let mv := (fiReadU64LEBA mem' (workOff + 2304)).toNat
    let valsPtr := fiReadU64LEBA mem' (workOff + 2368)
    if mv == 0 || valsPtr < workPtr then
      ByteArray.empty
    else
      let valsOff := (valsPtr - workPtr).toNat
      let start := workOff + valsOff
      let stop := start + 2 * mv
      if stop ≤ mem'.size then mem'.extract start stop else ByteArray.empty

/-! ## 3. Built-In Test Vectors & DIMACS Generators -/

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

private def trivUnsatProgBytes : List UInt8 :=
  BVProg.wordsToBytesLE [0x31505642, 1, 0, 1, 0, 0, 0, 0, 25, 1, 0, 0, 0]

private def sat3DimacsStr : String :=
  "p cnf 3 3\n1 2 0\n-1 3 0\n-2 -3 0\n"

/-- Build a standard DIMACS Pigeonhole Principle CNF `PHP(pigeons, holes)` (UNSAT when
`pigeons > holes`). -/
private def mkPhpDimacs (pigeons holes : Nat) : String :=
  let nvars := pigeons * holes
  let atLeastOne : List String :=
    (List.range pigeons).map fun i =>
      let lits := (List.range holes).map fun j => s!"{i * holes + j + 1}"
      String.intercalate " " lits ++ " 0"
  let atMostOne : List String :=
    (List.range holes).flatMap fun j =>
      (List.range pigeons).flatMap fun i1 =>
        (List.range pigeons).filterMap fun i2 =>
          if i1 < i2 then
            some s!"-{i1 * holes + j + 1} -{i2 * holes + j + 1} 0"
          else none
  let cls := atLeastOne ++ atMostOne
  s!"p cnf {nvars} {cls.length}\n" ++ String.intercalate "\n" cls ++ "\n"

/-! ## 4. CLI Parsing (Total / Structural Recursion, Zero `partial`) -/

private def parseNatArg (flag val : String) : Except String Nat :=
  match val.toNat? with
  | some n => .ok n
  | none => .error s!"{flag} expects a non-negative integer, got '{val}'"

private def parseU64Arg (flag val : String) : Except String UInt64 :=
  match val.toNat? with
  | some n => .ok (UInt64.ofNat n)
  | none => .error s!"{flag} expects an unsigned integer, got '{val}'"

private structure CollatzCfg where
  n : UInt64 := 27
  fuel : UInt64 := 200
  iters : Nat := 1

private def parseCollatzArgs : List String → CollatzCfg → Except String CollatzCfg
  | [], cfg => .ok cfg
  | "--n" :: v :: rest, cfg => do
    parseCollatzArgs rest { cfg with n := ← parseU64Arg "--n" v }
  | "--fuel" :: v :: rest, cfg => do
    parseCollatzArgs rest { cfg with fuel := ← parseU64Arg "--fuel" v }
  | "--iters" :: v :: rest, cfg => do
    parseCollatzArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"collatz: unexpected argument '{a}'"

private structure LratCfg where
  cnfPath : Option String := none
  lratPath : Option String := none
  workBytes : Option Nat := none
  iters : Nat := 1

private def parseLratArgs : List String → LratCfg → Except String LratCfg
  | [], cfg => .ok cfg
  | "--cnf" :: v :: rest, cfg => parseLratArgs rest { cfg with cnfPath := some v }
  | "--lrat" :: v :: rest, cfg => parseLratArgs rest { cfg with lratPath := some v }
  | "--work-bytes" :: v :: rest, cfg => do
    parseLratArgs rest { cfg with workBytes := some (← parseNatArg "--work-bytes" v) }
  | "--iters" :: v :: rest, cfg => do
    parseLratArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"lrat: unexpected argument '{a}'"

private structure AriscaCfg where
  aigPath : Option String := none
  artPath : Option String := none
  workBytes : Option Nat := none
  iters : Nat := 1

private def parseAriscaArgs : List String → AriscaCfg → Except String AriscaCfg
  | [], cfg => .ok cfg
  | "--aig" :: v :: rest, cfg => parseAriscaArgs rest { cfg with aigPath := some v }
  | "--art" :: v :: rest, cfg => parseAriscaArgs rest { cfg with artPath := some v }
  | "--work-bytes" :: v :: rest, cfg => do
    parseAriscaArgs rest { cfg with workBytes := some (← parseNatArg "--work-bytes" v) }
  | "--iters" :: v :: rest, cfg => do
    parseAriscaArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"arisca: unexpected argument '{a}'"

private structure BvCfg where
  progPath : Option String := none
  fuel : UInt64 := 1000000
  workBytes : Option Nat := none
  iters : Nat := 1

private def parseBvArgs : List String → BvCfg → Except String BvCfg
  | [], cfg => .ok cfg
  | "--prog" :: v :: rest, cfg => parseBvArgs rest { cfg with progPath := some v }
  | "--fuel" :: v :: rest, cfg => do
    parseBvArgs rest { cfg with fuel := ← parseU64Arg "--fuel" v }
  | "--work-bytes" :: v :: rest, cfg => do
    parseBvArgs rest { cfg with workBytes := some (← parseNatArg "--work-bytes" v) }
  | "--iters" :: v :: rest, cfg => do
    parseBvArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | a :: _, _ => .error s!"bv: unexpected argument '{a}'"

private structure KissatCfg where
  cnfPaths : List String := []
  workBytes : Nat := 4 * 1024 * 1024
  fuel : UInt64 := 1000000000
  iters : Nat := 1
  checkModel : Bool := true

private def parseKissatArgs : List String → KissatCfg → Except String KissatCfg
  | [], cfg => .ok { cfg with cnfPaths := cfg.cnfPaths.reverse }
  | "--cnf" :: v :: rest, cfg =>
    parseKissatArgs rest { cfg with cnfPaths := v :: cfg.cnfPaths }
  | "--work-mib" :: v :: rest, cfg => do
    let mib ← parseNatArg "--work-mib" v
    parseKissatArgs rest { cfg with workBytes := mib * 1024 * 1024 }
  | "--work-bytes" :: v :: rest, cfg => do
    parseKissatArgs rest { cfg with workBytes := ← parseNatArg "--work-bytes" v }
  | "--fuel" :: v :: rest, cfg => do
    parseKissatArgs rest { cfg with fuel := ← parseU64Arg "--fuel" v }
  | "--iters" :: v :: rest, cfg => do
    parseKissatArgs rest { cfg with iters := ← parseNatArg "--iters" v }
  | "--check-model" :: rest, cfg =>
    parseKissatArgs rest { cfg with checkModel := true }
  | "--no-check-model" :: rest, cfg =>
    parseKissatArgs rest { cfg with checkModel := false }
  | a :: rest, cfg =>
    if a.startsWith "-" then .error s!"kissat: unexpected flag '{a}'"
    else parseKissatArgs rest { cfg with cnfPaths := a :: cfg.cnfPaths }

private structure BigNumCfg where
  caseFilter : String := "all"
  itersOverride : Option Nat := none

private def parseBigNumArgs : List String → BigNumCfg → Except String BigNumCfg
  | [], cfg => .ok cfg
  | "--case" :: v :: rest, cfg => parseBigNumArgs rest { cfg with caseFilter := v }
  | "--iters" :: v :: rest, cfg => do
    parseBigNumArgs rest { cfg with itersOverride := some (← parseNatArg "--iters" v) }
  | a :: _, _ => .error s!"bignum: unexpected argument '{a}'"

/-! ## 5. Subcommand Implementations -/

private def runCollatzCmd (doSlotAlloc doFuse doParallel doPack64 : Bool)
    (args : List String) : IO UInt32 := do
  let cfg ← match parseCollatzArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  match ← timedCompile doParallel collatzFiMod with
  | .error e => IO.eprintln s!"ERROR: compile collatzFiMod failed: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := collatzFi_verified6 hc
    prepareVerified6 doSlotAlloc doFuse doParallel doPack64 V0
      (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
      fun slotNs _saIns fuseNs packNs V packOpt hPreEq => do
        let compNs := rawCompNs + slotNs + fuseNs + packNs
        let bs1 := mkFiInput1 cfg.n cfg.fuel ByteArray.empty
        let bs2 := ByteArray.empty
        if hFit : bs1.size + bs2.size + 0 < USize.size then
          match ← runItersWith V packOpt bs1 bs2 0 cfg.iters (hPreEq ▸ trivial) hFit
              (fun _ _ => ()) with
          | .error e => IO.eprintln s!"ERROR: {e}"; return 1
          | .ok (st, _) =>
            let runNs := st.initMemNs + st.runSafeNs
            IO.println (s!"bench=collatz n={cfg.n} fuel={cfg.fuel} iters={cfg.iters} rc={st.rc} " ++
              s!"slot_alloc={doSlotAlloc} fused={doFuse} pack64={doPack64} " ++
              s!"ins={V.P.code.size} compile_ms={fmtMs compNs} slot_ms={fmtMs slotNs} " ++
              s!"fuse_ms={fmtMs fuseNs} pack_ms={fmtMs packNs} " ++
              s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} " ++
              s!"run_ms={fmtMs runNs}")
            return 0
        else
          IO.eprintln "ERROR: collatz buffer exceeds USize.size"
          return 1

private def withPreparedModInl {α : Type}
    (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool) (inlMode : String)
    (M : Module) (tunedPlan : InlPlan)
    (vRaw : ∀ {P : Prog}, FastInterp.compile M = .ok P → Verified6)
    (hPreRaw : ∀ {P : Prog} (hc : FastInterp.compile M = .ok P) a b c, (vRaw hc).Pre a b c)
    (vOptNoInl : ∀ {M' : Module}, M' = fiPrepassNoInl M →
      ∀ {P : Prog}, FastInterp.compile M' = .ok P → Verified6)
    (hPreOptNoInl : ∀ {M' : Module} (hEq : M' = fiPrepassNoInl M)
      {P : Prog} (hc : FastInterp.compile M' = .ok P) a b c, (vOptNoInl hEq hc).Pre a b c)
    (vOptPlan : ∀ (plan : InlPlan) {M' : Module}, M' = fiPrepass plan M →
      ∀ {P : Prog}, FastInterp.compile M' = .ok P → Verified6)
    (hPreOptPlan : ∀ (plan : InlPlan) {M' : Module} (hEq : M' = fiPrepass plan M)
      {P : Prog} (hc : FastInterp.compile M' = .ok P) a b c, (vOptPlan plan hEq hc).Pre a b c)
    (lbl : String) (onErr : String → IO α)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → (V : Verified6) →
      Option { pp : PackedProg // checkPacked V.P pp = true } →
      (∀ a b c, V.Pre a b c) → IO α) : IO α :=
  match inlMode with
  | "def40" =>
    withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 M
      (fiPrepassPolicy (InlinePolicy.const 40)) (fiPrepassPolicyPar (InlinePolicy.const 40))
      (fiPrepassPolicyPar_eq (InlinePolicy.const 40) M)
      vRaw hPreRaw
      (fun hEq => vOptPlan (policyToInlPlan (InlinePolicy.const 40) M) hEq)
      (fun hEq => hPreOptPlan (policyToInlPlan (InlinePolicy.const 40) M) hEq)
      lbl onErr k
  | "b5" =>
    withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 M
      (fiPrepassPolicy InlinePolicy.b5) (fiPrepassPolicyPar InlinePolicy.b5)
      (fiPrepassPolicyPar_eq InlinePolicy.b5 M)
      vRaw hPreRaw
      (fun hEq => vOptPlan (policyToInlPlan InlinePolicy.b5 M) hEq)
      (fun hEq => hPreOptPlan (policyToInlPlan InlinePolicy.b5 M) hEq)
      lbl onErr k
  | "tuned" =>
    withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 M
      (fiPrepass tunedPlan) (fun m => fiPrepassPar tunedPlan m)
      (fiPrepassPar_eq tunedPlan M)
      vRaw hPreRaw
      (fun hEq => vOptPlan tunedPlan hEq)
      (fun hEq => hPreOptPlan tunedPlan hEq)
      lbl onErr k
  | _ =>
    withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 M
      fiPrepassNoInl (fun m => fiPrepassNoInlPar m) (fiPrepassNoInlPar_eq M)
      vRaw hPreRaw vOptNoInl hPreOptNoInl lbl onErr k

private def runLratCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (inlMode : String) (args : List String) : IO UInt32 := do
  let cfg ← match parseLratArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (cnf, prf) ← match cfg.cnfPath, cfg.lratPath with
    | some cp, some lp => pure (← IO.FS.readBinFile cp, ← IO.FS.readBinFile lp)
    | none, none => pure (toBA nvDimacsBytes, toBA nvLratAcceptBytes)
    | _, _ =>
      IO.eprintln "ERROR: lrat requires both --cnf and --lrat (or neither for built-in vector)"
      return 2
  let workBytes := cfg.workBytes.getD (fiLratOutlenPolicy.sizeFor (cnf.size + prf.size))
  withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode lratBytesModule
    lratFiPlan lratBytes_verified6 (by intros; trivial)
    lratBytesOptNoInl_verified6 (by intros; trivial)
    lratBytesOpt_verified6 (by intros; trivial)
    "lratBytesModule" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs _rawIns _saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      if hFit : cnf.size + prf.size + workBytes < USize.size then
        match ← runItersWith V packOpt cnf prf workBytes cfg.iters (hPre _ _ _) hFit
            (fun _ _ => ()) with
        | .error e => IO.eprintln s!"ERROR: {e}"; return 1
        | .ok (st, _) =>
          let runNs := st.initMemNs + st.runSafeNs
          IO.println (s!"bench=lrat cnf_bytes={cnf.size} prf_bytes={prf.size} " ++
            s!"work_bytes={workBytes} iters={cfg.iters} rc={st.rc} " ++
            s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
            s!"pack64={doPack64} ins={V.P.code.size} " ++
            s!"compile_ms={fmtMs compNs} opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} " ++
            s!"fuse_ms={fmtMs fuseNs} pack_ms={fmtMs packNs} " ++
            s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} " ++
            s!"run_ms={fmtMs runNs}")
          return 0
      else
        IO.eprintln "ERROR: lrat buffer exceeds USize.size"
        return 1

private def runAriscaCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (inlMode : String) (args : List String) : IO UInt32 := do
  let cfg ← match parseAriscaArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (aig, art) ← match cfg.aigPath, cfg.artPath with
    | some ap, some rp => pure (← IO.FS.readBinFile ap, ← IO.FS.readBinFile rp)
    | none, none => pure (toBA mul2AigBytes, toBA mul2ArtBytes)
    | _, _ =>
      IO.eprintln "ERROR: arisca requires both --aig and --art (or neither for built-in 2x2 mul)"
      return 2
  let bs1 := ariscaFiInput1 aig
  let workBytes := cfg.workBytes.getD (fiAriscaOutlenPolicy.sizeFor (aig.size + art.size))
  withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode ariscaFiMod
    ariscaFiPlan ariscaFi_verified6 (by intros; trivial)
    ariscaFiOptNoInl_verified6 (by intros; trivial)
    ariscaFiOpt_verified6 (by intros; trivial)
    "ariscaFiMod" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs _rawIns _saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      if hFit : bs1.size + art.size + workBytes < USize.size then
        match ← runItersWith V packOpt bs1 art workBytes cfg.iters (hPre _ _ _) hFit
            (fun _ _ => ()) with
        | .error e => IO.eprintln s!"ERROR: {e}"; return 1
        | .ok (st, _) =>
          let runNs := st.initMemNs + st.runSafeNs
          IO.println (s!"bench=arisca aig_bytes={aig.size} art_bytes={art.size} " ++
            s!"work_bytes={workBytes} iters={cfg.iters} rc={st.rc} " ++
            s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
            s!"pack64={doPack64} ins={V.P.code.size} " ++
            s!"compile_ms={fmtMs compNs} opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} " ++
            s!"fuse_ms={fmtMs fuseNs} pack_ms={fmtMs packNs} " ++
            s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} " ++
            s!"run_ms={fmtMs runNs}")
          return 0
      else
        IO.eprintln "ERROR: arisca buffer exceeds USize.size"
        return 1

private def runBvCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (inlMode : String) (args : List String) : IO UInt32 := do
  let cfg ← match parseBvArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  let (prog, defWork) ← match cfg.progPath with
    | some pp =>
      let bs ← IO.FS.readBinFile pp
      pure (bs, fiBitblastOutlenPolicy.sizeFor bs.size)
    | none => pure (toBA trivUnsatProgBytes, 4096)
  let workBytes := cfg.workBytes.getD defWork
  let bs1 := bvFiInput1 cfg.fuel prog
  let bs2 := ByteArray.empty
  withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode bvFiConcreteMod
    bvFiPlan bvFi_verified6 (by intros; trivial)
    bvFiOptNoInl_verified6 (by intros; trivial)
    bvFiOpt_verified6 (by intros; trivial)
    "bvFiMod" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs _rawIns _saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      if hFit : bs1.size + bs2.size + workBytes < USize.size then
        match ← runItersWith V packOpt bs1 bs2 workBytes cfg.iters (hPre _ _ _) hFit
            (fun _ _ => ()) with
        | .error e => IO.eprintln s!"ERROR: {e}"; return 1
        | .ok (st, _) =>
          let runNs := st.initMemNs + st.runSafeNs
          IO.println (s!"bench=bv prog_bytes={prog.size} fuel={cfg.fuel} " ++
            s!"work_bytes={workBytes} iters={cfg.iters} rc={st.rc} " ++
            s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
            s!"pack64={doPack64} ins={V.P.code.size} " ++
            s!"compile_ms={fmtMs compNs} opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} " ++
            s!"fuse_ms={fmtMs fuseNs} pack_ms={fmtMs packNs} " ++
            s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} " ++
            s!"run_ms={fmtMs runNs}")
          return 0
      else
        IO.eprintln "ERROR: bv buffer exceeds USize.size"
        return 1

private def withPreparedKissat {α : Type}
    (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (onErr : String → IO α)
    (k : Nat → Nat → Nat → Nat → Nat → Nat → Nat → (V : Verified6) →
      Option { pp : PackedProg // checkPacked V.P pp = true } →
      (∀ a b c, V.Pre a b c) → IO α) : IO α :=
  withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 kissatFiMod
    (fiPrepass kissatFiPlan) (fun m => fiPrepassPar kissatFiPlan m)
    (fiPrepassPar_eq kissatFiPlan kissatFiMod)
    kissatFiDual_full_verified6 (by intros; trivial)
    kissatFiOptDual_verified6_of (by intros; trivial)
    "kissatFiMod" onErr k

private def runKissatOne (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
    (hPre : ∀ a b c, V.Pre a b c)
    (doPrepass doSlotAlloc doFuse doPack64 : Bool)
    (optNs compNs slotNs fuseNs packNs : Nat)
    (cfg : KissatCfg) (path : String) : IO UInt32 := do
  let cnf ← IO.FS.readBinFile path
  let bs1 := kissatFiInput1 cfg.fuel cnf
  let bs2 := ByteArray.empty
  if hFit : bs1.size + bs2.size + cfg.workBytes < USize.size then
    let res ← runItersWith V packOpt bs1 bs2 cfg.workBytes cfg.iters (hPre _ _ _) hFit
      fun rc mem' =>
        if rc == 10 && cfg.checkModel then
          let model := extractKissatModelFromMem bs1.size bs2.size mem'
          some (kissatFiRecheckModelBA cnf model)
        else
          none
    match res with
    | .error e => IO.eprintln s!"ERROR ({path}): {e}"; return 1
    | .ok (st, modelChk) =>
      let runNs := st.initMemNs + st.runSafeNs
      let modelStr := match modelChk with
        | some true => "ok"
        | some false => "FAIL"
        | none => "na"
      IO.println (s!"bench=kissat file={path} cnf_bytes={cnf.size} work_bytes={cfg.workBytes} " ++
        s!"fuel={cfg.fuel} iters={cfg.iters} rc={st.rc} model={modelStr} " ++
        s!"prepass={doPrepass} slot_alloc={doSlotAlloc} fused={doFuse} pack64={doPack64} " ++
        s!"ins={V.P.code.size} compile_ms={fmtMs compNs} opt_ms={fmtMs optNs} " ++
        s!"slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} pack_ms={fmtMs packNs} " ++
        s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} run_ms={fmtMs runNs}")
      if modelChk == some false then
        IO.eprintln s!"ERROR ({path}): SAT model re-check failed!"
        return 1
      return 0
  else
    IO.eprintln s!"ERROR ({path}): kissat buffer exceeds USize.size"
    return 1

private def runKissatFiles (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
    (hPre : ∀ a b c, V.Pre a b c)
    (doPrepass doSlotAlloc doFuse doPack64 : Bool)
    (optNs compNs slotNs fuseNs packNs : Nat) (cfg : KissatCfg) :
    List String → IO UInt32
  | [] => pure 0
  | p :: rest => do
    let rc ← runKissatOne V packOpt hPre doPrepass doSlotAlloc doFuse doPack64
      optNs compNs slotNs fuseNs packNs cfg p
    if rc != 0 then pure rc
    else
      runKissatFiles V packOpt hPre doPrepass doSlotAlloc doFuse doPack64
        optNs compNs slotNs fuseNs packNs cfg rest

private def runKissatCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (args : List String) : IO UInt32 := do
  let cfg ← match parseKissatArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  if cfg.cnfPaths.isEmpty then
    IO.eprintln "ERROR: kissat requires at least one DIMACS .cnf file"
    return 2
  withPreparedKissat doPrepass doSlotAlloc doFuse doParallel doPack64
    (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs _rawIns _saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      runKissatFiles V packOpt hPre doPrepass doSlotAlloc doFuse doPack64
        optNs compNs slotNs fuseNs packNs cfg cfg.cnfPaths

/-! ## 5b. `LcnfC0BigNum` Benchmark & Oracle Helpers (`bignum`) -/

private def mkDetLimbs (n : Nat) (seed0 mulC : UInt64) : List UInt64 :=
  (List.range n).map fun i => seed0 ^^^ (UInt64.ofNat i * mulC)

private def encodeU64LimbsBA (xs : List UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (8 * xs.length)
  for v in xs do
    for j in [:8] do
      out := out.push (UInt8.ofNat ((v >>> UInt64.ofNat (8 * j)).toNat % 256))
  return out

private def limbsToNat : List UInt64 → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ 64 * limbsToNat xs

private def natToU64Limbs : Nat → Nat → List UInt64
  | 0, _ => []
  | k + 1, v => UInt64.ofNat v :: natToU64Limbs k (v >>> 64)

private def xorLimbsChecksum (xs : List UInt64) : UInt64 :=
  xs.foldl (fun acc x => acc ^^^ x) 0

private def fmtHexU64 (x : UInt64) : String :=
  let ds := Nat.toDigits 16 x.toNat
  "0x" ++ String.ofList (List.replicate (16 - ds.length) '0' ++ ds)

private def readOutLimbs (len1 len2 count : Nat) (mem' : ByteArray) : Option (List UInt64) :=
  let wOff := fiAlign64Nat (len1 + len2)
  if wOff + 8 * count > mem'.size then none
  else some ((List.range count).map fun i => fiReadU64LEBA mem' (wOff + 8 * i))

private def runBigNumCase (V : Verified6)
    (packOpt : Option { pp : PackedProg // checkPacked V.P pp = true })
    (hPre : ∀ a b c, V.Pre a b c)
    (doPrepass doSlotAlloc doFuse doPack64 : Bool)
    (rawIns saIns optNs compNs slotNs fuseNs packNs : Nat)
    (name : String) (op : UInt64) (aLimbs bLimbs : List UInt64) (iters : Nat) : IO UInt32 := do
  let aVal := limbsToNat aLimbs
  let bVal := limbsToNat bLimbs
  let na := aLimbs.length
  let nb := bLimbs.length
  let (expRc, expLimbs) :=
    if op == 0 then
      let prod := aVal * bVal
      let tn := limbLenNat prod
      (UInt64.ofNat tn, natToU64Limbs tn prod)
    else if op == 1 then
      let sum := aVal + bVal
      let tn := limbLenNat sum
      (UInt64.ofNat tn, natToU64Limbs tn sum)
    else
      (1, natToU64Limbs na (aVal / bVal) ++ natToU64Limbs nb (aVal % bVal))
  let bs1 := mkFiInput1 op 0 (encodeU64LimbsBA aLimbs)
  let bs2 := encodeU64LimbsBA bLimbs
  let workBytes := 64 + 8 * (na + nb + 2)
  if hFit : bs1.size + bs2.size + workBytes < USize.size then
    let res ← runItersWith V packOpt bs1 bs2 workBytes iters (hPre _ _ _) hFit fun rc mem' =>
      let got? := readOutLimbs bs1.size bs2.size expLimbs.length mem'
      (rc == expRc && got? == some expLimbs, got?)
    match res with
    | .error e => IO.eprintln s!"ERROR ({name}): {e}"; return 1
    | .ok (st, (verified, got?)) =>
      let chk := xorLimbsChecksum expLimbs
      let gotChk := (got?.getD []).foldl (fun acc x => acc ^^^ x) 0
      let runNs := st.initMemNs + st.runSafeNs
      let statusStr := if verified then "ok" else "FAIL"
      let nKernels := (bignumFiOpt_limbKernels V.P).size
      IO.println (s!"bench=bignum case={name} na={na} nb={nb} iters={iters} " ++
        s!"rc={st.rc} exp_rc={expRc} chk={fmtHexU64 chk} got_chk={fmtHexU64 gotChk} " ++
        s!"status={statusStr} prepass={doPrepass} slot_alloc={doSlotAlloc} fused={doFuse} " ++
        s!"pack64={doPack64} limb_kernels={nKernels} ins={rawIns}->{saIns}->{V.P.code.size} " ++
        s!"compile_ms={fmtMs compNs} opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} " ++
        s!"fuse_ms={fmtMs fuseNs} pack_ms={fmtMs packNs} " ++
        s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs} " ++
        s!"run_ms={fmtMs runNs}")
      if !verified then
        IO.eprintln (s!"ERROR ({name}): mismatch " ++
          s!"(got rc={st.rc}, chk={fmtHexU64 gotChk})")
        return 1
      return 0
  else
    IO.eprintln s!"ERROR ({name}): bignum buffer exceeds USize.size"
    return 1

private def runBigNumCmd (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (args : List String) : IO UInt32 := do
  let cfg ← match parseBigNumArgs args {} with
    | .ok c => pure c
    | .error e => IO.eprintln s!"ERROR: {e}"; return 2
  withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 bignumFiMod
    (fiPrepass bignumFiPlan) (fun m => fiPrepassPar bignumFiPlan m)
    (fiPrepassPar_eq bignumFiPlan bignumFiMod)
    bignumFi_verified6 (by intros; trivial)
    bignumFiOpt_verified6_of (by intros; trivial)
    "bignumFiMod" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs rawIns saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      let allCases : List (String × UInt64 × List UInt64 × List UInt64 × Nat) :=
        [ ("bn_mul_16", 0,
            mkDetLimbs 16 0x123456789abcdef0 0x9e3779b97f4a7c15,
            mkDetLimbs 16 0xfedcba9876543210 0xbf58476d1ce4e5b9,
            cfg.itersOverride.getD 1000)
        , ("bn_mul_64", 0,
            mkDetLimbs 64 0x123456789abcdef0 0x9e3779b97f4a7c15,
            mkDetLimbs 64 0xfedcba9876543210 0xbf58476d1ce4e5b9,
            cfg.itersOverride.getD 100)
        , ("bn_add_64", 1,
            mkDetLimbs 64 0x123456789abcdef0 0x9e3779b97f4a7c15,
            mkDetLimbs 64 0xfedcba9876543210 0xbf58476d1ce4e5b9,
            cfg.itersOverride.getD 2000)
        , ("bn_divmod_64_32", 2,
            mkDetLimbs 64 0x123456789abcdef0 0x9e3779b97f4a7c15,
            mkDetLimbs 32 0xfedcba9876543210 0xbf58476d1ce4e5b9,
            cfg.itersOverride.getD 100) ]
      let selected :=
        if cfg.caseFilter == "all" then allCases
        else allCases.filter (fun (nm, _, _, _, _) => nm == cfg.caseFilter)
      if selected.isEmpty then
        IO.eprintln (s!"ERROR: unknown --case '{cfg.caseFilter}' " ++
          "(expected all|bn_mul_16|bn_mul_64|bn_add_64|bn_divmod_64_32)")
        return 2
      for (nm, op, aLimbs, bLimbs, iters) in selected do
        let rc ← runBigNumCase V packOpt hPre doPrepass doSlotAlloc doFuse doPack64
          rawIns saIns optNs compNs slotNs fuseNs packNs nm op aLimbs bLimbs iters
        if rc != 0 then return rc
      return 0

/-! ## 6. End-to-End Verified `self-test` Subcommand -/

private def checkEq (label : String) (got exp : UInt64) : IO Bool := do
  if got == exp then
    pure true
  else
    IO.eprintln s!"FAIL [{label}]: expected rc={exp}, got rc={got}"
    pure false

private def runSelfTest (doPrepass doSlotAlloc doFuse doParallel doPack64 : Bool)
    (inlMode : String := "tuned") : IO UInt32 := do
  let mut ok := true
  -- 1. Collatz (`Verified6.ofSpec` + optional `slotAlloc` + `fuse` + `pack64` + `runFastInterpRc`).
  let rc1 ← match ← timedCompile doParallel collatzFiMod with
  | .error e => IO.eprintln s!"FAIL [collatz compile]: {e}"; return 1
  | .ok (rawCompNs, ⟨_, hc⟩) =>
    let V0 := collatzFi_verified6 hc
    prepareVerified6 doSlotAlloc doFuse doParallel doPack64 V0
      (fun e => do IO.eprintln s!"FAIL [collatz pack]: {e}"; return false)
      fun slotNs saIns fuseNs packNs V packOpt hPreEq => do
        let mut ok1 := ok
        let compNs := rawCompNs + slotNs + fuseNs + packNs
        let cases : List (String × UInt64 × UInt64 × UInt64) :=
          [ ("collatz(6,8)", 6, 8, 1)
          , ("collatz(27,200)", 27, 200, 1)
          , ("collatz(27,50)", 27, 50, 0)
          , ("collatz(837799,1000)", 837799, 1000, 1) ]
        for (lbl, n, fuel, exp) in cases do
          let bs1 := mkFiInput1 n fuel ByteArray.empty
          if hFit : bs1.size + ByteArray.empty.size + 0 < USize.size then
            let rcDirect := runFastInterpRc V bs1 ByteArray.empty 0 (hPreEq ▸ trivial) hFit
            let rcPacked := runFastInterpPackedRc V
              (match packOpt with | some ⟨pp, _⟩ => pp | none => V.pack64)
              bs1 ByteArray.empty 0 (hPreEq ▸ trivial) hFit
            let (st, _) ← runSplitWith V packOpt bs1 ByteArray.empty 0 (hPreEq ▸ trivial) hFit
              (fun _ _ => ())
            ok1 := ok1 && (← checkEq s!"{lbl} direct" rcDirect exp)
            ok1 := ok1 && (← checkEq s!"{lbl} packed" rcPacked exp)
            ok1 := ok1 && (← checkEq s!"{lbl} split" st.rc exp)
            IO.println (s!"self-test {lbl}: rc={st.rc} (expected {exp}) " ++
              s!"slot_alloc={doSlotAlloc} fused={doFuse} pack64={doPack64} " ++
              s!"ins={V0.P.code.size}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
              s!"slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} pack_ms={fmtMs packNs} " ++
              s!"initMem_ms={fmtMs st.initMemNs} runSafe_ms={fmtMs st.runSafeNs}")
          else
            IO.eprintln s!"FAIL [{lbl}]: fit"; ok1 := false
        pure ok1
  ok := ok && rc1

  -- 2. LRAT (`lratBytes_verified6` + optional `fiPrepass` + `slotAlloc` + `fuse` + `pack64`).
  let rc2 ← withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode
    lratBytesModule lratFiPlan lratBytes_verified6 (by intros; trivial)
    lratBytesOptNoInl_verified6 (by intros; trivial)
    lratBytesOpt_verified6 (by intros; trivial)
    "lratBytesModule" (fun e => do IO.eprintln s!"FAIL [lrat compile]: {e}"; return false)
    fun optNs rawCompNs slotNs fuseNs packNs rawIns saIns V packOpt hPre => do
      let mut ok2 := ok
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      let cnf := toBA nvDimacsBytes
      let prfOk := toBA nvLratAcceptBytes
      let prfBad := toBA nvLratRejectBytes
      if hOk : cnf.size + prfOk.size + 512 < USize.size then
        let withOk := runFastInterpWith V cnf prfOk 512 (hPre _ _ _) hOk
          fun rc mem' => rc == 1 && mem'.size == cnf.size + prfOk.size + 512
        let (stOk, _) ← runSplitWith V packOpt cnf prfOk 512 (hPre _ _ _) hOk (fun _ _ => ())
        if !withOk then IO.eprintln "FAIL [lrat accept runFastInterpWith]"; ok2 := false
        ok2 := ok2 && (← checkEq "lrat(accept)" stOk.rc 1)
        IO.println (s!"self-test lrat(accept): rc={stOk.rc} (expected 1) " ++
          s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
          s!"pack64={doPack64} ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
          s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs stOk.initMemNs} " ++
          s!"runSafe_ms={fmtMs stOk.runSafeNs}")
      else
        IO.eprintln "FAIL [lrat accept]: fit"; ok2 := false
      if hBad : cnf.size + prfBad.size + 512 < USize.size then
        let rcBad := runFastInterpPackedRc V
          (match packOpt with | some ⟨pp, _⟩ => pp | none => V.pack64)
          cnf prfBad 512 (hPre _ _ _) hBad
        ok2 := ok2 && (← checkEq "lrat(reject)" rcBad 0)
        IO.println s!"self-test lrat(reject): rc={rcBad} (expected 0)"
      else
        IO.eprintln "FAIL [lrat reject]: fit"; ok2 := false
      pure ok2
  ok := ok && rc2

  -- 3. Arisca (`ariscaFi_verified6` + optional `fiPrepass` + `slotAlloc` + `fuse` + `pack64`).
  let rc3 ← withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode
    ariscaFiMod ariscaFiPlan ariscaFi_verified6 (by intros; trivial)
    ariscaFiOptNoInl_verified6 (by intros; trivial)
    ariscaFiOpt_verified6 (by intros; trivial)
    "ariscaFiMod" (fun e => do IO.eprintln s!"FAIL [arisca compile]: {e}"; return false)
    fun optNs rawCompNs slotNs fuseNs packNs rawIns saIns V packOpt hPre => do
      let mut ok3 := ok
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      let bs1 := ariscaFiInput1 (toBA mul2AigBytes)
      let bs2 := toBA mul2ArtBytes
      if hFit : bs1.size + bs2.size + 16384 < USize.size then
        let rcDirect := runFastInterpRc V bs1 bs2 16384 (hPre _ _ _) hFit
        let (st, _) ← runSplitWith V packOpt bs1 bs2 16384 (hPre _ _ _) hFit (fun _ _ => ())
        ok3 := ok3 && (← checkEq "arisca(mul2) direct" rcDirect 20)
        ok3 := ok3 && (← checkEq "arisca(mul2) split" st.rc 20)
        IO.println (s!"self-test arisca(mul2): rc={st.rc} (expected 20) " ++
          s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
          s!"pack64={doPack64} ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
          s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
          s!"runSafe_ms={fmtMs st.runSafeNs}")
      else
        IO.eprintln "FAIL [arisca mul2]: fit"; ok3 := false
      pure ok3
  ok := ok && rc3

  -- 4. Bitblast (`519`-fn `bvFi_verified6` + optional `fiPrepass` + `slotAlloc` + `fuse`).
  let rc4 ← withPreparedModInl doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode
    bvFiConcreteMod bvFiPlan bvFi_verified6 (by intros; trivial)
    bvFiOptNoInl_verified6 (by intros; trivial)
    bvFiOpt_verified6 (by intros; trivial)
    "bvFiMod" (fun e => do IO.eprintln s!"FAIL [bv compile]: {e}"; return false)
    fun optNs rawCompNs slotNs fuseNs packNs rawIns saIns V packOpt hPre => do
      let mut ok4 := ok
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      let bs1 := bvFiInput1 16 (toBA trivUnsatProgBytes)
      if hFit : bs1.size + ByteArray.empty.size + 4096 < USize.size then
        let rcDirect := runFastInterpRc V bs1 ByteArray.empty 4096 (hPre _ _ _) hFit
        let (st, _) ← runSplitWith V packOpt bs1 ByteArray.empty 4096 (hPre _ _ _) hFit
          (fun _ _ => ())
        ok4 := ok4 && (← checkEq "bv(BCONST false) direct" rcDirect 20)
        ok4 := ok4 && (← checkEq "bv(BCONST false) split" st.rc 20)
        IO.println (s!"self-test bv(BCONST false): rc={st.rc} (expected 20) " ++
          s!"prepass={doPrepass} inl={inlMode} slot_alloc={doSlotAlloc} fused={doFuse} " ++
          s!"pack64={doPack64} ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
          s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
          s!"runSafe_ms={fmtMs st.runSafeNs}")
      else
        IO.eprintln "FAIL [bv BCONST false]: fit"; ok4 := false
      pure ok4
  ok := ok && rc4

  -- 5. Kissat (`455`-fn `kissatFiMod` + optional `fiPrepass` + `slotAlloc` + `fuse` + `pack64`).
  let kissatRc ← withPreparedKissat doPrepass doSlotAlloc doFuse doParallel doPack64
    (fun e => do IO.eprintln s!"FAIL [kissat compile]: {e}"; return 1)
    fun optNs rawCompNs slotNs fuseNs packNs rawIns saIns V packOpt hPre => do
      let mut ok := ok
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      let workLen := 1 * 1024 * 1024
      let fuel : UInt64 := 100000000
      let satCnf := sat3DimacsStr.toUTF8
      let satBs1 := kissatFiInput1 fuel satCnf
      if hSat : satBs1.size + ByteArray.empty.size + workLen < USize.size then
        let (st, modelOk) ← runSplitWith V packOpt satBs1 ByteArray.empty workLen (hPre _ _ _)
          hSat fun rc mem' =>
            rc == 10 && kissatFiRecheckModelBA satCnf (extractKissatModelFromMem satBs1.size 0 mem')
        ok := ok && (← checkEq "kissat(sat3)" st.rc 10)
        if !modelOk then
          IO.eprintln "FAIL [kissat(sat3)]: model re-check returned false"; ok := false
        IO.println (s!"self-test kissat(sat3): rc={st.rc} model_ok={modelOk} (expected 10) " ++
          s!"prepass={doPrepass} slot_alloc={doSlotAlloc} fused={doFuse} pack64={doPack64} " ++
          s!"ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
          s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
          s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
          s!"runSafe_ms={fmtMs st.runSafeNs}")
      else
        IO.eprintln "FAIL [kissat(sat3)]: fit"; ok := false
      for (lbl, cnfStr) in [("php(3,2)", mkPhpDimacs 3 2), ("php(4,3)", mkPhpDimacs 4 3)] do
        let cnf := cnfStr.toUTF8
        let bs1 := kissatFiInput1 fuel cnf
        if hFit : bs1.size + ByteArray.empty.size + workLen < USize.size then
          let (st, _) ← runSplitWith V packOpt bs1 ByteArray.empty workLen (hPre _ _ _) hFit
            (fun _ _ => ())
          ok := ok && (← checkEq s!"kissat({lbl})" st.rc 20)
          IO.println (s!"self-test kissat({lbl}): rc={st.rc} (expected 20) " ++
            s!"prepass={doPrepass} slot_alloc={doSlotAlloc} fused={doFuse} pack64={doPack64} " ++
            s!"ins={rawIns}->{saIns}->{V.P.code.size} compile_ms={fmtMs compNs} " ++
            s!"opt_ms={fmtMs optNs} slot_ms={fmtMs slotNs} fuse_ms={fmtMs fuseNs} " ++
            s!"pack_ms={fmtMs packNs} initMem_ms={fmtMs st.initMemNs} " ++
            s!"runSafe_ms={fmtMs st.runSafeNs}")
        else
          IO.eprintln s!"FAIL [kissat({lbl})]: fit"; ok := false
      if ok then return 0 else return 1

  -- 6. BigNum (`81`-fn `bignumFiMod` + optional `fiPrepass bignumFiPlan` + `slotAlloc` + `fuse`).
  let bnRc ← withPreparedMod doPrepass doSlotAlloc doFuse doParallel doPack64 bignumFiMod
    (fiPrepass bignumFiPlan) (fun m => fiPrepassPar bignumFiPlan m)
    (fiPrepassPar_eq bignumFiPlan bignumFiMod)
    bignumFi_verified6 (by intros; trivial)
    bignumFiOpt_verified6_of (by intros; trivial)
    "bignumFiMod" (fun e => do IO.eprintln s!"FAIL [bignum compile]: {e}"; pure (1 : UInt32))
    fun optNs rawCompNs slotNs fuseNs packNs rawIns saIns V packOpt hPre => do
      let compNs := optNs + rawCompNs + slotNs + fuseNs + packNs
      let a4 := mkDetLimbs 4 0x123456789abcdef0 0x9e3779b97f4a7c15
      let b4 := mkDetLimbs 4 0xfedcba9876543210 0xbf58476d1ce4e5b9
      let b2 := mkDetLimbs 2 0xfedcba9876543210 0xbf58476d1ce4e5b9
      let kernels := bignumFiOpt_limbKernels V.P
      let r1 ← runBigNumCase V packOpt hPre doPrepass doSlotAlloc doFuse doPack64 rawIns saIns
        optNs compNs slotNs fuseNs packNs "self_mul4" 0 a4 b4 1
      let r2 ← runBigNumCase V packOpt hPre doPrepass doSlotAlloc doFuse doPack64 rawIns saIns
        optNs compNs slotNs fuseNs packNs "self_add4" 1 a4 b4 1
      let r3 ← runBigNumCase V packOpt hPre doPrepass doSlotAlloc doFuse doPack64 rawIns saIns
        optNs compNs slotNs fuseNs packNs "self_divmod4_2" 2 a4 b2 1
      let rK ←
        if kernels.size == 5 then pure (0 : UInt32)
        else do
          IO.eprintln s!"FAIL [bignum limb_kernels]: expected 5, got {kernels.size}"
          pure (1 : UInt32)
      if r1 == 0 && r2 == 0 && r3 == 0 && rK == 0 then pure (0 : UInt32) else pure (1 : UInt32)

  if ok && kissatRc == 0 && bnRc == 0 then
    IO.println (s!"self-test (prepass={doPrepass} slot_alloc={doSlotAlloc} " ++
      s!"fused={doFuse} parallel={doParallel} pack64={doPack64}): ALL PASSED")
    return 0
  else
    IO.eprintln (s!"self-test (prepass={doPrepass} slot_alloc={doSlotAlloc} " ++
      s!"fused={doFuse} parallel={doParallel} pack64={doPack64}): FAILED")
    return 1

private def runProfileCmd (doPrepass doSlotAlloc doFuse doParallel : Bool)
    (inlMode : String) (args : List String) : IO UInt32 := do
  match args with
  | "lrat" :: rest =>
    let cfg ← match parseLratArgs rest {} with
      | .ok c => pure c
      | .error e => IO.eprintln s!"ERROR: {e}"; return 2
    let (cnf, prf) ← match cfg.cnfPath, cfg.lratPath with
      | some cp, some lp => pure (← IO.FS.readBinFile cp, ← IO.FS.readBinFile lp)
      | none, none => pure (toBA nvDimacsBytes, toBA nvLratAcceptBytes)
      | _, _ => IO.eprintln "ERROR: lrat requires both --cnf and --lrat"; return 2
    let workBytes := cfg.workBytes.getD (fiLratOutlenPolicy.sizeFor (cnf.size + prf.size))
    withPreparedModInl doPrepass doSlotAlloc doFuse doParallel false inlMode lratBytesModule
      lratFiPlan lratBytes_verified6 (by intros; trivial)
      lratBytesOptNoInl_verified6 (by intros; trivial)
      lratBytesOpt_verified6 (by intros; trivial)
      "lratBytesModule" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
      fun optNs rawCompNs slotNs fuseNs _packNs _rawIns _saIns V _packOpt hPre => do
        if hFit : cnf.size + prf.size + workBytes < USize.size then
          reportProfile s!"lrat(inl={inlMode})" doPrepass doSlotAlloc doFuse
            optNs rawCompNs slotNs fuseNs lratBytesModule V cnf prf workBytes (hPre _ _ _) hFit
        else
          IO.eprintln "ERROR: lrat buffer exceeds USize.size"; return 1
  | "arisca" :: rest =>
    let cfg ← match parseAriscaArgs rest {} with
      | .ok c => pure c
      | .error e => IO.eprintln s!"ERROR: {e}"; return 2
    let (aig, art) ← match cfg.aigPath, cfg.artPath with
      | some ap, some rp => pure (← IO.FS.readBinFile ap, ← IO.FS.readBinFile rp)
      | none, none => pure (toBA mul2AigBytes, toBA mul2ArtBytes)
      | _, _ => IO.eprintln "ERROR: arisca requires both --aig and --art"; return 2
    let bs1 := ariscaFiInput1 aig
    let workBytes := cfg.workBytes.getD (fiAriscaOutlenPolicy.sizeFor (aig.size + art.size))
    withPreparedModInl doPrepass doSlotAlloc doFuse doParallel false inlMode ariscaFiMod
      ariscaFiPlan ariscaFi_verified6 (by intros; trivial)
      ariscaFiOptNoInl_verified6 (by intros; trivial)
      ariscaFiOpt_verified6 (by intros; trivial)
      "ariscaFiMod" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
      fun optNs rawCompNs slotNs fuseNs _packNs _rawIns _saIns V _packOpt hPre => do
        if hFit : bs1.size + art.size + workBytes < USize.size then
          reportProfile s!"arisca(inl={inlMode})" doPrepass doSlotAlloc doFuse
            optNs rawCompNs slotNs fuseNs ariscaFiMod V bs1 art workBytes (hPre _ _ _) hFit
        else
          IO.eprintln "ERROR: arisca buffer exceeds USize.size"; return 1
  | "bv" :: rest =>
    let cfg ← match parseBvArgs rest {} with
      | .ok c => pure c
      | .error e => IO.eprintln s!"ERROR: {e}"; return 2
    let (prog, defWork) ← match cfg.progPath with
      | some pp =>
        let bs ← IO.FS.readBinFile pp
        pure (bs, fiBitblastOutlenPolicy.sizeFor bs.size)
      | none => pure (toBA trivUnsatProgBytes, 4096)
    let workBytes := cfg.workBytes.getD defWork
    let bs1 := bvFiInput1 cfg.fuel prog
    let bs2 := ByteArray.empty
    withPreparedModInl doPrepass doSlotAlloc doFuse doParallel false inlMode bvFiConcreteMod
      bvFiPlan bvFi_verified6 (by intros; trivial)
      bvFiOptNoInl_verified6 (by intros; trivial)
      bvFiOpt_verified6 (by intros; trivial)
      "bvFiMod" (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
      fun optNs rawCompNs slotNs fuseNs _packNs _rawIns _saIns V _packOpt hPre => do
        if hFit : bs1.size + bs2.size + workBytes < USize.size then
          reportProfile s!"bv(inl={inlMode})" doPrepass doSlotAlloc doFuse
            optNs rawCompNs slotNs fuseNs bvFiConcreteMod V bs1 bs2 workBytes (hPre _ _ _) hFit
        else
          IO.eprintln "ERROR: bv buffer exceeds USize.size"; return 1
  | "kissat" :: rest =>
    let cfg ← match parseKissatArgs rest {} with
      | .ok c => pure c
      | .error e => IO.eprintln s!"ERROR: {e}"; return 2
    let path ← match cfg.cnfPaths with
      | p :: _ => pure p
      | [] => IO.eprintln "ERROR: profile kissat requires a .cnf path"; return 2
    let cnf ← IO.FS.readBinFile path
    let bs1 := kissatFiInput1 cfg.fuel cnf
    let bs2 := ByteArray.empty
    withPreparedKissat doPrepass doSlotAlloc doFuse doParallel false
      (fun e => do IO.eprintln s!"ERROR: {e}"; return 1)
      fun optNs rawCompNs slotNs fuseNs _packNs _rawIns _saIns V _packOpt hPre => do
        if hFit : bs1.size + bs2.size + cfg.workBytes < USize.size then
          reportProfile s!"kissat:{path}" doPrepass doSlotAlloc doFuse
            optNs rawCompNs slotNs fuseNs kissatFiMod V bs1 bs2 cfg.workBytes (hPre _ _ _) hFit
        else
          IO.eprintln "ERROR: kissat buffer exceeds USize.size"; return 1
  | other :: _ =>
    IO.eprintln s!"ERROR: profile: unknown target '{other}' (expected lrat|arisca|bv|kissat)"
    return 2
  | [] =>
    IO.eprintln "ERROR: profile requires a target (lrat|arisca|bv|kissat)"
    return 2

private def usageText : String :=
  "usage: fastinterp_bench [--no-prepass | --prepass] " ++
  "[--inl-tuned | --inl-def40 | --inl-b5 | --inl-none]\n" ++
  "       [--no-slot-alloc | --slot-alloc] [--no-fuse | --fuse] " ++
  "[--parallel | --serial] [--no-pack64 | --pack64] <subcommand>\n" ++
  "  self-test [--no-prepass] [--no-slot-alloc] [--no-fuse] [--serial] [--no-pack64]\n" ++
  "  collatz   [--no-slot-alloc] [--no-fuse] [--serial] [--no-pack64] [--n <N>] " ++
  "[--fuel <F>] [--iters <K>]\n" ++
  "  lrat      [--no-prepass] [--no-slot-alloc] [--no-fuse] [--serial] [--no-pack64] " ++
  "[--cnf <f> --lrat <f>] [--work-bytes <B>] [--iters <K>]\n" ++
  "  arisca    [--no-prepass] [--no-slot-alloc] [--no-fuse] [--serial] [--no-pack64] " ++
  "[--aig <f> --art <f>] [--work-bytes <B>] [--iters <K>]\n" ++
  "  bv        [--no-prepass] [--no-slot-alloc] [--no-fuse] [--serial] [--no-pack64] " ++
  "[--prog <f>] [--fuel <F>] [--work-bytes <B>] [--iters <K>]\n" ++
  "  bignum    [--no-prepass] [--no-slot-alloc] [--no-fuse] [--serial] [--no-pack64] " ++
  "[--case <name>] [--iters <K>]\n" ++
  "  kissat    [--no-prepass] [--no-slot-alloc] [--no-fuse] [--serial] [--no-pack64] " ++
  "[--work-mib <M> | --work-bytes <B>]\n" ++
  "            [--fuel <F>] [--iters <K>] [--check-model | --no-check-model] <cnf-file>...\n" ++
  "  profile   <lrat|arisca|bv|kissat> [target-args]"

private def extractModeFlags :
    List String → Bool → Bool → Bool → Bool → Bool → String → List String →
    Bool × Bool × Bool × Bool × Bool × String × List String
  | [], doPrepass, doSlotAlloc, doFuse, doParallel, doPack64, inlMode, acc =>
    (doPrepass, doSlotAlloc, doFuse, doParallel, doPack64, inlMode, acc.reverse)
  | "--no-prepass" :: rest, _, doSA, doFuse, doPar, doPack, inl, acc =>
    extractModeFlags rest false doSA doFuse doPar doPack inl acc
  | "--prepass" :: rest, _, doSA, doFuse, doPar, doPack, inl, acc =>
    extractModeFlags rest true doSA doFuse doPar doPack inl acc
  | "--no-slot-alloc" :: rest, doPre, _, doFuse, doPar, doPack, inl, acc =>
    extractModeFlags rest doPre false doFuse doPar doPack inl acc
  | "--slot-alloc" :: rest, doPre, _, doFuse, doPar, doPack, inl, acc =>
    extractModeFlags rest doPre true doFuse doPar doPack inl acc
  | "--no-fuse" :: rest, doPre, doSA, _, doPar, doPack, inl, acc =>
    extractModeFlags rest doPre doSA false doPar doPack inl acc
  | "--fuse" :: rest, doPre, doSA, _, doPar, doPack, inl, acc =>
    extractModeFlags rest doPre doSA true doPar doPack inl acc
  | "--serial" :: rest, doPre, doSA, doFuse, _, doPack, inl, acc =>
    extractModeFlags rest doPre doSA doFuse false doPack inl acc
  | "--parallel" :: rest, doPre, doSA, doFuse, _, doPack, inl, acc =>
    extractModeFlags rest doPre doSA doFuse true doPack inl acc
  | "--no-pack64" :: rest, doPre, doSA, doFuse, doPar, _, inl, acc =>
    extractModeFlags rest doPre doSA doFuse doPar false inl acc
  | "--pack64" :: rest, doPre, doSA, doFuse, doPar, _, inl, acc =>
    extractModeFlags rest doPre doSA doFuse doPar true inl acc
  | "--inl-none" :: rest, doPre, doSA, doFuse, doPar, doPack, _, acc =>
    extractModeFlags rest doPre doSA doFuse doPar doPack "none" acc
  | "--inl-def40" :: rest, doPre, doSA, doFuse, doPar, doPack, _, acc =>
    extractModeFlags rest doPre doSA doFuse doPar doPack "def40" acc
  | "--inl-b5" :: rest, doPre, doSA, doFuse, doPar, doPack, _, acc =>
    extractModeFlags rest doPre doSA doFuse doPar doPack "b5" acc
  | "--inl-tuned" :: rest, doPre, doSA, doFuse, doPar, doPack, _, acc =>
    extractModeFlags rest doPre doSA doFuse doPar doPack "tuned" acc
  | a :: rest, doPre, doSA, doFuse, doPar, doPack, inl, acc =>
    extractModeFlags rest doPre doSA doFuse doPar doPack inl (a :: acc)

private def runMain (args : List String) : IO UInt32 := do
  let (doPrepass, doSlotAlloc, doFuse, doParallel, doPack64, inlMode, restArgs) :=
    extractModeFlags args true true true true true "tuned" []
  match restArgs with
  | [] | ["-h"] | ["--help"] =>
    IO.println usageText
    return 0
  | "self-test" :: [] => runSelfTest doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode
  | "self-test" :: bad :: _ =>
    IO.eprintln s!"ERROR: self-test: unexpected argument '{bad}'"
    return 2
  | "collatz" :: rest => runCollatzCmd doSlotAlloc doFuse doParallel doPack64 rest
  | "lrat" :: rest => runLratCmd doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode rest
  | "arisca" :: rest => runAriscaCmd doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode rest
  | "bv" :: rest => runBvCmd doPrepass doSlotAlloc doFuse doParallel doPack64 inlMode rest
  | "bignum" :: rest => runBigNumCmd doPrepass doSlotAlloc doFuse doParallel doPack64 rest
  | "kissat" :: rest => runKissatCmd doPrepass doSlotAlloc doFuse doParallel doPack64 rest
  | "profile" :: rest => runProfileCmd doPrepass doSlotAlloc doFuse doParallel inlMode rest
  | cmd :: _ =>
    IO.eprintln s!"ERROR: unknown subcommand '{cmd}'"
    IO.eprintln usageText
    return 2

end LeanQbe.T.FastInterp.BenchMain

/-- Standalone executable entrypoint for `fastinterp_bench`. -/
public def main (args : List String) : IO UInt32 :=
  LeanQbe.T.FastInterp.BenchMain.runMain args

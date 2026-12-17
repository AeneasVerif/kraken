/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Qbe3Wp
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Det.OpDet
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parametric Multi-Binary Registry & Arbitrary-`slab_ptr` Soundness (`SingleFile/NativeBinSpec`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `#assert_std3`,
`0` `sorry`) static multi-binary specification layer capturing any verified 6-argument `in2Scr1`
(and `in1Scr2`) 3-`ByteArray` `rc`-only native binary (`bvSolveBufUnit`, `cecUnit`, `ariscaUnit`,
`shippedAriscaWasmUnit`, `lratUnit`, `cecFdUnit`):

1. **`VerifiedNativeBin` & `NativeBinRegistry`:**
   Arch-free descriptor bundling `(triggerName, entrySym, unit, stackBound, opsDet, noStackAlloc,
   externsNil, outLen)` with zero fixed-VA or ISA assumptions.
2. **`evalNativeBinRc`:**
   Pure kernel-recognized return-code trigger over `Qbe3Wp.evalQbe3Wp` at
   `(b0, b1, zeroByteArray workCap)`, enjoying definitional proof irrelevance
   (`evalNativeBinRc_irrel`) and uniqueness (`evalNativeBinRc_eq_of_qbe3Wp`).
3. **Arbitrary-`slab_ptr` Soundness Bridges (`0` fixed-VA assumptions!):**
   - `buf2Work_eq_in2Scr1`: definitional equality `NativeAbi.buf2Work workCap = (Qbe3Layout.in2Scr1
     workCap #[]).abi`.
   - `qbe3WpSingleton_of_nativeBin_proc` / `nativeBin_returns_of_evalNativeBinRc` /
     `nativeBin_post_of_evalNativeBinRc`: for ANY `NativeProc` over `b.unit` with
     `NativeAbi.buf2Work workCap` (`outs = #[]`), derives `P.Returns (sizedInputs #[sb0, sb1])
     ⟨rc.toBitVec, #[]⟩` and `P.post` with `rc = evalNativeBinRc ...` depending ONLY on
     `(b0, b1, workCap)` — zero fixed-VA assumptions!
   - `nativeBin_in1Scr2_returns_of_evalNativeBinRc`: matching bridge for `in1Scr2` binaries
     (such as `shippedAriscaWasmUnit`) with `b1 = zeroByteArray wmemCap`.
   - `NativeBinSlabIndep`, `evalNativeBinRc_eq_of_slabIndep`, and
     `nativeBin_realization_rc_eq_of_slabIndep`: arbitrary-placement (`p0, p1, slabPtr`)
     agreement across any `Realization sem b.unit`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinSpec

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Exec

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.NativeBinSpec leaked arch imports: {arch.toList}"

public section

/-! ## 1. Arch-Free Verified Multi-Binary Descriptor & Static Registry -/

/-- Arch-free descriptor for a verified 6-arg 3-`ByteArray` (`in2Scr1` / `in1Scr2`) `rc`-only
native binary (`bvSolveBufUnit`, `cecUnit`, `ariscaUnit`, `shippedAriscaWasmUnit`, `lratUnit`,
`cecFdUnit`), extensible to optional pointer-free output readback via `outLen`. -/
structure VerifiedNativeBin where
  triggerName  : Sym
  entrySym     : Sym
  unit         : QbeUnit
  stackBound   : Nat
  opsDet       : unit.mod.opsDet = true
  noStackAlloc : unit.mod.noStackAlloc = true
  externsNil   : unit.mod.externs = []
  outLen       : Nat := 0

/-- Construct a `VerifiedNativeBin` directly from `opsDet` (deriving `noStackAlloc`
automatically via `ModuleNoStackAlloc.of_opsDet`). -/
@[expose] def VerifiedNativeBin.ofOpsDet (triggerName entrySym : Sym) (unit : QbeUnit)
    (stackBound : Nat) (opsDet : unit.mod.opsDet = true)
    (externsNil : unit.mod.externs = []) (outLen : Nat := 0) : VerifiedNativeBin where
  triggerName  := triggerName
  entrySym     := entrySym
  unit         := unit
  stackBound   := stackBound
  opsDet       := opsDet
  noStackAlloc := (ModuleNoStackAlloc.of_opsDet opsDet).noStackAlloc
  externsNil   := externsNil
  outLen       := outLen

/-- Static registry of verified native binaries keyed by Lean kernel trigger symbol. -/
abbrev NativeBinRegistry : Type 1 := List VerifiedNativeBin

/-- Look up a verified native binary in `reg` by its kernel `triggerName`. -/
@[expose] def NativeBinRegistry.find? (reg : NativeBinRegistry) (trigger : Sym) :
    Option VerifiedNativeBin :=
  List.find? (fun b => b.triggerName == trigger) reg

/-- Every trigger name in the static registry is unique. -/
@[expose] def NativeBinRegistry.triggersNodup (reg : NativeBinRegistry) : Prop :=
  (reg.map VerifiedNativeBin.triggerName).Nodup

theorem nativeBinRegistry_find?_mem {reg : NativeBinRegistry} {trigger : Sym}
    {b : VerifiedNativeBin} (h : NativeBinRegistry.find? reg trigger = some b) :
    b ∈ reg ∧ b.triggerName = trigger := by
  unfold NativeBinRegistry.find? at h
  exact ⟨List.mem_of_find?_eq_some h,
    beq_iff_eq.mp (List.find?_some (p := fun x : VerifiedNativeBin => x.triggerName == trigger) h)⟩

/-! ## 2. Pure Kernel-Recognized Return-Code Trigger (`evalNativeBinRc`) -/

/-- Pure kernel-recognized return code of `b : VerifiedNativeBin` on read-only inputs `(b0, b1)`
and zero-initialized scratch buffer of length `workCap`, evaluated via `Qbe3Wp.evalQbe3Wp`. -/
@[expose] def evalNativeBinRc (b : VerifiedNativeBin) (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap)) : UInt64 :=
  (evalQbe3Wp b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap) hwp).1

/-- Kernel-definitional proof irrelevance of `evalNativeBinRc` (`rfl`). -/
theorem evalNativeBinRc_irrel (b : VerifiedNativeBin) (b0 b1 : ByteArray) (workCap : Nat)
    (h1 h2 : Qbe3WpSingleton b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap)) :
    evalNativeBinRc b b0 b1 workCap h1 = evalNativeBinRc b b0 b1 workCap h2 :=
  rfl

/-- Arbitrary-postcondition soundness of `evalNativeBinRc`: any `Qbe3Wp` postcondition `P`
provable for `(b.unit.mod, b.entrySym, b0, b1, zeroByteArray workCap)` holds of
`evalNativeBinRc`. -/
theorem evalNativeBinRc_sound (b : VerifiedNativeBin) (b0 b1 : ByteArray) (workCap : Nat)
    {P : UInt64 → Prop}
    (hwp : Qbe3WpSingleton b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap))
    (hP : Qbe3Wp b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap) (fun out => P out.1)) :
    P (evalNativeBinRc b b0 b1 workCap hwp) :=
  evalQbe3Wp_sound hwp hP

/-- Uniqueness of `evalNativeBinRc`: any `Qbe3Wp` proof fixing `out.1 = rc` forces
`evalNativeBinRc ... = rc`. -/
theorem evalNativeBinRc_eq_of_qbe3Wp (b : VerifiedNativeBin) (b0 b1 : ByteArray) (workCap : Nat)
    {rc : UInt64}
    (hwp : Qbe3WpSingleton b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap))
    (hrc : Qbe3Wp b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap) (fun out => out.1 = rc)) :
    evalNativeBinRc b b0 b1 workCap hwp = rc :=
  evalQbe3Wp_sound hwp hrc

/-! ## 3. Arbitrary-`slab_ptr` Soundness & `NativeProc.Returns` Bridges (`0` Fixed-VA Hyps) -/

/-- Definitional identity between `NativeAbi.buf2Work workCap` (`outs = #[]`) and
`(Qbe3Layout.in2Scr1 workCap #[]).abi`. -/
theorem buf2Work_eq_in2Scr1 (workCap : Nat) :
    NativeAbi.buf2Work workCap = (Qbe3Layout.in2Scr1 workCap #[]).abi :=
  rfl

/-- Derive `Qbe3WpSingleton` automatically for ANY `NativeProc` over `b : VerifiedNativeBin`
with `NativeAbi.buf2Work workCap` on raw `ByteArray` inputs `(b0, b1)`. -/
theorem qbe3WpSingleton_of_nativeBin_proc_ba {b : VerifiedNativeBin} {P : NativeProc}
    {workCap : Nat}
    (hunit : P.unit = b.unit) (hfn : P.fn = b.entrySym)
    (habi : P.abi = NativeAbi.buf2Work workCap)
    (b0 b1 : ByteArray)
    (hdom : P.dom #[b0.data.toList, b1.data.toList] = true)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) :
    Qbe3WpSingleton b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap) := by
  rcases P with ⟨U, fn, abi, dom, post, spec⟩
  dsimp only at hunit hfn habi hdom
  subst hunit; subst hfn
  exact qbe3WpSingleton_of_in2Scr1 (P := ⟨b.unit, b.entrySym, abi, dom, post, spec⟩)
    b.externsNil b.opsDet (habi.trans (buf2Work_eq_in2Scr1 workCap)) b0 b1 hdom hfit

/-- Derive `Qbe3WpSingleton` automatically for ANY `NativeProc` over `b : VerifiedNativeBin`
with `NativeAbi.buf2Work workCap` on `SizedBytes` inputs `(sb0, sb1)`. -/
theorem qbe3WpSingleton_of_nativeBin_proc {b : VerifiedNativeBin} {P : NativeProc}
    {workCap : Nat}
    (hunit : P.unit = b.unit) (hfn : P.fn = b.entrySym)
    (habi : P.abi = NativeAbi.buf2Work workCap)
    (sb0 sb1 : SizedBytes)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + workCap ≤ qbe3MaxBytes) :
    Qbe3WpSingleton b.unit.mod b.entrySym
      sb0.toByteArray sb1.toByteArray (zeroByteArray workCap) := by
  have hdom' : P.dom #[sb0.toByteArray.data.toList, sb1.toByteArray.data.toList] = true := by
    simpa [sizedInputs, SizedBytes.toByteArray_data_toList] using hdom
  have hfit' : sb0.toByteArray.size + sb1.toByteArray.size + workCap ≤ qbe3MaxBytes := by
    simpa [sizedBytes_toByteArray_size] using hfit
  exact qbe3WpSingleton_of_nativeBin_proc_ba hunit hfn habi sb0.toByteArray sb1.toByteArray
    hdom' hfit'

/-- **Arbitrary-`slab_ptr` `NativeProc.Returns` Soundness (`in2Scr1` / `buf2Work`, `outs = #[]`):**
For ANY `NativeProc` `P` over `b.unit` with `NativeAbi.buf2Work workCap`, the pure return code
`rc := evalNativeBinRc b sb0.toByteArray sb1.toByteArray workCap hwp` depends ONLY on
`(sb0, sb1, workCap)` and unconditionally satisfies
`P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, #[]⟩` with **ZERO** fixed-VA assumptions! -/
theorem nativeBin_returns_of_evalNativeBinRc {b : VerifiedNativeBin} {P : NativeProc}
    {workCap : Nat} {sb0 sb1 : SizedBytes}
    (hunit : P.unit = b.unit) (hfn : P.fn = b.entrySym)
    (habi : P.abi = NativeAbi.buf2Work workCap)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + workCap ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton b.unit.mod b.entrySym
      sb0.toByteArray sb1.toByteArray (zeroByteArray workCap)) :
    P.Returns (sizedInputs #[sb0, sb1])
      ⟨(evalNativeBinRc b sb0.toByteArray sb1.toByteArray workCap hwp).toBitVec, #[]⟩ := by
  rcases P with ⟨U, fn, abi, dom, post, spec⟩
  dsimp only at hunit hfn habi hdom ⊢
  subst hunit; subst hfn
  have hret := nativeProc_returns_of_evalQbe3Wp_in2Scr1_noOut
    (P := ⟨b.unit, b.entrySym, abi, dom, post, spec⟩)
    (sb0 := sb0) (sb1 := sb1)
    (rc := evalNativeBinRc b sb0.toByteArray sb1.toByteArray workCap hwp)
    b.externsNil (habi.trans (buf2Work_eq_in2Scr1 workCap)) hdom hfit hwp rfl
  simpa [sizedOutputs] using hret

/-- Postcondition elimination corollary: `P.post` holds for `evalNativeBinRc` with `outs = #[]`
and ZERO fixed-VA assumptions. -/
theorem nativeBin_post_of_evalNativeBinRc {b : VerifiedNativeBin} {P : NativeProc}
    {workCap : Nat} {sb0 sb1 : SizedBytes}
    (hunit : P.unit = b.unit) (hfn : P.fn = b.entrySym)
    (habi : P.abi = NativeAbi.buf2Work workCap)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + workCap ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton b.unit.mod b.entrySym
      sb0.toByteArray sb1.toByteArray (zeroByteArray workCap)) :
    P.post (sizedInputs #[sb0, sb1])
      ⟨(evalNativeBinRc b sb0.toByteArray sb1.toByteArray workCap hwp).toBitVec, #[]⟩ :=
  NativeProc.post_of_returns
    (nativeBin_returns_of_evalNativeBinRc hunit hfn habi hdom hfit hwp)

/-- Self-contained variant deriving `Qbe3WpSingleton` internally from `P` (zero caller `hwp`
boilerplate): exists `hwp` such that `P.Returns` holds for `evalNativeBinRc`. -/
theorem nativeBin_exists_returns_buf2Work {b : VerifiedNativeBin} {P : NativeProc}
    {workCap : Nat} {sb0 sb1 : SizedBytes}
    (hunit : P.unit = b.unit) (hfn : P.fn = b.entrySym)
    (habi : P.abi = NativeAbi.buf2Work workCap)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + workCap ≤ qbe3MaxBytes) :
    ∃ hwp : Qbe3WpSingleton b.unit.mod b.entrySym
        sb0.toByteArray sb1.toByteArray (zeroByteArray workCap),
      P.Returns (sizedInputs #[sb0, sb1])
        ⟨(evalNativeBinRc b sb0.toByteArray sb1.toByteArray workCap hwp).toBitVec, #[]⟩ :=
  let hwp := qbe3WpSingleton_of_nativeBin_proc hunit hfn habi sb0 sb1 hdom hfit
  ⟨hwp, nativeBin_returns_of_evalNativeBinRc hunit hfn habi hdom hfit hwp⟩

/-- Derive `Qbe3WpSingleton` automatically for ANY `NativeProc` over `b : VerifiedNativeBin`
with `(Qbe3Layout.in1Scr2 wmemCap workCap).abi` on raw `ByteArray` input `b0`. -/
theorem qbe3WpSingleton_of_nativeBin_in1Scr2_ba {b : VerifiedNativeBin} {P : NativeProc}
    {wmemCap workCap : Nat}
    (hunit : P.unit = b.unit) (hfn : P.fn = b.entrySym)
    (habi : P.abi = (Qbe3Layout.in1Scr2 wmemCap workCap).abi)
    (b0 : ByteArray)
    (hdom : P.dom #[b0.data.toList] = true)
    (hfit : b0.size + wmemCap + workCap ≤ qbe3MaxBytes) :
    Qbe3WpSingleton b.unit.mod b.entrySym b0 (zeroByteArray wmemCap) (zeroByteArray workCap) := by
  rcases P with ⟨U, fn, abi, dom, post, spec⟩
  dsimp only at hunit hfn habi hdom
  subst hunit; subst hfn
  exact qbe3WpSingleton_of_in1Scr2 (P := ⟨b.unit, b.entrySym, abi, dom, post, spec⟩)
    b.externsNil b.opsDet habi b0 hdom hfit

/-- Derive `Qbe3WpSingleton` automatically for ANY `NativeProc` over `b : VerifiedNativeBin`
with `(Qbe3Layout.in1Scr2 wmemCap workCap).abi` on `SizedBytes` input `sb0`. -/
theorem qbe3WpSingleton_of_nativeBin_in1Scr2 {b : VerifiedNativeBin} {P : NativeProc}
    {wmemCap workCap : Nat}
    (hunit : P.unit = b.unit) (hfn : P.fn = b.entrySym)
    (habi : P.abi = (Qbe3Layout.in1Scr2 wmemCap workCap).abi)
    (sb0 : SizedBytes)
    (hdom : P.dom (sizedInputs #[sb0]) = true)
    (hfit : sb0.len + wmemCap + workCap ≤ qbe3MaxBytes) :
    Qbe3WpSingleton b.unit.mod b.entrySym
      sb0.toByteArray (zeroByteArray wmemCap) (zeroByteArray workCap) := by
  have hdom' : P.dom #[sb0.toByteArray.data.toList] = true := by
    simpa [sizedInputs, SizedBytes.toByteArray_data_toList] using hdom
  have hfit' : sb0.toByteArray.size + wmemCap + workCap ≤ qbe3MaxBytes := by
    simpa [sizedBytes_toByteArray_size] using hfit
  exact qbe3WpSingleton_of_nativeBin_in1Scr2_ba hunit hfn habi sb0.toByteArray hdom' hfit'

/-- Matching `NativeProc.Returns` bridge for `in1Scr2` binaries (e.g., `shippedAriscaWasmUnit`
with `wmemCap`, `workCap`) using `b1 = zeroByteArray wmemCap`. -/
theorem nativeBin_in1Scr2_returns_of_evalNativeBinRc {b : VerifiedNativeBin} {P : NativeProc}
    {wmemCap workCap : Nat} {sb0 : SizedBytes}
    (hunit : P.unit = b.unit) (hfn : P.fn = b.entrySym)
    (habi : P.abi = (Qbe3Layout.in1Scr2 wmemCap workCap).abi)
    (hdom : P.dom (sizedInputs #[sb0]) = true)
    (hfit : sb0.len + wmemCap + workCap ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton b.unit.mod b.entrySym
      sb0.toByteArray (zeroByteArray wmemCap) (zeroByteArray workCap)) :
    P.Returns (sizedInputs #[sb0])
      ⟨(evalNativeBinRc b sb0.toByteArray (zeroByteArray wmemCap) workCap hwp).toBitVec, #[]⟩ := by
  rcases P with ⟨U, fn, abi, dom, post, spec⟩
  dsimp only at hunit hfn habi hdom ⊢
  subst hunit; subst hfn
  have hret := nativeProc_returns_of_evalQbe3Wp_in1Scr2
    (P := ⟨b.unit, b.entrySym, abi, dom, post, spec⟩)
    (sb0 := sb0)
    (rc := evalNativeBinRc b sb0.toByteArray (zeroByteArray wmemCap) workCap hwp)
    b.externsNil habi hdom hfit hwp rfl
  simpa [sizedOutputs] using hret

/-- Postcondition elimination corollary for `in1Scr2` binaries (`outs = #[]`, 0 fixed-VA hyps). -/
theorem nativeBin_in1Scr2_post_of_evalNativeBinRc {b : VerifiedNativeBin} {P : NativeProc}
    {wmemCap workCap : Nat} {sb0 : SizedBytes}
    (hunit : P.unit = b.unit) (hfn : P.fn = b.entrySym)
    (habi : P.abi = (Qbe3Layout.in1Scr2 wmemCap workCap).abi)
    (hdom : P.dom (sizedInputs #[sb0]) = true)
    (hfit : sb0.len + wmemCap + workCap ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton b.unit.mod b.entrySym
      sb0.toByteArray (zeroByteArray wmemCap) (zeroByteArray workCap)) :
    P.post (sizedInputs #[sb0])
      ⟨(evalNativeBinRc b sb0.toByteArray (zeroByteArray wmemCap) workCap hwp).toBitVec, #[]⟩ :=
  NativeProc.post_of_returns
    (nativeBin_in1Scr2_returns_of_evalNativeBinRc hunit hfn habi hdom hfit hwp)

/-- Self-contained `in1Scr2` variant deriving `Qbe3WpSingleton` internally from `P`. -/
theorem nativeBin_exists_returns_in1Scr2 {b : VerifiedNativeBin} {P : NativeProc}
    {wmemCap workCap : Nat} {sb0 : SizedBytes}
    (hunit : P.unit = b.unit) (hfn : P.fn = b.entrySym)
    (habi : P.abi = (Qbe3Layout.in1Scr2 wmemCap workCap).abi)
    (hdom : P.dom (sizedInputs #[sb0]) = true)
    (hfit : sb0.len + wmemCap + workCap ≤ qbe3MaxBytes) :
    ∃ hwp : Qbe3WpSingleton b.unit.mod b.entrySym
        sb0.toByteArray (zeroByteArray wmemCap) (zeroByteArray workCap),
      P.Returns (sizedInputs #[sb0])
        ⟨(evalNativeBinRc b sb0.toByteArray (zeroByteArray wmemCap) workCap hwp).toBitVec, #[]⟩ :=
  let hwp := qbe3WpSingleton_of_nativeBin_in1Scr2 hunit hfn habi sb0 hdom hfit
  ⟨hwp, nativeBin_in1Scr2_returns_of_evalNativeBinRc hunit hfn habi hdom hfit hwp⟩

/-! ## 4. Placement-Polymorphic (`slab_ptr`-Independent) Machine-Realization Agreement -/

/-- Placement-polymorphic return-code specification for `b : VerifiedNativeBin`:
for EVERY non-wrapping disjoint placement `(p0, p1, slabPtr)` of `(b0, b1, zeroByteArray workCap)`,
executing `b.entrySym` in `b.unit` terminates cleanly and returns `rc` (depending ONLY on
`(b0, b1, workCap)` and NEVER on `p0`, `p1`, or `slabPtr`). -/
@[expose] def NativeBinSlabIndep (b : VerifiedNativeBin) (b0 b1 : ByteArray) (workCap : Nat)
    (rc : UInt64) : Prop :=
  b0.size + b1.size + workCap ≤ qbe3MaxBytes ∧
  ∃ body : Func qbe3Sig [i64],
    (⟨b.entrySym, qbe3Sig, [i64], body⟩ : Fn) ∈ b.unit.mod.fns ∧
    ∀ (p0 p1 slabPtr : BitVec 64) (m : Mem 64),
      ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList)] →
      ArenaNoWrap [(slabPtr, List.replicate workCap 0)] →
      (arenaMem [(p0, b0.data.toList), (p1, b1.data.toList)] ⋆
       arenaMem [(slabPtr, List.replicate workCap 0)]) m →
      Func.wp b.unit.env body
        (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
         slabPtr, BitVec.ofNat 64 workCap, ()) m
        (fun rets _ => rets.1 = rc.toBitVec)
        (fun _ _ _ _ => False)

/-- Any `NativeBinSlabIndep` witness pins `evalNativeBinRc b b0 b1 workCap hwp = rc`! -/
theorem evalNativeBinRc_eq_of_slabIndep {b : VerifiedNativeBin} {b0 b1 : ByteArray}
    {workCap : Nat} {rc : UInt64}
    (hsi : NativeBinSlabIndep b b0 b1 workCap rc)
    (hwp : Qbe3WpSingleton b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap)) :
    evalNativeBinRc b b0 b1 workCap hwp = rc := by
  rcases hsi with ⟨hfit, body, hmem, hall⟩
  have hfit' : b0.size + b1.size + (zeroByteArray workCap).size ≤ qbe3MaxBytes := by
    rwa [zeroByteArray_size]
  have hnwAll := qbe3Bufs_noWrap hfit'
  have hnwIn : ArenaNoWrap [(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList)] := by
    intro x hx; apply hnwAll
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [qbe3Bufs]
  have hnwScr : ArenaNoWrap [(qbe3P2 b0 b1, List.replicate workCap 0)] := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    rw [← zeroByteArray_data_toList workCap]
    apply hnwAll; simp [qbe3Bufs]
  have hmAll := qbe3InitMem_arenaMem hfit'
  have hmSplit : (arenaMem [(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList)] ⋆
      arenaMem [(qbe3P2 b0 b1, List.replicate workCap 0)])
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) := by
    rw [← zeroByteArray_data_toList workCap, ← arenaMem_append]
    exact hmAll
  have hbody := hall qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1)
    (qbe3InitMem b0 b1 (zeroByteArray workCap)) hnwIn hnwScr hmSplit
  have hargsEq : (qbe3P0, BitVec.ofNat 64 b0.size, qbe3P1 b0, BitVec.ofNat 64 b1.size,
      qbe3P2 b0 b1, BitVec.ofNat 64 workCap, ()) =
      qbe3Args b0 b1 (zeroByteArray workCap) := by
    simp [qbe3Args, zeroByteArray_size]
  rw [hargsEq] at hbody
  obtain ⟨out0, hq0⟩ := hwp
  have heval : evalQbe3Wp b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap) ⟨out0, hq0⟩ = out0 :=
    evalQbe3Wp_unique ⟨out0, hq0⟩ hq0
  have hqRc : Qbe3Wp b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap) (fun o => o.1 = rc) := by
    obtain ⟨_, _, _, Γ0, body0, hM0, hmem0, hwp0⟩ := hq0
    have hnd : (b.unit.mod.fns.map Fn.name).Nodup := (List.nodup_append.mp b.unit.modOk.nodup).1
    -- Combine `b.unit.env` (`rets.1 = rc.toBitVec`) with `hwp0` (`qbe3ReadOut`)
    have hwp_all : Func.wp (Env.ofModule b.unit.mod b.unit.env) body
        (qbe3Args b0 b1 (zeroByteArray workCap))
        (qbe3InitMem b0 b1 (zeroByteArray workCap))
        (fun rets _ => rets.1 = rc.toBitVec) (fun _ _ _ _ => False) := by
      rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
      have ⟨hwf, hcalls, _⟩ := b.unit.modOk.fnsOk pre ⟨b.entrySym, qbe3Sig, [i64], body⟩
        post' hsplit
      refine wp_env_agree_of_callsOk
        (hwf Val (fun _ => Unit) Cont (fun _ => Unit) _ (Tup.units _))
        hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) _ hbody
      rcases List.mem_append.mp hmem_g with hp | he
      · exact List.mem_append_left _
          (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
      · simp [b.externsNil] at he
    haveI : ModuleNoStackAlloc b.unit.mod := ⟨b.noStackAlloc⟩
    obtain ⟨e, hrun⟩ := evalQbe3Wp_witness b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap)
      ⟨out0, b.externsNil, b.noStackAlloc, hfit', Γ0, body0, hM0, hmem0, hwp0⟩
    -- Use `hwp0` + `hwp_all` via `specInterpFlat_sound` on `2 ^ e`!
    refine ⟨b.externsNil, b.noStackAlloc, hfit', Γ0, body0, hM0, hmem0, ?_⟩
    refine wp_mono (fun rets m' ⟨o, hr, hoEq⟩ => ⟨o, hr, ?_⟩) (fun _ _ _ _ hx => hx) _ _ hwp0
    rw [hoEq]
    have hrcEq : out0.1 = rc := by
      have hlook := lookupFnLinear_of_mem (FlatModule.ofModule_refines b.unit.mod)
        b.unit.modOk.nodup hmem
      unfold interpQbe3Call at hrun
      rw [hlook] at hrun; dsimp only at hrun
      have hwfB : body.Wf := b.unit.modOk.wf_mem hmem
      have hrenorm := Func.renorm_spec hwfB hwp_all
      dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
      have hEnv := flatEnv_sound_of_moduleOk b.unit.modOk b.externsNil
        (FlatModule.ofModule_refines b.unit.mod)
      have hok := specInterpFlat_sound (FlatModule.ofModule b.unit.mod)
        (Env.ofModule b.unit.mod b.unit.env) hEnv (2 ^ e) _ _ [] []
        (pushTup (qbe3Args b0 b1 (zeroByteArray workCap)) []) (reifyFunc body)
        (qbe3InitMem b0 b1 (zeroByteArray workCap)) .nil hrenorm
      cases hs : specInterpFlat (FlatModule.ofModule b.unit.mod) (2 ^ e) []
          (pushTup (qbe3Args b0 b1 (zeroByteArray workCap)) []) (reifyFunc body)
          (qbe3InitMem b0 b1 (zeroByteArray workCap)) with
      | outOfFuel | ub | exit _ _ _ => rw [hs] at hrun; cases hrun
      | ok rets' m'' =>
        rw [hs] at hrun hok
        dsimp only [SpecOk] at hok
        rw [heval] at hrun
        unfold qbe3ReadOut at hrun
        cases h0 : m''.loadBytes qbe3P0 b0.size <;>
          cases h1 : m''.loadBytes (qbe3P1 b0) b1.size <;>
          cases h2 : m''.loadBytes (qbe3P2 b0 b1) (zeroByteArray workCap).size <;>
          simp only [h0, h1, h2] at hrun
        · cases hrun
        · cases hrun
        · cases hrun
        · cases hrun
        · cases hrun
        · cases hrun
        · cases hrun
        · have h1eq := congrArg Prod.fst (Option.some.inj hrun)
          have hbv : out0.1.toBitVec = rc.toBitVec := by
            rw [← h1eq]; simpa using hok
          exact UInt64.eq_of_toBitVec_eq hbv
    exact hrcEq
  exact evalNativeBinRc_eq_of_qbe3Wp b b0 b1 workCap ⟨out0, hq0⟩ hqRc

/-- **Arbitrary-`slab_ptr` Machine-Realization Agreement (`0` ISA / `0` fixed-VA assumptions!):**
For ANY machine semantics `sem : NativeSem` (x86-64 `byteSem`, AArch64 `byteSem`, etc.) and ANY
`R : Realization sem b.unit` exporting `b.entrySym`, whenever `NativeBinSlabIndep b b0 b1 workCap
rc` holds, EVERY conforming native run `R.image.Returns sem b.entrySym (NativeAbi.buf2Work workCap)
#[b0.data.toList, b1.data.toList] obs` returns `obs.rc = (evalNativeBinRc ...).toBitVec`! -/
theorem nativeBin_realization_rc_eq_of_slabIndep {sem : NativeSem} {b : VerifiedNativeBin}
    (R : Realization sem b.unit) (hfn : b.entrySym ∈ R.exports)
    {b0 b1 : ByteArray} {workCap : Nat} {rc : UInt64}
    (hsi : NativeBinSlabIndep b b0 b1 workCap rc)
    (hwp : Qbe3WpSingleton b.unit.mod b.entrySym b0 b1 (zeroByteArray workCap))
    {obs : NativeObs}
    (hret : R.image.Returns sem b.entrySym (NativeAbi.buf2Work workCap)
      #[b0.data.toList, b1.data.toList] obs) :
    obs.rc = (evalNativeBinRc b b0 b1 workCap hwp).toBitVec := by
  have heqRc := evalNativeBinRc_eq_of_slabIndep hsi hwp
  rw [heqRc]
  let ins : NativeInputs := #[b0.data.toList, b1.data.toList]
  let abi : NativeAbi := NativeAbi.buf2Work workCap
  let dom : NativeDom := fun ins' =>
    nativeArenaDom abi maxNativeArenaBytes ins' && decide (ins' = ins)
  have hfit := hsi.1
  have hdom : dom ins = true := by
    have hwf : abi.wellFormed ins.size = true := rfl
    have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤
        maxNativeArenaBytes := by
      have hl0 : b0.data.toList.length = b0.size := Array.length_toList
      have hl1 : b1.data.toList.length = b1.size := Array.length_toList
      change b0.data.toList.length + (b1.data.toList.length + 0) + (workCap + 0) ≤
        maxNativeArenaBytes
      dsimp only [maxNativeArenaBytes, qbe3MaxBytes] at hfit ⊢
      omega
    dsimp only [dom, nativeArenaDom, NativeAbi.guardDom]
    rw [hwf, Bool.true_and, decide_eq_true hsum, Bool.true_and, decide_eq_true rfl]
  have hspec : QbeCallSpec b.unit b.entrySym abi dom (fun _ o => o.rc = rc.toBitVec) := by
    rcases hsi with ⟨_, body, hmem, hall⟩
    refine ⟨body, hmem, rfl, fun ins' h => (Bool.and_eq_true_iff.mp h).1, ?_⟩
    intro ins' hd' inBufs scrBufs hin hscr hnwi hnws m hm
    have hins_eq : ins' = ins := of_decide_eq_true (Bool.and_eq_true_iff.mp hd').2
    subst hins_eq
    rcases hin with ⟨hinLen, hinGet⟩
    rcases hscr with ⟨hscrLen, hscrGet⟩
    rcases inBufs with _ | ⟨⟨p0, s0⟩, _ | ⟨⟨p1, s1⟩, irest⟩⟩
    · simp [ins] at hinLen
    · simp [ins] at hinLen
    · rcases irest with _ | ⟨_, _⟩
      · rcases scrBufs with _ | ⟨⟨sp, ss⟩, srest⟩
        · simp [abi, NativeAbi.buf2Work, NativeAbi.ofBufArgs, ofBufArgsList,
            pushScratchSpec, NativeAbi.ofArgs] at hscrLen
        · rcases srest with _ | ⟨_, _⟩
          · have hs0 : s0 = b0.data.toList := hinGet 0 (by show 0 < 2; decide)
            have hs1 : s1 = b1.data.toList := hinGet 1 (by show 1 < 2; decide)
            have hss : ss = List.replicate workCap 0 := hscrGet 0 (Nat.zero_lt_one)
            subst hs0; subst hs1; subst hss
            have hargs : nativeArgs [(p0, b0.data.toList), (p1, b1.data.toList)]
                [(sp, List.replicate workCap 0)] abi.args.toList =
                (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
                 sp, BitVec.ofNat 64 workCap, ()) := by
              have hl0 : b0.data.toList.length = b0.size := Array.length_toList
              have hl1 : b1.data.toList.length = b1.size := Array.length_toList
              have hls : (List.replicate workCap (0 : UInt8)).length = workCap :=
                List.length_replicate
              change (p0, BitVec.ofNat 64 b0.data.toList.length,
                      p1, BitVec.ofNat 64 b1.data.toList.length,
                      sp, BitVec.ofNat 64 (List.replicate workCap (0 : UInt8)).length, ()) = _
              rw [hl0, hl1, hls]
            rw [hargs]
            refine wp_mono (fun rets _ hrcEq => ⟨#[], ArenaReadsOuts.empty, hrcEq⟩)
              (fun _ _ _ _ hx => hx) _ _ (hall p0 p1 sp m hnwi hnws hm)
          · simp [abi, NativeAbi.buf2Work, NativeAbi.ofBufArgs, ofBufArgsList,
              pushScratchSpec, NativeAbi.ofArgs] at hscrLen
      · simp [ins] at hinLen
  exact CodeImage.post_of_returns (R.lift hfn hspec) hdom hret

/-- Placement-polymorphic return-code specification for `in1Scr2` binaries (e.g.,
`shippedAriscaWasmUnit`): for EVERY non-wrapping disjoint placement `(p0, wmemPtr, slabPtr)`
of `(b0, zeroByteArray wmemCap, zeroByteArray workCap)`, `b.entrySym` returns `rc`. -/
@[expose] def NativeBinIn1Scr2SlabIndep (b : VerifiedNativeBin) (b0 : ByteArray)
    (wmemCap workCap : Nat) (rc : UInt64) : Prop :=
  b0.size + wmemCap + workCap ≤ qbe3MaxBytes ∧
  ∃ body : Func qbe3Sig [i64],
    (⟨b.entrySym, qbe3Sig, [i64], body⟩ : Fn) ∈ b.unit.mod.fns ∧
    ∀ (p0 wmemPtr slabPtr : BitVec 64) (m : Mem 64),
      ArenaNoWrap [(p0, b0.data.toList)] →
      ArenaNoWrap [(wmemPtr, List.replicate wmemCap 0), (slabPtr, List.replicate workCap 0)] →
      (arenaMem [(p0, b0.data.toList)] ⋆
       arenaMem [(wmemPtr, List.replicate wmemCap 0), (slabPtr, List.replicate workCap 0)]) m →
      Func.wp b.unit.env body
        (p0, BitVec.ofNat 64 b0.size, wmemPtr, BitVec.ofNat 64 wmemCap,
         slabPtr, BitVec.ofNat 64 workCap, ()) m
        (fun rets _ => rets.1 = rc.toBitVec)
        (fun _ _ _ _ => False)

/-- `NativeBinIn1Scr2SlabIndep` implies `NativeBinSlabIndep` at `b1 = zeroByteArray wmemCap`. -/
theorem NativeBinIn1Scr2SlabIndep.to_slabIndep {b : VerifiedNativeBin} {b0 : ByteArray}
    {wmemCap workCap : Nat} {rc : UInt64}
    (hsi : NativeBinIn1Scr2SlabIndep b b0 wmemCap workCap rc) :
    NativeBinSlabIndep b b0 (zeroByteArray wmemCap) workCap rc := by
  rcases hsi with ⟨hfit, body, hmem, hall⟩
  refine ⟨by simpa [zeroByteArray_size] using hfit, body, hmem, ?_⟩
  intro p0 p1 slabPtr m hnwi hnws hm
  have hnwIn : ArenaNoWrap [(p0, b0.data.toList)] := fun x hx =>
    hnwi x (by simp only [List.mem_singleton] at hx; subst hx; simp)
  have hnwScr : ArenaNoWrap [(p1, List.replicate wmemCap 0),
      (slabPtr, List.replicate workCap 0)] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [← zeroByteArray_data_toList wmemCap]; exact hnwi _ (by simp)
    · exact hnws _ (by simp)
  have hm' : (arenaMem [(p0, b0.data.toList)] ⋆
      arenaMem [(p1, List.replicate wmemCap 0), (slabPtr, List.replicate workCap 0)]) m := by
    rw [zeroByteArray_data_toList wmemCap] at hm
    have hsplit1 : arenaMem [(p0, b0.data.toList), (p1, List.replicate wmemCap 0)] =
        (arenaMem [(p0, b0.data.toList)] ⋆ arenaMem [(p1, List.replicate wmemCap 0)]) :=
      arenaMem_append [(p0, b0.data.toList)] [(p1, List.replicate wmemCap 0)]
    have hsplit2 : arenaMem [(p1, List.replicate wmemCap 0),
        (slabPtr, List.replicate workCap 0)] =
        (arenaMem [(p1, List.replicate wmemCap 0)] ⋆
         arenaMem [(slabPtr, List.replicate workCap 0)]) :=
      arenaMem_append [(p1, List.replicate wmemCap 0)] [(slabPtr, List.replicate workCap 0)]
    rw [hsplit1, Std.ExtHashMap.sep_assoc, ← hsplit2] at hm
    exact hm
  simpa [zeroByteArray_size] using hall p0 p1 slabPtr m hnwIn hnwScr hm'

/-- Any `NativeBinIn1Scr2SlabIndep` witness pins `evalNativeBinRc` at `zeroByteArray wmemCap`! -/
theorem evalNativeBinRc_eq_of_in1Scr2_slabIndep {b : VerifiedNativeBin} {b0 : ByteArray}
    {wmemCap workCap : Nat} {rc : UInt64}
    (hsi : NativeBinIn1Scr2SlabIndep b b0 wmemCap workCap rc)
    (hwp : Qbe3WpSingleton b.unit.mod b.entrySym
      b0 (zeroByteArray wmemCap) (zeroByteArray workCap)) :
    evalNativeBinRc b b0 (zeroByteArray wmemCap) workCap hwp = rc :=
  evalNativeBinRc_eq_of_slabIndep hsi.to_slabIndep hwp

/-- **Arbitrary-Placement Machine-Realization Agreement (`in1Scr2`, `0` ISA / `0` fixed-VA hyps):**
For ANY `sem : NativeSem` and ANY `R : Realization sem b.unit` exporting `b.entrySym`, whenever
`NativeBinIn1Scr2SlabIndep b b0 wmemCap workCap rc` holds, EVERY conforming native run
`R.image.Returns sem b.entrySym (Qbe3Layout.in1Scr2 wmemCap workCap).abi #[b0.data.toList] obs`
returns `obs.rc = (evalNativeBinRc ...).toBitVec`! -/
theorem nativeBin_in1Scr2_realization_rc_eq_of_slabIndep {sem : NativeSem} {b : VerifiedNativeBin}
    (R : Realization sem b.unit) (hfn : b.entrySym ∈ R.exports)
    {b0 : ByteArray} {wmemCap workCap : Nat} {rc : UInt64}
    (hsi : NativeBinIn1Scr2SlabIndep b b0 wmemCap workCap rc)
    (hwp : Qbe3WpSingleton b.unit.mod b.entrySym
      b0 (zeroByteArray wmemCap) (zeroByteArray workCap))
    {obs : NativeObs}
    (hret : R.image.Returns sem b.entrySym (Qbe3Layout.in1Scr2 wmemCap workCap).abi
      #[b0.data.toList] obs) :
    obs.rc = (evalNativeBinRc b b0 (zeroByteArray wmemCap) workCap hwp).toBitVec := by
  have heqRc := evalNativeBinRc_eq_of_in1Scr2_slabIndep hsi hwp
  rw [heqRc]
  let ins : NativeInputs := #[b0.data.toList]
  let abi : NativeAbi := (Qbe3Layout.in1Scr2 wmemCap workCap).abi
  let dom : NativeDom := fun ins' =>
    nativeArenaDom abi maxNativeArenaBytes ins' && decide (ins' = ins)
  have hfit := hsi.1
  have hdom : dom ins = true := by
    have hwf : abi.wellFormed ins.size = true := rfl
    have hsum : (ins.toList.map List.length).sum + abi.scratch.toList.sum ≤
        maxNativeArenaBytes := by
      have hl0 : b0.data.toList.length = b0.size := Array.length_toList
      change b0.data.toList.length + 0 + (wmemCap + (workCap + 0)) ≤ maxNativeArenaBytes
      dsimp only [maxNativeArenaBytes, qbe3MaxBytes] at hfit ⊢
      omega
    dsimp only [dom, nativeArenaDom, NativeAbi.guardDom]
    rw [hwf, Bool.true_and, decide_eq_true hsum, Bool.true_and, decide_eq_true rfl]
  have hspec : QbeCallSpec b.unit b.entrySym abi dom (fun _ o => o.rc = rc.toBitVec) := by
    rcases hsi with ⟨_, body, hmem, hall⟩
    refine ⟨body, hmem, rfl, fun ins' h => (Bool.and_eq_true_iff.mp h).1, ?_⟩
    intro ins' hd' inBufs scrBufs hin hscr hnwi hnws m hm
    have hins_eq : ins' = ins := of_decide_eq_true (Bool.and_eq_true_iff.mp hd').2
    subst hins_eq
    rcases hin with ⟨hinLen, hinGet⟩
    rcases hscr with ⟨hscrLen, hscrGet⟩
    rcases inBufs with _ | ⟨⟨p0, s0⟩, irest⟩
    · simp [ins] at hinLen
    · rcases irest with _ | ⟨_, _⟩
      · rcases scrBufs with _ | ⟨⟨wp, ws⟩, _ | ⟨⟨sp, ss⟩, srest⟩⟩
        · simp [abi, Qbe3Layout.abi, NativeAbi.ofArgs] at hscrLen
        · simp [abi, Qbe3Layout.abi, NativeAbi.ofArgs] at hscrLen
        · rcases srest with _ | ⟨_, _⟩
          · have hs0 : s0 = b0.data.toList := hinGet 0 Nat.zero_lt_one
            have hws : ws = List.replicate wmemCap 0 := hscrGet 0 (by show 0 < 2; decide)
            have hss : ss = List.replicate workCap 0 := hscrGet 1 (by show 1 < 2; decide)
            subst hs0; subst hws; subst hss
            have hargs : nativeArgs [(p0, b0.data.toList)]
                [(wp, List.replicate wmemCap 0), (sp, List.replicate workCap 0)]
                abi.args.toList =
                (p0, BitVec.ofNat 64 b0.size, wp, BitVec.ofNat 64 wmemCap,
                 sp, BitVec.ofNat 64 workCap, ()) := by
              have hl0 : b0.data.toList.length = b0.size := Array.length_toList
              have hlw : (List.replicate wmemCap (0 : UInt8)).length = wmemCap :=
                List.length_replicate
              have hls : (List.replicate workCap (0 : UInt8)).length = workCap :=
                List.length_replicate
              change (p0, BitVec.ofNat 64 b0.data.toList.length,
                      wp, BitVec.ofNat 64 (List.replicate wmemCap (0 : UInt8)).length,
                      sp, BitVec.ofNat 64 (List.replicate workCap (0 : UInt8)).length, ()) = _
              rw [hl0, hlw, hls]
            rw [hargs]
            refine wp_mono (fun rets _ hrcEq => ⟨#[], ArenaReadsOuts.empty, hrcEq⟩)
              (fun _ _ _ _ hx => hx) _ _ (hall p0 wp sp m hnwi hnws hm)
          · simp [abi, Qbe3Layout.abi, NativeAbi.ofArgs] at hscrLen
      · simp [ins] at hinLen
  exact CodeImage.post_of_returns (R.lift hfn hspec) hdom hret

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 VerifiedNativeBin
#assert_std3 VerifiedNativeBin.ofOpsDet
#assert_std3 NativeBinRegistry
#assert_std3 NativeBinRegistry.find?
#assert_std3 NativeBinRegistry.triggersNodup
#assert_std3 nativeBinRegistry_find?_mem
#assert_std3 evalNativeBinRc
#assert_std3 evalNativeBinRc_irrel
#assert_std3 evalNativeBinRc_sound
#assert_std3 evalNativeBinRc_eq_of_qbe3Wp
#assert_std3 buf2Work_eq_in2Scr1
#assert_std3 qbe3WpSingleton_of_nativeBin_proc_ba
#assert_std3 qbe3WpSingleton_of_nativeBin_proc
#assert_std3 nativeBin_returns_of_evalNativeBinRc
#assert_std3 nativeBin_post_of_evalNativeBinRc
#assert_std3 nativeBin_exists_returns_buf2Work
#assert_std3 qbe3WpSingleton_of_nativeBin_in1Scr2_ba
#assert_std3 qbe3WpSingleton_of_nativeBin_in1Scr2
#assert_std3 nativeBin_in1Scr2_returns_of_evalNativeBinRc
#assert_std3 nativeBin_in1Scr2_post_of_evalNativeBinRc
#assert_std3 nativeBin_exists_returns_in1Scr2
#assert_std3 NativeBinSlabIndep
#assert_std3 evalNativeBinRc_eq_of_slabIndep
#assert_std3 nativeBin_realization_rc_eq_of_slabIndep
#assert_std3 NativeBinIn1Scr2SlabIndep
#assert_std3 NativeBinIn1Scr2SlabIndep.to_slabIndep
#assert_std3 evalNativeBinRc_eq_of_in1Scr2_slabIndep
#assert_std3 nativeBin_in1Scr2_realization_rc_eq_of_slabIndep

end LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinSpec

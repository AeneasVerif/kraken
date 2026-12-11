/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Rodata

/-!
# Arch-Free NX `.rodata`-Equipped Native Code Image Specification (`LeanQbe.T.Native.RoSpec`)

Pure, OS-neutral, architecture-free specification layer (`0` ISA imports, `0` `@[extern]`/`unsafe`,
`<= std3`, `0` diff on `LeanQbe/Claims/*`) extending `CodeImage` / `NativeSem` to contiguous
non-executable (NX) `[code | pad | .rodata]` images:

- `RoCodeImage`: contiguous `text : ByteArray` split at strict NX boundary `codeSize ≤ rodataOff ≤
  text.size`. Executable instructions live strictly in `[0, codeSize)`; immutable `.rodata` bytes
  live in `[rodataOff, text.size)` with named `(name, offset, size, align)` descriptors in
  `roEntries`.
- `RoCodeImage.roStateAt baseAddr`: constructs the SLRO `RoState` at 4 KiB page-aligned `baseAddr`.
- `RoNativeSem`, `RoCodeImage.Spec`, `RoCodeImage.Returns`, `RoCodeImage.post_of_returns`:
  host-free weakest-precondition & operational trace semantics over `RoCodeImage`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open LeanQbe.T

/-- OS-neutral NX executable code image with contiguous read-only data (`.rodata`) tail:
- `text`: contiguous `[0 .. codeSize)` executable code (plus Arm64 literal pool if any in
  `[codeSize .. rodataOff)`) followed by `[rodataOff .. text.size)` immutable `.rodata` bytes.
- `codeSize`: strict NX instruction-fetch ceiling (`pc < baseAddr + codeSize`).
- `rodataOff`: start offset of `.rodata` bytes inside `text` (`codeSize ≤ rodataOff ≤ text.size`).
- `entries`: exported function entry offsets `(name, off)` strictly `< codeSize`.
- `roEntries`: named `.rodata` descriptors `(name, off, size, align)` relative to `baseAddr`. -/
public structure RoCodeImage where
  arch : NativeArch
  text : ByteArray
  codeSize : Nat
  rodataOff : Nat
  entries : List (String × Nat) := []
  roEntries : List (String × Nat × Nat × Nat) := []
  deriving BEq, Inhabited

/-- Project a `RoCodeImage` to a plain `CodeImage` (for reusing `ConformingCall` / `Arena`). -/
@[expose] public def RoCodeImage.toCodeImage (img : RoCodeImage) : CodeImage :=
  { arch := img.arch, text := img.text, entries := img.entries }

/-- Look up the byte offset of exported function entry `name` in `img`. -/
@[expose] public def RoCodeImage.entry? (img : RoCodeImage) (name : String) : Option Nat :=
  (img.entries.find? (·.1 == name)).map (·.2)

/-- Look up the byte offset (from `baseAddr`) of `.rodata` symbol `name` in `img`. -/
@[expose] public def RoCodeImage.roEntry? (img : RoCodeImage) (name : String) : Option Nat :=
  (img.roEntries.find? (·.1 == name)).map (·.2.1)

/-- Exact `.rodata` byte slice `[img.rodataOff, img.text.size)`. -/
@[expose] public def RoCodeImage.rodataBytes (img : RoCodeImage) : ByteArray :=
  img.text.extract img.rodataOff img.text.size

/-- Exact `.rodata` byte list `[img.rodataOff, img.text.size)`. -/
@[expose] public def RoCodeImage.rodataList (img : RoCodeImage) : List UInt8 :=
  img.rodataBytes.data.toList

/-- Concrete `Mem 64` holding `img`'s immutable `.rodata` bytes at `baseAddr + rodataOff`. -/
@[expose] public def RoCodeImage.roMemAt (img : RoCodeImage) (baseAddr : Int64) : Mem 64 :=
  img.rodataList.At (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff)

/-- Concrete SLRO `RoState` of `img` loaded at `baseAddr`. -/
@[expose] public def RoCodeImage.roStateAt (img : RoCodeImage) (baseAddr : Int64) : RoState where
  addr := fun sym => (img.roEntry? sym).map fun off => baseAddr.toBitVec + BitVec.ofNat 64 off
  mem := img.roMemAt baseAddr

/-- Decidable structural NX validity check for a `RoCodeImage`. -/
@[expose] public def RoCodeImage.nxValid (img : RoCodeImage) (exports : List String := []) : Bool :=
  decide (img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63) &&
    exports.all (fun e => match img.entry? e with
      | some off => decide (off < img.codeSize) | none => false)

/-- Prop-level NX validity of `img` for exported entry symbols `exports`. -/
public structure RoImageOk (img : RoCodeImage) (exports : List String) : Prop where
  code_le_ro : img.codeSize ≤ img.rodataOff
  ro_le_size : img.rodataOff ≤ img.text.size
  size_lt : img.text.size < 2 ^ 63
  entry_ok : ∀ e ∈ exports, ∃ off, img.entry? e = some off ∧ off < img.codeSize

public theorem RoImageOk.of_nxValid {img : RoCodeImage} {exports : List String}
    (h : img.nxValid exports = true) : RoImageOk img exports := by
  unfold RoCodeImage.nxValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, h.1.2.1, h.1.2.2, fun e he => ?_⟩
  have h1 := h.2 e he
  cases heq : img.entry? e with
  | none => simp [heq] at h1
  | some off =>
    simp only [heq, decide_eq_true_eq] at h1
    exact ⟨off, rfl, h1⟩

/-- Architecture-parameterized NX `.rodata` native semantics interface mirroring `NativeSem`. -/
public structure RoNativeSem where
  arch : NativeArch
  mayReturn : RoCodeImage → String → NativeAbi → NativeInputs → NativeObs → Prop
  wp : RoCodeImage → String → NativeAbi → NativeDom → NativePost → Prop
  wp_mono : ∀ {img entry abi domOk} {P Q : NativePost},
    (∀ ins obs, domOk ins = true → P ins obs → Q ins obs) →
    wp img entry abi domOk P → wp img entry abi domOk Q
  wp_sound : ∀ {img entry abi domOk Q ins obs},
    wp img entry abi domOk Q → domOk ins = true → mayReturn img entry abi ins obs → Q ins obs
  wp_total : ∀ {img entry abi domOk Q ins},
    wp img entry abi domOk Q → domOk ins = true → ∃ obs, mayReturn img entry abi ins obs

/-- Domain-gated native specification of `img` under NX semantics `sem`. -/
@[expose] public def RoCodeImage.Spec (img : RoCodeImage) (sem : RoNativeSem) (domOk : NativeDom)
    (entry : String) (abi : NativeAbi) (Q : NativePost) : Prop :=
  img.arch = sem.arch ∧ sem.wp img entry abi domOk Q

/-- Operational execution observation of `img` under NX semantics `sem`. -/
@[expose] public def RoCodeImage.Returns (img : RoCodeImage) (sem : RoNativeSem)
    (entry : String) (abi : NativeAbi) (ins : NativeInputs) (obs : NativeObs) : Prop :=
  sem.mayReturn img entry abi ins obs

public theorem RoCodeImage.post_of_returns {img : RoCodeImage} {sem : RoNativeSem}
    {domOk : NativeDom} {entry : String} {abi : NativeAbi} {Q : NativePost}
    {ins : NativeInputs} {obs : NativeObs}
    (hspec : img.Spec sem domOk entry abi Q) (hdom : domOk ins = true)
    (hret : img.Returns sem entry abi ins obs) : Q ins obs :=
  sem.wp_sound hspec.2 hdom hret

public theorem RoCodeImage.total_of_spec {img : RoCodeImage} {sem : RoNativeSem}
    {domOk : NativeDom} {entry : String} {abi : NativeAbi} {Q : NativePost}
    {ins : NativeInputs} (hspec : img.Spec sem domOk entry abi Q) (hdom : domOk ins = true) :
    ∃ obs, img.Returns sem entry abi ins obs ∧ Q ins obs := by
  obtain ⟨obs, hret⟩ := sem.wp_total hspec.2 hdom
  exact ⟨obs, hret, sem.wp_sound hspec.2 hdom hret⟩

end LeanQbe.T.Native

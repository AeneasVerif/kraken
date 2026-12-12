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
  roRelocs : List RoReloc := []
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

/-- Write a single byte at `idx` in `bs` (no-op when `idx ≥ bs.size`). -/
@[expose] public def writeByteAt (bs : ByteArray) (idx : Nat) (b : UInt8) : ByteArray :=
  if h : idx < bs.size then ByteArray.mk (bs.data.set idx b h) else bs

public theorem writeByteAt_size (bs : ByteArray) (idx : Nat) (b : UInt8) :
    (writeByteAt bs idx b).size = bs.size := by
  unfold writeByteAt; split
  · exact Array.size_set _
  · rfl

public theorem writeByteAt_getElem?_eq (bs : ByteArray) {idx : Nat} (h : idx < bs.size)
    (b : UInt8) : (writeByteAt bs idx b).data.toList[idx]? = some b := by
  unfold writeByteAt
  simp only [h, ↓reduceDIte, Array.toList_set, List.getElem?_set_self (by simpa [ByteArray.size])]

public theorem writeByteAt_getElem?_ne (bs : ByteArray) (idx : Nat) (b : UInt8) {i : Nat}
    (hne : i ≠ idx) : (writeByteAt bs idx b).data.toList[i]? = bs.data.toList[i]? := by
  unfold writeByteAt
  split
  · simp only [Array.toList_set, List.getElem?_set_ne (Ne.symm hne)]
  · rfl

/-- Write an 8-byte little-endian 64-bit word `v` at `[off, off + 8)` in `bs` (no-op if
out of bounds). -/
@[expose] public def writeU64LEAt (bs : ByteArray) (off : Nat) (v : BitVec 64) : ByteArray :=
  if off + 8 ≤ bs.size then
    let n := v.toNat
    let b0 := writeByteAt bs off (UInt8.ofNat (n &&& 0xFF))
    let b1 := writeByteAt b0 (off + 1) (UInt8.ofNat ((n >>> 8) &&& 0xFF))
    let b2 := writeByteAt b1 (off + 2) (UInt8.ofNat ((n >>> 16) &&& 0xFF))
    let b3 := writeByteAt b2 (off + 3) (UInt8.ofNat ((n >>> 24) &&& 0xFF))
    let b4 := writeByteAt b3 (off + 4) (UInt8.ofNat ((n >>> 32) &&& 0xFF))
    let b5 := writeByteAt b4 (off + 5) (UInt8.ofNat ((n >>> 40) &&& 0xFF))
    let b6 := writeByteAt b5 (off + 6) (UInt8.ofNat ((n >>> 48) &&& 0xFF))
    writeByteAt b6 (off + 7) (UInt8.ofNat ((n >>> 56) &&& 0xFF))
  else bs

public theorem writeU64LEAt_size (bs : ByteArray) (off : Nat) (v : BitVec 64) :
    (writeU64LEAt bs off v).size = bs.size := by
  unfold writeU64LEAt; split
  · simp only [writeByteAt_size]
  · rfl

public theorem writeU64LEAt_getElem?_outside (bs : ByteArray) (off : Nat) (v : BitVec 64)
    {i : Nat} (hout : i < off ∨ off + 8 ≤ i) :
    (writeU64LEAt bs off v).data.toList[i]? = bs.data.toList[i]? := by
  unfold writeU64LEAt; split
  · repeat rw [writeByteAt_getElem?_ne (hne := by omega)]
  · rfl

public theorem writeU64LEAt_getElem?_inside (bs : ByteArray) {off : Nat} (v : BitVec 64)
    (hfit : off + 8 ≤ bs.size) {j : Nat} (hj : j < 8) :
    (writeU64LEAt bs off v).data.toList[off + j]? = (u64ToLeBytes v)[j]? := by
  unfold writeU64LEAt
  simp only [hfit, ↓reduceIte]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    repeat rw [writeByteAt_getElem?_ne (hne := by omega)]
    simpa [u64ToLeBytes] using
      writeByteAt_getElem?_eq _ (by (try simp only [writeByteAt_size]); omega) _

/-- Apply a list of 64-bit `RoReloc` patches to `.rodata` bytes `bs` using kind-aware symbol
resolver `resolve isCode sym`. Reduces definitionally to `bs` when `relocs = []`. -/
@[expose] public def patchRelocsAt (bs : ByteArray) :
    List RoReloc → (Bool → Sym → Option (BitVec 64)) → ByteArray
  | [], _ => bs
  | r :: rs, resolve =>
    let bs' := match resolve r.isCode r.target with
      | some addr => writeU64LEAt bs r.offset (addr + r.addend.toBitVec)
      | none => bs
    patchRelocsAt bs' rs resolve

/-- Fail-closed relocation patcher: returns `none` if any relocation is out of bounds or its
target symbol is unresolved for its relocation kind (`r.isCode`). -/
@[expose] public def patchRelocsAt? (bs : ByteArray) :
    List RoReloc → (Bool → Sym → Option (BitVec 64)) → Option ByteArray
  | [], _ => some bs
  | r :: rs, resolve =>
    if r.offset + 8 ≤ bs.size then
      match resolve r.isCode r.target with
      | some addr => patchRelocsAt? (writeU64LEAt bs r.offset (addr + r.addend.toBitVec)) rs resolve
      | none => none
    else none

public theorem patchRelocsAt_size (bs : ByteArray) (relocs : List RoReloc)
    (resolve : Bool → Sym → Option (BitVec 64)) :
    (patchRelocsAt bs relocs resolve).size = bs.size := by
  induction relocs generalizing bs with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [patchRelocsAt]
    rw [ih]
    cases resolve r.isCode r.target with
    | none => rfl
    | some addr => exact writeU64LEAt_size bs r.offset _

public theorem patchRelocsAt?_eq_some_of_all_ok (bs : ByteArray) (relocs : List RoReloc)
    (resolve : Bool → Sym → Option (BitVec 64))
    (hok : ∀ r ∈ relocs, r.offset + 8 ≤ bs.size ∧ (resolve r.isCode r.target).isSome = true) :
    patchRelocsAt? bs relocs resolve = some (patchRelocsAt bs relocs resolve) := by
  induction relocs generalizing bs with
  | nil => rfl
  | cons r rs ih =>
    have hr := hok r List.mem_cons_self
    dsimp only [patchRelocsAt?, patchRelocsAt]
    simp only [hr.1, ↓reduceIte]
    cases hres : resolve r.isCode r.target with
    | none => rw [hres] at hr; cases hr.2
    | some addr =>
      dsimp only
      exact ih _ fun r' hr' => by
        have h' := hok r' (List.mem_cons_of_mem r hr')
        exact ⟨by rw [writeU64LEAt_size]; exact h'.1, h'.2⟩

public theorem patchRelocsAt_getElem?_disj (bs : ByteArray) (relocs : List RoReloc)
    (resolve : Bool → Sym → Option (BitVec 64)) {i : Nat}
    (hdisj : ∀ r ∈ relocs, i < r.offset ∨ r.offset + 8 ≤ i) :
    (patchRelocsAt bs relocs resolve).data.toList[i]? = bs.data.toList[i]? := by
  induction relocs generalizing bs with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [patchRelocsAt]
    rw [ih _ (fun r' hr' => hdisj r' (List.mem_cons_of_mem r hr'))]
    cases resolve r.isCode r.target with
    | none => rfl
    | some addr =>
      exact writeU64LEAt_getElem?_outside bs r.offset _ (hdisj r List.mem_cons_self)

public theorem patchRelocsAt_getElem?_hit (bs : ByteArray) (relocs : List RoReloc)
    (resolve : Bool → Sym → Option (BitVec 64)) {r0 : RoReloc} {addr : BitVec 64} {j : Nat}
    (hmem : r0 ∈ relocs) (hfit : r0.offset + 8 ≤ bs.size) (hj : j < 8)
    (hres : resolve r0.isCode r0.target = some addr)
    (huniq : ∀ r ∈ relocs, r ≠ r0 → r0.offset + j < r.offset ∨ r.offset + 8 ≤ r0.offset + j) :
    (patchRelocsAt bs relocs resolve).data.toList[r0.offset + j]? =
      (u64ToLeBytes (addr + r0.addend.toBitVec))[j]? := by
  induction relocs generalizing bs with
  | nil => cases hmem
  | cons r rs ih =>
    dsimp only [patchRelocsAt]
    by_cases heq : r = r0
    · subst heq
      by_cases hmemRs : r ∈ rs
      · have hsz' : r.offset + 8 ≤
            (match resolve r.isCode r.target with
              | some a => writeU64LEAt bs r.offset (a + r.addend.toBitVec)
              | none => bs).size := by
          cases resolve r.isCode r.target with
          | none => exact hfit
          | some _ => rw [writeU64LEAt_size]; exact hfit
        exact ih _ hmemRs hsz' (fun r' hr' hne => huniq r' (List.mem_cons_of_mem r hr') hne)
      · rw [patchRelocsAt_getElem?_disj _ rs resolve (fun r' hr' =>
          huniq r' (List.mem_cons_of_mem r hr') (fun h => hmemRs (h ▸ hr')))]
        rw [hres]
        exact writeU64LEAt_getElem?_inside bs _ hfit hj
    · rcases List.mem_cons.mp hmem with h | hmem'
      · exact absurd h.symm heq
      · have hsz' : r0.offset + 8 ≤
            (match resolve r.isCode r.target with
              | some a => writeU64LEAt bs r.offset (a + r.addend.toBitVec)
              | none => bs).size := by
          cases resolve r.isCode r.target with
          | none => exact hfit
          | some _ => rw [writeU64LEAt_size]; exact hfit
        exact ih _ hmem' hsz' (fun r' hr' hne => huniq r' (List.mem_cons_of_mem r hr') hne)

/-- Harvard code-address map of `img` loaded at `baseAddr` with external code map `extAddr`. -/
@[expose] public def RoCodeImage.codeAddrAt (img : RoCodeImage)
    (extAddr : CodeAddrEnv) (baseAddr : Int64) : CodeAddrEnv :=
  fun sym =>
    match img.entry? sym with
    | some off => some (baseAddr.toBitVec + BitVec.ofNat 64 off)
    | none => extAddr sym

/-- Kind-aware relocation resolver for `.rodata`/`.data.rel.ro`:
- `isCode = true` (`.fnPtr`): resolves strictly against `.text` (`img.entry?`) or `extAddr`.
- `isCode = false` (`.roPtr`): resolves strictly against `.rodata` (`img.roEntry?`). -/
@[expose] public def RoCodeImage.resolveRelocAt (img : RoCodeImage)
    (extAddr : CodeAddrEnv) (baseAddr : Int64) (isCode : Bool) (sym : Sym) : Option (BitVec 64) :=
  if isCode then
    img.codeAddrAt extAddr baseAddr sym
  else
    (img.roEntry? sym).map fun off => baseAddr.toBitVec + BitVec.ofNat 64 off

/-- Relocated `.rodata`/`.data.rel.ro` byte slice of `img` at `baseAddr` under `extAddr`. -/
@[expose] public def RoCodeImage.roBytesAtWith (img : RoCodeImage) (baseAddr : Int64)
    (extAddr : Sym → Option (BitVec 64)) : ByteArray :=
  patchRelocsAt img.rodataBytes img.roRelocs (img.resolveRelocAt extAddr baseAddr)

/-- Fail-closed relocated `.rodata`/`.data.rel.ro` byte slice (`none` if any relocation is
out-of-bounds or unresolved). -/
@[expose] public def RoCodeImage.roBytesAtWith? (img : RoCodeImage) (baseAddr : Int64)
    (extAddr : Sym → Option (BitVec 64)) : Option ByteArray :=
  patchRelocsAt? img.rodataBytes img.roRelocs (img.resolveRelocAt extAddr baseAddr)

/-- Relocated `.rodata`/`.data.rel.ro` byte list of `img` at `baseAddr` under `extAddr`. -/
@[expose] public def RoCodeImage.roListAtWith (img : RoCodeImage) (baseAddr : Int64)
    (extAddr : Sym → Option (BitVec 64)) : List UInt8 :=
  (img.roBytesAtWith baseAddr extAddr).data.toList

public theorem RoCodeImage.roListAtWith_length (img : RoCodeImage) (baseAddr : Int64)
    (extAddr : Sym → Option (BitVec 64)) :
    (img.roListAtWith baseAddr extAddr).length = img.rodataList.length := by
  change (patchRelocsAt img.rodataBytes img.roRelocs (img.resolveRelocAt extAddr baseAddr)).size =
    img.rodataBytes.size
  exact patchRelocsAt_size _ _ _

/-- Relocated `Mem 64` holding `img`'s `.rodata`/`.data.rel.ro` bytes at `baseAddr + rodataOff`.
Reduces definitionally to `img.roMemAt baseAddr` when `img.roRelocs = []`. -/
@[expose] public def RoCodeImage.roMemAtWith (img : RoCodeImage) (baseAddr : Int64)
    (extAddr : Sym → Option (BitVec 64)) : Mem 64 :=
  (img.roListAtWith baseAddr extAddr).At (baseAddr.toBitVec + BitVec.ofNat 64 img.rodataOff)

public theorem RoCodeImage.roMemAtWith_nil (img : RoCodeImage) (baseAddr : Int64)
    (extAddr : Sym → Option (BitVec 64)) (h : img.roRelocs = []) :
    img.roMemAtWith baseAddr extAddr = img.roMemAt baseAddr := by
  simp [RoCodeImage.roMemAtWith, RoCodeImage.roListAtWith, RoCodeImage.roBytesAtWith,
    RoCodeImage.roMemAt, RoCodeImage.rodataList, h, patchRelocsAt]

/-- Concrete SLRO + Harvard `RoState` of `img` loaded at `baseAddr` with external code map
`extAddr`. -/
@[expose] public def RoCodeImage.roStateAtWith (img : RoCodeImage) (baseAddr : Int64)
    (extAddr : Sym → Option (BitVec 64)) : RoState where
  addr := fun sym => (img.roEntry? sym).map fun off => baseAddr.toBitVec + BitVec.ofNat 64 off
  mem := img.roMemAtWith baseAddr extAddr
  codeAddr := img.codeAddrAt extAddr baseAddr

/-- Pairwise non-overlap check on 8-byte `.data.rel.ro` relocation slots. -/
@[expose] public def roRelocsPairwiseDisj : List RoReloc → Bool
  | [] => true
  | r :: rs =>
    rs.all (fun r' => decide (r.offset + 8 ≤ r'.offset ∨ r'.offset + 8 ≤ r.offset)) &&
    roRelocsPairwiseDisj rs

/-- Decidable structural validity of `img.roRelocs`: every relocation is 8-byte aligned, fits in
`[0, img.text.size - img.rodataOff]`, is pairwise disjoint, resolves `.roPtr` strictly inside
`img.roEntries`, and (when `closedWorld = true`) resolves `.fnPtr` strictly inside `img.entries`. -/
@[expose] public def RoCodeImage.relocsValid (img : RoCodeImage)
    (closedWorld : Bool := false) : Bool :=
  let roSz := img.text.size - img.rodataOff
  img.roRelocs.all (fun r =>
    decide (r.offset % 8 = 0 ∧ r.offset + 8 ≤ roSz) &&
    if r.isCode then !closedWorld || (img.entry? r.target).isSome
    else (img.roEntry? r.target).isSome) &&
  roRelocsPairwiseDisj img.roRelocs

public theorem RoCodeImage.roBytesAtWith?_eq_some_of_relocsValid (img : RoCodeImage)
    (baseAddr : Int64) (hro : img.rodataOff ≤ img.text.size)
    (hrel : img.relocsValid true = true) :
    img.roBytesAtWith? baseAddr (fun _ => none) =
      some (img.roBytesAtWith baseAddr (fun _ => none)) := by
  apply patchRelocsAt?_eq_some_of_all_ok
  unfold RoCodeImage.relocsValid at hrel
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrel
  intro r hr
  have ⟨⟨_, hfit⟩, hres⟩ := hrel.1 r hr
  have hsz : img.rodataBytes.size = img.text.size - img.rodataOff := by
    simp only [RoCodeImage.rodataBytes, ByteArray.size_extract]; omega
  refine ⟨hsz ▸ hfit, ?_⟩
  unfold RoCodeImage.resolveRelocAt RoCodeImage.codeAddrAt
  cases hc : r.isCode <;> simp only [hc, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
    Bool.false_or] at hres ⊢
  · cases hre : img.roEntry? r.target <;> simp [hre] at hres ⊢
  · cases hen : img.entry? r.target <;> simp [hen] at hres ⊢

/-- Decidable structural NX + relocation validity check for a `RoCodeImage`. -/
@[expose] public def RoCodeImage.nxValid (img : RoCodeImage) (exports : List String := []) : Bool :=
  decide (img.codeSize ≤ img.rodataOff ∧ img.rodataOff ≤ img.text.size ∧ img.text.size < 2 ^ 63) &&
    exports.all (fun e => match img.entry? e with
      | some off => decide (off < img.codeSize) | none => false) &&
    img.relocsValid false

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
  refine ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, fun e he => ?_⟩
  have h1 := h.1.2 e he
  cases heq : img.entry? e with
  | none => simp [heq] at h1
  | some off =>
    simp only [heq, decide_eq_true_eq] at h1
    exact ⟨off, rfl, h1⟩

public theorem RoCodeImage.relocsValid_of_nxValid {img : RoCodeImage} {exports : List String}
    (h : img.nxValid exports = true) : img.relocsValid false = true := by
  unfold RoCodeImage.nxValid at h
  exact (Bool.and_eq_true _ _ |>.mp h).2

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

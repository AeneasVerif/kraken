module

public import LeanQbe.T.Asm.Elf64
public import LeanQbe.T.Asm.Elf64Read

/-!
# Target-Neutral Verified JIT Code Image (`JitImage`)

Arch-independent, pure Lean representation of a relocation-free executable code image ready for
in-process W^X mapping (`J1`) and proof bridging (`J2`):
- `JitArch`: `.x86_64 | .aarch64`
- `JitEntry`: exported symbol `(name, offset)` within `.text`
- `JitImage`: `{ arch, text, entries, digest }` with domain-separated pure 64-bit FNV-1a `digest`
- `JitImage.entry?`, `JitImage.verifyDigest`, `JitImage.ofObj`, `JitImage.toObj`

Per-ISA lowering constructors and specs (`ofAmd64` / `ofAmd64_spec`, `ofArm64` / `ofArm64_spec`)
live in `LeanQbe/T/{Amd64,Arm64}/Asm/JitImage.lean` to preserve the cross-ISA import firewall.
-/

set_option autoImplicit false

namespace LeanQbe.T.Asm

/-! ## 1. Pure 64-Bit FNV-1a Digest -/

/-- Standard 64-bit FNV-1a offset basis (`14695981039346656037`). -/
@[expose] public def fnv1a64OffsetBasis : UInt64 := 0xcbf29ce484222325

/-- Standard 64-bit FNV-1a prime (`1099511628211`). -/
@[expose] public def fnv1a64Prime : UInt64 := 0x00000100000001b3

/-- Single-byte 64-bit FNV-1a step. -/
@[expose] public def fnv1a64Step (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * fnv1a64Prime

/-- Fold a `ByteArray` through 64-bit FNV-1a starting from `init`. -/
@[expose] public def fnv1a64ByteArray (bs : ByteArray)
    (init : UInt64 := fnv1a64OffsetBasis) : UInt64 :=
  bs.foldl fnv1a64Step init

/-- Standard pure 64-bit FNV-1a hash of `bs`. -/
@[expose] public def fnv1a64 (bs : ByteArray) : UInt64 :=
  fnv1a64ByteArray bs fnv1a64OffsetBasis

/-- Fold a little-endian 64-bit word through 64-bit FNV-1a. -/
@[expose] public def fnv1a64U64LE (h : UInt64) (v : UInt64) : UInt64 :=
  let h := fnv1a64Step h v.toUInt8
  let h := fnv1a64Step h (v >>> 8).toUInt8
  let h := fnv1a64Step h (v >>> 16).toUInt8
  let h := fnv1a64Step h (v >>> 24).toUInt8
  let h := fnv1a64Step h (v >>> 32).toUInt8
  let h := fnv1a64Step h (v >>> 40).toUInt8
  let h := fnv1a64Step h (v >>> 48).toUInt8
  fnv1a64Step h (v >>> 56).toUInt8

/-! ## 2. `JitArch`, `JitEntry`, and `JitImage` -/

/-- Target CPU architecture for a `JitImage`. -/
public inductive JitArch where
  | x86_64
  | aarch64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Convert an `ElfMach` to a `JitArch`. -/
@[expose] public def JitArch.ofElfMach : ElfMach → JitArch
  | .x86_64 => .x86_64
  | .aarch64 => .aarch64

/-- Convert a `JitArch` to an `ElfMach`. -/
@[expose] public def JitArch.toElfMach : JitArch → ElfMach
  | .x86_64 => .x86_64
  | .aarch64 => .aarch64

/-- Domain-separation tag byte for `JitArch` inside `JitImage.computeDigest`. -/
@[expose] public def JitArch.tagByte : JitArch → UInt8
  | .x86_64 => 0x01
  | .aarch64 => 0x02

/-- Named entry point at byte offset `offset` within `JitImage.text`. -/
public structure JitEntry where
  name : String
  offset : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Self-contained, relocation-free executable `.text` image with verified FNV-1a digest. -/
public structure JitImage where
  arch : JitArch
  text : ByteArray
  entries : List JitEntry
  digest : UInt64
  deriving BEq, Inhabited

/-- Domain-separated pure 64-bit FNV-1a digest committing to `arch`, `text`, and `entries`. -/
@[expose] public def JitImage.computeDigest (arch : JitArch) (text : ByteArray)
    (entries : List JitEntry) : UInt64 :=
  let h0 := fnv1a64Step fnv1a64OffsetBasis arch.tagByte
  let h1 := fnv1a64U64LE h0 (UInt64.ofNat text.size)
  let h2 := fnv1a64ByteArray text h1
  let h3 := fnv1a64U64LE h2 (UInt64.ofNat entries.length)
  entries.foldl (init := h3) fun acc e =>
    let nameBytes := e.name.toUTF8
    let acc := fnv1a64U64LE acc (UInt64.ofNat nameBytes.size)
    let acc := fnv1a64ByteArray nameBytes acc
    fnv1a64U64LE acc (UInt64.ofNat e.offset)

/-- Construct a `JitImage` with its canonical `computeDigest`. -/
@[expose] public def JitImage.mkChecked (arch : JitArch) (text : ByteArray)
    (entries : List JitEntry) : JitImage :=
  { arch, text, entries, digest := JitImage.computeDigest arch text entries }

/-- Check that `img.digest` matches `JitImage.computeDigest img.arch img.text img.entries`. -/
@[expose] public def JitImage.verifyDigest (img : JitImage) : Bool :=
  img.digest == JitImage.computeDigest img.arch img.text img.entries

/-- Look up the `.text` byte offset of exported entry symbol `name`. -/
@[expose] public def JitImage.entry? (img : JitImage) (name : String) : Option Nat :=
  (img.entries.find? (·.name == name)).map (·.offset)

/-- Decidable check that all entry symbol names in `es` are pairwise distinct. -/
@[expose] public def entriesNamesNodup : List JitEntry → Bool
  | [] => true
  | e :: rest => !rest.any (·.name == e.name) && entriesNamesNodup rest

/-- Validate entry invariants shared by `ofAmd64`, `ofArm64`, and `ofObj`. -/
@[expose] public def JitImage.checkEntries (globals : List String)
    (entries : List JitEntry) (textSize : Nat) : Except String Unit :=
  if globals.isEmpty then
    .error "JitImage: empty entry symbol list"
  else if entries.isEmpty then
    .error "JitImage: no global entry symbols found"
  else if !entries.all (fun e => !e.name.isEmpty && e.offset ≤ textSize) then
    .error "JitImage: invalid entry symbol name or out-of-bounds offset"
  else if !entriesNamesNodup entries then
    .error "JitImage: duplicate entry symbol name"
  else if !globals.all (fun g => entries.any (·.name == g)) then
    .error "JitImage: missing requested entry symbol"
  else
    .ok ()

/-- Parse a relocation-free `JitImage` from a little-endian ELF64 `ET_REL` `.o` byte array
using `Elf64Read.readObj`. Rejects non-empty `.rela.text`, undefined symbols, non-empty
`.rodata`, missing globals, out-of-bounds offsets, and duplicate global names. -/
@[expose] public def JitImage.ofObj (bytes : ByteArray) : Except String JitImage :=
  match readObj bytes with
  | .error e => .error e
  | .ok obj =>
    if obj.relocCount != 0 then
      .error s!"JitImage.ofObj: non-empty .rela.text ({obj.relocCount} relocation(s))"
    else if !obj.undefSyms.isEmpty then
      .error s!"JitImage.ofObj: unresolved undefined symbol(s): {obj.undefSyms}"
    else if !obj.rodata.isEmpty then
      .error
        s!"JitImage.ofObj: non-empty .rodata ({obj.rodata.size}B) unsupported in .text JIT image"
    else
      let entries := obj.syms.filterMap fun s =>
        if s.isGlobal then some { name := s.name, offset := s.textOff } else none
      if entries.isEmpty then
        .error "JitImage.ofObj: no global entry symbols in ELF64 object"
      else if !entries.all (fun e => !e.name.isEmpty && e.offset ≤ obj.text.size) then
        .error "JitImage.ofObj: invalid entry symbol name or out-of-bounds offset"
      else if !entriesNamesNodup entries then
        .error "JitImage.ofObj: duplicate global entry symbol"
      else
        .ok (JitImage.mkChecked (JitArch.ofElfMach obj.mach) obj.text entries)

/-- Serialize a `JitImage` into a relocation-free little-endian ELF64 `ET_REL` `.o` image. -/
@[expose] public def JitImage.toObj (img : JitImage) : Except String ByteArray :=
  let mapSyms : List ElfMapSym :=
    match img.arch with
    | .x86_64 => []
    | .aarch64 => [{ name := "$x", textOff := 0 }]
  let syms : List ElfSymDef := img.entries.map fun e =>
    { name := e.name, textOff := e.offset, isGlobal := true, isDefined := true }
  serializeElf64 {
    mach := img.arch.toElfMach
    text := img.text
    textAlign := match img.arch with | .x86_64 => 16 | .aarch64 => 8
    syms
    mapSyms
    relocs := []
    emitTextSectionSym := true
  }

/-! ## 3. Constructive Soundness Theorems (`<= std3`) -/

public theorem JitArch.ofElfMach_toElfMach (a : JitArch) :
    JitArch.ofElfMach (JitArch.toElfMach a) = a := by
  cases a <;> rfl

public theorem JitArch.toElfMach_ofElfMach (m : ElfMach) :
    JitArch.toElfMach (JitArch.ofElfMach m) = m := by
  cases m <;> rfl

public theorem JitImage.verifyDigest_mkChecked (arch : JitArch) (text : ByteArray)
    (entries : List JitEntry) :
    (JitImage.mkChecked arch text entries).verifyDigest = true := by
  simp [JitImage.mkChecked, JitImage.verifyDigest]

public theorem JitImage.verifyDigest_eq_true_iff (img : JitImage) :
    img.verifyDigest = true ↔
      img.digest = JitImage.computeDigest img.arch img.text img.entries := by
  simp [JitImage.verifyDigest]

public theorem entriesNamesNodup_find?_eq_some :
    ∀ (es : List JitEntry), entriesNamesNodup es = true →
      ∀ e ∈ es, es.find? (·.name == e.name) = some e
  | [], _, _, hm => nomatch hm
  | x :: rest, hnd, e, hm => by
    simp only [entriesNamesNodup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    rcases List.mem_cons.mp hm with rfl | hmem
    · simp [List.find?]
    · have hne : (x.name == e.name) = false := by
        by_cases heq : x.name = e.name
        · have hany : rest.any (·.name == x.name) = true :=
            List.any_eq_true.mpr ⟨e, hmem, beq_iff_eq.mpr heq.symm⟩
          rw [hany] at hnd
          cases hnd.1
        · exact beq_false_of_ne heq
      simp only [List.find?, hne]
      exact entriesNamesNodup_find?_eq_some rest hnd.2 e hmem

public theorem JitImage.entry?_mem (img : JitImage) (name : String) (off : Nat)
    (h : img.entry? name = some off) :
    ⟨name, off⟩ ∈ img.entries := by
  unfold JitImage.entry? at h
  cases hf : img.entries.find? (·.name == name) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have hnm : e.name = name := beq_iff_eq.mp hpred
    rcases e with ⟨enm, eoff⟩
    dsimp only at h hnm
    subst h; subst hnm
    exact hmem

public theorem JitImage.entry?_of_mem (img : JitImage)
    (hnd : entriesNamesNodup img.entries = true) (e : JitEntry) (hm : e ∈ img.entries) :
    img.entry? e.name = some e.offset := by
  unfold JitImage.entry?
  rw [entriesNamesNodup_find?_eq_some img.entries hnd e hm]
  rfl

public theorem JitImage.checkEntries_spec (globals : List String)
    (entries : List JitEntry) (textSize : Nat)
    (h : JitImage.checkEntries globals entries textSize = .ok ()) :
    globals ≠ [] ∧ entries ≠ [] ∧
    entriesNamesNodup entries = true ∧
    (∀ e ∈ entries, !e.name.isEmpty = true ∧ e.offset ≤ textSize) ∧
    (∀ g ∈ globals, ∃ e ∈ entries, e.name = g) := by
  unfold JitImage.checkEntries at h
  split at h; · cases h
  next hgne =>
    split at h; · cases h
    next hene =>
      split at h; · cases h
      next hall =>
        split at h; · cases h
        next hnd =>
          split at h; · cases h
          next hcov =>
            have hg : globals ≠ [] := fun h0 => by simp [h0] at hgne
            have he : entries ≠ [] := fun h0 => by simp [h0] at hene
            have hnd' : entriesNamesNodup entries = true := by
              cases h0 : entriesNamesNodup entries with
              | true => rfl
              | false => simp [h0] at hnd
            have hall' : entries.all (fun e => !e.name.isEmpty && e.offset ≤ textSize) = true := by
              cases h0 : entries.all (fun e => !e.name.isEmpty && e.offset ≤ textSize) with
              | true => rfl
              | false => simp [h0] at hall
            have hcov' : globals.all (fun g => entries.any (·.name == g)) = true := by
              cases h0 : globals.all (fun g => entries.any (·.name == g)) with
              | true => rfl
              | false => simp [h0] at hcov
            refine ⟨hg, he, hnd', ?_, ?_⟩
            · intro e hm
              have hp := List.all_eq_true.mp hall' e hm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
              exact hp
            · intro g hm
              have hp := List.all_eq_true.mp hcov' g hm
              rcases List.any_eq_true.mp hp with ⟨e, hem, heq⟩
              exact ⟨e, hem, beq_iff_eq.mp heq⟩

/-- Soundness specification of `JitImage.ofObj`: every accepted image comes from a validated
relocation-free ELF64 `ET_REL` object with empty `.rodata`, `0` undefined symbols, matching
`arch`/`text`, verified FNV-1a digest, and well-formed global entry points. -/
public theorem JitImage.ofObj_spec (bytes : ByteArray) (img : JitImage)
    (h : JitImage.ofObj bytes = .ok img) :
    ∃ obj,
      readObj bytes = .ok obj ∧
      obj.relocCount = 0 ∧
      obj.undefSyms = [] ∧
      obj.rodata.isEmpty = true ∧
      img.arch = JitArch.ofElfMach obj.mach ∧
      img.text = obj.text ∧
      img.entries ≠ [] ∧
      entriesNamesNodup img.entries = true ∧
      img.verifyDigest = true ∧
      (∀ e ∈ img.entries,
        !e.name.isEmpty = true ∧ e.offset ≤ img.text.size ∧
        img.entry? e.name = some e.offset ∧
        ∃ s ∈ obj.syms, s.isGlobal = true ∧ s.name = e.name ∧ s.textOff = e.offset) := by
  unfold JitImage.ofObj at h
  cases ho : readObj bytes with
  | error _ => rw [ho] at h; cases h
  | ok obj =>
    rw [ho] at h; dsimp only at h
    split at h; · cases h
    next hrc =>
      split at h; · cases h
      next hu =>
        split at h; · cases h
        next hro =>
          split at h; · cases h
          next hene =>
            split at h; · cases h
            next hall =>
              split at h; · cases h
              next hnd =>
                simp only [Except.ok.injEq] at h
                subst h
                have hrc0 : obj.relocCount = 0 := by simpa [bne_iff_ne] using hrc
                have hu0 : obj.undefSyms = [] := by
                  cases h0 : obj.undefSyms with
                  | nil => rfl
                  | cons _ _ => simp [h0] at hu
                have hro0 : obj.rodata.isEmpty = true := by
                  cases h0 : obj.rodata.isEmpty with
                  | true => rfl
                  | false => simp [h0] at hro
                let entries := obj.syms.filterMap fun s =>
                  if s.isGlobal then some { name := s.name, offset := s.textOff : JitEntry }
                  else none
                have he0 : entries ≠ [] := fun h0 => by simp [entries, h0] at hene
                have hnd0 : entriesNamesNodup entries = true := by
                  cases h0 : entriesNamesNodup entries with
                  | true => rfl
                  | false => simp [entries, h0] at hnd
                have hall0 : entries.all
                    (fun e => !e.name.isEmpty && e.offset ≤ obj.text.size) = true := by
                  cases h0 : entries.all (fun e => !e.name.isEmpty && e.offset ≤ obj.text.size) with
                  | true => rfl
                  | false => simp [entries, h0] at hall
                refine ⟨obj, rfl, hrc0, hu0, hro0, rfl, rfl, he0, hnd0,
                  JitImage.verifyDigest_mkChecked _ _ _, ?_⟩
                intro e hem
                have hp := List.all_eq_true.mp hall0 e hem
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
                have hent := JitImage.entry?_of_mem
                  (JitImage.mkChecked (JitArch.ofElfMach obj.mach) obj.text entries) hnd0 e hem
                have hsym : ∃ s ∈ obj.syms,
                    s.isGlobal = true ∧ s.name = e.name ∧ s.textOff = e.offset := by
                  rcases List.mem_filterMap.mp hem with ⟨s, hsMem, hsEq⟩
                  by_cases hg : s.isGlobal = true
                  · simp only [hg, ↓reduceIte, Option.some.injEq] at hsEq
                    exact ⟨s, hsMem, hg, by rw [← hsEq], by rw [← hsEq]⟩
                  · simp [hg] at hsEq
                exact ⟨hp.1, hp.2, hent, hsym⟩

end LeanQbe.T.Asm

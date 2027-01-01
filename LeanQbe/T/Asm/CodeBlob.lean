module

public import LeanQbe.T.CodeLayout

/-!
# Target-Neutral `CodeBlob`, `RelaxChoices` & `AsmArch` Abstraction

Minimal, relocation-free executable code container (`CodeBlob`, entry at offset `0`, `0` relocs)
parameterized by `RelaxChoices` (default `allRel32` for fixed-width branches, cleanly extensible to
future `rel8` choice vectors) and target-generic `AsmArch` / `CodeBlobRefinesProg`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Asm

/-! ## 1. Architecture Tag & Pure 64-Bit FNV-1a Digest -/

/-- Target CPU architecture for a `CodeBlob`. -/
inductive Arch where
  | x86_64
  | aarch64
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Domain-separation tag byte for `Arch`. -/
@[expose] def Arch.tagByte : Arch → UInt8
  | .x86_64 => 0x01
  | .aarch64 => 0x02

/-- Decode `Arch` from its tag byte. -/
@[expose] def Arch.ofTagByte? : UInt8 → Option Arch
  | 0x01 => some .x86_64
  | 0x02 => some .aarch64
  | _ => none

/-- ELF64 `e_machine` value (`62` = `EM_X86_64`, `183` = `EM_AARCH64`). -/
@[expose] def Arch.elfMachine : Arch → Nat
  | .x86_64 => 62
  | .aarch64 => 183

@[expose] def cbFnv1a64OffsetBasis : UInt64 := 0xcbf29ce484222325
@[expose] def cbFnv1a64Prime : UInt64 := 0x00000100000001b3

@[expose] def cbFnv1a64Step (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * cbFnv1a64Prime

@[expose] def cbFnv1a64ByteArray (bs : ByteArray)
    (init : UInt64 := cbFnv1a64OffsetBasis) : UInt64 :=
  bs.foldl cbFnv1a64Step init

@[expose] def cbFnv1a64 (bs : ByteArray) : UInt64 :=
  cbFnv1a64ByteArray bs cbFnv1a64OffsetBasis

@[expose] def cbFnv1a64U64LE (h : UInt64) (v : UInt64) : UInt64 :=
  let h := cbFnv1a64Step h v.toUInt8
  let h := cbFnv1a64Step h (v >>> 8).toUInt8
  let h := cbFnv1a64Step h (v >>> 16).toUInt8
  let h := cbFnv1a64Step h (v >>> 24).toUInt8
  let h := cbFnv1a64Step h (v >>> 32).toUInt8
  let h := cbFnv1a64Step h (v >>> 40).toUInt8
  let h := cbFnv1a64Step h (v >>> 48).toUInt8
  cbFnv1a64Step h (v >>> 56).toUInt8

/-! ## 2. `CodeBlob` Container & `.bin` Serializer / Reader -/

/-- Closed, relocation-free code image with entry at byte offset `0`. -/
structure CodeBlob where
  arch : Arch
  bytes : ByteArray
  digest : UInt64
  deriving Repr, BEq, Inhabited

/-- Domain-separated FNV-1a digest committing to `arch` and `bytes`. -/
@[expose] def CodeBlob.computeDigest (arch : Arch) (bytes : ByteArray) : UInt64 :=
  let h0 := cbFnv1a64Step cbFnv1a64OffsetBasis arch.tagByte
  let h1 := cbFnv1a64U64LE h0 (UInt64.ofNat bytes.size)
  cbFnv1a64ByteArray bytes h1

/-- Construct a `CodeBlob` with its canonical `computeDigest`. -/
@[expose] def CodeBlob.mkChecked (arch : Arch) (bytes : ByteArray) : CodeBlob :=
  { arch, bytes, digest := CodeBlob.computeDigest arch bytes }

/-- Check that `blob.digest` matches `CodeBlob.computeDigest blob.arch blob.bytes`. -/
@[expose] def CodeBlob.verifyDigest (blob : CodeBlob) : Bool :=
  blob.digest == CodeBlob.computeDigest blob.arch blob.bytes

@[expose] def cbPushU64LE (buf : ByteArray) (v : UInt64) : ByteArray :=
  let n := v.toNat
  (List.range 8).foldl (fun b k => b.push (UInt8.ofNat ((n >>> (8 * k)) &&& 0xff))) buf

@[expose] def cbReadU64LE (bs : ByteArray) (off : Nat) : UInt64 :=
  (List.range 8).foldl
    (fun acc k => acc ||| (bs.get! (off + k)).toUInt64 <<< UInt64.ofNat (8 * k)) 0

/-- Serialize `blob` with a 24-byte `LQCB` header (`"LQCB"` + arch + 3B pad + size + digest). -/
@[expose] def CodeBlob.toBin (blob : CodeBlob) : ByteArray :=
  let hdr := #[0x4c, 0x51, 0x43, 0x42, blob.arch.tagByte, 0, 0, 0].foldl ByteArray.push .empty
  let hdr := cbPushU64LE (cbPushU64LE hdr (UInt64.ofNat blob.bytes.size)) blob.digest
  hdr ++ blob.bytes

/-- Deserialize a `CodeBlob` from raw `.bin` bytes, verifying magic, length, and digest. -/
@[expose] def CodeBlob.ofBin (raw : ByteArray) : Except String CodeBlob := do
  if raw.size < 24 then
    throw "CodeBlob.ofBin: truncated header"
  if raw.get! 0 != 0x4c || raw.get! 1 != 0x51 || raw.get! 2 != 0x43 || raw.get! 3 != 0x42 then
    throw "CodeBlob.ofBin: invalid LQCB magic"
  let some arch := Arch.ofTagByte? (raw.get! 4)
    | throw "CodeBlob.ofBin: unknown arch tag"
  let sz := (cbReadU64LE raw 8).toNat
  let dig := cbReadU64LE raw 16
  if raw.size != 24 + sz then
    throw s!"CodeBlob.ofBin: size mismatch (expected {24 + sz}, got {raw.size})"
  let bytes := raw.extract 24 raw.size
  let blob : CodeBlob := { arch, bytes, digest := dig }
  if !blob.verifyDigest then
    throw "CodeBlob.ofBin: FNV-1a digest mismatch"
  pure blob

/-! ## 3. `RelaxChoices` & Target-Generic `AsmArch` Abstraction -/

/-- Branch-relaxation / alignment choice vector parameterizing verified assemblers.
Defaults to `allRel32` (fixed-width `rel32` branches, zero loop-alignment padding). -/
structure RelaxChoices where
  shortBranches : Array Bool := #[]
  alignLoopHeaders : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

@[expose] def RelaxChoices.allRel32 : RelaxChoices :=
  { shortBranches := #[], alignLoopHeaders := false }

@[expose] def RelaxChoices.isShortBranch (rc : RelaxChoices) (idx : Nat) : Bool :=
  rc.shortBranches.getD idx false

/-- Target-neutral instruction-decode relation type over `Kraken.Label` environments. -/
abbrev DecodeRelType (Instr : Type) : Type :=
  List UInt8 → Nat → Instr → Int64 → (Kraken.Label → Int64) → Prop

/-- Target-generic assembler interface instantiated by `Amd64.AsmV2` and `Arm64.AsmV2`. -/
structure AsmArch (Instr Const : Type) where
  arch : Arch
  maxInsnSize : Nat
  DecodeRel : DecodeRelType Instr
  evalWord : Nat → Const → Option (List UInt8)
  assemble : RelaxChoices → Kraken.Program Instr Const → Except String CodeBlob

/-- Target-generic code-image refinement invariant connecting `CodeBlob` bytes to a
`Kraken.LayoutSpec` and `DecodeRel` at every directive index. -/
@[expose] def CodeBlobRefinesProg {Instr Const : Type}
    (DecodeRel : DecodeRelType Instr)
    (maxInsnSize : Nat)
    (evalWord : Nat → Const → Option (List UInt8))
    (labelsOf : Kraken.Executable Instr Const → Kraken.Label → Int64)
    (prog : Kraken.Program Instr Const)
    (layout : Kraken.LayoutSpec Instr Const)
    (blob : CodeBlob) : Prop :=
  let exe := layout.apply prog
  blob.bytes.size = exe.sizeBefore prog.length ∧
  exe.sizeBefore prog.length < 2 ^ 64 ∧
  ∀ (i : Nat) (hi : i < prog.length),
    let off := exe.sizeBefore i
    let sz := layout.size prog[i] i
    let pc := exe.addrOf i
    let slice := blob.bytes.extract off (off + sz)
    match prog[i] with
    | .label _ => sz = 0
    | .byteArray bs => slice.data.toList = bs.data.toList
    | .word n e => ∃ bs, evalWord n e = some bs ∧ slice.data.toList = bs
    | .instr inst =>
      1 ≤ sz ∧ sz ≤ maxInsnSize ∧
      ∀ tail : List UInt8,
        DecodeRel (slice.data.toList ++ tail) sz inst pc (labelsOf exe)
    | .align _ _ | .nop _ | .nops _ => False

end LeanQbe.T.Asm

namespace LeanQbe.T.Asm

theorem CodeBlob.verifyDigest_mkChecked (arch : Arch) (bytes : ByteArray) :
    (CodeBlob.mkChecked arch bytes).verifyDigest = true := by
  simp [CodeBlob.mkChecked, CodeBlob.verifyDigest]

theorem CodeBlob.verifyDigest_eq_true_iff (blob : CodeBlob) :
    blob.verifyDigest = true ↔ blob.digest = CodeBlob.computeDigest blob.arch blob.bytes := by
  simp [CodeBlob.verifyDigest]

theorem CodeBlob.eq_of_parts {b₁ b₂ : CodeBlob}
    (h1 : b₁.verifyDigest = true) (h2 : b₂.verifyDigest = true)
    (harch : b₁.arch = b₂.arch) (hbytes : b₁.bytes = b₂.bytes) : b₁ = b₂ := by
  cases b₁; cases b₂
  simp only [CodeBlob.verifyDigest_eq_true_iff] at h1 h2
  dsimp only at harch hbytes
  subst harch; subst hbytes
  congr
  exact h1.trans h2.symm

theorem CodeBlobRefinesProg.mono {Instr Const : Type}
    {D₁ D₂ : DecodeRelType Instr}
    (himpl : ∀ bs sz inst pc labels, D₁ bs sz inst pc labels → D₂ bs sz inst pc labels)
    {maxSz : Nat} {evalW : Nat → Const → Option (List UInt8)}
    {labelsOf : Kraken.Executable Instr Const → Kraken.Label → Int64}
    {prog : Kraken.Program Instr Const} {layout : Kraken.LayoutSpec Instr Const} {blob : CodeBlob}
    (h : CodeBlobRefinesProg D₁ maxSz evalW labelsOf prog layout blob) :
    CodeBlobRefinesProg D₂ maxSz evalW labelsOf prog layout blob := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  have hcur := h.2.2 i hi
  cases hd : prog[i] with
  | label _ => simpa only [hd] using hcur
  | byteArray _ => simpa only [hd] using hcur
  | word _ _ => simpa only [hd] using hcur
  | align _ _ | nop _ | nops _ => simp only [hd] at hcur
  | instr _ =>
    simp only [hd] at hcur ⊢
    exact ⟨hcur.1, hcur.2.1, fun tail => himpl _ _ _ _ _ (hcur.2.2 tail)⟩

/-- Any program refined by a `CodeBlob` contains no `.align`, `.nop`, or `.nops` directives. -/
theorem CodeBlobRefinesProg.noPseudo {Instr Const : Type}
    {D : DecodeRelType Instr} {maxSz : Nat} {evalW : Nat → Const → Option (List UInt8)}
    {labelsOf : Kraken.Executable Instr Const → Kraken.Label → Int64}
    {prog : Kraken.Program Instr Const} {layout : Kraken.LayoutSpec Instr Const} {blob : CodeBlob}
    (h : CodeBlobRefinesProg D maxSz evalW labelsOf prog layout blob) (k : Nat) :
    (∀ a p, prog[k]? ≠ some (.align a p)) ∧
    (∀ sz, prog[k]? ≠ some (.nop sz)) ∧
    (∀ n, prog[k]? ≠ some (.nops n)) := by
  refine ⟨fun a p hk => ?_, fun sz hk => ?_, fun n hk => ?_⟩ <;>
  · obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hk
    have hcur := h.2.2 k hlt
    rw [heq] at hcur
    exact hcur

end LeanQbe.T.Asm

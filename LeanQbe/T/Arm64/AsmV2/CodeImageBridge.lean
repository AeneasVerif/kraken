module

public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Native.VerifiedImage
public import LeanQbe.T.Asm.CodeBlob
public import LeanQbe.T.Arm64.AsmV2.Sound
public import LeanQbe.T.Arm64.Targ
import Std.Data.HashMap.Lemmas

/-!
# Official Arm `ISA_A64_xml` `CodeImage` Builder & `CodeBlobRefinesProg` Bridge

Pure, arch-isolated (`0` x86-64, `0` legacy `Arm64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`)
code-loading bridge from `LeanQbe.T.Arm64.AsmV2` (`assembleArm64`, `Arm64CodeBlob`, `148` official
Arm `ISA_A64_xml` `<regdiagram>` rows) to `LeanQbe.T.Native.CodeImage`, `CodeBlobRefinesProg`,
`Arm64V2AlignedCodeLoaded`, and `Arm64V2PageCodeLoaded`:
1. `ArmXmlKrakenNoPageDecodeRel` (`baseAddr % 4 = 0`), `ArmXmlKrakenPageDecodeRel`
   (`baseAddr % 4096 = 0`), `mkArm64V2Layout`, `mkArm64V2Host`, `arm64NopInstr`.
2. `assembleArm64CodeImage` & `assembleArm64CodeImage_spec` (zero ELF, zero handwritten `Decode`).
3. Layout uniformity (`arm64V2Layout_sizeBefore_eq_sum`), `assembleArm64_codeBlob_refines`,
   `Arm64V2AlignedCodeLoaded`, `arm64V2HostOfBuild`, and `arm64V2HostOfBuild_loaded_aligned`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AsmV2.NativeBridge

open Std
open Kraken (Labels Layout)
open Kraken.AArch64
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Native

/-- Canonical 64-bit NOP `Instr` (`{ width := .W64, op := .NOP }`). -/
public abbrev arm64NopInstr : Instr := ⟨.W64, .NOP⟩

/-- Decode the first 4 little-endian bytes of `bs` into a 32-bit A64 instruction word. -/
@[expose] public def armDecodeWordList (bs : List UInt8) : Option (BitVec 32) :=
  List.casesOn bs none fun b0 t1 =>
    List.casesOn t1 none fun b1 t2 =>
      List.casesOn t2 none fun b2 t3 =>
        List.casesOn t3 none fun b3 _ =>
          some (BitVec.ofNat 32
            (b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24)))

/-- AArch64 decode relations of a loaded image: indexed by the load address, the layout's
image-relative label offsets, and the image-relative offsets of literal-pool constants. -/
public abbrev Arm64V2DecodeRel : Type :=
  Int64 → (String → Option Nat) → (UInt64 → Option Nat) →
    LeanQbe.T.Asm.DecodeRelType Instr

/-- **Internal / Claims-compatibility-only** unaligned external-ISA decode relation grounded in
the `148` official Arm `ISA_A64_xml` `<regdiagram>` rows (`ArmXmlSpec.decodeWord`) and
`ArmMatchesKraken` against `Kraken.AArch64.Instr`. -/
@[expose] public def ArmXmlKrakenDecodeRel : Arm64V2DecodeRel :=
  fun baseAddr labelsNat poolAddr bs sz ins pc labels =>
    sz = 4 ∧
    ∃ (w : BitVec 32) (dec : ArmXmlDecoded) (pcOff : Nat),
      armDecodeWordList bs = some w ∧
      decodeWord w = some dec ∧
      pc = baseAddr + Int64.ofNat pcOff ∧
      (∀ sym off, labelsNat sym = some off → labels sym = baseAddr + Int64.ofNat off) ∧
      ArmMatchesKraken dec ins pcOff labelsNat poolAddr

/-- Non-page-relative external-ISA decode relation: enforces mandatory AArch64 4-byte base
alignment (`baseAddr % 4 = 0`, Arm ARM §D1.10.2) and rules out `ADRP (.label _)` and
`ADD :lo12:(.label _)`, so hardware execution matches at every 4-byte-aligned `baseAddr`. -/
@[expose] public def ArmXmlKrakenNoPageDecodeRel : Arm64V2DecodeRel :=
  fun baseAddr labelsNat poolAddr bs sz ins pc labels =>
    baseAddr.toUInt64.toNat % 4 = 0 ∧
    noPageRelInstr ins = true ∧
    ArmXmlKrakenDecodeRel baseAddr labelsNat poolAddr bs sz ins pc labels

/-- 4 KiB page-aligned external-ISA decode relation: enforces `baseAddr % 4096 = 0` and uses
`ArmMatchesKrakenPage` so `ADRP (.label _)` and `ADD :lo12:(.label _)` page-relative label
resolution is hardware-sound. -/
@[expose] public def ArmXmlKrakenPageDecodeRel : Arm64V2DecodeRel :=
  fun baseAddr labelsNat poolAddr bs sz ins pc labels =>
    baseAddr.toUInt64.toNat % 4096 = 0 ∧
    sz = 4 ∧
    ∃ (w : BitVec 32) (dec : ArmXmlDecoded) (pcOff : Nat),
      armDecodeWordList bs = some w ∧
      decodeWord w = some dec ∧
      pc = baseAddr + Int64.ofNat pcOff ∧
      (∀ sym off, labelsNat sym = some off → labels sym = baseAddr + Int64.ofNat off) ∧
      ArmMatchesKrakenPage dec ins pcOff labelsNat poolAddr

private theorem noPageRelInstr_of_add_adrp {ins : Instr}
    (hAdd : ∀ {w} rd rn rhs, ins = ⟨w, .ADD_e rd rn rhs⟩ →
      noPageRelInstr ⟨w, .ADD_e rd rn rhs⟩ = true)
    (hAdrp : ∀ dst tgt, ins = ⟨.W64, .ADRP dst tgt⟩ →
      noPageRelInstr ⟨.W64, .ADRP dst tgt⟩ = true) :
    noPageRelInstr ins = true :=
  @Operation.casesOn (fun w op => ins = ⟨w, op⟩ → noPageRelInstr ⟨w, op⟩ = true)
    ins.operation_size ins.operation
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun rd rn rhs h => hAdd rd rn rhs h)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun dst tgt h => hAdrp dst tgt h)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl

/-- Any instruction accepted by `encodeInstr` with `resolvePage? := none` avoids 4 KiB
page-relative label resolution (`ADRP (.label _)` and `ADD :lo12:(.label _)`). -/
public theorem noPageRelInstr_of_encodeInstr_none
    {resolveLabel : String → Except String Int}
    {resolvePool : ConstExpr → Except String Int}
    {ins : Instr} {w : BitVec 32}
    (h : encodeInstr resolveLabel resolvePool ins none = .ok w) :
    noPageRelInstr ins = true :=
  noPageRelInstr_of_add_adrp
    (fun _ _ rhs heq => by
      subst heq
      cases rhs with
      | ext _ => rfl
      | imm im =>
        rcases im with ⟨imm, sh⟩
        cases imm with
        | lo12 inner =>
          cases inner with
          | label _ => cases sh <;> cases h
          | _ => rfl
        | _ => rfl)
    (fun _ tgt heq => by
      subst heq
      cases tgt with
      | label _ => cases h
      | _ => rfl)

/-- Any instruction satisfying non-page-relative `ArmMatchesKraken` satisfies
`noPageRelInstr ins = true`. -/
public theorem noPageRelInstr_of_armMatchesKraken
    {dec : ArmXmlDecoded} {ins : Instr} {pc : Nat}
    {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    (h : ArmMatchesKraken dec ins pc labels poolAddr) :
    noPageRelInstr ins = true :=
  noPageRelInstr_of_add_adrp
    (fun _ _ rhs heq => by
      subst heq
      cases rhs with
      | ext _ => rfl
      | imm im =>
        rcases im with ⟨imm, _⟩
        cases imm with
        | lo12 inner =>
          cases inner with
          | label _ => rcases h with ⟨_, _, _, _, _, _, hv, _⟩; cases hv
          | _ => rfl
        | _ => rfl)
    (fun _ tgt heq => by
      subst heq
      cases tgt with
      | label _ => exact False.elim h.2.2.2
      | _ => rfl)

/-- Upgrade `ArmXmlKrakenDecodeRel` at any 4-byte-aligned `baseAddr` to
`ArmXmlKrakenNoPageDecodeRel`. -/
public theorem ArmXmlKrakenNoPageDecodeRel_of_decodeRel
    {baseAddr : Int64} {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {bs : List UInt8} {sz : Nat} {ins : Instr} {pc : Int64}
    {labels : Kraken.Label → Int64}
    (hbase4 : baseAddr.toUInt64.toNat % 4 = 0)
    (h : ArmXmlKrakenDecodeRel baseAddr labelsNat poolAddr bs sz ins pc labels) :
    ArmXmlKrakenNoPageDecodeRel baseAddr labelsNat poolAddr bs sz ins pc labels := by
  rcases h with ⟨hsz, w, dec, pcOff, hw, hdec, hpc, hlbl, hm⟩
  exact ⟨hbase4, noPageRelInstr_of_armMatchesKraken hm,
    hsz, w, dec, pcOff, hw, hdec, hpc, hlbl, hm⟩

/-- `ArmXmlKrakenNoPageDecodeRel` rejects every non-4-byte-aligned load base (e.g. `0x400001`). -/
public theorem ArmXmlKrakenNoPageDecodeRel_rejects_unaligned
    {baseAddr : Int64} (hne : baseAddr.toUInt64.toNat % 4 ≠ 0)
    (labelsNat : String → Option Nat) (poolAddr : UInt64 → Option Nat)
    (bs : List UInt8) (sz : Nat) (ins : Instr) (pc : Int64)
    (labels : Kraken.Label → Int64) :
    ¬ ArmXmlKrakenNoPageDecodeRel baseAddr labelsNat poolAddr bs sz ins pc labels :=
  fun h => hne h.1

/-- Literal-pool soundness of image bytes `text`: every pool offset `poolAddr v = some a` names
eight in-bounds bytes of `text` that hold `v` in little-endian order. -/
@[expose] public def Arm64PoolSound (text : ByteArray) (poolAddr : UInt64 → Option Nat) : Prop :=
  ∀ v a, poolAddr v = some a → a + 8 ≤ text.size ∧ readU64LE text a = v

/-- Bytes of a data word `.word n e`: the `n`-byte little-endian encoding of the integer constant
`e`, for `n ∈ {1, 2, 4, 8}`. -/
@[expose] public def arm64EvalWord (n : Nat) (e : ConstExpr) : Option (List UInt8) :=
  if n != 1 && n != 2 && n != 4 && n != 8 then none
  else Except.casesOn (evalConstInt e) (fun _ => none) (fun v => some (Int.toBytes n v))

/-- Constant 4-byte-per-instruction `Kraken.LayoutSpec` for AArch64 starting at `baseAddr`. -/
@[expose, instance_reducible] public def mkArm64V2Layout (baseAddr : Int64) :
    Kraken.LayoutSpec Instr ConstExpr where
  start := baseAddr
  instrSize := fun _ => 4
  instrSize_pos := fun _ => Nat.succ_pos 3

/-- Construct a Kraken AArch64 `_root_.Host` from `prog`, `layout`, and `< 2^64` byte bound. -/
@[reducible, expose] public def mkArm64V2Host (prog : Program)
    (layout : Kraken.LayoutSpec Instr ConstExpr)
    (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64) :
    _root_.Host :=
  _root_.Host.ofLayout prog layout hsmall

/-- Label lookup function extracted from a Kraken AArch64 `Executable`. -/
@[expose] public def arm64LabelsOf (exe : Executable) : Kraken.Label → Int64 :=
  (Kraken.Executable.labels exe).label!

/-- Encode one 32-bit word as 4 little-endian bytes. -/
@[expose] public def u32ToLEBytes (w : BitVec 32) : ByteArray :=
  pushU32LE .empty w

/-- Encode one 64-bit value as 8 little-endian bytes. -/
@[expose] public def u64ToLEBytes (v : UInt64) : ByteArray :=
  pushU64LE .empty v

/-- Expand `RelaxChoices` NOP padding before each label in `dirs`. -/
public def expandArm64Nops (choices : RelaxChoices) (dirs : Program) : Program :=
  List.casesOn dirs [] fun d rest =>
    Kraken.Directive.casesOn d
      (fun _ => d :: expandArm64Nops choices rest)
      (fun l => List.replicate (choices.padNopsBeforeLabel l) (.instr arm64NopInstr) ++
        .label l :: expandArm64Nops choices rest)
      (fun _ => d :: expandArm64Nops choices rest)
      (fun _ _ => d :: expandArm64Nops choices rest)
      (fun _ _ => d :: expandArm64Nops choices rest)
      (fun _ => d :: expandArm64Nops choices rest)
      (fun _ => d :: expandArm64Nops choices rest)

/-- Alignment pad + deduplicated 8-byte literal-pool tail directives for `ablob`. -/
@[expose] public def arm64PoolTailDirs (ablob : Arm64CodeBlob) : Program :=
  (if ablob.needPadWord then [.byteArray (u32ToLEBytes 0#32)] else []) ++
  ablob.poolEntries.map fun v => .byteArray (u64ToLEBytes v)

/-- Full assembled AArch64 Kraken `Program` matching `ablob.bytes` byte-for-byte. -/
@[expose] public def arm64AssembledProg (choices : RelaxChoices) (dirs : Program)
    (ablob : Arm64CodeBlob) : Program :=
  expandArm64Nops choices dirs ++ arm64PoolTailDirs ablob

public theorem expandArm64Nops_default (dirs : Program) :
    expandArm64Nops {} dirs = dirs := by
  induction dirs with
  | nil => exact (List.append_nil _).symm
  | cons d rest ih =>
    cases d with
    | label l =>
      change List.replicate 0 _ ++ Kraken.Directive.label l :: expandArm64Nops {} rest =
        .label l :: rest
      exact congrArg (.label l :: ·) ih
    | instr i =>
      change Kraken.Directive.instr i :: expandArm64Nops {} rest = .instr i :: rest
      exact congrArg (.instr i :: ·) ih
    | byteArray b =>
      change Kraken.Directive.byteArray b :: expandArm64Nops {} rest = .byteArray b :: rest
      exact congrArg (.byteArray b :: ·) ih
    | word n e =>
      change Kraken.Directive.word n e :: expandArm64Nops {} rest = .word n e :: rest
      exact congrArg (.word n e :: ·) ih
    | align a p =>
      change Kraken.Directive.align a p :: expandArm64Nops {} rest = .align a p :: rest
      exact congrArg (.align a p :: ·) ih
    | nop sz =>
      change Kraken.Directive.nop sz :: expandArm64Nops {} rest = .nop sz :: rest
      exact congrArg (.nop sz :: ·) ih
    | nops n =>
      change Kraken.Directive.nops n :: expandArm64Nops {} rest = .nops n :: rest
      exact congrArg (.nops n :: ·) ih

private def lookupEntryAux (lbls : List (String × Nat)) (g : String) :
    Except String (String × Nat) :=
  Option.casesOn (lookupLabel lbls g)
    (Except.error s!"assembleArm64CodeImage: missing entry symbol '{g}'")
    (fun off => Except.ok (g, off))

/-- Build a validated, relocation-free AArch64 `CodeImage` directly from `dirs` via
`Arm64/AsmV2` (`assembleArm64`, grounded in 148 official Arm `ISA_A64_xml` rows, zero ELF). -/
public def assembleArm64CodeImage (choices : RelaxChoices) (globals : List String)
    (dirs : Program) : Except String CodeImage := do
  let ablob ← assembleArm64 dirs choices
  if !(ablob.bytes.size < 2 ^ 63) then
    throw "assembleArm64CodeImage: code image exceeds 2^63 bytes"
  let entries ← globals.mapM (lookupEntryAux ablob.labels)
  ({ arch := .aarch64, text := ablob.bytes, entries : CodeImage }).checkValid globals

private theorem mapM_entries_mem {lbls : List (String × Nat)} :
    ∀ (gs : List String) (es : List (String × Nat)),
      gs.mapM (lookupEntryAux lbls) = .ok es → ∀ e ∈ es, lookupLabel lbls e.1 = some e.2
  | [], es, h => by
    cases Except.ok.inj h; intro _ hm; cases hm
  | g :: gs, es, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    dsimp only [lookupEntryAux] at h
    cases hget : lookupLabel lbls g with
    | none => rw [hget] at h; cases h
    | some off =>
      rw [hget] at h; dsimp only at h
      cases htl : List.mapM (m := Except String) (lookupEntryAux lbls) gs with
      | error _ => rw [htl] at h; cases h
      | ok tl =>
        rw [htl] at h; cases Except.ok.inj h
        intro e hm
        exact (List.mem_cons.mp hm).elim (fun he => he ▸ hget) (mapM_entries_mem gs tl htl e)

public theorem assembleArm64CodeImage_spec (choices : RelaxChoices) (globals : List String)
    (dirs : Program) (img : CodeImage)
    (h : assembleArm64CodeImage choices globals dirs = .ok img) :
    ∃ (ablob : Arm64CodeBlob),
      assembleArm64 dirs choices = .ok ablob ∧
      ablob.bytes = img.text ∧
      img.arch = .aarch64 ∧ 0 < img.text.size ∧ img.text.size < 2 ^ 63 ∧
      (∀ e ∈ img.entries, lookupLabel ablob.labels e.1 = some e.2) ∧
      ∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off < img.text.size := by
  change Except.bind (assembleArm64 dirs choices) _ = .ok img at h
  cases ha : assembleArm64 dirs choices with
  | error _ => rw [ha] at h; cases h
  | ok ablob =>
    rw [ha] at h; dsimp only [Except.bind] at h
    cases hlt : decide (ablob.bytes.size < 2 ^ 63) with
    | false => rw [hlt] at h; cases h
    | true =>
      rw [hlt] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hsz : ablob.bytes.size < 2 ^ 63 := of_decide_eq_true hlt
      cases hm : globals.mapM (lookupEntryAux ablob.labels) with
      | error _ => rw [hm] at h; cases h
      | ok entries =>
        rw [hm] at h; dsimp only [bind, Except.bind] at h
        obtain ⟨heq, _, _, _, _, hcov⟩ := CodeImage.checkValid_spec _ _ _ h
        refine ⟨ablob, rfl, (congrArg CodeImage.text heq).symm,
          by rw [heq], by rwa [heq], by rwa [heq], ?_, fun g hg => by rw [heq]; exact hcov g hg⟩
        intro e he; rw [heq] at he; exact mapM_entries_mem globals entries hm e he

private theorem byteArray_toList_extract (bs : ByteArray) (lo hi : Nat) :
    (bs.extract lo hi).data.toList = (bs.data.toList.drop lo).take (hi - lo) := by
  apply List.ext_getElem
  · have h1 : (bs.extract lo hi).data.toList.length = (bs.extract lo hi).size := Array.length_toList
    have h2 : bs.data.toList.length = bs.size := Array.length_toList
    rw [h1, ByteArray.size_extract, List.length_take, List.length_drop, h2]
    cases Nat.le_total hi bs.size with
    | inl h => rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.sub_le_sub_right h lo)]
    | inr h => rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.sub_le_sub_right h lo)]
  · intro i h1 _
    have h1' : i < (bs.extract lo hi).size := by
      change i < (bs.extract lo hi).data.size; rwa [← Array.length_toList]
    have hget := ByteArray.getElem_extract h1'
    change (bs.extract lo hi)[i] = ((bs.data.toList.drop lo).take (hi - lo))[i]
    rw [hget, List.getElem_take, List.getElem_drop]; rfl

private theorem byteArray_size_eq_toList_length (a : ByteArray) :
    a.size = a.data.toList.length := by
  rw [Array.length_toList]; rfl

private theorem pushU32LE_data_toList (bs : ByteArray) (w : BitVec 32) :
    (pushU32LE bs w).data.toList = bs.data.toList ++ (u32ToLEBytes w).data.toList := by
  have he : (ByteArray.empty : ByteArray).data.toList = [] := rfl
  simp only [pushU32LE, u32ToLEBytes, ByteArray.push, Array.toList_push, List.append_assoc]
  rw [he, List.nil_append]

private theorem pushU64LE_data_toList (bs : ByteArray) (v : UInt64) :
    (pushU64LE bs v).data.toList = bs.data.toList ++ (u64ToLEBytes v).data.toList := by
  unfold pushU64LE u64ToLEBytes
  rw [pushU32LE_data_toList, pushU32LE_data_toList, List.append_assoc]; rfl

private theorem emitPool_data_toList (vals : List UInt64) (bs : ByteArray) :
    (emitPool vals bs).data.toList =
      bs.data.toList ++ (vals.flatMap fun v => (u64ToLEBytes v).data.toList) := by
  induction vals generalizing bs with
  | nil => exact (List.append_nil _).symm
  | cons v rest ih =>
    change (emitPool rest (pushU64LE bs v)).data.toList = _
    rw [ih, pushU64LE_data_toList, List.flatMap_cons, List.append_assoc]

private theorem u32ToLEBytes_size (w : BitVec 32) : (u32ToLEBytes w).size = 4 :=
  size_pushU32LE .empty w

private theorem u64ToLEBytes_size (v : UInt64) : (u64ToLEBytes v).size = 8 :=
  size_pushU64LE .empty v

private theorem assembleArm64_inv {dirs : Program} {choices : RelaxChoices}
    {ablob : Arm64CodeBlob} (h : assembleArm64 dirs choices = .ok ablob) :
    ∃ (st : Pass1State) (codeBuf : ByteArray),
      pass1Aux choices dirs {} = .ok st ∧
      codeBuf.size = st.pc ∧
      ablob.codeEnd = st.pc ∧
      ablob.labels = st.labelsRev.reverse ∧
      ablob.poolStart = (if ablob.needPadWord then ablob.codeEnd + 4 else ablob.codeEnd) ∧
      ablob.bytes.data.toList = codeBuf.data.toList ++
        (if ablob.needPadWord then (u32ToLEBytes 0#32).data.toList else []) ++
        (ablob.poolEntries.flatMap fun v => (u64ToLEBytes v).data.toList) := by
  dsimp only [assembleArm64, bind, Except.bind] at h
  cases h1 : pass1Aux choices dirs {} with
  | error _ => rw [h1] at h; cases h
  | ok st =>
    rw [h1] at h; dsimp only at h
    split at h
    · cases h
    · rename_i res _; rcases res with ⟨endPc, codeBuf⟩; dsimp only at h
      cases hcond : ((endPc != st.pc) || (codeBuf.size != st.pc)) with
      | true => rw [hcond] at h; cases h
      | false =>
        rw [hcond] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hce : codeBuf.size = st.pc := by
          cases hb : (codeBuf.size != st.pc)
          · exact of_decide_eq_true (by simpa [bne] using hb)
          · rw [hb, Bool.or_true] at hcond; cases hcond
        cases Except.ok.inj h
        refine ⟨st, codeBuf, rfl, hce, rfl, rfl, rfl, ?_⟩
        dsimp only [Arm64CodeBlob.bytes, CodeBlob.mkChecked]
        rw [emitPool_data_toList]
        cases ((!st.poolVals.isEmpty) && (st.pc % 8 != 0)) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil,
            pushU32LE_data_toList, List.append_assoc]

private theorem nat_lt_of_add_le {a k b c : Nat} (hk : k < b) (h : a + b ≤ c) : a + k < c :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) h

private theorem armDecodeWordList_of_readU32LE (bs : ByteArray) (off : Nat)
    (hoff : off + 4 ≤ bs.size) (tail : List UInt8) :
    armDecodeWordList ((bs.extract off (off + 4)).data.toList ++ tail) =
      some (readU32LE bs off) := by
  have hlt0 : off < bs.size :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 3)) hoff
  have hlt1 : off + 1 < bs.size := nat_lt_of_add_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) hoff
  have hlt2 : off + 2 < bs.size :=
    nat_lt_of_add_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) hoff
  have hlt3 : off + 3 < bs.size := nat_lt_of_add_le (Nat.lt_succ_self 3) hoff
  have hexLen : (bs.extract off (off + 4)).size = 4 := by
    rw [ByteArray.size_extract, Nat.min_eq_left hoff, Nat.add_sub_cancel_left]
  have hex : (bs.extract off (off + 4)).data.toList =
      [bs[off]'hlt0, bs[off + 1]'hlt1, bs[off + 2]'hlt2, bs[off + 3]'hlt3] := by
    apply List.ext_getElem
    · exact (byteArray_size_eq_toList_length _).symm.trans hexLen
    · intro i hi _
      have hke : i < (bs.extract off (off + 4)).size :=
        (byteArray_size_eq_toList_length _).symm ▸ hi
      have hget : (bs.extract off (off + 4)).data.toList[i]'hi =
          bs[off + i]'(nat_lt_of_add_le (hexLen ▸ hke) hoff) :=
        ByteArray.getElem_extract hke
      rw [hget]
      rcases i with _ | _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · rfl
      · rw [hexLen] at hke
        exact absurd hke (Nat.not_lt_of_ge (Nat.le_add_left 4 i))
  rw [hex]
  dsimp only [List.cons_append, List.nil_append, armDecodeWordList, readU32LE, byteAt]
  simp only [hlt0, hlt1, hlt2, hlt3, ↓reduceDIte]

private theorem expandArm64Nops_definedLabels (choices : RelaxChoices) (dirs : Program) :
    _root_.Program.definedLabels (expandArm64Nops choices dirs) =
      _root_.Program.definedLabels dirs := by
  induction dirs with
  | nil => exact (List.append_nil _).symm
  | cons d rest ih =>
    cases d with
    | label l =>
      have hfn : _root_.Program.definedLabels
          (List.replicate (choices.padNopsBeforeLabel l) (.instr arm64NopInstr)) = [] := by
        induction choices.padNopsBeforeLabel l with
        | zero => rfl
        | succ _ ihk => exact ihk
      change _root_.Program.definedLabels
          (List.replicate _ _ ++ (.label l :: expandArm64Nops choices rest)) =
        l :: _root_.Program.definedLabels rest
      rw [_root_.Program.definedLabels, List.filterMap_append]
      change _root_.Program.definedLabels (List.replicate _ _) ++
          l :: _root_.Program.definedLabels (expandArm64Nops choices rest) = _
      rw [hfn, List.nil_append, ih]
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
      change _root_.Program.definedLabels (expandArm64Nops choices rest) =
        _root_.Program.definedLabels rest
      exact ih

private theorem arm64PoolTailDirs_definedLabels (ablob : Arm64CodeBlob) :
    _root_.Program.definedLabels (arm64PoolTailDirs ablob) = [] := by
  have h1 : _root_.Program.definedLabels
      (if ablob.needPadWord then [Kraken.Directive.byteArray (u32ToLEBytes 0#32)] else []) =
      [] := by
    cases ablob.needPadWord <;> rfl
  have h2 : _root_.Program.definedLabels
      (ablob.poolEntries.map fun v => Kraken.Directive.byteArray (u64ToLEBytes v)) = [] := by
    induction ablob.poolEntries with
    | nil => exact (List.append_nil _).symm
    | cons _ _ ih => exact ih
  change List.filterMap _ (_ ++ _) = []
  rw [List.filterMap_append]
  change _root_.Program.definedLabels _ ++ _root_.Program.definedLabels _ = []
  rw [h1, h2]; rfl

private theorem arm64AssembledProg_definedLabels_eq (choices : RelaxChoices)
    (dirs : Program) (ablob : Arm64CodeBlob) :
    _root_.Program.definedLabels (arm64AssembledProg choices dirs ablob) =
      _root_.Program.definedLabels dirs := by
  change List.filterMap _ (_ ++ _) = _
  rw [List.filterMap_append]
  change _root_.Program.definedLabels (expandArm64Nops choices dirs) ++
    _root_.Program.definedLabels (arm64PoolTailDirs ablob) = _
  rw [expandArm64Nops_definedLabels, arm64PoolTailDirs_definedLabels, List.append_nil]

/-- Uniform byte size of each AArch64 `Directive` under `mkArm64V2Layout`. -/
@[expose] public def arm64DirSize : Directive → Nat :=
  fun d => Kraken.Directive.casesOn d (fun _ => 4) (fun _ => 0) ByteArray.size (fun n _ => n)
    (fun _ _ => 0) (fun _ => 4) (fun n => n)

private theorem arm64V2Layout_size_eq (baseAddr : Int64) (d : Directive) (i : Nat) :
    (mkArm64V2Layout baseAddr).size d i = arm64DirSize d := by
  cases d <;> rfl

private theorem arm64V2Layout_mapIdx_map_size (baseAddr : Int64) :
    ∀ (p : Program) (s : Nat),
      (p.mapIdx fun i d =>
        ({ directive := d
           size := (mkArm64V2Layout baseAddr).size d (s + i) } :
          Kraken.Sized Directive)).map (·.size) = p.map arm64DirSize
  | [], _ => rfl
  | d :: rest, s => by
    simp only [List.mapIdx_cons, List.map_cons]
    congr 1
    · exact arm64V2Layout_size_eq baseAddr d (s + 0)
    · simpa only [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using
        arm64V2Layout_mapIdx_map_size baseAddr rest (s + 1)

public theorem arm64V2Layout_sizeBefore_eq_sum (baseAddr : Int64) (p : Program)
    (k : Nat) :
    ((mkArm64V2Layout baseAddr).apply p).sizeBefore k =
      ((p.take k).map arm64DirSize).sum := by
  rw [Kraken.Executable.sizeBefore, Kraken.LayoutSpec.apply_eq]
  have h := arm64V2Layout_mapIdx_map_size baseAddr p 0
  simp only [Nat.zero_add] at h
  rw [List.map_take, h, ← List.map_take]

private theorem replicate_nop_dirSize_sum :
    ∀ n : Nat, ((List.replicate n (Kraken.Directive.instr arm64NopInstr)).map arm64DirSize).sum =
      4 * n
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.map_cons, List.sum_cons, replicate_nop_dirSize_sum k,
      Nat.mul_succ, Nat.add_comm]; rfl

private theorem pass1Aux_spec (choices : RelaxChoices) :
    ∀ (dirs : Program) (st st' : Pass1State),
      pass1Aux choices dirs st = .ok st' →
      st'.labelsRev.reverse.map Prod.fst =
        st.labelsRev.reverse.map Prod.fst ++ _root_.Program.definedLabels dirs ∧
      st'.pc = st.pc + ((expandArm64Nops choices dirs).map arm64DirSize).sum
  | [], st, st', h => by
    cases Except.ok.inj h
    exact ⟨(List.append_nil _).symm, (Nat.add_zero _).symm⟩
  | d :: rest, st, st', h => by
    cases d with
    | label l =>
      change (if l.isEmpty then _ else if st.labelsMap.contains l then _ else
        pass1Aux choices rest _) = .ok st' at h
      cases hc1 : l.isEmpty with
      | true => rw [hc1] at h; cases h
      | false =>
        rw [hc1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hc2 : st.labelsMap.contains l with
        | true => rw [hc2] at h; cases h
        | false =>
          rw [hc2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨ihL, ihP⟩ := pass1Aux_spec choices rest _ st' h
          refine ⟨?_, ?_⟩
          · rw [ihL]; dsimp only
            rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
            rfl
          · rw [ihP]
            change st.pc + 4 * choices.padNopsBeforeLabel l + _ =
              st.pc + ((List.replicate _ _ ++
                Kraken.Directive.label l :: expandArm64Nops choices rest).map arm64DirSize).sum
            rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
              replicate_nop_dirSize_sum]
            change st.pc + 4 * choices.padNopsBeforeLabel l + _ =
              st.pc + (4 * choices.padNopsBeforeLabel l + (0 + _))
            rw [Nat.zero_add, Nat.add_assoc]
    | instr ins =>
      change (match isPoolLoad ins with
        | some expr => Except.bind (evalConstInt expr) fun v => _
        | none => pass1Aux choices rest { st with pc := st.pc + 4 }) = .ok st' at h
      have hpc : ∀ {st1 : Pass1State}, pass1Aux choices rest st1 = .ok st' →
          st1.pc = st.pc + 4 → st1.labelsRev = st.labelsRev →
          st'.labelsRev.reverse.map Prod.fst =
            st.labelsRev.reverse.map Prod.fst ++ _root_.Program.definedLabels (.instr ins :: rest) ∧
          st'.pc = st.pc +
            ((expandArm64Nops choices (.instr ins :: rest)).map arm64DirSize).sum := by
        intro st1 hr h1 h2
        obtain ⟨ihL, ihP⟩ := pass1Aux_spec choices rest st1 st' hr
        refine ⟨h2 ▸ ihL, ?_⟩
        rw [ihP, h1]
        change st.pc + 4 + _ = st.pc + (4 + _)
        exact Nat.add_assoc _ _ _
      cases hp : isPoolLoad ins with
      | none => rw [hp] at h; dsimp only at h; exact hpc h rfl rfl
      | some expr =>
        rw [hp] at h; dsimp only at h
        cases hev : evalConstInt expr with
        | error _ => rw [hev] at h; cases h
        | ok v =>
          rw [hev] at h; dsimp only [Except.bind] at h
          cases hpm : st.poolMap.contains (UInt64.ofBitVec (BitVec.ofInt 64 v)) with
          | true => rw [hpm] at h; simp only [↓reduceIte] at h; exact hpc h rfl rfl
          | false =>
            rw [hpm] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hpc h rfl rfl
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => cases h

private theorem assembleArm64_definedLabels_nodup {dirs : Program} {choices : RelaxChoices}
    {ablob : Arm64CodeBlob} (h : assembleArm64 dirs choices = .ok ablob) :
    (_root_.Program.definedLabels (arm64AssembledProg choices dirs ablob)).Nodup := by
  rw [arm64AssembledProg_definedLabels_eq]
  have hnd := (assembleArm64_sound dirs choices ablob h).2.2.2.1
  obtain ⟨st, _, h1, _, _, hlbl, _, _⟩ := assembleArm64_inv h
  have heq := (pass1Aux_spec choices dirs {} st h1).1
  rw [List.reverse_nil, List.map_nil, List.nil_append] at heq
  rw [hlbl] at hnd; rwa [← heq]

private theorem assembleArm64_codeEnd_eq_sum {dirs : Program} {choices : RelaxChoices}
    {ablob : Arm64CodeBlob} (h : assembleArm64 dirs choices = .ok ablob) :
    ((expandArm64Nops choices dirs).map arm64DirSize).sum = ablob.codeEnd := by
  obtain ⟨st, _, h1, _, hce, _, _, _⟩ := assembleArm64_inv h
  have heq := (pass1Aux_spec choices dirs {} st h1).2
  change st.pc = 0 + _ at heq
  rw [Nat.zero_add] at heq; exact heq.symm.trans hce.symm

private theorem definedLabels_mem_iff {p : Program} {l : Kraken.Label} :
    l ∈ _root_.Program.definedLabels p ↔ ∃ k : Nat, p[k]? = some (.label l) := by
  induction p with
  | nil => exact Iff.intro (fun h => nomatch h) (fun h => by rcases h with ⟨_, hk⟩; cases hk)
  | cons d rest ih =>
    cases d with
    | label l₀ =>
      change l ∈ l₀ :: _root_.Program.definedLabels rest ↔ _
      rw [List.mem_cons, ih]
      exact ⟨fun hm => hm.elim (fun e => ⟨0, e ▸ rfl⟩) (fun ⟨k, hk⟩ => ⟨k + 1, hk⟩),
        fun h => by
          rcases h with ⟨k, hgk⟩
          cases k with
          | zero => exact Or.inl (Kraken.Directive.label.inj (Option.some.inj hgk)).symm
          | succ k' => exact Or.inr ⟨k', hgk⟩⟩
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
      change l ∈ _root_.Program.definedLabels rest ↔ _
      rw [ih]
      exact ⟨fun ⟨k, hk⟩ => ⟨k + 1, hk⟩,
        fun h => by
          rcases h with ⟨k, hgk⟩; cases k with | zero => cases hgk | succ k' => exact ⟨k', hgk⟩⟩

private theorem definedLabels_nodup_implies_labelsUnique :
    ∀ p : Program, (_root_.Program.definedLabels p).Nodup →
      ∀ (i j : Nat) (l : Kraken.Label),
        p[i]? = some (.label l) → p[j]? = some (.label l) → i = j
  | [], _, _, _, _, hi, _ => by cases hi
  | d :: rest, hnd, i, j, l, hi, hj => by
    cases d with
    | label l₀ =>
      change (l₀ :: _root_.Program.definedLabels rest).Nodup at hnd
      rw [List.nodup_cons] at hnd
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          cases Kraken.Directive.label.inj (Option.some.inj hi)
          exact absurd (definedLabels_mem_iff.mpr ⟨j', hj⟩) hnd.1
      | succ i' =>
        cases j with
        | zero =>
          cases Kraken.Directive.label.inj (Option.some.inj hj)
          exact absurd (definedLabels_mem_iff.mpr ⟨i', hi⟩) hnd.1
        | succ j' =>
          exact congrArg Nat.succ (definedLabels_nodup_implies_labelsUnique rest hnd.2 _ _ l hi hj)
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
      cases i with
      | zero => cases hi
      | succ i' =>
        cases j with
        | zero => cases hj
        | succ j' =>
          exact congrArg Nat.succ (definedLabels_nodup_implies_labelsUnique rest hnd _ _ l hi hj)

private theorem replicate_append_getElem?_ge {α : Type _} :
    ∀ (n k : Nat) (x : α) (xs : List α), (List.replicate n x ++ xs)[n + k]? = xs[k]?
  | 0, _, _, _ => by rw [Nat.zero_add]; rfl
  | n + 1, k, x, xs => by
    rw [List.replicate_succ, List.cons_append, Nat.succ_add, List.getElem?_cons_succ]
    exact replicate_append_getElem?_ge n k x xs

private theorem replicate_append_getElem_lt {α : Type _} :
    ∀ (n k : Nat) (x : α) (xs : List α) (_hlt : k < n)
      (hk : k < (List.replicate n x ++ xs).length),
      (List.replicate n x ++ xs)[k] = x
  | 0, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _ => rfl
  | n + 1, k + 1, x, xs, hlt, _ =>
    replicate_append_getElem_lt n k x xs (Nat.lt_of_succ_lt_succ hlt) _

private theorem replicate_append_getElem_ge {α : Type _} :
    ∀ (n m : Nat) (x : α) (xs : List α) (hm : m < xs.length)
      (hk : n + m < (List.replicate n x ++ xs).length),
      (List.replicate n x ++ xs)[n + m] = xs[m]
  | 0, _, _, _, _, _ => by simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
  | n + 1, m, x, xs, hm, _ => by
    simp only [List.replicate_succ, List.cons_append, Nat.succ_add, List.getElem_cons_succ]
    exact replicate_append_getElem_ge n m x xs hm _

private theorem replicate_append_take_le {α : Type _} :
    ∀ (n k : Nat) (x : α) (xs : List α), k ≤ n →
      (List.replicate n x ++ xs).take k = List.replicate k x
  | _, 0, _, _, _ => rfl
  | n + 1, k + 1, x, xs, hk =>
    congrArg (List.cons x) (replicate_append_take_le n k x xs (Nat.le_of_succ_le_succ hk))

private theorem replicate_append_take_ge {α : Type _} :
    ∀ (n k : Nat) (x : α) (xs : List α),
      (List.replicate n x ++ xs).take (n + k) = List.replicate n x ++ xs.take k
  | 0, _, _, _ => by rw [Nat.zero_add]; rfl
  | n + 1, k, x, xs => by
    rw [List.replicate_succ, List.cons_append, Nat.succ_add, List.take_succ_cons]
    exact congrArg (List.cons x) (replicate_append_take_ge n k x xs)

private theorem dirsBytesSound_label_in_expand (choices : RelaxChoices) (ablob : Arm64CodeBlob) :
    ∀ (dirs : Program) (pc : Nat),
      DirsBytesSound choices ablob.bytes (lookupLabel ablob.labels) (lookupPoolAddr ablob)
        dirs pc →
      ∀ (sym : String) (off : Nat),
        sym ∈ _root_.Program.definedLabels dirs →
        lookupLabel ablob.labels sym = some off →
        ∃ k < (expandArm64Nops choices dirs).length,
          (expandArm64Nops choices dirs)[k]? = some (.label sym) ∧
          pc + (((expandArm64Nops choices dirs).take k).map arm64DirSize).sum = off
  | [], _, _, _, _, hmem, _ => nomatch hmem
  | d :: rest, pc, hdbs, sym, off, hmem, hlook => by
    cases d with
    | label l =>
      rcases hdbs with ⟨_, hl, hrest⟩
      change sym ∈ l :: _root_.Program.definedLabels rest at hmem
      rcases List.mem_cons.mp hmem with rfl | hmemRest
      · rw [hl] at hlook; cases Option.some.inj hlook
        let pad := choices.padNopsBeforeLabel sym
        refine ⟨pad, ?_, ?_, ?_⟩
        · change pad < (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (Kraken.Directive.label sym :: expandArm64Nops choices rest)).length
          rw [List.length_append, List.length_replicate, List.length_cons]
          exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
        · change (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (Kraken.Directive.label sym :: expandArm64Nops choices rest))[pad + 0]? =
            some (Kraken.Directive.label sym)
          rw [replicate_append_getElem?_ge]; rfl
        · change pc + (((List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (Kraken.Directive.label sym :: expandArm64Nops choices rest)).take pad).map
              arm64DirSize).sum = pc + 4 * pad
          rw [replicate_append_take_le _ _ _ _ (Nat.le_refl _), replicate_nop_dirSize_sum]
      · obtain ⟨k', hk', hgk', hpc'⟩ :=
          dirsBytesSound_label_in_expand choices ablob rest
            (pc + 4 * choices.padNopsBeforeLabel l) hrest sym off hmemRest hlook
        let pad := choices.padNopsBeforeLabel l
        refine ⟨pad + (k' + 1), ?_, ?_, ?_⟩
        · change pad + (k' + 1) < (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (Kraken.Directive.label l :: expandArm64Nops choices rest)).length
          rw [List.length_append, List.length_replicate, List.length_cons]
          exact Nat.add_lt_add_left (Nat.succ_lt_succ hk') pad
        · change (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (Kraken.Directive.label l :: expandArm64Nops choices rest))[pad + (k' + 1)]? =
            some (Kraken.Directive.label sym)
          rw [replicate_append_getElem?_ge]; exact hgk'
        · change pc + (((List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (Kraken.Directive.label l :: expandArm64Nops choices rest)).take (pad + (k' + 1))).map
              arm64DirSize).sum = off
          rw [replicate_append_take_ge, List.take_succ_cons, List.map_append, List.map_cons,
            List.sum_append, List.sum_cons, replicate_nop_dirSize_sum]
          change pc + (4 * pad + (0 + _)) = off
          rw [Nat.zero_add, ← Nat.add_assoc]; exact hpc'
    | instr _ =>
      rcases hdbs with ⟨_, hrest⟩
      obtain ⟨k', hk', hgk', hpc'⟩ :=
        dirsBytesSound_label_in_expand choices ablob rest (pc + 4) hrest sym off hmem hlook
      refine ⟨k' + 1, Nat.succ_lt_succ hk', hgk', ?_⟩
      change pc + (4 + _) = off
      rw [← Nat.add_assoc]; exact hpc'
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => exact False.elim hdbs

private theorem lookupLabel_eq_some_mem :
    ∀ (xs : List (String × Nat)) (sym : String) (off : Nat),
      lookupLabel xs sym = some off → (sym, off) ∈ xs
  | [], _, _, h => by cases h
  | (k, v) :: rest, sym, off, h => by
    dsimp only [lookupLabel, List.find?] at h
    cases hks : (k == sym) with
    | true =>
      rw [hks] at h; cases Option.some.inj h; cases beq_iff_eq.mp hks
      exact List.mem_cons_self
    | false =>
      rw [hks] at h; exact List.mem_cons_of_mem _ (lookupLabel_eq_some_mem rest sym off h)

private theorem lookupLabel_mem_definedLabels {dirs : Program} {choices : RelaxChoices}
    {ablob : Arm64CodeBlob} (h : assembleArm64 dirs choices = .ok ablob)
    {sym : String} {off : Nat} (hlook : lookupLabel ablob.labels sym = some off) :
    sym ∈ _root_.Program.definedLabels dirs := by
  have hmem : (sym, off) ∈ ablob.labels := lookupLabel_eq_some_mem ablob.labels sym off hlook
  obtain ⟨st, _, h1, _, _, hlbl, _, _⟩ := assembleArm64_inv h
  have heq := (pass1Aux_spec choices dirs {} st h1).1
  rw [List.reverse_nil, List.map_nil, List.nil_append, ← hlbl] at heq
  rw [← heq, List.mem_map]; exact ⟨(sym, off), hmem, rfl⟩

private theorem dirsBytesSound_expand_refines (choices : RelaxChoices) (ablob : Arm64CodeBlob)
    (baseAddr : Int64) (labels : Kraken.Label → Int64)
    (hlblMap : ∀ sym off, lookupLabel ablob.labels sym = some off →
      labels sym = baseAddr + Int64.ofNat off) :
    ∀ (dirs : Program) (pc : Nat),
      pc + ((expandArm64Nops choices dirs).map arm64DirSize).sum ≤ ablob.bytes.size →
      DirsBytesSound choices ablob.bytes (lookupLabel ablob.labels) (lookupPoolAddr ablob)
        dirs pc →
      ∀ (k : Nat) (hk : k < (expandArm64Nops choices dirs).length),
        let d := (expandArm64Nops choices dirs)[k]
        let off := pc + (((expandArm64Nops choices dirs).take k).map arm64DirSize).sum
        let sz := arm64DirSize d
        let slice := ablob.bytes.extract off (off + sz)
        match d with
        | .label _ => sz = 0
        | .byteArray bs => slice.data.toList = bs.data.toList
        | .word n e => ∃ bs, arm64EvalWord n e = some bs ∧ slice.data.toList = bs
        | .align _ _ | .nop _ | .nops _ => False
        | .instr inst =>
          1 ≤ sz ∧ sz ≤ 4 ∧
          ∀ tail : List UInt8,
            ArmXmlKrakenDecodeRel baseAddr (lookupLabel ablob.labels) (lookupPoolAddr ablob)
              (slice.data.toList ++ tail) sz inst (baseAddr + Int64.ofNat off) labels
  | [], _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | d :: rest, pc, hsz, hdbs, k, hk => by
    cases d with
    | label l =>
      rcases hdbs with ⟨hnops, _, hrest⟩
      let pad := choices.padNopsBeforeLabel l
      have hsz' : pc + 4 * pad + ((expandArm64Nops choices rest).map arm64DirSize).sum ≤
          ablob.bytes.size := by
        change pc + ((List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
          Kraken.Directive.label l :: expandArm64Nops choices rest).map arm64DirSize).sum ≤ _ at hsz
        rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          replicate_nop_dirSize_sum] at hsz
        change pc + (4 * pad + (0 + _)) ≤ _ at hsz
        rwa [Nat.zero_add, ← Nat.add_assoc] at hsz
      by_cases hlt : k < pad
      · have hget : (expandArm64Nops choices (.label l :: rest))[k] = .instr arm64NopInstr :=
          replicate_append_getElem_lt pad k (.instr arm64NopInstr)
            (.label l :: expandArm64Nops choices rest) hlt _
        have htake : (expandArm64Nops choices (.label l :: rest)).take k =
            List.replicate k (.instr arm64NopInstr) :=
          replicate_append_take_le pad k (Kraken.Directive.instr arm64NopInstr)
            (Kraken.Directive.label l :: expandArm64Nops choices rest) (Nat.le_of_lt hlt)
        simp only [hget, htake, replicate_nop_dirSize_sum, arm64DirSize]
        refine ⟨Nat.succ_pos 3, Nat.le_refl 4, fun tail => ⟨rfl, ?_⟩⟩
        have h4k : 4 * k + 4 ≤ 4 * pad := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 4 hlt
        have hlt4 : pc + 4 * k + 4 ≤ ablob.bytes.size :=
          Nat.le_trans (Nat.add_assoc pc (4 * k) 4 ▸ Nat.add_le_add_left h4k pc)
            (Nat.le_trans (Nat.le_add_right _ _) hsz')
        exact ⟨readU32LE ablob.bytes (pc + 4 * k),
          { encId := "NOP_HI_hints", op := .nop, width := .W64, vals := [] }, pc + 4 * k,
          armDecodeWordList_of_readU32LE ablob.bytes (pc + 4 * k) hlt4 tail,
          hnops k hlt, rfl, hlblMap, rfl⟩
      · by_cases heq : k = pad
        · subst heq
          have hget : (expandArm64Nops choices (.label l :: rest))[pad] = .label l := by
            change (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (Kraken.Directive.label l :: expandArm64Nops choices rest))[pad + 0] = .label l
            exact replicate_append_getElem_ge pad 0 (.instr arm64NopInstr)
              (.label l :: expandArm64Nops choices rest) (Nat.succ_pos _) _
          simp only [hget, arm64DirSize]
        · have hgt : pad + 1 ≤ k :=
            Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq))
          have hkEq : pad + ((k - (pad + 1)) + 1) = k := by
            rw [Nat.add_comm (k - (pad + 1)) 1, ← Nat.add_assoc, Nat.add_sub_of_le hgt]
          have hk' : k - (pad + 1) < (expandArm64Nops choices rest).length := by
            change k < (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (Kraken.Directive.label l :: expandArm64Nops choices rest)).length at hk
            rw [List.length_append, List.length_replicate, List.length_cons,
              Nat.add_comm _ 1, ← Nat.add_assoc] at hk
            exact Nat.lt_of_add_lt_add_left (by
              rw [Nat.add_sub_of_le hgt]; exact hk)
          have hget : (expandArm64Nops choices (.label l :: rest))[k] =
              (expandArm64Nops choices rest)[k - (pad + 1)] := by
            have hge := replicate_append_getElem_ge pad ((k - (pad + 1)) + 1)
              (Kraken.Directive.instr arm64NopInstr)
              (Kraken.Directive.label l :: expandArm64Nops choices rest)
              (Nat.succ_lt_succ hk') (hkEq.symm ▸ hk)
            change (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (Kraken.Directive.label l :: expandArm64Nops choices rest))[k] = _
            have hcongr : (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
                (Kraken.Directive.label l :: expandArm64Nops choices rest))[k] =
                (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
                (Kraken.Directive.label l :: expandArm64Nops choices rest))[pad +
                  ((k - (pad + 1)) + 1)]'(hkEq.symm ▸ hk) := by
              congr 1; exact hkEq.symm
            exact hcongr.trans hge
          have hoff : pc + (((expandArm64Nops choices (.label l :: rest)).take k).map
              arm64DirSize).sum =
              (pc + 4 * pad) + (((expandArm64Nops choices rest).take (k - (pad + 1))).map
              arm64DirSize).sum := by
            change pc + (((List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (Kraken.Directive.label l :: expandArm64Nops choices rest)).take k).map
              arm64DirSize).sum = _
            have htk : (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
                (Kraken.Directive.label l :: expandArm64Nops choices rest)).take k =
                (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
                (Kraken.Directive.label l :: expandArm64Nops choices rest)).take
                  (pad + ((k - (pad + 1)) + 1)) := by rw [hkEq]
            rw [htk, replicate_append_take_ge, List.take_succ_cons, List.map_append,
              List.map_cons, List.sum_append, List.sum_cons, replicate_nop_dirSize_sum]
            change pc + (4 * pad + (0 + _)) = _
            rw [Nat.zero_add, Nat.add_assoc]
          simpa only [hget, hoff] using
            dirsBytesSound_expand_refines choices ablob baseAddr labels hlblMap rest
              (pc + 4 * pad) hsz' hrest (k - (pad + 1)) hk'
    | instr ins =>
      rcases hdbs with ⟨⟨dec, hdec, hmk⟩, hrest⟩
      have hsz' : (pc + 4) + ((expandArm64Nops choices rest).map arm64DirSize).sum ≤
          ablob.bytes.size := by
        change pc + (4 + _) ≤ _ at hsz; rwa [← Nat.add_assoc] at hsz
      cases k with
      | zero =>
        change 1 ≤ 4 ∧ 4 ≤ 4 ∧ ∀ tail : List UInt8,
          ArmXmlKrakenDecodeRel baseAddr (lookupLabel ablob.labels) (lookupPoolAddr ablob)
            ((ablob.bytes.extract (pc + 0) (pc + 0 + 4)).data.toList ++ tail) 4 ins
            (baseAddr + Int64.ofNat (pc + 0)) labels
        rw [Nat.add_zero]
        refine ⟨Nat.succ_pos 3, Nat.le_refl 4, fun tail => ⟨rfl, ?_⟩⟩
        have hlt4 : pc + 4 ≤ ablob.bytes.size := Nat.le_trans (Nat.le_add_right _ _) hsz'
        exact ⟨readU32LE ablob.bytes pc, dec, pc,
          armDecodeWordList_of_readU32LE ablob.bytes pc hlt4 tail, hdec, rfl, hlblMap, hmk⟩
      | succ k' =>
        have hk' : k' < (expandArm64Nops choices rest).length := Nat.lt_of_succ_lt_succ hk
        have hget : (expandArm64Nops choices (.instr ins :: rest))[k' + 1] =
            (expandArm64Nops choices rest)[k'] := rfl
        have hoff : pc + (((expandArm64Nops choices (.instr ins :: rest)).take (k' + 1)).map
            arm64DirSize).sum =
            (pc + 4) + (((expandArm64Nops choices rest).take k').map arm64DirSize).sum := by
          change pc + (4 + _) = (pc + 4) + _; exact (Nat.add_assoc _ _ _).symm
        simpa only [hget, hoff] using
          dirsBytesSound_expand_refines choices ablob baseAddr labels hlblMap rest
            (pc + 4) hsz' hrest k' hk'
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => exact False.elim hdbs

private def arm64PoolTailByteArrays (ablob : Arm64CodeBlob) : List ByteArray :=
  (if ablob.needPadWord then [u32ToLEBytes 0#32] else []) ++
  ablob.poolEntries.map u64ToLEBytes

private theorem arm64PoolTailDirs_eq_map (ablob : Arm64CodeBlob) :
    arm64PoolTailDirs ablob = (arm64PoolTailByteArrays ablob).map Kraken.Directive.byteArray := by
  simp only [arm64PoolTailDirs, arm64PoolTailByteArrays, List.map_append, List.map_map]
  cases ablob.needPadWord <;> rfl

private theorem arm64PoolTailByteArrays_flatMap (ablob : Arm64CodeBlob) :
    (arm64PoolTailByteArrays ablob).flatMap (fun b => b.data.toList) =
      (if ablob.needPadWord then (u32ToLEBytes 0#32).data.toList else []) ++
      (ablob.poolEntries.flatMap fun v => (u64ToLEBytes v).data.toList) := by
  simp only [arm64PoolTailByteArrays, List.flatMap_append, List.flatMap_map]
  cases ablob.needPadWord <;> simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_nil,
    List.flatMap_cons, List.append_nil]

private theorem byteArrays_slice_eq :
    ∀ (bsList : List ByteArray) (pfx : List UInt8) (bytes : ByteArray),
      bytes.data.toList = pfx ++ bsList.flatMap (fun b => b.data.toList) →
      ∀ (j : Nat) (hj : j < bsList.length),
      let off := pfx.length + ((bsList.take j).map ByteArray.size).sum
      (bytes.extract off (off + bsList[j].size)).data.toList = bsList[j].data.toList
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | b :: rest, pfx, bytes, hbytes, j, hj => by
    cases j with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
      rw [byteArray_toList_extract, hbytes, List.flatMap_cons, List.drop_left' rfl,
        Nat.add_sub_cancel_left]
      have hlen : b.data.toList.length = b.size := (byteArray_size_eq_toList_length b).symm
      rw [← hlen, List.take_left' rfl]
    | succ j' =>
      have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
      have hbytes' : bytes.data.toList =
          (pfx ++ b.data.toList) ++ rest.flatMap (fun x => x.data.toList) := by
        rw [hbytes, List.flatMap_cons, List.append_assoc]
      have ih := byteArrays_slice_eq rest (pfx ++ b.data.toList) bytes hbytes' j' hj'
      have hlen : b.data.toList.length = b.size := (byteArray_size_eq_toList_length b).symm
      have hoff : (pfx ++ b.data.toList).length + ((rest.take j').map ByteArray.size).sum =
          pfx.length + (((b :: rest).take (j' + 1)).map ByteArray.size).sum := by
        rw [List.take_succ_cons, List.map_cons, List.sum_cons, List.length_append, hlen,
          Nat.add_assoc]
      simpa only [hoff, List.getElem_cons_succ] using ih

private theorem poolEntries_dirSize_sum :
    ∀ xs : List UInt64,
      (xs.map (arm64DirSize ∘ Kraken.Directive.byteArray ∘ u64ToLEBytes)).sum = 8 * xs.length
  | [] => rfl
  | _ :: rest => by
    rw [List.map_cons, Function.comp_apply, Function.comp_apply, List.sum_cons, List.length_cons,
      poolEntries_dirSize_sum rest, Nat.mul_succ, Nat.add_comm]
    exact congrArg (8 * rest.length + ·) (u64ToLEBytes_size _)

/-- The assembler's literal-pool table is sound for the bytes it emits: slot `s` of the pool
lies at `poolStart + 8 * s` inside the image and holds `poolEntries[s]`. -/
public theorem assembleArm64_poolSound {dirs : Program} {choices : RelaxChoices}
    {ablob : Arm64CodeBlob} (h : assembleArm64 dirs choices = .ok ablob) :
    Arm64PoolSound ablob.bytes (lookupPoolAddr ablob) := by
  intro v a ha
  obtain ⟨hsize, _, _, _, _, _, hread⟩ := assembleArm64_sound dirs choices ablob h
  simp only [lookupPoolAddr, Option.map_eq_some_iff] at ha
  obtain ⟨slot, hidx, rfl⟩ := ha
  obtain ⟨hlt, hv, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
  have hval : ablob.poolEntries[slot] = v := beq_iff_eq.mp hv
  have hle : ablob.poolStart + 8 * slot + 8 ≤ ablob.bytes.size := by
    rw [hsize, Nat.add_assoc, ← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 8 hlt) ablob.poolStart
  exact ⟨hle, (hread slot hlt).trans hval⟩

private theorem assembleArm64_codeBlob_refines_small {dirs : Program}
    {choices : RelaxChoices} {ablob : Arm64CodeBlob}
    (h : assembleArm64 dirs choices = .ok ablob) (hsz63 : ablob.bytes.size < 2 ^ 63)
    (baseAddr : Int64) :
    let prog : Program := arm64AssembledProg choices dirs ablob
    let layout : Kraken.LayoutSpec Instr ConstExpr := mkArm64V2Layout baseAddr
    let exe := layout.apply prog
    Kraken.Executable.sizeBefore exe prog.length = ablob.bytes.size ∧
    Kraken.Executable.sizeBefore exe prog.length < 2 ^ 64 := by
  intro prog layout exe
  have hs := assembleArm64_sound dirs choices ablob h
  obtain ⟨_, _, _, _, _, _, hps, _⟩ := assembleArm64_inv h
  have hce := assembleArm64_codeEnd_eq_sum h
  have htailSum : ((arm64PoolTailDirs ablob).map arm64DirSize).sum =
      (if ablob.needPadWord then 4 else 0) + 8 * ablob.poolEntries.length := by
    rw [arm64PoolTailDirs_eq_map, List.map_map, arm64PoolTailByteArrays, List.map_append,
      List.map_map, List.sum_append]
    have h2 :
        (ablob.poolEntries.map ((arm64DirSize ∘ Kraken.Directive.byteArray) ∘ u64ToLEBytes)).sum =
        8 * ablob.poolEntries.length := poolEntries_dirSize_sum ablob.poolEntries
    rw [h2]
    cases ablob.needPadWord
    · rfl
    · simp only [↓reduceIte, List.map_cons, List.map_nil, Function.comp_apply, List.sum_cons,
        List.sum_nil, Nat.add_zero, arm64DirSize, u32ToLEBytes_size]
  have hbytesLen : Kraken.Executable.sizeBefore exe prog.length = ablob.bytes.size := by
    rw [arm64V2Layout_sizeBefore_eq_sum, List.take_of_length_le (Nat.le_refl _)]
    change ((expandArm64Nops choices dirs ++ arm64PoolTailDirs ablob).map arm64DirSize).sum = _
    rw [List.map_append, List.sum_append, hce, htailSum, hs.1, hps]
    cases ablob.needPadWord
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · simp only [↓reduceIte, Nat.add_assoc]
  exact ⟨hbytesLen, hbytesLen.symm ▸ Nat.lt_trans hsz63 (by decide)⟩

private theorem assembleArm64_codeBlob_refines {dirs : Program} {choices : RelaxChoices}
    {ablob : Arm64CodeBlob} (h : assembleArm64 dirs choices = .ok ablob)
    (hsz63 : ablob.bytes.size < 2 ^ 63) (baseAddr : Int64) (dig : UInt64) :
    let prog : Program := arm64AssembledProg choices dirs ablob
    let layout : Kraken.LayoutSpec Instr ConstExpr := mkArm64V2Layout baseAddr
    let exe := layout.apply prog
    let blob : LeanQbe.T.Asm.CodeBlob := ⟨.aarch64, ablob.bytes, dig⟩
    (∀ (i j : Nat) (l : Kraken.Label), prog[i]? = some (Kraken.Directive.label l) →
      prog[j]? = some (Kraken.Directive.label l) → i = j) ∧
    (∀ (sym : String) (off : Nat), lookupLabel ablob.labels sym = some off →
      ∃ k < prog.length, prog[k]? = some (Kraken.Directive.label sym) ∧
        Kraken.Executable.sizeBefore exe k = off ∧
        arm64LabelsOf exe sym = baseAddr + Int64.ofNat off) ∧
    LeanQbe.T.Asm.CodeBlobRefinesProg
      (ArmXmlKrakenDecodeRel baseAddr (lookupLabel ablob.labels) (lookupPoolAddr ablob)) 4
      arm64EvalWord arm64LabelsOf prog layout blob := by
  intro prog layout exe blob
  have hnd : (_root_.Program.definedLabels prog).Nodup := assembleArm64_definedLabels_nodup h
  have hu : ∀ (i j : Nat) (l : Kraken.Label), prog[i]? = some (Kraken.Directive.label l) →
      prog[j]? = some (Kraken.Directive.label l) → i = j :=
    definedLabels_nodup_implies_labelsUnique prog hnd
  have hs := assembleArm64_sound dirs choices ablob h
  obtain ⟨st, codeBuf, _, hcb, hceSt, _, hps, hexact⟩ := assembleArm64_inv h
  have hcbEnd : codeBuf.size = ablob.codeEnd := hcb.trans hceSt.symm
  have hce := assembleArm64_codeEnd_eq_sum h
  obtain ⟨hbytesLen, hsmall⟩ := assembleArm64_codeBlob_refines_small h hsz63 baseAddr
  let hh : _root_.Host := mkArm64V2Host prog layout hsmall
  have hu' : @_root_.Host.LabelsUnique hh := fun i j l hi hj => hu i j l hi hj
  have hsym : ∀ sym off, lookupLabel ablob.labels sym = some off →
      ∃ k < prog.length, prog[k]? = some (Kraken.Directive.label sym) ∧
        Kraken.Executable.sizeBefore exe k = off ∧
        arm64LabelsOf exe sym = baseAddr + Int64.ofNat off := by
    intro sym off hlook
    obtain ⟨k, hk, hgk, hoff⟩ := dirsBytesSound_label_in_expand choices ablob dirs 0
      hs.2.2.2.2.2.1 sym off (lookupLabel_mem_definedLabels h hlook) hlook
    have hkP : k < prog.length :=
      Nat.lt_of_lt_of_le hk (List.length_append ▸ Nat.le_add_right _ _)
    have hgkP : prog[k]? = some (.label sym) := by
      change (expandArm64Nops choices dirs ++ _)[k]? = _
      rw [List.getElem?_append_left hk]; exact hgk
    have hoffP : Kraken.Executable.sizeBefore exe k = off := by
      rw [arm64V2Layout_sizeBefore_eq_sum]
      change (((expandArm64Nops choices dirs ++ _).take k).map arm64DirSize).sum = off
      rw [List.take_append_of_le_length (Nat.le_of_lt hk)]
      exact (Nat.zero_add _).symm.trans hoff
    have hlab : arm64LabelsOf exe sym = baseAddr + Int64.ofNat off := by
      have hl : (letI := hh; Labels.label! sym = hh.addrOf k) := by
        letI : _root_.Host := hh; exact _root_.Host.label!_eq_addrOf_of_unique hu' hgkP
      exact hl.trans (hoffP ▸ rfl)
    exact ⟨k, hkP, hgkP, hoffP, hlab⟩
  have hlblMap : ∀ sym off, lookupLabel ablob.labels sym = some off →
      arm64LabelsOf exe sym = baseAddr + Int64.ofNat off :=
    fun sym off hl => (hsym sym off hl).choose_spec.2.2.2
  refine ⟨hu, hsym, hbytesLen.symm, hsmall, fun i hi => ?_⟩
  by_cases hi1 : i < (expandArm64Nops choices dirs).length
  · have hsumLe : 0 + ((expandArm64Nops choices dirs).map arm64DirSize).sum ≤ ablob.bytes.size := by
      rw [Nat.zero_add, hce, hs.1, hps]
      cases ablob.needPadWord
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (Nat.le_add_right _ 4) (Nat.le_add_right _ _)
    have href := dirsBytesSound_expand_refines choices ablob baseAddr (arm64LabelsOf exe) hlblMap
      dirs 0 hsumLe hs.2.2.2.2.2.1 i hi1
    have hget : prog[i] = (expandArm64Nops choices dirs)[i] := List.getElem_append_left hi1
    have hoff : Kraken.Executable.sizeBefore exe i =
        0 + (((expandArm64Nops choices dirs).take i).map arm64DirSize).sum := by
      rw [arm64V2Layout_sizeBefore_eq_sum, Nat.zero_add]
      change (((expandArm64Nops choices dirs ++ _).take i).map arm64DirSize).sum = _
      rw [List.take_append_of_le_length (Nat.le_of_lt hi1)]
    have hpcEq : Kraken.Executable.addrOf exe i = baseAddr + Int64.ofNat
        (0 + (((expandArm64Nops choices dirs).take i).map arm64DirSize).sum) := by
      change baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe i) = _; rw [hoff]
    dsimp only [exe, blob] at href hpcEq hoff ⊢
    simp only [hpcEq, hoff, hget]
    cases hdir : (expandArm64Nops choices dirs)[i] <;> simp only [hdir] at href ⊢ <;> exact href
  · let j := i - (expandArm64Nops choices dirs).length
    have hj : j < (arm64PoolTailByteArrays ablob).length := by
      have hlenP : (arm64PoolTailDirs ablob).length = (arm64PoolTailByteArrays ablob).length := by
        rw [arm64PoolTailDirs_eq_map, List.length_map]
      rw [← hlenP]
      have hi' : i < (expandArm64Nops choices dirs).length + (arm64PoolTailDirs ablob).length :=
        List.length_append ▸ hi
      exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi1) hi'
    have hget : prog[i] = .byteArray (arm64PoolTailByteArrays ablob)[j] := by
      have hj' : j < (arm64PoolTailDirs ablob).length := by
        rw [arm64PoolTailDirs_eq_map, List.length_map]; exact hj
      have hopt : prog[i]? =
          some (Kraken.Directive.byteArray (arm64PoolTailByteArrays ablob)[j]) := by
        change (expandArm64Nops choices dirs ++ arm64PoolTailDirs ablob)[i]? = _
        rw [List.getElem?_append_right (Nat.le_of_not_lt hi1), List.getElem?_eq_getElem hj']
        simp only [arm64PoolTailDirs_eq_map, List.getElem_map]
      exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hopt)
    have hoff : Kraken.Executable.sizeBefore exe i =
        codeBuf.data.toList.length +
        (((arm64PoolTailByteArrays ablob).take j).map ByteArray.size).sum := by
      rw [arm64V2Layout_sizeBefore_eq_sum]
      change (((expandArm64Nops choices dirs ++ arm64PoolTailDirs ablob).take i).map
        arm64DirSize).sum = _
      rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt hi1), List.map_append,
        List.sum_append, hce, ← hcbEnd, byteArray_size_eq_toList_length codeBuf,
        arm64PoolTailDirs_eq_map, ← List.map_take, List.map_map]
      rfl
    have hbytesEq : ablob.bytes.data.toList = codeBuf.data.toList ++
        (arm64PoolTailByteArrays ablob).flatMap (fun b => b.data.toList) := by
      rw [hexact, arm64PoolTailByteArrays_flatMap, List.append_assoc]
    have hsl := byteArrays_slice_eq (arm64PoolTailByteArrays ablob) codeBuf.data.toList ablob.bytes
      hbytesEq j hj
    have hszEq : layout.size prog[i] i = (arm64PoolTailByteArrays ablob)[j].size := by
      rw [arm64V2Layout_size_eq, hget]; rfl
    dsimp only; rw [hszEq, hget]
    change (ablob.bytes.extract (Kraken.Executable.sizeBefore exe i)
      (Kraken.Executable.sizeBefore exe i + (arm64PoolTailByteArrays ablob)[j].size)).data.toList =
      (arm64PoolTailByteArrays ablob)[j].data.toList
    rw [hoff]; exact hsl

/-- Host-loading predicate connecting a `CodeImage` directly to `Arm64/AsmV2`'s
`CodeBlobRefinesProg` (grounded in `148` official Arm `ISA_A64_xml` rows, zero ELF parsing and
zero legacy `Arm64/Asm/*`). -/
public structure Arm64V2CodeLoaded (DecodeRel : Arm64V2DecodeRel)
    (img : CodeImage) (baseAddr : Int64) (h : _root_.Host) : Prop where
  arch_eq : img.arch = .aarch64
  blob_digest_ok : (LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64 img.text).verifyDigest = true
  fits_addr : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64
  layout_start : h.layout.start = baseAddr
  labels_unique : @_root_.Host.LabelsUnique h
  refines_prog : ∃ (labelsNat : String → Option Nat) (poolAddr : UInt64 → Option Nat),
    Arm64PoolSound img.text poolAddr ∧
    LeanQbe.T.Asm.CodeBlobRefinesProg (DecodeRel baseAddr labelsNat poolAddr) 4 arm64EvalWord
      arm64LabelsOf h.prog h.layout.toSpec (LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64 img.text)
  entry_addr : ∀ e ∈ img.entries,
    ∃ k : Nat, h.prog[k]? = some (.label e.1) ∧
      Kraken.Executable.sizeBefore h.exe k = e.2 ∧
      (letI := h; Labels.label! e.1 = baseAddr + Int64.ofNat e.2)

/-- Monotonicity of `Arm64V2CodeLoaded` along any decoder refinement `DecodeRel₁ → DecodeRel₂`. -/
public theorem Arm64V2CodeLoaded.mono {DecodeRel₁ DecodeRel₂ : Arm64V2DecodeRel}
    (himpl : ∀ base labelsNat poolAddr bs sz inst pc labels,
      DecodeRel₁ base labelsNat poolAddr bs sz inst pc labels →
      DecodeRel₂ base labelsNat poolAddr bs sz inst pc labels)
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded DecodeRel₁ img baseAddr h) :
    Arm64V2CodeLoaded DecodeRel₂ img baseAddr h where
  arch_eq := hload.arch_eq
  blob_digest_ok := hload.blob_digest_ok
  fits_addr := hload.fits_addr
  layout_start := hload.layout_start
  labels_unique := hload.labels_unique
  refines_prog := by
    rcases hload.refines_prog with ⟨labelsNat, poolAddr, hpool, href⟩
    exact ⟨labelsNat, poolAddr, hpool,
      LeanQbe.T.Asm.CodeBlobRefinesProg.mono (himpl baseAddr labelsNat poolAddr) href⟩
  entry_addr := hload.entry_addr

/-- The image text is exactly as long as the laid-out host program. -/
public theorem Arm64V2CodeLoaded.text_size_eq {DecodeRel : Arm64V2DecodeRel}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded DecodeRel img baseAddr h) :
    img.text.size = Kraken.Executable.sizeBefore (Kraken.Layout.apply h.prog h.layout)
      h.prog.length := by
  rcases hload.refines_prog with ⟨_, _, _, href⟩; exact href.1

/-- Every exported entry lookup `img.entry? entry = some off` resolves to exact address
`baseAddr + Int64.ofNat off` and is `armTarget.Defined` in `h`. -/
public theorem Arm64V2CodeLoaded.entry_label_eq {DecodeRel : Arm64V2DecodeRel}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded DecodeRel img baseAddr h)
    {entry : String} {off : Nat} (hent : img.entry? entry = some off) :
    (letI := h; Labels.label! entry = baseAddr + Int64.ofNat off) ∧
    armTarget.Defined h entry := by
  obtain ⟨k, hk, _, hlbl⟩ := hload.entry_addr (entry, off) (CodeImage.entry?_mem img entry off hent)
  exact ⟨hlbl, k, hk⟩

/-- Mandatory AArch64 4-byte-aligned (`baseAddr % 4 = 0`, Arm ARM §D1.10.2) host-loading
predicate. Enforces `baseAddr.toUInt64.toNat % 4 = 0` explicitly on the structure. -/
public structure Arm64V2AlignedCodeLoaded (DecodeRel : Arm64V2DecodeRel)
    (img : CodeImage) (baseAddr : Int64) (h : _root_.Host) : Prop where
  base_aligned_4 : baseAddr.toUInt64.toNat % 4 = 0
  loaded : Arm64V2CodeLoaded DecodeRel img baseAddr h

public theorem Arm64V2AlignedCodeLoaded.mono {DecodeRel₁ DecodeRel₂ : Arm64V2DecodeRel}
    (himpl : ∀ base labelsNat poolAddr bs sz inst pc labels,
      DecodeRel₁ base labelsNat poolAddr bs sz inst pc labels →
      DecodeRel₂ base labelsNat poolAddr bs sz inst pc labels)
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2AlignedCodeLoaded DecodeRel₁ img baseAddr h) :
    Arm64V2AlignedCodeLoaded DecodeRel₂ img baseAddr h where
  base_aligned_4 := hload.base_aligned_4
  loaded := hload.loaded.mono himpl

public theorem Arm64V2AlignedCodeLoaded.labels_unique {DecodeRel : Arm64V2DecodeRel}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2AlignedCodeLoaded DecodeRel img baseAddr h) :
    @_root_.Host.LabelsUnique h :=
  hload.loaded.labels_unique

public theorem Arm64V2AlignedCodeLoaded.text_size_eq {DecodeRel : Arm64V2DecodeRel}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2AlignedCodeLoaded DecodeRel img baseAddr h) :
    img.text.size = Kraken.Executable.sizeBefore (Kraken.Layout.apply h.prog h.layout)
      h.prog.length :=
  hload.loaded.text_size_eq

public theorem Arm64V2AlignedCodeLoaded.entry_label_eq {DecodeRel : Arm64V2DecodeRel}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2AlignedCodeLoaded DecodeRel img baseAddr h)
    {entry : String} {off : Nat} (hent : img.entry? entry = some off) :
    (letI := h; Labels.label! entry = baseAddr + Int64.ofNat off) ∧
    armTarget.Defined h entry :=
  hload.loaded.entry_label_eq hent

/-- `Arm64V2AlignedCodeLoaded` rejects every unaligned load base (e.g. `0x400001`). -/
public theorem Arm64V2AlignedCodeLoaded.rejects_unaligned {DecodeRel : Arm64V2DecodeRel}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hne : baseAddr.toUInt64.toNat % 4 ≠ 0) :
    ¬ Arm64V2AlignedCodeLoaded DecodeRel img baseAddr h :=
  fun hload => hne hload.base_aligned_4

/-- Upgrade any `Arm64V2CodeLoaded ArmXmlKrakenDecodeRel` at a 4-byte-aligned `baseAddr` to
`Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel`. -/
public theorem Arm64V2CodeLoaded.toAligned {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hbase4 : baseAddr.toUInt64.toNat % 4 = 0)
    (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h) :
    Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel img baseAddr h where
  base_aligned_4 := hbase4
  loaded := {
    arch_eq := hload.arch_eq
    blob_digest_ok := hload.blob_digest_ok
    fits_addr := hload.fits_addr
    layout_start := hload.layout_start
    labels_unique := hload.labels_unique
    refines_prog := by
      rcases hload.refines_prog with ⟨labelsNat, poolAddr, hpool, href⟩
      exact ⟨labelsNat, poolAddr, hpool,
        LeanQbe.T.Asm.CodeBlobRefinesProg.mono
          (fun _ _ _ _ _ hr => ArmXmlKrakenNoPageDecodeRel_of_decodeRel hbase4 hr) href⟩
    entry_addr := hload.entry_addr }

/-- `Arm64V2CodeLoaded ArmXmlKrakenNoPageDecodeRel` rejects unaligned bases on every image
containing at least one instruction directive. -/
public theorem Arm64V2CodeLoaded_noPage_rejects_unaligned {img : CodeImage} {baseAddr : Int64}
    {h : _root_.Host} {k : Nat} {ins : Instr}
    (hne : baseAddr.toUInt64.toNat % 4 ≠ 0)
    (hins : h.prog[k]? = some (.instr ins)) :
    ¬ Arm64V2CodeLoaded ArmXmlKrakenNoPageDecodeRel img baseAddr h := by
  intro hload
  rcases hload.refines_prog with ⟨_, _, _, href⟩
  have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hins).1
  have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hins).2
  have hcur := href.2.2 k hklt
  simp only [hdk] at hcur
  exact hne (hcur.2.2 []).1

/-- 4 KiB page-aligned (`baseAddr % 4096 = 0`) host-loading predicate for AArch64 `CodeImage`s
that may use `ADRP (.label _)` and `ADD :lo12:(.label _)` page-relative label resolution. -/
public structure Arm64V2PageCodeLoaded (img : CodeImage) (baseAddr : Int64)
    (h : _root_.Host) : Prop where
  base_aligned_4096 : baseAddr.toUInt64.toNat % 4096 = 0
  loaded : Arm64V2CodeLoaded ArmXmlKrakenPageDecodeRel img baseAddr h

public theorem Arm64V2PageCodeLoaded.labels_unique {img : CodeImage} {baseAddr : Int64}
    {h : _root_.Host} (hload : Arm64V2PageCodeLoaded img baseAddr h) :
    @_root_.Host.LabelsUnique h :=
  hload.loaded.labels_unique

public theorem Arm64V2PageCodeLoaded.text_size_eq {img : CodeImage} {baseAddr : Int64}
    {h : _root_.Host} (hload : Arm64V2PageCodeLoaded img baseAddr h) :
    img.text.size = Kraken.Executable.sizeBefore (Kraken.Layout.apply h.prog h.layout)
      h.prog.length :=
  hload.loaded.text_size_eq

public theorem Arm64V2PageCodeLoaded.entry_label_eq {img : CodeImage} {baseAddr : Int64}
    {h : _root_.Host} (hload : Arm64V2PageCodeLoaded img baseAddr h)
    {entry : String} {off : Nat} (hent : img.entry? entry = some off) :
    (letI := h; Labels.label! entry = baseAddr + Int64.ofNat off) ∧
    armTarget.Defined h entry :=
  hload.loaded.entry_label_eq hent

/-- Every 4 KiB page-aligned `Arm64V2PageCodeLoaded` is in particular 4-byte aligned. -/
public theorem Arm64V2PageCodeLoaded.toAligned {img : CodeImage} {baseAddr : Int64}
    {h : _root_.Host} (hload : Arm64V2PageCodeLoaded img baseAddr h) :
    Arm64V2AlignedCodeLoaded ArmXmlKrakenPageDecodeRel img baseAddr h where
  base_aligned_4 := by
    rw [← Nat.mod_mod_of_dvd baseAddr.toUInt64.toNat ⟨1024, rfl⟩, hload.base_aligned_4096]
  loaded := hload.loaded

/-- Construct a verified Kraken AArch64 `Host` family from any `assembleArm64CodeImage` build. -/
@[instance_reducible] public noncomputable def arm64V2HostOfBuild (choices : RelaxChoices)
    (globals : List String) (dirs : Program) (img : CodeImage)
    (hbuild : assembleArm64CodeImage choices globals dirs = .ok img)
    (baseAddr : Int64) : _root_.Host :=
  let ablob := (assembleArm64CodeImage_spec choices globals dirs img hbuild).choose
  let hspec := (assembleArm64CodeImage_spec choices globals dirs img hbuild).choose_spec
  have hsz63 : ablob.bytes.size < 2 ^ 63 := by rw [hspec.2.1]; exact hspec.2.2.2.2.1
  let prog := arm64AssembledProg choices dirs ablob
  have hsmall : ((mkArm64V2Layout baseAddr).apply prog).sizeBefore
      prog.length < 2 ^ 64 :=
    (assembleArm64_codeBlob_refines_small hspec.1 hsz63 baseAddr).2
  mkArm64V2Host prog (mkArm64V2Layout baseAddr) hsmall

/-- **Internal / Claims-compatibility-only** unaligned loader lemma: every `assembleArm64CodeImage`
build yields `Arm64V2CodeLoaded ArmXmlKrakenDecodeRel` (grounded directly in 148 official Arm
`ISA_A64_xml` rows) at every non-wrapping `baseAddr`. -/
public theorem arm64V2HostOfBuild_loaded (choices : RelaxChoices) (globals : List String)
    (dirs : Program) (img : CodeImage)
    (hbuild : assembleArm64CodeImage choices globals dirs = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := arm64V2HostOfBuild choices globals dirs img hbuild baseAddr
    let ablob := (assembleArm64CodeImage_spec choices globals dirs img hbuild).choose
    h.prog = arm64AssembledProg choices dirs ablob ∧
    h.layout.toSpec = mkArm64V2Layout baseAddr ∧
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h := by
  let ablob := (assembleArm64CodeImage_spec choices globals dirs img hbuild).choose
  have hspec := (assembleArm64CodeImage_spec choices globals dirs img hbuild).choose_spec
  have hsz63 : ablob.bytes.size < 2 ^ 63 := by rw [hspec.2.1]; exact hspec.2.2.2.2.1
  let dig := LeanQbe.T.Asm.CodeBlob.computeDigest .aarch64 img.text
  obtain ⟨hu, hsym, href⟩ := assembleArm64_codeBlob_refines hspec.1 hsz63 baseAddr dig
  have heqBlob : (⟨LeanQbe.T.Asm.Arch.aarch64, ablob.bytes, dig⟩ : LeanQbe.T.Asm.CodeBlob) =
      LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64 img.text := by
    rw [LeanQbe.T.Asm.CodeBlob.mkChecked]
    exact congrArg (fun b => (⟨LeanQbe.T.Asm.Arch.aarch64, b, dig⟩ : LeanQbe.T.Asm.CodeBlob))
      hspec.2.1
  have hrefImg : LeanQbe.T.Asm.CodeBlobRefinesProg
      (ArmXmlKrakenDecodeRel baseAddr (lookupLabel ablob.labels) (lookupPoolAddr ablob)) 4
      arm64EvalWord arm64LabelsOf (arm64AssembledProg choices dirs ablob)
      (mkArm64V2Layout baseAddr) (LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64 img.text) :=
    heqBlob ▸ href
  have hpool : Arm64PoolSound img.text (lookupPoolAddr ablob) :=
    hspec.2.1 ▸ assembleArm64_poolSound hspec.1
  refine ⟨rfl, rfl, {
    arch_eq := hspec.2.2.1
    blob_digest_ok := LeanQbe.T.Asm.CodeBlob.verifyDigest_mkChecked .aarch64 img.text
    fits_addr := hfit
    layout_start := rfl
    labels_unique := fun i j l hi hj => hu i j l hi hj
    refines_prog := ⟨lookupLabel ablob.labels, lookupPoolAddr ablob, hpool, hrefImg⟩
    entry_addr := fun e he => by
      obtain ⟨k, _, hgk, hoff, hlab⟩ := hsym e.1 e.2 (hspec.2.2.2.2.2.1 e he)
      exact ⟨k, hgk, hoff, hlab⟩ }⟩

/-- Every `assembleArm64CodeImage` build yields 4-byte-aligned
`Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel` at every 4-byte-aligned non-wrapping
`baseAddr` (matching mandatory AArch64 4-byte PC alignment per Arm ARM §D1.10.2). -/
public theorem arm64V2HostOfBuild_loaded_aligned (choices : RelaxChoices) (globals : List String)
    (dirs : Program) (img : CodeImage)
    (hbuild : assembleArm64CodeImage choices globals dirs = .ok img)
    (baseAddr : Int64) (hbase4 : baseAddr.toUInt64.toNat % 4 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := arm64V2HostOfBuild choices globals dirs img hbuild baseAddr
    let ablob := (assembleArm64CodeImage_spec choices globals dirs img hbuild).choose
    h.prog = arm64AssembledProg choices dirs ablob ∧
    h.layout.toSpec = mkArm64V2Layout baseAddr ∧
    Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel img baseAddr h := by
  obtain ⟨hprog, hlay, hload⟩ :=
    arm64V2HostOfBuild_loaded choices globals dirs img hbuild baseAddr hfit
  exact ⟨hprog, hlay, hload.toAligned hbase4⟩

private theorem arm64_tablesOk_of_refines_sz4
    {DR : LeanQbe.T.Asm.DecodeRelType Instr}
    (hsz4 : ∀ bs sz ins pc labels, DR bs sz ins pc labels → sz = 4)
    {blob : LeanQbe.T.Asm.CodeBlob} {h : _root_.Host}
    (hu : @_root_.Host.LabelsUnique h)
    (href : LeanQbe.T.Asm.CodeBlobRefinesProg DR 4 arm64EvalWord
      arm64LabelsOf h.prog h.layout.toSpec blob)
    {tables : List CallTable}
    (htbl : ∀ tbl ∈ tables, ∃ k : Nat, (armFrame.emitTable tbl).IsInfixAt h.prog k) :
    armTarget.TablesOk h tables := by
  refine armEmitTable_tablesOk h (fun i j l hi hj => hu i j l hi hj) fun tbl hmem => ?_
  obtain ⟨k, hinf⟩ := htbl tbl hmem
  refine ⟨k, hinf, fun j hj => ?_⟩
  have hlenE : (armFrame.emitTable tbl).length = tbl.targets.length + 1 := by
    simp [armEmitTable, emitClean]
  have hget : h.prog[k + 1 + j]? = some (.instr (armJmpI (tbl.targets[j]'hj))) := by
    have h1 := List.isInfixAt_iff_getElem?.mp hinf (j + 1) (hlenE.symm ▸ Nat.succ_lt_succ hj)
    rw [show k + (j + 1) = k + 1 + j from by rw [Nat.add_comm j 1, ← Nat.add_assoc]] at h1
    simpa [armEmitTable, emitClean] using h1
  have hlt : k + 1 + j < h.prog.length := (List.getElem?_eq_some_iff.mp hget).1
  have heq : h.prog[k + 1 + j]'hlt = .instr (armJmpI (tbl.targets[j]'hj)) :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
  have hcur := href.2.2 (k + 1 + j) hlt
  simp only [heq] at hcur
  exact hsz4 _ _ _ _ _ (hcur.2.2 [])

/-- **AArch64 `CodeBlobRefinesProg` Trampoline-Table Realization (`IC-4d`)**:
For ANY host `h` with unique labels whose program refines a code blob under
`ArmXmlKrakenDecodeRel`, every emitted 4-byte `.text` trampoline table `armFrame.emitTable tbl`
present in `h.prog` satisfies `armTarget.TablesOk h tables`. -/
public theorem arm64_tablesOk_of_refines {baseAddr : Int64}
    {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {blob : LeanQbe.T.Asm.CodeBlob} {h : _root_.Host}
    (hu : @_root_.Host.LabelsUnique h)
    (href : LeanQbe.T.Asm.CodeBlobRefinesProg
      (ArmXmlKrakenDecodeRel baseAddr labelsNat poolAddr) 4 arm64EvalWord
      arm64LabelsOf h.prog h.layout.toSpec blob)
    {tables : List CallTable}
    (htbl : ∀ tbl ∈ tables, ∃ k : Nat, (armFrame.emitTable tbl).IsInfixAt h.prog k) :
    armTarget.TablesOk h tables :=
  arm64_tablesOk_of_refines_sz4 (fun _ _ _ _ _ hr => hr.1) hu href htbl

/-- Direct 4-byte `mkArm64V2Layout` trampoline-table realization (`IC-4d`): discharges
`armTarget.TablesOk` in 1 line for `arm64RoHostOfBuild` and `arm64V2HostOfBuild` hosts. -/
public theorem arm64_tablesOk_of_v2Layout {baseAddr : Int64} {h : _root_.Host}
    (hu : @_root_.Host.LabelsUnique h)
    (hlay : h.layout.toSpec = mkArm64V2Layout baseAddr)
    {tables : List CallTable}
    (htbl : ∀ tbl ∈ tables, ∃ k : Nat, (armFrame.emitTable tbl).IsInfixAt h.prog k) :
    armTarget.TablesOk h tables := by
  refine armEmitTable_tablesOk h (fun i j l hi hj => hu i j l hi hj) fun tbl hmem => ?_
  obtain ⟨k, hinf⟩ := htbl tbl hmem
  exact ⟨k, hinf, fun j _ => congrFun (congrArg Kraken.LayoutSpec.instrSize hlay) (k + 1 + j)⟩

/-- Contiguous `tables.flatMap armFrame.emitTable` corollary of `arm64_tablesOk_of_v2Layout`. -/
public theorem arm64_tablesOk_of_v2Layout_flatMap {baseAddr : Int64} {h : _root_.Host}
    (hu : @_root_.Host.LabelsUnique h)
    (hlay : h.layout.toSpec = mkArm64V2Layout baseAddr)
    {tables : List CallTable} {k₀ : Nat}
    (hinf : (tables.flatMap armFrame.emitTable).IsInfixAt h.prog k₀) :
    armTarget.TablesOk h tables :=
  arm64_tablesOk_of_v2Layout hu hlay (emitTables_infix_of_flatMap hinf)

/-- **AArch64 `CodeImage` Trampoline-Table Realization (`IC-4c`)**:
For ANY host `h` satisfying `Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h`, every
emitted 4-byte `.text` trampoline table present in `h.prog` satisfies `armTarget.TablesOk`. -/
public theorem arm64_tablesOk_of_codeImage {img : CodeImage} {baseAddr : Int64}
    {h : _root_.Host} (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    {tables : List CallTable}
    (htbl : ∀ tbl ∈ tables, ∃ k : Nat, (armFrame.emitTable tbl).IsInfixAt h.prog k) :
    armTarget.TablesOk h tables := by
  rcases hload.refines_prog with ⟨_, _, _, href⟩
  exact arm64_tablesOk_of_refines hload.labels_unique href htbl

/-- Contiguous `tables.flatMap armFrame.emitTable` corollary of `arm64_tablesOk_of_codeImage`. -/
public theorem arm64_tablesOk_of_codeImage_flatMap {img : CodeImage} {baseAddr : Int64}
    {h : _root_.Host} (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    {tables : List CallTable} {k₀ : Nat}
    (hinf : (tables.flatMap armFrame.emitTable).IsInfixAt h.prog k₀) :
    armTarget.TablesOk h tables :=
  arm64_tablesOk_of_codeImage hload (emitTables_infix_of_flatMap hinf)

/-- 4 KiB page-aligned (`Arm64V2PageCodeLoaded`) trampoline-table realization. -/
public theorem arm64_tablesOk_of_pageCodeImage {img : CodeImage} {baseAddr : Int64}
    {h : _root_.Host} (hload : Arm64V2PageCodeLoaded img baseAddr h)
    {tables : List CallTable}
    (htbl : ∀ tbl ∈ tables, ∃ k : Nat, (armFrame.emitTable tbl).IsInfixAt h.prog k) :
    armTarget.TablesOk h tables := by
  rcases hload.loaded.refines_prog with ⟨_, _, _, href⟩
  exact arm64_tablesOk_of_refines_sz4 (fun _ _ _ _ _ hr => hr.2.1) hload.labels_unique href htbl

/-- Contiguous `tables.flatMap armFrame.emitTable` corollary of
`arm64_tablesOk_of_pageCodeImage`. -/
public theorem arm64_tablesOk_of_pageCodeImage_flatMap {img : CodeImage} {baseAddr : Int64}
    {h : _root_.Host} (hload : Arm64V2PageCodeLoaded img baseAddr h)
    {tables : List CallTable} {k₀ : Nat}
    (hinf : (tables.flatMap armFrame.emitTable).IsInfixAt h.prog k₀) :
    armTarget.TablesOk h tables :=
  arm64_tablesOk_of_pageCodeImage hload (emitTables_infix_of_flatMap hinf)

/-- Direct `assembleArm64CodeImage {}` corollary of `arm64_tablesOk_of_codeImage`. -/
public theorem arm64_tablesOk_of_build (globals : List String) (dirs : Program)
    (img : CodeImage) (hbuild : assembleArm64CodeImage {} globals dirs = .ok img)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {tables : List CallTable}
    (htbl : ∀ tbl ∈ tables, ∃ k : Nat, (armFrame.emitTable tbl).IsInfixAt dirs k) :
    armTarget.TablesOk (arm64V2HostOfBuild {} globals dirs img hbuild baseAddr) tables := by
  obtain ⟨hprog, _, hload⟩ := arm64V2HostOfBuild_loaded {} globals dirs img hbuild baseAddr hfit
  refine arm64_tablesOk_of_codeImage hload fun tbl hmem => ?_
  obtain ⟨k, r, hr⟩ := htbl tbl hmem
  refine ⟨k, r ++ arm64PoolTailDirs (assembleArm64CodeImage_spec {} globals dirs img hbuild).choose,
    ?_⟩
  rw [hprog, arm64AssembledProg, expandArm64Nops_default]
  have hle : k ≤ dirs.length := by
    have hlen := congrArg List.length hr
    rw [List.length_drop, List.length_append] at hlen
    have hpos : 0 < dirs.length - k :=
      hlen.symm ▸ Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _)
    exact Nat.le_of_lt (Nat.lt_of_sub_pos hpos)
  rw [List.drop_append_of_le_length hle, ← hr, List.append_assoc]

end LeanQbe.T.Arm64.AsmV2.NativeBridge

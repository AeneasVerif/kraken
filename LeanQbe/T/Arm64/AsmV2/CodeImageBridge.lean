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

## Alignment & Claims-Compatibility Note

Unaligned `ArmXmlKrakenDecodeRel`, `Arm64V2CodeLoaded ArmXmlKrakenDecodeRel`, and
`arm64V2HostOfBuild_loaded` do not themselves enforce `baseAddr % 4 = 0` and are retained strictly
as internal lifting layers and for `LeanQbe/Claims/Arm64/AsmV2.lean` compatibility. External
callers targeting AArch64 hardware (Arm ARM §D1.10.2) should use `Arm64V2AlignedCodeLoaded`
(`ArmXmlKrakenNoPageDecodeRel`), `Arm64V2PageCodeLoaded` (`ArmXmlKrakenPageDecodeRel`), or
`Arm64V2RoCodeLoaded` (`LeanQbe/T/Arm64/Native/ByteSemRo.lean`).

## Literal pool

`ArmXmlKrakenDecodeRel` takes the load address, the layout's image-relative label offsets and
the literal-pool offsets as arguments. `Arm64V2CodeLoaded` quantifies the two tables once per
image and ties the pool table to the image bytes (`Arm64PoolSound`): a PC-relative literal load
that Kraken executes as "return the constant" reads eight image bytes that hold that constant.
`assembleArm64` instantiates the tables with `lookupLabel blob.labels` and `lookupPoolAddr blob`
(`assembleArm64_poolSound`, `arm64V2HostOfBuild_loaded_aligned`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.AsmV2.NativeBridge

open Std
open Kraken (Labels Layout)
open LeanQbe.T
open LeanQbe.T.Asm
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Native

/-- Canonical 64-bit NOP `_root_.Instr` (`{ width := .W64, op := .NOP }`). -/
public abbrev arm64NopInstr : _root_.Instr := ⟨.W64, .NOP⟩

/-- Decode the first 4 little-endian bytes of `bs` into a 32-bit A64 instruction word. -/
@[expose] public def armDecodeWordList (bs : List UInt8) : Option (BitVec 32) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    some (BitVec.ofNat 32
      (b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24)))
  | _ => none

/-- AArch64 decode relations of a loaded image: indexed by the load address, the layout's
image-relative label offsets, and the image-relative offsets of literal-pool constants. -/
public abbrev Arm64V2DecodeRel : Type :=
  Int64 → (String → Option Nat) → (UInt64 → Option Nat) →
    LeanQbe.T.Asm.DecodeRelType _root_.Instr

/-- **Internal / Claims-compatibility-only** unaligned external-ISA decode relation grounded in
the `148` official Arm `ISA_A64_xml` `<regdiagram>` rows (`ArmXmlSpec.decodeWord`) and
`ArmMatchesKraken` against `Kraken.AArch64.Instr`.

The four bytes at address `pc = baseAddr + pcOff` of an image loaded at `baseAddr` decode to a
row that matches `ins` at image offset `pcOff`, where branch and literal targets resolve through
the layout's label offsets `labelsNat` (each agreeing with the absolute label map `labels`) and
literal-pool loads through `poolAddr`.

Retained without a `baseAddr % 4 = 0` conjunct strictly as an internal lifting layer and for
`LeanQbe/Claims/Arm64/AsmV2.lean` compatibility; external callers should use
`ArmXmlKrakenNoPageDecodeRel` (`baseAddr % 4 = 0`, Arm ARM §D1.10.2) or
`ArmXmlKrakenPageDecodeRel` (`baseAddr % 4096 = 0`). -/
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

/-- Any instruction accepted by `encodeInstr` with `resolvePage? := none` avoids 4 KiB
page-relative label resolution (`ADRP (.label _)` and `ADD :lo12:(.label _)`). -/
public theorem noPageRelInstr_of_encodeInstr_none
    {resolveLabel : String → Except String Int}
    {resolvePool : ConstExpr → Except String Int}
    {ins : _root_.Instr} {w : BitVec 32}
    (h : encodeInstr resolveLabel resolvePool ins none = .ok w) :
    noPageRelInstr ins = true := by
  rcases ins with ⟨width, op⟩
  cases op with
  | ADRP dst tgt =>
    cases tgt with
    | label l =>
      simp [encodeInstr, selectEncoding, resolveAdrpTarget, bind, Except.bind] at h
    | _ => rfl
  | ADD_e rd rn rhs =>
    cases rhs with
    | ext _ => rfl
    | imm im =>
      rcases im with ⟨imm, sh⟩
      cases imm with
      | lo12 inner =>
        cases inner with
        | label l =>
          cases sh <;>
            simp [encodeInstr, selectEncoding, selectAddSubE, resolveAddSubImm12,
              resolveUImm, evalConstInt, bind, Except.bind] at h
        | _ => rfl
      | _ => rfl
  | _ => rfl

/-- Any instruction satisfying non-page-relative `ArmMatchesKraken` satisfies
`noPageRelInstr ins = true`. -/
public theorem noPageRelInstr_of_armMatchesKraken
    {dec : ArmXmlDecoded} {ins : _root_.Instr} {pc : Nat}
    {labels : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    (h : ArmMatchesKraken dec ins pc labels poolAddr) :
    noPageRelInstr ins = true := by
  rcases ins with ⟨w, op⟩
  cases op with
  | ADRP _ tgt =>
    cases tgt with
    | label _ => exact False.elim h.2.2.2
    | _ => rfl
  | ADD_e _ _ rhs =>
    cases rhs with
    | ext _ => rfl
    | imm im =>
      rcases im with ⟨imm, sh⟩
      cases imm with
      | lo12 inner =>
        cases inner with
        | label _ =>
          rcases h with ⟨_, _, _, _, _, v, hv, _⟩
          simp [evalConstInt, bind, Except.bind] at hv
        | _ => rfl
      | _ => rfl
  | _ => rfl

/-- Upgrade `ArmXmlKrakenDecodeRel` at any 4-byte-aligned `baseAddr` to
`ArmXmlKrakenNoPageDecodeRel`. -/
public theorem ArmXmlKrakenNoPageDecodeRel_of_decodeRel
    {baseAddr : Int64} {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {bs : List UInt8} {sz : Nat} {ins : _root_.Instr} {pc : Int64}
    {labels : Kraken.Label → Int64}
    (hbase4 : baseAddr.toUInt64.toNat % 4 = 0)
    (h : ArmXmlKrakenDecodeRel baseAddr labelsNat poolAddr bs sz ins pc labels) :
    ArmXmlKrakenNoPageDecodeRel baseAddr labelsNat poolAddr bs sz ins pc labels := by
  have ⟨_, _, _, _, _, _, _, _, hm⟩ := h
  exact ⟨hbase4, noPageRelInstr_of_armMatchesKraken hm, h⟩

/-- `ArmXmlKrakenNoPageDecodeRel` rejects every non-4-byte-aligned load base (e.g. `0x400001`). -/
public theorem ArmXmlKrakenNoPageDecodeRel_rejects_unaligned
    {baseAddr : Int64} (hne : baseAddr.toUInt64.toNat % 4 ≠ 0)
    (labelsNat : String → Option Nat) (poolAddr : UInt64 → Option Nat)
    (bs : List UInt8) (sz : Nat) (ins : _root_.Instr) (pc : Int64)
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
  else
    match evalConstInt e with
    | .ok v => some (Int.toBytes n v)
    | .error _ => none

/-- Constant 4-byte-per-instruction `Kraken.LayoutSpec` for AArch64 starting at `baseAddr`. -/
@[expose, instance_reducible] public def mkArm64V2Layout (baseAddr : Int64) :
    Kraken.LayoutSpec _root_.Instr ConstExpr where
  start := baseAddr
  instrSize := fun _ => 4
  instrSize_pos := fun _ => by decide

/-- Construct a Kraken AArch64 `_root_.Host` from `prog`, `layout`, and `< 2^64` byte bound. -/
@[reducible, expose] public def mkArm64V2Host (prog : _root_.Program)
    (layout : Kraken.LayoutSpec _root_.Instr ConstExpr)
    (hsmall : (layout.apply prog).sizeBefore prog.length < 2 ^ 64) :
    _root_.Host :=
  _root_.Host.ofLayout prog layout hsmall

/-- Label lookup function extracted from a Kraken AArch64 `Executable`. -/
@[expose] public def arm64LabelsOf (exe : _root_.Executable) : Kraken.Label → Int64 :=
  (Kraken.Executable.labels exe).label!

/-- Encode one 32-bit word as 4 little-endian bytes. -/
@[expose] public def u32ToLEBytes (w : BitVec 32) : ByteArray :=
  pushU32LE .empty w

/-- Encode one 64-bit value as 8 little-endian bytes. -/
@[expose] public def u64ToLEBytes (v : UInt64) : ByteArray :=
  pushU64LE .empty v

/-- Expand `RelaxChoices` NOP padding before each label in `dirs`. -/
@[expose] public def expandArm64Nops (choices : RelaxChoices) : _root_.Program → _root_.Program
  | [] => []
  | .label l :: rest =>
    List.replicate (choices.padNopsBeforeLabel l) (.instr arm64NopInstr) ++
      .label l :: expandArm64Nops choices rest
  | d :: rest => d :: expandArm64Nops choices rest

/-- Alignment pad + deduplicated 8-byte literal-pool tail directives for `ablob`. -/
@[expose] public def arm64PoolTailDirs (ablob : Arm64CodeBlob) : _root_.Program :=
  (if ablob.needPadWord then [.byteArray (u32ToLEBytes 0#32)] else []) ++
  ablob.poolEntries.map fun v => .byteArray (u64ToLEBytes v)

/-- Full assembled AArch64 Kraken `Program` matching `ablob.bytes` byte-for-byte. -/
@[expose] public def arm64AssembledProg (choices : RelaxChoices) (dirs : _root_.Program)
    (ablob : Arm64CodeBlob) : _root_.Program :=
  expandArm64Nops choices dirs ++ arm64PoolTailDirs ablob

public theorem expandArm64Nops_default (dirs : _root_.Program) :
    expandArm64Nops {} dirs = dirs := by
  induction dirs with
  | nil => rfl
  | cons d rest ih =>
    cases d <;> simp [expandArm64Nops, ih]

/-- Build a validated, relocation-free AArch64 `CodeImage` directly from `dirs` via
`Arm64/AsmV2` (`assembleArm64`, grounded in 148 official Arm `ISA_A64_xml` rows, zero ELF). -/
@[expose] public def assembleArm64CodeImage (choices : RelaxChoices) (globals : List String)
    (dirs : _root_.Program) : Except String CodeImage := do
  let ablob ← assembleArm64 dirs choices
  if !(ablob.bytes.size < 2 ^ 63) then
    throw "assembleArm64CodeImage: code image exceeds 2^63 bytes"
  let entries ← globals.mapM fun g =>
    match lookupLabel ablob.labels g with
    | some off => Except.ok (g, off)
    | none => Except.error s!"assembleArm64CodeImage: missing entry symbol '{g}'"
  ({ arch := .aarch64, text := ablob.bytes, entries : CodeImage }).checkValid globals

private theorem mapM_entries_mem {lbls : List (String × Nat)} :
    ∀ (gs : List String) (es : List (String × Nat)),
      gs.mapM (fun g => match lookupLabel lbls g with
        | some off => Except.ok (g, off)
        | none => Except.error s!"assembleArm64CodeImage: missing entry symbol '{g}'") = .ok es →
      ∀ e ∈ es, lookupLabel lbls e.1 = some e.2
  | [], es, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; intro _ hm; cases hm
  | g :: gs, es, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hget : lookupLabel lbls g with
    | none => rw [hget] at h; cases h
    | some off =>
      rw [hget] at h; dsimp only at h
      cases htl : List.mapM (m := Except String) (fun g => match lookupLabel lbls g with
          | some off => Except.ok (g, off)
          | none => Except.error s!"assembleArm64CodeImage: missing entry symbol '{g}'") gs with
      | error _ => rw [htl] at h; cases h
      | ok tl =>
        rw [htl] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        intro e hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hget
        · exact mapM_entries_mem gs tl htl e hm'

public theorem assembleArm64CodeImage_spec (choices : RelaxChoices) (globals : List String)
    (dirs : _root_.Program) (img : CodeImage)
    (h : assembleArm64CodeImage choices globals dirs = .ok img) :
    ∃ (ablob : Arm64CodeBlob),
      assembleArm64 dirs choices = .ok ablob ∧
      ablob.bytes = img.text ∧
      img.arch = .aarch64 ∧ 0 < img.text.size ∧ img.text.size < 2 ^ 63 ∧
      (∀ e ∈ img.entries, lookupLabel ablob.labels e.1 = some e.2) ∧
      ∀ g ∈ globals, ∃ off, img.entry? g = some off ∧ off < img.text.size := by
  unfold assembleArm64CodeImage at h; dsimp only [bind, Except.bind] at h
  cases ha : assembleArm64 dirs choices with
  | error _ => rw [ha] at h; cases h
  | ok ablob =>
    rw [ha] at h; dsimp only at h
    split at h
    · cases h
    · next hlt =>
      have hsz : ablob.bytes.size < 2 ^ 63 := by simpa using hlt
      cases hm : List.mapM (m := Except String) (fun g => match lookupLabel ablob.labels g with
          | some off => Except.ok (g, off)
          | none => Except.error s!"assembleArm64CodeImage: missing entry symbol '{g}'")
          globals with
      | error _ => rw [hm] at h; cases h
      | ok entries =>
        rw [hm] at h; dsimp only at h
        obtain ⟨heq, _, _, _, _, hcov⟩ := CodeImage.checkValid_spec _ _ _ h
        refine ⟨ablob, rfl, (congrArg CodeImage.text heq).symm,
          by rw [heq], by rwa [heq], by rwa [heq], ?_, fun g hg => by rw [heq]; exact hcov g hg⟩
        intro e he; have he' : e ∈ entries := by rw [heq] at he; exact he
        exact mapM_entries_mem globals entries hm e he'

private theorem byteArray_toList_extract (bs : ByteArray) (lo hi : Nat) :
    (bs.extract lo hi).data.toList = (bs.data.toList.drop lo).take (hi - lo) := by
  apply List.ext_getElem
  · have h1 : (bs.extract lo hi).data.toList.length = (bs.extract lo hi).size :=
      Array.length_toList
    have h2 : bs.data.toList.length = bs.size := Array.length_toList
    rw [h1, ByteArray.size_extract, List.length_take, List.length_drop, h2]; omega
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
  rw [pushU32LE_data_toList, pushU32LE_data_toList, List.append_assoc]
  rfl

private theorem emitPool_data_toList (vals : List UInt64) (bs : ByteArray) :
    (emitPool vals bs).data.toList =
      bs.data.toList ++ (vals.flatMap fun v => (u64ToLEBytes v).data.toList) := by
  induction vals generalizing bs with
  | nil => simp [emitPool]
  | cons v rest ih =>
    simp only [emitPool, List.flatMap_cons]
    rw [ih, pushU64LE_data_toList, List.append_assoc]

private theorem u32ToLEBytes_size (w : BitVec 32) : (u32ToLEBytes w).size = 4 :=
  size_pushU32LE .empty w

private theorem u64ToLEBytes_size (v : UInt64) : (u64ToLEBytes v).size = 8 :=
  size_pushU64LE .empty v

private theorem assembleArm64_exact_bytes {dirs : _root_.Program} {choices : RelaxChoices}
    {ablob : Arm64CodeBlob} (h : assembleArm64 dirs choices = .ok ablob) :
    ∃ codeBuf : ByteArray,
      codeBuf.size = ablob.codeEnd ∧
      ablob.poolStart = (if ablob.needPadWord then ablob.codeEnd + 4 else ablob.codeEnd) ∧
      ablob.bytes.data.toList = codeBuf.data.toList ++
        (if ablob.needPadWord then (u32ToLEBytes 0#32).data.toList else []) ++
        (ablob.poolEntries.flatMap fun v => (u64ToLEBytes v).data.toList) := by
  have h0 := h
  unfold assembleArm64 at h0; simp only [bind, Except.bind] at h0
  cases h1 : pass1Aux choices dirs {} with
  | error _ => simp [h1] at h0
  | ok st =>
    simp only [h1] at h0
    split at h0
    · contradiction
    · rename_i res h2; rcases res with ⟨endPc, codeBuf⟩
      simp only at h0
      split at h0
      · cases h0
      · next hchk =>
        have hce : codeBuf.size = st.pc := by
          by_cases he : codeBuf.size = st.pc
          · exact he
          · exfalso; apply hchk; simp [he]
        simp only [Except.ok.injEq] at h0
        subst h0
        refine ⟨codeBuf, hce, rfl, ?_⟩
        dsimp only [Arm64CodeBlob.bytes, CodeBlob.mkChecked]
        rw [emitPool_data_toList]
        split <;> simp [pushU32LE_data_toList, List.append_assoc]

private theorem armDecodeWordList_of_readU32LE (bs : ByteArray) (off : Nat)
    (hoff : off + 4 ≤ bs.size) (tail : List UInt8) :
    armDecodeWordList ((bs.extract off (off + 4)).data.toList ++ tail) =
      some (readU32LE bs off) := by
  have hexLen : (bs.extract off (off + 4)).size = 4 := by rw [ByteArray.size_extract]; omega
  have hlen : (bs.extract off (off + 4)).data.toList.length = 4 := by
    rw [Array.length_toList]; exact hexLen
  have hk : ∀ (k : Nat) (hk4 : k < 4),
      ((bs.extract off (off + 4)).data.toList)[k]? = some (bs[off + k]'(by omega)) := by
    intro k hk4
    have hk' : k < (bs.extract off (off + 4)).data.toList.length := by omega
    rw [List.getElem?_eq_getElem hk']
    have hke : k < (bs.extract off (off + 4)).size := by omega
    change some ((bs.extract off (off + 4))[k]'hke) = _
    rw [ByteArray.getElem_extract hke]
  have h0 := hk 0 (by decide); have h1 := hk 1 (by decide)
  have h2 := hk 2 (by decide); have h3 := hk 3 (by decide)
  cases hL : (bs.extract off (off + 4)).data.toList with
  | nil => rw [hL] at hlen; cases hlen
  | cons b0 l1 =>
    cases l1 with
    | nil => rw [hL] at hlen; cases hlen
    | cons b1 l2 =>
      cases l2 with
      | nil => rw [hL] at hlen; cases hlen
      | cons b2 l3 =>
        cases l3 with
        | nil => rw [hL] at hlen; cases hlen
        | cons b3 l4 =>
          cases l4 with
          | cons _ _ => rw [hL] at hlen; simp at hlen
          | nil =>
            rw [hL] at h0 h1 h2 h3
            simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
              at h0 h1 h2 h3
            subst h0 h1 h2 h3
            simp only [List.cons_append, List.nil_append, armDecodeWordList, Option.some.injEq,
              readU32LE, byteAt, Nat.add_zero]
            simp only [show off < bs.size by omega, show off + 1 < bs.size by omega,
              show off + 2 < bs.size by omega, show off + 3 < bs.size by omega, ↓reduceDIte]

private theorem expandArm64Nops_definedLabels (choices : RelaxChoices) (dirs : _root_.Program) :
    _root_.Program.definedLabels (expandArm64Nops choices dirs) =
      _root_.Program.definedLabels dirs := by
  induction dirs with
  | nil => rfl
  | cons d rest ih =>
    cases d with
    | label l =>
      have hfn : _root_.Program.definedLabels
          (List.replicate (choices.padNopsBeforeLabel l)
            (Kraken.Directive.instr arm64NopInstr)) = [] := by
        induction choices.padNopsBeforeLabel l with
        | zero => rfl
        | succ _ ihk =>
          simp only [List.replicate_succ]
          change List.filterMap _ (Kraken.Directive.instr arm64NopInstr :: _) = []
          exact ihk
      change _root_.Program.definedLabels (List.replicate _ _ ++ (.label l :: _)) =
        l :: _root_.Program.definedLabels rest
      simp only [_root_.Program.definedLabels, List.filterMap_append] at *
      rw [hfn, List.nil_append, List.filterMap_cons]
      exact congrArg (List.cons l) ih
    | instr _ | byteArray _ | word _ _ =>
      change _root_.Program.definedLabels (_ :: _) = _root_.Program.definedLabels (_ :: _)
      simp only [_root_.Program.definedLabels, List.filterMap_cons]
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
    | nil => rfl
    | cons _ _ ih =>
      simp only [List.map_cons]
      change _root_.Program.definedLabels (Kraken.Directive.byteArray _ :: _) = []
      simp only [_root_.Program.definedLabels, List.filterMap_cons]
      exact ih
  unfold arm64PoolTailDirs
  change _root_.Program.definedLabels (_ ++ _) = []
  simp only [_root_.Program.definedLabels, List.filterMap_append] at h1 h2 ⊢
  rw [h1, h2]; rfl

private theorem arm64AssembledProg_definedLabels_eq (choices : RelaxChoices)
    (dirs : _root_.Program) (ablob : Arm64CodeBlob) :
    _root_.Program.definedLabels (arm64AssembledProg choices dirs ablob) =
      _root_.Program.definedLabels dirs := by
  unfold arm64AssembledProg
  change _root_.Program.definedLabels (expandArm64Nops choices dirs ++ arm64PoolTailDirs ablob) = _
  simp only [_root_.Program.definedLabels, List.filterMap_append]
  have h1 := expandArm64Nops_definedLabels choices dirs
  have h2 := arm64PoolTailDirs_definedLabels ablob
  simp only [_root_.Program.definedLabels] at h1 h2
  rw [h1, h2, List.append_nil]

private theorem pass1Aux_definedLabels_eq (choices : RelaxChoices) :
    ∀ (dirs : _root_.Program) (st st' : Pass1State),
      pass1Aux choices dirs st = .ok st' →
      st'.labelsRev.reverse.map Prod.fst =
        st.labelsRev.reverse.map Prod.fst ++ _root_.Program.definedLabels dirs
  | [], st, st', h => by
    simp only [pass1Aux, Except.ok.injEq] at h; subst h
    simp [_root_.Program.definedLabels]
  | d :: rest, st, st', h => by
    cases d with
    | label l =>
      simp only [pass1Aux] at h
      split at h; · contradiction
      split at h; · contradiction
      have ih := pass1Aux_definedLabels_eq choices rest
        { st with
          pc := st.pc + 4 * choices.padNopsBeforeLabel l
          labelsMap := st.labelsMap.insert l (st.pc + 4 * choices.padNopsBeforeLabel l)
          labelsRev := (l, st.pc + 4 * choices.padNopsBeforeLabel l) :: st.labelsRev }
        st' h
      simpa [_root_.Program.definedLabels, List.append_assoc] using ih
    | instr ins =>
      simp only [pass1Aux] at h
      cases hp : isPoolLoad ins with
      | none =>
        simp only [hp] at h
        exact pass1Aux_definedLabels_eq choices rest { st with pc := st.pc + 4 } st' h
      | some expr =>
        simp only [hp, bind, Except.bind] at h
        cases hev : evalConstInt expr with
        | error _ => simp [hev] at h
        | ok v =>
          simp only [hev] at h
          split at h
          · exact pass1Aux_definedLabels_eq choices rest { st with pc := st.pc + 4 } st' h
          · exact pass1Aux_definedLabels_eq choices rest
              { st with
                pc := st.pc + 4
                poolMap := st.poolMap.insert (UInt64.ofBitVec (BitVec.ofInt 64 v)) st.poolVals.size
                poolVals := st.poolVals.push (UInt64.ofBitVec (BitVec.ofInt 64 v)) } st' h
    | byteArray _ | word _ _ => simp [pass1Aux] at h

private theorem assembleArm64_definedLabels_nodup {dirs : _root_.Program} {choices : RelaxChoices}
    {ablob : Arm64CodeBlob} (h : assembleArm64 dirs choices = .ok ablob) :
    (_root_.Program.definedLabels (arm64AssembledProg choices dirs ablob)).Nodup := by
  rw [arm64AssembledProg_definedLabels_eq]
  have hs := assembleArm64_sound dirs choices ablob h
  have hnd := hs.2.2.2.1
  have h0 := h
  unfold assembleArm64 at h0; simp only [bind, Except.bind] at h0
  cases h1 : pass1Aux choices dirs {} with
  | error _ => simp [h1] at h0
  | ok st =>
    simp only [h1] at h0
    split at h0; · contradiction
    · rename_i res h2; rcases res with ⟨endPc, codeBuf⟩; simp only at h0
      split at h0; · cases h0
      · simp only [Except.ok.injEq] at h0; subst h0
        have heq := pass1Aux_definedLabels_eq choices dirs {} st h1
        simp only [List.reverse_nil, List.map_nil, List.nil_append] at heq
        rwa [← heq]

/-- Uniform byte size of each AArch64 `Directive` under `mkArm64V2Layout`. -/
@[expose] public def arm64DirSize : _root_.Directive → Nat
  | .label _ => 0
  | .instr _ => 4
  | .byteArray bs => bs.size
  | .word n _ => n

private theorem arm64V2Layout_size_eq (baseAddr : Int64) (d : _root_.Directive) (i : Nat) :
    (mkArm64V2Layout baseAddr).size d i = arm64DirSize d := by
  cases d <;> rfl

private theorem arm64V2Layout_mapIdx_map_size (baseAddr : Int64) :
    ∀ (p : _root_.Program) (s : Nat),
      (p.mapIdx fun i d =>
        ({ directive := d
           size := (mkArm64V2Layout baseAddr).size d (s + i) } :
          Kraken.Sized _root_.Directive)).map (·.size) = p.map arm64DirSize
  | [], _ => rfl
  | d :: rest, s => by
    simp only [List.mapIdx_cons, List.map_cons]
    congr 1
    · exact arm64V2Layout_size_eq baseAddr d (s + 0)
    · simpa only [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using
        arm64V2Layout_mapIdx_map_size baseAddr rest (s + 1)

public theorem arm64V2Layout_sizeBefore_eq_sum (baseAddr : Int64) (p : _root_.Program)
    (k : Nat) :
    ((mkArm64V2Layout baseAddr).apply p).sizeBefore k =
      ((p.take k).map arm64DirSize).sum := by
  rw [Kraken.Executable.sizeBefore, Kraken.LayoutSpec.apply_eq]
  have h := arm64V2Layout_mapIdx_map_size baseAddr p 0
  simp only [Nat.zero_add] at h
  rw [List.map_take, h, ← List.map_take]

private theorem replicate_nop_dirSize_sum (n : Nat) :
    ((List.replicate n (Kraken.Directive.instr arm64NopInstr)).map arm64DirSize).sum = 4 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.map_cons, List.sum_cons, arm64DirSize, ih]
    omega

private theorem pass1Aux_pc_eq_sum (choices : RelaxChoices) :
    ∀ (dirs : _root_.Program) (st st' : Pass1State),
      pass1Aux choices dirs st = .ok st' →
      st'.pc = st.pc + ((expandArm64Nops choices dirs).map arm64DirSize).sum
  | [], st, st', h => by
    simp only [pass1Aux, Except.ok.injEq] at h; subst h
    simp [expandArm64Nops]
  | d :: rest, st, st', h => by
    cases d with
    | label l =>
      simp only [pass1Aux] at h
      split at h; · contradiction
      split at h; · contradiction
      have ih := pass1Aux_pc_eq_sum choices rest
        { st with
          pc := st.pc + 4 * choices.padNopsBeforeLabel l
          labelsMap := st.labelsMap.insert l (st.pc + 4 * choices.padNopsBeforeLabel l)
          labelsRev := (l, st.pc + 4 * choices.padNopsBeforeLabel l) :: st.labelsRev }
        st' h
      simp only [expandArm64Nops, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        arm64DirSize, replicate_nop_dirSize_sum]
      dsimp only at ih; omega
    | instr ins =>
      simp only [pass1Aux] at h
      cases hp : isPoolLoad ins with
      | none =>
        simp only [hp] at h
        have ih := pass1Aux_pc_eq_sum choices rest { st with pc := st.pc + 4 } st' h
        simp only [expandArm64Nops, List.map_cons, List.sum_cons, arm64DirSize]
        dsimp only at ih; omega
      | some expr =>
        simp only [hp, bind, Except.bind] at h
        cases hev : evalConstInt expr with
        | error _ => simp [hev] at h
        | ok v =>
          simp only [hev] at h
          split at h
          · have ih := pass1Aux_pc_eq_sum choices rest { st with pc := st.pc + 4 } st' h
            simp only [expandArm64Nops, List.map_cons, List.sum_cons, arm64DirSize]
            dsimp only at ih; omega
          · have ih := pass1Aux_pc_eq_sum choices rest
              { st with
                pc := st.pc + 4
                poolMap := st.poolMap.insert (UInt64.ofBitVec (BitVec.ofInt 64 v)) st.poolVals.size
                poolVals := st.poolVals.push (UInt64.ofBitVec (BitVec.ofInt 64 v)) } st' h
            simp only [expandArm64Nops, List.map_cons, List.sum_cons, arm64DirSize]
            dsimp only at ih; omega
    | byteArray _ | word _ _ => simp [pass1Aux] at h

private theorem assembleArm64_codeEnd_eq_sum {dirs : _root_.Program} {choices : RelaxChoices}
    {ablob : Arm64CodeBlob} (h : assembleArm64 dirs choices = .ok ablob) :
    ((expandArm64Nops choices dirs).map arm64DirSize).sum = ablob.codeEnd := by
  have h0 := h
  unfold assembleArm64 at h0; simp only [bind, Except.bind] at h0
  cases h1 : pass1Aux choices dirs {} with
  | error _ => simp [h1] at h0
  | ok st =>
    simp only [h1] at h0
    split at h0; · contradiction
    · rename_i res h2; rcases res with ⟨endPc, codeBuf⟩; simp only at h0
      split at h0; · cases h0
      · simp only [Except.ok.injEq] at h0; subst h0
        have heq := pass1Aux_pc_eq_sum choices dirs {} st h1
        change st.pc = 0 + _ at heq
        dsimp only; omega

private theorem definedLabels_mem_iff {p : _root_.Program} {l : Kraken.Label} :
    l ∈ _root_.Program.definedLabels p ↔ ∃ k : Nat, p[k]? = some (.label l) := by
  induction p with
  | nil => simp [_root_.Program.definedLabels]
  | cons d rest ih =>
    cases d with
    | label l₀ =>
      dsimp only [_root_.Program.definedLabels, List.filterMap_cons]
      rw [List.mem_cons]
      change l = l₀ ∨ l ∈ _root_.Program.definedLabels rest ↔ _
      rw [ih]
      constructor
      · intro hm
        rcases hm with rfl | ⟨k, hk⟩
        · exact ⟨0, rfl⟩
        · exact ⟨k + 1, hk⟩
      · intro ⟨k, hgk⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq,
            Kraken.Directive.label.injEq] at hgk
          exact Or.inl hgk.symm
        | succ k' => exact Or.inr ⟨k', hgk⟩
    | instr _ | byteArray _ | word _ _ =>
      dsimp only [_root_.Program.definedLabels, List.filterMap_cons]
      change l ∈ _root_.Program.definedLabels rest ↔ _
      rw [ih]
      constructor
      · intro ⟨k, hk⟩; exact ⟨k + 1, hk⟩
      · intro ⟨k, hgk⟩
        cases k with
        | zero => simp at hgk
        | succ k' => exact ⟨k', hgk⟩

private theorem definedLabels_nodup_implies_labelsUnique :
    ∀ p : _root_.Program, (_root_.Program.definedLabels p).Nodup →
      ∀ (i j : Nat) (l : Kraken.Label),
        p[i]? = some (.label l) → p[j]? = some (.label l) → i = j
  | [], _, i, _, _, hi, _ => by simp at hi
  | d :: rest, hnd, i, j, l, hi, hj => by
    cases d with
    | label l₀ =>
      simp only [_root_.Program.definedLabels, List.filterMap_cons, List.nodup_cons] at hnd
      cases i <;> cases j
      · rfl
      · rename_i j'
        simp only [List.getElem?_cons_zero, Option.some.injEq,
          Kraken.Directive.label.injEq] at hi
        subst hi
        exact absurd (definedLabels_mem_iff.mpr ⟨j', hj⟩) hnd.1
      · rename_i i'
        simp only [List.getElem?_cons_zero, Option.some.injEq,
          Kraken.Directive.label.injEq] at hj
        subst hj
        exact absurd (definedLabels_mem_iff.mpr ⟨i', hi⟩) hnd.1
      · exact congrArg Nat.succ (definedLabels_nodup_implies_labelsUnique rest hnd.2 _ _ l hi hj)
    | instr _ | byteArray _ | word _ _ =>
      simp only [_root_.Program.definedLabels, List.filterMap_cons] at hnd
      cases i <;> cases j <;> try simp at hi hj
      exact congrArg Nat.succ (definedLabels_nodup_implies_labelsUnique rest hnd _ _ l hi hj)

private theorem replicate_append_getElem?_ge {α : Type _} :
    ∀ (n k : Nat) (x : α) (xs : List α),
      (List.replicate n x ++ xs)[n + k]? = xs[k]?
  | 0, _, _, _ => by simp
  | n + 1, k, x, xs => by
    simp only [List.replicate_succ, List.cons_append, Nat.succ_add, List.getElem?_cons_succ]
    exact replicate_append_getElem?_ge n k x xs

private theorem replicate_append_getElem_lt {α : Type _} :
    ∀ (n k : Nat) (x : α) (xs : List α) (_hlt : k < n)
      (hk : k < (List.replicate n x ++ xs).length),
      (List.replicate n x ++ xs)[k] = x
  | 0, _, _, _, hlt, _ => by omega
  | n + 1, 0, x, xs, _, _ => rfl
  | n + 1, k + 1, x, xs, hlt, hk => by
    simp only [List.replicate_succ, List.cons_append, List.getElem_cons_succ]
    exact replicate_append_getElem_lt n k x xs (by omega) _

private theorem replicate_append_getElem_ge {α : Type _} :
    ∀ (n m : Nat) (x : α) (xs : List α) (hm : m < xs.length)
      (hk : n + m < (List.replicate n x ++ xs).length),
      (List.replicate n x ++ xs)[n + m] = xs[m]
  | 0, m, _, xs, _, _ => by simp
  | n + 1, m, x, xs, hm, hk => by
    simp only [List.replicate_succ, List.cons_append, Nat.succ_add, List.getElem_cons_succ]
    exact replicate_append_getElem_ge n m x xs hm _

private theorem replicate_append_take_le {α : Type _} :
    ∀ (n k : Nat) (x : α) (xs : List α), k ≤ n →
      (List.replicate n x ++ xs).take k = List.replicate k x
  | _, 0, _, _, _ => by simp
  | n + 1, k + 1, x, xs, hk => by
    simp only [List.replicate_succ, List.cons_append, List.take_succ_cons]
    exact congrArg (List.cons x) (replicate_append_take_le n k x xs (by omega))

private theorem replicate_append_take_ge {α : Type _} :
    ∀ (n k : Nat) (x : α) (xs : List α),
      (List.replicate n x ++ xs).take (n + k) = List.replicate n x ++ xs.take k
  | 0, _, _, _ => by simp
  | n + 1, k, x, xs => by
    simp only [List.replicate_succ, List.cons_append, Nat.succ_add, List.take_succ_cons]
    exact congrArg (List.cons x) (replicate_append_take_ge n k x xs)

private theorem dirsBytesSound_label_in_expand (choices : RelaxChoices) (ablob : Arm64CodeBlob) :
    ∀ (dirs : _root_.Program) (pc : Nat),
      DirsBytesSound choices ablob.bytes (lookupLabel ablob.labels) (lookupPoolAddr ablob)
        dirs pc →
      ∀ (sym : String) (off : Nat),
        sym ∈ _root_.Program.definedLabels dirs →
        lookupLabel ablob.labels sym = some off →
        ∃ k < (expandArm64Nops choices dirs).length,
          (expandArm64Nops choices dirs)[k]? = some (.label sym) ∧
          pc + (((expandArm64Nops choices dirs).take k).map arm64DirSize).sum = off
  | [], _, _, _, _, hmem, _ => by simp [_root_.Program.definedLabels] at hmem
  | d :: rest, pc, hdbs, sym, off, hmem, hlook => by
    cases d with
    | label l =>
      rcases hdbs with ⟨_, hl, hrest⟩
      simp only [_root_.Program.definedLabels, List.filterMap_cons, List.mem_cons] at hmem
      cases hmem with
      | inl heq =>
        subst heq
        rw [hl, Option.some.injEq] at hlook
        refine ⟨choices.padNopsBeforeLabel sym, ?_, ?_, ?_⟩
        · simp only [expandArm64Nops, List.length_append, List.length_cons, List.length_replicate]
          omega
        · change (List.replicate (choices.padNopsBeforeLabel sym) (.instr arm64NopInstr) ++
            (.label sym :: expandArm64Nops choices rest))[choices.padNopsBeforeLabel sym + 0]? =
            some (Kraken.Directive.label sym)
          rw [replicate_append_getElem?_ge]; rfl
        · change pc + (((List.replicate (choices.padNopsBeforeLabel sym)
            (Kraken.Directive.instr arm64NopInstr) ++
            (Kraken.Directive.label sym :: expandArm64Nops choices rest)).take
            (choices.padNopsBeforeLabel sym)).map arm64DirSize).sum = off
          rw [replicate_append_take_le _ _ _ _ (Nat.le_refl _), replicate_nop_dirSize_sum, hlook]
      | inr hmemRest =>
        obtain ⟨k', hk', hgk', hpc'⟩ :=
          dirsBytesSound_label_in_expand choices ablob rest
            (pc + 4 * choices.padNopsBeforeLabel l) hrest sym off hmemRest hlook
        refine ⟨choices.padNopsBeforeLabel l + (1 + k'), ?_, ?_, ?_⟩
        · simp only [expandArm64Nops, List.length_append, List.length_cons, List.length_replicate]
          omega
        · change (List.replicate (choices.padNopsBeforeLabel l)
            (Kraken.Directive.instr arm64NopInstr) ++
            (Kraken.Directive.label l ::
              expandArm64Nops choices rest))[choices.padNopsBeforeLabel l +
            (1 + k')]? = some (Kraken.Directive.label sym)
          rw [replicate_append_getElem?_ge, show 1 + k' = k' + 1 by omega]
          exact hgk'
        · change pc + (((List.replicate (choices.padNopsBeforeLabel l)
            (Kraken.Directive.instr arm64NopInstr) ++
            (Kraken.Directive.label l :: expandArm64Nops choices rest)).take
            (choices.padNopsBeforeLabel l + (1 + k'))).map arm64DirSize).sum = off
          rw [replicate_append_take_ge, show 1 + k' = k' + 1 by omega, List.take_succ_cons,
            List.map_append, List.map_cons, List.sum_append, List.sum_cons, arm64DirSize,
            replicate_nop_dirSize_sum]
          omega
    | instr _ =>
      rcases hdbs with ⟨_, hrest⟩
      simp only [_root_.Program.definedLabels, List.filterMap_cons] at hmem
      obtain ⟨k', hk', hgk', hpc'⟩ :=
        dirsBytesSound_label_in_expand choices ablob rest (pc + 4) hrest sym off hmem hlook
      refine ⟨k' + 1, by simp only [expandArm64Nops, List.length_cons]; omega, hgk', ?_⟩
      simp only [expandArm64Nops, List.take_succ_cons, List.map_cons, List.sum_cons, arm64DirSize]
      omega
    | byteArray _ | word _ _ => exact False.elim hdbs

private theorem lookupLabel_eq_some_mem :
    ∀ (xs : List (String × Nat)) (sym : String) (off : Nat),
      lookupLabel xs sym = some off → (sym, off) ∈ xs
  | [], _, _, h => by simp [lookupLabel] at h
  | (k, v) :: rest, sym, off, h => by
    simp only [lookupLabel, List.find?] at h
    by_cases hks : k == sym
    · simp only [hks, Option.map_some, Option.some.injEq] at h
      rw [beq_iff_eq] at hks; subst hks; subst h; exact List.mem_cons_self
    · simp only [hks] at h
      exact List.mem_cons_of_mem _ (lookupLabel_eq_some_mem rest sym off h)

private theorem lookupLabel_mem_definedLabels {dirs : _root_.Program} {choices : RelaxChoices}
    {ablob : Arm64CodeBlob} (h : assembleArm64 dirs choices = .ok ablob)
    {sym : String} {off : Nat} (hlook : lookupLabel ablob.labels sym = some off) :
    sym ∈ _root_.Program.definedLabels dirs := by
  have hmem : (sym, off) ∈ ablob.labels := lookupLabel_eq_some_mem ablob.labels sym off hlook
  have heq : ablob.labels.map Prod.fst = _root_.Program.definedLabels dirs := by
    have h0 := h; unfold assembleArm64 at h0; simp only [bind, Except.bind] at h0
    cases h1 : pass1Aux choices dirs {} with
    | error _ => simp [h1] at h0
    | ok st =>
      simp only [h1] at h0
      split at h0; · contradiction
      · rename_i res _; rcases res with ⟨_, _⟩; simp only at h0
        split at h0; · cases h0
        · simp only [Except.ok.injEq] at h0; subst h0
          simpa using pass1Aux_definedLabels_eq choices dirs {} st h1
  rw [← heq, List.mem_map]
  exact ⟨(sym, off), hmem, rfl⟩

private theorem dirsBytesSound_expand_refines (choices : RelaxChoices) (ablob : Arm64CodeBlob)
    (baseAddr : Int64) (labels : Kraken.Label → Int64)
    (hlblMap : ∀ sym off, lookupLabel ablob.labels sym = some off →
      labels sym = baseAddr + Int64.ofNat off) :
    ∀ (dirs : _root_.Program) (pc : Nat),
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
        | .instr inst =>
          1 ≤ sz ∧ sz ≤ 4 ∧
          ∀ tail : List UInt8,
            ArmXmlKrakenDecodeRel baseAddr (lookupLabel ablob.labels) (lookupPoolAddr ablob)
              (slice.data.toList ++ tail) sz inst (baseAddr + Int64.ofNat off) labels
  | [], _, _, _, k, hk => by simp [expandArm64Nops] at hk
  | d :: rest, pc, hsz, hdbs, k, hk => by
    cases d with
    | label l =>
      rcases hdbs with ⟨hnops, _, hrest⟩
      let pad := choices.padNopsBeforeLabel l
      let nops : _root_.Program := List.replicate pad (.instr arm64NopInstr)
      have hnopsLen : nops.length = pad := List.length_replicate
      have hsz' : pc + 4 * pad + ((expandArm64Nops choices rest).map arm64DirSize).sum ≤
          ablob.bytes.size := by
        simp only [expandArm64Nops, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          arm64DirSize, replicate_nop_dirSize_sum] at hsz
        dsimp only [pad]; omega
      by_cases hlt : k < pad
      · have hget : (expandArm64Nops choices (.label l :: rest))[k] = .instr arm64NopInstr :=
          replicate_append_getElem_lt pad k (.instr arm64NopInstr)
            (.label l :: expandArm64Nops choices rest) hlt _
        have htake : ((expandArm64Nops choices (.label l :: rest)).take k) =
            List.replicate k (Kraken.Directive.instr arm64NopInstr) := by
          change (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
            (Kraken.Directive.label l :: expandArm64Nops choices rest)).take k = _
          exact replicate_append_take_le pad k (Kraken.Directive.instr arm64NopInstr)
            (Kraken.Directive.label l :: expandArm64Nops choices rest) (Nat.le_of_lt hlt)
        simp only [hget, htake, replicate_nop_dirSize_sum, arm64DirSize]
        refine ⟨by decide, by decide, fun tail => ⟨rfl, ?_⟩⟩
        have hlt4 : (pc + 4 * k) + 4 ≤ ablob.bytes.size := by
          dsimp only [pad] at hlt; omega
        refine ⟨readU32LE ablob.bytes (pc + 4 * k),
          { encId := "NOP_HI_hints", op := .nop, width := .W64, vals := [] }, pc + 4 * k,
          armDecodeWordList_of_readU32LE ablob.bytes (pc + 4 * k) hlt4 tail,
          hnops k hlt, rfl, hlblMap, rfl⟩
      · by_cases heq : k = pad
        · subst heq
          have hget : (expandArm64Nops choices (.label l :: rest))[pad] = .label l := by
            change (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (.label l :: expandArm64Nops choices rest))[pad + 0] = .label l
            exact replicate_append_getElem_ge pad 0 (.instr arm64NopInstr)
              (.label l :: expandArm64Nops choices rest) (by simp) _
          simp only [hget, arm64DirSize]
        · have hgt : pad < k := by omega
          have hk' : k - (pad + 1) < (expandArm64Nops choices rest).length := by
            simp only [expandArm64Nops, List.length_append, List.length_cons,
              List.length_replicate] at hk
            dsimp only [pad] at hgt ⊢; omega
          have hget : (expandArm64Nops choices (.label l :: rest))[k] =
              (expandArm64Nops choices rest)[k - (pad + 1)] := by
            have hkEq : k = pad + ((k - (pad + 1)) + 1) := by dsimp only [pad] at hgt ⊢; omega
            have hge := replicate_append_getElem_ge pad ((k - (pad + 1)) + 1)
              (Kraken.Directive.instr arm64NopInstr)
              (Kraken.Directive.label l :: expandArm64Nops choices rest)
              (by simp only [List.length_cons]; omega)
              (by rw [← hkEq]; exact hk)
            change (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (Kraken.Directive.label l :: expandArm64Nops choices rest))[k] = _
            have hcongr : (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
                (Kraken.Directive.label l :: expandArm64Nops choices rest))[k] =
                (List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
                (Kraken.Directive.label l :: expandArm64Nops choices rest))[pad +
                  ((k - (pad + 1)) + 1)]'(by
                    simp only [List.length_append, List.length_replicate, List.length_cons]
                    dsimp only [pad] at hgt; omega) := by
              congr 1
            exact hcongr.trans hge
          have hoff : pc + (((expandArm64Nops choices (.label l :: rest)).take k).map
              arm64DirSize).sum =
              (pc + 4 * pad) + (((expandArm64Nops choices rest).take (k - (pad + 1))).map
              arm64DirSize).sum := by
            have hkEq : k = pad + ((k - (pad + 1)) + 1) := by dsimp only [pad] at hgt ⊢; omega
            change pc + (((List.replicate pad (Kraken.Directive.instr arm64NopInstr) ++
              (Kraken.Directive.label l :: expandArm64Nops choices rest)).take k).map
              arm64DirSize).sum = _
            rw [hkEq, replicate_append_take_ge, List.take_succ_cons, List.map_append,
              List.map_cons, List.sum_append, List.sum_cons, arm64DirSize,
              replicate_nop_dirSize_sum, show pad + (k - (pad + 1) + 1) - (pad + 1) =
                k - (pad + 1) by dsimp only [pad]; omega]
            dsimp only [pad]; omega
          simpa only [hget, hoff] using
            dirsBytesSound_expand_refines choices ablob baseAddr labels hlblMap rest
              (pc + 4 * pad) hsz' hrest (k - (pad + 1)) hk'
    | instr ins =>
      rcases hdbs with ⟨⟨dec, hdec, hmk⟩, hrest⟩
      have hsz' : (pc + 4) + ((expandArm64Nops choices rest).map arm64DirSize).sum ≤
          ablob.bytes.size := by
        simpa [expandArm64Nops, List.map_cons, List.sum_cons, arm64DirSize, Nat.add_assoc] using hsz
      cases k with
      | zero =>
        simp only [expandArm64Nops, List.getElem_cons_zero, List.take_zero, List.map_nil,
          List.sum_nil, Nat.add_zero, arm64DirSize]
        refine ⟨by decide, by decide, fun tail => ⟨rfl, ?_⟩⟩
        have hlt4 : pc + 4 ≤ ablob.bytes.size := by omega
        exact ⟨readU32LE ablob.bytes pc, dec, pc,
          armDecodeWordList_of_readU32LE ablob.bytes pc hlt4 tail, hdec, rfl, hlblMap, hmk⟩
      | succ k' =>
        have hk' : k' < (expandArm64Nops choices rest).length := by
          simp only [expandArm64Nops, List.length_cons] at hk; omega
        have hget : (expandArm64Nops choices (.instr ins :: rest))[k' + 1] =
            (expandArm64Nops choices rest)[k'] := rfl
        have hoff : pc + (((expandArm64Nops choices (.instr ins :: rest)).take (k' + 1)).map
            arm64DirSize).sum =
            (pc + 4) + (((expandArm64Nops choices rest).take k').map arm64DirSize).sum := by
          simp only [expandArm64Nops, List.take_succ_cons, List.map_cons, List.sum_cons,
            arm64DirSize]; omega
        simpa only [hget, hoff] using
          dirsBytesSound_expand_refines choices ablob baseAddr labels hlblMap rest
            (pc + 4) hsz' hrest k' hk'
    | byteArray _ | word _ _ => exact False.elim hdbs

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
  cases ablob.needPadWord <;> simp

private theorem byteArrays_slice_eq :
    ∀ (bsList : List ByteArray) (pfx : List UInt8) (bytes : ByteArray),
      bytes.data.toList = pfx ++ bsList.flatMap (fun b => b.data.toList) →
      ∀ (j : Nat) (hj : j < bsList.length),
      let off := pfx.length + ((bsList.take j).map ByteArray.size).sum
      (bytes.extract off (off + bsList[j].size)).data.toList = bsList[j].data.toList
  | [], _, _, _, j, hj => by cases hj
  | b :: rest, pfx, bytes, hbytes, j, hj => by
    cases j with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
      rw [byteArray_toList_extract, hbytes, List.flatMap_cons, List.drop_left' rfl]
      rw [Nat.add_sub_cancel_left]
      have hlen : b.data.toList.length = b.size := (byteArray_size_eq_toList_length b).symm
      rw [← hlen, List.take_left' (by omega)]
    | succ j' =>
      have hj' : j' < rest.length := by simpa using hj
      have hbytes' : bytes.data.toList =
          (pfx ++ b.data.toList) ++ rest.flatMap (fun x => x.data.toList) := by
        rw [hbytes, List.flatMap_cons, List.append_assoc]
      have ih := byteArrays_slice_eq rest (pfx ++ b.data.toList) bytes hbytes' j' hj'
      have hlen : b.data.toList.length = b.size := (byteArray_size_eq_toList_length b).symm
      have hoff : (pfx ++ b.data.toList).length + ((rest.take j').map ByteArray.size).sum =
          pfx.length + (((b :: rest).take (j' + 1)).map ByteArray.size).sum := by
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.length_append, hlen]
        omega
      simpa only [hoff, List.getElem_cons_succ] using ih

private theorem poolEntries_dirSize_sum :
    ∀ xs : List UInt64,
      (xs.map (arm64DirSize ∘ Kraken.Directive.byteArray ∘ u64ToLEBytes)).sum = 8 * xs.length
  | [] => rfl
  | _ :: rest => by
    simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons,
      arm64DirSize, u64ToLEBytes_size, poolEntries_dirSize_sum rest]
    omega

/-- The assembler's literal-pool table is sound for the bytes it emits: slot `s` of the pool
lies at `poolStart + 8 * s` inside the image and holds `poolEntries[s]`. -/
public theorem assembleArm64_poolSound {dirs : _root_.Program} {choices : RelaxChoices}
    {ablob : Arm64CodeBlob} (h : assembleArm64 dirs choices = .ok ablob) :
    Arm64PoolSound ablob.bytes (lookupPoolAddr ablob) := by
  intro v a ha
  obtain ⟨hsize, _, _, _, _, _, hread⟩ := assembleArm64_sound dirs choices ablob h
  simp only [lookupPoolAddr, Option.map_eq_some_iff] at ha
  obtain ⟨slot, hidx, rfl⟩ := ha
  obtain ⟨hlt, hv, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
  have hval : ablob.poolEntries[slot] = v := by simpa using hv
  exact ⟨by rw [hsize]; omega, (hread slot hlt).trans hval⟩

private theorem assembleArm64_codeBlob_refines_small {dirs : _root_.Program}
    {choices : RelaxChoices} {ablob : Arm64CodeBlob}
    (h : assembleArm64 dirs choices = .ok ablob) (hsz63 : ablob.bytes.size < 2 ^ 63)
    (baseAddr : Int64) :
    let prog : _root_.Program := arm64AssembledProg choices dirs ablob
    let layout : Kraken.LayoutSpec _root_.Instr ConstExpr := mkArm64V2Layout baseAddr
    let exe := layout.apply prog
    Kraken.Executable.sizeBefore exe prog.length = ablob.bytes.size ∧
    Kraken.Executable.sizeBefore exe prog.length < 2 ^ 64 := by
  intro prog layout exe
  have hs := assembleArm64_sound dirs choices ablob h
  obtain ⟨_, _, hps, _⟩ := assembleArm64_exact_bytes h
  have hce := assembleArm64_codeEnd_eq_sum h
  have htailSum : ((arm64PoolTailDirs ablob).map arm64DirSize).sum =
      (if ablob.needPadWord then 4 else 0) + 8 * ablob.poolEntries.length := by
    rw [arm64PoolTailDirs_eq_map, List.map_map, arm64PoolTailByteArrays, List.map_append,
      List.map_map, List.sum_append]
    have h1 : ((if ablob.needPadWord then [u32ToLEBytes 0#32] else []).map
        (arm64DirSize ∘ Kraken.Directive.byteArray)).sum = if ablob.needPadWord then 4 else 0 := by
      cases ablob.needPadWord <;> simp [arm64DirSize, u32ToLEBytes_size]
    have h2 : ((ablob.poolEntries.map
        ((arm64DirSize ∘ Kraken.Directive.byteArray) ∘ u64ToLEBytes)).sum) =
        8 * ablob.poolEntries.length :=
      poolEntries_dirSize_sum ablob.poolEntries
    rw [h1, h2]
  have hbytesLen : Kraken.Executable.sizeBefore exe prog.length = ablob.bytes.size := by
    rw [arm64V2Layout_sizeBefore_eq_sum, List.take_of_length_le (Nat.le_refl _)]
    change (((expandArm64Nops choices dirs ++ arm64PoolTailDirs ablob).map arm64DirSize).sum) = _
    rw [List.map_append, List.sum_append, hce, htailSum, hs.1, hps]
    cases ablob.needPadWord <;> simp <;> omega
  exact ⟨hbytesLen, by rw [hbytesLen]; omega⟩

private theorem assembleArm64_codeBlob_refines {dirs : _root_.Program} {choices : RelaxChoices}
    {ablob : Arm64CodeBlob} (h : assembleArm64 dirs choices = .ok ablob)
    (hsz63 : ablob.bytes.size < 2 ^ 63) (baseAddr : Int64) (dig : UInt64) :
    let prog : _root_.Program := arm64AssembledProg choices dirs ablob
    let layout : Kraken.LayoutSpec _root_.Instr ConstExpr := mkArm64V2Layout baseAddr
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
  obtain ⟨codeBuf, hcb, hps, hexact⟩ := assembleArm64_exact_bytes h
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
    have hkP : k < prog.length := by
      simp only [prog, arm64AssembledProg, List.length_append]; omega
    have hgkP : prog[k]? = some (Kraken.Directive.label sym) := by
      simp only [prog, arm64AssembledProg]; rw [List.getElem?_append_left hk]; exact hgk
    have hoffP : Kraken.Executable.sizeBefore exe k = off := by
      rw [arm64V2Layout_sizeBefore_eq_sum]
      simp only [prog, arm64AssembledProg]
      rw [List.take_append_of_le_length (Nat.le_of_lt hk)]
      simpa only [Nat.zero_add] using hoff
    have hlab : arm64LabelsOf exe sym = baseAddr + Int64.ofNat off := by
      have hl : (letI := hh; Labels.label! sym = hh.addrOf k) := by
        letI : _root_.Host := hh; exact _root_.Host.label!_eq_addrOf_of_unique hu' hgkP
      have ha : hh.addrOf k = baseAddr + Int64.ofNat (Kraken.Executable.sizeBefore exe k) := rfl
      exact hl.trans (ha.trans (hoffP ▸ rfl))
    exact ⟨k, hkP, hgkP, hoffP, hlab⟩
  have hlblMap : ∀ sym off, lookupLabel ablob.labels sym = some off →
      arm64LabelsOf exe sym = baseAddr + Int64.ofNat off := by
    intro sym off hl
    obtain ⟨_, _, _, _, hlab⟩ := hsym sym off hl
    exact hlab
  refine ⟨hu, hsym, hbytesLen.symm, hsmall, fun i hi => ?_⟩
  have hszAny : ∀ d idx, (mkArm64V2Layout baseAddr).size d idx =
      arm64DirSize d :=
    fun d idx => arm64V2Layout_size_eq baseAddr d idx
  by_cases hi1 : i < (expandArm64Nops choices dirs).length
  · have hsumLe : 0 + ((expandArm64Nops choices dirs).map arm64DirSize).sum ≤ ablob.bytes.size := by
      rw [Nat.zero_add, hce, hs.1, hps]; cases ablob.needPadWord <;> simp <;> omega
    have href := dirsBytesSound_expand_refines choices ablob baseAddr (arm64LabelsOf exe) hlblMap
      dirs 0 hsumLe hs.2.2.2.2.2.1 i hi1
    have hget : prog[i] = (expandArm64Nops choices dirs)[i] :=
      List.getElem_append_left hi1
    have hoff : Kraken.Executable.sizeBefore exe i =
        0 + (((expandArm64Nops choices dirs).take i).map arm64DirSize).sum := by
      rw [arm64V2Layout_sizeBefore_eq_sum, Nat.zero_add]
      change (((expandArm64Nops choices dirs ++ arm64PoolTailDirs ablob).take i).map
        arm64DirSize).sum = _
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
      simp only [prog, arm64AssembledProg, List.length_append] at hi
      omega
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
        List.sum_append, hce, ← hcb, byteArray_size_eq_toList_length codeBuf,
        arm64PoolTailDirs_eq_map, ← List.map_take, List.map_map]
      rfl
    have hbytesEq : ablob.bytes.data.toList = codeBuf.data.toList ++
        (arm64PoolTailByteArrays ablob).flatMap (fun b => b.data.toList) := by
      rw [hexact, arm64PoolTailByteArrays_flatMap, List.append_assoc]
    have hsl := byteArrays_slice_eq (arm64PoolTailByteArrays ablob) codeBuf.data.toList ablob.bytes
      hbytesEq j hj
    have hszEq : layout.size prog[i] i =
        (arm64PoolTailByteArrays ablob)[j].size := by
      rw [arm64V2Layout_size_eq, hget]; rfl
    dsimp only
    rw [hszEq, hget]
    change (ablob.bytes.extract (Kraken.Executable.sizeBefore exe i)
      (Kraken.Executable.sizeBefore exe i + (arm64PoolTailByteArrays ablob)[j].size)).data.toList =
      (arm64PoolTailByteArrays ablob)[j].data.toList
    rw [hoff]
    exact hsl

/-- Host-loading predicate connecting a `CodeImage` directly to `Arm64/AsmV2`'s
`CodeBlobRefinesProg` (grounded in `148` official Arm `ISA_A64_xml` rows, zero ELF parsing and
zero legacy `Arm64/Asm/*`).

`refines_prog` fixes one label-offset table and one literal-pool table for the whole image: the
pool table is sound for the image bytes (`Arm64PoolSound`), and every directive of `h.prog`
refines its slice of `img.text` under `DecodeRel baseAddr labelsNat poolAddr` (instructions),
`arm64EvalWord` (data words) or byte equality (byte arrays, including the pool tail).

**Internal / Claims-compatibility note:** When instantiated with unaligned
`ArmXmlKrakenDecodeRel`, `Arm64V2CodeLoaded ArmXmlKrakenDecodeRel` does not itself enforce
`baseAddr % 4 = 0` and is retained strictly as an internal lifting layer and for
`LeanQbe/Claims/Arm64/AsmV2.lean` compatibility. External callers should use
`Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel` (`baseAddr % 4 = 0`),
`Arm64V2PageCodeLoaded` (`baseAddr % 4096 = 0`), or `Arm64V2RoCodeLoaded`
(`LeanQbe/T/Arm64/Native/ByteSemRo.lean`). -/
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
  refines_prog :=
    let ⟨labelsNat, poolAddr, hpool, href⟩ := hload.refines_prog
    ⟨labelsNat, poolAddr, hpool,
      LeanQbe.T.Asm.CodeBlobRefinesProg.mono (himpl baseAddr labelsNat poolAddr) href⟩
  entry_addr := hload.entry_addr

/-- The image text is exactly as long as the laid-out host program. -/
public theorem Arm64V2CodeLoaded.text_size_eq {DecodeRel : Arm64V2DecodeRel}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded DecodeRel img baseAddr h) :
    img.text.size = Kraken.Executable.sizeBefore (Kraken.Layout.apply h.prog h.layout)
      h.prog.length :=
  let ⟨_, _, _, href⟩ := hload.refines_prog
  href.1

/-- Every exported entry lookup `img.entry? entry = some off` resolves to exact address
`baseAddr + Int64.ofNat off` and is `armTarget.Defined` in `h`. -/
public theorem Arm64V2CodeLoaded.entry_label_eq {DecodeRel : Arm64V2DecodeRel}
    {img : CodeImage} {baseAddr : Int64} {h : _root_.Host}
    (hload : Arm64V2CodeLoaded DecodeRel img baseAddr h)
    {entry : String} {off : Nat} (hent : img.entry? entry = some off) :
    (letI := h; Labels.label! entry = baseAddr + Int64.ofNat off) ∧
    armTarget.Defined h entry := by
  have hmem := CodeImage.entry?_mem img entry off hent
  obtain ⟨k, hk, _, hlbl⟩ := hload.entry_addr (entry, off) hmem
  exact ⟨hlbl, k, hk⟩

/-- Mandatory AArch64 4-byte-aligned (`baseAddr % 4 = 0`, Arm ARM §D1.10.2) host-loading
predicate. Enforces `baseAddr.toUInt64.toNat % 4 = 0` explicitly on the structure, ruling out
unaligned load bases such as `0x400001` (which raise a non-disableable PC Alignment Fault
`EC = 0x22` on AArch64 hardware). -/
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
    refines_prog :=
      let ⟨labelsNat, poolAddr, hpool, href⟩ := hload.refines_prog
      ⟨labelsNat, poolAddr, hpool,
        LeanQbe.T.Asm.CodeBlobRefinesProg.mono
          (fun _ _ _ _ _ hr => ArmXmlKrakenNoPageDecodeRel_of_decodeRel hbase4 hr) href⟩
    entry_addr := hload.entry_addr }

/-- `Arm64V2CodeLoaded ArmXmlKrakenNoPageDecodeRel` rejects unaligned bases on every image
containing at least one instruction directive. -/
public theorem Arm64V2CodeLoaded_noPage_rejects_unaligned {img : CodeImage} {baseAddr : Int64}
    {h : _root_.Host} {k : Nat} {ins : _root_.Instr}
    (hne : baseAddr.toUInt64.toNat % 4 ≠ 0)
    (hins : h.prog[k]? = some (.instr ins)) :
    ¬ Arm64V2CodeLoaded ArmXmlKrakenNoPageDecodeRel img baseAddr h := by
  intro hload
  obtain ⟨_, _, _, href⟩ := hload.refines_prog
  have hklt : k < h.prog.length := (List.getElem?_eq_some_iff.mp hins).1
  have hdk : h.prog[k] = .instr ins := (List.getElem?_eq_some_iff.mp hins).2
  have hcur := href.2.2 k hklt
  simp only [hdk] at hcur
  exact hne (hcur.2.2 []).1

/-- 4 KiB page-aligned (`baseAddr % 4096 = 0`) host-loading predicate for AArch64 `CodeImage`s
that may use `ADRP (.label _)` and `ADD :lo12:(.label _)` page-relative label resolution.
Enforces `baseAddr.toUInt64.toNat % 4096 = 0` both on the structure and inside
`ArmXmlKrakenPageDecodeRel`, ruling out unaligned load bases such as `0x1004`. -/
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
  base_aligned_4 := by have := hload.base_aligned_4096; omega
  loaded := hload.loaded

/-- Construct a verified Kraken AArch64 `Host` family from any `assembleArm64CodeImage` build. -/
@[instance_reducible] public noncomputable def arm64V2HostOfBuild (choices : RelaxChoices)
    (globals : List String) (dirs : _root_.Program) (img : CodeImage)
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
`ISA_A64_xml` rows) at every non-wrapping `baseAddr`, with the assembler's own tables
`lookupLabel ablob.labels` and `lookupPoolAddr ablob` as witnesses.

Retained without a `baseAddr % 4 = 0` guard strictly for internal lifting and
`LeanQbe/Claims/Arm64/AsmV2.lean` compatibility; external callers should use
`arm64V2HostOfBuild_loaded_aligned` (or `Arm64V2RoCodeLoaded` for `.rodata` images). -/
public theorem arm64V2HostOfBuild_loaded (choices : RelaxChoices) (globals : List String)
    (dirs : _root_.Program) (img : CodeImage)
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
    congr 1
    exact hspec.2.1
  have hrefImg : LeanQbe.T.Asm.CodeBlobRefinesProg
      (ArmXmlKrakenDecodeRel baseAddr (lookupLabel ablob.labels) (lookupPoolAddr ablob)) 4
      arm64EvalWord arm64LabelsOf (arm64AssembledProg choices dirs ablob)
      (mkArm64V2Layout baseAddr) (LeanQbe.T.Asm.CodeBlob.mkChecked .aarch64 img.text) := by
    rwa [← heqBlob]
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
    (dirs : _root_.Program) (img : CodeImage)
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

/-- **AArch64 `CodeBlobRefinesProg` Trampoline-Table Realization (`IC-4d`)**:
For ANY host `h` with unique labels whose program refines a code blob under
`ArmXmlKrakenDecodeRel` (covering BOTH `Arm64V2CodeLoaded` and `Arm64V2RoCodeLoaded`), every
emitted 4-byte `.text` trampoline table `armFrame.emitTable tbl` present in `h.prog` satisfies
`armTarget.TablesOk h tables`. -/
public theorem arm64_tablesOk_of_refines {baseAddr : Int64}
    {labelsNat : String → Option Nat} {poolAddr : UInt64 → Option Nat}
    {blob : LeanQbe.T.Asm.CodeBlob} {h : _root_.Host}
    (hu : @_root_.Host.LabelsUnique h)
    (href : LeanQbe.T.Asm.CodeBlobRefinesProg
      (ArmXmlKrakenDecodeRel baseAddr labelsNat poolAddr) 4 arm64EvalWord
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
    have h1 := List.isInfixAt_iff_getElem?.mp hinf (j + 1) (by rw [hlenE]; omega)
    rw [show k + (j + 1) = k + 1 + j by omega] at h1
    simpa [armEmitTable, emitClean] using h1
  have hlt : k + 1 + j < h.prog.length := (List.getElem?_eq_some_iff.mp hget).1
  have heq : h.prog[k + 1 + j]'hlt = .instr (armJmpI (tbl.targets[j]'hj)) :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
  have hcur := href.2.2 (k + 1 + j) hlt
  simp only [heq] at hcur
  exact (hcur.2.2 []).1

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
For ANY host `h` satisfying `Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h` (whether
produced by `ImageCheck.checkImage` or `assembleArm64CodeImage`), every emitted 4-byte `.text`
trampoline table `armFrame.emitTable tbl` present in `h.prog` automatically satisfies
`armTarget.TablesOk h tables` (since `ArmXmlKrakenDecodeRel` forces every instruction directive to
occupy exactly `4` bytes and `Arm64V2CodeLoaded` carries `LabelsUnique`). -/
public theorem arm64_tablesOk_of_codeImage {img : CodeImage} {baseAddr : Int64}
    {h : _root_.Host} (hload : Arm64V2CodeLoaded ArmXmlKrakenDecodeRel img baseAddr h)
    {tables : List CallTable}
    (htbl : ∀ tbl ∈ tables, ∃ k : Nat, (armFrame.emitTable tbl).IsInfixAt h.prog k) :
    armTarget.TablesOk h tables := by
  obtain ⟨_, _, _, href⟩ := hload.refines_prog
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
  obtain ⟨_, _, _, href⟩ := hload.loaded.refines_prog
  refine armEmitTable_tablesOk h (fun i j l hi hj => hload.labels_unique i j l hi hj)
    fun tbl hmem => ?_
  obtain ⟨k, hinf⟩ := htbl tbl hmem
  refine ⟨k, hinf, fun j hj => ?_⟩
  have hlenE : (armFrame.emitTable tbl).length = tbl.targets.length + 1 := by
    simp [armEmitTable, emitClean]
  have hget : h.prog[k + 1 + j]? = some (.instr (armJmpI (tbl.targets[j]'hj))) := by
    have h1 := List.isInfixAt_iff_getElem?.mp hinf (j + 1) (by rw [hlenE]; omega)
    rw [show k + (j + 1) = k + 1 + j by omega] at h1
    simpa [armEmitTable, emitClean] using h1
  have hlt : k + 1 + j < h.prog.length := (List.getElem?_eq_some_iff.mp hget).1
  have heq : h.prog[k + 1 + j]'hlt = .instr (armJmpI (tbl.targets[j]'hj)) :=
    Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hget)
  have hcur := href.2.2 (k + 1 + j) hlt
  simp only [heq] at hcur
  exact (hcur.2.2 []).2.1

/-- Contiguous `tables.flatMap armFrame.emitTable` corollary of
`arm64_tablesOk_of_pageCodeImage`. -/
public theorem arm64_tablesOk_of_pageCodeImage_flatMap {img : CodeImage} {baseAddr : Int64}
    {h : _root_.Host} (hload : Arm64V2PageCodeLoaded img baseAddr h)
    {tables : List CallTable} {k₀ : Nat}
    (hinf : (tables.flatMap armFrame.emitTable).IsInfixAt h.prog k₀) :
    armTarget.TablesOk h tables :=
  arm64_tablesOk_of_pageCodeImage hload (emitTables_infix_of_flatMap hinf)

/-- Direct `assembleArm64CodeImage {}` corollary of `arm64_tablesOk_of_codeImage`. -/
public theorem arm64_tablesOk_of_build (globals : List String) (dirs : _root_.Program)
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
    have := congrArg List.length hr
    simp only [List.length_append, List.length_drop, armEmitTable, List.length_cons] at this
    omega
  rw [List.drop_append_of_le_length hle, ← hr, List.append_assoc]

end LeanQbe.T.Arm64.AsmV2.NativeBridge

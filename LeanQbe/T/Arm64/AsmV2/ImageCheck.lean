module

public import LeanQbe.T.Native.Image
public import LeanQbe.T.Arm64.AsmV2.CodeImageBridge

/-!
# AArch64 Image-Literal Validator (`LeanQbe.T.Arm64.AsmV2.ImageCheck`)

Kernel-evaluable, `HashMap`-free check that a length-sentineled `Nat` literal is the machine code
of a Kraken AArch64 program, and its soundness: a passing check gives
`Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel` at every 4-byte-aligned load address
(`base % 4 = 0`, Arm ARM §D1.10.2) — or `Arm64V2PageCodeLoaded` at every 4 KiB page-aligned
load address (`checkPageImage`) — with no hypothesis about any assembler run.
(Unaligned `checkImage{Core,}_{loaded,hosts}` targeting `Arm64V2CodeLoaded ArmXmlKrakenDecodeRel`
are retained strictly as internal lifting layers and for `LeanQbe/Claims/Arm64/AsmV2.lean`
compatibility.)

- `ImageLit`: the literal data of one image. The text and three packed tables are `Nat`
  literals: label keys (`labelKey`, an injective `Nat` code of the name), label offsets, and one
  label hint per instruction slot. The pool constants and the entry table are lists.
- `ImageLit.walk`: one pass over the directives. A label must be the next table row (key and
  offset). An instruction is re-encoded with `encodeInstr` and compared with its four bytes of
  the text (`natSlice`); its label operand resolves through the hinted table row, its pool
  operand through `ImageLit.poolAddr`. `walk` returns the end offset and label count, so the
  check of `a ++ b` is the check of `a` followed by the check of `b` (`ImageLit.walk_append`).
- `checkImageCore`: `walk` plus the structural rules (`CodeImage.checkValidNat`), the pad and
  pool words, and the entry table. `checkImage` additionally checks that label keys are distinct.
- `imageHostOf`: the host family `base ↦ Host.ofLayout (dirs ++ poolTail) (4-byte layout at base)`.
- `checkImageCore_loaded_aligned`, `checkImage_loaded_aligned`, `checkImageCore_hosts_aligned`,
  `checkImage_hosts_aligned`: 4-byte-aligned (`base % 4 = 0`) primary soundness entry points
  producing `Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel` (with `dirs` starting the host
  program). The unaligned `checkImage{Core,}_{loaded,hosts}` counterparts target
  `Arm64V2CodeLoaded ArmXmlKrakenDecodeRel` for internal lifting and `Claims` compatibility only.

Label names are compared only through `labelKey`, which the kernel computes once per distinct
string literal; all other work is `Nat` arithmetic on literals and `encodeInstr`.

Cost and limits. The check is linear in the program except for the uniqueness scan of
`checkImage`, which compares all pairs of label keys; `checkImageCore_loaded` takes uniqueness
as a hypothesis instead. One kernel evaluation of a large program can exceed the default
heartbeat limit of a single declaration; `ImageLit.walk_append_of` and `checkImageCore_of_walk`
assemble the check from per-chunk evaluations. The hints and tables are untrusted input:
soundness holds for whatever values they have.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T.Arm64.AsmV2.ImageCheck

open LeanQbe.T Kraken.AArch64
open LeanQbe.T.Asm
open LeanQbe.T.Arm64
open LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Native

/-! ## 1. Image Literal and Checker -/

@[expose] public section

/-- Injective `Nat` code of a label name: its UTF-8 bytes, length-sentineled (`encodeBytes`). -/
def labelKey (s : String) : Nat := encodeBytes s.toByteArray.data.toList

/-- Bits `[off, off + len)` of `n`. -/
def bitSlice (n off len : Nat) : Nat := (n >>> off) % 2 ^ len

/-- Literal data of one AArch64 code image. -/
structure ImageLit where
  /-- Length-sentineled little-endian text (`CodeImage.ofNat`). -/
  textNat : Nat
  /-- Byte length of the text. -/
  textLen : Nat
  /-- Byte length of the instruction part (the pool follows, 8-byte aligned). -/
  codeEnd : Nat
  /-- Number of labels in the program. -/
  numLabels : Nat
  /-- Bit width of one row of `lblKeys`. -/
  keyBits : Nat
  /-- Row `i` (`keyBits` bits) is `labelKey` of the `i`-th label of the program. -/
  lblKeys : Nat
  /-- Row `i` (64 bits) is the byte offset of the `i`-th label of the program. -/
  lblOffs : Nat
  /-- Row `pc / 4` (32 bits) is the table row of the label operand of the instruction at `pc`. -/
  hints : Nat
  /-- Literal-pool constants, in pool order. -/
  pool : List UInt64
  /-- Exported entry points `(name, byte offset)`. -/
  entries : List (String × Nat)

namespace ImageLit

/-- Key of table row `i`. -/
def lblKey (d : ImageLit) (i : Nat) : Nat := bitSlice d.lblKeys (d.keyBits * i) d.keyBits

/-- Byte offset of table row `i`. -/
def lblOff (d : ImageLit) (i : Nat) : Nat := bitSlice d.lblOffs (64 * i) 64

/-- Hinted table row for the instruction at byte offset `pc`. -/
def hint (d : ImageLit) (pc : Nat) : Nat := bitSlice d.hints (8 * pc) 32

/-- Whether a zero pad word separates code and pool. -/
def needPad (d : ImageLit) : Bool := !d.pool.isEmpty && d.codeEnd % 8 != 0

/-- Byte offset of the first pool constant. -/
def poolStart (d : ImageLit) : Nat := bif d.needPad then d.codeEnd + 4 else d.codeEnd

/-- Byte offset of pool constant `u`. -/
def poolAddr (d : ImageLit) (u : UInt64) : Option Nat :=
  (d.pool.idxOf? u).map fun slot => d.poolStart + 8 * slot

/-- The image text. -/
def text (d : ImageLit) : ByteArray := decodeByteArray d.textNat

/-- The code image the loader maps. -/
def image (d : ImageLit) : CodeImage := CodeImage.ofNat .aarch64 d.textNat d.entries

/-- Pad word and pool constants as data directives. -/
def poolTail (d : ImageLit) : Program :=
  (bif d.needPad then [.byteArray (u32ToLEBytes 0#32)] else []) ++
    d.pool.map fun v => .byteArray (u64ToLEBytes v)

/-- The program of the image: the checked directives followed by the pool. -/
def prog (d : ImageLit) (dirs : Program) : Program := dirs ++ d.poolTail

/-- Label resolver for the instruction at `pc`: the hinted row must carry the label's key. -/
def resolveLabel (d : ImageLit) (pc : Nat) (sym : String) : Except String Int :=
  let i := d.hint pc
  bif Nat.blt i d.numLabels && Nat.beq (d.lblKey i) (labelKey sym) then
    .ok ((d.lblOff i : Int) - (pc : Int))
  else .error "checkImage: label hint mismatch"

/-- Page-relative resolver for `ADRP (.label sym)` and `ADD :lo12:sym` at `pc`:
returns `(tgt / 4096 - pc / 4096, tgt % 4096)` when the hinted row carries the label's key. -/
def resolvePage (d : ImageLit) (pc : Nat) (sym : String) : Except String (Int × Nat) :=
  let i := d.hint pc
  bif Nat.blt i d.numLabels && Nat.beq (d.lblKey i) (labelKey sym) then
    let tgt := d.lblOff i
    .ok (Int.ofNat (tgt / 4096) - Int.ofNat (pc / 4096), tgt % 4096)
  else .error "checkImage: page label hint mismatch"

/-- Pool resolver for the instruction at `pc`. -/
def resolvePool (d : ImageLit) (pc : Nat) (e : ConstExpr) : Except String Int :=
  Except.casesOn (evalConstInt e) (fun m => .error m) fun v =>
    Option.casesOn (d.poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)))
      (.error "checkImage: missing pool entry")
      (fun addr => .ok ((addr : Int) - (pc : Int)))

/-- The four text bytes at `pc` are the encoding of `ins` (non-page-relative: rejects
`ADRP (.label _)` and `ADD :lo12:(.label _)`, which require 4 KiB base alignment). -/
def instrOk (d : ImageLit) (pc : Nat) (ins : Instr) : Bool :=
  Except.casesOn (encodeInstr (d.resolveLabel pc) (d.resolvePool pc) ins none)
    (fun _ => false)
    (fun w => Nat.beq (natSlice d.textNat pc 4) w.toNat)

/-- The four text bytes at `pc` are the encoding of `ins` under 4 KiB page-relative label
resolution (`ADRP (.label _)` and `ADD :lo12:(.label _)`). Sound ONLY at `base % 4096 = 0`
(`checkPageImage_loaded`). -/
def instrOkPage (d : ImageLit) (pc : Nat) (ins : Instr) : Bool :=
  Except.casesOn (encodeInstr (d.resolveLabel pc) (d.resolvePool pc) ins (some (d.resolvePage pc)))
    (fun _ => false)
    (fun w => Nat.beq (natSlice d.textNat pc 4) w.toNat)

/-- Check directives from byte offset `pc` and label row `m` with instruction predicate `chk`;
return the end offset and row. -/
def walkWith (d : ImageLit) (chk : Nat → Instr → Bool) :
    Program → Nat → Nat → Option (Nat × Nat)
  | [], pc, m => some (pc, m)
  | .label l :: ds, pc, m =>
    bif Nat.beq (d.lblKey m) (labelKey l) && Nat.beq (d.lblOff m) pc then
      d.walkWith chk ds pc (m + 1)
    else none
  | .instr ins :: ds, pc, m =>
    bif chk pc ins then d.walkWith chk ds (pc + 4) m else none
  | _ :: _, _, _ => none

/-- Check directives from byte offset `pc` and label row `m` (non-page-relative); return the end
offset and row. -/
def walk (d : ImageLit) (ds : Program) (pc m : Nat) : Option (Nat × Nat) :=
  d.walkWith d.instrOk ds pc m

/-- Check directives from byte offset `pc` and label row `m` allowing 4 KiB page-relative
`ADRP (.label _)` and `ADD :lo12:(.label _)`. -/
def walkPage (d : ImageLit) (ds : Program) (pc m : Nat) : Option (Nat × Nat) :=
  d.walkWith d.instrOkPage ds pc m

/-- The whole program checks (non-page-relative) and ends at `(codeEnd, numLabels)`. -/
def walkOk (d : ImageLit) (dirs : Program) : Bool :=
  Option.casesOn (d.walk dirs 0 0) false fun p =>
    Nat.beq p.1 d.codeEnd && Nat.beq p.2 d.numLabels

/-- The whole program checks (4 KiB page-aligned) and ends at `(codeEnd, numLabels)`. -/
def walkPageOk (d : ImageLit) (dirs : Program) : Bool :=
  Option.casesOn (d.walkPage dirs 0 0) false fun p =>
    Nat.beq p.1 d.codeEnd && Nat.beq p.2 d.numLabels

/-- The pool constants `vs` are the text bytes from `off` on. -/
def checkPool (d : ImageLit) : List UInt64 → Nat → Bool
  | [], _ => true
  | v :: vs, off => Nat.beq (natSlice d.textNat off 8) v.toNat && d.checkPool vs (off + 8)

/-- Some table row below `n` has key `key` and offset `off`. -/
def labelAt (d : ImageLit) (key off : Nat) : Nat → Bool
  | 0 => false
  | i + 1 => (Nat.beq (d.lblKey i) key && Nat.beq (d.lblOff i) off) || d.labelAt key off i

/-- No table row below `n` has key `k`. -/
def keyFresh (d : ImageLit) (k : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => !Nat.beq (d.lblKey j) k && d.keyFresh k j

/-- The keys of the table rows below `n` are pairwise distinct. -/
def keysNodup (d : ImageLit) : Nat → Bool
  | 0 => true
  | i + 1 => d.keyFresh (d.lblKey i) i && d.keysNodup i

/-- Structural rules: text length and entry table (`CodeImage.checkValidNat`), layout of code,
pad word and pool, pool bytes, and every entry is a label of the table. -/
def metaOk (d : ImageLit) (globals : List String) : Bool :=
  CodeImage.checkValidNat d.textNat d.textLen d.entries globals &&
  Nat.beq d.textLen (d.poolStart + 8 * d.pool.length) &&
  (!d.needPad || Nat.beq (natSlice d.textNat d.codeEnd 4) 0) &&
  d.checkPool d.pool d.poolStart &&
  d.entries.all fun e => d.labelAt (labelKey e.1) e.2 d.numLabels

end ImageLit

/-- Image check without the label-uniqueness scan (for programs whose labels are unique by
construction). Rejects 4 KiB page-relative `ADRP (.label _)` and `ADD :lo12:(.label _)`. -/
def checkImageCore (dirs : Program) (d : ImageLit) (globals : List String := []) : Bool :=
  d.metaOk globals && d.walkOk dirs

/-- Image check: `checkImageCore` and pairwise distinct label keys. -/
def checkImage (dirs : Program) (d : ImageLit) (globals : List String := []) : Bool :=
  checkImageCore dirs d globals && d.keysNodup d.numLabels

/-- 4 KiB page-aligned image check without the label-uniqueness scan: permits `ADRP (.label _)`
and `ADD :lo12:(.label _)`, sound ONLY at `base % 4096 = 0` (`checkPageImageCore_loaded`). -/
def checkPageImageCore (dirs : Program) (d : ImageLit) (globals : List String := []) : Bool :=
  d.metaOk globals && d.walkPageOk dirs

/-- 4 KiB page-aligned image check: `checkPageImageCore` and pairwise distinct label keys. -/
def checkPageImage (dirs : Program) (d : ImageLit) (globals : List String := []) : Bool :=
  checkPageImageCore dirs d globals && d.keysNodup d.numLabels

/-- Composable `Prop`-only chain of per-chunk `walk` checks from `(pc₀, m₀)` to `(pc₁, m₁)`. -/
def WalkChainOk (d : ImageLit) :
    List Program → Nat → Nat → Nat → Nat → Prop
  | [], pc₀, pc₁, m₀, m₁ => pc₀ = pc₁ ∧ m₀ = m₁
  | ds :: rest, pc₀, pc₁, m₀, m₁ =>
    ∃ pcMid mMid, d.walk ds pc₀ m₀ = some (pcMid, mMid) ∧
      WalkChainOk d rest pcMid pc₁ mMid m₁

/-- Byte size of a directive list under the 4-byte AArch64 layout. -/
def codeBytes (ds : Program) : Nat := (ds.map arm64DirSize).sum

/-- Labels of a program with their byte offsets, in program order, starting at offset `pc`. -/
def progLabels : Program → Nat → List (String × Nat)
  | [], _ => []
  | .label l :: ds, pc => (l, pc) :: progLabels ds pc
  | d :: ds, pc => progLabels ds (pc + arm64DirSize d)

/-- Image-relative label offsets of `dirs`: the label table of `Arm64V2CodeLoaded`. -/
def imageLabels (dirs : Program) : String → Option Nat := lookupLabel (progLabels dirs 0)

end

/-! ## 2. Text Bytes versus `natSlice` -/

private theorem toList_extract (bs : ByteArray) (lo hi : Nat) :
    (bs.extract lo hi).data.toList = (bs.data.toList.drop lo).take (hi - lo) := by
  apply List.ext_getElem
  · have h1 : (bs.extract lo hi).data.toList.length = (bs.extract lo hi).size :=
      Array.length_toList
    have h2 : bs.data.toList.length = bs.size := Array.length_toList
    rw [h1, ByteArray.size_extract, List.length_take, List.length_drop, h2]
    rcases Nat.le_total hi bs.size with h | h
    · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.sub_le_sub_right h lo)]
    · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.sub_le_sub_right h lo)]
  · intro i h1 _
    have h1' : i < (bs.extract lo hi).size := by
      change i < (bs.extract lo hi).data.size; rwa [← Array.length_toList]
    have hget := ByteArray.getElem_extract h1'
    change (bs.extract lo hi)[i] = ((bs.data.toList.drop lo).take (hi - lo))[i]
    rw [hget, List.getElem_take, List.getElem_drop]; rfl

private theorem u32_toList (w : BitVec 32) :
    (u32ToLEBytes w).data.toList =
      [UInt8.ofNat (w.toNat &&& 0xff), UInt8.ofNat ((w.toNat >>> 8) &&& 0xff),
        UInt8.ofNat ((w.toNat >>> 16) &&& 0xff), UInt8.ofNat ((w.toNat >>> 24) &&& 0xff)] :=
  rfl

private theorem u64_toList (v : UInt64) :
    (u64ToLEBytes v).data.toList =
      (u32ToLEBytes (BitVec.ofNat 32 (v.toNat &&& 0xffffffff))).data.toList ++
        (u32ToLEBytes (BitVec.ofNat 32 (v.toNat >>> 32))).data.toList :=
  rfl

private theorem and_ff (x : Nat) : x &&& 0xff = x % 256 :=
  Nat.and_two_pow_sub_one_eq_mod x 8

private theorem littleEndian_u32 (w : BitVec 32) :
    littleEndian (u32ToLEBytes w).data.toList = w.toNat := by
  have hlt : w.toNat < 2 ^ 32 := w.isLt
  have hdiv24 : w.toNat / 2 ^ 24 < 256 := Nat.div_lt_of_lt_mul hlt
  have d1 : w.toNat / 2 ^ 16 = w.toNat / 2 ^ 16 % 256 + 256 * (w.toNat / 2 ^ 24) := by
    rw [show w.toNat / 2 ^ 24 = (w.toNat / 2 ^ 16) / 256 from by rw [Nat.div_div_eq_div_mul],
      Nat.add_comm, Nat.div_add_mod]
  have d2 : w.toNat / 2 ^ 8 = w.toNat / 2 ^ 8 % 256 + 256 * (w.toNat / 2 ^ 16) := by
    rw [show w.toNat / 2 ^ 16 = (w.toNat / 2 ^ 8) / 256 from by rw [Nat.div_div_eq_div_mul],
      Nat.add_comm, Nat.div_add_mod]
  have d3 : w.toNat = w.toNat % 256 + 256 * (w.toNat / 2 ^ 8) := by
    rw [Nat.add_comm, show (2 ^ 8 : Nat) = 256 from rfl, Nat.div_add_mod]
  dsimp only [u32_toList, littleEndian]
  simp only [UInt8.toNat_ofNat', and_ff, Nat.shiftRight_eq_div_pow, Nat.mod_mod,
    Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hdiv24]
  rw [← d1, ← d2, ← d3]

private theorem littleEndian_u64 (v : UInt64) :
    littleEndian (u64ToLEBytes v).data.toList = v.toNat := by
  have hlt : v.toNat < 2 ^ 64 := v.toNat_lt
  have hhi : v.toNat / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul hlt
  have hand : v.toNat &&& 0xffffffff = v.toNat % 2 ^ 32 := Nat.and_two_pow_sub_one_eq_mod _ 32
  rw [u64_toList, littleEndian_append, littleEndian_u32, littleEndian_u32, u32_toList]
  simp only [List.length_cons, List.length_nil, BitVec.toNat_ofNat, hand,
    Nat.shiftRight_eq_div_pow, Nat.mod_mod, Nat.mod_eq_of_lt hhi]
  rw [show (256 ^ 4 : Nat) = 2 ^ 32 from rfl, Nat.add_comm, Nat.div_add_mod]

/-- A slice of the text equals `bs` when the `natSlice` of the literal is `littleEndian bs`. -/
private theorem text_slice (n : Nat) {off : Nat} (bs : List UInt8)
    (h : off + bs.length ≤ byteLen n) (hs : natSlice n off bs.length = littleEndian bs) :
    ((decodeByteArray n).data.toList.drop off).take bs.length = bs := by
  rw [decodeByteArray_data_toList, decodeBytes]
  exact (slice_decodeBytesAux_eq_iff n bs h).mpr hs

private theorem text_slice_u32 (n : Nat) {off : Nat} (w : BitVec 32)
    (h : off + 4 ≤ byteLen n) (hs : natSlice n off 4 = w.toNat) :
    ((decodeByteArray n).data.toList.drop off).take 4 = (u32ToLEBytes w).data.toList :=
  text_slice n (u32ToLEBytes w).data.toList h (by rw [littleEndian_u32]; exact hs)

private theorem text_slice_u64 (n : Nat) {off : Nat} (v : UInt64)
    (h : off + 8 ≤ byteLen n) (hs : natSlice n off 8 = v.toNat) :
    ((decodeByteArray n).data.toList.drop off).take 8 = (u64ToLEBytes v).data.toList :=
  text_slice n (u64ToLEBytes v).data.toList h (by rw [littleEndian_u64]; exact hs)

private theorem armDecodeWordList_u32 (w : BitVec 32) (tail : List UInt8) :
    armDecodeWordList ((u32ToLEBytes w).data.toList ++ tail) = some w :=
  congrArg some (readU32LE_pushU32LE_eq .empty w)

/-- Little-endian word of the first four bytes of a list (missing bytes read as `0`). -/
private def word32Of (l : List UInt8) : BitVec 32 :=
  let b (i : Nat) : Nat := (l[i]?.map UInt8.toNat).getD 0
  BitVec.ofNat 32 (b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24))

private theorem byteAt_eq (bs : ByteArray) (i : Nat) :
    byteAt bs i = (bs.data.toList[i]?.map UInt8.toNat).getD 0 := by
  unfold byteAt
  by_cases h : i < bs.size
  · have h' : i < bs.data.toList.length := by rw [Array.length_toList]; exact h
    simp only [h, ↓reduceDIte]
    rw [List.getElem?_eq_getElem h']; rfl
  · have h' : bs.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt h
    simp only [h, ↓reduceDIte]
    rw [List.getElem?_eq_none h']; rfl

private theorem readU32LE_eq_word32Of (bs : ByteArray) (off : Nat) :
    readU32LE bs off = word32Of ((bs.data.toList.drop off).take 4) := by
  have hk : ∀ k, k < 4 →
      ((bs.data.toList.drop off).take 4)[k]? = bs.data.toList[off + k]? := by
    intro k hk
    rw [List.getElem?_take_of_lt hk, List.getElem?_drop]
  unfold readU32LE word32Of
  simp only [byteAt_eq, hk 0 (by decide), hk 1 (by decide), hk 2 (by decide), hk 3 (by decide),
    Nat.add_zero]

private theorem readU64LE_eq_of_slice (bs bs' : ByteArray) (off off' : Nat)
    (h : (bs.data.toList.drop off).take 8 = (bs'.data.toList.drop off').take 8) :
    readU64LE bs off = readU64LE bs' off' := by
  have hlo : ∀ (l : List UInt8) (o : Nat), (l.drop o).take 4 = ((l.drop o).take 8).take 4 := by
    intro l o; rw [List.take_take]; rfl
  have hhi : ∀ (l : List UInt8) (o : Nat),
      (l.drop (o + 4)).take 4 = ((l.drop o).take 8).drop 4 := by
    intro l o; rw [List.drop_take, List.drop_drop]
  have h1 : readU32LE bs off = readU32LE bs' off' := by
    rw [readU32LE_eq_word32Of, readU32LE_eq_word32Of, hlo, hlo bs'.data.toList, h]
  have h2 : readU32LE bs (off + 4) = readU32LE bs' (off' + 4) := by
    rw [readU32LE_eq_word32Of, readU32LE_eq_word32Of, hhi, hhi bs'.data.toList, h]
  unfold readU64LE
  simp only [h1, h2]

/-- Eight text bytes that equal the little-endian bytes of `v` read back as `v`. -/
private theorem readU64LE_of_slice (bs : ByteArray) (off : Nat) (v : UInt64)
    (h : (bs.data.toList.drop off).take 8 = (u64ToLEBytes v).data.toList) :
    readU64LE bs off = v := by
  have hlen : (u64ToLEBytes v).data.toList.length = 8 := rfl
  have h0 : ((u64ToLEBytes v).data.toList.drop 0).take 8 = (u64ToLEBytes v).data.toList := by
    rw [List.drop_zero, ← hlen, List.take_length]
  rw [readU64LE_eq_of_slice bs (u64ToLEBytes v) off 0 (h.trans h0.symm)]
  have := readU64LE_emitPool_slot [v] .empty 0 (by simp)
  simpa [emitPool, u64ToLEBytes] using this

/-! ## 3. Checker Specifications -/

private theorem labelKey_injective {s t : String} (h : labelKey s = labelKey t) : s = t :=
  String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (encodeBytes_injective h)))

private theorem codeBytes_nil : codeBytes [] = 0 := rfl

private theorem codeBytes_cons (x : Directive) (ds : Program) :
    codeBytes (x :: ds) = arm64DirSize x + codeBytes ds := by
  simp only [codeBytes, List.map_cons, List.sum_cons]

private theorem codeBytes_append (a b : Program) :
    codeBytes (a ++ b) = codeBytes a + codeBytes b := by
  simp only [codeBytes, List.map_append, List.sum_append]

/-- A successful `walkWith` ends at `pc + codeBytes ds`, consumes exactly the labels of `ds`, and
each consumed table row carries the key and offset of its label. -/
private theorem walkWith_spec (d : ImageLit) (chk : Nat → Instr → Bool) :
    ∀ (ds : Program) (pc m pc' m' : Nat), d.walkWith chk ds pc m = some (pc', m') →
      pc' = pc + codeBytes ds ∧ m' = m + (progLabels ds pc).length ∧
      ∀ i (hi : i < (progLabels ds pc).length),
        d.lblKey (m + i) = labelKey (progLabels ds pc)[i].1 ∧
        d.lblOff (m + i) = (progLabels ds pc)[i].2
  | [], pc, m, pc', m', h => by
    dsimp only [ImageLit.walkWith] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | .label l :: ds, pc, m, pc', m', h => by
    dsimp only [ImageLit.walkWith] at h
    cases hc : (Nat.beq (d.lblKey m) (labelKey l) && Nat.beq (d.lblOff m) pc) with
    | false => rw [hc, Bool.cond_false] at h; cases h
    | true =>
      rw [hc, Bool.cond_true] at h
      have ⟨hc1, hc2⟩ := (Bool.and_eq_true _ _).mp hc
      obtain ⟨h1, h2, h3⟩ := walkWith_spec d chk ds pc (m + 1) pc' m' h
      refine ⟨?_, ?_, fun i hi => ?_⟩
      · rw [h1, codeBytes_cons]; dsimp only [arm64DirSize]; rw [Nat.zero_add]
      · rw [h2]; dsimp only [progLabels]; rw [List.length_cons]; omega
      · cases i with
        | zero => exact ⟨Nat.eq_of_beq_eq_true hc1, Nat.eq_of_beq_eq_true hc2⟩
        | succ j =>
          dsimp only [progLabels] at hi ⊢
          have hj : j < (progLabels ds pc).length := by
            rw [List.length_cons] at hi; exact Nat.lt_of_succ_lt_succ hi
          have := h3 j hj
          rw [show m + 1 + j = m + (j + 1) by omega] at this
          exact this
  | .instr ins :: ds, pc, m, pc', m', h => by
    dsimp only [ImageLit.walkWith] at h
    cases hc : chk pc ins with
    | false => rw [hc, Bool.cond_false] at h; cases h
    | true =>
      rw [hc, Bool.cond_true] at h
      obtain ⟨h1, h2, h3⟩ := walkWith_spec d chk ds (pc + 4) m pc' m' h
      refine ⟨?_, h2, h3⟩
      rw [h1, codeBytes_cons]; dsimp only [arm64DirSize]; omega
  | .byteArray _ :: _, _, _, _, _, h => by dsimp only [ImageLit.walkWith] at h; cases h
  | .word _ _ :: _, _, _, _, _, h => by dsimp only [ImageLit.walkWith] at h; cases h
  | .align _ _ :: _, _, _, _, _, h | .nop _ :: _, _, _, _, _, h
  | .nops _ :: _, _, _, _, _, h => by dsimp only [ImageLit.walkWith] at h; cases h

private theorem walkWith_append (d : ImageLit) (chk : Nat → Instr → Bool) :
    ∀ (a b : Program) (pc m : Nat),
      d.walkWith chk (a ++ b) pc m = (d.walkWith chk a pc m).bind fun r => d.walkWith chk b r.1 r.2
  | [], _, _, _ => rfl
  | .label l :: a, b, pc, m => by
    dsimp only [List.cons_append, ImageLit.walkWith]
    cases (Nat.beq (d.lblKey m) (labelKey l) && Nat.beq (d.lblOff m) pc)
    · rfl
    · exact walkWith_append d chk a b pc (m + 1)
  | .instr ins :: a, b, pc, m => by
    dsimp only [List.cons_append, ImageLit.walkWith]
    cases chk pc ins
    · rfl
    · exact walkWith_append d chk a b (pc + 4) m
  | .byteArray _ :: _, _, _, _ => rfl
  | .word _ _ :: _, _, _, _ => rfl
  | .align _ _ :: _, _, _, _ | .nop _ :: _, _, _, _ | .nops _ :: _, _, _, _ => rfl

/-- Checking `a ++ b` is checking `a`, then `b` from where `a` ended: per-chunk checks compose. -/
public theorem ImageLit.walk_append (d : ImageLit) (a b : Program) (pc m : Nat) :
    d.walk (a ++ b) pc m = (d.walk a pc m).bind fun r => d.walk b r.1 r.2 :=
  walkWith_append d d.instrOk a b pc m

/-- Every directive accepted by `d.walk` (non-page-relative) satisfies `noPageRelDir`. -/
private theorem walk_noPageRel (d : ImageLit) :
    ∀ (ds : Program) (pc m pc' m' : Nat), d.walk ds pc m = some (pc', m') →
      noPageRelProg ds = true
  | [], _, _, _, _, _ => rfl
  | .label l :: ds, pc, m, pc', m', h => by
    dsimp only [ImageLit.walk, ImageLit.walkWith] at h
    cases hc : (Nat.beq (d.lblKey m) (labelKey l) && Nat.beq (d.lblOff m) pc) with
    | false => rw [hc, Bool.cond_false] at h; cases h
    | true =>
      rw [hc, Bool.cond_true] at h
      dsimp only [noPageRelProg, List.all_cons, noPageRelDir]
      rw [Bool.true_and]
      exact walk_noPageRel d ds pc (m + 1) pc' m' h
  | .instr ins :: ds, pc, m, pc', m', h => by
    dsimp only [ImageLit.walk, ImageLit.walkWith] at h
    cases hc : d.instrOk pc ins with
    | false => rw [hc, Bool.cond_false] at h; cases h
    | true =>
      rw [hc, Bool.cond_true] at h
      have hnp : noPageRelInstr ins = true := by
        unfold ImageLit.instrOk at hc
        cases henc : encodeInstr (d.resolveLabel pc) (d.resolvePool pc) ins none with
        | error _ => rw [henc] at hc; cases hc
        | ok w => exact noPageRelInstr_of_encodeInstr_none henc
      dsimp only [noPageRelProg, List.all_cons, noPageRelDir]
      rw [hnp, Bool.true_and]
      exact walk_noPageRel d ds (pc + 4) m pc' m' h
  | .byteArray _ :: _, _, _, _, _, h => by
    dsimp only [ImageLit.walk, ImageLit.walkWith] at h; cases h
  | .word _ _ :: _, _, _, _, _, h => by dsimp only [ImageLit.walk, ImageLit.walkWith] at h; cases h
  | .align _ _ :: _, _, _, _, _, h | .nop _ :: _, _, _, _, _, h
  | .nops _ :: _, _, _, _, _, h => by dsimp only [ImageLit.walk, ImageLit.walkWith] at h; cases h

/-- Two consecutive chunk checks give the check of their concatenation. -/
public theorem ImageLit.walk_append_of (d : ImageLit) {a b : Program} {pc m : Nat}
    {r r' : Nat × Nat} (ha : d.walk a pc m = some r) (hb : d.walk b r.1 r.2 = some r') :
    d.walk (a ++ b) pc m = some r' := by
  rw [ImageLit.walk_append, ha]; exact hb

private theorem ImageLit.walk_of_chain_aux (d : ImageLit) :
    ∀ (chunks : List Program) (pc₀ pc₁ m₀ m₁ : Nat),
      WalkChainOk d chunks pc₀ pc₁ m₀ m₁ →
      d.walk chunks.flatten pc₀ m₀ = some (pc₁, m₁)
  | [], _, _, _, _, ⟨rfl, rfl⟩ => rfl
  | _ds :: rest, _pc₀, pc₁, _m₀, m₁, ⟨pcMid, mMid, hds, hrest⟩ =>
    d.walk_append_of hds (d.walk_of_chain_aux rest pcMid pc₁ mMid m₁ hrest)

/-- Combine a `WalkChainOk` list of chunk checks into one `d.walk chunks.flatten` witness. -/
public theorem ImageLit.walk_of_chain (d : ImageLit) (chunks : List Program)
    (pc₀ pc₁ m₀ m₁ : Nat) (h : WalkChainOk d chunks pc₀ pc₁ m₀ m₁) :
    d.walk chunks.flatten pc₀ m₀ = some (pc₁, m₁) :=
  d.walk_of_chain_aux chunks pc₀ pc₁ m₀ m₁ h

private theorem checkPool_spec (d : ImageLit) :
    ∀ (vs : List UInt64) (off : Nat), d.checkPool vs off = true →
      ∀ s (hs : s < vs.length), natSlice d.textNat (off + 8 * s) 8 = vs[s].toNat
  | [], _, _, s, hs => absurd hs (Nat.not_lt_zero s)
  | v :: vs, off, h, s, hs => by
    dsimp only [ImageLit.checkPool] at h
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    cases s with
    | zero => exact Nat.eq_of_beq_eq_true h1
    | succ j =>
      have := checkPool_spec d vs (off + 8) h2 j (by simpa using hs)
      rw [show off + 8 * (j + 1) = off + 8 + 8 * j by omega]
      exact this

private theorem labelAt_spec (d : ImageLit) (key off : Nat) :
    ∀ n, d.labelAt key off n = true → ∃ i, i < n ∧ d.lblKey i = key ∧ d.lblOff i = off
  | 0, h => by dsimp only [ImageLit.labelAt] at h; cases h
  | n + 1, h => by
    dsimp only [ImageLit.labelAt] at h
    rcases (Bool.or_eq_true _ _).mp h with h12 | h
    · have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
      exact ⟨n, Nat.lt_succ_self n, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩
    · obtain ⟨i, hi, hk⟩ := labelAt_spec d key off n h
      exact ⟨i, Nat.lt_succ_of_lt hi, hk⟩

private theorem keyFresh_spec (d : ImageLit) (k : Nat) :
    ∀ n, d.keyFresh k n = true → ∀ j, j < n → d.lblKey j ≠ k
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, j, hj => by
    dsimp only [ImageLit.keyFresh] at h
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact keyFresh_spec d k n h2 j hlt
    · cases hq : Nat.beq (d.lblKey j) k with
      | false => exact Nat.ne_of_beq_eq_false hq
      | true => rw [hq] at h1; cases h1

private theorem keysNodup_spec (d : ImageLit) :
    ∀ n, d.keysNodup n = true → ∀ i j, j < i → i < n → d.lblKey j ≠ d.lblKey i
  | 0, _, i, _, _, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, j, hji, hi => by
    dsimp only [ImageLit.keysNodup] at h
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact keysNodup_spec d n h2 i j hji hlt
    · exact keyFresh_spec d _ i h1 j hji

private theorem resolveLabel_spec (d : ImageLit) {pc : Nat} {sym : String} {dlt : Int}
    (h : d.resolveLabel pc sym = .ok dlt) :
    d.hint pc < d.numLabels ∧ d.lblKey (d.hint pc) = labelKey sym ∧
      dlt = (d.lblOff (d.hint pc) : Int) - (pc : Int) := by
  unfold ImageLit.resolveLabel at h
  dsimp only at h
  cases hc : (Nat.blt (d.hint pc) d.numLabels &&
      Nat.beq (d.lblKey (d.hint pc)) (labelKey sym)) with
  | false => rw [hc, Bool.cond_false] at h; cases h
  | true =>
    rw [hc, Bool.cond_true] at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    exact ⟨hc.1, Nat.eq_of_beq_eq_true hc.2, (Except.ok.inj h).symm⟩

private theorem resolvePage_spec (d : ImageLit) {pc : Nat} {sym : String} {pg : Int} {lo : Nat}
    (h : d.resolvePage pc sym = .ok (pg, lo)) :
    d.hint pc < d.numLabels ∧ d.lblKey (d.hint pc) = labelKey sym ∧
      pg = Int.ofNat (d.lblOff (d.hint pc) / 4096) - Int.ofNat (pc / 4096) ∧
      lo = d.lblOff (d.hint pc) % 4096 := by
  unfold ImageLit.resolvePage at h
  dsimp only at h
  cases hc : (Nat.blt (d.hint pc) d.numLabels &&
      Nat.beq (d.lblKey (d.hint pc)) (labelKey sym)) with
  | false => rw [hc, Bool.cond_false] at h; cases h
  | true =>
    rw [hc, Bool.cond_true] at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at hc
    obtain ⟨hpg, hlo⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨hc.1, Nat.eq_of_beq_eq_true hc.2, hpg.symm, hlo.symm⟩

private theorem resolvePool_spec (d : ImageLit) {pc : Nat} {e : ConstExpr} {dlt : Int}
    (h : d.resolvePool pc e = .ok dlt) :
    ∃ v : Int, evalConstInt e = .ok v ∧
      ∃ addr : Nat, d.poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) = some addr ∧
        dlt = (addr : Int) - (pc : Int) := by
  unfold ImageLit.resolvePool at h
  cases hv : evalConstInt e with
  | error _ => rw [hv] at h; cases h
  | ok v =>
    rw [hv] at h; dsimp only at h
    cases ha : d.poolAddr (UInt64.ofBitVec (BitVec.ofInt 64 v)) with
    | none => rw [ha] at h; cases h
    | some addr =>
      rw [ha] at h
      exact ⟨v, rfl, addr, ha, (Except.ok.inj h).symm⟩

/-- Every row of `progLabels` is a label directive at that byte offset. -/
private theorem mem_progLabels :
    ∀ (ds : Program) (pc : Nat) (l : String) (off : Nat), (l, off) ∈ progLabels ds pc →
      ∃ k, ds[k]? = some (.label l) ∧ off = pc + codeBytes (ds.take k)
  | [], _, _, _, h => by dsimp only [progLabels] at h; cases h
  | .label l' :: ds, pc, l, off, h => by
    dsimp only [progLabels] at h
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨0, rfl, rfl⟩
    · obtain ⟨k, hk, ho⟩ := mem_progLabels ds pc l off h
      refine ⟨k + 1, hk, ?_⟩
      rw [ho, List.take_succ_cons, codeBytes_cons]; dsimp only [arm64DirSize]; rw [Nat.zero_add]
  | .instr i :: ds, pc, l, off, h => by
    obtain ⟨k, hk, ho⟩ := mem_progLabels ds (pc + 4) l off h
    refine ⟨k + 1, hk, ?_⟩
    rw [ho, List.take_succ_cons, codeBytes_cons]; simp only [arm64DirSize]; omega
  | .byteArray b :: ds, pc, l, off, h => by
    obtain ⟨k, hk, ho⟩ := mem_progLabels ds (pc + b.size) l off h
    refine ⟨k + 1, hk, ?_⟩
    rw [ho, List.take_succ_cons, codeBytes_cons]; simp only [arm64DirSize]; omega
  | .word n e :: ds, pc, l, off, h => by
    obtain ⟨k, hk, ho⟩ := mem_progLabels ds (pc + n) l off h
    refine ⟨k + 1, hk, ?_⟩
    rw [ho, List.take_succ_cons, codeBytes_cons]; simp only [arm64DirSize]; omega
  | .align _ _ :: ds, pc, l, off, h => by
    obtain ⟨k, hk, ho⟩ := mem_progLabels ds pc l off h
    refine ⟨k + 1, hk, ?_⟩
    rw [ho, List.take_succ_cons, codeBytes_cons]; simp only [arm64DirSize]; omega
  | .nop _ :: ds, pc, l, off, h => by
    obtain ⟨k, hk, ho⟩ := mem_progLabels ds (pc + 4) l off h
    refine ⟨k + 1, hk, ?_⟩
    rw [ho, List.take_succ_cons, codeBytes_cons]; simp only [arm64DirSize]; omega
  | .nops n :: ds, pc, l, off, h => by
    obtain ⟨k, hk, ho⟩ := mem_progLabels ds (pc + n) l off h
    refine ⟨k + 1, hk, ?_⟩
    rw [ho, List.take_succ_cons, codeBytes_cons]; simp only [arm64DirSize]; omega

private theorem lookupLabel_mem {T : List (String × Nat)} {sym : String} {off : Nat}
    (h : lookupLabel T sym = some off) : (sym, off) ∈ T := by
  unfold lookupLabel at h
  cases hf : T.find? (fun p => p.1 == sym) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    have hp : p.1 = sym := by simpa using List.find?_some hf
    have ho : p.2 = off := by simpa using h
    have hm := List.mem_of_find?_eq_some hf
    rw [← hp, ← ho]; exact hm

private theorem lookupLabel_of_mem {T : List (String × Nat)} {sym : String} {off : Nat}
    (hu : ∀ c, (sym, c) ∈ T → c = off) (hm : (sym, off) ∈ T) :
    lookupLabel T sym = some off := by
  cases hl : lookupLabel T sym with
  | none =>
    unfold lookupLabel at hl
    have hn : T.find? (fun p => p.1 == sym) = none := by simpa using hl
    have := List.find?_eq_none.mp hn (sym, off) hm
    simp at this
  | some c => rw [hu c (lookupLabel_mem hl)]

/-! ## 4. Layout, Label Addresses, and Per-Directive Refinement -/

private theorem layout_size_eq (base : Int64) (x : Directive) (i : Nat) :
    (mkArm64V2Layout base).size x i = arm64DirSize x := by
  cases x <;> rfl

private theorem mapIdx_map_size (base : Int64) :
    ∀ (p : Program) (s : Nat),
      (p.mapIdx fun i x =>
        ({ directive := x
           size := (mkArm64V2Layout base).size x (s + i) } :
          Kraken.Sized Directive)).map (·.size) = p.map arm64DirSize
  | [], _ => rfl
  | x :: rest, s => by
    simp only [List.mapIdx_cons, List.map_cons]
    congr 1
    · exact layout_size_eq base x (s + 0)
    · simpa only [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using
        mapIdx_map_size base rest (s + 1)

private theorem sizeBefore_eq (base : Int64) (p : Program) (k : Nat) :
    ((mkArm64V2Layout base).apply p).sizeBefore k = codeBytes (p.take k) := by
  rw [Kraken.Executable.sizeBefore, Kraken.LayoutSpec.apply_eq]
  dsimp only [codeBytes]
  have h := mapIdx_map_size base p 0
  simp only [Nat.zero_add] at h
  rw [List.map_take, h, ← List.map_take]

/-- Under unique labels, a label directive at index `k` resolves to `base` plus its offset. -/
private theorem label_addr (base : Int64) (prog : Program)
    (hsmall : ((mkArm64V2Layout base).apply prog).sizeBefore prog.length < 2 ^ 64)
    (hu : ∀ (i j : Nat) (l : Kraken.Label), prog[i]? = some (.label l) →
      prog[j]? = some (.label l) → i = j)
    {k : Nat} {sym : String} (hk : prog[k]? = some (.label sym)) :
    arm64LabelsOf ((mkArm64V2Layout base).apply prog) sym =
      base + Int64.ofNat (codeBytes (prog.take k)) := by
  let hh : _root_.Host := mkArm64V2Host prog (mkArm64V2Layout base) hsmall
  have hu' : @_root_.Host.LabelsUnique hh := fun i j l hi hj => hu i j l hi hj
  have hl : (letI := hh; Kraken.Labels.label! sym = hh.addrOf k) := by
    letI : _root_.Host := hh; exact _root_.Host.label!_eq_addrOf_of_unique hu' hk
  have ha : hh.addrOf k = base + Int64.ofNat
      (((mkArm64V2Layout base).apply prog).sizeBefore k) := rfl
  exact hl.trans (ha.trans (by rw [sizeBefore_eq]))

/-- Refinement of one directive at byte offset `off`: the per-index body of
`CodeBlobRefinesProg` for the 4-byte layout under `DecodeRel`. -/
private def DirOk (DecodeRel : Arm64V2DecodeRel) (text : ByteArray) (base : Int64)
    (labelsNat : String → Option Nat) (poolAddr : UInt64 → Option Nat)
    (labels : Kraken.Label → Int64) (x : Directive) (off : Nat) : Prop :=
  match x with
  | .label _ => True
  | .byteArray bs => (text.extract off (off + bs.size)).data.toList = bs.data.toList
  | .word n e => ∃ bs, arm64EvalWord n e = some bs ∧ (text.extract off (off + n)).data.toList = bs
  | .align _ _ | .nop _ | .nops _ => False
  | .instr inst =>
    ∀ tail : List UInt8, DecodeRel base labelsNat poolAddr
      ((text.extract off (off + 4)).data.toList ++ tail) 4 inst (base + Int64.ofNat off) labels

/-- `P` holds for every directive of a list laid out from byte offset `off`. -/
private def SegOk (P : Directive → Nat → Prop) : Program → Nat → Prop
  | [], _ => True
  | x :: rest, off => P x off ∧ SegOk P rest (off + arm64DirSize x)

private theorem SegOk.cons {P : Directive → Nat → Prop} {x : Directive} {ds : Program}
    {off : Nat} (h1 : P x off) (h2 : SegOk P ds (off + arm64DirSize x)) :
    SegOk P (x :: ds) off :=
  show P x off ∧ SegOk P ds (off + arm64DirSize x) from ⟨h1, h2⟩

private theorem SegOk.append {P : Directive → Nat → Prop} :
    ∀ (a b : Program) (off : Nat), SegOk P a off → SegOk P b (off + codeBytes a) →
      SegOk P (a ++ b) off
  | [], _, _, _, hb => hb
  | x :: a, b, off, ha, hb => by
    have ha' : P x off ∧ SegOk P a (off + arm64DirSize x) := ha
    rw [codeBytes_cons, ← Nat.add_assoc] at hb
    exact SegOk.cons ha'.1 (SegOk.append a b _ ha'.2 hb)

private theorem SegOk.get {P : Directive → Nat → Prop} :
    ∀ (p : Program) (off : Nat), SegOk P p off → ∀ i (hi : i < p.length),
      P p[i] (off + codeBytes (p.take i))
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | x :: p, off, h, 0, _ => (show P x off ∧ SegOk P p (off + arm64DirSize x) from h).1
  | x :: p, off, h, i + 1, hi => by
    have h' : P x off ∧ SegOk P p (off + arm64DirSize x) := h
    have := SegOk.get p _ h'.2 i (Nat.lt_of_succ_lt_succ hi)
    rw [List.take_succ_cons, codeBytes_cons, ← Nat.add_assoc]
    exact this

private theorem refines_of_segOk (DecodeRel : Arm64V2DecodeRel) (text : ByteArray) (base : Int64)
    (labelsNat : String → Option Nat) (poolAddr : UInt64 → Option Nat) (prog : Program)
    (hsz : text.size = codeBytes prog) (hlt : codeBytes prog < 2 ^ 64)
    (hseg : SegOk (DirOk DecodeRel text base labelsNat poolAddr
      (arm64LabelsOf ((mkArm64V2Layout base).apply prog))) prog 0) :
    CodeBlobRefinesProg (DecodeRel base labelsNat poolAddr) 4 arm64EvalWord
      arm64LabelsOf prog (mkArm64V2Layout base) (CodeBlob.mkChecked .aarch64 text) := by
  have hfull : ((mkArm64V2Layout base).apply prog).sizeBefore prog.length =
      codeBytes prog := by
    rw [sizeBefore_eq, List.take_of_length_le (Nat.le_refl _)]
  refine ⟨hsz.trans hfull.symm, by rw [hfull]; exact hlt, fun i hi => ?_⟩
  have hd := SegOk.get prog 0 hseg i hi
  rw [Nat.zero_add] at hd
  have hoff := sizeBefore_eq base prog i
  have hpc : ((mkArm64V2Layout base).apply prog).addrOf i =
      base + Int64.ofNat (codeBytes (prog.take i)) := by
    change base + Int64.ofNat
      (((mkArm64V2Layout base).apply prog).sizeBefore i) = _
    rw [hoff]
  dsimp only
  simp only [layout_size_eq, hpc, hoff]
  cases hdir : prog[i] with
  | label l => rfl
  | byteArray bs => rw [hdir] at hd; exact hd
  | word n e => rw [hdir] at hd; exact hd
  | align _ _ | nop _ | nops _ => rw [hdir] at hd; exact hd
  | instr inst =>
    rw [hdir] at hd
    exact ⟨show (1 : Nat) ≤ 4 by decide, Nat.le_refl 4, hd⟩

/-- Instructions and labels accepted by `walkWith chk` refine their text bytes under `DecodeRel`. -/
private theorem walkWith_segOk (DecodeRel : Arm64V2DecodeRel) (d : ImageLit)
    (chk : Nat → Instr → Bool) (base : Int64) (labelsNat : String → Option Nat)
    (labels : Kraken.Label → Int64)
    (hchk : ∀ pc ins, pc + 4 ≤ byteLen d.textNat → chk pc ins = true →
      ∀ tail : List UInt8, DecodeRel base labelsNat d.poolAddr
        ((d.text.extract pc (pc + 4)).data.toList ++ tail) 4 ins (base + Int64.ofNat pc) labels) :
    ∀ (ds : Program) (pc m pc' m' : Nat), d.walkWith chk ds pc m = some (pc', m') →
      pc' ≤ byteLen d.textNat →
      SegOk (DirOk DecodeRel d.text base labelsNat d.poolAddr labels) ds pc
  | [], _, _, _, _, _, _ => trivial
  | .label l :: ds, pc, m, pc', m', h, hle => by
    dsimp only [ImageLit.walkWith] at h
    cases hc : (Nat.beq (d.lblKey m) (labelKey l) && Nat.beq (d.lblOff m) pc) with
    | false => rw [hc, Bool.cond_false] at h; cases h
    | true =>
      rw [hc, Bool.cond_true] at h
      exact SegOk.cons trivial
        (walkWith_segOk DecodeRel d chk base labelsNat labels hchk ds pc (m + 1) pc' m' h hle)
  | .instr ins :: ds, pc, m, pc', m', h, hle => by
    dsimp only [ImageLit.walkWith] at h
    cases hc : chk pc ins with
    | false => rw [hc, Bool.cond_false] at h; cases h
    | true =>
      rw [hc, Bool.cond_true] at h
      have hend := (walkWith_spec d chk ds (pc + 4) m pc' m' h).1
      exact SegOk.cons (hchk pc ins (by omega) hc)
        (walkWith_segOk DecodeRel d chk base labelsNat labels hchk ds (pc + 4) m pc' m' h hle)
  | .byteArray _ :: _, _, _, _, _, h, _ => by dsimp only [ImageLit.walkWith] at h; cases h
  | .word _ _ :: _, _, _, _, _, h, _ => by dsimp only [ImageLit.walkWith] at h; cases h
  | .align _ _ :: _, _, _, _, _, h, _ | .nop _ :: _, _, _, _, _, h, _
  | .nops _ :: _, _, _, _, _, h, _ => by dsimp only [ImageLit.walkWith] at h; cases h

/-- Per-instruction soundness of non-page-relative `ImageLit.instrOk` into
`ArmXmlKrakenDecodeRel` (intermediate layer lifted to `byteSem` which enforces `base % 4 = 0`). -/
private theorem instrOk_decodeRel_plain (d : ImageLit) (base : Int64)
    (labelsNat : String → Option Nat) (labels : Kraken.Label → Int64)
    (hres : ∀ (pc : Nat) (sym : String) (dlt : Int), d.resolveLabel pc sym = .ok dlt →
      ∃ tgt : Nat, labelsNat sym = some tgt ∧ dlt = (tgt : Int) - (pc : Int))
    (hlbl : ∀ sym off, labelsNat sym = some off → labels sym = base + Int64.ofNat off)
    (pc : Nat) (ins : Instr) (hle : pc + 4 ≤ byteLen d.textNat) (hc : d.instrOk pc ins = true)
    (tail : List UInt8) :
    ArmXmlKrakenDecodeRel base labelsNat d.poolAddr
      ((d.text.extract pc (pc + 4)).data.toList ++ tail) 4 ins (base + Int64.ofNat pc) labels := by
  unfold ImageLit.instrOk at hc
  cases henc : encodeInstr (d.resolveLabel pc) (d.resolvePool pc) ins none with
  | error _ => rw [henc] at hc; cases hc
  | ok w =>
    rw [henc] at hc
    obtain ⟨dec, hdec, hmk⟩ := encodeInstr_sound (d.resolveLabel pc) (d.resolvePool pc) pc
      labelsNat d.poolAddr (hres pc) (fun _ _ he => resolvePool_spec d he) ins w henc
    have hbytes : (d.text.extract pc (pc + 4)).data.toList = (u32ToLEBytes w).data.toList := by
      rw [toList_extract, Nat.add_sub_cancel_left]
      exact text_slice_u32 d.textNat w hle (Nat.eq_of_beq_eq_true hc)
    exact ⟨rfl, w, dec, pc,
      by rw [hbytes]; exact armDecodeWordList_u32 w tail, hdec, rfl, hlbl, hmk⟩

/-- Per-instruction soundness of 4-byte-aligned non-page-relative `ImageLit.instrOk`. -/
private theorem instrOk_decodeRel (d : ImageLit) (base : Int64)
    (hbase4 : base.toUInt64.toNat % 4 = 0)
    (labelsNat : String → Option Nat) (labels : Kraken.Label → Int64)
    (hres : ∀ (pc : Nat) (sym : String) (dlt : Int), d.resolveLabel pc sym = .ok dlt →
      ∃ tgt : Nat, labelsNat sym = some tgt ∧ dlt = (tgt : Int) - (pc : Int))
    (hlbl : ∀ sym off, labelsNat sym = some off → labels sym = base + Int64.ofNat off)
    (pc : Nat) (ins : Instr) (hle : pc + 4 ≤ byteLen d.textNat) (hc : d.instrOk pc ins = true)
    (tail : List UInt8) :
    ArmXmlKrakenNoPageDecodeRel base labelsNat d.poolAddr
      ((d.text.extract pc (pc + 4)).data.toList ++ tail) 4 ins (base + Int64.ofNat pc) labels :=
  ArmXmlKrakenNoPageDecodeRel_of_decodeRel hbase4
    (instrOk_decodeRel_plain d base labelsNat labels hres hlbl pc ins hle hc tail)

/-- Per-instruction soundness of 4 KiB page-aligned `ImageLit.instrOkPage` (`base % 4096 = 0`). -/
private theorem instrOkPage_decodeRel (d : ImageLit) (base : Int64)
    (hbase4096 : base.toUInt64.toNat % 4096 = 0)
    (labelsNat : String → Option Nat) (labels : Kraken.Label → Int64)
    (hres : ∀ (pc : Nat) (sym : String) (dlt : Int), d.resolveLabel pc sym = .ok dlt →
      ∃ tgt : Nat, labelsNat sym = some tgt ∧ dlt = (tgt : Int) - (pc : Int))
    (hlbl : ∀ sym off, labelsNat sym = some off → labels sym = base + Int64.ofNat off)
    (pc : Nat) (ins : Instr) (hle : pc + 4 ≤ byteLen d.textNat)
    (hc : d.instrOkPage pc ins = true) (tail : List UInt8) :
    ArmXmlKrakenPageDecodeRel base labelsNat d.poolAddr
      ((d.text.extract pc (pc + 4)).data.toList ++ tail) 4 ins (base + Int64.ofNat pc) labels := by
  unfold ImageLit.instrOkPage at hc
  cases henc : encodeInstr (d.resolveLabel pc) (d.resolvePool pc) ins
      (some (d.resolvePage pc)) with
  | error _ => rw [henc] at hc; cases hc
  | ok w =>
    rw [henc] at hc
    have hpage : ∀ rp l pg lo, some (d.resolvePage pc) = some rp → rp l = .ok (pg, lo) →
        ∃ tgt : Nat, labelsNat l = some tgt ∧
          pg = Int.ofNat (tgt / 4096) - Int.ofNat (pc / 4096) ∧ lo = tgt % 4096 := by
      intro rp l pg lo heq hrp
      cases heq
      obtain ⟨hi, hk, hpg, hlo⟩ := resolvePage_spec d hrp
      have hrl : d.resolveLabel pc l = .ok ((d.lblOff (d.hint pc) : Int) - (pc : Int)) := by
        unfold ImageLit.resolveLabel
        have hc' : (Nat.blt (d.hint pc) d.numLabels &&
            Nat.beq (d.lblKey (d.hint pc)) (labelKey l)) = true := by
          simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
          exact ⟨hi, hk⟩
        dsimp only; rw [hc']; rfl
      obtain ⟨tgt, hlab, hdlt⟩ := hres pc l _ hrl
      have htgt : tgt = d.lblOff (d.hint pc) := by omega
      exact ⟨tgt, hlab, htgt ▸ hpg, htgt ▸ hlo⟩
    obtain ⟨dec, hdec, hmk⟩ := encodeInstr_sound_withPage (d.resolveLabel pc)
      (d.resolvePool pc) (some (d.resolvePage pc)) pc labelsNat d.poolAddr (hres pc)
      (fun _ _ he => resolvePool_spec d he) hpage ins w henc
    have hbytes : (d.text.extract pc (pc + 4)).data.toList = (u32ToLEBytes w).data.toList := by
      rw [toList_extract, Nat.add_sub_cancel_left]
      exact text_slice_u32 d.textNat w hle (Nat.eq_of_beq_eq_true hc)
    exact ⟨hbase4096, rfl, w, dec, pc,
      by rw [hbytes]; exact armDecodeWordList_u32 w tail, hdec, rfl, hlbl, hmk⟩

private theorem u64_size (v : UInt64) : (u64ToLEBytes v).size = 8 := rfl

private theorem u32_size (w : BitVec 32) : (u32ToLEBytes w).size = 4 := rfl

/-- Pool constants accepted by `checkPool` refine their text bytes. -/
private theorem pool_segOk (d : ImageLit) (P : Directive → Nat → Prop)
    (hP : ∀ (b : ByteArray) (off : Nat),
      (d.text.extract off (off + b.size)).data.toList = b.data.toList → P (.byteArray b) off) :
    ∀ (vs : List UInt64) (off : Nat), d.checkPool vs off = true →
      off + 8 * vs.length ≤ byteLen d.textNat →
      SegOk P (vs.map fun v => .byteArray (u64ToLEBytes v)) off
  | [], _, _, _ => trivial
  | v :: vs, off, h, hle => by
    dsimp only [ImageLit.checkPool] at h
    have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    simp only [List.length_cons] at hle
    refine SegOk.cons (hP _ off ?_) (pool_segOk d P hP vs (off + 8) h2 (by omega))
    rw [toList_extract, Nat.add_sub_cancel_left, u64_size]
    exact text_slice_u64 d.textNat v (by omega) (Nat.eq_of_beq_eq_true h1)

private theorem codeBytes_pool (vs : List UInt64) :
    codeBytes (vs.map fun v => (.byteArray (u64ToLEBytes v) : Directive)) = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, codeBytes_cons, ih, List.length_cons]
    simp only [arm64DirSize, u64_size]; omega

private theorem codeBytes_poolTail (d : ImageLit) :
    d.codeEnd + codeBytes d.poolTail = d.poolStart + 8 * d.pool.length := by
  unfold ImageLit.poolTail ImageLit.poolStart
  rw [codeBytes_append, codeBytes_pool]
  cases d.needPad
  · simp only [Bool.cond_false, codeBytes_nil]; omega
  · simp only [Bool.cond_true, codeBytes_cons, codeBytes_nil, arm64DirSize, u32_size]; omega

/-! ## 5. Soundness -/

/-- The conjuncts of a passing `d.metaOk globals && walkWith chk`. -/
private structure CoreFactsWith (chk : ImageLit → Nat → Instr → Bool) (dirs : Program)
    (d : ImageLit) (globals : List String) : Prop where
  valid : CodeImage.checkValidNat d.textNat d.textLen d.entries globals = true
  len_eq : d.textLen = d.poolStart + 8 * d.pool.length
  pad : d.needPad = true → natSlice d.textNat d.codeEnd 4 = 0
  pool : d.checkPool d.pool d.poolStart = true
  entries : ∀ e ∈ d.entries, d.labelAt (labelKey e.1) e.2 d.numLabels = true
  walk : d.walkWith (chk d) dirs 0 0 = some (d.codeEnd, d.numLabels)

private theorem coreFactsWith_of_meta_walk {chk : ImageLit → Nat → Instr → Bool}
    {dirs : Program} {d : ImageLit} {globals : List String}
    (h : (d.metaOk globals &&
      Option.casesOn (d.walkWith (chk d) dirs 0 0) false fun p =>
        Nat.beq p.1 d.codeEnd && Nat.beq p.2 d.numLabels) = true) :
    CoreFactsWith chk dirs d globals := by
  dsimp only [ImageLit.metaOk] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hv, hlen⟩, hpad⟩, hpool⟩, hent⟩, hw⟩ := h
  refine ⟨hv, Nat.eq_of_beq_eq_true hlen, fun hp => ?_, hpool, hent, ?_⟩
  · rcases hpad with hpad | hpad
    · rw [hp] at hpad; cases hpad
    · exact Nat.eq_of_beq_eq_true hpad
  · cases hwk : d.walkWith (chk d) dirs 0 0 with
    | none => rw [hwk] at hw; cases hw
    | some r =>
      rw [hwk] at hw
      obtain ⟨pc, m⟩ := r
      dsimp only at hw
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hw
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2]

private theorem coreFacts {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImageCore dirs d globals = true) : CoreFactsWith ImageLit.instrOk dirs d globals :=
  coreFactsWith_of_meta_walk h

private theorem pageCoreFacts {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkPageImageCore dirs d globals = true) :
    CoreFactsWith ImageLit.instrOkPage dirs d globals :=
  coreFactsWith_of_meta_walk h

private theorem CoreFactsWith.byteLen_eq {chk : ImageLit → Nat → Instr → Bool}
    {dirs : Program} {d : ImageLit} {globals : List String}
    (F : CoreFactsWith chk dirs d globals) : byteLen d.textNat = d.textLen := by
  have h1 := (CodeImage.checkValidNat_spec (arch := .aarch64) F.valid).1
  rwa [CodeImage.ofNat_text_size] at h1

private theorem CoreFactsWith.codeBytes_prog {chk : ImageLit → Nat → Instr → Bool}
    {dirs : Program} {d : ImageLit} {globals : List String}
    (F : CoreFactsWith chk dirs d globals) : codeBytes (d.prog dirs) = d.textLen := by
  have hce := (walkWith_spec d (chk d) dirs 0 0 _ _ F.walk).1
  rw [Nat.zero_add] at hce
  rw [ImageLit.prog, codeBytes_append, ← hce, codeBytes_poolTail, F.len_eq]

private theorem CoreFactsWith.progSmall {chk : ImageLit → Nat → Instr → Bool}
    {dirs : Program} {d : ImageLit} {globals : List String}
    (F : CoreFactsWith chk dirs d globals) (base : Int64) :
    ((mkArm64V2Layout base).apply (d.prog dirs)).sizeBefore
      (d.prog dirs).length < 2 ^ 64 := by
  have hmax := (CodeImage.checkValidNat_spec (arch := .aarch64) F.valid).2.2.1
  rw [sizeBefore_eq, List.take_of_length_le (Nat.le_refl _), F.codeBytes_prog]
  exact Nat.lt_trans hmax (by decide)

/-- The host program of a checked image is smaller than `2 ^ 64` bytes. -/
public theorem checkImageCore_progSmall {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImageCore dirs d globals = true) (base : Int64) :
    ((mkArm64V2Layout base).apply (d.prog dirs)).sizeBefore
      (d.prog dirs).length < 2 ^ 64 :=
  (coreFacts h).progSmall base

/-- The host program of a checked 4 KiB page-aligned image is smaller than `2 ^ 64` bytes. -/
public theorem checkPageImageCore_progSmall {dirs : Program} {d : ImageLit}
    {globals : List String} (h : checkPageImageCore dirs d globals = true) (base : Int64) :
    ((mkArm64V2Layout base).apply (d.prog dirs)).sizeBefore
      (d.prog dirs).length < 2 ^ 64 :=
  (pageCoreFacts h).progSmall base

/-- Host family of a checked image: `dirs ++ poolTail` under the 4-byte layout at `base`. -/
@[instance_reducible, expose] public def imageHostOf {dirs : Program} {d : ImageLit}
    {globals : List String} (h : checkImageCore dirs d globals = true) (base : Int64) :
    _root_.Host :=
  mkArm64V2Host (d.prog dirs) (mkArm64V2Layout base) (checkImageCore_progSmall h base)

/-- Host family of a checked 4 KiB page-aligned image. -/
@[instance_reducible, expose] public def pageImageHostOf {dirs : Program} {d : ImageLit}
    {globals : List String} (h : checkPageImageCore dirs d globals = true) (base : Int64) :
    _root_.Host :=
  mkArm64V2Host (d.prog dirs) (mkArm64V2Layout base) (checkPageImageCore_progSmall h base)

public theorem imageHostOf_prog {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImageCore dirs d globals = true) (base : Int64) :
    @_root_.Host.prog (imageHostOf h base) = dirs ++ d.poolTail := rfl

public theorem pageImageHostOf_prog {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkPageImageCore dirs d globals = true) (base : Int64) :
    @_root_.Host.prog (pageImageHostOf h base) = dirs ++ d.poolTail := rfl

/-- The checked directives sit at index `0` of the host program, at every load address. -/
public theorem imageHostOf_infixAt {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImageCore dirs d globals = true) (base : Int64) :
    dirs.IsInfixAt (@_root_.Host.prog (imageHostOf h base)) 0 :=
  ⟨d.poolTail, rfl⟩

/-- The checked directives sit at index `0` of the page-aligned host program. -/
public theorem pageImageHostOf_infixAt {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkPageImageCore dirs d globals = true) (base : Int64) :
    dirs.IsInfixAt (@_root_.Host.prog (pageImageHostOf h base)) 0 :=
  ⟨d.poolTail, rfl⟩

/-- `checkImageCore` includes the structural rules of `CodeImage.checkValidNat`. -/
public theorem checkImageCore_validNat {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImageCore dirs d globals = true) :
    CodeImage.checkValidNat d.textNat d.textLen d.entries globals = true :=
  (coreFacts h).valid

/-- `checkPageImageCore` includes the structural rules of `CodeImage.checkValidNat`. -/
public theorem checkPageImageCore_validNat {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkPageImageCore dirs d globals = true) :
    CodeImage.checkValidNat d.textNat d.textLen d.entries globals = true :=
  (pageCoreFacts h).valid

/-- Every program passing `checkImageCore` avoids 4 KiB page-relative label instructions. -/
public theorem checkImageCore_noPageRel {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImageCore dirs d globals = true) :
    noPageRelProg dirs = true :=
  walk_noPageRel d dirs 0 0 _ _ (coreFacts h).walk

/-- `checkImageCore` from its two halves: the structural rules and a `walk` of the whole
program, which may itself be composed from per-chunk walks (`ImageLit.walk_append_of`). -/
public theorem checkImageCore_of_walk {dirs : Program} {d : ImageLit} {globals : List String}
    (hmeta : d.metaOk globals = true)
    (hwalk : d.walk dirs 0 0 = some (d.codeEnd, d.numLabels)) :
    checkImageCore dirs d globals = true := by
  dsimp only [checkImageCore, ImageLit.walkOk]
  rw [hmeta, hwalk]
  dsimp only
  rw [Nat.beq_refl, Nat.beq_refl]; rfl

public theorem checkImage_core {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImage dirs d globals = true) : checkImageCore dirs d globals = true := by
  dsimp only [checkImage] at h
  exact ((Bool.and_eq_true _ _).mp h).1

public theorem checkPageImage_core {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkPageImage dirs d globals = true) : checkPageImageCore dirs d globals = true := by
  dsimp only [checkPageImage] at h
  exact ((Bool.and_eq_true _ _).mp h).1

private theorem poolTail_not_label (d : ImageLit) (j : Nat) (l : Kraken.Label) :
    d.poolTail[j]? ≠ some (.label l) := by
  intro h
  have hm := List.mem_of_getElem? h
  unfold ImageLit.poolTail at hm
  rcases List.mem_append.mp hm with hm | hm
  · cases hp : d.needPad <;> simp [hp] at hm
  · simp at hm

private theorem prog_label_lt (d : ImageLit) {dirs : Program} {i : Nat} {l : Kraken.Label}
    (h : (d.prog dirs)[i]? = some (.label l)) : dirs[i]? = some (.label l) := by
  unfold ImageLit.prog at h
  by_cases hi : i < dirs.length
  · rwa [List.getElem?_append_left hi] at h
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h
    exact absurd h (poolTail_not_label d _ l)

private theorem prog_of_dirs (d : ImageLit) {dirs : Program} {i : Nat} {x : Directive}
    (h : dirs[i]? = some x) : (d.prog dirs)[i]? = some x := by
  have hi : i < dirs.length := (List.getElem?_eq_some_iff.mp h).1
  unfold ImageLit.prog
  rwa [List.getElem?_append_left hi]

/-- Unique labels of the checked directives are unique labels of the host program (the pool
tail defines none). -/
public theorem ImageLit.prog_labelsUnique (d : ImageLit) {dirs : Program}
    (hu : ∀ (i j : Nat) (l : Kraken.Label), dirs[i]? = some (.label l) →
      dirs[j]? = some (.label l) → i = j) :
    ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j :=
  fun i j l hi hj => hu i j l (prog_label_lt d hi) (prog_label_lt d hj)

/-- Converse of `ImageLit.prog_labelsUnique`: the checked directives are a prefix of the host
program. -/
public theorem ImageLit.dirs_labelsUnique (d : ImageLit) {dirs : Program}
    (hu : ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j) :
    ∀ (i j : Nat) (l : Kraken.Label), dirs[i]? = some (.label l) →
      dirs[j]? = some (.label l) → i = j :=
  fun i j l hi hj => hu i j l (prog_of_dirs d hi) (prog_of_dirs d hj)

/-- Shared soundness core parameterized by instruction checker `chk` and decode relation
`DecodeRel`. -/
private theorem coreFactsWith_loaded (DecodeRel : Arm64V2DecodeRel)
    {chk : ImageLit → Nat → Instr → Bool} {dirs : Program} {d : ImageLit}
    {globals : List String} (F : CoreFactsWith chk dirs d globals)
    (hu : ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j)
    (base : Int64) (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64)
    (hchk : ∀ (labelsNat : String → Option Nat) (labels : Kraken.Label → Int64),
      (∀ (pc : Nat) (sym : String) (dlt : Int), d.resolveLabel pc sym = .ok dlt →
        ∃ tgt : Nat, labelsNat sym = some tgt ∧ dlt = (tgt : Int) - (pc : Int)) →
      (∀ sym off, labelsNat sym = some off → labels sym = base + Int64.ofNat off) →
      ∀ pc ins, pc + 4 ≤ byteLen d.textNat → chk d pc ins = true →
      ∀ tail : List UInt8, DecodeRel base labelsNat d.poolAddr
        ((d.text.extract pc (pc + 4)).data.toList ++ tail) 4 ins
        (base + Int64.ofNat pc) labels) :
    Arm64V2CodeLoaded DecodeRel d.image base
      (mkArm64V2Host (d.prog dirs) (mkArm64V2Layout base) (F.progSmall base)) := by
  have hbl := F.byteLen_eq
  obtain ⟨hce, hnl, htab⟩ := walkWith_spec d (chk d) dirs 0 0 _ _ F.walk
  rw [Nat.zero_add] at hce hnl
  have hsmall := F.progSmall base
  -- Table rows are labels of the program.
  have hrow : ∀ i, i < d.numLabels → ∀ sym, d.lblKey i = labelKey sym →
      (sym, d.lblOff i) ∈ progLabels dirs 0 := by
    intro i hi sym hk
    have hi' : i < (progLabels dirs 0).length := hnl ▸ hi
    obtain ⟨h1, h2⟩ := htab i hi'
    rw [Nat.zero_add] at h1 h2
    have hsym : sym = (progLabels dirs 0)[i].1 := labelKey_injective (hk.symm.trans h1)
    have hm := List.getElem_mem hi'
    rw [hsym, h2]; exact hm
  have hidx : ∀ sym off, (sym, off) ∈ progLabels dirs 0 →
      ∃ k, (d.prog dirs)[k]? = some (.label sym) ∧ off = codeBytes ((d.prog dirs).take k) := by
    intro sym off hm
    obtain ⟨k, hk, ho⟩ := mem_progLabels dirs 0 sym off hm
    have hkl : k ≤ dirs.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨k, prog_of_dirs d hk, ?_⟩
    rw [ImageLit.prog, List.take_append_of_le_length hkl, ho, Nat.zero_add]
  have hlook : ∀ sym off, (sym, off) ∈ progLabels dirs 0 → imageLabels dirs sym = some off := by
    intro sym off hm
    refine lookupLabel_of_mem (fun c hc => ?_) hm
    obtain ⟨k1, hk1, ho1⟩ := hidx sym c hc
    obtain ⟨k2, hk2, ho2⟩ := hidx sym off hm
    rw [ho1, ho2, hu k1 k2 sym hk1 hk2]
  have hres : ∀ (pc : Nat) (sym : String) (dlt : Int), d.resolveLabel pc sym = .ok dlt →
      ∃ tgt : Nat, imageLabels dirs sym = some tgt ∧ dlt = (tgt : Int) - (pc : Int) := by
    intro pc sym dlt hr
    obtain ⟨hi, hk, hd⟩ := resolveLabel_spec d hr
    exact ⟨_, hlook sym _ (hrow _ hi sym hk), hd⟩
  have hlbl : ∀ sym off, imageLabels dirs sym = some off →
      arm64LabelsOf ((mkArm64V2Layout base).apply (d.prog dirs)) sym =
        base + Int64.ofNat off := by
    intro sym off hl
    obtain ⟨k, hk, ho⟩ := hidx sym off (lookupLabel_mem hl)
    rw [ho]; exact label_addr base (d.prog dirs) hsmall hu hk
  have hcodeLe : d.codeEnd ≤ byteLen d.textNat := by
    have := codeBytes_poolTail d
    rw [hbl, F.len_eq]; omega
  have hsegDirs := walkWith_segOk DecodeRel d (chk d) base (imageLabels dirs) _
    (hchk (imageLabels dirs) _ hres hlbl) dirs 0 0 _ _ F.walk hcodeLe
  have hP : ∀ (b : ByteArray) (off : Nat),
      (d.text.extract off (off + b.size)).data.toList = b.data.toList →
      DirOk DecodeRel d.text base (imageLabels dirs) d.poolAddr
        (arm64LabelsOf ((mkArm64V2Layout base).apply (d.prog dirs)))
        (.byteArray b) off := fun _ _ hb => hb
  have hpoolLe : d.poolStart + 8 * d.pool.length ≤ byteLen d.textNat := by
    rw [hbl, F.len_eq]; exact Nat.le_refl _
  have hsegPool := pool_segOk d _ hP d.pool d.poolStart F.pool hpoolLe
  have hsegTail : SegOk (DirOk DecodeRel d.text base (imageLabels dirs) d.poolAddr
      (arm64LabelsOf ((mkArm64V2Layout base).apply (d.prog dirs))))
      d.poolTail d.codeEnd := by
    unfold ImageLit.poolTail
    unfold ImageLit.poolStart at hsegPool hpoolLe
    cases hp : d.needPad with
    | false =>
      rw [hp, Bool.cond_false] at hsegPool
      rw [Bool.cond_false, List.nil_append]; exact hsegPool
    | true =>
      rw [hp, Bool.cond_true] at hsegPool hpoolLe
      rw [Bool.cond_true]
      refine SegOk.cons (hP _ _ ?_) hsegPool
      rw [toList_extract, Nat.add_sub_cancel_left, u32_size]
      exact text_slice_u32 d.textNat 0#32 (by omega) (F.pad hp)
  have hseg := SegOk.append dirs d.poolTail 0 hsegDirs (by rw [Nat.zero_add, ← hce]; exact hsegTail)
  have hsize : d.text.size = codeBytes (d.prog dirs) := by
    rw [F.codeBytes_prog, ← hbl]; exact decodeByteArray_size d.textNat
  have hlt : codeBytes (d.prog dirs) < 2 ^ 64 := by
    have := hsmall
    rwa [sizeBefore_eq, List.take_of_length_le (Nat.le_refl _)] at this
  have hpoolSound : Arm64PoolSound d.image.text d.poolAddr := by
    intro v a ha
    simp only [ImageLit.poolAddr, Option.map_eq_some_iff] at ha
    obtain ⟨slot, hidx', rfl⟩ := ha
    obtain ⟨hslot, hv, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx'
    have hval : d.pool[slot] = v := by simpa using hv
    have hns := checkPool_spec d d.pool d.poolStart F.pool slot hslot
    have hbound : d.poolStart + 8 * slot + 8 ≤ byteLen d.textNat := by omega
    refine ⟨?_, ?_⟩
    · change d.poolStart + 8 * slot + 8 ≤ d.text.size
      rw [hsize, F.codeBytes_prog, ← hbl]; exact hbound
    · rw [← hval]
      exact readU64LE_of_slice d.text _ _ (text_slice_u64 d.textNat _ hbound hns)
  exact {
    arch_eq := rfl
    blob_digest_ok := CodeBlob.verifyDigest_mkChecked .aarch64 d.image.text
    fits_addr := hfit
    layout_start := rfl
    labels_unique := fun i j l hi hj => hu i j l hi hj
    refines_prog := ⟨imageLabels dirs, d.poolAddr, hpoolSound,
      refines_of_segOk DecodeRel d.text base (imageLabels dirs) d.poolAddr (d.prog dirs)
        hsize hlt hseg⟩
    entry_addr := fun e he => by
      obtain ⟨i, hi, hk, ho⟩ := labelAt_spec d _ _ _ (F.entries e he)
      have hm := hrow i hi e.1 hk
      rw [ho] at hm
      obtain ⟨k, hk', hoff⟩ := hidx e.1 e.2 hm
      refine ⟨k, hk', ?_, ?_⟩
      · change ((mkArm64V2Layout base).apply (d.prog dirs)).sizeBefore k = e.2
        rw [sizeBefore_eq, hoff]
      · rw [hoff]; exact label_addr base (d.prog dirs) hsmall hu hk' }

/-- **4-byte-aligned non-page-relative soundness of `checkImageCore`.** Every passing check
guarantees `ArmXmlKrakenNoPageDecodeRel` (`base % 4 = 0`, no `ADRP (.label _)` or
`ADD :lo12:(.label _)`) at every 4-byte-aligned non-wrapping load address. -/
public theorem checkImageCore_loaded_noPage {dirs : Program} {d : ImageLit}
    {globals : List String}
    (h : checkImageCore dirs d globals = true)
    (hu : ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j)
    (base : Int64) (hbase4 : base.toUInt64.toNat % 4 = 0)
    (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    Arm64V2CodeLoaded ArmXmlKrakenNoPageDecodeRel d.image base (imageHostOf h base) :=
  coreFactsWith_loaded ArmXmlKrakenNoPageDecodeRel (coreFacts h) hu base hfit
    (fun labelsNat labels hres hlbl pc ins hle hc tail =>
      instrOk_decodeRel d base hbase4 labelsNat labels hres hlbl pc ins hle hc tail)

/-- **4-byte-aligned soundness of `checkImageCore`.** Produces
`Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel`, enforcing `base % 4 = 0`. -/
public theorem checkImageCore_loaded_aligned {dirs : Program} {d : ImageLit}
    {globals : List String}
    (h : checkImageCore dirs d globals = true)
    (hu : ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j)
    (base : Int64) (hbase4 : base.toUInt64.toNat % 4 = 0)
    (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel d.image base (imageHostOf h base) :=
  { base_aligned_4 := hbase4
    loaded := checkImageCore_loaded_noPage h hu base hbase4 hfit }

/-- **Internal / Claims-compatibility-only** unaligned soundness of `checkImageCore`. If the check
passes and the host program's labels are unique, the image satisfies
`Arm64V2CodeLoaded ArmXmlKrakenDecodeRel` at every non-wrapping address (and contains no 4 KiB
page-relative `ADRP (.label _)` / `ADD :lo12:(.label _)` instructions).

Retained without a `base % 4 = 0` guard strictly as an internal lifting layer and for
`LeanQbe/Claims/Arm64/AsmV2.lean` compatibility; external callers should prefer
`checkImageCore_loaded_aligned` / `checkImageCore_hosts_aligned` (enforcing `base % 4 = 0`) or
`Arm64V2RoCodeLoaded`. -/
public theorem checkImageCore_loaded {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImageCore dirs d globals = true)
    (hu : ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j)
    (base : Int64) (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel d.image base (imageHostOf h base) :=
  coreFactsWith_loaded ArmXmlKrakenDecodeRel (coreFacts h) hu base hfit
    (fun labelsNat labels hres hlbl pc ins hle hc tail =>
      instrOk_decodeRel_plain d base labelsNat labels hres hlbl pc ins hle hc tail)

/-- **4 KiB Page-Aligned Soundness of `checkPageImageCore`.** Enforces
`base.toUInt64.toNat % 4096 = 0` so `ADRP (.label _)` and `ADD :lo12:(.label _)` instructions
match hardware semantics, producing `Arm64V2PageCodeLoaded`. -/
public theorem checkPageImageCore_loaded {dirs : Program} {d : ImageLit}
    {globals : List String}
    (h : checkPageImageCore dirs d globals = true)
    (hu : ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j)
    (base : Int64) (hbase4096 : base.toUInt64.toNat % 4096 = 0)
    (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    Arm64V2PageCodeLoaded d.image base (pageImageHostOf h base) :=
  { base_aligned_4096 := hbase4096
    loaded := coreFactsWith_loaded ArmXmlKrakenPageDecodeRel (pageCoreFacts h) hu base hfit
      (fun labelsNat labels hres hlbl pc ins hle hc tail =>
        instrOkPage_decodeRel d base hbase4096 labelsNat labels hres hlbl pc ins hle hc tail) }

private theorem definedLabels_eq_map :
    ∀ (ds : Program) (pc : Nat),
      _root_.Program.definedLabels ds = (progLabels ds pc).map Prod.fst
  | [], _ => rfl
  | .label l :: ds, pc => by
    change l :: _root_.Program.definedLabels ds = l :: (progLabels ds pc).map Prod.fst
    rw [definedLabels_eq_map ds pc]
  | .instr _ :: ds, pc => definedLabels_eq_map ds (pc + 4)
  | .byteArray b :: ds, pc => definedLabels_eq_map ds (pc + b.size)
  | .word n _ :: ds, pc => definedLabels_eq_map ds (pc + n)
  | .align _ _ :: ds, pc => definedLabels_eq_map ds pc
  | .nop _ :: ds, pc => definedLabels_eq_map ds (pc + 4)
  | .nops n :: ds, pc => definedLabels_eq_map ds (pc + n)

private theorem definedLabels_prog (d : ImageLit) (dirs : Program) :
    _root_.Program.definedLabels (d.prog dirs) = _root_.Program.definedLabels dirs := by
  have htail : _root_.Program.definedLabels d.poolTail = [] := by
    unfold _root_.Program.definedLabels
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    cases x with
    | label l => exact absurd hj (poolTail_not_label d j l)
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => rfl
  unfold ImageLit.prog
  unfold _root_.Program.definedLabels at htail ⊢
  rw [List.filterMap_append, htail, List.append_nil]

private theorem coreFactsWith_labelsUnique {chk : ImageLit → Nat → Instr → Bool}
    {dirs : Program} {d : ImageLit} {globals : List String}
    (F : CoreFactsWith chk dirs d globals) (hk : d.keysNodup d.numLabels = true) :
    ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j := by
  obtain ⟨_, hnl, htab⟩ := walkWith_spec d (chk d) dirs 0 0 _ _ F.walk
  rw [Nat.zero_add] at hnl
  have hnd : (_root_.Program.definedLabels (d.prog dirs)).Nodup := by
    rw [definedLabels_prog, definedLabels_eq_map dirs 0, List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    rw [List.length_map] at hi hj
    rw [List.getElem_map, List.getElem_map] at heq
    have h1 := (htab i hi).1
    have h2 := (htab j hj).1
    rw [Nat.zero_add] at h1 h2
    exact keysNodup_spec d _ hk j i hij (hnl ▸ hj) (by rw [h1, h2, heq])
  exact @_root_.Host.labelsUnique_of_nodup
    (mkArm64V2Host (d.prog dirs) (mkArm64V2Layout 0) (F.progSmall 0)) hnd

/-- A passing `checkImage` makes the labels of the host program unique. -/
public theorem checkImage_labelsUnique {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImage dirs d globals = true) :
    ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j := by
  have hk : d.keysNodup d.numLabels = true := by
    dsimp only [checkImage] at h; exact ((Bool.and_eq_true _ _).mp h).2
  exact coreFactsWith_labelsUnique (coreFacts (checkImage_core h)) hk

/-- A passing `checkPageImage` makes the labels of the host program unique. -/
public theorem checkPageImage_labelsUnique {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkPageImage dirs d globals = true) :
    ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j := by
  have hk : d.keysNodup d.numLabels = true := by
    dsimp only [checkPageImage] at h; exact ((Bool.and_eq_true _ _).mp h).2
  exact coreFactsWith_labelsUnique (pageCoreFacts (checkPageImage_core h)) hk

/-- **Internal / Claims-compatibility-only** unaligned soundness of `checkImage`: produces
`Arm64V2CodeLoaded ArmXmlKrakenDecodeRel` at every non-wrapping load address without a
`base % 4 = 0` guard. Retained strictly for internal lifting and `LeanQbe/Claims/Arm64/AsmV2.lean`
compatibility; external callers should prefer `checkImage_loaded_aligned` /
`checkImage_hosts_aligned` (or `Arm64V2RoCodeLoaded`). -/
public theorem checkImage_loaded {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImage dirs d globals = true) (base : Int64)
    (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    Arm64V2CodeLoaded ArmXmlKrakenDecodeRel d.image base (imageHostOf (checkImage_core h) base) :=
  checkImageCore_loaded (checkImage_core h) (checkImage_labelsUnique h) base hfit

/-- **4-byte-aligned soundness of `checkImage`.** Requires `base % 4 = 0` and produces
`Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel`. -/
public theorem checkImage_loaded_aligned {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImage dirs d globals = true) (base : Int64)
    (hbase4 : base.toUInt64.toNat % 4 = 0)
    (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel d.image base
      (imageHostOf (checkImage_core h) base) :=
  checkImageCore_loaded_aligned (checkImage_core h) (checkImage_labelsUnique h) base hbase4 hfit

/-- **4 KiB Page-Aligned Soundness of `checkPageImage`.** Requires
`base.toUInt64.toNat % 4096 = 0` and produces `Arm64V2PageCodeLoaded`. -/
public theorem checkPageImage_loaded {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkPageImage dirs d globals = true) (base : Int64)
    (hbase4096 : base.toUInt64.toNat % 4096 = 0)
    (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    Arm64V2PageCodeLoaded d.image base (pageImageHostOf (checkPageImage_core h) base) :=
  checkPageImageCore_loaded (checkPageImage_core h) (checkPageImage_labelsUnique h) base
    hbase4096 hfit

/-- **Internal / Claims-compatibility-only** unaligned host witness from `checkImageCore`: the
checked directives start the host program, and the image satisfies unaligned
`Arm64V2CodeLoaded ArmXmlKrakenDecodeRel`. Retained strictly for internal lifting and
`LeanQbe/Claims/Arm64/AsmV2.lean` compatibility; external callers should prefer
`checkImageCore_hosts_aligned` (enforcing `base % 4 = 0`) or `Arm64V2RoCodeLoaded`. -/
public theorem checkImageCore_hosts {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImageCore dirs d globals = true)
    (hu : ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j)
    (base : Int64) (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    dirs.IsInfixAt (@_root_.Host.prog (imageHostOf h base)) 0 ∧
      Arm64V2CodeLoaded ArmXmlKrakenDecodeRel d.image base (imageHostOf h base) :=
  ⟨imageHostOf_infixAt h base, checkImageCore_loaded h hu base hfit⟩

/-- **Internal / Claims-compatibility-only** unaligned host witness from `checkImage`: no
hypothesis besides the check. Retained strictly for internal lifting and
`LeanQbe/Claims/Arm64/AsmV2.lean` compatibility; external callers should prefer
`checkImage_hosts_aligned` (enforcing `base % 4 = 0`) or `Arm64V2RoCodeLoaded`. -/
public theorem checkImage_hosts {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImage dirs d globals = true) (base : Int64)
    (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    dirs.IsInfixAt (@_root_.Host.prog (imageHostOf (checkImage_core h) base)) 0 ∧
      Arm64V2CodeLoaded ArmXmlKrakenDecodeRel d.image base
        (imageHostOf (checkImage_core h) base) :=
  ⟨imageHostOf_infixAt _ base, checkImage_loaded h base hfit⟩

/-- 4-byte-aligned (`base % 4 = 0`, Arm ARM §D1.10.2) host witness from `checkImageCore`: the
checked directives start the host program, and the image is loaded under
`Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel`. -/
public theorem checkImageCore_hosts_aligned {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImageCore dirs d globals = true)
    (hu : ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j)
    (base : Int64) (hbase4 : base.toUInt64.toNat % 4 = 0)
    (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    dirs.IsInfixAt (@_root_.Host.prog (imageHostOf h base)) 0 ∧
      Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel d.image base (imageHostOf h base) :=
  ⟨imageHostOf_infixAt h base, checkImageCore_loaded_aligned h hu base hbase4 hfit⟩

/-- 4-byte-aligned (`base % 4 = 0`, Arm ARM §D1.10.2) host witness from `checkImage`: no
hypothesis besides the check and 4-byte base alignment. -/
public theorem checkImage_hosts_aligned {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImage dirs d globals = true) (base : Int64)
    (hbase4 : base.toUInt64.toNat % 4 = 0)
    (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    dirs.IsInfixAt (@_root_.Host.prog (imageHostOf (checkImage_core h) base)) 0 ∧
      Arm64V2AlignedCodeLoaded ArmXmlKrakenNoPageDecodeRel d.image base
        (imageHostOf (checkImage_core h) base) :=
  ⟨imageHostOf_infixAt _ base, checkImage_loaded_aligned h base hbase4 hfit⟩

/-- 4 KiB page-aligned host witness from `checkPageImageCore` (`base % 4096 = 0`). -/
public theorem checkPageImageCore_hosts {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkPageImageCore dirs d globals = true)
    (hu : ∀ (i j : Nat) (l : Kraken.Label), (d.prog dirs)[i]? = some (.label l) →
      (d.prog dirs)[j]? = some (.label l) → i = j)
    (base : Int64) (hbase4096 : base.toUInt64.toNat % 4096 = 0)
    (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    dirs.IsInfixAt (@_root_.Host.prog (pageImageHostOf h base)) 0 ∧
      Arm64V2PageCodeLoaded d.image base (pageImageHostOf h base) :=
  ⟨pageImageHostOf_infixAt h base, checkPageImageCore_loaded h hu base hbase4096 hfit⟩

/-- 4 KiB page-aligned host witness from `checkPageImage` (`base % 4096 = 0`). -/
public theorem checkPageImage_hosts {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkPageImage dirs d globals = true) (base : Int64)
    (hbase4096 : base.toUInt64.toNat % 4096 = 0)
    (hfit : base.toUInt64.toNat + d.image.text.size < 2 ^ 64) :
    dirs.IsInfixAt (@_root_.Host.prog (pageImageHostOf (checkPageImage_core h) base)) 0 ∧
      Arm64V2PageCodeLoaded d.image base (pageImageHostOf (checkPageImage_core h) base) :=
  ⟨pageImageHostOf_infixAt _ base, checkPageImage_loaded h base hbase4096 hfit⟩

/-- The text of a checked image has exactly `textLen` bytes. -/
public theorem checkImageCore_textSize {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkImageCore dirs d globals = true) : d.image.text.size = d.textLen :=
  (CodeImage.checkValidNat_spec (arch := .aarch64) (coreFacts h).valid).1

/-- The text of a checked 4 KiB page-aligned image has exactly `textLen` bytes. -/
public theorem checkPageImageCore_textSize {dirs : Program} {d : ImageLit} {globals : List String}
    (h : checkPageImageCore dirs d globals = true) : d.image.text.size = d.textLen :=
  (CodeImage.checkValidNat_spec (arch := .aarch64) (pageCoreFacts h).valid).1

/-- Every required entry of a checked image resolves to an in-bounds offset. -/
public theorem checkImageCore_hasValidEntry {dirs : Program} {d : ImageLit}
    {globals : List String} (h : checkImageCore dirs d globals = true)
    {g : String} (hg : g ∈ globals) : d.image.hasValidEntry g = true :=
  CodeImage.checkValidNat_hasValidEntry (coreFacts h).valid hg

/-- Every required entry of a checked 4 KiB page-aligned image resolves to an in-bounds offset. -/
public theorem checkPageImageCore_hasValidEntry {dirs : Program} {d : ImageLit}
    {globals : List String} (h : checkPageImageCore dirs d globals = true)
    {g : String} (hg : g ∈ globals) : d.image.hasValidEntry g = true :=
  CodeImage.checkValidNat_hasValidEntry (pageCoreFacts h).valid hg

/-! ## 6. Literal Construction Helpers

Kernel-evaluable projections used by `ImageCheckElab` to build an `ImageLit` from a directive
list. Nothing is proved about them: `checkImage` validates the literal they produce. -/

@[expose] public section

set_option backward.match.sparseCases true in
/-- Label operand of a branch, PC-relative `ADR`/`ADRP`/`ADD :lo12:`, or label-relative load. -/
def instrLabel? : Instr → Option String
  | ⟨_, .B (.label l)⟩ | ⟨_, .BL (.label l)⟩ | ⟨_, .B_cond _ (.label l)⟩
  | ⟨_, .CBZ _ (.label l)⟩ | ⟨_, .CBNZ _ (.label l)⟩
  | ⟨_, .TBZ _ _ (.label l)⟩ | ⟨_, .TBNZ _ _ (.label l)⟩ => some l
  | ⟨_, .ADR _ (.label l)⟩ | ⟨_, .ADRP _ (.label l)⟩ => some l
  | ⟨_, .ADD_e _ _ (.imm ⟨.lo12 (.label l), .S0⟩)⟩ => some l
  | ⟨_, .LDR _ (.lit (.addr a))⟩ => some a.label
  | ⟨_, .LDRSW _ (.lit (.addr a))⟩ => some a.label
  | _ => none

/-- Directive kind: `0` label, `1` instruction, `2` instruction with a label operand,
`3` unsupported data directive. -/
def dirTag (d : Directive) : Nat :=
  Kraken.Directive.casesOn d
    (fun ins => bif (instrLabel? ins).isSome then 2 else 1)
    (fun _ => 0) (fun _ => 3) (fun _ _ => 3) (fun _ _ => 3) (fun _ => 3) (fun _ => 3)

/-- Label defined by a label directive, or label operand of an instruction (`""` if none). -/
def dirName (d : Directive) : String :=
  Kraken.Directive.casesOn d
    (fun ins => (instrLabel? ins).getD "")
    (fun l => l) (fun _ => "") (fun _ _ => "") (fun _ _ => "") (fun _ => "") (fun _ => "")

/-- `u.toNat + 1` for the constant `u` of a literal-pool load, `0` for any other directive. -/
def dirPool (d : Directive) : Nat :=
  Kraken.Directive.casesOn d
    (fun ins =>
      Option.casesOn (isPoolLoad ins) 0 fun e =>
        Except.casesOn (evalConstInt e) (fun _ => 0)
          (fun v => (UInt64.ofBitVec (BitVec.ofInt 64 v)).toNat + 1))
    (fun _ => 0) (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0)

/-- Untrusted Pass-1 metadata emitted by `arm64_meta_shard`. -/
structure Arm64ChunkMeta where
  codeBytes : Nat
  labels : List (String × Nat)
  refs : List (Nat × String)
  pool : List UInt64

/-- Little-endian value of the instruction bytes of `ds` laid out from `pc`, added to `acc`,
with operands resolved through the tables of `d` (`d.textNat` is not read; non-page-relative). -/
def ImageLit.encodeCode (d : ImageLit) : Program → Nat → Nat → Option Nat
  | [], _, acc => some acc
  | .label _ :: ds, pc, acc => d.encodeCode ds pc acc
  | .instr ins :: ds, pc, acc =>
    Except.casesOn (encodeInstr (d.resolveLabel pc) (d.resolvePool pc) ins none) (fun _ => none)
      fun w =>
        let acc' := acc + (w.toNat <<< (8 * pc))
        -- The comparison forces `acc'` so the kernel keeps one literal, not a chain of sums.
        bif Nat.ble acc acc' then d.encodeCode ds (pc + 4) acc' else none
  | _ :: _, _, _ => none

/-- Little-endian value of the instruction bytes of `ds` laid out from `pc`, added to `acc`,
allowing 4 KiB page-relative `ADRP (.label _)` and `ADD :lo12:(.label _)` (`checkPageImage`). -/
def ImageLit.encodeCodePage (d : ImageLit) : Program → Nat → Nat → Option Nat
  | [], _, acc => some acc
  | .label _ :: ds, pc, acc => d.encodeCodePage ds pc acc
  | .instr ins :: ds, pc, acc =>
    Except.casesOn
      (encodeInstr (d.resolveLabel pc) (d.resolvePool pc) ins (some (d.resolvePage pc)))
      (fun _ => none)
      fun w =>
        let acc' := acc + (w.toNat <<< (8 * pc))
        bif Nat.ble acc acc' then d.encodeCodePage ds (pc + 4) acc' else none
  | _ :: _, _, _ => none

/-- Little-endian value of the instruction bytes of `ds` laid out from global `pc` and local
chunk offset `locPc`, added to `acc`, with operands resolved through the tables of `d`
(`d.textNat` is not read; non-page-relative). -/
def ImageLit.encodeCodeSlice (d : ImageLit) : Program → Nat → Nat → Nat → Option Nat
  | [], _, _, acc => some acc
  | .label _ :: ds, pc, locPc, acc => d.encodeCodeSlice ds pc locPc acc
  | .instr ins :: ds, pc, locPc, acc =>
    Except.casesOn (encodeInstr (d.resolveLabel pc) (d.resolvePool pc) ins none) (fun _ => none)
      fun w =>
        let acc' := acc + (w.toNat <<< (8 * locPc))
        -- The comparison forces `acc'` so the kernel keeps one literal, not a chain of sums.
        bif Nat.ble acc acc' then d.encodeCodeSlice ds (pc + 4) (locPc + 4) acc' else none
  | _ :: _, _, _, _ => none

/-- Untrusted pure `ImageLit` builder for 4 KiB page-aligned programs (`ADRP + ADD :lo12:`),
validated independently by `checkPageImage`. -/
def buildPageImageLit (dirs : Program) (globals : List String) : ImageLit :=
  let labels := progLabels dirs 0
  let numLabels := labels.length
  let keys := labels.map fun p => labelKey p.1
  let keyBits := keys.foldl (fun a k => max a (k.log2 + 1)) 1
  let lblKeys := (keys.zipIdx).foldl (fun acc (k, i) => acc ||| (k <<< (keyBits * i))) 0
  let lblOffs := (labels.zipIdx).foldl (fun acc (p, i) => acc ||| (p.2 <<< (64 * i))) 0
  let findLbl (sym : String) : Option (Nat × Nat) :=
    (labels.zipIdx).find? (fun (p, _) => p.1 == sym) |>.map fun (p, i) => (i, p.2)
  let rec scanRefs (ds : Program) (pc hints : Nat) (pool : List UInt64) :
      Nat × Nat × List UInt64 :=
    match ds with
    | [] => (pc, hints, pool)
    | .label _ :: rest => scanRefs rest pc hints pool
    | .instr ins :: rest =>
      let hints' := match instrLabel? ins with
        | some sym => match findLbl sym with
          | some (i, _) => hints ||| (i <<< (8 * pc))
          | none => hints
        | none => hints
      let pool' :=
        let pv := dirPool (.instr ins)
        if pv != 0 then
          let u := UInt64.ofNat (pv - 1)
          if pool.contains u then pool else pool ++ [u]
        else pool
      scanRefs rest (pc + 4) hints' pool'
    | _ :: rest => scanRefs rest pc hints pool
  let (codeEnd, hints, pool) := scanRefs dirs 0 0 []
  let entries := globals.filterMap fun g => (findLbl g).map fun (_, off) => (g, off)
  let d0 : ImageLit :=
    { textNat := 0, textLen := 0, codeEnd, numLabels, keyBits, lblKeys, lblOffs, hints,
      pool, entries }
  let codeNat := (d0.encodeCodePage dirs 0 0).getD 0
  let poolStart := d0.poolStart
  let text := (pool.zipIdx).foldl
    (fun acc (u, i) => acc ||| (u.toNat <<< (8 * (poolStart + 8 * i)))) codeNat
  let textLen := poolStart + 8 * pool.length
  { d0 with textNat := text ||| (1 <<< (8 * textLen)), textLen }

end

end LeanQbe.T.Arm64.AsmV2.ImageCheck

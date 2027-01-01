/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio.Curve2YMath
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.All
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.StaticCertsEcdh
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.ObsTrace
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.ObsCheck
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleSoundness
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective.BioCryptoContract
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Image Data, `.rodata` Certificates, Static Metadata & Relocatable Stepping (`Ecdh1Bio.ImageKit`)

1. Concrete image & `.rodata` definitions for `ImageDataP256.p256_ecdh_1core`:
   - `constRModPFe8`, `constR2ModPFe8`, `constE0MontFe8`, `constE0FinFe8`
   - Exact `.rodata` bytecode halfword certificates matching `Curve2YMath.bc*Prog`.
2. Linear-time chunked halfword-stream static certificate `ecdh1_text_meta_ok` over all 1,527
   `.text` halfwords certifying `bioRefinableInstr`, `NoQuantaRdAt`, `decodeMemAccessSpec =
   opMemAccessSpec`, `isRv32Int64MemOp`, non-degenerate branch targets, and
   `isPureRv32eScratchBioInstr` on every non-IO PC.
3. Additional relocatable `byteStepCT` stepping rules (`reloc_auipc_step`, `reloc_lhu_off`,
   `reloc_blt_step`) extending `P256.Subr.RelocKit`.
4. `EcdhPureLeakOk` safety predicate certifying pure PCs and stack-only stores (`[0x0d30, 0x1000)`),
   plus direct bindings for all 9 landed `P256.Subr` kernels in `p256_ecdh_1core`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.ImemRam
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. `p256_ecdh_1core` Image, IMEM Predicate & `.rodata` Constants -/

/-- Exact 3,054-byte `.text` byte image of `p256_ecdh_1core`. -/
noncomputable def ecdhImg : ByteArray :=
  bioImageBytes p256_ecdh_1core

/-- Exact 836-word 32-bit IMEM image (`.text` + 2B pad + `.rodata`) of `p256_ecdh_1core`. -/
noncomputable def ecdhImemWords : List (BitVec 32) :=
  imemWordsOfImage p256_ecdh_1core

/-- Core 0 IMEM holds every 32-bit word of `p256_ecdh_1core` at words `0..835`. -/
def EcdhImemLoaded (imems : Vec4 Imem) : Prop :=
  ImemMatchesImage (imems.get 0) p256_ecdh_1core

theorem ecdhTextHws_length : p256_ecdh_1core.textHalfwords.length = 1527 := by
  have h := (checkP256CryptoImage_sound p256_ecdh_1core p256_ecdh_1core_cert).2.2.2.1
  change p256_ecdh_1core.textHalfwords.length * 2 = 3054 at h
  omega

theorem ecdhRodataWords_length : p256_ecdh_1core.rodataWords.length = 72 := by
  have h := (checkP256CryptoImage_sound p256_ecdh_1core p256_ecdh_1core_cert).2.2.2.2.1
  change p256_ecdh_1core.rodataWords.length * 4 = ((286 + 3) / 4) * 4 at h
  omega

theorem ecdhTextWords_length :
    (packHalfwordsToWords32 p256_ecdh_1core.textHalfwords).length = 764 := by
  rw [packHalfwordsToWords32_length, ecdhTextHws_length]

theorem ecdhImemWords_length : ecdhImemWords.length = 836 := by
  simp only [ecdhImemWords, imemWordsOfImage, List.length_append,
    ecdhTextWords_length, ecdhRodataWords_length]

theorem ecdhImg_size : ecdhImg.size = 3054 := by
  rw [ecdhImg, bioImageBytes, size_bioHalfwordsToBytes, ecdhTextHws_length]

/-- Exact `.rodata` constant `const_r_mod_p` (`0x0bf0`, `R mod p256 = 2^256 mod p256`). -/
def constRModPFe8 : Fe8 :=
  ⟨0x00000001#32, 0x00000000#32, 0x00000000#32, 0xffffffff#32,
   0xffffffff#32, 0xffffffff#32, 0xfffffffe#32, 0x00000000#32⟩

/-- Exact `.rodata` constant `const_r2_mod_p` (`0x0c10`, `R^2 mod p256`). -/
def constR2ModPFe8 : Fe8 :=
  ⟨0x00000003#32, 0x00000000#32, 0xffffffff#32, 0xfffffffb#32,
   0xfffffffe#32, 0xffffffff#32, 0xfffffffd#32, 0x00000004#32⟩

/-- Exact `.rodata` constant `const_e0_mont` (`0x0c30`, `2^-88 mod p256`). -/
def constE0MontFe8 : Fe8 :=
  ⟨0x00000100#32, 0x00000000#32, 0x00000000#32, 0x00000100#32,
   0xffffff00#32, 0x000000ff#32, 0x00000000#32, 0x00000000#32⟩

/-- Exact `.rodata` constant `const_e0_fin` (`0x0c50`, `2^-216 mod p256`). -/
def constE0FinFe8 : Fe8 :=
  ⟨0xffffff00#32, 0x000000ff#32, 0x00000300#32, 0xffffff00#32,
   0x000000ff#32, 0x00000200#32, 0xfffffe00#32, 0x000001ff#32⟩

theorem constRModPFe8_val : constRModPFe8.val = 2 ^ 256 % p256 := by decide
theorem constR2ModPFe8_val : constR2ModPFe8.val = (2 ^ 256 * 2 ^ 256) % p256 := by decide
theorem constE0MontFe8_val : constE0MontFe8.val = constE0Mont := by decide
theorem constE0FinFe8_val : constE0FinFe8.val = constE0Fin := by decide

/-- Exact `.rodata` halfword list of a `Bc9Op` program terminated by `0xF000`. -/
def encodeBc9Prog (ops : List Bc9Op) : List (BitVec 16) :=
  ops.map Bc9Op.encode ++ [0xf000#16]

/-- Computable word-list view of `Fe8` for fast `.rodata` certification. -/
noncomputable def fe8WordsList (x : Fe8) : List (BitVec 32) :=
  [x.l0, x.l1, x.l2, x.l3, x.l4, x.l5, x.l6, x.l7]

/-- Exact 144-halfword `.rodata` of `p256_ecdh_1core` (`0x0bf0..0x0d10`): 4 `Fe8` constants,
5 `Bc9Op` bytecode tables, and trailing 2-byte zero pad. -/
noncomputable def ecdhRodataHws : List (BitVec 16) :=
  let w2h (w : BitVec 32) : List (BitVec 16) := [w.extractLsb' 0 16, w.extractLsb' 16 16]
  (fe8WordsList constRModPFe8 ++ fe8WordsList constR2ModPFe8 ++
    fe8WordsList constE0MontFe8 ++ fe8WordsList constE0FinFe8).flatMap w2h ++
  encodeBc9Prog bcDblu2yProg ++
  encodeBc9Prog bcZaddu2yProg ++
  encodeBc9Prog bcBwdPtProg ++
  encodeBc9Prog bcDbl2yProg ++
  encodeBc9Prog bcMadd2yProg ++
  [0x0000#16]

theorem ecdhRodata_cert :
    p256_ecdh_1core.rodataWords = packHalfwordsToWords32 ecdhRodataHws := by
  decide +kernel

/-- Separation-logic predicate asserting all `.rodata` constants and bytecode tables at
`0x0bf0..0x0d10` in Kraken `Mem 32`. -/
noncomputable def ecdhRodataAt : Mem 32 → Prop :=
  fe8At 0x0bf0#32 constRModPFe8 ⋆
  fe8At 0x0c10#32 constR2ModPFe8 ⋆
  fe8At 0x0c30#32 constE0MontFe8 ⋆
  fe8At 0x0c50#32 constE0FinFe8 ⋆
  hwsAt 0x0c70#32 (encodeBc9Prog bcDblu2yProg) ⋆
  hwsAt 0x0c90#32 (encodeBc9Prog bcZaddu2yProg) ⋆
  hwsAt 0x0cb4#32 (encodeBc9Prog bcBwdPtProg) ⋆
  hwsAt 0x0cc0#32 (encodeBc9Prog bcDbl2yProg) ⋆
  hwsAt 0x0ce4#32 (encodeBc9Prog bcMadd2yProg) ⋆
  hwsAt 0x0d0e#32 [0x0000#16]

/-! ## 2. Static Halfword-Stream Certificate for `p256_ecdh_1core` -/

/-- Exact 33 non-pure (BIO FIFO, `x31` cycle counter, and final halt) byte offsets in
`p256_ecdh_1core`. Every other valid instruction offset is pure RV32IMC + `{x26, x27}`. -/
noncomputable def isEcdhIoOrHaltOff (off : Nat) : Bool :=
  off == 0x000a || off == 0x0014 || off == 0x0018 || off == 0x001c ||
  off == 0x0250 || off == 0x0258 || off == 0x0262 || off == 0x0264 ||
  off == 0x03f4 || off == 0x0416 || off == 0x041a ||
  off == 0x0474 || off == 0x0496 || off == 0x049a ||
  off == 0x04fc || off == 0x04fe || off == 0x0500 || off == 0x0508 ||
  off == 0x0518 || off == 0x051a || off == 0x051c ||
  off == 0x0520 || off == 0x0528 || off == 0x053c || off == 0x0550 || off == 0x056c ||
  off == 0x059c || off == 0x05cc || off == 0x05fc || off == 0x062c ||
  off == 0x0654 || off == 0x067c || off == 0x06a4

/-- 24 chunks of `≤ 64` halfwords covering all 1,527 `.text` halfwords of `p256_ecdh_1core`
(kernel lookup recursion depth `≤ 24 + 64 = 88`). -/
noncomputable def ecdhHwChunks : List (List (BitVec 16)) :=
  (List.range 24).map fun c =>
    bioSliceHws p256_ecdh_1core (128 * c) (min 3054 (128 * c + 128))

/-- O(24 + 64) 2D halfword lookup at byte offset `pc` via `ecdhHwChunks`. -/
noncomputable def ecdhHalfAt (pc : BitVec 32) : BitVec 16 :=
  let idx := pc.toNat / 2
  (ecdhHwChunks.getD (idx / 64) []).getD (idx % 64) 0#16

/-- O(24 + 64) 32-bit word fetch at byte offset `pc` via `ecdhHwChunks`. -/
noncomputable def ecdhWord32At (pc : BitVec 32) : BitVec 32 :=
  ecdhHalfAt (pc + 2#32) ++ ecdhHalfAt pc

/-- Pure `NoQuantaRd` check on the 32-bit latched word at even PC `pc` inside `p256_ecdh_1core`
(using fast `picoDecodeDirect`, equal to `picoDecodeAll` by `picoDecodeAll_eq_direct`). -/
noncomputable def checkNoQuantaRdEcdh (pc : BitVec 32) : Bool :=
  let lo16 := ecdhHalfAt pc
  let latched :=
    if pc.getLsbD 1 && (lo16.extractLsb' 0 2 != 3#2) then
      0#16 ++ lo16
    else
      ecdhWord32At pc
  let dec := picoDecodeDirect (decodeStage1Eval latched) (picoExpandRvc latched)
  dec.decoded_rs1 != 20#5 && dec.decoded_rs2 != 20#5

/-- Fast `NoQuantaRdWord` check on an arbitrary 32-bit word via `picoDecodeDirect`. -/
noncomputable def checkNoQuantaRdWordEcdh (w : BitVec 32) : Bool :=
  let dec := picoDecodeDirect (decodeStage1Eval w) (picoExpandRvc w)
  dec.decoded_rs1 != 20#5 && dec.decoded_rs2 != 20#5

/-- Check that every branch instruction has a non-degenerate target (`tgtPc ≠ nextPc`) within
`.text` (`< 3054`), `checkNoQuantaRdEcdh` at `tgtPc`, and `checkNoQuantaRdWordEcdh` on the
prefetched high halfword of `nextPc` whenever `tgtPc % 4 == 2`. -/
noncomputable def checkEcdhBranchSafe (pc : BitVec 32) (sz : Nat) : Operation → Bool
  | .BEQ _ _ (.int64 imm) | .BNE _ _ (.int64 imm) | .BLT _ _ (.int64 imm)
  | .BGE _ _ (.int64 imm) | .BLTU _ _ (.int64 imm) | .BGEU _ _ (.int64 imm) =>
    let nextPc := pc + BitVec.ofNat 32 sz
    let tgt := (pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    let hi16 := ecdhHalfAt ((nextPc &&& ~~~3#32) + 2#32)
    tgt != nextPc && tgt.toNat < 3054 && checkNoQuantaRdEcdh tgt &&
      (!tgt.getLsbD 1 || checkNoQuantaRdWordEcdh (0#16 ++ hi16))
  | .BEQ _ _ _ | .BNE _ _ _ | .BLT _ _ _ | .BGE _ _ _ | .BLTU _ _ _ | .BGEU _ _ _ => false
  | _ => true

/-- Extra static checks on pure instructions: zero FIFO/quantum/event read, scratch-only `rd`,
and exact `raddr1` agreement on stores (`SB/SH/SW`). -/
noncomputable def checkEcdhPureExtra (d : DecodedBioInstr) : Bool :=
  (bioFifoRdMask d == 0#4) && !bioQuantaRd d && !bioEventRd d &&
  (match d.rd with | none => true | some r => isRv32eScratchReg r) &&
  (match d.instr.op with
    | .SB _ ⟨b, _⟩ | .SH _ ⟨b, _⟩ | .SW _ ⟨b, _⟩ => d.raddr1 == b && isRv32eScratchReg b
    | _ => true)

/-- Single-instruction metadata check at byte offset `off = 2 * idx` (`off < 3054`) in
`p256_ecdh_1core`. -/
noncomputable def checkEcdhInstrAt (off : Nat) : Bool :=
  let pc := BitVec.ofNat 32 off
  let lo16 := ecdhHalfAt pc
  let full32 := ecdhWord32At pc
  if off == 0x0264 then
    lo16 == 0#16 && checkNoQuantaRdEcdh pc
  else
    match bioDecode lo16 full32 with
    | none => false
    | some d =>
      bioWellFormedInstr d &&
      bioRefinableInstr d &&
      checkNoQuantaRdEcdh pc &&
      checkNoQuantaRdEcdh (pc + BitVec.ofNat 32 d.size) &&
      (decodeMemAccessSpec lo16 full32 == opMemAccessSpec d.instr.op) &&
      isRv32Int64MemOp d.instr.op &&
      checkEcdhBranchSafe pc d.size d.instr.op &&
      (isEcdhIoOrHaltOff off || (isPureRv32eScratchBioInstr d && checkEcdhPureExtra d))

/-- Walk one `≤ 64`-halfword chunk carrying `skip : Bool` (true iff the previous chunk ended on
the low half of a 32-bit instruction), emitting the chunk's `List Bool` validity mask. -/
noncomputable def walkChunkMask : Bool → List (BitVec 16) → Bool × List Bool
  | skip, [] => (skip, [])
  | true, _ :: rest =>
    let (s', ms) := walkChunkMask false rest
    (s', false :: ms)
  | false, h :: rest =>
    let is32 := (h.extractLsb' 0 2 == 3#2)
    let (s', ms) := walkChunkMask is32 rest
    (s', true :: ms)

/-- 2D (`24 × ≤ 64`) instruction-start validity mask over `ecdhHwChunks` (depth `≤ 64`). -/
noncomputable def ecdhValidMaskChunks : List (List Bool) :=
  let step (st : Bool × List (List Bool)) (chk : List (BitVec 16)) : Bool × List (List Bool) :=
    let (s', ms) := walkChunkMask st.1 chk
    (s', st.2 ++ [ms])
  (ecdhHwChunks.foldl step (false, [])).2

/-- Boolean predicate: `pc` is a valid instruction-start PC in `p256_ecdh_1core` (including the
clean halt `.hword 0x0000` at `0x0264`). -/
noncomputable def isValidEcdhPc (pc : BitVec 32) : Bool :=
  let idx := pc.toNat / 2
  pc.toNat % 2 == 0 && idx < 1527 &&
    (ecdhValidMaskChunks.getD (idx / 64) []).getD (idx % 64) false

/-- Boolean predicate: `pc` is a valid pure RV32IMC + `{x26, x27}` instruction-start PC in
`p256_ecdh_1core`. -/
noncomputable def isPureEcdhPc (pc : BitVec 32) : Bool :=
  isValidEcdhPc pc && !isEcdhIoOrHaltOff pc.toNat

/-- Chunked (depth `≤ 64`) metadata check for chunk `c` (`base = 64 * c`). -/
noncomputable def checkEcdhTextChunk (c : Nat) : Bool :=
  let ms := ecdhValidMaskChunks.getD c []
  (List.range 64).all fun j =>
    let idx := 64 * c + j
    if idx < 1527 then
      !ms.getD j false || checkEcdhInstrAt (2 * idx)
    else true

/-- Linear O(N) certificate: EVERY valid instruction-start PC in `p256_ecdh_1core` passes
`checkEcdhInstrAt` (refinable, `NoQuantaRd`, exact `decodeMemAccessSpec`, branch-safe, and pure
RV32IMC+scratch outside the 33 explicit IO/halt PCs). -/
theorem ecdh1_text_meta_ok :
    (List.range 24).all checkEcdhTextChunk = true := by
  decide +kernel

private theorem bioHalfwordsToBytes_fold_eq' (hws : List (BitVec 16)) (ba : ByteArray) :
    let out := hws.foldl (fun a h =>
      (a.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push (UInt8.ofBitVec (h.extractLsb' 8 8))) ba
    out.size = ba.size + 2 * hws.length ∧
    (∀ i, i < ba.size → byteAt out i = byteAt ba i) ∧
    (∀ i (_hi : i < 2 * hws.length),
      byteAt out (ba.size + i) =
        if i % 2 = 0 then UInt8.ofBitVec ((hws[i / 2]'(by omega)).extractLsb' 0 8)
        else UInt8.ofBitVec ((hws[i / 2]'(by omega)).extractLsb' 8 8)) := by
  induction hws generalizing ba with
  | nil => exact ⟨by simp, fun _ _ => rfl, fun _ h => by simp at h⟩
  | cons h rest ih =>
    let b0 := UInt8.ofBitVec (h.extractLsb' 0 8)
    let b1 := UInt8.ofBitVec (h.extractLsb' 8 8)
    let ba2 := (ba.push b0).push b1
    have hsz2 : ba2.size = ba.size + 2 := by simp [ba2, ByteArray.size_push]
    have hbyte : ∀ j, j < ba2.size →
        byteAt ba2 j = if j < ba.size then byteAt ba j else if j = ba.size then b0 else b1 := by
      intro j hj
      unfold byteAt
      rw [dite_eq_left hj]
      by_cases hlt : j < ba.size
      · rw [dite_eq_left hlt, ite_eq_left hlt]
        have hlt1 : j < (ba.push b0).size := by simp [ByteArray.size_push]; omega
        change ((ba.data.push b0).push b1)[j] = ba.data[j]
        rw [Array.getElem_push_lt hlt1, Array.getElem_push_lt hlt]
      · rw [ite_eq_right hlt]
        by_cases heq : j = ba.size
        · rw [ite_eq_left heq]
          have hlt1 : j < (ba.push b0).size := by simp [ByteArray.size_push]; omega
          change ((ba.data.push b0).push b1)[j] = b0
          rw [Array.getElem_push_lt hlt1]
          subst heq; exact Array.getElem_push_eq
        · rw [ite_eq_right heq]
          have hjeq : j = (ba.push b0).data.size := by
            have : ba2.size = ba.size + 2 := hsz2
            have : (ba.push b0).data.size = ba.size + 1 := ByteArray.size_push ..
            omega
          change ((ba.data.push b0).push b1)[j] = b1
          subst hjeq; exact Array.getElem_push_eq
    obtain ⟨hsz, hold, hnew⟩ := ih ba2
    refine ⟨by simp only [List.foldl_cons, List.length_cons]; rw [hsz, hsz2]; omega,
      fun i hi => by
        simp only [List.foldl_cons]
        rw [hold i (by omega), hbyte i (by omega), ite_eq_left hi],
      fun i hi => by
        simp only [List.foldl_cons]
        match i with
        | 0 =>
          rw [Nat.add_zero, hold ba.size (by omega), hbyte ba.size (by omega),
            ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]; rfl
        | 1 =>
          rw [hold (ba.size + 1) (by omega), hbyte (ba.size + 1) (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
        | k + 2 =>
          have hStep := hnew k (by simp at hi; omega)
          rw [hsz2, show ba.size + 2 + k = ba.size + (k + 2) by omega] at hStep
          rw [hStep]
          have hd : (k + 2) / 2 = k / 2 + 1 := by omega
          have hm : (k + 2) % 2 = k % 2 := by omega
          simp [hd, hm]⟩

theorem readU16LE_bioHalfwordsToBytes_pub (hws : List (BitVec 16)) (k : Nat)
    (hk : k < hws.length) :
    readU16LE (bioHalfwordsToBytes hws) (2 * k) = hws.getD k 0#16 := by
  have hb := (bioHalfwordsToBytes_fold_eq' hws ByteArray.empty).2.2
  have h0 := hb (2 * k) (by omega)
  have h1 := hb (2 * k + 1) (by omega)
  simp only [ByteArray.size_empty, Nat.zero_add,
    show (2 * k) / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
    show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
    ↓reduceIte, show ¬ (1 = 0) by decide] at h0 h1
  unfold readU16LE
  change (byteAt (bioHalfwordsToBytes hws) (2 * k + 1)).toBitVec ++
      (byteAt (bioHalfwordsToBytes hws) (2 * k)).toBitVec = hws.getD k 0#16
  unfold bioHalfwordsToBytes
  rw [h0, h1, UInt8.toBitVec_ofBitVec, UInt8.toBitVec_ofBitVec,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  generalize hws[k] = x
  wnf_bv

theorem ecdhHalfAt_eq_fetchHalfAtImg {pc : BitVec 32} (hpc : pc.toNat < 3054) :
    ecdhHalfAt pc = fetchHalfAtImg p256_ecdh_1core pc := by
  let idx := pc.toNat / 2
  let c := idx / 64
  let j := idx % 64
  have hidx : idx < 1527 := by omega
  have hc : c < 24 := by omega
  have h1527 : bioRegionsHwLen p256_ecdh_1core.textRegions = 1527 := by decide
  have hchkEq : ecdhHwChunks.getD c [] =
      bioSliceHws p256_ecdh_1core (128 * c) (min 3054 (128 * c + 128)) := by
    unfold ecdhHwChunks
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hc, Option.map_some, Option.getD_some]
  have hlenOk : (List.range 24).all (fun k =>
      (bioSliceHws p256_ecdh_1core (128 * k) (min 3054 (128 * k + 128))).length ==
        (min 3054 (128 * k + 128) - 128 * k) / 2) = true := by
    decide +kernel
  have hlen : (bioSliceHws p256_ecdh_1core (128 * c) (min 3054 (128 * c + 128))).length =
      (min 3054 (128 * c + 128) - 128 * c) / 2 := by
    have := List.all_eq_true.mp hlenOk c (List.mem_range.mpr hc)
    exact beq_iff_eq.mp this
  have hj : j < (bioSliceHws p256_ecdh_1core (128 * c) (min 3054 (128 * c + 128))).length := by
    rw [hlen]; omega
  have hsub : SubImageAt ecdhImg
      (bioHalfwordsToBytes (bioSliceHws p256_ecdh_1core (128 * c) (min 3054 (128 * c + 128))))
      0#32 (BitVec.ofNat 32 (128 * c)) :=
    subImageAt_bioImage_of_hwSlice (by omega) (by rw [h1527]; decide)
      (by rw [hlen, h1527]; omega) (by rw [hlen]; rfl)
  have hu16 := hsub.readU16LE_eq (off := 2 * j) (by rw [size_bioHalfwordsToBytes]; omega)
  have hbase : (BitVec.ofNat 32 (128 * c)).toNat - (0#32 : BitVec 32).toNat + 2 * j = 2 * idx := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
  rw [hbase] at hu16
  have hL := readU16LE_bioHalfwordsToBytes_pub
    (bioSliceHws p256_ecdh_1core (128 * c) (min 3054 (128 * c + 128))) j hj
  have hR := readU16LE_bioHalfwordsToBytes_pub p256_ecdh_1core.textHalfwords idx
    (by rw [ecdhTextHws_length]; exact hidx)
  unfold ecdhHalfAt fetchHalfAtImg
  change (ecdhHwChunks.getD c []).getD j 0#16 = p256_ecdh_1core.textHalfwords.getD idx 0#16
  rw [hchkEq, ← hL, ← hR]
  exact hu16.symm

theorem ecdhWord32At_eq_fetchWord32AtImg {pc : BitVec 32} (hpc : pc.toNat + 2 < 3054) :
    ecdhWord32At pc = fetchWord32AtImg p256_ecdh_1core pc := by
  have hpc2 : (pc + 2#32).toNat < 3054 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold ecdhWord32At fetchWord32AtImg
  rw [ecdhHalfAt_eq_fetchHalfAtImg hpc2, ecdhHalfAt_eq_fetchHalfAtImg (by omega)]

theorem ecdh1_instrAt_ok {pc : BitVec 32} (hv : isValidEcdhPc pc = true) :
    checkEcdhInstrAt pc.toNat = true := by
  unfold isValidEcdhPc at hv
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  obtain ⟨⟨heven, hlt⟩, hmask⟩ := hv
  let idx := pc.toNat / 2
  have hc : idx / 64 ∈ List.range 24 := List.mem_range.mpr (by omega)
  have hj : idx % 64 ∈ List.range 64 := List.mem_range.mpr (by omega)
  have hchunk := List.all_eq_true.mp ecdh1_text_meta_ok _ hc
  have hcell := List.all_eq_true.mp hchunk _ hj
  have hidx : 64 * (idx / 64) + idx % 64 = idx := by omega
  dsimp only at hcell
  rw [hidx, ite_eq_left hlt] at hcell
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcell
  have hok : checkEcdhInstrAt (2 * idx) = true := by
    rcases hcell with hfalse | htrue
    · rw [hmask] at hfalse; cases hfalse
    · exact htrue
  rwa [show 2 * idx = pc.toNat by omega] at hok

theorem ecdh1_noQuantaRd_of_valid {pc : BitVec 32} (hv : isValidEcdhPc pc = true) :
    checkNoQuantaRdEcdh pc = true := by
  have hok := ecdh1_instrAt_ok hv
  unfold checkEcdhInstrAt at hok
  by_cases hhalt : (pc.toNat == 0x0264) = true
  · simp only [hhalt, ↓reduceIte, Bool.and_eq_true] at hok
    simpa [BitVec.ofNat_toNat] using hok.2
  · simp only [hhalt, Bool.false_eq_true, ↓reduceIte] at hok
    cases hdec : bioDecode (ecdhHalfAt (BitVec.ofNat 32 pc.toNat))
        (ecdhWord32At (BitVec.ofNat 32 pc.toNat)) with
    | none => rw [hdec] at hok; cases hok
    | some d =>
      rw [hdec] at hok
      simp only [Bool.and_eq_true] at hok
      simpa [BitVec.ofNat_toNat] using hok.1.1.1.1.1.2

private theorem packHalfwordsToWords32_getElem (hws : List (BitVec 16)) (wIdx : Nat)
    (hw : wIdx < (packHalfwordsToWords32 hws).length) :
    (packHalfwordsToWords32 hws)[wIdx]'hw =
      hws.getD (2 * wIdx + 1) 0#16 ++ hws.getD (2 * wIdx) 0#16 := by
  have hgen : ∀ n (xs : List (BitVec 16)), xs.length ≤ n →
      ∀ k (hk : k < (packHalfwordsToWords32 xs).length),
        (packHalfwordsToWords32 xs)[k]'hk =
          xs.getD (2 * k + 1) 0#16 ++ xs.getD (2 * k) 0#16 := by
    intro n
    induction n with
    | zero =>
      intro xs hle k hk
      cases xs with
      | nil => simp [packHalfwordsToWords32] at hk
      | cons _ _ => simp at hle
    | succ m ih =>
      intro xs hle k hk
      cases xs with
      | nil => simp [packHalfwordsToWords32] at hk
      | cons h0 rest =>
        cases rest with
        | nil =>
          have hk0 : k = 0 := by simp [packHalfwordsToWords32] at hk; omega
          subst hk0; rfl
        | cons h1 rest' =>
          cases k with
          | zero => rfl
          | succ j =>
            have hle' : rest'.length ≤ m := by simp at hle; omega
            have hj : j < (packHalfwordsToWords32 rest').length := by
              simp [packHalfwordsToWords32] at hk; omega
            have := ih rest' hle' j hj
            simpa [packHalfwordsToWords32, Nat.mul_succ, Nat.add_assoc] using this
  exact hgen hws.length hws (Nat.le_refl _) wIdx hw

theorem imem_readWord_eq_hws {sh : BioSharedState} (him : EcdhImemLoaded sh.imems)
    {a : BitVec 32} (ha : a.toNat < 3056) :
    bioReadWord32 0 sh a =
      p256_ecdh_1core.textHalfwords.getD (2 * (a.toNat / 4) + 1) 0#16 ++
      p256_ecdh_1core.textHalfwords.getD (2 * (a.toNat / 4)) 0#16 := by
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop]
  simp only [beq_self_eq_true, ↓reduceIte]
  have hidx : ((a &&& ~~~3#32).extractLsb' 2 10) = BitVec.ofNat 10 (a.toNat / 4) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (a &&& ~~~3#32).toNat = (a.toNat / 4) * 4 := by wnf_omega
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
    omega
  rw [hidx]
  have hi : a.toNat / 4 < (imemWordsOfImage p256_ecdh_1core).length := by
    change a.toNat / 4 < ecdhImemWords.length
    rw [ecdhImemWords_length]; omega
  rw [him (a.toNat / 4) hi]
  have htxt : a.toNat / 4 < (packHalfwordsToWords32 p256_ecdh_1core.textHalfwords).length := by
    rw [ecdhTextWords_length]; omega
  simp only [imemWordsOfImage, List.getElem_append_left htxt]
  exact packHalfwordsToWords32_getElem p256_ecdh_1core.textHalfwords (a.toNat / 4) htxt

theorem bioFetchHalf_eq_img {sh : BioSharedState} (him : EcdhImemLoaded sh.imems)
    {pc : BitVec 32} (hpc : pc.toNat < 3054) :
    bioFetchHalf 0 sh pc = fetchHalfAtImg p256_ecdh_1core pc := by
  unfold bioFetchHalf bioReadHalf fetchHalfAtImg
  rw [imem_readWord_eq_hws him (by omega)]
  have hb : pc.getLsbD 1 = decide ((pc.toNat / 2) % 2 = 1) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  rw [hb]
  by_cases hodd : (pc.toNat / 2) % 2 = 1
  · simp only [hodd, decide_true, ↓reduceIte]
    rw [show 2 * (pc.toNat / 4) + 1 = pc.toNat / 2 by omega]
    generalize p256_ecdh_1core.textHalfwords.getD (pc.toNat / 2) 0#16 = hi
    generalize p256_ecdh_1core.textHalfwords.getD (2 * (pc.toNat / 4)) 0#16 = lo
    wnf_bv
  · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show 2 * (pc.toNat / 4) = pc.toNat / 2 by omega]
    generalize p256_ecdh_1core.textHalfwords.getD (2 * (pc.toNat / 4) + 1) 0#16 = hi
    generalize p256_ecdh_1core.textHalfwords.getD (pc.toNat / 2) 0#16 = lo
    wnf_bv

theorem bioFetchHalf_eq_ecdhHalfAt {sh : BioSharedState} (him : EcdhImemLoaded sh.imems)
    {pc : BitVec 32} (hpc : pc.toNat < 3054) :
    bioFetchHalf 0 sh pc = ecdhHalfAt pc :=
  (bioFetchHalf_eq_img him hpc).trans (ecdhHalfAt_eq_fetchHalfAtImg hpc).symm

theorem bioFetchWord32_eq_img {sh : BioSharedState} (him : EcdhImemLoaded sh.imems)
    {pc : BitVec 32} (hpc : pc.toNat + 2 < 3054) :
    bioFetchWord32 0 sh pc = fetchWord32AtImg p256_ecdh_1core pc := by
  have hpc2 : (pc + 2#32).toNat < 3054 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold bioFetchWord32 fetchWord32AtImg
  rw [show bioReadHalf 0 sh pc = bioFetchHalf 0 sh pc from rfl,
    show bioReadHalf 0 sh (pc + 2#32) = bioFetchHalf 0 sh (pc + 2#32) from rfl,
    bioFetchHalf_eq_img him (by omega), bioFetchHalf_eq_img him hpc2]

theorem bioFetchWord32_eq_ecdhWord32At {sh : BioSharedState} (him : EcdhImemLoaded sh.imems)
    {pc : BitVec 32} (hpc : pc.toNat + 2 < 3054) :
    bioFetchWord32 0 sh pc = ecdhWord32At pc :=
  (bioFetchWord32_eq_img him hpc).trans (ecdhWord32At_eq_fetchWord32AtImg hpc).symm

theorem noQuantaRdAt_of_checkImg {sh : BioSharedState} (him : EcdhImemLoaded sh.imems)
    {pc : BitVec 32} (hpc : pc.toNat + 2 < 3054)
    (hchk : checkNoQuantaRdEcdh pc = true) :
    NoQuantaRdAt 0 sh pc := by
  unfold NoQuantaRdAt picoLatchedWord
  dsimp only
  rw [bioFetchHalf_eq_ecdhHalfAt him (by omega), bioFetchWord32_eq_ecdhWord32At him hpc,
    picoDecodeAll_eq_direct]
  unfold checkNoQuantaRdEcdh at hchk
  by_cases hcond : (pc.getLsbD 1 && (ecdhHalfAt pc).extractLsb' 0 2 != 3#2) = true
  · simp only [hcond, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hchk ⊢
    exact hchk
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hchk ⊢
    exact hchk

private theorem classifyRv32imcWords_size_le4 (lo : BitVec 16) (w : BitVec 32) :
    (classifyRv32imcWords lo w).1 ≤ 4 := by
  unfold classifyRv32imcWords
  by_cases h : (lo &&& 3#16 == 3#16) = true <;> simp [h]

theorem imgMatchesStep_of_imem {sh : BioSharedState} (him : EcdhImemLoaded sh.imems)
    {pc nextPc : BitVec 32} (hpc : pc.toNat + 4 < 3054) (hnext : nextPc.toNat < 3054) :
    ImgMatchesStep 0 p256_ecdh_1core sh pc nextPc := by
  have hsz : (classifyRv32imcAtImg p256_ecdh_1core pc).1 ≤ 4 :=
    classifyRv32imcWords_size_le4 _ _
  have hpc2 : (pc + BitVec.ofNat 32 (classifyRv32imcAtImg p256_ecdh_1core pc).1).toNat < 3054 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨bioFetchHalf_eq_img him (by omega), bioFetchWord32_eq_img him (by omega),
    bioFetchHalf_eq_img him hpc2, bioFetchHalf_eq_img him hnext⟩

/-! ## 3. Extra Relocatable `byteStepCT` Rules (`AUIPC`, `LHU`, `BLT`) -/

private theorem int64_ofInt_toInt' (delta : Int64) : Int64.ofInt delta.toInt = delta :=
  Int64.toBitVec_inj.mp BitVec.ofInt_toInt

private theorem pcAt_even' {base : BitVec 32} {off : Nat}
    (hal : base.toNat % 2 = 0) (hoff : off % 2 = 0) :
    ((pcAt base off).toBitVec.setWidth 32).toNat % 2 = 0 := by
  rw [pcAt_setWidth32, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Relocatable `AUIPC rd, imm` step under `CtProfile.bao1x`. -/
theorem reloc_auipc_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat}
    {rd : Reg} {imm : Int64} {d : MachineData 32} {tr : LeakTrace 32}
    {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.AUIPC rd (.int64 imm)⟩))
    (hcont :
      let v := (subrBase + BitVec.ofNat 32 off) + ((imm.toBitVec.setWidth 32) <<< 12)
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨{ d with regs := d.regs.set rd v }, pcAt subrBase (off + sz)⟩,
          tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    MachineData.setReg, Operation.leakEvents, Operation.ctClass, ConstExpr.interp!,
    Kraken.Effects.All]
  rw [pcAt_setWidth32, pcAt_add_off, BitVec.signExtend_eq]
  exact hcont

/-- Relocatable 16-bit unsigned halfword load (`LHU rd, off(rs1)`) step under `CtProfile.bao1x`. -/
theorem reloc_lhu_off {subr : ByteArray} {subrBase : BitVec 32} {pcOff sz off : Nat}
    {rd rs1 : Reg} {v : BitVec 16} {R : Mem 32 → Prop}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hpc : pcOff < subr.size)
    (hdec : decodeAt subr pcOff = some (sz, ⟨.LHU rd ⟨rs1, .int64 (Int64.ofNat off)⟩⟩))
    (hmem : d.dmem =⋆ Eq ((UInt16.ofBitVec v).At (d.regs.get rs1 + BitVec.ofNat 32 off)) ⋆ R)
    (hmal : isAligned .W16 (d.regs.get rs1 + BitVec.ofNat 32 off) = true)
    (hcont : Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨{ d with regs := d.regs.set rd (v.zeroExtend 32) }, pcAt subrBase (pcOff + sz)⟩,
        tr ++ [.fetch (subrBase + BitVec.ofNat 32 pcOff) sz,
          .load (d.regs.get rs1 + BitVec.ofNat 32 off) .W16]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase pcOff⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hpc hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    MemExpr.eval, ConstExpr.interp!, Operation.leakEvents, Operation.ctClass, Kraken.Effects.All]
  rw [pcAt_setWidth32, pcAt_add_off, i64_setWidth32_ofNat, load_all_u16_sep hmem hmal]
  dsimp only [MachineData.setReg, Kraken.Effects.All]
  exact hcont

/-- Relocatable `BLT rs1, rs2, delta` step under `CtProfile.bao1x`. -/
theorem reloc_blt_step {subr : ByteArray} {subrBase : BitVec 32} {off sz : Nat}
    {rs1 rs2 : Reg} {delta : Int64}
    {d : MachineData 32} {tr : LeakTrace 32} {post : MachineStateCT 32 → Prop}
    (hal : subrBase.toNat % 2 = 0) (hfit : subrBase.toNat + subr.size ≤ 2 ^ 32)
    (hoff : off < subr.size)
    (hdec : decodeAt subr off = some (sz, ⟨.BLT rs1 rs2 (.int64 delta)⟩))
    (hlo : (d.regs.get rs1).slt (d.regs.get rs2) = true → 0 ≤ (off : Int) + delta.toInt)
    (hhi : (d.regs.get rs1).slt (d.regs.get rs2) = true →
      subrBase.toNat + ((off : Int) + delta.toInt).toNat < 2 ^ 32)
    (hpar : (d.regs.get rs1).slt (d.regs.get rs2) = true →
      ((off : Int) + delta.toInt).toNat % 2 = 0)
    (hcont :
      let taken := (d.regs.get rs1).slt (d.regs.get rs2)
      let nextPc :=
        if taken then pcAt subrBase ((off : Int) + delta.toInt).toNat
        else pcAt subrBase (off + sz)
      Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
        ⟨⟨d, nextPc⟩, tr ++ [.fetch (subrBase + BitVec.ofNat 32 off) sz, .branch taken]⟩) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase) post
      ⟨⟨d, pcAt subrBase off⟩, tr⟩ := by
  refine byteStepCT_fetch_step (fetchDecode_reloc hal hfit hoff hdec) ?_
  dsimp only [execDecodedCT, execDecoded, Instr.interp, Directive.interp, Operation.interp,
    ConstExpr.evalBranchTarget, Operation.leakEvents, Operation.ctClass, Operation.isTaken,
    Kraken.Effects.All]
  rw [pcAt_nextPc, pcAt_setWidth32]
  cases ht : (d.regs.get rs1).slt (d.regs.get rs2) with
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hcont ⊢
    exact hcont
  | true =>
    simp only [ht, ↓reduceIte] at hcont ⊢
    have hbt : pcAt subrBase off + delta = pcAt subrBase ((off : Int) + delta.toInt).toNat := by
      conv => lhs; rw [← int64_ofInt_toInt' delta]
      exact pcAt_add_int (hlo ht) (hhi ht) (by omega)
    have hev := pcAt_even' hal (hpar ht)
    rw [hbt]
    change Kraken.Effects.All _
      (if ((pcAt subrBase ((off : Int) + delta.toInt).toNat).toBitVec.setWidth 32).toNat % 2 = 0
        then Kraken.Effects.done
          { data := d,
            pc := Int64.ofBitVec (((pcAt subrBase
              ((off : Int) + delta.toInt).toNat).toBitVec.setWidth 32).zeroExtend 64) }
        else _)
    rw [hev, ite_eq_left rfl, pcAt_setWidth32]
    exact hcont

/-! ## 4. `EcdhPureLeakOk` & Direct `p256_ecdh_1core` Bindings for Landed `P256.Subr` Kernels -/

/-- Safety predicate on a `CtProfile.bao1x` `LeakTrace 32` inside `p256_ecdh_1core`:
every fetched PC is a pure RV32IMC + `{x26, x27}` instruction PC, and every data store hits the
720 B stack region `[0x0d30, 0x1000)` (strictly disjoint from `.text` + `.rodata`). -/
def EcdhPureLeakOk : LeakTrace 32 → Prop
  | [] => True
  | .fetch pc _ :: rest => isPureEcdhPc pc = true ∧ EcdhPureLeakOk rest
  | .store addr _ :: rest => (0x0d30 ≤ addr.toNat ∧ addr.toNat < 0x1000) ∧ EcdhPureLeakOk rest
  | _ :: rest => EcdhPureLeakOk rest

theorem EcdhPureLeakOk.append {L₁ L₂ : LeakTrace 32}
    (h₁ : EcdhPureLeakOk L₁) (h₂ : EcdhPureLeakOk L₂) : EcdhPureLeakOk (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact h₂
  | cons e rest ih =>
    cases e <;> first
      | exact ⟨h₁.1, ih h₁.2⟩
      | exact ih h₁

theorem ecdhPureLeakOk_of_append {L₁ L₂ : LeakTrace 32} (h : EcdhPureLeakOk (L₁ ++ L₂)) :
    EcdhPureLeakOk L₁ ∧ EcdhPureLeakOk L₂ := by
  induction L₁ with
  | nil => exact ⟨trivial, h⟩
  | cons e rest ih =>
    cases e <;> first
      | exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩
      | exact ih h

/-- O(1)-depth decode certificate for `ecdhImg` at even offset `off` using chunk-aware
`bioSliceHws p256_ecdh_1core off (off + 4)`. -/
theorem ecdhImg_decodeAt_slice {off sz : Nat} {ins : Instr}
    (he : off % 2 = 0) (hlt : off + 4 ≤ 3054)
    (hlen : (bioSliceHws p256_ecdh_1core off (off + 4)).length = 2)
    (h : decodeHwsAt (bioSliceHws p256_ecdh_1core off (off + 4)) 0 = some (sz, ins)) :
    decodeAt ecdhImg off = some (sz, ins) := by
  have h1527 : bioRegionsHwLen p256_ecdh_1core.textRegions = 1527 := by decide
  have hsub : SubImageAt ecdhImg
      (bioHalfwordsToBytes (bioSliceHws p256_ecdh_1core off (off + 4))) 0#32
      (BitVec.ofNat 32 off) :=
    subImageAt_bioImage_of_hwSlice he (by rw [h1527]; decide)
      (by rw [hlen, h1527]; omega)
      (by rw [hlen]; unfold bioSliceHws; rw [show (off + 4 - off) / 2 = 2 by omega])
  have hdec := decodeAt_of_hws (off := 0) (by decide) h
  have hsz4 : (bioHalfwordsToBytes (bioSliceHws p256_ecdh_1core off (off + 4))).size = 4 := by
    rw [size_bioHalfwordsToBytes, hlen]
  have hu16 := hsub.readU16LE_eq (off := 0) (by rw [hsz4]; decide)
  have hu32 := hsub.readU32LE_eq (off := 0) (by rw [hsz4]; decide)
  have hbase : (BitVec.ofNat 32 off).toNat - (0#32 : BitVec 32).toNat + 0 = off := by
    simp [BitVec.toNat_ofNat]; omega
  rw [hbase] at hu16 hu32
  unfold decodeAt at hdec ⊢
  rw [hsz4] at hdec
  rw [ecdhImg_size]
  have h2 : off + 2 ≤ 3054 := by omega
  have h4 : off + 4 ≤ 3054 := hlt
  simp only [show (0 : Nat) + 2 ≤ 4 by decide, show (0 : Nat) + 4 ≤ 4 by decide,
    ↓reduceIte, h2, h4] at hdec ⊢
  rw [ite_eq_left he, hu16, hu32]
  exact hdec

/-- Direct `fe_add` (`0x944#32`) spec on `ecdhImg`, reusing `P256.Subr.FieldKernels.feAdd_spec`. -/
theorem ecdh_feAdd_spec {outPtr aPtr bPtr : BitVec 32} {a b old : Fe8}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (houtAl : isAligned .W32 outPtr = true) (haAl : isAligned .W32 aPtr = true)
    (hbAl : isAligned .W32 bPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = aPtr) (ha2 : d.regs.get .a2 = bPtr)
    (haR : Fe8Readable d.dmem aPtr a) (hbR : Fe8Readable d.dmem bPtr b)
    (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val = feLazyAdd a.val b.val ∧ out.val < 2 ^ 256 ∧
          out.val % p256 = (a.val + b.val) % p256 ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ feAddBodyLeak 0x944#32 aPtr bPtr ++
          [.fetch (0x944#32 + 194#32) 2, .jump] ++
          lazyFoldAddLeak 0x88c#32 outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x944#32 0⟩, tr⟩ :=
  Subr.feAdd_spec (img := ecdhImg) (baseAddr := 0#32) (addBase := 0x944#32) (foldBase := 0x88c#32)
    (delta := -378) (by decide) (by rw [ecdhImg_size]; decide)
    feAddBody_subimage_ecdh_1core lazyFoldAdd_subimage_ecdh_1core
    (by decide) (by decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) houtAl haAl hbAl ha0 ha1 ha2 haR hbR hmem

/-- Direct `fe_sub` (`0xa08#32`) spec on `ecdhImg`, reusing `P256.Subr.FieldKernels.feSub_spec`. -/
theorem ecdh_feSub_spec {outPtr aPtr bPtr : BitVec 32} {a b old : Fe8}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (houtAl : isAligned .W32 outPtr = true) (haAl : isAligned .W32 aPtr = true)
    (hbAl : isAligned .W32 bPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = aPtr) (ha2 : d.regs.get .a2 = bPtr)
    (haR : Fe8Readable d.dmem aPtr a) (hbR : Fe8Readable d.dmem bPtr b)
    (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val = feLazySub a.val b.val ∧ out.val < 2 ^ 256 ∧
          (out.val : Int) % p256 = ((a.val : Int) - b.val) % p256 ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ feSubBodyLeak 0xa08#32 aPtr bPtr ++
          [.fetch (0xa08#32 + 190#32) 2, .jump] ++
          lazyFoldSubLeak 0x8e8#32 outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0xa08#32 0⟩, tr⟩ :=
  Subr.feSub_spec (img := ecdhImg) (baseAddr := 0#32) (subBase := 0xa08#32) (foldBase := 0x8e8#32)
    (delta := -478) (by decide) (by rw [ecdhImg_size]; decide)
    feSubBody_subimage_ecdh_1core lazyFoldSub_subimage_ecdh_1core
    (by decide) (by decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) houtAl haAl hbAl ha0 ha1 ha2 haR hbR hmem

/-- Direct `fe_freeze` (`0xac8#32`) spec on `ecdhImg`, reusing
`P256.Subr.FieldKernels.feFreeze_spec`. -/
theorem ecdh_feFreeze_spec {outPtr xPtr : BitVec 32} {x old : Fe8}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (houtAl : isAligned .W32 outPtr = true) (hxAl : isAligned .W32 xPtr = true)
    (ha0 : d.regs.get .a0 = outPtr) (ha1 : d.regs.get .a1 = xPtr)
    (hxR : Fe8Readable d.dmem xPtr x) (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val = x.val % p256 ∧ out.val < p256 ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ feFreezeBodyLeak 0xac8#32 xPtr ++
          [.fetch (0xac8#32 + 84#32) 4, .jump] ++
          lazyFoldAddLeak 0x88c#32 outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0xac8#32 0⟩, tr⟩ :=
  Subr.feFreeze_spec (img := ecdhImg) (baseAddr := 0#32) (freezeBase := 0xac8#32)
    (foldBase := 0x88c#32) (delta := -656) (by decide) (by rw [ecdhImg_size]; decide)
    feFreezeBody_subimage_ecdh_1core lazyFoldAdd_subimage_ecdh_1core
    (by decide) (by decide) (by rw [ecdhImg_size]; decide)
    (ecdhImg_decodeAt_slice (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) houtAl hxAl ha0 ha1 hxR hmem

/-- Direct `copy_w` (`0xb20#32`) spec on `ecdhImg`, reusing `MemUtilKernels.copyW_spec`. -/
theorem ecdh_copyW_spec {srcPtr dstPtr : BitVec 32} {src dst : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hne : 1 ≤ src.length) (hlt : src.length < 2 ^ 32) (hlen : dst.length = src.length)
    (hsAl : isAligned .W32 srcPtr = true) (hdAl : isAligned .W32 dstPtr = true)
    (ha0 : d.regs.get .a0 = srcPtr) (ha1 : d.regs.get .a1 = dstPtr)
    (ha2 : d.regs.get .a2 = BitVec.ofNat 32 src.length)
    (hmem : d.dmem =⋆ wordsAt srcPtr src ⋆ wordsAt dstPtr dst ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆ wordsAt srcPtr src ⋆ wordsAt dstPtr src ⋆ R) ∧
        st.leak = tr ++ copyWLoopLeak 0xb20#32 srcPtr dstPtr src.length ++
          [.fetch (0xb20#32 + 12#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt 0xb20#32 0⟩, tr⟩ :=
  eventually_byteStepCT_subimage copyW_subimage_ecdh_1core
    (copyW_spec (subrBase := 0xb20#32) (by decide) (by decide)
      hne hlt hlen hsAl hdAl ha0 ha1 ha2 hmem)

/-- Direct `cmov_w` (`0xb30#32`) spec on `ecdhImg`, reusing `MemUtilKernels.cmovW_spec`. -/
theorem ecdh_cmovW_spec {dstPtr srcPtr mask : BitVec 32} {dst src : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hne : 1 ≤ dst.length) (hlt : dst.length < 2 ^ 32) (hlen : src.length = dst.length)
    (hdAl : isAligned .W32 dstPtr = true) (hsAl : isAligned .W32 srcPtr = true)
    (ha0 : d.regs.get .a0 = dstPtr) (ha1 : d.regs.get .a1 = srcPtr)
    (ha2 : d.regs.get .a2 = BitVec.ofNat 32 dst.length) (ht0 : d.regs.get .t0 = mask)
    (hmem : d.dmem =⋆ wordsAt dstPtr dst ⋆ wordsAt srcPtr src ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        st.ms.data.regs.get .t0 = mask ∧
        (st.ms.data.dmem =⋆ wordsAt dstPtr (cmovWords mask dst src) ⋆ wordsAt srcPtr src ⋆ R) ∧
        st.leak = tr ++ cmovWLoopLeak 0xb30#32 dstPtr srcPtr dst.length ++
          [.fetch (0xb30#32 + 22#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt 0xb30#32 0⟩, tr⟩ :=
  eventually_byteStepCT_subimage cmovW_subimage_ecdh_1core
    (cmovW_spec (subrBase := 0xb30#32) (by decide) (by decide)
      hne hlt hlen hdAl hsAl ha0 ha1 ha2 ht0 hmem)

/-- Direct `zero_w` (`0xb48#32`) spec on `ecdhImg`, reusing `MemUtilKernels.zeroW_spec`. -/
theorem ecdh_zeroW_spec {dstPtr : BitVec 32} {dst : List (BitVec 32)}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hne : 1 ≤ dst.length) (hlt : dst.length < 2 ^ 32)
    (hdAl : isAligned .W32 dstPtr = true)
    (ha0 : d.regs.get .a0 = dstPtr) (ha1 : d.regs.get .a1 = BitVec.ofNat 32 dst.length)
    (hmem : d.dmem =⋆ wordsAt dstPtr dst ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (st.ms.data.dmem =⋆ wordsAt dstPtr (List.replicate dst.length 0#32) ⋆ R) ∧
        st.leak = tr ++ zeroWLoopLeak 0xb48#32 dstPtr dst.length ++
          [.fetch (0xb48#32 + 10#32) 2, .jalr ((d.regs.get .ra) &&& ~~~1#32)])
      ⟨⟨d, pcAt 0xb48#32 0⟩, tr⟩ :=
  eventually_byteStepCT_subimage zeroW_subimage_ecdh_1core
    (zeroW_spec (subrBase := 0xb48#32) (by decide) (by decide)
      hne hlt hdAl ha0 ha1 hmem)

/-- Direct `dsMul2x2` (`0x768#32`) spec on `ecdhImg`, reusing `SafeGcdKernel.dsMul2x2_spec`. -/
theorem ecdh_dsMul2x2_spec {sp0 savedRa u1 v1 q1 r1 u2 v2 q2 r2 : BitVec 32}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (hspAl : isAligned .W32 sp0 = true) (hsp : d.regs.get .sp = sp0)
    (hx26 : d.regs.get .x26 = u1) (hx27 : d.regs.get .x27 = v1)
    (ht0 : d.regs.get .t0 = q1) (ht1 : d.regs.get .t1 = r1)
    (ha3 : d.regs.get .a3 = u2) (hs0 : d.regs.get .s0 = v2)
    (ha5 : d.regs.get .a5 = q2) (hs1 : d.regs.get .s1 = r2)
    (hmem : d.dmem =⋆ Eq ((UInt32.ofBitVec savedRa).At sp0) ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec ((savedRa &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.dmem = d.dmem ∧ st.ms.data.regs.get .a0 = d.regs.get .a0 ∧
        st.ms.data.regs.get .sp = sp0 + 16#32 ∧ st.ms.data.regs.get .ra = savedRa ∧
        st.ms.data.regs.get .s0 = u2 * u1 + v2 * q1 ∧
        st.ms.data.regs.get .s1 = u2 * v1 + v2 * r1 ∧
        st.ms.data.regs.get .t0 = q2 * u1 + r2 * q1 ∧
        st.ms.data.regs.get .t1 = q2 * v1 + r2 * r1 ∧
        st.leak = tr ++ aluBlockLeak 0x768#32 0 dsMul2x2Ops ++
          [.fetch (0x768#32 + 44#32) 2, .load sp0 .W32, .fetch (0x768#32 + 46#32) 2,
           .fetch (0x768#32 + 48#32) 2, .jalr (savedRa &&& ~~~1#32)])
      ⟨⟨d, pcAt 0x768#32 0⟩, tr⟩ :=
  eventually_byteStepCT_subimage dsMul2x2_subimage_ecdh_1core
    (dsMul2x2_spec (subrBase := 0x768#32) (by decide) (by decide)
      hspAl hsp hx26 hx27 ht0 ht1 ha3 hs0 ha5 hs1 hmem)

/-- Direct `.Llazy_fold_add_reg` (`0x88c#32`) spec on `ecdhImg`, reusing
`FieldKernels.lazyFoldAdd_spec`. -/
theorem ecdh_lazyFoldAdd_spec {outPtr : BitVec 32} {u old : Fe8} {k : BitVec 32}
    {d : MachineData 32} {R : Mem 32 → Prop} {tr : LeakTrace 32}
    (houtAl : isAligned .W32 outPtr = true) (hk : k.toNat ≤ 4)
    (ha0 : d.regs.get .a0 = outPtr)
    (hs0 : d.regs.get .s0 = u.l0) (hs1 : d.regs.get .s1 = u.l1)
    (hgp : d.regs.get .gp = u.l2) (htp : d.regs.get .tp = u.l3)
    (hx26 : d.regs.get .x26 = u.l4) (hx27 : d.regs.get .x27 = u.l5)
    (ha1 : d.regs.get .a1 = u.l6) (ha2 : d.regs.get .a2 = u.l7)
    (ha5 : d.regs.get .a5 = k)
    (hmem : d.dmem =⋆ fe8At outPtr old ⋆ R) :
    Eventually (byteStepCT Config.rv32imc CtProfile.bao1x ecdhImg 0#32)
      (fun st =>
        st.ms.pc = Int64.ofBitVec (((d.regs.get .ra) &&& ~~~1#32).zeroExtend 64) ∧
        st.ms.data.regs.get .a0 = outPtr ∧
        st.ms.data.regs.get .sp = d.regs.get .sp ∧
        st.ms.data.regs.get .ra = d.regs.get .ra ∧
        (∃ out : Fe8,
          out.val = (u.val + k.toNat * p256Delta) % 2 ^ 256 ∧
          st.ms.data.dmem =⋆ fe8At outPtr out ⋆ R) ∧
        st.leak = tr ++ lazyFoldAddLeak 0x88c#32 outPtr (d.regs.get .ra))
      ⟨⟨d, pcAt 0x88c#32 0⟩, tr⟩ :=
  eventually_byteStepCT_subimage lazyFoldAdd_subimage_ecdh_1core
    (lazyFoldAdd_spec (subrBase := 0x88c#32) (by decide) (by decide)
      houtAl hk ha0 hs0 hs1 hgp htp hx26 hx27 ha1 ha2 ha5 hmem)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh1Bio

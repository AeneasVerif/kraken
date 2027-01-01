/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio.CoreSpec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr.All
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridgeScratch
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Internal 4-Core Image Decode, `.rodata` Certs & `P256.Subr.All` Bridge (`Ecdh4Bio.StepEngine`)

Internal/private machine-code foundation (never publicly imported by `EndToEnd.lean`):
1. Fast O(chunks) halfword & `.rodata` lookup for all 4 linked `p256_ecdh_4core_c{0,1,2,3}` images.
2. Exact `.rodata` word table certificates (`const_r_mod_p`, `const_r2_mod_p`, `const_e0_mont`,
   `const_e0_fin`).
3. `bioCodeMatchesImage_of_subimage` & `coreObsIoExec_of_kraken_ct_subr`: lifts ANY
   `Eventually (byteStepCT Config.rv32imc CtProfile.bao1x subr subrBase)` theorem from
   `P256.Subr.All` directly into `CoreObsIoExec cid` with exact `(pc, memAccess)` traces!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Subr
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. Fast 4-Core Chunked Halfword & `.rodata` Accessors -/

/-- Exact 32-bit IMEM word image of core `cid`. -/
noncomputable def coreImemWords (cid : CoreId) : List (BitVec 32) :=
  imemWordsOfImage (imgOfCore cid)

/-- Exact `.text` byte image (`bioImageBytes`) of core `cid`. -/
noncomputable def coreBytes (cid : CoreId) : ByteArray :=
  bioImageBytes (imgOfCore cid)

/-- Convert a `BioTextRegion` into its list of halfword chunks. -/
def regionToHwChunks : BioTextRegion → List (List (BitVec 16))
  | .exec cs => cs
  | .haltTrap n => [List.replicate n 0x0000#16]
  | .inlinePool ws => [(ws.map word32ToHalfwords).flatten]

/-- O(chunks) indexed halfword lookup on `List (List (BitVec 16))`. -/
def chunksGetHw : List (List (BitVec 16)) → Nat → BitVec 16
  | [], _ => 0#16
  | c :: rest, i =>
    if i < c.length then c.getD i 0#16 else chunksGetHw rest (i - c.length)

/-- Chunked halfword representation of core `cid`'s `.text`. -/
noncomputable def coreHwChunks (cid : CoreId) : List (List (BitVec 16)) :=
  ((imgOfCore cid).textRegions.map regionToHwChunks).flatten

/-- Fast halfword lookup at halfword index `idx` of core `cid`. -/
noncomputable def coreHwAt (cid : CoreId) (idx : Nat) : BitVec 16 :=
  chunksGetHw (coreHwChunks cid) idx

/-- Fast instruction decode at even byte offset `pc` of core `cid`. -/
noncomputable def coreDecodeAt (cid : CoreId) (pc : Nat) : Option DecodedBioInstr :=
  let lo := coreHwAt cid (pc / 2)
  let hi := coreHwAt cid (pc / 2 + 1)
  bioDecode lo (if lo.extractLsb' 0 2 == 3#2 then hi ++ lo else 0#16 ++ lo)

/-- Exact `.rodata` constant tables across `c0`, `c2`, `c3`. -/
def constRModPWords : List (BitVec 32) :=
  [ 0x00000001#32, 0x00000000#32, 0x00000000#32, 0xffffffff#32
  , 0xffffffff#32, 0xffffffff#32, 0xfffffffe#32, 0x00000000#32 ]

def constR2ModPWords : List (BitVec 32) :=
  [ 0x00000003#32, 0x00000000#32, 0xffffffff#32, 0xfffffffb#32
  , 0xfffffffe#32, 0xffffffff#32, 0xfffffffd#32, 0x00000004#32 ]

def constE0MontWords : List (BitVec 32) :=
  [ 0x00000100#32, 0x00000000#32, 0x00000000#32, 0x00000100#32
  , 0xffffff00#32, 0x000000ff#32, 0x00000000#32, 0x00000000#32 ]

def constE0FinWords : List (BitVec 32) :=
  [ 0xffffff00#32, 0x000000ff#32, 0x00000300#32, 0xffffff00#32
  , 0x000000ff#32, 0x00000200#32, 0xfffffe00#32, 0x000001ff#32 ]

theorem core0_rodata_eq :
    p256_ecdh_4core_c0.rodataWords = constRModPWords ++ constR2ModPWords := by decide

theorem core2_rodata_eq :
    p256_ecdh_4core_c2.rodataWords = constE0MontWords ++ constE0FinWords := by decide

theorem core3_rodata_eq :
    p256_ecdh_4core_c3.rodataWords = constRModPWords ++ constR2ModPWords := by decide

theorem evalWords32_constRModP : evalWords32 constRModPWords = p256R % p256 := by decide
theorem evalWords32_constR2ModP : evalWords32 constR2ModPWords = p256R2 := by decide
theorem evalWords32_constE0Mont : evalWords32 constE0MontWords = constE0Mont := by decide
theorem evalWords32_constE0Fin : evalWords32 constE0FinWords = constE0Fin := by decide

/-! ## 2. `LeakTrace` → `BioObsStep` Bridge & Per-Subroutine Memory-Decode Check -/

/-- Byte width of a `Kraken.RISCV.MemWidth`. -/
def memWidthBytes : MemWidth → Nat
  | .W8 => 1
  | .W16 => 2
  | .W32 => 4
  | .W64 => 8

/-- Extract `(isStore, effAddr, bytes)` from a single-step `LeakTrace 32`. -/
def memAccessOfLeakEvents : LeakTrace 32 → Option (Bool × BitVec 32 × Nat)
  | [] => none
  | .load addr mw :: _ => some (false, addr, memWidthBytes mw)
  | .store addr mw :: _ => some (true, addr, memWidthBytes mw)
  | _ :: rest => memAccessOfLeakEvents rest

/-- Convert a `Kraken.RISCV.CT` `LeakTrace 32` (`CtProfile.bao1x`) into `List BioObsStep`. -/
def obsTraceOfLeak : LeakTrace 32 → List BioObsStep
  | [] => []
  | .fetch pc _ :: .load addr mw :: rest =>
    { pc := pc, memAccess := some (false, addr, memWidthBytes mw), status := some .stepped } ::
      obsTraceOfLeak rest
  | .fetch pc _ :: .store addr mw :: rest =>
    { pc := pc, memAccess := some (true, addr, memWidthBytes mw), status := some .stepped } ::
      obsTraceOfLeak rest
  | .fetch pc _ :: rest =>
    { pc := pc, memAccess := none, status := some .stepped } ::
      obsTraceOfLeak rest
  | _ :: rest => obsTraceOfLeak rest

/-- Convert a `Kraken.RISCV.CT` `LeakTrace 32` into `CoreObsIoExec` pure step specs. -/
noncomputable def pureStepsOfLeak (L : LeakTrace 32) : List CoreStepSpec :=
  (obsTraceOfLeak L).map fun o => (o.pc, o.memAccess, .pure)

/-- Expected `(isStore, baseReg5, imm32, byteWidth)` extracted from a `Kraken.RISCV.Operation`. -/
def opMemAccessSpec : Operation → Option (Bool × BitVec 5 × BitVec 32 × Nat)
  | .LB _ ⟨b, .int64 off⟩ | .LBU _ ⟨b, .int64 off⟩ =>
    some (false, b.toBitVec5, off.toBitVec.setWidth 32, 1)
  | .LH _ ⟨b, .int64 off⟩ | .LHU _ ⟨b, .int64 off⟩ =>
    some (false, b.toBitVec5, off.toBitVec.setWidth 32, 2)
  | .LW _ ⟨b, .int64 off⟩ =>
    some (false, b.toBitVec5, off.toBitVec.setWidth 32, 4)
  | .SB _ ⟨b, .int64 off⟩ =>
    some (true, b.toBitVec5, off.toBitVec.setWidth 32, 1)
  | .SH _ ⟨b, .int64 off⟩ =>
    some (true, b.toBitVec5, off.toBitVec.setWidth 32, 2)
  | .SW _ ⟨b, .int64 off⟩ =>
    some (true, b.toBitVec5, off.toBitVec.setWidth 32, 4)
  | _ => none

/-- Check that every load/store operation is an RV32 load/store with a concrete `.int64` offset. -/
def isRv32Int64MemOp : Operation → Bool
  | .LB _ ⟨_, .int64 _⟩ | .LH _ ⟨_, .int64 _⟩ | .LW _ ⟨_, .int64 _⟩
  | .LBU _ ⟨_, .int64 _⟩ | .LHU _ ⟨_, .int64 _⟩
  | .SB _ ⟨_, .int64 _⟩ | .SH _ ⟨_, .int64 _⟩ | .SW _ ⟨_, .int64 _⟩ => true
  | .LB _ _ | .LH _ _ | .LW _ _ | .LBU _ _ | .LHU _ _ | .LWU _ _ | .LD _ _
  | .SB _ _ | .SH _ _ | .SW _ _ | .SD _ _ => false
  | _ => true

theorem decodeMemAccessSpec_of_lo16_non32 {lo16 : BitVec 16} (w₁ w₂ : BitVec 32)
    (h16 : (lo16.extractLsb' 0 2 == 3#2) = false) :
    decodeMemAccessSpec lo16 w₁ = decodeMemAccessSpec lo16 w₂ := by
  unfold decodeMemAccessSpec
  simp [h16]

/-- Check `decodeMemAccessSpec == opMemAccessSpec` at every even byte offset of `subr`. -/
def checkSubrMemDecodeAll (subr : ByteArray) : Bool :=
  (List.range (subr.size / 2)).all fun k =>
    let off := 2 * k
    let lo : BitVec 16 := (byteAt subr (off + 1)).toBitVec ++ (byteAt subr off).toBitVec
    if lo.extractLsb' 0 2 == 3#2 then
      if off + 4 > subr.size then true
      else
        let hi : BitVec 16 := (byteAt subr (off + 3)).toBitVec ++ (byteAt subr (off + 2)).toBitVec
        let w32 := hi ++ lo
        match bioDecode lo w32 with
        | some d =>
          (decodeMemAccessSpec lo w32 == opMemAccessSpec d.instr.op) &&
          isRv32Int64MemOp d.instr.op
        | none => true
    else
      match bioDecode lo (0#16 ++ lo) with
      | some d =>
        (decodeMemAccessSpec lo (0#16 ++ lo) == opMemAccessSpec d.instr.op) &&
        isRv32Int64MemOp d.instr.op
      | none => true

/-- Proposition that every decodable instruction in `subr` satisfies `decodeMemAccessSpec ==
opMemAccessSpec` and `isRv32Int64MemOp`. -/
def SubrMemDecodeOk (subr : ByteArray) : Prop :=
  ∀ (off : Nat) (lo : BitVec 16) (w32 : BitVec 32) (d : DecodedBioInstr),
    off % 2 = 0 → off + 2 ≤ subr.size →
    lo = (byteAt subr (off + 1)).toBitVec ++ (byteAt subr off).toBitVec →
    ((lo.extractLsb' 0 2 == 3#2) = true →
      off + 4 ≤ subr.size ∧
      w32 = ((byteAt subr (off + 3)).toBitVec ++ (byteAt subr (off + 2)).toBitVec) ++ lo) →
    bioDecode lo w32 = some d →
    decodeMemAccessSpec lo w32 = opMemAccessSpec d.instr.op ∧
    isRv32Int64MemOp d.instr.op = true

theorem subrMemDecodeOk_of_check {subr : ByteArray}
    (h : checkSubrMemDecodeAll subr = true) : SubrMemDecodeOk subr := by
  intro off lo w32 d hev hfit hlo hw32 hdec
  have hk : off / 2 < subr.size / 2 := by omega
  have hmem : off / 2 ∈ List.range (subr.size / 2) := List.mem_range.mpr hk
  have hall := List.all_eq_true.mp h (off / 2) hmem
  have hoff : 2 * (off / 2) = off := by omega
  dsimp only at hall
  rw [hoff, ← hlo] at hall
  cases h32 : (lo.extractLsb' 0 2 == 3#2)
  · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hall
    have hdec16 : bioDecode lo (0#16 ++ lo) = some d := by
      have h1 : bioDecode lo w32 = bioDecode lo (0#16 ++ lo) := by
        unfold bioDecode
        simp [h32]
      exact h1.symm.trans hdec
    rw [hdec16] at hall
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    rw [decodeMemAccessSpec_of_lo16_non32 w32 (0#16 ++ lo) h32]
    exact hall
  · obtain ⟨hfit4, hwEq⟩ := hw32 h32
    have hngt : ¬ (off + 4 > subr.size) := by omega
    simp only [h32, ↓reduceIte, hngt, ← hwEq, hdec] at hall
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    exact hall

/-! ## 3. `ImemMatchesImage` + `SubImageAt` → `bioCodeMatchesImage` -/

theorem coreImageWords_len (cid : CoreId) :
    (coreImemWords cid).length = coreImageWords cid := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide +kernel

theorem coreTextHws_len (cid : CoreId) :
    (imgOfCore cid).textHalfwords.length = coreHwLen cid := by
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide +kernel

theorem coreBytes_size (cid : CoreId) :
    (coreBytes cid).size = coreTextBytes cid := by
  unfold coreBytes bioImageBytes
  rw [size_bioHalfwordsToBytes, coreTextHws_len]
  rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide

private theorem bioReadByte_local_eq {cid : CoreId} {sh : BioSharedState} {a : BitVec 32}
    (ha : a.toNat < 0x1000) :
    bioReadByte cid sh a =
      ((sh.imems.get cid).readWord (BitVec.ofNat 10 (a.toNat / 4))).extractLsb'
        (8 * (a.toNat % 4)) 8 := by
  have hlo : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  have htop : ((a &&& ~~~3#32).extractLsb' 28 4 == 0#4) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    have hle : (a &&& ~~~3#32).toNat ≤ a.toNat := Nat.and_le_left
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  have hwIdx : (a &&& ~~~3#32).extractLsb' 2 10 = BitVec.ofNat 10 (a.toNat / 4) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h3 : (~~~3#32 : BitVec 32).getLsbD (2 + i) = true := by
      have : ∀ k : Fin 30, (~~~3#32 : BitVec 32).getLsbD (2 + k.val) = true := by decide
      exact this ⟨i, by omega⟩
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      BitVec.getLsbD_and, BitVec.getLsbD_ofNat, h3, Bool.and_true]
    change a.toNat.testBit (2 + i) = (a.toNat / 2 ^ 2).testBit i
    rw [Nat.testBit_div_two_pow, Nat.add_comm]
  have hword : bioReadWord32 cid sh a =
      (sh.imems.get cid).readWord (BitVec.ofNat 10 (a.toNat / 4)) := by
    unfold bioReadWord32 routeAddr
    simp only [htop, ↓reduceIte, hwIdx]
  unfold bioReadByte
  rw [hword, hlo]
  have hlt4 : a.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  match hm : a.toNat % 4 with
  | 0 | 1 | 2 | 3 => rfl
  | n + 4 => omega

private theorem byteAt_bioHalfwordsToBytes_eq (hws : List (BitVec 16)) (off : Nat)
    (hoff : off < 2 * hws.length) :
    (byteAt (bioHalfwordsToBytes hws) off).toBitVec =
      (hws[off / 2]'(by omega)).extractLsb' (8 * (off % 2)) 8 := by
  have hba_lt : ∀ (b : ByteArray) (x : UInt8) (k : Nat) (hk : k < b.size),
      (b.push x)[k]'(by rw [ByteArray.size_push]; omega) = b[k]'hk := fun b x k hk => by
    change (b.data.push x)[k]'(by simp only [Array.size_push]; exact Nat.lt_succ_of_lt hk) =
      b.data[k]'hk
    exact Array.getElem_push_lt hk
  have hba_eq : ∀ (b : ByteArray) (x : UInt8),
      (b.push x)[b.size]'(by rw [ByteArray.size_push]; omega) = x := fun b x => by
    change (b.data.push x)[b.data.size]'(by simp) = x
    exact Array.getElem_push_eq
  have hpush : ∀ (acc : ByteArray) (xs : List (BitVec 16)) (i : Nat) (hi : i < 2 * xs.length),
      (byteAt (xs.foldl (fun a h =>
        (a.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
          (UInt8.ofBitVec (h.extractLsb' 8 8))) acc) (acc.size + i)).toBitVec =
        (xs[i / 2]'(by omega)).extractLsb' (8 * (i % 2)) 8 := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro i hi; simp at hi
    | cons h rest ih =>
      intro i hi
      simp only [List.foldl_cons]
      let acc1 := acc.push (UInt8.ofBitVec (h.extractLsb' 0 8))
      let acc2 := acc1.push (UInt8.ofBitVec (h.extractLsb' 8 8))
      have hsz1 : acc1.size = acc.size + 1 := ByteArray.size_push ..
      have hsz2 : acc2.size = acc.size + 2 := by rw [ByteArray.size_push, hsz1]
      have hfoldPres : ∀ (b : ByteArray) (ys : List (BitVec 16)) (k : Nat),
          k < b.size →
          byteAt (ys.foldl (fun a h =>
            (a.push (UInt8.ofBitVec (h.extractLsb' 0 8))).push
              (UInt8.ofBitVec (h.extractLsb' 8 8))) b) k = byteAt b k := by
        intro b ys
        induction ys generalizing b with
        | nil => intro _ _; rfl
        | cons y yt ihy =>
          intro k hk
          simp only [List.foldl_cons]
          have hk2 : k < ((b.push (UInt8.ofBitVec (y.extractLsb' 0 8))).push
              (UInt8.ofBitVec (y.extractLsb' 8 8))).size := by
            rw [ByteArray.size_push, ByteArray.size_push]
            omega
          rw [ihy _ k hk2]
          unfold byteAt
          rw [dite_eq_left hk2, dite_eq_left hk]
          have hk1 : k < (b.push (UInt8.ofBitVec (y.extractLsb' 0 8))).size := by
            rw [ByteArray.size_push]
            omega
          rw [hba_lt _ _ k hk1, hba_lt _ _ k hk]
      match i with
      | 0 =>
        rw [Nat.add_zero, hfoldPres acc2 rest acc.size (by omega)]
        unfold byteAt
        rw [dite_eq_left (by omega)]
        have hlt1 : acc.size < acc1.size := by omega
        rw [hba_lt _ _ acc.size hlt1]
        exact congrArg UInt8.toBitVec (hba_eq acc _)
      | 1 =>
        rw [hfoldPres acc2 rest (acc.size + 1) (by omega)]
        unfold byteAt
        rw [dite_eq_left (by omega)]
        have heq1 : acc.size + 1 = acc1.size := hsz1.symm
        change (acc2[acc.size + 1]'(by omega)).toBitVec = h.extractLsb' 8 8
        simp only [heq1]
        exact congrArg UInt8.toBitVec (hba_eq acc1 _)
      | i' + 2 =>
        have hi' : i' < 2 * rest.length := by
          simp at hi
          omega
        have hidx : acc.size + (i' + 2) = acc2.size + i' := by omega
        rw [hidx, ih acc2 i' hi']
        simp only [Nat.add_div_right _ (by decide : 0 < 2), Nat.add_mod_right,
          List.getElem_cons_succ]
  have h0 := hpush ByteArray.empty hws off hoff
  simpa [bioHalfwordsToBytes, ByteArray.size_empty] using h0

private theorem packHalfwords_getElem_extract :
    ∀ (hws : List (BitVec 16)) (off : Nat) (hoff : off < 2 * hws.length),
      ((packHalfwordsToWords32 hws)[off / 4]'(by
        rw [packHalfwordsToWords32_length]
        omega)).extractLsb' (8 * (off % 4)) 8 =
      (hws[off / 2]'(by omega)).extractLsb' (8 * (off % 2)) 8
  | [], off, hoff => by simp at hoff
  | [h0], 0, _ => by
    change (0#16 ++ h0).extractLsb' 0 8 = h0.extractLsb' 0 8
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    grind
  | [h0], 1, _ => by
    change (0#16 ++ h0).extractLsb' 8 8 = h0.extractLsb' 8 8
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    grind
  | [h0], off + 2, hoff => by
    simp at hoff
    omega
  | h0 :: h1 :: tl, 0, _ => by
    change (h1 ++ h0).extractLsb' 0 8 = h0.extractLsb' 0 8
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    grind
  | h0 :: h1 :: tl, 1, _ => by
    change (h1 ++ h0).extractLsb' 8 8 = h0.extractLsb' 8 8
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    grind
  | h0 :: h1 :: tl, 2, _ => by
    change (h1 ++ h0).extractLsb' 16 8 = h1.extractLsb' 0 8
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    grind
  | h0 :: h1 :: tl, 3, _ => by
    change (h1 ++ h0).extractLsb' 24 8 = h1.extractLsb' 8 8
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    grind
  | h0 :: h1 :: tl, off' + 4, hoff => by
    have ho' : off' < 2 * tl.length := by
      simp at hoff
      omega
    have ih := packHalfwords_getElem_extract tl off' ho'
    have hdiv4 : (off' + 4) / 4 = off' / 4 + 1 := by omega
    have hdiv2 : (off' + 4) / 2 = off' / 2 + 2 := by omega
    have hmod4 : (off' + 4) % 4 = off' % 4 := by omega
    have hmod2 : (off' + 4) % 2 = off' % 2 := by omega
    simp only [packHalfwordsToWords32, hdiv4, hdiv2, hmod4, hmod2, List.getElem_cons_succ]
    exact ih

/-- Bridge `ImemMatchesImage` + `SubImageAt` into `bioCodeMatchesImage` for any subroutine in
`p256_ecdh_4core_c{0,1,2,3}`! -/
theorem bioCodeMatchesImage_of_subimage {cid : CoreId} {sh : BioSharedState}
    {subr : ByteArray} {subrBase : BitVec 32}
    (him : ImemMatchesImage (sh.imems.get cid) (imgOfCore cid))
    (hsub : SubImageAt (coreBytes cid) subr 0#32 subrBase) :
    bioCodeMatchesImage cid sh subr subrBase := by
  have hsz := coreBytes_size cid
  have hlt1000 := coreTextBytes_lt_0x1000 cid
  have hhw := coreTextHws_len cid
  have hev := coreTextBytes_even cid
  have hfit0 : subrBase.toNat + subr.size ≤ coreTextBytes cid := by
    have := hsub.2.2.1
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_add, hsz] at this
    exact this
  refine ⟨by omega, fun off hoff => ?_, fun off hoff => ?_⟩
  · have ha : (subrBase + BitVec.ofNat 32 off).toNat < 4096 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    exact Or.inl ha
  · have haddr : (subrBase + BitVec.ofNat 32 off).toNat = subrBase.toNat + off := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hltImg : subrBase.toNat + off < coreTextBytes cid := by omega
    have hltPack : (subrBase.toNat + off) / 4 <
        (packHalfwordsToWords32 (imgOfCore cid).textHalfwords).length := by
      rw [packHalfwordsToWords32_length, hhw]
      unfold coreHwLen
      omega
    have hltImem : (subrBase.toNat + off) / 4 < (imemWordsOfImage (imgOfCore cid)).length := by
      unfold imemWordsOfImage
      rw [List.length_append]
      omega
    rw [bioReadByte_local_eq (by rw [haddr]; omega), haddr, him _ hltImem]
    have hget : (imemWordsOfImage (imgOfCore cid))[(subrBase.toNat + off) / 4]'hltImem =
        (packHalfwordsToWords32 (imgOfCore cid).textHalfwords)[(subrBase.toNat +
          off) / 4]'hltPack :=
      List.getElem_append_left hltPack
    rw [hget]
    rw [packHalfwords_getElem_extract (imgOfCore cid).textHalfwords (subrBase.toNat + off)
      (by rw [hhw]; unfold coreHwLen; omega)]
    rw [← byteAt_bioHalfwordsToBytes_eq (imgOfCore cid).textHalfwords (subrBase.toNat + off)
      (by rw [hhw]; unfold coreHwLen; omega)]
    have hba := hsub.2.2.2 off hoff
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.sub_zero] at hba
    exact congrArg UInt8.toBitVec hba

/-- Bridge `bioOffDmemPreserved` (when `dmem` is inside core `cid`'s stack) to `imemAgreeOutside`.
-/
theorem imemAgreeOutside_of_offDmem {cid : CoreId} {dmem : Mem 32}
    {sh₀ sh₁ : BioSharedState}
    (hdom : ∀ a : BitVec 32, a ∈ dmem → coreStackBase cid ≤ a.toNat ∧ a.toNat < 0x1000)
    (hoff : bioOffDmemPreserved cid dmem sh₀ sh₁) :
    imemAgreeOutside (sh₀.imems.get cid) (sh₁.imems.get cid) (coreStackWord cid) 1024 := by
  intro i hi hout
  have hStackBase := coreStackBase_mod4 cid
  have hlt4 : 4 * i + 3 < 0x1000 := by omega
  apply hoff.2.1 (BitVec.ofNat 10 i)
  intro k hk hmem
  have hbd := hdom _ hmem
  have htoNat : ((0#20 ++ BitVec.ofNat 10 i ++ 0#2) + BitVec.ofNat 32 k).toNat = 4 * i + k := by
    have h1 : (0#20 ++ BitVec.ofNat 10 i ++ 0#2 : BitVec 32).toNat = 4 * i := by
      have hof : (BitVec.ofNat 10 i).toNat = i := by
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt hi
      simp only [BitVec.toNat_append, hof, BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_eq,
        Nat.zero_mul, Nat.zero_or, Nat.or_zero]
      omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [htoNat] at hbd
  unfold coreStackWord at hout
  omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdh4Bio

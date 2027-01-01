/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.ObsTrace
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS.StepKit
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.KrakenBridgeScratch
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine
public import Kraken.RISCV.CTCore

/-!
# Internal Bridge from `Kraken.RISCV.CT` `LeakTrace` to Zero-Kraken `BioObsStep` (`ObsCheck`)

Private/internal proof helper (imported ONLY privately by `OnlineS.Driver`, never exported):
certifies by `decide +kernel` over all 867 executable words of `p256_1core_online_s` that the pure
zero-Kraken decoder `decodeMemAccessSpec` agrees identically with `bioDecode` /
`Operation.leakEvents` (`CtProfile.bao1x`), establishing exact equality between `bioCoreObsTrace`
and `obsTraceOfLeak` on every pure compute step, IO `mv`, and halt trap.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

open Kraken.RISCV
open Kraken.RISCV.CT
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

@[expose] public section

/-- Extract byte width of a `Kraken.RISCV.MemWidth`. -/
def memWidthBytes : MemWidth → Nat
  | .W8 => 1
  | .W16 => 2
  | .W32 => 4
  | .W64 => 8

/-- Extract the memory access `(isStore, effAddr, bytes)` from a single-step `LeakTrace 32`. -/
def memAccessOfLeakEvents : LeakTrace 32 → Option (Bool × BitVec 32 × Nat)
  | [] => none
  | .load addr mw :: _ => some (false, addr, memWidthBytes mw)
  | .store addr mw :: _ => some (true, addr, memWidthBytes mw)
  | _ :: rest => memAccessOfLeakEvents rest

/-- Convert a well-formed `Kraken.RISCV.CT` `LeakTrace 32` (`CtProfile.bao1x`) into the exact
zero-Kraken-TCB `List BioObsStep` (one entry per fetched instruction, recording PC, load/store
effective address & width, and `some .stepped`). -/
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

/-- A `LeakTrace 32` is either empty or begins with a `.fetch` event (satisfied by every trace
assembled from `byteStepDelta`). -/
def StartsWithFetchOrNil (L : LeakTrace 32) : Prop :=
  L = [] ∨ ∃ pc sz rest, L = .fetch pc sz :: rest

theorem obsTraceOfLeak_append_step {Δ L : LeakTrace 32}
    {pc : BitVec 32} {sz : Nat} {tail : LeakTrace 32}
    (hΔ : Δ = .fetch pc sz :: tail)
    (hHead : StartsWithFetchOrNil L)
    (hTail : tail = [] ∨ (∃ a mw, tail = [.load a mw]) ∨ (∃ a mw, tail = [.store a mw]) ∨
      (∃ e, tail = [e] ∧ e.isFetch = false ∧
        (∀ a mw, e ≠ .load a mw) ∧ (∀ a mw, e ≠ .store a mw))) :
    obsTraceOfLeak (Δ ++ L) =
      { pc := pc, memAccess := memAccessOfLeakEvents Δ, status := some .stepped } ::
        obsTraceOfLeak L := by
  rw [hΔ]
  rcases hTail with rfl | ⟨a, mw, rfl⟩ | ⟨a, mw, rfl⟩ | ⟨e, rfl, hnf, hnl, hns⟩
  · rcases hHead with rfl | ⟨p, s, r, rfl⟩ <;> rfl
  · rfl
  · rfl
  · cases e with
    | load a mw => exact absurd rfl (hnl a mw)
    | store a mw => exact absurd rfl (hns a mw)
    | fetch _ _ => cases hnf
    | _ => rfl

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

/-- Static check that `decodeMemAccessSpec` agrees with `bioDecode` / `opMemAccessSpec` and
`isRv32Int64MemOp` on every 16-bit or 32-bit instruction in word `w`. -/
def checkWordMemDecode (w : BitVec 32) : Bool :=
  let lo := w.extractLsb' 0 16
  if lo.extractLsb' 0 2 == 3#2 then
    match bioDecode lo w with
    | some d =>
      (decodeMemAccessSpec lo w == opMemAccessSpec d.instr.op) && isRv32Int64MemOp d.instr.op
    | none => false
  else
    let hi := w.extractLsb' 16 16
    (match bioDecode lo (0#16 ++ lo) with
      | some d =>
        (decodeMemAccessSpec lo (0#16 ++ lo) == opMemAccessSpec d.instr.op) &&
          isRv32Int64MemOp d.instr.op
      | none => false) &&
    (match bioDecode hi (0#16 ++ hi) with
      | some d =>
        (decodeMemAccessSpec hi (0#16 ++ hi) == opMemAccessSpec d.instr.op) &&
          isRv32Int64MemOp d.instr.op
      | none => false)

theorem onlineS_words_memDecode_ok :
    (onlineSImemWords.take 867).all checkWordMemDecode = true := by
  decide +kernel

theorem onlineSWord_memDecode {i : Nat} (hi : i < 867) :
    checkWordMemDecode
      (onlineSImemWords[i]'(by rw [onlineSImemWords_length]; omega)) = true := by
  have hlen := onlineSImemWords_length
  have hmem : (onlineSImemWords.take 867)[i]'(by
      rw [List.length_take, hlen]
      omega) ∈ onlineSImemWords.take 867 :=
    List.getElem_mem ..
  simpa [List.getElem_take] using List.all_eq_true.mp onlineS_words_memDecode_ok _ hmem

theorem decodeMemAccessSpec_of_lo16_non32 {lo16 : BitVec 16} (w₁ w₂ : BitVec 32)
    (h16 : (lo16.extractLsb' 0 2 == 3#2) = false) :
    decodeMemAccessSpec lo16 w₁ = decodeMemAccessSpec lo16 w₂ := by
  unfold decodeMemAccessSpec
  simp [h16]

theorem bioGprVal_eq_kraken {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    (hrel : BioKrakenRelScratch 0 img baseAddr core sh ks)
    {r : Reg} (hr : isRv32eScratchReg r = true) :
    bioGprVal core r.toBitVec5 = ks.data.regs.get r := by
  by_cases h16 : r.toNat < 16
  · have hEq : bioGprVal core r.toBitVec5 = core.regs.get r := by
      cases r <;> first | rfl | exact absurd h16 (by decide)
    exact hEq.trans (hrel.regsEq r h16).symm
  · cases r with
    | x26 => exact hrel.x26Eq.symm
    | x27 => exact hrel.x27Eq.symm
    | _ =>
      first
      | exact absurd (by decide) h16
      | exact absurd hr (by decide)

private theorem op_ctClass_memLoad {op : Operation} {src : MemExpr} {mw : MemWidth}
    (hint : isRv32Int64MemOp op = true) (hcls : op.ctClass = .memLoad src mw) :
    ∃ b off, src = ⟨b, .int64 off⟩ ∧ (opSrcRegs op).1 = some b ∧
      opMemAccessSpec op =
        some (false, b.toBitVec5, off.toBitVec.setWidth 32, memWidthBytes mw) := by
  cases op <;> simp only [Operation.ctClass] at hcls <;> try cases hcls
  all_goals
    rcases src with ⟨b, ce⟩
    cases ce with
    | int64 off =>
      first
      | exact ⟨b, off, rfl, rfl, rfl⟩
      | simp [isRv32Int64MemOp] at hint
    | _ => simp [isRv32Int64MemOp] at hint

private theorem op_ctClass_memStore {op : Operation} {dst : MemExpr} {mw : MemWidth}
    (hint : isRv32Int64MemOp op = true) (hcls : op.ctClass = .memStore dst mw) :
    ∃ b off, dst = ⟨b, .int64 off⟩ ∧ (opSrcRegs op).1 = some b ∧
      opMemAccessSpec op =
        some (true, b.toBitVec5, off.toBitVec.setWidth 32, memWidthBytes mw) := by
  cases op <;> simp only [Operation.ctClass] at hcls <;> try cases hcls
  all_goals
    rcases dst with ⟨b, ce⟩
    cases ce with
    | int64 off =>
      first
      | exact ⟨b, off, rfl, rfl, rfl⟩
      | simp [isRv32Int64MemOp] at hint
    | _ => simp [isRv32Int64MemOp] at hint

private theorem opMemAccessSpec_none_of_nonMem {op : Operation}
    (hnl : ∀ s mw, op.ctClass ≠ .memLoad s mw) (hns : ∀ d mw, op.ctClass ≠ .memStore d mw) :
    opMemAccessSpec op = none := by
  cases op <;> first
    | rfl
    | exact absurd rfl (hnl _ _)
    | exact absurd rfl (hns _ _)

theorem memAccessOfLeakEvents_op_eq {img : ByteArray} {baseAddr : BitVec 32}
    {core : BioCoreState} {sh : BioSharedState} {ks : MachineState 32}
    {d : DecodedBioInstr}
    (hrel : BioKrakenRelScratch 0 img baseAddr core sh ks)
    (hpure : isPureRv32eScratchBioInstr d = true)
    (hdec : decodeMemAccessSpec (bioFetchHalf 0 sh (core.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (core.pc &&& ~~~1#32)) = opMemAccessSpec d.instr.op)
    (hint : isRv32Int64MemOp d.instr.op = true)
    (hfd : fetchDecode Config.rv32imc img baseAddr ks.pc = some (d.size, d.instr)) :
    let Δ := byteStepDelta Config.rv32imc CtProfile.bao1x img baseAddr ks
    bioCoreMemAccess 0 core sh = memAccessOfLeakEvents Δ ∧
    (∃ tail, Δ = .fetch (ks.pc.toBitVec.setWidth 32) d.size :: tail ∧
      (tail = [] ∨ (∃ a mw, tail = [.load a mw]) ∨ (∃ a mw, tail = [.store a mw]) ∨
        (∃ e, tail = [e] ∧ e.isFetch = false ∧
          (∀ a mw, e ≠ .load a mw) ∧ (∀ a mw, e ≠ .store a mw)))) := by
  letI : Kraken.Labels := ⟨fun _ => none⟩
  have hopSc : opUsesOnlyRv32eScratchRegs d.instr.op = true := ((Bool.and_eq_true _ _).mp hpure).2
  have hBaseSc : ∀ b : Reg, (opSrcRegs d.instr.op).1 = some b → isRv32eScratchReg b = true := by
    intro b hb
    unfold opUsesOnlyRv32eScratchRegs at hopSc
    rcases hs : opSrcRegs d.instr.op with ⟨s1, s2⟩
    rw [hs] at hopSc hb
    dsimp only at hopSc hb
    subst hb
    simp only [Bool.and_eq_true] at hopSc
    exact hopSc.1.2
  unfold bioCoreMemAccess
  rw [hrel.notTrapped]
  simp only [Bool.false_eq_true, ↓reduceIte, hdec]
  unfold byteStepDelta
  rw [hfd]
  dsimp only
  cases hcls : d.instr.op.ctClass with
  | memLoad src mw =>
    obtain ⟨b, off, rfl, hsrc, hspec⟩ := op_ctClass_memLoad hint hcls
    have hreg := bioGprVal_eq_kraken hrel (hBaseSc b hsrc)
    simp only [hspec, Operation.leakEvents, hcls, memAccessOfLeakEvents, MemExpr.eval,
      ConstExpr.interp!, hreg]
    exact ⟨trivial, _, rfl, Or.inr (Or.inl ⟨_, _, rfl⟩)⟩
  | memStore dst mw =>
    obtain ⟨b, off, rfl, hsrc, hspec⟩ := op_ctClass_memStore hint hcls
    have hreg := bioGprVal_eq_kraken hrel (hBaseSc b hsrc)
    simp only [hspec, Operation.leakEvents, hcls, memAccessOfLeakEvents, MemExpr.eval,
      ConstExpr.interp!, hreg]
    exact ⟨trivial, _, rfl, Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))⟩
  | _ =>
    have hspec : opMemAccessSpec d.instr.op = none :=
      opMemAccessSpec_none_of_nonMem
        (fun _ _ hc => by
          rw [hcls] at hc
          cases hc)
        (fun _ _ hc => by
          rw [hcls] at hc
          cases hc)
    rw [hspec]
    dsimp only
    unfold Operation.leakEvents
    rw [hcls]
    dsimp only [CtProfile.bao1x, memAccessOfLeakEvents]
    first
    | exact ⟨rfl, _, rfl, Or.inl rfl⟩
    | exact ⟨rfl, _, rfl, Or.inr (Or.inr (Or.inr
        ⟨_, rfl, rfl, (fun _ _ hc => nomatch hc), (fun _ _ hc => nomatch hc)⟩))⟩

theorem bioCoreObsTrace_append_steps (cid : CoreId) (c : BioCoreState)
    (sh : BioSharedState) (es₁ es₂ : List BioCoreEnv) :
    let (c₁, sh₁) := bioCoreSteps cid c sh es₁
    bioCoreObsTrace cid c sh (es₁ ++ es₂) =
      bioCoreObsTrace cid c sh es₁ ++ bioCoreObsTrace cid c₁ sh₁ es₂ := by
  induction es₁ generalizing c sh with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, bioCoreObsTrace, bioCoreSteps]
    rcases stepCore cid c sh e with ⟨c', sh', _⟩
    exact congrArg _ (ih c' sh')

/-- Word indices of all pure RV32IMC + `{x26, x27}` instructions in `p256_1core_online_s`
(all executable words `0..866` except the 8 BIO FIFO/clock IO words). -/
def isPureOnlineSWordIdx (i : Nat) : Bool :=
  i < 867 && i != 828 && i != 830 && i != 832 && i != 834 &&
  i != 839 && i != 853 && i != 861 && i != 865

/-- The exact 8 word indices containing compressed 16-bit instruction pairs in `.text`. -/
def isCompressedOnlineSWordIdx (i : Nat) : Bool :=
  i == 296 || i == 311 || i == 388 || i == 493 || i == 494 || i == 729 || i == 730 || i == 824

/-- Pure arithmetic check that `pc` is a valid pure RV32IMC + `{x26, x27}` instruction fetch
address inside `p256_1core_online_s` (`0-mis32`, never inside a 32-bit instruction). -/
def IsPureOnlineSPc (pc : BitVec 32) : Prop :=
  isPureOnlineSWordIdx (pc.toNat / 4) = true ∧
  (pc.toNat % 4 = 0 ∨ (pc.toNat % 4 = 2 ∧ isCompressedOnlineSWordIdx (pc.toNat / 4) = true))

instance (pc : BitVec 32) : Decidable (IsPureOnlineSPc pc) := by
  unfold IsPureOnlineSPc
  infer_instance

/-- Static per-word `bioRefinableInstr` check. -/
def checkWordRefinable (w : BitVec 32) : Bool :=
  let lo := w.extractLsb' 0 16
  if lo.extractLsb' 0 2 == 3#2 then
    match bioDecode lo w with
    | some d => bioRefinableInstr d
    | none => false
  else
    let hi := w.extractLsb' 16 16
    (match bioDecode lo (0#16 ++ lo) with
      | some d => bioRefinableInstr d
      | none => false) &&
    (match bioDecode hi (0#16 ++ hi) with
      | some d => bioRefinableInstr d
      | none => false)

/-- Static per-word `NoQuantaRdWord` check via `decodeStage1Eval`. -/
noncomputable def checkNoQuantaWord (m : BitVec 32) : Bool :=
  let dec := decodeStage1Eval m
  (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)

noncomputable def checkWordNoQuanta (w : BitVec 32) : Bool :=
  let lo := w.extractLsb' 0 16
  checkNoQuantaWord w &&
  (if lo.extractLsb' 0 2 == 3#2 then true
   else checkNoQuantaWord (0#16 ++ w.extractLsb' 16 16))

/-- Static per-word branch-target alignment & bounds check (`tgt % 4 = 0 ∧ tgt / 4 < 868`). -/
def checkOpBranchSafe (pc : BitVec 32) (op : Operation) : Bool :=
  match op with
  | .BEQ _ _ (.int64 imm) | .BNE _ _ (.int64 imm) | .BLT _ _ (.int64 imm)
  | .BGE _ _ (.int64 imm) | .BLTU _ _ (.int64 imm) | .BGEU _ _ (.int64 imm) =>
    let tgt := (pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    (tgt.toNat % 4 == 0) && (tgt.toNat / 4 < 868)
  | _ => true

def checkWordBranchSafe (i : Nat) (w : BitVec 32) : Bool :=
  let lo := w.extractLsb' 0 16
  let pc := BitVec.ofNat 32 (4 * i)
  if lo.extractLsb' 0 2 == 3#2 then
    match bioDecode lo w with
    | some d => checkOpBranchSafe pc d.instr.op
    | none => false
  else
    let hi := w.extractLsb' 16 16
    (match bioDecode lo (0#16 ++ lo) with
      | some d => checkOpBranchSafe pc d.instr.op
      | none => false) &&
    (match bioDecode hi (0#16 ++ hi) with
      | some d => checkOpBranchSafe (pc + 2#32) d.instr.op
      | none => false)

/-- Check that word `i` satisfies purity (when pure), compressed-pair shape (when compressed),
refinability, and branch-target safety. -/
def checkOnlineSWordMeta (i : Nat) (w : BitVec 32) : Bool :=
  let lo := w.extractLsb' 0 16
  let hi := w.extractLsb' 16 16
  (!isPureOnlineSWordIdx i || checkWordPure32 w) &&
  (!isCompressedOnlineSWordIdx i ||
    (!(lo.extractLsb' 0 2 == 3#2) && !(hi.extractLsb' 0 2 == 3#2))) &&
  ((lo.extractLsb' 0 2 == 3#2) || isCompressedOnlineSWordIdx i) &&
  checkWordRefinable w &&
  checkWordBranchSafe i w

theorem onlineS_words_meta_ok :
    (List.zipWith checkOnlineSWordMeta (List.range 867) (onlineSImemWords.take 867)).all id =
      true := by
  decide +kernel

theorem onlineS_words_noQuanta_ok :
    (onlineSImemWords.take 869).all checkWordNoQuanta = true := by
  decide +kernel

theorem onlineS_word867_eq :
    onlineSImemWords[867]'(by rw [onlineSImemWords_length]; omega) = 0#32 := by
  decide +kernel

theorem onlineSWord_meta {i : Nat} (hi : i < 867) :
    checkOnlineSWordMeta i
      (onlineSImemWords[i]'(by rw [onlineSImemWords_length]; omega)) = true := by
  have hlen := onlineSImemWords_length
  have hmem : (List.zipWith checkOnlineSWordMeta (List.range 867)
      (onlineSImemWords.take 867))[i]'(by simp [List.length_zipWith, hlen]; omega) ∈
      List.zipWith checkOnlineSWordMeta (List.range 867) (onlineSImemWords.take 867) :=
    List.getElem_mem ..
  simpa [List.getElem_zipWith, List.getElem_range, List.getElem_take] using
    List.all_eq_true.mp onlineS_words_meta_ok _ hmem

theorem onlineSWord_noQuanta {i : Nat} (hi : i < 869) :
    checkWordNoQuanta (onlineSImemWords[i]'(by rw [onlineSImemWords_length]; omega)) = true := by
  have hlen := onlineSImemWords_length
  have hmem : (onlineSImemWords.take 869)[i]'(by rw [List.length_take, hlen]; omega) ∈
      onlineSImemWords.take 869 :=
    List.getElem_mem ..
  simpa [List.getElem_take] using List.all_eq_true.mp onlineS_words_noQuanta_ok _ hmem

/-- Every `.fetch` in `L` is a valid pure instruction PC and every `.store` targets the 304 B
stack `[0x0ed0, 0x1000)`. -/
def LeakSafe (L : LeakTrace 32) : Prop :=
  (∀ pc sz, .fetch pc sz ∈ L → IsPureOnlineSPc pc) ∧
  (∀ addr mw, .store addr mw ∈ L → 0x0ed0 ≤ addr.toNat ∧ addr.toNat < 0x1000)

theorem leakSafe_nil : LeakSafe [] :=
  ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩

theorem leakSafe_append {a b : LeakTrace 32} (ha : LeakSafe a) (hb : LeakSafe b) :
    LeakSafe (a ++ b) :=
  ⟨fun pc sz hm => (List.mem_append.mp hm).elim (ha.1 pc sz) (hb.1 pc sz),
   fun addr mw hm => (List.mem_append.mp hm).elim (ha.2 addr mw) (hb.2 addr mw)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

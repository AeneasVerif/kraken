/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.StepKitCore
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Reflective `BioIsa.stepCore` Stepping & Block-Execution Kit (`P256.XyzzEcdsa1Bio.StepKit`)

Bridges `StepKitCore.xyzzStepCoreClean_sound` directly to `XyzzStepExec` and `XyzzRun` for the
linked 2,668-byte `.text` + 1,136-byte `.rodata` binary `p256_1core_xyzz_ecdsa`:
1. Exact halfword/word fetch lemmas (`bioFetchHalf_eq_cycleImg`, `bioFetchWord32_eq_cycleImg`)
   and `ImgMatchesStep` from `XyzzImemLoaded`.
2. Fast `noQuantaAtPc` silicon-E2 (`NoQuantaRdAt`) checker via `decodeStage1Eval`.
3. Single-step reflective theorems `xyzzRun_step1` (non-`jalr`) and `xyzzRun_jalr` (`ret`),
   CPS combinator `xyzzRun_cons`, lockstep O(N) straight-line block stepper `xyzzRun_block`,
   and `xyzzStep_halt` for the final `.hword 0x0000` halt trap at `pc = 0x07b2`.
4. Compact 32-bit carry/borrow/multiply and fast-memory helpers for subroutine verification.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. `xyzzCycleImg` Halfword Stream & Exact `BioIsa` Fetch Agreement -/

/-- Exact 1,336-halfword stream of `xyzzCycleImg` (`.text` `0..2666` + `const_P[0]` at `0x0a6c`).
-/
noncomputable def xyzzCycleHws : List (BitVec 16) :=
  xyzzCycleImg.textHalfwords

/-- Exact 668-word prefix of `xyzzImemWords` (all 667 `.text` words + `const_P[0]`). -/
noncomputable def xyzzCycleWords : List (BitVec 32) :=
  xyzzImemWords.take 668

theorem xyzzCycleHws_eq_pack :
    xyzzCycleHws = (xyzzCycleWords.map word32ToHalfwords).flatten := by
  decide +kernel

theorem xyzzCycleWords_length : xyzzCycleWords.length = 668 := by
  simp [xyzzCycleWords, xyzzImemWords_length]

theorem xyzzCycleHws_length : xyzzCycleHws.length = 1336 := by
  rw [xyzzCycleHws_eq_pack]
  decide +kernel

private theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem flatten_word32ToHalfwords_length (ws : List (BitVec 32)) :
    (ws.map word32ToHalfwords).flatten.length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      word32ToHalfwords, List.length_nil] at ih ⊢
    omega

private theorem flatten_word32ToHalfwords_getElem (ws : List (BitVec 32)) (i : Nat)
    (hi : i < 2 * ws.length) :
    ((ws.map word32ToHalfwords).flatten)[i]'(by rw [flatten_word32ToHalfwords_length]; exact hi) =
      if i % 2 = 0 then (ws[i / 2]'(by omega)).extractLsb' 0 16
      else (ws[i / 2]'(by omega)).extractLsb' 16 16 := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w rest ih =>
    simp only [List.map_cons, List.flatten_cons, word32ToHalfwords, List.cons_append,
      List.nil_append]
    match i with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      simp only [List.getElem_cons_succ, List.length_cons] at hi ⊢
      have hj := ih j (by omega)
      have hdiv : (j + 2) / 2 = j / 2 + 1 := by omega
      have hmod : (j + 2) % 2 = j % 2 := by omega
      simpa [hdiv, hmod] using hj

private theorem bioReadWord32_imem_word {sh : BioSharedState}
    (him : XyzzImemLoaded (sh.imems.get 0)) {wIdx : Nat} (hw : wIdx < 668) :
    bioReadWord32 0 sh (BitVec.ofNat 32 (4 * wIdx)) =
      xyzzCycleWords[wIdx]'(by rw [xyzzCycleWords_length]; exact hw) := by
  have htop : ((BitVec.ofNat 32 (4 * wIdx) &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
  have hidx : (BitVec.ofNat 32 (4 * wIdx) &&& ~~~3#32).extractLsb' 2 10 = BitVec.ofNat 10 wIdx := by
    wnf_omega
  unfold bioReadWord32 routeAddr
  dsimp only
  rw [htop, hidx]
  simp only [beq_self_eq_true, ↓reduceIte]
  have hi : wIdx < xyzzImemWords.length := by
    rw [xyzzImemWords_length]
    omega
  have hread := him wIdx hi
  dsimp only [xyzzImemWords] at hi
  rw [hread]
  simp only [xyzzCycleWords, List.getElem_take, xyzzImemWords]

private theorem bioReadWord32_imem_even {sh : BioSharedState}
    (him : XyzzImemLoaded (sh.imems.get 0)) {pc : Nat} (hpc : pc < 2672) :
    bioReadWord32 0 sh (BitVec.ofNat 32 pc) =
      xyzzCycleWords[pc / 4]'(by rw [xyzzCycleWords_length]; omega) := by
  have hmask : BitVec.ofNat 32 pc &&& ~~~3#32 = BitVec.ofNat 32 (4 * (pc / 4)) &&& ~~~3#32 := by
    wnf_omega
  have hEq : bioReadWord32 0 sh (BitVec.ofNat 32 pc) =
      bioReadWord32 0 sh (BitVec.ofNat 32 (4 * (pc / 4))) := by
    unfold bioReadWord32 routeAddr
    rw [hmask]
  rw [hEq]
  exact bioReadWord32_imem_word him (by omega)

theorem bioFetchHalf_eq_cycleImg {sh : BioSharedState}
    (him : XyzzImemLoaded (sh.imems.get 0)) {pc : Nat} (hev : pc % 2 = 0) (hpc : pc < 2672) :
    bioFetchHalf 0 sh (BitVec.ofNat 32 pc) = fetchHalfAtImg xyzzCycleImg (BitVec.ofNat 32 pc) := by
  have hidx : (BitVec.ofNat 32 pc).toNat / 2 = pc / 2 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbit1 : (BitVec.ofNat 32 pc).getLsbD 1 = decide ((pc / 2) % 2 ≠ 0) := by
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pc < 2 ^ 32),
      Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hcases : (pc / 2) % 2 = 0 ∨ (pc / 2) % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]
  unfold bioFetchHalf bioReadHalf fetchHalfAtImg
  rw [bioReadWord32_imem_even him hpc, hbit1, hidx]
  change (if decide ((pc / 2) % 2 ≠ 0) = true then _ else _) = xyzzCycleHws.getD (pc / 2) 0#16
  rw [list_getD_eq_getElem xyzzCycleHws 0#16 (by rw [xyzzCycleHws_length]; omega)]
  have hfl := flatten_word32ToHalfwords_getElem xyzzCycleWords (pc / 2)
    (by rw [xyzzCycleWords_length]; omega)
  have hget : xyzzCycleHws[pc / 2]'(by rw [xyzzCycleHws_length]; omega) =
      ((xyzzCycleWords.map word32ToHalfwords).flatten)[pc / 2]'(by
        rw [flatten_word32ToHalfwords_length, xyzzCycleWords_length]; omega) := by
    simp only [xyzzCycleHws_eq_pack]
  rw [hget, hfl]
  have hdiv : pc / 2 / 2 = pc / 4 := by omega
  by_cases hm : (pc / 2) % 2 = 0 <;> simp [hm, hdiv]

theorem bioFetchWord32_eq_cycleImg {sh : BioSharedState}
    (him : XyzzImemLoaded (sh.imems.get 0)) {pc : Nat} (hev : pc % 2 = 0) (hpc : pc < 2670) :
    bioFetchWord32 0 sh (BitVec.ofNat 32 pc) =
      fetchWord32AtImg xyzzCycleImg (BitVec.ofNat 32 pc) := by
  have h2 : BitVec.ofNat 32 pc + 2#32 = BitVec.ofNat 32 (pc + 2) := by
    rw [← BitVec.ofNat_add]
  unfold bioFetchWord32 fetchWord32AtImg
  have h0 : bioReadHalf 0 sh (BitVec.ofNat 32 pc) =
      fetchHalfAtImg xyzzCycleImg (BitVec.ofNat 32 pc) :=
    bioFetchHalf_eq_cycleImg him hev (by omega)
  have h1 : bioReadHalf 0 sh (BitVec.ofNat 32 pc + 2#32) =
      fetchHalfAtImg xyzzCycleImg (BitVec.ofNat 32 pc + 2#32) := by
    rw [h2]; exact bioFetchHalf_eq_cycleImg him (by omega) (by omega)
  rw [h0, h1]

theorem imgMatchesStep_xyzz {sh : BioSharedState}
    (him : XyzzImemLoaded (sh.imems.get 0)) {pc : Nat} {nextPc : BitVec 32}
    (hev : pc % 2 = 0) (hpc : pc < 2668)
    (hnEv : nextPc.getLsbD 0 = false) (hnLt : nextPc.toNat < 2670) :
    ImgMatchesStep 0 xyzzCycleImg sh (BitVec.ofNat 32 pc) nextPc := by
  unfold ImgMatchesStep
  have hszLe : (classifyRv32imcAtImg xyzzCycleImg (BitVec.ofNat 32 pc)).1 = 2 ∨
      (classifyRv32imcAtImg xyzzCycleImg (BitVec.ofNat 32 pc)).1 = 4 := by
    unfold classifyRv32imcAtImg classifyRv32imcWords
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hnextEq : nextPc = BitVec.ofNat 32 nextPc.toNat := by simp
  have hnextEv : nextPc.toNat % 2 = 0 := by
    have h0 := hnEv
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at h0
    omega
  refine ⟨bioFetchHalf_eq_cycleImg him hev (by omega),
    bioFetchWord32_eq_cycleImg him hev (by omega), ?_, ?_⟩
  · rcases hszLe with h2 | h4
    · rw [h2, ← BitVec.ofNat_add]
      exact bioFetchHalf_eq_cycleImg him (by omega) (by omega)
    · rw [h4, ← BitVec.ofNat_add]
      exact bioFetchHalf_eq_cycleImg him (by omega) (by omega)
  · rw [hnextEq]
    exact bioFetchHalf_eq_cycleImg him hnextEv (by omega)

/-! ## 2. Silicon-E2 `NoQuantaRdAt` Static Checker (`noQuantaAtPc`) -/

noncomputable def noQuantaRdWordB (w : BitVec 32) : Bool :=
  let dec := decodeStage1Eval w
  (dec.decoded_rs1 != 20#5) && (dec.decoded_rs2 != 20#5)

/-- Static silicon-E2 `NoQuantaRdAt` check at even byte offset `pc ≤ 2668` in `xyzzCycleImg`. -/
noncomputable def noQuantaAtPc (pc : Nat) : Bool :=
  let lo16 := fetchHalfAtImg xyzzCycleImg (BitVec.ofNat 32 pc)
  let full32 := fetchWord32AtImg xyzzCycleImg (BitVec.ofNat 32 pc)
  let latched :=
    if (BitVec.ofNat 32 pc).getLsbD 1 && (lo16.extractLsb' 0 2 != 3#2) then
      (0#16 ++ lo16).cast (by decide)
    else
      full32
  noQuantaRdWordB latched

private theorem noQuantaRdWord_of_bool {w : BitVec 32} (h : noQuantaRdWordB w = true) :
    NoQuantaRdWord w := by
  unfold noQuantaRdWordB at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  unfold NoQuantaRdWord
  rw [picoDecodeAll_eq_direct]
  exact h

theorem noQuantaRdAt_of_bool {sh : BioSharedState}
    (him : XyzzImemLoaded (sh.imems.get 0)) {pc : Nat} (hev : pc % 2 = 0) (hpc : pc ≤ 2668)
    (h : noQuantaAtPc pc = true) :
    NoQuantaRdAt 0 sh (BitVec.ofNat 32 pc) := by
  unfold NoQuantaRdAt picoLatchedWord
  rw [bioFetchHalf_eq_cycleImg him hev (by omega), bioFetchWord32_eq_cycleImg him hev (by omega)]
  exact noQuantaRdWord_of_bool h

/-! ## 3. Single-Step Static Checker & Master `xyzzRun_step1` / `xyzzRun_jalr` -/

/-- Decidable check for `NoGpioAccess` on a decoded instruction `d`. -/
noncomputable def checkNoGpioDec (d : DecodedBioInstr) : Bool :=
  decide (d.raddr1 ≠ .x21 ∧ d.raddr2 ≠ .x21) &&
  match d.rd with
  | none => true
  | some rd => decide (rd ≠ .x21 ∧ rd ≠ .x22 ∧ rd ≠ .x23 ∧ rd ≠ .x24 ∧ rd ≠ .x25)

/-- Decidable check that any jump/branch target in `fop` is strictly in-image (`< 2668`) and
satisfies `noQuantaAtPc`. -/
noncomputable def checkFopTarget (pc : Nat) (fop : XyzzFastOp) : Bool :=
  match fop with
  | .jal _ off | .beq _ _ off | .bne _ _ off | .blt _ _ off | .bge _ _ off =>
    let tgt := (BitVec.ofNat 32 pc + off) &&& ~~~1#32
    decide (tgt.toNat < 2668) && noQuantaAtPc tgt.toNat
  | _ => true

/-- Decidable check that any jump/branch target is strictly in-image (`< 2668`, even),
satisfies `noQuantaAtPc tgt`, and (for branches) is distinct from sequential `pc + d.size`
and satisfies the E2 unaligned-target guard on `nextWord[31:16]`. -/
noncomputable def checkControlTarget (pc : Nat) (d : DecodedBioInstr) : Bool :=
  match d.instr.op with
  | .JAL _ (.int64 imm) =>
    let tgt := (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    decide (tgt.toNat < 2668) && noQuantaAtPc tgt.toNat
  | .BEQ _ _ (.int64 imm) | .BNE _ _ (.int64 imm)
  | .BLT _ _ (.int64 imm) | .BGE _ _ (.int64 imm)
  | .BLTU _ _ (.int64 imm) | .BGEU _ _ (.int64 imm) =>
    let tgt := (BitVec.ofNat 32 pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    let nxt := BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size
    let nextW := xyzzCycleWords.getD ((pc + d.size) / 4) 0#32
    decide (tgt ≠ nxt ∧ tgt.toNat < 2668) &&
    noQuantaAtPc tgt.toNat &&
    (!tgt.getLsbD 1 || noQuantaRdWordB (0#16 ++ nextW.extractLsb' 16 16))
  | _ => true

/-- Decidable check that `decodeMemAccessSpec` agrees with `fop` (`lw`/`sw`/none), plus
`d.raddr1 = r1.toReg` for stores. -/
noncomputable def checkMemObsMatch (lo16 : BitVec 16) (full32 : BitVec 32) (d : DecodedBioInstr)
    (fop : XyzzFastOp) : Bool :=
  match fop with
  | .lw _ r1 off =>
    decide (decodeMemAccessSpec lo16 full32 = some (false, BitVec.ofNat 5 r1.toReg.toNat, off, 4))
  | .sw _ r1 off =>
    decide (decodeMemAccessSpec lo16 full32 = some (true, BitVec.ofNat 5 r1.toReg.toNat, off, 4)) &&
    decide (d.raddr1 = r1.toReg)
  | _ => decide (decodeMemAccessSpec lo16 full32 = none)

/-- Decidable single-instruction verification predicate on raw `(lo16, full32)` at `pc`. -/
noncomputable def checkXyzzDecoded (pc sz : Nat) (lo16 : BitVec 16) (full32 : BitVec 32)
    (fop : XyzzFastOp) : Bool :=
  decide (pc % 2 = 0 ∧ pc < 2668 ∧ pc + sz ≤ 2668 ∧ (sz = 2 ∨ sz = 4)) &&
  noQuantaAtPc (pc + sz) &&
  checkFopTarget pc fop &&
  match bioDecode lo16 full32 with
  | none => false
  | some d =>
    decide (d.size = sz ∧ opToXyzzFastOp d.instr.op = some fop ∧
      bioQuantaRd d = false ∧ bioFifoRdMask d = archFifoRdMask d.instr.op ∧
      bioEventRd d = archEventRd d.instr.op ∧ d.rd = opArchRd d.instr.op) &&
    bioWellFormedInstr d &&
    bioRefinableInstr d &&
    checkNoGpioDec d &&
    checkControlTarget pc d &&
    checkMemObsMatch lo16 full32 d fop

/-- Single-instruction check at byte offset `pc` of `xyzzCycleImg`. -/
noncomputable def checkXyzzStep (pc sz : Nat) (fop : XyzzFastOp) : Bool :=
  checkXyzzDecoded pc sz
    (fetchHalfAtImg xyzzCycleImg (BitVec.ofNat 32 pc))
    (fetchWord32AtImg xyzzCycleImg (BitVec.ofNat 32 pc)) fop

private theorem bioGprVal_sreg {c : BioCoreState} {sh : BioSharedState} {fs : XyzzFastState}
    (hrel : XyzzFastRel c sh fs) (sr : SReg) :
    bioGprVal c (BitVec.ofNat 5 sr.toReg.toNat) = fs.getR sr := by
  cases sr <;> simp [bioGprVal, SReg.toReg, Reg.toNat, XyzzFastState.getR, BioRegs.get,
    hrel.regsEq, hrel.x26Eq, hrel.x27Eq]

private theorem memAccess_of_check {c : BioCoreState} {sh : BioSharedState} {fs : XyzzFastState}
    {pc : Nat} {d : DecodedBioInstr} {fop : XyzzFastOp} {lo16 : BitVec 16} {full32 : BitVec 32}
    (hrel : XyzzFastRel c sh fs)
    (hlo : bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = lo16)
    (hfull : bioFetchWord32 0 sh (c.pc &&& ~~~1#32) = full32)
    (hm : checkMemObsMatch lo16 full32 d fop = true) :
    classifyXyzzMemAccess (bioCoreMemAccess 0 c sh) =
      (fastOpObs (BitVec.ofNat 32 pc) fop fs).memClass := by
  unfold bioCoreMemAccess
  rw [hrel.notTrapped]
  simp only [Bool.false_eq_true, ↓reduceIte, hlo, hfull]
  cases fop with
  | lw rd r1 off =>
    simp only [checkMemObsMatch, decide_eq_true_eq] at hm
    rw [hm]
    dsimp only
    rw [bioGprVal_sreg hrel r1]
    rfl
  | sw r2 r1 off =>
    simp only [checkMemObsMatch, Bool.and_eq_true, decide_eq_true_eq] at hm
    rw [hm.1]
    dsimp only
    rw [bioGprVal_sreg hrel r1]
    rfl
  | add | sub | and_ | or_ | xor_ | sltu | srl | mul | mulh | mulhsu | mulhu
  | addi | andi | xori | sltiu | slli | srli | srai | lui
  | jal | jalr | beq | bne | blt | bge | fifoPop | fifoPush | addFifoPop | readClk =>
    simp only [checkMemObsMatch, decide_eq_true_eq] at hm
    rw [hm]
    rfl

private theorem bv32_mask_of_even (x : BitVec 32) (h : x.getLsbD 0 = false) :
    x &&& ~~~1#32 = x := by wnf_omega

private theorem checkControlTarget_branch {pc : Nat} {d : DecodedBioInstr}
    {k : PicoBranchKind} {a b : Reg} {i : Int64}
    (hop : d.instr.op = k.toOp a b i) (hctl : checkControlTarget pc d = true) :
    let tgt := (BitVec.ofNat 32 pc + i.toBitVec.setWidth 32) &&& ~~~1#32
    let nxt := BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size
    let nextW := xyzzCycleWords.getD ((pc + d.size) / 4) 0#32
    tgt ≠ nxt ∧ tgt.toNat < 2668 ∧ noQuantaAtPc tgt.toNat = true ∧
    (tgt.getLsbD 1 = true → noQuantaRdWordB (0#16 ++ nextW.extractLsb' 16 16) = true) := by
  have h1 :
      let tgt := (BitVec.ofNat 32 pc + i.toBitVec.setWidth 32) &&& ~~~1#32
      let nxt := BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size
      let nextW := xyzzCycleWords.getD ((pc + d.size) / 4) 0#32
      ((decide (tgt ≠ nxt ∧ tgt.toNat < 2668) && noQuantaAtPc tgt.toNat) &&
        (!tgt.getLsbD 1 || noQuantaRdWordB (0#16 ++ nextW.extractLsb' 16 16))) = true := by
    cases k <;> simpa [checkControlTarget, PicoBranchKind.toOp, hop] using hctl
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h1
  refine ⟨h1.1.1.1, h1.1.1.2, h1.1.2, fun ht => ?_⟩
  rcases h1.2 with hfalse | hok
  · rw [ht] at hfalse; cases hfalse
  · exact hok

/-- Additional silicon-E2 guard required only for `jalr` (`ret`). -/
def jalrTargetNoQ (fop : XyzzFastOp) (fs : XyzzFastState) : Prop :=
  match fop with
  | .jalr _ r1 off => noQuantaAtPc ((fs.getR r1 + off) &&& ~~~1#32).toNat = true
  | _ => True

private theorem nextPc_safe_of_fop {pc sz : Nat} {fop : XyzzFastOp} {clk : BitVec 30}
    {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hbd : pc % 2 = 0 ∧ pc < 2668 ∧ pc + sz ≤ 2668)
    (hsz24 : sz = 2 ∨ sz = 4)
    (hnoqNext : noQuantaAtPc (pc + sz) = true)
    (hfctl : checkFopTarget pc fop = true)
    (hrdy : fastOpReady fop fs)
    (hjalrNoQ : jalrTargetNoQ fop fs) :
    (execXyzzOp clk fop sz fs).pc.toNat ≤ 2668 ∧
    noQuantaAtPc (execXyzzOp clk fop sz fs).pc.toNat = true := by
  have hnextEq : ((BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32).toNat = pc + sz := by
    rw [← BitVec.ofNat_add]
    have hev : (pc + sz) % 2 = 0 := by rcases hsz24 with rfl | rfl <;> omega
    have hlt : pc + sz < 2 ^ 32 := by omega
    have hevB : (BitVec.ofNat 32 (pc + sz)).getLsbD 0 = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.testBit_zero,
        hev, Nat.zero_ne_one, decide_false]
    rw [bv32_mask_of_even _ hevB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  cases fop with
  | jalr rd r1 off =>
    have h := hrdy; dsimp only [fastOpReady] at h; dsimp only [execXyzzOp]
    exact ⟨by omega, hjalrNoQ⟩
  | jal rd off =>
    simp only [checkFopTarget, Bool.and_eq_true, decide_eq_true_eq] at hfctl
    dsimp only [execXyzzOp]; rw [hpc]; exact ⟨by omega, hfctl.2⟩
  | beq r1 r2 off | bne r1 r2 off | blt r1 r2 off | bge r1 r2 off =>
    simp only [checkFopTarget, Bool.and_eq_true, decide_eq_true_eq] at hfctl
    dsimp only [execXyzzOp]; rw [hpc]; split
    · exact ⟨by omega, hfctl.2⟩
    · rw [hnextEq]; exact ⟨by omega, hnoqNext⟩
  | add | sub | and_ | or_ | xor_ | sltu | srl | mul | mulh | mulhsu | mulhu
  | addi | andi | xori | sltiu | slli | srli | srai | lui
  | lw | sw | fifoPop | fifoPush | addFifoPop | readClk =>
    dsimp only [execXyzzOp]; rw [hpc, hnextEq]; exact ⟨by omega, hnoqNext⟩

private theorem bioReadWord32_writeWord32_disjoint (sh : BioSharedState)
    (a p : BitVec 32) (v : BitVec 32)
    (haLo : 0x0edc ≤ a.toNat) (haHi : a.toNat < 0x1000) (hp : p.toNat < 0x0edc) :
    bioReadWord32 0 (bioWriteWord32 0 sh a v) p = bioReadWord32 0 sh p := by
  have hne : a.extractLsb' 2 10 ≠ p.extractLsb' 2 10 := by
    intro h
    have hn := congrArg BitVec.toNat h
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at hn
    omega
  unfold bioReadWord32 bioWriteWord32 bioWriteMasked
  rw [routeAddr_localRam_of_lt_0x1000 _ _ haHi,
    routeAddr_localRam_of_lt_0x1000 _ _ (by omega : p.toNat < 0x1000)]
  dsimp only [WordMem.writeMasked]
  rw [Vec4.get_set_same, show (15#4 == 0#4) = false from rfl]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact WordMem.readWord_writeWord_ne (sh.imems.get 0) hne _

private theorem sreg_lt16_toReg (sr : SReg) (h26 : sr ≠ .x26) (h27 : sr ≠ .x27) :
    sr.toReg.toNat < 16 := by
  cases sr <;> first | exact absurd rfl h26 | exact absurd rfl h27 | decide

private theorem buildKrakenEvalRegs_get_raddr1 {c : BioCoreState} {sh : BioSharedState}
    {fs : XyzzFastState} {env : BioCoreEnv} {d : DecodedBioInstr} {sr : SReg}
    (hrel : XyzzFastRel c sh fs) (hr1 : d.raddr1 = sr.toReg) :
    (buildKrakenEvalRegs 0 c sh env d).get sr.toReg = fs.getR sr := by
  unfold buildKrakenEvalRegs
  rw [hr1]
  have hlt16 : ∀ (rf : RegFile 32) (r s : Reg) (v : BitVec 32),
      16 ≤ r.toNat → s.toNat < 16 → (rf.set r v).get s = rf.get s := fun rf r s v hr hs =>
    RegFile.get_set_of_ne rf (fun | rfl => by omega) v
  by_cases h26 : sr = .x26
  · subst h26
    dsimp only [SReg.toReg, XyzzFastState.getR]
    have hge : Reg.x26.toNat ≥ 16 := by decide
    simp only [hge, ↓reduceIte]
    by_cases h2 : d.raddr2 = .x26
    · rw [h2]; simp only [hge, ↓reduceIte, RegFile.get_set_same (r := .x26) _ (by decide)]
      exact hrel.x26Eq
    · split
      · rw [RegFile.get_set_of_ne _ h2, RegFile.get_set_same (r := .x26) _ (by decide)]
        exact hrel.x26Eq
      · rw [RegFile.get_set_same (r := .x26) _ (by decide)]; exact hrel.x26Eq
  · by_cases h27 : sr = .x27
    · subst h27
      dsimp only [SReg.toReg, XyzzFastState.getR]
      have hge : Reg.x27.toNat ≥ 16 := by decide
      simp only [hge, ↓reduceIte]
      by_cases h2 : d.raddr2 = .x27
      · rw [h2]; simp only [hge, ↓reduceIte, RegFile.get_set_same (r := .x27) _ (by decide)]
        exact hrel.x27Eq
      · split
        · rw [RegFile.get_set_of_ne _ h2, RegFile.get_set_same (r := .x27) _ (by decide)]
          exact hrel.x27Eq
        · rw [RegFile.get_set_same (r := .x27) _ (by decide)]; exact hrel.x27Eq
    · have hlt : sr.toReg.toNat < 16 := sreg_lt16_toReg sr h26 h27
      have hnot : ¬ sr.toReg.toNat ≥ 16 := by omega
      have hgetR : fs.getR sr = fs.regs.get sr.toReg := by
        cases sr <;> first | exact absurd rfl h26 | exact absurd rfl h27 | rfl
      rw [hgetR]
      simp only [hnot, ↓reduceIte]
      split
      · rename_i h2ge
        rw [hlt16 _ _ _ _ h2ge hlt, BioRegs.toRegFile_get_lt16 _ hlt, hrel.regsEq]
      · rw [BioRegs.toRegFile_get_lt16 _ hlt, hrel.regsEq]

/-- **Core Single-Step Theorem (`xyzzRun_step_core`):**
Any instruction at `pc` passing `checkXyzzStep pc sz fop = true` with `fastOpReady fop fs`
(and `jalrTargetNoQ fop fs`) yields a full `XyzzRun` step. -/
theorem xyzzRun_step_core (pc sz : Nat) (fop : XyzzFastOp) (clk : BitVec 30) (fs : XyzzFastState)
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hchk : checkXyzzStep pc sz fop = true)
    (hrdy : fastOpReady fop fs)
    (hjalrNoQ : jalrTargetNoQ fop fs) :
    XyzzRun [BitVec.ofNat 32 pc] [fastOpObs (BitVec.ofNat 32 pc) fop fs]
      fs [clk] (execXyzzOp clk fop sz fs) := by
  intro c₀ sh₀ hrel him
  unfold checkXyzzStep checkXyzzDecoded at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hbd, hnoqNext⟩, hfctl⟩, hdecB⟩
  split at hdecB
  · cases hdecB
  · rename_i d hdec0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdecB
    rcases hdecB with ⟨⟨⟨⟨⟨⟨hsz, htr, hq, hf, he, hrdEq⟩, hwf⟩, href⟩, hng⟩, hctl⟩, hmobs⟩
    have hpc0 : c₀.pc = BitVec.ofNat 32 pc := hrel.pcEq.trans hpc
    have hmask : c₀.pc &&& ~~~1#32 = BitVec.ofNat 32 pc := by
      rw [hpc0]
      have : (BitVec.ofNat 32 pc).getLsbD 0 = false := hpc ▸ hrel.pcEven
      wnf_omega
    have hlo : bioFetchHalf 0 sh₀ (c₀.pc &&& ~~~1#32) =
        fetchHalfAtImg xyzzCycleImg (BitVec.ofNat 32 pc) := by
      rw [hmask]; exact bioFetchHalf_eq_cycleImg him hbd.1 (by omega)
    have hfull : bioFetchWord32 0 sh₀ (c₀.pc &&& ~~~1#32) =
        fetchWord32AtImg xyzzCycleImg (BitVec.ofNat 32 pc) := by
      rw [hmask]; exact bioFetchWord32_eq_cycleImg him hbd.1 (by omega)
    have hdec : bioDecode (bioFetchHalf 0 sh₀ (c₀.pc &&& ~~~1#32))
        (bioFetchWord32 0 sh₀ (c₀.pc &&& ~~~1#32)) = some d := by
      rw [hlo, hfull]; exact hdec0
    have hclean := stepCore_eq_clean_of_wellFormed 0 c₀ sh₀
      { quantum := false, clkCount := clk } hrel.notTrapped hrel.noPending hdec hwf
    have hpost := xyzzStepCoreClean_sound c₀ sh₀ clk fs d.instr.op fop sz hrel him htr hrdy
    rw [← hsz] at hpost
    unfold XyzzCleanPost at hpost
    dsimp only at hpost
    rcases hstClean : stepCoreCleanOp 0 c₀ sh₀ { quantum := false, clkCount := clk }
      d.instr.op d.size with ⟨c₁, sh₁, st⟩
    rw [hstClean] at hpost hclean
    rcases hpost with ⟨hstEq, hrel₁, him₁, hfr₁, hcomm₁, hrb₁, hwb₁⟩
    subst hstEq
    have hszPos : d.size = 2 ∨ d.size = 4 := hsz ▸ hbd.2.2.2
    have hnextPcEq : BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size =
        BitVec.ofNat 32 (pc + d.size) := by rw [← BitVec.ofNat_add]
    have hnextEv : (pc + d.size) % 2 = 0 := by rcases hszPos with h2 | h4 <;> omega
    have hnextLe : pc + d.size ≤ 2668 := by omega
    have hpre : ∀ e : BioCoreEnv, StepPrecondStream 0 c₀ sh₀ e := by
      intro e
      refine ⟨?_, ?_⟩
      · unfold StepPrecond
        rw [hrel.notTrapped, hrel.noPending]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hlo, hfull, hdec0, hmask]
        refine ⟨href, hnextPcEq ▸ noQuantaRdAt_of_bool him hnextEv hnextLe (hsz ▸ hnoqNext), ?_⟩
        intro k rs1 rs2 imm64 hop
        cases k with
        | sb | sh =>
          simp [PicoStoreKind.toOp, hop, opToXyzzFastOp] at htr
        | sw =>
          simp only [PicoStoreKind.toOp] at hop
          have hfopSw : ∃ s2 s1, fop = .sw s2 s1 (imm64.toBitVec.setWidth 32) ∧
              rs1 = s1.toReg := by
            rw [hop] at htr
            unfold opToXyzzFastOp at htr
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
              Option.some.injEq] at htr
            obtain ⟨s2, _, s1, hs1, rfl⟩ := htr
            have h1 : s1.toReg = rs1 := by
              cases rs1 <;> simp [SReg.ofReg?] at hs1 <;> subst hs1 <;> rfl
            exact ⟨s2, s1, rfl, h1.symm⟩
          rcases hfopSw with ⟨s2, s1, rfl, rfl⟩
          rcases hrdy with ⟨haLo, haHi, _⟩
          have hr1Eq : d.raddr1 = s1.toReg := by
            simp only [checkMemObsMatch, Bool.and_eq_true, decide_eq_true_eq] at hmobs
            exact hmobs.2
          have haddr : (buildKrakenEvalRegs 0 c₀ sh₀ e d).get s1.toReg +
              imm64.toBitVec.setWidth 32 = fs.getR s1 + imm64.toBitVec.setWidth 32 := by
            rw [buildKrakenEvalRegs_get_raddr1 hrel hr1Eq]
          rw [haddr]
          have hp0 : (BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size).toNat < 0x0edc := by
            rw [hnextPcEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          have hp2 : (BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size + 2#32).toNat < 0x0edc := by
            rw [hnextPcEq, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]; omega
          have hp4 : (BitVec.ofNat 32 pc + BitVec.ofNat 32 d.size + 4#32).toNat < 0x0edc := by
            rw [hnextPcEq, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)]; omega
          exact ⟨bioReadWord32_writeWord32_disjoint _ _ _ _ haLo haHi hp0,
            bioReadWord32_writeWord32_disjoint _ _ _ _ haLo haHi hp2,
            bioReadWord32_writeWord32_disjoint _ _ _ _ haLo haHi hp4⟩
      · rw [hrel.notTrapped, hrel.noPending]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hlo, hfull, hdec0, hmask]
        intro k rs1 rs2 imm64 hop _
        have hbr := checkControlTarget_branch hop hctl
        have hbrEv :
            (((BitVec.ofNat 32 pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat) % 2 = 0 := by
          have : (((BitVec.ofNat 32 pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).getLsbD 0) =
              false := by simp
          simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at this
          omega
        have hbrEq : (BitVec.ofNat 32 pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32 =
            BitVec.ofNat 32
              (((BitVec.ofNat 32 pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat) := by
          apply BitVec.eq_of_toNat_eq
          simp
        refine ⟨hbrEq ▸ noQuantaRdAt_of_bool him hbrEv (Nat.le_of_lt hbr.2.1) hbr.2.2.1,
          fun ht1 => ?_⟩
        rw [hnextPcEq, bioReadWord32_imem_even him (by omega)]
        have hgetD : xyzzCycleWords.getD ((pc + d.size) / 4) 0#32 =
            xyzzCycleWords[(pc + d.size) / 4]'(by rw [xyzzCycleWords_length]; omega) :=
          list_getD_eq_getElem xyzzCycleWords 0#32 (by rw [xyzzCycleWords_length]; omega)
        have hq := hbr.2.2.2 ht1
        rw [hgetD] at hq
        exact noQuantaRdWord_of_bool hq
    have hnq : NoQuantumAccess 0 c₀ sh₀ := by
      unfold NoQuantumAccess isWaitingQuantum
      have hclean0 := stepCore_eq_clean_of_wellFormed 0 c₀ sh₀ {}
        hrel.notTrapped hrel.noPending hdec hwf
      have hpost0 := xyzzStepCoreClean_sound c₀ sh₀ 0#30 fs d.instr.op fop sz hrel him htr hrdy
      rw [← hsz] at hpost0
      unfold XyzzCleanPost at hpost0
      dsimp only at hpost0
      rw [hclean0, hpost0.1]
    have hngp : BioCoreGpioIrrel 0 c₀ sh₀ := by
      apply bioCoreGpioIrrel_of_noGpioAccess
      unfold NoGpioAccess
      rw [hrel.notTrapped, hrel.noPending]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hlo, hfull, hdec0]
      unfold checkNoGpioDec at hng
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hng
      refine ⟨Or.inl hng.1, ?_⟩
      cases hrd : d.rd with
      | none => trivial
      | some rd =>
        rw [hrd] at hng
        simp only [decide_eq_true_eq] at hng
        exact hng.2
    have hc1Safe := nextPc_safe_of_fop (clk := clk) hpc ⟨hbd.1, hbd.2.1, hbd.2.2.1⟩ hbd.2.2.2
      hnoqNext hfctl hrdy hjalrNoQ
    have hc1PcLe : c₁.pc.toNat ≤ 2668 := by rw [hrel₁.pcEq, hsz]; exact hc1Safe.1
    have hc1NoQ : noQuantaAtPc c₁.pc.toNat = true := by rw [hrel₁.pcEq, hsz]; exact hc1Safe.2
    have hc1PcEv : c₁.pc.toNat % 2 = 0 := by
      have h0 : c₁.pc.getLsbD 0 = false := hrel₁.pcEq ▸ hrel₁.pcEven
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at h0
      omega
    have hcyc : ExactCycleStepPrecond 0 c₀ sh₀ { quantum := false, clkCount := clk } := by
      refine ⟨(hpre _).1, ?_, d, hdec, ?_, ?_, ?_⟩
      · change NoQuantaRdAt 0 sh₀ (stepCore 0 c₀ sh₀ { quantum := false, clkCount := clk }).1.pc
        rw [hclean]
        have hEq : c₁.pc = BitVec.ofNat 32 c₁.pc.toNat := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hEq]
        exact noQuantaRdAt_of_bool him hc1PcEv hc1PcLe hc1NoQ
      · unfold checkReadBlock
        unfold checkArchReadBlock at hrb₁
        rw [hq, hf, he]
        exact hrb₁
      · intro r hrd
        rw [hf]
        exact hwb₁ r (hrdEq.symm.trans hrd)
      · intro k rs1 rs2 imm64 hop
        have hbr := checkControlTarget_branch hop hctl
        have hbrEv :
            (((BitVec.ofNat 32 pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat) % 2 = 0 := by
          have : (((BitVec.ofNat 32 pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).getLsbD 0) =
              false := by simp
          simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at this
          omega
        have hbrEq : (BitVec.ofNat 32 pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32 =
            BitVec.ofNat 32
              (((BitVec.ofNat 32 pc + imm64.toBitVec.setWidth 32) &&& ~~~1#32).toNat) := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hmask]
        exact ⟨hbr.1, hbrEq ▸ noQuantaRdAt_of_bool him hbrEv (Nat.le_of_lt hbr.2.1) hbr.2.2.1⟩
    have himg : ImgMatchesStep 0 xyzzCycleImg sh₀ (BitVec.ofNat 32 pc) c₁.pc :=
      imgMatchesStep_xyzz him hbd.1 hbd.2.1 (hrel₁.pcEq ▸ hrel₁.pcEven) (by omega)
    have hobs : BioObsStep.toXyzzClass
        (bioCoreStepObs 0 c₀ sh₀ { quantum := false, clkCount := clk }) =
        fastOpObs (BitVec.ofNat 32 pc) fop fs := by
      unfold BioObsStep.toXyzzClass bioCoreStepObs
      rw [hclean, hpc0]
      have hm := memAccess_of_check (pc := pc) hrel hlo hfull hmobs
      cases hfo : fastOpObs (BitVec.ofNat 32 pc) fop fs with
      | mk p m s =>
        have hp : p = BitVec.ofNat 32 pc := by
          cases fop <;> simp [fastOpObs] at hfo <;> exact hfo.1.symm
        have hs : s = some .stepped := by
          cases fop <;> simp [fastOpObs] at hfo <;> exact hfo.2.2.symm
        rw [hfo] at hm
        simp [hp, hs, hm]
    refine ⟨c₁, sh₁, fastOpIoOps clk fop fs, ?_, hsz ▸ hrel₁, him₁, hfr₁⟩
    simpa only [List.append_nil] using
      XyzzStepExec.step hpc0 (hpc0 ▸ hpc ▸ hrel.pcEven) hrel.notTrapped hpre hnq hngp hcyc himg
        hclean hobs hcomm₁ hfr₁.1 hfr₁.2.2.2.2.2.2 (.nil c₁ sh₁)

/-- Single-step theorem for any non-`jalr` instruction (`hjalrNoQ` discharged automatically). -/
theorem xyzzRun_step1 (pc sz : Nat) (fop : XyzzFastOp) (clk : BitVec 30) (fs : XyzzFastState)
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hchk : checkXyzzStep pc sz fop = true)
    (hnotJr : ∀ rd r1 off, fop ≠ .jalr rd r1 off)
    (hrdy : fastOpReady fop fs) :
    XyzzRun [BitVec.ofNat 32 pc] [fastOpObs (BitVec.ofNat 32 pc) fop fs]
      fs [clk] (execXyzzOp clk fop sz fs) :=
  xyzzRun_step_core pc sz fop clk fs hpc hchk hrdy (by
    cases fop with
    | jalr rd r1 off => exact absurd rfl (hnotJr rd r1 off)
    | _ => trivial)

/-- CPS single-step combinator over `XyzzRun` (for non-`jalr` instructions). -/
theorem xyzzRun_cons {pc sz : Nat} {fop : XyzzFastOp} {clk : BitVec 30}
    {clks : List (BitVec 30)} {pcs : List (BitVec 32)} {obs : List XyzzObsStepClass}
    {fs fs' : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hchk : checkXyzzStep pc sz fop = true)
    (hnotJr : ∀ rd r1 off, fop ≠ .jalr rd r1 off)
    (hrdy : fastOpReady fop fs)
    (hrest : XyzzRun pcs obs (execXyzzOp clk fop sz fs) clks fs') :
    XyzzRun (BitVec.ofNat 32 pc :: pcs) (fastOpObs (BitVec.ofNat 32 pc) fop fs :: obs)
      fs (clk :: clks) fs' := by
  simpa only [List.singleton_append] using
    (xyzzRun_step1 pc sz fop clk fs hpc hchk hnotJr hrdy).trans hrest

/-- Return (`ret` = `jalr x0, ra, 0`) single-step theorem. -/
theorem xyzzRun_ret (pc sz : Nat) (clk : BitVec 30) (fs : XyzzFastState)
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hchk : checkXyzzStep pc sz (.jalr .x0 .x1 0#32) = true)
    (hraLt : ((fs.getR .x1 + 0#32) &&& ~~~1#32).toNat < 2668)
    (hraNoQ : noQuantaAtPc ((fs.getR .x1 + 0#32) &&& ~~~1#32).toNat = true) :
    XyzzRun [BitVec.ofNat 32 pc] [
      { pc := BitVec.ofNat 32 pc, memClass := .none, status := some .stepped }]
      fs [clk] { fs with pc := (fs.getR .x1 + 0#32) &&& ~~~1#32 } :=
  xyzzRun_step_core pc sz (.jalr .x0 .x1 0#32) clk fs hpc hchk hraLt hraNoQ

/-! ## 4. Lockstep O(N) Straight-Line Multi-Step Block Stepper (`xyzzRun_block`) -/

/-- True iff `fop` is a straight-line (non-branch, non-jump) instruction whose next PC is
`(pc + sz) &&& ~~~1`. -/
noncomputable def isStraightXyzzOp : XyzzFastOp → Bool
  | .jal .. | .jalr .. | .beq .. | .bne .. | .blt .. | .bge .. => false
  | _ => true

/-- Lockstep O(N) checker for a straight-line instruction list starting at `pc` against the
tail `hws` of `xyzzCycleHws` dropped by `pc / 2`. -/
noncomputable def checkXyzzBlockHws : Nat → List (BitVec 16) → List (Nat × XyzzFastOp) → Bool
  | _, _, [] => true
  | pc, h0 :: h1 :: rest, (sz, fop) :: steps =>
    isStraightXyzzOp fop &&
    checkXyzzDecoded pc sz h0 (h1 ++ h0) fop &&
    if sz == 2 then checkXyzzBlockHws (pc + 2) (h1 :: rest) steps
    else if sz == 4 then checkXyzzBlockHws (pc + 4) rest steps
    else false
  | _, _, _ :: _ => false

/-- O(N) straight-line block certificate at byte offset `pc` of `xyzzCycleImg`. -/
noncomputable def checkXyzzBlock (pc : Nat) (steps : List (Nat × XyzzFastOp)) : Bool :=
  decide (pc % 2 = 0) && checkXyzzBlockHws pc (xyzzCycleHws.drop (pc / 2)) steps

/-- Execute a straight-line block on `XyzzFastState` (requires `clks.length = steps.length`). -/
noncomputable def execXyzzBlock :
    List (BitVec 30) → List (Nat × XyzzFastOp) → XyzzFastState → XyzzFastState
  | clk :: clks, (sz, fop) :: steps, fs =>
    execXyzzBlock clks steps (execXyzzOp clk fop sz fs)
  | _, _, fs => fs

/-- Exact PC trace of a straight-line block starting at `pc`. -/
noncomputable def blockPcs : Nat → List (Nat × XyzzFastOp) → List (BitVec 32)
  | _, [] => []
  | pc, (sz, _) :: steps => BitVec.ofNat 32 pc :: blockPcs (pc + sz) steps

/-- Exact classified CT observation trace of a straight-line block starting at `(pc, fs)`. -/
noncomputable def blockObs :
    Nat → List (BitVec 30) → List (Nat × XyzzFastOp) → XyzzFastState → List XyzzObsStepClass
  | pc, clk :: clks, (sz, fop) :: steps, fs =>
    fastOpObs (BitVec.ofNat 32 pc) fop fs ::
      blockObs (pc + sz) clks steps (execXyzzOp clk fop sz fs)
  | _, _, _, _ => []

/-- Readiness conjunction across every step of a straight-line block. -/
noncomputable def blockReady : List (BitVec 30) → List (Nat × XyzzFastOp) → XyzzFastState → Prop
  | _, [], _ => True
  | clk :: clks, (sz, fop) :: steps, fs =>
    fastOpReady fop fs ∧ blockReady clks steps (execXyzzOp clk fop sz fs)
  | [], _ :: _, _ => False

private theorem straight_nextPc {clk : BitVec 30} {fop : XyzzFastOp} {pc sz : Nat}
    {fs : XyzzFastState} (hs : isStraightXyzzOp fop = true)
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hev : pc % 2 = 0) (hsz : sz = 2 ∨ sz = 4)
    (hlt : pc + sz ≤ 2668) :
    (execXyzzOp clk fop sz fs).pc = BitVec.ofNat 32 (pc + sz) := by
  have hmask : (BitVec.ofNat 32 pc + BitVec.ofNat 32 sz) &&& ~~~1#32 =
      BitVec.ofNat 32 (pc + sz) := by
    rw [← BitVec.ofNat_add]
    rcases hsz with rfl | rfl <;> wnf_omega
  cases fop <;> (try exact absurd hs Bool.false_ne_true) <;> (dsimp only [execXyzzOp]; rw [hpc,
    hmask])

private theorem straight_not_jalr {fop : XyzzFastOp} (hs : isStraightXyzzOp fop = true) :
    ∀ rd r1 off, fop ≠ .jalr rd r1 off := by
  intro rd r1 off h; subst h; cases hs

private theorem checkXyzzBlockHws_sound :
    ∀ (steps : List (Nat × XyzzFastOp)) (pc : Nat) (clks : List (BitVec 30)) (fs : XyzzFastState),
      pc % 2 = 0 →
      fs.pc = BitVec.ofNat 32 pc →
      clks.length = steps.length →
      checkXyzzBlockHws pc (xyzzCycleHws.drop (pc / 2)) steps = true →
      blockReady clks steps fs →
      XyzzRun (blockPcs pc steps) (blockObs pc clks steps fs) fs clks
        (execXyzzBlock clks steps fs)
  | [], _, [], fs, _, _, _, _, _ => XyzzRun.refl fs
  | [], _, _ :: _, _, _, _, hlen, _, _ => by cases hlen
  | _ :: _, _, [], _, _, _, hlen, _, _ => by cases hlen
  | (sz, fop) :: steps, pc, clk :: clks, fs, hev, hpc, hlen, hchk, ⟨hrdy1, hrdyR⟩ => by
    cases hd : xyzzCycleHws.drop (pc / 2) with
    | nil => rw [hd] at hchk; cases hchk
    | cons h0 tl =>
      cases tl with
      | nil => rw [hd] at hchk; cases hchk
      | cons h1 rest =>
        rw [hd] at hchk
        simp only [checkXyzzBlockHws, Bool.and_eq_true] at hchk
        rcases hchk with ⟨⟨hstr, hdec⟩, htail⟩
        have hlenDrop : (xyzzCycleHws.drop (pc / 2)).length = rest.length + 2 := by
          rw [hd]; rfl
        have hlt2 : pc / 2 + 1 < xyzzCycleHws.length := by
          rw [List.length_drop] at hlenDrop; omega
        have hbd : pc < 2668 ∧ pc + sz ≤ 2668 := by
          unfold checkXyzzDecoded at hdec
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdec
          exact ⟨hdec.1.1.1.2.1, hdec.1.1.1.2.2.1⟩
        have hh0 : fetchHalfAtImg xyzzCycleImg (BitVec.ofNat 32 pc) = h0 := by
          unfold fetchHalfAtImg
          change xyzzCycleHws.getD ((BitVec.ofNat 32 pc).toNat / 2) 0#16 = h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            list_getD_eq_getElem _ _ (by omega)]
          have h0e : (xyzzCycleHws.drop (pc / 2))[0]'(by rw [hd]; simp) = h0 := by simp [hd]
          simpa [List.getElem_drop] using h0e
        have hh1 : fetchHalfAtImg xyzzCycleImg (BitVec.ofNat 32 pc + 2#32) = h1 := by
          unfold fetchHalfAtImg
          change xyzzCycleHws.getD ((BitVec.ofNat 32 pc + 2#32).toNat / 2) 0#16 = h1
          rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            show (pc + 2) / 2 = pc / 2 + 1 by omega, list_getD_eq_getElem _ _ hlt2]
          have h1e : (xyzzCycleHws.drop (pc / 2))[1]'(by rw [hd]; simp) = h1 := by simp [hd]
          simpa [List.getElem_drop] using h1e
        have hstep1 : checkXyzzStep pc sz fop = true := by
          unfold checkXyzzStep fetchWord32AtImg
          rw [hh0, hh1]
          exact hdec
        have hsz24 :
            (sz = 2 ∧ checkXyzzBlockHws (pc + 2) (xyzzCycleHws.drop ((pc + 2) / 2)) steps = true) ∨
            (sz = 4 ∧
              checkXyzzBlockHws (pc + 4) (xyzzCycleHws.drop ((pc + 4) / 2)) steps = true) := by
          have hd1 : xyzzCycleHws.drop ((pc + 2) / 2) = h1 :: rest := by
            rw [show (pc + 2) / 2 = pc / 2 + 1 by omega, ← List.drop_drop, hd]; rfl
          have hd2 : xyzzCycleHws.drop ((pc + 4) / 2) = rest := by
            rw [show (pc + 4) / 2 = pc / 2 + 2 by omega, ← List.drop_drop, hd]; rfl
          split at htail
          · rename_i hs2
            have : sz = 2 := beq_iff_eq.mp hs2
            exact Or.inl ⟨this, hd1 ▸ htail⟩
          · split at htail
            · rename_i hs4
              have : sz = 4 := beq_iff_eq.mp hs4
              exact Or.inr ⟨this, hd2 ▸ htail⟩
            · cases htail
        rcases hsz24 with ⟨rfl, hnextChk⟩ | ⟨rfl, hnextChk⟩
        · exact xyzzRun_cons hpc hstep1 (straight_not_jalr hstr) hrdy1
            (checkXyzzBlockHws_sound steps (pc + 2) clks _ (by omega)
              (straight_nextPc hstr hpc hev (Or.inl rfl) hbd.2)
              (Nat.succ.inj hlen) hnextChk hrdyR)
        · exact xyzzRun_cons hpc hstep1 (straight_not_jalr hstr) hrdy1
            (checkXyzzBlockHws_sound steps (pc + 4) clks _ (by omega)
              (straight_nextPc hstr hpc hev (Or.inr rfl) hbd.2)
              (Nat.succ.inj hlen) hnextChk hrdyR)

/-- **Master Straight-Line Block Theorem (`xyzzRun_block`):**
Executes any straight-line sequence of `XyzzFastOp`s in ONE lockstep O(N) `decide +kernel` check.
-/
theorem xyzzRun_block (pc : Nat) (steps : List (Nat × XyzzFastOp))
    (clks : List (BitVec 30)) (fs : XyzzFastState)
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hlen : clks.length = steps.length)
    (hchk : checkXyzzBlock pc steps = true)
    (hrdy : blockReady clks steps fs) :
    XyzzRun (blockPcs pc steps) (blockObs pc clks steps fs) fs clks
      (execXyzzBlock clks steps fs) := by
  unfold checkXyzzBlock at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact checkXyzzBlockHws_sound steps pc clks fs hchk.1 hpc hlen hchk.2 hrdy

/-! ## 5. Clean Halt-Trap Step at `pc = 0x07b2` (`.hword 0x0000`) -/

private theorem xyzzHalt_half_eq :
    fetchHalfAtImg xyzzCycleImg 0x07b2#32 = 0x0000#16 := by decide +kernel

private theorem xyzzHalt_decode_none :
    bioDecode (fetchHalfAtImg xyzzCycleImg 0x07b2#32)
      (fetchWord32AtImg xyzzCycleImg 0x07b2#32) = none := by decide +kernel

private theorem xyzzHalt_zero_safe :
    let dec := decodeStage1Eval 0#32
    let r1 := dec.decoded_rs1
    let r2 := dec.decoded_rs2
    r1 ≠ 20#5 ∧ r2 ≠ 20#5 ∧ r1 ≠ 30#5 ∧ r2 ≠ 30#5 ∧
    r1 ≠ 16#5 ∧ r1 ≠ 17#5 ∧ r1 ≠ 18#5 ∧ r1 ≠ 19#5 ∧
    r2 ≠ 16#5 ∧ r2 ≠ 17#5 ∧ r2 ≠ 18#5 ∧ r2 ≠ 19#5 := by
  decide +kernel

private theorem xyzzHalt_memObs_none :
    decodeMemAccessSpec (fetchHalfAtImg xyzzCycleImg 0x07b2#32)
      (fetchWord32AtImg xyzzCycleImg 0x07b2#32) = none := by decide +kernel

/-- Clean halt-trap execution at `pc = 0x07b2` (`.hword 0x0000`): transitions to `trapped = true`,
preserves `sh` identically, satisfies `StepPrecondStream`, `NoQuantumAccess`, `BioCoreGpioIrrel`,
and emits observation `{ pc := 0x07b2#32, memClass := .none, status := some .trapped }`. -/
theorem xyzzStep_halt {c : BioCoreState} {sh : BioSharedState}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none) (hpc : c.pc = 0x07b2#32)
    (him : XyzzImemLoaded (sh.imems.get 0)) (clk : BitVec 30) :
    let env : BioCoreEnv := { quantum := false, clkCount := clk }
    stepCore 0 c sh env = ({ c with trapped := true }, sh, .trapped) ∧
    (∀ e : BioCoreEnv, StepPrecondStream 0 c sh e) ∧
    NoQuantumAccess 0 c sh ∧
    BioCoreGpioIrrel 0 c sh ∧
    BioObsStep.toXyzzClass (bioCoreStepObs 0 c sh env) =
      { pc := 0x07b2#32, memClass := .none, status := some .trapped } := by
  have hmask : c.pc &&& ~~~1#32 = 0x07b2#32 := by rw [hpc]; decide
  have hlo : bioFetchHalf 0 sh (c.pc &&& ~~~1#32) = fetchHalfAtImg xyzzCycleImg 0x07b2#32 := by
    rw [hmask]; exact bioFetchHalf_eq_cycleImg him (by decide) (by decide)
  have hfull : bioFetchWord32 0 sh (c.pc &&& ~~~1#32) = fetchWord32AtImg xyzzCycleImg 0x07b2#32 :=
    by
    rw [hmask]; exact bioFetchWord32_eq_cycleImg him (by decide) (by decide)
  have hdec : bioDecode (bioFetchHalf 0 sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 0 sh (c.pc &&& ~~~1#32)) = none := by
    rw [hlo, hfull]; exact xyzzHalt_decode_none
  have hstep : ∀ e : BioCoreEnv, stepCore 0 c sh e = ({ c with trapped := true }, sh, .trapped) :=
    by
    intro e
    unfold stepCore
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  refine ⟨hstep _, ?_, ?_, ?_, ?_⟩
  · intro e
    refine ⟨?_, ?_⟩
    · unfold StepPrecond
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
      have hlat : picoLatchedWord 0 sh (c.pc &&& ~~~1#32) = 0#32 := by
        unfold picoLatchedWord
        rw [hlo, hmask, xyzzHalt_half_eq]
        rfl
      rw [hlat, picoDecodeAll_eq_direct]
      exact xyzzHalt_zero_safe
    · simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  · unfold NoQuantumAccess isWaitingQuantum
    rw [hstep]
  · apply bioCoreGpioIrrel_of_noGpioAccess
    unfold NoGpioAccess
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  · unfold BioObsStep.toXyzzClass bioCoreStepObs bioCoreMemAccess
    rw [hstep { quantum := false, clkCount := clk }, hnt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hlo, hfull, hpc, xyzzHalt_memObs_none]
    rfl

/-! ## 6. Compact 32-Bit Arithmetic & Fast-Memory Helpers -/

theorem bv32_add_carry (a b : BitVec 32) :
    (a + b).toNat + (if a + b < a then 1 else 0) * 2 ^ 32 = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.lt_def, BitVec.toNat_add]
  split <;> omega

theorem bv32_sub_borrow (a b : BitVec 32) :
    (a - b).toNat + b.toNat = a.toNat + (if a < b then 1 else 0) * 2 ^ 32 := by
  have ha := a.isLt; have hb := b.isLt
  simp only [BitVec.lt_def, BitVec.toNat_sub]
  split <;> omega

theorem bv32_mul_mulhu (a b : BitVec 32) :
    (a * b).toNat + (rvMulhu a b).toNat * 2 ^ 32 = a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  unfold rvMulhu
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    calc a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 64 := by decide
  have hhi : (BitVec.extractLsb' 32 32 (a.zeroExtend 64 * b.zeroExtend 64)).toNat =
      a.toNat * b.toNat / 2 ^ 32 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.zeroExtend,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hprod,
      Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by omega)
  rw [show (32 + 32 : Nat) = 64 from rfl, hhi, BitVec.toNat_mul]
  omega

theorem bv32_aligned_extract {base : BitVec 32} {off : Nat}
    (hal : base.toNat % 4 = 0) (hoff : off % 4 = 0) (hfit : base.toNat + off < 0x1000) :
    (base + BitVec.ofNat 32 off).toNat < 0x1000 ∧
    (base + BitVec.ofNat 32 off).extractLsb' 0 2 = 0#2 ∧
    (base + BitVec.ofNat 32 off).extractLsb' 2 10 = BitVec.ofNat 10 (base.toNat / 4 + off / 4) := by
  refine ⟨by wnf_omega, by wnf_omega, ?_⟩
  have hsum : (base + BitVec.ofNat 32 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, hsum, Nat.shiftRight_eq_div_pow]
  omega

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

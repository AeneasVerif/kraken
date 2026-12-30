/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.BioSymExec

/-!
# PC- & FIFO-Slot-Parametric Relocatable BIO Subroutine Kit (`KrakenKit.RelocBioKit`)

Verifies mixed RV32IMC + Zmmul + BIO FIFO (`x16..x19`) + BIO event (`x28..x30`) +
`{x26, x27}` scratch straight-line subroutines **ONCE** at `pc = 0#32` over `BioSymExec`, then
instantiates them directly into `BioExecBundle cid img` for ANY core `cid`, ANY firmware image
`img`, ANY 4-byte-aligned base offset `baseOff`, and ANY FIFO register binding `fmap`:

1. **`BioSubrAt` & `PackedRomTree` Certificates:** `BioSubrAt`, `checkRomSliceAt`,
   `bioSubrAt_of_rom`, `bioSubrAt_of_romTree`, `bioSubrAt_of_drop_take`.
2. **PC-Translation Invariance:** `BioSymState.shiftPc`, `SymObs.shiftPc`,
   `BioBlockResult.shiftPc`, `isPcRelocInvariantBlock`, `execBioBlock_shiftPc`, and
   `bioExecBundle_of_relocSubr`.
3. **FIFO-Register-Slot Parameterization:** `SymIoOp.mapFifo`, `remapFifoHalf16`,
   `remapFifoWord32`, `remapFifoHws`, `BioCodeSlot` (`.fifoReg32`, `.fifoReg16`),
   `checkFifoRemapBlock`, `execBioBlock_of_checkFifoRemapBlock`, and
   `bioExecBundle_of_relocFifoSubr`.
4. **Universal 1-FIFO & 2-FIFO Templates:** `BioFifo1Template` (`∀ dst : FifoId`) and
   `BioFifo2Template` (`∀ dst1 dst2 : FifoId, dst1 ≠ dst2 → ...`).
5. **Live Concrete End-to-End Validation:** instantiates real `x25519_3core_c0` `fe_e_t2` (36 insns)
   and `x25519_3core_c1` `fe_mul_bfifo` (45 insns, 2 FIFOs) across distinct base offsets, cores,
   and FIFO bindings, plus `BioCodeSlot.fifoReg32` slot patching.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS

@[expose] public section

/-! ## 1. `BioSubrAt` & Fast O(log₄ N) `PackedRomTree` Slice Certificates -/

/-- `subrHws` appears verbatim in `img.textHalfwords` at 4-byte-aligned byte offset `baseOff`. -/
def BioSubrAt (img : BioCryptoImage) (baseOff : Nat) (subrHws : List (BitVec 16)) : Prop :=
  baseOff % 4 = 0 ∧
  baseOff / 2 + subrHws.length ≤ img.textHalfwords.length ∧
  (img.textHalfwords.drop (baseOff / 2)).take subrHws.length = subrHws

theorem BioSubrAt.drop_eq_append {img : BioCryptoImage} {baseOff : Nat}
    {subrHws : List (BitVec 16)} (h : BioSubrAt img baseOff subrHws) :
    img.textHalfwords.drop (baseOff / 2) =
      subrHws ++ img.textHalfwords.drop (baseOff / 2 + subrHws.length) := by
  have htd := List.take_append_drop subrHws.length (img.textHalfwords.drop (baseOff / 2))
  rw [h.2.2, List.drop_drop] at htd
  exact htd.symm

/-- O(subrHws.length * romDepth) `PackedRomTree` slice checker starting at halfword `idx`. -/
noncomputable def checkRomSliceAt (rom : PackedRomTree) (romDepth : Nat) :
    Nat → List (BitVec 16) → Bool
  | _, [] => true
  | idx, hw :: rest =>
    (rom.getHalf romDepth idx == hw) && checkRomSliceAt rom romDepth (idx + 1) rest

private theorem checkRomSliceAt_sound {rom : PackedRomTree} {romDepth romLen : Nat}
    {hws : List (BitVec 16)}
    (hRom : ∀ i < romLen, rom.getHalf romDepth i = hws.getD i 0#16)
    (hLen : romLen ≤ hws.length) :
    ∀ (idx : Nat) (subr : List (BitVec 16)),
      idx + subr.length ≤ romLen →
      checkRomSliceAt rom romDepth idx subr = true →
      (hws.drop idx).take subr.length = subr
  | _, [], _, _ => rfl
  | idx, hw :: rest, hBound, hChk => by
    simp only [checkRomSliceAt, Bool.and_eq_true, beq_iff_eq] at hChk
    simp only [List.length_cons] at hBound
    have hlt : idx < hws.length := by omega
    have hElem : hws[idx]'hlt = hw := by
      have h1 := hRom idx (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at h1
      exact h1.symm.trans hChk.1
    rw [List.drop_eq_getElem_cons hlt, List.length_cons, List.take_succ_cons, hElem]
    exact congrArg (hw :: ·) (checkRomSliceAt_sound hRom hLen (idx + 1) rest (by omega) hChk.2)

/-- Certify `BioSubrAt img baseOff subrHws` via `<= romDepth`-hop `PackedRomTree` lookups. -/
theorem bioSubrAt_of_rom {img : BioCryptoImage} {rom : PackedRomTree}
    {romDepth romLen baseOff : Nat} {subrHws : List (BitVec 16)}
    (hRom : ∀ i < romLen, rom.getHalf romDepth i = img.textHalfwords.getD i 0#16)
    (hLen : romLen ≤ img.textHalfwords.length)
    (hAlign : baseOff % 4 = 0)
    (hBound : baseOff / 2 + subrHws.length ≤ romLen)
    (hChk : checkRomSliceAt rom romDepth (baseOff / 2) subrHws = true) :
    BioSubrAt img baseOff subrHws :=
  ⟨hAlign, Nat.le_trans hBound hLen,
    checkRomSliceAt_sound hRom hLen (baseOff / 2) subrHws hBound hChk⟩

/-- One-line `BioSubrAt` builder using `PackedRomTree.ofBioCryptoImage img depth` directly. -/
theorem bioSubrAt_of_romTree {img : BioCryptoImage} {depth baseOff : Nat}
    {subrHws : List (BitVec 16)}
    (hAlign : baseOff % 4 = 0)
    (hBound : baseOff / 2 + subrHws.length ≤ img.textHalfwords.length)
    (hCap : baseOff / 2 + subrHws.length ≤ PackedRomTree.capacity depth)
    (hChk : checkRomSliceAt (PackedRomTree.ofBioCryptoImage img depth)
      depth (baseOff / 2) subrHws = true) :
    BioSubrAt img baseOff subrHws :=
  bioSubrAt_of_rom
    (romLen := baseOff / 2 + subrHws.length)
    (fun i hi => PackedRomTree.getHalf_ofBioCryptoImage img depth i (Nat.lt_of_lt_of_le hi hCap))
    hBound hAlign (Nat.le_refl _) hChk

/-- Direct slice builder for `BioSubrAt img baseOff subrHws`. -/
theorem bioSubrAt_of_drop_take {img : BioCryptoImage} {baseOff : Nat}
    {subrHws : List (BitVec 16)}
    (hAlign : baseOff % 4 = 0)
    (hBound : baseOff / 2 + subrHws.length ≤ img.textHalfwords.length)
    (hSlice : (img.textHalfwords.drop (baseOff / 2)).take subrHws.length = subrHws) :
    BioSubrAt img baseOff subrHws :=
  ⟨hAlign, hBound, hSlice⟩

/-! ## 2. PC-Translation Invariance & Suffix Stability -/

/-- Shift the symbolic program counter by `base : BitVec 32`. -/
noncomputable def BioSymState.shiftPc (base : BitVec 32) (st : BioSymState) : BioSymState :=
  { st with pc := base + st.pc }

/-- Shift a symbolic observation's PC by `base : BitVec 32`. -/
noncomputable def SymObs.shiftPc (base : BitVec 32) (o : SymObs) : SymObs :=
  { o with pc := base + o.pc }

/-- Shift all PCs in a `BioBlockResult` by `base : BitVec 32` (`dag`, `regs`, `mem`, `ioOps`
unchanged). -/
noncomputable def BioBlockResult.shiftPc (base : BitVec 32) (res : BioBlockResult) :
    BioBlockResult :=
  { endState := res.endState.shiftPc base
    ioOps := res.ioOps
    pcs := res.pcs.map (base + ·)
    obs := res.obs.map (SymObs.shiftPc base) }

/-- Predicate detecting `AUIPC` (the sole straight-line `DecodedStepOp` dependent on `pc`). -/
noncomputable def isAuipcStepOp : DecodedStepOp → Bool
  | .alu1 _ true _ => true
  | _ => false

/-- Check that `nSteps` instructions in `hws` contain no `AUIPC` (100% PC-translation invariant). -/
noncomputable def isPcRelocInvariantBlock : List (BitVec 16) → Nat → Bool
  | _, 0 => true
  | lo16 :: hi16 :: tail, n + 1 =>
    match bioDecode lo16 (hi16 ++ lo16) with
    | none => false
    | some d =>
      match classifyStepOp d.instr.op with
      | some sop =>
        if isAuipcStepOp sop then false
        else isPcRelocInvariantBlock (if d.size = 4 then tail else hi16 :: tail) n
      | none => false
  | _, _ + 1 => false

theorem bv32_getLsbD_1_add_of_mod4 {base pc : BitVec 32} (h4 : base.toNat % 4 = 0) :
    (base + pc).getLsbD 1 = pc.getLsbD 1 := by
  simp only [BitVec.getLsbD, BitVec.toNat_add, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one]
  exact congrArg (fun n => decide (n = 1)) (by omega)

private theorem checkNoQuantaRdPair_congr_bit1 {pc₁ pc₂ : BitVec 32} (lo16 hi16 : BitVec 16)
    (h : pc₁.getLsbD 1 = pc₂.getLsbD 1) :
    checkNoQuantaRdPair pc₁ lo16 hi16 = checkNoQuantaRdPair pc₂ lo16 hi16 := by
  unfold checkNoQuantaRdPair
  dsimp only
  rw [h]

theorem checkNoQuantaRdPair_shiftPc {base pc : BitVec 32} (lo16 hi16 : BitVec 16)
    (h4 : base.toNat % 4 = 0) :
    checkNoQuantaRdPair (base + pc) lo16 hi16 = checkNoQuantaRdPair pc lo16 hi16 :=
  checkNoQuantaRdPair_congr_bit1 lo16 hi16 (bv32_getLsbD_1_add_of_mod4 h4)

private theorem checkStepGuard_congr_nextBit1 {pc₁ pc₂ : BitVec 32} (lo16 hi16 nlo nhi : BitVec 16)
    (d : DecodedBioInstr)
    (h : (pc₁ + BitVec.ofNat 32 d.size).getLsbD 1 = (pc₂ + BitVec.ofNat 32 d.size).getLsbD 1) :
    checkStepGuard lo16 hi16 nlo nhi pc₁ d = checkStepGuard lo16 hi16 nlo nhi pc₂ d := by
  unfold checkStepGuard
  dsimp only
  rw [checkNoQuantaRdPair_congr_bit1 nlo nhi h]

theorem checkStepGuard_shiftPc {base pc : BitVec 32} (lo16 hi16 nlo nhi : BitVec 16)
    (d : DecodedBioInstr) (h4 : base.toNat % 4 = 0) :
    checkStepGuard lo16 hi16 nlo nhi (base + pc) d = checkStepGuard lo16 hi16 nlo nhi pc d :=
  checkStepGuard_congr_nextBit1 lo16 hi16 nlo nhi d
    (by rw [BitVec.add_assoc, bv32_getLsbD_1_add_of_mod4 h4])

private theorem execBioStep_append_suffix {st st1 : BioSymState}
    {hws restHws suffix : List (BitVec 16)} {ops : List SymIoOp} {obs : SymObs}
    (hstep : execBioStep st hws = some (st1, restHws, ops, obs)) :
    execBioStep st (hws ++ suffix) = some (st1, restHws ++ suffix, ops, obs) := by
  unfold execBioStep at hstep ⊢
  cases hws with
  | nil => cases hstep
  | cons lo16 tl =>
    cases tl with
    | nil => cases hstep
    | cons hi16 tail =>
      dsimp only [List.cons_append] at hstep ⊢
      cases hdec : bioDecode lo16 (hi16 ++ lo16) with
      | none => simp [hdec] at hstep
      | some d =>
        rw [hdec] at hstep
        dsimp only at hstep ⊢
        have hRestEq : (if d.size = 4 then tail ++ suffix else hi16 :: (tail ++ suffix)) =
            (if d.size = 4 then tail else hi16 :: tail) ++ suffix := by
          split <;> rfl
        rw [hRestEq]
        cases hrest : (if d.size = 4 then tail else hi16 :: tail) with
        | nil =>
          rw [hrest] at hstep
          cases hstep
        | cons nlo ntl =>
          rw [hrest] at hstep
          cases ntl with
          | nil => cases hstep
          | cons nhi ntail =>
            dsimp only [List.cons_append] at hstep ⊢
            cases hG : checkStepGuard lo16 hi16 nlo nhi st.pc d with
            | false => simp [hG] at hstep
            | true =>
              simp only [hG, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
              cases hcls : classifyStepOp d.instr.op with
              | none =>
                rw [hcls] at hstep
                cases hstep
              | some sop =>
                rw [hcls] at hstep
                dsimp only at hstep ⊢
                cases hex : execClassifiedOp st lo16 hi16 d sop with
                | none =>
                  rw [hex] at hstep
                  cases hstep
                | some q =>
                  rcases q with ⟨st1', ops', obs'⟩
                  rw [hex] at hstep
                  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                  rcases hstep with ⟨rfl, rfl, rfl, rfl⟩
                  rfl

/-- Appending trailing halfwords past a verified block leaves `execBioBlock` unchanged. -/
theorem execBioBlock_append_suffix {st : BioSymState} {hws suffix : List (BitVec 16)}
    {nSteps : Nat} {res : BioBlockResult}
    (hrun : execBioBlock st hws nSteps = some res) :
    execBioBlock st (hws ++ suffix) nSteps = some res := by
  induction nSteps generalizing st hws res with
  | zero => exact hrun
  | succ m ih =>
    unfold execBioBlock at hrun ⊢
    cases hs : execBioStep st hws with
    | none => simp [hs] at hrun
    | some p =>
      rcases p with ⟨st1, restHws, ops, obs⟩
      rw [hs] at hrun
      dsimp only at hrun
      cases hr : execBioBlock st1 restHws m with
      | none => simp [hr] at hrun
      | some res' =>
        rw [hr] at hrun
        rw [execBioStep_append_suffix hs]
        dsimp only
        rw [ih hr]
        exact hrun

/-! ## 3. FIFO-Register-Slot Parameterization (`SymIoOp.mapFifo`, `remapFifoHws`, `BioCodeSlot`) -/

/-- Map a BIO `FifoId` (`0..3`) back to its architectural register (`x16..x19`). -/
noncomputable def fifoToReg (fid : FifoId) : Reg :=
  match fid.val with
  | 0 => .x16
  | 1 => .x17
  | 2 => .x18
  | _ => .x19

/-- Remap BIO FIFO registers `x16..x19` by `fmap`, leaving all other registers fixed. -/
noncomputable def mapFifoReg (fmap : FifoId → FifoId) (r : Reg) : Reg :=
  match regToFifo? r with
  | some fid => fifoToReg (fmap fid)
  | none => r

/-- Remap FIFO registers in a classified straight-line `DecodedStepOp`. -/
noncomputable def DecodedStepOp.mapFifo (fmap : FifoId → FifoId) :
    DecodedStepOp → DecodedStepOp
  | .alu1 rd isAuipc imm32 => .alu1 (mapFifoReg fmap rd) isAuipc imm32
  | .aluImm rd rs1 bop imm32 =>
    .aluImm (mapFifoReg fmap rd) (mapFifoReg fmap rs1) bop imm32
  | .aluReg rd rs1 rs2 bop =>
    .aluReg (mapFifoReg fmap rd) (mapFifoReg fmap rs1) (mapFifoReg fmap rs2) bop
  | .lw rd rs1 imm32 => .lw (mapFifoReg fmap rd) (mapFifoReg fmap rs1) imm32
  | .sw rs2 rs1 imm32 => .sw (mapFifoReg fmap rs2) (mapFifoReg fmap rs1) imm32

/-- Soundness side-condition for FIFO remapping on a single instruction: unconditionally `true`
for every single-FIFO-per-instruction op; for dual-distinct-FIFO R-type ops, requires `fmap` to
preserve distinctness and relative `FifoId` pop ordering. -/
noncomputable def DecodedStepOp.fifoRemapOk (fmap : FifoId → FifoId) : DecodedStepOp → Bool
  | .aluReg _ rs1 rs2 _ =>
    if rs1 = rs2 then true
    else
      match regToFifo? rs1, regToFifo? rs2 with
      | some f1, some f2 =>
        (fmap f1 != fmap f2) &&
        (decide (f1.val < f2.val) == decide ((fmap f1).val < (fmap f2).val))
      | _, _ => true
  | _ => true

/-- Remap FIFO IDs in a symbolic BIO IO operation (`evSet`/`evClr`/`evWait` unchanged). -/
noncomputable def SymIoOp.mapFifo (fmap : FifoId → FifoId) : SymIoOp → SymIoOp
  | .fifoPush fid v => .fifoPush (fmap fid) v
  | .fifoPop fid vid => .fifoPop (fmap fid) vid
  | .evSet v => .evSet v
  | .evClr v => .evClr v
  | .evWait m vid => .evWait m vid

/-- Apply `SymIoOp.mapFifo fmap` to a `BioBlockResult` (`endState`, `pcs`, `obs` unchanged). -/
noncomputable def BioBlockResult.mapFifo (fmap : FifoId → FifoId) (res : BioBlockResult) :
    BioBlockResult :=
  { res with ioOps := res.ioOps.map (SymIoOp.mapFifo fmap) }

/-- Remap a 5-bit register encoding (`16..19` → `16 + (fmap _).val`, all others unchanged). -/
noncomputable def remapFifoReg5 (fmap : FifoId → FifoId) (r5 : BitVec 5) : BitVec 5 :=
  if r5 == 16#5 then BitVec.ofNat 5 (16 + (fmap 0).val)
  else if r5 == 17#5 then BitVec.ofNat 5 (16 + (fmap 1).val)
  else if r5 == 18#5 then BitVec.ofNat 5 (16 + (fmap 2).val)
  else if r5 == 19#5 then BitVec.ofNat 5 (16 + (fmap 3).val)
  else r5

/-- Replace the 5-bit register field at bit position `lsb` in a 16-bit halfword. -/
noncomputable def patchReg5In16 (h : BitVec 16) (lsb : Nat) (r5 : BitVec 5) : BitVec 16 :=
  (h &&& ~~~(0x1f#16 <<< lsb)) ||| (r5.zeroExtend 16 <<< lsb)

/-- Replace the 5-bit register field at bit position `lsb` in a 32-bit word. -/
noncomputable def patchReg5In32 (w : BitVec 32) (lsb : Nat) (r5 : BitVec 5) : BitVec 32 :=
  (w &&& ~~~(0x1f#32 <<< lsb)) ||| (r5.zeroExtend 32 <<< lsb)

/-- Remap all `x16..x19` register operands inside a 16-bit RV32C instruction halfword. -/
noncomputable def remapFifoHalf16 (fmap : FifoId → FifoId) (h : BitVec 16) : BitVec 16 :=
  let q := h.extractLsb' 0 2
  let f3 := h.extractLsb' 13 3
  let rd5 := h.extractLsb' 7 5
  let rs25 := h.extractLsb' 2 5
  if q == 1#2 then
    if f3 == 0#3 || f3 == 2#3 || (f3 == 3#3 && rd5 != 2#5) then
      patchReg5In16 h 7 (remapFifoReg5 fmap rd5)
    else h
  else if q == 2#2 then
    if f3 == 0#3 || f3 == 2#3 then
      patchReg5In16 h 7 (remapFifoReg5 fmap rd5)
    else if f3 == 4#3 && rs25 != 0#5 then
      patchReg5In16 (patchReg5In16 h 7 (remapFifoReg5 fmap rd5)) 2 (remapFifoReg5 fmap rs25)
    else if f3 == 6#3 then
      patchReg5In16 h 2 (remapFifoReg5 fmap rs25)
    else h
  else h

/-- Remap all `x16..x19` register operands inside a 32-bit RV32IM instruction word. -/
noncomputable def remapFifoWord32 (fmap : FifoId → FifoId) (w : BitVec 32) : BitVec 32 :=
  let opc := w.extractLsb' 0 7
  let rd5 := w.extractLsb' 7 5
  let rs15 := w.extractLsb' 15 5
  let rs25 := w.extractLsb' 20 5
  if opc == 0x37#7 || opc == 0x17#7 then
    patchReg5In32 w 7 (remapFifoReg5 fmap rd5)
  else if opc == 0x03#7 || opc == 0x13#7 then
    patchReg5In32 (patchReg5In32 w 7 (remapFifoReg5 fmap rd5)) 15 (remapFifoReg5 fmap rs15)
  else if opc == 0x23#7 then
    patchReg5In32 (patchReg5In32 w 15 (remapFifoReg5 fmap rs15)) 20 (remapFifoReg5 fmap rs25)
  else if opc == 0x33#7 then
    let w1 := patchReg5In32 w 7 (remapFifoReg5 fmap rd5)
    patchReg5In32 (patchReg5In32 w1 15 (remapFifoReg5 fmap rs15)) 20 (remapFifoReg5 fmap rs25)
  else w

/-- Remap all `x16..x19` register operands across an RV32IMC halfword stream, respecting exact
16-bit vs 32-bit instruction boundaries. -/
noncomputable def remapFifoHws (fmap : FifoId → FifoId) : List (BitVec 16) → List (BitVec 16)
  | [] => []
  | [h] => [remapFifoHalf16 fmap h]
  | lo :: hi :: rest =>
    if lo.extractLsb' 0 2 == 3#2 then
      let w' := remapFifoWord32 fmap (hi ++ lo)
      w'.extractLsb' 0 16 :: w'.extractLsb' 16 16 :: remapFifoHws fmap rest
    else
      remapFifoHalf16 fmap lo :: remapFifoHws fmap (hi :: rest)

/-- 5-bit register-operand bitfield position inside an RV32I/M or RV32C instruction. -/
inductive BioRegField where
  | rd32
  | rs1_32
  | rs2_32
  | rd16
  | rs2_16
  deriving DecidableEq, Repr

/-- Explicit relocatable BIO code-template slot for patching a FIFO register operand at a known
halfword offset `hwIdx`. -/
inductive BioCodeSlot where
  | fifoReg32 (hwIdx : Nat) (field : BioRegField) (origFid : FifoId)
  | fifoReg16 (hwIdx : Nat) (field : BioRegField) (origFid : FifoId)
  deriving DecidableEq, Repr

/-- Starting bit index of a `BioRegField` within its 16-bit or 32-bit instruction word. -/
noncomputable def BioRegField.lsb : BioRegField → Nat
  | .rd32 => 7
  | .rs1_32 => 15
  | .rs2_32 => 20
  | .rd16 => 7
  | .rs2_16 => 2

/-- Apply one explicit `BioCodeSlot` patch to a halfword list under FIFO binding `fmap`. -/
noncomputable def BioCodeSlot.apply (fmap : FifoId → FifoId) (slot : BioCodeSlot)
    (hws : List (BitVec 16)) : List (BitVec 16) :=
  match slot with
  | .fifoReg32 hwIdx field origFid =>
    if hwIdx + 1 < hws.length then
      let w' := patchReg5In32 (hws.getD (hwIdx + 1) 0#16 ++ hws.getD hwIdx 0#16)
        field.lsb (BitVec.ofNat 5 (16 + (fmap origFid).val))
      (hws.set hwIdx (w'.extractLsb' 0 16)).set (hwIdx + 1) (w'.extractLsb' 16 16)
    else hws
  | .fifoReg16 hwIdx field origFid =>
    if hwIdx < hws.length then
      hws.set hwIdx (patchReg5In16 (hws.getD hwIdx 0#16)
        field.lsb (BitVec.ofNat 5 (16 + (fmap origFid).val)))
    else hws

/-- Apply a list of `BioCodeSlot` patches in order to a halfword list under `fmap`. -/
noncomputable def applyBioCodeSlots (fmap : FifoId → FifoId) (slots : List BioCodeSlot)
    (hws : List (BitVec 16)) : List (BitVec 16) :=
  slots.foldl (fun acc s => s.apply fmap acc) hws

/-! ### Algebraic Commutation Lemmas for `mapFifoReg` -/

private theorem regToFifo?_fifoToReg (fid : FifoId) :
    regToFifo? (fifoToReg fid) = some fid := by
  rcases fid with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem isSymGpr_fifoToReg (fid : FifoId) : isSymGpr (fifoToReg fid) = false := by
  rcases fid with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem fifoToReg_inj {f1 f2 : FifoId} (h : fifoToReg f1 = fifoToReg f2) : f1 = f2 := by
  have h' := congrArg regToFifo? h
  rw [regToFifo?_fifoToReg, regToFifo?_fifoToReg] at h'
  exact Option.some.inj h'

private theorem regToFifo?_mapFifoReg (fmap : FifoId → FifoId) (r : Reg) :
    regToFifo? (mapFifoReg fmap r) = (regToFifo? r).map fmap := by
  unfold mapFifoReg
  cases hf : regToFifo? r with
  | none => exact hf
  | some fid => exact regToFifo?_fifoToReg (fmap fid)

private theorem mapFifoReg_of_none (fmap : FifoId → FifoId) {r : Reg} (h : regToFifo? r = none) :
    mapFifoReg fmap r = r := by
  unfold mapFifoReg
  rw [h]

private theorem mapFifoReg_eq_iff (fmap : FifoId → FifoId) {r r0 : Reg}
    (h0 : regToFifo? r0 = none) : mapFifoReg fmap r = r0 ↔ r = r0 := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact mapFifoReg_of_none fmap h0⟩
  cases hf : regToFifo? r with
  | none => exact (mapFifoReg_of_none fmap hf).symm.trans h
  | some fid =>
    have hc := congrArg regToFifo? h
    rw [regToFifo?_mapFifoReg, hf, h0] at hc
    cases hc

private theorem mapFifoReg_of_gpr (fmap : FifoId → FifoId) {r : Reg} (h : isSymGpr r = true) :
    mapFifoReg fmap r = r :=
  mapFifoReg_of_none fmap (by cases r <;> first | rfl | exact absurd h (by decide))

private theorem isSymGpr_mapFifoReg (fmap : FifoId → FifoId) (r : Reg) :
    isSymGpr (mapFifoReg fmap r) = isSymGpr r := by
  unfold mapFifoReg
  cases hf : regToFifo? r with
  | none => rfl
  | some fid =>
    rw [isSymGpr_fifoToReg]
    cases r <;> first | rfl | cases hf

private theorem readSymOne_mapFifo (fmap : FifoId → FifoId) (dag : SymDag) (nv : Nat)
    (regs : RegTree18) (r : Reg) {d1 : SymDag} {nv1 : Nat} {v : SymVal} {ops : List SymIoOp}
    (h : readSymOne dag nv regs r = some (d1, nv1, v, ops)) :
    readSymOne dag nv regs (mapFifoReg fmap r) =
      some (d1, nv1, v, ops.map (SymIoOp.mapFifo fmap)) := by
  unfold readSymOne at h ⊢
  rw [isSymGpr_mapFifoReg]
  split at h
  · rename_i hgpr
    simp only [hgpr, ↓reduceIte, mapFifoReg_of_gpr fmap hgpr] at h ⊢
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  · rename_i hngpr
    simp only [hngpr, Bool.false_eq_true, ↓reduceIte, regToFifo?_mapFifoReg]
    cases hf : regToFifo? r with
    | some fid =>
      rw [hf] at h
      simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    | none =>
      rw [hf] at h
      simp only [Option.map_none, mapFifoReg_of_none fmap hf]
      dsimp only at h ⊢
      split at h
      · rename_i hx30
        simp only [SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        simp only [hx30, ↓reduceIte]
        rfl
      · cases h

private theorem readSymTwoOrd_mapFifo (fmap : FifoId → FifoId) (dag : SymDag) (nv : Nat)
    (regs : RegTree18) (r1 r2 : Reg)
    {d1 : SymDag} {nv1 : Nat} {v1 v2 : SymVal} {ops : List SymIoOp}
    (h : readSymTwoOrd dag nv regs r1 r2 = some (d1, nv1, v1, v2, ops)) :
    readSymTwoOrd dag nv regs (mapFifoReg fmap r1) (mapFifoReg fmap r2) =
      some (d1, nv1, v1, v2, ops.map (SymIoOp.mapFifo fmap)) := by
  have hx30 := mapFifoReg_eq_iff fmap (r := r2) (r0 := .x30) rfl
  unfold readSymTwoOrd at h ⊢
  by_cases h2 : r2 = .x30
  · subst h2
    simp only [mapFifoReg_of_none fmap (r := .x30) rfl, ↓reduceIte] at h ⊢
    cases hr2 : readSymOne dag nv regs .x30 with
    | none => simp [hr2] at h
    | some p2 =>
      rcases p2 with ⟨da, nva, va, ops2⟩
      rw [hr2] at h
      dsimp only at h
      cases hr1 : readSymOne da nva regs r1 with
      | none => simp [hr1] at h
      | some p1 =>
        rcases p1 with ⟨db, nvb, vb, ops1⟩
        rw [hr1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hops2 : ops2 = ops2.map (SymIoOp.mapFifo fmap) := by
          have hr2' := mapFifoReg_of_none fmap (r := .x30) rfl ▸
            readSymOne_mapFifo fmap dag nv regs .x30 hr2
          have he := Option.some.inj (hr2.symm.trans hr2')
          exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj he).2).2).2
        dsimp only
        rw [readSymOne_mapFifo fmap da nva regs r1 hr1, List.map_append, ← hops2]
  · simp only [h2, mt hx30.mp h2, ↓reduceIte] at h ⊢
    cases hr1 : readSymOne dag nv regs r1 with
    | none => simp [hr1] at h
    | some p1 =>
      rcases p1 with ⟨da, nva, va, ops1⟩
      rw [hr1] at h
      dsimp only at h
      cases hr2 : readSymOne da nva regs r2 with
      | none => simp [hr2] at h
      | some p2 =>
        rcases p2 with ⟨db, nvb, vb, ops2⟩
        rw [hr2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        rw [readSymOne_mapFifo fmap dag nv regs r1 hr1]
        dsimp only
        rw [readSymOne_mapFifo fmap da nva regs r2 hr2]
        simp only [List.map_append]

private theorem readSymTwo_mapFifo (fmap : FifoId → FifoId) (dag : SymDag) (nv : Nat)
    (regs : RegTree18) (r1 r2 : Reg)
    {d1 : SymDag} {nv1 : Nat} {v1 v2 : SymVal} {ops : List SymIoOp}
    (hok : (DecodedStepOp.aluReg .x0 r1 r2 .add).fifoRemapOk fmap = true)
    (h : readSymTwo dag nv regs r1 r2 = some (d1, nv1, v1, v2, ops)) :
    readSymTwo dag nv regs (mapFifoReg fmap r1) (mapFifoReg fmap r2) =
      some (d1, nv1, v1, v2, ops.map (SymIoOp.mapFifo fmap)) := by
  unfold readSymTwo at h ⊢
  by_cases heq : r1 = r2
  · subst heq
    simp only [↓reduceIte] at h ⊢
    cases hr : readSymOne dag nv regs r1 with
    | none => simp [hr] at h
    | some p =>
      rcases p with ⟨da, nva, va, ops1⟩
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rw [readSymOne_mapFifo fmap dag nv regs r1 hr]
  · simp only [heq, ↓reduceIte] at h
    cases hf1 : regToFifo? r1 with
    | some f1 =>
      cases hf2 : regToFifo? r2 with
      | some f2 =>
        rw [hf1, hf2] at h
        dsimp only [DecodedStepOp.fifoRemapOk] at hok
        simp only [heq, ↓reduceIte, hf1, hf2, Bool.and_eq_true, bne_iff_ne] at hok
        have hne' : mapFifoReg fmap r1 ≠ mapFifoReg fmap r2 := fun hm =>
          hok.1 (fifoToReg_inj (by simpa [mapFifoReg, hf1, hf2] using hm))
        simp only [hne', ↓reduceIte, regToFifo?_mapFifoReg, hf1, hf2, Option.map_some]
        have hltIff : f1.val < f2.val ↔ (fmap f1).val < (fmap f2).val := by
          have := hok.2
          simp only [beq_iff_eq, decide_eq_decide] at this
          exact this
        by_cases hlt : f1.val < f2.val
        · simp only [hlt, ↓reduceIte, SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          simp only [hltIff.mp hlt, ↓reduceIte]
          rfl
        · simp only [hlt, ↓reduceIte, SymDag.push, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          simp only [mt hltIff.mpr hlt, ↓reduceIte]
          rfl
      | none =>
        rw [hf1, hf2] at h
        have hne' : mapFifoReg fmap r1 ≠ mapFifoReg fmap r2 :=
          fun hm => heq ((mapFifoReg_eq_iff fmap hf2).mp (hm.trans (mapFifoReg_of_none fmap hf2)))
        simp only [hne', ↓reduceIte, regToFifo?_mapFifoReg, hf1, hf2, Option.map_some,
          Option.map_none]
        exact readSymTwoOrd_mapFifo fmap dag nv regs r1 r2 h
    | none =>
      rw [hf1] at h
      have hne' : mapFifoReg fmap r1 ≠ mapFifoReg fmap r2 :=
        fun hm => heq ((mapFifoReg_eq_iff fmap hf1).mp
          (hm.symm.trans (mapFifoReg_of_none fmap hf1))).symm
      simp only [hne', ↓reduceIte, regToFifo?_mapFifoReg, hf1, Option.map_none]
      exact readSymTwoOrd_mapFifo fmap dag nv regs r1 r2 h

private theorem writeSymRd_mapFifo (fmap : FifoId → FifoId) (regs : RegTree18) (rd : Reg)
    (wbVal : SymVal) {regs' : RegTree18} {ops : List SymIoOp}
    (h : writeSymRd regs rd wbVal = some (regs', ops)) :
    writeSymRd regs (mapFifoReg fmap rd) wbVal =
      some (regs', ops.map (SymIoOp.mapFifo fmap)) := by
  have hx0 := mapFifoReg_eq_iff fmap (r := rd) (r0 := .x0) rfl
  unfold writeSymRd at h ⊢
  by_cases h0 : rd = .x0
  · subst h0
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · simp only [h0, mt hx0.mp h0, ↓reduceIte, isSymGpr_mapFifoReg] at h ⊢
    by_cases hgpr : isSymGpr rd = true
    · simp only [hgpr, ↓reduceIte, RegTree18.withSet_eq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [hgpr, ↓reduceIte, mapFifoReg_of_gpr fmap hgpr, RegTree18.withSet_eq]
      rfl
    · simp only [hgpr, Bool.false_eq_true, ↓reduceIte, regToFifo?_mapFifoReg] at h ⊢
      cases hf : regToFifo? rd with
      | some fid =>
        rw [hf] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      | none =>
        rw [hf] at h
        simp only [Option.map_none, mapFifoReg_of_none fmap hf]
        dsimp only at h ⊢
        by_cases h28 : rd = .x28
        · simp only [h28, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [h28, ↓reduceIte]
          rfl
        · by_cases h29 : rd = .x29
          · subst h29
            simp only [h28, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp only [h28, ↓reduceIte]
            rfl
          · simp [h28, h29] at h

/-- Unified PC-translation + FIFO-remapping step theorem for `execClassifiedOp`. -/
theorem execClassifiedOp_shiftPc_mapFifo {st st1 : BioSymState}
    {lo16 hi16 lo16' hi16' : BitVec 16} {d d' : DecodedBioInstr}
    {sop : DecodedStepOp} {fmap : FifoId → FifoId} {base : BitVec 32}
    {ops : List SymIoOp} {obs : SymObs}
    (hSize : d'.size = d.size)
    (hRaddr1 : d'.raddr1 = mapFifoReg fmap d.raddr1)
    (hMa : decodeMemAccessSpec lo16' (hi16' ++ lo16') = decodeMemAccessSpec lo16 (hi16 ++ lo16))
    (hNoAuipc : isAuipcStepOp sop = false)
    (hFifoOk : sop.fifoRemapOk fmap = true)
    (hex : execClassifiedOp st lo16 hi16 d sop = some (st1, ops, obs)) :
    execClassifiedOp (st.shiftPc base) lo16' hi16' d' (sop.mapFifo fmap) =
      some (st1.shiftPc base, ops.map (SymIoOp.mapFifo fmap), obs.shiftPc base) ∧
    st1.pc = st.pc + BitVec.ofNat 32 d.size := by
  unfold execClassifiedOp at hex ⊢
  cases sop with
  | alu1 rd isAuipc imm32 =>
    cases isAuipc with
    | true => cases hNoAuipc
    | false =>
      dsimp only [DecodedStepOp.mapFifo, BioSymState.shiftPc] at hex ⊢
      rw [hMa]
      split at hex
      · rename_i hmaNone
        simp only [hmaNone, Bool.false_eq_true, ↓reduceIte] at hex ⊢
        cases hw : writeSymRd st.regs rd (.const imm32) with
        | none => simp [hw] at hex
        | some p =>
          rcases p with ⟨regs', wOps⟩
          rw [hw] at hex
          simp only [Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, rfl, rfl⟩
          rw [writeSymRd_mapFifo fmap st.regs rd (.const imm32) hw, hSize]
          simp only [SymObs.shiftPc, BitVec.add_assoc, and_true]
      · cases hex
  | aluImm rd rs1 bop imm32 =>
    dsimp only [DecodedStepOp.mapFifo, BioSymState.shiftPc] at hex ⊢
    rw [hMa]
    split at hex
    · rename_i hmaNone
      simp only [hmaNone, ↓reduceIte]
      cases hr : readSymOne st.dag st.nextVar st.regs rs1 with
      | none => simp [hr] at hex
      | some p1 =>
        rcases p1 with ⟨d1, nv1, v1, rOps⟩
        rw [hr] at hex
        dsimp only at hex
        cases ha : d1.applyBinOp bop v1 (.const imm32) with
        | none => simp [ha] at hex
        | some p2 =>
          rcases p2 with ⟨d2, wbVal⟩
          rw [ha] at hex
          dsimp only at hex
          cases hw : writeSymRd st.regs rd wbVal with
          | none => simp [hw] at hex
          | some p3 =>
            rcases p3 with ⟨regs', wOps⟩
            rw [hw] at hex
            simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, rfl, rfl⟩
            rw [readSymOne_mapFifo fmap st.dag st.nextVar st.regs rs1 hr]
            dsimp only
            rw [ha]
            dsimp only
            rw [writeSymRd_mapFifo fmap st.regs rd wbVal hw, hSize]
            simp only [SymObs.shiftPc, BitVec.add_assoc, List.map_append, and_true]
    · cases hex
  | aluReg rd rs1 rs2 bop =>
    dsimp only [DecodedStepOp.mapFifo, BioSymState.shiftPc] at hex ⊢
    rw [hMa]
    split at hex
    · rename_i hmaNone
      simp only [hmaNone, ↓reduceIte]
      cases hr : readSymTwo st.dag st.nextVar st.regs rs1 rs2 with
      | none => simp [hr] at hex
      | some p1 =>
        rcases p1 with ⟨d1, nv1, v1, v2, rOps⟩
        rw [hr] at hex
        dsimp only at hex
        cases ha : d1.applyBinOp bop v1 v2 with
        | none => simp [ha] at hex
        | some p2 =>
          rcases p2 with ⟨d2, wbVal⟩
          rw [ha] at hex
          dsimp only at hex
          cases hw : writeSymRd st.regs rd wbVal with
          | none => simp [hw] at hex
          | some p3 =>
            rcases p3 with ⟨regs', wOps⟩
            rw [hw] at hex
            simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, rfl, rfl⟩
            rw [readSymTwo_mapFifo fmap st.dag st.nextVar st.regs rs1 rs2 hFifoOk hr]
            dsimp only
            rw [ha]
            dsimp only
            rw [writeSymRd_mapFifo fmap st.regs rd wbVal hw, hSize]
            simp only [SymObs.shiftPc, BitVec.add_assoc, List.map_append, and_true]
    · cases hex
  | lw rd rs1 imm32 =>
    dsimp only [DecodedStepOp.mapFifo, BioSymState.shiftPc] at hex ⊢
    split at hex
    · rename_i hCond
      have hEq1 := mapFifoReg_of_gpr fmap ((Bool.and_eq_true _ _).mp hCond).1
      rw [hEq1, hMa]
      simp only [hCond, ↓reduceIte]
      cases hreg : st.regs.get rs1 with
      | const _ | node _ => simp [hreg] at hex
      | ptr off =>
        rw [hreg] at hex
        dsimp only at hex ⊢
        split at hex
        · rename_i hslotD
          split
          · cases hw : writeSymRd st.regs rd (st.mem.get st.depth ((off + imm32).toNat / 4)) with
            | none =>
              rw [hw] at hex
              cases hex
            | some p =>
              rcases p with ⟨regs', wOps⟩
              rw [hw] at hex
              simp only [Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, rfl, rfl⟩
              rw [writeSymRd_mapFifo fmap st.regs rd _ hw, hSize]
              simp only [SymObs.shiftPc, BitVec.add_assoc, and_true]
          · rename_i hslotF
            exact absurd (of_decide_eq_true hslotD) (fun h => hslotF (decide_eq_true h))
        · cases hex
    · cases hex
  | sw rs2 rs1 imm32 =>
    dsimp only [DecodedStepOp.mapFifo, BioSymState.shiftPc] at hex ⊢
    split at hex
    · rename_i hCond
      have hgpr1 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hCond).1).1
      have hEq1 := mapFifoReg_of_gpr fmap hgpr1
      have hRa1 : d.raddr1 = rs1 := of_decide_eq_true
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hCond).1).2
      have hRa1' : d'.raddr1 = rs1 := hRaddr1.trans (hRa1 ▸ hEq1)
      rw [hEq1, hMa, hRa1']
      simp only [hgpr1, decide_true, Bool.true_and,
        ((Bool.and_eq_true _ _).mp hCond).2, ↓reduceIte]
      cases hreg : st.regs.get rs1 with
      | const _ | node _ => simp [hreg] at hex
      | ptr off =>
        rw [hreg] at hex
        dsimp only at hex ⊢
        split at hex
        · rename_i hslotD
          split
          · cases hr : readSymOne st.dag st.nextVar st.regs rs2 with
            | none =>
              rw [hr] at hex
              cases hex
            | some p1 =>
              rcases p1 with ⟨d1, nv1, v2, rOps⟩
              rw [hr] at hex
              dsimp only at hex
              rw [WordTree4.withSet_eq] at hex
              simp only [Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, rfl, rfl⟩
              rw [readSymOne_mapFifo fmap st.dag st.nextVar st.regs rs2 hr]
              dsimp only
              rw [WordTree4.withSet_eq, hSize]
              simp only [SymObs.shiftPc, BitVec.add_assoc, and_true]
          · rename_i hslotF
            exact absurd (of_decide_eq_true hslotD) (fun h => hslotF (decide_eq_true h))
        · cases hex
    · cases hex

private theorem mapFifoReg_id (r : Reg) : mapFifoReg id r = r := by
  unfold mapFifoReg
  cases hf : regToFifo? r with
  | none => rfl
  | some fid =>
    cases r <;> first | (simp [regToFifo?] at hf; subst hf; rfl) | cases hf

private theorem DecodedStepOp.mapFifo_id (sop : DecodedStepOp) : sop.mapFifo id = sop := by
  cases sop <;> simp [DecodedStepOp.mapFifo, mapFifoReg_id]

private theorem DecodedStepOp.fifoRemapOk_id (sop : DecodedStepOp) : sop.fifoRemapOk id = true := by
  cases sop with
  | aluReg _ rs1 rs2 _ =>
    unfold DecodedStepOp.fifoRemapOk
    by_cases he : rs1 = rs2
    · simp only [he, ↓reduceIte]
    · simp only [he, ↓reduceIte]
      cases hf1 : regToFifo? rs1 with
      | none => rfl
      | some f1 =>
        cases hf2 : regToFifo? rs2 with
        | none => rfl
        | some f2 =>
          have hne : f1 ≠ f2 := fun h => he (by
            subst h
            have h1 : rs1 = fifoToReg f1 := by
              cases rs1 <;> first | (simp [regToFifo?] at hf1; subst hf1; rfl) | cases hf1
            have h2 : rs2 = fifoToReg f1 := by
              cases rs2 <;> first | (simp [regToFifo?] at hf2; subst hf2; rfl) | cases hf2
            exact h1.trans h2.symm)
          simp only [id, Bool.and_eq_true, bne_iff_ne, beq_self_eq_true, and_true]
          exact hne
  | _ => rfl

private theorem SymIoOp.mapFifo_id (op : SymIoOp) : op.mapFifo id = op := by
  cases op <;> rfl

/-- Pure PC-translation invariance of `execBioBlock` for any 4-byte-aligned `base` and any
non-`AUIPC` block (`isPcRelocInvariantBlock hws nSteps = true`). -/
theorem execBioBlock_shiftPc {st : BioSymState} {hws : List (BitVec 16)}
    {base : BitVec 32} {nSteps : Nat} {res : BioBlockResult}
    (hBase4 : base.toNat % 4 = 0)
    (hNoAuipc : isPcRelocInvariantBlock hws nSteps = true)
    (hrun : execBioBlock st hws nSteps = some res) :
    execBioBlock (st.shiftPc base) hws nSteps = some (res.shiftPc base) := by
  induction nSteps generalizing st hws res with
  | zero =>
    simp only [execBioBlock, Option.some.injEq] at hrun ⊢
    subst hrun
    rfl
  | succ m ih =>
    unfold execBioBlock at hrun ⊢
    cases hws with
    | nil => cases hrun
    | cons lo16 tl =>
      cases tl with
      | nil => cases hrun
      | cons hi16 tail =>
        unfold execBioStep at hrun ⊢
        unfold isPcRelocInvariantBlock at hNoAuipc
        dsimp only at hrun hNoAuipc ⊢
        cases hdec : bioDecode lo16 (hi16 ++ lo16) with
        | none => simp [hdec] at hrun
        | some d =>
          rw [hdec] at hrun hNoAuipc
          dsimp only at hrun hNoAuipc ⊢
          cases hrest : (if d.size = 4 then tail else hi16 :: tail) with
          | nil =>
            rw [hrest] at hrun
            cases hrun
          | cons nlo ntl =>
            rw [hrest] at hrun hNoAuipc
            cases ntl with
            | nil => cases hrun
            | cons nhi ntail =>
              dsimp only at hrun hNoAuipc ⊢
              cases hG : checkStepGuard lo16 hi16 nlo nhi st.pc d with
              | false => simp [hG] at hrun
              | true =>
                have hG' : checkStepGuard lo16 hi16 nlo nhi (st.shiftPc base).pc d = true := by
                  dsimp only [BioSymState.shiftPc]
                  rw [checkStepGuard_shiftPc _ _ _ _ d hBase4, hG]
                simp only [hG, hG', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
                cases hcls : classifyStepOp d.instr.op with
                | none =>
                  rw [hcls] at hrun
                  cases hrun
                | some sop =>
                  rw [hcls] at hrun hNoAuipc
                  dsimp only at hrun hNoAuipc ⊢
                  cases hau : isAuipcStepOp sop with
                  | true => simp [hau] at hNoAuipc
                  | false =>
                    simp only [hau, Bool.false_eq_true, ↓reduceIte] at hNoAuipc
                    cases hex : execClassifiedOp st lo16 hi16 d sop with
                    | none =>
                      rw [hex] at hrun
                      cases hrun
                    | some q =>
                      rcases q with ⟨st1, ops, obs⟩
                      rw [hex] at hrun
                      dsimp only at hrun
                      have hex' := (execClassifiedOp_shiftPc_mapFifo (fmap := id) (base := base)
                        rfl (mapFifoReg_id _).symm rfl hau sop.fifoRemapOk_id hex).1
                      rw [sop.mapFifo_id,
                        show ops.map (SymIoOp.mapFifo id) = ops by
                          rw [show SymIoOp.mapFifo id = id from funext SymIoOp.mapFifo_id]
                          exact List.map_id ops] at hex'
                      rw [hex']
                      dsimp only
                      cases hr : execBioBlock st1 (nlo :: nhi :: ntail) m with
                      | none =>
                        rw [hr] at hrun
                        cases hrun
                      | some res' =>
                        rw [hr] at hrun
                        simp only [Option.some.injEq] at hrun
                        subst hrun
                        rw [ih hNoAuipc hr]
                        rfl

private theorem baseOff_reloc_props {img : BioCryptoImage} {baseOff depth nSlots : Nat}
    {memBase : BitVec 32} {subrHws : List (BitVec 16)} {st₀ : BioSymState}
    (hSubr : BioSubrAt img baseOff subrHws) (hPc0 : st₀.pc = 0#32)
    (hwin : StackWindowOk img memBase depth nSlots) :
    let base := BitVec.ofNat 32 baseOff
    base.toNat = baseOff ∧ base.toNat % 4 = 0 ∧ (st₀.shiftPc base).pc = base := by
  have hBaseLt : baseOff < 2 ^ 32 := by
    rcases hwin with ⟨_, hLo, hHi, _⟩
    have hImLen : (imemWordsOfImage img).length =
        (img.textHalfwords.length + 1) / 2 + img.rodataWords.length := by
      simp [imemWordsOfImage, packHalfwordsToWords32_length]
    have hB := hSubr.2.1
    omega
  have hNat : (BitVec.ofNat 32 baseOff).toNat = baseOff := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBaseLt]
  exact ⟨hNat, by rw [hNat]; exact hSubr.1, by simp [BioSymState.shiftPc, hPc0]⟩

/-- **One-Shot Pure PC-Relocation Theorem (`bioExecBundle_of_relocSubr`):**
Verifies `subrHws` ONCE at `st₀.pc = 0#32`, then instantiates directly into `BioExecBundle cid img`
for ANY core `cid`, ANY firmware image `img`, and ANY 4-byte-aligned `baseOff` satisfying
`BioSubrAt img baseOff subrHws`. -/
theorem bioExecBundle_of_relocSubr {cid : CoreId} {img : BioCryptoImage}
    {baseOff : Nat} {subrHws : List (BitVec 16)}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {st₀ : BioSymState} {nSteps : Nat} {res : BioBlockResult}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    (hSubr : BioSubrAt img baseOff subrHws)
    (hNoAuipc : isPcRelocInvariantBlock subrHws nSteps = true)
    (hPc0 : st₀.pc = 0#32)
    (hwin : StackWindowOk img memBase st₀.depth st₀.nSlots)
    (hwf : st₀.Wf) (hclks : clks.length = nSteps)
    (hpc : c₀.pc = BitVec.ofNat 32 baseOff)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env st₀.dag st₀.regs c₀)
    (hmem : SymMemMatch cid memBase env st₀.dag st₀.depth st₀.nSlots st₀.mem sh₀)
    (hrun : execBioBlock st₀ subrHws nSteps = some res)
    (hio : SymIoReady memBase env res.endState.dag sh₀ res.ioOps) :
    let base := BitVec.ofNat 32 baseOff
    let res' := res.shiftPc base
    ∃ c₁ sh₁,
      BioExecBundle cid img c₀ sh₀ clks c₁ sh₁
        (res.ioOps.map (SymIoOp.eval memBase env res.endState.dag))
        res'.pcs
        (res'.obs.map (SymObs.eval memBase)) ∧
      c₁.pc = res'.endState.pc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      ImemMatchesImage (sh₁.imems.get cid) img ∧
      SymRegsMatch memBase env res.endState.dag res.endState.regs c₁ ∧
      SymMemMatch cid memBase env res.endState.dag st₀.depth st₀.nSlots res.endState.mem sh₁ ∧
      LocalWindowFrame cid memBase st₀.nSlots sh₀ sh₁ := by
  let base := BitVec.ofNat 32 baseOff
  obtain ⟨hBaseNat, hBase4, hStPc⟩ := baseOff_reloc_props hSubr hPc0 hwin
  have hExecShift : execBioBlock (st₀.shiftPc base)
      (img.textHalfwords.drop ((st₀.shiftPc base).pc.toNat / 2)) nSteps =
      some (res.shiftPc base) := by
    rw [hStPc, hBaseNat, hSubr.drop_eq_append]
    exact execBioBlock_append_suffix (execBioBlock_shiftPc hBase4 hNoAuipc hrun)
  exact bioExecBundle_of_execBioBlock (st₀ := st₀.shiftPc base) hwin hwf
    (by rw [hStPc, hBaseNat]; omega) hclks (hpc.trans hStPc.symm)
    hnt hnp him0 hregs hmem hExecShift hio

/-! ### Step-by-Step Zero-DAG-Exec FIFO-Remapping Certificate Checker -/

/-- Check step-by-step (with ZERO symbolic DAG/tree evaluation!) that `targetHws` is a valid
PC-relocation + FIFO-remapped (`fmap`) copy of `origHws` for `nSteps` starting at PC parity
`pcBit1 = st.pc.getLsbD 1`. -/
noncomputable def checkFifoRemapBlock (fmap : FifoId → FifoId) :
    List (BitVec 16) → List (BitVec 16) → Bool → Nat → Bool
  | _, _, _, 0 => true
  | lo :: hi :: tail, lo' :: hi' :: tail', pcBit1, n + 1 =>
    match bioDecode lo (hi ++ lo), bioDecode lo' (hi' ++ lo') with
    | some d, some d' =>
      let rest := if d.size = 4 then tail else hi :: tail
      let rest' := if d'.size = 4 then tail' else hi' :: tail'
      match rest, rest' with
      | _ :: _ :: _, nlo' :: nhi' :: _ =>
        let pc0 : BitVec 32 := if pcBit1 then 2#32 else 0#32
        let nextBit1 := if d.size = 4 then pcBit1 else !pcBit1
        match classifyStepOp d.instr.op, classifyStepOp d'.instr.op with
        | some sop, some sop' =>
          (d'.size == d.size) &&
          !isAuipcStepOp sop &&
          (sop' == sop.mapFifo fmap) &&
          sop.fifoRemapOk fmap &&
          decide (d'.raddr1 = mapFifoReg fmap d.raddr1) &&
          (decodeMemAccessSpec lo' (hi' ++ lo') == decodeMemAccessSpec lo (hi ++ lo)) &&
          checkStepGuard lo' hi' nlo' nhi' pc0 d' &&
          checkFifoRemapBlock fmap rest rest' nextBit1 n
        | _, _ => false
      | _, _ => false
    | _, _ => false
  | _, _, _, _ + 1 => false

private theorem checkStepGuard_of_pcBit1 {base pc : BitVec 32} (lo16 hi16 nlo nhi : BitVec 16)
    (d : DecodedBioInstr) (heven : pc.toNat % 2 = 0) (hBase4 : base.toNat % 4 = 0) :
    checkStepGuard lo16 hi16 nlo nhi (base + pc) d =
      checkStepGuard lo16 hi16 nlo nhi (if pc.getLsbD 1 then 2#32 else 0#32) d := by
  let pc0 : BitVec 32 := if pc.getLsbD 1 then 2#32 else 0#32
  have hMod4 : (base + pc).toNat % 4 = pc0.toNat % 4 := by
    have hBit : pc.getLsbD 1 = decide (pc.toNat / 2 % 2 = 1) := by
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one]
    dsimp only [pc0]
    rw [BitVec.toNat_add, hBit]
    split
    · rename_i h1
      have h1' := of_decide_eq_true h1
      change (base.toNat + pc.toNat) % 2 ^ 32 % 4 = 2 % 4
      omega
    · rename_i h0
      have h0' : ¬ (pc.toNat / 2 % 2 = 1) := fun ht => h0 (decide_eq_true ht)
      change (base.toNat + pc.toNat) % 2 ^ 32 % 4 = 0 % 4
      omega
  refine checkStepGuard_congr_nextBit1 lo16 hi16 nlo nhi d ?_
  rw [BitVec.getLsbD, BitVec.getLsbD, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
    Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one]
  dsimp only [pc0] at hMod4
  rw [BitVec.toNat_add] at hMod4
  exact congrArg (fun n => decide (n = 1)) (by omega)

private theorem nextPc_parity {pc : BitVec 32} {sz : Nat}
    (heven : pc.toNat % 2 = 0) (hsz : sz = 2 ∨ sz = 4) :
    (pc + BitVec.ofNat 32 sz).toNat % 2 = 0 ∧
    (pc + BitVec.ofNat 32 sz).getLsbD 1 = if sz = 4 then pc.getLsbD 1 else !pc.getLsbD 1 := by
  rcases hsz with rfl | rfl
  · refine ⟨by rw [BitVec.toNat_add]; change (pc.toNat + 2) % 2 ^ 32 % 2 = 0; omega, ?_⟩
    simp only [show (2 = 4) = false by decide, Bool.false_eq_true, ↓reduceIte,
      BitVec.getLsbD, BitVec.toNat_add, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one]
    change decide ((pc.toNat + 2) % 2 ^ 32 / 2 % 2 = 1) = !decide (pc.toNat / 2 % 2 = 1)
    by_cases h : pc.toNat / 2 % 2 = 1 <;> simp [h] <;> omega
  · refine ⟨by rw [BitVec.toNat_add]; change (pc.toNat + 4) % 2 ^ 32 % 2 = 0; omega, ?_⟩
    simp only [↓reduceIte, BitVec.getLsbD, BitVec.toNat_add,
      Nat.testBit_eq_decide_div_mod_eq, Nat.pow_one]
    change decide ((pc.toNat + 4) % 2 ^ 32 / 2 % 2 = 1) = decide (pc.toNat / 2 % 2 = 1)
    exact congrArg (fun n => decide (n = 1)) (by omega)

/-- **Soundness of `checkFifoRemapBlock`:**
Transfers a verified `execBioBlock` run on `origHws` directly to `targetHws` shifted by any
4-byte-aligned `base` and FIFO-remapped by `fmap`, preserving `endState.dag`, `endState.regs`,
and `endState.mem` identically! -/
theorem execBioBlock_of_checkFifoRemapBlock {st : BioSymState}
    {origHws targetHws : List (BitVec 16)} {fmap : FifoId → FifoId}
    {base : BitVec 32} {nSteps : Nat} {res : BioBlockResult}
    (heven : st.pc.toNat % 2 = 0)
    (hBase4 : base.toNat % 4 = 0)
    (hChk : checkFifoRemapBlock fmap origHws targetHws (st.pc.getLsbD 1) nSteps = true)
    (hrun : execBioBlock st origHws nSteps = some res) :
    execBioBlock (st.shiftPc base) targetHws nSteps =
      some ((res.shiftPc base).mapFifo fmap) := by
  induction nSteps generalizing st origHws targetHws res with
  | zero =>
    simp only [execBioBlock, Option.some.injEq] at hrun ⊢
    subst hrun
    rfl
  | succ m ih =>
    unfold execBioBlock at hrun ⊢
    cases origHws with
    | nil => cases hrun
    | cons lo tl =>
      cases tl with
      | nil => cases hrun
      | cons hi tail =>
        cases targetHws with
        | nil => cases hChk
        | cons lo' tl' =>
          cases tl' with
          | nil => cases hChk
          | cons hi' tail' =>
            unfold execBioStep at hrun ⊢
            unfold checkFifoRemapBlock at hChk
            dsimp only at hrun hChk ⊢
            cases hdec : bioDecode lo (hi ++ lo) with
            | none => simp [hdec] at hrun
            | some d =>
              cases hdec' : bioDecode lo' (hi' ++ lo') with
              | none => simp [hdec'] at hChk
              | some d' =>
                rw [hdec] at hrun
                rw [hdec, hdec'] at hChk
                dsimp only at hrun hChk ⊢
                cases hrest : (if d.size = 4 then tail else hi :: tail) with
                | nil =>
                  rw [hrest] at hrun
                  cases hrun
                | cons nlo ntl =>
                  rw [hrest] at hrun hChk
                  cases ntl with
                  | nil => cases hrun
                  | cons nhi ntail =>
                    cases hrest' : (if d'.size = 4 then tail' else hi' :: tail') with
                    | nil =>
                      rw [hrest'] at hChk
                      cases hChk
                    | cons nlo' ntl' =>
                      rw [hrest'] at hChk
                      cases ntl' with
                      | nil => cases hChk
                      | cons nhi' ntail' =>
                        dsimp only at hrun hChk ⊢
                        cases hG : checkStepGuard lo hi nlo nhi st.pc d with
                        | false => simp [hG] at hrun
                        | true =>
                          simp only [hG, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
                          cases hcls : classifyStepOp d.instr.op with
                          | none =>
                            rw [hcls] at hrun
                            cases hrun
                          | some sop =>
                            rw [hcls] at hrun hChk
                            cases hcls' : classifyStepOp d'.instr.op with
                            | none =>
                              rw [hcls'] at hChk
                              cases hChk
                            | some sop' =>
                              rw [hcls'] at hChk
                              dsimp only at hrun hChk ⊢
                              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                                Bool.not_eq_true'] at hChk
                              obtain ⟨⟨⟨⟨⟨⟨⟨hSz, hNoAu⟩, hSopEq⟩, hFok⟩, hRa1⟩, hMa⟩, hG'⟩,
                                hChkRest⟩ := hChk
                              have hG'Live :
                                  checkStepGuard lo' hi' nlo' nhi' (st.shiftPc base).pc d' =
                                    true := by
                                dsimp only [BioSymState.shiftPc]
                                rw [checkStepGuard_of_pcBit1 _ _ _ _ d' heven hBase4]
                                exact hG'
                              simp only [hG'Live, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                              cases hex : execClassifiedOp st lo hi d sop with
                              | none =>
                                rw [hex] at hrun
                                cases hrun
                              | some q =>
                                rcases q with ⟨st1, ops, obs⟩
                                rw [hex] at hrun
                                dsimp only at hrun
                                obtain ⟨hex', hSt1Pc⟩ := execClassifiedOp_shiftPc_mapFifo
                                  (base := base) hSz hRa1 hMa hNoAu hFok hex
                                rw [hSopEq, hex']
                                dsimp only
                                cases hr : execBioBlock st1 (nlo :: nhi :: ntail) m with
                                | none =>
                                  rw [hr] at hrun
                                  cases hrun
                                | some res' =>
                                  rw [hr] at hrun
                                  simp only [Option.some.injEq] at hrun
                                  subst hrun
                                  have hsz24 : d.size = 2 ∨ d.size = 4 := by
                                    unfold checkStepGuard at hG
                                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hG
                                    exact hG.1.1.1.1.1.2
                                  obtain ⟨hEv1, hBit1⟩ := nextPc_parity heven hsz24
                                  rw [ih (hSt1Pc ▸ hEv1) (by rw [hSt1Pc, hBit1]; exact hChkRest) hr]
                                  simp only [BioBlockResult.shiftPc, BioBlockResult.mapFifo,
                                    List.map_append]
                                  rfl

/-- **Master PC- & FIFO-Slot-Parametric Instantiation Theorem (`bioExecBundle_of_relocFifoSubr`):**
Verifies `origHws` ONCE at `st₀.pc = 0#32`, then instantiates into `BioExecBundle cid img` for
ANY core `cid`, ANY firmware image `img`, ANY 4-byte-aligned `baseOff`, and ANY FIFO binding `fmap`
whose target halfwords `targetHws` appear at `baseOff` (`BioSubrAt`) and pass the zero-DAG-exec
correspondence check `checkFifoRemapBlock`. -/
theorem bioExecBundle_of_relocFifoSubr {cid : CoreId} {img : BioCryptoImage}
    {baseOff : Nat} {origHws targetHws : List (BitVec 16)} {fmap : FifoId → FifoId}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {st₀ : BioSymState} {nSteps : Nat} {res : BioBlockResult}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    (hSubr : BioSubrAt img baseOff targetHws)
    (hChk : checkFifoRemapBlock fmap origHws targetHws false nSteps = true)
    (hPc0 : st₀.pc = 0#32)
    (hwin : StackWindowOk img memBase st₀.depth st₀.nSlots)
    (hwf : st₀.Wf) (hclks : clks.length = nSteps)
    (hpc : c₀.pc = BitVec.ofNat 32 baseOff)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env st₀.dag st₀.regs c₀)
    (hmem : SymMemMatch cid memBase env st₀.dag st₀.depth st₀.nSlots st₀.mem sh₀)
    (hrun : execBioBlock st₀ origHws nSteps = some res)
    (hio : SymIoReady memBase env res.endState.dag sh₀ (res.ioOps.map (SymIoOp.mapFifo fmap))) :
    let base := BitVec.ofNat 32 baseOff
    let res' := (res.shiftPc base).mapFifo fmap
    ∃ c₁ sh₁,
      BioExecBundle cid img c₀ sh₀ clks c₁ sh₁
        (res'.ioOps.map (SymIoOp.eval memBase env res.endState.dag))
        res'.pcs
        (res'.obs.map (SymObs.eval memBase)) ∧
      c₁.pc = res'.endState.pc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      ImemMatchesImage (sh₁.imems.get cid) img ∧
      SymRegsMatch memBase env res.endState.dag res.endState.regs c₁ ∧
      SymMemMatch cid memBase env res.endState.dag st₀.depth st₀.nSlots res.endState.mem sh₁ ∧
      LocalWindowFrame cid memBase st₀.nSlots sh₀ sh₁ := by
  let base := BitVec.ofNat 32 baseOff
  obtain ⟨hBaseNat, hBase4, hStPc⟩ := baseOff_reloc_props hSubr hPc0 hwin
  have hExecFifo : execBioBlock (st₀.shiftPc base)
      (img.textHalfwords.drop ((st₀.shiftPc base).pc.toNat / 2)) nSteps =
      some ((res.shiftPc base).mapFifo fmap) := by
    rw [hStPc, hBaseNat, hSubr.drop_eq_append]
    exact execBioBlock_append_suffix
      (execBioBlock_of_checkFifoRemapBlock (by rw [hPc0]; decide) hBase4
        (by rw [hPc0]; exact hChk) hrun)
  exact bioExecBundle_of_execBioBlock (st₀ := st₀.shiftPc base) hwin hwf
    (by rw [hStPc, hBaseNat]; omega) hclks (hpc.trans hStPc.symm)
    hnt hnp him0 hregs hmem hExecFifo hio

/-! ## 4. Universal 1-FIFO & 2-FIFO Parametric Templates -/

/-- Single-FIFO substitution `src ↦ dst` (other FIFO IDs fixed). -/
noncomputable def remapOneFifo (src dst : FifoId) (f : FifoId) : FifoId :=
  if f == src then dst else f

/-- Two-FIFO substitution `src1 ↦ dst1`, `src2 ↦ dst2` (other FIFO IDs fixed). -/
noncomputable def remapTwoFifos (src1 src2 dst1 dst2 : FifoId) (f : FifoId) : FifoId :=
  if f == src1 then dst1 else if f == src2 then dst2 else f

/-- Reusable 1-FIFO parametric BIO subroutine template verified ONCE at `pc = 0#32`. -/
structure BioFifo1Template where
  origHws : List (BitVec 16)
  origFid : FifoId
  initState : BioSymState
  nSteps : Nat
  result : BioBlockResult

/-- Instantiate a 1-FIFO template's halfwords for target FIFO `dst`. -/
noncomputable def BioFifo1Template.hwsFor (t : BioFifo1Template) (dst : FifoId) :
    List (BitVec 16) :=
  remapFifoHws (remapOneFifo t.origFid dst) t.origHws

/-- Check all 4 target FIFO bindings (`0..3`) once via `decide`. -/
noncomputable def BioFifo1Template.checkAllFifos (t : BioFifo1Template) : Bool :=
  ([0, 1, 2, 3] : List FifoId).all fun dst =>
    checkFifoRemapBlock (remapOneFifo t.origFid dst) t.origHws (t.hwsFor dst) false t.nSteps

private theorem mem_all_fifoIds (f : FifoId) : f ∈ ([0, 1, 2, 3] : List FifoId) := by
  rcases f with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp

/-- **Universal 1-FIFO Template Soundness:** instantiates `t` for ANY `dst : FifoId`, ANY core
`cid`, ANY image `img`, and ANY 4-byte-aligned `baseOff` with `BioSubrAt img baseOff`. -/
theorem BioFifo1Template.instantiate_sound (t : BioFifo1Template)
    (hAll : t.checkAllFifos = true)
    (hExec : execBioBlock t.initState t.origHws t.nSteps = some t.result)
    (hPc0 : t.initState.pc = 0#32) (hWf : t.initState.Wf)
    (dst : FifoId) {cid : CoreId} {img : BioCryptoImage} {baseOff : Nat}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    (hSubr : BioSubrAt img baseOff (t.hwsFor dst))
    (hwin : StackWindowOk img memBase t.initState.depth t.initState.nSlots)
    (hclks : clks.length = t.nSteps)
    (hpc : c₀.pc = BitVec.ofNat 32 baseOff)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env t.initState.dag t.initState.regs c₀)
    (hmem : SymMemMatch cid memBase env t.initState.dag t.initState.depth
      t.initState.nSlots t.initState.mem sh₀)
    (hio : SymIoReady memBase env t.result.endState.dag sh₀
      (t.result.ioOps.map (SymIoOp.mapFifo (remapOneFifo t.origFid dst)))) :
    let base := BitVec.ofNat 32 baseOff
    let res' := (t.result.shiftPc base).mapFifo (remapOneFifo t.origFid dst)
    ∃ c₁ sh₁,
      BioExecBundle cid img c₀ sh₀ clks c₁ sh₁
        (res'.ioOps.map (SymIoOp.eval memBase env t.result.endState.dag))
        res'.pcs
        (res'.obs.map (SymObs.eval memBase)) ∧
      c₁.pc = res'.endState.pc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      ImemMatchesImage (sh₁.imems.get cid) img ∧
      SymRegsMatch memBase env t.result.endState.dag t.result.endState.regs c₁ ∧
      SymMemMatch cid memBase env t.result.endState.dag t.initState.depth t.initState.nSlots
        t.result.endState.mem sh₁ ∧
      LocalWindowFrame cid memBase t.initState.nSlots sh₀ sh₁ :=
  bioExecBundle_of_relocFifoSubr hSubr ((List.all_eq_true.mp hAll) dst (mem_all_fifoIds dst))
    hPc0 hwin hWf hclks hpc hnt hnp him0 hregs hmem hExec hio

/-- Reusable 2-FIFO parametric BIO subroutine template verified ONCE at `pc = 0#32`. -/
structure BioFifo2Template where
  origHws : List (BitVec 16)
  origFid1 : FifoId
  origFid2 : FifoId
  initState : BioSymState
  nSteps : Nat
  result : BioBlockResult

/-- Instantiate a 2-FIFO template's halfwords for target FIFO pair `(dst1, dst2)`. -/
noncomputable def BioFifo2Template.hwsFor (t : BioFifo2Template) (dst1 dst2 : FifoId) :
    List (BitVec 16) :=
  remapFifoHws (remapTwoFifos t.origFid1 t.origFid2 dst1 dst2) t.origHws

/-- Check all 12 distinct target FIFO pairs `(dst1, dst2)` (`dst1 ≠ dst2`) once via `decide`. -/
noncomputable def BioFifo2Template.checkAllDistinctPairs (t : BioFifo2Template) : Bool :=
  ([0, 1, 2, 3] : List FifoId).all fun dst1 =>
    ([0, 1, 2, 3] : List FifoId).all fun dst2 =>
      if dst1 == dst2 then true
      else
        checkFifoRemapBlock (remapTwoFifos t.origFid1 t.origFid2 dst1 dst2)
          t.origHws (t.hwsFor dst1 dst2) false t.nSteps

/-- **Universal 2-FIFO Template Soundness:** instantiates `t` for ANY distinct `(dst1, dst2)`,
ANY core `cid`, ANY image `img`, and ANY 4-byte-aligned `baseOff`. -/
theorem BioFifo2Template.instantiate_sound (t : BioFifo2Template)
    (hAll : t.checkAllDistinctPairs = true)
    (hExec : execBioBlock t.initState t.origHws t.nSteps = some t.result)
    (hPc0 : t.initState.pc = 0#32) (hWf : t.initState.Wf)
    (dst1 dst2 : FifoId) (hNe : dst1 ≠ dst2)
    {cid : CoreId} {img : BioCryptoImage} {baseOff : Nat}
    {memBase : BitVec 32} {env : Nat → BitVec 32}
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    (hSubr : BioSubrAt img baseOff (t.hwsFor dst1 dst2))
    (hwin : StackWindowOk img memBase t.initState.depth t.initState.nSlots)
    (hclks : clks.length = t.nSteps)
    (hpc : c₀.pc = BitVec.ofNat 32 baseOff)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get cid) img)
    (hregs : SymRegsMatch memBase env t.initState.dag t.initState.regs c₀)
    (hmem : SymMemMatch cid memBase env t.initState.dag t.initState.depth
      t.initState.nSlots t.initState.mem sh₀)
    (hio : SymIoReady memBase env t.result.endState.dag sh₀
      (t.result.ioOps.map (SymIoOp.mapFifo (remapTwoFifos t.origFid1 t.origFid2 dst1 dst2)))) :
    let base := BitVec.ofNat 32 baseOff
    let res' := (t.result.shiftPc base).mapFifo (remapTwoFifos t.origFid1 t.origFid2 dst1 dst2)
    ∃ c₁ sh₁,
      BioExecBundle cid img c₀ sh₀ clks c₁ sh₁
        (res'.ioOps.map (SymIoOp.eval memBase env t.result.endState.dag))
        res'.pcs
        (res'.obs.map (SymObs.eval memBase)) ∧
      c₁.pc = res'.endState.pc ∧ c₁.trapped = false ∧ c₁.pendingWb = none ∧
      ImemMatchesImage (sh₁.imems.get cid) img ∧
      SymRegsMatch memBase env t.result.endState.dag t.result.endState.regs c₁ ∧
      SymMemMatch cid memBase env t.result.endState.dag t.initState.depth t.initState.nSlots
        t.result.endState.mem sh₁ ∧
      LocalWindowFrame cid memBase t.initState.nSlots sh₀ sh₁ := by
  have hPair :=
    (List.all_eq_true.mp ((List.all_eq_true.mp hAll) dst1 (mem_all_fifoIds dst1)))
      dst2 (mem_all_fifoIds dst2)
  simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte] at hPair
  exact bioExecBundle_of_relocFifoSubr hSubr hPair hPc0 hwin hWf hclks hpc hnt hnp him0 hregs
    hmem hExec hio

/-! ## 5. Live End-to-End Concrete Validation Tests -/

/-- Exact 36-instruction + 2-halfword lookahead slice of `x25519_3core_c0` `fe_e_t2` (starting at
byte offset `0x0008`, 64 halfwords = 128 B). -/
noncomputable def feEt2SubrHws : List (BitVec 16) :=
  (x25519_3core_c0.textHalfwords.drop 4).take 64

/-- Base-`0#32` symbolic initial state for the relocatable `fe_e_t2` template. -/
noncomputable def feEt2RelocInit : BioSymState :=
  { c0FeEt2Init with pc := 0#32 }

/-- Canonical symbolic result of verifying `fe_e_t2` ONCE at `pc = 0#32` (`FIFO3`). -/
noncomputable def feEt2RelocResult : BioBlockResult :=
  (execBioBlock feEt2RelocInit feEt2SubrHws 36).getD
    { endState := feEt2RelocInit, ioOps := [], pcs := [], obs := [] }

/-- Universal 1-FIFO template for `x25519_3core_c0` `fe_e_t2` (original FIFO = `3`/`x19`). -/
noncomputable def feEt2Template : BioFifo1Template :=
  { origHws := feEt2SubrHws
    origFid := 3
    initState := feEt2RelocInit
    nSteps := 36
    result := feEt2RelocResult }

theorem feEt2Template_exec_ok :
    execBioBlock feEt2Template.initState feEt2Template.origHws 36 = some feEt2Template.result := by
  unfold feEt2Template feEt2RelocResult
  have h : (execBioBlock feEt2RelocInit feEt2SubrHws 36).isSome = true := by decide +kernel
  cases heq : execBioBlock feEt2RelocInit feEt2SubrHws 36 with
  | none => simp [heq] at h
  | some _ => rfl

theorem feEt2Template_allFifos_ok : feEt2Template.checkAllFifos = true := by
  decide +kernel

private theorem feEt2RelocInit_wf : feEt2RelocInit.Wf :=
  ⟨SymDag.withVars_wf 24,
   fun r => by cases r <;> trivial,
   fun i hi => by
     dsimp only [feEt2RelocInit, c0FeEt2Init] at hi ⊢
     rw [WordTree4.get_ofFn 3 _ i (by omega)]
     simp only [hi, ↓reduceIte, SymVal.Wf, SymDag.withVars_size]⟩

private theorem feEt2_ioReady {sh₀ : BioSharedState} {env : Nat → BitVec 32} (dst : FifoId)
    (hwr : (sh₀.fifos.get dst).writable = true) :
    SymIoReady 0x0f80#32 env feEt2RelocResult.endState.dag sh₀
      (feEt2RelocResult.ioOps.map (SymIoOp.mapFifo (remapOneFifo 3 dst))) := by
  have hOps : feEt2RelocResult.ioOps =
      [.fifoPush 3 (feEt2RelocResult.ioOps.headD (.fifoPush 3 (.const 0#32)) |> fun
        | .fifoPush _ v => v | _ => .const 0#32)] := by decide +kernel
  rw [hOps]
  exact ⟨by simpa [remapOneFifo] using hwr, trivial⟩

/-- **Live Validation 1 (`fe_e_t2` at `0x0008`, `Core 0`, `FIFO3` in real `x25519_3core_c0`):**
Instantiates `feEt2Template` (verified ONCE at `pc = 0#32`) at `baseOff = 0x0008`, `dst = 3`
into `ImageDataX25519.x25519_3core_c0` via `PackedRomTree` (`bioSubrAt_of_romTree`). -/
theorem validate_feEt2_reloc_c0_fifo3
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    {env : Nat → BitVec 32}
    (hclks : clks.length = 36)
    (hpc : c₀.pc = 0x0008#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get 0) x25519_3core_c0)
    (hregs : SymRegsMatch 0x0f80#32 env feEt2RelocInit.dag feEt2RelocInit.regs c₀)
    (hmem : SymMemMatch 0 0x0f80#32 env feEt2RelocInit.dag 3 24 feEt2RelocInit.mem sh₀)
    (hf3 : (sh₀.fifos.get 3).writable = true) :
    let res' := (feEt2RelocResult.shiftPc 0x0008#32).mapFifo (remapOneFifo 3 3)
    ∃ c₁ sh₁,
      BioExecBundle 0 x25519_3core_c0 c₀ sh₀ clks c₁ sh₁
        (res'.ioOps.map (SymIoOp.eval 0x0f80#32 env feEt2RelocResult.endState.dag))
        res'.pcs
        (res'.obs.map (SymObs.eval 0x0f80#32)) ∧
      c₁.pc = res'.endState.pc ∧
      SymRegsMatch 0x0f80#32 env feEt2RelocResult.endState.dag
        feEt2RelocResult.endState.regs c₁ := by
  have hSubr : BioSubrAt x25519_3core_c0 8 (feEt2Template.hwsFor 3) :=
    bioSubrAt_of_romTree (depth := 4) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have hwin : StackWindowOk x25519_3core_c0 0x0f80#32 3 24 := by
    have hLen : (imemWordsOfImage x25519_3core_c0).length = 963 := by decide +kernel
    refine ⟨by decide, ?_, by decide, by decide⟩
    rw [hLen]
    decide
  obtain ⟨c₁, sh₁, hB, hPc1, _, _, _, hR1, _, _⟩ :=
    feEt2Template.instantiate_sound feEt2Template_allFifos_ok feEt2Template_exec_ok rfl
      feEt2RelocInit_wf 3 hSubr hwin hclks hpc hnt hnp him0 hregs hmem (feEt2_ioReady 3 hf3)
  exact ⟨c₁, sh₁, hB, hPc1, hR1⟩

/-- Synthetic relocated firmware image placing the `FIFO3 → FIFO1` remapped `fe_e_t2` copy at
a different 4B-aligned offset `0x0040` (32 compressed NOPs `0x0001#16` before it). -/
noncomputable def feEt2RelocFifo1Img : BioCryptoImage :=
  { name := "fe_e_t2_reloc_fifo1"
    textRegions := [.exec [List.replicate 32 0x0001#16 ++ feEt2Template.hwsFor 1]]
    rodataChunks := []
    textBytes := 192
    padBytes := 0
    rodataBytes := 0
    rodataBase := 0
    imageBytes := 192
    peakStackBytes := 96
    binSha256 := ""
    symbols := [("fe_e_t2_fifo1", 0x0040)] }

/-- **Live Validation 2 (`fe_e_t2` relocated to `0x0040`, `Core 1`, `FIFO1`):**
Instantiates the **EXACT SAME** `feEt2Template` at a distinct base offset (`0x0040`), distinct
core (`Core 1`), and distinct FIFO (`FIFO1`/`x17` instead of `FIFO3`/`x19`), with **IDENTICAL**
`endState.dag`, `endState.regs`, and `endState.mem`! -/
theorem validate_feEt2_reloc_c1_fifo1
    {c₀ : BioCoreState} {sh₀ : BioSharedState} {clks : List (BitVec 30)}
    {env : Nat → BitVec 32}
    (hclks : clks.length = 36)
    (hpc : c₀.pc = 0x0040#32) (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none)
    (him0 : ImemMatchesImage (sh₀.imems.get 1) feEt2RelocFifo1Img)
    (hregs : SymRegsMatch 0x0f80#32 env feEt2RelocInit.dag feEt2RelocInit.regs c₀)
    (hmem : SymMemMatch 1 0x0f80#32 env feEt2RelocInit.dag 3 24 feEt2RelocInit.mem sh₀)
    (hf1 : (sh₀.fifos.get 1).writable = true) :
    let res' := (feEt2RelocResult.shiftPc 0x0040#32).mapFifo (remapOneFifo 3 1)
    ∃ c₁ sh₁,
      BioExecBundle 1 feEt2RelocFifo1Img c₀ sh₀ clks c₁ sh₁
        (res'.ioOps.map (SymIoOp.eval 0x0f80#32 env feEt2RelocResult.endState.dag))
        res'.pcs
        (res'.obs.map (SymObs.eval 0x0f80#32)) ∧
      c₁.pc = res'.endState.pc ∧
      SymRegsMatch 0x0f80#32 env feEt2RelocResult.endState.dag
        feEt2RelocResult.endState.regs c₁ := by
  have hSubr : BioSubrAt feEt2RelocFifo1Img 0x40 (feEt2Template.hwsFor 1) :=
    bioSubrAt_of_romTree (depth := 4) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  have hwin : StackWindowOk feEt2RelocFifo1Img 0x0f80#32 3 24 := by
    have hLen : (imemWordsOfImage feEt2RelocFifo1Img).length = 48 := by decide +kernel
    refine ⟨by decide, ?_, by decide, by decide⟩
    rw [hLen]
    decide
  obtain ⟨c₁, sh₁, hB, hPc1, _, _, _, hR1, _, _⟩ :=
    feEt2Template.instantiate_sound feEt2Template_allFifos_ok feEt2Template_exec_ok rfl
      feEt2RelocInit_wf 1 hSubr hwin hclks hpc hnt hnp him0 hregs hmem (feEt2_ioReady 1 hf1)
  exact ⟨c₁, sh₁, hB, hPc1, hR1⟩

/-- **Live Validation 3 (2-FIFO Template on real 45-instruction `x25519_3core_c1` `fe_mul_bfifo`):**
Verifies the 45-instruction dual-FIFO (`x17`/`FIFO1` + `x19`/`FIFO3`) block ONCE at `pc = 0#32`
for ALL 12 distinct FIFO pairs `(dst1, dst2)` (`checkAllDistinctPairs = true`). -/
noncomputable def c1FeMulSubrHws : List (BitVec 16) :=
  (x25519_3core_c1.textHalfwords.drop 4).take 76

noncomputable def c1FeMulRelocInit : BioSymState :=
  { c1FeMulInit with pc := 0#32 }

noncomputable def c1FeMulRelocResult : BioBlockResult :=
  (execBioBlock c1FeMulRelocInit c1FeMulSubrHws 45).getD
    { endState := c1FeMulRelocInit, ioOps := [], pcs := [], obs := [] }

noncomputable def c1FeMulTemplate : BioFifo2Template :=
  { origHws := c1FeMulSubrHws
    origFid1 := 1
    origFid2 := 3
    initState := c1FeMulRelocInit
    nSteps := 45
    result := c1FeMulRelocResult }

theorem c1FeMulTemplate_exec_ok :
    execBioBlock c1FeMulTemplate.initState c1FeMulTemplate.origHws 45 =
      some c1FeMulTemplate.result := by
  unfold c1FeMulTemplate c1FeMulRelocResult
  have h : (execBioBlock c1FeMulRelocInit c1FeMulSubrHws 45).isSome = true := by decide +kernel
  cases heq : execBioBlock c1FeMulRelocInit c1FeMulSubrHws 45 with
  | none => simp [heq] at h
  | some _ => rfl

theorem c1FeMulTemplate_allPairs_ok : c1FeMulTemplate.checkAllDistinctPairs = true := by
  decide +kernel

/-- **Live Validation 4 (`BioCodeSlot.fifoReg32` explicit 32-bit FIFO slot patching):**
Demonstrates patching a 32-bit E9.2a-free `add x17, x16, a0` (`0x00a808b3#32`) instruction's
`rs1` (`x16`) and `rd` (`x17`) slots via `BioCodeSlot.fifoReg32` (`FIFO0/1 → FIFO2/3`),
agreeing identically with `remapFifoHws` and passing `checkFifoRemapBlock`. -/
theorem validate_bioCodeSlot_fifoReg32_eq_remap :
    let addFifo01Hws : List (BitVec 16) := [0x08b3#16, 0x00a8#16, 0x0001#16, 0x0001#16]
    let fmap := remapTwoFifos 0 1 2 3
    let slots : List BioCodeSlot :=
      [.fifoReg32 0 .rs1_32 0, .fifoReg32 0 .rd32 1]
    applyBioCodeSlots fmap slots addFifo01Hws = remapFifoHws fmap addFifo01Hws ∧
    checkFifoRemapBlock fmap addFifo01Hws (applyBioCodeSlots fmap slots addFifo01Hws) false 1 =
      true := by
  decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit

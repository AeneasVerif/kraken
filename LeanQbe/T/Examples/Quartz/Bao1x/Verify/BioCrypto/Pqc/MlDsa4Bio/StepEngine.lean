/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio.StepEval
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Soundness of the Reflective RV32IMC + BIO Step Engine (`MlDsa4Bio.StepEngine`)

Proves `evalDsaStep_sound`: every step accepted by `evalDsaStep` faithfully lifts to real
`BioIsa.stepCore`, `CoreObsExec` (exact `CoreIoExec` + exact `(pc, memAccess, status)`
`BioObsStep`), exact blocking behavior, `DsaSymMatches` preservation, and SRAM framing outside
`[minWrW .. maxWrW)` across ALL **76** 4-BIO ML-DSA binaries.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.OnlineS
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa1Bio

@[expose] public section

/-! ## 1. Pure ALU Soundness -/

private theorem evalDsaOp_alu_sound {img : BioCryptoImage} {minWrW maxWrW : Nat} {cid : CoreId}
    {s s' : DsaSymState} {io : DsaStepIo} {obs : BioObsStep} {popVal : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr} {op : DsaMiniOp}
    (hm : DsaSymMatches img minWrW maxWrW s c (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 s.pc)
    (hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = dsaImgHalfAt img s.pc)
    (hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = dsaImgWord32At img s.pc)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decNoGpio d = true)
    (hnextPc : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32))
    (hregsOk : op.regsOk = true) (hopEq : op.toBioOp? = some d.instr.op)
    (hmaSpec : decodeMemAccessSpec (dsaImgHalfAt img s.pc) (dsaImgWord32At img s.pc) =
      op.expectedMemSpec)
    (heval : evalDsaOp img minWrW maxWrW s ⟨s.pc, d.size, op⟩ popVal = some (s', io, obs))
    (hAlu : match op with
      | .lui _ _ | .auipc _ _ | .addi _ _ _ | .andi _ _ _ | .sltiu _ _ _
      | .srli _ _ _ | .slli _ _ _ | .add _ _ _ | .sub _ _ _ => True
      | _ => False) :
    DsaStepResult img minWrW maxWrW cid s' io obs c sh := by
  have hnextLt : (s.pc + d.size) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hmaNoneOf : op.expectedMemSpec = none → bioCoreMemAccess cid c sh = none := fun h => by
    unfold bioCoreMemAccess
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hfh, hfw, hmaSpec, h]
  have hUnVal : ∀ {rs : Reg} {f : BitVec 32 → BitVec 32}, rs.toNat < 16 →
      ∀ w, (s.getReg rs).map f = some w → f (c.regs.get rs) = w := by
    intro rs f hrs w hw
    cases hgr : s.getReg rs with
    | none =>
      rw [hgr] at hw
      cases hw
    | some rv =>
      rw [hgr] at hw
      simp only [Option.map_some, Option.some.injEq] at hw
      rw [← hw, hm.2.2.2.2.2.2.1 rs hrs rv hgr]
  have hBinVal : ∀ {r1 r2 : Reg} {f : BitVec 32 → BitVec 32 → BitVec 32},
      r1.toNat < 16 → r2.toNat < 16 →
      ∀ w, (match s.getReg r1, s.getReg r2 with
        | some v1, some v2 => some (f v1 v2) | _, _ => none) = some w →
      f (c.regs.get r1) (c.regs.get r2) = w := by
    intro r1 r2 f hr1 hr2 w hw
    cases hg1 : s.getReg r1 with
    | none =>
      rw [hg1] at hw
      cases hw
    | some v1 =>
      cases hg2 : s.getReg r2 with
      | none =>
        rw [hg1, hg2] at hw
        cases hw
      | some v2 =>
        rw [hg1, hg2] at hw
        rw [← Option.some.inj hw, hm.2.2.2.2.2.2.1 r1 hr1 v1 hg1,
          hm.2.2.2.2.2.2.1 r2 hr2 v2 hg2]
  cases op with
  | lui rd imm =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    rw [← hm.2.2.1]
    refine pure_step_pack hnt hnp hdec hng (c' := { writePureReg c rd
        (imm.toBitVec.setWidth 32 <<< 12) with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) })
      (fun e => ?_) (hmaNoneOf rfl) ?_
    · rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq,
        stepClean_lui cid c sh e rd imm d.size hregsOk.1 hregsOk.2, hnextPc]
    · exact dsaSymMatches_setPureOpt _ (fun _ h => Option.some.inj h) hm hregsOk.1 hregsOk.2 hnextLt
  | auipc rd imm =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    rw [← hm.2.2.1]
    refine pure_step_pack hnt hnp hdec hng
      (c' := { c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                      regs := c.regs.set rd (BitVec.ofNat 32 s.pc +
                        (imm.toBitVec.setWidth 32 <<< 12)) })
      (fun e => ?_) (hmaNoneOf rfl) ?_
    · rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq,
        stepClean_auipc cid c sh e rd imm d.size hregsOk.1 hregsOk.2, hnextPc, hpcAl]
    · exact dsaSymMatches_setRegOpt _ (fun _ h => by
        rw [← hm.2.2.1]
        exact Option.some.inj h) hm hregsOk.1 hregsOk.2 hnextLt
  | addi rd rs imm =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    rw [← hm.2.2.1]
    refine pure_step_pack hnt hnp hdec hng
      (c' := { writePureReg c rd (readPureReg c rs + imm.toBitVec.setWidth 32) with
               pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) })
      (fun e => ?_) (hmaNoneOf rfl) ?_
    · rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq,
        stepClean_addi cid c sh e rd rs imm d.size hregsOk.1.1 hregsOk.1.2 hregsOk.2, hnextPc]
    · refine dsaSymMatches_setPureOpt _ (fun w hw => ?_) hm hregsOk.1.1 hregsOk.1.2 hnextLt
      cases hgr : s.getReg rs with
      | none =>
        rw [hgr] at hw
        cases hw
      | some rv =>
        rw [hgr] at hw
        simp only [Option.map_some, Option.some.injEq] at hw
        rw [← hw, dsaSymMatches_readPure hm hregsOk.2 hgr]
  | andi rd rs imm =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    rw [← hm.2.2.1]
    have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
        ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                  regs := c.regs.set rd (c.regs.get rs &&& imm.toBitVec.setWidth 32) },
         sh, .stepped) := fun e => by
      rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq,
        stepClean_andi cid c sh e rd rs imm d.size hregsOk.1.1 hregsOk.1.2 hregsOk.2, hnextPc]
    refine pure_step_pack hnt hnp hdec hng hst (hmaNoneOf rfl) ?_
    exact dsaSymMatches_setRegOpt _ (hUnVal hregsOk.2) hm hregsOk.1.1 hregsOk.1.2 hnextLt
  | sltiu rd rs imm =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    rw [← hm.2.2.1]
    have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
        ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                  regs := c.regs.set rd
                    (if (c.regs.get rs).ult (imm.toBitVec.setWidth 32) then 1#32 else 0#32) },
         sh, .stepped) := fun e => by
      rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq,
        stepClean_sltiu cid c sh e rd rs imm d.size hregsOk.1.1 hregsOk.1.2 hregsOk.2, hnextPc]
    refine pure_step_pack hnt hnp hdec hng hst (hmaNoneOf rfl) ?_
    exact dsaSymMatches_setRegOpt _ (hUnVal hregsOk.2) hm hregsOk.1.1 hregsOk.1.2 hnextLt
  | srli rd rs shamt =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
        ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                  regs := c.regs.set rd (c.regs.get rs >>> shamt) }, sh, .stepped) := fun e => by
      rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq]
      have hcl' := stepClean_shift_imm cid c sh e false rd rs shamt d.size
        hregsOk.1.1.1 hregsOk.1.1.2 hregsOk.1.2 hregsOk.2
      dsimp only at hcl'
      simp only [Bool.false_eq_true, ↓reduceIte] at hcl'
      rw [hnextPc] at hcl'
      exact hcl'
    rw [← hm.2.2.1]
    refine pure_step_pack hnt hnp hdec hng hst (hmaNoneOf rfl) ?_
    exact dsaSymMatches_setRegOpt _ (hUnVal hregsOk.1.2) hm hregsOk.1.1.1 hregsOk.1.1.2 hnextLt
  | slli rd rs shamt =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
        ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                  regs := c.regs.set rd (c.regs.get rs <<< shamt) }, sh, .stepped) := fun e => by
      rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq]
      have hcl' := stepClean_shift_imm cid c sh e true rd rs shamt d.size
        hregsOk.1.1.1 hregsOk.1.1.2 hregsOk.1.2 hregsOk.2
      dsimp only at hcl'
      simp only [↓reduceIte] at hcl'
      rw [hnextPc] at hcl'
      exact hcl'
    rw [← hm.2.2.1]
    refine pure_step_pack hnt hnp hdec hng hst (hmaNoneOf rfl) ?_
    exact dsaSymMatches_setRegOpt _ (hUnVal hregsOk.1.2) hm hregsOk.1.1.1 hregsOk.1.1.2 hnextLt
  | add rd r1 r2 =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
        ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                  regs := c.regs.set rd (c.regs.get r1 + c.regs.get r2) },
         sh, .stepped) := fun e => by
      rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq]
      have hcl' := stepClean_add_sub cid c sh e true rd r1 r2 d.size
        hregsOk.1.1.1 hregsOk.1.1.2 hregsOk.1.2 hregsOk.2
      dsimp only at hcl'
      simp only [↓reduceIte] at hcl'
      rw [hnextPc] at hcl'
      exact hcl'
    rw [← hm.2.2.1]
    refine pure_step_pack hnt hnp hdec hng hst (hmaNoneOf rfl) ?_
    exact dsaSymMatches_setRegOpt _ (hBinVal hregsOk.1.2 hregsOk.2) hm hregsOk.1.1.1 hregsOk.1.1.2
      hnextLt
  | sub rd r1 r2 =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
        ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                  regs := c.regs.set rd (c.regs.get r1 - c.regs.get r2) },
         sh, .stepped) := fun e => by
      rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq]
      have hcl' := stepClean_add_sub cid c sh e false rd r1 r2 d.size
        hregsOk.1.1.1 hregsOk.1.1.2 hregsOk.1.2 hregsOk.2
      dsimp only at hcl'
      simp only [Bool.false_eq_true, ↓reduceIte] at hcl'
      rw [hnextPc] at hcl'
      exact hcl'
    rw [← hm.2.2.1]
    refine pure_step_pack hnt hnp hdec hng hst (hmaNoneOf rfl) ?_
    exact dsaSymMatches_setRegOpt _ (hBinVal hregsOk.1.2 hregsOk.2) hm hregsOk.1.1.1 hregsOk.1.1.2
      hnextLt
  | lw _ _ _ | sw _ _ _ | jal _ _ | jalr _ | beq _ _ _ | bne _ _ _
  | fifoPop _ _ _ | fifoPush _ _ _ | clkRead _ _ | setEvMaskCmv _ | evWait _ _
  | evSet _ _ | evClr _ _ | halt => exact False.elim hAlu

/-! ## 2. Memory & Control-Flow Soundness -/

private theorem evalDsaOp_memCtrl_sound {img : BioCryptoImage} {minWrW maxWrW : Nat} {cid : CoreId}
    {s s' : DsaSymState} {io : DsaStepIo} {obs : BioObsStep} {popVal : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr} {op : DsaMiniOp}
    (hfit : img.imageBytes ≤ 4096) (h1024 : maxWrW ≤ 1024)
    (hm : DsaSymMatches img minWrW maxWrW s c (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 s.pc)
    (hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = dsaImgHalfAt img s.pc)
    (hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = dsaImgWord32At img s.pc)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decNoGpio d = true)
    (hnextPc : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32))
    (hregsOk : op.regsOk = true) (hopEq : op.toBioOp? = some d.instr.op)
    (hmaSpec : decodeMemAccessSpec (dsaImgHalfAt img s.pc) (dsaImgWord32At img s.pc) =
      op.expectedMemSpec)
    (heval : evalDsaOp img minWrW maxWrW s ⟨s.pc, d.size, op⟩ popVal = some (s', io, obs))
    (hMc : match op with
      | .lw _ _ _ | .sw _ _ _ | .jal _ _ | .jalr _ | .beq _ _ _ | .bne _ _ _ => True
      | _ => False) :
    DsaStepResult img minWrW maxWrW cid s' io obs c sh := by
  have hnextLt : (s.pc + d.size) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hmaNoneOf : op.expectedMemSpec = none → bioCoreMemAccess cid c sh = none := fun h => by
    unfold bioCoreMemAccess
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hfh, hfw, hmaSpec, h]
  cases op with
  | lui _ _ | auipc _ _ | addi _ _ _ | andi _ _ _ | sltiu _ _ _
  | srli _ _ _ | slli _ _ _ | add _ _ _ | sub _ _ _ => exact False.elim hMc
  | lw rd base off =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgb : s.getReg base with
    | none =>
      rw [hgb] at heval
      cases heval
    | some bv =>
      rw [hgb] at heval
      let addr := bv + off.toBitVec.setWidth 32
      by_cases hal : ((bv + off.toBitVec.setWidth 32).toNat % 4 == 0 &&
          decide ((bv + off.toBitVec.setWidth 32).toNat < 4096)) = true
      · simp only [hal, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hal
        have haddrEq : c.regs.get base + off.toBitVec.setWidth 32 =
            BitVec.ofNat 32 (4 * (addr.toNat / 4)) := by
          rw [hm.2.2.2.2.2.2.1 base hregsOk.2 bv hgb]
          apply BitVec.eq_of_toNat_eq
          change (bv + off.toBitVec.setWidth 32).toNat =
            (4 * ((bv + off.toBitVec.setWidth 32).toNat / 4)) % 2 ^ 32
          omega
        have hmaEq : bioCoreMemAccess cid c sh = some (false, addr, 4) := by
          unfold bioCoreMemAccess
          simp only [hnt, Bool.false_eq_true, ↓reduceIte, hfh, hfw, hmaSpec,
            DsaMiniOp.expectedMemSpec]
          rw [bioGprVal_eq_get_lt16 c base hregsOk.2, hm.2.2.2.2.2.2.1 base hregsOk.2 bv hgb]
        rw [← hm.2.2.1]
        have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
            ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                      regs := c.regs.set rd
                        ((sh.imems.get cid).readWord (BitVec.ofNat 10 (addr.toNat / 4))) },
             sh, .stepped) := fun e => by
          have hlt1024 : addr.toNat / 4 < 1024 := by
            dsimp only [addr]
            omega
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq,
            stepClean_lw cid c sh e rd base off d.size (addr.toNat / 4)
              hregsOk.1.1 hregsOk.1.2 hregsOk.2 hlt1024 haddrEq, hnextPc]
        refine pure_step_pack hnt hnp hdec hng hst hmaEq ?_
        refine dsaSymMatches_setRegOpt _ (fun w hw => ?_) hm hregsOk.1.1 hregsOk.1.2 hnextLt
        dsimp only [addr] at hw ⊢
        cases hlm : memLookup s.mem ((bv + off.toBitVec.setWidth 32).toNat / 4) with
        | some ov =>
          rw [hlm] at hw
          exact (hm.2.1 _ ov hlm).2.2 w hw
        | none =>
          rw [hlm] at hw
          by_cases hltImg : (bv + off.toBitVec.setWidth 32).toNat / 4 < img.imageBytes / 4
          · simp only [hltImg, ↓reduceIte, Option.some.injEq] at hw
            rw [← hw]
            exact hm.1 _ hltImg hlm
          · simp only [hltImg, ↓reduceIte] at hw
            cases hw
      · simp only [hal] at heval
        cases heval
  | sw rs base off =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgb : s.getReg base with
    | none =>
      rw [hgb] at heval
      cases heval
    | some bv =>
      rw [hgb] at heval
      let addr := bv + off.toBitVec.setWidth 32
      let idx := addr.toNat / 4
      by_cases hal : ((bv + off.toBitVec.setWidth 32).toNat % 4 == 0 &&
          decide ((bv + off.toBitVec.setWidth 32).toNat < 4096) &&
          decide (minWrW ≤ (bv + off.toBitVec.setWidth 32).toNat / 4) &&
          decide ((bv + off.toBitVec.setWidth 32).toNat / 4 < maxWrW)) = true
      · simp only [hal, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hal
        obtain ⟨⟨⟨hmod4, h4096⟩, hminW⟩, hmaxW⟩ := hal
        have haddrEq : c.regs.get base + off.toBitVec.setWidth 32 = BitVec.ofNat 32 (4 * idx) := by
          rw [hm.2.2.2.2.2.2.1 base hregsOk.2 bv hgb]
          apply BitVec.eq_of_toNat_eq
          change (bv + off.toBitVec.setWidth 32).toNat =
            (4 * ((bv + off.toBitVec.setWidth 32).toNat / 4)) % 2 ^ 32
          omega
        have hmaEq : bioCoreMemAccess cid c sh = some (true, addr, 4) := by
          unfold bioCoreMemAccess
          simp only [hnt, Bool.false_eq_true, ↓reduceIte, hfh, hfw, hmaSpec,
            DsaMiniOp.expectedMemSpec]
          rw [bioGprVal_eq_get_lt16 c base hregsOk.2, hm.2.2.2.2.2.2.1 base hregsOk.2 bv hgb]
        intro clk
        let im' := (sh.imems.get cid).writeWord (BitVec.ofNat 10 idx) (c.regs.get rs)
        have hidx1024 : idx < 1024 := by
          dsimp only [idx, addr]
          omega
        have hstep : ∀ e : BioCoreEnv, stepCore cid c sh e =
            ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) },
             { sh with imems := sh.imems.set cid im' }, .stepped) := fun e => by
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq,
            stepClean_sw cid c sh e rs base off d.size idx hregsOk.1 hregsOk.2
              hidx1024 haddrEq, hnextPc]
        have hco := coreObsExec_of_step (ops := []) clk hnt hstep
          (noGpioAccess_of_decNoGpio hnt hnp hdec hng) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
          (fun o ho => Vec4.get_set_of_ne sh.imems ho.symm _) hmaEq
        refine ⟨_, _, coreObsExec_rw_obs hco hm.2.2.1, ?_, ?_,
          fun o ho => Vec4.get_set_of_ne sh.imems ho.symm _, rfl, rfl⟩
        · rw [Vec4.get_set_same]
          exact dsaSymMatches_writeMem (s.getReg rs)
            (fun w hw => hm.2.2.2.2.2.2.1 rs hregsOk.1 w hw) hm hfit hminW hmaxW h1024 hnextLt
        · intro w hout hw1024
          rw [Vec4.get_set_same]
          have hne10 : BitVec.ofNat 10 idx ≠ BitVec.ofNat 10 w := fun hEq => by
            have hn := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx1024,
              Nat.mod_eq_of_lt hw1024] at hn
            dsimp only [idx, addr] at hn
            omega
          exact WordMem.readWord_writeWord_ne _ hne10 _
      · simp only [hal] at heval
        cases heval
  | jal rd imm =>
    have hrd16 : rd.toNat < 16 := of_decide_eq_true (by
      dsimp only [DsaMiniOp.regsOk] at hregsOk
      exact hregsOk)
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    let tgtBv := (BitVec.ofNat 32 s.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
    have htgtEq : BitVec.ofNat 32 tgtBv.toNat = tgtBv := by simp [BitVec.ofNat_toNat]
    have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
        (if rd == .x0 then { c with pc := tgtBv }
         else { c with pc := tgtBv,
                       regs := c.regs.set rd (BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32)) },
         sh, .stepped) := fun e => by
      rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq,
        stepClean_jal cid c sh e rd imm d.size hrd16, hnextPc, hpcAl]
    rw [← hm.2.2.1]
    refine pure_step_pack hnt hnp hdec hng hst (hmaNoneOf rfl) ?_
    by_cases h0 : rd = .x0
    · subst h0
      have hres := dsaSymMatches_pcOnly hm tgtBv.isLt
      rw [htgtEq] at hres
      simp only [show (Reg.x0 == Reg.x0) = true from rfl, ↓reduceIte, hm.2.2.1]
      exact hres
    · have hbf := reg_beq_x0_false' h0
      have hres := dsaSymMatches_setRegOpt (some (BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32)))
        (fun _ h => Option.some.inj h) hm h0 hrd16 tgtBv.isLt
      rw [htgtEq] at hres
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, hm.2.2.1]
      exact hres
  | jalr rs =>
    have hrs16 : rs.toNat < 16 := of_decide_eq_true (by
      dsimp only [DsaMiniOp.regsOk] at hregsOk
      exact hregsOk)
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgr : s.getReg rs with
    | none =>
      rw [hgr] at heval
      cases heval
    | some rv =>
      rw [hgr] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl⟩
      let tgtBv := rv &&& ~~~1#32
      have htgtEq : BitVec.ofNat 32 tgtBv.toNat = tgtBv := by simp [BitVec.ofNat_toNat]
      have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
          ({ c with pc := tgtBv }, sh, .stepped) := fun e => by
        rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq,
          stepClean_jalr_x0 cid c sh e rs d.size hrs16, hm.2.2.2.2.2.2.1 rs hrs16 rv hgr]
      rw [← hm.2.2.1]
      refine pure_step_pack hnt hnp hdec hng hst (hmaNoneOf rfl) ?_
      have hres := dsaSymMatches_pcOnly hm tgtBv.isLt
      rw [htgtEq] at hres
      exact hres
  | beq r1 r2 imm =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hg1 : s.getReg r1 with
    | none =>
      rw [hg1] at heval
      cases heval
    | some v1 =>
      cases hg2 : s.getReg r2 with
      | none =>
        rw [hg1, hg2] at heval
        cases heval
      | some v2 =>
        rw [hg1, hg2] at heval
        simp only [Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
            ({ c with pc := if v1 == v2 then
                (BitVec.ofNat 32 s.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
              else BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) }, sh, .stepped) := fun e => by
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq,
            stepClean_beq cid c sh e r1 r2 imm d.size hregsOk.1 hregsOk.2,
            hm.2.2.2.2.2.2.1 r1 hregsOk.1 v1 hg1,
            hm.2.2.2.2.2.2.1 r2 hregsOk.2 v2 hg2, hnextPc, hpcAl]
        rw [← hm.2.2.1]
        refine pure_step_pack hnt hnp hdec hng hst (hmaNoneOf rfl) ?_
        cases hEq : (v1 == v2) with
        | true =>
          let tgtBv := (BitVec.ofNat 32 s.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
          have hres := dsaSymMatches_pcOnly hm tgtBv.isLt
          rw [show BitVec.ofNat 32 tgtBv.toNat = tgtBv by simp [BitVec.ofNat_toNat]] at hres
          simp only [↓reduceIte, hm.2.2.1]
          exact hres
        | false => simpa [hEq] using dsaSymMatches_pcOnly hm hnextLt
  | bne r1 r2 imm =>
    simp only [DsaMiniOp.regsOk, Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hg1 : s.getReg r1 with
    | none =>
      rw [hg1] at heval
      cases heval
    | some v1 =>
      cases hg2 : s.getReg r2 with
      | none =>
        rw [hg1, hg2] at heval
        cases heval
      | some v2 =>
        rw [hg1, hg2] at heval
        simp only [Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        have hst : ∀ e : BioCoreEnv, stepCore cid c sh e =
            ({ c with pc := if v1 != v2 then
                (BitVec.ofNat 32 s.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
              else BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) }, sh, .stepped) := fun e => by
          rw [stepCore_eq_clean_of_wellFormed cid c sh e hnt hnp hdec hwf, ← hopEq,
            stepClean_bne cid c sh e r1 r2 imm d.size hregsOk.1 hregsOk.2,
            hm.2.2.2.2.2.2.1 r1 hregsOk.1 v1 hg1,
            hm.2.2.2.2.2.2.1 r2 hregsOk.2 v2 hg2, hnextPc, hpcAl]
        rw [← hm.2.2.1]
        refine pure_step_pack hnt hnp hdec hng hst (hmaNoneOf rfl) ?_
        cases hNe : (v1 != v2) with
        | true =>
          let tgtBv := (BitVec.ofNat 32 s.pc + imm.toBitVec.setWidth 32) &&& ~~~1#32
          have hres := dsaSymMatches_pcOnly hm tgtBv.isLt
          rw [show BitVec.ofNat 32 tgtBv.toNat = tgtBv by simp [BitVec.ofNat_toNat]] at hres
          simp only [↓reduceIte, hm.2.2.1]
          exact hres
        | false => simpa [hNe] using dsaSymMatches_pcOnly hm hnextLt
  | fifoPop _ _ _ | fifoPush _ _ _ | clkRead _ _ | setEvMaskCmv _ | evWait _ _
  | evSet _ _ | evClr _ _ | halt => exact False.elim hMc

/-! ## 3. BIO Device-IO Soundness -/

private theorem evalDsaOp_io_sound {img : BioCryptoImage} {minWrW maxWrW : Nat} {cid : CoreId}
    {s s' : DsaSymState} {io : DsaStepIo} {obs : BioObsStep} {popVal : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState} {d : DecodedBioInstr} {op : DsaMiniOp}
    (hm : DsaSymMatches img minWrW maxWrW s c (sh.imems.get cid))
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = dsaImgHalfAt img s.pc)
    (hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = dsaImgWord32At img s.pc)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hwf : bioWellFormedInstr d = true) (hng : decNoGpio d = true)
    (hnextPc : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
      BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32))
    (hregsOk : op.regsOk = true) (hopEq : op.toBioOp? = some d.instr.op)
    (hmaSpec : decodeMemAccessSpec (dsaImgHalfAt img s.pc) (dsaImgWord32At img s.pc) =
      op.expectedMemSpec)
    (heval : evalDsaOp img minWrW maxWrW s ⟨s.pc, d.size, op⟩ popVal = some (s', io, obs))
    (hIo : match op with
      | .fifoPop _ _ _ | .fifoPush _ _ _ | .clkRead _ _ | .setEvMaskCmv _
      | .evWait _ _ | .evSet _ _ | .evClr _ _ => True
      | _ => False) :
    DsaStepResult img minWrW maxWrW cid s' io obs c sh := by
  have hnextLt : (s.pc + d.size) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hmaNoneOf : op.expectedMemSpec = none → bioCoreMemAccess cid c sh = none := fun h => by
    unfold bioCoreMemAccess
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hfh, hfw, hmaSpec, h]
  cases op with
  | fifoPop rd fid isCmv =>
    dsimp only [DsaMiniOp.regsOk] at hregsOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    obtain ⟨hrd0, hrd16⟩ := hregsOk
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    cases isCmv with
    | false =>
      simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
      refine ⟨fun hemp env => stepCore_fifoPop_blocked_empty env hnt hnp hdec hwf hopEq.symm hemp,
        fun rest hent clk => ?_⟩
      have hio := coreIoExec_fifoPop clk hnt hnp hdec hwf hopEq.symm hrd0 hrd16 hent
      dsimp only at hio
      rw [hnextPc] at hio
      have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
        rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, ← hopEq]
        have hr : (sh.fifos.get fid).readable = true := by simp [BioFifo.readable, hent]
        have hcl := stepCoreCleanOp_mv_popFifo_ok cid c sh { quantum := false, clkCount := clk }
          fid rd d.size hrd0 hrd16 hr
        exact congrArg (fun x => x.2.2) hcl
      exact ⟨_, _, coreObsExec_of_io_single hio hst (hmaNoneOf rfl) hm.2.2.1,
        dsaSymMatches_setRegOpt (some popVal) (fun _ h => Option.some.inj h) hm hrd0 hrd16 hnextLt,
        rfl, rfl, rfl⟩
    | true =>
      simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
      refine ⟨fun hemp env => stepCore_cmv_fifoPop_blocked env hnt hnp hdec hwf hopEq.symm hemp,
        fun rest hent clk => ?_⟩
      have hstAll : ∀ e : BioCoreEnv, stepCore cid c sh e =
          ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                    regs := c.regs.set rd popVal },
           { sh with fifos := sh.fifos.set fid (sh.fifos.get fid).pop.2 }, .stepped) := fun e => by
        rw [stepCore_cmv_fifoPop_ok e hnt hnp hdec hwf hopEq.symm hrd0 hrd16 hent, hnextPc]
      have hco := coreObsExec_rw_obs (coreObsExec_of_step (ops := [.fifoPop fid popVal]) clk hnt
        hstAll (noGpioAccess_of_decNoGpio hnt hnp hdec hng)
        (sharedCommStateEq_refl _) rfl (fun _ _ => rfl) (hmaNoneOf rfl)) hm.2.2.1
      exact ⟨_, _, hco,
        dsaSymMatches_setRegOpt (some popVal) (fun _ h => Option.some.inj h) hm hrd0 hrd16 hnextLt,
        rfl, rfl, rfl⟩
  | fifoPush fid rs isCmv =>
    dsimp only [DsaMiniOp.regsOk] at hregsOk
    simp only [decide_eq_true_eq] at hregsOk
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgr : s.getReg rs with
    | none =>
      rw [hgr] at heval
      cases heval
    | some v =>
      rw [hgr] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl⟩
      have hrv : c.regs.get rs = v := hm.2.2.2.2.2.2.1 rs hregsOk v hgr
      cases isCmv with
      | false =>
        simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
        refine ⟨fun hf env => stepCore_fifoPush_blocked_full env hnt hnp hdec hwf hopEq.symm
            hregsOk hf, fun hw clk => ?_⟩
        have hio := coreIoExec_fifoPush clk hnt hnp hdec hwf hopEq.symm hregsOk hw
        dsimp only at hio
        rw [hnextPc, hrv] at hio
        have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
          rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, ← hopEq]
          have hcl := stepCoreCleanOp_mv_pushFifo_ok cid c sh { quantum := false, clkCount := clk }
            fid rs d.size hregsOk hw
          exact congrArg (fun x => x.2.2) hcl
        exact ⟨_, _, coreObsExec_of_io_single hio hst (hmaNoneOf rfl) hm.2.2.1,
          dsaSymMatches_pcOnly hm hnextLt, rfl, rfl, rfl⟩
      | true =>
        simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
        refine ⟨fun hf env => stepCore_cmv_fifoPush_blocked env hnt hnp hdec hwf hopEq.symm
            hregsOk hf, fun hw clk => ?_⟩
        have hstAll : ∀ e : BioCoreEnv, stepCore cid c sh e =
            ({ c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) },
             { sh with fifos := sh.fifos.set fid ((sh.fifos.get fid).push v) }, .stepped) :=
          fun e => by
            rw [stepCore_cmv_fifoPush_ok e hnt hnp hdec hwf hopEq.symm hregsOk hw, hnextPc, hrv]
        have hco := coreObsExec_rw_obs (coreObsExec_of_step (ops := [.fifoPush fid v]) clk hnt
          hstAll (noGpioAccess_of_decNoGpio hnt hnp hdec hng) (sharedCommStateEq_refl _) rfl
          (fun _ _ => rfl) (hmaNoneOf rfl)) hm.2.2.1
        exact ⟨_, _, hco, dsaSymMatches_pcOnly hm hnextLt, rfl, rfl, rfl⟩
  | clkRead rd isCmv =>
    dsimp only [DsaMiniOp.regsOk] at hregsOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    obtain ⟨hrd0, hrd16⟩ := hregsOk
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    intro clk
    cases isCmv with
    | false =>
      simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
      have hio := coreIoExec_clkRead clk hnt hnp hdec hwf hopEq.symm hrd0 hrd16
      dsimp only at hio
      rw [hnextPc] at hio
      have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
        rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, ← hopEq,
          stepCoreCleanOp_readClkId cid c sh _ rd d.size hrd0 hrd16]
      exact ⟨_, _, coreObsExec_of_io_single hio hst (hmaNoneOf rfl) hm.2.2.1,
        dsaSymMatches_setRegOpt none (fun _ h => nomatch h) hm hrd0 hrd16 hnextLt, rfl, rfl, rfl⟩
    | true =>
      simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
      have hstep := stepCore_cmv_clkRead_ok { quantum := false, clkCount := clk } hnt hnp hdec hwf
        hopEq.symm hrd0 hrd16
      dsimp only at hstep
      rw [hnextPc] at hstep
      have hio : CoreIoExec cid c sh [clk]
          { c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                   regs := c.regs.set rd ((BitVec.ofNat 2 cid.val) ++ clk) }
          sh [.clkRead ((BitVec.ofNat 2 cid.val) ++ clk)] [c.pc] :=
        CoreIoExec.single (by
            rw [hstep]
            exact ⟨rfl, rfl⟩) hnt
          (noQuantumAccess_of_stepCore_nonQuantum cid c sh clk
            (by
              rw [hstep]
              intro h
              cases h)
            (by
              rw [hstep]
              intro h
              cases h))
          (bioCoreGpioIrrel_of_noGpioAccess (noGpioAccess_of_decNoGpio hnt hnp hdec hng))
          (sharedCommStateEq_refl sh) rfl (fun _ _ => rfl)
      exact ⟨_, _, coreObsExec_of_io_single hio (by rw [hstep]) (hmaNoneOf rfl) hm.2.2.1,
        dsaSymMatches_setRegOpt none (fun _ h => nomatch h) hm hrd0 hrd16 hnextLt, rfl, rfl, rfl⟩
  | setEvMaskCmv rs =>
    dsimp only [DsaMiniOp.regsOk] at hregsOk
    simp only [decide_eq_true_eq] at hregsOk
    simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
    simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    intro clk
    have hio := coreIoExec_cmv_setEvMask clk hnt hnp hdec hwf hopEq.symm hregsOk
    dsimp only at hio
    rw [hnextPc] at hio
    have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
      rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, ← hopEq]
      have ⟨hfm, hne30, _⟩ := pure_src_lt16 hregsOk
      have hrb : checkArchReadBlock c sh (.ADD .x27 .x0 rs) = none := by
        simp only [checkArchReadBlock, archFifoRdMask, archEventRd, opSrcRegs, hfm, hne30,
          show fifoMaskOfReg .x0 = 0#4 from rfl, BitVec.zero_or, firstEmptyFifo,
          show (some Reg.x0 == some Reg.x30) = false from rfl, Bool.false_or, Bool.false_and]
        rfl
      have hcw : checkWriteBlock (popMaskedFifos sh (archFifoRdMask (.ADD .x27 .x0 rs)))
          { quantum := false, clkCount := clk } .x27 = none := rfl
      exact stepCoreCleanOp_cmv_status (by decide) hrb hcw
    refine ⟨_, _, coreObsExec_of_io_single hio hst (hmaNoneOf rfl) hm.2.2.1,
      ⟨hm.1, hm.2.1, rfl, hnextLt, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
       fun r' hr' w hw => by
         cases r' <;> first | exact absurd hr' (by decide) | exact hm.2.2.2.2.2.2.1 _ hr' w hw,
       hm.2.2.2.2.2.2.2.1, fun w hw => hm.2.2.2.2.2.2.1 rs hregsOk w hw⟩,
      fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | evWait rd isCmv =>
    dsimp only [DsaMiniOp.regsOk] at hregsOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hregsOk
    obtain ⟨hrd0, hrd16⟩ := hregsOk
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hm32 : s.x27 with
    | none =>
      rw [hm32] at heval
      cases heval
    | some m32 =>
      rw [hm32] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl⟩
      have hem : c.eventMask = m32 := hm.2.2.2.2.2.2.2.2 m32 hm32
      cases isCmv with
      | false =>
        simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
        refine ⟨fun hnz hz env => stepCore_evWait_blocked env hnt hnp hdec hwf hopEq.symm
            (hem ▸ hnz) (hem ▸ hz), fun hrdy clk => ?_⟩
        have hrdy' : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32 := by
          rw [hem]
          exact hrdy
        have hio := coreIoExec_evWait clk hnt hnp hdec hwf hopEq.symm hrd0 hrd16 hrdy'
        dsimp only at hio
        rw [hnextPc] at hio
        have hio' : CoreIoExec cid c sh [clk]
            { c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                     regs := c.regs.set rd sh.aggregatedEvents }
            sh [.evWait m32 sh.aggregatedEvents] [c.pc] := by
          rw [← hem]
          exact hio
        have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
          rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, ← hopEq,
            stepCoreCleanOp_eventWait_ok cid c sh _ rd d.size hrd0 hrd16 hrdy']
        exact ⟨_, _, coreObsExec_of_io_single hio' hst (hmaNoneOf rfl) hm.2.2.1,
          dsaSymMatches_setRegOpt (v := sh.aggregatedEvents) none (fun _ h => nomatch h) hm hrd0
            hrd16 hnextLt, rfl, rfl, rfl⟩
      | true =>
        simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
        refine ⟨fun hnz hz env => stepCore_cmv_evWait_blocked env hnt hnp hdec hwf hopEq.symm
            (hem ▸ hnz) (hem ▸ hz), fun hrdy clk => ?_⟩
        have hrdy' : c.eventMask = 0#32 ∨ (c.eventMask &&& sh.aggregatedEvents) ≠ 0#32 := by
          rw [hem]
          exact hrdy
        have hio := coreIoExec_cmv_evWait clk hnt hnp hdec hwf hopEq.symm hrd0 hrd16 hrdy'
        dsimp only at hio
        rw [hnextPc] at hio
        have hio' : CoreIoExec cid c sh [clk]
            { c with pc := BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32),
                     regs := c.regs.set rd sh.aggregatedEvents }
            sh [.evWait m32 sh.aggregatedEvents] [c.pc] := by
          rw [← hem]
          exact hio
        have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
          rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, ← hopEq]
          have hrb : checkArchReadBlock c sh (.ADD rd .x0 .x30) = none := by
            unfold checkArchReadBlock
            rw [show archFifoRdMask (.ADD rd .x0 .x30) = 0#4 from rfl,
              show firstEmptyFifo sh 0#4 = none from rfl,
              show archEventRd (.ADD rd .x0 .x30) = true from rfl]
            rcases hrdy' with hz | hnz
            · simp [hz]
            · simp [hnz]
          exact stepCoreCleanOp_cmv_status hrd0 hrb ((pure_rd_lt16_ne0 hrd0 hrd16).2.1 _ _)
        exact ⟨_, _, coreObsExec_of_io_single hio' hst (hmaNoneOf rfl) hm.2.2.1,
          dsaSymMatches_setRegOpt (v := sh.aggregatedEvents) none (fun _ h => nomatch h) hm hrd0
            hrd16 hnextLt, rfl, rfl, rfl⟩
  | evSet rs isCmv =>
    dsimp only [DsaMiniOp.regsOk] at hregsOk
    simp only [decide_eq_true_eq] at hregsOk
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgr : s.getReg rs with
    | none =>
      rw [hgr] at heval
      cases heval
    | some v =>
      rw [hgr] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl⟩
      have hrv : c.regs.get rs = v := hm.2.2.2.2.2.2.1 rs hregsOk v hgr
      intro clk
      cases isCmv with
      | false =>
        simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
        have hio := coreIoExec_evSet clk hnt hnp hdec hwf hopEq.symm hregsOk
        dsimp only at hio
        rw [hnextPc, hrv] at hio
        have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
          rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, ← hopEq,
            stepCoreCleanOp_mv_deviceWrite cid c sh _ .x28 rs d.size (by decide) rfl hregsOk]
        exact ⟨_, _, coreObsExec_of_io_single hio hst (hmaNoneOf rfl) hm.2.2.1,
          dsaSymMatches_pcOnly hm hnextLt, rfl, rfl, rfl⟩
      | true =>
        simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
        have hio := coreIoExec_cmv_evSet clk hnt hnp hdec hwf hopEq.symm hregsOk
        dsimp only at hio
        rw [hnextPc, hrv] at hio
        have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
          rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, ← hopEq]
          have ⟨hfm, hne30, _⟩ := pure_src_lt16 hregsOk
          have hrb : checkArchReadBlock c sh (.ADD .x28 .x0 rs) = none := by
            simp only [checkArchReadBlock, archFifoRdMask, archEventRd, opSrcRegs, hfm, hne30,
              show fifoMaskOfReg .x0 = 0#4 from rfl, BitVec.zero_or, firstEmptyFifo,
              show (some Reg.x0 == some Reg.x30) = false from rfl, Bool.false_or, Bool.false_and]
            rfl
          exact stepCoreCleanOp_cmv_status (by decide) hrb rfl
        exact ⟨_, _, coreObsExec_of_io_single hio hst (hmaNoneOf rfl) hm.2.2.1,
          dsaSymMatches_pcOnly hm hnextLt, rfl, rfl, rfl⟩
  | evClr rs isCmv =>
    dsimp only [DsaMiniOp.regsOk] at hregsOk
    simp only [decide_eq_true_eq] at hregsOk
    unfold evalDsaOp at heval
    dsimp only at heval
    cases hgr : s.getReg rs with
    | none =>
      rw [hgr] at heval
      cases heval
    | some v =>
      rw [hgr] at heval
      simp only [Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, rfl⟩
      have hrv : c.regs.get rs = v := hm.2.2.2.2.2.2.1 rs hregsOk v hgr
      intro clk
      cases isCmv with
      | false =>
        simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
        have hio := coreIoExec_evClr clk hnt hnp hdec hwf hopEq.symm hregsOk
        dsimp only at hio
        rw [hnextPc, hrv] at hio
        have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
          rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, ← hopEq,
            stepCoreCleanOp_mv_deviceWrite cid c sh _ .x29 rs d.size (by decide) rfl hregsOk]
        exact ⟨_, _, coreObsExec_of_io_single hio hst (hmaNoneOf rfl) hm.2.2.1,
          dsaSymMatches_pcOnly hm hnextLt, rfl, rfl, rfl⟩
      | true =>
        simp only [DsaMiniOp.toBioOp?, Option.some.injEq] at hopEq
        have hio := coreIoExec_cmv_evClr clk hnt hnp hdec hwf hopEq.symm hregsOk
        dsimp only at hio
        rw [hnextPc, hrv] at hio
        have hst : (stepCore cid c sh { quantum := false, clkCount := clk }).2.2 = .stepped := by
          rw [stepCore_eq_clean_of_wellFormed cid c sh _ hnt hnp hdec hwf, ← hopEq]
          have ⟨hfm, hne30, _⟩ := pure_src_lt16 hregsOk
          have hrb : checkArchReadBlock c sh (.ADD .x29 .x0 rs) = none := by
            simp only [checkArchReadBlock, archFifoRdMask, archEventRd, opSrcRegs, hfm, hne30,
              show fifoMaskOfReg .x0 = 0#4 from rfl, BitVec.zero_or, firstEmptyFifo,
              show (some Reg.x0 == some Reg.x30) = false from rfl, Bool.false_or, Bool.false_and]
            rfl
          exact stepCoreCleanOp_cmv_status (by decide) hrb rfl
        exact ⟨_, _, coreObsExec_of_io_single hio hst (hmaNoneOf rfl) hm.2.2.1,
          dsaSymMatches_pcOnly hm hnextLt, rfl, rfl, rfl⟩
  | lui _ _ | auipc _ _ | addi _ _ _ | andi _ _ _ | sltiu _ _ _ | srli _ _ _ | slli _ _ _
  | add _ _ _ | sub _ _ _ | lw _ _ _ | sw _ _ _ | jal _ _ | jalr _ | beq _ _ _ | bne _ _ _
  | halt => exact False.elim hIo

/-! ## 4. Master 1-Step Soundness Theorem (`evalDsaStep_sound`) -/

/-- **Master 1-Step Soundness Theorem (`evalDsaStep_sound`):**
Every step accepted by `evalDsaStep` faithfully lifts to real `BioIsa.stepCore`, `CoreObsExec`,
exact `(pc, memAccess, status)` `BioObsStep`, exact blocking on empty/full FIFOs & unready
events, `DsaSymMatches` preservation, and SRAM framing outside `[minWrW .. maxWrW)`! -/
theorem evalDsaStep_sound {img : BioCryptoImage} {minWrW maxWrW : Nat} {cid : CoreId}
    {s s' : DsaSymState} {io : DsaStepIo} {obs : BioObsStep} {popVal : BitVec 32}
    {c : BioCoreState} {sh : BioSharedState}
    (hfit : img.imageBytes ≤ 4096) (h1024 : maxWrW ≤ 1024)
    (heval : evalDsaStep img minWrW maxWrW s popVal = some (s', io, obs))
    (hm : DsaSymMatches img minWrW maxWrW s c (sh.imems.get cid)) :
    DsaStepResult img minWrW maxWrW cid s' io obs c sh := by
  unfold evalDsaStep at heval
  cases htr : s.trapped with
  | true => simp [htr] at heval
  | false =>
    simp only [htr, Bool.false_eq_true, ↓reduceIte] at heval
    have hnt : c.trapped = false := hm.2.2.2.2.1.trans htr
    have hnp : c.pendingWb = none := hm.2.2.2.2.2.1
    cases hlu : (memLookup s.mem (s.pc / 4) != none ||
        memLookup s.mem ((s.pc + 2) / 4) != none) with
    | true => simp [hlu] at heval
    | false =>
      simp only [hlu, Bool.false_eq_true, ↓reduceIte] at heval
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hlu
      cases hms : decodeDsaMiniStep img s.pc with
      | none => simp [hms] at heval
      | some ms =>
        rw [hms] at heval
        unfold decodeDsaMiniStep at hms
        by_cases hbd : (s.pc % 2 == 0 && s.pc + 4 ≤ 4 * (img.imageBytes / 4)) = true
        · simp only [hbd, ↓reduceIte] at hms
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbd
          obtain ⟨heven, hpcBd⟩ := hbd
          have hpcAl : c.pc &&& ~~~1#32 = BitVec.ofNat 32 s.pc := by
            rw [hm.2.2.1]
            exact pc32_of_even_nat s.pc heven hm.2.2.2.1
          have hw0 : (sh.imems.get cid).readWord (BitVec.ofNat 10 (s.pc / 4)) =
              dsaImgWordAt img (s.pc / 4) := hm.1 (s.pc / 4) (by omega) hlu.1
          have hw1 : (sh.imems.get cid).readWord (BitVec.ofNat 10 ((s.pc + 2) / 4)) =
              dsaImgWordAt img ((s.pc + 2) / 4) := hm.1 ((s.pc + 2) / 4) (by omega) hlu.2
          have hfh : bioFetchHalf cid sh (c.pc &&& ~~~1#32) = dsaImgHalfAt img s.pc := by
            rw [hpcAl]
            exact bioFetchHalf_of_word heven (by omega) hw0
          have hfw : bioFetchWord32 cid sh (c.pc &&& ~~~1#32) = dsaImgWord32At img s.pc := by
            rw [hpcAl]
            exact bioFetchWord32_of_words heven (by omega) hw0 hw1
          cases hdecRaw : bioDecode (dsaImgHalfAt img s.pc) (dsaImgWord32At img s.pc) with
          | none =>
            rw [hdecRaw] at hms
            by_cases hma0 : (decodeMemAccessSpec (dsaImgHalfAt img s.pc)
                (dsaImgWord32At img s.pc) == none) = true
            · simp only [hma0, ↓reduceIte, Option.some.injEq] at hms
              subst hms
              simp only [evalDsaOp, Option.some.injEq, Prod.mk.injEq] at heval
              rcases heval with ⟨rfl, rfl, rfl⟩
              intro clk
              have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
                  (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none := by
                rw [hfh, hfw, hdecRaw]
              have hmaNone : bioCoreMemAccess cid c sh = none := by
                unfold bioCoreMemAccess
                simp only [hnt, Bool.false_eq_true, ↓reduceIte, hfh, hfw, beq_iff_eq.mp hma0]
              have hio := coreIoExec_halt_trap (cid := cid) clk hnt hnp hdec
              have hobs : bioCoreObsTrace cid c sh (nonQuantumEnvs [clk]) =
                  [{ pc := BitVec.ofNat 32 s.pc, memAccess := none, status := some .trapped }] := by
                simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreObsTrace,
                  hmaNone, hm.2.2.1]
                unfold stepCore
                simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, ← hm.2.2.1, hdec]
              refine ⟨{ c with trapped := true }, sh, ⟨hio, hobs⟩,
                ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, rfl, hnp, hm.2.2.2.2.2.2.1,
                 hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩, rfl, rfl, rfl⟩
            · simp [hma0] at hms
          | some d =>
            rw [hdecRaw] at hms
            by_cases hwfAll : (bioWellFormedInstr d && decNoGpio d &&
                (d.size == 2 || d.size == 4)) = true
            · simp only [hwfAll, ↓reduceIte] at hms
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hwfAll
              obtain ⟨⟨hwf, hng⟩, hsz⟩ := hwfAll
              cases hcl : classifyBioOp d.instr.op with
              | none => simp [hcl] at hms
              | some op =>
                rw [hcl] at hms
                by_cases hchk : (op.regsOk && decide (op.toBioOp? = some d.instr.op) &&
                    decodeMemAccessSpec (dsaImgHalfAt img s.pc) (dsaImgWord32At img s.pc) ==
                      op.expectedMemSpec) = true
                · simp only [hchk, ↓reduceIte, Option.some.injEq] at hms
                  subst hms
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
                  obtain ⟨⟨hregsOk, hopEq⟩, hmaSpec⟩ := hchk
                  have hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
                      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
                    rw [hfh, hfw, hdecRaw]
                  have hnextPc : ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) &&& ~~~1#32 =
                      BitVec.ofNat 32 ((s.pc + d.size) % 2 ^ 32) := by
                    rw [hpcAl]
                    rcases hsz with hsz2 | hsz4
                    · rw [hsz2]
                      wnf_omega
                    · rw [hsz4]
                      wnf_omega
                  cases op with
                  | halt => cases hopEq
                  | lui _ _ | auipc _ _ | addi _ _ _ | andi _ _ _ | sltiu _ _ _
                  | srli _ _ _ | slli _ _ _ | add _ _ _ | sub _ _ _ =>
                    exact evalDsaOp_alu_sound hm hnt hnp hpcAl hfh hfw hdec hwf hng hnextPc
                      hregsOk hopEq hmaSpec heval trivial
                  | lw _ _ _ | sw _ _ _ | jal _ _ | jalr _ | beq _ _ _ | bne _ _ _ =>
                    exact evalDsaOp_memCtrl_sound hfit h1024 hm hnt hnp hpcAl hfh hfw hdec hwf hng
                      hnextPc hregsOk hopEq hmaSpec heval trivial
                  | fifoPop _ _ _ | fifoPush _ _ _ | clkRead _ _ | setEvMaskCmv _
                  | evWait _ _ | evSet _ _ | evClr _ _ =>
                    exact evalDsaOp_io_sound hm hnt hnp hfh hfw hdec hwf hng hnextPc hregsOk hopEq
                      hmaSpec heval trivial
                · simp [hchk] at hms
            · simp [hwfAll] at hms
        · simp [hbd] at hms

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa4Bio

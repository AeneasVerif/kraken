/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio.PicoLift
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.CoreFairLiveness
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio

open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlKem
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 4. 4-Core `Batch4ProductSpec` & Single-Core `CoreFair` Liveness (ALL 12 Binaries) -/

/-- Computable exact termination rank for `k4_1bio` `halt` sessions (`32 - idxOf pc`, `0` when
trapped): drops STRICTLY by `1` on every `.coreStep cid` until `trapped = true`! -/
def k41BioHaltRank (p : MlKem1BioParam) (c : BioCoreState) : Nat :=
  if c.trapped then 0 else 32 - (k41BioHaltFullPcs p).idxOf c.pc

theorem k41BioHaltFullPcs_idxOf_at (p : MlKem1BioParam) (k : Nat) (hk : k < 32) :
    (k41BioHaltFullPcs p).idxOf
      ((k41BioHaltFullPcs p)[k]'((k41BioHaltFullPcs_length p).symm ▸ hk)) = k := by
  have hall : (List.range 32).all (fun i =>
      (k41BioHaltFullPcs p).idxOf ((k41BioHaltFullPcs p).getD i 0#32) == i) = true := by
    cases p <;> decide
  have h := beq_iff_eq.mp (List.all_eq_true.mp hall k (List.mem_range.mpr hk))
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ((k41BioHaltFullPcs_length p).symm ▸ hk)] at h
  exact h

private theorem k41BioHaltFullPcs_lt (p : MlKem1BioParam) :
    ∀ pc ∈ k41BioHaltFullPcs p, pc.toNat + 2 < 0x1000 := by
  have hall : (k41BioHaltFullPcs p).all (fun pc => decide (pc.toNat + 2 < 0x1000)) = true := by
    cases p <;> decide
  exact fun pc h => of_decide_eq_true (List.all_eq_true.mp hall pc h)

private def srcOptOk : Option Reg → Bool
  | none => true
  | some r => decide (r.toNat < 16) || decide (r = .x31)

private def startImm6b : MlKem1BioParam → Int64
  | .k512 => -1384 | .k768 => -1396 | .k1024 => -1404

/-- Pure (non-memory) `execBioDatapathOp` depends only on `evalRegs`, `pc32`, `op`, `sz`, `rd?`
and never inspects `sh`, always returning `sh` unchanged in the result tuple. -/
private theorem execBioDatapathOp_pure_indep {cid : CoreId} {sh₁ sh₂ : BioSharedState}
    {ev : RegFile 32} {pc32 : BitVec 32} {op : Operation} {sz : Nat} {rd? : Option Reg}
    (hns : match op with
      | .LUI _ _ | .AUIPC _ _ | .ADDI _ _ _ | .ANDI _ _ _ | .SRLI _ _ _
      | .JAL _ _ | .JALR _ _ _ | .BEQ _ _ _ | .ADD _ _ _ => True
      | _ => False) :
    execBioDatapathOp cid sh₁ ev pc32 op sz rd? =
      (execBioDatapathOp cid sh₂ ev pc32 op sz rd?).map (fun t => (t.1, t.2.1, sh₁)) := by
  unfold execBioDatapathOp
  cases op with
  | LUI _ _ | AUIPC _ _ | ADDI _ _ _ | ANDI _ _ _ | JAL _ _ | JALR _ _ _ | ADD _ _ _ =>
    dsimp only [Operation.interp, ConstExpr.interp!, ConstExpr.evalBranchTarget, evalBioEffects]
    rfl
  | SRLI _ _ shamt =>
    dsimp only [Operation.interp]
    cases decide (shamt < 32) <;> rfl
  | BEQ rs1 rs2 _ =>
    dsimp only [Operation.interp, ConstExpr.evalBranchTarget]
    cases (ev.get rs1 == ev.get rs2) <;> rfl
  | _ => cases hns

/-- Standalone pure-op local agreement lemma for `stepCore` when `sh₁` and `sh₂` agree on
core `cid`'s IMEM and FIFO. -/
private theorem stepCore_pure_local_eq {cid : CoreId} {c : BioCoreState}
    {sh₁ sh₂ : BioSharedState} {e : BioCoreEnv} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec1 : bioDecode (bioFetchHalf cid sh₁ (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh₁ (c.pc &&& ~~~1#32)) = some d)
    (hdec2 : bioDecode (bioFetchHalf cid sh₂ (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh₂ (c.pc &&& ~~~1#32)) = some d)
    (himEq : sh₁.imems.get cid = sh₂.imems.get cid)
    (hfEq : sh₁.fifos.get cid = sh₂.fifos.get cid)
    (hwf : bioWellFormedInstr d = true)
    (hfm : archFifoRdMask d.instr.op = 0#4) (hev : archEventRd d.instr.op = false)
    (hns : match d.instr.op with
      | .LUI _ _ | .AUIPC _ _ | .ADDI _ _ _ | .ANDI _ _ _ | .SRLI _ _ _
      | .JAL _ _ | .JALR _ _ _ | .BEQ _ _ _ | .ADD _ _ _ => True
      | _ => False)
    (hrd : match opArchRd d.instr.op with | none => True | some rd => rd.toNat < 16)
    (hsrc : srcOptOk (opSrcRegs d.instr.op).1 = true ∧ srcOptOk (opSrcRegs d.instr.op).2 = true) :
    (stepCore cid c sh₁ e).1 = (stepCore cid c sh₂ e).1 ∧
    (stepCore cid c sh₁ e).2.1.imems.get cid = (stepCore cid c sh₂ e).2.1.imems.get cid ∧
    (stepCore cid c sh₁ e).2.1.fifos.get cid = (stepCore cid c sh₂ e).2.1.fifos.get cid ∧
    (stepCore cid c sh₁ e).2.2 = (stepCore cid c sh₂ e).2.2 := by
  rw [stepCore_eq_clean_of_wellFormed cid c sh₁ e hnt hnp hdec1 hwf,
    stepCore_eq_clean_of_wellFormed cid c sh₂ e hnt hnp hdec2 hwf]
  unfold stepCoreCleanOp
  have hrb1 : checkArchReadBlock c sh₁ d.instr.op = none := by
    unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  have hrb2 : checkArchReadBlock c sh₂ d.instr.op = none := by
    unfold checkArchReadBlock
    rw [hfm, hev]
    rfl
  have hpf1 : popMaskedFifos sh₁ (archFifoRdMask d.instr.op) = sh₁ := by
    rw [hfm]
    cases sh₁
    rfl
  have hpf2 : popMaskedFifos sh₂ (archFifoRdMask d.instr.op) = sh₂ := by
    rw [hfm]
    cases sh₂
    rfl
  have hevalEq : archEvalRegs cid c sh₁ e d.instr.op = archEvalRegs cid c sh₂ e d.instr.op := by
    have hstepOpt : ∀ (rf : RegFile 32) (ro : Option Reg), srcOptOk ro = true →
        (match ro with
         | some r => if r.toNat ≥ 16 then rf.set r (readBioReg cid c sh₁ e r) else rf
         | none => rf) =
        (match ro with
         | some r => if r.toNat ≥ 16 then rf.set r (readBioReg cid c sh₂ e r) else rf
         | none => rf) := fun rf ro hro => by
      cases ro with
      | none => rfl
      | some r =>
        unfold srcOptOk at hro
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hro
        rcases hro with hlt | rfl
        · have hge : ¬ r.toNat ≥ 16 := by omega
          simp [hge]
        · rfl
    unfold archEvalRegs
    rcases hsp : opSrcRegs d.instr.op with ⟨s1, s2⟩
    rw [hsp] at hsrc
    dsimp only
    have h1 := hstepOpt c.regs.toRegFile s1 hsrc.1
    cases s2 with
    | none => exact h1
    | some r2 =>
      dsimp only
      by_cases hge : r2.toNat ≥ 16
      · simp only [hge, ↓reduceIte]
        have h2 := hsrc.2
        unfold srcOptOk at h2
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
        rcases h2 with hlt | rfl
        · omega
        · exact congrArg (fun rf => rf.set .x31 (readBioReg cid c sh₁ e .x31)) h1
      · simp only [hge, ↓reduceIte]
        exact h1
  rw [hrb1, hrb2, hpf1, hpf2, hevalEq]
  dsimp only
  rw [execBioDatapathOp_pure_indep (sh₁ := sh₁) (sh₂ := sh₂) hns]
  cases hex2 : execBioDatapathOp cid sh₂ (archEvalRegs cid c sh₂ e d.instr.op)
      (c.pc &&& ~~~1#32) d.instr.op d.size (opArchRd d.instr.op) with
  | none => exact ⟨rfl, himEq, hfEq, rfl⟩
  | some t =>
    have hsh2Eq : t.2.2 = sh₂ := execBioDatapathOp_noSh (by
      cases ho : d.instr.op <;> rw [ho] at hns <;> first | trivial | cases hns) hex2
    simp only [Option.map_some]
    cases hord : opArchRd d.instr.op with
    | none => exact ⟨rfl, hsh2Eq.symm ▸ himEq, hsh2Eq.symm ▸ hfEq, rfl⟩
    | some rd =>
      rw [hord] at hrd
      cases t.2.1 with
      | none => exact ⟨rfl, hsh2Eq.symm ▸ himEq, hsh2Eq.symm ▸ hfEq, rfl⟩
      | some wdata =>
        have hcw1 : checkWriteBlock sh₁ e rd = none := by
          cases rd with
          | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
          | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
          | _ => exact absurd hrd (by decide)
        have hcw2 : checkWriteBlock t.2.2 e rd = none := by
          cases rd with
          | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
          | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
          | _ => exact absurd hrd (by decide)
        dsimp only
        rw [hcw1, hcw2]
        have hdw : ∀ s, applyDeviceWrite c s rd wdata =
            (if rd = .x0 then c else { c with regs := c.regs.set rd wdata }, s) := fun s => by
          cases rd with
          | x0 => rfl
          | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15 => rfl
          | _ => exact absurd hrd (by decide)
        dsimp only
        rw [hdw sh₁, hdw t.2.2, hsh2Eq]
        exact ⟨rfl, himEq, hfEq, rfl⟩

private def checkPureLocal (subr : ByteArray) (off : Nat) : Bool :=
  match bioDecode (readU16LE subr off) (readU16LE subr (off + 2) ++ readU16LE subr off) with
  | some d => bioWellFormedInstr d && decide (archFifoRdMask d.instr.op = 0#4) &&
      decide (archEventRd d.instr.op = false) &&
      (match d.instr.op with
       | .LUI _ _ | .AUIPC _ _ | .ADDI _ _ _ | .ANDI _ _ _ | .SRLI _ _ _
       | .JAL _ _ | .JALR _ _ _ | .BEQ _ _ _ | .ADD _ _ _ => true | _ => false) &&
      (match opArchRd d.instr.op with | none => true | some rd => decide (rd.toNat < 16)) &&
      srcOptOk (opSrcRegs d.instr.op).1 && srcOptOk (opSrcRegs d.instr.op).2
  | none => false

/-- `stepCore cid` at any PC in `k41BioHaltFullPcs p` (with `ImemMatchesImage` and `x14 = twTablePc`
at `0x0014` and `sp = 0x0BD0` on store PCs) depends ONLY on `(sh.imems.get cid, sh.fifos.get cid)`:
any two shared states agreeing on core `cid`'s local IMEM and private FIFO `cid` step to the exact
same `(c', im', f')` and agree on `NoQuantumAccess`! -/
private theorem stepCore_k41Bio_halt_local_eq (p : MlKem1BioParam) (cid : CoreId)
    {c : BioCoreState} {sh₁ sh₂ : BioSharedState} (clk : BitVec 30)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (himEq : sh₁.imems.get cid = sh₂.imems.get cid)
    (hfEq : sh₁.fifos.get cid = sh₂.fifos.get cid)
    (him₁ : ImemMatchesImage (sh₁.imems.get cid) (k41BioImg p cid))
    (hpc : c.pc ∈ k41BioHaltFullPcs p)
    (hx14 : c.pc = 0x0014#32 → c.regs.get .x14 = (k41BioLayout p).twTablePc)
    (hsp : (c.pc = 0x0018#32 ∨ c.pc = 0x001a#32 ∨
      c.pc = (k41BioLayout p).cmdLoopPc + 8#32 ∨ c.pc = (k41BioLayout p).cmdLoopPc + 12#32) →
      c.regs.get .sp = k41BioSpBase) :
    let e : BioCoreEnv := { quantum := false, clkCount := clk }
    let r1 := stepCore cid c sh₁ e
    let r2 := stepCore cid c sh₂ e
    r1.1 = r2.1 ∧ r1.2.1.imems.get cid = r2.2.1.imems.get cid ∧
    r1.2.1.fifos.get cid = r2.2.1.fifos.get cid ∧
    (NoQuantumAccess cid c sh₂ → NoQuantumAccess cid c sh₁) := by
  intro e r1 r2
  dsimp only [r1, r2]
  have him₂ : ImemMatchesImage (sh₂.imems.get cid) (k41BioImg p cid) := himEq ▸ him₁
  have hSubS := (k41Bio_driver_subimages p cid).1
  have hSubC := (k41Bio_driver_subimages p cid).2.2.1
  have hfetchEq : ∀ (pc : BitVec 32), pc.toNat + 2 < 0x1000 →
      bioFetchHalf cid sh₁ pc = bioFetchHalf cid sh₂ pc ∧
      bioFetchWord32 cid sh₁ pc = bioFetchWord32 cid sh₂ pc := fun pc hlt => by
    have hread : ∀ a : BitVec 32, a.toNat < 0x1000 →
        bioReadWord32 cid sh₁ a = bioReadWord32 cid sh₂ a := fun a ha => by
      have htop : ((a &&& ~~~3#32).extractLsb' 28 4) = 0#4 := by wnf_omega
      unfold bioReadWord32 routeAddr
      dsimp only
      rw [htop]
      simp only [beq_self_eq_true, ↓reduceIte, himEq]
    have hrh : ∀ a : BitVec 32, a.toNat < 0x1000 →
        bioReadHalf cid sh₁ a = bioReadHalf cid sh₂ a := fun a ha => by
      unfold bioReadHalf
      rw [hread a ha]
    have hpc2 : (pc + 2#32).toNat < 0x1000 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    refine ⟨hrh pc (by omega), ?_⟩
    unfold bioFetchWord32
    rw [hrh pc (by omega), hrh (pc + 2#32) hpc2]
  have hpcLt : (c.pc &&& ~~~1#32).toNat + 2 < 0x1000 := by
    have hle : (c.pc &&& ~~~1#32).toNat ≤ c.pc.toNat := by wnf_omega
    have hlt := k41BioHaltFullPcs_lt p c.pc hpc
    omega
  have ⟨hfh, hfw⟩ := hfetchEq (c.pc &&& ~~~1#32) hpcLt
  cases hdec : bioDecode (bioFetchHalf cid sh₁ (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh₁ (c.pc &&& ~~~1#32)) with
  | none =>
    have h1 : ∀ e', stepCore cid c sh₁ e' = ({ c with trapped := true }, sh₁, .trapped) :=
      fun e' => by
        unfold stepCore
        simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
    have h2 : stepCore cid c sh₂ e = ({ c with trapped := true }, sh₂, .trapped) := by
      unfold stepCore
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, ← hfh, ← hfw, hdec]
    rw [h1 e, h2]
    exact ⟨rfl, himEq, hfEq, fun _ => by
      unfold NoQuantumAccess isWaitingQuantum
      rw [h1]⟩
  | some d =>
    have hdec2 : bioDecode (bioFetchHalf cid sh₂ (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh₂ (c.pc &&& ~~~1#32)) = some d := by rwa [← hfh, ← hfw]
    -- Now handle the 4 special PCs (`0x0014` LW, 4 `SW`s, `cmdLoop+0` fifoPop) + 25 pure PCs!
    have hRunOne : ∀ {c' : BioCoreState} {sh1' sh2' : BioSharedState} {ops : List BioIoOp},
        CoreIoExec cid c sh₁ [clk] c' sh1' ops [c.pc] →
        CoreIoExec cid c sh₂ [clk] c' sh2' ops [c.pc] →
        sh1'.imems.get cid = sh2'.imems.get cid → sh1'.fifos.get cid = sh2'.fifos.get cid →
        (stepCore cid c sh₁ e).1 = (stepCore cid c sh₂ e).1 ∧
        (stepCore cid c sh₁ e).2.1.imems.get cid = (stepCore cid c sh₂ e).2.1.imems.get cid ∧
        (stepCore cid c sh₁ e).2.1.fifos.get cid = (stepCore cid c sh₂ e).2.1.fifos.get cid ∧
        (NoQuantumAccess cid c sh₂ → NoQuantumAccess cid c sh₁) := by
      intro c' sh1' sh2' ops hio1 hio2 him' hf'
      have hnoq1 : NoQuantumAccess cid c sh₁ := (hio1.prefix_safe 0 (Nat.zero_lt_succ 0)).2.1
      have hr1 := hio1.run_eq
      have hr2 := hio2.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hr1 hr2
      rcases h1 : stepCore cid c sh₁ e with ⟨ca, sa, _⟩
      rcases h2 : stepCore cid c sh₂ e with ⟨cb, sb, _⟩
      rw [h1] at hr1
      rw [h2] at hr2
      cases hr1
      cases hr2
      exact ⟨rfl, him', hf', fun _ => hnoq1⟩
    have hPureCheckAll :
        ([0, 4, 8, 12, 16, 28, 32, 36, 40] : List Nat).all (checkPureLocal (subrStart44 p)) = true ∧
        ([2, 4, 10, 14, 16, 18, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56] : List Nat).all
          (checkPureLocal (subrCmdLoop64 p cid)) = true :=
      ⟨by cases p <;> decide,
       by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide⟩
    have hPureDispatch : ∀ {subr : ByteArray} {subrBase : BitVec 32} {off : Nat},
        SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subr 0#32 subrBase →
        (subrBase.toNat + off) % 2 = 0 → off + 4 ≤ subr.size →
        subrBase.toNat + subr.size ≤ 0x1000 →
        c.pc = subrBase + BitVec.ofNat 32 off → checkPureLocal subr off = true →
        (stepCore cid c sh₁ e).1 = (stepCore cid c sh₂ e).1 ∧
        (stepCore cid c sh₁ e).2.1.imems.get cid = (stepCore cid c sh₂ e).2.1.imems.get cid ∧
        (stepCore cid c sh₁ e).2.1.fifos.get cid = (stepCore cid c sh₂ e).2.1.fifos.get cid ∧
        (NoQuantumAccess cid c sh₂ → NoQuantumAccess cid c sh₁) := by
      intro subr subrBase off hsub hEv hF1 hF2 hpcEq hchk
      unfold checkPureLocal at hchk
      have hdSub := bioDecode_of_sub him₁ hsub off hEv hF1 hF2
      rw [hpcEq] at hdec
      rw [hdec] at hdSub
      rw [← hdSub] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hns : match d.instr.op with
          | .LUI _ _ | .AUIPC _ _ | .ADDI _ _ _ | .ANDI _ _ _ | .SRLI _ _ _
          | .JAL _ _ | .JALR _ _ _ | .BEQ _ _ _ | .ADD _ _ _ => True | _ => False := by
        cases ho : d.instr.op <;> rw [ho] at hchk <;> first | trivial | cases hchk.1.1.1.2
      have hrd : match opArchRd d.instr.op with | none => True | some rd => rd.toNat < 16 := by
        cases hord : opArchRd d.instr.op with
        | none => trivial
        | some rd =>
          have h2 := hchk.1.1.2
          rw [hord] at h2
          exact of_decide_eq_true h2
      have hMain := stepCore_pure_local_eq (e := e) hnt hnp (hpcEq.symm ▸ hdec) hdec2
        himEq hfEq hchk.1.1.1.1.1.1 hchk.1.1.1.1.1.2 hchk.1.1.1.1.2 hns hrd ⟨hchk.1.2, hchk.2⟩
      have hZero := stepCore_pure_local_eq (e := { quantum := false }) hnt hnp
        (hpcEq.symm ▸ hdec) hdec2 himEq hfEq hchk.1.1.1.1.1.1 hchk.1.1.1.1.1.2
        hchk.1.1.1.1.2 hns hrd ⟨hchk.1.2, hchk.2⟩
      exact ⟨hMain.1, hMain.2.1, hMain.2.2.1, fun hq => by
        unfold NoQuantumAccess isWaitingQuantum at hq ⊢
        rwa [hZero.2.2.2]⟩
    have hSwAgree : ∀ {subr : ByteArray} {subrBase : BitVec 32} {off : Nat} {rs2 : Reg}
        {imm : Int64} {sz : Nat},
        SubImageAt (bioCryptoImageBytes (k41BioImg p cid)) subr 0#32 subrBase →
        (subrBase.toNat + off) % 2 = 0 → off + 4 ≤ subr.size →
        subrBase.toNat + subr.size ≤ 0x1000 →
        c.pc = subrBase + BitVec.ofNat 32 off →
        c.regs.get .sp = k41BioSpBase →
        checkSubInstr subr off (.SW rs2 ⟨.x2, .int64 imm⟩) sz = true →
        rs2.toNat < 16 → (k41BioSpBase + imm.toBitVec.setWidth 32).toNat % 4 = 0 →
        (k41BioSpBase + imm.toBitVec.setWidth 32).toNat < 0x1000 →
        (stepCore cid c sh₁ e).1 = (stepCore cid c sh₂ e).1 ∧
        (stepCore cid c sh₁ e).2.1.imems.get cid = (stepCore cid c sh₂ e).2.1.imems.get cid ∧
        (stepCore cid c sh₁ e).2.1.fifos.get cid = (stepCore cid c sh₂ e).2.1.fifos.get cid ∧
        (NoQuantumAccess cid c sh₂ → NoQuantumAccess cid c sh₁) := by
      intro subr subrBase off rs2 imm sz hsub hEv hF1 hF2 hpcEq hspEq hchk hrs2 hal hlt
      obtain ⟨d', hd1, ho', _, hw', hg'⟩ := decode_of_checkSubInstr him₁ hsub hEv hF1 hF2 hchk
      have hd2 : bioDecode (bioFetchHalf cid sh₂ (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh₂ (c.pc &&& ~~~1#32)) = some d' := by
        rw [← hfh, ← hfw, hpcEq]
        exact hd1
      have hio1 := coreIoExec_sw_local (c := c) (sh := sh₁) clk hnt hnp
        (hpcEq.symm ▸ hd1) hw' hg' ho' (by decide) hrs2 (hspEq.symm ▸ ⟨hal, hlt⟩)
      have hio2 := coreIoExec_sw_local (c := c) (sh := sh₂) clk hnt hnp
        hd2 hw' hg' ho' (by decide) hrs2 (hspEq.symm ▸ ⟨hal, hlt⟩)
      exact hRunOne hio1 hio2 (by simp [Vec4.get_set_same, himEq]) hfEq
    simp only [k41BioHaltFullPcs, k41BioProloguePcs, k41BioDispatchHaltPcs, k41BioDispatchFoPcs,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hpc
    have hszS : (subrStart44 p).size = 44 := by cases p <;> rfl
    have hszC : (subrCmdLoop64 p cid).size = 64 := by cases p <;> rfl
    have hbEv : (k41BioLayout p).cmdLoopPc.toNat % 2 = 0 := by cases p <;> decide
    have hFitS : (0#32 : BitVec 32).toNat + (subrStart44 p).size ≤ 0x1000 := by
      rw [hszS]
      decide
    have hFitC : (k41BioLayout p).cmdLoopPc.toNat + (subrCmdLoop64 p cid).size ≤ 0x1000 := by
      rw [hszC]
      cases p <;> decide
    have hPureS : ∀ (off : Nat), off % 2 = 0 → off + 4 ≤ 44 → c.pc = BitVec.ofNat 32 off →
        off ∈ ([0, 4, 8, 12, 16, 28, 32, 36, 40] : List Nat) →
        (stepCore cid c sh₁ e).1 = (stepCore cid c sh₂ e).1 ∧
        (stepCore cid c sh₁ e).2.1.imems.get cid = (stepCore cid c sh₂ e).2.1.imems.get cid ∧
        (stepCore cid c sh₁ e).2.1.fifos.get cid = (stepCore cid c sh₂ e).2.1.fifos.get cid ∧
        (NoQuantumAccess cid c sh₂ → NoQuantumAccess cid c sh₁) := fun off hev hle hpcEq hm =>
      hPureDispatch hSubS (off := off) (by simpa using hev) (by omega) hFitS
        (by simpa using hpcEq) (List.all_eq_true.mp hPureCheckAll.1 off hm)
    have hPureC : ∀ (off : Nat), off % 2 = 0 → off + 4 ≤ 64 →
        c.pc = (k41BioLayout p).cmdLoopPc + BitVec.ofNat 32 off →
        off ∈ ([2, 4, 10, 14, 16, 18, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56] : List Nat) →
        (stepCore cid c sh₁ e).1 = (stepCore cid c sh₂ e).1 ∧
        (stepCore cid c sh₁ e).2.1.imems.get cid = (stepCore cid c sh₂ e).2.1.imems.get cid ∧
        (stepCore cid c sh₁ e).2.1.fifos.get cid = (stepCore cid c sh₂ e).2.1.fifos.get cid ∧
        (NoQuantumAccess cid c sh₂ → NoQuantumAccess cid c sh₁) := fun off hev hle hpcEq hm =>
      hPureDispatch hSubC (off := off) (by omega) (by omega) hFitC hpcEq
        (List.all_eq_true.mp hPureCheckAll.2 off hm)
    rcases hpc with h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact hPureS 0 (by decide) (by decide) h (by decide)
    · exact hPureS 4 (by decide) (by decide) h (by decide)
    · exact hPureS 8 (by decide) (by decide) h (by decide)
    · exact hPureS 12 (by decide) (by decide) h (by decide)
    · exact hPureS 16 (by decide) (by decide) h (by decide)
    · exact hPureS 32 (by decide) (by decide) h (by decide)
    · exact hPureS 36 (by decide) (by decide) h (by decide)
    · exact hPureS 40 (by decide) (by decide) h (by decide)
    · obtain ⟨d', hd1, ho', _, hw', hg'⟩ := decode_of_checkSubInstr him₁ hSubS (off := 20)
        (by decide) (by omega) hFitS
        (by cases p <;> decide :
          checkSubInstr (subrStart44 p) 20 (.LW .x11 ⟨.x14, .int64 (-24)⟩) 4 = true)
      have hd2 : bioDecode (bioFetchHalf cid sh₂ (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh₂ (c.pc &&& ~~~1#32)) = some d' := by
        rw [← hfh, ← hfw, h]
        simpa using hd1
      have haOk : (c.regs.get .x14 + (-24 : Int64).toBitVec.setWidth 32).toNat % 4 = 0 ∧
          (c.regs.get .x14 + (-24 : Int64).toBitVec.setWidth 32).toNat < 0x1000 := by
        rw [hx14 h]
        cases p <;> decide
      have hd1' : bioDecode (bioFetchHalf cid sh₁ (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh₁ (c.pc &&& ~~~1#32)) = some d' := by
        rw [h]
        simpa using hd1
      have hio1 := coreIoExec_lw_local (c := c) (sh := sh₁) clk hnt hnp
        hd1' hw' hg' ho' (by decide) (by decide) (by decide) haOk
      have hio2 := coreIoExec_lw_local (c := c) (sh := sh₂) clk hnt hnp
        hd2 hw' hg' ho' (by decide) (by decide) (by decide) haOk
      rw [himEq] at hio1
      exact hRunOne hio1 hio2 himEq hfEq
    · exact hSwAgree hSubS (off := 24) (rs2 := .x11) (imm := 32) (sz := 2)
        (by decide) (by omega) hFitS (by simpa using h)
        (hsp (.inl h)) (by cases p <;> decide) (by decide) (by decide) (by decide)
    · exact hSwAgree hSubS (off := 26) (rs2 := .x0) (imm := 8) (sz := 2)
        (by decide) (by omega) hFitS (by simpa using h)
        (hsp (.inr (.inl h))) (by cases p <;> decide) (by decide) (by decide) (by decide)
    · exact hPureS 28 (by decide) (by decide) h (by decide)
    · obtain ⟨d', hd1, ho', _, hw', hg'⟩ := decode_of_checkSubInstr him₁ hSubC (off := 0)
        (by omega) (by omega) hFitC
        (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide :
          checkSubInstr (subrCmdLoop64 p cid) 0 (.ADD .x10 .x0 (fifoReg cid)) 2 = true)
      have hd2 : bioDecode (bioFetchHalf cid sh₂ (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh₂ (c.pc &&& ~~~1#32)) = some d' := by
        rw [← hfh, ← hfw, h]
        simpa using hd1
      have hd1' : bioDecode (bioFetchHalf cid sh₁ (c.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh₁ (c.pc &&& ~~~1#32)) = some d' := by
        rw [h]
        simpa using hd1
      cases hfe : (sh₁.fifos.get cid).entries with
      | nil =>
        have hfe2 : (sh₂.fifos.get cid).entries = [] := hfEq ▸ hfe
        have hfm : archFifoRdMask (.ADD .x10 .x0 (fifoReg cid)) = 1#4 <<< cid.val := by
          rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> rfl
        have hst1 : ∀ e', stepCore cid c sh₁ e' = (c, sh₁, .blocked (.fifoEmpty cid)) :=
          fun e' => by
            rw [stepCore_eq_clean_of_wellFormed cid c sh₁ e' hnt hnp hd1' hw', ho']
            unfold stepCoreCleanOp checkArchReadBlock
            rw [hfm]
            have hr : (sh₁.fifos.get cid).readable = false := by simp [BioFifo.readable, hfe]
            rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;>
              simp [firstEmptyFifo, hr, show (3 : Fin 4).val = 3 from rfl]
        have hst2 : stepCore cid c sh₂ e = (c, sh₂, .blocked (.fifoEmpty cid)) := by
          rw [stepCore_eq_clean_of_wellFormed cid c sh₂ e hnt hnp hd2 hw', ho']
          unfold stepCoreCleanOp checkArchReadBlock
          rw [hfm]
          have hr : (sh₂.fifos.get cid).readable = false := by simp [BioFifo.readable, hfe2]
          rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;>
            simp [firstEmptyFifo, hr, show (3 : Fin 4).val = 3 from rfl]
        rw [hst1 e, hst2]
        exact ⟨rfl, himEq, hfEq, fun _ => by
          unfold NoQuantumAccess isWaitingQuantum
          rw [hst1]⟩
      | cons v rest =>
        have hfe2 : (sh₂.fifos.get cid).entries = v :: rest := hfEq ▸ hfe
        have hio1 := coreIoExec_cmv_fifoPop (c := c) (sh := sh₁) (fid := cid) (rd := .x10)
          clk hnt hnp hd1' hw' hg' ho' (by decide) (by decide) hfe
        have hio2 := coreIoExec_cmv_fifoPop (c := c) (sh := sh₂) (fid := cid) (rd := .x10)
          clk hnt hnp hd2 hw' hg' ho' (by decide) (by decide) hfe2
        exact hRunOne hio1 hio2 himEq (by simp [Vec4.get_set_same, hfEq])
    · exact hPureC 2 (by decide) (by decide) h (by decide)
    · exact hPureC 4 (by decide) (by decide) h (by decide)
    · exact hSwAgree hSubC (off := 8) (rs2 := .x11) (imm := 0) (sz := 2)
        (by omega) (by omega) hFitC h (hsp (.inr (.inr (.inl h))))
        (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide)
    · exact hPureC 10 (by decide) (by decide) h (by decide)
    · exact hSwAgree hSubC (off := 12) (rs2 := .x10) (imm := 4) (sz := 2)
        (by omega) (by omega) hFitC h (hsp (.inr (.inr (.inr h))))
        (by cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide)
    · exact hPureC 14 (by decide) (by decide) h (by decide)
    · exact hPureC 16 (by decide) (by decide) h (by decide)
    · exact hPureC 18 (by decide) (by decide) h (by decide)
    · exact hPureC 20 (by decide) (by decide) h (by decide)
    · exact hPureC 24 (by decide) (by decide) h (by decide)
    · exact hPureC 28 (by decide) (by decide) h (by decide)
    · exact hPureC 32 (by decide) (by decide) h (by decide)
    · exact hPureC 36 (by decide) (by decide) h (by decide)
    · exact hPureC 40 (by decide) (by decide) h (by decide)
    · exact hPureC 44 (by decide) (by decide) h (by decide)
    · exact hPureC 48 (by decide) (by decide) h (by decide)
    · exact hPureC 52 (by decide) (by decide) h (by decide)
    · exact hPureC 56 (by decide) (by decide) h (by decide)
    · -- cmdLoopPc + 60: impossible since `bioDecode = none` contradicted `hdec : ... = some d`!
      have hNoneSub : bioDecode (readU16LE (subrCmdLoop64 p cid) 60)
          (readU16LE (subrCmdLoop64 p cid) (60 + 2) ++
            readU16LE (subrCmdLoop64 p cid) 60) = none := by
        cases p <;> rcases coreId_four_cases cid with rfl | rfl | rfl | rfl <;> decide
      have hNone := (bioDecode_of_sub him₁ hSubC 60 (by omega) (by omega) hFitC).trans hNoneSub
      rw [h] at hdec
      rw [hNone] at hdec
      cases hdec

/-- Helper: at step `k = 8` (`pc = 0x0014`) of `k41Bio_halt_full_exec`, `x14 = twTablePc`. -/
private theorem k41Bio_halt_step8_x14 (p : MlKem1BioParam) (cid : CoreId) (_flags : BitVec 24)
    (c₀ : BioCoreState) (sh₀ : BioSharedState) (clks : List (BitVec 30)) (hclks : clks.length = 32)
    (hnt : c₀.trapped = false) (hnp : c₀.pendingWb = none) (hpc : c₀.pc = 0#32)
    (him : ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid)) :
    (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (clks.take 8))).1.regs.get .x14 =
      (k41BioLayout p).twTablePc := by
  match clks, hclks with
  | k0 :: k1 :: k2 :: k3 :: k4 :: k5 :: k6 :: k7 :: _, _ =>
    have hSubS := (k41Bio_driver_subimages p cid).1
    have hszS : (subrStart44 p).size = 44 := by cases p <;> rfl
    have hFitS : (0#32 : BitVec 32).toNat + (subrStart44 p).size ≤ 0x1000 := by
      rw [hszS]
      decide
    have ha0 : (0#32 : BitVec 32) + BitVec.ofNat 32 0 = 0x0000#32 := by decide
    have ha4 : (0#32 : BitVec 32) + BitVec.ofNat 32 4 = 0x0004#32 := by decide
    have ha8 : (0#32 : BitVec 32) + BitVec.ofNat 32 8 = 0x0008#32 := by decide
    have ha12 : (0#32 : BitVec 32) + BitVec.ofNat 32 12 = 0x000c#32 := by decide
    have ha16 : (0#32 : BitVec 32) + BitVec.ofNat 32 16 = 0x0010#32 := by decide
    have ha32 : (0#32 : BitVec 32) + BitVec.ofNat 32 32 = 0x0020#32 := by decide
    have ha36 : (0#32 : BitVec 32) + BitVec.ofNat 32 36 = 0x0024#32 := by decide
    have ha40 : (0#32 : BitVec 32) + BitVec.ofNat 32 40 = 0x0028#32 := by decide
    obtain ⟨d0, hd0, ho0, hs0, hw0, hg0⟩ := decode_of_checkSubInstr him hSubS (off := 0)
      (by decide) (by omega) hFitS
      (by cases p <;> decide : checkSubInstr (subrStart44 p) 0 (.LUI .x2 (.int64 1)) 4 = true)
    rw [ha0] at hd0
    have h0 := step_lui (c := c₀) (sh := sh₀) k0 hnt hnp (hpc.symm ▸ hd0)
      hw0 hg0 ho0 (by decide) (by decide)
    let c1 : BioCoreState := { c₀ with pc := 0x0004#32, regs := c₀.regs.set .x2 0x1000#32 }
    have h0' : CoreIoExec cid c₀ sh₀ [k0] c1 sh₀ [] [0x0000#32] := by
      rw [hpc, hs0, show ((0#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0004#32 by decide,
        show ((1 : Int64).toBitVec.setWidth 32 <<< 12) = 0x1000#32 by decide] at h0
      exact h0
    obtain ⟨d1, hd1, ho1, hs1, hw1, hg1⟩ := decode_of_checkSubInstr him hSubS (off := 4)
      (by decide) (by omega) hFitS
      (by cases p <;> decide :
        checkSubInstr (subrStart44 p) 4 (.ADDI .x2 .x2 (.int64 (-1072))) 4 = true)
    rw [ha4] at hd1
    have h1 := step_alu1 (c := c1) (sh := sh₀) (rd := .x2) (rs := .x2)
      (f := fun x => x + (-1072 : Int64).toBitVec.setWidth 32) k1 hnt hnp hd1 hw1 hg1
      (by decide) (by decide) (by decide) (.inl ⟨-1072, ho1, rfl⟩)
    let c2 : BioCoreState := { c1 with pc := 0x0008#32, regs := c1.regs.set .x2 k41BioSpBase }
    have h1' : CoreIoExec cid c1 sh₀ [k1] c2 sh₀ [] [0x0004#32] := by
      rw [hs1, show c1.pc = 0x0004#32 from rfl,
        show ((0x0004#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0008#32 by decide,
        show c1.regs.get .x2 = 0x1000#32 from rfl,
        show (0x1000#32 : BitVec 32) + (-1072 : Int64).toBitVec.setWidth 32 = k41BioSpBase
          by decide] at h1
      exact h1
    obtain ⟨d2, hd2, ho2, hs2, hw2, hg2⟩ := decode_of_checkSubInstr him hSubS (off := 8)
      (by decide) (by omega) hFitS
      (by cases p <;> decide : checkSubInstr (subrStart44 p) 8 (.LUI .x3 (.int64 1)) 4 = true)
    rw [ha8] at hd2
    have h2 := step_lui (c := c2) (sh := sh₀) k2 hnt hnp hd2 hw2 hg2 ho2 (by decide) (by decide)
    let c3 : BioCoreState := { c2 with pc := 0x000c#32, regs := c2.regs.set .x3 0x1000#32 }
    have h2' : CoreIoExec cid c2 sh₀ [k2] c3 sh₀ [] [0x0008#32] := by
      rw [hs2, show c2.pc = 0x0008#32 from rfl,
        show ((0x0008#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x000c#32 by decide,
        show ((1 : Int64).toBitVec.setWidth 32 <<< 12) = 0x1000#32 by decide] at h2
      exact h2
    obtain ⟨d3, hd3, ho3, hs3, hw3, hg3⟩ := decode_of_checkSubInstr him hSubS (off := 12)
      (by decide) (by omega) hFitS
      (by cases p <;> decide :
        checkSubInstr (subrStart44 p) 12 (.ADDI .x3 .x3 (.int64 (-767))) 4 = true)
    rw [ha12] at hd3
    have h3 := step_alu1 (c := c3) (sh := sh₀) (rd := .x3) (rs := .x3)
      (f := fun x => x + (-767 : Int64).toBitVec.setWidth 32) k3 hnt hnp hd3 hw3 hg3
      (by decide) (by decide) (by decide) (.inl ⟨-767, ho3, rfl⟩)
    let c4 : BioCoreState := { c3 with pc := 0x0010#32, regs := c3.regs.set .x3 k41BioQ32 }
    have h3' : CoreIoExec cid c3 sh₀ [k3] c4 sh₀ [] [0x000c#32] := by
      rw [hs3, show c3.pc = 0x000c#32 from rfl,
        show ((0x000c#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0010#32 by decide,
        show c3.regs.get .x3 = 0x1000#32 from rfl,
        show (0x1000#32 : BitVec 32) + (-767 : Int64).toBitVec.setWidth 32 = k41BioQ32
          by decide] at h3
      exact h3
    obtain ⟨d4, hd4, ho4, hs4, hw4, hg4⟩ := decode_of_checkSubInstr him hSubS (off := 16)
      (by decide) (by omega) hFitS
      (by cases p <;> decide : checkSubInstr (subrStart44 p) 16 (.JAL .x1 (.int64 16)) 4 = true)
    rw [ha16] at hd4
    have h4 := step_jal (c := c4) (sh := sh₀) k4 hnt hnp hd4 hw4 hg4 ho4 (by decide)
    let c5 : BioCoreState := { c4 with pc := 0x0020#32, regs := c4.regs.set .x1 0x0014#32 }
    have h4' : CoreIoExec cid c4 sh₀ [k4] c5 sh₀ [] [0x0010#32] := by
      rw [hs4, show c4.pc = 0x0010#32 from rfl,
        show ((0x0010#32 &&& ~~~1#32) + (16 : Int64).toBitVec.setWidth 32) &&& ~~~1#32 = 0x0020#32
          by decide,
        show (0x0010#32 &&& ~~~1#32) + BitVec.ofNat 32 4 = 0x0014#32 by decide] at h4
      exact h4
    obtain ⟨d5, hd5, ho5, hs5, hw5, hg5⟩ := decode_of_checkSubInstr him hSubS (off := 32)
      (by decide) (by omega) hFitS
      (by cases p <;> decide : checkSubInstr (subrStart44 p) 32 (.AUIPC .x14 (.int64 1)) 4 = true)
    rw [ha32] at hd5
    have h5 := step_auipc (c := c5) (sh := sh₀) k5 hnt hnp hd5 hw5 hg5 ho5 (by decide) (by decide)
    let c6 : BioCoreState := { c5 with pc := 0x0024#32, regs := c5.regs.set .x14 0x1020#32 }
    have h5' : CoreIoExec cid c5 sh₀ [k5] c6 sh₀ [] [0x0020#32] := by
      rw [hs5, show c5.pc = 0x0020#32 from rfl,
        show ((0x0020#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0024#32 by decide,
        show (0x0020#32 &&& ~~~1#32) + ((1 : Int64).toBitVec.setWidth 32 <<< 12) = 0x1020#32
          by decide] at h5
      exact h5
    obtain ⟨d6, hd6, ho6, hs6, hw6, hg6⟩ := decode_of_checkSubInstr him hSubS (off := 36)
      (by decide) (by omega) hFitS
      (by cases p <;> decide :
        checkSubInstr (subrStart44 p) 36 (.ADDI .x14 .x14 (.int64 (startImm6b p))) 4 = true)
    rw [ha36] at hd6
    have htwEq : (0x1020#32 : BitVec 32) + (startImm6b p).toBitVec.setWidth 32 =
        (k41BioLayout p).twTablePc := by cases p <;> decide
    have h6 := step_alu1 (c := c6) (sh := sh₀) (rd := .x14) (rs := .x14)
      (f := fun x => x + (startImm6b p).toBitVec.setWidth 32) k6 hnt hnp hd6 hw6 hg6
      (by decide) (by decide) (by decide) (.inl ⟨startImm6b p, ho6, rfl⟩)
    let c7 : BioCoreState :=
      { c6 with pc := 0x0028#32, regs := c6.regs.set .x14 (k41BioLayout p).twTablePc }
    have h6' : CoreIoExec cid c6 sh₀ [k6] c7 sh₀ [] [0x0024#32] := by
      rw [hs6, show c6.pc = 0x0024#32 from rfl,
        show ((0x0024#32 &&& ~~~1#32) + BitVec.ofNat 32 4) &&& ~~~1#32 = 0x0028#32 by decide,
        show c6.regs.get .x14 = 0x1020#32 from rfl, htwEq] at h6
      exact h6
    obtain ⟨d7, hd7, ho7, _, hw7, hg7⟩ := decode_of_checkSubInstr him hSubS (off := 40)
      (by decide) (by omega) hFitS
      (by cases p <;> decide : checkSubInstr (subrStart44 p) 40 (.JALR .x0 .x1 (.int64 0)) 4 = true)
    rw [ha40] at hd7
    have h7 := step_jalr_ra (c := c7) (sh := sh₀) k7 hnt hnp hd7 hw7 hg7 ho7
    have hAll :=
      h0'.trans (h1'.trans (h2'.trans (h3'.trans (h4'.trans (h5'.trans (h6'.trans h7))))))
    have hrun := hAll.run_eq
    simp only [List.cons_append, List.nil_append] at hrun
    change (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs [k0, k1, k2, k3, k4, k5, k6, k7])).1.regs.get
        .x14 = _
    rw [hrun]
    rfl

/-- Single-lane prefix invariant for the 32-step `k4_1bio` halt execution. -/
def K41BioHaltLaneInv (p : MlKem1BioParam) (cid : CoreId) (flags : BitVec 24)
    (c : BioCoreState) (im : Imem) (f : BioFifo) : Prop :=
  ∃ (c₀ : BioCoreState) (sh₀ : BioSharedState) (k : Nat) (pre : List (BitVec 30)),
    CoreResetReady c₀ ∧ ImemMatchesImage (sh₀.imems.get cid) (k41BioImg p cid) ∧
    (sh₀.fifos.get cid).entries = [(K41BioCmd.halt 7#8 flags).word] ∧
    k ≤ 32 ∧ pre.length = k ∧
    let (ck, shk) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs pre)
    c = ck ∧ im = shk.imems.get cid ∧ f = shk.fifos.get cid

/-- Single-lane transition lemma shared by `k41BioBatch4HaltSpec` and
`k41Bio_singleCore_coreFair_terminates`: proves `NoQuantumAccess`, `Batch4LaneFrame`,
`K41BioHaltLaneInv` preservation, completion stability, monotone rank, and strict rank drop
whenever `0 < k41BioHaltRank p c`. -/
theorem k41Bio_halt_lane_step (p : MlKem1BioParam) (cid : CoreId) (flags : BitVec 24)
    {c : BioCoreState} {sh : BioSharedState} (clk : BitVec 30)
    (hInv : K41BioHaltLaneInv p cid flags c (sh.imems.get cid) (sh.fifos.get cid)) :
    let r := stepCore cid c sh { quantum := false, clkCount := clk }
    NoQuantumAccess cid c sh ∧ Batch4LaneFrame cid sh r.2.1 ∧
    K41BioHaltLaneInv p cid flags r.1 (r.2.1.imems.get cid) (r.2.1.fifos.get cid) ∧
    ((c.trapped = true ∧ c.pc = (k41BioLayout p).trapPc ∧ (sh.fifos.get cid).entries = []) →
      (r.1.trapped = true ∧ r.1.pc = (k41BioLayout p).trapPc ∧
        (r.2.1.fifos.get cid).entries = [])) ∧
    k41BioHaltRank p r.1 ≤ k41BioHaltRank p c ∧
    (0 < k41BioHaltRank p c → k41BioHaltRank p r.1 < k41BioHaltRank p c) := by
  rcases hInv with ⟨c₀, sh₀, k, pre, hR0, him₀, hf₀, hkLe, hpreL, hcEq, himEq, hfEq⟩
  by_cases hlt : k < 32
  · let full := pre ++ [clk] ++ List.replicate (31 - k) 0#30
    have hfullL : full.length = 32 := by
      simp [full, hpreL]
      omega
    have htkK : full.take k = pre := by simp [full, List.append_assoc, ← hpreL]
    have htkK1 : full.take (k + 1) = pre ++ [clk] := by
      have h : (pre ++ ([clk] ++ List.replicate (31 - k) 0#30)).take (pre.length + 1) =
          pre ++ [clk] := by
        rw [List.take_append, List.take_of_length_le (Nat.le_succ _)]
        simp [Nat.add_sub_cancel_left]
      simpa [full, List.append_assoc, hpreL] using h
    obtain ⟨_, _, _, hIo, _, _, htrEnd, _, _⟩ :=
      k41Bio_halt_full_exec p cid flags c₀ sh₀ full hfullL hR0.2.1 hR0.2.2.1 hR0.1 him₀ hf₀
    have hPrefK := k41Bio_halt_prefix_inv p cid flags c₀ sh₀ full hfullL hR0.2.1 hR0.2.2.1
      hR0.1 him₀ hf₀ k hkLe
    rw [htkK] at hPrefK
    have hps := hIo.prefix_safe k (by omega)
    rw [htkK] at hps
    have hkLtP : k < (k41BioHaltFullPcs p).length :=
      (k41BioHaltFullPcs_length p).symm ▸ hlt
    have hpcK : c.pc = (k41BioHaltFullPcs p)[k]'hkLtP := by
      have h := hIo.pcs_at k (by omega)
      rw [htkK] at h
      rw [hcEq]
      exact h
    have hpcMem : c.pc ∈ k41BioHaltFullPcs p := by
      rw [hpcK]
      exact List.getElem_mem _
    have hntC : c.trapped = false := by
      rw [hcEq]
      exact hps.1
    have hnpC : c.pendingWb = none := by
      rw [hcEq]
      exact hPrefK.1
    have himSh : ImemMatchesImage (sh.imems.get cid) (k41BioImg p cid) := by
      rw [himEq]
      exact hPrefK.2.1
    have hIdxOf : ∀ (pc0 : BitVec 32) (j : Nat),
        (List.range 32).all (fun i =>
          decide ((k41BioHaltFullPcs p).getD i 0#32 = pc0) == decide (i = j)) = true →
        c.pc = pc0 → k = j := fun pc0 j hall heq => by
      rw [hpcK] at heq
      have h := beq_iff_eq.mp (List.all_eq_true.mp hall k (List.mem_range.mpr hlt))
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLtP] at h
      simpa [heq] using congrArg (· = true) h
    have hsp1 : c.pc = 0x0004#32 → c.regs.get .sp = 0x1000#32 := fun h4 => by
      have hk1 := hIdxOf 0x0004#32 1 (by cases p <;> decide) h4
      rw [hcEq]
      exact hPrefK.2.2.2.1 hk1
    have hsp2 : c.pc ≠ 0x0000#32 → c.pc ≠ 0x0004#32 → c.regs.get .sp = k41BioSpBase :=
      fun h0 h4 => by
        rw [hcEq]
        exact hPrefK.2.2.2.2.1 (by
          by_cases h2 : 2 ≤ k
          · exact h2
          · exfalso
            have h01 : k = 0 ∨ k = 1 := by omega
            rcases h01 with rfl | rfl
            · exact h0 hpcK
            · exact h4 hpcK)
    have hx14 : c.pc = 0x0014#32 → c.regs.get .x14 = (k41BioLayout p).twTablePc := fun h14 => by
      have hk8 := hIdxOf 0x0014#32 8 (by cases p <;> decide) h14
      subst hk8
      have h8 := k41Bio_halt_step8_x14 p cid flags c₀ sh₀ full hfullL hR0.2.1 hR0.2.2.1 hR0.1 him₀
      rwa [htkK, ← hcEq] at h8
    have ⟨_, _, hfrStep, _, _⟩ :=
      stepCore_k41Bio_halt_step p cid clk hntC hnpC himSh hpcMem hsp1 hsp2
    have hloc := stepCore_k41Bio_halt_local_eq p cid clk
      hntC hnpC himEq hfEq himSh hpcMem hx14 (fun hst => hsp2
        (by rcases hst with h | h | h | h <;> rw [h] <;> cases p <;> decide)
        (by rcases hst with h | h | h | h <;> rw [h] <;> cases p <;> decide))
    dsimp only at hloc
    have hstepRun : bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (pre ++ [clk])) =
        let (ck, shk) := bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs pre)
        let r := stepCore cid ck shk { quantum := false, clkCount := clk }
        (r.1, r.2.1) := by
      rw [show nonQuantumEnvs (pre ++ [clk]) = nonQuantumEnvs pre ++
        [{ quantum := false, clkCount := clk }] by simp [nonQuantumEnvs], bioCoreSteps_append]
      rfl
    have hnoq : NoQuantumAccess cid c sh := hloc.2.2.2 (hcEq.symm ▸ hps.2.1)
    have hRankDrop : k41BioHaltRank p (stepCore cid c sh { quantum := false, clkCount := clk }).1 <
        k41BioHaltRank p c := by
      have hrCur : k41BioHaltRank p c = 32 - k := by
        unfold k41BioHaltRank
        rw [hntC]
        simp only [Bool.false_eq_true, ↓reduceIte, hpcK, k41BioHaltFullPcs_idxOf_at p k hlt]
      rw [hrCur, hloc.1, hcEq]
      have hc1Eq : (stepCore cid (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs pre)).1
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs pre)).2
          { quantum := false, clkCount := clk }).1 =
          (bioCoreSteps cid c₀ sh₀ (nonQuantumEnvs (full.take (k + 1)))).1 := by
        rw [htkK1, hstepRun]
      rw [hc1Eq]
      by_cases hlt1 : k + 1 < 32
      · have hnt1 := (hIo.prefix_safe (k + 1) (by omega)).1
        have hpc1 := hIo.pcs_at (k + 1) (by omega)
        unfold k41BioHaltRank
        rw [hnt1]
        simp only [Bool.false_eq_true, ↓reduceIte, hpc1, k41BioHaltFullPcs_idxOf_at p (k + 1) hlt1]
        omega
      · have hk31 : k + 1 = 32 := by omega
        rw [hk31, List.take_of_length_le (by omega), hIo.run_eq]
        unfold k41BioHaltRank
        simp only [htrEnd, ↓reduceIte]
        omega
    refine ⟨hnoq, hfrStep,
      ⟨c₀, sh₀, k + 1, pre ++ [clk], hR0, him₀, hf₀, by omega, by simp [hpreL], ?_⟩,
      fun hD => absurd (hntC.symm.trans hD.1) (by decide),
      Nat.le_of_lt hRankDrop, fun _ => hRankDrop⟩
    rw [hstepRun]
    dsimp only
    rw [← hcEq]
    exact ⟨hloc.1, hloc.2.1, hloc.2.2.1⟩
  · have hk32 : k = 32 := by omega
    subst hk32
    obtain ⟨_, _, _, hIo, _, _, htrEnd, _, _⟩ :=
      k41Bio_halt_full_exec p cid flags c₀ sh₀ pre hpreL hR0.2.1 hR0.2.2.1 hR0.1 him₀ hf₀
    have hcTr : c.trapped = true := by
      rw [hcEq, hIo.run_eq]
      exact htrEnd
    have hst : stepCore cid c sh { quantum := false, clkCount := clk } =
        (c, sh, .blocked .trapped) := by
      unfold stepCore
      simp [hcTr]
    have hnoq : NoQuantumAccess cid c sh := by
      unfold NoQuantumAccess isWaitingQuantum stepCore
      simp [hcTr]
    have hrz : k41BioHaltRank p c = 0 := by
      unfold k41BioHaltRank
      simp [hcTr]
    rw [hst]
    exact ⟨hnoq, .refl cid sh,
      ⟨c₀, sh₀, 32, pre, hR0, him₀, hf₀, by decide, hpreL, hcEq, himEq, hfEq⟩,
      id, Nat.le_refl _, fun hpos => by omega⟩

/-- **4-Core `KahnMultiCore.Batch4ProductSpec` for ALL 12 `k4_1bio` Binaries:**
Packages all 4 independent BIO core lanes (`cid ∈ Fin 4`) parameterized by `p : MlKem1BioParam`
with arbitrary per-lane 24-bit `flags : BitVec 24`! -/
noncomputable def k41BioBatch4HaltSpec (p : MlKem1BioParam) :
    Batch4ProductSpec (BitVec 24)
      (fun cid im => ImemMatchesImage im (k41BioImg p cid))
      (fun _ _ => True)
      (fun _ flags f => f.push (K41BioCmd.halt 7#8 flags).word)
      (fun _ _ c f => c.trapped = true ∧ c.pc = (k41BioLayout p).trapPc ∧ f.entries = []) where
  fifoEvCfg := batch4FifoEmptyCfg
  LaneInv := K41BioHaltLaneInv p
  LaneDone := fun _ c f => c.trapped = true ∧ c.pc = (k41BioLayout p).trapPc ∧ f.entries = []
  LaneRank := fun _ c _ _ => k41BioHaltRank p c
  init_lane := fun cid flags bio0 _ hR => by
    let sh0' : BioSharedState :=
      { bio0.shared with
        fifos := bio0.shared.fifos.set cid
          ((bio0.shared.fifos.get cid).push (K41BioCmd.halt 7#8 flags).word) }
    refine ⟨bio0.cores.get cid, sh0', 0, [], hR.2.1 cid, hR.2.2.2.2.2 cid, ?_, by decide, rfl,
      rfl, rfl, (Vec4.get_set_same _ _ _).symm⟩
    simp [sh0', Vec4.get_set_same, BioFifo.push, BioFifo.writable, bioFifoDepth, hR.2.2.1 cid]
  step_lane := fun cid flags _ _ clk hInv _ _ =>
    let h := k41Bio_halt_lane_step p cid flags clk hInv
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  rank_zero_done := fun cid flags c _ _ hInv hz => by
    rcases hInv with ⟨c₀, sh₀, k, pre, hR0, him₀, hf₀, hkLe, hpreL, hcEq, _, hfEq⟩
    by_cases hlt : k < 32
    · let full := pre ++ List.replicate (32 - k) 0#30
      have hfullL : full.length = 32 := by
        simp [full, hpreL]
        omega
      have htkK : full.take k = pre := by simp [full, ← hpreL]
      obtain ⟨_, _, _, hIo, _, _, _, _, _⟩ :=
        k41Bio_halt_full_exec p cid flags c₀ sh₀ full hfullL hR0.2.1 hR0.2.2.1 hR0.1 him₀ hf₀
      have hnt := (hIo.prefix_safe k (by omega)).1
      rw [htkK] at hnt
      rw [← hcEq] at hnt
      have hpc := hIo.pcs_at k (by omega)
      rw [htkK] at hpc
      rw [← hcEq] at hpc
      unfold k41BioHaltRank at hz
      rw [hnt] at hz
      simp only [Bool.false_eq_true, ↓reduceIte, hpc, k41BioHaltFullPcs_idxOf_at p k hlt] at hz
      omega
    · have hk32 : k = 32 := by omega
      subst hk32
      obtain ⟨_, _, _, hIo, _, hpcEnd, htrEnd, _, hfEnd⟩ :=
        k41Bio_halt_full_exec p cid flags c₀ sh₀ pre hpreL hR0.2.1 hR0.2.2.1 hR0.1 him₀ hf₀
      rw [hIo.run_eq] at hcEq hfEq
      exact ⟨hcEq.symm ▸ htrEnd, hcEq.symm ▸ hpcEnd, hfEq.symm ▸ hfEnd⟩
  done_post := fun _ _ _ _ _ _ hD => hD
  laneClks := fun _ => List.replicate 32 0#30
  lanePcs := fun _ => k41BioHaltFullPcs p
  lanePostPc := fun _ => (k41BioLayout p).trapPc
  lane_exec := fun cid flags c₀ sh₀ _ hR0 him₀ _ _ ⟨f₀, hf₀Empty, hfFeed⟩ => by
    have hfEnt : (sh₀.fifos.get cid).entries = [(K41BioCmd.halt 7#8 flags).word] := by
      rw [hfFeed]
      simp [BioFifo.push, BioFifo.writable, bioFifoDepth, hf₀Empty]
    obtain ⟨c₁, sh₁, ops, hIo, hLane, hpc₁, htr₁, _, hf₁⟩ :=
      k41Bio_halt_full_exec p cid flags c₀ sh₀ (List.replicate 32 0#30)
        List.length_replicate hR0.2.1 hR0.2.2.1 hR0.1 him₀ hfEnt
    exact ⟨c₁, sh₁, ops, hIo, hLane, hpc₁, htr₁, hpc₁, hf₁⟩

/-- **Single-Core `CoreFair` Termination Across ALL 12 `k4_1bio_{512,768,1024}_c{0..3}` Binaries:**
Proves `Kraken.LeadsTo` directly from `KrakenKit.CoreFairLiveness.CoreFair evs cid` (zero
persistence hypothesis!) via `singleCore_fair_terminates_of_coreFair_done`! -/
theorem k41Bio_singleCore_coreFair_terminates (p : MlKem1BioParam) (cid : CoreId)
    (flags : BitVec 24) (bio0 : BioSystem) (tr : Nat → BioSystem) (evs : Nat → BioEvent)
    (hEn : bio0.coreEnabled.get cid = true)
    (hOnlyCid : ∀ o : CoreId, o ≠ cid → bio0.coreEnabled.get o = false)
    (hR : CoreResetReady (bio0.cores.get cid))
    (hIm : ImemMatchesImage (bio0.shared.imems.get cid) (k41BioImg p cid))
    (hFifo : (bio0.shared.fifos.get cid).entries = [(K41BioCmd.halt 7#8 flags).word])
    (h0 : tr 0 = bio0)
    (hEv : ∀ i, IsCryptoEnvBioEvent (evs i))
    (hStep : ∀ i, tr (i + 1) = (stepSystem (tr i) (evs i)).1)
    (hFair : CoreFair evs cid) :
    Kraken.LeadsTo (fun _ => True)
      (fun i => ((tr i).cores.get cid).trapped = true ∧
        ((tr i).cores.get cid).pc = (k41BioLayout p).trapPc ∧
        ((tr i).shared.fifos.get cid).entries = []) := by
  let spec := k41BioBatch4HaltSpec p
  let Inv : BioSystem → Prop := fun sys =>
    sys.coreEnabled.get cid = true ∧
    (∀ o : CoreId, o ≠ cid → sys.coreEnabled.get o = false) ∧
    K41BioHaltLaneInv p cid flags (sys.cores.get cid) (sys.shared.imems.get cid)
      (sys.shared.fifos.get cid)
  let rank : BioSystem → Nat := fun sys => k41BioHaltRank p (sys.cores.get cid)
  have hInv0 : Inv (tr 0) := by
    rw [h0]
    exact ⟨hEn, hOnlyCid, bio0.cores.get cid, bio0.shared, 0, [], hR, hIm, hFifo, by decide, rfl,
      rfl, rfl, rfl⟩
  have hStepSelf : ∀ (s : BioSystem) (clk : BitVec 30), Inv s →
      Inv (stepSystem s (.coreStep cid clk)).1 ∧
      rank (stepSystem s (.coreStep cid clk)).1 ≤ rank s ∧
      (0 < rank s → rank (stepSystem s (.coreStep cid clk)).1 < rank s) := by
    intro s clk ⟨hEnS, hOnlyS, hLaneS⟩
    have h := k41Bio_halt_lane_step p cid flags clk hLaneS
    simp only [stepSystem, hEnS, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases h1 : stepCore cid (s.cores.get cid) s.shared { clkCount := clk } with ⟨c', sh', _⟩
    rw [h1] at h
    dsimp only [rank] at h ⊢
    refine ⟨⟨hEnS, hOnlyS, ?_⟩, ?_, fun hpos => ?_⟩
    · simpa only [Vec4.get_set_same] using h.2.2.1
    · simpa only [Vec4.get_set_same] using h.2.2.2.2.1
    · simpa only [Vec4.get_set_same] using h.2.2.2.2.2 hpos
  have hInvPres : ∀ s ev, Inv s → IsCryptoEnvBioEvent ev →
      Inv (stepSystem s ev).1 ∧ rank (stepSystem s ev).1 ≤ rank s := by
    intro s ev hInvS hEvS
    refine cryptoEnv_step_dispatch (P := fun s' => Inv s' ∧ rank s' ≤ rank s) hEvS
      (fun o ho => by
        by_cases heq : o = cid
        · subst o
          exact (k41Bio_halt_lane_step p cid flags 0#30 hInvS.2.2).1
        · have hdis := hInvS.2.1 o heq
          rw [hdis] at ho
          cases ho)
      (fun s' hv => by
        refine ⟨⟨hv.2.1 ▸ hInvS.1, fun o ho => hv.2.1 ▸ hInvS.2.1 o ho,
          hv.1 ▸ hv.2.2.1 ▸ hv.2.2.2.1 ▸ hInvS.2.2⟩, ?_⟩
        simp only [rank, hv.1]
        exact Nat.le_refl _)
      (fun o clk ho => by
        by_cases heq : o = cid
        · subst o
          exact ⟨(hStepSelf s clk hInvS).1, (hStepSelf s clk hInvS).2.1⟩
        · have hdis := hInvS.2.1 o heq
          rw [hdis] at ho
          cases ho)
  exact singleCore_fair_terminates_of_coreFair_done hInv0 hEv hStep
    (fun s ev hI hE => (hInvPres s ev hI hE).1)
    (fun s ev hI hE => (hInvPres s ev hI hE).2)
    (fun s clk hI hPos => (hStepSelf s clk hI).2.2 hPos)
    hFair (fun s ⟨_, _, hL⟩ hz => spec.rank_zero_done cid flags _ _ _ hL hz)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlKem1Bio

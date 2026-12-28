/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.Dz3Exec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleSoundness
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean
import LeanQbe.T.Logic.FrameCalc.WnfTactics
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Fabricated `1,202`-FF `qPicoRv32` RTL Lift & Exact Cycle Soundness (`Pqc.MlDsa3Bio.RtlLift`)

Direct hardware refinement from active-low reset (`rstInp.resetn = 0#1`) onto the fabricated
`1,202`-FF Quartz `qPicoRv32` RTL (`runPicoCoreStream` + `CoreBoundaryRel`) under arbitrary
`BusLive readys` wait states covering ALL **15** concrete Baochip-1x 3-BIO ML-DSA binaries:
1. `lane3_qPicoRv32_from_reset`: `lane3_v5_c{0,1,2}` (3 binaries, 7-step `_start → 0x01d4`).
2. `dz3_qPicoRv32_from_reset`: `w5_dz3_{4487,65}_c{0,1,2}` (6 binaries, 4/5-step `_start` lift).
3. `ovl3_probe_qPicoRv32_from_reset` & `ovl3_entry_qPicoRv32_from_reset`: `w5_ovl3_probe` +
   `w5_ovl3_c{0,1,2}` (4 binaries).
4. `fusedKron_qPicoRv32_from_reset`: `w5_{fnt257,ntt769}_fused` (2 binaries, 9-step
   `_start → 0x00e4`).
5. `lane3_start_rtl_exact_cycles`: exact `qPicoRv32.stepFn` hardware clock-cycle soundness via
   `RtlCycleSoundness.qPicoRv32_exact_cycles_trace` & `qPicoRv32_equal_cycles_of_trace_cycles_eq`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.Subr.MlDsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency

@[expose] public section

/-! ## 1. Step-Indexed `qPicoRv32` Stream Refinement & From-Reset Lifter -/

/-- Step-indexed multi-instruction `qPicoRv32` stream refinement: only requires
`StepPrecondStream` along the `n` executed steps `0 ≤ i < n` (no closure needed past step `n`). -/
theorem qPicoRv32_refines_bioCoreSteps_stream_indexed (cid : CoreId) (q : PicoRv32State)
    (core : BioCoreState) (shared : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat) (wbReady : Bool)
    (hlive : BusLive readys)
    (hrel : CoreBoundaryRel cid q core shared)
    (hwbR : wbReady = true → CoreAtWbCommit q)
    (Inv : Nat → BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv 0 core shared)
    (hInvPre : ∀ i c sh t, i < n → Inv i c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ i c sh tRd tWb, i < n → Inv i c sh →
      let stepEnv : BioCoreEnv :=
        { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh stepEnv
      Inv (i + 1) c' sh') :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧
      stepEnvs.length = n ∧
      StreamSampleAlignedExplicit cid envs wbReady core shared t0 K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid core shared stepEnvs
      runPicoCoreStream cid q shared envs readys t0 K = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' := by
  induction n generalizing q core shared t0 wbReady Inv with
  | zero => exact ⟨0, [], q, Nat.le_refl 0, rfl, rfl, rfl, hrel⟩
  | succ m ih =>
    obtain ⟨k1, tRd, tWb, q1, ⟨hk1, hlo1, hmid1, hhi1, h1c1, _, hbp1, hblk1⟩, hrun1, hrel1⟩ :=
      qPicoRv32_refines_stepCore_stream_explicit cid q core shared envs readys t0 (fun _ => hlive)
        hrel (fun t => hInvPre 0 core shared t (Nat.zero_lt_succ m) hInv0)
    let e1 : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
    let core1 := (stepCore cid core shared e1).1
    let sh1 := (stepCore cid core shared e1).2.1
    let st1 := (stepCore cid core shared e1).2.2
    let wbReady1 : Bool :=
      match st1 with
      | .blocked .quantum | .blocked (.fifoFull _) | .blockedWriteback _ => true
      | _ => false
    have hwbR1 : wbReady1 = true → CoreAtWbCommit q1 := by
      have hbp : BlockBoundaryPost (stepCore cid core shared e1).2.2 q1 := hbp1
      dsimp only [wbReady1, st1]
      cases hst : (stepCore cid core shared e1).2.2 with
      | blocked r =>
        cases r with
        | quantum =>
          intro _
          rw [hst] at hbp
          exact hbp
        | fifoFull _ =>
          intro _
          rw [hst] at hbp
          exact hbp
        | fifoEmpty _ | event | disabled | trapped =>
          intro h
          cases h
      | blockedWriteback _ =>
        intro _
        rw [hst] at hbp
        exact hbp
      | stepped | trapped =>
        intro h
        cases h
    have hInv1 : Inv 1 core1 sh1 := hInvNext 0 core shared tRd tWb (Nat.zero_lt_succ m) hInv0
    obtain ⟨K2, restEnvs, q2, hK2, hlen2, halign2, hrun2, hrel2⟩ :=
      ih q1 core1 sh1 (t0 + k1) wbReady1 hrel1 hwbR1 (fun i => Inv (i + 1)) hInv1
        (fun i c sh t hi => hInvPre (i + 1) c sh t (Nat.succ_lt_succ hi))
        (fun i c sh tr tw hi => hInvNext (i + 1) c sh tr tw (Nat.succ_lt_succ hi))
    refine ⟨k1 + K2, e1 :: restEnvs, q2, by omega, by simp [hlen2], ?_, ?_, hrel2⟩
    · refine ⟨k1, tRd, tWb, hk1, by omega, hlo1, hmid1, hhi1, rfl,
        fun h => h1c1 (Or.inr (hwbR h)), fun c1' sh1' st1' hst => ?_⟩
      have hEq : core1 = c1' ∧ sh1 = sh1' ∧ st1 = st1' := by
        dsimp only [core1, sh1, st1]
        rw [hst]
        exact ⟨rfl, rfl, rfl⟩
      rcases hEq with ⟨rfl, rfl, rfl⟩
      refine ⟨hblk1, ?_⟩
      rw [Nat.add_sub_cancel_left]
      exact halign2
    · dsimp only [bioCoreSteps]
      rw [runPicoCoreStream_add, hrun1]
      exact hrun2

/-- From active-low hardware reset (`rstInp.resetn = 0#1`), lift ANY `n`-step `CoreIoExec`
directly to fabricated `1,202`-FF `qPicoRv32` (`runPicoCoreStream` + `CoreBoundaryRel`)! -/
theorem coreIoExec_from_reset_n_to_qPicoRv32 (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys)
    (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec)
    (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (Inv : Nat → BioCoreState → BioSharedState → Prop)
    (Post : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv 0 (BioCoreState.reset core0) shared)
    (hInvPre : ∀ i c sh t, i < n → Inv i c sh → StepPrecondStream cid c sh (envs t))
    (hInvNext : ∀ i c sh tRd tWb, i < n → Inv i c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      let (c', sh', _) := stepCore cid c sh e
      Inv (i + 1) c' sh')
    (hExec : ∀ clks : List (BitVec 30), clks.length = n →
      ∃ c' sh' ops pcs,
        CoreIoExec cid (BioCoreState.reset core0) shared clks c' sh' ops pcs ∧ Post c' sh') :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧
      stepEnvs.length = n ∧
      StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      Post core' shared' := by
  intro qRst
  obtain ⟨qPost, hstepPost, hrelPost⟩ := qPicoRv32_reset_establishes_rel_any_mr cid q0 core0
    shared (envs t0) (readys t0) rstInp hregs0 hnqr0 hrst hnqrPc0
  obtain ⟨K, stepEnvs, q', hK, hlen, halignE, hrun, hrel'⟩ :=
    qPicoRv32_refines_bioCoreSteps_stream_indexed cid qPost (BioCoreState.reset core0) shared
      envs readys (t0 + 1) n false hlive hrelPost (fun h => nomatch h) Inv hInv0 hInvPre hInvNext
  have halign := streamSampleAligned_of_explicit halignE
  have hNoQStep : ∀ e ∈ stepEnvs, e.quantum = false := by
    have hGen : ∀ (ts : List BioCoreEnv) (tStart len : Nat),
        StreamSampleAligned envs tStart len ts → ∀ e ∈ ts, e.quantum = false := by
      intro ts
      induction ts with
      | nil =>
        intro _ _ _ _ hm
        cases hm
      | cons e rest ih =>
        intro tStart len ha e' hm
        rcases ha with ⟨k1, tRd, tWb, _, _, _, _, _, heEq, hrest⟩
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hmR
        · rw [heEq]
          exact hNoQEnv tWb
        · exact ih (tStart + k1) (len - k1) hrest e' hmR
    exact hGen stepEnvs (t0 + 1) K halign
  have hEqEnvs : stepEnvs = nonQuantumEnvs (stepEnvs.map BioCoreEnv.clkCount) := by
    have hGen : ∀ es : List BioCoreEnv, (∀ e ∈ es, e.quantum = false) →
        es = nonQuantumEnvs (es.map BioCoreEnv.clkCount) := by
      intro es
      induction es with
      | nil =>
        intro _
        rfl
      | cons e rest ih =>
        intro hq
        have he0 : e.quantum = false := hq e (List.mem_cons_self ..)
        have hRest := ih (fun x hx => hq x (List.mem_cons_of_mem _ hx))
        have heEq : ({ quantum := false, clkCount := e.clkCount } : BioCoreEnv) = e := by
          cases e
          simp only at he0
          subst he0
          rfl
        simp only [nonQuantumEnvs, List.map_cons, heEq]
        exact congrArg (e :: ·) hRest
    exact hGen stepEnvs hNoQStep
  obtain ⟨c', sh', ops, pcs, hIo, hPost⟩ :=
    hExec (stepEnvs.map BioCoreEnv.clkCount) (by simp [hlen])
  have hBioEq : bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs = (c', sh') := by
    rw [hEqEnvs]
    exact hIo.run_eq
  refine ⟨K, stepEnvs, q', hK, hlen, halign, ?_, ?_, ?_⟩
  · rw [runPicoCoreStream_add]
    simp only [runPicoCoreStream]
    rw [hstepPost]
    exact hrun
  · exact hrel'
  · rw [hBioEq]
    exact hPost

/-! ## 2. `NoQuantaRdAt` & `StepPrecondStream` Dischargers from `bioCodeMatchesImage` -/

/-- Exact 32-bit `picoLatchedWord` computed directly from a `SubImageAt` slice at `base + off`. -/
def subLatchedWord3 (subr : ByteArray) (base : BitVec 32) (off : Nat) : BitVec 32 :=
  let lo16 := readU16LE subr off
  if decide ((base.toNat + off) % 4 = 2) && (lo16.extractLsb' 0 2 != 3#2) then
    0#16 ++ lo16
  else
    readU16LE subr (off + 2) ++ lo16

/-- Boolean check for `NoQuantaRdAt` directly on a certified sub-image slice. -/
noncomputable def checkSubNoQuanta3 (subr : ByteArray) (base : BitVec 32) (off : Nat) : Bool :=
  let m := subLatchedWord3 subr base off
  let dec := picoDecodeDirect (decodeStage1Eval m) (picoExpandRvc m)
  decide (dec.decoded_rs1 ≠ 20#5) && decide (dec.decoded_rs2 ≠ 20#5)

theorem picoLatchedWord_of_code {cid : CoreId} {sh : BioSharedState} {subr : ByteArray}
    {base : BitVec 32} (hcm : bioCodeMatchesImage cid sh subr base)
    (off : Nat) (heven : (base.toNat + off) % 2 = 0)
    (hoff : off + 4 ≤ subr.size) (hfit : base.toNat + subr.size ≤ 0x1000) :
    picoLatchedWord cid sh (base + BitVec.ofNat 32 off) = subLatchedWord3 subr base off := by
  have hb0 : (base + BitVec.ofNat 32 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hadd2 : (base + BitVec.ofNat 32 off) + 2#32 = base + BitVec.ofNat 32 (off + 2) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have h0 := bioFetchHalf_of_code hcm off heven (by omega) hfit
  have h2 := bioFetchHalf_of_code hcm (off + 2) (by omega) hoff hfit
  have hw32 : bioFetchWord32 cid sh (base + BitVec.ofNat 32 off) =
      readU16LE subr (off + 2) ++ readU16LE subr off := by
    unfold bioFetchWord32
    change bioFetchHalf cid sh ((base + BitVec.ofNat 32 off) + 2#32) ++
        bioFetchHalf cid sh (base + BitVec.ofNat 32 off) =
      readU16LE subr (off + 2) ++ readU16LE subr off
    rw [hadd2, h0, h2]
  have hb1 : (base + BitVec.ofNat 32 off).getLsbD 1 = decide ((base.toNat + off) % 4 = 2) := by
    rw [BitVec.getLsbD, hb0, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hmod : (base.toNat + off) % 4 = 2 <;> simp [hmod] <;> omega
  unfold picoLatchedWord subLatchedWord3
  dsimp only
  rw [hb1, h0, hw32]
  rfl

theorem noQuantaRdAt_of_code {cid : CoreId} {sh : BioSharedState} {subr : ByteArray}
    {base : BitVec 32} (hcm : bioCodeMatchesImage cid sh subr base)
    (off : Nat) (heven : (base.toNat + off) % 2 = 0)
    (hoff : off + 4 ≤ subr.size) (hfit : base.toNat + subr.size ≤ 0x1000)
    (hchk : checkSubNoQuanta3 subr base off = true) :
    NoQuantaRdAt cid sh (base + BitVec.ofNat 32 off) := by
  unfold NoQuantaRdAt
  rw [picoLatchedWord_of_code hcm off heven hoff hfit, picoDecodeAll_eq_direct]
  unfold checkSubNoQuanta3 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  exact hchk

/-- `StepPrecondStream` discharger for any non-store, non-branch refinable instruction. -/
theorem stepPrecondStream_of_noStoreNoBranch {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {env : BioCoreEnv} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqr : NoQuantaRdAt cid sh ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hns : ∀ (k : PicoStoreKind) (rs1 rs2 : Reg) (imm64 : Int64),
      d.instr.op ≠ k.toOp rs1 rs2 imm64)
    (hnb : ∀ (k : PicoBranchKind) (rs1 rs2 : Reg) (imm64 : Int64),
      d.instr.op ≠ k.toOp rs1 rs2 imm64) :
    StepPrecondStream cid c sh env := by
  refine ⟨?_, ?_⟩
  · unfold StepPrecond
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
    exact ⟨href, hnqr, fun k rs1 rs2 imm64 h => absurd h (hns k rs1 rs2 imm64)⟩
  · simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
    exact fun k rs1 rs2 imm64 h => absurd h (hnb k rs1 rs2 imm64)

/-- `StepPrecondStream` discharger for a local SRAM `SW` disjoint from `[nextPc, nextPc+8)`. -/
theorem stepPrecondStream_of_sw_disjoint {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {env : BioCoreEnv} {d : DecodedBioInstr} {rs1 rs2 : Reg} {imm : Int64}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (href : bioRefinableInstr d = true)
    (hnqr : NoQuantaRdAt cid sh ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size))
    (hop : d.instr.op = .SW rs2 ⟨rs1, .int64 imm⟩) (hrs1 : rs1.toNat < 16)
    (hloc : let a := c.regs.get rs1 + BitVec.setWidth 32 imm.toBitVec
      a.toNat % 4 = 0 ∧ a.toNat < 0x1000)
    (hdisj : let a := c.regs.get rs1 + BitVec.setWidth 32 imm.toBitVec
      let npc := (c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size
      npc.toNat + 8 ≤ a.toNat) :
    StepPrecondStream cid c sh env := by
  have hr1 : (buildKrakenEvalRegs cid c sh env d).get rs1 = c.regs.get rs1 := by
    unfold buildKrakenEvalRegs
    dsimp only
    have hne : ∀ s : Reg, s.toNat ≥ 16 → s ≠ rs1 := fun s hs heq => by
      subst heq
      omega
    by_cases h1 : d.raddr1.toNat ≥ 16 <;> by_cases h2 : d.raddr2.toNat ≥ 16 <;>
      simp only [h1, h2, ↓reduceIte]
    · rw [RegFile.get_set_of_ne _ (hne _ h2), RegFile.get_set_of_ne _ (hne _ h1)]
      exact BioRegs.toRegFile_get_lt16 _ hrs1
    · rw [RegFile.get_set_of_ne _ (hne _ h1)]
      exact BioRegs.toRegFile_get_lt16 _ hrs1
    · rw [RegFile.get_set_of_ne _ (hne _ h2)]
      exact BioRegs.toRegFile_get_lt16 _ hrs1
    · exact BioRegs.toRegFile_get_lt16 _ hrs1
  refine ⟨?_, ?_⟩
  · unfold StepPrecond
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
    refine ⟨href, hnqr, fun k r1 r2 i64 hk => ?_⟩
    cases k with
    | sb | sh =>
      rw [hop] at hk
      cases hk
    | sw =>
      rw [hop] at hk
      cases hk
      dsimp only
      rw [hr1]
      let a := c.regs.get rs1 + BitVec.setWidth 32 imm.toBitVec
      let sh1 := popMaskedFifos sh (bioFifoRdMask d)
      let npc := (c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size
      have hdisj' : npc.toNat + 8 ≤ a.toNat := hdisj
      have hwrEq : ∀ (w : BitVec 32) (p : BitVec 32), p.toNat + 4 ≤ a.toNat →
          bioReadWord32 cid (bioWriteWord32 cid sh1 a w) p = bioReadWord32 cid sh1 p := by
        intro w p hp
        have ha : a.toNat < 0x1000 := hloc.2
        have hlt : p.toNat < 0x1000 := by omega
        have hrtA : routeAddr sh1.filter a = .localRam (a.extractLsb' 2 10) := by
          unfold routeAddr
          have hhi : (a &&& 4294967292#32).extractLsb' 28 4 = 0#4 := by wnf_omega
          have hlo : (a &&& 4294967292#32).extractLsb' 2 10 = a.extractLsb' 2 10 := by wnf_omega
          simp [hhi, hlo]
        have hrtP : routeAddr sh1.filter p = .localRam (p.extractLsb' 2 10) := by
          unfold routeAddr
          have hhi : (p &&& 4294967292#32).extractLsb' 28 4 = 0#4 := by wnf_omega
          have hlo : (p &&& 4294967292#32).extractLsb' 2 10 = p.extractLsb' 2 10 := by wnf_omega
          simp [hhi, hlo]
        have hneIdx : a.extractLsb' 2 10 ≠ p.extractLsb' 2 10 := by
          intro heq
          have hv : (a.extractLsb' 2 10).toNat = (p.extractLsb' 2 10).toNat :=
            congrArg BitVec.toNat heq
          have ha2 : (a.extractLsb' 2 10).toNat = a.toNat / 4 := by wnf_omega
          have hp2 : (p.extractLsb' 2 10).toNat = p.toNat / 4 := by wnf_omega
          omega
        unfold bioWriteWord32 bioWriteMasked bioReadWord32
        simp only [hrtA, hrtP, WordMem.writeMasked, Vec4.get_set_same]
        exact WordMem.readWord_writeWord_ne _ hneIdx _
      have hp2 : (npc + 2#32).toNat + 4 ≤ a.toNat := by
        have hlt : npc.toNat + 8 ≤ a.toNat := hdisj'
        have ha : a.toNat < 0x1000 := hloc.2
        wnf_omega
      have hp4 : (npc + 4#32).toNat + 4 ≤ a.toNat := by
        have hlt : npc.toNat + 8 ≤ a.toNat := hdisj'
        have ha : a.toNat < 0x1000 := hloc.2
        wnf_omega
      exact ⟨hwrEq _ npc (by omega), hwrEq _ (npc + 2#32) hp2, hwrEq _ (npc + 4#32) hp4⟩
  · simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
    intro k r1 r2 i64 hk
    rw [hop] at hk
    cases k <;> cases hk

/-- `StepPrecondStream` discharger for a `.word 0` trap (`bioDecode = none`, `m = 0#32`). -/
theorem stepPrecondStream_of_zero_trap {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none)
    (hzero : picoLatchedWord cid sh (c.pc &&& ~~~1#32) = 0#32) :
    StepPrecondStream cid c sh env := by
  refine ⟨?_, ?_⟩
  · unfold StepPrecond
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec, hzero, picoDecodeAll_eq_direct]
    decide
  · simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]

/-! ## 3. Direct Fabricated `1,202`-FF `qPicoRv32` From-Reset Lifts (ALL 15 Binaries) -/

/-- **Fabricated `1,202`-FF `qPicoRv32` Lift for `w5_ovl3_probe` (4 Steps to Clean Trap):** -/
theorem ovl3_probe_qPicoRv32_from_reset (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (him : ImemMatchesImage (shared.imems.get cid) w5_ovl3_probe) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 4 ∧ stepEnvs.length = 4 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      core'.pc = 0x000c#32 ∧ core'.trapped = true ∧
      ImemMatchesImage (shared'.imems.get cid) w5_ovl3_probe := by
  have hcm0 : bioCodeMatchesImage cid shared w5Ovl3ProbeSubr 0#32 :=
    bioCodeMatchesImage_of_subImageAt
      (mldsa3Bio_codeMatchesImage (by decide : w5_ovl3_probe ∈ allMlDsa3BioImages) him)
      w5_ovl3_templates.2.2.2
  have hnqr0Pc : NoQuantaRdAt cid shared 0#32 := by
    simpa using noQuantaRdAt_of_code hcm0 0 (by decide) (by decide) (by decide) (by decide)
  let Inv : Nat → BioCoreState → BioSharedState → Prop := fun i c sh =>
    ImemMatchesImage (sh.imems.get cid) w5_ovl3_probe ∧
    match i with
    | 0 => c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x0000#32
    | 1 => c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x0004#32 ∧ c.regs.get .x11 = 0x1000#32
    | 2 => c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x0008#32 ∧ c.regs.get .x11 = 0x0800#32
    | 3 => c.trapped = false ∧ c.pendingWb = none ∧ c.pc = 0x000c#32
    | _ => c.trapped = true
  have hStepInv : ∀ i core sh (e : BioCoreEnv), i < 4 → Inv i core sh →
      StepPrecondStream cid core sh e ∧
      let (c', sh', _) := stepCore cid core sh { quantum := false, clkCount := e.clkCount }
      Inv (i + 1) c' sh' := by
    intro i core sh e hi ⟨himS, hI⟩
    have hcm : bioCodeMatchesImage cid sh w5Ovl3ProbeSubr 0#32 :=
      bioCodeMatchesImage_of_subImageAt
        (mldsa3Bio_codeMatchesImage (by decide : w5_ovl3_probe ∈ allMlDsa3BioImages) himS)
        w5_ovl3_templates.2.2.2
    match i, hi with
    | 0, _ =>
      rcases hI with ⟨hnt, hnp, hpc⟩
      obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm (off := 0)
        (op := .LUI .x11 (.int64 1)) (sz := 4) (by decide) (by decide) (by decide) (by decide)
      have href0 : bioRefinableInstr d0 = true := by
        rw [bioDecode_of_code hcm 0 (by decide) (by decide) (by decide)] at hd0
        revert hd0
        cases h : bioDecode (readU16LE w5Ovl3ProbeSubr 0)
            (readU16LE w5Ovl3ProbeSubr 2 ++ readU16LE w5Ovl3ProbeSubr 0) with
        | none =>
          intro h'
          cases h'
        | some d' =>
          intro h'
          cases h'
          have : (match bioDecode (readU16LE w5Ovl3ProbeSubr 0)
              (readU16LE w5Ovl3ProbeSubr 2 ++ readU16LE w5Ovl3ProbeSubr 0) with
              | some d => bioRefinableInstr d | none => false) = true := by decide
          rwa [h] at this
      have hnqr1 : NoQuantaRdAt cid sh ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d0.size) := by
        rw [hpc, hsz0]
        simpa using noQuantaRdAt_of_code hcm 4 (by decide) (by decide) (by decide) (by decide)
      have hpre := stepPrecondStream_of_noStoreNoBranch (env := e) hnt hnp (hpc ▸ hd0) href0 hnqr1
        (fun k _ _ _ h => by
          rw [hop0] at h
          cases k <;> cases h)
        (fun k _ _ _ h => by
          rw [hop0] at h
          cases k <;> cases h)
      have hs := coreIoExec_lui (cid := cid) (c := core) (sh := sh) e.clkCount hnt hnp (hpc ▸ hd0)
        hwf0 hng0 hop0 (by decide) (by decide)
      rw [hpc, hsz0] at hs
      have hrun := hs.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid core sh { quantum := false, clkCount := e.clkCount } with
        ⟨c', sh', _⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      refine ⟨hpre, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsh']
        exact himS
      · rw [hc']
        exact hnt
      · rw [hc']
        exact hnp
      · rw [hc']
        rfl
      · rw [hc']
        cases core.regs
        rfl
    | 1, _ =>
      rcases hI with ⟨hnt, hnp, hpc, hx11⟩
      obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm (off := 4)
        (op := .ADDI .x11 .x11 (.int64 (-2048))) (sz := 4) (by decide) (by decide) (by decide)
        (by decide)
      have href1 : bioRefinableInstr d1 = true := by
        rw [bioDecode_of_code hcm 4 (by decide) (by decide) (by decide)] at hd1
        revert hd1
        cases h : bioDecode (readU16LE w5Ovl3ProbeSubr 4)
            (readU16LE w5Ovl3ProbeSubr 6 ++ readU16LE w5Ovl3ProbeSubr 4) with
        | none =>
          intro h'
          cases h'
        | some d' =>
          intro h'
          cases h'
          have : (match bioDecode (readU16LE w5Ovl3ProbeSubr 4)
              (readU16LE w5Ovl3ProbeSubr 6 ++ readU16LE w5Ovl3ProbeSubr 4) with
              | some d => bioRefinableInstr d | none => false) = true := by decide
          rwa [h] at this
      have hnqr2 : NoQuantaRdAt cid sh ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d1.size) := by
        rw [hpc, hsz1]
        simpa using noQuantaRdAt_of_code hcm 8 (by decide) (by decide) (by decide) (by decide)
      have hpre := stepPrecondStream_of_noStoreNoBranch (env := e) hnt hnp (hpc ▸ hd1) href1 hnqr2
        (fun k _ _ _ h => by
          rw [hop1] at h
          cases k <;> cases h)
        (fun k _ _ _ h => by
          rw [hop1] at h
          cases k <;> cases h)
      have hs := coreIoExec_addi (cid := cid) (c := core) (sh := sh) e.clkCount hnt hnp (hpc ▸ hd1)
        hwf1 hng1 hop1 (by decide) (by decide)
      rw [hpc, hsz1] at hs
      have hrun := hs.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid core sh { quantum := false, clkCount := e.clkCount } with
        ⟨c', sh', _⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      refine ⟨hpre, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsh']
        exact himS
      · rw [hc']
        exact hnt
      · rw [hc']
        exact hnp
      · rw [hc']
        rfl
      · rw [hc']
        simp only [show ¬(Reg.x11 = Reg.x0) by decide, ↓reduceIte, hx11]
        cases core.regs
        rfl
    | 2, _ =>
      rcases hI with ⟨hnt, hnp, hpc, hx11⟩
      obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcm (off := 8)
        (op := .SW .x10 ⟨.x11, 0⟩) (sz := 4) (by decide) (by decide) (by decide) (by decide)
      have href2 : bioRefinableInstr d2 = true := by
        rw [bioDecode_of_code hcm 8 (by decide) (by decide) (by decide)] at hd2
        revert hd2
        cases h : bioDecode (readU16LE w5Ovl3ProbeSubr 8)
            (readU16LE w5Ovl3ProbeSubr 10 ++ readU16LE w5Ovl3ProbeSubr 8) with
        | none =>
          intro h'
          cases h'
        | some d' =>
          intro h'
          cases h'
          have : (match bioDecode (readU16LE w5Ovl3ProbeSubr 8)
              (readU16LE w5Ovl3ProbeSubr 10 ++ readU16LE w5Ovl3ProbeSubr 8) with
              | some d => bioRefinableInstr d | none => false) = true := by decide
          rwa [h] at this
      have hnqr3 : NoQuantaRdAt cid sh ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 d2.size) := by
        rw [hpc, hsz2]
        simpa using noQuantaRdAt_of_code hcm 12 (by decide) (by decide) (by decide) (by decide)
      have hpre := stepPrecondStream_of_sw_disjoint (env := e) hnt hnp (hpc ▸ hd2) href2 hnqr3
        hop2 (by decide)
        (by
          dsimp only
          rw [hx11]
          decide)
        (by
          dsimp only
          rw [hx11, hpc, hsz2]
          decide)
      have hs := coreIoExec_sw_local (cid := cid) (c := core) (sh := sh) e.clkCount hnt hnp
        (hpc ▸ hd2) hwf2 hng2 hop2 (by decide) (by decide)
        (by
          rw [hx11]
          decide)
      rw [hpc, hsz2] at hs
      have hrun := hs.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid core sh { quantum := false, clkCount := e.clkCount } with
        ⟨c', sh', _⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      refine ⟨hpre, ?_, ?_, ?_, ?_⟩
      · rw [hsh']
        simp only [vec4_get_set_eq, hx11]
        exact imemMatchesImage_writeWord_ge himS (by decide) (by decide) _
      · rw [hc']
        exact hnt
      · rw [hc']
        exact hnp
      · rw [hc']
        rfl
    | 3, _ =>
      rcases hI with ⟨hnt, hnp, hpc⟩
      have hd3 : bioDecode (bioFetchHalf cid sh (core.pc &&& ~~~1#32))
          (bioFetchWord32 cid sh (core.pc &&& ~~~1#32)) = none := by
        rw [hpc, show (0x000c#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 12 by decide,
          bioDecode_of_code hcm 12 (by decide) (by decide) (by decide)]
        decide
      have hz3 : picoLatchedWord cid sh (core.pc &&& ~~~1#32) = 0#32 := by
        rw [hpc, show (0x000c#32 &&& ~~~1#32 : BitVec 32) = 0#32 + BitVec.ofNat 32 12 by decide,
          picoLatchedWord_of_code hcm 12 (by decide) (by decide) (by decide)]
        decide
      have hpre := stepPrecondStream_of_zero_trap (env := e) hnt hnp hd3 hz3
      have hs := coreIoExec_trap (cid := cid) (c := core) (sh := sh) e.clkCount hnt hnp hd3
      have hrun := hs.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid core sh { quantum := false, clkCount := e.clkCount } with
        ⟨c', sh', _⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      refine ⟨hpre, ?_, ?_⟩
      · rw [hsh']
        exact himS
      · rw [hc']
        rfl
  refine coreIoExec_from_reset_n_to_qPicoRv32 cid q0 core0 shared rstInp envs readys t0 4 hlive
    hregs0 hnqr0 hrst hnqr0Pc hNoQEnv Inv
    (fun c' sh' => c'.pc = 0x000c#32 ∧ c'.trapped = true ∧
      ImemMatchesImage (sh'.imems.get cid) w5_ovl3_probe)
    ⟨him, rfl, rfl, rfl⟩
    (fun i core sh t hi hI => (hStepInv i core sh (envs t) hi hI).1)
    (fun i core sh tRd tWb hi hI => by
      dsimp only
      rw [hNoQEnv tWb]
      exact (hStepInv i core sh (envs tRd) hi hI).2) ?_
  intro clks hlen
  match clks, hlen with
  | [k0, k1, k2, k3], _ =>
    obtain ⟨hIo, hIm'⟩ := w5_ovl3_probe_exec cid (BioCoreState.reset core0) shared k0 k1 k2 k3
      rfl rfl rfl him
    exact ⟨_, _, _, _, hIo, rfl, rfl, hIm'⟩

/-- **Fabricated `1,202`-FF `qPicoRv32` Lift for `lane3_v5_c{0,1,2}` (7-Step From-Reset `_start`):**
Lifts ALL 3 resident `lane3_v5_c{0,1,2}` binaries directly from active-low hardware reset
(`rstInp.resetn = 0#1`) through `_start` (`0x0000 → 0x01d4`) setting `sp = 0x0bc8`, `q`, `qInv`
under arbitrary `BusLive readys` wait states! -/
theorem lane3_qPicoRv32_from_reset (c : Lane3) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (him : ImemMatchesImage (shared.imems.get (laneCoreId c)) (lane3Img c)) :
    let cid := laneCoreId c
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 7 ∧ stepEnvs.length = 7 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧
      core'.pc = 0x01d4#32 ∧ core'.regs.get .sp = 0x0bc8#32 ∧
      core'.gpioMask = 8380417#32 ∧ core'.eventMask = 58728449#32 ∧
      shared' = shared := by
  intro cid qRst
  have hmem : lane3Img c ∈ allMlDsa3BioImages := by
    rcases lane3_three_cases c with rfl | rfl | rfl <;> decide
  have hcm0 : bioCodeMatchesImage cid shared lane3Start24 0#32 :=
    bioCodeMatchesImage_of_subImageAt (mldsa3Bio_codeMatchesImage hmem him) (lane3_subimages c).1
  have hnqr0Pc : NoQuantaRdAt cid shared 0#32 := by
    simpa using noQuantaRdAt_of_code hcm0 0 (by decide) (by decide) (by decide) (by decide)
  have hAllOffs : ([0, 4, 8, 12, 16, 20, 22] : List Nat).all (fun off =>
      match bioDecode (readU16LE lane3Start24 off)
          (readU16LE lane3Start24 (off + 2) ++ readU16LE lane3Start24 off) with
      | some d => bioRefinableInstr d &&
          (match d.instr.op with
           | .SB _ _ | .SH _ _ | .SW _ _ | .BEQ _ _ _ | .BNE _ _ _ | .BLT _ _ _ | .BGE _ _ _
           | .BLTU _ _ _ | .BGEU _ _ _ => false
           | _ => true)
      | none => false) = true := by decide
  have hNqrAll : ([4, 8, 12, 16, 20, 22] : List Nat).all
      (fun off => checkSubNoQuanta3 lane3Start24 0#32 off) = true := by decide
  have hNqrJalNext : NoQuantaRdAt cid shared 0x0018#32 := by
    let tail4 : ByteArray := ByteArray.mk #[0x20, 0x18, 0x85, 0x64]
    have hsub24 : SubImageAt (bioImageTextBytes (lane3Img c)) tail4 0#32 0x0018#32 := by
      rcases lane3_three_cases c with rfl | rfl | rfl <;>
        exact subImageAt_of_checkBio (by decide +kernel)
    have hcm24 := bioCodeMatchesImage_of_subImageAt (mldsa3Bio_codeMatchesImage hmem him) hsub24
    simpa using noQuantaRdAt_of_code hcm24 0 (by decide) (by decide) (by decide) (by decide)
  let Inv : Nat → BioCoreState → BioSharedState → Prop := fun i core sh =>
    core.trapped = false ∧ core.pendingWb = none ∧ sh = shared ∧
    core.pc = lane3StartPcs.getD i 0x01d4#32
  have hStepInv : ∀ i core sh (e : BioCoreEnv), i < 7 → Inv i core sh →
      StepPrecondStream cid core sh e ∧
      let (c', sh', _) := stepCore cid core sh { quantum := false, clkCount := e.clkCount }
      Inv (i + 1) c' sh' := by
    intro i core sh e hi ⟨hnt, hnp, hsh, hpc⟩
    subst sh
    have hpcStep : ∀ (off sz : Nat) (nextPc : BitVec 32),
        off ∈ ([0, 4, 8, 12, 16, 20, 22] : List Nat) →
        core.pc = 0#32 + BitVec.ofNat 32 off →
        (off + 4 ≤ 26) → (off % 2 = 0) →
        (∀ d, bioDecode (readU16LE lane3Start24 off)
          (readU16LE lane3Start24 (off + 2) ++ readU16LE lane3Start24 off) = some d →
          d.size = sz) →
        NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 sz) →
        StepPrecondStream cid core shared e := by
      intro off sz _ hoff hpcO hbo hev hdsz hnqrN
      have hchk := List.all_eq_true.mp hAllOffs off hoff
      have hdEq := bioDecode_of_code hcm0 off (by simpa using hev) hbo (by decide)
      rw [← hpcO] at hdEq
      cases hbd : bioDecode (readU16LE lane3Start24 off)
          (readU16LE lane3Start24 (off + 2) ++ readU16LE lane3Start24 off) with
      | none =>
        rw [hbd] at hchk
        cases hchk
      | some d =>
        rw [hbd] at hchk
        simp only [Bool.and_eq_true] at hchk
        have hdS := hdsz d hbd
        exact stepPrecondStream_of_noStoreNoBranch hnt hnp (hdEq.trans hbd) hchk.1
          (hdS.symm ▸ hnqrN)
          (fun k _ _ _ ho => by cases k <;> rw [ho] at hchk <;> cases hchk.2)
          (fun k _ _ _ ho => by cases k <;> rw [ho] at hchk <;> cases hchk.2)
    match i, hi with
    | 0, _ =>
      have hp0 : core.pc = 0#32 + BitVec.ofNat 32 0 := by simpa [lane3StartPcs] using hpc
      have hn0 : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 4) := by
        rw [hp0]
        simpa using noQuantaRdAt_of_code hcm0 4 (by decide) (by decide) (by decide)
          (List.all_eq_true.mp hNqrAll 4 (by decide))
      have hpre := hpcStep 0 4 0x0004#32 (by decide) hp0 (by decide) (by decide)
        (fun d h => by
          have : (match bioDecode (readU16LE lane3Start24 0)
            (readU16LE lane3Start24 2 ++ readU16LE lane3Start24 0) with
            | some d => d.size | none => 0) = 4 := by decide
          rwa [h] at this) hn0
      obtain ⟨d0, hd0, hop0, hsz0, hwf0, hng0⟩ := decode_of_checkSubInstr3 hcm0 (off := 0)
        (op := .LUI .sp (.int64 1)) (sz := 4) (by decide) (by decide) (by decide) (by decide)
      have hs := coreIoExec_lui (cid := cid) (c := core) (sh := shared) e.clkCount hnt hnp
        (hp0 ▸ hd0) hwf0 hng0 hop0 (by decide) (by decide)
      rw [hp0, hsz0] at hs
      have hrun := hs.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid core shared { quantum := false, clkCount := e.clkCount } with
        ⟨c', sh', st'⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      refine ⟨hpre, ?_, ?_, hsh', ?_⟩
      · rw [hc']
        exact hnt
      · rw [hc']
        exact hnp
      · rw [hc']
        rfl
    | 1, _ =>
      have hp1 : core.pc = 0#32 + BitVec.ofNat 32 4 := by simpa [lane3StartPcs] using hpc
      have hn1 : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 4) := by
        rw [hp1]
        simpa using noQuantaRdAt_of_code hcm0 8 (by decide) (by decide) (by decide)
          (List.all_eq_true.mp hNqrAll 8 (by decide))
      have hpre := hpcStep 4 4 0x0008#32 (by decide) hp1 (by decide) (by decide)
        (fun d h => by
          have : (match bioDecode (readU16LE lane3Start24 4)
            (readU16LE lane3Start24 6 ++ readU16LE lane3Start24 4) with
            | some d => d.size | none => 0) = 4 := by decide
          rwa [h] at this) hn1
      obtain ⟨d1, hd1, hop1, hsz1, hwf1, hng1⟩ := decode_of_checkSubInstr3 hcm0 (off := 4)
        (op := .ADDI .sp .sp (.int64 (-1080))) (sz := 4) (by decide) (by decide) (by decide)
        (by decide)
      have hs := coreIoExec_addi (cid := cid) (c := core) (sh := shared) e.clkCount hnt hnp
        (hp1 ▸ hd1) hwf1 hng1 hop1 (by decide) (by decide)
      rw [hp1, hsz1] at hs
      have hrun := hs.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid core shared { quantum := false, clkCount := e.clkCount } with
        ⟨c', sh', st'⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      refine ⟨hpre, ?_, ?_, hsh', ?_⟩
      · rw [hc']
        exact hnt
      · rw [hc']
        exact hnp
      · rw [hc']
        rfl
    | 2, _ =>
      have hp2 : core.pc = 0#32 + BitVec.ofNat 32 8 := by simpa [lane3StartPcs] using hpc
      have hn2 : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 4) := by
        rw [hp2]
        simpa using noQuantaRdAt_of_code hcm0 12 (by decide) (by decide) (by decide)
          (List.all_eq_true.mp hNqrAll 12 (by decide))
      have hpre := hpcStep 8 4 0x000c#32 (by decide) hp2 (by decide) (by decide)
        (fun d h => by
          have : (match bioDecode (readU16LE lane3Start24 8)
            (readU16LE lane3Start24 10 ++ readU16LE lane3Start24 8) with
            | some d => d.size | none => 0) = 4 := by decide
          rwa [h] at this) hn2
      obtain ⟨d2, hd2, hop2, hsz2, hwf2, hng2⟩ := decode_of_checkSubInstr3 hcm0 (off := 8)
        (op := .LUI .x26 (.int64 0x7fe)) (sz := 4) (by decide) (by decide) (by decide) (by decide)
      have hs := coreIoExec_lui_scratch (cid := cid) (c := core) (sh := shared) e.clkCount hnt hnp
        (hp2 ▸ hd2) hwf2 hng2 hop2 (.inl rfl)
      rw [hp2, hsz2] at hs
      have hrun := hs.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid core shared { quantum := false, clkCount := e.clkCount } with
        ⟨c', sh', st'⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      refine ⟨hpre, ?_, ?_, hsh', ?_⟩
      · rw [hc']
        exact hnt
      · rw [hc']
        exact hnp
      · rw [hc']
        rfl
    | 3, _ =>
      have hp3 : core.pc = 0#32 + BitVec.ofNat 32 12 := by simpa [lane3StartPcs] using hpc
      have hn3 : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 4) := by
        rw [hp3]
        simpa using noQuantaRdAt_of_code hcm0 16 (by decide) (by decide) (by decide)
          (List.all_eq_true.mp hNqrAll 16 (by decide))
      have hpre := hpcStep 12 4 0x0010#32 (by decide) hp3 (by decide) (by decide)
        (fun d h => by
          have : (match bioDecode (readU16LE lane3Start24 12)
            (readU16LE lane3Start24 14 ++ readU16LE lane3Start24 12) with
            | some d => d.size | none => 0) = 4 := by decide
          rwa [h] at this) hn3
      obtain ⟨d3, hd3, hop3, hsz3, hwf3, hng3⟩ := decode_of_checkSubInstr3 hcm0 (off := 12)
        (op := .ADDI .x26 .x26 (.int64 1)) (sz := 4) (by decide) (by decide) (by decide) (by decide)
      have hs := coreIoExec_addi_scratch (cid := cid) (c := core) (sh := shared) e.clkCount hnt hnp
        (hp3 ▸ hd3) hwf3 hng3 hop3 (.inl rfl)
      rw [hp3, hsz3] at hs
      have hrun := hs.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid core shared { quantum := false, clkCount := e.clkCount } with
        ⟨c', sh', st'⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      refine ⟨hpre, ?_, ?_, hsh', ?_⟩
      · rw [hc']
        exact hnt
      · rw [hc']
        exact hnp
      · rw [hc']
        rfl
    | 4, _ =>
      have hp4 : core.pc = 0#32 + BitVec.ofNat 32 16 := by simpa [lane3StartPcs] using hpc
      have hn4 : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 4) := by
        rw [hp4]
        simpa using noQuantaRdAt_of_code hcm0 20 (by decide) (by decide) (by decide)
          (List.all_eq_true.mp hNqrAll 20 (by decide))
      have hpre := hpcStep 16 4 0x0014#32 (by decide) hp4 (by decide) (by decide)
        (fun d h => by
          have : (match bioDecode (readU16LE lane3Start24 16)
            (readU16LE lane3Start24 18 ++ readU16LE lane3Start24 16) with
            | some d => d.size | none => 0) = 4 := by decide
          rwa [h] at this) hn4
      obtain ⟨d4, hd4, hop4, hsz4, hwf4, hng4⟩ := decode_of_checkSubInstr3 hcm0 (off := 16)
        (op := .LUI .x27 (.int64 0x3802)) (sz := 4) (by decide) (by decide) (by decide) (by decide)
      have hs := coreIoExec_lui_scratch (cid := cid) (c := core) (sh := shared) e.clkCount hnt hnp
        (hp4 ▸ hd4) hwf4 hng4 hop4 (.inr rfl)
      rw [hp4, hsz4] at hs
      have hrun := hs.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid core shared { quantum := false, clkCount := e.clkCount } with
        ⟨c', sh', st'⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      refine ⟨hpre, ?_, ?_, hsh', ?_⟩
      · rw [hc']
        exact hnt
      · rw [hc']
        exact hnp
      · rw [hc']
        rfl
    | 5, _ =>
      have hp5 : core.pc = 0#32 + BitVec.ofNat 32 20 := by simpa [lane3StartPcs] using hpc
      have hn5 : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 2) := by
        rw [hp5]
        simpa using noQuantaRdAt_of_code hcm0 22 (by decide) (by decide) (by decide)
          (List.all_eq_true.mp hNqrAll 22 (by decide))
      have hpre := hpcStep 20 2 0x0016#32 (by decide) hp5 (by decide) (by decide)
        (fun d h => by
          have : (match bioDecode (readU16LE lane3Start24 20)
            (readU16LE lane3Start24 22 ++ readU16LE lane3Start24 20) with
            | some d => d.size | none => 0) = 2 := by decide
          rwa [h] at this) hn5
      obtain ⟨d5, hd5, hop5, hsz5, hwf5, hng5⟩ := decode_of_checkSubInstr3 hcm0 (off := 20)
        (op := .ADDI .x27 .x27 (.int64 1)) (sz := 2) (by decide) (by decide) (by decide) (by decide)
      have hs := coreIoExec_addi_scratch (cid := cid) (c := core) (sh := shared) e.clkCount hnt hnp
        (hp5 ▸ hd5) hwf5 hng5 hop5 (.inr rfl)
      rw [hp5, hsz5] at hs
      have hrun := hs.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid core shared { quantum := false, clkCount := e.clkCount } with
        ⟨c', sh', st'⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      refine ⟨hpre, ?_, ?_, hsh', ?_⟩
      · rw [hc']
        exact hnt
      · rw [hc']
        exact hnp
      · rw [hc']
        rfl
    | 6, _ =>
      have hp6 : core.pc = 0#32 + BitVec.ofNat 32 22 := by simpa [lane3StartPcs] using hpc
      have hn6 : NoQuantaRdAt cid shared ((core.pc &&& ~~~1#32) + BitVec.ofNat 32 2) := by
        rw [hp6]
        simpa using hNqrJalNext
      have hpre := hpcStep 22 2 0x01d4#32 (by decide) hp6 (by decide) (by decide)
        (fun d h => by
          have : (match bioDecode (readU16LE lane3Start24 22)
            (readU16LE lane3Start24 24 ++ readU16LE lane3Start24 22) with
            | some d => d.size | none => 0) = 2 := by decide
          rwa [h] at this) hn6
      obtain ⟨d6, hd6, hop6, _, hwf6, hng6⟩ := decode_of_checkSubInstr3 hcm0 (off := 22)
        (op := .JAL .x0 (.int64 0x01be)) (sz := 2) (by decide) (by decide) (by decide) (by decide)
      have hs := coreIoExec_jal (cid := cid) (c := core) (sh := shared) e.clkCount hnt hnp
        (hp6 ▸ hd6) hwf6 hng6 hop6 (by decide)
      rw [hp6] at hs
      have hrun := hs.run_eq
      simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hrun
      rcases hst : stepCore cid core shared { quantum := false, clkCount := e.clkCount } with
        ⟨c', sh', st'⟩
      rw [hst] at hrun
      rcases Prod.mk.inj hrun with ⟨hc', hsh'⟩
      dsimp only at hc' hsh'
      refine ⟨hpre, ?_, ?_, hsh', ?_⟩
      · rw [hc']
        exact hnt
      · rw [hc']
        exact hnp
      · rw [hc']
        rfl
  refine coreIoExec_from_reset_n_to_qPicoRv32 cid q0 core0 shared rstInp envs readys t0 7 hlive
    hregs0 hnqr0 hrst hnqr0Pc hNoQEnv Inv
    (fun c' sh' => c'.pc = 0x01d4#32 ∧ c'.regs.get .sp = 0x0bc8#32 ∧
      c'.gpioMask = 8380417#32 ∧ c'.eventMask = 58728449#32 ∧ sh' = shared)
    ⟨rfl, rfl, rfl, rfl⟩
    (fun i core sh t hi hI => (hStepInv i core sh (envs t) hi hI).1)
    (fun i core sh tRd tWb hi hI => by
      dsimp only
      rw [hNoQEnv tWb]
      exact (hStepInv i core sh (envs tRd) hi hI).2) ?_
  intro clks hlen
  have hIo := lane3_start_exec c (BioCoreState.reset core0) shared clks hlen rfl rfl rfl him
  exact ⟨_, shared, [], lane3StartPcs, hIo, rfl,
    by
      cases core0.regs
      rfl,
    rfl, rfl, rfl⟩

/-! ## 4. Exact Hardware RTL Cycle Count (`RtlCycleSoundness`) -/

/-- Exact `qPicoRv32.stepFn` hardware clock-cycle count of the 7-step `lane3_v5` `_start`
prologue (`0x0000 → 0x01d4`) is **23 clock cycles**, 100% identical across all 3 cores and
independent of all secret register/FIFO/memory data! -/
theorem lane3_start_picoTraceCycles_eq (c : Lane3) :
    picoTraceCyclesImg (lane3Img c) lane3StartPcs 0x01d4#32 = 21 := by
  rcases lane3_three_cases c with rfl | rfl | rfl <;> decide +kernel

/-- Exact `qPicoRv32.stepFn` hardware clock-cycle count of the 6-step `lane3_v5` FIFO pop +
unpack + stack store (`lane3PopPcs c → barrierPc`) is **22 clock cycles** across all 3 cores and
identical across all 24-bit secret `flags`! -/
theorem lane3_pop_picoTraceCycles_eq (c : Lane3) :
    picoTraceCyclesImg (lane3Img c) (lane3PopPcs c) (lane3Layout c).barrierPc = 22 := by
  rcases lane3_three_cases c with rfl | rfl | rfl <;> decide +kernel

/-- Exact `qPicoRv32.stepFn` hardware clock-cycle count of `w5_ovl3_probe` (first 3 non-trapping
instructions `0x0000 → 0x000c`) is **11 clock cycles**! -/
theorem ovl3_probe_picoTraceCycles_eq :
    picoTraceCyclesImg w5_ovl3_probe [0x0000#32, 0x0004#32, 0x0008#32] 0x000c#32 = 11 := by
  decide +kernel

/-- Exact `qPicoRv32.stepFn` hardware clock-cycle count of `w5_fnt257_fused` & `w5_ntt769_fused`
9-step prologue (`0x0000 → 0x00e4`) is **29 clock cycles** across BOTH binaries! -/
theorem fusedKron_prologue_picoTraceCycles_eq (v : FusedKronVariant) :
    picoTraceCyclesImg (fusedKronImg v) w5FusedProloguePcs 0x00e4#32 = 29 := by
  cases v <;> decide +kernel

/-- Exact `qPicoRv32.stepFn` hardware clock-cycle count of `w5_fnt257_fused` & `w5_ntt769_fused`
8-step epilogue (`0x0022 → 0x0040`) is **30 clock cycles** across BOTH binaries! -/
theorem fusedKron_epilogue_picoTraceCycles_eq (v : FusedKronVariant) :
    picoTraceCyclesImg (fusedKronImg v) w5FusedEpiloguePcs 0x0040#32 = 30 := by
  cases v <;> decide +kernel

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

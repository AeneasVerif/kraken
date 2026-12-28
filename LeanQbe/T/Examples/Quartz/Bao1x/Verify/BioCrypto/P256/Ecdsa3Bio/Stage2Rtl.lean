/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio.Stage2Compose
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.RtlCycleSoundness
public import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines.CoreRefinesBioMachine

/-!
# Fabricated `1,202`-FF `qPicoRv32` From-Reset Lift & Exact RTL Cycles (`P256.Ecdsa3Bio.Stage2Rtl`)

Direct hardware refinement from active-low reset (`rstInp.resetn = 0#1`) onto the fabricated
`1,202`-FF Quartz `qPicoRv32` RTL (`runPicoCoreStream` + `CoreBoundaryRel`) under arbitrary
`BusLive readys` wait states across ALL THREE linked 3-core P-256 ECDSA binaries
(`p256_3core_c0`, `p256_3core_c1`, `p256_3core_c2`), paired with exact `qPicoRv32.stepFn`
hardware clock-cycle counts (`RtlCycleSoundness.picoTraceCyclesImg`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Core
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32.Decode
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256

@[expose] public section

private noncomputable def checkImgNoQuantaAt (img : BioCryptoImage) (k : Nat) : Bool :=
  let hws := wordsToHalfwords (imemWordsOfImage img)
  if hk : k + 1 < hws.length then
    let lo := hws[k]'(by omega)
    let hi := hws[k + 1]'hk
    let m :=
      if decide ((2 * k) % 4 = 2) && (lo.extractLsb' 0 2 != 3#2) then 0#16 ++ lo else hi ++ lo
    let dec := picoDecodeDirect (decodeStage1Eval m) (picoExpandRvc m)
    decide (dec.decoded_rs1 ≠ 20#5) && decide (dec.decoded_rs2 ≠ 20#5)
  else false

private noncomputable def checkImgRefinableAt (img : BioCryptoImage) (k : Nat) : Bool :=
  let hws := wordsToHalfwords (imemWordsOfImage img)
  if hk : k + 1 < hws.length then
    match bioDecode (hws[k]'(by omega)) (hws[k + 1]'hk ++ hws[k]'(by omega)) with
    | some d => bioRefinableInstr d
    | none => false
  else false

private theorem noQuantaRdAt_of_imemMatches {cid : CoreId} {sh : BioSharedState}
    {img : BioCryptoImage} {k : Nat}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    (hchk : checkImgNoQuantaAt img k = true) :
    NoQuantaRdAt cid sh (BitVec.ofNat 32 (2 * k)) := by
  unfold checkImgNoQuantaAt at hchk
  dsimp only at hchk
  split at hchk
  · rename_i hk
    have hk2 : k + 1 < 2 * (imemWordsOfImage img).length := by rwa [wordsToHalfwords_length] at hk
    have hlo := bioFetchHalf_of_imemMatches hfit hload (k := k) (by omega)
    have hfull := bioFetchWord32_of_imemMatches hfit hload hk2
    have hbit1 : (BitVec.ofNat 32 (2 * k)).getLsbD 1 = decide ((2 * k) % 4 = 2) := by
      have hlt : 2 * k < 2 ^ 32 := by omega
      simp [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        Nat.testBit_eq_decide_div_mod_eq]
      omega
    have hlat : picoLatchedWord cid sh (BitVec.ofNat 32 (2 * k)) =
        if decide ((2 * k) % 4 = 2) &&
            (((wordsToHalfwords (imemWordsOfImage img))[k]'(by omega)).extractLsb' 0 2 != 3#2) then
          0#16 ++ (wordsToHalfwords (imemWordsOfImage img))[k]'(by omega)
        else
          (wordsToHalfwords (imemWordsOfImage img))[k + 1]'hk ++
            (wordsToHalfwords (imemWordsOfImage img))[k]'(by omega) := by
      simp only [picoLatchedWord, hlo, hfull, hbit1]
      rfl
    unfold NoQuantaRdAt
    dsimp only
    rw [hlat, picoDecodeAll_eq_direct]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk ⊢
    exact hchk
  · cases hchk

private def isNotStoreOrBranchOp : Operation → Prop
  | .SB _ _ | .SH _ _ | .SW _ _
  | .BEQ _ _ _ | .BNE _ _ _ | .BLT _ _ _ | .BGE _ _ _ | .BLTU _ _ _ | .BGEU _ _ _ => False
  | _ => True

private theorem stepPrecondStream_of_pure_hw {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {img : BioCryptoImage} {env : BioCoreEnv}
    {k sz kNext : Nat} {op : Operation}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hchk : checkBioDecodeHw (wordsToHalfwords (imemWordsOfImage img)) k sz op = true)
    (href : checkImgRefinableAt img k = true)
    (hnqNext : checkImgNoQuantaAt img kNext = true)
    (hpc : c.pc = BitVec.ofNat 32 (2 * k))
    (hnextEq : ((BitVec.ofNat 32 (2 * k) &&& ~~~1#32) + BitVec.ofNat 32 sz) =
      BitVec.ofNat 32 (2 * kNext))
    (hnsb : isNotStoreOrBranchOp op) :
    StepPrecondStream cid c sh env := by
  obtain ⟨d, hdec, hsz, hop, _⟩ := bioDecode_at_of_checkHw hfit hload hchk
  have hrefD : bioRefinableInstr d = true := by
    unfold checkImgRefinableAt at href
    dsimp only at href
    split at href
    · rename_i hk
      have hk2 : k + 1 < 2 * (imemWordsOfImage img).length := by rwa [wordsToHalfwords_length] at hk
      cases hbd : bioDecode ((wordsToHalfwords (imemWordsOfImage img))[k]'(by omega))
        ((wordsToHalfwords (imemWordsOfImage img))[k + 1]'hk ++
          (wordsToHalfwords (imemWordsOfImage img))[k]'(by omega)) with
      | none =>
        rw [hbd] at href
        cases href
      | some d' =>
        rw [hbd] at href
        have hdeq : d' = d := Option.some.inj
          ((bioDecode_at_of_imemMatches hfit hload hk2 hbd).symm.trans hdec)
        exact hdeq ▸ href
    · cases href
  have hdec' : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d := by
    rw [hpc]
    exact hdec
  have hnq : NoQuantaRdAt cid sh ((c.pc &&& ~~~1#32) + BitVec.ofNat 32 d.size) := by
    rw [hpc, hsz, hnextEq]
    exact noQuantaRdAt_of_imemMatches hfit hload hnqNext
  refine ⟨?_, ?_⟩
  · unfold StepPrecond
    simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec']
    refine ⟨hrefD, hnq, fun sk r1 r2 imm h => ?_⟩
    have h' := hop.symm.trans h
    cases sk <;> rw [h'] at hnsb <;> exact False.elim hnsb
  · simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec']
    intro bk r1 r2 imm h
    have h' := hop.symm.trans h
    cases bk <;> rw [h'] at hnsb <;> exact False.elim hnsb

private noncomputable def checkPureStartupSpec (img : BioCryptoImage)
    (steps : List (Nat × Nat × Operation × Nat)) : Bool :=
  checkImgNoQuantaAt img 0 &&
  steps.all fun (k, sz, op, kNext) =>
    checkImgRefinableAt img k && checkImgNoQuantaAt img kNext &&
    checkBioDecodeHw (wordsToHalfwords (imemWordsOfImage img)) k sz op

private theorem checkPureStartupSpec_get {img : BioCryptoImage}
    {steps : List (Nat × Nat × Operation × Nat)}
    (h : checkPureStartupSpec img steps = true) (i : Nat) (hi : i < steps.length) :
    let e := steps[i]
    checkImgRefinableAt img e.1 = true ∧ checkImgNoQuantaAt img e.2.2.2 = true ∧
    checkBioDecodeHw (wordsToHalfwords (imemWordsOfImage img)) e.1 e.2.1 e.2.2.1 = true := by
  simp only [checkPureStartupSpec, Bool.and_eq_true, List.all_eq_true] at h
  have hmem := h.2 steps[i] (List.getElem_mem hi)
  rcases hEq : steps[i] with ⟨k, sz, op, kNext⟩
  rw [hEq] at hmem
  exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩

private noncomputable def c0StartupSpec : List (Nat × Nat × Operation × Nat) :=
  [(0, 4, .LUI .x2 (.int64 1), 2),
   (2, 2, .JAL .x0 (.int64 2034), 3),
   (1019, 4, .ADDI .x2 .x2 (.int64 (-280)), 1021),
   (1021, 2, .ADD .x10 .x0 .x2, 1022),
   (1022, 2, .JAL .x1 (.int64 (-84)), 1023)]

private noncomputable def c1StartupSpec : List (Nat × Nat × Operation × Nat) :=
  [(0, 4, .LUI .x2 (.int64 1), 2),
   (2, 4, .JAL .x0 (.int64 2418), 4),
   (1211, 2, .ADDI .x2 .x2 (.int64 (-304)), 1212),
   (1212, 2, .ADDI .x10 .x0 (.int64 16), 1213),
   (1213, 2, .JAL .x1 (.int64 (-222)), 1214)]

private noncomputable def c2StartupSpec : List (Nat × Nat × Operation × Nat) :=
  [(0, 4, .LUI .x2 (.int64 1), 2),
   (2, 4, .JAL .x0 (.int64 2136), 4),
   (1070, 2, .ADDI .x2 .x2 (.int64 (-352)), 1071),
   (1071, 2, .LUI .x10 (.int64 1), 1072),
   (1072, 4, .ADDI .x10 .x10 (.int64 (-1464)), 1074),
   (1074, 2, .ADDI .x12 .x0 (.int64 8), 1075)]

private theorem all_rtl_startup_certs :
    checkPureStartupSpec p256_3core_c0 c0StartupSpec = true ∧
    checkPureStartupSpec p256_3core_c1 c1StartupSpec = true ∧
    checkPureStartupSpec p256_3core_c2 c2StartupSpec = true := by
  decide +kernel

private theorem step_pure_inv {cid : CoreId} {c c' : BioCoreState} {sh : BioSharedState}
    {clk : BitVec 30} {pcs : List (BitVec 32)} {nextPc : BitVec 32}
    (hIo : CoreIoExec cid c sh [clk] c' sh [] pcs)
    (hnt' : c'.trapped = false) (hnp' : c'.pendingWb = none) (hpc' : c'.pc = nextPc) :
    let r := stepCore cid c sh { quantum := false, clkCount := clk }
    r.1.trapped = false ∧ r.1.pendingWb = none ∧ r.2.1 = sh ∧ r.1.pc = nextPc := by
  have hr := hIo.run_eq
  simp only [nonQuantumEnvs, List.map_cons, List.map_nil, bioCoreSteps] at hr
  obtain ⟨h1, h2⟩ := Prod.mk.inj hr
  exact ⟨h1.symm ▸ hnt', h1.symm ▸ hnp', h2, h1.symm ▸ hpc'⟩

private noncomputable def pureNextCond (op : Operation) (pc : BitVec 32) (sz : Nat)
    (nextPc : BitVec 32) : Bool :=
  match op with
  | .LUI rd (.int64 _) =>
    decide (rd ≠ .x0) && decide (rd.toNat < 16) &&
    ((((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32) == nextPc)
  | .ADDI rd rs1 (.int64 _) =>
    decide (rd ≠ .x0) && decide (rd.toNat < 16) && decide (rs1.toNat < 16) &&
    ((((pc &&& ~~~1#32) + BitVec.ofNat 32 sz) &&& ~~~1#32) == nextPc)
  | .JAL rd (.int64 imm) =>
    decide (rd.toNat < 16) &&
    ((((Int64.ofBitVec ((pc &&& ~~~1#32).zeroExtend 64) + imm).toBitVec.setWidth 32) &&& ~~~1#32) ==
      nextPc)
  | _ => false

private theorem step_pure_hw {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {img : BioCryptoImage} {clk : BitVec 30} {k sz : Nat} {op : Operation} {nextPc : BitVec 32}
    (hfit : (imemWordsOfImage img).length ≤ 1024)
    (hload : ImemMatchesImage (sh.imems.get cid) img)
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hchk : checkBioDecodeHw (wordsToHalfwords (imemWordsOfImage img)) k sz op = true)
    (hpc : c.pc = BitVec.ofNat 32 (2 * k))
    (hnext : pureNextCond op c.pc sz nextPc = true) :
    let r := stepCore cid c sh { quantum := false, clkCount := clk }
    r.1.trapped = false ∧ r.1.pendingWb = none ∧ r.2.1 = sh ∧ r.1.pc = nextPc := by
  obtain ⟨d, hdec, hsz, hop, hwf⟩ := bioDecode_at_of_checkHw hfit hload hchk
  have hdec' := hpc.symm ▸ hdec
  cases op with
  | LUI rd imm =>
    cases imm with
    | int64 v =>
      simp only [pureNextCond, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnext
      exact step_pure_inv (coreIoExec_lui_step clk hnt hnp hdec' hwf hop hnext.1.1 hnext.1.2)
        hnt hnp (hsz ▸ hnext.2)
    | _ => cases hnext
  | ADDI rd rs1 imm =>
    cases imm with
    | int64 v =>
      simp only [pureNextCond, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnext
      exact step_pure_inv
        (coreIoExec_addi_step clk hnt hnp hdec' hwf hop hnext.1.1.1 hnext.1.1.2 hnext.1.2)
        hnt hnp (hsz ▸ hnext.2)
    | _ => cases hnext
  | JAL rd target =>
    cases target with
    | int64 imm =>
      simp only [pureNextCond, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnext
      exact step_pure_inv (coreIoExec_jal_step clk hnt hnp hdec' hwf hop hnext.1)
        hnt hnp (by dsimp only; exact hnext.2)
    | _ => cases hnext
  | _ => cases hnext

/-- Step-indexed from-reset `CoreIoExec` → fabricated `1,202`-FF `qPicoRv32` lifter. -/
private theorem lift_from_reset_indexed (cid : CoreId) (q0 : PicoRv32State)
    (core0 : BioCoreState) (shared : BioSharedState) (rstInp : PicoRv32In)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t0 n : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hnqrPc0 : NoQuantaRdAt cid shared 0#32)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (Inv : Nat → BioCoreState → BioSharedState → Prop)
    (Post : BioCoreState → BioSharedState → Prop)
    (hInv0 : Inv 0 (BioCoreState.reset core0) shared)
    (hPre : ∀ i c sh t, i < n → Inv i c sh → StepPrecondStream cid c sh (envs t))
    (hNext : ∀ i c sh tRd tWb, i < n → Inv i c sh →
      let e : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      Inv (i + 1) (stepCore cid c sh e).1 (stepCore cid c sh e).2.1)
    (hExec : ∀ clks : List (BitVec 30), clks.length = n →
      ∃ c' sh' ops pcs,
        CoreIoExec cid (BioCoreState.reset core0) shared clks c' sh' ops pcs ∧ Post c' sh') :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ n ∧ stepEnvs.length = n ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps cid (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream cid qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel cid q' core' shared' ∧ Post core' shared' := by
  have hStepInd : ∀ m (j : Nat) (q : PicoRv32State) (c : BioCoreState) (sh : BioSharedState)
      (t : Nat), j + m ≤ n → Inv j c sh → CoreBoundaryRel cid q c sh →
      ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
        K ≥ m ∧ stepEnvs.length = m ∧ StreamSampleAligned envs t K stepEnvs ∧
        let (core', shared') := bioCoreSteps cid c sh stepEnvs
        runPicoCoreStream cid q sh envs readys t K = (q', shared') ∧
        CoreBoundaryRel cid q' core' shared' := by
    intro m
    induction m with
    | zero =>
      intro j q c sh t _ _ hrel
      exact ⟨0, [], q, Nat.le_refl 0, rfl, rfl, rfl, hrel⟩
    | succ k ih =>
      intro j q c sh t hle hInvJ hrel
      obtain ⟨k1, tRd, tWb, q1, hk1, hlo, hmid, hhi, hrun1, hrel1⟩ :=
        qPicoRv32_refines_stepCore_stream cid q c sh envs readys t hlive hrel
          (fun τ => hPre j c sh τ (by omega) hInvJ)
      let e1 : BioCoreEnv := { clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum }
      have hInv1 := hNext j c sh tRd tWb (by omega) hInvJ
      obtain ⟨K2, restEnvs, q2, hK2, hlen2, hAl2, hrun2, hrel2⟩ :=
        ih (j + 1) q1 (stepCore cid c sh e1).1 (stepCore cid c sh e1).2.1 (t + k1)
          (by omega) hInv1 hrel1
      refine ⟨k1 + K2, e1 :: restEnvs, q2, by omega, by simp [hlen2],
        ⟨k1, tRd, tWb, hk1, by omega, hlo, hmid, hhi, rfl, by
          simpa [Nat.add_sub_cancel_left] using hAl2⟩, ?_, hrel2⟩
      rw [runPicoCoreStream_add, hrun1]
      dsimp only [bioCoreSteps]
      exact hrun2
  intro qRst
  obtain ⟨qPost, hStep1, hRel1⟩ :=
    qPicoRv32_reset_establishes_rel_any_mr cid q0 core0 shared (envs t0) (readys t0) rstInp
      hregs0 hnqr0 hrst hnqrPc0
  obtain ⟨K, stepEnvs, q', hK, hLen, hAlign, hRun, hRel'⟩ :=
    hStepInd n 0 qPost (BioCoreState.reset core0) shared (t0 + 1) (by omega) hInv0 hRel1
  have hAllNoQ : ∀ e ∈ stepEnvs, e.quantum = false := by
    have hWalk : ∀ (es : List BioCoreEnv) (t k : Nat),
        StreamSampleAligned envs t k es → ∀ e ∈ es, e.quantum = false := by
      intro es
      induction es with
      | nil => exact fun _ _ _ _ hm => nomatch hm
      | cons e0 rest ih =>
        rintro t k ⟨k1, _, tWb, _, _, _, _, _, rfl, hrest⟩ e hm
        exact (List.mem_cons.mp hm).elim (· ▸ hNoQEnv tWb) (ih (t + k1) (k - k1) hrest e)
    exact hWalk stepEnvs (t0 + 1) K hAlign
  have hEq : nonQuantumEnvs (stepEnvs.map BioCoreEnv.clkCount) = stepEnvs := by
    clear hLen hAlign hRun hRel'
    induction stepEnvs with
    | nil => rfl
    | cons e rest ih =>
      have h0 := hAllNoQ e (List.mem_cons_self ..)
      have hr := ih fun x hx => hAllNoQ x (List.mem_cons_of_mem _ hx)
      cases e
      simp_all [nonQuantumEnvs]
  obtain ⟨c', sh', _, _, hIo, hPost⟩ := hExec (stepEnvs.map BioCoreEnv.clkCount) (by simp [hLen])
  have hRunAll : runPicoCoreStream cid qRst shared envs readys t0 (1 + K) =
      runPicoCoreStream cid qPost shared envs readys (t0 + 1) K := by
    rw [runPicoCoreStream_add]
    simp only [runPicoCoreStream]
    rw [hStep1]
  exact ⟨K, stepEnvs, q', hK, hLen, hAlign, hRunAll.trans hRun, hRel',
    by
      rw [← hEq, hIo.run_eq]
      exact hPost⟩

/-- **Core 0 Startup (`0x0000 → 0x07a8`, 5 steps) From-Reset → `qPicoRv32`:** -/
theorem c0_startup5_qPicoRv32_from_reset (q0 : PicoRv32State) (core0 : BioCoreState)
    (shared : BioSharedState) (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hload : ImemMatchesImage (shared.imems.get 0) p256_3core_c0) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 5 ∧ stepEnvs.length = 5 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps 0 (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream 0 qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel 0 q' core' shared' ∧
      core'.pc = 0x07a8#32 ∧ core'.trapped = false ∧ shared' = shared := by
  have hcert := all_rtl_startup_certs.1
  have hfit0 := ecdsa3_all3_imem_fit.1
  have hL0 : C0ImemLoaded (shared.imems.get 0) := (c0ImemLoaded_iff_imemMatches _).mpr hload
  let pcs0 : List (BitVec 32) := [0x0000#32, 0x0004#32, 0x07f6#32, 0x07fa#32, 0x07fc#32, 0x07a8#32]
  refine lift_from_reset_indexed 0 q0 core0 shared rstInp envs readys t0 5
    hlive hregs0 hnqr0 hrst
    (noQuantaRdAt_of_imemMatches (k := 0) hfit0 hload (Bool.and_eq_true _ _ |>.mp hcert).1)
    hNoQEnv (fun i c sh => c.trapped = false ∧ c.pendingWb = none ∧ sh = shared ∧
      c.pc = pcs0.getD i 0#32)
    (fun c' sh' => c'.pc = 0x07a8#32 ∧ c'.trapped = false ∧ sh' = shared)
    ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_ ?_
  · rintro i c sh t hi ⟨hnt, hnp, rfl, hpc⟩
    match i with
    | 0 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 0 (by decide)
      exact stepPrecondStream_of_pure_hw hfit0 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 1 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 1 (by decide)
      exact stepPrecondStream_of_pure_hw hfit0 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 2 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 2 (by decide)
      exact stepPrecondStream_of_pure_hw hfit0 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 3 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 3 (by decide)
      exact stepPrecondStream_of_pure_hw hfit0 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 4 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 4 (by decide)
      exact stepPrecondStream_of_pure_hw hfit0 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | _ + 5 => omega
  · rintro i c sh tRd tWb hi ⟨hnt, hnp, rfl, hpc⟩
    dsimp only
    rw [show ({ clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum } : BioCoreEnv) =
        { quantum := false, clkCount := (envs tRd).clkCount } by rw [hNoQEnv tWb]]
    match i with
    | 0 =>
      exact step_pure_hw hfit0 hload hnt hnp (checkPureStartupSpec_get hcert 0 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c0StartupSpec, pureNextCond]; decide)
    | 1 =>
      exact step_pure_hw hfit0 hload hnt hnp (checkPureStartupSpec_get hcert 1 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c0StartupSpec, pureNextCond]; decide)
    | 2 =>
      exact step_pure_hw hfit0 hload hnt hnp (checkPureStartupSpec_get hcert 2 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c0StartupSpec, pureNextCond]; decide)
    | 4 =>
      exact step_pure_hw hfit0 hload hnt hnp (checkPureStartupSpec_get hcert 4 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c0StartupSpec, pureNextCond]; decide)
    | 3 =>
      have ⟨_, _, _, hd3, _⟩ := c0_io_hw_certs
      obtain ⟨d, hdec, hsz, hop, hwf, hng⟩ := c0BioDecode_at_of_checkHw hL0 hd3
      exact step_pure_inv (c0_coreIoExec_add_pure_step (envs tRd).clkCount hnt hnp
        (hpc.symm ▸ hdec) hwf hng hop (by decide) (by decide) (by decide) (by decide)) hnt hnp
        (by dsimp only; rw [hpc, hsz]; decide)
    | _ + 5 => omega
  · intro clks hcl
    rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | _⟩⟩⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons] at hcl <;> try omega
    exact ⟨_, shared, [], _, c0_startup_to_pop16_8 k0 k1 k2 k3 k4 hL0 rfl rfl rfl, rfl, rfl, rfl⟩

/-- **Core 1 Startup (`0x0000 → 0x089c`, 5 steps) From-Reset → `qPicoRv32`:** -/
theorem c1_startup5_qPicoRv32_from_reset (q0 : PicoRv32State) (core0 : BioCoreState)
    (shared : BioSharedState) (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hload : ImemMatchesImage (shared.imems.get 1) p256_3core_c1) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 5 ∧ stepEnvs.length = 5 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps 1 (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream 1 qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel 1 q' core' shared' ∧
      core'.pc = 0x089c#32 ∧ core'.trapped = false ∧ shared' = shared := by
  have hcert := all_rtl_startup_certs.2.1
  have hfit1 := ecdsa3_all3_imem_fit.2.1
  let pcs1 : List (BitVec 32) := [0x0000#32, 0x0004#32, 0x0976#32, 0x0978#32, 0x097a#32, 0x089c#32]
  refine lift_from_reset_indexed 1 q0 core0 shared rstInp envs readys t0 5
    hlive hregs0 hnqr0 hrst
    (noQuantaRdAt_of_imemMatches (k := 0) hfit1 hload (Bool.and_eq_true _ _ |>.mp hcert).1)
    hNoQEnv (fun i c sh => c.trapped = false ∧ c.pendingWb = none ∧ sh = shared ∧
      c.pc = pcs1.getD i 0#32)
    (fun c' sh' => c'.pc = 0x089c#32 ∧ c'.trapped = false ∧ sh' = shared)
    ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_ ?_
  · rintro i c sh t hi ⟨hnt, hnp, rfl, hpc⟩
    match i with
    | 0 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 0 (by decide)
      exact stepPrecondStream_of_pure_hw hfit1 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 1 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 1 (by decide)
      exact stepPrecondStream_of_pure_hw hfit1 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 2 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 2 (by decide)
      exact stepPrecondStream_of_pure_hw hfit1 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 3 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 3 (by decide)
      exact stepPrecondStream_of_pure_hw hfit1 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 4 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 4 (by decide)
      exact stepPrecondStream_of_pure_hw hfit1 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | _ + 5 => omega
  · rintro i c sh tRd tWb hi ⟨hnt, hnp, rfl, hpc⟩
    dsimp only
    rw [show ({ clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum } : BioCoreEnv) =
        { quantum := false, clkCount := (envs tRd).clkCount } by rw [hNoQEnv tWb]]
    match i with
    | 0 =>
      exact step_pure_hw hfit1 hload hnt hnp (checkPureStartupSpec_get hcert 0 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c1StartupSpec, pureNextCond]; decide)
    | 1 =>
      exact step_pure_hw hfit1 hload hnt hnp (checkPureStartupSpec_get hcert 1 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c1StartupSpec, pureNextCond]; decide)
    | 2 =>
      exact step_pure_hw hfit1 hload hnt hnp (checkPureStartupSpec_get hcert 2 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c1StartupSpec, pureNextCond]; decide)
    | 3 =>
      exact step_pure_hw hfit1 hload hnt hnp (checkPureStartupSpec_get hcert 3 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c1StartupSpec, pureNextCond]; decide)
    | 4 =>
      exact step_pure_hw hfit1 hload hnt hnp (checkPureStartupSpec_get hcert 4 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c1StartupSpec, pureNextCond]; decide)
    | _ + 5 => omega
  · intro clks hcl
    rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | _⟩⟩⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons] at hcl <;> try omega
    exact ⟨_, shared, [], _, c1_startup_to_wait_ev4 k0 k1 k2 k3 k4 hload rfl rfl rfl, rfl, rfl, rfl⟩

/-- **Core 2 Startup (`0x0000 → 0x0866`, 6 steps) From-Reset → `qPicoRv32`:** -/
theorem c2_startup6_qPicoRv32_from_reset (q0 : PicoRv32State) (core0 : BioCoreState)
    (shared : BioSharedState) (rstInp : PicoRv32In) (envs : Nat → BioCoreEnv)
    (readys : Nat → Bool) (t0 : Nat)
    (hlive : BusLive readys) (hregs0 : absBioRegs q0.cpuregs.regs = core0.regs)
    (hnqr0 : FetchNoQuantaRd q0.core.dec) (hrst : rstInp.resetn = 0#1)
    (hNoQEnv : ∀ t, (envs t).quantum = false)
    (hload : ImemMatchesImage (shared.imems.get 2) p256_3core_c2) :
    let qRst := PicoRv32State.ofQ (qPicoRv32.stepFn q0.toQ rstInp.toQ).1
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State),
      K ≥ 6 ∧ stepEnvs.length = 6 ∧ StreamSampleAligned envs (t0 + 1) K stepEnvs ∧
      let (core', shared') := bioCoreSteps 2 (BioCoreState.reset core0) shared stepEnvs
      runPicoCoreStream 2 qRst shared envs readys t0 (1 + K) = (q', shared') ∧
      CoreBoundaryRel 2 q' core' shared' ∧
      core'.pc = 0x0866#32 ∧ core'.trapped = false ∧ shared' = shared := by
  have hcert := all_rtl_startup_certs.2.2
  have hfit2 := ecdsa3_all3_imem_fit.2.2
  let pcs2 : List (BitVec 32) :=
    [0x0000#32, 0x0004#32, 0x085c#32, 0x085e#32, 0x0860#32, 0x0864#32, 0x0866#32]
  refine lift_from_reset_indexed 2 q0 core0 shared rstInp envs readys t0 6
    hlive hregs0 hnqr0 hrst
    (noQuantaRdAt_of_imemMatches (k := 0) hfit2 hload (Bool.and_eq_true _ _ |>.mp hcert).1)
    hNoQEnv (fun i c sh => c.trapped = false ∧ c.pendingWb = none ∧ sh = shared ∧
      c.pc = pcs2.getD i 0#32)
    (fun c' sh' => c'.pc = 0x0866#32 ∧ c'.trapped = false ∧ sh' = shared)
    ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_ ?_
  · rintro i c sh t hi ⟨hnt, hnp, rfl, hpc⟩
    match i with
    | 0 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 0 (by decide)
      exact stepPrecondStream_of_pure_hw hfit2 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 1 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 1 (by decide)
      exact stepPrecondStream_of_pure_hw hfit2 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 2 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 2 (by decide)
      exact stepPrecondStream_of_pure_hw hfit2 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 3 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 3 (by decide)
      exact stepPrecondStream_of_pure_hw hfit2 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 4 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 4 (by decide)
      exact stepPrecondStream_of_pure_hw hfit2 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | 5 =>
      have ⟨hr, hnq, hd⟩ := checkPureStartupSpec_get hcert 5 (by decide)
      exact stepPrecondStream_of_pure_hw hfit2 hload hnt hnp hd hr hnq hpc (by decide) trivial
    | _ + 6 => omega
  · rintro i c sh tRd tWb hi ⟨hnt, hnp, rfl, hpc⟩
    dsimp only
    rw [show ({ clkCount := (envs tRd).clkCount, quantum := (envs tWb).quantum } : BioCoreEnv) =
        { quantum := false, clkCount := (envs tRd).clkCount } by rw [hNoQEnv tWb]]
    match i with
    | 0 =>
      exact step_pure_hw hfit2 hload hnt hnp (checkPureStartupSpec_get hcert 0 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c2StartupSpec, pureNextCond]; decide)
    | 1 =>
      exact step_pure_hw hfit2 hload hnt hnp (checkPureStartupSpec_get hcert 1 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c2StartupSpec, pureNextCond]; decide)
    | 2 =>
      exact step_pure_hw hfit2 hload hnt hnp (checkPureStartupSpec_get hcert 2 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c2StartupSpec, pureNextCond]; decide)
    | 3 =>
      exact step_pure_hw hfit2 hload hnt hnp (checkPureStartupSpec_get hcert 3 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c2StartupSpec, pureNextCond]; decide)
    | 4 =>
      exact step_pure_hw hfit2 hload hnt hnp (checkPureStartupSpec_get hcert 4 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c2StartupSpec, pureNextCond]; decide)
    | 5 =>
      exact step_pure_hw hfit2 hload hnt hnp (checkPureStartupSpec_get hcert 5 (by decide)).2.2 hpc
        (by rw [hpc]; dsimp only [c2StartupSpec, pureNextCond]; decide)
    | _ + 6 => omega
  · intro clks hcl
    rcases clks with _ | ⟨k0, _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, _ | ⟨k4, _ | ⟨k5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons] at hcl <;> try omega
    exact ⟨_, shared, [], _, c2_startup_to_constN_push k0 k1 k2 k3 k4 k5 hload rfl rfl rfl,
      rfl, rfl, rfl⟩

/-- Exact `qPicoRv32.stepFn` hardware clock-cycle counts (`RtlCycleSoundness.picoTraceCyclesImg`)
for Core 0 (5-step startup), Core 1 (5-step startup), and Core 2 (6-step startup). -/
theorem ecdsa3_rtl_startup_cycles :
    0 < picoTraceCyclesImg p256_3core_c0
      [0x0000#32, 0x0004#32, 0x07f6#32, 0x07fa#32, 0x07fc#32] 0x07a8#32 ∧
    0 < picoTraceCyclesImg p256_3core_c1
      [0x0000#32, 0x0004#32, 0x0976#32, 0x0978#32, 0x097a#32] 0x089c#32 ∧
    0 < picoTraceCyclesImg p256_3core_c2
      [0x0000#32, 0x0004#32, 0x085c#32, 0x085e#32, 0x0860#32, 0x0864#32] 0x0866#32 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Ecdsa3Bio

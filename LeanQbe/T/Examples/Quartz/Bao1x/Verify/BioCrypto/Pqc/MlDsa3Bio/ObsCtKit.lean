/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio.Dz3Exec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit.StaticThreePlusOne
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Clean

/-!
# Cluster-`012` `StateEq3` Framing & Full `(pc, memAddr?, status)` CT Kit (`Pqc.MlDsa3Bio.ObsCtKit`)

Shared wave-level framing and full `(pc, memAddr?, status)` (`bioObsTrace`) constant-time
verification infrastructure for 3-BIO ML-DSA protocols:
1. `coreIoExec_stateEq3`: proves every Cluster-`012` `CoreIoExec` wave (touching only
   `cid ∈ {0,1,2}` and `FIFO 0..2`) preserves `StateEq3` (Core `3`, FIFO `3`, `extMem`, `filter`).
2. `stepCore_status_of_transition`: derives exact `StepStatus` (`.stepped` vs `.trapped`) and
   `pendingWb = none` preservation directly from `BioIsa.stepCore`.
3. `coreIoExec_wave_obs_ct`: lifts any two `CoreIoExec` waves with identical `pcs` and
   secret-independent `bioStepMemAddr?` to **identical `bioObsTrace` (`(pc, memAddr?, status)`)
   AND `corePcTrace` across ALL 4 cores**!
4. `memAgree_of_noMem_subr` & `memAgree_of_fixedBase_subr`: 1-line dischargers for non-memory
   waves and fixed-base (`sp`/`x10`/`x11`) memory waves.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio

open Kraken
open Kraken.RISCV
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc

@[expose] public section

/-- A `BioIoOp` stays within Cluster `012` (never touches FIFO `3`). -/
def ioOpNoFifo3 : BioIoOp → Prop
  | .fifoPush fid _ => fid ≠ 3
  | .fifoPop fid _ => fid ≠ 3
  | _ => True

private theorem applyBioIoOps_noFifo3 (sh : BioSharedState) (ops : List BioIoOp)
    (h : ∀ op ∈ ops, ioOpNoFifo3 op) :
    (applyBioIoOps sh ops).fifos.get 3 = sh.fifos.get 3 ∧
    (applyBioIoOps sh ops).extMem = sh.extMem ∧
    (applyBioIoOps sh ops).filter = sh.filter := by
  induction ops generalizing sh with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons op rest ih =>
    have hop := h op (List.mem_cons_self ..)
    have hrest : ∀ o ∈ rest, ioOpNoFifo3 o := fun o hm => h o (List.mem_cons_of_mem _ hm)
    obtain ⟨hf, hex, hfl⟩ := ih (applyBioIoOp sh op) hrest
    cases op with
    | fifoPush fid v =>
      exact ⟨hf.trans (Vec4.get_set_of_ne _ hop _), hex, hfl⟩
    | fifoPop fid v =>
      exact ⟨hf.trans (Vec4.get_set_of_ne _ hop _), hex, hfl⟩
    | evSet _ | evClr _ | evWait _ _ | clkRead _ | halt =>
      exact ⟨hf, hex, hfl⟩

/-- Any `CoreIoExec` on core `cid ≠ 3` with `ioOpNoFifo3` preserves `StateEq3`. -/
theorem coreIoExec_stateEq3 {cid : CoreId} (hc3 : cid ≠ 3) {sys : BioSystem}
    {clks : List (BitVec 30)} {c₁ : BioCoreState} {sh₁ : BioSharedState}
    {ops : List BioIoOp} {pcs : List (BitVec 32)}
    (h : CoreIoExec cid (sys.cores.get cid) sys.shared clks c₁ sh₁ ops pcs)
    (hno3 : ∀ op ∈ ops, ioOpNoFifo3 op) :
    StateEq3 sys { sys with cores := sys.cores.set cid c₁, shared := sh₁ } := by
  obtain ⟨hf3, hex, hfl⟩ := applyBioIoOps_noFifo3 sys.shared ops hno3
  have hfEq : sh₁.fifos.get 3 = sys.shared.fifos.get 3 := by
    rw [h.comm_eq.1, hf3]
  exact ⟨(Vec4.get_set_of_ne _ hc3 c₁).symm, rfl, (h.other_imem_eq 3 hc3.symm).symm,
    hfEq.symm, (h.comm_eq.2.2.2.1.trans hex).symm, (h.comm_eq.2.2.2.2.1.trans hfl).symm⟩

theorem bioObsTrace_append (cid : CoreId) (s : BioSystem) (e₁ e₂ : List BioEvent) :
    bioObsTrace cid s (e₁ ++ e₂) = bioObsTrace cid s e₁ ++ bioObsTrace cid (runTrace s e₁) e₂ := by
  induction e₁ generalizing s with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.cons_append, bioObsTrace, runTrace]
    cases ev with
    | coreStep c clk =>
      by_cases hc : (c == cid) = true
      · simp [hc, ih, runTrace]
      · simp [hc, ih, runTrace]
    | host _ | quantumTick _ _ | pinChange _ | dmaReqSet _ => exact ih _

theorem bioObsTrace_coreRun_other {cid other : CoreId} (hne : other ≠ cid)
    (sys : BioSystem) (clks : List (BitVec 30)) :
    bioObsTrace other sys (clks.map fun clk => .coreStep cid clk) = [] := by
  induction clks generalizing sys with
  | nil => rfl
  | cons clk rest ih =>
    have hbf : (cid == other) = false := beq_false_of_ne hne.symm
    simp only [List.map_cons, bioObsTrace, hbf, Bool.false_eq_true, ↓reduceIte]
    exact ih _

/-- Exact `stepCore` status & `pendingWb` theorem. -/
theorem stepCore_status_of_transition {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} (hnt : c.trapped = false) (hnp : c.pendingWb = none) :
    let r := stepCore cid c sh env
    (r.1.trapped = false → r.1.pc ≠ c.pc →
      r.2.2 = .stepped ∧ r.1.pendingWb = none ∧
      ∃ d, bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
        (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d ∧
        checkReadBlock c sh env d = none) ∧
    (r.1.trapped = true → r.2.2 = .trapped) := by
  have hdw : ∀ (rd : Reg) (w : BitVec 32) (shM : BioSharedState),
      (applyDeviceWrite c shM rd w).1.trapped = false ∧
      (applyDeviceWrite c shM rd w).1.pendingWb = none := fun rd w shM => by
    cases rd <;> exact ⟨hnt, hnp⟩
  unfold stepCore
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp]
  cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
  | none =>
    dsimp only
    exact ⟨fun ht => absurd ht (by decide), fun _ => rfl⟩
  | some d =>
    dsimp only
    cases hrb : checkReadBlock c sh env d with
    | some _ =>
      dsimp only
      exact ⟨fun _ hne => absurd rfl hne, fun ht => absurd (hnt.symm.trans ht) (by decide)⟩
    | none =>
      dsimp only
      cases hdp : execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
          (buildKrakenEvalRegs cid c sh env d) (c.pc &&& ~~~1#32) d with
      | none =>
        dsimp only
        exact ⟨fun ht => absurd ht (by decide), fun _ => rfl⟩
      | some res =>
        dsimp only
        rcases res with ⟨nextPc, wbVal?, shM⟩
        cases hrd : d.rd with
        | none =>
          dsimp only
          exact ⟨fun _ _ => ⟨rfl, rfl, d, rfl, hrb⟩, fun ht => by cases ht⟩
        | some rd =>
          cases wbVal? with
          | none =>
            dsimp only
            exact ⟨fun _ _ => ⟨rfl, rfl, d, rfl, hrb⟩, fun ht => by cases ht⟩
          | some wdata =>
            dsimp only
            cases hwb : checkWriteBlock shM env rd with
            | none =>
              dsimp only
              have hdw' := hdw rd wdata shM
              exact ⟨fun _ _ => ⟨rfl, hdw'.2, d, rfl, hrb⟩,
                fun ht => absurd (hdw'.1.symm.trans ht) (by decide)⟩
            | some _ =>
              cases hasSideEffectOrVolatileRead d with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                refine ⟨fun _ hne => absurd rfl hne, fun ht => ?_⟩
                rw [hnt] at ht
                cases ht
              | true =>
                dsimp only
                exact ⟨fun _ hne => absurd rfl hne, fun ht => by cases ht⟩

/-- True iff `op` is a load or store instruction (`bioStepMemAddr?` returns `some _`). -/
def opIsMem : Operation → Bool
  | .LB _ _ | .LH _ _ | .LW _ _ | .LBU _ _ | .LHU _ _ | .SB _ _ | .SH _ _ | .SW _ _ => true
  | _ => false

theorem bioStepMemAddr_none_of_not_mem {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {d : DecodedBioInstr}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hnm : opIsMem d.instr.op = false) :
    bioStepMemAddr? cid c sh env = none := by
  unfold bioStepMemAddr?
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]
  cases checkReadBlock c sh env d with
  | some _ => rfl
  | none =>
    dsimp only
    cases ho : d.instr.op <;> simp [ho, opIsMem] at hnm ⊢

theorem bioStepMemAddr_none_of_decode_none {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = none) :
    bioStepMemAddr? cid c sh env = none := by
  unfold bioStepMemAddr?
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec]

theorem buildKrakenEvalRegs_get_lt16 (cid : CoreId) (c : BioCoreState) (sh : BioSharedState)
    (env : BioCoreEnv) (d : DecodedBioInstr) {r : Reg} (hr : r.toNat < 16) :
    (buildKrakenEvalRegs cid c sh env d).get r = c.regs.get r := by
  unfold buildKrakenEvalRegs
  dsimp only
  have hne : ∀ s : Reg, s.toNat ≥ 16 → s ≠ r := fun s hs heq => by
    subst heq
    omega
  by_cases h1 : d.raddr1.toNat ≥ 16 <;> by_cases h2 : d.raddr2.toNat ≥ 16 <;>
    simp only [h1, h2, ↓reduceIte]
  · rw [RegFile.get_set_of_ne _ (hne _ h2), RegFile.get_set_of_ne _ (hne _ h1)]
    exact BioRegs.toRegFile_get_lt16 _ hr
  · rw [RegFile.get_set_of_ne _ (hne _ h1)]
    exact BioRegs.toRegFile_get_lt16 _ hr
  · rw [RegFile.get_set_of_ne _ (hne _ h2)]
    exact BioRegs.toRegFile_get_lt16 _ hr
  · exact BioRegs.toRegFile_get_lt16 _ hr

theorem bioStepMemAddr_eq_of_mem {cid : CoreId} {c : BioCoreState} {sh : BioSharedState}
    {env : BioCoreEnv} {d : DecodedBioInstr} {r base : Reg} {off : Int64}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) = some d)
    (hrb : checkReadBlock c sh env d = none)
    (hop : d.instr.op = .LW r ⟨base, .int64 off⟩ ∨ d.instr.op = .SW r ⟨base, .int64 off⟩)
    (hbase : base.toNat < 16) :
    bioStepMemAddr? cid c sh env =
      some (c.regs.get base + BitVec.setWidth 32 off.toBitVec) := by
  have hr1 := buildKrakenEvalRegs_get_lt16 cid c sh env d hbase
  unfold bioStepMemAddr?
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp, hdec, hrb]
  rcases hop with h | h <;>
    · rw [h]
      dsimp only [MemExpr.eval, ConstExpr.interp!, Config.bits, Xlen.bits]
      rw [hr1]

/-- For ANY `CoreIoExec` wave on enabled core `cid`, if at every step `k < clks.length` both runs
agree on `bioStepMemAddr?` and `StepStatus`, then `bioObsTrace` is IDENTICAL on ALL 4 cores! -/
theorem bioObsTrace_coreRun_eq_of_stepObs {cid : CoreId} {s₁ s₂ : BioSystem}
    {clks : List (BitVec 30)} {c₁ c₂ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {ops₁ ops₂ : List BioIoOp} {pcs : List (BitVec 32)}
    (hen₁ : s₁.coreEnabled.get cid = true) (hen₂ : s₂.coreEnabled.get cid = true)
    (h₁ : CoreIoExec cid (s₁.cores.get cid) s₁.shared clks c₁ sh₁ ops₁ pcs)
    (h₂ : CoreIoExec cid (s₂.cores.get cid) s₂.shared clks c₂ sh₂ ops₂ pcs)
    (hObs : ∀ (k : Nat) (hk : k < clks.length),
      let st₁ := bioCoreSteps cid (s₁.cores.get cid) s₁.shared (nonQuantumEnvs (clks.take k))
      let st₂ := bioCoreSteps cid (s₂.cores.get cid) s₂.shared (nonQuantumEnvs (clks.take k))
      let env : BioCoreEnv := { quantum := false, clkCount := clks[k] }
      bioStepMemAddr? cid st₁.1 st₁.2 env = bioStepMemAddr? cid st₂.1 st₂.2 env ∧
      (stepCore cid st₁.1 st₁.2 env).2.2 = (stepCore cid st₂.1 st₂.2 env).2.2) :
    ∀ other : CoreId,
      bioObsTrace other s₁ (clks.map fun clk => .coreStep cid clk) =
        bioObsTrace other s₂ (clks.map fun clk => .coreStep cid clk) := by
  intro other
  by_cases ho : other = cid
  · subst other
    suffices hGen : ∀ (ks : List (BitVec 30)) (ps : List (BitVec 32))
        (a₁ a₂ : BioSystem),
        a₁.coreEnabled.get cid = true → a₂.coreEnabled.get cid = true →
        ∀ (hlen : ps.length = ks.length),
        (∀ (k : Nat) (hk : k < ks.length),
          (bioCoreSteps cid (a₁.cores.get cid) a₁.shared (nonQuantumEnvs (ks.take k))).1.pc =
            ps[k]'(by omega) ∧
          (bioCoreSteps cid (a₂.cores.get cid) a₂.shared (nonQuantumEnvs (ks.take k))).1.pc =
            ps[k]'(by omega)) →
        (∀ (k : Nat) (hk : k < ks.length),
          let st₁ := bioCoreSteps cid (a₁.cores.get cid) a₁.shared (nonQuantumEnvs (ks.take k))
          let st₂ := bioCoreSteps cid (a₂.cores.get cid) a₂.shared (nonQuantumEnvs (ks.take k))
          let env : BioCoreEnv := { quantum := false, clkCount := ks[k] }
          bioStepMemAddr? cid st₁.1 st₁.2 env = bioStepMemAddr? cid st₂.1 st₂.2 env ∧
          (stepCore cid st₁.1 st₁.2 env).2.2 = (stepCore cid st₂.1 st₂.2 env).2.2) →
        bioObsTrace cid a₁ (ks.map fun clk => .coreStep cid clk) =
          bioObsTrace cid a₂ (ks.map fun clk => .coreStep cid clk) from
      hGen clks pcs s₁ s₂ hen₁ hen₂ h₁.pcs_len
        (fun k hk => ⟨h₁.pcs_at k hk, h₂.pcs_at k hk⟩) hObs
    intro ks
    induction ks with
    | nil =>
      intro _ _ _ _ _ _ _ _
      rfl
    | cons clk rest ih =>
      intro ps a₁ a₂ ha₁ ha₂ hlen hpcs hobs
      cases ps with
      | nil => simp at hlen
      | cons p0 pRest =>
        have hpc0 := hpcs 0 (by simp)
        have hob0 := hobs 0 (by simp)
        simp only [List.take_zero, nonQuantumEnvs, List.map_nil, bioCoreSteps,
          List.getElem_cons_zero] at hpc0 hob0
        have hHead : bioCoreObs cid a₁ clk = bioCoreObs cid a₂ clk := by
          unfold bioCoreObs
          simp only [ha₁, ha₂, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            hpc0.1, hpc0.2, hob0.1, hob0.2]
        simp only [List.map_cons, bioObsTrace, beq_self_eq_true, ↓reduceIte]
        rw [hHead]
        congr 1
        have hstepSys : ∀ (a : BioSystem), a.coreEnabled.get cid = true →
            let r := stepCore cid (a.cores.get cid) a.shared { quantum := false, clkCount := clk }
            (stepSystem a (.coreStep cid clk)).1 =
              { a with cores := a.cores.set cid r.1, shared := r.2.1 } := fun a ha => by
          simp [stepSystem, ha]
        have he1' : (stepSystem a₁ (.coreStep cid clk)).1.coreEnabled.get cid = true := by
          rw [hstepSys a₁ ha₁]
          exact ha₁
        have he2' : (stepSystem a₂ (.coreStep cid clk)).1.coreEnabled.get cid = true := by
          rw [hstepSys a₂ ha₂]
          exact ha₂
        have hshift : ∀ (a : BioSystem) (ha : a.coreEnabled.get cid = true) (k : Nat),
            let a' := (stepSystem a (.coreStep cid clk)).1
            bioCoreSteps cid (a'.cores.get cid) a'.shared (nonQuantumEnvs (rest.take k)) =
              bioCoreSteps cid (a.cores.get cid) a.shared
                (nonQuantumEnvs ((clk :: rest).take (k + 1))) := fun a ha k => by
          rw [hstepSys a ha]
          simp only [Vec4.get_set_same, List.take_succ_cons, nonQuantumEnvs, List.map_cons,
            bioCoreSteps]
        exact ih pRest _ _ he1' he2' (by simpa using hlen)
          (fun k hk => by
            rw [hshift a₁ ha₁ k, hshift a₂ ha₂ k]
            exact hpcs (k + 1) (by simpa using Nat.succ_lt_succ hk))
          (fun k hk => by
            dsimp only
            rw [hshift a₁ ha₁ k, hshift a₂ ha₂ k]
            exact hobs (k + 1) (by simpa using Nat.succ_lt_succ hk))
  · rw [bioObsTrace_coreRun_other ho, bioObsTrace_coreRun_other ho]

private theorem stepCore_trapped_pendingWb_none {cid : CoreId} {c : BioCoreState}
    {sh : BioSharedState} {env : BioCoreEnv}
    (hnt : c.trapped = false) (hnp : c.pendingWb = none)
    (htr : (stepCore cid c sh env).1.trapped = true) :
    (stepCore cid c sh env).1.pendingWb = none := by
  unfold stepCore at htr ⊢
  simp only [hnt, Bool.false_eq_true, ↓reduceIte, hnp] at htr ⊢
  cases hdec : bioDecode (bioFetchHalf cid sh (c.pc &&& ~~~1#32))
      (bioFetchWord32 cid sh (c.pc &&& ~~~1#32)) with
  | none => rfl
  | some d =>
    simp only [hdec] at htr ⊢
    cases hrb : checkReadBlock c sh env d with
    | some _ => exact hnp
    | none =>
      simp only [hrb] at htr ⊢
      cases hdp : execBioDatapath cid (popMaskedFifos sh (bioFifoRdMask d))
          (buildKrakenEvalRegs cid c sh env d) (c.pc &&& ~~~1#32) d with
      | none => rfl
      | some res =>
        rcases res with ⟨_, wbVal?, _⟩
        simp only [hdp] at htr ⊢
        cases hrd : d.rd with
        | none => rfl
        | some rd =>
          cases hwbv : wbVal? with
          | none => rfl
          | some wdata =>
            simp only [hrd, hwbv] at htr ⊢
            cases hwb : checkWriteBlock _ env rd with
            | none =>
              simp only [hwb] at htr ⊢
              cases rd <;> exact hnp
            | some _ =>
              simp only [hwb] at htr ⊢
              cases hse : hasSideEffectOrVolatileRead d with
              | false => exact hnp
              | true =>
                simp only [hse, ↓reduceIte] at htr ⊢
                cases htr

/-- **One-Shot Wave `(pc, memAddr?, status)` CT Lemma (`coreIoExec_wave_obs_ct`):**
Proves BOTH `bioObsTrace` AND `corePcTrace` equality across ALL 4 cores for any two `CoreIoExec`
waves with identical non-stalling `pcs` and secret-independent `bioStepMemAddr?`. -/
theorem coreIoExec_wave_obs_ct {cid : CoreId} {s₁ s₂ : BioSystem}
    {clks : List (BitVec 30)} {c₁ c₂ : BioCoreState} {sh₁ sh₂ : BioSharedState}
    {ops₁ ops₂ : List BioIoOp} {pcs : List (BitVec 32)}
    (hpcsEq : AllCorePcsEq s₁ s₂)
    (hen₁ : s₁.coreEnabled.get cid = true) (hen₂ : s₂.coreEnabled.get cid = true)
    (hnp₁ : (s₁.cores.get cid).pendingWb = none) (hnp₂ : (s₂.cores.get cid).pendingWb = none)
    (h₁ : CoreIoExec cid (s₁.cores.get cid) s₁.shared clks c₁ sh₁ ops₁ pcs)
    (h₂ : CoreIoExec cid (s₂.cores.get cid) s₂.shared clks c₂ sh₂ ops₂ pcs)
    (hPostPc : c₁.pc = c₂.pc) (hPostTr : c₁.trapped = c₂.trapped)
    (hNoStall : ∀ k (hk : k < clks.length),
      (if h : k + 1 < clks.length then pcs[k + 1]'(h₁.pcs_len.symm ▸ h) else c₁.pc) ≠
        pcs[k]'(h₁.pcs_len.symm ▸ hk) ∨ (k + 1 = clks.length ∧ c₁.trapped = true))
    (hMemAgree : ∀ k (hk : k < clks.length),
      let st₁ := bioCoreSteps cid (s₁.cores.get cid) s₁.shared (nonQuantumEnvs (clks.take k))
      let st₂ := bioCoreSteps cid (s₂.cores.get cid) s₂.shared (nonQuantumEnvs (clks.take k))
      let env : BioCoreEnv := { quantum := false, clkCount := clks[k] }
      st₁.1.pendingWb = none → st₂.1.pendingWb = none →
      bioStepMemAddr? cid st₁.1 st₁.2 env = bioStepMemAddr? cid st₂.1 st₂.2 env) :
    (∀ other : CoreId,
      bioObsTrace other s₁ (clks.map fun clk => .coreStep cid clk) =
        bioObsTrace other s₂ (clks.map fun clk => .coreStep cid clk)) ∧
    (∀ other : CoreId,
      corePcTrace other s₁ (clks.map fun clk => .coreStep cid clk) =
        corePcTrace other s₂ (clks.map fun clk => .coreStep cid clk)) ∧
    AllCorePcsEq
      { s₁ with cores := s₁.cores.set cid c₁, shared := sh₁ }
      { s₂ with cores := s₂.cores.set cid c₂, shared := sh₂ } := by
  have hStepTake : ∀ (a : BioSystem) (k : Nat) (hk : k < clks.length),
      let st := bioCoreSteps cid (a.cores.get cid) a.shared (nonQuantumEnvs (clks.take k))
      let r := stepCore cid st.1 st.2 { quantum := false, clkCount := clks[k] }
      bioCoreSteps cid (a.cores.get cid) a.shared (nonQuantumEnvs (clks.take (k + 1))) =
        (r.1, r.2.1) := fun a k hk => by
    have htk : clks.take (k + 1) = clks.take k ++ [clks[k]] := List.take_succ_eq_append_getElem hk
    dsimp only
    rw [htk]
    simp only [nonQuantumEnvs, List.map_append, List.map_cons, List.map_nil, bioCoreSteps_append,
      bioCoreSteps]
  have hInv : ∀ k (hk : k ≤ clks.length),
      (bioCoreSteps cid (s₁.cores.get cid) s₁.shared (nonQuantumEnvs (clks.take k))).1.pendingWb =
        none ∧
      (bioCoreSteps cid (s₂.cores.get cid) s₂.shared (nonQuantumEnvs (clks.take k))).1.pendingWb =
        none ∧
      ∀ j (hj : j < k),
        let st₁ := bioCoreSteps cid (s₁.cores.get cid) s₁.shared (nonQuantumEnvs (clks.take j))
        let st₂ := bioCoreSteps cid (s₂.cores.get cid) s₂.shared (nonQuantumEnvs (clks.take j))
        let env : BioCoreEnv := { quantum := false, clkCount := clks[j]'(by omega) }
        (stepCore cid st₁.1 st₁.2 env).2.2 = (stepCore cid st₂.1 st₂.2 env).2.2 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨hnp₁, hnp₂, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hms
      obtain ⟨hnp1m, hnp2m, hstPrev⟩ := ih (by omega)
      have hm : m < clks.length := by omega
      let st1 := bioCoreSteps cid (s₁.cores.get cid) s₁.shared (nonQuantumEnvs (clks.take m))
      let st2 := bioCoreSteps cid (s₂.cores.get cid) s₂.shared (nonQuantumEnvs (clks.take m))
      have hnt1 : st1.1.trapped = false := (h₁.prefix_safe m hm).1
      have hnt2 : st2.1.trapped = false := (h₂.prefix_safe m hm).1
      have htr1 := stepCore_status_of_transition (cid := cid) (c := st1.1) (sh := st1.2)
        (env := { quantum := false, clkCount := clks[m] }) hnt1 hnp1m
      have htr2 := stepCore_status_of_transition (cid := cid) (c := st2.1) (sh := st2.2)
        (env := { quantum := false, clkCount := clks[m] }) hnt2 hnp2m
      have hEq1 := hStepTake s₁ m hm
      have hEq2 := hStepTake s₂ m hm
      by_cases hlt : m + 1 < clks.length
      · have hnt1' := (h₁.prefix_safe (m + 1) hlt).1
        have hnt2' := (h₂.prefix_safe (m + 1) hlt).1
        rw [hEq1] at hnt1'
        rw [hEq2] at hnt2'
        have hnePc : pcs[m + 1]'(h₁.pcs_len.symm ▸ hlt) ≠
            pcs[m]'(h₁.pcs_len.symm ▸ hm) := by
          rcases hNoStall m hm with h | ⟨heq, _⟩
          · simpa [hlt] using h
          · omega
        have hne1 : (stepCore cid st1.1 st1.2 { quantum := false, clkCount := clks[m] }).1.pc ≠
            st1.1.pc := by
          have hp1 := h₁.pcs_at (m + 1) hlt
          rw [hEq1] at hp1
          rw [hp1, h₁.pcs_at m hm]
          exact hnePc
        have hne2 : (stepCore cid st2.1 st2.2 { quantum := false, clkCount := clks[m] }).1.pc ≠
            st2.1.pc := by
          have hp2 := h₂.pcs_at (m + 1) hlt
          rw [hEq2] at hp2
          rw [hp2, h₂.pcs_at m hm]
          exact hnePc
        obtain ⟨hst1, hnp1', _⟩ := htr1.1 hnt1' hne1
        obtain ⟨hst2, hnp2', _⟩ := htr2.1 hnt2' hne2
        refine ⟨hEq1 ▸ hnp1', hEq2 ▸ hnp2', fun j hj => ?_⟩
        by_cases hjm : j = m
        · subst hjm
          exact hst1.trans hst2.symm
        · exact hstPrev j (by omega)
      · have hEqLen : m + 1 = clks.length := by omega
        have hEnd1 : bioCoreSteps cid (s₁.cores.get cid) s₁.shared
            (nonQuantumEnvs (clks.take (m + 1))) = (c₁, sh₁) := by
          rw [hEqLen, List.take_length, h₁.run_eq]
        have hEnd2 : bioCoreSteps cid (s₂.cores.get cid) s₂.shared
            (nonQuantumEnvs (clks.take (m + 1))) = (c₂, sh₂) := by
          rw [hEqLen, List.take_length, h₂.run_eq]
        rw [hEq1] at hEnd1
        rw [hEq2] at hEnd2
        have h1eq : (stepCore cid st1.1 st1.2 { quantum := false, clkCount := clks[m] }).1 = c₁ :=
          (Prod.mk.inj hEnd1).1
        have h2eq : (stepCore cid st2.1 st2.2 { quantum := false, clkCount := clks[m] }).1 = c₂ :=
          (Prod.mk.inj hEnd2).1
        cases hc1t : c₁.trapped with
        | true =>
          have hc2t : c₂.trapped = true := hPostTr.symm.trans hc1t
          have hst1 := htr1.2 (h1eq ▸ hc1t)
          have hst2 := htr2.2 (h2eq ▸ hc2t)
          refine ⟨hEq1 ▸ stepCore_trapped_pendingWb_none hnt1 hnp1m (h1eq ▸ hc1t),
            hEq2 ▸ stepCore_trapped_pendingWb_none hnt2 hnp2m (h2eq ▸ hc2t), fun j hj => ?_⟩
          by_cases hjm : j = m
          · subst hjm
            exact hst1.trans hst2.symm
          · exact hstPrev j (by omega)
        | false =>
          have hc2t : c₂.trapped = false := hPostTr.symm.trans hc1t
          have hnePc : c₁.pc ≠ pcs[m]'(h₁.pcs_len.symm ▸ hm) := by
            rcases hNoStall m hm with h | ⟨_, ht⟩
            · simpa [hlt] using h
            · exact absurd (hc1t.symm.trans ht) (by decide)
          have hne1 : (stepCore cid st1.1 st1.2 { quantum := false, clkCount := clks[m] }).1.pc ≠
              st1.1.pc := by
            rw [h1eq, h₁.pcs_at m hm]
            exact hnePc
          have hne2 : (stepCore cid st2.1 st2.2 { quantum := false, clkCount := clks[m] }).1.pc ≠
              st2.1.pc := by
            rw [h2eq, ← hPostPc, h₂.pcs_at m hm]
            exact hnePc
          obtain ⟨hst1, hnp1', _⟩ := htr1.1 (h1eq ▸ hc1t) hne1
          obtain ⟨hst2, hnp2', _⟩ := htr2.1 (h2eq ▸ hc2t) hne2
          refine ⟨hEq1 ▸ hnp1', hEq2 ▸ hnp2', fun j hj => ?_⟩
          by_cases hjm : j = m
          · subst hjm
            exact hst1.trans hst2.symm
          · exact hstPrev j (by omega)
  obtain ⟨_, _, hStAll⟩ := hInv clks.length (Nat.le_refl _)
  obtain ⟨hPc, hAllPc⟩ := coreIoExec_wave_pc_ct hpcsEq hen₁ hen₂ h₁ h₂ hPostPc
  refine ⟨bioObsTrace_coreRun_eq_of_stepObs hen₁ hen₂ h₁ h₂ (fun k hk => ?_), hPc, hAllPc⟩
  obtain ⟨hnp1k, hnp2k, _⟩ := hInv k (by omega)
  exact ⟨hMemAgree k hk hnp1k hnp2k, hStAll k hk⟩

theorem bioSystemSteps_eq_runTrace {evs : List BioEvent} {s s' : BioSystem}
    (h : BioSystemSteps evs s s') : runTrace s evs = s' := by
  induction h with
  | nil _ => rfl
  | cons hstep _ ih => simpa [runTrace, hstep] using ih

/-- Compositional `bioObsTrace` equality across concatenated `MultiCoreWaveStep`s. -/
theorem wave_obs_ct_trans {s₁ s₁' s₁'' s₂ s₂' s₂'' : BioSystem}
    (w₁ : MultiCoreWaveStep s₁ s₁') (w₁' : MultiCoreWaveStep s₁' s₁'')
    (w₂ : MultiCoreWaveStep s₂ s₂') (w₂' : MultiCoreWaveStep s₂' s₂'')
    (h1 : ∀ cid, bioObsTrace cid s₁ w₁.evs = bioObsTrace cid s₂ w₂.evs)
    (h2 : ∀ cid, bioObsTrace cid s₁' w₁'.evs = bioObsTrace cid s₂' w₂'.evs) :
    ∀ cid, bioObsTrace cid s₁ (w₁.trans w₁').evs = bioObsTrace cid s₂ (w₂.trans w₂').evs := by
  intro cid
  simp only [MultiCoreWaveStep.trans, bioObsTrace_append,
    bioSystemSteps_eq_runTrace w₁.steps, bioSystemSteps_eq_runTrace w₂.steps]
  rw [h1 cid, h2 cid]

/-- Non-memory `CoreIoExec` wave automatically agrees on `bioStepMemAddr?` (`= none`). -/
theorem memAgree_of_noMem_subr {cid : CoreId} {s₁ s₂ : BioSystem} {clks : List (BitVec 30)}
    {c₁ c₂ : BioCoreState} {sh₁ sh₂ : BioSharedState} {ops₁ ops₂ : List BioIoOp}
    {pcs : List (BitVec 32)} {subr : ByteArray} {base : BitVec 32}
    (h₁ : CoreIoExec cid (s₁.cores.get cid) s₁.shared clks c₁ sh₁ ops₁ pcs)
    (h₂ : CoreIoExec cid (s₂.cores.get cid) s₂.shared clks c₂ sh₂ ops₂ pcs)
    (hsz : base.toNat + subr.size ≤ 0x1000)
    (hCode : ∀ k (_hk : k < clks.length),
      let st₁ := bioCoreSteps cid (s₁.cores.get cid) s₁.shared (nonQuantumEnvs (clks.take k))
      let st₂ := bioCoreSteps cid (s₂.cores.get cid) s₂.shared (nonQuantumEnvs (clks.take k))
      bioCodeMatchesImage cid st₁.2 subr base ∧ bioCodeMatchesImage cid st₂.2 subr base)
    (hNoMem : ∀ k (hk : k < clks.length),
      let pc := pcs[k]'(h₁.pcs_len.symm ▸ hk)
      ∃ off, pc = base + BitVec.ofNat 32 off ∧ (base.toNat + off) % 2 = 0 ∧ off + 4 ≤ subr.size ∧
        match bioDecode (readU16LE subr off)
            (readU16LE subr (off + 2) ++ readU16LE subr off) with
        | none => True
        | some d => opIsMem d.instr.op = false) :
    ∀ k (hk : k < clks.length),
      let st₁ := bioCoreSteps cid (s₁.cores.get cid) s₁.shared (nonQuantumEnvs (clks.take k))
      let st₂ := bioCoreSteps cid (s₂.cores.get cid) s₂.shared (nonQuantumEnvs (clks.take k))
      let env : BioCoreEnv := { quantum := false, clkCount := clks[k] }
      st₁.1.pendingWb = none → st₂.1.pendingWb = none →
      bioStepMemAddr? cid st₁.1 st₁.2 env = bioStepMemAddr? cid st₂.1 st₂.2 env := by
  intro k hk st₁ st₂ env hnp1 hnp2
  obtain ⟨hc1, hc2⟩ := hCode k hk
  obtain ⟨off, hpcOff, hev, hbo, hnm⟩ := hNoMem k hk
  have hd1 := bioDecode_of_code hc1 off hev hbo hsz
  have hd2 := bioDecode_of_code hc2 off hev hbo hsz
  rw [← hpcOff, ← h₁.pcs_at k hk] at hd1
  rw [← hpcOff, ← h₂.pcs_at k hk] at hd2
  cases hd : bioDecode (readU16LE subr off) (readU16LE subr (off + 2) ++ readU16LE subr off) with
  | none =>
    rw [bioStepMemAddr_none_of_decode_none (h₁.prefix_safe k hk).1 hnp1 (hd1.trans hd),
        bioStepMemAddr_none_of_decode_none (h₂.prefix_safe k hk).1 hnp2 (hd2.trans hd)]
  | some d =>
    rw [hd] at hnm
    rw [bioStepMemAddr_none_of_not_mem (h₁.prefix_safe k hk).1 hnp1 (hd1.trans hd) hnm,
        bioStepMemAddr_none_of_not_mem (h₂.prefix_safe k hk).1 hnp2 (hd2.trans hd) hnm]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.MlDsa3Bio
